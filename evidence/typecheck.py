"""Compare the 17 declarations across lean4export 3.1 files. Read-only.
Usage: python3 typecheck.py path/to/frozen/verification path/to/new/verification
Names are sequences of string/numeric components; fingerprints ignore file-local IDs.
The exact fingerprint includes binder names and binder info. This supplements Lake.
"""
from pathlib import Path
import sys, json, hashlib, re
from functools import lru_cache

if not __debug__: raise RuntimeError("Run with assertions enabled")
frozen, new = map(Path,sys.argv[1:3])
targets = json.loads((frozen/'comparator.json').read_text())['theorem_names']
links = dict(re.findall(r'\(`(Frozen\.\w+), ``([.\w]+)\)',(frozen/'Solution.lean').read_text()))
assert len(links)==len(set(links.values()))==len(targets)==17 and set(links)==set(targets)

def digest(x):
    return hashlib.sha256(json.dumps(x,ensure_ascii=False,separators=(',',':')).encode()).hexdigest()

def signatures(path,alias):
    names={0:()}; lev={0:('zero',)}; expr=[]; thms={}
    with path.open('rb') as f:
        for line in f:
            if b'"ie":' in line:
                expr.append(line)
                continue
            rec=json.loads(line)
            if 'in' in rec:
                z=rec.get('str') or rec['num']
                names[rec['in']]=names[z['pre']]+(z.get('str',z.get('i')),)
            elif 'il' in rec:
                i=rec.pop('il'); (tag,x),=rec.items()
                if tag=='succ': lev[i]=(tag,lev[x])
                elif tag=='param': lev[i]=(tag,names[x])
                else:
                    assert tag in ('max','imax')
                    lev[i]=(tag,lev[x[0]],lev[x[1]])
            elif 'thm' in rec:
                t=rec['thm']
                name='.'.join(map(str,names[t['name']]))
                if name in links or name in links.values():
                    assert name not in thms
                    thms[name]=t
    @lru_cache(None)
    def e(i,keep):
        r=json.loads(expr[i]); assert r.pop('ie')==i; (tag,z),=r.items()
        sub=lambda j:e(j,keep)
        if tag=='sort': v=lev[z]
        elif tag=='const': v=[names[z['name']],[lev[j] for j in z['us']]]
        elif tag=='app': v=[sub(z['fn']),sub(z['arg'])]
        elif tag=='proj': v=[names[z['typeName']],z['idx'],sub(z['struct'])]
        elif tag in ('lam','forallE','letE'):
            v=[sub(z['type']),sub(z['body'])]
            if tag=='letE': v.extend([sub(z['value']),z['nondep']])
            if keep: v.append(names[z['name']])
            v.append(z.get('binderInfo'))
        else:
            assert tag in ('bvar','natVal','strVal'),tag
            v=z
        return digest([tag,v])
    out={}
    for n,real in links.items():
        t=thms[n if alias else real]
        if alias and path.name=='Solution.ndjson':
            orig=thms[real]
            assert t['type']==orig['type'] and t['levelParams']==orig['levelParams']
            val=json.loads(expr[t['value']])['const']
            assert val['name']==orig['name']
            assert [lev[j] for j in val['us']]==[('param',names[j]) for j in t['levelParams']]
        binders=[]
        def walk(i):
            r=json.loads(expr[i]); assert r.pop("ie")==i; (tag,z),=r.items()
            if tag in ("forallE","letE","lam"):
                binders.append([".".join(map(str,names[z["name"]])),z.get("binderInfo")])
                walk(z["type"])
                if tag=="letE": walk(z["value"])
                walk(z["body"])
            elif tag=="app":
                walk(z["fn"]); walk(z["arg"])
            elif tag=="proj": walk(z["struct"])
        walk(t["type"])
        out[n]=[digest([[names[j] for j in t['levelParams']],e(t['type'],keep)]) for keep in [True,False]]+[binders]
    e.cache_clear()
    return out

types={}
for file,alias in [('Challenge',True),('Solution',True),('safe',False),('endpoints',False)]:
    before=signatures(frozen/(file+'.ndjson'),alias)
    after=signatures(new/(file+'.ndjson'),alias)
    assert before==after,file
    types[file]=after
    print(file,"17/17 exact matches to corresponding ZIP export, including all bound names and binder information.", flush=True)
sol=types['Solution']
for n in targets:
    print('PASS',n,links[n],sol[n][0], 'unchanged')
    for file,other in types.items():
        assert other[n][1]==sol[n][1],(file,n)
        if other[n][0]!=sol[n][0]:
            assert n in ('Frozen.fullShift','Frozen.boundedShift')
            print("  Differences in bound names between Solution and",file,[(x,y) for x,y in zip(sol[n][2],other[n][2]) if x!=y])
print("17/17 exact theorem signatures unchanged in the new solution and both project exports.")
print("17/17 directly attached by a constant proof. All reference statements unchanged.")
print("All four export contexts agree up to bound names, with binder information preserved.")
