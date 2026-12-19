# Boffa-MacLane to NF

**Lean 4.36.0 · 17 frozen statements unchanged · 5 of 5 locks passed · 7 of 7 audits passed**

The main theorem proves that consistency of the Boffa extension of Mac Lane set theory without Choice plus Rank implies consistency of NF. Consistency here means absence of a finite tableau refutation. The theorem assumes consistency of the full source theory.

## Where to start

| Item | Location |
|---|---|
| Independent rebuild report | [evidence/REPORT.md](evidence/REPORT.md) |
| Fresh check results | [evidence/verification/results.log](evidence/verification/results.log) |
| Repository and build instructions | [Boffa-MacLane-to-NF/README.md](Boffa-MacLane-to-NF/README.md) |
| Main theorem | [Consistency.lean](Boffa-MacLane-to-NF/Consistency.lean) |
| All 17 frozen theorem statements | [Challenge.lean](Boffa-MacLane-to-NF/verification/Challenge.lean) |
| Five locks and seven audits | [Detailed audit](Boffa-MacLane-to-NF/verification/AUDIT.md) and [Lean audit theorems](Boffa-MacLane-to-NF/Audits.lean) |
| Fresh replay logs and controls | [Rebuild verification directory](evidence/verification/) |
| Exact signature comparisons | [signatures.log](evidence/signatures.log) |
| Independent checks and reproduction | [method.md](evidence/method.md) |

The verified repository and independent evidence are preserved in separate directories. All five regenerated proof exports were byte-identical to the original exports. The files are stored once in [the repository’s verification directory](Boffa-MacLane-to-NF/verification/). The [new export checksums](evidence/verification/rebuilt-exports.sha256) and [binary comparisons](evidence/reproduction.log) connect them to the independent rebuild.

## Check the package

From this directory, run the following commands before making changes.

```sh
sha256sum -c SHA256SUMS
(cd Boffa-MacLane-to-NF/verification && sha256sum -c ../../evidence/verification/rebuilt-exports.sha256)
```

To build or replay proofs, use the instructions in the repository README. Keep the evidence directory unchanged when running new checks.

## Frozen statement index

The table follows [the comparator configuration](Boffa-MacLane-to-NF/verification/comparator.json). The [solution wrapper](Boffa-MacLane-to-NF/verification/Solution.lean) takes the actual declaration types from Lean.

| Frozen name | Verified declaration |
|---|---|
| `Frozen.concrete` | `StrictHomogeneity.MacLane.conNF_of_conBoffaMacLane` |
| `Frozen.refutations` | `StrictHomogeneity.MacLane.no_refutation_transfer` |
| `Frozen.models` | `StrictHomogeneity.MacLane.modelTransfer` |
| `Frozen.source` | `StrictHomogeneity.MacLane.boffa_iff` |
| `Frozen.baseSemantics` | `StrictHomogeneity.MacLane.eval_base` |
| `Frozen.leastRank` | `StrictHomogeneity.MacLane.rank_exists_unique` |
| `Frozen.rankComparison` | `StrictHomogeneity.MacLane.cmp_iff_separating_stage` |
| `Frozen.sound` | `Ground.soundness` |
| `Frozen.complete` | `Ground.completeness` |
| `Frozen.finiteSupport` | `Ground.finite_support` |
| `Frozen.countableNF` | `StrictHomogeneity.MacLane.countable_nf_of_conBoffaMacLane` |
| `Frozen.finiteTransfer` | `StrictHomogeneity.MacLane.finite_contradiction_transfer` |
| `Frozen.bounded` | `StrictHomogeneity.BoundedBoffa.BoffaOver_to_NF` |
| `Frozen.minimal` | `StrictHomogeneity.BoundedBoffa.MinimalBoffa_to_NF` |
| `Frozen.boundedShift` | `StrictHomogeneity.BoundedBoffa.NF_from_shift` |
| `Frozen.full` | `StrictHomogeneity.WeakBoffa.BoffaOver_to_NF` |
| `Frozen.fullShift` | `StrictHomogeneity.WeakBoffa.NF_from_shift` |
