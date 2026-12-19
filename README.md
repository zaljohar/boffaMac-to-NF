# Boffa-MacLane to NF

[![Lean verification on main](https://github.com/zaljohar/boffaMac-to-NF/actions/workflows/verification.yml/badge.svg?branch=main)](https://github.com/zaljohar/boffaMac-to-NF/actions/workflows/verification.yml)

**Lean 4.36.0 · 5/5 verification locks passed · 7/7 formal audits passed · 17/17 frozen statements unchanged**

The main theorem proves that consistency of the Boffa extension of Mac Lane set theory without Choice plus Rank implies consistency of NF. Consistency here means absence of a finite tableau refutation. The theorem assumes consistency of the full source theory.

## GitHub Actions reports

The badge tracks the latest verification on `main`. Both runs below passed on [commit `9b65111`](https://github.com/zaljohar/boffaMac-to-NF/commit/9b65111fc709ae6ab705763bfc032152fcbc2691).

| Run summary | What passed | Report and logs |
|---|---|---|
| [Full rebuild](https://github.com/zaljohar/boffaMac-to-NF/actions/runs/50552901943) | All 42 modules compiled from source. All 17 theorem types and all five regenerated proof exports matched the release. | [Download ZIP](https://github.com/zaljohar/boffaMac-to-NF/actions/runs/50552901943/artifacts/17335388589) |
| [Proof replay](https://github.com/zaljohar/boffaMac-to-NF/actions/runs/50552803077) | All five verification locks passed, all seven audit theorems replayed, and both negative controls were rejected as expected. | [Download ZIP](https://github.com/zaljohar/boffaMac-to-NF/actions/runs/50552803077/artifacts/17335952192) |

GitHub requires sign-in for ZIP downloads and retains these artifacts for 90 days. The [archived rebuild report](evidence/REPORT.md) lists each lock and audit with its supporting evidence.

## Dependency graph

[![Proof graph showing the four theorem inputs to the relative consistency result](docs/dependencies/proof.svg)](docs/dependencies/)

The [main theorem](Boffa-MacLane-to-NF/Consistency.lean) uses source countability, completeness, bounded model transfer and soundness. Its type and proof reach **500 project declarations across 28 modules**, including the theorem itself.

- [Module graph](docs/dependencies/modules.svg) shows all 42 Lean modules and 45 direct project imports.
- [Interactive explorer](docs/dependencies/explorer.html) lets you trace any of the 1,977 safe declarations, including the 17 frozen results and seven audit theorems. Choose **Download raw file** and open the HTML locally.
- [Graph guide and reproduction instructions](docs/dependencies/) explain the arrows and how Lean identifies the dependencies.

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
