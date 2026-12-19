# Boffa-MacLane to NF

## How to read the rebuild evidence

The input was `Boffa-MacLane-to-NF-Lean-4.36.zip` with SHA-256
`61fbdc7c88b2c08dbb9bfb3d79c19cc72a1751d062bbd3fce31aa7e207b29900`.
The delivered repository and its ZIP were left unchanged. This evidence package contains the new logs, the list of frozen inputs, and two additional independent checks. Use the original ZIP for the source and the five large exported files. The new exports were compared with them using both SHA-256 and a binary comparison.

### Isolation

1. Check the ZIP digest against the prior release, extract in a fresh directory and verify all 93 checksums in `SHA256SUMS`. Keep the verification directory from the ZIP separately as a read-only reference. Copy only Lean verification sources, checker inputs and scripts into the new verification directory. Do not seed the rebuild with any previous project object, export, inventory or log.
2. Select the Lean 4.36.0 release. The binaries matched the hashes in the ZIP. Start with no project build directory and no inherited Lean library search path. Use the installed caches for the nine external Lake dependencies at their pinned Git revisions. Check tracked files and source paths in each Lake compilation trace. The cache is external to the proof project.
3. Keep the reference statements, alias and control wrappers, comparison configuration, root list and primitive list read-only. Check their digests against the original freeze manifest before compilation, before export and after replay. Neither the statements nor the project definitions were changed.
4. Run the default Lake build, inventory, export and replay steps in separate processes. Some independent steps ran concurrently. Bubblewrap used the release’s private temporary mount for `/run`. The standard Lean checkers were unmodified.

### How to repeat the checks

The original ZIP supplies `verify.sh` and all proof sources. In a new extraction with dependencies available, run `bash verify.sh rebuild` to execute the repository checks. Keep an untouched second extraction for comparison. Run the following from the rebuilt project root, replacing the paths with the local directories.

```sh
python3 /path/to/evidence/check_build.py
python3 /path/to/evidence/typecheck.py /path/to/untouched/verification verification
(cd verification && sha256sum -c /path/to/untouched/verification/exports.sha256)
```

The extra build check assumes one fresh Lake build, the same unmodified dependency versions, and an ordinary Linux directory without spaces in its name. The type comparison reads the Lean export records directly. It reconstructs names and levels and hashes the structure of the types without file-local IDs. It checks both the reference and solution against their own frozen versions, including all binder names and binder information. It verifies that each solution wrapper references the intended theorem and compares the actual project theorems in both new exports. The two shift statements already carried different local names for bound variables between the reference, solution and all-declaration exports within the ZIP. A preliminary comparison of these different export contexts flagged those names. Cross-context comparisons ignore only names of bound variables, preserving binder information and all term structure. Every before-and-after comparison retains all names and checks each exported type against its own counterpart in the ZIP. Lake comparator independently checks the statements.

### Files

- `input.sha256`, `files-pre.log`, `inputs.log`, `toolchain.log`, `dependencies.log` and `clean-build.log` document the starting materials and the fresh build.
- `pre-freeze.log`, `pre-export-freeze.log`, `reproduction.log`, `signatures.log` and `post-freeze.log` document the frozen statements and exact comparison.
- `verification/` contains the new build, inventory, inspection, proof replay and control logs. In `negative.log` and `forbidden.log`, rejection is the expected outcome. `verification/results.log` comes from the repository’s own final evidence checker.
- The seven audits combine semantic reading of the statements and definitions with compilation and proof replay. The checker logs certify the formal declarations. The interpretation of the chosen axioms as the requested source and target is a separate mathematical judgment.
