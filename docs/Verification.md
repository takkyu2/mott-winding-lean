# Verification and Reproduction

[Overview](../README.md) · [Independent specification](../Challenge.lean) ·
[Proofs](../Solution.lean) · [Proof guide](Proof.md) ·
[Build log](verification/build.log) ·
[Comparator log](verification/comparator.log) ·
[Checker timestamps](verification/checker.log) ·
[Palomar static log](verification/registry.log) ·
[Input manifest](verification/sources.sha256)

This document records the local verification executed on this standalone
repository on 2026-12-24 UTC (`17:31:22` to `18:47:06` UTC) on an arm64 macOS
host. A single clean build and declaration audit
([`scripts/verify.sh`](../scripts/verify.sh)) was followed by a dual-kernel
export comparison ([`scripts/compare.sh`](../scripts/compare.sh)), with each
Lean worker restricted to a single thread. The recorded
[`docs/verification/build.log`](verification/build.log) reports the file and
byte counts (`1,058` files, `4,020,570` bytes) and `Inputs SHA256`
(`ad92f487cf9a218615e4d0605c9c58cdc0a5707dbf71953015f226d0734f61cc`) present at
both the start and the end of that build. Immediately prior to executing
`scripts/compare.sh`, the hardcoded 25-theorem pre-check list inside
`scripts/compare.sh` was synchronized with [`comparator.json`](../comparator.json)
(followed by title, citation, and `source-based` provenance refinements in
[`formalization.yaml`](../formalization.yaml), [`CITATION.cff`](../CITATION.cff),
and [`scripts/check.py`](../scripts/check.py) adapting the companion coexistence
result), updating `Inputs SHA256` to
`4363901bda66d2a4c9adbe8e86c3ec3ae077eeb8fcba6598f9d972f53c7ec164` while leaving
all 1,036 Lean source files (`Lean SHA256`:
`e8d3059f741c5b5cd8d9d2e47985a59dc178d5119093702f86c7df1ba335c8cf`) and
`scripts/verify.sh` byte-for-byte unchanged, as confirmed
by `python3 -B scripts/check.py --manifest` and the `PalomarSubmission`
(`da3848c7ad9afbcc0b500209447885d2578bd38a`) static suite.

## Observed timings and resource usage

| Stage | Elapsed time | Outcome |
| --- | ---: | --- |
| Independent `Challenge` build | 15.66 s | 5,646 jobs; expected `sorry` warnings only at the 25 statement slots |
| `Solution` and all 1,031 imported modules | 3,849.17 s | 7,748 jobs; 1,032 modules built, 0 warnings |
| Module, declaration, and interface audit | 66.53 s | All 165 model definitions and 25 targets match; 13,850 distinct names audited |
| `VERIFY_JOBS=2 ./scripts/verify.sh` (total) | 3,956.39 s | Exit status 0; peak RSS 2,191,458,304 bytes |
| `./scripts/compare.sh` (total) | 560.07 s | Exit status 0; peak RSS 1,826,357,248 bytes; accepted by `con-ron` and Lean |
| Combined local verification | 4,516.46 s | 75.27 minutes total |

The first three rows are sub-stages inside `scripts/verify.sh`. Elapsed wall
times and maximum resident set sizes (RSS) are reported by macOS
`/usr/bin/time -l`; peak RSS measures a single-process high-water mark rather
than the simultaneous sum across concurrent workers or a Linux cgroup limit.

The `con-ron --jobs=2 --verified` replay took approximately **87.70 seconds**
between the start and acceptance markers recorded in
[docs/verification/checker.log](verification/checker.log) (`+338.88 s` to
`+426.58 s`, measured by line receipt timestamps and a monotonic clock from
comparator launch, which may include output buffering), followed by Lean's
default kernel replay in **133.41 seconds** (`+426.58 s` to `+559.99 s`). The
total wall time of `scripts/compare.sh` includes dependency resolution,
environment export for both `Challenge` and `Solution`, and full checking by
both `con-ron` and Lean's default kernel.

## Dependency closures and axioms

Every comparison target depends exclusively on Lean's three standard axioms
(`propext`, `Classical.choice`, and `Quot.sound`). The local audit
([`scripts/Interface.lean`](../scripts/Interface.lean)) traversed the full
dependency graph of all 60,344 declarations (including Mathlib and Lean core
dependencies) reachable from the 13,841 distinct logical local declarations in
`Solution` (the union of the twenty-five comparison targets spans 57,384 total
declarations, including 10,934 project-local declarations):

| Target | Total transitive declarations | Project-local declarations |
| --- | ---: | ---: |
| `MottWinding.joint_winding` | 56,682 | 10,240 |
| `MottWinding.macro_cancellation` | 56,583 | 10,165 |
| `MottWinding.macro_winding` | 55,758 | 9,503 |
| `MottWinding.tagged_winding` | 56,662 | 10,220 |
| `MottWinding.fixed_tags` | 56,666 | 10,224 |
| `MottWinding.macro_moment` | 53,508 | 8,225 |
| `MottWinding.macro_pair` | 54,497 | 9,061 |
| `MottWinding.timed_law` | 44,298 | 679 |
| `MottWinding.timed_wq` | 53,150 | 7,809 |
| `MottWinding.timed_cancellation` | 53,230 | 7,877 |
| `MottWinding.giant_cancellation` | 53,323 | 7,919 |
| `MottWinding.path_law` | 43,883 | 596 |
| `MottWinding.ordered_wq` | 52,818 | 7,763 |
| `MottWinding.model` | 30,287 | 330 |
| `MottWinding.finite` | 35,826 | 471 |
| `MottWinding.wq` | 45,119 | 7,562 |
| `MottWinding.uniform` | 45,136 | 7,579 |
| `MottWinding.w3` | 45,123 | 7,566 |
| `MottWinding.fixed_parameters` | 45,138 | 7,581 |
| `MottWinding.exact_event` | 45,193 | 7,624 |
| `MottWinding.integrals` | 40,556 | 492 |
| `MottWinding.uniform_integrals` | 49,717 | 7,673 |
| `MottWinding.ordered_time` | 43,787 | 565 |
| `MottWinding.physical_limits` | 45,225 | 7,584 |
| `MottWinding.full_support` | 43,821 | 546 |

## Scope of local checks

1. **Static source and metadata audit.**
   [`scripts/check.py`](../scripts/check.py) checks the Lean toolchain and
   Mathlib revision pins, canonical Apache-2.0 license text,
   [`formalization.yaml`](../formalization.yaml) and
   [`CITATION.cff`](../CITATION.cff) consistency,
   [`comparator.json`](../comparator.json) exactness, file-size and line-count
   limits, `module` headers, prohibited tokens (`sorry`, `axiom`,
   `native_decide`, `unsafe`, `partial def`, `implemented_by`, etc.) outside
   the twenty-five intentional placeholders in `Challenge.lean`, absence of
   reverse imports from `Mott/` into `Winding/`, and acyclicity and full
   reachability of all 1,032 modules in the `Solution` import graph. The
   recorded manifest
   [docs/verification/sources.sha256](verification/sources.sha256) covers all
   1,049 verification inputs (1,036 Lean files plus 13 support, metadata,
   workflow, reference-output, and script files). Documentation and log updates
   do not alter this fingerprint.
2. **Single clean build.**
   After confirming that all nine pinned dependency repositories under
   `.lake/packages` are clean and match Mathlib's upstream lockfile,
   `scripts/verify.sh` moves any preexisting `.lake/build` directory outside
   the build path and builds `Challenge` and then `Solution` from an empty
   project build directory. `Challenge` is absent from the transitive import
   closure of `Solution`.
3. **Axiom audit, independent restatement, and downstream checks.**
   In parallel (`VERIFY_JOBS=2`), `scripts/verify.sh` executes:
   - [`Axioms.lean`](../Axioms.lean) on all twenty-five comparison targets;
   - a generated `Restated.lean` file that copies all 165 model definitions and
     twenty-five theorem statements from `Challenge.lean` into a fresh namespace
     `Restated` and proves each from `Solution.lean` (including explicit
     inductive bridges for the three recursive list definitions `legal`,
     `ordered`, and `clocks`);
   - [`scripts/Downstream.lean`](../scripts/Downstream.lean), exercising
     downstream consumption of `timed_law`, `timed_wq`, `joint_winding`, and
     `fixed_tags` (including the conditional probability corollary on pure
     macroscopic-cycle membership via `Mathlib.Probability.ConditionalProbability`);
     and
   - [`scripts/finite_checks.py`](../scripts/finite_checks.py), checking exact
     rational arithmetic for the two-hop Duhamel round-trip series against the
     waiting-letter expansion, the $L = 3$ ($N = V = 27$) order $(B r)^3$
     winding split ($I_3 = W_2 = 19683 / 406$, $J_3 = 0$), the $L = 3$
     six-hop exact neutral opposition split, and the 4-wire two-switch forward
     Dirichlet energy identity against
     [`docs/finite-checks.out`](finite-checks.out).
   Every Lean check reported exclusively `[propext, Classical.choice, Quot.sound]`.
4. **Full local declaration and interface audit.**
   [`scripts/Interface.lean`](../scripts/Interface.lean) loads `Challenge` and
   `Solution` into separate environments forked from the same pinned Mathlib
   input and traverses every local kernel declaration. It audited all 13,883
   module entries covering 13,850 distinct local names in `Solution`—comprising
   13,841 distinct logical declarations (10,310 distinct theorems, with 10,343
   theorem entries across modules where the 33 repeated entries are
   compiler-generated equational lemmas verified to share identical constant
   records; 3,024 definitions; 163 inductive types; 181 constructors; and 163
   recursors) together with 9 compiler-generated `._unsafe_rec` executable
   implementations for total recursive definitions (accounting for 3,033
   definition entries in total), verified unreachable from every logical
   declaration—and all 202 non-placeholder declarations in `Challenge` (29
   theorems and 173 definitions, including 3 `._unsafe_rec` implementations),
   confirming body-for-body equality of all 165 model definitions and exact type
   and dependency agreement for all 25 targets via `Lake.Check.compareAt` and
   `Lake.Check.checkAxioms`.
5. **Dual-kernel Lake Comparator replay.**
   [`scripts/compare.sh`](../scripts/compare.sh) confirms that the committed
   [`comparator.json`](../comparator.json) contains no `external_kernels` key,
   writes a temporary configuration enabling `con-ron --jobs=2 --verified`, and
   invokes `lake comparator`. `con-ron` accepted all 56,016 exported
   declarations (alongside 30 in-process generated `Lean.Syntax` records
   recorded in [comparator.log](verification/comparator.log)), followed by
   acceptance from Lean's default kernel (`Your solution is okay!`). The
   temporary configuration file is removed on exit.

## Pinned environment and input fingerprints

| Item | Checked value |
| --- | --- |
| Operating system | macOS 27.2.1 (`26B131`), arm64 |
| Host hardware | 10 logical CPUs, 24 GiB RAM |
| Python | 3.12.3 |
| Lean | `4.36.0`, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` |
| Lake | `5.0.0-src+611c117` |
| Mathlib | `v4.36.0`, commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` |
| `LICENSE` SHA-256 | `cfc7749b96f63bd31c3c42b5c471bf756814053e847c10f3eb003417bc523d30` (verbatim Apache-2.0) |
| `con-ron` binary SHA-256 | `7465bff67f9fdb1313bae4ad3cd32a876b8271bd09143e28c78ed452649fa6b3` |
| `Lean SHA256` (1,036 Lean files) | `e8d3059f741c5b5cd8d9d2e47985a59dc178d5119093702f86c7df1ba335c8cf` |
| `Inputs SHA256` (1,049 verification inputs) | `4363901bda66d2a4c9adbe8e86c3ec3ae077eeb8fcba6598f9d972f53c7ec164` |
| Lean source inventory | 1,036 files, every file starting with `module`, longest file `Challenge.lean` at 835 physical lines |
| `Challenge.lean` | 835 physical lines, 50,414 bytes; 35 pinned `Mathlib.*` submodule imports |

## Reproducing from a fresh checkout

```sh
lake exe cache get
VERIFY_JOBS=2 ./scripts/verify.sh
./scripts/compare.sh
```

To verify the recorded input fingerprints offline without rebuilding:

```sh
python3 -B scripts/check.py --manifest
```

On GitHub Actions,
[`.github/workflows/palomar-preflight.yml`](../.github/workflows/palomar-preflight.yml)
invokes the official `PalomarRegistry/PalomarSubmission` workflow pinned at
`da3848c7ad9afbcc0b500209447885d2578bd38a` on `palomar-standard-v1`.
