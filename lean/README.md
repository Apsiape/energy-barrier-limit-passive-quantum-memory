# Lean proofs for the energy-barrier limit on passive quantum memory

Lean 4 proofs of Theorems A–E of *The energy-barrier scale limits passive quantum memory for every local
Hamiltonian* (Seth Douglas and Nidhal Mghirbi), version 1.2.0, archived at
[doi:10.5281/zenodo.25401693](https://doi.org/10.5281/zenodo.25401693). Section and equation numbers refer to that
version.

## Build and audit

Work in this `lean/` directory. Use the official `leanprover/lean4:v4.35.0` toolchain (for example through elan),
Git and network access for the pinned dependencies and the Mathlib cache. Keep `lake-manifest.json` in place. Run these
commands in order, stopping on any error.

```bash
lake exe cache get
lake build
lake env lean -j1 -M6144 scripts/Audit.lean
```

The default target is `Solution`, which imports all six proved declarations. The last command checks every declaration
in the 1,024 project modules listed in `scripts/modules.txt`. It fails if any of them depends on an axiom other than
`propext`, `Classical.choice` and `Quot.sound`, and otherwise ends with
`PASS 1024 modules, 10318 compiled declarations, 8121 theorem constants`.

For a byte check, run `sha256sum -c SHA256SUMS`. The [clean-copy receipt](CLEAN-COPY.md) reports these commands on a
fresh copy with an empty home directory and cache.

## Formal scope

| Result | Checked declaration | Scope |
|---|---|---|
| Theorem A | `Barrier.TheoremA` | Boxes and tori in every dimension D ≥ 2 under Assumptions 1–3 with either filter, every waiting time T ≥ 0 and every finite-dimensional dilation. The constants depend only on the microscopic bounds and the bath. For each T and dilation one finite measurement of the environment serves every reference and input. All three bounds of (7)–(8). |
| Theorem B | `Barrier.TheoremB` | The same class. Either test implies the lifetime bounds (9): the secret test (average block error and secrecy at most 1/16 each) and, for each fixed δ > 0, the entanglement-fidelity test. Encoder and decoder may depend on T. |
| Theorem C | `Barrier.TheoremC` | Boxes and tori in every dimension D ≥ 2 under Assumption 1. Both inequalities of (11), hence (10), for all large h, every piece of Definition 2.9, every site test basis and every joint state. The thresholds for C₀ and c₀ depend only on the microscopic bounds. The reference is carried by non-interacting sites outside the lattice regions. Stated in `Barrier/LocalConclusion.lean`; not a comparator target (see below). |
| Theorem D | `Barrier.TheoremD` | The two entanglement-cost bounds (12)–(13) for all finite registers and states, with absolute constants. |
| Theorem E | `Barrier.TheoremE` | The one-copy measurement bound (14) for all finite registers and pure states; the minimum over finite measurements is attained. |
| Normalization | `Barrier.Nontriviality` | At zero Hamiltonian the time-filter form is finite and equals half the sum of squared KMS commutator norms. |
| Example | `Barrier.Nonvacuity` | For every D ≥ 2, side length, temperature and positive time-filter width, one qubit under depolarizing noise satisfies all hypotheses of A and B, evolves at every positive time and passes the entanglement-fidelity test at T = 0. |

The definitions of A, B, D and E and of the two checks are in [Statements.lean](Statements.lean), which imports only
Mathlib; these six are the comparator targets. Theorem C is stated with definitions from the proof modules and is used
in the proof of Theorem A (`Barrier/NumericRecord.lean`), so the audit and both kernel replays cover its proof, but it
is not a comparator target. Propositions 2.4 and 3.1 and the sharpness statements of Section 18 are not
formalized. In particular, that the exact Davies–Metropolis bath satisfies Assumptions 2 and 3 for interacting
Hamiltonians is Proposition 2.4 of the paper, proved there and not in Lean; the example above certifies only that the
hypotheses can be met by one non-interacting qubit. Environments are finite-dimensional; Definition 2.1 reduces a
general dilation to its finite span.

`Challenge.lean` is `Statements.lean` followed by the six targets with intentional placeholders
(`scripts/challenge.sh` regenerates it). It is not imported by `Solution`.

## Optional comparison on Linux

Complete the standard route first. Use Linux with namespace support and install Bubblewrap separately. Put `bwrap` on
`PATH` or set `COMPARATOR_BWRAP` to its absolute path. Put the toolchain binaries first on the search path so that the
configuration can find `nanoda_bin`.

```bash
export LEAN_NUM_THREADS=1
export PATH="$(lean -j1 -M6144 --print-prefix)/bin:$PATH"
lake comparator --config comparator.json
```

The comparator checks that `Solution` proves exactly the six statements of `Challenge` using only the three axioms in
`comparator.json`, and replays the proofs in both the Lean kernel and the external Nanoda kernel. The
[recorded comparison](evidence/comparator.log) ends with both kernel acceptance lines and `Your solution is okay!`.
The official Linux x86-64 v4.35.0 distribution includes the comparator, `leanexport`, `leanchecker` and `nanoda_bin`.
These are the SHA-256 digests of the binaries used here.

| Program | SHA-256 |
|---|---|
| `nanoda_bin` | `cbf13950fc4a48f635a0beceeb5ed32dd82568b870cfd081b6391c1f2cf02ba5` |
| `leanexport` | `f6a6483d518a11b323c28b9bac176d2220df0e9fc3230833815db9586669c074` |
| `leanchecker` | `12c38901cdbfab178f1bf6145dd30012e9a3b2c11ca695292a5884fa3cbaddb6` |

The `evidence/` directory holds the axiom report, the export digest and the Lean and Nanoda replay logs of the same
build. Install paths in `evidence/toolchain.log` are written relative to `$ELAN_HOME`.

## Sources

The shared lattice, channel and KMS definitions in `Statements.lean`, and several proof modules under `Barrier/`, are
adapted from the Lean development of *No superpolynomial passive qubit storage on square tori*
([doi:10.5281/zenodo.25304972](https://doi.org/10.5281/zenodo.25304972)); the module headers name them.
`FiniteLean/QIT` contains the finite-dimensional quantum information library used for strong subadditivity.

Licence: MIT (`LICENSE-MIT.txt` in the repository root).
