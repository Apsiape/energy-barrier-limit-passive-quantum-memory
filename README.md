# The energy-barrier scale limits passive quantum memory for every local Hamiltonian

*One bath measurement bounds private information per site in dimensions D ≥ 2*

Seth Douglas ([ORCID 0009-0007-4708-3252](https://orcid.org/0009-0007-4708-3252)) and Nidhal Mghirbi ([ORCID 0009-0005-6534-1118](https://orcid.org/0009-0005-6534-1118)).

Version 1.2.0 (2026-12-20), [doi:10.5281/zenodo.25456593](https://doi.org/10.5281/zenodo.25456593). [All versions on Zenodo (concept DOI 10.5281/zenodo.25401693)](https://doi.org/10.5281/zenodo.25401693). Version 1.2.0 places the results beside earlier energy-barrier and memory-time bounds (Section 1.2) and clarifies terminology; no theorem statement changes. Version 1.1.0 added Lean 4 proofs of Theorems A–E (Appendix E and `lean/`).

**This is a preprint. It has not been peer reviewed.**

## Abstract

How long can a passive quantum memory protect a qubit at fixed positive temperature? In a box of side $L$ in dimension $D\ge2$, local stabilizer codes have energy barriers of order at most $L^{D-2}$, and recent constructions in $D\ge3$ keep a qubit at low temperature for times $T$ with $\log T$ of that order up to logarithms. We prove that in $D\ge3$ no bounded finite-range Hamiltonian, commuting or not, does better under Gibbs-preserving Markovian noise with uniform single-site dissipation: storing even one qubit or one secret bit at fixed accuracy requires $\log T\le CL^{D-2}$ up to powers of $\log L$. For the Davies--Metropolis bath with all single-site jumps at a sufficiently low fixed temperature these constructions satisfy our assumptions and match this bound up to logarithms. In $D\ge3$, limits at this scale were known only for commuting Hamiltonians and their small perturbations. In the plane, storing $k$ qubits or secret bits on $N$ sites requires $\log(1+T)\le C\log^4(2+N/k)$. The bounds limit private information: for each waiting time $T$, one finite measurement of the purified bath, fixed before the input, leaves at most $C\exp(-cu^{1/4})$ nats of conditional mutual information per site in the plane and $Cu^{-2/(D-2)}$ up to logarithms for $D\ge3$, where $u=1+\log(1+T)$, for every encoding and reference. Public classical data can survive longer. Two finite-dimensional results carry the proof: small conditional mutual information bounds entanglement cost through the conditioning entropy and local dimension, and that cost with a second conditional mutual information bounds the correlations left by a measurement on one subsystem of a purification. Lean 4 proves the upper bounds for finite environments and both finite-dimensional results.

## What the paper proves

The system is a box or torus of side $L$ in a fixed dimension $D\ge2$, with $N=L^D$ sites of bounded dimension. The fixed Hamiltonian is a sum of terms of bounded diameter and norm with bounded incidence; the terms need not commute. The temperature is fixed and positive. The dynamics are Gibbs-preserving Markov propagators whose dissipation is at least a fixed multiple of a filtered single-site reference form (Assumptions 1–3). The environment $E$ is the whole complementary output of any isometric dilation. Throughout, $u=1+\log(1+T)$, $R$ is an arbitrary reference, and $C,c$ do not depend on $L$, $T$ or the input.

- **Theorem A (private information in every dimension).** For each $T\ge0$ there is one finite POVM on $E$, chosen before the input, such that for every finite reference and every joint input $I(R:S_T\mid Z)/N\le C\exp(-cu^{1/4})$ in the plane and $I(R:S_T\mid Z)/N\le Cu^{-2/(D-2)}\log^{2+2b_D/(D-2)}(2+u)$ for $D\ge3$, with $b_D=2D+6$. The same bounds hold for the private information of every classical ensemble and for twice the coherent information of every pure input.
- **Theorem B (storage at the energy-barrier scale).** Storing $k\ge1$ secret bits (errors at most $1/16$) or $k$ qubits at entanglement fidelity $2^{-k}+\delta$ requires $u\le C_\delta\log^4(2+N/k)$ in the plane and $u\le C_\delta L^{D-2}\log^{2D+6}(2+L)$ for $D\ge3$. In three dimensions even one qubit requires $\log T\lesssim L\log^{12}L$: the energy-barrier scale of stabilizer codes, here for every local Hamiltonian. Public classical data is not bounded at this scale; classical memories can last longer.
- **Theorem C (local estimate at Schmidt number one).** The local estimate behind Theorem A, for every piece and every state.
- **Theorem D (cost of the two ends).** For every finite-dimensional state, small conditional mutual information $I(A:B\mid S)$ forces small entanglement cost $E_C(A:B)$, with a charge for the entropy $H(S)$ that cannot be removed.
- **Theorem E (one-copy measurement).** Small entanglement cost and small conditional mutual information give one finite measurement on a specified part of a purification that screens the rest.
- **Proposition 3.1 (spatial limitation).** Nearest-neighbour Gibbs chains show that the doubled conditional mutual informations used in the proof cannot decay faster than exponentially in the width.

## Relation to earlier work

For a single qubit in the plane, our earlier paper on square tori ([doi:10.5281/zenodo.25365332](https://doi.org/10.5281/zenodo.25365332), Theorems D and F(D)) already gives a stronger, polynomial lifetime bound for every planar Hamiltonian. For commuting interactions, our paper on private information ([doi:10.5281/zenodo.25371719](https://doi.org/10.5281/zenodo.25371719)) proved the barrier-scale law that this paper extends to every local Hamiltonian, and its local screening statement (Claim L, Appendix J) is proved here in the plane. For the Davies–Metropolis bath with all single-site jumps at a sufficiently low fixed temperature, Yuan's constructions in $D\ge3$ satisfy our assumptions and attain the bound up to logarithms, so it is sharp there. Related work by Yuan, Wang, Goel, Kim, Nishikawa and Kuwahara, and Wyderka, Brinster, Kampermann, Bruß and Kondra is credited in the paper.

## Lean formalization

`lean/` contains Lean 4 proofs of Theorems A–E (Lean 4.35.0, Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679). Theorems A and B are proved for finite-dimensional environments, and Theorems C–E as stated. Every declaration depends only on `propext`, `Classical.choice` and `Quot.sound`. Theorems A, B, D and E and two auxiliary checks are stated in `lean/Statements.lean`, which imports only Mathlib; Lake's comparator matched them against `lean/Challenge.lean` and replayed the proofs in the Lean kernel and the Nanoda kernel. Propositions 2.4 and 3.1 and the sharpness statements are not formalized. See Appendix E of the paper and [`lean/README.md`](lean/README.md); a fresh build is recorded in [`lean/CLEAN-COPY.md`](lean/CLEAN-COPY.md).

```bash
cd lean
lake exe cache get
lake build
lake env lean -j1 -M6144 scripts/Audit.lean
```

## Contents and reproduction

- `energy-barrier-limit-passive-quantum-memory-v1.2.0.pdf`: the paper (64 pages).
- `paper/`: the LaTeX source. Build with `pdflatex main.tex` (four passes). `paper/SHA256SUMS` lists every source file.
- `lean/`: the Lean proofs. `lean/SHA256SUMS` lists every file.

## Licensing

Text and figures: CC BY 4.0 (`LICENSE-CC-BY-4.0.txt`). Lean sources in `lean/`: MIT (`LICENSE-MIT.txt`).
