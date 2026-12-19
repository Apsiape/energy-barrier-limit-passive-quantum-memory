import Barrier.RealTime
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
open TwoD TwoD.B
namespace Barrier.LightCone
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

open Propagation
variable {h : Interaction d} {P U R : Finset S}
variable {b : Bounds} {r a t q j : ℝ}
variable {μ : Micro} {L : ℕ} {periodic : Bool} {loc : S → Point μ L}


open Schatten

def distanceAt (periodic : Bool) (loc : S → Point μ L) (R P : Finset S)
    (j : ℝ) (x : S) :=
  if x ∈ R ∧ P.Nonempty then depth periodic loc P x else j

theorem distance_buffer (hl : Physical μ L periodic loc h R) (hp : P ⊆ R)
    (hj : 0 ≤ j) : Buffer h P (distanceAt periodic loc R P j) μ.r := by
  have hb := buffer hl.bounds P
  refine ⟨hb.pos,fun x => ite_nonneg (depth_nonneg _ _ _ _) hj,?_,?_⟩
  · intro x hx
    rw [distanceAt,ite_eq_left (show x ∈ R ∧ P.Nonempty from ⟨hp hx,x,hx⟩)]
    exact hb.zero x hx
  intro i x hx y hy
  by_cases hn : P.Nonempty
  · simp only [distanceAt,hl.live i hx,hl.live i hy,hn,and_self,ite_true]
    exact hb.step i x hx y hy
  simpa [distanceAt,hn] using (zero_le_one.trans μ.range_ge)

theorem distance_out {x : S} (hj : 0 ≤ j) (hx : x ∉ region periodic loc P j ∩ R) :
    j ≤ distanceAt periodic loc R P j x := by
  unfold distanceAt
  split
  · next hn =>
    exact (lt_of_not_ge fun he => hx (Finset.mem_inter.mpr
      ⟨(depth_region hn.2 periodic loc hj).mp he,hn.1⟩)).le
  exact le_rfl

theorem physical_time (hl : Physical μ L periodic loc h R) (hp : P ⊆ R)
    (hq : 0 ≤ q) {X : Alg d} (hs : Supported d P X) (hj : 0 ≤ j) (t : ℝ) :
    let Y := LightCone.evolve (μ.β • energy h) X t
    ‖Y - averageOut (region periodic loc P j ∩ R)ᶜ Y‖ ≤
      2*(μ.dim:ℝ)^2 * P.card * ‖X‖ *
        Real.exp (speed (uniformBounds μ) q μ.r*|t|-q*j) :=
  real_time (physical_active hl) (distance_buffer hl hp hj) hq hs
    (fun x hx => hl.dim x (hp hx)) (fun _ hx => distance_out hj hx) t

end Barrier.LightCone

