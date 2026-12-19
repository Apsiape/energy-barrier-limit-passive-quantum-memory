import Barrier.CompareReal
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
variable {Z : ℕ → Finset S} {X : Alg d}


variable {m : ℕ} {ν : Measure ℝ} {f : ℝ → Alg d} {g : ℝ → ℝ}
variable {k : ℝ → ℂ} {H : Alg d}



def listCost (b : Bounds) (P : Finset S) :=
  (4*b.J₀*b.I₀) * (2*(b.d₀:ℝ)^2 * P.card)

theorem listCost_nonneg (b : Bounds) (P : Finset S) : 0 ≤ listCost b P := by
  have hj := zero_le_one.trans b.hJ
  unfold listCost
  positivity

theorem compare_time {h' : Interaction d} (hh : ActiveBound b a h)
    (hg : ActiveBound b a h') (he : agree h h' a U) {l : S → ℝ} (hl : Buffer h P l r)
    (hq : 0 ≤ q) (hx : Supported d P X) (hd : ∀ x ∈ P, d.dim x ≤ b.d₀)
    (hu : ∀ x ∉ U, j ≤ l x) (t : ℝ) :
    ‖LightCone.evolve (a • energy h) X t - LightCone.evolve (a • energy h') X t‖ ≤
      listCost b P * ‖X‖ * Real.exp ((speed b q r+1)*|t|-q*j) := by
  have hj := zero_le_one.trans b.hJ
  have hc := listCost_nonneg b P
  have hv := speed_nonneg b q r
  let C := listCost b P * ‖X‖ * Real.exp (speed b q r*|t|-q*j)
  apply le_trans (b := C * |t|)
  · refine comparison_time (energy_herm _ _) _ _ _ C fun u hut => ?_
    apply (difference_influence hh hg he _).trans
    apply (mul_le_mul_of_nonneg_left (influence_time hh hl hq hx hd hu u)
      (by positivity)).trans
    unfold C listCost
    simp only [← mul_assoc]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (sub_le_sub_right (mul_le_mul_of_nonneg_left hut hv) _)) (by positivity)
  have ht : |t| ≤ Real.exp |t| := by linarith [Real.add_one_le_exp |t|]
  have hn : 0 ≤ C := by unfold C; positivity
  apply (mul_le_mul_of_nonneg_left ht hn).trans_eq
  unfold C
  rw [mul_assoc _ (Real.exp _) _,← Real.exp_add]
  congr 2
  ring

theorem physical_compare {h' : Interaction d} (hl : Physical μ L periodic loc h R)
    (hg : Physical μ L periodic loc h' R) (hp : P ⊆ R)
    (he : agree h h' μ.β (region periodic loc P j ∩ R))
    (hx : Supported d P X) (hq : 0 ≤ q) (hj : 0 ≤ j) (t : ℝ) :
    let b := uniformBounds μ
    ‖LightCone.evolve (μ.β • energy h) X t - LightCone.evolve (μ.β • energy h') X t‖ ≤
      listCost b P * ‖X‖ * Real.exp ((speed b q μ.r+1)*|t|-q*j) :=
  compare_time (physical_active hl) (physical_active hg) he (distance_buffer hl hp hj)
    hq hx (fun x hx => hl.dim x (hp hx)) (fun _ h => distance_out hj h) t

end Barrier.LightCone

