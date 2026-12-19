import Barrier.RecoveryCore
/- Adapted from the LaneB recovery proofs of the square-tori formalization, DOI 10.5281/zenodo.25365332. -/
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
open TwoD TwoD.B
namespace Barrier.Thermal
open LightCone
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

variable {y v : ℝ} {h' : Interaction d}

open SquareTrace
variable {K D E Y : Alg d} {G G' : ℝ → Alg d} {Q : Finset S}

namespace Visible
variable {α : Type} [Fintype α] {B : Layout}

theorem unitary_star {U : Op ι} (hu : U ∈ unitary (Op ι)) : Uᴴ ∈ unitary (Op ι) := by
  let V : unitary (Op ι) := ⟨_,hu⟩
  exact (star V).property


variable {A W J T V : Alg d}

theorem column_compare (hv : V ∈ unitary (Alg d)) (hs : J ∈ unitary (Alg d))
    (hj : Supported d Pᶜ J) (ht : Supported d Pᶜ T) (hx : column P X ≤ 1) :
    column P (A * X * Jᴴ - V * X * Tᴴ) ≤ ‖A-V‖ + ‖J-T‖ := by
  have he : A * X * Jᴴ - V * X * Tᴴ =
      (A-V)*X*Jᴴ + V*X*(J-T)ᴴ := by
    rw [conjTranspose_sub,sub_mul,sub_mul,mul_sub]
    abel
  rw [he]
  apply (column_add _ _).trans
  apply add_le_add
  · apply (column_right _ (support_adj hj)).trans
    apply (mul_le_of_le_one_right (column_nonneg _ _) (unitary_bound (unitary_star hs))).trans
    exact (column_left _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hx)
  · apply (column_right _ (support_adj (supported_sub hj ht))).trans
    rw [Matrix.l2_opNorm_conjTranspose]
    apply mul_le_of_le_one_left (norm_nonneg _)
    exact (column_left _ _).trans ((mul_le_of_le_one_left (column_nonneg _ _) (unitary_bound hv)).trans hx)

theorem link_compare (hv : V ∈ unitary (Alg d)) (hs : J ∈ unitary (Alg d)) :
    ‖Aᴴ * J - Vᴴ * T‖ ≤ ‖A-V‖ + ‖J-T‖ := by
  have he : Aᴴ * J - Vᴴ * T = (A-V)ᴴ * J + Vᴴ * (J-T) := by
    rw [conjTranspose_sub,sub_mul,mul_sub]
    abel
  rw [he]
  apply (norm_add_le _ _).trans
  apply add_le_add
  · apply (norm_mul_le _ _).trans
    rw [Matrix.l2_opNorm_conjTranspose]
    exact mul_le_of_le_one_right (norm_nonneg _) (unitary_bound hs)
  · apply (norm_mul_le _ _).trans
    exact mul_le_of_le_one_left (norm_nonneg _) (unitary_bound (unitary_star hv))

theorem short_change (hg : IsUnit A) (hh : IsUnit H) (hy : IsUnit Y) (hw : IsUnit W)
    (hY : Y.IsHermitian) (hW : W.IsHermitian)
    (ha : Supported d Pᶜ A) (hb : Supported d Pᶜ H) (hs : Supported d Pᶜ Y)
    (hp : averageOut P (Wᴴ * W) = Yᴴ * Y) :
    column P (shortRec A Y W - shortRec H Y W) ≤
      ‖zPolar (A * W) - zPolar (H * W)‖ + ‖zPolar (A*Y) - zPolar (H*Y)‖ := by
  rw [short_last hg hy hw hY hW,short_last hh hy hw hY hW]
  exact column_compare (zPolar_unitary (hh.mul hw)) (zPolar_unitary (hg.mul hy))
    (polar_supported (support_prod ha hs)) (polar_supported (support_prod hb hs))
    (column_one _ (core_gram hy hs hp))

end Visible
end Barrier.Thermal


