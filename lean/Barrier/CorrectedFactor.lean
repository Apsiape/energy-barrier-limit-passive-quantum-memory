import Barrier.CorrectedBounds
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
variable {A W J T V M F : Alg d} {e c u : ℝ} {B : Layout}

open Example
variable {C ρ : Alg d} {δ ε : ℝ}

theorem take_bound {x y : ℝ} (hy : 0 ≤ y) (hε : 0 ≤ ε) (he : ε ≤ 1/2) (hδ : δ ≤ ε)
    (h : (1-ε)*x^2 ≤ (1+δ)*y^2) : x ≤ (1+2*ε)*y := by
  have hp : 0 < 1-ε := by linarith
  have hm : 1+δ ≤ (1-ε)*(1+2*ε)^2 := by
    nlinarith [mul_nonneg (sq_nonneg ε) (show 0 ≤ 1-2*ε by linarith)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  apply (mul_le_mul_iff_right₀ hp).mp
  rw [← mul_assoc]
  exact h.trans (mul_le_mul_of_nonneg_right hm (sq_nonneg _))

theorem Close.enlarge {X Y : Op ι} (hx : Close δ X Y) (hy : 0 ≤ Y) (hd : δ ≤ ε) :
    Close ε X Y :=
  ⟨(smul_le_smul_of_nonneg_right (sub_le_sub_left hd 1) hy).trans hx.1,
    hx.2.trans (smul_le_smul_of_nonneg_right (by linarith) hy)⟩

theorem corrected_edges (hε : 0 ≤ ε) (he : ε ≤ 1/2) (h : Close ε (averageOut P (Cᴴ*C)) 1)
    (hρ : ρ.PosDef) (hp : Close ε (C * averageOut P ρ * Cᴴ) ρ) :
    (∀ X, ‖corrected P C X‖ ≤ (1+2*ε)*‖X‖) ∧
    (∀ X, hs (corrected P C X * half ρ) ≤ (1+2*ε)*hs (X * half ρ)) := by
  have ht : ε < 1 := by linarith
  exact ⟨fun X => take_bound (norm_nonneg _) hε he le_rfl (corrected_op hε ht h X),
    fun X => take_bound (hs_nn _) hε he le_rfl (corrected_weight ht h hρ hp X)⟩

end Visible
end Barrier.Thermal


