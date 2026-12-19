import Barrier.EntropyCancel
noncomputable section
open Matrix TwoD TwoD.B Set MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier.Multi
open SquareTrace Schatten
set_option linter.unusedSectionVars false
variable {A B D : Type} [Fintype A] [Fintype B] [Fintype D]
  [DecidableEq A] [DecidableEq B] [DecidableEq D]
variable {ρ σ τ X Y T U V : Op A} {a b c u v s t p q r : ℝ}
variable {f g : ℝ → Op A}

open Block Propagation
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
variable {H η ξ : Alg d} {B₀ : Block.Circuit d} {m T₀ : ℝ}

open Thermal Thermal.Visible
open scoped ComplexConjugate
variable {I : Type} [Fintype I] {P Q R : Finset S} {z : ℂ}
variable {J K : I → Alg d} {W G L M N : Alg d}

open Example
variable {A₁ A₂ F D₁ : Alg d}

open Thermal.Band Schedule
variable {μ : Micro} {n w : ℕ} {loc : S → Point μ n} {periodic : Bool}
variable {ℓ : S → ℕ} {h : Interaction d}

theorem reading_cs (h : ρ.PosSemidef) (X : Op A) :
    ‖reading ρ X‖ ≤ Real.sqrt (trace ρ).re * Real.sqrt (testTrace X ρ) := by
  have he := Kim.cs (CFC.sqrt ρ) (CFC.sqrt ρ * X)
  unfold hs hsSq at he
  rw [← Matrix.mul_assoc,CFC.sqrt_mul_sqrt_self _ h.nonneg,sqrt_adj,
    CFC.sqrt_mul_sqrt_self _ h.nonneg,conjTranspose_mul,sqrt_adj,Matrix.mul_assoc,
    ← Matrix.mul_assoc (CFC.sqrt ρ),CFC.sqrt_mul_sqrt_self _ h.nonneg,
    ← Matrix.mul_assoc] at he
  exact he

theorem residual_reading (h : State ρ) (g : State σ) (hc : 0 ≤ c)
    (he : σ ≤ (1+c) • ρ) (ht : testTrace X ρ ≤ b^2) (hb : 0 ≤ b) :
    ‖reading ((1+c) • ρ - σ) X‖ ≤ Real.sqrt c * (Real.sqrt (1+c)*b) := by
  have hi := sub_nonneg.mpr he
  have hu : (1+c) • ρ - σ ≤ (1+c) • ρ := sub_le_self _ g.1.nonneg
  have hv := testTrace_mono hu X
  rw [map_smul,smul_eq_mul] at hv
  have hf : (trace ((1+c) • ρ - σ)).re = c := by
    rw [trace_sub,trace_smul,h.2,g.2,Complex.real_smul,Complex.sub_re,Complex.re_ofReal_mul,
      Complex.one_re]
    ring
  apply (reading_cs hi.posSemidef X).trans
  rw [hf]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  apply (Real.sqrt_le_sqrt (hv.trans (mul_le_mul_of_nonneg_left ht (by positivity)))).trans_eq
  rw [Real.sqrt_mul (by positivity),Real.sqrt_sq hb]

theorem loss_bound (h : State η) (g : State ξ) (hc : 0 ≤ c) (he : ξ ≤ (1+c) • η)
    (hh : (averageOut R η).PosDef) (hl : Supported d Rᶜ L) (P : Finset S) :
    ‖reading ξ (lossTest P (averageOut R η) L)‖ ≤ 2*Real.sqrt c*Real.sqrt (1+c)*‖L‖ := by
  let T := (1+c) • η - ξ
  let X := lossTest P (averageOut R η) L
  have hz : reading T X = -reading ξ X := by
    unfold T
    rw [reading,Matrix.sub_mul,Matrix.smul_mul,trace_sub,trace_smul,
      show trace (η * X) = 0 from loss_center hh hl P,smul_zero,zero_sub]
    rfl
  change ‖reading ξ X‖ ≤ _
  rw [← norm_neg,← hz,reading]
  unfold X
  rw [lossTest,Matrix.mul_sub,trace_sub]
  apply (norm_sub_le _ _).trans
  apply (add_le_add (residual_reading h g hc he (test_average h hh hl P) (norm_nonneg _))
    (residual_reading (X := L) h g hc he (sqr_trace h L) (norm_nonneg _))).trans_eq
  ring


end Barrier.Multi


