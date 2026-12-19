import Barrier.ReverseMoment
noncomputable section
open Matrix TwoD TwoD.B Set MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier.Nested
open Multi
open SquareTrace Schatten
set_option linter.unusedSectionVars false
variable {A B D : Type} [Fintype A] [Fintype B] [Fintype D]
  [DecidableEq A] [DecidableEq B] [DecidableEq D]
variable {ρ σ τ X Y T U V : Op A} {a b c u v s t p q r : ℝ}
variable {f g : ℝ → Op A}

open Block Propagation
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
variable {H η ξ : Alg d} {B₀ : Block.Circuit d} {m : ℝ} {k : ℕ}

open Thermal Thermal.Visible
open scoped ComplexConjugate
variable {I : Type} [Fintype I] {P Q R : Finset S} {z : ℂ}
variable {J K : I → Alg d} {W G L M N : Alg d}

/-- The weighted test, with G = exp(-s H). -/
def test (H W : Alg d) (s : ℝ) := (flow H (-(s:ℂ)))ᴴ * W * flow H (-(s:ℂ))

def cost (H W : Alg d) (m : ℝ) := sn m (test H W (1/(2*m)))⁻¹

theorem test_pd (hw : W.PosDef) (H : Alg d) (s : ℝ) : (test H W s).PosDef := by
  apply hw.conjTranspose_mul_mul_same
  exact Matrix.mulVec_injective_iff_isUnit.mpr
    ⟨⟨_,flow H s,flow_cancel' _ _,flow_cancel _ _⟩,rfl⟩

theorem trace_dual (K : I → Alg d) (M W : Alg d) :
    trace (Block.act K M * W) = trace (M * Block.dual K W) := by
  simp only [Block.act,Block.dual,Matrix.sum_mul,Matrix.mul_sum,trace_sum,Matrix.mul_assoc]
  apply Finset.sum_congr rfl
  intro i _
  rw [trace_mul_comm (K i),Matrix.mul_assoc,Matrix.mul_assoc]

theorem trace_test (H M W : Alg d) (s : ℝ) :
    trace (flow H s * M * (flow H s)ᴴ * test H W s) = trace (M * W) := by
  simp only [test,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (flow H s)ᴴ,← conjTranspose_mul,flow_cancel',
    conjTranspose_one,Matrix.one_mul,trace_mul_comm (flow H s),Matrix.mul_assoc,
    Matrix.mul_assoc,flow_cancel',Matrix.mul_one]

theorem channel_test (hη : State η) (hw : W.PosDef) (hm : 1 < m)
    (K : I → Alg d) (H : Alg d) :
    let s := 1/(2*m)
    score K η H s ^ 2 ≤ (trace (Multi.weighted η H s * Block.dual K W)).re * cost H W m := by
  have := config_ne d
  intro s
  have hm' := zero_lt_one.trans hm
  have hs : 0 ≤ s := by unfold s; positivity
  have ht : (Block.act K (Multi.weighted η H s)).PosSemidef :=
    nonneg_iff_posSemidef.mp (Finset.sum_nonneg fun _ _ =>
      ((weighted_pos hη H hs).mul_mul_conjTranspose_same _).nonneg)
  rw [score_sq hη K H hs,← trace_dual,← trace_test H _ _ s]
  exact reverse_holder (ht.mul_mul_conjTranspose_same _) (test_pd hw _ _) hm

end Barrier.Nested


