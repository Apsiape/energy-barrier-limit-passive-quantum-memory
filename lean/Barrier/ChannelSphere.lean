import Barrier.TestFunctional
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

open Example
abbrev ChannelSpace (d : Sites S) := Alg d →L[ℝ] Alg d
variable {Φ Ψ : ChannelSpace d}

def piece (V : Alg d) : ChannelSpace d :=
  ((ContinuousLinearMap.mul ℝ (Alg d)).flip V).comp (ContinuousLinearMap.mul ℝ (Alg d) Vᴴ)

theorem piece_apply (V M : Alg d) : piece V M = Vᴴ * M * V := rfl

theorem piece_smul (V : Alg d) (a : ℝ) : piece (a • V) = (a^2) • piece V := by
  apply ContinuousLinearMap.ext
  intro M
  rw [_root_.smul_apply,piece_apply,piece_apply,conjTranspose_smul,star_trivial,
    Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,sq]

def pieces (d : Sites S) (Q : Finset S) : Set (ChannelSpace d) :=
  piece '' (Metric.closedBall 0 (Real.sqrt (Fintype.card (Config d))) ∩
    {V : Alg d | Supported d Q V})

theorem pieces_compact (d : Sites S) (Q : Finset S) : IsCompact (pieces d Q) := by
  apply ((isCompact_closedBall _ _).inter_right (closed_supported d Q)).image
  unfold piece
  fun_prop

theorem op_hsSq (X : Op A) : ‖X‖^2 ≤ hsSq X := by
  rw [sq,← Matrix.l2_opNorm_conjTranspose_mul_self]
  exact pos_op_trace (posSemidef_conjTranspose_mul_self X)

def weight (V : Alg d) := hsSq V / Fintype.card (Config d)

theorem weight_nn (V : Alg d) : 0 ≤ weight V :=
  div_nonneg (hsSq_nonneg _) (Nat.cast_nonneg _)

theorem weight_sum (hk : Discards P Q K) : ∑ i, weight (K i) = 1 := by
  have := config_ne d
  have hd : 0 < (Fintype.card (Config d) : ℝ) := by positivity
  have h := hk.unital
  simp only [Block.dual,Matrix.mul_one] at h
  simp only [weight,hsSq,← Finset.sum_div,← Complex.re_sum,← trace_sum,h,trace_one,
    Complex.natCast_re,div_self hd.ne']

end Barrier.Nested


