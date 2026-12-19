import Barrier.SmoothMoment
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

variable {δ : ℝ}


theorem act_pos (K : I → Alg d) (hh : H.PosSemidef) : (Block.act K H).PosSemidef :=
  nonneg_iff_posSemidef.mp (Finset.sum_nonneg fun _ _ =>
    (hh.mul_mul_conjTranspose_same _).nonneg)

theorem act_trace (hk : Discards P Q K) (H : Alg d) : trace (Block.act K H) = trace H := by
  have he := hk.unital
  simp only [Block.dual,Matrix.mul_one] at he
  rw [Block.act,trace_sum]
  refine Eq.trans (Finset.sum_congr rfl (fun i _ => trace_mul_cycle (K i) H (K i)ᴴ)) ?_
  rw [← trace_sum,← Matrix.sum_mul,he,Matrix.one_mul]

def transport (K : I → Alg d) (M N H : Alg d) :=
  N * Block.act K (M*H*Mᴴ) * Nᴴ

theorem transport_pos (K : I → Alg d) (M N : Alg d) (hh : H.PosSemidef) :
    (transport K M N H).PosSemidef :=
  (act_pos K (hh.mul_mul_conjTranspose_same M)).mul_mul_conjTranspose_same N

theorem transport_le (K : I → Alg d) (M N : Alg d) (he : H ≤ G + b • (1:Alg d)) :
    transport K M N H ≤ transport K M N G + b • transport K M N 1 := by
  have hh := (transport_pos K M N (sub_nonneg.mpr he).posSemidef).nonneg
  simp only [transport,Block.act,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_add,Matrix.add_mul,
    Matrix.mul_smul,Matrix.smul_mul,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    ← Finset.smul_sum] at hh
  exact sub_nonneg.mp hh

theorem pos_op_trace (h : X.PosSemidef) : ‖X‖ ≤ (trace X).re := by
  have hu := op_le_sn zero_lt_one X
  rwa [sn_one,traceNorm_psd h] at hu

theorem transport_norm (hk : Discards P Q K) (M N : Alg d) :
    ‖transport K M N 1‖ ≤ ‖N‖^2 * (‖M‖^2 * Fintype.card (Config d)) := by
  have hm : (M*(1:Alg d)*Mᴴ).PosSemidef := PosSemidef.one.mul_mul_conjTranspose_same M
  have hx := pos_op_trace (act_pos K hm)
  rw [act_trace hk] at hx
  have hy : (trace (M*(1:Alg d)*Mᴴ)).re ≤ ‖M‖^2*Fintype.card (Config d) := by
    apply (Complex.re_le_norm _).trans
    rw [trace, Matrix.mul_one,mul_comm]
    apply (norm_sum_le _ _).trans
    have h₁ := norm_mul_le M Mᴴ
    rw [Matrix.l2_opNorm_conjTranspose,← sq] at h₁
    simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ => (entry_le _ i i).trans h₁
  apply (norm_mul_le _ _).trans
  apply (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)).trans
  rw [Matrix.l2_opNorm_conjTranspose,sq, mul_right_comm]
  exact mul_le_mul_of_nonneg_left (hx.trans hy) (by positivity)


end Barrier.Multi


