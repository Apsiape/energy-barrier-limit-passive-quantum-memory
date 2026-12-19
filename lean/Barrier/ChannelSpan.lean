import Barrier.ChannelSphere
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
variable {Φ Ψ : ChannelSpace d}

theorem piece_normalize (hv : Supported d Q W) :
    ∃ Φ ∈ pieces d Q, weight W • Φ = piece W := by
  have := config_ne d
  let D := (Fintype.card (Config d) : ℝ)
  have hd : 0 < D := by unfold D; positivity
  rcases (weight_nn W).eq_or_lt with hz|hw
  · have he : hsSq W = 0 := (div_eq_zero_iff.mp hz.symm).resolve_right hd.ne'
    have hw' : W = 0 := norm_eq_zero.mp (by nlinarith [op_hsSq W])
    subst W
    refine ⟨piece 0,⟨0,⟨Metric.mem_closedBall.mpr (by simp),hv⟩,rfl⟩,?_⟩
    apply ContinuousLinearMap.ext
    intro M
    simp [_root_.smul_apply,piece_apply]
  let a := (Real.sqrt (weight W))⁻¹
  have ha : a^2 = (weight W)⁻¹ := by unfold a; rw [inv_pow,Real.sq_sqrt hw.le]
  refine ⟨piece (a • W),⟨_,⟨?_,support_scalar hv a⟩,rfl⟩,?_⟩
  · rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs]
    apply (Real.le_sqrt (by positivity) hd.le).mpr
    rw [mul_pow,sq_abs,ha,inv_mul_le_iff₀ hw,weight,div_mul_cancel₀ _ hd.ne']
    exact op_hsSq _
  rw [piece_smul,ha,smul_smul,mul_inv_cancel₀ hw.ne',one_smul]

def adjoint (K : I → Alg d) : ChannelSpace d := ∑ i, piece (K i)

theorem adjoint_apply (K : I → Alg d) (M : Alg d) : adjoint K M = Block.dual K M := by
  rw [adjoint,_root_.sum_apply]
  rfl

theorem adjoint_mem (hk : Discards P Q K) :
    adjoint K ∈ convexHull ℝ (pieces d Q) := by
  choose Φ hΦ he using fun i => piece_normalize (hk.localOp i)
  exact mem_convexHull_of_exists_fintype (fun i => weight (K i)) Φ
    (fun _ => weight_nn _) (weight_sum hk) hΦ (Finset.sum_congr rfl fun i _ => he i)

theorem span_adjoint (hΦ : Φ ∈ convexHull ℝ (pieces d Q)) :
    ∃ (I : Type) (_ : Fintype I) (K : I → Alg d),
      (∀ i, Supported d Q (K i)) ∧ adjoint K = Φ := by
  obtain ⟨I,hI,Z,w,hz,_,hp,_,he⟩ := eq_pos_convex_span_of_mem_convexHull hΦ
  choose V hv hV using fun i => hz ⟨i,rfl⟩
  refine ⟨I,hI,fun i => Real.sqrt (w i) • V i,fun i => support_scalar (hv i).2 _,?_⟩
  apply Eq.trans _ he
  apply Finset.sum_congr rfl
  intro i _
  rw [piece_smul,Real.sq_sqrt (hp i).le,hV]

end Barrier.Nested


