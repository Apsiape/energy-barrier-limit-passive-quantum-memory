import Barrier.WeightStrip

noncomputable section
open Matrix TwoD Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier
set_option linter.unusedSectionVars false
variable {A B S : Type} [Fintype A] [Fintype B] [Fintype S]
  [DecidableEq A] [DecidableEq B] [DecidableEq S]


open SquareTrace
namespace Schatten
variable {p q : ℝ} {X Y : Op A}

open Complex.HadamardThreeLines
open scoped ComplexConjugate
open Thermal
variable [Nonempty A] {H K W T D E σ : Op A} {s C ε : ℝ}


def polarU (T X : Op A) := flow (-QIT.mlog T) (1/2) * X

theorem align_unitary (ht : T.PosDef) (he : X * Xᴴ = T) : polarU T X ∈ unitary (Op A) := by
  have hu : polarU T X * (polarU T X)ᴴ = 1 := by
    rw [polarU,conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc _ X,he.trans (half_factor ht).symm]
    have ha := flow_undo (QIT.mlog T) (1/2)
    rw [← Matrix.mul_assoc _ (flow _ (1/2)) _,ha,Matrix.one_mul,
      ← conjTranspose_mul,ha,conjTranspose_one]
  exact ⟨mul_eq_one_comm.mp hu,hu⟩

theorem alignment (ht : T.PosDef) (he : X * Xᴴ = T) :
    X * (polarU T X)ᴴ = flow (QIT.mlog T) (1/2) := by
  have hu : polarU T X * (polarU T X)ᴴ = 1 := (align_unitary ht he).2
  have hv : flow (QIT.mlog T) (1/2) * polarU T X = X := by
    rw [polarU,← Matrix.mul_assoc,flow_redo,Matrix.one_mul]
  exact (congrArg (fun Z => Z * (polarU T X)ᴴ) hv.symm).trans
    (by rw [Matrix.mul_assoc,hu,Matrix.mul_one])

theorem polar_ratios (ht : T.PosDef) (he : X * Xᴴ = T)
    (hw : W ∈ unitary (Op A)) (hf : X = W * boltz (1/2) K * D)
    (hd : D * E = 1) :
    ‖flow K (1/2) * Wᴴ * flow (QIT.mlog T) (1/2)‖ ≤ ‖D‖ ∧
    ‖flow (-QIT.mlog T) (1/2) * W * flow (-K) (1/2)‖ ≤ ‖E‖ := by
  have h₀ : Wᴴ * W = 1 := hw.1
  have h₁ : flow K (1/2) * Wᴴ * X = D := by
    rw [hf,Matrix.mul_assoc _ Wᴴ,← Matrix.mul_assoc Wᴴ,← Matrix.mul_assoc Wᴴ,
      h₀,Matrix.one_mul,← Matrix.mul_assoc,half_real]
    have hx : boltz (-(1/2)) K * boltz (1/2) K = 1 := mul_eq_one_comm.mp (boltz_cancel _ _)
    rw [hx,Matrix.one_mul]
  have h₂ : W * flow (-K) (1/2) = X * E := by
    rw [hf,Matrix.mul_assoc _ D,hd,Matrix.mul_one,flow_neg]
    have hf' := flow_real K (-(1/2))
    simpa using congrArg (fun Z => W * Z) hf'
  have hu := align_unitary ht he
  constructor
  · rw [← alignment ht he,← Matrix.mul_assoc,h₁]
    apply (norm_mul_le _ _).trans
    rw [Matrix.l2_opNorm_conjTranspose,CStarRing.norm_of_mem_unitary hu,mul_one]
  rw [Matrix.mul_assoc,h₂,← Matrix.mul_assoc]
  apply (norm_mul_le _ _).trans
  change ‖polarU T X‖ * ‖E‖ ≤ _
  rw [CStarRing.norm_of_mem_unitary hu,one_mul]

theorem strip_ratios (ht : T.PosDef) (he : X * Xᴴ = T) (hk : K.IsHermitian)
    (hw : W ∈ unitary (Op A)) (hf : X = W * boltz (1/2) K * D)
    (hd : D * E = 1) (hc : 1 ≤ C) (hd' : ‖D‖ ≤ C) (he' : ‖E‖ ≤ C)
    (hs : s ∈ Icc (0:ℝ) (1/2)) :
    ‖boltz (-s) K * Wᴴ * positivePower T s‖ ≤ C ∧
    ‖flow (-QIT.mlog T) s * W * boltz s K‖ ≤ C := by
  obtain ⟨h₁,h₂⟩ := polar_ratios ht he hw hf hd
  have hn : ‖W‖ ≤ C := (CStarRing.norm_of_mem_unitary hw).le.trans hc
  have hp := zero_lt_one.trans_le hc
  rw [pp_flow ht,← flow_real K s]
  have hneg : flow (-K) s = boltz s K := by
    rw [flow_neg,← Complex.ofReal_neg,flow_real,neg_neg]
  rw [← hneg]
  exact ⟨two_weights hk (log_herm T) (by rwa [Matrix.l2_opNorm_conjTranspose]) hp
    (h₁.trans hd') hs,two_weights (log_herm T).neg hk.neg hn hp (h₂.trans he') hs⟩

end Schatten
end Barrier

