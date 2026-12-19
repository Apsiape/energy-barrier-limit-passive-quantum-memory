import Barrier.NearCauchy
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

theorem sampled_bound (h : State η) (hp : η.PosDef) (hw : W ∈ unitary (Alg d))
    (H F L : Alg d) (hR : Supported d Pᶜ A₂) (s t : ℝ) :
    ‖sample P η W H F (L*A₂) s (t*Complex.I)‖ ≤
      Real.sqrt (trace (sqr (sqr η F) (transfer P H L t))).re * ‖A₂‖ := by
  have := config_ne d
  have hu : mpow (localState η W P) (-(t*Complex.I)) ∈ unitary (Alg d) :=
    flow_unitary (log_herm _) (by simp)
  rw [sampled _ _ _ _ _ hR,Matrix.mul_assoc (mpow η _)]
  apply (weighted_cs h hp _ _ s t).trans
  rw [sqr_mul]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  rw [Matrix.mul_assoc]
  exact (norm_mul_le _ _).trans_eq
    (by rw [CStarRing.norm_of_mem_unitary (mul_mem hu (adj_unitary hw)),mul_one])

theorem dominated_test (h : State η) (hp : η.PosDef) (hw : W ∈ unitary (Alg d))
    (hH : State H) (hh : H.PosDef) (hxy : Supported d Rᶜ H)
    (hL : Supported d Rᶜ L) (hR : Supported d Pᶜ A₂) (s t : ℝ)
    (hc : 0 ≤ c) (he : averageOut P (averageOut R (sqr η F)) ≤ c • averageOut P H) :
    ‖sample P η W H F (L*A₂) s (t*Complex.I)‖ ≤ Real.sqrt c * ‖L‖ * ‖A₂‖ := by
  apply (sampled_bound h hp hw H F L hR s t).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  let T := transfer P H L t
  have ht : Supported d Rᶜ T := transfer_local P hxy hL t
  have he' : sqr (averageOut P (averageOut R (sqr η F))) T ≤ sqr (c • averageOut P H) T := by
    have ht' := sqr_nonneg (sub_nonneg.mpr he).posSemidef T
    rw [sqr,Matrix.mul_sub,Matrix.sub_mul,sub_nonneg] at ht'
    exact ht'
  have hb := trace_order he'
  have ht' : Supported d Pᶜ T := avg_support P _
  rw [sqr_average P ht',sqr_average R ht,show sqr (c • averageOut P H) T = c • sqr (averageOut P H) T by
      rw [sqr,Matrix.mul_smul,Matrix.smul_mul,sqr], trace_smul,Complex.real_smul,
      Complex.re_ofReal_mul] at hb
  apply (Real.sqrt_le_sqrt (hb.trans (mul_le_mul_of_nonneg_left (transfer_bound P hH hh L t) hc))).trans_eq
  rw [Real.sqrt_mul hc,Real.sqrt_sq (norm_nonneg _)]

end Barrier.Multi


