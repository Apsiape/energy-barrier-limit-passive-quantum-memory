import Barrier.BroadSplit
noncomputable section
open Matrix TwoD TwoD.B Set MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier.Broad
open Idle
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
variable {Z : Alg d} {F : Finset S}

theorem Single.exterior (h : Single P Q F G p c) (hs : Supported d Fᶜ W) :
    Single P Q F (W * G) p c := by
  intro M
  obtain ⟨Λ,ha,hr,hf,hb⟩ := h (M*W)
  refine ⟨Λ,ha,hr,hf,?_⟩
  rwa [(ha.exterior hs M).2,Matrix.mul_assoc,Matrix.mul_assoc] at hb

theorem Single.weaken (h : Single P Q F G p c) (hp : R ⊆ P) (hq : Q ⊆ F)
    (hc : c ≤ a) : Single R F F G p a := by
  intro M
  obtain ⟨Λ,ha,hr,hf,hb⟩ := h M
  exact ⟨Λ,ha,fun N => support_mono (hr _) (compl_le_compl hp),
    fun N hn => hf N (support_mono hn (compl_le_compl hq)),
    hb.trans (mul_le_mul_of_nonneg_right hc (Schatten.nonneg _ _))⟩

def across (W : Alg d) (Λ : Alg d →L[ℂ] Alg d) :=
  (rightMul W⁻¹).comp (Λ.comp (rightMul W))

theorem across_apply (W : Alg d) (Λ : Alg d →L[ℂ] Alg d) (M : Alg d) :
    across W Λ M = Λ (M * W) * W⁻¹ := rfl

theorem across_on {Λ : Alg d →L[ℂ] Alg d} (hw : IsUnit W) (hs : Supported d R W)
    (hr : F ⊆ R) (ha : ActsOn F Λ) : ActsOn R (across W Λ) := by
  obtain ⟨I,hI,U,V,hu,hv,he⟩ := ha.mono hr
  refine ⟨I,hI,U,fun i => W * V i * W⁻¹,hu,fun i =>
    support_prod (support_prod hs (hv i)) (supported_inverse hs hw),fun X => ?_⟩
  rw [across_apply,he,Matrix.sum_mul]
  simp only [Matrix.mul_assoc]

theorem Single.transfer (h : Single P Q F G p c) (hw : IsUnit W)
    (hs : Supported d R W) (hr : F ⊆ R) (hu : Supported d Qᶜ W) (hp : P ⊆ Q)
    (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hf : ∀ M, sn p (M * W * G) ≤ a * sn p (M * H))
    (hb : ∀ M, sn p (M * H) ≤ a * sn p (M * W * G)) :
    Single P Q R H p (a*(c*a)) := by
  intro M
  obtain ⟨Λ,h₁,h₂,h₃,h₄⟩ := h (M*W)
  refine ⟨across W Λ,across_on hw hs hr h₁,fun N => ?_,fun N hn => ?_,?_⟩
  · rw [across_apply]
    exact support_prod (h₂ _) (supported_inverse (support_mono hu (compl_le_compl hp)) hw)
  · rw [across_apply,h₃ _ (support_prod hn hu),Matrix.mul_assoc,inv_r hw,Matrix.mul_one]
  apply (hb _).trans
  rw [across_apply,Matrix.mul_assoc _ W⁻¹,inv_l hw,Matrix.mul_one,
    mul_assoc a (c*a),mul_assoc c]
  exact mul_le_mul_of_nonneg_left (h₄.trans (mul_le_mul_of_nonneg_left (hf _) hc)) ha

end Barrier.Broad


