import Barrier.KmsPositive
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder ComplexConjugate
open TwoD TwoD.B
namespace Barrier.Production
open Schatten
set_option linter.unusedSectionVars false
variable {A B S : Type} [Fintype A] [Fintype B] [Fintype S]
  [DecidableEq A] [DecidableEq B] [DecidableEq S]
  {K H U : Op S} {β t u v T : ℝ} {P : Propagator S} {L : ℝ → SuperC S}

variable {d : Sites S} {b : Bath} {F : Tests d} {H₀ : Alg d} {M : SuperC (Config d)}
  {ρ : Op (A × Config d)}

def JointFloor (A : Type) [Fintype A] [DecidableEq A] (b : Bath) (β : ℝ)
    (H : Alg d) (F : Tests d) (M : SuperC (Config d)) :=
  ∃ μ : Measure (Rotations (β • H)), IsProbabilityMeasure μ ∧
    ∀ X : Op (A × Config d),
      Integrable (fun V => form b.filter β H F (extend (rotMap V) X)) μ ∧
      b.cd * (∫ V, form b.filter β H F (extend (rotMap V) X) ∂μ) ≤ loss (β • H) M X

theorem joint_floor (A : Type) [Fintype A] [DecidableEq A]
    (hk : (β • H₀).IsHermitian) (hd : Dominates b β H₀ F M) :
    JointFloor A b β H₀ F M := by
  let := config_ne d
  obtain ⟨μ,hμ,hu⟩ := hd
  refine ⟨μ,hμ,fun X => ?_⟩
  let G (a c : A) (V : Rotations (β • H₀)) :=
    partition β H₀ * dissipation b.filter β H₀ F (rotMap V (block X a c))
  have hi (a c) : Integrable (G a c) μ := (hu (block X a c)).1.const_mul _
  have hj (a) : Integrable (fun V => ∑ c, G a c V) μ :=
    integrable_finsetSum _ (fun c _ => hi a c)
  change Integrable (fun V => ∑ a, ∑ c, G a c V) μ ∧
    b.cd * (∫ V, ∑ a, ∑ c, G a c V ∂μ) ≤ _
  refine ⟨integrable_finsetSum _ (fun a _ => hj a),?_⟩
  rw [integral_finsetSum _ (fun a _ => hj a),Finset.mul_sum,loss_eq hk]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [integral_finsetSum _ (fun c _ => hi a c),Finset.mul_sum]
  refine Finset.sum_le_sum fun c _ => ?_
  unfold G
  rw [integral_const_mul,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hu (block X a c)).2 (mass_pos hk).le

theorem JointFloor.nonneg (hf : JointFloor A b β H₀ F M) (hk : (β • H₀).IsHermitian)
    (X : Op (A × Config d)) : 0 ≤ loss (β • H₀) M X := by
  obtain ⟨μ,_,hu⟩ := hf
  exact (mul_nonneg b.pos.le (integral_nonneg (fun _ => form_pos hk _ _ _))).trans (hu X).2

theorem cost_budget (hk : (β • H₀).IsHermitian) (h : regular b β H₀ F M)
    (hρ : State ρ) (hp : ρ.PosDef) :
    0 ≤ production (β • H₀) M ρ ∧ Integrable (cost (β • H₀) M ρ) ∧
    (∫ y, cost (β • H₀) M ρ y) ≤ production (β • H₀) M ρ := by
  have hs := (joint_floor A hk h.2.2).nonneg hk
  obtain ⟨hn,hi,he⟩ := pulse_budget hk h.1 hρ hp hs
  refine ⟨hn,hi,he.trans ?_⟩
  rw [← mul_div_assoc,div_le_iff₀ Real.pi_pos]
  nlinarith [Real.pi_gt_three]


end Barrier.Production

