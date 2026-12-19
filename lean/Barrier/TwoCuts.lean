import Barrier.CutChain

noncomputable section
open Matrix TwoD Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier
set_option linter.unusedSectionVars false
variable {A B S : Type} [Fintype A] [Fintype B] [Fintype S]
  [DecidableEq A] [DecidableEq B] [DecidableEq S]

open Filter Topology SquareTrace
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

variable {C D E F : Type} [Fintype C] [Fintype D] [Fintype E] [Fintype F]
  [DecidableEq C] [DecidableEq D] [DecidableEq E] [DecidableEq F]


variable {R U : Type} [Fintype R] [Fintype U] [DecidableEq R] [DecidableEq U]

/-- R is the first ring. The missing factor R′ is traced out. -/
def firstCutEquiv (A R B : Type) :
    R × (A × A) × R × B ≃ A × (R × A × R) × B :=
  ⟨fun x => (x.2.1.1,(x.2.2.1,x.2.1.2,x.1),x.2.2.2),
   fun x => (x.2.1.2.2,(x.1,x.2.1.2.1),x.2.1.1,x.2.2),fun _ => rfl,fun _ => rfl⟩

def firstCut (ψ : Op (A × (R × A × R) × B)) : Op ((A × A) × R × B) :=
  dropL (ψ.submatrix (firstCutEquiv A R B) (firstCutEquiv A R B))

theorem State.firstCut {ψ : Op (A × (R × A × R) × B)} (h : State ψ) :
    State (Barrier.firstCut ψ) := (h.relabel _).right

theorem ends_firstCut (ψ : Op (A × (R × A × R) × B)) :
    ends (thinLeft (firstCut ψ)) = ends ψ := by
  ext i j
  simp [ends,thinLeft,regroup,firstCut,firstCutEquiv,dropL,Fintype.sum_prod_type]

def recordSize (A R S : Type) [Fintype A] [Fintype R] [Fintype S] : ℝ :=
  1 + Real.log (Fintype.card (A × R × S))

/-- One record works for both cuts of one and the same purification.
The right register U may in particular be the doubled exterior. -/
theorem two_cut_record :
    ∃ K : ℝ, 0 < K ∧ ∀ (A R S U B : Type)
      [Fintype A] [Fintype R] [Fintype S] [Fintype U] [Fintype B]
      [DecidableEq A] [DecidableEq R] [DecidableEq S] [DecidableEq U] [DecidableEq B]
      (ψ : Op (A × (R × A × R) × S × U × B)), Pure ψ →
      ∃ P : POVM B, cmi (observe P (ends (ends ψ))) ≤ K * recordSize A R S *
        (cmi (firstCut ψ) ^ (1/9 : ℝ) + cmi (amsu ψ) ^ (1/8 : ℝ)) := by
  obtain ⟨C,hc,hd⟩ := cost_ninth
  obtain ⟨D,hd',he⟩ := TheoremE
  refine ⟨max (2*C) (2*D),by positivity,?_⟩
  intro A R S U B _ _ _ _ _ _ _ _ _ _ ψ h
  obtain ⟨y,⟨⟨P,rfl⟩,_⟩,hy⟩ := he A _ S U B ψ h
  refine ⟨P,hy.trans ?_⟩
  have ht := h.1.firstCut
  have hz := hd A R _ _ ht.thinLeft
  rw [ends_firstCut] at hz
  have := h.1.left.inhabited
  have := h.1.right.left.left.inhabited
  have := h.1.right.right.left.inhabited
  have ha := logDim_nonneg A
  have hr := logDim_nonneg R
  have hs := logDim_nonneg S
  have h₁ : 1 + Real.log (Fintype.card A) + Real.log (Fintype.card R) ≤ recordSize A R S := by
    simp only [recordSize,logDim_prod]
    linarith
  have h₂ : 1 + Real.log (Fintype.card (A × (R × A × R) × S)) ≤ 2 * recordSize A R S := by
    simp only [recordSize,logDim_prod]
    linarith
  have hp : 0 ≤ recordSize A R S := by linarith
  have hx := ht.cmi_nonneg
  have hu := h.1.amsu_state.cmi_nonneg
  rw [mul_add (max _ _ * _)]
  apply add_le_add
  · apply (mul_le_mul_of_nonneg_left hz (by norm_num : (0:ℝ) ≤ 2)).trans
    rw [← mul_assoc,← mul_assoc]
    exact mul_le_mul
      (mul_le_mul (le_max_left _ _) h₁ (by positivity) (by positivity))
      (Real.rpow_le_rpow ht.thinLeft.cmi_nonneg (cmi_thin_left ht) (by norm_num))
      (Real.rpow_nonneg ht.thinLeft.cmi_nonneg _) (by positivity)
  · apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply (mul_le_mul_of_nonneg_left h₂ hd'.le).trans
    rw [← mul_assoc,mul_comm D]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) hp

end Barrier

