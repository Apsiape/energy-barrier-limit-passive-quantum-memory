import Barrier.FixedInput
noncomputable section
open Matrix Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
open TwoD TwoD.B
namespace Barrier.Uniform
open Assembly
set_option linter.unusedSectionVars false
variable {A B E F Y Z I : Type} [Fintype A] [Fintype B] [Fintype E] [Fintype F]
  [Fintype Y] [Fintype Z] [Fintype I] [DecidableEq A] [DecidableEq B] [DecidableEq E]
  [DecidableEq F] [DecidableEq Y] [DecidableEq Z] [DecidableEq I]



variable {C D S : Type} [Fintype C] [Fintype D] [Fintype S] [DecidableEq C] [DecidableEq D] [DecidableEq S]

variable {n : ℕ}

theorem extend_flag (p : Prior n) (g : Op B →ₗ[ℂ] Op C)
    (ρ : Fin n → Op (A × B)) :
    extend g (joinLeft (cq p ρ)) = joinLeft (cq p (fun i => extend g (ρ i))) := by
  ext ⟨⟨i,a⟩,x⟩ ⟨⟨j,b⟩,y⟩
  have he : block (joinLeft (cq p ρ)) (i,a) (j,b) =
      if i = j then (p.p i : ℂ) • block (ρ i) a b else 0 := by
    ext u v
    by_cases hij : i = j <;> simp [block,joinLeft,cq,hij]
  change g (block (joinLeft (cq p ρ)) (i,a) (j,b)) x y =
    if i = j then (p.p i : ℂ) * g (block (ρ i) a b) x y else 0
  rw [he]
  split <;> simp

theorem flag_score {V : Matrix (S × E) S ℂ} (hv : Vᴴ * V = 1)
    (p : Prior n) (ρ : Fin n → Inputs S) :
    ∃ σ : Inputs S, ∀ P : POVM E, ∑ i, p.p i * score V P (ρ i) ≤ score V P σ := by
  let τ := joinLeft (cq p (fun i => (ρ i).val))
  have ht : State τ := (cq_state p (fun i => (ρ i).property.1)).joinLeft
  refine ⟨⟨representative (dropL τ),represents ht.right⟩,fun P => ?_⟩
  apply le_trans _ (dominates hv ht P)
  have hs (i) : State (observe P (output V (ρ i).val)) :=
    ((ρ i).property.1.extend_iso hv).observed P
  have hc := cmi_flag p _ hs
  unfold score
  simp only [response_eq] at hc ⊢
  unfold τ
  rw [extend_flag]
  exact hc

theorem two_scores {V : Matrix (S × E) S ℂ} (hv : Vᴴ * V = 1)
    (x y : Inputs S) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b = 1) :
    ∃ z : Inputs S, ∀ P, a * score V P x + b * score V P y ≤ score V P z := by
  let p : Prior 2 :=
    ⟨![a,b],by intro i; fin_cases i <;> simp [ha,hb],by simp [Fin.sum_univ_two,hab]⟩
  obtain ⟨z,hz⟩ := flag_score hv p ![x,y]
  exact ⟨z,fun P => by simpa [Fin.sum_univ_two,p] using hz P⟩

end Barrier.Uniform

