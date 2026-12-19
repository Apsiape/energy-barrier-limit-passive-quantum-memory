import Barrier.LocalResponse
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

theorem conditional_flag (p : Prior n) (ρ : Fin n → Op (A × B)) (h : ∀ i, State (ρ i)) :
    conditional (joinLeft (cq p ρ)) = ∑ i, p.p i * conditional (ρ i) := by
  have he : dropR (joinLeft (cq p ρ)) = cq p (fun i => dropR (ρ i)) := by
    ext ⟨i,a⟩ ⟨j,b⟩
    by_cases hi : i = j <;> simp [cq,joinLeft,dropR,hi,Finset.mul_sum]
  have hh : H (joinLeft (cq p ρ)) = H (cq p ρ) := H_relabel (cq_state p h) _
  rw [conditional,he,hh,cq_entropy p ρ h,cq_entropy p _ (fun i => (h i).left)]
  simp [conditional,mul_sub,Finset.sum_sub_distrib]

def flagOrder (n : ℕ) (A Y : Type) : (A × Fin n × Y) ≃ (Fin n × A) × Y :=
  ⟨fun x => ((x.2.1,x.1),x.2.2),fun x => (x.1.2,x.1.1,x.2),fun _ => rfl,fun _ => rfl⟩

theorem cmi_flag (p : Prior n) (ρ : Fin n → Op (A × Y × B)) (h : ∀ i, State (ρ i)) :
    ∑ i, p.p i * cmi (ρ i) ≤ cmi (joinLeft (cq p ρ)) := by
  let τ := joinLeft (cq p ρ)
  have ht : State τ := (cq_state p h).joinLeft
  have he : dropL (moveLeft τ) = joinLeft (cq p (fun i => dropL (ρ i))) := by
    ext ⟨⟨i,a⟩,x⟩ ⟨⟨j,b⟩,y⟩
    by_cases hi : i = j <;>
      simp [τ,moveLeft,moveLeftEquiv,joinLeft,cq,dropL,hi,Finset.mul_sum]
  have hh : conditional (joinLeft (moveLeft τ)) = conditional (joinLeft τ) := by
    let e : A × Fin n × Y ≃ (Fin n × A) × Y := flagOrder n A Y
    exact conditional_relabel ht.joinLeft e (Equiv.refl B)
  have hu : conditional (joinLeft τ) =
      conditional (joinLeft (cq p (fun i => joinLeft (ρ i)))) := by
    exact conditional_relabel (cq_state p fun i => (h i).joinLeft).joinLeft
      (Equiv.prodAssoc (Fin n) A Y) (Equiv.refl B)
  apply le_trans _ (cmi_move_left ht)
  rw [cmi_as_diff ht.moveLeft,he,hh,hu,conditional_flag p _ (fun i => (h i).right),
    conditional_flag p _ (fun i => (h i).joinLeft),← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun i _ => by rw [cmi_as_diff (h i),mul_sub]

end Barrier.Uniform

