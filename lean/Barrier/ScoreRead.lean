import Barrier.ScoreExtension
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

theorem empty_score (A B : Type) [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] :
    contribution (0 : Op (A × B)) = 0 := by
  have h : (0 : Op (A × B)).PosSemidef := Matrix.PosSemidef.zero
  simpa using contribution_smul h (0:ℝ)

theorem read_record {ψ : Op (A × B × E)} (hp : Pure ψ)
    {c : ℝ} (hr : Recorded (leftTwo ψ) c) : ∃ P : POVM E, cmi (observe P ψ) ≤ c := by
  obtain ⟨Y,i,j,σ,hs,he,hd,hc⟩ := hr
  have hw : Pure (joinLeft ψ) := hp.relabel _
  have hv : ∑ z, sectionAt σ z = dropR (joinLeft ψ) := (sections_sum σ).trans he
  obtain ⟨P,e,h₁,h₀⟩ := mixed_on_purifier hw (section_pos hs) hv
  refine ⟨P,le_trans (le_of_eq ?_) hc⟩
  rw [measured_sum hp.1,extension_sum hs hd,← e.symm.sum_comp,Fintype.sum_option]
  have hz : branch ψ (P.effect (e.symm none)) = 0 := h₀
  rw [hz,empty_score,zero_add]
  exact Finset.sum_congr rfl fun z _ => congrArg contribution (h₁ z)

theorem pure_output {V : Matrix (S × E) S ℂ} (hv : Vᴴ * V = 1)
    {ρ : Op (A × S)} (h : Pure ρ) : Pure (output V ρ) := by
  unfold output
  rw [extend_iso]
  refine ⟨h.1.iso (withReference A hv),?_⟩
  obtain ⟨v,he⟩ := h.2
  let W := (1 : Op A) ⊗ₖ V
  exact ⟨W *ᵥ v,by rw [he,mul_vecMulVec,vecMulVec_mul,star_mulVec]⟩

theorem record_measure {V : Matrix (S × E) S ℂ} (hv : Vᴴ * V = 1)
    {ρ : Op (A × S)} (h : Pure ρ) {c : ℝ} (hr : Recorded (leftTwo (output V ρ)) c) :
    ∃ P : POVM E, cmi (observe P (output V ρ)) ≤ c :=
  read_record (pure_output hv h) hr

end Barrier.Uniform

