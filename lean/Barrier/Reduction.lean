import Barrier.Optimize
import Barrier.Measurement

noncomputable section
open Matrix TwoD
namespace Barrier

/-- It suffices to construct the common record with the density estimate.
The private and coherent information clauses then follow for that same dilation. -/
theorem theoremA_of_record
    (record : ∀ (m : Micro) (b : Bath), ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      AtWait m b fun S E _ _ _ _ L T _ V =>
        ∃ P : POVM E, ∀ (R : Type) [Fintype R] [DecidableEq R] (ρ : Op (R × S)),
          State ρ → cmi (observe P (output V ρ)) / ((L : ℝ)^m.D) ≤
            C * rate m.D c (clock T)) :
    TheoremA_statement := by
  intro m b
  obtain ⟨c,C,hc,hC,hrec⟩ := record m b
  refine ⟨c,C,hc,hC,?_⟩
  intro L hL Vtx _ _ periodic loc d h hl F gen P hp T ht E _ _ V hv
  obtain ⟨P',hP'⟩ := hrec L hL Vtx periodic loc d h hl F gen P hp T ht E V hv
  exact uniform_of_record hv.1 (by positivity) P' hP'

/-- The only quantitative input needed here is (12) for all finite states and all k. -/
theorem theoremD_of_blocks
    (blocks : ∃ C : ℝ, 0 < C ∧
      ∀ (A S B : Type) [Fintype A] [Fintype S] [Fintype B]
        [DecidableEq A] [DecidableEq S] [DecidableEq B]
        (ρ : Op (A × S × B)), State ρ → CostAt C ρ) :
    TheoremD_statement := by
  obtain ⟨C,hc,hb⟩ := blocks
  refine ⟨C,2*(1+C),hc,by positivity,?_⟩
  intro A S B _ _ _ _ _ _ ρ h
  have h1 := hb A S B ρ h
  exact ⟨h1,h1.optimized hc h⟩

end Barrier
