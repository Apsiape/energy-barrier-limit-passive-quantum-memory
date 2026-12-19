import Barrier.SeparateScores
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

theorem one_povm {V : Matrix (S × E) S ℂ} (hv : Vᴴ * V = 1)
    [Nonempty (Inputs S)] {c : ℝ}
    (hl : ∀ x : Inputs S, ∃ P : POVM E, score V P x < c) :
    ∃ P : POVM E, ∀ x : Inputs S, score V P x ≤ c := by
  let : CompactSpace (Inputs S) := isCompact_iff_compactSpace.mp compact_pure
  obtain ⟨n,p,m,hp⟩ := compact_choice (score V) (score_cont hv) (two_scores hv) hl
  refine ⟨(draw p m).pack,fun x => ?_⟩
  exact (lottery p m (x.property.1.extend_iso hv)).trans_le (hp x)

def singleton (E : Type) [Fintype E] [DecidableEq E] : POVM E where
  count := 1
  effect _ := 1
  pos _ := (zero_le_one : (0 : Op E) ≤ 1).posSemidef
  complete := by simp

/-- Uniform choice on the given dilation. The hypothesis only uses pure inputs
with a reference the size of the system. -/
theorem choice {V : Matrix (S × E) S ℂ} (hv : Vᴴ * V = 1)
    {c b : ℝ} (hc : c < b)
    (h : ∀ ρ : Op (S × S), Pure ρ → Recorded (leftTwo (output V ρ)) c) :
    ∃ P : POVM E, ∀ (A : Type) [Fintype A] [DecidableEq A] (ρ : Op (A × S)),
      State ρ → cmi (observe P (output V ρ)) ≤ b := by
  by_cases hn : Nonempty (Inputs S)
  · have hl (x : Inputs S) : ∃ P, score V P x < b := by
      obtain ⟨P,hp⟩ := record_measure hv x.property (h _ x.property)
      exact ⟨P,hp.trans_lt hc⟩
    obtain ⟨P,hp⟩ := one_povm hv hl
    exact ⟨P,fun _ _ _ _ hρ => (dominates hv hρ P).trans (hp ⟨_,represents hρ.right⟩)⟩
  · exact ⟨singleton E,fun _ _ _ _ hρ =>
      False.elim (hn ⟨⟨_,represents hρ.right⟩⟩)⟩

theorem double {V : Matrix (S × E) S ℂ} (hv : Vᴴ * V = 1) {c : ℝ} (hc : 0 < c)
    (h : ∀ ρ : Op (S × S), Pure ρ → Recorded (leftTwo (output V ρ)) c) :
    ∃ P : POVM E, ∀ (A : Type) [Fintype A] [DecidableEq A] (ρ : Op (A × S)),
      State ρ → cmi (observe P (output V ρ)) ≤ 2*c :=
  choice hv (by linarith : c < 2*c) h

end Barrier.Uniform

