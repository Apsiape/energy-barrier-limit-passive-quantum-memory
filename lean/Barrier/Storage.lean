import Barrier.Cutoff

noncomputable section
open Matrix TwoD
namespace Barrier

variable {S E : Type} [Fintype S] [Fintype E] [DecidableEq S] [DecidableEq E]

/-- A common finite measurement at a specified absolute information budget. -/
def CeilingAt (V : Matrix (S × E) S ℂ) (y : ℝ) : Prop :=
  ∃ Z : POVM E, ∀ (R : Type) [Fintype R] [DecidableEq R] (ρ : Op (R × S)),
    State ρ → cmi (observe Z (output V ρ)) ≤ y

/-- The format of the conclusions of the two one-use lemmas in §17. -/
def RequiresInfo (V : Matrix (S × E) S ℂ) (x : ℝ) : Prop :=
  ∀ y : ℝ, CeilingAt V y → x ≤ y

theorem UniformBound.ceiling {V : Matrix (S × E) S ℂ} {N b : ℝ}
    (h : UniformBound V N b) (hn : 0 < N) : CeilingAt V (b*N) := by
  obtain ⟨Z,hZ⟩ := h.1
  exact ⟨Z,fun R _ _ ρ hs => (div_le_iff₀ hn).mp (hZ R ρ hs)⟩

def HighRecords : Prop :=
  ∀ (m : Micro) (b : Bath), ∃ (K : ℝ) (h₀ : ℕ), 0 < K ∧
    AtWait m b fun _ _ _ _ _ _ L T _ V => 3 ≤ m.D →
    ∀ h : ℕ, h₀ ≤ h → L ≤ h → K * scale m.D h < clock T →
      CeilingAt V (K / (h : ℝ)^4)

def SecretLower : Prop :=
  ∃ a : ℝ, 0 < a ∧ ∀ (S E : Type) [Fintype S] [DecidableEq S] [Fintype E] [DecidableEq E]
    (P : SuperC S) (V : Matrix (S × E) S ℂ), IsDilation P V →
      ∀ k : ℕ, 1 ≤ k → SecretTest P V k → RequiresInfo V (a*k)

def BellLower : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ a : ℝ, 0 < a ∧
    ∀ (S E : Type) [Fintype S] [DecidableEq S] [Fintype E] [DecidableEq E]
    (P : SuperC S) (V : Matrix (S × E) S ℂ), IsDilation P V →
      ∀ k : ℕ, 1 ≤ k → BellTest P k δ → RequiresInfo V (a*k)

/-- Combine §17 with A and the no-reserve case of the common record estimate in §16. -/
theorem theoremB_of_records (ha : TheoremA_statement) (hr : HighRecords)
    (hs : SecretLower) (hb : BellLower) : TheoremB_statement := by
  intro m b
  obtain ⟨c,C,hc,hC,hd⟩ := ha m b
  obtain ⟨K,h₀,hK,hrec⟩ := hr m b
  have common (a : ℝ) (hp : 0 < a) :
      ∃ M : ℝ, 0 < M ∧ AtWait m b fun _ _ _ _ _ _ L T _ V =>
        ∀ k : ℕ, 1 ≤ k → RequiresInfo V (a*k) → Cutoff m.D L k T c M := by
    obtain ⟨M,hM,hcut⟩ := cutoff_of_estimates m.D h₀ m.high hp hc hC hK
    refine ⟨M,hM,?_⟩
    intro L hl Vtx _ _ periodic loc d H hloc F gen P hP T ht E _ _ V hv k hk hneed
    have hu := hd L hl Vtx periodic loc d H hloc F gen P hP T ht E V hv
    have hx := hrec L hl Vtx periodic loc d H hloc F gen P hP T ht E V hv
    apply hcut L k T hl hk ht
    · have he := hneed _ (UniformBound.ceiling hu (by positivity))
      convert he using 1
      ring
    · exact fun hD h h0 hL hgt => hneed _ (hx hD h h0 hL hgt)
  refine ⟨c,hc,?_,?_⟩
  · obtain ⟨a,hp,hsecret⟩ := hs
    obtain ⟨M,hM,hcut⟩ := common a hp
    refine ⟨M,hM,?_⟩
    intro L hl Vtx _ _ periodic loc d H hloc F gen P hP T ht E _ _ V hv k hk htest
    exact hcut L hl Vtx periodic loc d H hloc F gen P hP T ht E V hv k hk
      (hsecret _ _ _ _ hv k hk htest)
  · intro δ hδ
    obtain ⟨a,hp,hbell⟩ := hb δ hδ
    obtain ⟨M,hM,hcut⟩ := common a hp
    refine ⟨M,hM,?_⟩
    intro L hl Vtx _ _ periodic loc d H hloc F gen P hP T ht E _ _ V hv k hk htest
    exact hcut L hl Vtx periodic loc d H hloc F gen P hP T ht E V hv k hk
      (hbell _ _ _ _ hv k hk htest)

end Barrier
