import Barrier.UniformChoice

noncomputable section
open Matrix TwoD Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier
set_option linter.unusedSectionVars false
variable {A B S : Type} [Fintype A] [Fintype B] [Fintype S]
  [DecidableEq A] [DecidableEq B] [DecidableEq S]

open TwoD.B Schatten
namespace Ancilla
variable {d : Sites S} {P Q : Finset S} {h : Interaction d}
variable {μ : Micro} {L : ℕ} {periodic : Bool} {loc : S → Point μ L}
variable [Nonempty A]


open Shell Shell.Register Shell.Plane Assembly
variable {ρ : Op (A × Config d)} {p : ℝ}

open Grid.Layout
variable {E : Type} [Fintype E] [DecidableEq E] {P : SuperC (Config d)}
  {V : Matrix (Config d × E) (Config d) ℂ} {n : ℕ} {C₀ c₀ Y ε b : ℝ}

/-- A state with small short-power tests which can still reach the joint output.
The remaining channel may depend on the input. -/
def Produced (F : Tests d) (K : Alg d) (p y : ℝ) (P : SuperC (Config d)) :=
  ∀ ρ : Op (Config d × Config d), Pure ρ →
    ∃ η : Op (Config d × Config d), State η ∧ jointTests p F K η ≤ y ∧
      ∃ U : Channel (Config d) (Config d), extend U.act η = extend P ρ

theorem output_eq (hv : IsDilation P V) (ρ : Op (A × Config d)) :
    leftTwo (output V ρ) = extend P ρ := by
  ext ⟨i,a⟩ ⟨j,b⟩
  exact congrArg (fun X => X a b) (hv.2 (block ρ i j))

/-- The local-to-global implication with the error and reserve still explicit. -/
theorem at_scale (e : Static.Estimate (budget μ) C₀ c₀ n)
    (hw : 0 < width c₀ (2+n)) (hs : 300*width c₀ (2+n) ≤ n)
    (hp : 0 < exponent (budget μ) C₀ c₀ (2+n))
    (hL : 0 < L) (hl : LocalBounds μ L periodic loc h) (F : Tests d)
    (hv : IsDilation P V) (he : 0 < ε) (hy : 0 ≤ Y)
    (ht : Produced F (μ.β • energy h) (exponent (budget μ) C₀ c₀ (2+n)) ((L:ℝ)^μ.D * Y) P)
    (hb : (L:ℝ)^μ.D * density (budget μ) L n C₀ c₀ Y ε < b) : CeilingAt V b := by
  apply Uniform.choice hv.1 hb
  intro ρ hρ
  obtain ⟨η,hη,ht',U,hu⟩ := ht ρ hρ
  let : Nonempty (Config d) := hρ.1.left.inhabited
  have hc := joint_record e hw hs hp hL hl F hη he hy ht'
  rw [output_eq hv,← hu]
  exact Uniform.pass_record U hc

end Ancilla
end Barrier

