import Barrier.KimAtoms

noncomputable section
open Matrix TwoD Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier
set_option linter.unusedSectionVars false
variable {A B S : Type} [Fintype A] [Fintype B] [Fintype S]
  [DecidableEq A] [DecidableEq B] [DecidableEq S]

open scoped ComplexConjugate
open SquareTrace
namespace Kim
variable {ρ : Op (A × S × B)}


abbrev Test (A S B : Type) [Fintype A] [Fintype S] [Fintype B]
    [DecidableEq A] [DecidableEq S] [DecidableEq B] := Op (A × S × B) →L[ℂ] ℂ

def Admissible (φ : Test A S B) :=
  ∀ L : Op (A × S), ∀ R : Op (S × B), ‖φ (onAS B L * onSB A R)‖ ≤ ‖L‖ * ‖R‖

/-- The dual formulation keeps estimates on individual linear functionals available
for the time integrals. -/
def Ordered (M : Op (A × S × B)) (c : ℝ) :=
  ∀ φ : Test A S B, Admissible φ → ‖φ M‖ ≤ c

theorem Ordered.left {M : Op (A × S × B)} {c : ℝ} (h : Ordered M c)
    {T : Op (A × S)} (ht : ‖T‖ ≤ 1) : Ordered (onAS B T * M) c := by
  intro φ hφ
  let ψ := φ.comp (ContinuousLinearMap.mul ℂ _ (onAS B T))
  apply h ψ
  intro L R
  change ‖φ (onAS B T * (onAS B L * onSB A R))‖ ≤ _
  rw [← Matrix.mul_assoc,← map_mul]
  exact (hφ _ _).trans (mul_le_mul_of_nonneg_right ((norm_mul_le _ _).trans
    (mul_le_of_le_one_left (norm_nonneg _) ht)) (norm_nonneg _))

theorem Ordered.right {M : Op (A × S × B)} {c : ℝ} (h : Ordered M c)
    {T : Op (S × B)} (ht : ‖T‖ ≤ 1) : Ordered (M * onSB A T) c := by
  intro φ hφ
  let ψ := φ.comp ((ContinuousLinearMap.mul ℂ _).flip (onSB A T))
  apply h ψ
  intro L R
  change ‖φ (onAS B L * onSB A R * onSB A T)‖ ≤ _
  rw [Matrix.mul_assoc,← map_mul]
  exact (hφ _ _).trans (mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) ht)) (norm_nonneg _))

theorem ordered_cmi (h : State ρ) (hp : ρ.PosDef) (hm : Split (QIT.mlog ρ))
    {c : ℝ} (hc : 0 ≤ c)
    (ho : ∀ z : ℂ, z.re = 0 → Ordered (mpow ρ z) (Real.exp (c*(Real.cosh z.im-1)))) :
    cmi ρ ≤ 2*c := by
  obtain ⟨hd,hb⟩ := test_analytic h
  apply strip hc hd (test_zero h hp) (test_slope h hp hm) hb _ (test_right h hp)
  intro z hz
  exact ho z hz ((trCLM _).comp (ContinuousLinearMap.mul ℂ _ (combined ρ (1-z))))
    (atom_bound h hp hz)

end Kim
end Barrier

