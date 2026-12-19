import Barrier.SiteBounds

noncomputable section
open Matrix TwoD Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier
set_option linter.unusedSectionVars false
variable {A B S : Type} [Fintype A] [Fintype B] [Fintype S]
  [DecidableEq A] [DecidableEq B] [DecidableEq S]


open NormedSpace

variable {d : Sites S} {h : Interaction d} {b : Bounds} {β : ℝ}

theorem local_iterate (hh : Bounded b β h) {s : Finset S} (hs : s.card ≤ b.m₀)
    {X : Alg d} (hx : Localizes s X) (n : ℕ) :
    ‖(ad (β • energy h) ^ n) X‖ ≤ adCost b ^ n * (n.factorial : ℝ) * ‖X‖ := by
  simpa using iterate_bound hh n 0 s (by simpa using hs) X hx

def kickTerm (K : Op A) (x : ℝ) (X : Op A) (n : ℕ) :=
  (n.factorial : ℝ)⁻¹ • (((x • ad K)^n) X)

theorem kick_series (K : Op A) (x : ℝ) (X : Op A) :
    HasSum (kickTerm K x X) (kick K x X) := by
  rw [kick_exp]
  exact exp_applied _ _

def kickRadius (b : Bounds) (q : ℝ) := Real.exp (-q) / adCost b

theorem kickRadius_pos (b : Bounds) (q : ℝ) : 0 < kickRadius b q :=
  div_pos (Real.exp_pos _) (adCost_pos b)

theorem kick_term_bound (hh : Bounded b β h) {s : Finset S} (hs : s.card ≤ b.m₀)
    {X : Alg d} (hx : Localizes s X) {q x : ℝ} (ht : |x| ≤ kickRadius b q)
    (n : ℕ) :
    ‖kickTerm (β • energy h) x X n‖ ≤ Real.exp (-q)^n * ‖X‖ := by
  have ha := (le_div_iff₀ (adCost_pos b)).mp ht
  have hp := adCost_pos b
  have he (R : Type) [NormedRing R] [NormedAlgebra ℝ R] (Z : R) :
      (x • Z)^n = x^n • (Z^n) := smul_pow _ _ _
  erw [kickTerm,he _ (ad (β • energy h)),_root_.smul_apply,norm_smul,norm_smul,
    Real.norm_eq_abs,abs_inv,abs_of_nonneg (by positivity),Real.norm_eq_abs,abs_pow]
  calc
    _ ≤ (n.factorial : ℝ)⁻¹ * (|x|^n * (adCost b ^ n * (n.factorial:ℝ) * ‖X‖)) := by
      gcongr
      exact local_iterate hh hs hx n
    _ = (|x| * adCost b)^n * ‖X‖ := by
      have hn : (n.factorial : ℝ) ≠ 0 := by positivity
      rw [mul_pow]
      field_simp
    _ ≤ _ := by gcongr

theorem kick_tail (hh : Bounded b β h) {s : Finset S} (hs : s.card ≤ b.m₀)
    {X : Alg d} (hx : Localizes s X) {q x : ℝ} (hq : 0 < q) (ht : |x| ≤ kickRadius b q)
    (j : ℕ) :
    Summable (fun n => ‖kickTerm (β • energy h) x X (j+n)‖) ∧
    (∑' n, ‖kickTerm (β • energy h) x X (j+n)‖) ≤
      (1-Real.exp (-q))⁻¹ * Real.exp (-q*j) * ‖X‖ := by
  have hg := ((hasSum_geometric_of_lt_one (Real.exp_pos (-q)).le
    (Real.exp_lt_one_iff.mpr (by linarith : -q < 0))).mul_right
      (Real.exp (-q*j))).mul_right ‖X‖
  have hl (n : ℕ) : ‖kickTerm (β • energy h) x X (j+n)‖ ≤
      Real.exp (-q)^n * Real.exp (-q*j) * ‖X‖ := by
    rw [mul_comm (-q),Real.exp_nat_mul,← pow_add,add_comm n]
    exact kick_term_bound hh hs hx ht _
  have hu := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hl hg.summable
  exact ⟨hu,(hu.tsum_le_tsum hl hg.summable).trans_eq hg.tsum_eq⟩

end Barrier

