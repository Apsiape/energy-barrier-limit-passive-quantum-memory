import Barrier.PostIterate

noncomputable section
open Matrix TwoD Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier
set_option linter.unusedSectionVars false
variable {A B S : Type} [Fintype A] [Fintype B] [Fintype S]
  [DecidableEq A] [DecidableEq B] [DecidableEq S]


open SquareTrace
namespace Schatten
variable {p q : ℝ} {X Y : Op A}

open TwoD.B
variable {d : Sites S} {P : Finset S}
variable {b : Bounds} {β : ℝ} {h : Interaction d} {s : ℝ}

open NormedSpace
variable {F : Super (Config d)} {a : ℝ}


theorem choose_bound (n k : ℕ) :
    ((n+k).factorial : ℝ) ≤ 2^(n+k) * (n.factorial : ℝ) * (k.factorial : ℝ) := by
  have he := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right n k)
  rw [Nat.add_sub_cancel_left] at he
  exact_mod_cast he.ge.trans (Nat.mul_le_mul_right k.factorial
    (Nat.mul_le_mul_right n.factorial (Nat.choose_le_two_pow _ _)))

theorem post_term (hh : Bounded b β h) (ha : 0 < a) (hf : ScaleBound b a F)
    (ht : |s| * adCost b * (2*a) ≤ 1/2)
    (n k : ℕ) (u : Finset S) (hs : u.card ≤ (k+1)*b.m₀)
    (X : Alg d) (hx : Localizes u X) :
    ‖F (kickTerm (β • energy h) s X n)‖ ≤
      (1/2:ℝ)^n * ((2*a)^k * a * ‖X‖) := by
  have hp := adCost_pos b
  have he (R : Type) [NormedRing R] [NormedAlgebra ℝ R] (Z : R) :
      (s • Z)^n = s^n • (Z^n) := smul_pow _ _ _
  erw [kickTerm,he _ (ad (β • energy h)),_root_.smul_apply,map_smul,map_smul,
    norm_smul,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_nonneg (by positivity),
    Real.norm_eq_abs,abs_pow]
  have hn : 0 < (n.factorial : ℝ) := by positivity
  have hk : 0 < (k.factorial : ℝ) := by positivity
  apply le_of_mul_le_mul_left _ hk
  rw [mul_left_comm,mul_left_comm (k.factorial:ℝ)]
  calc
    _ ≤ (n.factorial:ℝ)⁻¹ * (|s|^n *
        (adCost b ^ n * ((n+k).factorial : ℝ) * a^(n+k+1) * ‖X‖)) := by
      gcongr ?_ * (?_ * ?_)
      exact post_iterate hh ha hf n k u hs X hx
    _ ≤ (n.factorial:ℝ)⁻¹ * (|s|^n *
        (adCost b ^ n * (2^(n+k) * (n.factorial : ℝ) * (k.factorial : ℝ)) *
         a^(n+k+1) * ‖X‖)) := by
      gcongr
      exact choose_bound n k
    _ = (k.factorial:ℝ) * ((|s| * adCost b * (2*a))^n * ((2*a)^k * a * ‖X‖)) := by
      field_simp
      simp only [pow_add,mul_pow,pow_one]
      ring
    _ ≤ _ := by gcongr

def evolve (K : Op A) (s : ℝ) : Super A := exp (s • ad K)
theorem evolve_eq (K : Op A) (s : ℝ) (X : Op A) : evolve K s X = kick K s X :=
  (kick_exp _ _ _).symm

theorem post_bound (hh : Bounded b β h) (ha : 0 < a) (hf : ScaleBound b a F)
    (ht : |s| * adCost b * (2*a) ≤ 1/2) :
    ScaleBound b (2*a) (F.comp (evolve (β • energy h) s)) := by
  intro k u hs X hx
  rw [ContinuousLinearMap.comp_apply,evolve_eq]
  have hsum := F.hasSum (kick_series (β • energy h) s X)
  have hg := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1/2:ℝ) < 1)).mul_right ((2*a)^k * a * ‖X‖)
  apply (hsum.norm_le_of_bounded hg (fun n => post_term hh ha hf ht n k u hs X hx)).trans_eq
  rw [pow_succ]
  ring

end Schatten
end Barrier

