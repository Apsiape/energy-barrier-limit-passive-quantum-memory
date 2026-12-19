import Barrier.NearEvolution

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

variable {z : ℂ}

def complexTerm (K : Op A) (z : ℂ) (X : Op A) (n : ℕ) :=
  (n.factorial : ℝ)⁻¹ • (z^n • ((ad K ^ n) X))

theorem cKick_series (K : Op A) (z : ℂ) (X : Op A) :
    HasSum (complexTerm K z X) (cKick K z X) := by
  have he : kick (z • K) 1 X = cKick K z X := by
    simp [kick,cKick,boltz,flow]
  rw [← he]
  apply (kick_series (z • K) 1 X).congr_fun
  intro n
  have hp : (ad (z • K) ^ n) X = z^n • ((ad K ^ n) X) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',mul_apply_eq_comp,ih,pow_succ' (ad K),mul_apply_eq_comp,
        ad_apply,ad_apply,bracket,bracket,Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_smul,
        Matrix.smul_mul,smul_smul,smul_smul,← smul_sub,pow_succ']
  simp only [kickTerm,one_smul,hp,complexTerm]

theorem complex_post (K : Alg d) (z : ℂ) (X : Alg d) (n : ℕ)
    (hc : ∀ c : ℂ, ∀ T, F (c • T) = c • F T) :
    ‖F (complexTerm K z X n)‖ = ‖F (kickTerm K ‖z‖ X n)‖ := by
  have he (R : Type) [NormedRing R] [NormedAlgebra ℝ R] (Z : R) :
      (‖z‖ • Z)^n = ‖z‖^n • (Z^n) := smul_pow _ _ _
  erw [complexTerm,kickTerm,he _ (ad K),_root_.smul_apply,map_smul,hc,map_smul,
    map_smul,norm_smul,norm_smul,norm_smul,norm_smul,norm_pow,
    Real.norm_of_nonneg (by positivity : 0 ≤ ‖z‖^n)]

theorem complex_tail (hh : Bounded b β h) (ha : 0 < a) (hf : ScaleBound b a F)
    (hc : ∀ c : ℂ, ∀ T, F (c • T) = c • F T)
    (ht : ‖z‖ * adCost b * (2*a) ≤ 1/2)
    {u : Finset S} (hs : u.card ≤ b.m₀) {X : Alg d} (hx : Localizes u X) (j : ℕ) :
    ‖F (cKick (β • energy h) z X) -
      ∑ n ∈ Finset.range j, F (complexTerm (β • energy h) z X n)‖ ≤
      2 * ((1/2:ℝ)^j * (a*‖X‖)) := by
  have he := F.hasSum (cKick_series (β • energy h) z X)
  have hg := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1/2:ℝ) < 1)).mul_right ((1/2:ℝ)^j * (a*‖X‖))
  have hu := (hasSum_nat_add_iff' j).mpr he
  have hl (n : ℕ) : ‖F (complexTerm (β • energy h) z X (n+j))‖ ≤
      (1/2:ℝ)^n * ((1/2:ℝ)^j * (a*‖X‖)) := by
    rw [complex_post _ _ _ _ hc]
    simpa only [pow_add,pow_zero,one_mul,mul_assoc] using
      post_term hh ha hf (s := ‖z‖) (by simpa using ht) (n+j) 0 u (by simpa) X hx
  apply (hu.norm_le_of_bounded hg hl).trans_eq
  norm_num

theorem complex_compare (hh : Bounded b β h) {h' : Interaction d} (hg : Bounded b β h')
    (ha : 0 < a) (hf : ScaleBound b a F) (hc : ∀ c : ℂ, ∀ T, F (c • T) = c • F T)
    (ht : ‖z‖ * adCost b * (2*a) ≤ 1/2)
    {u : Finset S} (hs : u.card ≤ b.m₀) {X : Alg d} (hx : Localizes u X)
    {j : ℕ} (he : ∀ n < j, (ad (β • energy h) ^ n) X = (ad (β • energy h') ^ n) X) :
    ‖F (cKick (β • energy h) z X - cKick (β • energy h') z X)‖ ≤
      4 * ((1/2:ℝ)^j * (a*‖X‖)) := by
  have ha' := complex_tail hh ha hf hc ht hs hx j
  have hb' := complex_tail hg ha hf hc ht hs hx j
  have hy : (∑ n ∈ Finset.range j, F (complexTerm (β • energy h) z X n)) =
      ∑ n ∈ Finset.range j, F (complexTerm (β • energy h') z X n) := by
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [complexTerm,complexTerm,he n (Finset.mem_range.mp hn)]
  rw [hy] at ha'
  rw [map_sub,← sub_sub_sub_cancel_right _ _
    (∑ n ∈ Finset.range j, F (complexTerm (β • energy h') z X n))]
  exact (norm_sub_le _ _).trans ((add_le_add ha' hb').trans_eq (by ring))

end Schatten
end Barrier

