import Barrier.PostSeries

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


theorem post_tail (hh : Bounded b β h) (ha : 0 < a) (hf : ScaleBound b a F)
    (ht : |s| * adCost b * (2*a) ≤ 1/2)
    {u : Finset S} (hs : u.card ≤ b.m₀) {X : Alg d} (hx : Localizes u X) (j : ℕ) :
    ‖F (kick (β • energy h) s X) -
      ∑ n ∈ Finset.range j, F (kickTerm (β • energy h) s X n)‖ ≤
      2 * ((1/2:ℝ)^j * (a*‖X‖)) := by
  have he := F.hasSum (kick_series (β • energy h) s X)
  have hg := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1/2:ℝ) < 1)).mul_right ((1/2:ℝ)^j * (a*‖X‖))
  have hu := (hasSum_nat_add_iff' j).mpr he
  have hl (n : ℕ) : ‖F (kickTerm (β • energy h) s X (n+j))‖ ≤
      (1/2:ℝ)^n * ((1/2:ℝ)^j * (a*‖X‖)) := by
    simpa only [pow_add,pow_zero,one_mul,mul_assoc] using
      post_term hh ha hf ht (n+j) 0 u (by simpa) X hx
  apply (hu.norm_le_of_bounded hg hl).trans_eq
  norm_num

theorem post_compare (hh : Bounded b β h) {h' : Interaction d} (hg : Bounded b β h')
    (ha : 0 < a) (hf : ScaleBound b a F) (ht : |s| * adCost b * (2*a) ≤ 1/2)
    {u : Finset S} (hs : u.card ≤ b.m₀) {X : Alg d} (hx : Localizes u X)
    {j : ℕ} (he : ∀ n < j, (ad (β • energy h) ^ n) X = (ad (β • energy h') ^ n) X) :
    ‖F (kick (β • energy h) s X - kick (β • energy h') s X)‖ ≤
      4 * ((1/2:ℝ)^j * (a*‖X‖)) := by
  have ha' := post_tail hh ha hf ht hs hx j
  have hb' := post_tail hg ha hf ht hs hx j
  have hy : (∑ n ∈ Finset.range j, F (kickTerm (β • energy h) s X n)) =
      ∑ n ∈ Finset.range j, F (kickTerm (β • energy h') s X n) := by
    refine Finset.sum_congr rfl fun n hn => ?_
    have hc (R : Type) [NormedRing R] [NormedAlgebra ℝ R] (Z : R) :
        (s • Z)^n = s^n • (Z^n) := smul_pow _ _ _
    erw [kickTerm,kickTerm,hc _ (ad (β • energy h)),hc _ (ad (β • energy h')),
      _root_.smul_apply,_root_.smul_apply,he n (Finset.mem_range.mp hn)]
  rw [hy] at ha'
  rw [map_sub,← sub_sub_sub_cancel_right _ _
    (∑ n ∈ Finset.range j, F (kickTerm (β • energy h') s X n))]
  exact (norm_sub_le _ _).trans ((add_le_add ha' hb').trans_eq (by ring))

end Schatten
end Barrier

