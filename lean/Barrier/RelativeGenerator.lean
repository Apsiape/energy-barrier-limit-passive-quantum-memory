import Barrier.Detached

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
variable {U : Finset S} {j : ℕ}


def relativeGen (K D E : Op A) (x : ℝ) (V : Op A) :=
  kick K x (V - kick D (-x) (kick E x V))

theorem kick_undo (K X : Op A) (x : ℝ) : kick K (-x) (kick K x X) = X := by
  rw [kick,kick,neg_neg,← Matrix.mul_assoc,← Matrix.mul_assoc,boltz_cancel,
    Matrix.one_mul,Matrix.mul_assoc,boltz_cancel,Matrix.mul_one]

theorem relative_deriv (K D E L : Op A) (he : K-D = L-E) (x : ℝ) :
    HasDerivAt (relative K D E L)
      (relativeGen K D E x (K-D) * relative K D E L x) x := by
  have hd := (ratioFlow_deriv K D x).mul (ratioFlow_deriv E L x)
  have hc : ∀ X, kick K x (kick D (-x) X) * ratioFlow K D x = ratioFlow K D x * X := by
    intro X
    rw [kick,kick,ratioFlow,neg_neg]
    have hy : boltz (-x) D * boltz x D = 1 := by simpa using boltz_cancel (-x) D
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (boltz x K) (boltz (-x) K),boltz_cancel,Matrix.one_mul,
      hy,Matrix.mul_one]
  have ht : kick E x (E-L) = -kick E x (K-D) := by
    rw [he,kick,kick,← neg_sub L E,Matrix.mul_neg,Matrix.neg_mul]
  convert! hd using 1
  rw [relativeGen,relative,show ∀ X Y, kick K x (X-Y) = kick K x X - kick K x Y by
    intro X Y; rw [kick,kick,kick,Matrix.mul_sub,Matrix.sub_mul],
    Matrix.sub_mul,← Matrix.mul_assoc,← Matrix.mul_assoc,hc,ht,
    Matrix.neg_mul,Matrix.mul_neg,sub_eq_add_neg,Matrix.mul_assoc (ratioFlow K D x)]

theorem gen_post (K D E : Op A) (x : ℝ) (V : Op A) :
    relativeGen K D E x V =
      (evolve K x).comp (evolve D (-x)) (kick D x V - kick E x V) := by
  rw [relativeGen,ContinuousLinearMap.comp_apply,map_sub,evolve_eq,evolve_eq,
    kick_undo,evolve_eq]

theorem gen_local (hh : Bounded b β h) (l : Layers h P U j)
    (ht : |s| * adCost b * 8 ≤ 1/2)
    {u : Finset S} (hs : u.card ≤ b.m₀) (hu : u ⊆ l.layer 0)
    {X : Alg d} (hx : Localizes u X) :
    ‖relativeGen (β • energy h) (cutK h β P) (cutK (internal h U) β P) s X‖ ≤
      16 * (1/2:ℝ)^j * ‖X‖ := by
  have hc := detached_bound hh P
  have hd := internal_bound hc U
  have ht' : 0 ≤ |s| * adCost b := mul_nonneg (abs_nonneg _) (adCost_pos _).le
  have hs0 : ScaleBound b 1 (ContinuousLinearMap.id ℝ (Alg d)) := by
    intro k t _ V _
    simp
  have hs1 : ScaleBound b 2 (evolve (β • energy h) s) := by
    simpa using post_bound hh zero_lt_one hs0
      (show |s| * adCost b * (2*1) ≤ 1/2 by linarith)
  have hs2 := post_bound hc (by norm_num) hs1
    (show |-s| * adCost b * (2*2) ≤ 1/2 by rw [abs_neg]; linarith)
  have he := post_compare hc hd (by norm_num) hs2 (s := s) (by linarith)
    hs hx (j := j) (fun n hn => layer_iterate l β n 0 (by omega) hu X hx)
  rw [detached_eq,← inside,detached_inside] at he
  rw [gen_post]
  exact he.trans_eq (by ring)

end Schatten
end Barrier

