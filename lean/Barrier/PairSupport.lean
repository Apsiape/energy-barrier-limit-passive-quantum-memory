import Barrier.PairWord

noncomputable section
open Matrix TwoD Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier
set_option linter.unusedSectionVars false
variable {A B S : Type} [Fintype A] [Fintype B] [Fintype S]
  [DecidableEq A] [DecidableEq B] [DecidableEq S]

open Filter Topology SquareTrace
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

variable {m n : ℕ} {τ : Op (Registers A B m)} {η : Op (A × B)}

theorem trace_site (τ : Op (Registers A B m)) (i : Fin m) (T : Op (A × B)) :
    trace (τ * siteTest i T) = trace (matchedPair τ i * T) := by
  have h (x : Registers A B m) :
      ∑ y, τ x y * siteTest i T y x =
        ∑ q : A × B, τ x (Function.update x.1 i q.1,Function.update x.2 i q.2) *
          T q (x.1 i,x.2 i) := by
    let f (q : A × B) : Registers A B m :=
      (Function.update x.1 i q.1,Function.update x.2 i q.2)
    let g (y : Registers A B m) := (y.1 i,y.2 i)
    have hg (q : A × B) : g (f q) = q := by simp [f,g]
    have hh (y : Registers A B m) :
        τ x y * siteTest i T y x =
          ∑ q : A × B, if f q = y then τ x (f q) * T q (g x) else 0 := by
      rw [Finset.sum_eq_single (g y),siteTest_apply]
      · change τ x y * (if f (g y) = y then T (g y) (g x) else 0) = _
        split <;> simp [*]
      · intro q _ hq
        exact ite_eq_right fun hy => hq ((hg _).symm.trans (congrArg g hy))
      · simp
    simp_rw [hh]
    rw [Finset.sum_comm]
    simp [f,g]
  simp only [Matrix.trace,diag_apply,Matrix.mul_apply,h,matchedPair,of_apply,
    Finset.sum_mul,ite_mul,zero_mul]
  conv_rhs =>
    enter [2,p]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm (f := fun p : A × B => fun x : Registers A B m =>
    ∑ q : A × B, if (x.1 i,x.2 i) = p then
      τ x (Function.update x.1 i q.1,Function.update x.2 i q.2) * T q p else 0)]
  refine Finset.sum_congr rfl fun x _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  simp

theorem pairWord_agree (hp : ∀ i, matchedPair τ i = η) (he : State η)
    (i : Fin m) (X : Fin m → Op (A × B)) (hx : ∀ j, j ≠ i → X j = 1) :
    trace (τ * pairWord X) = trace (copies η m * pairWord X) := by
  have h : pairWord X = siteTest i (X i) := by
    unfold siteTest
    congr 1
    funext j
    split
    · congr 1
    · exact hx _ ‹_›
  conv_lhs => rw [h,trace_site,hp]
  rw [copies_word,pairWord_mul,trace_pairWord,Finset.prod_eq_single i]
  · intro j _ hj
    rw [hx j hj,Matrix.mul_one,he.2]
  · simp

theorem support_site (ht : State τ) (hp : ∀ i, matchedPair τ i = η) {T : Op (A × B)}
    (hs : η * T = η) (i : Fin m) : τ * siteTest i T = τ := by
  let L := siteTest i T
  have hz : trace (τ * ((L-1) * (L-1)ᴴ)) = 0 := by
    unfold L
    rw [conjTranspose_sub,conjTranspose_one,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub (siteTest i T),
      Matrix.mul_one,siteTest_adj,siteTest_mul,Matrix.mul_sub,Matrix.mul_sub,
      Matrix.mul_sub,Matrix.mul_one,trace_sub,trace_sub,trace_sub,
      trace_site,trace_site,trace_site,hp,← Matrix.mul_assoc,hs,ht.2]
    have he : trace η = 1 := by
      have h := trace_site τ i 1
      simp only [hp,siteTest,ite_self,pairWord_one,Matrix.mul_one,ht.2] at h
      exact h.symm
    rw [he]
    ring
  have eq : CFC.sqrt τ * (L-1) = 0 := by
    apply Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
    rw [conjTranspose_mul,sqrt_adj,← Matrix.mul_assoc,Matrix.mul_assoc (L-1)ᴴ,
      CFC.sqrt_mul_sqrt_self _ ht.1.nonneg,Matrix.mul_assoc,trace_mul_comm (L-1)ᴴ,Matrix.mul_assoc]
    exact hz
  have h := congrArg (fun X => CFC.sqrt τ * X) eq
  rw [← Matrix.mul_assoc,CFC.sqrt_mul_sqrt_self _ ht.1.nonneg,Matrix.mul_sub,Matrix.mul_one,
      Matrix.mul_zero,sub_eq_zero] at h
  exact h

theorem support_all (ht : State τ) (hp : ∀ i, matchedPair τ i = η) {T : Op (A × B)}
    (hs : η * T = η) : τ * copies T m = τ := by
  have hh (s : Finset (Fin m)) :
      τ * pairWord (fun i => if i ∈ s then T else 1) = τ := by
    induction s using Finset.induction_on with
    | empty => simp [pairWord_one]
    | @insert i s hi ih =>
      have eq : pairWord (fun j => if j ∈ insert i s then T else 1) =
          pairWord (fun j => if j ∈ s then T else 1) * siteTest i T := by
        rw [siteTest,pairWord_mul]
        congr 1
        funext j
        by_cases hj : j = i
        · subst j; simp [hi]
        · simp [hj]
      rw [eq,← Matrix.mul_assoc,ih,support_site ht hp hs]
  simpa [copies_word] using hh Finset.univ

theorem pair_difference (ht : State τ) (he : State η) (hp : ∀ i, matchedPair τ i = η) :
    ∃ M, M * copies η m = τ - copies η m := by
  obtain ⟨J,_,hJ⟩ := positive_inverse he.1.nonneg
  refine ⟨τ * copies J m - 1,?_⟩
  rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,copies_word J,copies_word η,pairWord_mul]
  exact congrArg (fun X => X - copies η m)
    (support_all ht hp (show η * (J*η) = η by rw [← Matrix.mul_assoc,hJ]))

end Barrier


