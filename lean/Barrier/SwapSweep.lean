import Barrier.SwapExtract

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


def swapError (p : ℝ) (Q : Finset S) (V W H : Alg d) :=
  sn p (bracket (siteSwap d Q) (V ⊗ₖ (1 : Alg d)) * (W ⊗ₖ H))

def localSum (p : ℝ) (x : S) (V W : Alg d) :=
  ∑ i, ∑ j, sn p (bracket (unitAt d x i j) V * W)

theorem swap_one (hp : 1 < p) (x : S) (V W H : Alg d) :
    swapError p {x} V W H ≤ localSum p x V W * sn p H := by
  have he : bracket (siteSwap d {x}) (V ⊗ₖ (1 : Alg d)) * (W ⊗ₖ H) =
      ∑ i, ∑ j, (bracket (unitAt d x i j) V * W) ⊗ₖ (unitAt d x j i * H) := by
    have sub_kronecker (A B C : Alg d) : (A-B) ⊗ₖ C = A ⊗ₖ C - B ⊗ₖ C := by
      ext i j
      simp [sub_mul]
    simp only [exchange_single,bracket,Matrix.sum_mul,Matrix.mul_sum,← Finset.sum_sub_distrib,
      ← mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul,Matrix.sub_mul,sub_kronecker]
  rw [swapError,he,localSum,Finset.sum_mul]
  apply (sn_sum hp _ _).trans
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.sum_mul]
  apply (sn_sum hp _ _).trans
  refine Finset.sum_le_sum fun j _ => ?_
  rw [sn_tensor hp]
  apply mul_le_mul_of_nonneg_left _ (nonneg _ _)
  exact (sn_mul_left hp _ _).trans (mul_le_of_le_one_left (nonneg _ _) (unit_norm _ _ _))

def PrefixBound (d : Sites S) (Q : Finset S) (W H : Alg d) (r : ℝ) :=
  ∃ L : Twin d, siteSwap d Q * (W ⊗ₖ H) = (W ⊗ₖ H) * L ∧ ‖L‖ ≤ r

theorem swap_insert (hp : 1 < p) {x : S} (hx : x ∉ P) {V W H : Alg d}
    {r : ℝ} (hr : PrefixBound d P W H r) :
    swapError p (insert x P) V W H ≤ swapError p P V W H +
      localSum p x V W * sn p H * r := by
  obtain ⟨L,hL,hb⟩ := hr
  let U := siteSwap d {x}
  let T := siteSwap d P
  let Y := V ⊗ₖ (1 : Alg d)
  let D := W ⊗ₖ H
  have he : bracket (U*T) Y * D =
      U * (bracket T Y * D) + bracket U Y * D * L := by
    rw [Matrix.mul_assoc (bracket U Y),← show T * D = D * L from hL]
    unfold bracket
    simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_assoc]
    abel
  rw [swapError,← Finset.singleton_union,← exchange_union d (by simpa using hx : Disjoint {x} P),he]
  apply (sn_add hp _ _).trans
  apply add_le_add
  · exact (sn_mul_left hp _ _).trans_eq (by rw [show ‖U‖ = 1 from swap_norm d _,one_mul]; rfl)
  · exact (sn_mul_right hp _ _).trans (mul_le_mul (swap_one hp x V W H) hb
      (norm_nonneg _) ((nonneg _ _).trans (swap_one hp x V W H)))

/-- The list is traversed from the right, so its tails are the prefixes already exchanged. -/
theorem swap_sweep (hp : 1 < p) (V W H : Alg d) (xs : List S) (hx : xs.Nodup)
    {r : ℝ} (hr : ∀ ys zs : List S, xs = ys ++ zs → PrefixBound d zs.toFinset W H r) :
    swapError p xs.toFinset V W H ≤ (∑ x ∈ xs.toFinset, localSum p x V W) * sn p H * r := by
  induction xs with
  | nil =>
    simp [swapError,exchange_empty,bracket,sn_zero hp]
  | cons x xs ih =>
    obtain ⟨hx,ht⟩ := List.nodup_cons.mp hx
    have hi := ih ht (fun ys zs he => hr (x::ys) zs (by simp [he]))
    have ho : x ∉ xs.toFinset := by simpa
    rw [List.toFinset_cons,Finset.sum_insert ho,add_mul,add_mul,add_comm]
    exact (swap_insert hp ho (hr [x] xs rfl)).trans (add_le_add_left hi _)

end Schatten
end Barrier

