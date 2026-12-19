import Barrier.OrderBlocks

noncomputable section
open Matrix TwoD Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier
set_option linter.unusedSectionVars false
variable {A B S : Type} [Fintype A] [Fintype B] [Fintype S]
  [DecidableEq A] [DecidableEq B] [DecidableEq S]

variable {I J : Type} [Fintype I] [Fintype J] {θ W : Op S}

def weightSq (θ X : Op S) := (trace (X * θ * Xᴴ)).re

def weight (θ : Op S) (P : I → Op S) := Real.sqrt (∑ i, weightSq θ (P i))

theorem weight_gram (hw : W * Wᴴ = θ) (X : Op S) :
    weightSq θ X = hsSq (X * W) := by
  rw [weightSq,hsSq,trace_mul_comm (X * W)ᴴ,conjTranspose_mul,← hw]
  simp only [Matrix.mul_assoc]

theorem weightSq_nonneg (h : State θ) (X : Op S) : 0 ≤ weightSq θ X :=
  (Complex.nonneg_iff.mp (h.1.mul_mul_conjTranspose_same X).trace_nonneg).1

theorem hs_sum_le (X Y : Op S) :
    hsSq (X+Y) ≤ hsSq X + hsSq Y + 2 * (hs X * hs Y) := by
  have hi := Real.le_sqrt_of_sq_le (overlap_sq_le X Y)
  rw [Real.sqrt_mul (overlap_nonneg _)] at hi
  change overlap (X+Y) (X+Y) ≤ overlap X X + overlap Y Y +
    2 * (Real.sqrt (overlap X X) * Real.sqrt (overlap Y Y))
  rw [overlap_add_left,overlap_add_right,overlap_add_right,overlap_symm Y X]
  linarith

theorem weight_add (h : State θ) (P Q : I → Op S) :
    weight θ (fun i => P i + Q i) ≤ weight θ P + weight θ Q := by
  have hw : CFC.sqrt θ * (CFC.sqrt θ)ᴴ = θ := by
    rw [sqrt_adj,CFC.sqrt_mul_sqrt_self _ h.1.nonneg]
  have hn (P : I → Op S) (i : I) : 0 ≤ weightSq θ (P i) := weightSq_nonneg h _
  have he (P : I → Op S) : weight θ P ^ 2 = ∑ i, weightSq θ (P i) :=
    Real.sq_sqrt (Finset.sum_nonneg fun i _ => hn P i)
  refine (Real.sqrt_le_iff.mpr ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _),?_⟩)
  rw [add_sq,he,he]
  calc
    _ ≤ ∑ i, (weightSq θ (P i) + weightSq θ (Q i) +
        2 * (Real.sqrt (weightSq θ (P i)) * Real.sqrt (weightSq θ (Q i)))) := by
      apply Finset.sum_le_sum
      intro i _
      simp only [weight_gram hw,Matrix.add_mul]
      exact hs_sum_le _ _
    _ ≤ _ := by
      rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum]
      have ht := Real.sum_sqrt_mul_sqrt_le Finset.univ (hn P) (hn Q)
      unfold weight
      linarith

theorem weight_triangle (h : State θ) (P Q R : I → Op S) :
    weight θ (fun i => P i - R i) ≤
      weight θ (fun i => P i - Q i) + weight θ (fun i => Q i - R i) := by
  simpa only [sub_add_sub_cancel] using
    weight_add h (fun i => P i - Q i) (fun i => Q i - R i)

theorem weight_reindex (θ : Op S) (P : I → Op S) (e : J ≃ I) :
    weight θ (fun j => P (e j)) = weight θ P := by
  unfold weight
  exact congrArg Real.sqrt (Fintype.sum_equiv e _ _ fun _ => rfl)

theorem Stationary.before {P : I → Op S} (p : Stationary θ P) (X Y : Op S) :
    ∑ i, trace (X * P i * θ * (Y * P i)ᴴ) = trace (X * θ * Yᴴ) := by
  simp only [conjTranspose_mul,Matrix.mul_assoc]
  simp_rw [← Matrix.mul_assoc θ,← Matrix.mul_assoc (P _),← trace_sum,
    ← Matrix.mul_sum,← Matrix.sum_mul,p.fixed]

theorem Stationary.after {P : I → Op S} (p : Stationary θ P) (X Y : Op S) :
    ∑ i, trace (P i * X * θ * (P i * Y)ᴴ) = trace (X * θ * Yᴴ) := by
  have e (i : I) : trace (P i * X * θ * (P i * Y)ᴴ) =
      trace ((P i)ᴴ * P i * (X * θ * Yᴴ)) := by
    rw [conjTranspose_mul,← Matrix.mul_assoc,trace_mul_comm]
    simp only [Matrix.mul_assoc]
  simp_rw [e]
  rw [← trace_sum,← Matrix.sum_mul,p.iso,Matrix.one_mul]

theorem Stationary.prefix_sum {P : I → Op S} (p : Stationary θ P) (X : Op S) :
    ∑ i, weightSq θ (X * P i) = weightSq θ X := by
  simp only [weightSq,← Complex.re_sum,p.before]

theorem Stationary.suffix_sum {P : I → Op S} (p : Stationary θ P) (X : Op S) :
    ∑ i, weightSq θ (P i * X) = weightSq θ X := by
  simp only [weightSq,← Complex.re_sum,p.after]

end Barrier


