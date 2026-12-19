import Barrier.Insertion

noncomputable section
open Matrix TwoD Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier
set_option linter.unusedSectionVars false
variable {A B S : Type} [Fintype A] [Fintype B] [Fintype S]
  [DecidableEq A] [DecidableEq B] [DecidableEq S]

open Filter Topology SquareTrace
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def sampleWeight (p : I → ℝ) {n : ℕ} (x : Fin n → I) := ∏ i, p (x i)
def sampleSum (f : I → ℝ) {n : ℕ} (x : Fin n → I) := ∑ i, f (x i)

theorem weight_sum {p : I → ℝ} (hp : ∑ i, p i = 1) (n : ℕ) :
    ∑ x : Fin n → I, sampleWeight p x = 1 := by
  unfold sampleWeight
  rw [← Fintype.prod_sum (fun _ : Fin n => p)]
  simp [hp]

theorem sample_cons {R : Type} [AddCommMonoid R] {n : ℕ} (f : (Fin (n+1) → I) → R) :
    ∑ x, f x = ∑ i, ∑ y : Fin n → I, f (Fin.cons i y) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => I)) f,Fintype.sum_prod_type]
  rfl

theorem sample_centered {p f : I → ℝ} (hp : ∑ i, p i = 1) (hf : ∑ i, p i * f i = 0) (n : ℕ) :
    ∑ x : Fin n → I, sampleWeight p x * sampleSum f x = 0 := by
  induction n with
  | zero => simp [sampleSum]
  | succ n ih =>
    rw [sample_cons]
    simp only [sampleWeight,sampleSum,Fin.prod_univ_succ,Fin.sum_univ_succ,
      Fin.cons_zero,Fin.cons_succ]
    change ∑ i, ∑ y : Fin n → I, p i * sampleWeight p y * (f i + sampleSum f y) = 0
    have he (i) (y : Fin n → I) :
        p i * sampleWeight p y * (f i + sampleSum f y) =
        p i * f i * sampleWeight p y + p i * (sampleWeight p y * sampleSum f y) := by ring
    simp only [he,Finset.sum_add_distrib,← Finset.mul_sum,weight_sum hp,ih,mul_one,mul_zero,
      add_zero,hf]

theorem sample_variance {p f : I → ℝ} (hp : ∑ i, p i = 1) (hf : ∑ i, p i * f i = 0) (n : ℕ) :
    ∑ x : Fin n → I, sampleWeight p x * sampleSum f x ^ 2 = n * ∑ i, p i * f i ^ 2 := by
  induction n with
  | zero => simp [sampleSum]
  | succ n ih =>
    rw [sample_cons]
    simp only [sampleWeight,sampleSum,Fin.prod_univ_succ,Fin.sum_univ_succ,
      Fin.cons_zero,Fin.cons_succ]
    change ∑ i, ∑ y : Fin n → I, p i * sampleWeight p y * (f i + sampleSum f y)^2 = _
    have he (i) (y : Fin n → I) :
        p i * sampleWeight p y * (f i + sampleSum f y)^2 =
        p i * f i^2 * sampleWeight p y + 2*p i*f i * (sampleWeight p y * sampleSum f y) +
          p i * (sampleWeight p y * sampleSum f y ^ 2) := by ring
    simp only [he,Finset.sum_add_distrib,← Finset.mul_sum,weight_sum hp,
      sample_centered hp hf,ih,mul_one,mul_zero,add_zero]
    rw [← Finset.sum_mul,hp,one_mul,Nat.cast_succ]
    ring

theorem rare_samples {p f : I → ℝ} (hp : ∑ i, p i = 1) (hn : ∀ i, 0 ≤ p i)
    (hf : ∑ i, p i * f i = 0) {δ u : ℝ} (hd : 0 < δ) (hu : 0 < u) :
    ∀ᶠ n : ℕ in atTop,
      (∑ x : Fin n → I, if n * δ < sampleSum f x then sampleWeight p x else 0) ≤ u := by
  let v := ∑ i, p i * f i ^ 2
  obtain ⟨N,hN⟩ := exists_nat_gt (v / (u * δ^2))
  filter_upwards [eventually_gt_atTop N] with n h
  have h₀ : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have ht : v < n * (u * δ^2) :=
    (div_lt_iff₀ (by positivity)).mp (hN.trans (by exact_mod_cast h))
  apply le_of_mul_le_mul_right _ (show 0 < ((n:ℝ)*δ)^2 by positivity)
  rw [Finset.sum_mul]
  calc
    _ ≤ ∑ x : Fin n → I, sampleWeight p x * sampleSum f x ^ 2 := by
      apply Finset.sum_le_sum
      intro x _
      have hx : 0 ≤ sampleWeight p x := Finset.prod_nonneg fun i _ => hn _
      split
      · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (show n * δ < sampleSum f x by assumption).le _) hx
      · rw [zero_mul]; positivity
    _ ≤ _ := by
      rw [sample_variance hp hf]
      change n * v ≤ _
      nlinarith [mul_le_mul_of_nonneg_left ht.le h₀.le]

end Barrier


