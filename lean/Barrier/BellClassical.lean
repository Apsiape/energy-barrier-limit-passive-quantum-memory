import Barrier.BellLogSum
import Barrier.Decode

/-! Classical conditional mutual information of a diagonal state with the conditioning register
in the middle, written as a divergence from the conditional product law, and the averaged
binary lower bound over a weighted family of measurements. -/

noncomputable section
open Matrix TwoD
open scoped ComplexOrder
namespace Barrier.Bell
set_option linter.unusedSectionVars false

variable {q n : ℕ}

abbrev Tri (q n : ℕ) := Fin q × Fin n × Fin q

def pMZ (p : Tri q n → ℝ) (m : Fin q) (z : Fin n) : ℝ := ∑ v, p (m, z, v)
def pZV (p : Tri q n → ℝ) (z : Fin n) (v : Fin q) : ℝ := ∑ m, p (m, z, v)
def pZ (p : Tri q n → ℝ) (z : Fin n) : ℝ := ∑ m, pMZ p m z

def cmiC (p : Tri q n → ℝ) : ℝ :=
  (∑ m, ∑ z, Real.negMulLog (pMZ p m z)) + (∑ z, ∑ v, Real.negMulLog (pZV p z v)) -
    (∑ m, ∑ z, ∑ v, Real.negMulLog (p (m, z, v))) - ∑ z, Real.negMulLog (pZ p z)

/-- The conditional product law of the two ends given the middle. -/
def prodLaw (p : Tri q n → ℝ) (m : Fin q) (z : Fin n) (v : Fin q) : ℝ :=
  pMZ p m z * pZV p z v / pZ p z

section
variable (p : Tri q n → ℝ) (hp : ∀ i, 0 ≤ p i)
include hp

theorem le_pMZ (m : Fin q) (z : Fin n) (v : Fin q) : p (m, z, v) ≤ pMZ p m z :=
  Finset.single_le_sum (f := fun v => p (m, z, v)) (fun v _ => hp _) (Finset.mem_univ v)

theorem le_pZV (m : Fin q) (z : Fin n) (v : Fin q) : p (m, z, v) ≤ pZV p z v :=
  Finset.single_le_sum (f := fun m => p (m, z, v)) (fun m _ => hp _) (Finset.mem_univ m)

theorem pMZ_nonneg (m : Fin q) (z : Fin n) : 0 ≤ pMZ p m z :=
  Finset.sum_nonneg fun _ _ => hp _

theorem pZV_nonneg (z : Fin n) (v : Fin q) : 0 ≤ pZV p z v :=
  Finset.sum_nonneg fun _ _ => hp _

theorem pMZ_le (m : Fin q) (z : Fin n) : pMZ p m z ≤ pZ p z :=
  Finset.single_le_sum (f := fun m => pMZ p m z) (fun m _ => pMZ_nonneg p hp m z)
    (Finset.mem_univ m)

theorem prodLaw_nonneg (m : Fin q) (z : Fin n) (v : Fin q) : 0 ≤ prodLaw p m z v :=
  div_nonneg (mul_nonneg (pMZ_nonneg p hp m z) (pZV_nonneg p hp z v))
    (Finset.sum_nonneg fun m _ => pMZ_nonneg p hp m z)

theorem prodLaw_zero (m : Fin q) (z : Fin n) (v : Fin q) (h : prodLaw p m z v = 0) :
    p (m, z, v) = 0 := by
  have h1 := le_pMZ p hp m z v
  have h2 := le_pZV p hp m z v
  have h3 := pMZ_le p hp m z
  have h0 := hp (m, z, v)
  rcases div_eq_zero_iff.mp h with h | h
  · rcases mul_eq_zero.mp h with h | h <;> linarith
  · linarith

theorem term_id (m : Fin q) (z : Fin n) (v : Fin q) :
    p (m, z, v) * Real.log (p (m, z, v) / prodLaw p m z v) =
      p (m, z, v) * Real.log (p (m, z, v)) - p (m, z, v) * Real.log (pMZ p m z) -
        p (m, z, v) * Real.log (pZV p z v) + p (m, z, v) * Real.log (pZ p z) := by
  by_cases h0 : p (m, z, v) = 0
  · simp [h0]
  have hpos : 0 < p (m, z, v) := lt_of_le_of_ne (hp _) (Ne.symm h0)
  have h1 : 0 < pMZ p m z := lt_of_lt_of_le hpos (le_pMZ p hp m z v)
  have h2 : 0 < pZV p z v := lt_of_lt_of_le hpos (le_pZV p hp m z v)
  have h3 : 0 < pZ p z := lt_of_lt_of_le h1 (pMZ_le p hp m z)
  rw [prodLaw, Real.log_div hpos.ne' (by positivity), Real.log_div (by positivity) h3.ne',
    Real.log_mul h1.ne' h2.ne']
  ring

theorem cmiC_eq : cmiC p = ∑ m, ∑ z, ∑ v, p (m, z, v) * Real.log (p (m, z, v) / prodLaw p m z v) := by
  simp_rw [term_id p hp]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have h1 : ∑ m, ∑ z, ∑ v, p (m, z, v) * Real.log (pMZ p m z) =
      ∑ m, ∑ z, pMZ p m z * Real.log (pMZ p m z) := by
    simp only [pMZ, Finset.sum_mul]
  have h2 : ∑ m, ∑ z, ∑ v, p (m, z, v) * Real.log (pZV p z v) =
      ∑ z, ∑ v, pZV p z v * Real.log (pZV p z v) := by
    simp only [pZV, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.sum_comm]
  have h3 : ∑ m, ∑ z, ∑ v, p (m, z, v) * Real.log (pZ p z) =
      ∑ z, pZ p z * Real.log (pZ p z) := by
    simp only [pZ, pMZ, Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [h1, h2, h3]
  simp only [cmiC, Real.negMulLog, neg_mul, Finset.sum_neg_distrib]
  ring

theorem prodLaw_sum (hp1 : ∑ m, ∑ z, ∑ v, p (m, z, v) = 1) :
    ∑ m, ∑ z, ∑ v, prodLaw p m z v = 1 := by
  have hz (z : Fin n) : ∑ m, ∑ v, prodLaw p m z v = pZ p z := by
    simp only [prodLaw, ← Finset.sum_div, ← Finset.mul_sum, ← Finset.sum_mul]
    have hv : ∑ v, pZV p z v = pZ p z := by
      simp only [pZV, pZ, pMZ]
      exact Finset.sum_comm
    rw [hv]
    change pZ p z * pZ p z / pZ p z = pZ p z
    exact mul_self_div_self _
  rw [Finset.sum_comm]
  simp_rw [hz]
  simp only [pZ, pMZ]
  rw [Finset.sum_comm]
  exact hp1

end

theorem weighted_term {w x r : ℝ} (hw : 0 ≤ w) :
    w * (x * Real.log (x / r)) = (w * x) * Real.log ((w * x) / (w * r)) := by
  rcases hw.eq_or_lt with h | h
  · subst h; simp
  · rw [mul_div_mul_left _ _ h.ne']; ring

/-- The averaged binary lower bound: the match event against the conditional product law. -/
theorem classical_avg {B : Type*} [Fintype B] (w : B → ℝ) (hw : ∀ b, 0 ≤ w b)
    (hw1 : ∑ b, w b = 1) (p : B → Tri q n → ℝ) (hp : ∀ b i, 0 ≤ p b i)
    (hp1 : ∀ b, ∑ m, ∑ z, ∑ v, p b (m, z, v) = 1) :
    (∑ b, w b * ∑ m, ∑ z, p b (m, z, m)) *
        Real.log ((∑ b, w b * ∑ m, ∑ z, p b (m, z, m)) /
          (∑ b, w b * ∑ m, ∑ z, prodLaw (p b) m z m)) -
      ((∑ b, w b * ∑ m, ∑ z, p b (m, z, m)) - ∑ b, w b * ∑ m, ∑ z, prodLaw (p b) m z m) ≤
    ∑ b, w b * cmiC (p b) := by
  let a (b : B) (m : Fin q) (z : Fin n) (v : Fin q) : ℝ := w b * p b (m, z, v)
  let c (b : B) (m : Fin q) (z : Fin n) (v : Fin q) : ℝ := w b * prodLaw (p b) m z v
  have ha0 (b m z v) : 0 ≤ a b m z v := mul_nonneg (hw b) (hp b _)
  have hc0 (b m z v) : 0 ≤ c b m z v := mul_nonneg (hw b) (prodLaw_nonneg (p b) (hp b) m z v)
  have hz (b m z v) (h : c b m z v = 0) : a b m z v = 0 := by
    rcases mul_eq_zero.mp h with h | h
    · simp [a, h]
    · simp [a, prodLaw_zero (p b) (hp b) m z v h]
  let T (b : B) (m : Fin q) (z : Fin n) (v : Fin q) : ℝ :=
    a b m z v * Real.log (a b m z v / c b m z v) - a b m z v + c b m z v
  have hT (b m z v) : 0 ≤ T b m z v := by
    have := term_ge (ha0 b m z v) (hc0 b m z v) (hz b m z v)
    simp only [T]; linarith
  have hsum : ∑ b, w b * cmiC (p b) = ∑ b, ∑ m, ∑ z, ∑ v, T b m z v := by
    have hA : ∑ b, ∑ m, ∑ z, ∑ v, a b m z v = 1 := by
      simp only [a, ← Finset.mul_sum, hp1, mul_one, hw1]
    have hC : ∑ b, ∑ m, ∑ z, ∑ v, c b m z v = 1 := by
      simp only [c, ← Finset.mul_sum]
      rw [Finset.sum_congr rfl fun b _ => by rw [prodLaw_sum (p b) (hp b) (hp1 b), mul_one]]
      exact hw1
    have hL : ∑ b, w b * cmiC (p b) =
        ∑ b, ∑ m, ∑ z, ∑ v, a b m z v * Real.log (a b m z v / c b m z v) := by
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [cmiC_eq (p b) (hp b), Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun v _ => weighted_term (hw b)
    simp only [T, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [hL, hA, hC]
    ring
  have hdrop : ∑ b, ∑ m, ∑ z, T b m z m ≤ ∑ b, ∑ m, ∑ z, ∑ v, T b m z v := by
    refine Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun m _ =>
      Finset.sum_le_sum fun z _ => ?_
    exact Finset.single_le_sum (f := fun v => T b m z v) (fun v _ => hT b m z v)
      (Finset.mem_univ m)
  let aM (i : B × Fin q × Fin n) : ℝ := a i.1 i.2.1 i.2.2 i.2.1
  let cM (i : B × Fin q × Fin n) : ℝ := c i.1 i.2.1 i.2.2 i.2.1
  have hls := log_sum Finset.univ aM cM (fun i _ => ha0 _ _ _ _) (fun i _ => hc0 _ _ _ _)
    (fun i _ h => hz _ _ _ _ h)
  have e1 : ∑ i, aM i = ∑ b, w b * ∑ m, ∑ z, p b (m, z, m) := by
    simp only [aM, a, Fintype.sum_prod_type, Finset.mul_sum]
  have e2 : ∑ i, cM i = ∑ b, w b * ∑ m, ∑ z, prodLaw (p b) m z m := by
    simp only [cM, c, Fintype.sum_prod_type, Finset.mul_sum]
  have e3 : ∑ i, aM i * Real.log (aM i / cM i) =
      ∑ b, ∑ m, ∑ z, a b m z m * Real.log (a b m z m / c b m z m) := by
    simp only [aM, cM, Fintype.sum_prod_type]
  have e4 : ∑ b, ∑ m, ∑ z, T b m z m =
      ∑ b, ∑ m, ∑ z, a b m z m * Real.log (a b m z m / c b m z m) -
        ((∑ i, aM i) - ∑ i, cM i) := by
    simp only [T, aM, cM, Fintype.sum_prod_type, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    ring
  rw [e1, e2, e3] at hls
  rw [e1, e2] at e4
  rw [hsum]
  linarith

/-- The classical value of a diagonal state. -/
theorem cmi_diagonal {P : Tri q n → ℂ} (h : State (diagonal P)) :
    cmi (diagonal P) = cmiC (fun i => (P i).re) := by
  have hl : leftTwo (diagonal P) = diagonal (fun i : Fin q × Fin n => ∑ v, P (i.1, i.2, v)) := by
    ext ⟨m, z⟩ ⟨m', z'⟩
    simp only [leftTwo, dropR, Matrix.submatrix_apply, Matrix.of_apply, diagonal_apply,
      Equiv.prodAssoc_apply]
    by_cases hm : m = m' <;> by_cases hz : z = z' <;> simp [hm, hz]
  have hr : dropL (diagonal P) = diagonal (fun i : Fin n × Fin q => ∑ m, P (m, i.1, i.2)) := by
    ext ⟨z, v⟩ ⟨z', v'⟩
    simp only [dropL, Matrix.of_apply, diagonal_apply]
    by_cases hz : z = z' <;> by_cases hv : v = v' <;> simp [hz, hv]
  have hzz : dropR (dropL (diagonal P)) =
      diagonal (fun z : Fin n => ∑ m, ∑ v, P (m, z, v)) := by
    rw [hr]
    ext z z'
    simp only [dropR, Matrix.of_apply, diagonal_apply]
    by_cases e : z = z'
    · subst e; simp; exact Finset.sum_comm
    · simp [e]
  have s1 : State (diagonal (fun i : Fin q × Fin n => ∑ v, P (i.1, i.2, v))) := hl ▸ h.pair
  have s2 : State (diagonal (fun i : Fin n × Fin q => ∑ m, P (m, i.1, i.2))) := hr ▸ h.right
  have s3 : State (diagonal (fun z : Fin n => ∑ m, ∑ v, P (m, z, v))) := hzz ▸ h.right.left
  rw [cmi, hl, hzz, hr, H_diagonal s1, H_diagonal s2, H_diagonal h, H_diagonal s3]
  simp only [cmiC, pMZ, pZV, pZ, Complex.re_sum, Fintype.sum_prod_type]

end Barrier.Bell
