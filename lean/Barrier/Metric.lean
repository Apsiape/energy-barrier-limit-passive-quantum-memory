import Barrier.Overlap
import Mathlib.Algebra.QuadraticDiscriminant

noncomputable section
open Matrix TwoD
open scoped Classical ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace Barrier
open SquareTrace
set_option linter.unusedSectionVars false
variable {A E : Type} [Fintype A] [Fintype E] [DecidableEq A] [DecidableEq E]

theorem overlap_add_right (X Y Z : Matrix A E ℂ) :
    overlap X (Y+Z) = overlap X Y + overlap X Z := by
  simp [overlap, Matrix.mul_add]

theorem overlap_smul_right (t : ℝ) (X Y : Matrix A E ℂ) :
    overlap X (t • Y) = t * overlap X Y := by
  simp [overlap, Matrix.mul_smul]

theorem overlap_smul_left (t : ℝ) (X Y : Matrix A E ℂ) :
    overlap (t • X) Y = t * overlap X Y := by
  rw [overlap_symm, overlap_smul_right, overlap_symm]

theorem overlap_sq_le (X Y : Matrix A E ℂ) :
    overlap X Y ^ 2 ≤ overlap X X * overlap Y Y := by
  have hp (t : ℝ) : 0 ≤ overlap X X * (t * t) + 2 * overlap X Y * t + overlap Y Y := by
    have ht := overlap_nonneg (t • X + Y)
    rw [overlap_add_left, overlap_add_right, overlap_add_right, overlap_smul_left,
      overlap_smul_right, overlap_smul_left, overlap_smul_right, overlap_symm Y X] at ht
    linarith
  have hd := discrim_le_zero hp
  unfold discrim at hd
  linarith

theorem purified_sq {ρ σ : Op A} (h : State ρ) (g : State σ) :
    purified ρ σ ^ 2 = 1 - fidelity ρ σ ^ 2 := by
  have hf := fidelity_bounds h g
  exact Real.sq_sqrt (by nlinarith [hf.1,hf.2])

theorem purified_symm (ρ σ : Op A) : purified ρ σ = purified σ ρ := by
  rw [purified, purified, fidelity_symm]

private theorem sine_triangle {a b c p q : ℝ}
    (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (he : p^2 = 1-a^2) (hf : q^2 = 1-b^2)
    (hl : a*b-p*q ≤ c) : 1-c^2 ≤ (p+q)^2 := by
  by_cases ht : 0 ≤ a*b-p*q
  · have hn : (a*b-p*q)^2 ≤ c^2 := pow_le_pow_left₀ ht hl 2
    have hm : (a*q+p*b)^2 ≤ (p+q)^2 := by
      apply pow_le_pow_left₀ (add_nonneg (mul_nonneg ha.1 hq) (mul_nonneg hp hb.1))
      rw [add_comm p q]
      exact add_le_add (mul_le_of_le_one_left hq ha.2) (mul_le_of_le_one_right hp hb.2)
    have hh : (a*b-p*q)^2 + (a*q+p*b)^2 = 1 := by
      calc
        _ = (a^2+p^2)*(b^2+q^2) := by ring
        _ = 1 := by rw [he,hf]; ring
    linarith
  · have hn : (a*b)^2 ≤ (p*q)^2 :=
      pow_le_pow_left₀ (mul_nonneg ha.1 hb.1) (by linarith) 2
    rw [mul_pow, mul_pow, he, hf] at hn
    nlinarith [mul_nonneg hp hq, sq_nonneg c]

theorem purified_triangle {ρ σ τ : Op A} (h : State ρ) (g : State σ) (k : State τ) :
    purified ρ τ ≤ purified ρ σ + purified σ τ := by
  obtain ⟨X,hy,hx,ha⟩ := optimal_canonical g h
  obtain ⟨Z,_,hz,hb⟩ := optimal_canonical g k
  let Y := canonical σ
  let a := fidelity σ ρ
  let b := fidelity σ τ
  have hp : 0 ≤ purified σ ρ := Real.sqrt_nonneg _
  have hq : 0 ≤ purified σ τ := Real.sqrt_nonneg _
  rw [purified_symm ρ σ]
  apply le_of_sq_le_sq _ (add_nonneg hp hq)
  rw [purified_sq h k]
  apply sine_triangle (fidelity_bounds g h) (fidelity_bounds g k) hp hq
    (purified_sq g h) (purified_sq g k)
  have hc : (overlap X Z - a*b)^2 ≤ (purified σ ρ * purified σ τ)^2 := by
    have hd := overlap_sq_le (X - a • Y) (Z - b • Y)
    simp only [overlap_sub_left, overlap_sub_right, overlap_smul_left, overlap_smul_right,
      overlap_unit g hy, overlap_unit h hx, overlap_unit k hz,
      overlap_symm X (canonical σ), overlap_symm Z (canonical σ), ha, hb, Y] at hd
    rw [mul_pow, purified_sq g h, purified_sq g k]
    dsimp [a,b] at *
    linarith
  have hneg : -(overlap X Z - a*b) ≤ purified σ ρ * purified σ τ :=
    le_of_sq_le_sq (by rwa [neg_sq]) (mul_nonneg hp hq)
  change a*b - _ ≤ _
  linarith [overlap_le h k hx hz]

theorem overlap_contract (U : Op A) (hu : ‖U‖ ≤ 1) (X : Matrix A E ℂ) :
    overlap (U*X) (U*X) ≤ overlap X X := by
  have hg := gram_bound U 1 hu
  rw [one_pow,one_smul] at hg
  have hh := amp_mono Xᴴ hg
  rw [conjTranspose_conjTranspose,Matrix.mul_one,Matrix.mul_assoc,Matrix.mul_assoc] at hh
  rw [Matrix.le_iff] at hh
  have hn := (Complex.nonneg_iff.mp hh.trace_nonneg).1
  rw [trace_sub, Complex.sub_re] at hn
  rw [overlap, overlap, conjTranspose_mul, Matrix.mul_assoc]
  exact sub_nonneg.mp hn

theorem overlap_shift {U : Op A} (h : U.IsHermitian) (X Y : Matrix A E ℂ) :
    overlap X (U*Y) = overlap Y (U*X) := by
  rw [overlap_symm, overlap, conjTranspose_mul, h.eq, Matrix.mul_assoc]
  rfl

theorem variation_le_purified {ρ σ : Op A} (h : State ρ) (g : State σ) :
    variation ρ σ ≤ purified ρ σ := by
  obtain ⟨L,R,hl,hr,he⟩ := optimal_overlap h g
  have ht := h.1.isHermitian.sub g.1.isHermitian
  obtain ⟨U,hu,hw⟩ := hermTrace_witness ht
  have hd : overlap (L+R) (U*(L-R)) = traceNorm (ρ-σ) := by
    rw [Matrix.mul_sub, overlap_add_left, overlap_sub_right, overlap_sub_right,
      overlap_shift hu.1 L R, traceNorm_herm ht, ← hw, mass, Matrix.sub_mul,
      trace_sub, Complex.sub_re, ← hl, ← hr]
    have hh (V : Matrix A (A ⊕ A) ℂ) :
        overlap V (U*V) = (trace (V*Vᴴ*U)).re := by
      rw [overlap, ← Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc]
    rw [hh,hh]
    ring
  have hc := (overlap_sq_le (L+R) (U*(L-R))).trans
    (mul_le_mul_of_nonneg_left (overlap_contract U hu.2 (L-R)) (overlap_nonneg _))
  rw [hd, overlap_add_left, overlap_add_right, overlap_add_right,
    overlap_sub_left, overlap_sub_right, overlap_sub_right, overlap_symm R L,
    overlap_unit h hl, overlap_unit g hr, he] at hc
  apply le_of_sq_le_sq _ (show 0 ≤ purified ρ σ from Real.sqrt_nonneg _)
  rw [purified_sq h g, variation]
  linarith

end Barrier
