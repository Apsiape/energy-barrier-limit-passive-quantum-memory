import Barrier.PatchDistance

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


theorem diagonal_contract (a : A → ℂ) (ha : ∀ i, ‖a i‖ ≤ 1) :
    ‖diagonal a‖ ≤ 1 := by
  rw [Matrix.l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr ha

theorem Atom.op (hp : 0 < p) (hx : Atom p X) : ‖X‖ ≤ 1 := by
  obtain ⟨U,V,a,hu,hv,ha,hs,rfl⟩ := hx
  refine mul_contraction (mul_contraction hu (diagonal_contract _ ?_)) hv
  intro i
  rw [Complex.norm_real,Real.norm_of_nonneg (ha i)]
  apply (Real.rpow_le_rpow_iff (ha i) zero_le_one hp).mp
  rw [Real.one_rpow]
  exact (Finset.single_le_sum (f := fun j => a j ^ p)
    (fun j _ => Real.rpow_nonneg (ha j) _) (Finset.mem_univ i)).trans hs

theorem complex_diag_atom {a : A → ℂ} (hs : (∑ i, ‖a i‖ ^ p) ≤ 1) :
    Atom p (diagonal a) := by
  let b (i : A) := a i / (‖a i‖ : ℂ)
  have hb (i : A) : ‖b i‖ ≤ 1 := by
    unfold b
    rw [norm_div,Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg _)]
    by_cases hi : a i = 0
    · simp [hi]
    · rw [div_self (norm_ne_zero_iff.mpr hi)]
  refine ⟨diagonal b,diagonal (fun _ => 1),fun i => ‖a i‖,diagonal_contract b hb,
    diagonal_contract _ (by intro i; simp),fun _ => norm_nonneg _,hs,?_⟩
  rw [realDiag,diagonal_mul_diagonal,diagonal_mul_diagonal]
  congr 1
  funext i
  by_cases hi : a i = 0
  · simp [hi]
  · simp [b,div_mul_cancel₀ _ (show (‖a i‖ : ℂ) ≠ 0 by exact_mod_cast norm_ne_zero_iff.mpr hi)]

def EntryDiff (f : ℂ → Op A) := ∀ i j, Differentiable ℂ fun z => f z i j

theorem EntryDiff.mul {f g : ℂ → Op A} (hf : EntryDiff f) (hg : EntryDiff g) :
    EntryDiff (fun z => f z * g z) := by
  intro i j
  simp only [Matrix.mul_apply]
  exact Differentiable.fun_sum fun k _ => (hf i k).mul (hg k j)

theorem EntryDiff.const (X : Op A) : EntryDiff (fun _ => X) :=
  fun _ _ => differentiable_const _

theorem EntryDiff.trace {f : ℂ → Op A} (hf : EntryDiff f) :
    Differentiable ℂ (fun z => Matrix.trace (f z)) := by
  simp only [Matrix.trace,diag_apply]
  exact Differentiable.fun_sum fun i _ => hf i i

/-- Zero entries stay zero on the whole strip. -/
def strand (a θ : ℝ) (z : ℂ) : ℂ :=
  if a = 0 then 0 else Complex.exp (z * (↑(Real.log a / θ) : ℂ))

theorem strand_at {a θ : ℝ} (ha : 0 ≤ a) (ht : 0 < θ) : strand a θ θ = a := by
  unfold strand
  split
  · next h => simp [h]
  · next h =>
    rw [← Complex.ofReal_mul,mul_div_cancel₀ _ ht.ne',← Complex.ofReal_exp,
      Real.exp_log (ha.lt_of_ne (Ne.symm h))]

theorem strand_norm {a θ : ℝ} (ha : 0 ≤ a) (ht : 0 < θ) {z : ℂ} (hz : z.re = 1) :
    ‖strand a θ z‖ = a ^ (1/θ) := by
  unfold strand
  split
  · next h => rw [h,norm_zero,Real.zero_rpow (by positivity)]
  · next h =>
    rw [Complex.norm_exp,Complex.mul_re,hz,Complex.ofReal_re,Complex.ofReal_im,
      Real.rpow_def_of_pos (ha.lt_of_ne (Ne.symm h))]
    congr 1
    ring

theorem strand_bound {a θ : ℝ} (ha : a ≤ 1) (ht : 0 < θ) {z : ℂ} (hz : 0 ≤ z.re)
    (ha' : 0 ≤ a) : ‖strand a θ z‖ ≤ 1 := by
  unfold strand
  split
  · simp
  rw [Complex.norm_exp,Real.exp_le_one_iff,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero]
  exact mul_nonpos_of_nonneg_of_nonpos hz
    (div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos ha' ha) ht.le)

end Schatten
end Barrier

