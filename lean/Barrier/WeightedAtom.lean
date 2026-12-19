import Barrier.SupportedMaps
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

open Example Thermal Thermal.Visible Complex.HadamardThreeLines
variable {K T ρ : Op A} {C s θ : ℝ} {Λ : Op A →L[ℂ] Op A}

theorem trace_endpoint (hy : Atom 1 Y) (X : Op A) : ‖trace (X * Y)‖ ≤ ‖X‖ := by
  obtain ⟨U,V,a,hu,hv,ha,hs,rfl⟩ := hy
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,trace_mul_comm _ V,← Matrix.mul_assoc,
    ← Matrix.mul_assoc]
  have hb : ‖V*X*U‖ ≤ ‖X‖ :=
    (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hu).trans
      ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hv)))
  rw [realDiag,trace]
  apply (norm_sum_le _ _).trans
  simp only [diag_apply,Matrix.mul_diagonal,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (ha _)]
  apply (Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_right ((entry_le _ i i).trans hb) (ha i)).trans
  rw [← Finset.mul_sum]
  exact mul_le_of_le_one_right (norm_nonneg _) (by simpa using hs)

theorem hs_endpoint (hx : Atom 2 X) : hs X ≤ 1 := by
  obtain ⟨U,V,a,hu,hv,ha,hs,rfl⟩ := hx
  apply (hs_right _ _).trans
  apply (mul_le_of_le_one_right (hs_nn _) hv).trans
  apply (hs_left _ _).trans
  apply (mul_le_of_le_one_left (hs_nn _) hu).trans
  apply le_of_sq_le_sq _ zero_le_one
  rw [hs_sq,hsSq,one_pow]
  simpa [realDiag,diagonal_mul_diagonal,trace,Complex.re_sum,Real.rpow_two,pow_two] using hs

def diagonalMap (A : Type) [Fintype A] [DecidableEq A] : (A → ℂ) →L[ℂ] Op A :=
  LinearMap.toContinuousLinearMap {
    toFun := diagonal
    map_add' := by intros; rw [diagonal_add]; rfl
    map_smul' := by intros; rw [diagonal_smul]; rfl }

theorem strand_edge {a : ℝ} (ha : 0 ≤ a) (ht : 0 < θ) {z : ℂ} (hz : 0 < z.re) :
    ‖strand a θ z‖ = a ^ (z.re/θ) := by
  unfold strand
  split
  · next h => rw [h,norm_zero,Real.zero_rpow (by positivity)]
  · next h =>
    rw [Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      Real.rpow_def_of_pos (ha.lt_of_ne (Ne.symm h))]
    congr 1
    ring

theorem analytic_curve (hp : 0 < p) (ht : 0 < θ) (hx : Atom p X) :
    ∃ f : ℂ → Op A, f θ = X ∧ Differentiable ℂ f ∧ (∀ z : ℂ, 0 ≤ z.re → ‖f z‖ ≤ 1) ∧
      (∀ z : ℂ, ∀ q : ℝ, 0 < z.re → z.re*q = θ*p → Atom q (f z)) := by
  obtain ⟨U,V,a,hu,hv,ha,hs,rfl⟩ := hx
  let D (z : ℂ) := diagonal fun i => strand (a i) θ z
  refine ⟨fun z => U * D z * V,?_,?_,?_,?_⟩
  · simp only [D,strand_at (ha _) ht]
    rfl
  · have hd : Differentiable ℂ (fun z : ℂ => fun i => strand (a i) θ z) := by
      apply differentiable_pi.mpr
      intro i
      unfold strand
      split_ifs <;> fun_prop
    have he : Differentiable ℂ D := (diagonalMap A).differentiable.comp hd
    exact (he.const_mul _).mul_const _
  · intro z hz
    refine mul_contraction (mul_contraction hu (diagonal_contract _ ?_)) hv
    intro i
    apply strand_bound _ ht hz (ha i)
    apply (Real.rpow_le_rpow_iff (ha i) zero_le_one hp).mp
    rw [Real.one_rpow]
    exact (Finset.single_le_sum (f := fun j => a j ^ p)
      (fun j _ => Real.rpow_nonneg (ha j) _) (Finset.mem_univ i)).trans hs
  intro z q hz he
  refine ((complex_diag_atom ?_).left hu).right hv
  have he' : z.re/θ*q = p := by rw [div_mul_eq_mul_div,he,mul_comm,mul_div_cancel_right₀ _ ht.ne']
  simp only [strand_edge (ha _) ht hz,← Real.rpow_mul (ha _),he']
  exact hs

end Schatten
end Barrier


