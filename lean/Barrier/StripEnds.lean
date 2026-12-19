import Barrier.MatrixDisk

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

open Complex.HadamardThreeLines
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]


theorem strip_max {f : ℂ → E} (hf : DiffContOnCl ℂ f (verticalStrip 0 (1/2)))
    (hb : BddAbove ((norm ∘ f) '' verticalClosedStrip 0 (1/2)))
    {C : ℝ} (hc : 0 < C)
    (he : ∀ z : ℂ, z.re = 0 ∨ z.re = 1/2 → ‖f z‖ ≤ C)
    {z : ℂ} (hz : z.re ∈ Icc (0:ℝ) (1/2)) :
    ‖f z‖ ≤ C := by
  have h := norm_le_interp_of_mem_verticalClosedStrip' (by norm_num : (0:ℝ) < 1/2)
    (show z ∈ verticalClosedStrip 0 (1/2) from hz) hf hb
    (fun w hw => he w (.inl hw)) (fun w hw => he w (.inr hw))
  rw [← Real.rpow_add hc,sub_add_cancel,Real.rpow_one] at h
  exact h

/-- Transfer the boundary Lipschitz estimate a distance d into the strip by
dividing the increment by a linear factor with its zero outside the strip. -/
theorem strip_end {f : ℂ → E} (hf : Differentiable ℂ f)
    (hb : BddAbove ((norm ∘ f) '' verticalClosedStrip 0 (1/2)))
    {C : ℝ} (hc : 0 < C)
    (he : ∀ z : ℂ, z.re = 0 ∨ z.re = 1/2 → ‖f z‖ ≤ C)
    {w : ℂ} (hw : w.re = 0) (hl : ∀ z : ℂ, z.re = 0 → ‖f z-f w‖ ≤ C * ‖z-w‖)
    {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1/2) :
    ‖f (d+w)-f w‖ ≤ 8*d*C := by
  let D (z : ℂ) := z-w+d
  let g (z : ℂ) := (D z)⁻¹ • (f z - f w)
  have hlo (z : ℂ) : z.re + d ≤ ‖D z‖ := by
    simpa [D,hw] using Complex.re_le_norm (D z)
  have hp (z : ℂ) (hz : 0 ≤ z.re) : d ≤ ‖D z‖ :=
    (le_add_of_nonneg_left hz).trans (hlo _)
  have hD : Differentiable ℂ D := by unfold D; fun_prop
  have hg (z : ℂ) (hz : 0 ≤ z.re) : DifferentiableAt ℂ g z :=
    ((hD z).inv (norm_pos_iff.mp (hd.trans_le (hp z hz)))).smul ((hf z).sub_const _)
  have hs : DiffContOnCl ℂ g (verticalStrip 0 (1/2)) := by
    have ht : closure (verticalStrip 0 (1/2)) ⊆ verticalClosedStrip 0 (1/2) :=
      closure_minimal (preimage_mono Ioo_subset_Icc_self)
        (isClosed_Icc.preimage Complex.continuous_re)
    exact ⟨fun z hz => (hg z hz.1.le).differentiableWithinAt,
      fun z hz => (hg z (ht hz).1).continuousAt.continuousWithinAt⟩
  have hB : BddAbove ((norm ∘ g) '' verticalClosedStrip 0 (1/2)) := by
    obtain ⟨B,hB⟩ := hb
    refine ⟨d⁻¹ * (B+‖f w‖),?_⟩
    rintro _ ⟨z,hz,rfl⟩
    have ht : ‖f z‖ ≤ B := hB ⟨z,hz,rfl⟩
    change ‖(D z)⁻¹ • (f z-f w)‖ ≤ _
    rw [norm_smul,norm_inv]
    exact mul_le_mul (by simpa only [one_div] using one_div_le_one_div_of_le hd (hp z hz.1))
      ((norm_sub_le _ _).trans (add_le_add ht le_rfl)) (norm_nonneg _) (by positivity)
  have hE (z : ℂ) (hz : z.re = 0 ∨ z.re = 1/2) : ‖g z‖ ≤ 4*C := by
    have hz' : 0 ≤ z.re := by rcases hz with h|h <;> linarith
    rw [show g z = (D z)⁻¹ • (f z-f w) from rfl,norm_smul,norm_inv,
      inv_mul_le_iff₀ (hd.trans_le (hp z hz'))]
    rcases hz with h|h
    · have ht : ‖z-w‖ ≤ ‖D z‖ := by
        have hi := Complex.abs_im_le_norm (D z)
        rw [← Complex.re_add_im (z-w),Complex.sub_re,h,hw,sub_zero,
          Complex.ofReal_zero,zero_add,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
        simpa [D] using hi
      exact (hl z h).trans ((mul_le_mul_of_nonneg_left ht hc.le).trans
        (by nlinarith [mul_nonneg hc.le (norm_nonneg (D z))]))
    apply (norm_sub_le _ _).trans
    apply (add_le_add (he z (.inr h)) (he w (.inl hw))).trans
    nlinarith [hlo z]
  have ht := strip_max hs hB (by positivity : 0 < 4*C) hE
    (z := d+w) (by simpa [hw] using And.intro hd.le hd')
  rw [show g (d+w) = (D (d+w))⁻¹ • (f (d+w)-f w) from rfl,norm_smul,norm_inv,
    inv_mul_le_iff₀ (hd.trans_le (hp _ (by simp [hw,hd.le])))] at ht
  apply ht.trans_eq
  rw [show D (d+w) = ↑(d+d) by simp [D],Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  ring

end Schatten
end Barrier

