import Barrier.Homogeneous

noncomputable section
open Matrix TwoD MeasureTheory Set Filter
open scoped Matrix.Norms.L2Operator Classical ComplexOrder MatrixOrder
namespace Barrier.Example
set_option linter.unusedSectionVars false
variable {ι S : Type} [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S]

/-- Projection onto the scalar matrices on a two-dimensional register. -/
def reset (ι : Type) [Fintype ι] [DecidableEq ι] : SuperC ι :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X => ((2:ℂ)⁻¹ * trace X) • (1 : Op ι)
      map_add' := by intros; rw [trace_add,mul_add,add_smul]
      map_smul' := by intros; simp [trace_smul,smul_smul,mul_left_comm] }

def depol (ι : Type) [Fintype ι] [DecidableEq ι] : SuperC ι := reset ι - 1

theorem reset_apply (X : Op ι) : reset ι X = ((2:ℂ)⁻¹ * trace X) • (1 : Op ι) := rfl

theorem depol_apply (X : Op ι) : depol ι X = reset ι X - X := rfl

theorem reset_trace (d : Fintype.card ι = 2) (X : Op ι) : trace (reset ι X) = trace X := by
  rw [reset_apply,trace_smul,trace_one,d]
  push_cast
  rw [smul_eq_mul]
  ring

theorem reset_idem (d : Fintype.card ι = 2) (X : Op ι) : reset ι (reset ι X) = reset ι X := by
  rw [reset_apply (reset ι X),reset_trace d,reset_apply]

theorem reset_dual : TraceDual (reset ι) (reset ι) := by
  intro X Y
  simp only [reset_apply,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one,
    trace_smul,smul_eq_mul]
  ring

theorem depol_dual : TraceDual (depol ι) (depol ι) := by
  intro X Y
  rw [depol_apply,depol_apply,Matrix.sub_mul,Matrix.mul_sub,trace_sub,trace_sub,reset_dual X Y]

theorem exp_on_vector (M : SuperC ι) (X : Op ι) (r : ℝ) (h : M X = r • X) :
    NormedSpace.exp M X = Real.exp r • X := by
  have e (n : ℕ) : (M ^ n) X = r ^ n • X := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ,mul_apply_eq_comp,h,← Complex.coe_smul,map_smul,ih,
        Complex.coe_smul,smul_smul,pow_succ']
  let ev := ContinuousLinearMap.apply ℂ (Op ι) X
  have hu := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) M).map ev ev.continuous
  have hv := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) r).smul_const X
  rw [Real.exp_eq_exp_ℝ]
  apply HasSum.unique hu
  simpa only [Function.comp_def,ev,ContinuousLinearMap.apply_apply,
    _root_.smul_apply,e,smul_smul,smul_eq_mul] using hv

theorem depol_exp (d : Fintype.card ι = 2) (t : ℝ) (X : Op ι) :
    NormedSpace.exp (t • depol ι) X =
      Real.exp (-t) • X + (1 - Real.exp (-t)) • reset ι X := by
  have h₁ : (t • depol ι) (reset ι X) = (0:ℝ) • reset ι X := by
    simp [depol_apply,reset_idem d]
  have h₂ : (t • depol ι) (X - reset ι X) = -t • (X - reset ι X) := by
    rw [_root_.smul_apply,depol_apply,map_sub,reset_idem d,sub_self,zero_sub,
      smul_neg,neg_smul]
  have he := exp_on_vector _ _ _ h₂
  rw [map_sub,exp_on_vector _ _ _ h₁,Real.exp_zero,one_smul,smul_sub] at he
  rw [sub_smul,one_smul]
  exact sub_eq_iff_eq_add.mp he |>.trans (by abel)

theorem depol_exp_dual (d : Fintype.card ι = 2) (t : ℝ) :
    TraceDual (NormedSpace.exp (t • depol ι) : SuperC ι) (NormedSpace.exp (t • depol ι)) := by
  intro X Y
  rw [depol_exp d,depol_exp d,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.smul_mul,
    Matrix.mul_smul,Matrix.mul_smul,trace_add,trace_add]
  simp only [trace_smul,reset_dual X Y]

end Barrier.Example

