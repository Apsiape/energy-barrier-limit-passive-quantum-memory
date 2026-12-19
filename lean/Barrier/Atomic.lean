import Barrier.Sandwich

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

open scoped NNReal

/-- A diagonal profile in the scalar q-ball, with contraction factors. -/
def Atom (q : ℝ) (Y : Op A) : Prop :=
  ∃ (U V : Op A) (a : A → ℝ), ‖U‖ ≤ 1 ∧ ‖V‖ ≤ 1 ∧ (∀ i, 0 ≤ a i) ∧
    (∑ i, a i ^ q) ≤ 1 ∧ Y = U * realDiag a * V

theorem atom_zero (hp : 0 < p) : Atom p (0 : Op A) := by
  refine ⟨0,0,fun _ => 0,by simp,by simp,fun _ => le_rfl,?_,by simp⟩
  simp [Real.zero_rpow hp.ne']

theorem normalize (hp : 0 < p) (X : Op A) :
    ∃ X' : Op A, Atom p X' ∧ X = sn p X • X' := by
  rcases (nonneg p X).eq_or_lt with h|h
  · exact ⟨0,atom_zero hp,by rw [smul_zero]; exact zero_of_sn_zero hp h.symm⟩
  obtain ⟨U,V,hu,hv,hx,_⟩ := factors X
  let a (i : A) := spectrumData X i / sn p X
  have ha (i) : 0 ≤ a i := div_nonneg (sv_nonneg X i) h.le
  have ht : (∑ i, a i ^ p) = 1 := by
    simp only [a,Real.div_rpow (sv_nonneg X _) h.le,← Finset.sum_div,← sn_pow hp]
    exact div_self (Real.rpow_pos_of_pos h _).ne'
  refine ⟨_,⟨U,V,a,hu,hv,ha,ht.le,rfl⟩,?_⟩
  have hh : sn p X • realDiag a = realDiag (spectrumData X) := by
    rw [realDiag,← diagonal_smul]
    congr 1
    funext i
    simp [Complex.real_smul,a,Complex.ofReal_div]
    exact mul_div_cancel₀ _ (by exact_mod_cast h.ne' : (sn p X:ℂ) ≠ 0)
  rw [← Matrix.smul_mul,← Matrix.mul_smul,hh]
  exact hx

theorem atom_trace (hpq : p.HolderConjugate q) (hx : Atom p X) (hy : Atom q Y) :
    ‖trace (X * Y)‖ ≤ 1 := by
  obtain ⟨U,V,a,hu,hv,ha,hs,rfl⟩ := hx
  obtain ⟨W,Z,b,hw,hz,hb,ht,rfl⟩ := hy
  have he : trace (U * realDiag a * V * (W * realDiag b * Z)) =
      trace (realDiag a * (V*W) * realDiag b * (Z*U)) := by
    simp only [Matrix.mul_assoc]
    rw [trace_mul_comm U]
    simp only [Matrix.mul_assoc]
  rw [he]
  exact sandwich_unit hpq (mul_contraction hv hw) (mul_contraction hz hu) ha hb hs ht

theorem scalar_witness (hpq : p.HolderConjugate q) (X : Op A) :
    ∃ a : A → ℝ, (∀ i, 0 ≤ a i) ∧ (∑ i, a i ^ q) ≤ 1 ∧
      ∑ i, spectrumData X i * a i = sn p X := by
  let v (i : A) : ℝ≥0 := ⟨spectrumData X i,sv_nonneg X i⟩
  obtain ⟨a,ha,he⟩ := (NNReal.isGreatest_Lp Finset.univ v hpq).1
  change ∑ i, a i ^ q ≤ 1 at ha
  refine ⟨fun i => a i,fun i => (a i).property,?_,?_⟩
  · have ht := NNReal.coe_le_coe.mpr ha
    simpa only [NNReal.coe_sum,NNReal.coe_one,NNReal.coe_rpow] using ht
  · have hh := congrArg NNReal.toReal he
    simpa only [sn,NNReal.coe_sum,NNReal.coe_mul,NNReal.coe_rpow] using! hh

end Schatten
end Barrier

