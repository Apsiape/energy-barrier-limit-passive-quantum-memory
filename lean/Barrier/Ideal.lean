import Barrier.SchattenDual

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


theorem Atom.left (h : Atom p X) (hy : ‖Y‖ ≤ 1) : Atom p (Y * X) := by
  obtain ⟨U,V,a,hu,hv,ha,hs,rfl⟩ := h
  exact ⟨Y*U,V,a,mul_contraction hy hu,hv,ha,hs,by simp only [Matrix.mul_assoc]⟩

theorem Atom.right (h : Atom p X) (hy : ‖Y‖ ≤ 1) : Atom p (X * Y) := by
  obtain ⟨U,V,a,hu,hv,ha,hs,rfl⟩ := h
  exact ⟨U,V*Y,a,hu,mul_contraction hv hy,ha,hs,by simp only [Matrix.mul_assoc]⟩

theorem atom_bound (hp : 1 < p) (h : Atom p X) : sn p X ≤ 1 :=
  atom_le_one (Real.HolderConjugate.conjExponent hp) h

theorem dual (hpq : p.HolderConjugate q) (X : Op A) :
    IsGreatest {r : ℝ | ∃ Y : Op A, sn q Y ≤ 1 ∧ r = ‖trace (X*Y)‖} (sn p X) := by
  obtain ⟨Y,hy,he⟩ := norm_witness hpq X
  refine ⟨⟨Y,atom_le_one hpq.symm hy,he.symm⟩,?_⟩
  rintro _ ⟨Z,hz,rfl⟩
  exact (trace_holder hpq X Z).trans (mul_le_of_le_one_right (nonneg p X) hz)

theorem sn_lem (hp : 1 < p) {r : ℝ}
    (h : ∀ Y, Atom (Real.conjExponent p) Y → ‖trace (X*Y)‖ ≤ r) : sn p X ≤ r := by
  obtain ⟨Y,hy,he⟩ := norm_witness (Real.HolderConjugate.conjExponent hp) X
  exact he.ge.trans (h Y hy)

theorem sn_zero (hp : 1 < p) : sn p (0 : Op A) = 0 := by
  exact le_antisymm (sn_lem hp fun _ _ => by simp) (nonneg _ _)

theorem sn_add (hp : 1 < p) (X Y : Op A) : sn p (X+Y) ≤ sn p X + sn p Y := by
  have h := Real.HolderConjugate.conjExponent hp
  apply sn_lem hp
  intro Z hz
  rw [Matrix.add_mul,trace_add]
  exact (norm_add_le _ _).trans (add_le_add (trace_atom h X hz) (trace_atom h Y hz))

theorem sn_sum {I : Type} (hp : 1 < p) (s : Finset I) (X : I → Op A) :
    sn p (∑ i ∈ s, X i) ≤ ∑ i ∈ s, sn p (X i) := by
  apply sn_lem hp
  intro Y hy
  rw [Matrix.sum_mul,trace_sum]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
    trace_atom (Real.HolderConjugate.conjExponent hp) _ hy)

theorem sn_smul (hp : 1 < p) (r : ℝ) (X : Op A) : sn p (r • X) = |r| * sn p X := by
  have h := Real.HolderConjugate.conjExponent hp
  have e (Y : Op A) : ‖trace (r • X * Y)‖ = |r| * ‖trace (X * Y)‖ := by
    rw [Matrix.smul_mul,trace_smul,norm_smul,Real.norm_eq_abs]
  apply le_antisymm
  · apply sn_lem hp
    intro Y hy
    rw [e]
    exact mul_le_mul_of_nonneg_left (trace_atom h X hy) (abs_nonneg _)
  obtain ⟨Y,hy,he⟩ := norm_witness h X
  rw [← he,← e]
  exact trace_atom h _ hy

theorem sn_mul_left (hp : 1 < p) (X Y : Op A) : sn p (X*Y) ≤ ‖X‖ * sn p Y := by
  by_cases hx : X = 0
  · simp [hx,sn_zero hp]
  let U := ‖X‖⁻¹ • X
  have hu : ‖U‖ ≤ 1 := by
    rw [show U = ‖X‖⁻¹ • X from rfl,norm_smul,Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  have he : X = ‖X‖ • U := (smul_inv_smul₀ (norm_ne_zero_iff.mpr hx) X).symm
  conv_lhs => rw [he,Matrix.smul_mul,sn_smul hp,abs_norm]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply sn_lem hp
  intro Z hz
  rw [Matrix.mul_assoc,trace_mul_comm U,Matrix.mul_assoc]
  exact trace_atom (Real.HolderConjugate.conjExponent hp) _ (hz.right hu)

theorem sn_mul_right (hp : 1 < p) (X Y : Op A) : sn p (X*Y) ≤ sn p X * ‖Y‖ := by
  by_cases hy : Y = 0
  · simp [hy,sn_zero hp]
  let U := ‖Y‖⁻¹ • Y
  have hu : ‖U‖ ≤ 1 := by
    rw [show U = ‖Y‖⁻¹ • Y from rfl,norm_smul,Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]
  have he : Y = ‖Y‖ • U := (smul_inv_smul₀ (norm_ne_zero_iff.mpr hy) Y).symm
  conv_lhs => rw [he,Matrix.mul_smul,sn_smul hp,abs_norm]
  rw [mul_comm (sn p X)]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply sn_lem hp
  intro Z hz
  rw [Matrix.mul_assoc]
  exact trace_atom (Real.HolderConjugate.conjExponent hp) _ (hz.left hu)

end Schatten
end Barrier

