import Barrier.ScoreHull
noncomputable section
open Matrix Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
open TwoD TwoD.B
namespace Barrier.Uniform
open Assembly
set_option linter.unusedSectionVars false
variable {A B E F Y Z I : Type} [Fintype A] [Fintype B] [Fintype E] [Fintype F]
  [Fintype Y] [Fintype Z] [Fintype I] [DecidableEq A] [DecidableEq B] [DecidableEq E]
  [DecidableEq F] [DecidableEq Y] [DecidableEq Z] [DecidableEq I]



variable {C D S : Type} [Fintype C] [Fintype D] [Fintype S] [DecidableEq C] [DecidableEq D] [DecidableEq S]

variable {X : Type} [TopologicalSpace X] {n : ℕ}

def coeff (f : StrongDual ℝ (Fin n → ℝ)) (i : Fin n) :=
  f (Pi.single i (1:ℝ))

theorem expand (f : StrongDual ℝ (Fin n → ℝ)) (u : Fin n → ℝ) :
    f u = ∑ i, coeff f i * u i := by
  have he : (∑ i, u i • (Pi.single i (1:ℝ) : Fin n → ℝ)) = u := by
    ext j
    simp [Finset.sum_apply,Pi.single_apply]
  calc
    _ = f (∑ i, u i • (Pi.single i (1:ℝ) : Fin n → ℝ)) := congrArg f he.symm
    _ = _ := by simp [map_sum,map_smul,coeff,mul_comm]

theorem coeff_pos (f : StrongDual ℝ (Fin n → ℝ)) (v : Fin n → ℝ) (b : ℝ)
    (h : ∀ u : Fin n → ℝ, u ≤ v → f u < b) : 0 ≤ coeff f := by
  intro i
  change 0 ≤ coeff f i
  by_contra! hi
  have hv := h v le_rfl
  let r := (f v - b) / coeff f i
  have hr : 0 ≤ r := div_nonneg_of_nonpos (sub_nonpos.mpr hv.le) hi.le
  have hh : v - r • Pi.single i (1:ℝ) ≤ v :=
    sub_le_self _ (smul_nonneg hr (Pi.single_nonneg.mpr zero_le_one))
  have he := h _ hh
  rw [map_sub,map_smul,smul_eq_mul,← coeff] at he
  have heq : r * coeff f i = f v - b := div_mul_cancel₀ _ hi.ne
  linarith

theorem normalise (f : StrongDual ℝ (Fin n → ℝ)) (h : 0 ≤ coeff f)
    (v w : Fin n → ℝ) (hv : f v < f w) : 0 < ∑ i, coeff f i := by
  have hn := Finset.sum_nonneg (s := Finset.univ) (f := coeff f) (fun i _ => h i)
  refine hn.lt_of_ne fun he => ?_
  have hz := (Fintype.sum_eq_zero_iff_of_nonneg h).mp he.symm
  rw [expand,expand,hz] at hv
  simp at hv

end Barrier.Uniform

