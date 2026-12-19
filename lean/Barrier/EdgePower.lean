import Barrier.DoubleFaithful
import Mathlib.MeasureTheory.Integral.DominatedConvergence

noncomputable section
open Matrix TwoD Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier
set_option linter.unusedSectionVars false
variable {A B S : Type} [Fintype A] [Fintype B] [Fintype S]
  [DecidableEq A] [DecidableEq B] [DecidableEq S]


open Filter Topology MeasureTheory

def scalarEdge (t x : ℝ) := (↑|x| : ℂ) ^ edgePoint t

theorem scalarEdge_cont (t : ℝ) : Continuous (scalarEdge t) := by
  have hh : Continuous (fun x : ℝ => (↑|x| : ℂ)) := by fun_prop
  exact continuous_iff_continuousAt.mpr fun x =>
    (Complex.continuousAt_cpow_const_of_re_pos
      (z := (↑|x| : ℂ)) (Or.inl (abs_nonneg x)) (w := edgePoint t)
      (by norm_num [edgePoint])).comp (f := fun x : ℝ => (↑|x| : ℂ)) (hh.continuousAt)

theorem scalarEdge_time (x : ℝ) : Continuous (fun t => scalarEdge t x) := by
  by_cases hx : x = 0
  · have he (t) : scalarEdge t x = 0 := by
      have hn : edgePoint t ≠ 0 := by
        intro h
        have hh := congrArg Complex.re h
        norm_num [edgePoint] at hh
      simp [scalarEdge,hx,Complex.zero_cpow hn]
    simp_rw [he]
    exact continuous_const
  have hn : (↑|x| : ℂ) ≠ 0 := by exact_mod_cast abs_ne_zero.mpr hx
  simp only [scalarEdge,Complex.cpow_def_of_ne_zero hn]
  exact Complex.continuous_exp.comp (continuous_const.mul edgePoint_cont)

/-- The half-power on the edge is zero on the kernel. -/
def edgePower (ρ : Op A) (t : ℝ) : Op A :=
  cfc (fun x => (scalarEdge t x).re) ρ + Complex.I • cfc (fun x => (scalarEdge t x).im) ρ

theorem edgePower_cont (t : ℝ) :
    ContinuousOn (fun ρ : Op A => edgePower ρ t) {ρ | State ρ} := by
  have hh (f : ℝ → ℝ) (hc : Continuous f) :
      ContinuousOn (fun ρ : Op A => cfc f ρ) {ρ | State ρ} :=
    ContinuousOn.cfc_of_mem_nhdsSet (s := univ) f (by simp) continuousOn_id
      (fun _ h => h.1.isHermitian) hc.continuousOn
  exact (hh _ (Complex.continuous_re.comp (scalarEdge_cont t))).add
    ((continuousOn_const (c := Complex.I)).smul (hh _ (Complex.continuous_im.comp (scalarEdge_cont t))))

theorem edgePower_diag {ρ : Op A} (h : ρ.IsHermitian) (t : ℝ) :
    edgePower ρ t = Unitary.conjStarAlgAut ℂ _ h.eigenvectorUnitary
      (diagonal (fun i => scalarEdge t (h.eigenvalues i))) := by
  rw [edgePower,h.cfc_eq,h.cfc_eq,IsHermitian.cfc,IsHermitian.cfc,← map_smul,← map_add]
  rw [← diagonal_smul,diagonal_add]
  congr 2
  funext i
  change (↑(scalarEdge t (h.eigenvalues i)).re : ℂ) +
    Complex.I * (↑(scalarEdge t (h.eigenvalues i)).im : ℂ) = _
  rw [mul_comm Complex.I]
  exact Complex.re_add_im _

theorem edgePower_time {ρ : Op A} (h : State ρ) : Continuous (edgePower ρ) := by
  have he : edgePower ρ = fun t => Unitary.conjStarAlgAut ℂ _ h.1.isHermitian.eigenvectorUnitary
      (diagonal (fun i => scalarEdge t (h.1.isHermitian.eigenvalues i))) :=
    funext (edgePower_diag h.1.isHermitian)
  rw [he]
  let U := Unitary.conjStarAlgAut ℂ _ h.1.isHermitian.eigenvectorUnitary
  have hu : Continuous U := LinearMap.continuous_of_finiteDimensional U.toStarAlgHom.toLinearMap
  apply hu.comp (f := fun t => diagonal (fun i => scalarEdge t (h.1.isHermitian.eigenvalues i)))
  apply continuous_matrix
  intro i j
  by_cases he : i = j
  · subst j
    simp only [diagonal_apply_eq]
    exact scalarEdge_time _
  · simpa only [diagonal_apply_ne _ he] using
      (continuous_const : Continuous (fun _ : ℝ => (0:ℂ)))

end Barrier

