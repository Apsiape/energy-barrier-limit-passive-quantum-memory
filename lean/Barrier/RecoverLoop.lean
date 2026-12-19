import Barrier.RecoverEcho
/- Adapted from LaneB/Smoothed of the square-tori release, DOI 10.5281/zenodo.25365332. -/
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
open TwoD TwoD.B
namespace Barrier.Thermal.Visible
open LightCone Schatten SquareTrace
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

def dressedLoop (A B : Op ι) (P : Op ι) (z : ℂ) :=
  ((boltz (1/2) A) * (echoZ A B z)) * P *
    ((echoZ B A z) * (boltz (1/2) A)⁻¹)

def smoothRec (A B : Op ι) (P : Op ι) := smearAt 0 (fun t => dressedLoop A B P t)

def orbit (A B : Op ι) (C : Op ι) (t : ℝ) :=
  (relativeWave A B t) * C * (relativeWave B A t)

theorem loop_diff (A B : Op ι) (P : Op ι) :
    Differentiable ℂ (dressedLoop A B P) := by
  unfold dressedLoop
  exact (((differentiable_const _).mul (echoZ_diff A B)).mul_const _).mul
    ((echoZ_diff B A).mul_const _)

theorem loop_bound {A B : Op ι} (ha : A.IsHermitian) (hb : B.IsHermitian) (P : Op ι) :
    stripHalf (dressedLoop A B P) :=
  stripHalf_mul (stripHalf_mul (stripHalf_mul (stripHalf_const _)
    (echoZ_bound ha hb)) (stripHalf_const P))
    (stripHalf_mul (echoZ_bound hb ha) (stripHalf_const _))

theorem loop_edge {A B : Op ι} (ha : A.IsHermitian) (hb : B.IsHermitian) (P : Op ι) (t : ℝ) :
    dressedLoop A B P (t+↑((1:ℝ)/2)*Complex.I) =
    orbit A B ((boltz (1/2) B) * P * (boltz (1/2) B)⁻¹) t := by
  rw [dressedLoop,echoZ_edge,echoZ_edge_inv ha hb,orbit]
  simp only [mul_assoc]

theorem smooth_shift {A B : Op ι} (ha : A.IsHermitian) (hb : B.IsHermitian) (P : Op ι) :
    smoothRec A B P = smearAt (1/2)
      (orbit A B ((boltz (1/2) B) * P * (boltz (1/2) B)⁻¹)) := by
  rw [smoothRec,← kernel_shift (loop_diff A B P) (loop_bound ha hb P)
    (by norm_num : |(1:ℝ)/2| ≤ 1/2)]
  simp_rw [loop_edge ha hb]

theorem smooth_recovery {A B Y W : Alg d}
    (ha : A.IsHermitian) (hb : B.IsHermitian) (hy : IsUnit Y) (hw : IsUnit W) :
    smoothRec A B (priorRec (boltz (1/2) B) Y W) =
      smearAt (1/2) (orbit A B (shortRec (boltz (1/2) B) Y W)) := by
  rw [smooth_shift ha hb,short_first (boltz_pd hb _).isUnit hy hw]

theorem loop_integrable {A B : Op ι} (ha : A.IsHermitian) (hb : B.IsHermitian) (P : Op ι) :
    Integrable (fun t : ℝ => lineK 0 t • dressedLoop A B P t) := by
  obtain ⟨C,_,h⟩ := loop_bound ha hb P
  exact smear_int (by norm_num) ((loop_diff A B P).continuous.comp Complex.continuous_ofReal)
    (fun t => h t (by simp))

end Barrier.Thermal.Visible


