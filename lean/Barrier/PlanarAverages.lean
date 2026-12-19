import Barrier.FilterCompare
/- Adapted from square-tori LaneB/Averages.lean, DOI 10.5281/zenodo.25365332. -/
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
open TwoD TwoD.B
namespace Barrier.Planar
open LightCone
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

theorem supported_mono {s t : Finset S} {X : Alg d} (h : s ⊆ t)
    (hx : Supported d s X) : Supported d t X := Schatten.support_mono hx h

def projectOnto (d : Sites S) (s : Finset S) : Alg d →L[ℂ] Alg d :=
  Schatten.averageMap d sᶜ

theorem project_support (s : Finset S) (X : Alg d) : Supported d s (projectOnto d s X) := by
  change Supported d s (averageOut sᶜ X)
  simpa only [compl_compl] using avg_support sᶜ X

theorem project_fixed {s : Finset S} {X : Alg d} (h : Supported d s X) :
    projectOnto d s X = X := avg_fixed (s := sᶜ) (by simpa only [compl_compl])

theorem project_norm (s : Finset S) (X : Alg d) : ‖projectOnto d s X‖ ≤ ‖X‖ :=
  avg_norm _ _

theorem project_inter (s t : Finset S) (X : Alg d) :
    projectOnto d (s ∩ t) X = projectOnto d s (projectOnto d t X) := by
  change averageOut (s ∩ t)ᶜ X = averageOut sᶜ (averageOut tᶜ X)
  rw [avg_union,show (s ∩ t)ᶜ = sᶜ ∪ tᶜ by ext; simp]

theorem inter_bound (s t : Finset S) (X : Alg d) :
    ‖X - projectOnto d (s ∩ t) X‖ ≤ ‖X-projectOnto d s X‖ + ‖X-projectOnto d t X‖ := by
  rw [project_inter]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (projectOnto d s X) _).trans
  rw [← map_sub]
  exact add_le_add le_rfl (project_norm _ _)

end Barrier.Planar

