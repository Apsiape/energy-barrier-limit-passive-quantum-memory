import Barrier.ResolutionPatch
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
open TwoD TwoD.B
namespace Barrier.Resolution
open Shell Shell.Plane Nested.Growth Wide Broad
open Thermal Thermal.Band Propagation
open Planar Schatten Visible
set_option linter.unusedSectionVars false
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S} {h : Interaction d}
variable {μ : Micro} {L : ℕ} {periodic : Bool} {loc : S → Point μ L}
variable {R P U : Finset S} {i j : Fin μ.D} {a b : Point μ L} {x y : S} {M N : Finset S} {r s t u k g w m n l : ℕ} {p : ℝ}


open Thermal.Band.PlanarScale
variable {V : Set (Point μ L)} {c C H : ℝ}

def outer (μ : Micro) (C c H : ℝ) :=
  ⌊(depthFactor+18) * (span μ C c H:ℝ) * Real.log H⌋₊

theorem Valid.reach_le (q : Valid μ C c H) :
    radius μ C c H ≤ outer μ C c H := by
  have ht : (Plane.width c H:ℝ) ≤ span μ C c H :=
    Nat.cast_le.mpr (span_ge μ q.data.power q.data.log _)
  have hd : (Wide.levels H:ℝ) ≤ depthFactor*Real.log H :=
    PlanarScale.depth_le (zero_lt_one.trans_le q.data.positive) q.data.log
  have hs := Nat.cast_nonneg (α := ℝ) (span μ C c H)
  apply Nat.le_floor
  unfold radius Wide.reach
  push_cast
  linarith [mul_le_mul_of_nonneg_right hd hs,mul_le_mul_of_nonneg_right q.data.log hs]

theorem test_mono (p : ℝ) (T : Tests d) (K ρ : Alg d) (hr : P ⊆ U) :
    testSum p T K ρ P ≤ testSum p T K ρ U :=
  Finset.sum_le_sum_of_subset_of_nonneg hr (fun _ _ _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem Valid.patch_test (q : Valid μ C c H) (T : Tests d) (K ρ : Alg d) (V : Set (Point μ L))
    (periodic : Bool) (loc : S → Point μ L) (R : Finset S) (p : ℝ) :
    patchCost p T K (tests periodic loc R V (radius μ C c H)) (target p K ρ) ≤
    Real.sqrt (testSum p T K ρ (tests periodic loc R V (outer μ C c H))) := by
  apply Real.sqrt_le_sqrt
  apply test_mono
  intro x hx
  obtain ⟨hr,y,hy,he⟩ := Finset.mem_filter.mp hx
  exact Finset.mem_filter.mpr ⟨hr,y,hy,fun i => (he i).trans q.reach_le⟩

end Barrier.Resolution


