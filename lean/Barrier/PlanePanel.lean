import Barrier.PlaneCover
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
open TwoD TwoD.B
namespace Barrier.Shell
open Schatten Propagation SquareTrace
set_option linter.unusedSectionVars false
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S} {h : Interaction d}
variable {μ : Micro} {L : ℕ} {periodic : Bool} {loc : S → Point μ L}
variable {R P X Y Q F : Finset S} {w u v : ℝ} {i j m : ℕ} {ρ σ : Alg d}

namespace Plane
open Thermal.Band.PlanarScale
variable {H C c p : ℝ} {W : ℕ} {U : Finset S}

open Thermal.Band Planar _root_.Barrier.Thermal.Band.Frame
variable {a b : Point μ L} {s u : ℕ} {x : S} {y : Point μ L}

theorem panel_enclosure (hD : μ.D = 2) (ho : ∀ i, (a i).val ≤ (b i).val)
    {n : ℕ} (he : ∀ i, (b i).val ≤ (a i).val+n) (hn : (n:ℝ) ≤ 4*H)
    (hk : ∃ k, (b k).val < (a k).val+200*W) :
    Enclosure periodic loc R W H (occupied loc R (rect a b))
      (tests periodic loc R (rect a b) (transverse W H)) := by
  obtain ⟨k,hk⟩ := hk
  have hh := ho k
  have h : rect a b = layer a b (200*W) := by
    ext y
    exact ⟨fun hy => ⟨hy,k,Or.inl ((hy k).2.trans_lt hk)⟩,fun hy => hy.1⟩
  rw [h]
  exact side_enclosure hD ho he hn (by omega) le_rfl

def stripe (i : Fin μ.D) (a b : Fin L) : Set (Point μ L) :=
  {y | a.val ≤ (y i).val ∧ (y i).val ≤ b.val}

theorem stripe_enclosure (hD : μ.D = 2) (hL : (L:ℝ) ≤ 4*H)
    (i : Fin μ.D) (x y : Fin L) (hxy : x.val ≤ y.val) (hy : y.val ≤ x.val+200*W) :
    Enclosure periodic loc R W H (occupied loc R (stripe i x y))
      (tests periodic loc R (stripe i x y) (transverse W H)) := by
  obtain ⟨j,rfl⟩ := axis_repr hD i
  refine .whole j x hL ?_ ?_
  · intro z hz
    obtain ⟨hr,h₁,h₂⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨hr,distAxis_le (by omega) (by omega)⟩
  · intro z hz
    obtain ⟨hr,h₁⟩ := Finset.mem_filter.mp hz
    let v : Point μ L := Function.update (loc z) (fixed μ j) x
    refine Finset.mem_filter.mpr ⟨hr,v,by simp [stripe,v];exact hxy,?_⟩
    intro k
    by_cases hk : k = fixed μ j
    · simpa [hk,v] using h₁
    · simp [v,hk,distAxis,cycleDist]

end Plane

end Barrier.Shell


