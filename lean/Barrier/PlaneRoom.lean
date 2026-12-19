import Barrier.PlanePieces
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

/-- A room layer starts at depth u, including its two faces in each direction. -/
def shellAt (a b : Point μ L) (u W : ℕ) : Set (Point μ L) :=
  {y | (∀ i, (a i).val+u ≤ (y i).val ∧ (y i).val+u ≤ (b i).val) ∧
    ∃ i, (y i).val < (a i).val+u+100*W ∨ (b i).val < (y i).val+u+100*W}

theorem shell_shape {n : ℕ} (hb : ∀ i, (b i).val ≤ (a i).val+n) (hn : (n:ℝ) ≤ 4*H)
    (hs : (shellAt a b u W).Nonempty) : PieceShape μ L W H (shellAt a b u W) := by
  obtain ⟨z,hz,_⟩ := hs
  let a' : Point μ L := fun i => ⟨(a i).val+u,by have := hz i; have := (z i).isLt; omega⟩
  let b' : Point μ L := fun i => ⟨(b i).val-u,by have := (b i).isLt;omega⟩
  have he : shellAt a b u W = layer a' b' (100*W) := by
    ext y
    simp only [shellAt,layer,rect,Set.mem_ofPred_eq,a',b']
    refine and_congr (forall_congr' (fun i => ?_)) (exists_congr fun i => ?_)
    · have := hz i
      omega
    · have := hz i
      omega
  rw [he]
  apply PieceShape.shell _ _ n _ _ hn
  · intro i
    have := hz i
    simp only [a',b']
    omega
  · intro i
    have := hb i
    simp only [a',b']
    omega

end Plane

end Barrier.Shell


