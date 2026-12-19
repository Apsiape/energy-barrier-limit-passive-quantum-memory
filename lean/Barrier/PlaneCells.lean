import Barrier.PlaneLaw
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

def occupied (loc : S → Point μ L) (R : Finset S) (Q : Set (Point μ L)) :=
  R.filter fun x => loc x ∈ Q

def tests (periodic : Bool) (loc : S → Point μ L) (R : Finset S)
    (Q : Set (Point μ L)) (u : ℕ) :=
  R.filter fun x => ∃ y ∈ Q, ∀ i, distAxis periodic (y i) (loc x i) ≤ u

def rect (a b : Point μ L) : Set (Point μ L) :=
  {y | ∀ i, (a i).val ≤ (y i).val ∧ (y i).val ≤ (b i).val}

def layer (a b : Point μ L) (s : ℕ) : Set (Point μ L) :=
  {y | y ∈ rect a b ∧ ∃ i, (y i).val < (a i).val+s ∨ (b i).val < (y i).val+s}

def endsAt (a b : Point μ L) (i j : Bool) :=
  if j then b (fixed μ i) else a (fixed μ i)

theorem layer_frame (hD : μ.D = 2) (hs : s ≤ u) :
    occupied loc R (layer a b s) ⊆
      frame periodic loc R (endsAt a b) u u := by
  intro x hx
  obtain ⟨hr,hy,k,hk⟩ := Finset.mem_filter.mp hx
  obtain ⟨i,rfl⟩ : ∃ i, k = fixed μ i := by
    rcases axis_cases hD k with h|h
    · exact ⟨true,h⟩
    · exact ⟨false,h⟩
  refine mem_frame.mpr ⟨hr,i,?_,Or.inr (hy (fixed μ (!i)))⟩
  have h := hy (fixed μ i)
  rcases hk with hl|hl
  · exact ⟨false,by simp only [endsAt,Bool.false_eq_true,ite_false];apply distAxis_le <;> omega⟩
  · exact ⟨true,by simp only [endsAt,ite_true];apply distAxis_le <;> omega⟩

end Plane

end Barrier.Shell


