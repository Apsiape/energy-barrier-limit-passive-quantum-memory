import Barrier.WideSharp
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
open TwoD TwoD.B
namespace Barrier.Wide
open Thermal Thermal.Band Propagation
open Planar Schatten Visible
set_option linter.unusedSectionVars false
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S} {h : Interaction d}
variable {μ : Micro} {L : ℕ} {periodic : Bool} {loc : S → Point μ L}
variable {R P U : Finset S} {i j : Fin μ.D} {a b : Point μ L} {x y : S} {M N : Finset S} {r s t u k g w m n l : ℕ} {p : ℝ}


open Shell Shell.Plane Thermal.Band.PlanarScale
variable {V : Set (Point μ L)} {c H : ℝ}

def Encloses (periodic : Bool) (V : Set (Point μ L)) (a b : Point μ L) (n s : ℕ) :=
  ∀ y ∈ V, Near periodic a y n ∧ ∃ i, OnFace periodic a b y i s

theorem rectangle {y : Point μ L} (hy : y ∈ rect a b) (hn : (n:ℝ) ≤ 4*H)
    (he : ∀ i, (b i).val ≤ (a i).val+n) :
    Near periodic a y ⌊4*H⌋₊ := by
  intro i
  have hs := Nat.le_floor hn
  obtain ⟨h₁,h₂⟩ := hy i
  have h₃ := he i
  exact distAxis_le (by omega) (by omega)

theorem shape (periodic : Bool) (hv : PieceShape μ L w H V) :
    ∃ a b, Encloses periodic V a b ⌊4*H⌋₊ (200*w) := by
  cases hv with
  | shell a b n ho he hn =>
    refine ⟨a,b,fun y hy => ⟨rectangle hy.1 hn he,?_⟩⟩
    obtain ⟨i,hi⟩ := hy.2
    obtain ⟨h₁,h₂⟩ := hy.1 i
    refine ⟨i,?_⟩
    rcases hi with hi|hi
    · exact Or.inl (distAxis_le (by omega) (by omega))
    exact Or.inr (distAxis_le (by omega) (by omega))
  | panel a b n ho he hn hk =>
    obtain ⟨i,hi⟩ := hk
    refine ⟨a,b,fun y hy => ⟨rectangle hy hn he,i,Or.inl ?_⟩⟩
    obtain ⟨h₁,h₂⟩ := hy i
    exact distAxis_le (by omega) (by omega)
  | slab i x z ho he hn =>
    refine ⟨fun _ => x,fun _ => z,fun y hy => ⟨?_,i,Or.inl ?_⟩⟩
    · intro j
      have h := Nat.le_floor hn
      exact distAxis_le (by omega) (by omega)
    obtain ⟨h₁,h₂⟩ := hy
    change distAxis periodic x (y i) ≤ 200*w
    exact distAxis_le (by omega) (by omega)

theorem zone_pad (periodic : Bool) (loc : S → Point μ L) (R P : Finset S) (w i : ℕ) :
    zone periodic loc R P (w:ℝ) i = pad periodic loc R P (i*w) := by
  ext x
  simp only [Shell.zone,Finset.mem_inter,mem_region,mem_pad,Near,← Nat.cast_mul,
    Nat.cast_le,and_comm]

end Barrier.Wide


