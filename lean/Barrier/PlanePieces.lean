import Barrier.PlanePanel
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

inductive PieceShape (μ : Micro) (L W : ℕ) (H : ℝ) : Set (Point μ L) → Prop
  | shell (a b : Point μ L) (n : ℕ)
      (order : ∀ i, (a i).val ≤ (b i).val)
      (bound : ∀ i, (b i).val ≤ (a i).val+n) (size : (n:ℝ) ≤ 4*H) :
      PieceShape μ L W H (layer a b (100*W))
  | panel (a b : Point μ L) (n : ℕ)
      (order : ∀ i, (a i).val ≤ (b i).val)
      (bound : ∀ i, (b i).val ≤ (a i).val+n) (size : (n:ℝ) ≤ 4*H)
      (narrow : ∃ i, (b i).val < (a i).val+200*W) :
      PieceShape μ L W H (rect a b)
  | slab (i : Fin μ.D) (x y : Fin L) (order : x.val ≤ y.val)
      (narrow : y.val ≤ x.val+200*W) (size : (L:ℝ) ≤ 4*H) :
      PieceShape μ L W H (stripe i x y)

def reachFactor := 800+depthFactor

def testWidth (W : ℕ) (H : ℝ) := ⌊reachFactor*W*Real.log H⌋₊

theorem width_le (hH : 0 < H) (hl : 1 ≤ Real.log H) :
    transverse W H ≤ testWidth W H := by
  apply Nat.le_floor
  unfold transverse reach standard reachFactor
  have hd := depth_le hH hl
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,
    Nat.cast_mul,Nat.cast_ofNat,Nat.cast_ofNat,Nat.cast_ofNat]
  have h₀ := Nat.cast_nonneg (α := ℝ) W
  linarith [mul_le_mul_of_nonneg_right hd h₀, mul_le_mul_of_nonneg_right hl h₀]

theorem piece_enclosure (q : Valid μ W p H C) {V : Set (Point μ L)} (hs : PieceShape μ L W H V) :
    Enclosure periodic loc R W H (occupied loc R V) (tests periodic loc R V (testWidth W H)) := by
  have hw := q.parameters.width
  have hD := q.parameters.plane
  have he : Enclosure periodic loc R W H (occupied loc R V)
      (tests periodic loc R V (transverse W H)) := by
    cases hs with
    | shell a b n ho hb hn => exact side_enclosure hD ho hb hn (by omega) (by omega)
    | panel a b n ho hb hn hk => exact panel_enclosure hD ho hb hn hk
    | slab i x y ho hy hL => exact stripe_enclosure hD hL i x y ho hy
  have hi : tests periodic loc R V (transverse W H) ⊆ tests periodic loc R V (testWidth W H) := by
    intro z hz
    obtain ⟨hr,y,hy,h⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨hr,y,hy,fun i => (h i).trans (width_le q.positive q.log)⟩
  cases he with
  | sides E n ho hb hn hp hu => exact .sides E n ho hb hn hp (hu.trans hi)
  | whole i a hL hp hu => exact .whole i a hL hp (hu.trans hi)

end Plane

end Barrier.Shell


