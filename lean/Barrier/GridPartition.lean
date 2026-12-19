import Barrier.GridPair
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
open TwoD TwoD.B
namespace Barrier.Grid
open Shell Shell.Plane Propagation
set_option linter.unusedSectionVars false
variable {μ : Micro} {L n h w r : ℕ} {periodic : Bool} {x y : Fin L} {i j : Fin n}
  {p q : Point μ L} {V U : Set (Point μ L)} {c b : Bool}

variable {a d : Fin μ.D → Fin n} {s t : ℕ} {k l : Fin μ.D}

theorem reserve_bound (μ : Micro) (hn : 0 < n) (hw : 0 < w) (hm : n*h ≤ L) :
    (remainder (pieces μ L n w)).ncard * h^2 ≤ μ.D^2 * (300*w)^2 * L^μ.D := by
  calc
    _ ≤ μ.D^2 * ((n*(300*w))^2 * L^(μ.D-2)) * h^2 :=
      Nat.mul_le_mul_right _ (count μ hn hw)
    _ = μ.D^2 * (300*w)^2 * (L^(μ.D-2) * (n*h)^2) := by ring
    _ ≤ μ.D^2 * (300*w)^2 * (L^(μ.D-2) * L^2) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm _))
    _ = _ := by rw [← pow_add,Nat.sub_add_cancel μ.high]

theorem long (μ : Micro) (hw : 0 < w) (hs : 300*w ≤ h) (hh : h < L) :
    Nonempty (Layout μ L h w) := by
  obtain ⟨hn,hm,hl,hu⟩ := quotient (by omega : 0 < h) hh.le
  have hc := hs.trans hl
  refine ⟨⟨pieces μ L (L/h) w,fun hv hne => member_shape hc hu hv hne,
    fun hv hg hp hq => member_unique hw hc hv hg hp hq,
    fun hv hg hp hq hd => member_apart hw hc hv hg hp hq hd rfl,?_⟩⟩
  rw [ite_eq_left hh]
  exact reserve_bound μ hn hw hm

/-- A lattice partition for every side length, before restricting to physical sites. -/
theorem partition (μ : Micro) (L : ℕ) (hw : 0 < w) (hs : 300*w ≤ h) :
    Nonempty (Layout μ L h w) := by
  rcases le_or_gt L h with hL|hL
  · exact short μ hL hw
  · exact long μ hw hs hL

end Barrier.Grid


