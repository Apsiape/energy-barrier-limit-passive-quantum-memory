import Barrier.WideFront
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


/-- Only the transverse interval is cut. Its seam width stays fixed. -/
def mixed (μ : Micro) (n u m : ℕ) := loadPair μ n (8*(u+1)) (8*(47*m+1))

theorem mixed_count (hh : Physical μ L periodic loc h R) (hb : Box periodic loc P a n)
    (hne : i ≠ j) (hf : Strip periodic loc P a b i s)
    (hg : Segment periodic loc P a j r t) (hs : s ≤ u) (ht : t ≤ 2*(47*m)+1) :
    P.card ≤ mixed μ n u m :=
  pair_count hh hb hne _ _ (edges_count periodic a b i u) (band_count (a j) r ht)
    (fun x hx => ⟨(hf x hx).mem hs,mem_band (hg x hx).1 (hg x hx).2⟩)


theorem mixed_bound (μ : Micro) (n : ℕ) (hm : 0 < m) (hs : (l+1)*m ≤ u) :
    (l+1) * mixed μ n u m ≤ 48 * charge μ n u := by
  have ht : (l+1)*(47*m+1) ≤ 48*(u+1) := by
    have he := Nat.mul_le_mul_left (l+1) (show 47*m+1 ≤ 48*m by omega)
    apply he.trans
    rw [← mul_assoc,mul_comm (l+1),mul_assoc]
    omega
  unfold mixed charge loadPair
  calc
    _ = (8*(u+1)*8)*((l+1)*(47*m+1))*(4*(n+1))^(μ.D-2)*μ.occupancy := by ring
    _ ≤ (8*(u+1)*8)*(48*(u+1))*(4*(n+1))^(μ.D-2)*μ.occupancy := by gcongr
    _ = _ := by ring

end Barrier.Wide


