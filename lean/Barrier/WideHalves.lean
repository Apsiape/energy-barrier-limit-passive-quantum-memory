import Barrier.WideSeam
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


def middle (periodic : Bool) (loc : S → Point μ L) (P : Finset S) (a : Point μ L)
    (j : Fin μ.D) (r m : ℕ) :=
  P.filter fun x => distAxis periodic (a j) (loc x j) ≤ r+47*m ∧
    r ≤ distAxis periodic (a j) (loc x j)+47*m

def half (periodic : Bool) (loc : S → Point μ L) (P : Finset S) (a : Point μ L)
    (j : Fin μ.D) (r m : ℕ) (v : Bool) :=
  P.filter fun x => if v then r+47*m < distAxis periodic (a j) (loc x j)
    else distAxis periodic (a j) (loc x j)+47*m < r

theorem half_sub {v : Bool} : half periodic loc P a j r m v ⊆ P := Finset.filter_subset _ _

theorem half_cover (periodic : Bool) (loc : S → Point μ L) (P : Finset S) (a : Point μ L)
    (j : Fin μ.D) (r m : ℕ) :
    P ⊆ middle periodic loc P a j r m ∪ Finset.univ.biUnion (half periodic loc P a j r m) := by
  intro x hx
  simp only [Finset.mem_union,middle,half,Finset.mem_filter,hx,true_and,Finset.mem_biUnion,
    Finset.mem_univ,Bool.exists_bool,Bool.false_eq_true,ite_false,ite_true]
  omega

theorem middle_seg (periodic : Bool) (loc : S → Point μ L) (P : Finset S) (a : Point μ L)
    (j : Fin μ.D) (r m : ℕ) :
    Segment periodic loc (middle periodic loc P a j r m) a j (r-47*m) (94*m) := by
  intro x hx
  obtain ⟨_,ha,hb⟩ := Finset.mem_filter.mp hx
  constructor <;> omega

theorem half_sep (periodic : Bool) (loc : S → Point μ L) (P R : Finset S) (a : Point μ L)
    (j : Fin μ.D) (r m : ℕ) {v v' : Bool} (hne : v ≠ v') :
    Disjoint (pad periodic loc R (half periodic loc P a j r m v) (47*m))
      (half periodic loc P a j r m v') := by
  apply Finset.disjoint_left.mpr
  intro x hx hx'
  obtain ⟨_,y,hy,he⟩ := mem_pad.mp hx
  have ha := adjacent he a j
  have hb := adjacent he.symm a j
  cases v <;> cases v' <;> simp [half] at hx' hy hne <;> omega

theorem half_seg (hs : Segment periodic loc P a j r (2*t)) (R : Finset S) (m : ℕ) (v : Bool) :
    ∃ u, Segment periodic loc (pad periodic loc R (half periodic loc P a j (r+t) m v) m)
      a j u t := by
  refine ⟨if v then r+t+m else r-m,fun x hx => ?_⟩
  obtain ⟨_,y,hy,he⟩ := mem_pad.mp hx
  have ha := adjacent he a j
  have hb := adjacent he.symm a j
  obtain ⟨hl,hu⟩ := hs y (half_sub hy)
  cases v <;> simp [half] at hy ⊢ <;> omega

end Barrier.Wide


