import Barrier.PlanarAxis

noncomputable section
open Matrix TwoD TwoD.B
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier.Planar
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
set_option linter.unusedSectionVars false

variable {μ : Micro} {L : ℕ} {periodic : Bool} {loc : S → Point μ L}


def first (μ : Micro) : Fin μ.D := ⟨0,by have := μ.high; omega⟩
def second (μ : Micro) : Fin μ.D := ⟨1,by have := μ.high; omega⟩

theorem axis_cases (hD : μ.D = 2) (i : Fin μ.D) : i = first μ ∨ i = second μ := by
  simp only [Fin.ext_iff,first,second]
  omega

def offset (a z : Point μ L) (i : Fin μ.D) := ((a i).val:ℤ) - (z i).val

def diag (steep : Bool) (a z : Point μ L) :=
  diagonalStep steep (offset a z (first μ)) (offset a z (second μ))

def profile (periodic : Bool) (loc : S → Point μ L) (z : Point μ L) (steep : Bool) (x : S) :=
  spanLen periodic L (diag steep (loc x) z)

theorem diag_diff (steep : Bool) (a c z : Point μ L) :
    diag steep a z - diag steep c z = diag steep a c := by
  cases steep <;> simp [diag,diagonalStep,offset] <;> ring

theorem origin_window (periodic : Bool) (loc : S → Point μ L) (z : Point μ L)
    (steep : Bool) {x y : S} {r : ℕ}
    (h : ∀ i, distAxis periodic (loc x i) (loc y i) ≤ r) :
    y ∈ window (profile periodic loc z steep) (profile periodic loc z steep x) (3*r) := by
  have ht (i) : spanLen periodic L (offset (loc x) (loc y) i) ≤ r := by
    rw [offset,span_axis]
    exact h i
  have he : spanLen periodic L (diag steep (loc x) z - diag steep (loc y) z) ≤ 3*r := by
    rw [diag_diff]
    exact diagonal_window _ _ _ (ht _) (ht _)
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(span_window he).symm⟩

def radius (periodic : Bool) (loc : S → Point μ L) (z : Point μ L) (m : ℕ) :=
  Finset.univ.filter fun x => ∀ i, distAxis periodic (loc x i) (z i) ≤ m

def joint (periodic : Bool) (loc : S → Point μ L) (z : Point μ L) :=
  paired (profile periodic loc z false) (profile periodic loc z true)

theorem radius_in (periodic : Bool) (loc : S → Point μ L) (z : Point μ L) (m : ℕ) :
    radius periodic loc z m ⊆ zone (joint periodic loc z) (3*m) := by
  intro x hx
  have ht (i) : spanLen periodic L (offset (loc x) z i) ≤ m := by
    rw [offset,span_axis]
    exact (Finset.mem_filter.mp hx).2 i
  apply mem_zone.mpr
  exact max_le (diagonal_window false periodic L (ht _) (ht _))
    (diagonal_window true periodic L (ht _) (ht _))

theorem radius_out (hD : μ.D = 2) (periodic : Bool) (loc : S → Point μ L)
    (z : Point μ L) (m : ℕ) :
    zone (joint periodic loc z) m ⊆ radius periodic loc z (3*m) := by
  intro x hx
  have hd : max (profile periodic loc z false x) (profile periodic loc z true x) ≤ m :=
    (mem_zone (p := joint periodic loc z) (x := x)).mp hx
  have ht := diagonal_inverse periodic L (offset (loc x) z (first μ)) (offset (loc x) z (second μ))
    (max_le_iff.mp hd).1 (max_le_iff.mp hd).2
  simp only [offset,span_axis] at ht
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun i => ?_⟩
  rcases axis_cases hD i with rfl|rfl
  · exact ht.1
  exact ht.2

end Barrier.Planar

