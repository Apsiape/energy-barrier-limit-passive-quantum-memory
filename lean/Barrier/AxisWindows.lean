import Barrier.LogRemoval
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
open TwoD TwoD.B
namespace Barrier.Thermal.Band
open Planar Schatten Visible
set_option linter.unusedSectionVars false
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S} {h : Interaction d}
variable {μ : Micro} {L : ℕ} {periodic : Bool} {loc : S → Point μ L}
variable {R P U : Finset S} {i : Bool} {a b x y : Fin L} {r s t u k g w : ℕ}

def offsetSite (x : Fin L) (n : ℕ) (v : Bool × Bool) : Fin L :=
  let m := candidate x (r := n) (v.1,v.2,⟨n,Nat.lt_succ_self _⟩)
  if hx : m < L then ⟨m,hx⟩ else x

theorem site_offset (periodic : Bool) (x y : Fin L) :
    ∃ v : Bool × Bool, offsetSite x (distAxis periodic x y) v = y := by
  let n := x.val-y.val + (y.val-x.val)
  by_cases he : distAxis periodic x y = n
  · rw [he]
    by_cases hx : x.val ≤ y.val
    · refine ⟨(true,true),?_⟩
      have h : x.val+n = y.val := by dsimp [n]; omega
      simp [offsetSite,candidate,h]
    · refine ⟨(true,false),?_⟩
      have h : x.val-n = y.val := by dsimp [n]; omega
      simp [offsetSite,candidate,h]
  have he' : distAxis periodic x y = L-n := by
    change (if periodic then min n (L-n) else n) ≠ n at he
    change (if periodic then min n (L-n) else n) = L-n
    split at he <;> split <;> first | contradiction | omega
  rw [he']
  by_cases hx : x.val ≤ y.val
  · refine ⟨(false,false),?_⟩
    have h : x.val+L-(L-n) = y.val := by dsimp [n]; omega
    simp [offsetSite,candidate,h]
  · refine ⟨(false,true),?_⟩
    have h : x.val+(L-n)-L = y.val := by dsimp [n]; omega
    simp [offsetSite,candidate,h]

def axisWindow (i : Bool) (a : Fin L) (s k r : ℕ) :=
  Finset.univ.image fun v : (Bool × Bool) × Fin (2*r+1) =>
    (i,offsetSite a (s+(k-r)+v.2.val) v.1)

theorem axisWindow_card (i : Bool) (a : Fin L) (s k r : ℕ) :
    (axisWindow i a s k r).card ≤ 4*(2*r+1) := by
  apply Finset.card_image_le.trans
  simp

theorem axisWindow_mem (i : Bool) (hr : r ≤ k)
    (hw : Window k r (distAxis periodic a x - s)) :
    (i,x) ∈ axisWindow i a s k r := by
  obtain ⟨v,hv⟩ := site_offset periodic a x
  unfold Window at hw
  let j : Fin (2*r+1) := ⟨distAxis periodic a x - (s+(k-r)),by omega⟩
  have hj : s+(k-r)+j.val = distAxis periodic a x := by dsimp [j]; omega
  exact Finset.mem_image.mpr ⟨(v,j),Finset.mem_univ _,by simp [hj,hv]⟩

end Barrier.Thermal.Band


