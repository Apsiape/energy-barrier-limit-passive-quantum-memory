import Barrier.WideHalves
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


theorem sub_pad (hc : M ⊆ P)
    (hu : pad periodic loc R P ((l+1)*m) ⊆ U) :
    pad periodic loc R (pad periodic loc R M m) (l*m) ⊆ U := by
  apply Finset.Subset.trans _ hu
  exact pad_add (pad_mono hc (le_refl m)) (by rw [add_mul,one_mul,add_comm])

theorem strip_tree (hh : Physical μ L periodic loc h R)
    (hav : Available periodic loc h R U m p) (hb : Box periodic loc U a n)
    (hne : i ≠ j) (hw : 47*m ≤ u) (hr : P ⊆ R)
    (hu : pad periodic loc R P (l*m) ⊆ U)
    (hf : Strip periodic loc P a b i s) (hs : s+l*m ≤ u)
    (ht : Segment periodic loc P a j r (2^l)) :
    WideTree U μ.D p (μ.β • energy h) Remote.bill P l ((l+1)*charge μ n u) := by
  induction l generalizing P r s with
  | zero =>
    have hp := (pad_self _ _ hr _).trans hu
    rw [zero_add,one_mul]
    exact .leaf hp (seam_count hh (hb.mono hp) hne hf ht (by omega) (by simp))
  | succ l ih =>
    let D := half periodic loc P a j (r+2^l) m
    let G := middle periodic loc P a j (r+2^l) m
    have hp := (pad_self _ _ hr _).trans hu
    have hg : G ⊆ P := Finset.filter_subset _ _
    have hG := seam_count hh (hb.mono (hg.trans hp)) hne
      (show Strip periodic loc G a b i s from fun x hx => hf _ (hg hx))
      (middle_seg periodic loc P a j (r+2^l) m) (by omega : s ≤ u) (by omega)
    rw [pow_succ'] at ht
    rw [Nat.succ_mul l] at hs
    refine .node (k := (l+1)*charge μ n u) (Finset.univ : Finset Bool)
      D (fun v => pad periodic loc R (D v) m) (fun v => pad periodic loc R (D v) (47*m))
      (half_cover _ _ _ _ _ _ _) (hg.trans hp) ?_ (by simpa using μ.high)
      (fun _ _ _ _ => half_sep _ _ _ _ _ _ _ _) (fun _ _ => hav _ (half_sub.trans hp)) ?_
    · rw [Nat.succ_mul (l+1),add_comm _ (charge μ n u)]
      exact Nat.add_le_add_right hG _
    intro v _
    obtain ⟨r',hr'⟩ := half_seg ht R m v
    exact ih pad_sub (sub_pad half_sub hu) (hf.enlarge half_sub R m) (by omega) hr'

end Barrier.Wide


