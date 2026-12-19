import Barrier.WideCover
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


def branch (μ : Micro) (n u l : ℕ) := μ.D^2 * charge μ n u + (l+1) * charge μ n u

theorem tree (hh : Physical μ L periodic loc h R) (hav : Available periodic loc h R U m p)
    (hb : Box periodic loc U a n) (hn : n ≤ 2^l) (hr : P ⊆ R)
    (hu : pad periodic loc R P ((l+1)*m) ⊆ U)
    (hf : ∀ x ∈ P, ∃ i, OnFace periodic a b (loc x) i s)
    (hs : s+(l+47)*m ≤ u) :
    WideTree U μ.D p (μ.β • energy h) Remote.bill P (l+1) (branch μ n u l) := by
  rw [add_mul] at hs
  have hp := (pad_self _ _ hr _).trans hu
  let D := face periodic loc P a b s m
  refine .node (k := (l+1)*charge μ n u) Finset.univ D
    (fun i => pad periodic loc R (D i) m) (fun i => pad periodic loc R (D i) (47*m))
    (front_cover hf (by omega)) (joint_sub.trans hp)
    (Nat.add_le_add_right (joint_count hh (hb.mono hp) b u) _) (by simp)
    (fun _ _ _ _ hne => face_far hne) (fun _ _ => hav _ (face_sub.trans hp)) ?_
  intro i _
  obtain ⟨j,hj⟩ := transverse i
  have ht : pad periodic loc R (pad periodic loc R (D i) m) (l*m) ⊆ U :=
    sub_pad face_sub hu
  have he := (pad_self _ _ pad_sub _).trans ht
  have h₀ : Strip periodic loc (D i) a b i s :=
    fun _ hx => (Finset.mem_filter.mp hx).2.1
  refine strip_tree hh hav hb hj (by omega) pad_sub ht
    (h₀.enlarge (Finset.Subset.refl _) R m) (by omega) (r := 0) ?_
  exact fun x hx => ⟨Nat.zero_le _,by simpa only [zero_add] using (hb _ (he hx) j).trans hn⟩

end Barrier.Wide


