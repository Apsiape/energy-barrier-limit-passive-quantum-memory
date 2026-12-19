import Barrier.WideFixed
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


def budget (μ : Micro) (n u : ℕ) := (μ.D^2 + 48) * charge μ n u

theorem sharp_tree (hh : Physical μ L periodic loc h R) (hav : Available periodic loc h R U m p)
    (hb : Box periodic loc U a n) (hn : n ≤ 2^l) (hm : 0 < m) (hr : P ⊆ R)
    (hu : pad periodic loc R P ((l+1)*m) ⊆ U)
    (hf : ∀ x ∈ P, ∃ i, OnFace periodic a b (loc x) i s)
    (hs : s+(l+47)*m ≤ u) :
    WideTree U μ.D p (μ.β • energy h) Remote.bill P (l+1) (budget μ n u) := by
  rw [add_mul] at hs
  have hp := (pad_self _ _ hr _).trans hu
  let D := face periodic loc P a b s m
  refine .node (k := (l+1)*mixed μ n u m) Finset.univ D
    (fun i => pad periodic loc R (D i) m) (fun i => pad periodic loc R (D i) (47*m))
    (front_cover hf (by omega : s+47*m ≤ u)) (joint_sub.trans hp)
    ?_ (by simp)
    (fun _ _ _ _ hne => face_far hne) (fun _ _ => hav _ (face_sub.trans hp)) ?_
  · rw [budget,add_mul (μ.D^2)]
    apply Nat.add_le_add (joint_count hh (hb.mono hp) b u)
    apply mixed_bound μ n hm
    rw [add_mul,one_mul]
    omega
  intro i _
  obtain ⟨j,hj⟩ := transverse i
  have ht : pad periodic loc R (pad periodic loc R (D i) m) (l*m) ⊆ U :=
    sub_pad face_sub hu
  have he := (pad_self _ _ pad_sub _).trans ht
  have h₀ : Strip periodic loc (D i) a b i s :=
    fun _ hx => (Finset.mem_filter.mp hx).2.1
  refine fixed_tree hh hav hb hj pad_sub ht
    (h₀.enlarge (Finset.Subset.refl _) R m) (by omega) (r := 0) ?_
  exact fun x hx => ⟨Nat.zero_le _,by simpa only [zero_add] using (hb _ (he hx) j).trans hn⟩

end Barrier.Wide


