import Barrier.RemoteShift
noncomputable section
open Matrix MeasureTheory Filter Topology NormedSpace
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
open TwoD TwoD.B
namespace Barrier.Remote
open Block Broad
open Propagation Schatten SquareTrace
set_option linter.unusedSectionVars false
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S} {h : Interaction d}
variable {P Q X F : Finset S} {A B T V : Alg d} {a : Bounds} {β u v c b r t : ℝ}
variable {φ : Alg d →L[ℂ] ℂ} {n k : ℕ}

open Thermal Thermal.Band Thermal.Visible LightCone
variable {μ : Micro} {L : ℕ} {periodic : Bool} {loc : S → Point μ L}
variable {R : Finset S} {ℓ : S → ℕ} {w m : ℕ} {i l : Fin h.count}
variable {I J : Finset (Fin h.count)}


theorem internal_part (h : Interaction d) (R : Finset S) (ℓ : S → ℕ) (w : ℕ) (β : ℝ) :
    total h β (part h (kept h ℓ w) (below R ℓ (25*w))) =
      Schatten.inside h β (below R ℓ (25*w)) := by
  let F := below R ℓ (25*w)
  have he : part h (kept h ℓ w) F = Finset.univ.filter fun i => h.supp i ⊆ F := by
    ext i
    simp only [part,Finset.mem_filter,Finset.mem_univ,true_and]
    refine ⟨And.right,fun hi => ⟨Finset.mem_compl.mpr ?_,hi⟩⟩
    intro hc
    obtain ⟨x,hx,ht⟩ := (crossing_iff.mp hc).2
    exact ht.not_ge (mem_below.mp (hi hx)).2
  rw [he,total,Finset.sum_filter,inside_eq]

theorem residual (hh : Physical μ L periodic loc h R) (ℓ : S → ℕ) (w : ℕ) :
    let F := below R ℓ (25*w)
    Supported d Fᶜ (total h μ.β (kept h ℓ w) - centered h μ.β F) := by
  let F := below R ℓ (25*w)
  have he : Supported d Fᶜ (total h μ.β (kept h ℓ w) -
      total h μ.β (part h (kept h ℓ w) F)) := by
    apply split_boltz _ _
    intro i hi
    rcases same_side (Finset.mem_compl.mp hi) with hl|hr
    · exact Or.inl fun x hx => mem_below.mpr ⟨hh.live i hx,hl x hx⟩
    exact Or.inr fun x hx => Finset.mem_compl.mpr fun hz => (hr x hx).not_ge (mem_below.mp hz).2
  rw [internal_part] at he
  dsimp only
  rw [centered,sub_sub_eq_add_sub,add_sub_right_comm]
  exact support_add he (support_mono (inside_support _ _ _) (Finset.empty_subset _))

theorem restore (hh : Physical μ L periodic loc h R) {p : ℝ}
    (h₀ : Single P Q (below R ℓ (25*w))
      (boltz t (centered h μ.β (below R ℓ (25*w)))) p c) :
    Single P Q (below R ℓ (25*w)) (boltz t (total h μ.β (kept h ℓ w))) p c := by
  let F := below R ℓ (25*w)
  let A := total h μ.β (kept h ℓ w)
  let B := centered h μ.β F
  have he : Supported d Fᶜ (A-B) := residual hh ℓ w
  have hd := (commute_outside (centered_support h μ.β F) he).symm
  have hf := flow_split hd ((-t:ℝ):ℂ)
  rw [flow_real,flow_real,flow_real,neg_neg,sub_add_cancel] at hf
  rw [hf]
  exact h₀.exterior (boltz_support he _)

end Barrier.Remote


