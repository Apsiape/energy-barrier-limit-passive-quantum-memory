import Barrier.AttachError

noncomputable section
open Matrix TwoD Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier
set_option linter.unusedSectionVars false
variable {A B S : Type} [Fintype A] [Fintype B] [Fintype S]
  [DecidableEq A] [DecidableEq B] [DecidableEq S]

open TwoD.B Schatten
namespace Ancilla
variable {d : Sites S} {P Q : Finset S} {h : Interaction d}
variable {μ : Micro} {L : ℕ} {periodic : Bool} {loc : S → Point μ L}
variable [Nonempty A]

variable {p s β v : ℝ} {m : ℕ}

open Propagation
variable {X Y : Finset S} {u : ℝ}


/-- F, Y without X, X, with F containing the reference and the sites outside Y. -/
def cutEquiv (A : Type) [Fintype A] [Nonempty A] (d : Sites S) (hx : X ⊆ Y) :
    Triple (sites A d) (here Y)ᶜ (here X) ≃ A × Config d :=
  (siteGrouping (sites A d) (here_in hx)).trans (split A d)

/-- Interior CMI of the original state, uniformly over finite reference types. -/
theorem attached_cut (hl : LocalBounds μ L periodic loc h) (hL : 0 < L)
    (hx : X ⊆ Y) (hs : μ.r ≤ s) (hp : region periodic loc Y (2*s) ⊆ P)
    (hu : μ.r ≤ u) (hd : ∀ x ∈ X, x ∉ region periodic loc Yᶜ u)
    (hm : patchThreshold (budget μ) s ≤ m) {ρ : Op (A × Config d)} (hρ : State ρ) :
    let e := cutEquiv A d hx
    let b := uniformBounds (budget μ)
    cmi (ρ.submatrix e e) ≤ markovScale b * (X.card * Real.exp (-markovRate b μ.r * u)) +
      12*(1+X.card*(μ.dim:ℝ))*(inputError periodic loc P Y s m h ρ)^(3/4:ℝ) := by
  let a : Point μ L := fun _ => ⟨0,hL⟩
  have hp' : region periodic (place loc a) (here Y)ᶜᶜ (2*s) ∩ here Finset.univ ⊆ here P := by
    rw [compl_compl,region_here]
    exact here_mono hp
  have ht : State (QIT.reindexHom (split A d) ρ) := hρ.relabel _
  have hh := interior_bound (physical_sites A hl a)
    (here_mono (Finset.subset_univ P)) (far_in Y) (here_in hx) hs hp' hu (far_from a hd) hm ht
  dsimp only at hh
  rw [card_here,error_here _ _ _ _ _ _ _ _ hρ] at hh
  exact hh

end Ancilla
end Barrier

