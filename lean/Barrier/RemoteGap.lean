import Barrier.InducedUniform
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


def kept (h : Interaction d) (ℓ : S → ℕ) (w : ℕ) := (crossing h ℓ (25*w))ᶜ

theorem bands_kept (hw : 0 < w) : bands h ℓ w ⊆ kept h ℓ w := by
  intro i hi
  apply Finset.mem_compl.mpr
  intro he
  obtain ⟨⟨x,hx,h₁⟩,⟨y,hy,h₂⟩⟩ := (crossing_iff.mp he)
  rcases bands_iff.mp hi with ha|ha
  · have := ha y hy
    omega
  have := ha x hx
  omega

theorem root_count (hh : Physical μ L periodic loc h R) (hl : Lipschitz periodic loc R ℓ)
    (hw : 2*⌊μ.r⌋₊ ≤ w) :
    Fintype.card (cuts h ℓ w) ≤ (below R ℓ (47*w)).card * μ.z := by
  have ht (i : cuts h ℓ w) : (h.supp i.val).Nonempty :=
    (Finset.mem_union.mp i.property).elim crossing_nonempty crossing_nonempty
  choose f hf using ht
  rw [← Finset.card_univ]
  apply roots_card hh _ f hf
  intro i _
  refine mem_below.mpr ⟨hh.live _ (hf i),?_⟩
  rcases bands_iff.mp (cuts_sub hh hl hw i.property) with hi|hi <;>
    have := hi _ (hf i) <;> omega

end Barrier.Remote


