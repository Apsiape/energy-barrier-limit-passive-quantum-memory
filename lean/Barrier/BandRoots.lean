import Barrier.BandPaths
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
open TwoD TwoD.B
namespace Barrier.Thermal
open LightCone
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

open Propagation
variable {h : Interaction d} {P U R : Finset S}
variable {b : Bounds} {r a t q j : ℝ}
variable {μ : Micro} {L : ℕ} {periodic : Bool} {loc : S → Point μ L}


open Schatten
variable {Z : ℕ → Finset S} {X : Alg d}


variable {m : ℕ} {ν : Measure ℝ} {f : ℝ → Alg d} {g : ℝ → ℝ}
variable {k : ℝ → ℂ} {H : Alg d}

variable {y v : ℝ} {h' : Interaction d}

open Planar SquareTrace
variable {τ : Type} [Fintype τ] {root : τ → Point μ L}
variable {N w M e : ℕ} {J Q : ℝ} {lines : Finset (Bool × Fin L)}
variable {T : τ → Finset S} {V : τ → Alg d}





open Visible
namespace Band
variable {B : Layout} {I D F G : Finset (Fin h.count)} {β : ℝ} {Y E : Alg d} {Z₀ : Finset S}

/-- Every term of I meets a specified bounded collection of axial collars.
All its sites are near these lines, so the root can be chosen arbitrarily. -/
structure Front (B : Layout) (periodic : Bool) (loc : S → Point μ L)
    (h : Interaction d) (I : Finset (Fin h.count)) (lines : Finset (Bool × Fin L)) : Prop where
  live : ∀ i ∈ I, (h.supp i).Nonempty
  near : ∀ i ∈ I, ∀ x ∈ h.supp i, ∃ u ∈ lines, distAxis periodic u.2 (loc x (fixed μ u.1)) ≤ B.w
  count : lines.card ≤ B.N
  mult : μ.occupancy * μ.z ≤ B.M
  extent : ⌊μ.r⌋₊ ≤ B.e
  size : (uniformBounds μ).J₀ ≤ B.J

theorem Front.mono (a : Front B periodic loc h I lines) (hD : D ⊆ I) :
    Front B periodic loc h D lines :=
  ⟨fun i hi => a.live i (hD hi),fun i hi => a.near i (hD hi),
    a.count,a.mult,a.extent,a.size⟩

def Front.site (a : Front B periodic loc h I lines) (i : I) := (a.live i i.property).choose

def Front.point (a : Front B periodic loc h I lines) (i : I) := loc (a.site i)

theorem Front.mem (a : Front B periodic loc h I lines) (i : I) :
    a.site i ∈ h.supp i := (a.live i i.property).choose_spec

theorem Front.axes (a : Front B periodic loc h I lines) :
    NearAxes periodic a.point lines B.w := fun i => a.near i i.property _ (a.mem i)

theorem roots_card (hh : Physical μ L periodic loc h R) (U : Finset S)
    (f : I → S) (hf : ∀ i : I, f i ∈ h.supp i.val)
    (A : Finset I) (ha : ∀ i ∈ A, f i ∈ U) : A.card ≤ U.card * μ.z := by
  have hi : A.image (fun i => i.val) ⊆ touching h U := by
    intro j hj
    obtain ⟨i,he,rfl⟩ := Finset.mem_image.mp hj
    exact Finset.mem_biUnion.mpr ⟨_,ha i he,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hf i⟩⟩
  rw [← Finset.card_image_of_injective A (show Function.Injective (fun i : I => i.val)
    from Subtype.val_injective)]
  exact (Finset.card_le_card hi).trans
    (Finset.card_biUnion_le_card_mul U _ _ fun x _ => (hh.bounds.2.1 x).2)

theorem Front.multiplicity (a : Front B periodic loc h I lines)
    (hh : Physical μ L periodic loc h R) : Multiplicity a.point B.M := by
  intro z
  let U := Finset.univ.filter fun x => loc x = z
  apply (roots_card hh U a.site a.mem _ ?_).trans
  · exact (Nat.mul_le_mul_right μ.z (hh.bounds.1 z)).trans a.mult
  exact fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩

theorem Front.radius (a : Front B periodic loc h I lines)
    (hh : Physical μ L periodic loc h R) (i : I) :
    h.supp i ⊆ Planar.radius periodic loc (a.point i) B.e := by
  intro x hx
  apply Finset.mem_filter.mpr
  exact ⟨Finset.mem_univ _,fun k => (Nat.le_floor ((hh.bounds.2.2 i).2 x hx _ (a.mem i) k)).trans
    a.extent⟩

end Band
end Barrier.Thermal


