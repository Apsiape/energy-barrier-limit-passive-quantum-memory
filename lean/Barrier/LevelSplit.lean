import Barrier.LevelRegions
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

variable {ℓ : S → ℕ} {g a₀ a₁ a₂ : ℕ} {x y : S} {i : Fin h.count}

def part (h : Interaction d) (I : Finset (Fin h.count)) (P : Finset S) :=
  I.filter fun i => h.supp i ⊆ P

theorem part_subset : part h I P ⊆ I := Finset.filter_subset _ _

theorem part_inside : Contained h (part h I P) P := fun _ hi => (Finset.mem_filter.mp hi).2

theorem part_other (he : ∀ i ∈ I, h.supp i ⊆ P ∨ h.supp i ⊆ U) :
    Contained h (I \ part h I P) U := by
  intro i hi
  obtain ⟨hi,hp⟩ := Finset.mem_sdiff.mp hi
  exact (he i hi).resolve_left fun h₀ => hp (Finset.mem_filter.mpr ⟨hi,h₀⟩)

theorem part_pair (h : Interaction d) (I : Finset (Fin h.count)) (P : Finset S) (β : ℝ) :
    total h β I = total h β (part h I P) + total h β (I \ part h I P) := by
  rw [total_diff β part_subset,add_sub_cancel]

theorem split_boltz (hd : ∀ i ∈ I, h.supp i ⊆ P ∨ h.supp i ⊆ Pᶜ) (β : ℝ) :
    Supported d Pᶜ (total h β I - total h β (part h I P)) := by
  rw [← total_diff β part_subset]
  exact (part_other hd).support β

theorem no_slice_cut (hh : Physical μ L periodic loc h R)
    (hl : i ∉ crossing h ℓ a₀) (hr : i ∉ crossing h ℓ a₁) :
    h.supp i ⊆ slice R ℓ a₀ a₁ ∨ h.supp i ⊆ (slice R ℓ a₀ a₁)ᶜ := by
  rcases same_side hl with ha|ha
  · right
    exact fun x hx => Finset.mem_compl.mpr fun he =>
      (ha x hx).not_gt (mem_slice.mp he).2.1
  rcases same_side hr with hb|hb
  · exact Or.inl fun x hx => mem_slice.mpr ⟨hh.live i hx,ha x hx,hb x hx⟩
  exact Or.inr fun x hx => Finset.mem_compl.mpr fun he =>
    (hb x hx).not_ge (mem_slice.mp he).2.2

def isolated (h : Interaction d) (ℓ : S → ℕ) (g : ℕ) := (edges h ℓ g ∪ walls h ℓ g)ᶜ

def tubeBase (h : Interaction d) (β : ℝ) (ℓ : S → ℕ) (g : ℕ) (P : Finset S) :=
  total h β (part h (isolated h ℓ g) P)

theorem both_tubes (hl : Lipschitz periodic loc R ℓ) (hh : Physical μ L periodic loc h R)
    (hg : Scale μ g) (β : ℝ) :
    let K := total h β (isolated h ℓ g)
    let A := innerTube R ℓ g
    let B := outerTube R ℓ g
    Tube A K (tubeBase h β ℓ g A) (total h β (crossing h ℓ (100*g))) ∧
      Tube B K (tubeBase h β ℓ g B) (total h β (crossing h ℓ (200*g))) := by
  obtain ⟨ha,hb⟩ := edges_inside hl hh hg
  constructor
  · refine ⟨total_herm _ _ _,total_herm _ _ _,part_inside.support _,ha.support _,
      split_boltz ?_ β⟩
    intro i hi
    simp only [isolated,walls,Finset.mem_compl,Finset.mem_union,not_or] at hi
    exact no_slice_cut hh hi.2.1.1 hi.2.1.2
  refine ⟨total_herm _ _ _,total_herm _ _ _,part_inside.support _,hb.support _,
    split_boltz ?_ β⟩
  intro i hi
  simp only [isolated,walls,Finset.mem_compl,Finset.mem_union,not_or] at hi
  exact no_slice_cut hh hi.2.2.1 hi.2.2.2

end Band
end Barrier.Thermal


