import Barrier.LevelBase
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

theorem cross_in_middle (hl : Lipschitz periodic loc R ℓ) (hh : Physical μ L periodic loc h R)
    (hg : Scale μ g) (ha : 102*g ≤ a₀) (hb : a₀ ≤ 198*g) :
    crossing h ℓ a₀ ⊆ middle h R ℓ g := by
  intro i hi
  apply Finset.mem_filter.mpr
  constructor
  · apply Finset.mem_compl.mpr
    intro he
    obtain ⟨x,hx⟩ := crossing_nonempty hi
    have h₁ := hl.wide hh hg hi hx
    have h₂ := edge_window hl hh hg he hx
    unfold Window at h₁ h₂
    omega
  intro x hx
  have h₁ := hl.wide hh hg hi hx
  unfold Window at h₁
  exact mem_slice.mpr ⟨hh.live i hx,by omega,by omega⟩

theorem window_balls (hl : Lipschitz periodic loc R ℓ) (hh : Physical μ L periodic loc h R)
    (hg : Scale μ g) (hi : i ∈ crossing h ℓ a₀) {n : ℕ} (hn : (n:ℝ) < g)
    (hx : x ∈ balls periodic loc (belt R ℓ g) (h.supp i) n) :
    Window a₀ (2*g) (ℓ x) := by
  obtain ⟨x',hx',ha⟩ := mem_region.mp (Finset.mem_inter.mp hx).1
  have hxR := (mem_slice.mp (Finset.mem_inter.mp hx).2).1
  have h₁ := hl x' (hh.live i hx') x hxR n fun u => by exact_mod_cast ha u
  have h₂ := hl x hxR x' (hh.live i hx') n fun u => by rw [axis_symmetric]; exact_mod_cast ha u
  have h₃ := hl.wide hh hg hi hx'
  have hn' : n < g := by exact_mod_cast hn
  unfold Window at h₃ ⊢
  omega

def firstList (h : Interaction d) (R : Finset S) (ℓ : S → ℕ) (g : ℕ) :=
  middle h R ℓ g \ crossing h ℓ (168*g)

def secondList (h : Interaction d) (R : Finset S) (ℓ : S → ℕ) (g : ℕ) :=
  firstList h R ℓ g \ crossing h ℓ (132*g)

theorem cuts_order (hl : Lipschitz periodic loc R ℓ) (hh : Physical μ L periodic loc h R)
    (hg : Scale μ g) :
    crossing h ℓ (168*g) ⊆ middle h R ℓ g ∧
    crossing h ℓ (132*g) ⊆ firstList h R ℓ g := by
  refine ⟨cross_in_middle hl hh hg (by omega) (by omega),?_⟩
  intro i hi
  refine Finset.mem_sdiff.mpr ⟨cross_in_middle hl hh hg (by omega) (by omega) hi,?_⟩
  intro he
  obtain ⟨x,hx⟩ := crossing_nonempty hi
  have h₁ := hl.wide hh hg hi hx
  have h₂ := hl.wide hh hg he hx
  unfold Window at h₁ h₂
  omega

end Band
end Barrier.Thermal


