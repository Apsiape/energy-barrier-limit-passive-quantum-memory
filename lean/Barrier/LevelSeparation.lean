import Barrier.LevelAfter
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

abbrev firstZone (R : Finset S) (ℓ : S → ℕ) (g : ℕ) := slice R ℓ (166*g) (170*g)
abbrev secondZone (R : Finset S) (ℓ : S → ℕ) (g : ℕ) := slice R ℓ (130*g) (134*g)

theorem first_clear (hl : Lipschitz periodic loc R ℓ) (hh : Physical μ L periodic loc h R)
    (hg : Scale μ g) (i : Fin h.count) (hi : i ∈ crossing h ℓ (168*g))
    (n : ℕ) (hn : (n:ℝ) < g) :
    balls periodic loc (belt R ℓ g) (h.supp i) n ⊆ firstZone R ℓ g ∧
      Disjoint (outerEnd R ℓ g ∪ innerEnd R ℓ g)
        (balls periodic loc (belt R ℓ g) (h.supp i) n) := by
  have he : balls periodic loc (belt R ℓ g) (h.supp i) n ⊆ firstZone R ℓ g := by
    intro x hx
    have h₁ := window_balls hl hh hg hi hn hx
    have h₂ := (mem_slice.mp (Finset.mem_inter.mp hx).2).1
    unfold Window at h₁
    exact mem_slice.mpr ⟨h₂,by omega,by omega⟩
  refine ⟨he,Finset.disjoint_left.mpr ?_⟩
  intro x hx hy
  have hu := mem_slice.mp (he hy)
  simp only [outerEnd,innerEnd,entrance,exitZone,outerTube,innerTube,Finset.mem_union,
    mem_above,mem_below,mem_slice] at hx
  omega

theorem second_clear (hl : Lipschitz periodic loc R ℓ) (hh : Physical μ L periodic loc h R)
    (hg : Scale μ g) (i : Fin h.count) (hi : i ∈ crossing h ℓ (132*g))
    (n : ℕ) (hn : (n:ℝ) < g) :
    balls periodic loc (belt R ℓ g) (h.supp i) n ⊆ secondZone R ℓ g ∧
      Disjoint (innerEnd R ℓ g) (balls periodic loc (belt R ℓ g) (h.supp i) n) := by
  have he : balls periodic loc (belt R ℓ g) (h.supp i) n ⊆ secondZone R ℓ g := by
    intro x hx
    have h₁ := window_balls hl hh hg hi hn hx
    have h₂ := (mem_slice.mp (Finset.mem_inter.mp hx).2).1
    unfold Window at h₁
    exact mem_slice.mpr ⟨h₂,by omega,by omega⟩
  refine ⟨he,Finset.disjoint_left.mpr ?_⟩
  intro x hx hy
  have hu := mem_slice.mp (he hy)
  simp only [innerEnd,exitZone,innerTube,Finset.mem_union,mem_below,mem_slice] at hx
  omega

theorem cut_front (a : Cover B periodic loc R ℓ g lines)
    (hl : Lipschitz periodic loc R ℓ) (hh : Physical μ L periodic loc h R)
    (ha : a₀ ∈ levels g) : Front B periodic loc h (crossing h ℓ a₀) lines :=
  (a.front hl hh).mono fun _ hi => Finset.mem_biUnion.mpr ⟨a₀,ha,hi⟩

end Band
end Barrier.Thermal


