import Barrier.BandAnalytic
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

/-- Only physical sites carry geometric constraints. -/
def Lipschitz (periodic : Bool) (loc : S → Point μ L) (R : Finset S) (ℓ : S → ℕ) :=
  ∀ x ∈ R, ∀ y ∈ R, ∀ k : ℕ,
    (∀ u, distAxis periodic (loc x u) (loc y u) ≤ k) → ℓ x ≤ ℓ y + k

structure Scale (μ : Micro) (g : ℕ) : Prop where
  positive : 0 < g
  large : ⌊μ.r⌋₊ ≤ g

def crossing (h : Interaction d) (ℓ : S → ℕ) (a : ℕ) :=
  Finset.univ.filter fun i =>
    (∃ x ∈ h.supp i, ℓ x ≤ a) ∧ (∃ y ∈ h.supp i, a < ℓ y)

theorem crossing_iff : i ∈ crossing h ℓ a₀ ↔
    (∃ x ∈ h.supp i, ℓ x ≤ a₀) ∧ (∃ y ∈ h.supp i, a₀ < ℓ y) := by
  simp [crossing]

theorem crossing_nonempty (hc : i ∈ crossing h ℓ a₀) : (h.supp i).Nonempty := by
  obtain ⟨x,hx,_⟩ := (crossing_iff.mp hc).1
  exact ⟨x,hx⟩

theorem same_side (hc : i ∉ crossing h ℓ a₀) :
    (∀ x ∈ h.supp i, ℓ x ≤ a₀) ∨ (∀ x ∈ h.supp i, a₀ < ℓ x) := by
  by_cases he : ∃ x ∈ h.supp i, ℓ x ≤ a₀
  · exact Or.inl fun x hx => le_of_not_gt fun h' => hc (crossing_iff.mpr ⟨he,x,hx,h'⟩)
  exact Or.inr fun x hx => lt_of_not_ge fun h' => he ⟨x,hx,h'⟩

def Window (a g z : ℕ) := a < z+g ∧ z ≤ a+g

theorem Lipschitz.term (hl : Lipschitz periodic loc R ℓ) (hh : Physical μ L periodic loc h R)
    (hx : x ∈ h.supp i) (hy : y ∈ h.supp i) :
    ℓ x ≤ ℓ y + ⌊μ.r⌋₊ :=
  hl x (hh.live i hx) y (hh.live i hy) _ fun u =>
    Nat.le_floor ((hh.bounds.2.2 i).2 x hx y hy u)

theorem Lipschitz.window (hl : Lipschitz periodic loc R ℓ) (hh : Physical μ L periodic loc h R)
    (hc : i ∈ crossing h ℓ a₀) (hx : x ∈ h.supp i) : Window a₀ ⌊μ.r⌋₊ (ℓ x) := by
  obtain ⟨⟨y,hy,hy'⟩,⟨z,hz,hz'⟩⟩ := crossing_iff.mp hc
  exact ⟨hz'.trans_le (hl.term hh hz hx),(hl.term hh hx hy).trans (Nat.add_le_add_right hy' _)⟩

theorem Lipschitz.wide (hl : Lipschitz periodic loc R ℓ) (hh : Physical μ L periodic loc h R)
    (hg : Scale μ g) (hc : i ∈ crossing h ℓ a₀) (hx : x ∈ h.supp i) :
    Window a₀ g (ℓ x) := by
  obtain ⟨ha,hb⟩ := hl.window hh hc hx
  exact ⟨ha.trans_le (Nat.add_le_add_left hg.large _),hb.trans (Nat.add_le_add_left hg.large _)⟩

theorem axis_symmetric (periodic : Bool) (x y : Fin L) :
    distAxis periodic x y = distAxis periodic y x := by
  cases periodic <;> simp only [distAxis,cycleDist,Bool.false_eq_true,ite_false,ite_true] <;> omega

theorem Lipschitz.separated (hl : Lipschitz periodic loc R ℓ) (hx : x ∈ R) (hy : y ∈ R)
    (hs : ℓ y + g < ℓ x ∨ ℓ x + g < ℓ y) :
    ∃ u, (g:ℝ) < distAxis periodic (loc x u) (loc y u) := by
  by_contra! h
  have ha := hl x hx y hy g fun k => by exact_mod_cast h k
  have hb := hl y hy x hx g fun k => by rw [axis_symmetric]; exact_mod_cast h k
  omega

end Band
end Barrier.Thermal


