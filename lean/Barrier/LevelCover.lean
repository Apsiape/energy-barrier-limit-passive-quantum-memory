import Barrier.LevelLists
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

def rim (R : Finset S) (ℓ : S → ℕ) (g r : ℕ) :=
  R.filter fun x => ∃ a ∈ levels g, Window a r (ℓ x)

structure Cover (B : Layout) (periodic : Bool) (loc : S → Point μ L)
    (R : Finset S) (ℓ : S → ℕ) (g : ℕ) (lines : Finset (Bool × Fin L)) : Prop where
  near : ∀ x ∈ rim R ℓ g ⌊μ.r⌋₊, ∃ u ∈ lines, distAxis periodic u.2 (loc x (fixed μ u.1)) ≤ B.w
  count : lines.card ≤ B.N
  mult : μ.occupancy * μ.z ≤ B.M
  extent : ⌊μ.r⌋₊ ≤ B.e
  size : (uniformBounds μ).J₀ ≤ B.J

theorem rim_contains (hl : Lipschitz periodic loc R ℓ) (hh : Physical μ L periodic loc h R)
    (hi : i ∈ allCuts h ℓ g) (hx : x ∈ h.supp i) : x ∈ rim R ℓ g ⌊μ.r⌋₊ := by
  obtain ⟨a,ha,hc⟩ := Finset.mem_biUnion.mp hi
  exact Finset.mem_filter.mpr ⟨hh.live i hx,a,ha,hl.window hh hc hx⟩

theorem Cover.front (a : Cover B periodic loc R ℓ g lines)
    (hl : Lipschitz periodic loc R ℓ) (hh : Physical μ L periodic loc h R) :
    Front B periodic loc h (allCuts h ℓ g) lines := by
  refine ⟨?_,fun i hi x hx => a.near x (rim_contains hl hh hi hx),
    a.count,a.mult,a.extent,a.size⟩
  intro i hi
  obtain ⟨_,_,hc⟩ := Finset.mem_biUnion.mp hi
  exact crossing_nonempty hc

theorem Cover.count_terms (a : Cover B periodic loc R ℓ g lines)
    (hl : Lipschitz periodic loc R ℓ) (hh : Physical μ L periodic loc h R) :
    (allCuts h ℓ g).card ≤ (rim R ℓ g ⌊μ.r⌋₊).card * μ.z := by
  let b := a.front hl hh
  have hf := roots_card hh (rim R ℓ g ⌊μ.r⌋₊) b.site b.mem Finset.univ
    (fun i _ => rim_contains hl hh i.property (b.mem i))
  simpa only [Finset.card_univ,Fintype.card_coe] using hf

theorem Cover.comparison (a : Cover B periodic loc R ℓ g lines)
    (hl : Lipschitz periodic loc R ℓ) (hh : Physical μ L periodic loc h R)
    (hD : μ.D = 2) (hg : Scale μ g)
    {s p : ℝ} (hs : 0 ≤ s) (ht : s ≤ B.duration μ)
    (he : price B μ (edges h ℓ g).card g ≤ 1/2) (hp : 1 < p) :
    let I := edges h ℓ g
    let D := walls h ℓ g
    let ε := price B μ I.card g
    let σ := Layout.modifiedWeight (total h μ.β Iᶜ) (total h μ.β (I ∪ D)ᶜ) (total h μ.β I)
    σ.PosDef ∧ ∀ M : Alg d,
      sn p (M * positivePower σ s) ≤ (1+6*ε)*sn p (M * boltz s (μ.β • energy h)) ∧
      sn p (M * boltz s (μ.β • energy h)) ≤ (1+6*ε)*sn p (M * positivePower σ s) :=
  Band.comparison hh hD (partition_disjoint hl hh hg) ((a.front hl hh).mono edge_subset)
    (partition_apart hl hh hg) hs ht (by positivity) he hp

end Band
end Barrier.Thermal


