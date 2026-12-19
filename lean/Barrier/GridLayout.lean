import Barrier.GridIntervals
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
open TwoD TwoD.B
namespace Barrier.Grid
open Shell Shell.Plane Propagation
set_option linter.unusedSectionVars false
variable {μ : Micro} {L n h w r : ℕ} {periodic : Bool} {x y : Fin L} {i j : Fin n}
  {p q : Point μ L} {V U : Set (Point μ L)} {c b : Bool}

def Close (r : ℕ) (p q : Point μ L) :=
  ∀ i, distAxis true (p i) (q i) ≤ r

theorem Close.symm (g : Close r p q) : Close r q p := by
  intro i
  have hi := g i
  simp only [distAxis,cycleDist] at hi ⊢
  rwa [add_comm]

theorem Close.refl (p : Point μ L) : Close 0 p p := by
  intro i
  simp [distAxis,cycleDist]

theorem Close.mono (g : Close r p q) {u : ℕ} (h : r ≤ u) : Close u p q :=
  fun i => (g i).trans h

/-- The first colour is measured. The other colour is handled on the live system. -/
def colour (k : ℕ) : Bool := decide (k%2 = 0)

theorem even_gap {s t : ℕ} (he : colour s = colour t) (hl : s < t) : s+2 ≤ t := by
  simp [colour] at he
  omega

def remainder (family : Bool → Set (Set (Point μ L))) :=
  {p : Point μ L | ¬ ∃ c V, V ∈ family c ∧ p ∈ V}

/-- Geometry before restricting to occupied lattice positions. -/
structure Layout (μ : Micro) (L h w : ℕ) where
  family : Bool → Set (Set (Point μ L))
  shape : ∀ {c V}, V ∈ family c → V.Nonempty → PieceShape μ L w (2+h) V
  unique : ∀ {c b V U p}, V ∈ family c → U ∈ family b → p ∈ V → p ∈ U → c = b ∧ V = U
  apart : ∀ {c V U p q}, V ∈ family c → U ∈ family c → p ∈ V → q ∈ U →
    Close (20*w) p q → V = U
  reserve : (remainder family).ncard * h^2 ≤
    if h < L then μ.D^2 * (300*w)^2 * L^μ.D else 0

theorem no_reserve {family : Bool → Set (Set (Point μ L))}
    (hf : ∀ p, ∃ c V, V ∈ family c ∧ p ∈ V) :
    remainder family = ∅ := by
  ext p
  exact iff_of_false (fun g => g (hf p)) (Set.notMem_empty _)

end Barrier.Grid


