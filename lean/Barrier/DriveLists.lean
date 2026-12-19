import Barrier.DrivePair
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




variable {A₀ B₀ G₀ : ℝ → Alg d} {C D : ℝ}

variable {K K' : Alg d}

variable {z z' : Point μ L} {Y : Alg d} {u s : ℝ}

variable {A₁ B₁ G₁ : ℝ → Alg d} {C₁ D₁ q₁ q₂ p E F : ℝ}

variable {n : ℕ}

variable {g₀ : Interaction d} {H' : Alg d}

namespace Layout
variable (B : Layout)

/-- Geometry and list equalities along the interpolation. -/
structure Interfaces (B : Layout) (periodic : Bool) (loc : S → Point μ L) (R : Finset S)
    (g₀ : Interaction d) (K K' : Alg d) (j : ℝ)
    (root : τ → Point μ L) (lines : Finset (Bool × Fin L)) (V : τ → Alg d)
    (T : τ → Finset S) : Prop where
  full : Physical μ L periodic loc g₀ R
  norm : ∀ i, ‖V i‖ ≤ B.J
  mult : Multiplicity root B.M
  axes : NearAxes periodic root lines B.w
  count : lines.card ≤ B.N
  support : ∀ i, (T i).Nonempty ∧ (T i).card ≤ (uniformBounds μ).m₀ ∧ T i ⊆ R ∧
    T i ⊆ Planar.radius periodic loc (root i) B.e ∧ Supported d (T i) (V i)
  lists : ∀ t ∈ Set.Icc (0:ℝ) 1, ∃ h h' : Interaction d,
    Physical μ L periodic loc h R ∧ Physical μ L periodic loc h' R ∧
    K+t • (∑ i, V i) = μ.β • energy h ∧ K'+t • (∑ i, V i) = μ.β • energy h' ∧
    B.Boundary periodic loc R (fun _ => True) (μ.β • energy g₀ - μ.β • energy h) ∧
    B.Boundary periodic loc R (fun _ => True) (μ.β • energy g₀ - μ.β • energy h') ∧
    (∀ i, agree h' h μ.β (region periodic loc (T i) j ∩ R)) ∧
    ∀ i, B.Boundary periodic loc R (fun a => Separated periodic a (root i) j)
      (μ.β • energy h - μ.β • energy h')

variable {B}

theorem Interfaces.roots (h : B.Interfaces periodic loc R g₀ K K' j root lines V T) :
    CutRoots periodic loc R B.N B.w B.M B.e (uniformBounds μ).m₀ B.J V T :=
  ⟨h.norm,root,lines,h.mult,h.axes,h.count,h.support⟩

theorem Interfaces.across (h : B.Interfaces periodic loc R g₀ K K' j root lines V T) :
    Across periodic loc R T j K K' (∑ i, V i) := by
  intro t ht
  obtain ⟨a,b,ha,hb,he,he',_,_,hg,_⟩ := h.lists t ht
  exact ⟨a,b,ha,hb,he,he',hg⟩

def kickedA (H : Op ι) (s : ℝ) (K X : Op ι) (t : ℝ) := kick H s (genA K X t)

theorem kick_sum {α : Type} [Fintype α] (H : Op ι) (s : ℝ) (X : α → Op ι) :
    kick H s (∑ i, X i) = ∑ i, kick H s (X i) := by
  rw [kick,Matrix.mul_sum,Matrix.sum_mul]
  rfl

def lowA (B : Layout) (μ : Micro) := B.singlePrice μ 0

def finalRate (B : Layout) (μ : Micro) := B.request (B.lowA μ) 0

def highA (B : Layout) (μ : Micro) := B.singlePrice μ (B.finalRate μ)

theorem Interfaces.segments (hD : μ.D = 2)
    (hr : B.Interfaces periodic loc R g₀ K K' j root lines V T)
    (hs : s ∈ Set.Icc (0:ℝ) (1/2)) (hu : s ≤ B.echoTime μ 0)
    (hw : s ≤ B.echoTime μ (B.finalRate μ)) :
    UsesSegments periodic loc B.N B.w B.M (B.lowA μ) (B.highA μ) 0
      (kickedA (μ.β • energy g₀) s K' (∑ i, V i)) := by
  intro t ht
  obtain ⟨_,h',_,hh',_,he',_,hl',_⟩ := hr.lists t ht
  have H (q : ℝ) (hq : 0 ≤ q) (ht' : s ≤ B.echoTime μ q) (i : τ) :
      radial periodic loc (root i) q (kick (μ.β • energy g₀) s (adCalc (μ.β • energy h') cutA (V i))) ≤ B.singlePrice μ q := by
    obtain ⟨hne,hc,hp,hb,hx⟩ := hr.support i
    exact B.single_A hD hr.full hh' hl' hq hs ht' (hr.norm i) hp hne hb hc hx
  rw [kickedA,genA,he',calc_sum (energy_herm _ _) cutA V,kick_sum]
  exact ⟨_,Or.inl rfl,radial_segment hr.mult hr.axes hr.count (H _ le_rfl hu)
    (H _ (B.request_nonneg (B.singlePrice_nonneg _ _) le_rfl) hw)⟩

end Layout
end Barrier.Thermal

