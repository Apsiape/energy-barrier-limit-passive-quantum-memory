import Barrier.EchoInput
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

/-- Uniform bounds on the axial lines, thickness, multiplicity, radius
and operator norm of the crossing and deletion lists. -/
structure Layout where
  N : ℕ
  w : ℕ
  M : ℕ
  e : ℕ
  J : ℝ
  nonneg : 0 ≤ J

namespace Layout
variable (B : Layout)

def driver (B : Layout) (q : ℝ) := kickPrice B.e q * B.J

def request (B : Layout) (C q : ℝ) :=
  weightRate (3*q+1+8*loadBound B.N B.w B.M C)

def high (B : Layout) (q : ℝ) := B.request (B.driver 0) (q+1)

def earlier (B : Layout) (q : ℝ) := spread B.N B.w B.M (B.driver 0) q

def transport (B : Layout) (q : ℝ) :=
  growth B.N B.w B.M (B.driver 0) (B.driver (B.high q))

def echoTime (B : Layout) (μ : Micro) (q : ℝ) :=
  min (smallTime μ (B.high q)) (smallTime μ (B.earlier q))

theorem driver_nonneg (q : ℝ) : 0 ≤ B.driver q := by
  have := B.nonneg
  unfold driver kickPrice
  positivity

theorem request_nonneg (hc : 0 ≤ C) (hq : 0 ≤ q) : 0 ≤ B.request C q := by
  have := loadBound_nonneg B.N B.w B.M hc
  apply weightRate_nonneg
  positivity

theorem high_nonneg (hq : 0 ≤ q) : 0 ≤ B.high q :=
  B.request_nonneg (B.driver_nonneg 0) (by positivity)

theorem earlier_ge (hq : 0 ≤ q) : q ≤ B.earlier q := by
  have := loadBound_nonneg B.N B.w B.M (B.driver_nonneg 0)
  unfold earlier spread loss
  linarith

theorem transport_nonneg (q : ℝ) : 0 ≤ B.transport q := growth_nonneg _ _ _ _ _

theorem echoTime_pos (μ : Micro) (q : ℝ) : 0 < B.echoTime μ q :=
  lt_min (smallTime_pos _ _) (smallTime_pos _ _)

/-- List of local terms with an optional restriction on each root. -/
def Boundary (B : Layout) (periodic : Bool) (loc : S → Point μ L) (R : Finset S)
    (test : Point μ L → Prop) (X : Alg d) :=
  ∃ (τ : Type) (_ : Fintype τ) (root : τ → Point μ L) (lines : Finset (Bool × Fin L))
    (V : τ → Alg d), X = ∑ i, V i ∧ Multiplicity root B.M ∧
      NearAxes periodic root lines B.w ∧ lines.card ≤ B.N ∧
      ∀ i, test (root i) ∧ ‖V i‖ ≤ B.J ∧ ∃ P : Finset S,
        P ⊆ R ∧ P ⊆ Planar.radius periodic loc (root i) B.e ∧
        P.card ≤ (uniformBounds μ).m₀ ∧ Supported d P (V i)

theorem driver_piece (hh : Physical μ L periodic loc h R) (hq : 0 ≤ q)
    (hs : s ∈ Set.Icc (0:ℝ) (1/2)) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hu : s ≤ smallTime μ q) (hv : ‖X‖ ≤ B.J)
    (hp : P ⊆ R) (hb : P ⊆ Planar.radius periodic loc z B.e)
    (hc : P.card ≤ (uniformBounds μ).m₀) (hx : Supported d P X) :
    radial periodic loc z q (s • kick (μ.β • energy h) (s*t) X) ≤ B.driver q := by
  have hn : |s| ≤ 1 := by rw [abs_of_nonneg hs.1]; linarith [hs.2]
  have hj : |s*t| ≤ smallTime μ q := by
    rw [abs_of_nonneg (mul_nonneg hs.1 ht.1)]
    exact (mul_le_of_le_one_right hs.1 ht.2).trans hu
  apply (radial_smul _ _ _ _ _ hn).trans
  exact (radial_kick hh hp hb hc hx hj hq).trans
    (mul_le_mul_of_nonneg_left hv (by unfold kickPrice; positivity))

end Layout
end Barrier.Thermal

