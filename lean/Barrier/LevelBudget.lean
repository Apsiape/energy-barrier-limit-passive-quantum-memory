import Barrier.LevelUnitary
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

def waveCharge (B : Layout) (μ : Micro) (g n : ℕ) (r : ℝ) :=
  fluctuation B μ g r * (n * B.J)

def polarCharge (c : ℝ) := 2 * (96 * Real.sqrt (diskError c))

def globalCharge (B : Layout) (n : ℕ) := 2*(n*B.J)*absoluteMoment

structure Budget (B : Layout) (μ : Micro) (g n : ℕ) (p r c e δ ε : ℝ) : Prop where
  power : 1 < p
  short : 1/p ≤ B.duration μ
  halfTime : 1/p ≤ 1/2
  factor : price B μ n g ≤ δ
  factorSmall : δ ≤ 1/2
  cutoff : 1 ≤ r
  positive : 0 < c
  small : r*c ≤ 1
  first : 2*r*waveCharge B μ g n r ≤ e
  echo : e ≤ 1
  second : waveCharge B μ g n r ≤ c/2
  global : 2*globalCharge B n ≤ c * Real.exp r
  disk : 2*diskCost*c ≤ 1
  tail : fits (2*globalCharge B n) r
  column : Visible.loss (colCost e (polarCharge c) r) ≤ ε
  order : Visible.loss (opCost e (polarCharge c) r) ≤ ε
  recovery : 0 ≤ ε
  recoverySmall : ε ≤ 1/2

variable {p r₀ c₀ e₀ δ ε : ℝ} {n : ℕ}

theorem price_nonneg (B : Layout) (μ : Micro) (n : ℕ) (g : ℕ) :
    0 ≤ price B μ n g := by
  have := B.price_nonneg μ
  unfold price
  positivity

theorem Budget.price_le (b : Budget B μ g n p r₀ c₀ e₀ δ ε) (hm : m ≤ n) :
    price B μ m g ≤ δ := by
  apply le_trans _ b.factor
  unfold price
  have := B.price_nonneg μ
  gcongr

theorem wave_le
    (a : Cover B periodic loc R ℓ g lines)
    (hl : Lipschitz periodic loc R ℓ) (hh : Physical μ L periodic loc h R)
    (hc : (allCuts h ℓ g).card ≤ n) (ha : a₀ ∈ levels g) :
    wavePrice B μ g r₀ (terms h μ.β (crossing h ℓ a₀)) ≤ waveCharge B μ g n r₀ := by
  have hi : crossing h ℓ a₀ ⊆ allCuts h ℓ g :=
    fun _ hi => Finset.mem_biUnion.mpr ⟨_,ha,hi⟩
  apply mul_le_mul_of_nonneg_left _ (fluctuation_nonneg _ _ _ _)
  exact ((cut_front a hl hh ha).charge hh).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((Finset.card_le_card hi).trans hc)) B.nonneg)

theorem Budget.first_nonneg (b : Budget B μ g n p r₀ c₀ e₀ δ ε) : 0 ≤ e₀ := by
  apply le_trans _ b.first
  have := zero_le_one.trans b.cutoff
  have := B.nonneg
  have := fluctuation_nonneg B μ g r₀
  unfold waveCharge
  positivity

end Band
end Barrier.Thermal


