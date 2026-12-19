import Barrier.Hilbert
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.ODE.Gronwall

/- Port of Statements, Interfaces and Foundation/Hilbert from the released square-tori Lean project,
DOI 10.5281/zenodo.25365332. The proofs use arbitrary finite site sets. -/
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

structure Bounds where
  d₀ : ℕ
  m₀ : ℕ
  I₀ : ℕ
  J₀ : ℝ
  hm : 1 ≤ m₀
  hI : 1 ≤ I₀
  hJ : 1 ≤ J₀

def Bounded (b : Bounds) (β : ℝ) (h : Interaction d) : Prop :=
  (∀ x, d.dim x ≤ b.d₀ ∧ incidence h x ≤ b.I₀) ∧
  ∀ i, (h.supp i).card ≤ b.m₀ ∧ ‖β • h.term i‖ ≤ b.J₀

def s₀ (b : Bounds) : ℝ := (4 * b.m₀ * b.I₀ * b.J₀)⁻¹

def Supported (d : Sites S) (s : Finset S) (X : Alg d) := ∃ A, X = embed d s A
def kick (K : Op ι) (s : ℝ) (X : Op ι) := boltz (-s) K * X * boltz s K

theorem boltz_herm {H : Op ι} (h : H.IsHermitian) (t : ℝ) :
    (boltz t H).IsHermitian := (h.smul (show IsSelfAdjoint (-t) by simp [IsSelfAdjoint])).exp

theorem boltz_add (t s : ℝ) (H : Op ι) : boltz (t+s) H = boltz t H * boltz s H := by
  unfold boltz
  rw [neg_add, add_smul]
  exact Matrix.exp_add_of_commute _ _ (((Commute.refl H).smul_left _).smul_right _)

theorem config_ne (d : Sites S) : Nonempty (Config d) := ⟨fun x => ⟨0,d.pos x⟩⟩

end TwoD


