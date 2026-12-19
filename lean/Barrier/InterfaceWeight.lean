import Barrier.WeightComparison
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
variable {B : Layout}

def modified (K K' Y : Op ι) :=
  leftFlow (genA K' Y) 1 * boltz (1/2) K * rightFlow (genB K' Y) 1

def modifiedWeight (K K' Y : Op ι) :=
  modified K K' Y * (modified K K' Y)ᴴ

theorem right_cancel {K Y : Op ι} (hk : K.IsHermitian) (hy : Y.IsHermitian) :
    let F := rightFlow (genB K Y) 1
    F * F⁻¹ = 1 := by
  dsimp only
  rw [right_inv (genB_cont hk hy)]
  simpa only [neg_neg] using inverse_flow (genB_cont hk hy).neg 1

theorem weight_comparison (hD : μ.D = 2)
    (hr : B.Interfaces periodic loc R g₀ K K' j root lines V T)
    (hk : K.IsHermitian) (hk' : K'.IsHermitian) (hv : (∑ i, V i).IsHermitian)
    (htot : K + (∑ i, V i) = μ.β • energy g₀)
    (hs : 0 ≤ s) (ht : s ≤ B.duration μ) (hj : 0 ≤ j)
    (he : B.price μ * Fintype.card τ * Real.exp (-(B.rate μ)*j) ≤ 1/2)
    (hp : 1 < p) :
    let ε := B.price μ * Fintype.card τ * Real.exp (-(B.rate μ)*j)
    let σ := modifiedWeight K K' (∑ i, V i)
    σ.PosDef ∧ ∀ M : Alg d,
      sn p (M * positivePower σ s) ≤ (1+6*ε)*sn p (M * boltz s (μ.β • energy g₀)) ∧
      sn p (M * boltz s (μ.β • energy g₀)) ≤ (1+6*ε)*sn p (M * positivePower σ s) := by
  have : Nonempty (Config d) := config_ne d
  have hc := cut_factor hk hv 1
  rw [one_smul,htot] at hc
  have ht' : s ≤ 1/2 := (le_min_iff.mp (le_min_iff.mp ht).1).1
  exact factor_compare hp (energy_herm _ _) (cut_unitary hk hv 1) (cut_unitary hk' hv 1)
    (right_cancel hk hv) (right_cancel hk' hv) hc ⟨hs,ht'⟩
    (localization hD hr hk hk' hv hs ht hj (he.trans (by norm_num))) he

end Layout
end Barrier.Thermal

