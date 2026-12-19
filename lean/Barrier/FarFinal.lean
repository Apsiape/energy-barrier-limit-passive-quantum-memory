import Barrier.FarScore
noncomputable section
open Matrix TwoD TwoD.B Set MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier.Multi
open SquareTrace Schatten
set_option linter.unusedSectionVars false
variable {A B D : Type} [Fintype A] [Fintype B] [Fintype D]
  [DecidableEq A] [DecidableEq B] [DecidableEq D]
variable {ρ σ τ X Y T U V : Op A} {a b c u v s t p q r : ℝ}
variable {f g : ℝ → Op A}

open Block Propagation
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
variable {H η ξ : Alg d} {B₀ : Block.Circuit d} {m T₀ : ℝ}

open Thermal Thermal.Visible
open scoped ComplexConjugate
variable {I : Type} [Fintype I] {P Q R : Finset S} {z : ℂ}
variable {J K : I → Alg d} {W G L M N : Alg d}

open Thermal.Band
variable {μ : Micro} {D₀ : Finset S} {n w : ℕ} {periodic : Bool} {loc : S → Point μ n}
variable {ℓ : S → ℕ} {h : Interaction d}

def exponent (s : ℝ) := (1/2+s)⁻¹

theorem dual_pair (hs : 0 ≤ s) (ht : s < 1/2) :
    (exponent s).HolderConjugate ((1/2-s)⁻¹) := by
  rw [Real.holderConjugate_iff,exponent,inv_inv,inv_inv]
  exact ⟨(one_lt_inv₀ (by positivity)).mpr (by linarith),by ring⟩

theorem exponent_eq (hm : 0 < m) : exponent (1/(2*m))/2 = m/(m+1) := by
  unfold exponent
  field_simp

/-- Any upper bound on the exact channel values controls the entire far boundary. -/
theorem far_boundary (hh : Physical μ n periodic loc h R) (hl : Lipschitz periodic loc R ℓ)
    (hw : 2*⌊μ.r⌋₊ ≤ w) (hw' : 0 < w)
    (ha : P ⊆ below R ℓ (5*w)) (hd : below R ℓ (45*w) ⊆ D₀)
    (hp : η.PosDef) (hg : State ξ) (hg' : ξ.PosDef)
    (hH : H.PosDef) (hxy : Supported d (below R ℓ (30*w)) H)
    (hs : 0 ≤ s) (ht : s < 1/2)
    (hr : Upper P D₀ η (μ.β • energy h) (exponent s) s r)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (t : ℝ) :
    ‖stripMean (circuit hh hl hw) (below R ℓ (10*w)) η H ξ s ν (edgePoint t)‖ ≤ r := by
  have hpq := dual_pair hs ht
  apply mean_bound
  intro u
  exact far hh hl hw hw' ha hd hp hg hg' hH hxy hpq
    (Real.holderConjugate_iff.mp hpq).1 (Real.holderConjugate_iff.mp hpq.symm).1
    (by rw [one_div,inv_inv]) hr u t

end Barrier.Multi


