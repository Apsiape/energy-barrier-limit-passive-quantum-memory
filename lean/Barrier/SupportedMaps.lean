import Barrier.CorrectedFactor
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

open SquareTrace
variable {K D E Y : Alg d} {G G' : ℝ → Alg d} {Q : Finset S}

namespace Visible
variable {A W J T V M F : Alg d} {e c u : ℝ} {B : Layout}

open Example
variable {C ρ : Alg d} {δ ε : ℝ}

/-- A sum of left and right multiplications in the specified local algebra.
This form acts by the identity superoperator on any remaining factors. -/
def ActsOn (R : Finset S) (F : Alg d →L[ℂ] Alg d) : Prop :=
  ∃ (α : Type) (_ : Fintype α) (V W : α → Alg d),
    (∀ i, Supported d R (V i)) ∧ (∀ i, Supported d R (W i)) ∧
      ∀ X, F X = ∑ i, V i * X * W i

variable {Λ : Alg d →L[ℂ] Alg d}

theorem ActsOn.mono (h : ActsOn R Λ) (hr : R ⊆ U) : ActsOn U Λ := by
  obtain ⟨α,hα,V,W,hv,hw,he⟩ := h
  exact ⟨α,hα,V,W,fun i => support_mono (hv i) hr,fun i => support_mono (hw i) hr,he⟩

theorem ActsOn.exterior (h : ActsOn R Λ) (hx : Supported d Rᶜ X) (M : Alg d) :
    Λ (X * M) = X * Λ M ∧ Λ (M * X) = Λ M * X := by
  obtain ⟨α,hα,V,W,hv,hw,he⟩ := h
  constructor
  · rw [he,he,Matrix.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_assoc,(commute_outside (hv i) hx).eq]
    simp only [mul_assoc]
  rw [he,he,Matrix.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [mul_assoc]
  rw [(commute_outside (hw i) hx).eq]

theorem ActsOn.fixed (h : ActsOn R Λ) (hu : Λ 1 = 1) (hx : Supported d Rᶜ X) : Λ X = X := by
  have he := (h.exterior hx 1).1
  rwa [mul_one,hu,mul_one] at he

theorem ActsOn.preserves (h : ActsOn R Λ) (hr : Disjoint R U) (hx : Supported d Uᶜ X) :
    Supported d Uᶜ (Λ X) := by
  obtain ⟨α,hα,V,W,hv,hw,he⟩ := h
  rw [he]
  apply support_iff_miss.mpr
  intro x ht i j
  show _ * _ = _ * _
  rw [Matrix.sum_mul,Matrix.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  exact (support_iff_miss.mp (support_prod
    (support_prod (disjoint_outer hr.symm (hv k)) hx)
    (disjoint_outer hr.symm (hw k))) x ht i j).eq

theorem corrected_local (hu : IsUnit (adjointRecovery P C 1))
    (hp : P ⊆ R) (hc : Supported d R C) : ActsOn R (corrected P C) := by
  obtain ⟨α,hα,V,hv,he⟩ := adjoint_family P C
  have hs : Supported d R (adjointRecovery P C 1) := by
    rw [adjoint_one]
    exact avg_inside _ (support_prod (support_adj hc) hc)
  refine ⟨α,hα,fun i => (adjointRecovery P C 1)⁻¹ * (V i)ᴴ,V,
    fun i => support_prod (supported_inverse hs hu) (support_adj (hv i _ hp hc)),
    fun i => hv i _ hp hc,fun X => ?_⟩
  rw [corrected_apply,he X,pull,Matrix.mul_sum]
  simp only [mul_assoc]

end Visible
end Barrier.Thermal


