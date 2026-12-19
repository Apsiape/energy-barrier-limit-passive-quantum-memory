import Barrier.WeightedInterpolation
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

variable {Λ : Alg d →L[ℂ] Alg d} {p s : ℝ}

def revolveMap (W : Alg d) : Alg d →L[ℂ] Alg d :=
  ((ContinuousLinearMap.mul ℂ (Alg d)).flip Wᴴ).comp (ContinuousLinearMap.mul ℂ (Alg d) W)

def transported (W : Alg d) (Λ : Alg d →L[ℂ] Alg d) :=
  (revolveMap W).comp (Λ.comp (revolveMap Wᴴ))

theorem transported_apply (W : Alg d) (Λ : Alg d →L[ℂ] Alg d) (X : Alg d) :
    transported W Λ X = W * Λ (Wᴴ * X * W) * Wᴴ := by
  change W * Λ (Wᴴ * X * Wᴴᴴ) * Wᴴ = _
  rw [conjTranspose_conjTranspose]

theorem transported_local (hw : Supported d R W) (h : ActsOn R Λ) :
    ActsOn R (transported W Λ) := by
  obtain ⟨α,hα,V,T,hv,ht,he⟩ := h
  refine ⟨α,hα,fun i => W * V i * Wᴴ,fun i => W * T i * Wᴴ,
    fun i => support_prod (support_prod hw (hv i)) (support_adj hw),
    fun i => support_prod (support_prod hw (ht i)) (support_adj hw),fun X => ?_⟩
  rw [transported_apply,he,Matrix.mul_sum,Matrix.sum_mul]
  simp only [mul_assoc]

theorem transported_one (hu : W ∈ unitary (Alg d)) (h : Λ 1 = 1) :
    transported W Λ 1 = 1 := by
  rw [transported_apply,mul_one,show Wᴴ*W=1 from hu.1,h,mul_one]
  exact hu.2

theorem revolve_power (hu : W ∈ unitary (Alg d)) (hρ : ρ.PosDef) (s : ℝ) :
    positivePower (W * ρ * Wᴴ) s = W * positivePower ρ s * Wᴴ := by
  let V : unitary (Alg d) := ⟨_,hu⟩
  let φ := (Unitary.conjStarAlgAut ℂ (Alg d) V).toStarAlgHom
  have hc : Continuous φ := LinearMap.continuous_of_finiteDimensional φ.toLinearMap
  exact (StarAlgHom.map_cfc φ (fun x : ℝ => x^s) ρ
    (Houghton.spec_continuousOn _ _) hc hρ.isHermitian (hρ.isHermitian.isSelfAdjoint.map φ)).symm

theorem revolve_sn (hu : W ∈ unitary (Alg d)) (hp : 1 < p) (X : Alg d) :
    sn p (W * X * Wᴴ) ≤ sn p X := by
  apply (sn_mul_right hp _ _).trans
  apply (mul_le_of_le_one_right (Schatten.nonneg _ _) (unitary_bound (unitary_star hu))).trans
  exact (sn_mul_left hp _ _).trans (mul_le_of_le_one_left (Schatten.nonneg _ _) (unitary_bound hu))

theorem transported_bound (hu : W ∈ unitary (Alg d)) (hp : 1 < p) (hρ : ρ.PosDef)
    (hc : 0 ≤ c) (h : ∀ X, sn p (Λ X * positivePower ρ s) ≤ c * sn p (X * positivePower ρ s))
    (X : Alg d) :
    sn p (transported W Λ X * positivePower (W * ρ * Wᴴ) s) ≤
      c * sn p (X * positivePower (W * ρ * Wᴴ) s) := by
  have hW : Wᴴ*W = 1 := hu.1
  have h₁ (Y : Alg d) : W*Y*Wᴴ * (W * positivePower ρ s * Wᴴ) = W*(Y*positivePower ρ s)*Wᴴ := by
    simp only [mul_assoc]
    rw [← mul_assoc Wᴴ W,hW,one_mul]
  have h₂ : Wᴴ*X*W * positivePower ρ s =
      Wᴴ * (X * (W * positivePower ρ s * Wᴴ)) * Wᴴᴴ := by
    rw [conjTranspose_conjTranspose]
    simp only [mul_assoc,hW,mul_one]
  rw [transported_apply,revolve_power hu hρ,h₁]
  apply (revolve_sn hu hp _).trans
  apply (h _).trans
  rw [h₂]
  exact mul_le_mul_of_nonneg_left (revolve_sn (unitary_star hu) hp _) hc

end Visible
end Barrier.Thermal


