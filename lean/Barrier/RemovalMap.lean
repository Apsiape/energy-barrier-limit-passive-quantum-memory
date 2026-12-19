import Barrier.TubeAction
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

/-- The larger region R supports the map. The smaller region J is
absent from every output. -/
structure Removes (J R : Finset S) (p s : ℝ) (K : Alg d) (c : ℝ)
    (Λ : Alg d →L[ℂ] Alg d) : Prop where
  localAction : ActsOn R Λ
  range : ∀ X, Supported d Jᶜ (Λ X)
  fixed : ∀ X, Supported d Rᶜ X → Λ X = X
  bound : ∀ X, sn p (Λ X * boltz s K) ≤ c * sn p (X * boltz s K)

def removalCost (δ ε : ℝ) := (1+6*δ)*(1+2*ε)*(1+6*δ)

theorem corrected_interpolation (hρ : ρ.PosDef) (hp : 1 < p)
    (hs : 0 < s) (hs' : s ≤ 1/2) (hsp : s*p=1) (hε : 0 ≤ ε) (he : ε ≤ 1/2)
    (h : Close ε (averageOut P (Cᴴ*C)) 1)
    (ho : Close ε (C * averageOut P ρ * Cᴴ) ρ) (X : Alg d) :
    sn p (corrected P C X * positivePower ρ s) ≤ (1+2*ε)*sn p (X * positivePower ρ s) := by
  have : Nonempty (Config d) := config_ne d
  obtain ⟨hl,hr⟩ := corrected_edges hε he h hρ ho
  exact interpolate_weight hρ (by positivity) hs hs' hl hr hp hsp X

theorem transfer_weight (hd : 0 ≤ δ) (hc : 0 ≤ c)
    (h : ∀ M, sn p (Λ M * positivePower ρ s) ≤ c * sn p (M * positivePower ρ s))
    (ht : ∀ M, sn p (M * positivePower ρ s) ≤ (1+6*δ)*sn p (M * boltz s K) ∧
      sn p (M * boltz s K) ≤ (1+6*δ)*sn p (M * positivePower ρ s)) (X : Alg d) :
    sn p (Λ X * boltz s K) ≤ (1+6*δ)*c*(1+6*δ)*sn p (X * boltz s K) := by
  apply (ht _).2.trans
  rw [mul_assoc (1+6*δ) c, mul_assoc (1+6*δ) (c * _),mul_assoc c]
  exact mul_le_mul_of_nonneg_left ((h X).trans
    (mul_le_mul_of_nonneg_left (ht X).1 hc)) (by positivity)

theorem removal_map {J : Finset S} (hρ : ρ.PosDef) (hp : 1 < p)
    (hs : 0 < s) (hs' : s ≤ 1/2) (hsp : s*p=1) (hε : 0 ≤ ε) (he : ε ≤ 1/2)
    (h : Close ε (averageOut P (Cᴴ*C)) 1)
    (ho : Close ε (C * averageOut P ρ * Cᴴ) ρ)
    (hj : J ⊆ P) (hr : P ⊆ R) (hc : Supported d R C)
    (hw : W ∈ unitary (Alg d)) (hw' : Supported d R W) (hm : Supported d Jᶜ W)
    (hd : 0 ≤ δ)
    (ht : ∀ M, sn p (M * positivePower (W*ρ*Wᴴ) s) ≤ (1+6*δ)*sn p (M * boltz s K) ∧
      sn p (M * boltz s K) ≤ (1+6*δ)*sn p (M * positivePower (W*ρ*Wᴴ) s)) :
    Removes J R p s K (removalCost δ ε) (transported W (corrected P C)) := by
  have hu := normalizer_unit (by linarith : ε < 1) h
  have hl := transported_local hw' (corrected_local hu hr hc)
  refine ⟨hl,fun X => ?_,fun _ hx => hl.fixed (transported_one hw (corrected_one hu)) hx,?_⟩
  · rw [transported_apply]
    exact support_prod (support_prod hm
      (support_mono (corrected_range hu _) (Finset.compl_subset_compl.mpr hj))) (support_adj hm)
  exact transfer_weight hd (by positivity) (transported_bound hw hp hρ (by positivity)
    (corrected_interpolation hρ hp hs hs' hsp hε he h ho)) ht

end Visible
end Barrier.Thermal


