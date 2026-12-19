import Barrier.BlockTails
noncomputable section
open Matrix MeasureTheory Filter Topology NormedSpace
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
open TwoD TwoD.B
namespace Barrier.Block
open Propagation Schatten SquareTrace
set_option linter.unusedSectionVars false
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S} {h : Interaction d}
variable {P Q X F : Finset S} {A B T V : Alg d} {a : Bounds} {β u v c b r t : ℝ}
variable {φ : Alg d →L[ℂ] ℂ} {n k : ℕ}

variable {z : ℂ} {j : ℕ} {h' : Interaction d} {f : Alg d →L[ℂ] Alg d}

theorem Turns.compare (g : Turns a f r) (hr : r*speed a ≤ 1/2)
    (hh : ActiveBound a β h) (hg : ActiveBound a β h') (hs : P.card ≤ a.m₀)
    (hx : Localizes P T) (hu : 0 ≤ u) (ht : ProductBound T u)
    (hz : ‖z‖*speed a ≤ 1/4)
    (he : ∀ n < j, (ad (β • energy h) ^ n) T = (ad (β • energy h') ^ n) T) :
    ProductBound (f (cKick (β • energy h) z T - cKick (β • energy h') z T))
      (8 * (1/2:ℝ)^j * u) := by
  intro φ c hc hφ
  have hs' := speed_pos a
  have hv : 0 < 1-r*speed a := by linarith
  have hv₂ : 1/(1-r*speed a) ≤ 2 := (div_le_iff₀ hv).mpr (by linarith)
  have h₁ : ‖z‖*speed a*(1/(1-r*speed a)) ≤ 1/2 :=
    (mul_le_mul_of_nonneg_left hv₂ (by positivity)).trans (by linarith)
  have h₂ := g.growth (by linarith) hc hφ
  apply (h₂.compare (by positivity) hc hh hg hs hx hu ht h₁ he).trans
  calc
    _ ≤ 4*((1/2:ℝ)^j*(2*u*c)) := by gcongr
    _ = _ := by ring

theorem ProductBound.norm (h : ProductBound T u) : ‖T‖ ≤ u := by
  have := config_ne d
  obtain ⟨ψ,hψ,he⟩ := exists_dual_vector'' ℂ T
  have h₁ : TestsProduct ψ 1 := by
    intro _ Y hy
    exact (ψ.le_opNorm Y).trans (by rw [CStarRing.norm_of_mem_unitary hy.unit,mul_one];exact hψ)
  have h₂ := h ψ 1 zero_le_one h₁
  simpa [he] using h₂

theorem ProductBound.nn (h : ProductBound T u) : 0 ≤ u := (norm_nonneg T).trans h.norm

theorem bound_zero (d : Sites S) : ProductBound (0 : Alg d) 0 :=
  fun _ _ _ _ => by simp

theorem ProductBound.smul (h : ProductBound T u) (z : ℂ) :
    ProductBound (z • T) (‖z‖*u) := by
  intro φ c hc hφ
  rw [map_smul,norm_smul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h φ c hc hφ) (norm_nonneg _)

end Barrier.Block


