import Barrier.PlaneScale
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
open TwoD TwoD.B
namespace Barrier.Shell
open Schatten Propagation SquareTrace
set_option linter.unusedSectionVars false
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S} {h : Interaction d}
variable {μ : Micro} {L : ℕ} {periodic : Bool} {loc : S → Point μ L}
variable {R P X Y Q F : Finset S} {w u v : ℝ} {i j m : ℕ} {ρ σ : Alg d}

variable {A B C D : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]

variable {E G I J : Type} [Fintype E] [Fintype G] [Fintype I] [Fintype J]
  [DecidableEq E] [DecidableEq G] [DecidableEq I] [DecidableEq J]
variable {Z : ℕ → Finset S} {n : ℕ}
open Register RingRecord DoubleCut

namespace Plane
open Thermal.Band.PlanarScale
variable {H C₀ c₀ : ℝ} {W N : ℕ} {U : Finset S}

variable (r : Five P Z) (a : Register d P A) (b : Register d (gap P (Z 1)) B)
    (c : Register d (gap (Z 1) (Z 2)) C) (f : Register d (gap (Z 2) (Z 4)) D)
    (g : Register d (gap (Z 4) (Z 6)) E) (k : Register d (gap (Z 6) (Z 8)) G)
    (t : Register d (Z 8)ᶜ (I × J))

theorem Choices.local_estimate {h₀ : ℕ} (q : Choices μ C₀ c₀ (2+h₀) 24) (h₁ : 1 ≤ h₀)
    (hh : Physical μ L periodic loc h R) (hρ : State ρ) (T : Tests d)
    (he : Enclosure periodic loc R (width c₀ (2+h₀)) (2+h₀) P U)
    (hz : Z = zone periodic loc R P (width c₀ (2+h₀))) :
    let τ := live r a b c f g k t ρ
    let p := exponent μ C₀ c₀ (2+h₀)
    State τ ∧ rankOne τ ≤ ((h₀:ℝ)^24)⁻¹ +
      constant μ c₀ * (h₀:ℝ)^(degree μ c₀) *
        Real.exp (constant μ c₀ * (1/p) * (Real.log (2+h₀))^4) *
        testSum p T (μ.β • energy h) ρ U ^ (1/32:ℝ) := by
  have hH : (1:ℝ) ≤ h₀ := by exact_mod_cast h₁
  have hpos := zero_lt_one.trans_le hH
  have hp : 0 < exponent μ C₀ c₀ (2+h₀) := zero_lt_one.trans q.valid.parameters.power
  obtain ⟨ht,hs⟩ := q.main r a b c f g k t hh hρ T he hz
  refine ⟨ht,hs.trans (add_le_add ?_ (mul_le_mul_of_nonneg_right
    (to_resolution μ c₀ hH hp) (Real.rpow_nonneg (testSum_nn _ _ _ _ _) _)))⟩
  apply inv_anti₀ (by positivity)
  exact pow_le_pow_left₀ hpos.le (by linarith) _

theorem eventually_choices (hD : μ.D = 2) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ C ≥ powerMin μ, ∀ c ≥ c₁,
      ∀ᶠ h₀ : ℕ in atTop, 1 ≤ h₀ ∧ Choices μ C c (2+h₀) 24 := by
  obtain ⟨c₁,hc₁,hc⟩ := choices hD 24
  refine ⟨c₁,hc₁,fun C hC c hc' => (eventually_ge_atTop 1).and ?_⟩
  have ht : Tendsto (fun h₀ : ℕ => 2+(h₀:ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2))
      tendsto_natCast_atTop_atTop
  exact ht.eventually (hc C hC c hc')

end Plane

end Barrier.Shell


