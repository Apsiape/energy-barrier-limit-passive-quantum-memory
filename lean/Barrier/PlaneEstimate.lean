import Barrier.PlaneTransform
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

def exponent (μ : Micro) (C c H : ℝ) := 2*(multiple μ C (width c H):ℝ)

theorem Choices.main (q : Choices μ C₀ c₀ H N)
    (hh : Physical μ L periodic loc h R) (hρ : State ρ) (T : Tests d)
    (he : Enclosure periodic loc R (width c₀ H) H P U)
    (hz : Z = zone periodic loc R P (width c₀ H)) :
    let τ := live r a b c f g k t ρ
    let p := exponent μ C₀ c₀ H
    State τ ∧ rankOne τ ≤ (H^N)⁻¹ +
      coeff μ * H^(degree μ c₀) * Real.exp (slope μ c₀ * (1/p) * (Real.log H)^4) *
        testSum p T (μ.β • energy h) ρ U ^ (1/32:ℝ) := by
  have hn : ((Z 16).card:ℝ) ≤ H^(μ.D+1) := by rw [hz];exact q.count hh he
  have hw : c₀*Real.log H ≤ (width c₀ H:ℝ) := Nat.le_ceil _
  obtain ⟨ht,hb⟩ := spatial_remainder r a b c f g k t hh hρ q.large
    q.collar hw q.scale q.lower q.upper hz hn
  exact ⟨ht,hb.trans (add_le_add le_rfl (estimate_distance q.valid hh he hρ T rfl))⟩

end Plane

end Barrier.Shell


