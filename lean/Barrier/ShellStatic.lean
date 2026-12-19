import Barrier.ShellDecay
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

variable (r : Five P Z) (a : Register d P A) (b : Register d (gap P (Z 1)) B)
    (c : Register d (gap (Z 1) (Z 2)) C) (f : Register d (gap (Z 2) (Z 4)) D)
    (g : Register d (gap (Z 4) (Z 6)) E) (k : Register d (gap (Z 6) (Z 8)) G)
    (t : Register d (Z 8)ᶜ (I × J))

open Rate

def rankOne (τ : Op (Live (A × B × C) D E G I J)) :=
  fOne (leftTwo (ends (regroup τ))) + Real.sqrt 2 * bar τ ^ (1/4:ℝ)

theorem spatial_remainder (hh : Physical μ L periodic loc h R) (hρ : State ρ)
    {H c₀ : ℝ} {N : ℕ} (hH : 1 ≤ H) (hc : collar μ N ≤ c₀) (hw : c₀*Real.log H ≤ w)
    (hs : thresholds μ H w)
    (hm : patchThreshold μ w ≤ m) (hm' : (m:ℝ) ≤ H^(μ.D+1))
    (hz : Z = zone periodic loc R P w) (hn : ((Z 16).card:ℝ) ≤ H^(μ.D+1)) :
    let τ := live r a b c f g k t ρ
    let x := Rate.distance periodic loc R P w m h ρ
    State τ ∧ rankOne τ ≤ (H^N)⁻¹ + H^(Rate.power μ) * x ^ (1/16:ℝ) := by
  have hd := hs.2.2 _ (distance_le (periodic := periodic) (loc := loc) (R := R)
    (P := P) (h := h) hs.1 hm hρ)
  obtain ⟨ht,_,he⟩ := quantitative r a b c f g k t hh hs.1 hm hρ hz hn hm' hd
  refine ⟨ht,he.trans ?_⟩
  rw [mul_add]
  exact add_le_add (absorb hH hc hw) (by rw [← pow_mul,Rate.power])

end Barrier.Shell


