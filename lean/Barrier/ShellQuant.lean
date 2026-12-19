import Barrier.ShellData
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

theorem quantitative (hh : Physical μ L periodic loc h R) (hw : μ.r ≤ w)
    (hm : patchThreshold μ w ≤ m) (hρ : State ρ)
    (hz : Z = zone periodic loc R P w) {z : ℝ}
    (hn : ((Z 16).card:ℝ) ≤ z) (hm' : (m:ℝ) ≤ z)
    (hd : Rate.Data μ w z (common μ w (Rate.distance periodic loc R P w m h ρ))) :
    let τ := live r a b c f g k t ρ
    let x := Rate.distance periodic loc R P w m h ρ
    State τ ∧ bar τ ≤ z^44*common μ w x ^ (1/4:ℝ) ∧
      fOne (leftTwo (ends (regroup τ))) + Real.sqrt 2 * bar τ ^ (1/4:ℝ) ≤
      z^46*(Real.exp (-(Rate.rate μ/32)*w) + x ^ (1/16:ℝ)) := by
  subst Z
  obtain ⟨ht,hf,hb⟩ := prior r a b c f g k t hh hw hm hρ rfl (le_refl _)
  have h₆ := hd.count hn (zone_mono hd.width (by decide : 6 ≤ 16))
  have he := hd.cost hn hm' (le_max_right _ _)
  have h₁ := hd.doubled h₆ he
  have h₂ := hd.total h₆ he (common_sq _ _ _) (bar_nonneg ht) hf hb
  have h₃ := hd.zero
  exact ⟨ht,hb.trans h₁.le,h₂.trans
    (mul_le_mul_of_nonneg_left (common_split _ _ (distance_nn _ _ _ _ _ _ _ _))
      (by positivity))⟩

end Barrier.Shell


