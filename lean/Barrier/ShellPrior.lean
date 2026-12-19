import Barrier.ShellFive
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

theorem prior (hh : Physical μ L periodic loc h R) (hw : μ.r ≤ w)
    (hm : patchThreshold μ w ≤ m) (hρ : State ρ)
    (hz : Z = zone periodic loc R P w) (hn : (Z 6).card ≤ n) :
    let τ := live r a b c f g k t ρ
    let ε := cost periodic loc R P w m h ρ
    State τ ∧ fOne (leftTwo (ends (regroup τ))) ≤ liveBound μ n w ε ∧
      bar τ ≤ doubledBound μ n w ε := by
  subst Z
  obtain ⟨σ,hσ⟩ := compare (P := P) hh hw hm hρ
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hσ.five_bounds hh hρ hw r hn
  have hx := (Finset.card_le_card (r.third.trans r.fourth)).trans hn
  let rest := f.extend (g.extend (k.extend t r.fifth) r.fourth) r.third
  have hu := inner_bound hh hρ hσ.state r.first r.second a b c rest zone_sub hx hσ.distance h₁ h₂
  have hv := outer_bound hh hρ r.third r.fourth r.fifth (core r.first r.second a b c)
    f g k t zone_sub hn h₃ h₄ h₅
  rw [← core_ends] at hu
  exact ⟨(core r.first r.second a b c).state rest hρ,hu,hv⟩

end Barrier.Shell


