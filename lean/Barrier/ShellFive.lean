import Barrier.ShellCore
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

structure Five (P : Finset S) (Z : ℕ → Finset S) : Prop where
  first : P ⊆ Z 1
  second : Z 1 ⊆ Z 2
  third : Z 2 ⊆ Z 4
  fourth : Z 4 ⊆ Z 6
  fifth : Z 6 ⊆ Z 8

theorem five (hw : 0 ≤ w) (hp : P ⊆ R) :
    Five P (zone periodic loc R P w) :=
  ⟨zone_base hw hp,zone_mono hw (by decide),zone_mono hw (by decide),
    zone_mono hw (by decide),zone_mono hw (by decide)⟩

def live (r : Five P Z) (a : Register d P A) (b : Register d (gap P (Z 1)) B)
    (c : Register d (gap (Z 1) (Z 2)) C) (f : Register d (gap (Z 2) (Z 4)) D)
    (g : Register d (gap (Z 4) (Z 6)) E) (k : Register d (gap (Z 6) (Z 8)) G)
    (t : Register d (Z 8)ᶜ (I × J)) (ρ : Alg d) : Op (Live (A × B × C) D E G I J) :=
  rings r.third r.fourth r.fifth (core r.first r.second a b c) f g k t ρ

structure FiveBounds (μ : Micro) (r : Five P Z) (ρ σ : Alg d) (n : ℕ) (w ε : ℝ) : Prop where
  first : info σ r.first ≤ tail μ n w
  second : info σ r.second ≤ tail μ n w
  third : info ρ r.third ≤ noise μ n w ε
  fourth : info ρ r.fourth ≤ noise μ n w ε
  fifth : info ρ r.fifth ≤ noise μ n w ε

theorem Comparison.five_bounds (g : Comparison periodic loc R P w m h ρ σ)
    (hh : Physical μ L periodic loc h R) (hρ : State ρ) (hw : μ.r ≤ w)
    (r : Five P (zone periodic loc R P w)) (hn : (zone periodic loc R P w 6).card ≤ n) :
    FiveBounds μ r ρ σ n w (cost periodic loc R P w m h ρ) := by
  have h₀ := zero_le_one.trans (μ.range_ge.trans hw)
  have h₁ := (Finset.card_le_card r.fourth).trans hn
  have h₂ := (Finset.card_le_card r.third).trans h₁
  have h₃ := (Finset.card_le_card r.second).trans h₂
  have h₄ := (Finset.card_le_card r.first).trans h₃
  have hp := r.first.trans zone_sub
  have he := g.nonneg hρ
  exact ⟨(g.info_le hh hw (zone_base (i := 0) h₀ hp) (by decide) (by decide) r.first).trans
      (tail_mono _ _ h₄),
    (g.info_le hh hw (i := 1) (Finset.Subset.refl _) (by decide) (by decide) r.second).trans
      (tail_mono _ _ h₃),
    (g.input_le hh hw hρ (i := 2) (Finset.Subset.refl _) (by decide) (by decide) r.third).trans
      (noise_mono _ _ h₂ he),
    (g.input_le hh hw hρ (i := 4) (Finset.Subset.refl _) (by decide) (by decide) r.fourth).trans
      (noise_mono _ _ h₁ he),
    (g.input_le hh hw hρ (i := 6) (Finset.Subset.refl _) (by decide) (by decide) r.fifth).trans
      (noise_mono _ _ hn he)⟩

end Barrier.Shell


