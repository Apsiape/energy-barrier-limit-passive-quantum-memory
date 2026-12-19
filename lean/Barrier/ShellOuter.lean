import Barrier.ShellInner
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

variable {Z U : Finset S} {n : ℕ} {E G : Type} [Fintype E] [Fintype G] [DecidableEq E] [DecidableEq G]
open Register RingRecord DoubleCut

def doubledBound (μ : Micro) (n : ℕ) (w ε : ℝ) :=
  3 * (factor * size μ n * noise μ n w ε ^ (3/8:ℝ))

theorem outer_bound
    (hh : Physical μ L periodic loc h R) (hρ : State ρ)
    (h₁ : X ⊆ Y) (h₂ : Y ⊆ Z) (h₃ : Z ⊆ U)
    (a : Register d X A) (b : Register d (gap X Y) B)
    (c : Register d (gap Y Z) C) (f : Register d (gap Z U) D)
    (g : Register d Uᶜ (E × G))
    (hz : Z ⊆ R) (hn : Z.card ≤ n)
    (hi : info ρ h₁ ≤ noise μ n w u) (hj : info ρ h₂ ≤ noise μ n w u)
    (hk : info ρ h₃ ≤ noise μ n w u) :
    bar (rings h₁ h₂ h₃ a b c f g ρ) ≤ doubledBound μ n w u := by
  have hs := record_le hh h₁ h₂ a b c hz hn
  have ha := factor_pos
  have := size_nn μ n
  have hb := record_nn A B C
  have hc := info_nn hρ h₁
  have hd := info_nn hρ h₂
  have he := info_nn hρ h₃
  have hf := hc.trans hi
  apply (rings_bound h₁ h₂ h₃ a b c f g hρ).trans
  calc
    _ ≤ factor * size μ n * (noise μ n w u ^ (3/8:ℝ) +
        noise μ n w u ^ (3/8:ℝ) + noise μ n w u ^ (3/8:ℝ)) := by gcongr
    _ = _ := by unfold doubledBound; ring

end Barrier.Shell


