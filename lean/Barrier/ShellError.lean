import Barrier.ShellBudget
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

namespace Rate
variable {z t α β x y : ℝ} {n l k : ℕ}

theorem Data.count (_a : Data μ w z t) (hP : (X.card:ℝ) ≤ z) (hx : Y ⊆ X) :
    (Y.card:ℝ) ≤ z :=
  (Nat.cast_le.mpr (Finset.card_le_card hx)).trans hP

theorem Data.physical (a : Data μ w z t)
    (hp : ((zone periodic loc R P w 16).card:ℝ) ≤ z) (hm : (m:ℝ) ≤ z) :
    let Z := zone periodic loc R P w
    Bound z t 33 1 (physicalCost periodic loc R (Z 15) (Z 10) w m) := by
  intro Z
  have hw := a.width
  have h₁ : Schatten.region periodic loc (Z 10) w ∩ R ⊆ Z 16 :=
    zone_expand (Finset.Subset.refl _) (by norm_num; linarith)
  have h₂ : Schatten.region periodic loc (Z 15) w ∩ R ⊆ Z 16 :=
    zone_expand (Finset.Subset.refl _) (by norm_num; linarith)
  have h₃ := a.scale (a.count hp (zone_mono hw (by decide : 15 ≤ 16)))
  have h₄ := a.num (x := 2) (by norm_num) (by norm_num)
  have h₅ := (h₃.add (h₄.mul (a.card hm))).mul a.strong
  simpa [physicalCost,Z] using h₅.add (a.potential (a.count hp h₁) (a.count hp h₂) hm)

def distance (periodic : Bool) (loc : S → Point μ L) (R P : Finset S) (w : ℝ) (m : ℕ)
    (h : Interaction d) (ρ : Alg d) :=
  let p : ℝ := 2*m
  let K := μ.β • energy h
  avoid p K (zone periodic loc R P w 15) (target p K ρ)

theorem distance_nn (periodic : Bool) (loc : S → Point μ L) (R P : Finset S) (w : ℝ)
    (m : ℕ) (h : Interaction d) (ρ : Alg d) :
    0 ≤ distance periodic loc R P w m h ρ := avoid_nonneg _ _ _ _

theorem Data.cost (a : Data μ w z t) (hp : ((zone periodic loc R P w 16).card:ℝ) ≤ z)
    (hm : (m:ℝ) ≤ z) (hd : distance periodic loc R P w m h ρ ≤ t) :
    Bound z t 34 1 (Shell.cost periodic loc R P w m h ρ) := by
  have h₄ := a.num (x := 4) (by norm_num) (by norm_num)
  have h₂ := a.num (x := 2) (by norm_num) (by norm_num)
  have h₁ := (h₄.mul (h₂.mul (a.card hm))).mul (a.error (distance_nn _ _ _ _ _ _ _ _) hd)
  have hb := h₁.add (a.physical hp hm)
  simp only [zero_add,min_self] at hb
  exact hb.smaller (div_nonneg hb.nn (by norm_num)) (div_le_self hb.nn (by norm_num : (1:ℝ) ≤ 2))

end Rate

end Barrier.Shell


