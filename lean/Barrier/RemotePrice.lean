import Barrier.RemoteWeight
noncomputable section
open Matrix MeasureTheory Filter Topology NormedSpace
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
open TwoD TwoD.B
namespace Barrier.Remote
open Block Broad
open Propagation Schatten SquareTrace
set_option linter.unusedSectionVars false
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S} {h : Interaction d}
variable {P Q X F : Finset S} {A B T V : Alg d} {a : Bounds} {β u v c b r t : ℝ}
variable {φ : Alg d →L[ℂ] ℂ} {n k : ℕ}

open Thermal Thermal.Band Thermal.Visible LightCone
variable {μ : Micro} {L : ℕ} {periodic : Bool} {loc : S → Point μ L}
variable {R : Finset S} {ℓ : S → ℕ} {w m : ℕ} {i l : Fin h.count}
variable {I J : Finset (Fin h.count)}


theorem price_mono (μ : Micro) (n : ℕ) (hw : w ≤ m) :
    Block.price μ n m ≤ Block.price μ n w := by
  have h := termCost_pos (uniformBounds μ)
  unfold Block.price Circuit.charge
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply mul_le_mul_of_nonneg_right _ h.le
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num)
    (Nat.add_le_add_right (Nat.div_le_div_right hw) _)

def bill := 2 * (Real.sqrt (2 * Real.exp 18) * 2)

theorem bill_nn : 0 ≤ bill := by unfold bill; positivity

theorem remove (hh : Physical μ L periodic loc h R) (hl : Lipschitz periodic loc R ℓ)
    (hm : 1 < (k:ℝ)) (hw : 0 < w) (hw' : w ≤ m)
    (hb : Block.Ready μ (below R ℓ (47*m)).card w (1/(2*(k:ℝ))))
    (h₀ : TestBound (below R ℓ 0) (below R ℓ m) (below R ℓ (25*m))
      (boltz (1/(2*k)) (centered h μ.β (below R ℓ (25*m)))) k (Real.exp 18)) :
    Single (below R ℓ 0) (below R ℓ m) (below R ℓ (47*m))
      (boltz (1/(2*k)) (μ.β • energy h)) (2*k) bill := by
  have he := single hm (boltz_pd (centered_herm _ _ _) _)
    (boltz_support (centered_support _ _ _) _) (below_mono _ _ (by omega))
    (Real.exp_pos _).le h₀
  have hs := (mul_le_mul_of_nonneg_right (price_mono μ (below R ℓ (47*m)).card hw')
    (Circuit.radius_pos _).le).trans hb.price_bound
  have hz : |1/(2*(k:ℝ))| ≤ Circuit.radius (uniformBounds μ) := by
    rw [abs_of_nonneg hb.low]
    exact (le_add_of_nonneg_right (by positivity)).trans hb.disk
  exact shifted hh hl (hb.wide.trans hw') (hw.trans_le hw') (by linarith)
    (Real.sqrt_nonneg _) hs hz (below_mono _ _ (Nat.zero_le _))
    (below_mono _ _ (by omega)) (restore hh he)

end Barrier.Remote


