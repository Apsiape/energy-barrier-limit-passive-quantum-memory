import Barrier.RemoteShell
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


theorem close_norm {f : ℂ → Alg d} {z : ℂ} (hc : Circuit.Close f z b r)
    (hs : b*r ≤ 1/2) : ‖(f z)ᴴ‖ ≤ 2 := by
  have := config_ne d
  have ht : ‖f z‖ ≤ ‖f z-1‖ + 1 := by simpa using norm_add_le (f z-1) (1 : Alg d)
  rw [show ‖(f z)ᴴ‖ = ‖f z‖ from norm_star _]
  linarith [hc.distance.norm]

theorem disk (hh : Physical μ L periodic loc h R) (hl : Lipschitz periodic loc R ℓ)
    (hw : 2*⌊μ.r⌋₊ ≤ w) (hw' : 0 < w) {z : ℂ}
    (hs : Block.price μ (below R ℓ (47*w)).card w * Circuit.radius (uniformBounds μ) ≤ 1/2)
    (hz : ‖z‖ ≤ Circuit.radius (uniformBounds μ)) :
    let q := bridge hh hl hw hw'
    ‖(q.error z)ᴴ‖ ≤ 2 ∧ ‖(q.back z)ᴴ‖ ≤ 2 := by
  have h₀ : Circuit.charge (uniformBounds μ) (Fintype.card (cuts h ℓ w)) (orders μ w) ≤
      Block.price μ (below R ℓ (47*w)).card w := by
    have := termCost_pos (uniformBounds μ)
    unfold Block.price Circuit.charge
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (root_count hh hl hw)) (by positivity)
  obtain ⟨h₁,h₂⟩ := (bridge_layout hh hl hw hw').disk h₀ hs hz
  exact ⟨close_norm h₁ hs,close_norm h₂ hs⟩

theorem real_link (q : Circuit d) (ha : q.full.IsHermitian) (hb : q.cut.IsHermitian)
    (hc : q.band.IsHermitian) (hd : q.thin.IsHermitian) (t : ℝ) :
    boltz t q.full * (q.error t)ᴴ = Block.link q.cut q.thin t * boltz t q.band := by
  rw [Circuit.error,Block.link,Block.link,Block.link,conjTranspose_mul,conjTranspose_mul,conjTranspose_mul,
    flow_adj ha,flow_adj hb,flow_adj hc,flow_adj hd,map_neg,Complex.conj_ofReal]
  rw [show boltz t q.full = flow q.full (-(t:ℂ)) by rw [← Complex.ofReal_neg,flow_real,neg_neg],
      show boltz t q.band = flow q.band (-(t:ℂ)) by rw [← Complex.ofReal_neg,flow_real,neg_neg]]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (flow q.full _),flow_cancel',Matrix.one_mul]

end Barrier.Remote


