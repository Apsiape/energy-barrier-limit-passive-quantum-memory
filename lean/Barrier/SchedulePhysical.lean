import Barrier.ScheduleWidth
noncomputable section
open Matrix MeasureTheory Filter Topology NormedSpace
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
open TwoD TwoD.B
namespace Barrier.Block
open Propagation Schatten SquareTrace
set_option linter.unusedSectionVars false
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S} {h : Interaction d}
variable {P Q X F : Finset S} {A B T V : Alg d} {a : Bounds} {β u v c b r t : ℝ}
variable {φ : Alg d →L[ℂ] ℂ} {n k : ℕ}

open Thermal Thermal.Band Thermal.Visible LightCone
variable {μ : Micro} {L : ℕ} {periodic : Bool} {loc : S → Point μ L}
variable {R : Finset S} {ℓ : S → ℕ} {w m : ℕ} {i l : Fin h.count}
variable {I J : Finset (Fin h.count)}

open Schedule
variable {M s : ℝ} {G : Alg d}

theorem common_physical (hh : Physical μ L periodic loc h R) (hl : Lipschitz periodic loc R ℓ)
    (hw : μ.r < 20*(w:ℝ)) (hg : Supported d (below R ℓ (60*w))ᶜ G) (hG : G.IsHermitian)
    (hs : 0 ≤ s) (hs' : 2*s ≤ 1)
    (hu : |u| ≤ windowSize μ*w) (ht : |t| ≤ windowSize μ*w)
    (hm : 0 ≤ M) (he : ProductBound (T-1) c) :
    let X := below R ℓ (10*w)
    let Z := (below R ℓ (30*w))ᶜ
    Cost Z X M (T*(shifts (μ.β • energy h) G s u t)ᴴ -
      first h μ.β X Z t * (shifts (Schatten.inside h μ.β Xᶜ) G s u t)ᴴ)
        ((1+c)*Real.exp (orderPrice μ R.card w)-1) := by
  intro X Z
  have hb := level_buffer hh hl w
  obtain ⟨hy,hx⟩ := hb.separate (X := X) fun _ h => hw.trans_le (level_far h)
  have hg' : Supported d Z G :=
    support_mono hg (compl_le_compl (below_mono R ℓ (by omega)))
  apply (Schedule.common (physical_active hh) hb.weights hy hg' hG hx hm he s u t).mono
  have hc := he.nn
  refine sub_le_sub ?_ le_rfl
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (weighted_rate hs hs' hu ht)) (by positivity)

theorem in_disk (hs : 0 ≤ s) (hz : s+2*s*(2*w) ≤ Circuit.radius (uniformBounds μ))
    (hu : |u| ≤ windowSize μ*w) (ht : |t| ≤ windowSize μ*w) :
    ‖Circuit.point s (u+t)‖ ≤ Circuit.radius (uniformBounds μ) := by
  have h₁ : windowSize μ * (w:ℝ) ≤ (w:ℝ) := mul_le_of_le_one_left (by positivity) (min_le_left _ _)
  have h₂ : |u+t| ≤ 2*(w:ℝ) := by linarith [abs_add_le u t]
  apply (Circuit.point_norm _ _).trans
  rw [abs_of_nonneg hs]
  exact le_trans (by gcongr) hz

end Barrier.Block


