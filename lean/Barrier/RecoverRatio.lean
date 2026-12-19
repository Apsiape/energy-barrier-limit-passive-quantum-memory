import Barrier.RecoverTail
/- Adapted from the LaneB recovery proofs of the square-tori formalization, DOI 10.5281/zenodo.25365332. -/
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
open TwoD TwoD.B
namespace Barrier.Thermal
open LightCone
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

open Propagation
variable {h : Interaction d} {P U R : Finset S}
variable {b : Bounds} {r a t q j : ℝ}
variable {μ : Micro} {L : ℕ} {periodic : Bool} {loc : S → Point μ L}


open Schatten
variable {Z : ℕ → Finset S} {X : Alg d}


variable {m : ℕ} {ν : Measure ℝ} {f : ℝ → Alg d} {g : ℝ → ℝ}
variable {k : ℝ → ℂ} {H : Alg d}

variable {y v : ℝ} {h' : Interaction d}

open SquareTrace
variable {K D E Y : Alg d} {G G' : ℝ → Alg d} {Q : Finset S}

namespace Visible
variable {A W J T V M F : Alg d} {e c u : ℝ} {B : Layout}

def ratioMap (G W Y : Op ι) : Op ι →L[ℂ] Op ι :=
  ((ContinuousLinearMap.mul ℂ (Op ι)).flip (G*Y)).comp
    (ContinuousLinearMap.mul ℂ (Op ι) (G*W)⁻¹)

theorem ratio_apply (G W Y X : Op ι) :
    ratioMap G W Y X = (G*W)⁻¹ * X * (G*Y) := rfl

theorem ratio_loop {A H W Y J : Op ι} (ha : A.IsHermitian) (hh : H.IsHermitian)
    (t : ℝ) :
    let G := boltz (1/2) A
    ratioMap G W Y (dressedLoop A H (W * J * Y⁻¹) t) =
      (W⁻¹ * relativeWave A H t * W) * J * (Y⁻¹ * (relativeWave A H t)ᴴ * Y) := by
  dsimp only
  rw [ratio_apply,dressedLoop,echoZ_real,echoZ_real,relative_adj ha hh,Matrix.mul_inv_rev]
  simp only [mul_assoc]
  rw [← mul_assoc (boltz (1/2) A)⁻¹ (boltz _ _),inv_l (boltz_pd ha _).isUnit,one_mul,
    ← mul_assoc (boltz (1/2) A)⁻¹ (boltz _ _),inv_l (boltz_pd ha _).isUnit,one_mul]

theorem twist_star [Nonempty ι] (W X : Op ι) :
    twist W false Xᴴ = (twist W true X)ᴴ := by
  have hi : ((half W)⁻¹).IsHermitian := (half_pd W).isHermitian.inv
  rw [← back_twist,← half_twist,conjTranspose_mul,conjTranspose_mul,hi.eq,
    (half_pd _).isHermitian.eq,mul_assoc]

def opCost (e c r : ℝ) := longCost (e*(1+e)+e+2*e+2*c) r

set_option maxHeartbeats 600000 in
theorem ratio_bound (ha : A.IsHermitian) (hh : H.IsHermitian) (hj : J ∈ unitary (Alg d))
    (he : 0 ≤ e) (hc : ‖J-T‖ ≤ c) (hu : 0 ≤ u) (hr : fits (2*u) r)
    (hs : ∀ t : ℝ, |t| ≤ r →
      ‖twist W false (relativeWave A H t) - relativeWave A H t‖ ≤ e ∧
      ‖twist Y true (relativeWave A H t) - relativeWave A H t‖ ≤ e ∧
      ∃ V ∈ unitary (Alg d), ‖relativeWave A H t - V‖ ≤ e ∧ Commute V T)
    (hl : ∀ t : ℝ, ‖twist W false (relativeWave A H t)‖ ≤ Real.exp u ∧
      ‖twist Y true (relativeWave A H t)‖ ≤ Real.exp u) :
    let G := boltz (1/2) A
    let C := smoothRec A H (half W * J * (half Y)⁻¹)
    ‖(G * half W)⁻¹ * (C * (G * half Y)) - J‖ ≤ opCost e c r := by
  have : Nonempty (Config d) := config_ne d
  have hn := (norm_nonneg _).trans hc
  dsimp only
  rw [← mul_assoc,← ratio_apply]
  apply long_bound (by positivity) hr _ (loop_integrable ha hh _)
  · intro t ht
    obtain ⟨hf,hg,V,hv,hj',ht'⟩ := hs t ht
    rw [ratio_loop ha hh,back_twist,back_twist,twist_star]
    have hG : ‖(twist Y true (relativeWave A H t))ᴴ - (relativeWave A H t)ᴴ‖ ≤ e := by
      rw [← conjTranspose_sub,Matrix.l2_opNorm_conjTranspose]; exact hg
    apply (relative_short he hj (relative_unitary ha hh t) hv ht' hf hG).trans
    exact add_le_add (add_le_add le_rfl (by gcongr)) (by gcongr)
  intro t _
  obtain ⟨hf,hg⟩ := hl t
  rw [ratio_loop ha hh,back_twist,back_twist,twist_star]
  apply (norm_sub_le _ _).trans
  have hM := quad_bound _ _ _ hf (unitary_bound hj)
    (show ‖(twist Y true (relativeWave A H t))ᴴ‖ ≤ Real.exp u by rw [Matrix.l2_opNorm_conjTranspose]; exact hg)
  rw [mul_one,← Real.exp_add,← two_mul] at hM
  have h₁ := Real.one_le_exp (show 0 ≤ 2*u by positivity)
  rw [two_mul (Real.exp _)]
  exact add_le_add hM ((unitary_bound hj).trans h₁)

end Visible
end Barrier.Thermal


