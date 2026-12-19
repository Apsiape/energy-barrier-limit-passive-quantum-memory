import Barrier.AttachGeometry
import Barrier.ArmRate
import Barrier.Readout

noncomputable section
open Matrix TwoD Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier
set_option linter.unusedSectionVars false
variable {A B S : Type} [Fintype A] [Fintype B] [Fintype S]
  [DecidableEq A] [DecidableEq B] [DecidableEq S]


theorem omegaD_perturb {d t D ε : ℝ} (h : 0 ≤ t) (h1 : t ≤ 1)
    (hd : Real.log d ≤ D) (hd0 : 0 ≤ D) (he : t ≤ ε) :
    omegaD d t ≤ 6*(1+D)*ε^(3/4:ℝ) := by
  have hb : omegaD d t ≤ omegaD (Real.exp (2*D)) t := by
    unfold omegaD
    rw [Real.log_exp]
    exact add_le_add (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) le_rfl
  exact (hb.trans (DoubleCut.rate hd0 h h1)).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow h he (by norm_num : (0:ℝ) ≤ 3/4)) (by positivity))

theorem variation_marginal {ρ σ : Op (A × B)} (h : State ρ) (g : State σ) :
    variation (dropL ρ) (dropL σ) ≤ variation ρ σ := by
  refine variation_map dropL (fun _ h => h.right) ?_ h g
  intro X Y t
  ext i j : 1
  simp [dropL,Finset.sum_add_distrib,Finset.smul_sum]

theorem cmi_change {ρ σ : Op (A × S × B)} (h : State ρ) (g : State σ) :
    |cmi ρ - cmi σ| ≤ 2 * omegaD (Fintype.card B) (variation ρ σ) := by
  let e := Equiv.prodAssoc A S B
  have hl := conditional_continuity (h.relabel e) (g.relabel e)
  have hr := conditional_continuity h.right g.right
  have hv := variation_marginal h g
  have := h.right.right.inhabited
  replace hr := hr.trans (omegaD_mono (by exact_mod_cast (Fintype.card_pos (α := B)))
    (variation_nonneg h.right g.right) hv (variation_le_one h g))
  rw [conditional,conditional,H_relabel h,H_relabel g,variation_relabel] at hl
  rw [conditional,conditional] at hr
  unfold cmi leftTwo
  rw [abs_le] at hl hr ⊢
  dsimp [e] at hl
  constructor <;> linarith only [hl.1,hl.2,hr.1,hr.2]

theorem cmi_perturb {ρ σ : Op (A × S × B)} (h : State ρ) (g : State σ)
    {D ε : ℝ} (hd : Real.log (Fintype.card B) ≤ D)
    (he : variation ρ σ ≤ ε) :
    cmi ρ ≤ cmi σ + 12*(1+D)*ε^(3/4:ℝ) := by
  have := h.right.right.inhabited
  have hb := omegaD_perturb (variation_nonneg h g) (variation_le_one h g) hd
    ((logDim_nonneg B).trans hd) he
  linarith only [(le_abs_self _).trans (cmi_change h g),hb]

end Barrier

