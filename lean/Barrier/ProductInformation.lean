import Barrier.AttachProduct

noncomputable section
open Matrix TwoD Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier
set_option linter.unusedSectionVars false
variable {A B S : Type} [Fintype A] [Fintype B] [Fintype S]
  [DecidableEq A] [DecidableEq B] [DecidableEq S]


theorem entropy_change {ρ σ : Op A} (h : State ρ) (g : State σ) :
    |H ρ - H σ| ≤ omegaD (Fintype.card A) (variation ρ σ) := by
  let e : Unit × A ≃ A := ⟨Prod.snd,fun x => ((),x),by intro x; rfl,by intro x; rfl⟩
  have he : dropR (ρ.submatrix e e) = dropR (σ.submatrix e e) := by
    ext i j : 1
    exact (show trace ρ = trace σ from h.2.trans g.2.symm)
  have ht := conditional_continuity (h.relabel e) (g.relabel e)
  rwa [conditional,conditional,H_relabel h,H_relabel g,he,sub_sub_sub_cancel_right,
    variation_relabel] at ht

theorem mi_perturb {ρ σ : Op (A × B)} (h : State ρ) (g : State σ)
    {D ε : ℝ} (hd : Real.log (Fintype.card B) ≤ D) (he : variation ρ σ ≤ ε) :
    mi ρ ≤ mi σ + 12*(1+D)*ε^(3/4:ℝ) := by
  have hu := conditional_continuity h g
  have ht := entropy_change h.right g.right
  have hv := variation_marginal h g
  have := h.right.inhabited
  replace ht := ht.trans (omegaD_mono (by exact_mod_cast (Fintype.card_pos (α := B)))
    (variation_nonneg h.right g.right) hv (variation_le_one h g))
  have hb := omegaD_perturb (variation_nonneg h g) (variation_le_one h g) hd
    ((logDim_nonneg B).trans hd) he
  unfold mi
  unfold conditional at hu
  linarith only [(abs_le.mp hu).1,(abs_le.mp ht).2,hb]

theorem mi_prod {ρ : Op A} {σ : Op B} (h : State ρ) (g : State σ) : mi (ρ ⊗ₖ σ) = 0 := by
  have hr : dropR (ρ ⊗ₖ σ) = ρ := by
    ext i j : 1
    simp only [dropR,of_apply,kroneckerMap_apply,← Finset.mul_sum]
    exact (congrArg (ρ i j * ·) g.2).trans (mul_one _)
  have hl : dropL (ρ ⊗ₖ σ) = σ := by
    ext i j : 1
    simp only [dropL,of_apply,kroneckerMap_apply,← Finset.sum_mul]
    exact (congrArg (· * σ i j) h.2).trans (one_mul _)
  rw [mi,hr,hl,H_tensor h g,sub_self]

end Barrier

