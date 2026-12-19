import Barrier.SchedulePlan

noncomputable section
open Matrix TwoD Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier
set_option linter.unusedSectionVars false
variable {A B S : Type} [Fintype A] [Fintype B] [Fintype S]
  [DecidableEq A] [DecidableEq B] [DecidableEq S]

open TwoD.B Schatten
namespace Schedule
open Propagation
variable {d : Sites S} {F X Y : Finset S}
variable {H K J V W U R P T : Alg d}
variable {u v t p c M : ℝ}

open Filter Topology
variable {b C N τ : ℝ} {w : S → ℝ}

variable {a : Bounds} {β : ℝ} {h : Interaction d}


variable {Λ : Alg d → Alg d → Alg d → Prop}

theorem residual (g : Admissible X F Λ) (hm : 0 ≤ M)
    {b b' : ℝ → ℝ} (hb : ∀ s, HasDerivAt b (b' s) s) (hi : 0 ≤ b 0)
    (h : Plan Λ t U R V W)
    (he : ∀ {s : ℝ} {A B : Alg d}, Run F Λ s A B → s ≤ t →
      ∀ {H K J}, Λ H K J → Cost X F M (error A B J) (b' s)) : Cost X F M (U*Rᴴ-V*Wᴴ) (b t) := by
  have := config_ne d
  induction h with
  | nil => simpa using (Cost.zero (d := d) (X := X) (F := F) (M := M) hi)
  | @step H K J t u U R V W h hΛ hU ih =>
    have hrun := h.run F
    have hj := g.herm hΛ
    have hs := g.right hΛ
    have hl := g.left hΛ
    have gen := g.generators hΛ
    have h₁ := (gen.full.sub hj).neg
    have h₂ := gen.reduced.sub hj
    have h₃ := supported_sub gen.supp hs
    have h₄ : Supported d Xᶜ (-(H-J)) := by simpa using support_scalar hl (-1)
    have hu := hrun.units g
    have hb' (y : ℝ) : HasDerivAt (fun z => b (t+z)) (b' (t+y)) y := by
      simpa only [Function.comp_def,one_smul] using!
        (hb (t+y)).scomp y ((hasDerivAt_id' y).const_add t)
    have h0 : Cost X F M (frame H K J U R 0 - V*Wᴴ) (b (t+0)) := by
      simp only [frame,travel_zero,Matrix.one_mul,Matrix.mul_one,add_zero]
      exact ih (fun h' het => he h' (het.trans (le_add_of_nonneg_right hU)))
    let a (y : ℝ) := travel (-(H-J)) y * error (travel H y * U) (travel K y * R) J *
      ((travel K y * R)ᴴ * travel (K-J) y)
    have hg (y : ℝ) (hy : y ∈ Icc (0:ℝ) u) : Cost X F M (a y) (b' (t+y)) := by
      have hv := (hrun.step hΛ hy.1).units g
      exact (he (hrun.step hΛ hy.1) (add_le_add le_rfl hy.2) hΛ).absorb hm (travel_support h₄ _)
        (support_prod (support_adj hv.2.2) (travel_support h₃ _))
        (travel_unitary h₁ _) (mul_mem (adj_unitary hv.2.1) (travel_unitary h₂ _))
    apply unframe_cost g hΛ hm
    exact cost_fence (f := fun x => frame H K J U R x - V*Wᴴ) (g := a) hU
      (fun x => (frame_deriv H K J U R gen.reduced hu.2.1 x).sub_const (V*Wᴴ)) hb' h0 hg

end Schedule
end Barrier


