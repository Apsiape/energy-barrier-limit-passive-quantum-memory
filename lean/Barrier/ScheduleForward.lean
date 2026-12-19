import Barrier.ScheduleBackward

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

theorem forward_control (g : Admissible X F Λ) (hx : Disjoint X F) (hm : 0 ≤ M)
    {b b' : ℝ → ℝ} (hb : ∀ s, HasDerivAt b (b' s) s) (hi : 1 ≤ b 0)
    (h : Run F Λ t U R)
    (he : ∀ {s : ℝ} {A B : Alg d}, Run F Λ s A B → s ≤ t →
      ∀ {H K J}, Λ H K J → Cost X F M (error A B J) (b' s)) : Cost X F M U (b t) := by
  have := config_ne d
  induction h with
  | nil => exact (cost_one d X F M).mono hi
  | @gate t V W U R h hv ih =>
    intro φ hφ
    obtain ⟨x,hx'⟩ := hv.localAct
    exact ih he _ (hφ.site hm hx (CStarRing.norm_of_mem_unitary hv.unit).le hx')
  | @step H K J t u U R h hΛ hU ih =>
    have hj := g.herm hΛ
    have hs := g.right hΛ
    have hl := g.left hΛ
    have gen := g.generators hΛ
    have h₁ := (gen.full.sub hj).neg
    have h₂ := gen.reduced.sub hj
    have h₃ := supported_sub gen.supp hs
    have h₄ : Supported d Xᶜ (-(H-J)) := by simpa using support_scalar hl (-1)
    have hu := h.units g
    have hb' (y : ℝ) : HasDerivAt (fun z => b (t+z)) (b' (t+y)) y := by
      simpa only [Function.comp_def,one_smul] using!
        (hb (t+y)).scomp y ((hasDerivAt_id' y).const_add t)
    have h0 : Cost X F M (frame H K J U R 0) (b (t+0)) := by
      simp only [frame,travel_zero,Matrix.one_mul,Matrix.mul_one,add_zero]
      intro φ hφ
      exact ih (fun h' het => he h' (het.trans (le_add_of_nonneg_right hU)))
        _ (hφ.right hm (CStarRing.norm_of_mem_unitary (adj_unitary hu.2.1)).le
          (support_adj hu.2.2))
    let a (y : ℝ) := travel (-(H-J)) y * error (travel H y * U) (travel K y * R) J *
      ((travel K y * R)ᴴ * travel (K-J) y)
    have hg (y : ℝ) (hy : y ∈ Icc (0:ℝ) u) : Cost X F M (a y) (b' (t+y)) := by
      have hv := (h.step hΛ hy.1).units g
      exact (he (h.step hΛ hy.1) (add_le_add le_rfl hy.2) hΛ).absorb hm (travel_support h₄ _)
        (support_prod (support_adj hv.2.2) (travel_support h₃ _))
        (travel_unitary h₁ _) (mul_mem (adj_unitary hv.2.1) (travel_unitary h₂ _))
    have ht := cost_fence (g := a) hU (frame_deriv H K J U R gen.reduced hu.2.1) hb' h0 hg
    have hv := (h.step hΛ hU).units g
    exact Cost.unframe hm ht (travel_support h₄ _) (travel_support h₃ _) hv.2.2
      (travel_unitary h₁ _) (travel_unitary h₂ _) hv.2.1


end Schedule
end Barrier


