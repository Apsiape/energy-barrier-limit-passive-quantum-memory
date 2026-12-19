import Barrier.ScheduleLists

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

theorem endpoint_bound (ha : ActiveBound a β h) (hw : Weights h F w) (hm : 0 ≤ M)
    (g : Admissible X F Λ) {f : ℝ → ℝ} (hf : 0 ≤ f t) (hs : Response X F Λ M τ b w f)
    (hX : Separate h X F) (hu : Run F Λ t U R) (ht : t ≤ τ) :
    Cost X F M (error U R (endpoint h β X))
      (a.I₀ * Propagation.scale a * f t * Real.exp (b*t) * ∑ x ∈ X, w x) := by
  let r (i : Fin h.count) := multiplier a * ‖β • h.term i‖ *
    (f t * Real.exp (b*t) * ∑ x ∈ h.supp i, w x)
  have hh (i : Fin h.count) (hi : i ∈ touching h X) :
      Cost X F M (error U R (β • h.term i)) (r i) := by
    have he := Response.localOp hs g hm hw.pos hf hu Run.nil
      (by simpa) (hX i hi) (ha.small i) (support_scalar (H := h.term i) (h.localTerm i) β)
    simpa [r] using he
  rw [endpoint_eq,show ∀ A : Fin h.count → Alg d,
      error U R (∑ i ∈ touching h X, A i) = ∑ i ∈ touching h X, error U R (A i) by
    intro A; simp only [error,Matrix.mul_sum,Matrix.sum_mul,Finset.sum_sub_distrib]]
  apply (Cost.sum _ hh).mono
  have he := Propagation.scale_pos a
  let e (x : S) := Propagation.scale a * (f t*Real.exp (b*t))*w x
  have he' (x : S) : 0 ≤ e x := by have := hw.pos x; unfold e; positivity
  have hr (i : Fin h.count) (x : S) (hx : x ∈ h.supp i) : r i ≤ e x :=
    local_scale_le ha hw hx ((ha.2 i).2.trans (by linarith [a.hJ])) (by positivity)
  apply (incidence_sum ha X r e he' hr).trans_eq
  unfold e
  rw [← Finset.mul_sum]
  ring


theorem control_error (hw : ∀ x, 0 < w x) (hm : 0 ≤ M) (hx : Disjoint X F) (hτ : 0 ≤ τ)
    (hc : 0 ≤ C) (hb : Envelope X F (Lists a d X F w) M τ (Propagation.rate a X w τ) C)
    (hu : Run F (Lists a d X F w) t U R) (ht : t ≤ τ) (hl : Lists a d X F w H K J) :
    Cost X F M (error U R J) (C*Propagation.rate a X w τ/2 * Real.exp (Propagation.rate a X w τ*t)) := by
  have g := admissible a d w hx
  have hv := velocity_pos a
  have hr := Propagation.rate_nonneg a X hw hτ
  have hs : Response X F (Lists a d X F w) M τ (Propagation.rate a X w τ) w
      (fun _ => C*velocity a*Real.exp (velocity a*τ)*τ) :=
    Iteration.delayed g hw hm hr hv.le hc (source_step hm g hc hb)
  cases hl with
  | localPiece ha hw hX hg hG =>
    apply (endpoint_bound ha hw hm g (by positivity) hs hX hu ht).mono
    apply le_of_eq
    unfold Propagation.rate
    ring

theorem envelope (a : Bounds) (d : Sites S) (hw : ∀ x, 0 < w x) (hm : 0 ≤ M)
    (hx : Disjoint X F) (hτ : 0 ≤ τ) :
    Envelope X F (Lists a d X F w) M τ (Propagation.rate a X w τ) 1 := by
  apply close_base (admissible a d w hx) hx hm (Propagation.rate_nonneg a X hw hτ)
  intro C hc hb t U R hu ht H K J hl
  exact control_error hw hm hx hτ hc hb hu ht hl

end Schedule
end Barrier


