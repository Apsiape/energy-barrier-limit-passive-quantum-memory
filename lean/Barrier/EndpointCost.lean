import Barrier.Endpoint

noncomputable section
open Matrix TwoD Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier
set_option linter.unusedSectionVars false
variable {A B S : Type} [Fintype A] [Fintype B] [Fintype S]
  [DecidableEq A] [DecidableEq B] [DecidableEq S]

open TwoD.B Schatten
namespace Propagation
variable {d : Sites S} {F X Y : Finset S}
variable {H K J V W U R P T : Alg d}
variable {u v t p c M : ℝ}

open Filter Topology
variable {b C N τ : ℝ} {w : S → ℝ}

variable {a : Bounds} {β : ℝ} {h : Interaction d}


theorem endpoint_bound (ha : ActiveBound a β h) (hw : Weights h F w) (hm : 0 ≤ M)
    (g : Generators F H K) {f : ℝ → ℝ} (hf : 0 ≤ f t) (hs : Signal X F H K M τ b w f)
    (hX : Separate h X F) (hu : Word F H K t U R) (ht : t ≤ τ) :
    Cost X F M (error U R (endpoint h β X))
      (a.I₀ * scale a * f t * Real.exp (b*t) * ∑ x ∈ X, w x) := by
  let r (i : Fin h.count) := multiplier a * ‖β • h.term i‖ *
    (f t * Real.exp (b*t) * ∑ x ∈ h.supp i, w x)
  have hh (i : Fin h.count) (hi : i ∈ touching h X) :
      Cost X F M (error U R (β • h.term i)) (r i) := by
    have he := Signal.localOp hs g hm hw.pos hf hu Word.nil
      (by simpa) (hX i hi) (ha.small i) (support_scalar (H := h.term i) (h.localTerm i) β)
    simpa [r] using he
  rw [endpoint_eq,show ∀ A : Fin h.count → Alg d,
      error U R (∑ i ∈ touching h X, A i) = ∑ i ∈ touching h X, error U R (A i) by
    intro A; simp only [error,Matrix.mul_sum,Matrix.sum_mul,Finset.sum_sub_distrib]]
  apply (Cost.sum _ hh).mono
  have he := scale_pos a
  let e (x : S) := scale a * (f t*Real.exp (b*t))*w x
  have he' (x : S) : 0 ≤ e x := by have := hw.pos x; unfold e; positivity
  have hr (i : Fin h.count) (x : S) (hx : x ∈ h.supp i) : r i ≤ e x :=
    local_scale_le ha hw hx ((ha.2 i).2.trans (by linarith [a.hJ])) (by positivity)
  apply (incidence_sum ha X r e he' hr).trans_eq
  unfold e
  rw [← Finset.mul_sum]
  ring

def rate (a : Bounds) (X : Finset S) (w : S → ℝ) (τ : ℝ) :=
  2*a.I₀ * scale a * velocity a * Real.exp (velocity a*τ) * τ * ∑ x ∈ X, w x

theorem rate_nonneg (a : Bounds) (X : Finset S) (hw : ∀ x, 0 < w x) (ht : 0 ≤ τ) :
    0 ≤ rate a X w τ := by
  have hr := scale_pos a
  have hv := velocity_pos a
  have he : 0 ≤ ∑ x ∈ X, w x := Finset.sum_nonneg fun _ _ => (hw _).le
  unfold rate
  positivity

end Propagation
end Barrier

