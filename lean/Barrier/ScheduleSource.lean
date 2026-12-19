import Barrier.ScheduleProducts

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

theorem Envelope.localOp (hb : Envelope X F Λ M τ b C) (hc : 0 ≤ C)
    (hu : Run F Λ t U R)
    (hp : Run F Λ p P T) (ht : p+t ≤ τ) (hy : Small a d Y) (hv : Supported d Y V) :
    Cost X F M (P*V*U) (multiplier a * ‖V‖ * (C*Real.exp (b*(p+t)))) := by
  intro φ hφ
  exact product_expansion hy (φ.toLinearMap.comp (leftAction P U)) (by positivity)
    (fun _ h' => Envelope.product hb hu hp ht h' φ hφ) hv

theorem Response.localOp {f : ℝ → ℝ} (hh : Response X F Λ M τ b w f)
    (g : Admissible X F Λ) (hm : 0 ≤ M) (hw : ∀ x, 0 < w x) (hf : 0 ≤ f t)
    (hu : Run F Λ t U R)
    (hp : Run F Λ p P T) (ht : p+t ≤ τ) (hy : Y ⊆ Fᶜ)
    (hs : Small a d Y) (hv : Supported d Y V) :
    Cost X F M (P*error U R V)
      (multiplier a * ‖V‖ * (f t * Real.exp (b*(p+t)) * ∑ x ∈ Y, w x)) := by
  intro φ hφ
  have hn : 0 ≤ ∑ x ∈ Y, w x := Finset.sum_nonneg fun x _ => (hw x).le
  exact product_expansion hs (φ.toLinearMap.comp (errorAction P U R)) (by positivity)
    (fun _ h' => Response.product hh g hm hu hp ht hy h' φ hφ) hv

theorem contribution_cost (ha : ActiveBound a β h) (hw : Weights h F w) (hm : 0 ≤ M)
    (g : Admissible X F Λ) (hc : 0 ≤ C) (hb : Envelope X F Λ M τ b C)
    (hn : 0 ≤ N) (hs : Growth X F Λ M τ b (velocity a) w N)
    (hu : Run F Λ t U R) (hp : Run F Λ p P T) (ht : p+t ≤ τ)
    {i : Fin h.count} {x : S} (hx : x ∈ h.supp i)
    {O : Alg d} (ho : Supported d {x} O) (hO : O ∈ unitary (Alg d)) :
    Cost X F M (P * Propagation.contribution F h β U R O i)
      (Propagation.scale a * ((N+C) * Real.exp (velocity a*t) * Real.exp (b*(p+t))) * w x) := by
  have hpos := hw.pos x
  have hl := Propagation.scale_pos a
  obtain ⟨hZ,hz⟩ := comm_local ha hx ho hO
  unfold Propagation.contribution
  split
  · next hy =>
    apply (Response.localOp (f := fun t => N * Real.exp (velocity a*t)) hs g hm hw.pos
      (by positivity) hu hp ht hy (ha.small i) hZ).mono
    apply (local_scale_le ha hw hx hz (by positivity)).trans
    have : N ≤ N+C := le_add_of_nonneg_right hc
    gcongr
  · next hy =>
    rw [← Matrix.mul_assoc]
    apply (Envelope.localOp hb hc hu hp ht (ha.small i) hZ).mono
    have he : 1 ≤ ∑ y ∈ h.supp i, w y := by
      obtain ⟨y,hyi,hyF⟩ := Finset.not_subset.mp hy
      rw [← hw.exterior y (by simpa using hyF)]
      exact Finset.single_le_sum (f := w) (fun _ _ => (hw.pos _).le) hyi
    have he' : C ≤ (N+C) * Real.exp (velocity a*t) := by
      exact (le_add_of_nonneg_left hn).trans (le_mul_of_one_le_right (by positivity)
        (Real.one_le_exp_iff.mpr (mul_nonneg (velocity_pos a).le hu.time)))
    apply le_trans _ (local_scale_le ha hw hx hz (by positivity))
    have := multiplier_pos a
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right he' (Real.exp_pos _).le).trans
      (le_mul_of_one_le_right (by positivity) he)) (by positivity)


end Schedule
end Barrier


