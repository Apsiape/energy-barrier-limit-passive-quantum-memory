import Barrier.EndpointCost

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


theorem chronological (ha : ActiveBound a β h) (hw : Weights h F w) (hm : 0 ≤ M)
    {G : Alg d} (hg : Supported d F G) (hG : G.IsHermitian)
    (hX : Separate h X F) (hx : Disjoint X F) (hτ : 0 ≤ τ) :
    Base X F (β • energy h+G) (inside h β Fᶜ) M τ (rate a X w τ) 1 := by
  have g : Generators F (β • energy h+G) (inside h β Fᶜ) :=
    ⟨(energy_herm _ _).add hG,energy_herm (internal h _) _,inside_support _ _ _⟩
  have hr := rate_nonneg a X hw.pos hτ
  apply close_base g hx hm (endpoint_herm h β X) (endpoint_support h β hX)
    (endpoint_rest hg hx h β) hr
  intro C hc hb t U R hu ht
  have hv := velocity_pos a
  have hs : Signal X F (β • energy h+G) (inside h β Fᶜ) M τ (rate a X w τ) w
      (fun _ => C*velocity a*Real.exp (velocity a*τ)*τ) :=
    StepBound.delayed g hw.pos hm hr hv.le hc (source_step ha hw hm hg g hc hb)
  apply (endpoint_bound ha hw hm g (by positivity) hs hX hu ht).mono
  apply le_of_eq
  unfold rate
  ring

theorem propagation (ha : ActiveBound a β h) (hw : Weights h F w) (hm : 0 ≤ M)
    {G : Alg d} (hg : Supported d F G) (hG : G.IsHermitian)
    (hX : Separate h X F) (hx : Disjoint X F) (ht : 0 ≤ t) :
    Cost X F M (travel (β • energy h+G) t) (Real.exp (rate a X w t * t)) := by
  have hu : Word F (β • energy h+G) (inside h β Fᶜ) t
      (travel (β • energy h+G) t) (travel (inside h β Fᶜ) t) := by
    simpa using (Word.nil (F := F) (H := β • energy h+G) (K := inside h β Fᶜ)).step ht
  simpa only [one_mul] using chronological ha hw hm hg hG hX hx ht hu le_rfl

end Propagation
end Barrier

