import Barrier.ShellRings
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
open TwoD TwoD.B
namespace Barrier.Shell
open Schatten Propagation SquareTrace
set_option linter.unusedSectionVars false
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S} {h : Interaction d}
variable {μ : Micro} {L : ℕ} {periodic : Bool} {loc : S → Point μ L}
variable {R P X Y Q F : Finset S} {w u v : ℝ} {i j m : ℕ} {ρ σ : Alg d}

variable {A B C D : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]

theorem purified_ends {τ ω : Op (A × B × C)} (h : State τ) (g : State ω) :
    purified (ends τ) (ends ω) ≤ purified τ ω :=
  (purified_trim h.joinLeft g.joinLeft).trans (purified_relabel h g (Equiv.prodAssoc A B C))

theorem fOne_shift {τ ω : Op (A × B)} (h : State τ) (g : State ω) :
    fOne τ ≤ 2*fOne ω + 2*purified τ ω^2 := by
  obtain ⟨v,hv,he,_⟩ := fOne_minimum g
  obtain ⟨_,_,_,hl⟩ := fOne_minimum h
  apply (hl _ hv).trans
  have ht := pow_le_pow_left₀ (by unfold purified;positivity : 0 ≤ purified τ v)
    (purified_triangle h g (sep_state hv)) 2
  rw [he]
  linarith [sq_nonneg (purified τ ω - purified ω v)]

theorem fOne_transfer {τ ω : Op (A × B × C × D)} (h : State τ) (g : State ω) :
    fOne (ends (ends τ)) ≤ 2*fOne (ends (ends ω)) + 4*variation τ ω := by
  have he := (purified_ends h.outer g.outer).trans
    ((purified_ends h g).trans (purified_le_variation_bound h g))
  have hh := pow_le_pow_left₀ (by unfold purified;positivity :
    0 ≤ purified (ends (ends τ)) (ends (ends ω))) he 2
  rw [Real.sq_sqrt (mul_nonneg (variation_nonneg h g) (by linarith [variation_le_one h g]))] at hh
  apply (fOne_shift h.outer.outer g.outer.outer).trans
  linarith [sq_nonneg (variation τ ω)]

end Barrier.Shell


