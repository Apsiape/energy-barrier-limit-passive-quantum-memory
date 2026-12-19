import Barrier.SourceCost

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


theorem source_step (ha : ActiveBound a β h) (hw : Weights h F w) (hm : 0 ≤ M)
    {G : Alg d} (hg : Supported d F G)
    (g : Generators F (β • energy h+G) (inside h β Fᶜ))
    (hc : 0 ≤ C) (hb : Base X F (β • energy h+G) (inside h β Fᶜ) M τ b C) :
    StepBound X F (β • energy h+G) (inside h β Fᶜ) M τ b (velocity a) w C := by
  intro N hn hs t p U R P T O x hu hp ht hx ho hO
  rw [source_split hx ho hg,Matrix.mul_sum]
  let r := scale a * ((N+C) * Real.exp (velocity a*t) * Real.exp (b*(p+t))) * w x
  have hr : 0 ≤ r := by
    have := scale_pos a
    have := hw.pos x
    unfold r
    positivity
  have hh (i : Fin h.count) (hi : i ∈ hits h x) :
      Cost X F M (P * contribution F h β U R O i) r :=
    contribution_cost ha hw hm g hc hb hn hs hu hp ht (Finset.mem_filter.mp hi).2 ho hO
  apply (Cost.sum (hits h x) hh).mono
  rw [Finset.sum_const,nsmul_eq_mul]
  have he : (hits h x).card ≤ a.I₀ := (ha.1 x).2
  apply (mul_le_mul_of_nonneg_right (show ((hits h x).card:ℝ) ≤ a.I₀ by exact_mod_cast he) hr).trans_eq
  unfold r velocity
  ring

end Propagation
end Barrier

