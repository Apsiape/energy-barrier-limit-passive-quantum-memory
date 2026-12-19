import Barrier.ScheduleSource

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


/-- Each time interval has its own bounded list and arbitrary exterior on F. -/
inductive Lists (a : Bounds) (d : Sites S) (X F : Finset S) (w : S → ℝ) :
    Alg d → Alg d → Alg d → Prop where
  | localPiece {h : Interaction d} {β : ℝ} {G : Alg d} (ha : ActiveBound a β h)
      (hw : Weights h F w) (hX : Separate h X F)
      (hg : Supported d F G) (hG : G.IsHermitian) :
    Lists a d X F w (β • energy h + G) (inside h β Fᶜ) (endpoint h β X)

theorem admissible (a : Bounds) (d : Sites S) (w : S → ℝ) (hx : Disjoint X F) :
    Admissible X F (Lists a d X F w) := by
  constructor
  · rintro _ _ _ ⟨ha,hw,hs,hg,hG⟩
    exact ⟨(energy_herm _ _).add hG,energy_herm (internal _ _) _,inside_support _ _ _⟩
  · rintro _ _ _ ⟨ha,hw,hs,hg,hG⟩
    exact endpoint_herm _ _ _
  · rintro _ _ _ ⟨ha,hw,hs,hg,hG⟩
    exact endpoint_support _ _ hs
  · rintro _ _ _ ⟨ha,hw,hs,hg,hG⟩
    exact endpoint_rest hg hx _ _

theorem source_step (hm : 0 ≤ M) (g : Admissible X F (Lists a d X F w))
    (hc : 0 ≤ C) (hb : Envelope X F (Lists a d X F w) M τ b C) :
    Iteration X F (Lists a d X F w) M τ b (velocity a) w C := by
  intro N hn hs t p U R P T O x hu hp ht hx ho hO H K J hΛ
  cases hΛ with
  | @localPiece h β G ha hw hX hg hG =>
    rw [source_split hx ho hg,Matrix.mul_sum]
    let r := Propagation.scale a * ((N+C) * Real.exp (velocity a*t) * Real.exp (b*(p+t))) * w x
    have hr : 0 ≤ r := by
      have := Propagation.scale_pos a
      have := hw.pos x
      unfold r
      positivity
    have hh (i : Fin h.count) (hi : i ∈ hits h x) :
        Cost X F M (P * Propagation.contribution F h β U R O i) r :=
      contribution_cost ha hw hm g hc hb hn hs hu hp ht (Finset.mem_filter.mp hi).2 ho hO
    apply (Cost.sum (hits h x) hh).mono
    rw [Finset.sum_const,nsmul_eq_mul]
    have he : (hits h x).card ≤ a.I₀ := (ha.1 x).2
    apply (mul_le_mul_of_nonneg_right (show ((hits h x).card:ℝ) ≤ a.I₀ by exact_mod_cast he) hr).trans_eq
    unfold r velocity
    ring

end Schedule
end Barrier


