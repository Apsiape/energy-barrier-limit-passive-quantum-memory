import Barrier.AttachTests

noncomputable section
open Matrix TwoD Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier
set_option linter.unusedSectionVars false
variable {A B S : Type} [Fintype A] [Fintype B] [Fintype S]
  [DecidableEq A] [DecidableEq B] [DecidableEq S]

open TwoD.B Schatten
namespace Propagation
variable {d : Sites S} {F X Y R : Finset S}
variable {H K J V W U T : Alg d}
variable {u v t p c M : ℝ}

open Filter Topology
variable {b C N τ : ℝ} {w : S → ℝ}

variable {a : Bounds} {β : ℝ} {h : Interaction d}

variable {μ : Micro} {L : ℕ} {periodic : Bool} {loc : S → Point μ L}

open SquareTrace
variable {φ : Alg d →L[ℂ] ℂ}

variable {P : Finset S} {m : ℕ} {s : ℝ}


theorem tail_bound (periodic : Bool) (loc : S → Point μ L) (hs : 0 ≤ s)
    (hd : ∀ x ∈ X, x ∉ region periodic loc F s) :
    let a := uniformBounds μ
    tailCost periodic loc X F ≤
      markovScale a * (X.card * Real.exp (-markovRate a μ.r * s)) := by
  intro a
  have ⟨hc,hr⟩ := markov_pos a (zero_lt_one.trans_le μ.range_ge)
  rw [tailCost]
  split
  · next hf =>
    apply mul_le_mul_of_nonneg_left _ hc.le
    rw [← nsmul_eq_mul,← Finset.sum_const]
    refine Finset.sum_le_sum fun x hx => Real.exp_le_exp.mpr ?_
    exact mul_le_mul_of_nonpos_left
      (lt_of_not_ge (fun e => hd x hx ((depth_region hf periodic loc hs).mp e))).le
      (neg_nonpos.mpr hr.le)
  positivity

theorem interior_bound (hl : Physical μ L periodic loc h R) (hP : P ⊆ R)
    (hF : Fᶜ ⊆ R) (hx : Disjoint X F) (hs : μ.r ≤ s)
    (hp : region periodic loc Fᶜ (2*s) ∩ R ⊆ P) (hu : μ.r ≤ u)
    (hd : ∀ x ∈ X, x ∉ region periodic loc (F ∩ R) u)
    (hm : patchThreshold μ s ≤ m) {ρ : Alg d} (hρ : State ρ) :
    let e := siteGrouping d hx
    let a := uniformBounds μ
    cmi (ρ.submatrix e e) ≤ markovScale a * (X.card * Real.exp (-markovRate a μ.r * u)) +
      12*(1+X.card*(μ.dim:ℝ))*(patchError periodic loc R P F s m h ρ)^(3/4:ℝ) := by
  have hd' : ∀ x ∈ X, x ∉ region periodic loc (F ∩ R) μ.r :=
    fun x h e => hd x h (region_mono _ _ _ hu e)
  exact (interior_cmi hl hP hF hx hs hp hd' hm hρ).trans
    (add_le_add (tail_bound periodic loc (zero_le_one.trans (μ.range_ge.trans hu)) hd) le_rfl)

end Propagation
end Barrier

