import Barrier.ScheduleRun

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

theorem backward_control (g : Admissible X F Λ) {x : S} (hx : x ∉ F)
    {b b' : ℝ → ℝ} (hb : ∀ s, HasDerivAt b (b' s) s) (hi : 0 ≤ b 0)
    (h : Run F Λ t U R) (hp : Run F Λ p P T)
    (hs : ∀ {s q : ℝ} {A B D E O : Alg d}, Run F Λ s A B → Run F Λ q D E →
      q+s = p+t → s ≤ t → Supported d {x} O → O ∈ unitary (Alg d) →
      ∀ {H K J}, Λ H K J → Cost X F M (D * source H K A B O) (b' s))
    {O : Alg d} (ho : Supported d {x} O) (hu : O ∈ unitary (Alg d)) :
    Cost X F M (P * error U R O) (b t) := by
  induction h generalizing p P T O with
  | nil =>
    intro φ _
    simpa [error] using hi
  | @gate t V W U R h hv ih =>
    rw [gate_error hv U R (support_mono ho (by simpa using hx)),← Matrix.mul_assoc]
    exact ih (hp.insert hv) hs (conjugate_site hv ho)
      (mul_mem (mul_mem (adj_unitary hv.unit) hu) hv.unit)
  | @step H K J t u U R h hg hU ih =>
    let f (y : ℝ) := P * travel H (u-y) * error (travel H y * U) (travel K y * R) O
    let a (y : ℝ) := P * travel H (u-y) * source H K (travel H y * U) (travel K y * R) O
    have hb' (y : ℝ) : HasDerivAt (fun z => b (t+z)) (b' (t+y)) y := by
      simpa only [Function.comp_def,one_smul] using!
        (hb (t+y)).scomp y ((hasDerivAt_id' y).const_add t)
    have h0 : Cost X F M (f 0) (b (t+0)) := by
      simp only [f,sub_zero,travel_zero,Matrix.one_mul,add_zero]
      apply ih (hp.prefix hg hU) _ ho hu
      intro s q A B D E Z h₁ h₂ he ht
      exact hs h₁ h₂ (by linarith) (by linarith)
    have hsource (y : ℝ) (hy : y ∈ Icc (0:ℝ) u) : Cost X F M (a y) (b' (t+y)) := by
      exact hs (h.step hg hy.1) (hp.prefix hg (sub_nonneg.mpr hy.2)) (by ring)
        (by linarith [hy.2]) ho hu hg
    have he := cost_fence (f := f) (g := a) hU (source_deriv H (g.generators hg).reduced U R O P u)
      hb' h0 hsource
    simpa only [f,sub_self,travel_zero,Matrix.mul_one] using he


end Schedule
end Barrier


