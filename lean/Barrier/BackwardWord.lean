import Barrier.Fencing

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


theorem Word.prefix (h : Word F H K p P T) (hu : 0 ≤ u) :
    Word F H K (u+p) (P * travel H u) (T * travel K u) := by
  simpa using h.join ((Word.nil (F := F) (H := H) (K := K)).step hu)

theorem Word.insert (h : Word F H K p P T) (g : Gate F V W) :
    Word F H K p (P * V) (T * W) := by
  simpa using h.join ((Word.nil (F := F) (H := H) (K := K)).gate g)

theorem adj_unitary {Y : Op A} (h : Y ∈ unitary (Op A)) : Yᴴ ∈ unitary (Op A) := by
  change star Y ∈ unitary (Op A)
  constructor <;> rw [star_star]
  · exact h.2
  · exact h.1

theorem backward_control (g : Generators F H K) {x : S} (hx : x ∉ F)
    {b b' : ℝ → ℝ} (hb : ∀ s, HasDerivAt b (b' s) s) (hi : 0 ≤ b 0)
    (h : Word F H K t U R) (hp : Word F H K p P T)
    (hs : ∀ {s q : ℝ} {A B D E O : Alg d}, Word F H K s A B → Word F H K q D E →
      q+s = p+t → s ≤ t → Supported d {x} O → O ∈ unitary (Alg d) →
      Cost X F M (D * source H K A B O) (b' s))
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
  | @step t u U R h hU ih =>
    let f (y : ℝ) := P * travel H (u-y) * error (travel H y * U) (travel K y * R) O
    let a (y : ℝ) := P * travel H (u-y) * source H K (travel H y * U) (travel K y * R) O
    have hb' (y : ℝ) : HasDerivAt (fun z => b (t+z)) (b' (t+y)) y := by
      simpa only [Function.comp_def,one_smul] using!
        (hb (t+y)).scomp y ((hasDerivAt_id' y).const_add t)
    have h0 : Cost X F M (f 0) (b (t+0)) := by
      simp only [f,sub_zero,travel_zero,Matrix.one_mul,add_zero]
      apply ih (hp.prefix hU) _ ho hu
      intro s q A B D E Z h₁ h₂ he ht
      exact hs h₁ h₂ (by linarith) (by linarith)
    have hg (y : ℝ) (hy : y ∈ Icc (0:ℝ) u) : Cost X F M (a y) (b' (t+y)) := by
      exact hs (h.step hy.1) (hp.prefix (sub_nonneg.mpr hy.2)) (by ring)
        (by linarith [hy.2]) ho hu
    have he := cost_fence (f := f) (g := a) hU (source_deriv H g.reduced U R O P u)
      hb' h0 hg
    simpa only [f,sub_self,travel_zero,Matrix.mul_one] using he

end Propagation
end Barrier

