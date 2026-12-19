import Barrier.ScheduleIteration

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

theorem product_run (h : Product d Y V) (F : Finset S) (Λ : Alg d → Alg d → Alg d → Prop) :
    ∃ W : Alg d, Run F Λ 0 V W := by
  induction h with
  | empty => exact ⟨_,Run.nil⟩
  | insert _ hl hv _ ih =>
    obtain ⟨R,hr⟩ := ih
    obtain ⟨W,hw⟩ := Gate.of_site F hv hl
    exact ⟨_,hr.gate hw⟩

theorem Envelope.product (hb : Envelope X F Λ M τ b C) (hu : Run F Λ t U R)
    (hp : Run F Λ p P T) (ht : p+t ≤ τ) (hv : Product d Y V) :
    Cost X F M (P*V*U) (C * Real.exp (b*(p+t))) := by
  obtain ⟨W,hw⟩ := product_run hv F Λ
  have he := (hp.join hw).join hu
  rw [zero_add,add_comm t] at he
  exact hb he ht

theorem Response.product {f : ℝ → ℝ} (hh : Response X F Λ M τ b w f)
    (g : Admissible X F Λ) (hm : 0 ≤ M) (hu : Run F Λ t U R)
    (hp : Run F Λ p P T) (ht : p+t ≤ τ) (hy : Y ⊆ Fᶜ) (hv : Product d Y V) :
    Cost X F M (P*error U R V) (f t * Real.exp (b*(p+t)) * ∑ x ∈ Y, w x) := by
  have := config_ne d
  obtain ⟨_,hr,hr'⟩ := hu.units g
  induction hv generalizing P T with
  | empty =>
    rw [error_one U R hr,Matrix.mul_zero,Finset.sum_empty,mul_zero]
    exact Cost.zero le_rfl
  | @insert x Y V Z hx hl hv hz ih =>
    obtain ⟨hx',hy'⟩ := Finset.insert_subset_iff.mp hy
    obtain ⟨W,hw⟩ := Gate.of_site F hv hl
    have hi := ih (hp.insert hw) hy'
    rw [error_mul _ _ _ _ hr,Matrix.mul_add,← Matrix.mul_assoc P V,← Matrix.mul_assoc P (error _ _ _),
      Finset.sum_insert hx, mul_add,add_comm (_ * w x)]
    apply hi.add
    intro φ hφ
    have hn := mul_mem (mul_mem (adj_unitary hr) hz.unit) hr
    have hl' := support_prod (support_prod (support_adj hr') (support_mono hz.support hy')) hr'
    exact hh hu hp ht (Finset.mem_compl.mp hx') hl hv _
      (hφ.right hm (CStarRing.norm_of_mem_unitary hn).le hl')


end Schedule
end Barrier


