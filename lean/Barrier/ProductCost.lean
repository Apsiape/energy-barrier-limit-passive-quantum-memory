import Barrier.LocalPrice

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


theorem Cost.add {e : ℝ} (hu : Cost X F M U c) (hv : Cost X F M V e) :
    Cost X F M (U+V) (c+e) := by
  intro φ hφ
  rw [map_add]
  exact (norm_add_le _ _).trans (add_le_add (hu _ hφ) (hv _ hφ))

theorem Cost.zero {c : ℝ} (hc : 0 ≤ c) : Cost X F M (0 : Alg d) c := by
  intro φ _
  simpa using hc

theorem Cost.sum {ι : Type} (Z : Finset ι) {A : ι → Alg d} {e : ι → ℝ}
    (h : ∀ i ∈ Z, Cost X F M (A i) (e i)) :
    Cost X F M (∑ i ∈ Z, A i) (∑ i ∈ Z, e i) := by
  intro φ hφ
  rw [map_sum]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => h i hi _ hφ)

theorem Base.product (hb : Base X F H K M τ b C) (hu : Word F H K t U R)
    (hp : Word F H K p P T) (ht : p+t ≤ τ) (hv : Product d Y V) :
    Cost X F M (P*V*U) (C * Real.exp (b*(p+t))) := by
  obtain ⟨W,hw⟩ := hv.word F H K
  have he := (hp.join hw).join hu
  rw [zero_add,add_comm t] at he
  exact hb he ht

theorem Signal.product {f : ℝ → ℝ} (hh : Signal X F H K M τ b w f)
    (g : Generators F H K) (hm : 0 ≤ M) (hu : Word F H K t U R)
    (hp : Word F H K p P T) (ht : p+t ≤ τ) (hy : Y ⊆ Fᶜ) (hv : Product d Y V) :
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

end Propagation
end Barrier

