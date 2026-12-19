import Barrier.WordIteration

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


/-- A product uses one site gate on each listed site. -/
inductive Product (d : Sites S) : Finset S → Alg d → Prop where
  | empty : Product d ∅ 1
  | insert {x : S} {Y : Finset S} {V U : Alg d}
      (hx : x ∉ Y) (hl : Supported d {x} V) (hv : V ∈ unitary (Alg d)) (hu : Product d Y U) :
      Product d (insert x Y) (V*U)

theorem Product.unit (h : Product d Y V) : V ∈ unitary (Alg d) := by
  induction h with
  | empty => exact one_mem _
  | insert _ _ hv _ ih => exact mul_mem hv ih

theorem Product.support (h : Product d Y V) : Supported d Y V := by
  induction h with
  | empty => exact one_support _ _
  | insert _ hl _ _ ih =>
    exact support_prod (support_mono hl (by simp)) (support_mono ih (Finset.subset_insert _ _))

theorem Product.word (h : Product d Y V) (F : Finset S) (H K : Alg d) :
    ∃ W : Alg d, Word F H K 0 V W := by
  induction h with
  | empty => exact ⟨_,Word.nil⟩
  | insert _ hl hv _ ih =>
    obtain ⟨R,hr⟩ := ih
    obtain ⟨W,hw⟩ := Gate.of_site F hv hl
    exact ⟨_,hr.gate hw⟩

theorem product_mask (φ : Alg d →ₗ[ℂ] ℂ) (h : ∀ V, Product d Y V → ‖φ V‖ ≤ c)
    (a b : Config d) : ‖φ (mask Y a b)‖ ≤ c := by
  induction Y using Finset.induction_on generalizing φ with
  | empty => rw [mask_empty]; exact h _ .empty
  | @insert x Y hx ih =>
    rw [← Finset.singleton_union,← mask_union (by simpa using hx : Disjoint {x} Y),mask_single]
    change ‖φ (unitAt d x (a x) (b x) * mask Y a b)‖ ≤ c
    let ψ (V : Alg d) := φ.comp (LinearMap.mul ℂ _ V)
    obtain ⟨V,W,hv,hV,hw,hW,he⟩ := unit_difference x (a x) (b x)
    have h₁ := ih (ψ V) (fun Z hZ => h _ (.insert hx hv hV hZ))
    have h₂ := ih (ψ W) (fun Z hZ => h _ (.insert hx hw hW hZ))
    have hh := (norm_sub_le _ _).trans (add_le_add h₁ h₂)
    change ‖φ (V*mask Y a b) - φ (W*mask Y a b)‖ ≤ _ at hh
    rw [← map_sub,← Matrix.sub_mul,he,Matrix.add_mul,map_add,← two_smul ℝ,
      norm_smul,Real.norm_ofNat] at hh
    linarith

end Propagation
end Barrier

