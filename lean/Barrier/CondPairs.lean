import Barrier.OneRead

noncomputable section
open Matrix TwoD Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier
set_option linter.unusedSectionVars false
variable {A B S : Type} [Fintype A] [Fintype B] [Fintype S]
  [DecidableEq A] [DecidableEq B] [DecidableEq S]

open Filter Topology SquareTrace
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

variable {C D E F : Type} [Fintype C] [Fintype D] [Fintype E] [Fintype F]
  [DecidableEq C] [DecidableEq D] [DecidableEq E] [DecidableEq F]

/-- Drop a part of the conditioning system. -/
theorem conditional_drop {ρ : Op (A × B × C)} (h : State ρ) :
    conditional (joinLeft ρ) ≤ conditional (dropL ρ) := by
  have hh := h.cmi_nonneg
  have he : H (joinLeft ρ) = H ρ := H_relabel h _
  rw [cmi] at hh
  change H (joinLeft ρ) - H (leftTwo ρ) ≤ H (dropL ρ) - H (dropR (dropL ρ))
  linarith

theorem conditional_relabel {ρ : Op (A × B)} (h : State ρ) (a : C ≃ A) (b : D ≃ B) :
    conditional (localPerm ρ a b) = conditional ρ := by
  rw [conditional,conditional,dropR_localPerm,H_relabel h.left,localPerm,H_relabel h]

def crossPairs (X : Op ((A × C) × B × D)) :=
  X.submatrix
    (Equiv.prodProdProdComm A B C D) (Equiv.prodProdProdComm A B C D)

theorem conditional_two {X : Op ((A × C) × B × D)} (h : State X) :
    conditional X ≤ conditional (dropR (crossPairs X)) + conditional (dropL (crossPairs X)) := by
  let Y := leftTwo X
  have hy : State Y := h.pair
  let e₁ := Equiv.prodCongr (Equiv.prodComm C A) (Equiv.refl B)
  let V := regroup (Y.submatrix e₁ e₁)
  have hv : State V := (hy.relabel e₁).relabel _
  have h1 := conditional_drop hv
  have he : conditional (joinLeft V) = conditional Y :=
    conditional_relabel hy (Equiv.prodComm C A) (Equiv.refl B)
  have hf : dropL V = dropR (crossPairs X) := by
    ext i j
    simp [V,Y,regroup,e₁,leftTwo,crossPairs,dropL,dropR,Fintype.sum_prod_type]
  rw [he,hf] at h1
  let e₂ := Equiv.prodProdProdComm A B C D
  let Z := crossPairs X
  have hz : State Z := h.relabel e₂
  have h2 := conditional_drop hz
  let e₃ : (A × B) × C ≃ (A × C) × B :=
    ⟨fun x => ((x.1.1,x.2),x.1.2),fun x => ((x.1.1,x.2),x.1.2),fun _ => rfl,fun _ => rfl⟩
  have ha : H (joinLeft Z) = H X := (H_relabel hz _).trans (H_relabel h e₂)
  have hb : H (dropR (joinLeft Z)) = H Y := H_relabel hy e₃
  have hc : dropR Y = dropR X := by
    ext i j
    simp [Y,leftTwo,dropR,Fintype.sum_prod_type]
  have h3 : conditional X = conditional Y + conditional (joinLeft Z) := by
    rw [conditional,conditional,conditional,ha,hb,hc]
    ring
  rw [h3]
  exact add_le_add h1 h2

theorem conditional_two_pos {X : Op ((A × C) × B × D)} (h : X.PosSemidef) :
    conditional X ≤ conditional (dropR (crossPairs X)) + conditional (dropL (crossPairs X)) := by
  have hu : (crossPairs X).PosSemidef := h.submatrix (Equiv.prodProdProdComm A B C D)
  have hl : (dropR (crossPairs X)).PosSemidef := QIT.ptrR_posSemidef hu
  have hr : (dropL (crossPairs X)).PosSemidef :=
    QIT.ptrR_posSemidef (hu.submatrix (Equiv.prodComm _ _))
  rcases mass_pos_or_zero h with hp|hz
  · have ht := conditional_two (unscale_state h hp)
    let t := (mass X)⁻¹
    have he : crossPairs (t • X) = t • crossPairs X := rfl
    rw [he,show dropR (t • crossPairs X) = t • dropR (crossPairs X) from QIT.ptrR_rsmul _ _,
      show dropL (t • crossPairs X) = t • dropL (crossPairs X) from QIT.ptrL_rsmul _ _,
      conditional_scale h,conditional_scale hl,conditional_scale hr,← mul_add] at ht
    exact le_of_mul_le_mul_left ht (inv_pos.mpr hp)
  · subst X
    have zeroCond (A B : Type) [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] :
        conditional (0 : Op (A × B)) = 0 := by
      simp [conditional,H_null,show dropR (0 : Op (A × B)) = 0 by ext; simp [dropR]]
    have he : crossPairs (0 : Op ((A × C) × B × D)) = 0 := rfl
    rw [he,zeroCond,show dropR (0 : Op ((A × B) × C × D)) = 0 by ext; simp [dropR],
      show dropL (0 : Op ((A × B) × C × D)) = 0 by ext; simp [dropL],zeroCond,zeroCond]
    simp

end Barrier


