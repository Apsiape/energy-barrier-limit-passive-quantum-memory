import Statements
import FiniteLean.QIT.SSA

noncomputable section
open Matrix TwoD
open scoped Classical ComplexOrder
namespace Barrier
set_option linter.unusedSectionVars false

variable {A S B : Type} [Fintype A] [Fintype S] [Fintype B]
  [DecidableEq A] [DecidableEq S] [DecidableEq B]

theorem State.density {ρ : Op A} (h : State ρ) : Houghton.IsDensity ρ :=
  ⟨h.1.isHermitian, fun v => (Complex.nonneg_iff.mp (h.1.dotProduct_mulVec_nonneg v)).1, h.2⟩

theorem H_vN (ρ : Op A) : H ρ = Houghton.vN ρ := rfl

theorem State.right {ρ : Op (A × B)} (h : State ρ) : State (dropL ρ) :=
  ⟨QIT.ptrR_posSemidef (h.1.submatrix (Equiv.prodComm B A)), (QIT.trace_ptrL ρ).trans h.2⟩

theorem State.left {ρ : Op (A × B)} (h : State ρ) : State (dropR ρ) :=
  ⟨QIT.ptrR_posSemidef h.1, (QIT.trace_ptrR ρ).trans h.2⟩

theorem State.relabel {ρ : Op A} (h : State ρ) (e : B ≃ A) :
    State (ρ.submatrix e e) :=
  ⟨h.1.submatrix e, (QIT.trace_submatrix_equiv' ρ e).trans h.2⟩

theorem State.pair {ρ : Op (A × S × B)} (h : State ρ) : State (leftTwo ρ) :=
  (h.relabel (Equiv.prodAssoc A S B)).left

theorem State.outer {ρ : Op (A × S × B)} (h : State ρ) : State (ends ρ) := by
  let e : S × A × B ≃ A × S × B :=
    ⟨fun p => (p.2.1,p.1,p.2.2), fun p => (p.2.1,p.1,p.2.2), fun _ => rfl, fun _ => rfl⟩
  exact (h.relabel e).right

theorem State.inhabited {ρ : Op A} (h : State ρ) : Nonempty A := by
  by_contra he
  let : IsEmpty A := not_nonempty_iff.mp he
  have ht := h.2
  simp [trace] at ht

theorem State.entropy_nonneg {ρ : Op A} (h : State ρ) : 0 ≤ H ρ := by
  obtain ⟨hh,hp,ht⟩ := h.density
  rw [H_vN, Houghton.vN_eq hh]
  have hn := Houghton.eig_nonneg_of_psd hh hp
  have hs := Houghton.sum_eig_of_trace hh ht
  refine Finset.sum_nonneg fun i hi => ?_
  have hle : hh.eigenvalues i ≤ 1 := hs ▸
    Finset.single_le_sum (f := hh.eigenvalues) (fun j _ => hn j) hi
  exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (hn i) (Real.log_nonpos (hn i) hle))

theorem State.cmi_nonneg {ρ : Op (A × S × B)} (h : State ρ) : 0 ≤ cmi ρ := by
  have hssa : H ρ + H (dropR (dropL ρ)) ≤ H (leftTwo ρ) + H (dropL ρ) :=
    QIT.strongSubadditivity h.density
  unfold cmi
  linarith

theorem State.smaller_ge_one {ρ : Op (A × S × B)} (h : State ρ) : 1 ≤ smaller A B := by
  have := h.left.inhabited
  have := h.right.right.inhabited
  unfold smaller
  exact_mod_cast (le_min (Fintype.card_pos (α := A)) (Fintype.card_pos (α := B)))

end Barrier
