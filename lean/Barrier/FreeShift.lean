import Barrier.FreeAC
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder ComplexConjugate
open TwoD TwoD.B
namespace Barrier.Production
open Schatten
set_option linter.unusedSectionVars false
variable {A B S : Type} [Fintype A] [Fintype B] [Fintype S]
  [DecidableEq A] [DecidableEq B] [DecidableEq S]
  {K H U : Op S} {β t u v T : ℝ} {P : Propagator S} {L : ℝ → SuperC S}

variable {d : Sites S} {h : Interaction d} {μ : Micro}
  {n : ℕ} {periodic : Bool} {loc : S → Point μ n}

theorem scalar_empty {X : Alg d} (hx : Supported d ∅ X) : ∃ c : ℂ, X = c • (1 : Alg d) := by
  obtain ⟨M,rfl⟩ := hx
  let z : Piece d ∅ := fun i => (Finset.notMem_empty i.val i.property).elim
  have he (i : Config d) : (fun x : (∅ : Finset S) => i x.val) = z := by
    funext x
    exact (Finset.notMem_empty x.val x.property).elim
  refine ⟨M z z,?_⟩
  ext i j
  simp only [embed,of_apply,he,Finset.notMem_empty,not_false_eq_true,true_implies,
    Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
  by_cases hij : i = j
  · subst j
    simp
  simp [hij,show ¬∀ x, i x = j x from fun h => hij (funext h)]

def withSystem (A : Type) [Fintype A] [DecidableEq A] (K : Op S) : Op (A × S) := QIT.oneKron K

theorem free_shift {X Y : Op S} {ρ : Op (A × S)} (h : State ρ) (c : ℂ)
    (he : X = Y + c • (1 : Op S)) :
    free (withSystem A X) ρ = free (withSystem A Y) ρ + c.re := by
  rw [free_eq _ h,free_eq _ h,he]
  unfold withSystem
  rw [map_add,map_smul,map_one,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_one,trace_add,
    trace_smul,h.2,smul_eq_mul,mul_one,Complex.add_re,add_assoc]

theorem active_reduction (hl : LocalBounds μ n periodic loc h)
    {ρ σ : Op (A × Config d)} (hρ : State ρ) (hσ : State σ) :
    let K := withSystem A (μ.β • energy h)
    free K ρ - free K σ ≤ Real.log (Fintype.card (A × Config d)) +
      2*((Fintype.card S:ℝ)*μ.z*(uniformBounds μ).J₀) := by
  intro K
  have hh := physical_all hl
  obtain ⟨c,hc⟩ := scalar_empty (inside_support h μ.β ∅)
  let Y := μ.β • energy (active h Finset.univ)
  have he : μ.β • energy h = Y + c • (1 : Alg d) := by
    unfold Y
    rw [active_center,centered,Block.full_inside hh,hc,sub_add_cancel]
  have hb : ‖withSystem A Y‖ ≤ (Fintype.card S:ℝ)*μ.z*(uniformBounds μ).J₀ := by
    apply (NonUnitalStarAlgHom.norm_apply_le (QIT.oneKron (X := A)) Y).trans
    simpa only [Finset.card_univ] using Block.active_norm hh
  unfold K
  rw [free_shift hρ c he,free_shift hσ c he,add_sub_add_right_eq_sub]
  exact (energy_control _ hρ hσ).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hb (by norm_num)))

end Barrier.Production

