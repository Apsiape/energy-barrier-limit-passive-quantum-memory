import Barrier.BroadcastLimit

noncomputable section
open Matrix TwoD Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier
set_option linter.unusedSectionVars false
variable {A B S : Type} [Fintype A] [Fintype B] [Fintype S]
  [DecidableEq A] [DecidableEq B] [DecidableEq S]

open SquareTrace
variable {I : Type} [Fintype I] [DecidableEq I]

/-- A list of subnormalized pure branches, stored as columns. -/
def columnState (V : Matrix A I ℂ) (i : I) :=
  vecMulVec (fun x => V x i) (star (fun x => V x i))

theorem column_sum (V : Matrix A I ℂ) : ∑ i, columnState V i = V * Vᴴ := by
  ext a b
  rw [Matrix.sum_apply,Matrix.mul_apply]
  rfl

theorem column_positive (V : Matrix A I ℂ) (i : I) : (columnState V i).PosSemidef :=
  posSemidef_vecMulVec_self_star _

theorem EF_ensemble {ρ : Op (A × B)} (h : State ρ) (X : I → Op (A × B))
    (hx : ∀ i, (X i).PosSemidef) (hm : ∑ i, X i = ρ)
    (T : I → Op A) (ht : ∀ i, 0 ≤ T i) (hu : ∀ i, T i ≤ 1)
    {r : ℝ} (hr : 1 ≤ r) (hb : ∀ i, mass (T i) ≤ r) :
    EF ρ ≤ Real.log r + 2 +
      (∑ i, mass (dropR (X i) * (1 - T i))) * Real.log (Fintype.card A) := by
  let e := (Fintype.equivFin I).symm
  let w (i : I) := mass (X i)
  have hw (i : I) : 0 ≤ w i := (Complex.nonneg_iff.mp (hx i).trace_nonneg).1
  have hs : ∑ i, w i = 1 := by
    unfold w mass
    rw [← Complex.re_sum,← trace_sum,hm,h.2,Complex.one_re]
  let p : Prior (Fintype.card I) := ⟨w ∘ e,fun i => hw _,(Equiv.sum_comp e w).trans hs⟩
  choose φ hφ he using fun i => normalize_or (hx i) h (show (trace (X i)).re = w i from rfl)
  have hc := EF_convex p (φ ∘ e) (fun i => hφ (e i))
  have heq : ∑ i, p.p i • (φ ∘ e) i = ρ := by
    change ∑ i, w (e i) • φ (e i) = ρ
    simp_rw [he]
    exact (Equiv.sum_comp e X).trans hm
  rw [heq] at hc
  apply hc.trans
  rw [← show (∑ i, w i * (Real.log r + 2)) = Real.log r + 2 by
    rw [← Finset.sum_mul,hs,one_mul],Finset.sum_mul,← Finset.sum_add_distrib]
  rw [← Equiv.sum_comp e]
  apply Finset.sum_le_sum
  intro j _
  let i := e j
  have he' : mass (dropR (X i) * (1 - T i)) =
      w i * (1 - mass (dropR (φ i) * T i)) := by
    rw [← he i,show dropR (w i • φ i) = w i • dropR (φ i) from QIT.ptrR_rsmul _ _,
      Matrix.smul_mul,Matrix.mul_sub,Matrix.mul_one,mass,trace_smul,trace_sub,
      (hφ i).left.2,Complex.real_smul,Complex.re_ofReal_mul,Complex.sub_re,Complex.one_re]
    rfl
  change w i * EF (φ i) ≤ w i * _ + mass (dropR (X i) * (1 - T i)) * _
  rw [he',mul_assoc,← mul_add]
  exact mul_le_mul_of_nonneg_left ((hφ i).EF_le_entropy.trans
    (entropy_effect (hφ i).left (ht i) (hu i) hr (hb i))) (hw i)

def loss (T : I → Op A) (V : Matrix (A × B) I ℂ) :=
  ∑ i, mass (dropR (columnState V i) * (1 - T i))

theorem loss_formation {ρ : Op (A × B)} (h : State ρ) {V : Matrix (A × B) I ℂ}
    (hv : V * Vᴴ = ρ) (T : I → Op A) (ht : ∀ i, 0 ≤ T i)
    (hu : ∀ i, T i ≤ 1) {r : ℝ} (hr : 1 ≤ r) (hb : ∀ i, mass (T i) ≤ r) :
    EF ρ ≤ Real.log r + 2 + loss T V * Real.log (Fintype.card A) :=
  EF_ensemble h (columnState V) (column_positive V) ((column_sum _).trans hv) T ht hu hr hb

end Barrier


