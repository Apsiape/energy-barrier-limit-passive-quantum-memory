import Barrier.Gram

noncomputable section
open Matrix TwoD
open scoped Classical ComplexOrder
namespace Barrier
set_option linter.unusedSectionVars false

variable {A B E I : Type} [Fintype A] [Fintype B] [Fintype E] [Fintype I]
  [DecidableEq A] [DecidableEq B] [DecidableEq E] [DecidableEq I]

/-- Unnormalized branch on the retained register. -/
def steer (ψ : Op (A × E)) (M : Op E) : Op A :=
  Matrix.of fun a b => ∑ e, ∑ f, M e f * ψ (a,f) (b,e)

def ray (v : E → ℂ) := vecMulVec (star v) v

def RankOne (P : POVM E) := ∀ i, ∃ v : E → ℂ, P.effect i = ray v

theorem ray_complete {T : Matrix E I ℂ} (ht : T * Tᴴ = 1) :
    ∑ i, ray (fun e => T e i) = (1 : Op E) := by
  ext e f
  have he := congrArg (fun X : Op E => X f e) ht
  simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply] at he
  simpa [Matrix.sum_apply, ray, vecMulVec_apply, Matrix.one_apply, eq_comm, mul_comm] using he

theorem ray_branch (v : A × E → ℂ) (T : Matrix E I ℂ) (i : I) :
    let V : Matrix A E ℂ := Matrix.of fun a e => v (a,e)
    steer (vecMulVec v (star v)) (ray fun e => T e i) =
      vecMulVec (fun a => (V*T) a i) (star (fun a => (V*T) a i)) := by
  ext a b
  simp [steer, ray, vecMulVec_apply, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  apply Finset.sum_congr rfl
  intro f _
  ring

/-- An arbitrary finite pure decomposition can be read on any purification.
The extra outcomes complete the identity and have zero probability. -/
theorem ensemble_on_purifier {ψ : Op (A × E)} (hp : Pure ψ) {n : ℕ}
    (p : Prior n) (φ : Fin n → Op A) (hφ : ∀ i, Pure (φ i))
    (hm : (∑ i, p.p i • φ i) = dropR ψ) :
    ∃ (P : POVM E) (e : Fin P.count ≃ Fin n ⊕ E), RankOne P ∧
      (∀ i, steer ψ (P.effect (e.symm (.inl i))) = p.p i • φ i) ∧
      (∀ j, steer ψ (P.effect (e.symm (.inr j))) = 0) := by
  obtain ⟨_,v,rfl⟩ := hp
  choose u hu using (fun i => (hφ i).2)
  let V : Matrix A E ℂ := Matrix.of fun a e => v (a,e)
  let W : Matrix A (Fin n) ℂ := Matrix.of fun a i => (Real.sqrt (p.p i) : ℂ) * u i a
  have hw (i : Fin n) : vecMulVec (fun a => W a i) (star (fun a => W a i)) = p.p i • φ i := by
    ext a b
    simp only [W, of_apply, vecMulVec_apply, Pi.star_apply, star_mul, Matrix.smul_apply,
      hu i, Complex.real_smul, Complex.star_def, Complex.conj_ofReal]
    have hr : (Real.sqrt (p.p i) : ℂ)^2 = p.p i := by
      exact_mod_cast Real.sq_sqrt (p.nonneg i)
    linear_combination u i a * (starRingEnd ℂ) (u i b) * hr
  have hg : V * Vᴴ = W * Wᴴ := by
    have hv : V * Vᴴ = dropR (vecMulVec v (star v)) := by
      ext a b
      simp [V, dropR, Matrix.mul_apply, vecMulVec_apply]
    rw [hv, ← hm]
    ext a b
    rw [Matrix.sum_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hw]
    rfl
  obtain ⟨T,ht,hvt⟩ := gram_coisometry hg
  let e := (Fintype.equivFin (Fin n ⊕ E)).symm
  let M i := ray (fun a => T a (e i))
  have hM : ∑ i, M i = 1 :=
    (Equiv.sum_comp e (fun j => ray (fun a => T a j))).trans (ray_complete ht)
  let P : POVM E := ⟨_,M,fun _ => posSemidef_vecMulVec_star_self _, hM⟩
  have hb (i : Fin n ⊕ E) :
      steer (vecMulVec v (star v)) (M (e.symm i)) =
        vecMulVec (fun a => (fromCols W (0 : Matrix A E ℂ)) a i)
          (star (fun a => (fromCols W (0 : Matrix A E ℂ)) a i)) := by
    unfold M
    rw [Equiv.apply_symm_apply]
    refine (ray_branch v T i).trans ?_
    change vecMulVec (fun a => (V*T) a i) (star (fun a => (V*T) a i)) = _
    rw [hvt]
  refine ⟨P,e,fun i => ⟨_,rfl⟩,fun i => (hb (.inl i)).trans (hw i),?_⟩
  intro i
  refine (hb (.inr i)).trans ?_
  ext
  simp [vecMulVec_apply]

theorem State.formation_readout {ψ : Op ((A × B) × E)} (hp : Pure ψ) :
    ∃ (n : ℕ) (p : Prior n) (φ : Fin n → Op (A × B)) (P : POVM E)
      (e : Fin P.count ≃ Fin n ⊕ E), RankOne P ∧ (∀ i, Pure (φ i)) ∧
      (∑ i, p.p i • φ i) = dropR ψ ∧
      EF (dropR ψ) = (∑ i, p.p i * H (dropR (φ i))) ∧
      (∀ i, steer ψ (P.effect (e.symm (.inl i))) = p.p i • φ i) ∧
      (∀ j, steer ψ (P.effect (e.symm (.inr j))) = 0) := by
  obtain ⟨n,p,φ,hφ,hm,he⟩ := hp.1.left.EF_minimum.1
  obtain ⟨P,e,hr,hi,hj⟩ := ensemble_on_purifier hp p φ hφ hm
  exact ⟨n,p,φ,P,e,hr,hφ,hm,he,hi,hj⟩

end Barrier
