import Barrier.Formation

noncomputable section
open Matrix TwoD
open scoped Classical ComplexOrder MatrixOrder
namespace Barrier
set_option linter.unusedSectionVars false
variable {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]

def powerMatrix (X : Op A) (n : ℕ) : Op (Fin n → A) :=
  Matrix.of fun i j => ∏ k, X (i k) (j k)

theorem power_gram (X : Op A) (n : ℕ) :
    powerMatrix (Xᴴ * X) n = (powerMatrix X n)ᴴ * powerMatrix X n := by
  ext i j
  simp only [powerMatrix, Matrix.mul_apply, of_apply, conjTranspose_apply, star_prod,
    ← Finset.prod_mul_distrib]
  exact Fintype.prod_sum (fun k a => star (X a (i k)) * X a (j k))

theorem State.power {ρ : Op A} (h : State ρ) (n : ℕ) : State (powerMatrix ρ n) := by
  constructor
  · obtain ⟨X,hx⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.1.nonneg
    rw [hx, Matrix.star_eq_conjTranspose, power_gram]
    exact posSemidef_conjTranspose_mul_self _
  · calc
      trace (powerMatrix ρ n) = ∏ _ : Fin n, trace ρ :=
        (Fintype.prod_sum (fun (_ : Fin n) (a : A) => ρ a a)).symm
      _ = 1 := by simp [h.2]

theorem State.copied {ρ : Op (A × B)} (h : State ρ) (n : ℕ) : State (copies ρ n) := by
  let e : ((Fin n → A) × (Fin n → B)) ≃ (Fin n → A × B) :=
    ⟨fun x i => (x.1 i,x.2 i), fun y => (fun i => (y i).1,fun i => (y i).2),
      fun _ => rfl,fun _ => rfl⟩
  exact (h.power n).relabel e

theorem Pure.relabel {ρ : Op A} (h : Pure ρ) (e : B ≃ A) :
    Pure (ρ.submatrix e e) := by
  obtain ⟨hs,v,rfl⟩ := h
  exact ⟨hs.relabel e, v ∘ e, rfl⟩

theorem State.EF_relabel_le {ρ : Op (A × B)} (h : State ρ) (a : C ≃ A) (b : D ≃ B) :
    EF (ρ.submatrix (Equiv.prodCongr a b) (Equiv.prodCongr a b)) ≤ EF ρ := by
  obtain ⟨n,p,φ,hp,hm,he⟩ := h.EF_minimum.1
  let e := Equiv.prodCongr a b
  apply (h.relabel e).EF_minimum.2
  refine ⟨n,p,fun i => (φ i).submatrix e e,fun i => (hp i).relabel e,?_,?_⟩
  · rw [← hm]
    ext i j
    simp [Matrix.sum_apply]
  · rw [he]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hd : dropR ((φ i).submatrix e e) = (dropR (φ i)).submatrix a a := by
      ext x y
      exact Fintype.sum_equiv b _ _ (fun _ => rfl)
    rw [hd, H_relabel (hp i).1.left]

theorem State.EC_bounds {ρ : Op (A × B)} (h : State ρ) :
    0 ≤ EC ρ ∧ EC ρ ≤ EF ρ := by
  let s := {y | ∃ n : ℕ, 1 ≤ n ∧ y = EF (copies ρ n) / (n : ℝ)}
  have hl : ∀ y ∈ s, 0 ≤ y := by
    rintro _ ⟨n,_,rfl⟩
    exact div_nonneg (h.copied n).EF_nonneg (by positivity)
  have hm : EF (copies ρ 1) ∈ s := ⟨1,le_rfl,by simp⟩
  refine ⟨le_csInf ⟨_,hm⟩ hl, (csInf_le (show BddBelow s from ⟨0,hl⟩) hm).trans ?_⟩
  let a : (Fin 1 → A) ≃ A :=
    ⟨fun x => x 0, fun x _ => x, fun x => funext fun i => congrArg x (Subsingleton.elim _ _), fun _ => rfl⟩
  let b : (Fin 1 → B) ≃ B :=
    ⟨fun x => x 0, fun x _ => x, fun x => funext fun i => congrArg x (Subsingleton.elim _ _), fun _ => rfl⟩
  have he : copies ρ 1 = ρ.submatrix (Equiv.prodCongr a b) (Equiv.prodCongr a b) := by
    ext i j
    simp [copies, a, b]
    rfl
  rw [he]
  exact h.EF_relabel_le a b

end Barrier
