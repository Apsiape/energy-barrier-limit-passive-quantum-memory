import Barrier.Tensor
import Barrier.Measurement

noncomputable section
open Matrix TwoD Polynomial
open scoped Classical ComplexOrder MatrixOrder
namespace Barrier
set_option linter.unusedSectionVars false
variable {A B E Z : Type} [Fintype A] [Fintype B] [Fintype E] [Fintype Z]
  [DecidableEq A] [DecidableEq B] [DecidableEq E] [DecidableEq Z]

theorem H_eigen {X : Op A} (h : X.IsHermitian) :
    H X = ∑ i, Real.negMulLog (h.eigenvalues i) := by
  rw [H_vN, Houghton.vN_eq h]
  simp only [Houghton.ent,Real.negMulLog_eq_neg]

theorem H_scale {X : Op A} (h : X.IsHermitian) (a : ℝ) :
    H (a • X) = a * H X + (trace X).re * Real.negMulLog a := by
  have ht : (trace X).re = ∑ i, h.eigenvalues i := by
    rw [h.trace_eq_sum_eigenvalues, Complex.re_sum]
    rfl
  have he (x : ℝ) : Houghton.ent x = Real.negMulLog x := by
    simp [Houghton.ent, Real.negMulLog_eq_neg]
  rw [H_eigen h, H_vN, ← cfc_const_mul_id a X, Houghton.vN_cfc h, ht]
  simp only [he]
  simp only [Real.negMulLog_mul, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
  ring

theorem H_blocks (F : Z → Op A) (hs : State (blockDiagonal F)) :
    H (blockDiagonal F) = ∑ z, H (F z) := by
  have hf (z : Z) : (F z).IsHermitian := by
    have hh := (hs.1.submatrix (fun i => (i,z))).isHermitian
    simpa only [show (blockDiagonal F).submatrix (fun i => (i,z)) (fun i => (i,z)) = F z
      by ext; simp] using hh
  let U (z : Z) : Op A := (hf z).eigenvectorUnitary
  let d (z : Z) (i : A) := ((hf z).eigenvalues i : ℂ)
  have he : blockDiagonal F = blockDiagonal U * blockDiagonal (fun z => diagonal (d z)) *
      (blockDiagonal U)ᴴ := by
    rw [blockDiagonal_conjTranspose, ← blockDiagonal_mul, ← blockDiagonal_mul]
    exact congrArg blockDiagonal (funext fun z => Houghton.herm_decomp (hf z))
  have hu : (blockDiagonal U)ᴴ * blockDiagonal U = 1 := by
    rw [blockDiagonal_conjTranspose, ← blockDiagonal_mul, ← blockDiagonal_one]
    exact congrArg blockDiagonal (funext fun z => Unitary.coe_star_mul_self (hf z).eigenvectorUnitary)
  have hp : (blockDiagonal F).charpoly = ∏ i : A × Z,
      (Polynomial.X - Polynomial.C (((hf i.2).eigenvalues i.1) : ℂ)) := by
    conv_lhs =>
      rw [he, charpoly_mul_comm, ← Matrix.mul_assoc, hu, Matrix.one_mul,
        blockDiagonal_diagonal, charpoly_diagonal]
  rw [H_of_roots hs (fun i => (hf i.2).eigenvalues i.1) hp, Fintype.sum_prod_type, Finset.sum_comm]
  exact Finset.sum_congr rfl fun z _ => (H_eigen (hf z)).symm

def branch (ρ : Op (A × B × E)) (M : Op E) : Op (A × B) :=
  Matrix.of fun i j => ∑ e, ∑ f, M e f * ρ (i.1,i.2,f) (j.1,j.2,e)

def contribution (X : Op (A × B)) :=
  H (dropR X) + H (dropL X) - H X - Real.negMulLog (trace X).re

theorem branch_smul (ρ : Op (A × B × E)) (M : Op E) (a : ℝ) :
    branch ρ (a • M) = a • branch ρ M := by
  ext i j
  simp [branch, Complex.real_smul, Finset.mul_sum, mul_assoc]

theorem contribution_smul {X : Op (A × B)} (h : X.PosSemidef) (a : ℝ) :
    contribution (a • X) = a * contribution X := by
  have hl : (dropL X).IsHermitian := (QIT.ptrR_posSemidef
    (h.submatrix (Equiv.prodComm B A))).isHermitian
  have hr : (dropR X).IsHermitian := (QIT.ptrR_posSemidef h).isHermitian
  have er : dropR (a • X) = a • dropR X := QIT.ptrR_rsmul a X
  have el : dropL (a • X) = a • dropL X := QIT.ptrL_rsmul a X
  have tr : trace (dropR X) = trace X := QIT.trace_ptrR X
  have tl : trace (dropL X) = trace X := QIT.trace_ptrL X
  unfold contribution
  rw [er, el, H_scale hr, H_scale hl, H_scale h.isHermitian, tr, tl, trace_smul,
    Complex.real_smul, Complex.re_ofReal_mul, Real.negMulLog_mul]
  ring

theorem branch_psd {ρ : Op (A × B × E)} (h : State ρ) (P : POVM E) (i : Fin P.count) :
    (branch ρ (P.effect i)).PosSemidef := by
  have he : branch ρ (P.effect i) = (observe P ρ).submatrix (fun p : A × B => (p.1,i,p.2))
      (fun p => (p.1,i,p.2)) := by
    ext
    simp [branch, observe]
  rw [he]
  exact (h.observed P).1.submatrix _

theorem measured_sum {ρ : Op (A × B × E)} (h : State ρ) (P : POVM E) :
    cmi (observe P ρ) = ∑ i, contribution (branch ρ (P.effect i)) := by
  let F i := branch ρ (P.effect i)
  let σ := observe P ρ
  have hs : State σ := h.observed P
  let e : (A × B) × Fin P.count ≃ A × Fin P.count × B :=
    ⟨fun p => (p.1.1,p.2,p.1.2),fun p => ((p.1,p.2.2),p.2.1),fun _ => rfl,fun _ => rfl⟩
  have e0 : σ.submatrix e e = blockDiagonal F := by
    ext ⟨⟨a,b⟩,i⟩ ⟨⟨a',b'⟩,j⟩
    rfl
  have h0 := H_relabel hs e
  rw [e0] at h0
  have hs0 := hs.relabel e
  rw [e0] at hs0
  have e1 : leftTwo σ = blockDiagonal (fun i => dropR (F i)) := by
    ext ⟨a,i⟩ ⟨a',j⟩
    by_cases hij : i = j <;> simp [σ, observe, F, branch, leftTwo, dropR, blockDiagonal_apply, hij]
  let c := Equiv.prodComm B (Fin P.count)
  have e2 : (dropL σ).submatrix c c = blockDiagonal (fun i => dropL (F i)) := by
    ext ⟨b,i⟩ ⟨b',j⟩
    by_cases hij : i = j <;> simp [σ, c, observe, F, branch, dropL, blockDiagonal_apply, hij]
  have h2 := H_relabel hs.right c
  rw [e2] at h2
  have hs2 := hs.right.relabel c
  rw [e2] at hs2
  have hs1 := hs.pair
  rw [e1] at hs1
  have e3 : dropR (dropL σ) = diagonal (fun i => trace (F i)) := by
    ext i j
    by_cases hij : i = j <;>
      simp [σ, observe, F, branch, dropL, dropR, trace, Fintype.sum_prod_type, hij]
    exact Finset.sum_comm
  have e4 (i : Fin P.count) : ((trace (F i)).re : ℂ) = trace (F i) := by
    have hh := (branch_psd h P i).isHermitian
    have hr := hh.trace_eq_sum_eigenvalues
    change (trace (F i)) = _ at hr
    rw [hr, Complex.re_sum]
    simp
  have h3 := H_of_roots hs.right.left (fun i => (trace (F i)).re) (by
    rw [e3, charpoly_diagonal]
    simp only [e4])
  change cmi σ = ∑ i, contribution (F i)
  rw [cmi, ← h0, ← h2, e1, H_blocks _ hs0, H_blocks _ hs1, H_blocks _ hs2, h3]
  simp only [contribution, Finset.sum_add_distrib, Finset.sum_sub_distrib]

end Barrier
