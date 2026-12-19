import Barrier.BranchInfo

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

def remaining (P : POVM E) (X : Op (A × E)) :=
  ∑ w, branchH (steer X (P.effect w))

theorem steer_scale (X : Op (A × E)) (M : Op E) (t : ℝ) :
    steer (t • X) M = t • steer X M := by
  ext i j
  simp [steer,Matrix.smul_apply,Finset.mul_sum,mul_left_comm]

theorem steer_add_list (X : I → Op (A × E)) (M : Op E) :
    steer (∑ i, X i) M = ∑ i, steer (X i) M := by
  ext a b
  simp only [steer,of_apply,Matrix.sum_apply,Finset.mul_sum]
  conv_lhs =>
    arg 2; ext
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]

theorem meter_blocks (P : POVM E) (X : Op (A × E)) {V : Matrix (Fin P.count × F) E ℂ}
    (hr : ∀ Z i j, dropR (V * Z * Vᴴ) i j =
      if i = j then trace (P.effect i * Z) else 0) :
    leftTwo (extend (fun Z => V * Z * Vᴴ) X) =
      blockDiagonal (fun i => steer X (P.effect i)) := by
  ext ⟨a,i⟩ ⟨b,j⟩
  have he := hr (block X a b) i j
  rw [blockDiagonal_apply]
  change dropR (V * block X a b * Vᴴ) i j = _
  rw [he]
  by_cases hij : i = j <;> simp [hij,steer,block,trace,Matrix.mul_apply]

theorem steer_positive {X : Op (A × E)} (h : X.PosSemidef) (P : POVM E) (i : Fin P.count) :
    (steer X (P.effect i)).PosSemidef := by
  obtain ⟨V,hv,hr⟩ := P.meter_exists
  have ht : (extend (fun Z => V * Z * Vᴴ) X).PosSemidef := by
    rw [extend_iso]
    exact h.mul_mul_conjTranspose_same _
  have hp : (leftTwo (extend (fun Z => V * Z * Vᴴ) X)).PosSemidef :=
    QIT.ptrR_posSemidef (ht.submatrix _)
  rw [meter_blocks P X hr] at hp
  have hh := hp.submatrix (fun a => (a,i))
  simp [Matrix.submatrix,Matrix.blockDiagonal_apply] at hh
  exact hh

theorem remaining_scale (P : POVM E) {X : Op (A × E)} (h : X.PosSemidef) (t : ℝ) :
    remaining P (t • X) = t * remaining P X := by
  simp only [remaining,steer_scale,branchH_scale (steer_positive h P _),Finset.mul_sum]

theorem meter_score (P : POVM E) {X : Op (A × E)} (h : State X)
    {V : Matrix (Fin P.count × F) E ℂ} (hv : Vᴴ * V = 1)
    (hr : ∀ Z i j, dropR (V * Z * Vᴴ) i j =
      if i = j then trace (P.effect i * Z) else 0) :
    branchH X - remaining P X =
      conditional (joinLeft (extend (fun Z => V * Z * Vᴴ) X)) +
        branchH (dropL (leftTwo (extend (fun Z => V * Z * Vᴴ) X))) := by
  let Y := extend (fun Z => V * Z * Vᴴ) X
  have hy : State Y := h.extend_iso hv
  have he : H Y = H X := by
    unfold Y
    rw [extend_iso,H_iso (withReference A hv) h]
  have hu : H (joinLeft Y) = H X := (H_relabel hy _).trans he
  have hd : dropL (leftTwo Y) = diagonal fun i => trace (steer X (P.effect i)) := by
    unfold Y
    rw [meter_blocks P X hr]
    ext i j
    by_cases hi : i = j <;> simp [dropL,blockDiagonal_apply,hi,trace]
  have ht := hy.pair.right
  have hx := hy.pair
  have hb : leftTwo Y = blockDiagonal (fun i => steer X (P.effect i)) := meter_blocks P X hr
  rw [hd] at ht
  rw [hb] at hx
  change branchH X - remaining P X = H (joinLeft Y) - H (leftTwo Y) + branchH (dropL (leftTwo Y))
  rw [h.branchH_eq,hy.pair.right.branchH_eq,hu,hd,hb,H_blocks _ hx,H_diagonal ht]
  simp only [remaining,branchH,mass,Finset.sum_sub_distrib]
  ring

end Barrier


