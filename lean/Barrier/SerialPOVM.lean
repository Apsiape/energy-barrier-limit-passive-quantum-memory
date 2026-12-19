import Barrier.Potential

noncomputable section
open Matrix TwoD Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier
set_option linter.unusedSectionVars false
variable {A B S : Type} [Fintype A] [Fintype B] [Fintype S]
  [DecidableEq A] [DecidableEq B] [DecidableEq S]

open Filter Topology SquareTrace
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

variable {m q k n N : ℕ}


variable {C : Type} [Fintype C] [DecidableEq C]

theorem product_measure (P : POVM A) (Q : POVM B) (a : C ≃ A × B) :
    ∃ (R : POVM C) (e : Fin R.count ≃ Fin P.count × Fin Q.count), ∀ i,
      R.effect i = (P.effect (e i).1 ⊗ₖ Q.effect (e i).2).submatrix a a := by
  let e := (Fintype.equivFin (Fin P.count × Fin Q.count)).symm
  let M (x : Fin P.count × Fin Q.count) := (P.effect x.1 ⊗ₖ Q.effect x.2).submatrix a a
  have hs : ∑ i, M (e i) = 1 := by
    rw [e.sum_comp M,Fintype.sum_prod_type]
    have he : (∑ i, ∑ j, M (i,j)) = ((∑ i, P.effect i) ⊗ₖ (∑ j, Q.effect j)).submatrix a a := by
      ext i j
      simp [M,Matrix.sum_apply,Finset.sum_mul,Finset.mul_sum]
      rw [Finset.sum_comm]
    rw [he,P.complete,Q.complete,one_kronecker_one]
    exact map_one (QIT.reindexHom a)
  exact ⟨⟨_,fun i => M (e i),fun i => ((P.pos _).kronecker (Q.pos _)).submatrix _,hs⟩,e,fun i => rfl⟩

def combineCut (d : Partition q k n) (e : Partition n m N) : Partition q (k+m) N :=
  (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv.symm).trans
    ((Equiv.sumAssoc _ _ _).symm.trans ((Equiv.sumCongr d (Equiv.refl _)).trans e))

theorem combine_assemble (d : Partition q k n) (e : Partition n m N)
    (x : Fin q → A) (y : Fin k → A) (z : Fin m → A) :
    assemble (combineCut d e) A (x,Fin.appendEquiv k m (y,z)) =
      assemble e A (assemble d A (x,y),z) := by
  funext i
  obtain ⟨i,rfl⟩ := e.surjective i
  cases i with
  | inl i =>
    obtain ⟨j,rfl⟩ := d.surjective i
    cases j with
    | inl j =>
      simp only [assemble_l]
      have h : e (.inl (d (.inl j))) = combineCut d e (.inl j) := rfl
      rw [h,assemble_l]
    | inr j =>
      simp only [assemble_l,assemble_r]
      have h : e (.inl (d (.inr j))) = combineCut d e (.inr (finSumFinEquiv (.inl j))) := by
        simp [combineCut]
      rw [h,assemble_r]
      simp [Fin.appendEquiv]
  | inr i =>
    rw [assemble_r]
    have h : e (.inr i) = combineCut d e (.inr (finSumFinEquiv (.inr i))) := by
      simp [combineCut]
    rw [h,assemble_r]
    simp [Fin.appendEquiv]

theorem read_twice (d : Partition q k n) (e : Partition n m N)
    (X : Op (Fin N → A)) (R : Op (Fin k → A)) (T : Op (Fin m → A)) :
    steer (cutRows (combineCut d e) X)
        ((R ⊗ₖ T).submatrix (Fin.appendEquiv k m).symm (Fin.appendEquiv k m).symm) =
      steer (cutRows d (steer (cutRows e X) T)) R := by
  ext a b
  rw [steer,of_apply,← (Fin.appendEquiv k m).sum_comp]
  conv_lhs =>
    arg 2; ext
    rw [← (Fin.appendEquiv k m).sum_comp]
  simp only [steer,cutRows,Matrix.submatrix_apply,of_apply,Fintype.sum_prod_type,
    Equiv.symm_apply_apply,kroneckerMap_apply,combine_assemble,Finset.mul_sum,mul_assoc]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

def trial (X : J → Op (Fin N → A)) (q k : ℕ) (ε : ℝ) : Prop :=
  ∃ (d : Partition q k N) (P : POVM (Fin k → A)),
    (∑ z, ∑ w, deficit (steer (cutRows d (X z)) (P.effect w))) ≤ ε

theorem trial_extend (X : J → Op (Fin N → A)) (e : Partition n m N)
    (Q : POVM (Fin m → A)) {ε : ℝ} (ht : trial (afterRows X e Q) q k ε) :
    trial X q (k+m) ε := by
  obtain ⟨d,P,h⟩ := ht
  obtain ⟨R,f,hf⟩ := product_measure P Q (Fin.appendEquiv k m).symm
  refine ⟨combineCut d e,R,?_⟩
  rw [Fintype.sum_prod_type] at h
  apply le_trans (le_of_eq ?_) h
  apply Finset.sum_congr rfl
  intro z _
  rw [← f.symm.sum_comp,Fintype.sum_prod_type,Finset.sum_comm]
  simp only [hf,Equiv.apply_symm_apply,read_twice,afterRows]

theorem trial_now (X : J → Op (Fin N → A)) (d : Partition q k N)
    {ε : ℝ} (h : (∑ z, deficit (dropR (cutRows d (X z)))) ≤ ε) :
    trial X q k ε := by
  refine ⟨d,trivialPOVM _,?_⟩
  change (∑ z, ∑ _w : Fin 1, deficit (steer (cutRows d (X z)) 1)) ≤ ε
  have he (Y : Op ((Fin q → A) × (Fin k → A))) : steer Y 1 = dropR Y := by
    ext a b
    simp [steer,dropR,Matrix.one_apply,ite_mul]
  simpa only [Fin.sum_univ_one,he] using h

end Barrier


