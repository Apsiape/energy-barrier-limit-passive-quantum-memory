import Barrier.Pivot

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


def potential (X : J → Op (Fin N → A)) (i : Fin N) :=
  ∑ z, branchPurity (atSite (X z) i)

theorem site_cut (e : Partition q k N) (X : Op (Fin N → A)) (i : Fin q) :
    atSite (dropR (cutRows e X)) i = atSite X (e (.inl i)) := by
  have hu (x : (Fin q → A) × (Fin k → A)) (b : A) :
      Function.update (assemble e A x) (e (.inl i)) b =
      assemble e A (Function.update x.1 i b,x.2) := by
    funext u
    obtain ⟨u,rfl⟩ := e.surjective u
    cases u <;> simp [Function.update_apply,assemble_l,assemble_r]
  ext a b
  rw [atSite,atSite,of_apply,of_apply,← (assemble e A).sum_comp
    (fun x => if x (e (.inl i)) = a then X x (Function.update x (e (.inl i)) b) else 0),
    Fintype.sum_prod_type]
  simp only [dropR,of_apply,cutRows,submatrix_apply,assemble_l,hu,Finset.sum_ite_irrel,
    Finset.sum_const_zero]

theorem potential_bounds {X : J → Op (Fin (n+1) → A)} (hx : ∀ z, (X z).PosSemidef)
    (hs : State (∑ z, X z)) {B : ℝ} (hb : ∀ T : Op A, T.PosSemidef →
      branchPurity T ≤ B * mass T) (i : Fin (n+1)) :
    0 ≤ potential X i ∧ potential X i ≤ B := by
  have hi z := atSite_positive (hx z) i
  refine ⟨Finset.sum_nonneg fun z _ => purity_nonneg (hi _),?_⟩
  apply (Finset.sum_le_sum (s := Finset.univ) fun z _ => hb _ (hi z)).trans
  have hm (z) : mass (atSite (X z) i) = mass (X z) := by
    rw [← splitSite_left,mass,show trace (dropR (splitSite (X z) i)) =
      trace (splitSite (X z) i) from QIT.trace_ptrR _,splitSite,QIT.trace_submatrix_equiv']
    rfl
  simp_rw [hm]
  simp only [← Finset.mul_sum,mass,← Complex.re_sum,← trace_sum,hs.2,Complex.one_re,mul_one,
    le_refl]

theorem symmetric_gain {X : J → Op (Fin N → A)} (h : SymmetricFamily X)
    (P : POVM (Fin m → A)) (e : Partition (n+1) m N) (d : Partition (m+1) n N)
    (j : Fin (n+1)) (i : Fin (m+1)) :
    (∑ z, purityGain P (splitSite (dropR (cutRows d (X z))) i)) =
      potential (afterRows X e P) j - potential X (e (.inl j)) := by
  rw [h.same_cut d ((pivot i j).trans e) (fun Y => purityGain P (splitSite (dropR Y) i))]
  simp only [pivot_site,purityGain,joint_steer,joint_drop,site_cut,Finset.sum_sub_distrib,
    potential,Fintype.sum_prod_type,afterRows]

theorem deficit_step {X : J → Op (Fin N → A)} (h : SymmetricFamily X)
    (hx : ∀ z, (X z).PosSemidef) (hs : State (∑ z, X z))
    {P : POVM (Fin m → A)} {ε K : ℝ}
    (hg : ∀ T : Op (Fin (m+1) → A), T.PosSemidef →
      deficit T ≤ ε * mass T + K * ∑ i, purityGain P (splitSite T i))
    (e : Partition (n+1) m N) (d : Partition (m+1) n N) (j : Fin (n+1)) :
    (∑ z, deficit (dropR (cutRows d (X z)))) ≤
      ε + K * (m+1:ℝ) * (potential (afterRows X e P) j - potential X (e (.inl j))) := by
  have ht (z) : (dropR (cutRows d (X z))).PosSemidef :=
    QIT.ptrR_posSemidef ((hx z).submatrix _)
  have hm (z) : mass (dropR (cutRows d (X z))) = mass (X z) := by
    rw [mass,show trace (dropR (cutRows d (X z))) = trace (cutRows d (X z)) from QIT.trace_ptrR _,
      cutRows,QIT.trace_submatrix_equiv']
    rfl
  apply (Finset.sum_le_sum (s := Finset.univ) fun z _ => hg _ (ht z)).trans
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,Finset.sum_comm]
  simp_rw [hm]
  simp only [mass,← Complex.re_sum,← trace_sum,hs.2,Complex.one_re,mul_one,
    symmetric_gain h P e d j,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_add,Nat.cast_one,mul_assoc,le_refl]

end Barrier


