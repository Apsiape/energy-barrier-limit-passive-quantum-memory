import Barrier.TotalCorr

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

variable {M : Type} [Fintype M] [DecidableEq M]


variable {U : Type} [Fintype U] [DecidableEq U] {ψ : Op (A × M × S × U × B)}
  {q : ℕ} {y : ℝ}

def LiftedSite (τ : Op ((A × M) × S × U)) (Y : J → Op (Registers A U q)) (i : Fin q) : Prop :=
  ∃ X : J → Op ((A × M) × S × U), (∀ z, (X z).PosSemidef) ∧
    (∑ z, X z) = τ ∧ ∀ z, projectAU (X z) = matchedPair (Y z) i

theorem sum_site_lower (hp : Pure ψ) (hmin : IsLeast (oneCopyValues ψ) y)
    {Y : J → Op (Registers A U q)} (hy : ∀ z, (Y z).PosSemidef)
    (hl : ∀ i, LiftedSite (amsu ψ) Y i) :
    q * y ≤ (∑ z, contribution (Y z)) + ∑ z, rightDeficit (Y z) := by
  have he (i : Fin q) : y ≤ ∑ z, contribution (matchedPair (Y z) i) := by
    obtain ⟨X,hx,hs,hp'⟩ := hl i
    obtain ⟨P,hP⟩ := read_on_one hp hx hs
    simp_rw [hp'] at hP
    exact hmin.2 ⟨P,hP⟩
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ => he i)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Finset.sum_comm] at hh
  rw [← Finset.sum_add_distrib]
  exact hh.trans (Finset.sum_le_sum fun z _ => contribution_pairs (hy z))

/-- Sampling target for the measurement proof. The score bound is a
consequence of optimality and is not part of the target. -/
def SampledBlocks : Prop :=
  ∀ (A M S U : Type) [Fintype A] [Fintype M] [Fintype S] [Fintype U]
    [DecidableEq A] [DecidableEq M] [DecidableEq S] [DecidableEq U]
    (τ : Op ((A × M) × S × U)), State τ → ∀ q : ℕ, 1 ≤ q → ∀ ε : ℝ, 0 < ε →
    ∃ (C E J : Type) (_ : Fintype C) (_ : Fintype E) (_ : Fintype J)
      (_ : DecidableEq C) (_ : DecidableEq E) (_ : DecidableEq J) (ζ : Op (C × E))
      (X : J → Op (Chosen A M S U C E q)) (P : POVM E),
      State ζ ∧ (∀ z, (X z).PosSemidef) ∧
      (∑ z, X z = paired (joinLeft (selected τ q)) ζ) ∧
      (∑ z, branchH (dropL (X z)) = EF (paired (joinLeft (selected τ q)) ζ)) ∧
      (∀ i, LiftedSite τ (fun p : J × Fin P.count =>
        steer (keepAU (X p.1)) (P.effect p.2)) i) ∧
      (∑ z, ∑ w, rightDeficit (steer (keepAU (X z)) (P.effect w))) ≤ ε

theorem cost_one_sampled (w : SampledBlocks) (hp : Pure ψ)
    (hmin : IsLeast (oneCopyValues ψ) y) (hq : 1 ≤ q) :
    q * y ≤ q * fewError (amsu ψ) + 2 * EF (copies (ends ψ) q) := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨C,E,J,fc,fe,fj,dc,de,dj,ζ,X,P,hz,hx,hs,ho,hl,hd⟩ :=
    w A M S U _ (hp.1.amsu_state) q hq ε hε
  have hy (z : J) : (keepAU (X z)).PosSemidef :=
    (ends_positive (QIT.ptrR_posSemidef ((hx z).submatrix (liftAux _ _ _ _ _ _)))).submatrix _
  have hh := sum_site_lower hp hmin (Y := fun p : J × Fin P.count =>
    steer (keepAU (X p.1)) (P.effect p.2)) (fun p => steer_positive (hy _) P _) hl
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at hh
  exact hh.trans (add_le_add (few_cost_copies hp hz hx hs ho P) hd)

theorem theoremE_of_sampling (w : SampledBlocks) : TheoremE_statement := by
  refine ⟨8,by norm_num,?_⟩
  intro A M S U B _ _ _ _ _ _ _ _ _ _ ψ hp
  obtain ⟨y,hmin⟩ := oneCopy_minimum hp.1
  refine ⟨y,hmin,?_⟩
  have hh : y ≤ 2 * EC (ends ψ) + fewError (amsu ψ) := by
    apply ge_of_tendsto ((hp.1.outer.cost_limit.const_mul 2).add_const (fewError (amsu ψ)))
    filter_upwards [eventually_ge_atTop (1:ℕ)] with q hq
    have hq' : (0:ℝ) < q := by exact_mod_cast (show 0 < q from hq)
    rw [← mul_div_assoc,div_add' _ _ _ hq'.ne',le_div_iff₀ hq']
    linarith [cost_one_sampled w hp hmin hq]
  unfold fewError at hh
  simpa only [Fintype.card_prod,mul_assoc] using hh

end Barrier


