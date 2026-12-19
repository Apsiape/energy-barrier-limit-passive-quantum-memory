import Barrier.MixMetric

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

variable {ρ : Op (A × B)} {σ : Op (C × D)} {τ : Op (E × F)}

theorem LocalMix.of_eq (a : C ≃ A) (b : D ≃ B) (h : localPerm ρ a b = σ) :
    LocalMix ρ σ :=
  ⟨Unit,inferInstance,fun _ => 1,fun _ => a,fun _ => b,fun _ => zero_le_one,
    by simp,by simpa using h⟩

theorem LocalMix.refl (ρ : Op (A × B)) : LocalMix ρ ρ :=
  LocalMix.of_eq (Equiv.refl _) (Equiv.refl _) rfl

theorem LocalMix.trans (h : LocalMix ρ σ) (g : LocalMix σ τ) : LocalMix ρ τ := by
  obtain ⟨I,fi,p,a,b,hp,hs,rfl⟩ := h
  obtain ⟨J,fj,q,c,d,hq,ht,rfl⟩ := g
  refine ⟨J × I,inferInstance,fun x => q x.1 * p x.2,
    fun x => (c x.1).trans (a x.2),fun x => (d x.1).trans (b x.2),
    fun x => mul_nonneg (hq _) (hp _),?_,?_⟩
  · simp only [Fintype.sum_prod_type,← Finset.mul_sum,hs,mul_one,ht]
  · ext i j
    simp [Fintype.sum_prod_type,Matrix.sum_apply,localPerm,Finset.smul_sum,mul_assoc,Prod.map]

theorem LocalMix.pairRight (h : LocalMix ρ σ) (X : Op (E × F)) :
    LocalMix (paired ρ X) (paired σ X) := by
  obtain ⟨I,fi,p,a,b,hp,hs,rfl⟩ := h
  refine ⟨I,fi,p,fun i => Equiv.prodCongr (a i) (Equiv.refl _),
    fun i => Equiv.prodCongr (b i) (Equiv.refl _),hp,hs,?_⟩
  ext i j
  simp [Matrix.sum_apply,localPerm,paired,Finset.sum_mul,mul_assoc]

theorem LocalMix.pairLeft (X : Op (E × F)) (h : LocalMix ρ σ) :
    LocalMix (paired X ρ) (paired X σ) := by
  obtain ⟨I,fi,p,a,b,hp,hs,rfl⟩ := h
  refine ⟨I,fi,p,fun i => Equiv.prodCongr (Equiv.refl _) (a i),
    fun i => Equiv.prodCongr (Equiv.refl _) (b i),hp,hs,?_⟩
  ext i j
  simp [Matrix.sum_apply,localPerm,paired,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem LocalMix.assoc (ρ : Op (A × B)) (σ : Op (C × D)) (τ : Op (E × F)) :
    LocalMix (paired (paired ρ σ) τ) (paired ρ (paired σ τ)) := by
  apply LocalMix.of_eq (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm
  ext i j
  simp [paired,localPerm,mul_assoc]

theorem LocalMix.commute (ρ : Op (A × B)) (σ : Op (C × D)) :
    LocalMix (paired ρ σ) (paired σ ρ) := by
  apply LocalMix.of_eq (Equiv.prodComm _ _) (Equiv.prodComm _ _)
  ext i j
  simp [paired,localPerm,mul_comm]

end Barrier


