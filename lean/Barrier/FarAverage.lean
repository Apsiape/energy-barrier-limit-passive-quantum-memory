import Barrier.FarHolder
noncomputable section
open Matrix TwoD TwoD.B Set MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier.Multi
open SquareTrace Schatten
set_option linter.unusedSectionVars false
variable {A B D : Type} [Fintype A] [Fintype B] [Fintype D]
  [DecidableEq A] [DecidableEq B] [DecidableEq D]
variable {ρ σ τ X Y T U V : Op A} {a b c u v s t p q r : ℝ}
variable {f g : ℝ → Op A}

open Block Propagation
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
variable {H η ξ : Alg d} {B₀ : Block.Circuit d} {m T₀ : ℝ}

open Thermal Thermal.Visible
open scoped ComplexConjugate
variable {I : Type} [Fintype I] {P Q R : Finset S} {z : ℂ}
variable {J K : I → Alg d} {W G L M N : Alg d}

structure Erase (P : Finset S) (K : I → Alg d) : Prop where
  action : ∀ X, pull K X = averageOut P X
  sites : ∀ i, Supported d P (K i)

theorem eraser (d : Sites S) (P : Finset S) :
    ∃ (I : Type) (_ : Fintype I) (K : I → Alg d), Erase P K := by
  obtain ⟨I,hI,K,hk,he⟩ := average_family d P
  exact ⟨I,hI,K,fun X => (he X).symm,hk⟩

theorem Erase.act (hk : Erase P K) (X : Alg d) :
    pushState K X = averageOut P X := by
  apply trace_ext
  intro Z
  rw [pull_dual,hk.action,avg_dual]

theorem Erase.sandwich (hk : Erase P K) (L N M : Alg d) :
    (∑ i, L*K i*N*((M*K i)ᴴ)) = L*averageOut P N*Mᴴ := by
  rw [← hk.act]
  simp only [pushState,conjTranspose_mul,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_assoc]

theorem Erase.channel (hk : Erase P K) (hp : P ⊆ Q) (hl : Supported d Q L)
    (he : averageOut P (Lᴴ*L) = 1) :
    Discards P Q (fun i => L*K i) := by
  have ht (X : Alg d) : Block.dual (fun i => L*K i) X = averageOut P (Lᴴ*X*L) := by
    rw [← hk.action]
    simp only [Block.dual,pull,conjTranspose_mul,Matrix.mul_assoc]
  refine ⟨?_,fun i => support_prod hl (support_mono (hk.sites i) hp),fun X => ?_⟩
  · rw [ht,Matrix.mul_one,he]
  · rw [ht]
    exact avg_support _ _

end Barrier.Multi


