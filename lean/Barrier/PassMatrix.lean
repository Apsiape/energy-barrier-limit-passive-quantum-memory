import Barrier.AttachRecord
noncomputable section
open Matrix Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
open TwoD TwoD.B
namespace Barrier.Uniform
open Assembly
set_option linter.unusedSectionVars false
variable {A B E F Y Z I : Type} [Fintype A] [Fintype B] [Fintype E] [Fintype F]
  [Fintype Y] [Fintype Z] [Fintype I] [DecidableEq A] [DecidableEq B] [DecidableEq E]
  [DecidableEq F] [DecidableEq Y] [DecidableEq Z] [DecidableEq I]



variable {C D S : Type} [Fintype C] [Fintype D] [Fintype S] [DecidableEq C] [DecidableEq D] [DecidableEq S]

/-- Stinespring isometry in the order system, Kraus index. -/
def dilation (F : Channel A B) : Matrix (B × Fin F.count) A ℂ :=
  Matrix.of fun i a => F.K i.2 i.1 a

theorem dilation_iso (F : Channel A B) : (dilation F)ᴴ * dilation F = 1 := by
  ext a b
  have h := congrArg (fun X : Op A => X a b) F.tp
  simp only [Matrix.sum_apply,Matrix.mul_apply,conjTranspose_apply] at h
  simp only [Matrix.mul_apply,conjTranspose_apply,Fintype.sum_prod_type,dilation,of_apply]
  rw [Finset.sum_comm]
  exact h

theorem dilation_act (F : Channel A B) (X : Op A) :
    dropR (dilation F * X * (dilation F)ᴴ) = F.act X := by
  ext a b
  simp [dilation,dropR,Channel.act,Matrix.sum_apply,Matrix.mul_apply]

theorem channel_sum (F : Channel A B) (X : I → Op A) :
    F.act (∑ i, X i) = ∑ i, F.act (X i) := by
  simp only [Channel.act,Matrix.mul_sum,Matrix.sum_mul]
  exact Finset.sum_comm

/-- Pass only the right endpoint down a channel. -/
def pass (F : Channel B C) (ρ : Op (A × Y × B)) : Op (A × Y × C) :=
  regroup (extend F.act (joinLeft ρ))

theorem pass_state (F : Channel B C) {ρ : Op (A × Y × B)} (h : State ρ) :
    State (pass F ρ) := (h.joinLeft.channel F).relabel _

theorem pass_ends (F : Channel B C) (ρ : Op (A × Y × B)) :
    ends (pass F ρ) = extend F.act (ends ρ) := by
  ext ⟨x,a⟩ ⟨y,b⟩
  have he : block (ends ρ) x y = ∑ i, block (joinLeft ρ) (x,i) (y,i) := by
    ext
    simp [block,ends,Matrix.sum_apply,joinLeft]
  change (∑ i, F.act (block (joinLeft ρ) (x,i) (y,i)) a b) =
    F.act (block (ends ρ) x y) a b
  rw [he,channel_sum,Matrix.sum_apply]

theorem pass_diagonal (F : Channel B C) {ρ : Op (A × Y × B)}
    (hd : ∀ a b i j u v, i ≠ j → ρ (a,i,u) (b,j,v) = 0) :
    ∀ a b i j u v, i ≠ j → pass F ρ (a,i,u) (b,j,v) = 0 := by
  intro a b i j u v he
  change F.act (block (joinLeft ρ) (a,i) (b,j)) u v = 0
  have hz : block (joinLeft ρ) (a,i) (b,j) = 0 := by
    ext p q
    exact hd a b i j p q he
  simp [hz,Channel.act]

end Barrier.Uniform

