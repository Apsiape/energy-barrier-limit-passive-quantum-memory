import Barrier.Dilution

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

def liftLeft (F : Channel A C) (ρ : Op (A × B)) := swap (extend F.act (swap ρ))

theorem State.liftLeft {ρ : Op (A × B)} (h : State ρ) (F : Channel A C) :
    State (Barrier.liftLeft F ρ) := (h.swapped.channel F).swapped

theorem liftLeft_apply (F : Channel A C) (ρ : Op (A × B)) (i j : C × B) :
    liftLeft F ρ i j =
      ∑ k, ∑ u, (∑ v, F.K k i.1 v * ρ (v,i.2) (u,j.2)) * star (F.K k j.1 u) := by
  simp [liftLeft,swap,extend,Channel.act,Matrix.sum_apply,Matrix.mul_apply]

def addFactor (F : Channel A E) (C : Type) [Fintype C] [DecidableEq C] :
    Channel (A × C) (E × C) where
  count := F.count
  K i := F.K i ⊗ₖ (1 : Op C)
  tp := by
    simp only [conjTranspose_kronecker,conjTranspose_one,← mul_kronecker_mul,
      Matrix.one_mul]
    change (∑ i, QIT.kronOne ((F.K i)ᴴ * F.K i)) = (1 : Op (A × C))
    rw [← map_sum,F.tp,map_one]

theorem liftLeft_paired (F : Channel A E) (ρ : Op (A × B)) (ζ : Op (C × D)) :
    liftLeft (addFactor F C) (paired ρ ζ) = paired (liftLeft F ρ) ζ := by
  ext i j
  rw [liftLeft_apply]
  simp [paired,addFactor,kroneckerMap_apply,Fintype.sum_prod_type,one_apply,
    ite_mul,mul_ite,apply_ite (starRingEnd ℂ),liftLeft_apply,Finset.sum_mul,mul_assoc]
  congr! 4 with k _ u _ v _
  ring

theorem State.paired_left_channel {ρ : Op (A × B)} {ζ : Op (C × D)}
    (h : State ρ) (hz : State ζ) (F : Channel A E) :
    EF (paired (Barrier.liftLeft F ρ) ζ) ≤ EF (paired ρ ζ) := by
  rw [← liftLeft_paired]
  exact (h.paired_state hz).EF_left_channel _

def joinLeft (ρ : Op (A × S × B)) :=
  ρ.submatrix (Equiv.prodAssoc A S B) (Equiv.prodAssoc A S B)

theorem State.joinLeft {ρ : Op (A × S × B)} (h : State ρ) :
    State (Barrier.joinLeft ρ) := h.relabel _

def leftColumn (K : Op (A × S)) (i : A) := K.submatrix id (Prod.mk i)

theorem leftColumn_iso {K : Op (A × S)} (hk : dropL (Kᴴ * K) = 1) :
    ∑ i, (leftColumn K i)ᴴ * leftColumn K i = 1 := by
  rw [← hk]
  ext i j
  simp [leftColumn,Matrix.sum_apply,dropL,Matrix.mul_apply]

theorem recover_gram {K : Op (A × S)} (hk : dropL (Kᴴ * K) = 1) (Y : Op (S × B)) :
    joinLeft (onAS B K * onSB A Y * (onAS B K)ᴴ) =
      liftLeft (Example.packChannel _ (leftColumn_iso hk)) Y := by
  ext i j
  change _ = (Example.packChannel _ (leftColumn_iso hk)).act
    (Matrix.of fun a b => Y (a,i.2) (b,j.2)) i.1 j.1
  rw [Example.pack_act]
  change (((K ⊗ₖ (1 : Op B)).submatrix (Equiv.prodAssoc A S B).symm
    (Equiv.prodAssoc A S B).symm) * ((1 : Op A) ⊗ₖ Y) *
    ((K ⊗ₖ (1 : Op B)).submatrix (Equiv.prodAssoc A S B).symm
    (Equiv.prodAssoc A S B).symm)ᴴ) (i.1.1,i.1.2,i.2) (j.1.1,j.1.2,j.2) = _
  simp [Matrix.sum_apply,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply,
    ite_mul,mul_ite,apply_ite (starRingEnd ℂ),leftColumn]

end Barrier


