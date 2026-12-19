import Barrier.GridPatch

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


namespace Assembly.Tap
open RingRecord

variable {X P R W T Z : Type} [Fintype X] [Fintype P] [Fintype R] [Fintype W] [Fintype T]
  [Fintype Z] [DecidableEq X] [DecidableEq P] [DecidableEq R] [DecidableEq W]
  [DecidableEq T] [DecidableEq Z]


open DoubleCut MeasureTheory



open Shell
variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] {d : Sites Ω} {N U : I → Finset Ω}

/-- Split the batch using only the register for the idle part of one patch. -/
theorem align (Q : ∀ i, POVM (Piece d (N i)))
    (hn : ∀ i, N i ⊆ U i) (hd : ∀ i j, i ≠ j → Disjoint (U i) (U j))
    (i : I) (g : Register d (U i \ N i) (Idle (X × P) R W T))
    (e : Live (X × P) R (Piece d (N i)) W T (Piece d (U i)ᶜ) ≃ Config d)
    (he : ∀ b, fromPrime (g.read b) (restrictCfg (N i) b)
      (restrictCfg (U i)ᶜ b) = e.symm b) :
    factors (Q i) (Batch.outside (P := U) Q i (hn i)) (Batch.all Q) e (Batch.split Q i) := by
  intro z y f h s r a b
  let l := e (fromPrime a s f)
  let m := e (fromPrime b r h)
  have hl : fromPrime (g.read l) (restrictCfg (N i) l) (restrictCfg (U i)ᶜ l) =
      fromPrime a s f := (he l).trans (e.symm_apply_apply _)
  have hm : fromPrime (g.read m) (restrictCfg (N i) m) (restrictCfg (U i)ᶜ m) =
      fromPrime b r h := (he m).trans (e.symm_apply_apply _)
  have hh : (restrictCfg (U i)ᶜ l,restrictCfg (N i) l,g.read l) = (f,s,a) :=
    (primeOrder (X × P) R (Piece d (N i)) W T (Piece d (U i)ᶜ)).injective hl
  have hj : (restrictCfg (U i)ᶜ m,restrictCfg (N i) m,g.read m) = (h,r,b) :=
    (primeOrder (X × P) R (Piece d (N i)) W T (Piece d (U i)ᶜ)).injective hm
  simp only [Prod.mk.injEq] at hh hj
  have hd' : restrictCfg (U i \ N i) l = restrictCfg (U i \ N i) m ↔ a = b := by
    rw [Batch.same,← g.same,hh.2.2,hj.2.2]
  rw [Batch.factor Q hn hd i _ l m,Equiv.apply_symm_apply]
  simp only [hd',hh.1,hh.2.1,hj.1,hj.2.1]

end Assembly.Tap
end Barrier


