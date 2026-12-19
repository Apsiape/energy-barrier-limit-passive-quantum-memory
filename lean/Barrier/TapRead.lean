import Barrier.TapContract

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



theorem vector_entry (e : Live (X × P) R S W T F ≃ E)
    {ρ : Op E} (h : State ρ) (t : ℝ) (a b : Patch (X × P) R S W T)
    (f g i j : F) (s r : S) (u : Idle (X × P) R W T) :
    vector (ρ.submatrix e e) t (point a f u r i) (point b g u s j) =
      doubled (edgePower ρ t) (e (fromPatch a f),e (fromPrime u r i))
        (e (fromPatch b g),e (fromPrime u s j)) := by
  unfold vector dual
  have he := edgePower_relabel h e t
  refine Eq.trans ?_ (congrArg (fun H => doubled H
    (fromPatch a f,fromPrime u r i) (fromPatch b g,fromPrime u s j)) he)
  simp only [submatrix_apply]
  congr 3
  exact Subsingleton.elim _ _

def reading (Q : POVM S) (e : Live (X × P) R S W T F ≃ E)
    (k : B ≃ Fin Q.count × Z) :
    Fin Q.count × Patch (X × P) R S W T × F × Z ≃ E × B :=
  let u := (patchOrder (X × P) R S W T F).trans e
  ⟨fun i => (u (i.2.1,i.2.2.1),k.symm (i.1,i.2.2.2)),
   fun i => ((k i.2).1,(u.symm i.1).1,(u.symm i.1).2,(k i.2).2),
   by intro i; simp,by intro i; simp⟩

def factors (Q : POVM S) (V : Table F Z) (M : Table E B)
    (e : Live (X × P) R S W T F ≃ E) (k : B ≃ Fin Q.count × Z) :=
  ∀ z y i j s r (a b : Idle (X × P) R W T),
    M.effect (k.symm (z,y)) (e (fromPrime a s i)) (e (fromPrime b r j)) =
      if a = b then Q.effect z s r * V.effect y i j else 0

theorem reading_eq (Q : POVM S) (V : Table F Z) (M : Table E B)
    (e : Live (X × P) R S W T F ≃ E) (k : B ≃ Fin Q.count × Z)
    (hf : factors Q V M e k) {ρ : Op E} (h : State ρ) (t : ℝ) :
    (M.scan (doubled (edgePower ρ t))).submatrix (reading Q e k) (reading Q e k) =
      V.keep (extra Q (vector (ρ.submatrix e e) t)) := by
  ext ⟨z,a,f,y⟩ ⟨z',b,g,y'⟩
  let H := doubled (edgePower ρ t)
  let D (i j : E) := H (e (fromPatch a f),i) (e (fromPatch b g),j)
  let K := M.effect (k.symm (z,y))
  change (if k.symm (z,y) = k.symm (z',y') then ∑ x, ∑ u, K x u * D u x else 0) =
    if y = y' then ∑ i, ∑ j, V.effect y i j * extra Q (vector (ρ.submatrix e e) t)
      (z,a,f,j) (z',b,g,i) else 0
  simp only [extra_entry,k.symm.injective.eq_iff,Prod.mk.injEq]
  by_cases hy : y = y'
  · subst y'
    by_cases hz : z = z'
    · subst z'
      simp only [and_self,ite_true,vector_entry e h]
      exact contract K D ((primeOrder _ _ _ _ _ _).trans e) (Q.effect z) (V.effect y)
        (hf z y)
    · simp [hz]
  · simp [hy]

end Assembly.Tap
end Barrier


