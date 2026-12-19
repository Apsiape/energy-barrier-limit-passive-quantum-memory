import Barrier.AccountQuantum
noncomputable section
open Matrix Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
open TwoD TwoD.B
namespace Barrier.Assembly
open Shell
set_option linter.unusedSectionVars false
variable {A B E F Y Z I : Type} [Fintype A] [Fintype B] [Fintype E] [Fintype F]
  [Fintype Y] [Fintype Z] [Fintype I] [DecidableEq A] [DecidableEq B] [DecidableEq E]
  [DecidableEq F] [DecidableEq Y] [DecidableEq Z] [DecidableEq I]


/-- A finite POVM where the outcomes have their original labels. -/
structure Table (E Z : Type) [Fintype E] [DecidableEq E] [Fintype Z] where
  effect : Z → Op E
  pos : ∀ z, (effect z).PosSemidef
  complete : ∑ z, effect z = 1

namespace Table

def ofPOVM (P : POVM E) : Table E (Fin P.count) :=
  ⟨P.effect,P.pos,P.complete⟩

def pack (P : Table E Z) : POVM E where
  count := Fintype.card Z
  effect i := P.effect ((Fintype.equivFin Z).symm i)
  pos _ := P.pos _
  complete := (Equiv.sum_comp (Fintype.equivFin Z).symm P.effect).trans P.complete

theorem nonempty (P : Table E Z) [Nonempty E] : Nonempty Z := by
  by_contra h
  let : IsEmpty Z := not_nonempty_iff.mp h
  have he := P.complete
  rw [Fintype.sum_empty] at he
  exact zero_ne_one he

/-- Replace the last factor by an answer. -/
def scan (P : Table E Z) (ρ : Op (A × E)) : Op (A × Z) :=
  Matrix.of fun i j => if i.2 = j.2 then ∑ e, ∑ f,
    P.effect i.2 e f * ρ (i.1,f) (j.1,e) else 0

theorem scan_state (P : Table E Z) {ρ : Op (A × E)} (h : State ρ) :
    State (P.scan ρ) := by
  obtain ⟨V,hv,hr⟩ := P.pack.meter_exists
  let e := (Equiv.refl A).prodCongr (Fintype.equivFin Z)
  have hs := ((h.extend_iso hv).pair).relabel e
  suffices P.scan ρ = (leftTwo (extend (fun X => V * X * Vᴴ) ρ)).submatrix e e by
    rw [this]
    exact hs
  ext ⟨a,i⟩ ⟨b,j⟩
  refine Eq.trans ?_ (hr (block ρ a b) (Fintype.equivFin Z i) (Fintype.equivFin Z j)).symm
  simp [scan,pack,trace,Matrix.mul_apply,block]

theorem forget (P : Table E Z) (ρ : Op (A × E)) : dropR (P.scan ρ) = dropR ρ := by
  ext i j
  change (∑ z, P.scan ρ (i,z) (j,z)) = _
  have he (z) : P.scan ρ (i,z) (j,z) = trace (P.effect z * block ρ i j) := by
    simp [scan,trace,Matrix.mul_apply,block]
  simp_rw [he]
  rw [← trace_sum,← Matrix.sum_mul,P.complete,Matrix.one_mul]
  rfl

end Table

end Barrier.Assembly


