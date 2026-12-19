import Barrier.GridAssemble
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



/-- A classical extension with finite answer space and a bound on its cost. -/
def Recorded (ρ : Op (A × B)) (c : ℝ) :=
  ∃ (Y : Type) (_ : Fintype Y) (_ : DecidableEq Y) (σ : Op (A × Y × B)),
    State σ ∧ ends σ = ρ ∧
    (∀ a b i j u v, i ≠ j → σ (a,i,u) (b,j,v) = 0) ∧ cmi σ ≤ c

theorem Recorded.mono {ρ : Op (A × B)} {c b : ℝ} (h : Recorded ρ c)
    (hb : c ≤ b) : Recorded ρ b := by
  obtain ⟨Y,i,j,σ,hs,he,hd,hc⟩ := h
  exact ⟨Y,i,j,σ,hs,he,hd,hc.trans hb⟩

open Register Barrier.Assembly.Joined
variable {S J : Type} [Fintype S] [DecidableEq S] [Fintype J] [DecidableEq J]
  {d : Sites S} {m : Sites J} {U : Finset S}

def reference (a : Register d U A) (b : Register d Uᶜ B) :=
  (Equiv.prodComm B A).trans (a.division b).symm

theorem record_ends (m : Sites J) (a : Register d U A) (b : Register d Uᶜ B)
    (σ : Op (Config d × Config m)) :
    ends (σ.submatrix (outputOrder m a b) (outputOrder m a b)) =
      (dropR σ).submatrix (reference a b) (reference a b) := by
  ext ⟨x,y⟩ ⟨x',y'⟩
  rfl

theorem scan_record (m : Sites J) (a : Register d U A) (b : Register d Uᶜ B)
    (P : Table E (Config m)) (σ : Op (Config d × E)) (ρ : Alg d)
    (hp : State (P.scan σ)) (he : dropR (P.scan σ) = ρ) {c : ℝ}
    (hc : cmi ((P.scan σ).submatrix (outputOrder m a b) (outputOrder m a b)) ≤ c) :
    Recorded (ρ.submatrix (reference a b) (reference a b)) c := by
  let k := outputOrder m a b
  refine ⟨Config m,inferInstance,inferInstance,(P.scan σ).submatrix k k,
    hp.relabel k,?_,?_,hc⟩
  · exact (record_ends m a b (P.scan σ)).trans
      (congrArg (fun τ : Alg d => τ.submatrix (reference a b) (reference a b)) he)
  · intro x y i j u v hij
    change P.scan σ ((a.division b).symm (u,x),i) ((a.division b).symm (v,y),j) = 0
    simp [Table.scan,hij]

end Barrier.Assembly

