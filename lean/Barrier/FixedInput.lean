import Barrier.FlagCost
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

/-- Canonical purification with the reference on the left. -/
def representative (ρ : Op S) := swap (doubled (CFC.sqrt ρ))

theorem represents {ρ : Op S} (h : State ρ) : Pure (representative ρ) :=
  h.canonical_pure.relabel _

theorem dominates {V : Matrix (S × E) S ℂ} (hv : Vᴴ * V = 1)
    {ρ : Op (A × S)} (h : State ρ) (P : POVM E) :
    cmi (observe P (output V ρ)) ≤
      cmi (observe P (output V (representative (dropL ρ)))) := by
  have hg : CFC.sqrt (dropL ρ) * (CFC.sqrt (dropL ρ))ᴴ = dropL ρ := by
    rw [sqrt_adj,CFC.sqrt_mul_sqrt_self _ h.right.1.nonneg]
  obtain ⟨F,hf⟩ := from_marginal h hg
  have ht := channel_on_reference F hv P (represents h.right).1
  rw [show liftLeft F (representative (dropL ρ)) = ρ from hf] at ht
  exact ht

abbrev Inputs (S : Type) [Fintype S] [DecidableEq S] := {ρ : Op (S × S) // Pure ρ}

def score (V : Matrix (S × E) S ℂ) (P : POVM E) (ρ : Inputs S) :=
  cmi (observe P (output V ρ.val))

theorem score_cont {V : Matrix (S × E) S ℂ} (hv : Vᴴ * V = 1)
    (P : POVM E) : Continuous (score V P) := by
  let g := response V P
  let L : Op (S × S) →ₗ[ℂ] Op (S × Fin P.count × S) := {
    toFun := extend g
    map_add' := by
      intro X Y
      ext ⟨a,i⟩ ⟨b,j⟩
      change g (block (X+Y) a b) i j = g (block X a b) i j + g (block Y a b) i j
      rw [show block (X+Y) a b = block X a b + block Y a b from rfl,map_add]
      rfl
    map_smul' := by
      intro c X
      ext ⟨a,i⟩ ⟨b,j⟩
      change g (block (c • X) a b) i j = c * g (block X a b) i j
      rw [show block (c • X) a b = c • block X a b from rfl,map_smul]
      rfl }
  have hc : Continuous (fun ρ : Inputs S => observe P (output V ρ.val)) :=
    L.continuous_of_finiteDimensional.comp continuous_subtype_val
  exact cmi_continuousOn.comp_continuous hc (fun x => (x.property.1.extend_iso hv).observed P)

end Barrier.Uniform

