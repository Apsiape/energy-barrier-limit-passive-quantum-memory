import Barrier.WaitTransfer
import Mathlib.Topology.Algebra.Star.Unitary
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder ComplexConjugate
open TwoD TwoD.B
namespace Barrier.Production
open Schatten
set_option linter.unusedSectionVars false
variable {A B S : Type} [Fintype A] [Fintype B] [Fintype S]
  [DecidableEq A] [DecidableEq B] [DecidableEq S]
  {K H U : Op S} {β t u v T : ℝ} {P : Propagator S} {L : ℝ → SuperC S}

theorem compact_unitaries (S : Type) [Fintype S] [DecidableEq S] :
    IsCompact (unitary (Op S) : Set (Op S)) := by
  apply (isCompact_closedBall (0 : Op S) 1).of_isClosed_subset isClosed_unitary
  intro U hu
  rw [Metric.mem_closedBall,dist_zero_right]
  exact Thermal.Visible.unitary_bound hu

def implements (U : Op S) (V : SuperC S) := ∀ X, V X = U * X * Uᴴ

theorem closed_actions (S : Type) [Fintype S] [DecidableEq S] :
    IsClosed {V : SuperC S | ∃ U ∈ unitary (Op S), implements U V} := by
  let : CompactSpace (unitary (Op S)) := isCompact_iff_compactSpace.mp (compact_unitaries S)
  let R : Set (SuperC S × unitary (Op S)) :=
    {p | ∀ X, p.1 X = p.2.val * X * p.2.valᴴ}
  have hr : IsClosed R := by
    unfold R
    rw [Set.ofPred_forall]
    apply isClosed_iInter
    intro X
    simp only [← star_eq_conjTranspose]
    exact isClosed_eq (by fun_prop) (by fun_prop)
  have he : {V : SuperC S | ∃ U ∈ unitary (Op S), implements U V} = Prod.fst '' R := by
    ext V
    constructor
    · rintro ⟨U,hu,hv⟩
      exact ⟨(V,⟨U,hu⟩),hv,rfl⟩
    · rintro ⟨⟨V,U⟩,h,rfl⟩
      exact ⟨U.val,U.property,h⟩
  rw [he]
  exact isClosedMap_fst_of_compactSpace R hr

theorem wave_action (hk : K.IsHermitian) (t : ℝ) :
    implements (flow K (Complex.I * t)) (rotation K t) := by
  intro X
  rw [flow_adj hk]
  simp only [map_mul,Complex.conj_I,Complex.conj_ofReal,neg_mul]
  rfl

theorem closed_rotor (hk : K.IsHermitian) (V : Rotations K) :
    ∃ U ∈ unitary (Op S), implements U (rotMap V) := by
  have hr : range (rotation K) ⊆ {W : SuperC S | ∃ U ∈ unitary (Op S), implements U W} := by
    rintro _ ⟨t,rfl⟩
    exact ⟨_,flow_unitary hk (by simp),wave_action hk t⟩
  exact closure_minimal hr (closed_actions S) V.property

end Barrier.Production

