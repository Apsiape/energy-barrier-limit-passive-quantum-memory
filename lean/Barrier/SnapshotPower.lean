import Barrier.SnapshotLimit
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

open Ancilla
variable {d : Sites S} {p y : ℝ}

theorem power_on_states (A : Type) [Fintype A] [DecidableEq A] (hp : 0 < p) :
    ContinuousOn (fun ρ : Op A => positivePower ρ (1/p)) {ρ | State ρ} :=
  ContinuousOn.cfc' isCompact_Icc (fun x : ℝ => x^(1/p)) continuousOn_id
    (fun _ h => State.spectrum_subset h) (fun _ h => (show State _ from h).1.isHermitian)
    (continuous_id.rpow_const fun _ => Or.inr (by positivity : 0 ≤ 1/p)).continuousOn

theorem tests_on_states (A : Type) [Fintype A] [DecidableEq A] (F : Tests d) (K : Alg d)
    (hp : 1 < p) :
    ContinuousOn (jointTests p F K) {ρ : Op (A × Config d) | State ρ} := by
  have ht : ContinuousOn (fun ρ : Op (A × Config d) => target p ((1:Op A) ⊗ₖ K) ρ)
      {ρ | State ρ} := (power_on_states _ (zero_lt_one.trans hp)).mul continuousOn_const
  unfold jointTests squareTests
  refine continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ => ?_
  apply ContinuousOn.pow
  unfold weighted bracket
  apply (sn_cont hp).comp_continuousOn
  exact ((continuousOn_const.mul ht).sub (ht.mul continuousOn_const)).mul continuousOn_const

theorem from_faithful (F : Tests d) (K : Alg d)
    {L : ℝ → SuperC (Config d)} {P : Propagator (Config d)}
    (hP : Evolves (fun t => L t) P) (hT : 0 ≤ T)
    (hc : ∀ t ∈ Icc (0:ℝ) T, CPTP (P t 0)) (hp : 1 < p)
    (h : ∀ ρ : Op (A × Config d), State ρ → ρ.PosDef →
      ∃ t ∈ Icc (0:ℝ) T, ∃ U ∈ unitary (Alg d), jointTests p F K (snapshot P ρ t U) ≤ y)
    {ρ : Op (A × Config d)} (hρ : State ρ) :
    ∃ t ∈ Icc (0:ℝ) T, ∃ U ∈ unitary (Alg d), jointTests p F K (snapshot P ρ t U) ≤ y := by
  let G := {η : Op (A × Config d) | State η ∧ jointTests p F K η ≤ y}
  have hg : IsClosed G :=
    compact_states.isClosed.isClosed_le (tests_on_states A F K hp) continuousOn_const
  obtain ⟨f,hf,ha⟩ := faithful_path hρ
  have he : ρ ∈ admits P T G := by
    apply (closed_admits hP hT hg).mem_of_tendsto hf
    filter_upwards [ha] with r hr
    obtain ⟨t,ht,U,hu,hy⟩ := h _ hr.1 hr.2
    exact ⟨t,ht,U,hu,snapshot_state hr.1 (hc t ht) hu,hy⟩
  obtain ⟨t,ht,U,hu,_,hy⟩ := he
  exact ⟨t,ht,U,hu,hy⟩

end Barrier.Production

