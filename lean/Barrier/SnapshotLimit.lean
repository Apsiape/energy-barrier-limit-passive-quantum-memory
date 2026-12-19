import Barrier.GibbsPath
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

abbrev Window (S : Type) [Fintype S] [DecidableEq S] (T : ℝ) :=
  Icc (0:ℝ) T × unitary (Op S)

theorem window_compact (S : Type) [Fintype S] [DecidableEq S] (T : ℝ) :
    CompactSpace (Window S T) := by
  let : CompactSpace (unitary (Op S)) := isCompact_iff_compactSpace.mp (compact_unitaries S)
  infer_instance

theorem extend_cont {X : Type} [TopologicalSpace X] {M : X → SuperC S}
    {f : X → Op (A × S)} (hm : Continuous M) (hf : Continuous f) :
    Continuous (fun x => extend (M x) (f x)) := by
  apply continuous_matrix
  intro i j
  have hb : Continuous (fun x => block (f x) i.1 j.1) := by
    apply continuous_matrix
    intro u v
    simp only [block,of_apply]
    fun_prop
  exact (continuous_apply_apply i.2 j.2).comp (hm.clm_apply hb)

theorem snapshot_cont (hP : Evolves (fun t => L t) P) (hT : 0 ≤ T) :
    Continuous fun w : Op (A × S) × Window S T =>
      snapshot P w.1 w.2.1.val w.2.2.val := by
  have ht := (hP.forwardAC 0 T le_rfl hT).continuousOn
  rw [uIcc_of_le hT] at ht
  have hm : Continuous (fun w : Op (A × S) × Window S T => P w.2.1.val 0) :=
    ht.comp_continuous (by fun_prop) (fun w => w.2.1.property)
  have hf : Continuous (fun w : Op (A × S) × Window S T => extend (P w.2.1.val 0) w.1) :=
    extend_cont hm continuous_fst
  apply continuous_matrix
  intro i j
  have hb : Continuous (fun w : Op (A × S) × Window S T =>
      block (extend (P w.2.1.val 0) w.1) i.1 j.1) := by
    apply continuous_matrix
    intro u v
    simp only [block,of_apply]
    fun_prop
  exact (continuous_apply_apply i.2 j.2).comp
    (((show Continuous fun w : Op (A × S) × Window S T => w.2.2.val by fun_prop).mul hb).mul
      (by fun_prop : Continuous (fun w : Op (A × S) × Window S T => w.2.2.valᴴ)))

def admits (P : Propagator S) (T : ℝ) (G : Set (Op (A × S))) :=
  {ρ : Op (A × S) | ∃ t ∈ Icc (0:ℝ) T, ∃ U ∈ unitary (Op S), snapshot P ρ t U ∈ G}

theorem closed_admits (hP : Evolves (fun t => L t) P) (hT : 0 ≤ T)
    {G : Set (Op (A × S))} (hg : IsClosed G) : IsClosed (admits P T G) := by
  let : CompactSpace (Window S T) := window_compact S T
  let g (w : Op (A × S) × Window S T) := snapshot P w.1 w.2.1.val w.2.2.val
  have he : admits P T G = Prod.fst '' (g ⁻¹' G) := by
    ext ρ
    constructor
    · rintro ⟨t,ht,U,hu,h⟩
      exact ⟨(ρ,⟨t,ht⟩,⟨U,hu⟩),h,rfl⟩
    · rintro ⟨⟨ρ,⟨t,ht⟩,⟨U,hu⟩⟩,h,rfl⟩
      exact ⟨t,ht,U,hu,h⟩
  rw [he]
  exact isClosedMap_fst_of_compactSpace _ (hg.preimage (snapshot_cont hP hT))

end Barrier.Production

