import Barrier.SnapshotPower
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
variable {d : Sites S} {p y : ℝ} {b : Bath} {F : Tests d}
  {M : ℝ → SuperC (Config d)} {R : Propagator (Config d)}

/-- The time and rotation estimate is only needed on faithful inputs. -/
theorem produce {H : Alg d} (hh : (β • H).IsHermitian)
    (hd : Dynamics b β H F M R) (ht : 0 ≤ T) (hp : 1 < p)
    (hs : ∀ ρ : Op (Config d × Config d), State ρ → ρ.PosDef →
      ∃ t ∈ Icc (0:ℝ) T, ∃ V : Rotations (β • H),
        jointTests p F (β • H) (extend (rotMap V) (extend (R t 0) ρ)) ≤ y) :
    Produced F (β • H) p y (R T 0) := by
  intro ρ hρ
  have hc (u) (hu : u ∈ Icc (0:ℝ) T) := hd.channels 0 u le_rfl hu.1
  have ha (σ : Op (Config d × Config d)) (h : State σ) (hg : σ.PosDef) :
      ∃ t ∈ Icc (0:ℝ) T, ∃ U ∈ unitary (Alg d),
        jointTests p F (β • H) (snapshot R σ t U) ≤ y := by
    obtain ⟨t,h₁,V,h₂⟩ := hs σ h hg
    obtain ⟨U,hu,he⟩ := closed_rotor hh V
    rw [show ⇑(rotMap V) = conjugate U from funext he] at h₂
    exact ⟨t,h₁,U,hu,h₂⟩
  obtain ⟨u,hu,U,hU,hy⟩ := from_faithful F (β • H) hd.evolves ht hc hp ha hρ.1
  exact ⟨_,snapshot_state hρ.1 (hc u hu) hU,hy,
    resume ρ (hd.channels u T hu.1 hu.2) (hd.compose 0 u T le_rfl hu.1 hu.2) hU⟩

end Barrier.Production

