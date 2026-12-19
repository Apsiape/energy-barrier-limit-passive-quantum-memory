import Barrier.MultiPhase
noncomputable section
open Matrix TwoD TwoD.B Set MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier.Multi
open SquareTrace Schatten
set_option linter.unusedSectionVars false
variable {A B D : Type} [Fintype A] [Fintype B] [Fintype D]
  [DecidableEq A] [DecidableEq B] [DecidableEq D]
variable {ρ σ τ X Y T U V : Op A} {a b c u v s t p q r : ℝ}
variable {f g : ℝ → Op A}

open Block Propagation
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
variable {H η ξ : Alg d} {B₀ : Block.Circuit d} {m T₀ : ℝ}

def gapPath (B : Block.Circuit d) (s : ℝ) := B.gap s ∘ Circuit.point s

def gapCost (s m t b r : ℝ) :=
  (2*b*r)^2 + t*((2*b*r)^2+(2*|s| *(m*(2*b*r)+2*b))^2)

theorem gap_control (h : State η) (hh : B₀.full.IsHermitian) (hm : ‖B₀.full‖ ≤ m)
    (hr : 0 ≤ r) (hc : 0 ≤ c) (ht : a ≤ b)
    (he : ∀ v ∈ Icc a b, Circuit.Close B₀.back (Circuit.point s v) c r) :
    Controls η (gapPath B₀ s) a b (gapCost s m (b-a) c r) := by
  obtain ⟨hd,hg⟩ := smooth_line (f := B₀.gap s)
    (fun z => (B₀.gap_deriv _ z).differentiableAt) s
  refine control (u := 2*c*r) (v := 2*|s| *(m*(2*c*r)+2*c)) h hd hg ht ?_
  intro v hv
  obtain ⟨h₁,h₂⟩ := Circuit.segment hh (he v hv)
  exact ⟨h₁,h₂.trans (by gcongr)⟩

def translateCost (s m t : ℝ) := 1+t*(1+(2*|s| *m)^2)

theorem path_control (h : State η) (hh : H.IsHermitian) (hm : ‖H‖ ≤ m) (ht : a ≤ b) :
    Controls η (phase H s) a b (translateCost s m (b-a)) := by
  have := sub_nonneg.mpr ht
  apply (phase_control h hh s ht).mono
  unfold translateCost
  gcongr

theorem gapPath_eq (B : Block.Circuit d) (s v : ℝ) :
    gapPath B s v = B.relative s (Circuit.point s v) - phase B.full s v := by
  rw [phase_eq]
  rfl

theorem simultaneous (h : State η) (hξ : State ξ) (hh : B₀.full.IsHermitian)
    (hm : ‖B₀.full‖ ≤ m) (hr : 0 ≤ r) (hc : 0 ≤ c) (ht : a ≤ b)
    (he : ∀ v ∈ Icc a b, Circuit.Close B₀.back (Circuit.point s v) c r)
    (hp : 0 < p) (hq : 0 < q)
    (hs : p*translateCost s m (b-a) + q*gapCost s m (b-a) c r ≤ u) (hu : u ≤ 1/2) :
    ∃ T, Cover ξ T u ∧ ∀ v ∈ Icc a b,
      sqr η (phase B₀.full s v) ≤ p⁻¹ • T ∧
      sqr η (B₀.relative s (Circuit.point s v)-phase B₀.full s v) ≤ q⁻¹ • T := by
  simpa only [gapPath_eq] using dominate hξ (path_control h hh hm ht)
    (gap_control h hh hm hr hc ht he) hp hq hs hu

end Barrier.Multi


