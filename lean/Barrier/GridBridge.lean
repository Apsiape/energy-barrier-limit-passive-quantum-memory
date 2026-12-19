import Barrier.GridLabels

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




open Shell Shell.Register Barrier.Assembly.Joined
variable {Ω J : Type} [Fintype Ω] [DecidableEq Ω] [Fintype J] [DecidableEq J]
  {d : Sites Ω} {m : Sites J} {U V : Finset Ω} {σ : Op (Config d × Config m)}

theorem live_charge (hσ : State σ) (D : Finset Ω) (hs : U ⊆ V)
    (Q : POVM S) {ρ : Op (Live (X × P) R S W T F)} (hρ : State ρ) (t : ℝ)
    (a : Register d U X) (b : Register d (gap U V) (RingRecord.Buffer P R S W T))
    (c : Register d Vᶜ F) (k : X × RingRecord.Buffer P R S W T × F ≃ Config d)
    (hk : ∀ u, k (a.read u,b.read u,c.read u) = u)
    (he : (dropR σ).submatrix k k = RingRecord.live (vector ρ t)) :
    liveLoss (jointProfile hσ) (left J Dᶜ) (left J D) (left J U) (left J V) ≤
      RingRecord.cost Q (vector ρ t) := by
  rw [live_eq hσ D hs a b c k hk,he]
  exact only_live Q (vector_pure hρ t).1

end Assembly.Tap
end Barrier

