import Barrier.ResolutionMoment
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
open TwoD TwoD.B
namespace Barrier.Resolution
open Shell Shell.Plane Nested.Growth Wide Broad
open Thermal Thermal.Band Propagation
open Planar Schatten Visible
set_option linter.unusedSectionVars false
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S} {h : Interaction d}
variable {μ : Micro} {L : ℕ} {periodic : Bool} {loc : S → Point μ L}
variable {R P U : Finset S} {i j : Fin μ.D} {a b : Point μ L} {x y : S} {M N : Finset S} {r s t u k g w m n l : ℕ} {p : ℝ}


open Thermal.Band.PlanarScale
variable {V : Set (Point μ L)} {c C H : ℝ}

open Block
variable {F : Finset S} {ℓ : S → ℕ}

structure Prepared (μ : Micro) (H : ℝ) (w k : ℕ) : Prop where
  positive : 1 ≤ H
  size : amount μ * sizeRate μ ≤ H
  log : 1 ≤ Real.log H
  power : 1 < (k:ℝ)
  ready : ∀ {S : Type} [Fintype S] [DecidableEq S] (R : Finset S),
    (R.card:ℝ) ≤ amount μ * H^μ.D → Nested.Ready μ R w k

theorem prepared (hC : threshold μ ≤ C) (hc : Nested.Growth.width μ μ.D ≤ c) :
    ∀ᶠ H : ℝ in atTop, let w := Plane.width c H
      Prepared μ H w (multiple μ C w) := by
  filter_upwards [Nested.Growth.ready μ μ.D (amount μ) (ceiling μ C) (ceiling_pos hC).le hc,
    width_limits μ ((Nested.Growth.width_pos _ _).trans_le hc),
    eventually_ge_atTop (1:ℝ),eventually_ge_atTop (amount μ * sizeRate μ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1)] with H hr hw hh hs hl
  intro w
  have hz : 1 ≤ (w:ℝ) := μ.range_ge.trans hw.1
  obtain ⟨hp,hu⟩ := bounds hC hz
  obtain ⟨ha,hb⟩ := moments hz hp
  exact ⟨hh,hs,hl,(patch_conditions μ hz ha).1,hr _ ha hb hu⟩

theorem Prepared.isolated (q : Prepared μ H w k)
    (hh : Physical μ L periodic loc h R) (hl : Lipschitz periodic loc R ℓ)
    (hn : (F.card:ℝ) ≤ amount μ * H^μ.D) (hf : F ⊆ R)
    (hp : below R ℓ 0 ⊆ F) :
    TestBound (below R ℓ 0) (below R ℓ (steps μ k H * (100*w))) F
      (boltz (1/(2*k)) (centered h μ.β F)) k (Real.exp 18) := by
  apply Induced.lift_test q.power hp
  intro X hx
  have hd := Induced.local_bounds hh hf
  have ha := physical_all hd
  have hl' : Lipschitz periodic (fun x : ↥F => loc x.val) Finset.univ
      (fun x : ↥F => ℓ x.val) := fun x _ y _ => hl _ (hf x.property) _ (hf y.property)
  have hn' : ((Finset.univ : Finset ↥F).card:ℝ) ≤ amount μ * H^μ.D := by simpa using hn
  have ht := q.ready _ hn'
  rw [← Induced.part_below hf,← Induced.part_below hf]
  exact Nested.level_test ha (Nested.block_card hd) hl' ht (j := steps μ k H)
    (Finset.Subset.refl _) hx (pow_pos (zero_lt_one.trans_le q.positive) (μ.D+1))
    (large_enough ha q.positive q.size hn' (by exact_mod_cast q.power)) (steps_ok μ q.power q.log)

end Barrier.Resolution


