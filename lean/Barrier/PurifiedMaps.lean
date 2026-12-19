import Barrier.Doubling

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


theorem purified_gram {ρ σ : Op A} {X Y : Matrix A I ℂ}
    (h : State ρ) (g : State σ) (hx : X * Xᴴ = ρ) (hy : Y * Yᴴ = σ) :
    purified ρ σ ≤ Real.sqrt (overlap (X-Y) (X-Y)) := by
  have hc := overlap_le h g hx hy
  rw [purified,overlap_sub_left,overlap_sub_right,overlap_sub_right,overlap_symm Y X,
    overlap_unit h hx,overlap_unit g hy]
  apply Real.sqrt_le_sqrt
  nlinarith [sq_nonneg (1 - fidelity ρ σ)]

theorem purified_relabel {ρ σ : Op A} (h : State ρ) (g : State σ) (e : B ≃ A) :
    purified (ρ.submatrix e e) (σ.submatrix e e) ≤ purified ρ σ := by
  have hh := purified_channel h g (Example.changeBasis e.symm)
  rwa [Example.changeBasis_act,Example.changeBasis_act,Equiv.symm_symm] at hh

theorem purified_dropL {ρ σ : Op (A × B)} (h : State ρ) (g : State σ) :
    purified (dropL ρ) (dropL σ) ≤ purified ρ σ := by
  obtain ⟨F,hF⟩ := discard_left A B
  rw [← hF,← hF]
  exact purified_channel h g F

theorem purified_dropR {ρ σ : Op (A × B)} (h : State ρ) (g : State σ) :
    purified (dropR ρ) (dropR σ) ≤ purified ρ σ :=
  (purified_dropL h.swapped g.swapped).trans (purified_relabel h g (Equiv.prodComm B A))

theorem purified_trim {ρ σ : Op ((A × S) × B)} (h : State ρ) (g : State σ) :
    purified (ends (regroup ρ)) (ends (regroup σ)) ≤ purified ρ σ := by
  let e : S × A × B ≃ (A × S) × B :=
    ⟨fun x => ((x.2.1,x.1),x.2.2),fun x => (x.1.2,x.1.1,x.2),fun _ => rfl,fun _ => rfl⟩
  exact (purified_dropL (h.relabel e) (g.relabel e)).trans (purified_relabel h g e)

theorem addFactor_act (F : Channel A C) (ρ : Op (A × B)) :
    (addFactor F B).act ρ = liftLeft F ρ := by
  ext i j
  rw [liftLeft_apply]
  simp [Channel.act,addFactor,Matrix.sum_apply,Matrix.mul_apply,Fintype.sum_prod_type,
    one_apply,ite_mul,mul_ite,apply_ite (starRingEnd ℂ)]
  rfl

theorem purified_liftLeft {ρ σ : Op (A × B)} (h : State ρ) (g : State σ) (F : Channel A C) :
    purified (liftLeft F ρ) (liftLeft F σ) ≤ purified ρ σ := by
  rw [← addFactor_act,← addFactor_act]
  exact purified_channel h g _

theorem purified_tendsto {α : Type} {l : Filter α} {ρ : Op A} (h : State ρ)
    {f : α → Op A} (hf : Tendsto f l (𝓝 ρ)) (hs : ∀ᶠ x in l, State (f x)) :
    Tendsto (fun x => purified ρ (f x)) l (𝓝 0) := by
  have hv : Continuous (variation ρ) :=
    (continuous_traceNorm.comp (continuous_const.sub continuous_id)).div_const _
  have hr : Continuous (radius ρ) := (hv.mul (continuous_const.sub hv)).sqrt
  have ht := hr.continuousAt.tendsto.comp hf
  rw [show radius ρ ρ = 0 by simp [radius,variation_self]] at ht
  exact squeeze_zero' (Eventually.of_forall fun _ => Real.sqrt_nonneg _)
    (hs.mono fun x hx => purified_le_variation_bound h hx) ht

end Barrier

