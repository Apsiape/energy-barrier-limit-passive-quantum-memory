import Barrier.IdleTrace
noncomputable section
open Matrix TwoD TwoD.B Set MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier.Idle
open Multi
open SquareTrace Schatten
set_option linter.unusedSectionVars false
variable {A B D : Type} [Fintype A] [Fintype B] [Fintype D]
  [DecidableEq A] [DecidableEq B] [DecidableEq D]
variable {ρ σ τ X Y T U V : Op A} {a b c u v s t p q r : ℝ}
variable {f g : ℝ → Op A}

open Block Propagation
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
variable {H η ξ : Alg d} {B₀ : Block.Circuit d} {m : ℝ} {k : ℕ}

open Thermal Thermal.Visible
open scoped ComplexConjugate
variable {I : Type} [Fintype I] {P Q R : Finset S} {z : ℂ}
variable {J K : I → Alg d} {W G L M N : Alg d}

open Example
open Complex.HadamardThreeLines

def perturb (X : Op A) (t : ℝ) := X + t • (1:Op A)

theorem perturb_pd (hx : X.PosSemidef) (ht : 0 < t) : (perturb X t).PosDef :=
  PosDef.posSemidef_add hx (PosDef.one.smul ht)

theorem pp_perturb (hx : X.PosSemidef) (hp : 0 ≤ p) :
    Continuous (fun t => positivePower (perturb X t) p) := by
  have hc : Continuous (fun x : ℝ => x ^ p) := continuous_id.rpow_const fun _ => Or.inr hp
  exact Continuous.cfc_of_mem_nhdsSet (s := Set.univ) (fun x : ℝ => x ^ p) (by simp)
    (show Continuous (perturb X) by unfold perturb; fun_prop)
    (fun t => hx.isHermitian.add (isHermitian_one.smul
      (show IsSelfAdjoint t by simp [IsSelfAdjoint]))) hc.continuousOn

theorem form_cont (hη : η.PosSemidef) (hξ : ξ.PosSemidef) (W : Alg d)
    (hp : p ∈ Icc (0:ℝ) 1) :
    Continuous (fun t => form (perturb η t) (perturb ξ t) W p) := by
  apply (Nested.readingCLM (Config d)).continuous.comp
  exact (((pp_perturb hη hp.1).const_mul _).mul_const _).mul
    (pp_perturb hξ (sub_nonneg.mpr hp.2))

theorem avg_perturb (P : Finset S) (η : Alg d) (t : ℝ) :
    averageOut P (perturb η t) = perturb (averageOut P η) t := by
  have he : averageOut P (η + t • (1:Alg d)) = averageOut P η + averageOut P (t • 1) :=
    (averageMap d P).map_add _ _
  rw [perturb,he,avg_smul,avg_one,perturb]

theorem avg_psd (P : Finset S) (hη : η.PosSemidef) : (averageOut P η).PosSemidef := by
  have ht := avg_mono P hη.nonneg
  have hz : averageOut P (0:Alg d) = 0 := (averageMap d P).map_zero
  rw [hz] at ht
  exact ht.posSemidef

theorem idle_form (hη : η.PosSemidef) (hξ : ξ.PosSemidef) (hw : Supported d Pᶜ W)
    (hp : p ∈ Icc (0:ℝ) 1) :
    form η ξ W p ≤ form (averageOut P η) (averageOut P ξ) W p := by
  have hl := ((form_cont hη hξ W hp).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hr := ((form_cont (avg_psd P hη) (avg_psd P hξ) W hp).tendsto 0).mono_left
    (nhdsWithin_le_nhds (s := Ioi 0))
  simp only [perturb,zero_smul,add_zero] at hl hr
  apply le_of_tendsto_of_tendsto hl hr
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hu := faithful (perturb_pd hη ht) (perturb_pd hξ ht) hw hp
  rwa [avg_perturb,avg_perturb] at hu

end Barrier.Idle


