import Barrier.ShiftedCut
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
open TwoD TwoD.B
namespace Barrier.Thermal
open LightCone
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

open Propagation
variable {h : Interaction d} {P U R : Finset S}
variable {b : Bounds} {r a t q j : ℝ}
variable {μ : Micro} {L : ℕ} {periodic : Bool} {loc : S → Point μ L}


open Schatten
variable {Z : ℕ → Finset S} {X : Alg d}


variable {m : ℕ} {ν : Measure ℝ} {f : ℝ → Alg d} {g : ℝ → ℝ}
variable {k : ℝ → ℂ} {H : Alg d}

variable {y v : ℝ} {h' : Interaction d}

open Planar SquareTrace
variable {τ : Type} [Fintype τ] {root : τ → Point μ L}
variable {N w M e : ℕ} {J Q : ℝ} {lines : Finset (Bool × Fin L)}
variable {T : τ → Finset S} {V : τ → Alg d}


variable {A B G A' B' G' : ℝ → Op ι}

variable {A₀ B₀ G₀ : ℝ → Alg d} {C D : ℝ}

variable {K K' : Alg d}

variable {z z' : Point μ L} {Y : Alg d} {u s : ℝ}

variable {A₁ B₁ G₁ : ℝ → Alg d} {C₁ D₁ q₁ q₂ p E F : ℝ}

variable {n : ℕ}

theorem radial_interval (hf : Continuous f) (hs : s ∈ Set.Icc (0:ℝ) 1)
    (hb : ∀ t ∈ Set.Icc (0:ℝ) s, radial periodic loc z q (f t) ≤ C) :
    radial periodic loc z q (∫ t in (0:ℝ)..s, f t) ≤ C := by
  have hc := (radial_nonneg _ _ _ _ _).trans (hb 0 ⟨le_rfl,hs.1⟩)
  let g := fun t => radial periodic loc z q (f t)
  have hg : Continuous g := (radial_cont periodic loc z q).comp hf
  have hi : IntegrableOn g (Set.Icc 0 s) volume := hg.integrableOn_Icc
  rw [intervalIntegral.integral_of_le hs.1]
  apply (integral_shell_bound (Z := Planar.radius periodic loc z) (m := L) (q := q)
    (hf.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self) (hi.mono_set Set.Ioc_subset_Icc_self) (fun _ => le_rfl)).trans
  apply le_trans (b := ∫ _ : ℝ in Set.Ioc (0:ℝ) s, C)
  · refine integral_mono_ae (hi.mono_set Set.Ioc_subset_Icc_self)
      (continuous_const.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact hb t ⟨ht.1.le,ht.2⟩
  rw [setIntegral_const,Real.volume_real_Ioc_of_le hs.1,sub_zero,smul_eq_mul]
  exact mul_le_of_le_one_left hc hs.2

theorem radial_pulse (hh : Physical μ L periodic loc h R)
    (hp : P ⊆ R) (hb : P ⊆ Planar.radius periodic loc z e)
    (hc : P.card ≤ (uniformBounds μ).m₀) (hx : Supported d P X)
    (ht : s ∈ Set.Icc (0:ℝ) 1) (hs : s ≤ smallTime μ q) (hq : 0 ≤ q) :
    radial periodic loc z q (realPulse (μ.β • energy h) X s) ≤ kickPrice e q * ‖X‖ := by
  exact radial_interval (kick_cont _ _) ht fun t hu => radial_kick hh hp hb hc hx
    (by rw [abs_of_nonneg hu.1]; exact hu.2.trans hs) hq

theorem radial_pulse_diff (hh : Physical μ L periodic loc h R)
    (hg : Physical μ L periodic loc h' R) (he : agree h h' μ.β (region periodic loc P j ∩ R))
    (hp : P ⊆ R) (hb : P ⊆ Planar.radius periodic loc z e)
    (hc : P.card ≤ (uniformBounds μ).m₀) (hx : Supported d P X)
    (ht : s ∈ Set.Icc (0:ℝ) 1) (hs : s ≤ smallTime μ q) (hq : 0 ≤ q) :
    radial periodic loc z q (realPulse (μ.β • energy h) X s - realPulse (μ.β • energy h') X s) ≤
      2*kickPrice e q * Real.exp (-q*j) * ‖X‖ := by
  have ha := kick_cont (μ.β • energy h) X
  have ha' := kick_cont (μ.β • energy h') X
  rw [realPulse,realPulse,← intervalIntegral.integral_sub (ha.intervalIntegrable _ _)
    (ha'.intervalIntegrable _ _)]
  exact radial_interval (ha.sub ha') ht fun t hu => radial_kick_diff hh hg he hp hb hc hx
    (by rw [abs_of_nonneg hu.1]; exact hu.2.trans hs) hq

end Barrier.Thermal

