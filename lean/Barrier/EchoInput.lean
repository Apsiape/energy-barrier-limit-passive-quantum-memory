import Barrier.UniformContour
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

def inputPrice (μ : Micro) (e : ℕ) (q : ℝ) :=
  4*Real.exp ((q+1)*e)*sitePrice μ (uniformBounds μ).m₀ (q+1) (1/2) + kickPrice e q

def inputDiff (μ : Micro) (e : ℕ) (q : ℝ) :=
  4*Real.exp ((q+1)*e)*siteDiff μ (uniformBounds μ).m₀ (q+1) (1/2) + 2*kickPrice e q

theorem inputPrice_nonneg (μ : Micro) (e : ℕ) (q : ℝ) : 0 ≤ inputPrice μ e q :=
  add_nonneg (mul_nonneg (by positivity) (sitePrice_nonneg _ _ _ _)) (by unfold kickPrice; positivity)

theorem inputDiff_nonneg (μ : Micro) (e : ℕ) (q : ℝ) : 0 ≤ inputDiff μ e q := by
  unfold inputDiff siteDiff diffPrice kickPrice
  positivity

def inputA (H : Op ι) (s : ℝ) (X : Op ι) := cutIntegral 0 H (kick H s X)

theorem input_bound (hh : Physical μ L periodic loc h R)
    (hp : P ⊆ R) (hne : P.Nonempty) (hb : P ⊆ Planar.radius periodic loc z e)
    (hc : P.card ≤ (uniformBounds μ).m₀) (hx : Supported d P X)
    (ht : s ∈ Set.Icc (0:ℝ) (1/2)) (hs : s ≤ smallTime μ q) (hq : 0 ≤ q) :
    radial periodic loc z q (inputA (μ.β • energy h) s X) ≤ inputPrice μ e q * ‖X‖ := by
  have hy : |s| ≤ 1/2 := by rw [abs_of_nonneg ht.1]; exact ht.2
  obtain ⟨ha,he,hu⟩ := cut_expansion hh hp hne hx hy
  rw [inputA,shifted_cut (energy_herm _ _) X hy,inputPrice,add_mul]
  apply (shell_sub_cost _ _ _ _ _).trans
  refine add_le_add ?_ (radial_pulse hh hp hb hc hx ⟨ht.1,by linarith [ht.2]⟩ hs hq)
  apply (radial_from_balls hb ha he hq).trans
  rw [mul_assoc _ (sitePrice _ _ _ _)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (hu _ (by positivity)).trans (mul_le_mul_of_nonneg_right
    ((local_half hy _ _ _).trans (price_le hc _ _ _)) (norm_nonneg _))

theorem input_difference (hh : Physical μ L periodic loc h R)
    (hg : Physical μ L periodic loc h' R) (he : agree h h' μ.β (region periodic loc P j ∩ R))
    (hp : P ⊆ R) (hne : P.Nonempty) (hb : P ⊆ Planar.radius periodic loc z e)
    (hc : P.card ≤ (uniformBounds μ).m₀) (hx : Supported d P X)
    (ht : s ∈ Set.Icc (0:ℝ) (1/2)) (hs : s ≤ smallTime μ q) (hq : 0 ≤ q) (hj : 0 ≤ j) :
    radial periodic loc z q (inputA (μ.β • energy h) s X - inputA (μ.β • energy h') s X) ≤
      inputDiff μ e q * Real.exp (-q*j) * ‖X‖ := by
  have hy : |s| ≤ 1/2 := by rw [abs_of_nonneg ht.1]; exact ht.2
  obtain ⟨ha,he',hu⟩ := cut_difference hh hg hp hne he hx (show 0 ≤ q+1 by positivity) hj hy
  rw [inputA,inputA,shifted_cut (energy_herm _ _) X hy,shifted_cut (energy_herm _ _) X hy,
    sub_sub_sub_comm,inputDiff,add_mul,add_mul]
  apply (shell_sub_cost _ _ _ _ _).trans
  refine add_le_add ?_ (radial_pulse_diff hh hg he hp hb hc hx ⟨ht.1,by linarith [ht.2]⟩ hs hq)
  apply (radial_from_balls hb ha he' hq).trans
  rw [mul_assoc _ (Real.exp (-q*j)),mul_assoc _ (siteDiff _ _ _ _),← mul_assoc (siteDiff _ _ _ _)]
  apply mul_le_mul_of_nonneg_left (hu.trans _) (by positivity)
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact mul_le_mul ((diff_half hy _ _ _).trans (diff_le hc _ _ _))
    (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le (by unfold siteDiff diffPrice; positivity)

end Barrier.Thermal

