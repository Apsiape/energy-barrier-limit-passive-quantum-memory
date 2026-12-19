import Barrier.ShellLoss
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




variable {A₀ B₀ G₀ : ℝ → Alg d} {C D : ℝ}

variable {K K' : Alg d}

variable {z z' : Point μ L} {Y : Alg d} {u s : ℝ}

variable {A₁ B₁ G₁ : ℝ → Alg d} {C₁ D₁ q₁ q₂ p E F : ℝ}

variable {n : ℕ}

variable {g₀ : Interaction d} {H' : Alg d}

namespace Visible
variable {B : Layout} {M₀ : Alg d} {Z₀ : Finset S} {c u₀ : ℝ}

variable {G G' A A' : ℝ → Op ι} {pos : Bool} {I : Finset S}

variable {Φ : Alg d →L[ℂ] Alg d}

/-- The changed terms are inside the band, at least j from the weight
and at least j from the complement of the designated neighborhood I. -/
structure WaveCut (B : Layout) (periodic : Bool) (loc : S → Point μ L) (Z₀ I U : Finset S)
    (j : ℝ) (h : Interaction d) (K' : Alg d) (V : τ → Alg d) (T : τ → Finset S)
    (root : τ → Point μ L) : Prop where
  localList : Physical μ L periodic loc h Z₀
  herm : K'.IsHermitian
  difference : μ.β • energy h - K' = ∑ i, V i
  input : ∀ i, T i ⊆ Z₀ ∧ (T i).Nonempty ∧ (T i).card ≤ (uniformBounds μ).m₀ ∧
    Supported d (T i) (V i) ∧ T i ⊆ Planar.radius periodic loc (root i) B.e
  clear : ∀ i (n : ℕ), (n:ℝ) < j →
    balls periodic loc Z₀ (T i) n ⊆ I ∧ Disjoint U (balls periodic loc Z₀ (T i) n)

def wavePrice (B : Layout) (μ : Micro) (j t : ℝ) (V : τ → Alg d) :=
  fluctuation B μ j t * ∑ i, ‖V i‖

theorem wavePrice_nonneg (B : Layout) (μ : Micro) (j t : ℝ) (V : τ → Alg d) :
    0 ≤ wavePrice B μ j t V :=
  mul_nonneg (fluctuation_nonneg _ _ _ _) (Finset.sum_nonneg fun _ _ => norm_nonneg _)

theorem WaveCut.generator (hc : WaveCut B periodic loc Z₀ I U j h K' V T root)
    (hu : |u| ≤ |t|)
    (h₀ : ∀ i (n : ℕ), (n:ℝ) < j → ∀ Y, Supported d (balls periodic loc Z₀ (T i) n) Y → Φ Y = Y)
    (h₁ : ∀ i (n : ℕ), ∀ Y, Supported d (balls periodic loc Z₀ (T i) n) Y →
      ‖Φ Y‖ ≤ (perRoot B μ B.e+1)*Real.exp (B.lossF μ*n)*‖Y‖) :
    ‖Φ (drive (μ.β • energy h) K' u) - drive (μ.β • energy h) K' u‖ ≤ wavePrice B μ j t V := by
  let W := fun i => LightCone.evolve (μ.β • energy h) (V i) (-u)
  have he : drive (μ.β • energy h) K' u = (-Complex.I) • (∑ i, W i) := by
    simp only [drive,W,LightCone.evolve,hc.difference,Matrix.mul_sum,Matrix.sum_mul]
  rw [he,map_smul,← smul_sub,norm_smul,norm_neg,Complex.norm_I,one_mul,map_sum,
    ← Finset.sum_sub_distrib,wavePrice,Finset.mul_sum]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  obtain ⟨hp,hn,hcard,hx,_⟩ := hc.input i
  exact local_cost_change hc.localList hp hn hcard hx (by rw [abs_neg]; exact hu) (h₀ i) (h₁ i)

theorem WaveCut.conjugated (hc : WaveCut B periodic loc Z₀ I U j h K' V T root)
    (hb : OnBand B periodic loc Z₀ u₀ H) (hh : Supported d U H) (positive : Bool)
    (hu : |u| ≤ |t|) :
    ‖twist H positive (drive (μ.β • energy h) K' u) - drive (μ.β • energy h) K' u‖ ≤
      wavePrice B μ j t V := by
  apply hc.generator (Φ := twistMap H positive) hu
  · exact fun i n hn Y hy => twist_outside hh hy (hc.clear i n hn).2 positive
  intro i n Y hy
  have hi := (hc.input i).2.2.2.2
  have he := hb.local_twist (support_mono hy Finset.inter_subset_right)
    (support_mono hy (grow_radius hi n)) positive
  rw [perRoot_step] at he
  apply he.trans
  gcongr
  linarith

theorem WaveCut.truncated (hc : WaveCut B periodic loc Z₀ I U j h K' V T root) (hu : |u| ≤ |t|) :
    ‖averageOut Iᶜ (drive (μ.β • energy h) K' u) - drive (μ.β • energy h) K' u‖ ≤
      wavePrice B μ j t V := by
  apply hc.generator (Φ := averageMap d Iᶜ) hu
  · intro i n hn Y hy
    exact avg_fixed (by rw [compl_compl]; exact support_mono hy (hc.clear i n hn).1)
  intro i n Y _
  apply (avg_norm _ _).trans
  apply le_mul_of_one_le_left (norm_nonneg _)
  have hl := lossF_nonneg B μ
  exact one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left (perRoot_nonneg _ _ _))
    (Real.one_le_exp (by positivity))

end Visible
end Barrier.Thermal

