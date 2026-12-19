import Barrier.CarryBound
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

def errorCost (μ : Micro) (N w M e m : ℕ) (J C D q y j : ℝ) :=
  amp N w M e C D * (siteDiff μ m q y * Real.exp (-q*j) * J)

theorem amp_nonneg (N w M e : ℕ) (C D : ℝ) : 0 ≤ amp N w M e C D := by
  unfold amp
  positivity

theorem errorCost_nonneg (μ : Micro) (N w M e m : ℕ) (hJ : 0 ≤ J) (C D q y j : ℝ) :
    0 ≤ errorCost μ N w M e m J C D q y j := by
  unfold errorCost siteDiff diffPrice amp
  positivity

theorem Path.carry_cut (hD : μ.D = 2) (ha : Path G₀ A₀ B₀)
    (hc : 0 ≤ C) (hd : 0 ≤ D)
    (hg : UsesSegments periodic loc N w M C D 0 G₀)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (hq : loss N w M C ≤ q)
    (hh : Physical μ L periodic loc h R) (hh' : Physical μ L periodic loc h' R)
    (hr : CutRoots periodic loc R N w M e m J V T) (hy : |y| ≤ 1/2)
    (hj : 0 ≤ j) (he : ∀ i, agree h h' μ.β (region periodic loc (T i) j ∩ R)) :
    ‖carry A₀ B₀ t 1 (cutIntegral y (μ.β • energy h) (∑ i, V i) -
      cutIntegral y (μ.β • energy h') (∑ i, V i))‖ ≤
      Fintype.card τ * errorCost μ N w M e m J C D q y j := by
  obtain ⟨root,_,_,_,_,hs⟩ := hr.axes
  have hn : 0 ≤ q := le_trans (mul_nonneg (by norm_num : (0:ℝ) ≤ 24)
    (loadBound_nonneg N w M hc)) hq
  rw [cut_sum (energy_herm _ _) V hy,cut_sum (energy_herm _ _) V hy,
    ← Finset.sum_sub_distrib,carry_sum]
  apply (norm_sum_le _ _).trans
  apply le_trans (b := ∑ _ : τ, errorCost μ N w M e m J C D q y j)
  · refine Finset.sum_le_sum fun i _ => ?_
    obtain ⟨hne,hcard,hp,hb,hx⟩ := hs i
    obtain ⟨hs',he',hc'⟩ := cut_difference hh hh' hp hne (he i) hx hn hj hy
    apply (ha.shell_bound hD hc hd hg (grow_radius hb) hs' he' ht ⟨ht.2,le_rfl⟩ hq).trans
    refine mul_le_mul_of_nonneg_left (hc'.trans ?_) (amp_nonneg _ _ _ _ _ _)
    exact mul_le_mul (mul_le_mul_of_nonneg_right (diff_le hcard _ _ _) (Real.exp_pos _).le)
      (hr.norm i) (norm_nonneg _) (by unfold siteDiff diffPrice; positivity)
  simp

def Across (periodic : Bool) (loc : S → Point μ L) (R : Finset S)
    (T : τ → Finset S) (j : ℝ) (K K' Y : Alg d) :=
  ∀ u ∈ Set.Icc (0:ℝ) 1, ∃ h h' : Interaction d, Physical μ L periodic loc h R ∧
    Physical μ L periodic loc h' R ∧ K + u • Y = μ.β • energy h ∧
    K' + u • Y = μ.β • energy h' ∧
    ∀ i, agree h' h μ.β (region periodic loc (T i) j ∩ R)

def lowB (μ : Micro) (e m : ℕ) (J : ℝ) := rootCost μ e m J (1/2) 0

def highB (μ : Micro) (N w M e m : ℕ) (J : ℝ) :=
  rootCost μ e m J (1/2) (weightRate (3*0+1+8*loadBound N w M (lowB μ e m J)))

theorem segments_B (hk : K.IsHermitian) (hv : (∑ i, V i).IsHermitian)
    (hr : CutRoots periodic loc R N w M e m J V T) (hJ : 0 ≤ J)
    (hl : Across periodic loc R T j K K' (∑ i, V i)) :
    UsesSegments periodic loc N w M (lowB μ e m J)
      (highB μ N w M e m J) 0 (-genB K (∑ i, V i)) := by
  intro u hu
  obtain ⟨h,_,hh,_,he,_⟩ := hl u hu
  refine ⟨_,Or.inl ?_,cut_segment hh hr (by norm_num : |(1/2:ℝ)| ≤ 1/2) ?_⟩
  · rw [Pi.neg_apply,genB,generator_B (segment_herm hk hv u),neg_neg,he]
  have hn := loadBound_nonneg N w M (rootCost_nonneg μ e m hJ (1/2) 0)
  unfold lowB
  positivity

end Barrier.Thermal

