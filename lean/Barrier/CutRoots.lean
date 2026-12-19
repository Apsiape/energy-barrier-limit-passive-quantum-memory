import Barrier.RootPrices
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

structure CutRoots (periodic : Bool) (loc : S → Point μ L) (R : Finset S)
    (N w M e m : ℕ) (J : ℝ) (V : τ → Alg d) (T : τ → Finset S) : Prop where
  norm : ∀ i, ‖V i‖ ≤ J
  axes : ∃ (root : τ → Point μ L) (lines : Finset (Bool × Fin L)),
    Multiplicity root M ∧ NearAxes periodic root lines w ∧ lines.card ≤ N ∧
    ∀ i, (T i).Nonempty ∧ (T i).card ≤ m ∧ T i ⊆ R ∧
      T i ⊆ Planar.radius periodic loc (root i) e ∧ Supported d (T i) (V i)

def rootCost (μ : Micro) (e m : ℕ) (J y q : ℝ) :=
  Real.exp (q*e) * (sitePrice μ m q y * J)

theorem rootCost_nonneg (μ : Micro) (e m : ℕ) (hJ : 0 ≤ J) (y q : ℝ) :
    0 ≤ rootCost μ e m J y q :=
  mul_nonneg (Real.exp_pos _).le (mul_nonneg (sitePrice_nonneg _ _ _ _) hJ)

def weightRate (Q : ℝ) := 3*(2*Q+1)

theorem weightRate_nonneg (hQ : 0 ≤ Q) : 0 ≤ weightRate Q := by
  unfold weightRate
  positivity

theorem cut_segment (hh : Physical μ L periodic loc h R)
    (hr : CutRoots periodic loc R N w M e m J V T) (hy : |y| ≤ 1/2) (hQ : 0 ≤ Q) :
    SegmentList periodic loc N w M (rootCost μ e m J y 0)
      (rootCost μ e m J y (weightRate Q)) Q
      (cutIntegral y (μ.β • energy h) (∑ i, V i)) := by
  obtain ⟨root,lines,hm,hl,hn,hs⟩ := hr.axes
  have hne i := (hs i).1
  have hcard i := (hs i).2.1
  have hp i := (hs i).2.2.1
  have hball i := (hs i).2.2.2.1
  have hx i := (hs i).2.2.2.2
  let Z := fun i => balls periodic loc R (T i)
  let Y := fun i => cutIntegral y (μ.β • energy h) (V i)
  let A := fun i (j : Fin (L+1)) => shell (Z i) (Y i) j.val
  have he (i : τ) := cut_expansion hh (hp i) (hne i) (hx i) hy
  have hu (i : τ) (q : ℝ) (hq : 0 ≤ q) :
      ∑ j : Fin (L+1), Real.exp (q*(e+j.val:ℝ)) * ‖A i j‖ ≤ rootCost μ e m J y q := by
    calc
      _ = Real.exp (q*e) * shellCost (Z i) (Y i) q L := by
        rw [shellCost,← Fin.sum_univ_eq_sum_range,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [mul_add,Real.exp_add,mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left ((he i).2.2 q hq |>.trans
        (mul_le_mul (price_le (hcard i) _ _ _) (hr.norm i)
          (norm_nonneg _) (sitePrice_nonneg _ _ _ _))) (Real.exp_pos _).le
  refine ⟨τ,Fin (L+1),inferInstance,inferInstance,root,lines,A,fun _ j => e+j.val,
    ?_,hm,hl,hn,?_,?_,?_⟩
  · rw [cut_sum (energy_herm _ _) V hy]
    apply Finset.sum_congr rfl
    intro i _
    exact (he i).2.1.symm.trans (Fin.sum_univ_eq_sum_range
      (fun n => shell (Z i) (Y i) n) (L+1)).symm
  · intro i j
    exact Planar.supported_mono (grow_radius (hball i) _) ((he i).1 j.val)
  · intro i
    simpa only [zero_mul,Real.exp_zero,one_mul] using hu i 0 le_rfl
  intro i
  refine le_trans (le_of_eq (Finset.sum_congr rfl ?_)) (hu i _ (weightRate_nonneg hQ))
  intro j _
  rw [Nat.cast_add,weightRate]
  ring_nf

end Barrier.Thermal

