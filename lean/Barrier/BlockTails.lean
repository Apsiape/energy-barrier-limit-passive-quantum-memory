import Barrier.BlockTurns
noncomputable section
open Matrix MeasureTheory Filter Topology NormedSpace
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
open TwoD TwoD.B
namespace Barrier.Block
open Propagation Schatten SquareTrace
set_option linter.unusedSectionVars false
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S} {h : Interaction d}
variable {P Q X F : Finset S} {A B T V : Alg d} {a : Bounds} {β u v c b r t : ℝ}
variable {φ : Alg d →L[ℂ] ℂ} {n k : ℕ}

variable {z : ℂ} {j : ℕ} {h' : Interaction d}

theorem Growth.tail (hφ : Growth a φ v c) (hv : 0 < v) (hc : 0 ≤ c)
    (hh : ActiveBound a β h) (hs : P.card ≤ a.m₀)
    (hx : Localizes P T) (hu : 0 ≤ u) (ht : ProductBound T u)
    (hz : ‖z‖*speed a*v ≤ 1/2) (j : ℕ) :
    ‖φ (cKick (β • energy h) z T) -
      ∑ n ∈ Finset.range j, φ (complexTerm (β • energy h) z T n)‖ ≤
      2 * ((1/2:ℝ)^j * (v*u*c)) := by
  have he := φ.hasSum (cKick_series (β • energy h) z T)
  have hg := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1/2:ℝ) < 1)).mul_right ((1/2:ℝ)^j * (v*u*c))
  have hp := speed_pos a
  have hl (n : ℕ) : ‖φ (complexTerm (β • energy h) z T (n+j))‖ ≤
      (1/2:ℝ)^n * ((1/2:ℝ)^j * (v*u*c)) := by
    apply (hφ.term hv hc hh (n+j) 0 (by simpa) hx hu ht z).trans
    simp only [show (n+j+0).choose 0 = 1 by simp, Nat.cast_one,one_mul,zero_add,pow_one]
    rw [← mul_assoc ((1/2:ℝ)^n),← pow_add]
    gcongr
  apply (((hasSum_nat_add_iff' j).mpr he).norm_le_of_bounded hg hl).trans_eq
  norm_num

theorem Growth.compare (hφ : Growth a φ v c) (hv : 0 < v) (hc : 0 ≤ c)
    (hh : ActiveBound a β h) (hg : ActiveBound a β h') (hs : P.card ≤ a.m₀)
    (hx : Localizes P T) (hu : 0 ≤ u) (ht : ProductBound T u)
    (hz : ‖z‖*speed a*v ≤ 1/2)
    (he : ∀ n < j, (ad (β • energy h) ^ n) T = (ad (β • energy h') ^ n) T) :
    ‖φ (cKick (β • energy h) z T - cKick (β • energy h') z T)‖ ≤
      4 * ((1/2:ℝ)^j * (v*u*c)) := by
  have ha' := hφ.tail hv hc hh hs hx hu ht hz j
  have hb' := hφ.tail hv hc hg hs hx hu ht hz j
  have hy : (∑ n ∈ Finset.range j, φ (complexTerm (β • energy h) z T n)) =
      ∑ n ∈ Finset.range j, φ (complexTerm (β • energy h') z T n) := by
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [complexTerm,complexTerm,he n (Finset.mem_range.mp hn)]
  rw [hy] at ha'
  rw [map_sub,← sub_sub_sub_cancel_right _ _
    (∑ n ∈ Finset.range j, φ (complexTerm (β • energy h') z T n))]
  exact (norm_sub_le _ _).trans ((add_le_add ha' hb').trans_eq (by ring))

end Barrier.Block


