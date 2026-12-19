import Barrier.LocalizeF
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

def radial (periodic : Bool) (loc : S → Point μ L) (z : Point μ L) (q : ℝ) (X : Alg d) :=
  shellCost (Planar.radius periodic loc z) X q L

theorem radial_nonneg (periodic : Bool) (loc : S → Point μ L) (z : Point μ L)
    (q : ℝ) (X : Alg d) : 0 ≤ radial periodic loc z q X := shell_nonneg _ _ _ _

theorem radius_mono (periodic : Bool) (loc : S → Point μ L) (z : Point μ L) :
    Monotone (Planar.radius periodic loc z) := by
  intro i j hij x hx
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun k =>
    ((Finset.mem_filter.mp hx).2 k).trans hij⟩

theorem radius_full (periodic : Bool) (loc : S → Point μ L) (z : Point μ L) :
    Planar.radius periodic loc z L = Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro x
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun k => ?_⟩
  cases periodic <;> simp only [distAxis,cycleDist,Bool.false_eq_true,ite_false,ite_true] <;> omega

theorem radial_sum (periodic : Bool) (loc : S → Point μ L) (z : Point μ L) (X : Alg d) :
    ∑ n ∈ Finset.range (L+1), shell (Planar.radius periodic loc z) X n = X := by
  rw [shell_sum,truncate,radius_full,Finset.compl_univ,avg_empty]

theorem shell_sum_cost {α : Type} (I : Finset α) (W : α → Alg d)
    (Z : ℕ → Finset S) (q : ℝ) (m : ℕ) :
    shellCost Z (∑ i ∈ I, W i) q m ≤ ∑ i ∈ I, shellCost Z (W i) q m := by
  unfold shellCost
  rw [Finset.sum_comm (s := I)]
  apply Finset.sum_le_sum
  intro n _
  simp only [← shell_apply,map_sum,← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Real.exp_pos _).le

theorem shell_at (hz : Monotone Z) (hx : Supported d (Z e) X) {n : ℕ} (hn : e < n) :
    shell Z X n = 0 := by
  cases n with
  | zero => omega
  | succ n =>
    have ht (j : ℕ) (hj : e ≤ j) : truncate Z j X = X :=
      avg_fixed (by rw [compl_compl]; exact support_mono hx (hz hj))
    exact sub_eq_zero.mpr ((ht _ hn.le).trans (ht n (by omega)).symm)

theorem atom_bound (hz : Monotone Z) (hx : Supported d (Z e) X) (hq : 0 ≤ q) (m : ℕ) :
    shellCost Z X q m ≤ 4*Real.exp ((q+1)*e)*‖X‖ := by
  have he (n : ℕ) : Real.exp (q*n)*‖shell Z X n‖ ≤
      (2*Real.exp ((q+1)*e)*‖X‖) * Real.exp (-(n:ℝ)) := by
    by_cases hn : e < n
    · rw [shell_at hz hx hn,norm_zero,mul_zero]
      positivity
    have hl : (n:ℝ) ≤ e := Nat.cast_le.mpr (le_of_not_gt hn)
    apply (mul_le_mul_of_nonneg_left (shell_norm Z X n) (Real.exp_pos _).le).trans
    rw [mul_right_comm _ ‖X‖,mul_assoc 2 (Real.exp _),← Real.exp_add,
      ← mul_assoc,mul_comm (Real.exp _) 2]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    rw [Real.exp_le_exp]
    nlinarith
  refine (Finset.sum_le_sum (s := Finset.range (m+1)) (fun n _ => he n)).trans ?_
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (sum_decay _) (by positivity)).trans_eq (by ring)

theorem radial_atom (hx : Supported d (Planar.radius periodic loc z e) X) (hq : 0 ≤ q) :
    radial periodic loc z q X ≤ 4*Real.exp ((q+1)*e)*‖X‖ :=
  atom_bound (radius_mono _ _ _) hx hq _

theorem radial_le {α : Type} {I : Finset α} {W : α → Alg d}
    (h : ∑ i ∈ I, W i = X) (q : ℝ) (periodic : Bool) (loc : S → Point μ L) (z : Point μ L) :
    radial periodic loc z q X ≤ ∑ i ∈ I, radial periodic loc z q (W i) := by
  rw [← h]
  exact shell_sum_cost _ _ _ _ _

theorem radial_norm (periodic : Bool) (loc : S → Point μ L) (z : Point μ L)
    (hq : 0 ≤ q) (X : Alg d) : ‖X‖ ≤ radial periodic loc z q X := by
  conv_lhs => rw [← radial_sum periodic loc z X]
  apply (norm_sum_le _ _).trans
  refine Finset.sum_le_sum fun n _ => le_mul_of_one_le_left (norm_nonneg _)
    (Real.one_le_exp (by positivity))

end Barrier.Thermal

