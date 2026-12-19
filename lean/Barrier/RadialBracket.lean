import Barrier.RadialCarry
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

def Separated (periodic : Bool) (z z' : Point μ L) (j : ℝ) :=
  ∃ i, j ≤ (distAxis periodic (z i) (z' i) : ℝ)

theorem sep_disjoint (h : Separated periodic z z' j) (loc : S → Point μ L)
    (he : (e:ℝ) + m < j) :
    Disjoint (Planar.radius periodic loc z e) (Planar.radius periodic loc z' m) := by
  obtain ⟨i,hi⟩ := h
  refine Finset.disjoint_left.mpr fun x hx hy => ?_
  have h₁ := (Finset.mem_filter.mp hx).2 i
  have h₂ := (Finset.mem_filter.mp hy).2 i
  have h₃ : distAxis periodic (z i) (loc x i) = distAxis periodic (loc x i) (z i) := by
    cases periodic <;> simp only [distAxis,cycleDist,Bool.false_eq_true,ite_false,ite_true] <;> omega
  have h₄ : distAxis periodic (z i) (z' i) ≤ e + m :=
    (axis_tri periodic _ (loc x i) _).trans (by omega)
  exact (not_lt.mpr (hi.trans (by exact_mod_cast h₄))) he

theorem bracket_ball (h : Separated periodic z z' j) (hq : 0 ≤ q)
    (hx : Supported d (Planar.radius periodic loc z e) X)
    (hy : Supported d (Planar.radius periodic loc z' m) Y) :
    ‖bracket X Y‖ ≤ 2*Real.exp (-q*j)*(Real.exp (q*e)*‖X‖)*(Real.exp (q*m)*‖Y‖) := by
  by_cases hs : (e:ℝ)+m < j
  · obtain ⟨A,rfl⟩ := hx
    obtain ⟨B,rfl⟩ := hy
    rw [bracket,(local_commute (embed_local _ A) (sep_disjoint h loc hs) B).eq,
      sub_self,norm_zero]
    positivity
  apply (bracket_norm _ _).trans
  have h₁ : 1 ≤ Real.exp (-q*j)*Real.exp (q*e)*Real.exp (q*m) := by
    rw [← Real.exp_add,← Real.exp_add]
    apply Real.one_le_exp
    nlinarith
  apply (le_mul_of_one_le_left (by positivity : 0 ≤ 2*‖X‖*‖Y‖) h₁).trans_eq
  ring

theorem radial_bracket (h : Separated periodic z z' j) (hq : 0 ≤ q)
    (loc : S → Point μ L) (X Y : Alg d) :
    ‖bracket X Y‖ ≤ 2*Real.exp (-q*j)*radial periodic loc z q X*radial periodic loc z' q Y := by
  let Z := Planar.radius periodic loc z
  let W := Planar.radius periodic loc z'
  have he : bracket X Y = ∑ n ∈ Finset.range (L+1), ∑ m ∈ Finset.range (L+1),
      bracket (shell Z X n) (shell W Y m) := by
    conv_lhs => rw [← radial_sum periodic loc z X,← radial_sum periodic loc z' Y]
    simp only [bracket,Z,W,Finset.sum_sub_distrib,← Matrix.mul_sum,← Matrix.sum_mul]
  rw [he,radial,radial,shellCost,shellCost,Finset.mul_sum (a := 2*Real.exp (-q*j)),Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  refine Finset.sum_le_sum fun n _ => ?_
  rw [Finset.mul_sum]
  apply (norm_sum_le _ _).trans
  exact Finset.sum_le_sum fun m _ => bracket_ball h hq
    (shell_supported (radius_mono _ loc _) X n) (shell_supported (radius_mono _ loc _) Y m)

end Barrier.Thermal

