import Barrier.FarAverage
noncomputable section
open Matrix TwoD TwoD.B Set MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier.Multi
open SquareTrace Schatten
set_option linter.unusedSectionVars false
variable {A B D : Type} [Fintype A] [Fintype B] [Fintype D]
  [DecidableEq A] [DecidableEq B] [DecidableEq D]
variable {ρ σ τ X Y T U V : Op A} {a b c u v s t p q r : ℝ}
variable {f g : ℝ → Op A}

open Block Propagation
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
variable {H η ξ : Alg d} {B₀ : Block.Circuit d} {m T₀ : ℝ}

open Thermal Thermal.Visible
open scoped ComplexConjugate
variable {I : Type} [Fintype I] {P Q R : Finset S} {z : ℂ}
variable {J K : I → Alg d} {W G L M N : Alg d}

theorem power_support (hx : Supported d P H) (z : ℂ) :
    Supported d P (mpow H z) := by
  apply flow_support
  apply support_iff_miss.mpr
  intro x hx' a b
  exact (support_iff_miss.mp hx x hx' a b).cfc_real Real.log

def petz (P : Finset S) (H : Alg d) (z : ℂ) :=
  mpow H (1-conj z) * mpow (averageOut P H) (conj z-1)

theorem petz_support (hh : Supported d Q H) (P : Finset S) (z : ℂ) :
    Supported d Q (petz P H z) :=
  support_prod (power_support hh _) (power_support (avg_inside _ hh) _)

theorem petz_normal (hh : H.PosDef) (P : Finset S) (t : ℝ) :
    averageOut P ((petz P H (edgePoint t))ᴴ*petz P H (edgePoint t)) = 1 := by
  have he : 1-conj (edgePoint t) = edgePoint t := by linear_combination -edge_conj t
  have he' : conj (edgePoint t)-1 = -edgePoint t := by linear_combination edge_conj t
  have hm := power_support (avg_support P H) (-edgePoint t)
  rw [petz,he,he',conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (mpow H (edgePoint t))ᴴ,
    mpow_gram hh,average_left (support_adj hm),average_right hm]
  have ha := avg_positive P hh
  let M := averageOut P H
  have hc : (mpow M (-edgePoint t))ᴴ * M = mpow M (edgePoint t) := by
    rw [mpow_adj,map_neg]
    calc
      _ = mpow M (-conj (edgePoint t)+1) := by rw [mpow_add,mpow_one ha]
      _ = _ := by rw [add_comm,← sub_eq_add_neg,he]
  rw [← Matrix.mul_assoc,hc,← mpow_add,add_neg_cancel,mpow,flow_zero]

theorem petz_adj (P : Finset S) (H : Alg d) (z : ℂ) :
    (petz P H z)ᴴ = mpow (averageOut P H) (z-1)*mpow H (1-z) := by
  simp only [petz,conjTranspose_mul,mpow_adj,map_sub,map_one,starRingEnd_self_apply]

end Barrier.Multi


