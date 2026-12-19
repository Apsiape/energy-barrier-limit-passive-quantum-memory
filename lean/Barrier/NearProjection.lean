import Barrier.FarFinal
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

open Example
variable {A₁ A₂ F D₁ : Alg d}

theorem trace_order (he : X ≤ Y) : (trace X).re ≤ (trace Y).re := by
  have h := (Complex.nonneg_iff.mp (sub_nonneg.mpr he).posSemidef.trace_nonneg).1
  rwa [trace_sub,Complex.sub_re,sub_nonneg] at h

theorem fit (hh : H.PosSemidef) (hx : Supported d Pᶜ L)
    (he : averageOut P (H*W) = averageOut P H * L) :
    sqr (averageOut P H) L ≤ averageOut P (sqr H W) := by
  have he' : averageOut P (Wᴴ*H) = Lᴴ*averageOut P H := by
    have ha := congrArg Matrix.conjTranspose he
    rwa [avg_adj,conjTranspose_mul,conjTranspose_mul,avg_adj,hh.isHermitian.eq] at ha
  have ha := avg_mono P (sqr_nonneg hh (W-L))
  rw [show averageOut P (0:Alg d) = 0 from (averageMap d P).map_zero,
    sqr,conjTranspose_sub,Matrix.sub_mul,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,
    avg_sub,avg_sub,avg_sub,average_right hx,average_right hx,
    Matrix.mul_assoc Lᴴ H W,average_left (support_adj hx),average_left (support_adj hx),
    he,he',← Matrix.mul_assoc,sub_self,sub_zero] at ha
  exact sub_nonneg.mp ha

theorem sqr_average (P : Finset S) (hh : Supported d Pᶜ W) (M : Alg d) :
    trace (sqr (averageOut P M) W) = trace (sqr M W) := by
  rw [sqr,← average_left (support_adj hh),← average_right hh,avg_trace]
  rfl

theorem regular (h : ρ.PosDef) (hz : z.re = 0) :
    sqr ρ (mpow ρ z) = ρ := by
  rw [sqr,mpow_adj,show conj z = -z by apply Complex.ext <;> simp [hz]]
  calc
    _ = mpow ρ (-z) * mpow ρ 1 * mpow ρ z := by rw [mpow_one h]
    _ = ρ := by rw [← mpow_add,← mpow_add,show -z+1+z=1 by ring,mpow_one h]

theorem sqr_mul (ρ X Y : Op A) : sqr ρ (X*Y) = sqr (sqr ρ X) Y := by
  simp only [sqr,conjTranspose_mul,Matrix.mul_assoc]

end Barrier.Multi


