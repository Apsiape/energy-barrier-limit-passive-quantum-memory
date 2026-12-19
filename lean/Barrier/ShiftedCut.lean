import Barrier.RadialKick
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

def realPulse (H X : Op ι) (s : ℝ) := ∫ t in (0:ℝ)..s, kick H t X

def realPrimitive (w s : ℝ) : ℂ := ∫ t in (0:ℝ)..s, (Real.exp (t*w) : ℂ)

theorem realPrimitive_mul (w s : ℝ) :
    realPrimitive w s * w = Real.exp (s*w) - (1:ℂ) := by
  have he (t : ℝ) : HasDerivAt (fun t => (Real.exp (t*w):ℂ)) ((Real.exp (t*w):ℂ)*w) t := by
    simpa using (((hasDerivAt_id' t).mul_const w).exp).ofReal_comp
  rw [realPrimitive,← intervalIntegral.integral_mul_const,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => he t)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp

theorem shifted_symbol (hs : |s| ≤ 1/2) (w : ℝ) :
    symbol 0 w * (Real.exp (s*w) : ℂ) = symbol s w - realPrimitive w s := by
  by_cases hw : w = 0
  · rw [hw,symbol_zero hs,symbol_zero (by norm_num)]
    simp [realPrimitive]
  apply mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr hw)
  rw [mul_right_comm,sub_mul,realPrimitive_mul,symbol_mul hs,symbol_mul (by norm_num)]
  simp only [zero_mul,Real.exp_zero,Complex.ofReal_one]
  ring

theorem kick_cont (H X : Op ι) : Continuous (fun t => kick H t X) := by
  have hc : Continuous (fun t : ℝ => boltz t H) := matrix_exp_cont.comp
    (continuous_id.neg.smul continuous_const)
  exact ((hc.comp continuous_id.neg).mul continuous_const).mul hc

theorem mode_kick {H : Op ι} (hh : H.IsHermitian) (X : Op ι) (i j : ι) (s : ℝ) :
    rotate hh.eigenvectorUnitary (kick H s X) i j =
      (Real.exp (s*(hh.eigenvalues i-hh.eigenvalues j)) : ℂ) *
        rotate hh.eigenvectorUnitary X i j := by
  simp only [kick,map_mul,rotate_boltz hh,realDiag,Matrix.mul_diagonal,Matrix.diagonal_mul,
    neg_neg,neg_mul]
  rw [mul_sub,sub_eq_add_neg,Real.exp_add,Complex.ofReal_mul]
  ring

theorem mode_realPulse {H : Op ι} (hh : H.IsHermitian) (X : Op ι) (i j : ι) (s : ℝ) :
    rotate hh.eigenvectorUnitary (realPulse H X s) i j =
      realPrimitive (hh.eigenvalues i-hh.eigenvalues j) s *
        rotate hh.eigenvectorUnitary X i j := by
  change modeL hh.eigenvectorUnitary i j (realPulse H X s) = _
  rw [realPulse,← (modeL hh.eigenvectorUnitary i j).intervalIntegral_comp_comm
    ((kick_cont H X).intervalIntegrable _ _),realPrimitive,← intervalIntegral.integral_mul_const]
  exact intervalIntegral.integral_congr fun t _ => mode_kick hh X i j t

theorem shifted_cut {H : Op ι} (hh : H.IsHermitian) (X : Op ι) (hs : |s| ≤ 1/2) :
    cutIntegral 0 H (kick H s X) = cutIntegral s H X - realPulse H X s := by
  apply (rotate hh.eigenvectorUnitary).injective
  change rotate hh.eigenvectorUnitary _ = rotate hh.eigenvectorUnitary _
  ext i j
  rw [map_sub,Matrix.sub_apply,generator_entry hh _ i j (by norm_num),generator_entry hh X i j hs,
    mode_kick hh,mode_realPulse hh,← mul_assoc,shifted_symbol hs,sub_mul]

end Barrier.Thermal

