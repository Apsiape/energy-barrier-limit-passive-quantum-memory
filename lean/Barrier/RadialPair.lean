import Barrier.EchoPath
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

theorem radial_mono (periodic : Bool) (loc : S → Point μ L) (z : Point μ L)
    (X : Alg d) (h : p ≤ q) : radial periodic loc z p X ≤ radial periodic loc z q X := by
  unfold radial shellCost
  refine Finset.sum_le_sum fun i _ => ?_
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [Real.exp_le_exp]
  exact mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)

theorem carry_sub (A B : ℝ → Op ι) (t u : ℝ) (X Y : Op ι) :
    carry A B t u (X-Y) = carry A B t u X - carry A B t u Y := by
  rw [carry,mul_sub,sub_mul]
  rfl

def pairCost (N w M : ℕ) (C D E F J : ℝ) :=
  2*Real.sqrt (2*(C*F + 4*loadBound N w M (C*E)*(C*(D*J))) * (C*J+C*J))

/-- Two partial-product conjugations whose generators agree except for
distant lines. The last step converts the operator norm gain into a
weighted expansion at rate q. -/
theorem Path.pair_bound (hD : μ.D = 2) (ha : Path G₀ A₀ B₀) (hb : Path G₁ A₁ B₁)
    (h₀ : Travel periodic loc A₀ B₀ p (2*q+3) C)
    (h₁ : Travel periodic loc A₁ B₁ p (2*q+3) C)
    (h₂ : Travel periodic loc A₁ B₁ q₁ p D)
    (hc : 0 ≤ C) (hd : 0 ≤ D) (hE : 0 ≤ E) (hq : 0 ≤ q) (hp : p ≤ q₁)
    (hs : s ∈ Set.Icc (0:ℝ) 1)
    (he : ∀ t ∈ Set.Icc (0:ℝ) s, FarExpansion periodic loc z N w M j p E (G₁ t-G₀ t))
    (hx : radial periodic loc z q₁ X ≤ J) (hy : radial periodic loc z q₁ Y ≤ J)
    (hxy : radial periodic loc z p (Y-X) ≤ F*Real.exp (-(2*q)*j)) :
    radial periodic loc z q (carry A₁ B₁ 0 s Y - carry A₀ B₀ 0 s X) ≤
      pairCost N w M C D E F J * Real.exp (-q*j) := by
  have h0 : (0:ℝ) ∈ Set.Icc 0 1 := ⟨le_rfl,zero_le_one⟩
  have hl := loadBound_nonneg N w M (mul_nonneg hc hE)
  refine shell_interpolate (C := C*F + 4*loadBound N w M (C*E)*(C*(D*J)))
    (D := C*J+C*J) ?_ ?_
  · apply (norm_sub_le_norm_sub_add_norm_sub _ (carry A₁ B₁ 0 s X) _).trans
    rw [← carry_sub,add_mul]
    refine add_le_add ?_ ((ha.far_change hD hb h₀ h₂ hc hd hE (by positivity) hs he X).trans ?_)
    · apply (radial_norm periodic loc z (show 0 ≤ 2*q+3 by positivity) _).trans
      rw [mul_assoc]
      exact (h₁ 0 h0 s hs _ _).trans (mul_le_mul_of_nonneg_left hxy hc)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx hd) hc)
        (by positivity)) (Real.exp_pos _).le
  apply (shell_sub_cost _ _ _ _ _).trans
  have hh : 2*(q+1) ≤ 2*q+3 := by linarith
  exact add_le_add
    ((radial_mono _ _ _ _ hh).trans ((h₁ 0 h0 s hs _ _).trans
      (mul_le_mul_of_nonneg_left ((radial_mono _ _ _ _ hp).trans hy) hc)))
    ((radial_mono _ _ _ _ hh).trans ((h₀ 0 h0 s hs _ _).trans
      (mul_le_mul_of_nonneg_left ((radial_mono _ _ _ _ hp).trans hx) hc)))

end Barrier.Thermal

