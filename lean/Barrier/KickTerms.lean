import Barrier.KickLayers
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

theorem taylor_form (K X : Op ι) (s : ℝ) (n : ℕ) :
    kickTerm K s X n = (n.factorial : ℝ)⁻¹ • (s^n • ((ad K ^ n) X)) := by
  have he (R : Type) [NormedRing R] [NormedAlgebra ℝ R] (Z : R) :
      (s • Z)^n = s^n • (Z^n) := smul_pow _ _ _
  erw [kickTerm,he _ (ad K),_root_.smul_apply]

def smallTime (μ : Micro) (q : ℝ) :=
  kickRadius (uniformBounds μ) ((2*q+1)*step μ+1)

theorem smallTime_pos (μ : Micro) (q : ℝ) : 0 < smallTime μ q := kickRadius_pos _ _

theorem smallTime_anti (μ : Micro) : Antitone (smallTime μ) := by
  intro q p hp
  unfold smallTime kickRadius
  apply div_le_div_of_nonneg_right _ (adCost_pos _).le
  rw [Real.exp_le_exp]
  gcongr

theorem kick_piece (hh : Physical μ L periodic loc h R)
    (hp : P ⊆ R) (hb : P ⊆ Planar.radius periodic loc z e)
    (hc : P.card ≤ (uniformBounds μ).m₀) (hx : Supported d P X)
    (hs : |s| ≤ smallTime μ q) (hq : 0 ≤ q) (n : ℕ) :
    radial periodic loc z q (kickTerm (μ.β • energy h) s X n) ≤
      4*Real.exp ((q+1)*e)*‖X‖ * Real.exp (-q*(n*step μ:ℕ)) * Real.exp (-(n:ℝ)) := by
  have ha := iterate_supported hh hp hx n
  have hy := support_mono ha (grow_radius hb (n*step μ))
  have ht : Localizes P X := by obtain ⟨A,rfl⟩ := hx; exact embed_local _ _
  have hw := hh.bounds.toBounded
  have hn := kick_term_bound hw hc ht (q := (2*q+1)*step μ+1) hs n
  have hu : Supported d (Planar.radius periodic loc z (e+n*step μ))
      (kickTerm (μ.β • energy h) s X n) := by
    rw [taylor_form]
    exact supported_scale (supported_scale hy _) _
  apply (radial_atom hu hq).trans
  apply (mul_le_mul_of_nonneg_left hn (by positivity)).trans_eq
  rw [← Real.exp_nat_mul]
  push_cast
  calc
    _ = 4*‖X‖*(Real.exp ((q+1)*(e+n*step μ:ℝ)) *
        Real.exp (n * -((2*q+1)*step μ+1))) := by ring
    _ = 4*‖X‖*(Real.exp ((q+1)*e)*Real.exp (-q*(n*step μ:ℝ))*Real.exp (-(n:ℝ))) := by
      simp only [← Real.exp_add]
      congr 2
      ring
    _ = _ := by ring

theorem kick_piece_diff (hh : Physical μ L periodic loc h R)
    (hg : Physical μ L periodic loc h' R) (he : agree h h' μ.β (region periodic loc P j ∩ R))
    (hp : P ⊆ R) (hb : P ⊆ Planar.radius periodic loc z e)
    (hc : P.card ≤ (uniformBounds μ).m₀) (hx : Supported d P X)
    (hs : |s| ≤ smallTime μ q) (hq : 0 ≤ q) (n : ℕ) :
    radial periodic loc z q (kickTerm (μ.β • energy h) s X n -
      kickTerm (μ.β • energy h') s X n) ≤
      8*Real.exp ((q+1)*e)*‖X‖ * Real.exp (-q*j) * Real.exp (-(n:ℝ)) := by
  by_cases ht : ((n*step μ:ℕ):ℝ) ≤ j
  · rw [taylor_form,taylor_form,iterate_agree hh he hp hx ht,sub_self]
    simp only [radial,shellCost,← shell_apply,map_zero,norm_zero,mul_zero,Finset.sum_const_zero]
    positivity
  apply (shell_sub_cost _ _ _ _ _).trans
  apply (add_le_add (kick_piece hh hp hb hc hx hs hq n)
    (kick_piece hg hp hb hc hx hs hq n)).trans
  rw [← add_mul,← add_mul,← add_mul,← add_mul,show (4:ℝ)+4=8 by norm_num]
  have h : j ≤ ((n*step μ:ℕ):ℝ) := (not_le.mp ht).le
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Real.exp_le_exp]
  exact mul_le_mul_of_nonpos_left h (neg_nonpos.mpr hq)

end Barrier.Thermal

