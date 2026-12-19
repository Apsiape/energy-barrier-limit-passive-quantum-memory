import Barrier.CutRoots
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

/-- A left evolution with its inverse. -/
structure Path (G A B : ℝ → Op ι) : Prop where
  initial : A 0 = 1
  back : B 0 = 1
  ab : ∀ u, A u * B u = 1
  ba : ∀ u, B u * A u = 1
  forward : ∀ u, HasDerivAt A (G u * A u) u
  reverse : ∀ u, HasDerivAt B (B u * (-G u)) u

theorem left_path (hg : Continuous G) :
    Path G (leftFlow G) (rightFlow (-G)) :=
  ⟨left_zero _,right_zero _,fun u => mul_eq_one_comm.mp (inverse_flow hg u),
    inverse_flow hg,left_deriv hg,right_deriv hg.neg⟩

theorem right_path (hg : Continuous G) :
    Path (-G) (fun u => (rightFlow G u)⁻¹) (rightFlow G) := by
  simp only [right_inv hg]
  simpa only [neg_neg] using left_path hg.neg

def carry (A B : ℝ → Op ι) (t u : ℝ) (X : Op ι) :=
  A u * B t * X * (A t * B u)

theorem Path.start (h : Path G A B) (t : ℝ) (X : Op ι) : carry A B t t X = X := by
  rw [carry,h.ab,one_mul,mul_one]

theorem Path.carry_deriv (h : Path G A B) (t u : ℝ) (X : Op ι) :
    HasDerivAt (fun v => carry A B t v X) (bracket (G u) (carry A B t u X)) u := by
  convert! (((h.forward u).mul_const (B t)).mul_const X).mul
    ((h.reverse u).const_mul (A t)) using 1
  simp only [carry,bracket,mul_neg,mul_assoc,sub_eq_add_neg]

def gap (A B A' B' : ℝ → Op ι) (t : ℝ) := A 1 * B t * A' t * B' 1

theorem Path.gap_deriv (h : Path G A B) (h' : Path G' A' B') (t : ℝ) :
    HasDerivAt (gap A B A' B')
      (carry A B t 1 (G' t - G t) * gap A B A' B' t) t := by
  convert! (((h.reverse t).const_mul (A 1)).mul (h'.forward t)).mul_const (B' 1) using 1
  have hc : A t * B 1 * (A 1 * B t * A' t * B' 1) = A' t * B' 1 := by
    rw [← mul_assoc,← mul_assoc,← mul_assoc,mul_assoc (A t),h.ba,mul_one,h.ab,one_mul]
  rw [carry,gap,mul_assoc _ (A t * B 1),hc]
  noncomm_ring

theorem small_gap [Nonempty ι] {F D : ℝ → Op ι} (hz : F 1 = 1)
    (hd : ∀ t, HasDerivAt F (D t * F t) t) {C : ℝ} (hc : 0 ≤ C) (hs : C ≤ 1/2)
    (hb : ∀ t ∈ Set.Icc (0:ℝ) 1, ‖D t‖ ≤ C) :
    ‖F 0 - 1‖ ≤ 2*C := by
  have hf : Continuous F := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  obtain ⟨u,hu,hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr
    (zero_le_one : (0:ℝ) ≤ 1)) hf.norm.continuousOn
  have hu' : 0 ≤ ‖F u‖ := norm_nonneg _
  have h₁ : (1:ℝ) ∈ Set.Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  have step (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) : ‖F x - 1‖ ≤ C*‖F u‖ := by
    have he (v) (hv : v ∈ Set.Icc (0:ℝ) 1) : ‖deriv F v‖ ≤ C*‖F u‖ := by
      rw [(hd v).deriv]
      exact (norm_mul_le _ _).trans (mul_le_mul (hb v hv) (hmax hv) (norm_nonneg _) hc)
    have hm := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_deriv_le
      (fun v _ => (hd v).differentiableAt) he h₁ hx
    rw [hz,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr hx.2)] at hm
    exact hm.trans (mul_le_of_le_one_right (by positivity) (by linarith [hx.1]))
  have hn := norm_le_norm_sub_add (F u) (1 : Op ι)
  rw [norm_one] at hn
  have h₂ : ‖F u‖ ≤ 2 := by nlinarith [step u hu]
  exact (step 0 ⟨le_rfl,zero_le_one⟩).trans
    ((mul_le_mul_of_nonneg_left h₂ hc).trans_eq (mul_comm _ _))

theorem Path.endpoint [Nonempty ι] (h : Path G A B) (h' : Path G' A' B')
    {C : ℝ} (hc : 0 ≤ C) (hs : C ≤ 1/2)
    (hb : ∀ t ∈ Set.Icc (0:ℝ) 1, ‖carry A B t 1 (G' t-G t)‖ ≤ C) :
    ‖A 1 * B' 1 - 1‖ ≤ 2*C := by
  have hz : gap A B A' B' 1 = 1 := by rw [gap,h.ab,one_mul,h'.ab]
  simpa only [gap,h.back,h'.initial,mul_one] using small_gap hz (h.gap_deriv h') hc hs hb

end Barrier.Thermal

