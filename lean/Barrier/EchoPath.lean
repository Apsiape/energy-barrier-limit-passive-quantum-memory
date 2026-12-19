import Barrier.RootTravel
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

open NormedSpace

theorem Path.of_forward (ha : A 0 = 1) (hab : ∀ t, A t * B t = 1)
    (hd : ∀ t, HasDerivAt A (G t * A t) t)
    {D : ℝ → Op ι} (he : ∀ t, HasDerivAt B (D t) t) : Path G A B := by
  refine ⟨ha,by simpa [ha] using hab 0,hab,fun t => mul_eq_one_comm.mp (hab t),hd,?_⟩
  intro t
  have hx := (hd t).mul (he t)
  have hz : (fun s => A s * B s) = (fun _ => (1 : Op ι)) := funext hab
  rw [Pi.mul_def,hz] at hx
  have he' := hx.unique (hasDerivAt_const t (1 : Op ι))
  rw [mul_assoc,hab,mul_one] at he'
  have heq : D t = B t * (-G t) := by
    have hh := congrArg (fun Y => B t * Y) (eq_neg_of_add_eq_zero_right he')
    simpa only [← mul_assoc,mul_eq_one_comm.mp (hab t),one_mul] using hh
  exact heq ▸ he t

def echoDrive (K H : Op ι) (t : ℝ) := kick K t (K-H)

theorem echo_path (K H : Op ι) :
    Path (echoDrive K H) (ratioFlow K H) (ratioFlow H K) := by
  refine Path.of_forward (by simp [ratioFlow,boltz,exp_zero]) ?_
    (ratioFlow_deriv K H) (ratioFlow_deriv H K)
  intro t
  rw [ratioFlow,ratioFlow,← mul_assoc,mul_assoc _ (boltz t H),boltz_cancel,mul_one]
  simpa only [neg_neg] using boltz_cancel (-t) K

theorem kick_product (K : Op ι) (s : ℝ) (X Y : Op ι) :
    kick K s (X*Y) = kick K s X * kick K s Y := by
  simp only [kick,mul_assoc]
  rw [← mul_assoc (boltz s K) (boltz (-s) K),boltz_cancel,one_mul]

theorem kick_id (K : Op ι) (s : ℝ) : kick K s 1 = 1 := by
  simpa only [neg_neg,kick,mul_one] using boltz_cancel (-s) K

theorem Path.kicked (ha : Path G A B) (K : Op ι) (s : ℝ) :
    Path (fun u => kick K s (G u)) (fun u => kick K s (A u)) (fun u => kick K s (B u)) := by
  refine ⟨by rw [ha.initial,kick_id],by rw [ha.back,kick_id],
    fun u => by rw [← kick_product,ha.ab,kick_id],fun u => by rw [← kick_product,ha.ba,kick_id],
    fun u => ?_,fun u => ?_⟩
  · rw [← kick_product]
    exact ((ha.forward u).const_mul _).mul_const _
  rw [show -kick K s (G u) = kick K s (-G u) by simp [kick],← kick_product]
  exact ((ha.reverse u).const_mul _).mul_const _

theorem kick_calc {H : Op ι} (hh : H.IsHermitian) (s : ℝ) (f : ℝ → ℂ) (X : Op ι) :
    kick H s (adCalc H f X) = adCalc H f (kick H s X) := by
  apply (rotate hh.eigenvectorUnitary).injective
  change rotate hh.eigenvectorUnitary _ = rotate hh.eigenvectorUnitary _
  ext i j
  simp only [kick,map_mul,rotate_boltz hh,realDiag,Matrix.mul_diagonal,Matrix.diagonal_mul,
    mode_calc hh]
  ring

theorem echo_identity (K : Op ι) {H : Op ι} (hh : H.IsHermitian) (s : ℝ) (X : Op ι) :
    kick K s (adCalc H cutA X) = carry (ratioFlow K H) (ratioFlow H K) 0 s
      (cutIntegral 0 H (kick H s X)) := by
  rw [← generator_A hh,← kick_calc hh,carry,(echo_path K H).back,(echo_path K H).initial,
    mul_one,one_mul,ratioFlow,ratioFlow,kick,kick]
  simp only [mul_assoc]
  rw [← mul_assoc (boltz s H) (boltz (-s) H),boltz_cancel,one_mul,
    ← mul_assoc (boltz s H) (boltz (-s) H),boltz_cancel,one_mul]

end Barrier.Thermal

