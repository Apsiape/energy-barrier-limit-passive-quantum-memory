import Barrier.ScheduleSigned

noncomputable section
open Matrix TwoD Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier
set_option linter.unusedSectionVars false
variable {A B S : Type} [Fintype A] [Fintype B] [Fintype S]
  [DecidableEq A] [DecidableEq B] [DecidableEq S]

open TwoD.B Schatten
namespace Schedule
open Propagation
variable {d : Sites S} {F X Y : Finset S}
variable {H K J V W U R P T : Alg d}
variable {u v t p c M : ℝ}

open Filter Topology
variable {b C N τ : ℝ} {w : S → ℝ}

variable {a : Bounds} {β : ℝ} {h : Interaction d}


variable {Λ : Alg d → Alg d → Alg d → Prop}


def triple (A G : Alg d) (x y z : ℝ) :=
  travel A z * (travel (A+G) y * travel A x)

def duration (x y z : ℝ) := |x| + |y| + |z|

theorem three (ha : ActiveBound a β h) (hw : Weights h F w) (hs : Separate h X F)
    {G : Alg d} (hg : Supported d F G) (hG : G.IsHermitian) (x y z : ℝ) :
    Plan (Lists a d X F w) (duration x y z)
      (triple (β • energy h) G x y z) (travel (inside h β Fᶜ) (z+(y+x)))
      (triple (inside h β Xᶜ) G x y z) (travel (inside h β (Fᶜ ∩ Xᶜ)) (z+(y+x))) := by
  have he : Supported d F 0 := support_iff_miss.mpr fun _ _ _ _ => Commute.zero_left _
  have hh : IsHermitian (0 : Alg d) := by simp [IsHermitian]
  have q : Plan (Lists a d X F w) 0 1 1 1 1 := .nil
  simpa only [triple,duration,add_zero,zero_add,Matrix.mul_one,travel_add] using
    (((q.signed ha hw hs he hh x).signed ha hw hs hg hG y).signed ha hw hs he hh z)

def elapsed (s u t : ℝ) := duration (2*s*(u+t)) ((1-2*s)*t) (-2*s*u)

def shifts (H G : Alg d) (s u t : ℝ) :=
  triple H G (2*s*(u+t)) ((1-2*s)*t) (-2*s*u)

theorem shifts_plan (ha : ActiveBound a β h) (hw : Weights h F w) (hs : Separate h X F)
    {G : Alg d} (hg : Supported d F G) (hG : G.IsHermitian) (s u t : ℝ) :
    Plan (Lists a d X F w) (elapsed s u t)
      (shifts (β • energy h) G s u t) (travel (inside h β Fᶜ) t)
      (shifts (inside h β Xᶜ) G s u t) (travel (inside h β (Fᶜ ∩ Xᶜ)) t) := by
  have q := three ha hw hs hg hG (2*s*(u+t)) ((1-2*s)*t) (-2*s*u)
  rwa [show -2*s*u+((1-2*s)*t+2*s*(u+t)) = t by ring] at q

theorem travel_star (hh : H.IsHermitian) (t : ℝ) : (travel H t)ᴴ = flow H (t*Complex.I) := by
  rw [travel_flow,flow_neg,flow_adj hh]
  simp

theorem shifts_adj (hh : H.IsHermitian) (hg : K.IsHermitian) (s u t : ℝ) :
    (shifts H K s u t)ᴴ =
      flow H (((2*s*(u+t):ℝ):ℂ)*Complex.I) *
      flow (H+K) ((((1-2*s)*t:ℝ):ℂ)*Complex.I) *
      flow H (((-2*s*u:ℝ):ℂ)*Complex.I) := by
  rw [shifts,triple,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,
    travel_star hh,travel_star hh,travel_star (hh.add hg)]

end Schedule
end Barrier


