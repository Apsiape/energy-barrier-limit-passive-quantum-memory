import Barrier.RadialBracket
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

theorem Path.carry_bracket (ha : Path G A B) (u v : ℝ) (X Y : Op ι) :
    carry A B u v (bracket X Y) =
      bracket (carry A B u v X) (carry A B u v Y) := by
  let R := A v * B u
  let T := A u * B v
  have he : T * R = 1 := by
    unfold R T
    rw [← mul_assoc,mul_assoc (A u),ha.ba,mul_one,ha.ab]
  have hm (X Y : Op ι) : R * X * T * (R * Y * T) = R * (X * Y) * T := by
    rw [← mul_assoc _ (R * Y) T,← mul_assoc _ R Y,mul_assoc _ T R,he,mul_one,mul_assoc R X Y]
  change R * (X * Y - Y * X) * T = R * X * T * (R * Y * T) - R * Y * T * (R * X * T)
  rw [hm,hm,mul_sub,sub_mul]

def glide (A B A' B' : ℝ → Op ι) (s : ℝ) (X : Op ι) (t : ℝ) :=
  carry A B t s (carry A' B' 0 t X)

theorem Path.glide_deriv (ha : Path G A B) (hb : Path G' A' B') (s t : ℝ) (X : Op ι) :
    HasDerivAt (glide A B A' B' s X)
      (bracket (carry A B t s (G' t-G t)) (glide A B A' B' s X t)) t := by
  rw [show glide A B A' B' s X t = carry A B t s (carry A' B' 0 t X) from rfl,
    ← ha.carry_bracket]
  convert! (((ha.reverse t).const_mul (A s)).mul (hb.carry_deriv 0 t X)).mul
    ((ha.forward t).mul_const (B s)) using 1
  simp only [Pi.mul_apply,bracket,sub_mul,mul_sub,neg_mul,mul_neg,add_mul,mul_assoc,carry]
  abel

theorem Path.glide_bound (ha : Path G A B) (hb : Path G' A' B') (X : Op ι)
    (hs : s ∈ Set.Icc (0:ℝ) 1) (hc : 0 ≤ C)
    (he : ∀ t ∈ Set.Icc (0:ℝ) s,
      ‖bracket (carry A B t s (G' t-G t)) (glide A B A' B' s X t)‖ ≤ C) :
    ‖carry A' B' 0 s X - carry A B 0 s X‖ ≤ C := by
  have hf := fun t => ha.glide_deriv hb s t X
  have hd (v : ℝ) (hv : v ∈ Set.Icc (0:ℝ) s) :
      ‖deriv (glide A B A' B' s X) v‖ ≤ C := by
    rw [(hf v).deriv]
    exact he v hv
  have ht := (convex_Icc (0:ℝ) s).norm_image_sub_le_of_norm_deriv_le
    (fun v _ => (hf v).differentiableAt) hd (Set.left_mem_Icc.mpr hs.1)
      (Set.right_mem_Icc.mpr hs.1)
  rw [glide,glide,ha.start,hb.start,sub_zero,Real.norm_eq_abs,abs_of_nonneg hs.1] at ht
  exact ht.trans (mul_le_of_le_one_right hc hs.2)

end Barrier.Thermal

