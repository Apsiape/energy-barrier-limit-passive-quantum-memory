import Barrier.BlockGenerator
noncomputable section
open Matrix MeasureTheory Filter Topology NormedSpace
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
open TwoD TwoD.B
namespace Barrier.Block
open Propagation Schatten SquareTrace
set_option linter.unusedSectionVars false
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S} {h : Interaction d}
variable {P Q X F : Finset S} {A B T V : Alg d} {a : Bounds} {β u v c b r t : ℝ}
variable {φ : Alg d →L[ℂ] ℂ} {n k : ℕ}

namespace Circuit
variable {ι : Type} [Fintype ι] {j : ℕ} {q : Circuit d} {z : ℂ}

def radius (a : Bounds) := (4*speed a)⁻¹

theorem radius_pos (a : Bounds) : 0 < radius a := by
  have := speed_pos a
  unfold radius
  positivity

structure Close (f : ℂ → Alg d) (z : ℂ) (b r : ℝ) : Prop where
  distance : ProductBound (f z - 1) (2*b*r)
  slope : ProductBound (deriv f z) (2*b)

theorem Layout.disk (h : Layout q a β j ι) (hb : charge a (Fintype.card ι) j ≤ b)
    (hs : b*radius a ≤ 1/2) (hz : ‖z‖ ≤ radius a) :
    Close q.error z b (radius a) ∧ Close q.back z b (radius a) := by
  have ha := speed_pos a
  have hg : ∀ w, ‖w‖ ≤ radius a → ProductBound (q.generator w) b := by
    intro w hw
    apply ProductBound.increase _ hb
    apply h.bound
    rw [radius,← one_div,le_div_iff₀ (by positivity)] at hw
    linarith
  obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ :=
    estimates (radius_pos a).le ((charge_nn _ _ _).trans hb) hs hg hz
  exact ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩

def relative (q : Circuit d) (s z : ℂ) := flow q.full (-s) * q.transform z

theorem split (q : Circuit d) (s z : ℂ) :
    q.relative s z = flow q.full (z-s) * q.back z := by
  rw [relative,transform,back,link,link,
    ← Matrix.mul_assoc (flow q.full (z-s)),← Matrix.mul_assoc (flow q.full (z-s)),← flow_add,show z-s+-z = -s by ring,
    Matrix.mul_assoc]

theorem right_inverse (q : Circuit d) (s z : ℂ) :
    q.relative s z * (q.error z * flow q.full (-(z-s))) = 1 := by
  rw [q.split,Matrix.mul_assoc,← Matrix.mul_assoc (q.back z),q.inverse',one_mul,flow_cancel]

theorem left_inverse (q : Circuit d) (s z : ℂ) :
    q.error z * flow q.full (-(z-s)) * q.relative s z = 1 := by
  rw [q.split,Matrix.mul_assoc,← Matrix.mul_assoc (flow q.full (-(z-s))),
    flow_cancel',one_mul,q.inverse]

end Circuit

end Barrier.Block


