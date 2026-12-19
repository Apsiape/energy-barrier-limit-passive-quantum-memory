import Barrier.FarCoiso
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

theorem norm_power (h : State ρ) (hp : ρ.PosDef) (hq : 1 < q)
    (hz : z.re = 1/q) : sn q (mpow ρ z) ≤ 1 := by
  have := h.inhabited
  let w := z - ((1/q:ℝ):ℂ)
  have hw : w.re = 0 := by simp [w,hz]
  have he : mpow ρ z = positivePower ρ (1/q) * flow (QIT.mlog ρ) w := by
    rw [mpow,pp_flow hp,← flow_add,show ((1/q:ℝ):ℂ)+w = z by unfold w; ring]
  rw [he]
  apply (sn_mul_right hq _ _).trans_eq
  rw [sn_root (zero_lt_one.trans hq) h,
    CStarRing.norm_of_mem_unitary (flow_unitary (log_herm ρ) hw),one_mul]

theorem norm_far (h : State ρ) (hp : ρ.PosDef) (hq : 1 < q)
    (he : 1/q = 1/2-s) (t : ℝ) :
    sn q (mpow ρ ((1-2*(s:ℂ))*edgePoint t)) ≤ 1 := by
  apply norm_power h hp hq
  rw [he]
  simp [edgePoint]
  ring

def sample (P : Finset S) (η V H Q F : Alg d) (s : ℝ) (z : ℂ) :=
  trace (mpow (localState η V P) (-z) *
    averageOut P (Vᴴ*mpow η (1+2*(s:ℂ)*z)*Q) *
    (petz P H z)ᴴ * F)

def testInput (η G : Op A) (s : ℝ) := G*mpow η (1+2*(s:ℂ))*Gᴴ

def value (p : ℝ) (T G : Alg d) (K : I → Alg d) :=
  sn p (CFC.sqrt (G * Block.act K T * Gᴴ))

end Barrier.Multi


