import Barrier.VisibleAverage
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

open SquareTrace
variable {K D E Y : Alg d} {G G' : ℝ → Alg d} {Q : Finset S}

namespace Visible
variable {C : ℝ} {T M : Alg d}

def twist (T : Op ι) (positive : Bool) (X : Op ι) :=
  let L := if positive then QIT.mlog T else -QIT.mlog T
  flow L (1/2) * X * flow (-L) (1/2)

open scoped ComplexConjugate

theorem twist_bound [Nonempty ι] {T X : Op ι} (ht : T.PosDef) (hx : Control T X C)
    (hy : Control T Xᴴ C) (hc : 0 ≤ C) (positive : Bool) : ‖twist T positive X‖ ≤ C := by
  have he := half_factor ht
  cases positive with
  | false =>
    simp only [twist,Bool.false_eq_true,ite_false,neg_neg]
    exact estimate he.symm (flow_undo _ _) hc hx
  | true =>
    simp only [twist,ite_true]
    rw [← Matrix.l2_opNorm_conjTranspose,conjTranspose_mul,conjTranspose_mul,
      flow_adj (log_herm T),flow_adj (log_herm T).neg,
      show conj (1/2:ℂ) = 1/2 by rw [map_div₀,map_one,map_ofNat],← mul_assoc]
    exact estimate he.symm (flow_undo _ _) hc hy

theorem twist_outside (ht : Supported d P T) (hx : Supported d Q X)
    (hd : Disjoint P Q) (positive : Bool) : twist T positive X = X := by
  have : Nonempty (Config d) := config_ne d
  let L := if positive then QIT.mlog T else -QIT.mlog T
  have h : Supported d P L := by
    have hg := exterior_log ht
    unfold L
    split
    · simpa using! supported_scale hg (-1)
    exact hg
  have he := (support_comm (flow_support h (1/2)) hx hd).eq
  change flow L _ * X * flow (-L) _ = X
  rw [he,mul_assoc,flow_redo,mul_one]

theorem twist_add (T : Op ι) (positive : Bool) (X Y : Op ι) :
    twist T positive (X+Y) = twist T positive X + twist T positive Y := by
  simp only [twist,mul_add,add_mul]

theorem twist_sub (T : Op ι) (positive : Bool) (X Y : Op ι) :
    twist T positive (X-Y) = twist T positive X - twist T positive Y := by
  simp only [twist,mul_sub,sub_mul]

theorem twist_mul [Nonempty ι] (T : Op ι) (positive : Bool) (X Y : Op ι) :
    twist T positive (X*Y) = twist T positive X * twist T positive Y := by
  simp only [twist,mul_assoc]
  rw [← mul_assoc (flow (-_) _) (flow _ _),flow_undo,one_mul]

end Visible
end Barrier.Thermal

