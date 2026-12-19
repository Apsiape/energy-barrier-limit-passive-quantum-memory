import Barrier.ScheduleThree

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


def first (h : Interaction d) (β : ℝ) (X F : Finset S) (t : ℝ) :=
  (travel (inside h β Fᶜ) t)ᴴ * travel (inside h β (Fᶜ ∩ Xᶜ)) t

theorem first_unitary (h : Interaction d) (β : ℝ) (X F : Finset S) (t : ℝ) :
    first h β X F t ∈ unitary (Alg d) :=
  mul_mem (adj_unitary (travel_unitary (energy_herm (internal h _) _) _))
    (travel_unitary (energy_herm (internal h _) _) _)

theorem first_support (h : Interaction d) (β : ℝ) (X F : Finset S) (t : ℝ) :
    Supported d Fᶜ (first h β X F t) :=
  support_prod (support_adj (travel_support (inside_support _ _ _) _))
    (travel_support (support_mono (inside_support _ _ _) Finset.inter_subset_left) _)

theorem shifts_unitary (hh : H.IsHermitian) (hg : K.IsHermitian) (s u t : ℝ) :
    (shifts H K s u t)ᴴ ∈ unitary (Alg d) :=
  adj_unitary (mul_mem (travel_unitary hh _)
    (mul_mem (travel_unitary (hh.add hg) _) (travel_unitary hh _)))

theorem shifts_support (hh : Supported d Y H) (hg : Supported d Y K) (s u t : ℝ) :
    Supported d Y (shifts H K s u t)ᴴ :=
  support_adj (support_prod (travel_support hh _)
    (support_prod (travel_support (support_add hh hg) _) (travel_support hh _)))

theorem common (ha : ActiveBound a β h) (hw : Weights h F w) (hs : Separate h X F)
    {G : Alg d} (hg : Supported d F G) (hG : G.IsHermitian) (hx : Disjoint X F)
    (hm : 0 ≤ M) (he : Block.ProductBound (P-1) c) (s u t : ℝ) :
    Cost F X M (P*(shifts (β • energy h) G s u t)ᴴ -
      first h β X F t * (shifts (inside h β Xᶜ) G s u t)ᴴ)
        ((1+c)*Real.exp (Propagation.rate a X w (elapsed s u t)*elapsed s u t)-1) :=
  corrected (shifts_plan ha hw hs hg hG s u t) hw.pos hm hx he

end Schedule
end Barrier


