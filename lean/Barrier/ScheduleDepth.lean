import Barrier.ScheduleCommon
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

open Thermal Thermal.Band Thermal.Visible LightCone
variable {μ : Micro} {L : ℕ} {periodic : Bool} {loc : S → Point μ L}
variable {R : Finset S} {ℓ : S → ℕ} {w m : ℕ} {i l : Fin h.count}
variable {I J : Finset (Fin h.count)}

def levelGap (R : Finset S) (ℓ : S → ℕ) (w : ℕ) (x : S) : ℝ :=
  if x ∈ R then ((30*w-ℓ x:ℕ):ℝ) else 0

theorem level_buffer (hh : Physical μ L periodic loc h R) (hl : Lipschitz periodic loc R ℓ)
    (w : ℕ) : Buffer h (below R ℓ (30*w))ᶜ (levelGap R ℓ w) μ.r := by
  refine ⟨zero_lt_one.trans_le μ.range_ge,fun x => ?_,?_,?_⟩
  · unfold levelGap
    split <;> positivity
  · intro x hx
    unfold levelGap
    split
    · next hxR =>
      have hn : 30*w < ℓ x := lt_of_not_ge fun h =>
        Finset.mem_compl.mp hx (mem_below.mpr ⟨hxR,h⟩)
      rw [Nat.sub_eq_zero_of_le hn.le,Nat.cast_zero]
    rfl
  intro i x hx y hy
  simp only [levelGap,hh.live i hx,hh.live i hy,ite_true]
  have he := hl.term hh hy hx
  apply le_trans _ (add_le_add le_rfl (Nat.floor_le (zero_le_one.trans μ.range_ge)))
  exact_mod_cast (show 30*w-ℓ x ≤ 30*w-ℓ y+⌊μ.r⌋₊ by omega)

theorem level_far {x : S} (hx : x ∈ below R ℓ (10*w)) :
    20*(w:ℝ) ≤ levelGap R ℓ w x := by
  obtain ⟨hx',he⟩ := mem_below.mp hx
  rw [levelGap,ite_eq_left hx']
  exact_mod_cast (show 20*w ≤ 30*w-ℓ x by omega)

end Barrier.Block


