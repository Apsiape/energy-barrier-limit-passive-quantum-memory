import Barrier.BlockWindows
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

open Thermal Thermal.Band LightCone
variable {μ : Micro} {L : ℕ} {periodic : Bool} {loc : S → Point μ L}
variable {R : Finset S} {ℓ : S → ℕ} {w m : ℕ} {i l : Fin h.count}
variable {I J : Finset (Fin h.count)}

def partialList (hh : Physical μ L periodic loc h R) (I : Finset (Fin h.count)) :=
  listOn h R (blend I ∅ 0) (blend_support (fun i _ => hh.live i) (fun i _ => hh.live i) _)

theorem partial_physical (hh : Physical μ L periodic loc h R) (I : Finset (Fin h.count)) :
    Physical μ L periodic loc (partialList hh I) R :=
  list_physical hh (Finset.Subset.refl _) _ (blend_bound (by simp) ⟨le_rfl,zero_le_one⟩)

theorem partial_total (hh : Physical μ L periodic loc h R) (I : Finset (Fin h.count)) :
    μ.β • energy (partialList hh I) = total h μ.β I := by
  have hi : Contained h I R := fun i _ => hh.live i
  have hd : Contained h ∅ R := fun i _ => hh.live i
  simpa [partialList] using blend_energy hi hd μ.β 0

theorem partial_agree (hh : Physical μ L periodic loc h R)
    (he : ∀ l, ¬Disjoint (h.supp l) P → (l ∈ I ↔ l ∈ J)) :
    agree (partialList hh I) (partialList hh J) μ.β P :=
  agree_blend (fun i _ => hh.live i) (fun i _ => hh.live i)
    (fun i _ => hh.live i) (fun i _ => hh.live i) (fun l hl => ⟨he l hl,Iff.rfl⟩) _ _

def orders (μ : Micro) (w : ℕ) := w / (step μ + 1) + 1

theorem orders_le (hn : n < orders μ w) : n * step μ ≤ w :=
  (Nat.mul_le_mul_left n (Nat.le_succ _)).trans
    ((Nat.le_div_iff_mul_le (Nat.succ_pos _)).mp (Nat.le_of_lt_succ hn))

theorem agreement (hh : Physical μ L periodic loc h R) (hl : Lipschitz periodic loc R ℓ)
    (hw : 2*⌊μ.r⌋₊ ≤ w) (hi : i ∈ cuts h ℓ w) (hn : n < orders μ w) :
    (ad (total h μ.β (cuts h ℓ w)ᶜ)^n) (μ.β • h.term i) =
    (ad (total h μ.β (bands h ℓ w \ cuts h ℓ w))^n) (μ.β • h.term i) := by
  rw [← partial_total hh,← partial_total hh]
  refine iterate_agree (j := (w:ℝ)) (partial_physical hh _) (partial_agree hh ?_)
    (hh.live i) (supported_scale (h.localTerm i) _) (Nat.cast_le.mpr (orders_le hn))
  intro l hne
  simp only [Finset.mem_compl, Finset.mem_sdiff, near_bands hh hl hw hi hne, true_and]

end Barrier.Block


