import Barrier.SignedPropagation

noncomputable section
open Matrix TwoD Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier
set_option linter.unusedSectionVars false
variable {A B S : Type} [Fintype A] [Fintype B] [Fintype S]
  [DecidableEq A] [DecidableEq B] [DecidableEq S]

open TwoD.B Schatten
namespace Propagation
variable {d : Sites S} {F X Y : Finset S}
variable {H K J V W U R P T : Alg d}
variable {u v t p c M : ℝ}

open Filter Topology
variable {b C N τ : ℝ} {w : S → ℝ}

variable {a : Bounds} {β : ℝ} {h : Interaction d}

variable {μ : Micro} {L : ℕ} {periodic : Bool} {loc : S → Point μ L}


def separation (periodic : Bool) (loc : S → Point μ L) (x y : S) : ℕ :=
  Finset.univ.sup (fun k => distAxis periodic (loc y k) (loc x k))

def depth (periodic : Bool) (loc : S → Point μ L) (F : Finset S) (x : S) : ℝ :=
  if hf : F.Nonempty then F.inf' hf (fun y => (separation periodic loc x y:ℝ)) else 0

theorem separation_le {x y : S} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ k, (distAxis periodic (loc y k) (loc x k) : ℝ) ≤ r) :
    (separation periodic loc x y:ℝ) ≤ r := by
  exact (Nat.cast_le.mpr (Finset.sup_le (fun k _ => Nat.le_floor (h k)))).trans
    (Nat.floor_le hr)

theorem axis_depth (periodic : Bool) (loc : S → Point μ L) (x y : S) (k : Fin μ.D) :
    (distAxis periodic (loc y k) (loc x k) : ℝ) ≤ separation periodic loc x y :=
  Nat.cast_le.mpr (Finset.le_sup (f := fun j => distAxis periodic (loc y j) (loc x j))
    (Finset.mem_univ k))

theorem depth_witness (hf : F.Nonempty) (periodic : Bool) (loc : S → Point μ L) (x : S) :
    ∃ y ∈ F, depth periodic loc F x = (separation periodic loc x y:ℝ) := by
  rw [depth,dite_eq_left hf]
  exact Finset.exists_mem_eq_inf' _ _

theorem depth_le (periodic : Bool) (loc : S → Point μ L) (x : S) {y : S} (hy : y ∈ F) :
    depth periodic loc F x ≤ separation periodic loc x y := by
  rw [depth,dite_eq_left (show F.Nonempty from ⟨y,hy⟩)]
  exact Finset.inf'_le _ hy

theorem depth_nonneg (periodic : Bool) (loc : S → Point μ L) (F : Finset S) (x : S) :
    0 ≤ depth periodic loc F x := by
  unfold depth
  split
  · exact Finset.le_inf' _ _ (fun _ _ => Nat.cast_nonneg _)
  exact le_rfl

theorem buffer (hl : LocalBounds μ L periodic loc h) (F : Finset S) :
    Buffer h F (depth periodic loc F) μ.r := by
  have hr := zero_lt_one.trans_le μ.range_ge
  refine ⟨hr,depth_nonneg _ _ _,fun x hx => ?_,fun i x hx y hy => ?_⟩
  · exact le_antisymm ((depth_le periodic loc x hx).trans
      (separation_le le_rfl (by simp [distAxis,cycleDist]))) (depth_nonneg _ _ _ _)
  by_cases hf : F.Nonempty
  · obtain ⟨z,hz,he⟩ := depth_witness hf periodic loc y
    rw [he]
    apply (depth_le periodic loc x hz).trans
    apply separation_le (by positivity)
    intro k
    apply le_trans _ (add_le_add (axis_depth periodic loc y z k) ((hl.2.2 i).2 y hy x hx k))
    exact_mod_cast axis_tri periodic (loc z k) (loc y k) (loc x k)
  simp [depth,hf,hr.le]

theorem depth_region (hf : F.Nonempty) (periodic : Bool) (loc : S → Point μ L)
    {x : S} {r : ℝ} (hr : 0 ≤ r) :
    depth periodic loc F x ≤ r ↔ x ∈ region periodic loc F r := by
  constructor
  · intro h
    obtain ⟨y,hy,he⟩ := depth_witness hf periodic loc x
    exact mem_region.mpr ⟨y,hy,fun k => (axis_depth periodic loc x y k).trans
      (he.ge.trans h)⟩
  intro h
  obtain ⟨y,hy,hh⟩ := mem_region.mp h
  exact (depth_le periodic loc x hy).trans (separation_le hr hh)

end Propagation
end Barrier

