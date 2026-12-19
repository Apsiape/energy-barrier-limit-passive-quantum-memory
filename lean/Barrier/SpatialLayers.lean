import Barrier.RelativeTruncation

noncomputable section
open Matrix TwoD Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier
set_option linter.unusedSectionVars false
variable {A B S : Type} [Fintype A] [Fintype B] [Fintype S]
  [DecidableEq A] [DecidableEq B] [DecidableEq S]


open SquareTrace
namespace Schatten
variable {p q : ℝ} {X Y : Op A}

open TwoD.B
variable {d : Sites S} {P : Finset S}
variable {b : Bounds} {β : ℝ} {h : Interaction d} {s : ℝ}

open NormedSpace
variable {F : Super (Config d)} {a : ℝ}
variable {U : Finset S} {j : ℕ}


variable {μ : Micro} {L : ℕ} {periodic : Bool} {loc : S → Point μ L}

theorem axis_tri (periodic : Bool) (x y z : Fin L) :
    distAxis periodic x z ≤ distAxis periodic x y + distAxis periodic y z := by
  cases periodic <;> simp only [distAxis,cycleDist,Bool.false_eq_true,ite_false,ite_true] <;> omega

def region (periodic : Bool) (loc : S → Point μ L) (P : Finset S) (w : ℝ) : Finset S :=
  Finset.univ.filter fun x => ∃ y ∈ P, ∀ k, (distAxis periodic (loc y k) (loc x k) : ℝ) ≤ w

theorem mem_region {x : S} {w : ℝ} :
    x ∈ region periodic loc P w ↔
      ∃ y ∈ P, ∀ k, (distAxis periodic (loc y k) (loc x k) : ℝ) ≤ w := by
  simp [region]

theorem region_mono (periodic : Bool) (loc : S → Point μ L) (P : Finset S) :
    Monotone (region periodic loc P) := by
  intro u v huv x hx
  obtain ⟨y,hy,h⟩ := mem_region.mp hx
  exact mem_region.mpr ⟨y,hy,fun k => (h k).trans huv⟩

theorem region_contains (periodic : Bool) (loc : S → Point μ L) (P : Finset S)
    {w : ℝ} (hw : 0 ≤ w) : P ⊆ region periodic loc P w := by
  intro x hx
  exact mem_region.mpr ⟨x,hx,fun k => by simp [distAxis,cycleDist,hw]⟩

def spatial_layers (hl : LocalBounds μ L periodic loc h) (P : Finset S)
    {w : ℝ} (hw : ((j:ℝ)+1)*μ.r ≤ w) :
    Layers h P (region periodic loc P w) j where
  layer k := region periodic loc P (((k:ℝ)+1)*μ.r)
  start i _ hd x hx := by
    obtain ⟨y,hy,hp⟩ := Finset.not_disjoint_iff.mp hd
    exact mem_region.mpr ⟨y,hp,fun k => by simpa using (hl.2.2 i).2 y hy x hx k⟩
  mono := by
    intro k n hkn
    apply region_mono
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right hkn 1)
      (zero_le_one.trans μ.range_ge)
  nextLayer t i hd x hx := by
    obtain ⟨y,hy,hy'⟩ := Finset.not_disjoint_iff.mp hd
    obtain ⟨z,hz,hg⟩ := mem_region.mp hy'
    refine mem_region.mpr ⟨z,hz,fun k => ?_⟩
    have ht : (distAxis periodic (loc z k) (loc x k) : ℝ) ≤
        distAxis periodic (loc z k) (loc y k) + (distAxis periodic (loc y k) (loc x k) : ℝ) := by
      exact_mod_cast axis_tri periodic (loc z k) (loc y k) (loc x k)
    apply ht.trans
    apply (add_le_add (hg k) ((hl.2.2 i).2 y hy x hx k)).trans_eq
    push_cast
    ring
  stop := region_mono _ _ _ hw

end Schatten
end Barrier

