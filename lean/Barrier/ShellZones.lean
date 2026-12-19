import Barrier.PlanarPatch
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
open TwoD TwoD.B
namespace Barrier.Shell
open Schatten Propagation SquareTrace
set_option linter.unusedSectionVars false
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S} {h : Interaction d}
variable {μ : Micro} {L : ℕ} {periodic : Bool} {loc : S → Point μ L}
variable {R P X Y Q F : Finset S} {w u v : ℝ} {i j m : ℕ} {ρ σ : Alg d}

def zone (periodic : Bool) (loc : S → Point μ L) (R P : Finset S) (w : ℝ) (i : ℕ) :=
  region periodic loc P (i*w) ∩ R

theorem zone_sub : zone periodic loc R P w i ⊆ R := Finset.inter_subset_right

theorem zone_mono (hw : 0 ≤ w) (hij : i ≤ j) :
    zone periodic loc R P w i ⊆ zone periodic loc R P w j :=
  Finset.inter_subset_inter (region_mono _ _ _ (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr hij) hw)) (Finset.Subset.refl _)

theorem zone_base (hw : 0 ≤ w) (hp : P ⊆ R) :
    P ⊆ zone periodic loc R P w i :=
  clip_contains _ _ hp (by positivity)

theorem zone_expand (hX : X ⊆ zone periodic loc R P w i) (h : i*w+u ≤ j*w) :
    region periodic loc X u ∩ R ⊆ zone periodic loc R P w j :=
  Finset.inter_subset_inter ((region_trans (hX.trans Finset.inter_subset_left)).trans
    (region_mono _ _ _ h)) (Finset.Subset.refl _)

theorem zone_far (hw : 0 ≤ w) (hX : X ⊆ zone periodic loc R P w i) (hij : i < j) :
    ∀ x ∈ X, x ∉ region periodic loc ((zone periodic loc R P w j)ᶜ ∩ R) w := by
  have hh : (i:ℝ)*w+w ≤ j*w := by
    have hn : (i:ℝ)+1 ≤ j := by exact_mod_cast hij
    linarith [mul_le_mul_of_nonneg_right hn hw]
  intro x hx he
  obtain ⟨y,hy,hxy⟩ := mem_region.mp he
  obtain ⟨ha,hb⟩ := Finset.mem_inter.mp hy
  apply Finset.mem_compl.mp ha
  exact zone_expand hX hh (Finset.mem_inter.mpr
    ⟨mem_region.mpr ⟨x,hx,fun k => by rw [Thermal.Band.axis_symmetric];exact hxy k⟩,hb⟩)

theorem outside (h : X ⊆ Y) : Disjoint X Yᶜ :=
  Finset.disjoint_left.mpr fun _ hx hy => Finset.mem_compl.mp hy (h hx)

def cut (d : Sites S) (h : X ⊆ Y) := siteGrouping d (outside h)

def info (ρ : Alg d) (h : X ⊆ Y) := cmi (ρ.submatrix (cut d h) (cut d h))

def tail (μ : Micro) (n : ℕ) (w : ℝ) :=
  let a := uniformBounds μ
  markovScale a * (n * Real.exp (-markovRate a μ.r * w))

def noise (μ : Micro) (n : ℕ) (w ε : ℝ) :=
  tail μ n w + 12*(1+n*(μ.dim:ℝ))*ε^(3/4:ℝ)

end Barrier.Shell


