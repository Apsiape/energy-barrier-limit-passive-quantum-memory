import Barrier.CutComparison
import Barrier.SegmentBound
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

/- Adapted from square-tori LaneB/Families, DOI 10.5281/zenodo.25365332. -/
theorem calc_sum {H : Op ι} (h : H.IsHermitian) (f : ℝ → ℂ) (V : τ → Op ι) :
    adCalc H f (∑ i, V i) = ∑ i, adCalc H f (V i) := by
  apply (rotate h.eigenvectorUnitary).injective
  change rotate h.eigenvectorUnitary _ = rotate h.eigenvectorUnitary _
  rw [map_sum]
  ext i j
  simp only [mode_calc h,map_sum,Matrix.sum_apply,Finset.mul_sum]

theorem cut_sum {H : Op ι} (h : H.IsHermitian) (V : τ → Op ι) {y : ℝ} (hy : |y| ≤ 1/2) :
    cutIntegral y H (∑ i, V i) = ∑ i, cutIntegral y H (V i) := by
  apply (rotate h.eigenvectorUnitary).injective
  change rotate h.eigenvectorUnitary _ = rotate h.eigenvectorUnitary _
  rw [map_sum]
  ext i j
  simp only [generator_entry h _ i j hy,map_sum,Matrix.sum_apply,Finset.mul_sum]


def sitePrice (μ : Micro) (m : ℕ) (q y : ℝ) :=
  localPrice μ (Finset.univ : Finset (Fin m)) q y

def siteDiff (μ : Micro) (m : ℕ) (q y : ℝ) :=
  diffPrice μ (Finset.univ : Finset (Fin m)) q y

theorem line_nonneg (y v : ℝ) : 0 ≤ LightCone.moment volume (lineK y) v :=
  integral_nonneg fun _ => by positivity

theorem price_nonneg (μ : Micro) (P : Finset S) (q y : ℝ) :
    0 ≤ localPrice μ P q y :=
  mul_nonneg (by unfold frontCost; positivity) (line_nonneg _ _)

theorem sitePrice_nonneg (μ : Micro) (m : ℕ) (q y : ℝ) : 0 ≤ sitePrice μ m q y :=
  price_nonneg _ _ _ _

theorem price_le (h : P.card ≤ m) (μ : Micro) (q y : ℝ) :
    localPrice μ P q y ≤ sitePrice μ m q y := by
  apply mul_le_mul_of_nonneg_right _ (line_nonneg _ _)
  simp only [frontCost,Finset.card_univ,Fintype.card_fin]
  gcongr

theorem diff_le (h : P.card ≤ m) (μ : Micro) (q y : ℝ) :
    diffPrice μ P q y ≤ siteDiff μ m q y := by
  unfold siteDiff diffPrice
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.sqrt_le_sqrt
  refine mul_le_mul ?_ (price_le h _ _ _) (price_nonneg _ _ _ _)
    (mul_nonneg (listCost_nonneg _ _) (line_nonneg _ _))
  apply mul_le_mul_of_nonneg_right _ (line_nonneg _ _)
  have hJ := zero_le_one.trans (uniformBounds μ).hJ
  simp only [listCost,Finset.card_univ,Fintype.card_fin]
  gcongr

theorem grow_radius {z : Point μ L} (hp : P ⊆ Planar.radius periodic loc z w) (n : ℕ) :
    balls periodic loc R P n ⊆ Planar.radius periodic loc z (w+n) := by
  intro x hx
  obtain ⟨a,ha,he⟩ := mem_region.mp (Finset.mem_inter.mp hx).1
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun i => ?_⟩
  have h₁ := (Finset.mem_filter.mp (hp ha)).2 i
  have h₂ : distAxis periodic (loc a i) (loc x i) ≤ n := Nat.cast_le.mp (he i)
  have h₃ : distAxis periodic (loc x i) (loc a i) = distAxis periodic (loc a i) (loc x i) := by
    cases periodic <;> simp only [distAxis,cycleDist,Bool.false_eq_true,ite_false,ite_true] <;> omega
  exact (axis_tri periodic _ (loc a i) _).trans (by omega)

end Barrier.Thermal

