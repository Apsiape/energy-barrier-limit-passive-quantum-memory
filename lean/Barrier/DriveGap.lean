import Barrier.DriveLists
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




variable {A₀ B₀ G₀ : ℝ → Alg d} {C D : ℝ}

variable {K K' : Alg d}

variable {z z' : Point μ L} {Y : Alg d} {u s : ℝ}

variable {A₁ B₁ G₁ : ℝ → Alg d} {C₁ D₁ q₁ q₂ p E F : ℝ}

variable {n : ℕ}

variable {g₀ : Interaction d} {H' : Alg d}

namespace Layout
variable {B : Layout}

def lossA (B : Layout) (μ : Micro) := loss B.N B.w B.M (B.lowA μ)

def gainA (B : Layout) (μ : Micro) (q : ℝ) :=
  amp B.N B.w B.M 0 (B.lowA μ) (B.highA μ) * B.doublePrice μ q

theorem gainA_nonneg (B : Layout) (μ : Micro) (q : ℝ) : 0 ≤ B.gainA μ q :=
  mul_nonneg (amp_nonneg _ _ _ _ _ _) (B.doublePrice_nonneg _ _)

theorem lossA_nonneg (B : Layout) (μ : Micro) : 0 ≤ B.lossA μ :=
  mul_nonneg (by norm_num : (0:ℝ) ≤ 24)
    (loadBound_nonneg _ _ _ (B.singlePrice_nonneg _ _))

theorem Interfaces.change (hD : μ.D = 2)
    (hr : B.Interfaces periodic loc R g₀ K K' j root lines V T)
    (ha : Path (kickedA (μ.β • energy g₀) s K' (∑ i, V i)) A₀ B₀)
    (hs : s ∈ Set.Icc (0:ℝ) (1/2)) (hu : s ≤ B.echoTime μ 0)
    (hw : s ≤ B.echoTime μ (B.finalRate μ)) (ht' : s ≤ B.pairTime μ q)
    (hq : B.lossA μ ≤ q) (hj : 0 ≤ j) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ‖carry A₀ B₀ t 1 (kickedA (μ.β • energy g₀) s K (∑ i, V i) t -
      kickedA (μ.β • energy g₀) s K' (∑ i, V i) t)‖ ≤
      Fintype.card τ * B.gainA μ q * Real.exp (-q*j) := by
  obtain ⟨h,h',hh,hh',he,he',hl,hl',hg,hf⟩ := hr.lists t ht
  have hq' := (B.lossA_nonneg μ).trans hq
  have hseg := hr.segments hD hs hu hw
  rw [carry_sub,norm_sub_rev,← carry_sub,kickedA,kickedA,genA,genA,he',he,
    calc_sum (energy_herm _ _) cutA V,calc_sum (energy_herm _ _) cutA V,kick_sum,kick_sum,
    ← Finset.sum_sub_distrib,carry_sum]
  apply (norm_sum_le _ _).trans
  apply le_trans (b := ∑ _ : τ, B.gainA μ q * Real.exp (-q*j))
  · refine Finset.sum_le_sum fun i _ => ?_
    obtain ⟨hne,hc,hp,hb,hx⟩ := hr.support i
    have hc' := B.double_A hD hr.full hh hh' hl hl' (hf i) (hg i) hj hq' hs ht'
      (hr.norm i) hp hne hb hc hx
    let Z := Planar.radius periodic loc (root i)
    have hz : ∀ n, Z n ⊆ Planar.radius periodic loc (root i) (0+n) := by
      intro n; rw [zero_add]
    apply (ha.shell_bound hD (B.singlePrice_nonneg _ _) (B.singlePrice_nonneg _ _)
      hseg hz (shell_supported (radius_mono _ _ _) _)
        (radial_sum _ _ _ _) ht ⟨ht.2,le_rfl⟩ hq).trans
    rw [gainA,mul_assoc]
    exact mul_le_mul_of_nonneg_left hc' (amp_nonneg _ _ _ _ _ _)
  simp [mul_assoc]

end Layout
end Barrier.Thermal

