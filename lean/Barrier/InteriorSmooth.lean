import Barrier.InteriorApprox
noncomputable section
open Matrix TwoD TwoD.B Set MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier.Nested
open Multi
open SquareTrace Schatten
set_option linter.unusedSectionVars false
variable {A B D : Type} [Fintype A] [Fintype B] [Fintype D]
  [DecidableEq A] [DecidableEq B] [DecidableEq D]
variable {ρ σ τ X Y T U V : Op A} {a b c u v s t p q r : ℝ}
variable {f g : ℝ → Op A}

open Block Propagation
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
variable {H η ξ : Alg d} {B₀ : Block.Circuit d} {m : ℝ} {k : ℕ}

open Thermal Thermal.Visible
open scoped ComplexConjugate
variable {I : Type} [Fintype I] {P Q R : Finset S} {z : ℂ}
variable {J K : I → Alg d} {W G L M N : Alg d}

open Example
variable {Φ Ψ : ChannelSpace d}

open Thermal.Band Schedule
variable {μ : Micro} {n w : ℕ} {loc : S → Point μ n} {periodic : Bool}
variable {ℓ : S → ℕ} {h : Interaction d} {F U D₀ : Finset S}

theorem smooth_base (hh : Physical μ n periodic loc h R) (hs : Scale μ F R t k)
    (hd : (Fintype.card (Config d):ℝ) ≤ Real.exp (regionSize (uniformBounds μ) R))
    (hw : W.PosDef) (hp : Supported d Pᶜ W) :
    let H := centered h μ.β R
    let G := boltz (-(1/(2*(k:ℝ)))) H
    ∃ (a : ℝ) (B Y : Alg d), 0 < a ∧ Real.log a ≤ Real.exp (-t) ∧
      B.PosDef ∧ State (B^k) ∧ base H W k ≤ a • B ∧ Supported d Pᶜ Y ∧ B = G*Y*G ∧
      ‖QIT.mlog B‖ ≤ margin μ R t := by
  intro H G
  let s := 1/(2*(k:ℝ))
  have hk := hs.moment
  have ht : |s| ≤ 1 := by simpa [s] using hs.time
  have hH : H.IsHermitian := centered_herm _ _ _
  obtain ⟨N,hn,he⟩ := base_factor hH hw k hp
  have hr := zero_le_one.trans (μ.range_ge.trans hs.deep)
  have hG : ‖G‖ ≤ Real.exp (regionSize (uniformBounds μ) R) :=
    region_norm (b := uniformBounds μ) (n := (wide μ d).dim) hh.bounds.toBounded hs.time R
  have hL : ‖boltz s H‖ ≤ Real.exp (regionSize (uniformBounds μ) R) :=
    region_norm (b := uniformBounds μ) (n := (wide μ d).dim) hh.bounds.toBounded ht R
  exact smooth_test hk hr (regionSize_nonneg _ _) (boltz_herm hH (-s)) (boltz_herm hH s)
    (by simpa using boltz_cancel (-s) H) (boltz_cancel s H) hG hL hd
    (base_pd hw H (by omega)) (base_norm hw H hk) hn he

theorem entropy_adjacent (hh : Physical μ n periodic loc h R) (hs : Scale μ F R t k)
    (hd : (Fintype.card (Config d):ℝ) ≤ Real.exp (regionSize (uniformBounds μ) R))
    (hp : P ⊆ R) (hf : F ⊆ R) (hq : Q ⊆ R)
    (hi : region periodic loc F t ∩ R ⊆ P) (hj : region periodic loc Q μ.r ∩ R ⊆ F)
    (hw : W.PosDef) (hr : U ⊆ P)
    (ho : Optimal U D₀ (centered h μ.β R) W k Φ)
    (ho' : Optimal P D₀ (centered h μ.β R) W k Ψ) :
    let H := centered h μ.β R
    ∃ γ : Alg d, State γ ∧ γ.PosDef ∧ Supported d Qᶜ (QIT.mlog γ - H) ∧
      ‖QIT.mlog γ‖ ≤ k*margin μ R t + 1 ∧
      QIT.relEnt (density H (Φ W) k) γ ≤ k * Real.log (cost H (Ψ W) k / cost H (Φ W) k) + 1 := by
  intro H
  obtain ⟨a,B,Y,ha,h₁,hb,hσ,h₂,hy,hg,hl⟩ :=
    smooth_base hh hs hd (ho'.pd hw) (ho'.feasible.2 W)
  obtain ⟨T,hT,hT',hn⟩ := interior_approx hh hs hp hf hq hi hj hy hb hg hl
  have hc := (add_le_add_left (mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg k))
    (2*drift μ F R t k)).trans hs.charge
  obtain ⟨γ,hγ,hγ',h₃,h₄,h₅⟩ :=
    pair_comparison ho ho' hw hs.moment hr hb hσ ha h₂ hT hT' hn hc
  exact ⟨γ,hγ,hγ',h₃,h₄.trans (add_le_add
    (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _)) hs.error),h₅⟩

end Barrier.Nested


