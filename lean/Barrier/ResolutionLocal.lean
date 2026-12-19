import Barrier.ResolutionScale
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
open TwoD TwoD.B
namespace Barrier.Resolution
open Shell Shell.Plane Wide
open Schatten Propagation SquareTrace
set_option linter.unusedSectionVars false
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S} {h : Interaction d}
variable {μ : Micro} {L : ℕ} {periodic : Bool} {loc : S → Point μ L}
variable {R P X Y Q F : Finset S} {w u v : ℝ} {i j m : ℕ} {ρ σ : Alg d}

variable {A B C D : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]

variable {E G I J : Type} [Fintype E] [Fintype G] [Fintype I] [Fintype J]
  [DecidableEq E] [DecidableEq G] [DecidableEq I] [DecidableEq J]
variable {Z : ℕ → Finset S} {n : ℕ}
open Register RingRecord DoubleCut


open Thermal.Band.PlanarScale
variable {H C₀ c₀ : ℝ} {W N : ℕ} {U : Finset S}

def LocalLaw (μ : Micro) (C₀ c₀ : ℝ) (h₀ : ℕ) : Prop :=
  let H : ℝ := 2+h₀
  let W := Plane.width c₀ H
  let p := Plane.exponent μ C₀ c₀ H
  ∀ {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
    {L : ℕ} {periodic : Bool} {loc : S → Point μ L} {h : Interaction d} {R : Finset S},
  Physical μ L periodic loc h R → ∀ (V : Set (Point μ L)), PieceShape μ L W H V →
    let P := occupied loc R V
    let U := tests periodic loc R V (outer μ C₀ c₀ H)
    let Z := zone periodic loc R P W
    ∀ {A B C D E G I J : Type}
      [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E] [Fintype G] [Fintype I] [Fintype J]
      [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
      [DecidableEq E] [DecidableEq G] [DecidableEq I] [DecidableEq J]
      (a : Register d P A) (b : Register d (gap P (Z 1)) B)
      (c : Register d (gap (Z 1) (Z 2)) C) (f : Register d (gap (Z 2) (Z 4)) D)
      (g : Register d (gap (Z 4) (Z 6)) E) (k : Register d (gap (Z 6) (Z 8)) G)
      (t : Register d (Z 8)ᶜ (I × J)) (T : Tests d)
      (ρ : Alg d), State ρ →
      let τ := live (chains periodic loc R W V) a b c f g k t ρ
      State τ ∧ rankOne τ ≤ ((h₀:ℝ)^(4*(μ.D+4)))⁻¹ +
        constant μ C₀ c₀ * (h₀:ℝ)^(degree μ C₀ c₀) *
          Real.exp (constant μ C₀ c₀ * (1/p) * factor μ h₀) *
          testSum p T (μ.β • energy h) ρ U ^ (1/32:ℝ)


theorem Valid.local_law {h₀ : ℕ} (q : Valid μ C₀ c₀ (2+h₀)) (h₁ : 1 ≤ h₀) :
    LocalLaw μ C₀ c₀ h₀ := by
  intro S _ _ d L periodic loc h R hh V hs P U Z
    A B C D E G I J _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a b c f g k t T ρ hρ
  have hn : ((Z 16).card:ℝ) ≤ (2+(h₀:ℝ))^(μ.D+1) :=
    (Nat.cast_le.mpr (Finset.card_le_card (zone_test (by unfold radius Wide.reach; omega)))).trans
      (q.count hh hs)
  obtain ⟨ht,hb⟩ := spatial_remainder (chains periodic loc R _ V) a b c f g k t hh hρ
    q.data.positive q.collar (Nat.le_ceil _) q.scale q.lower q.upper rfl hn
  have hH : (1:ℝ) ≤ h₀ := by exact_mod_cast h₁
  have hpos := zero_lt_one.trans_le hH
  have hp : 0 < Plane.exponent μ C₀ c₀ (2+h₀) := by
    unfold Plane.exponent
    linarith [q.data.power]
  refine ⟨ht,hb.trans (add_le_add ?_ ((q.estimate hh hs T hρ).trans
    (mul_le_mul_of_nonneg_right (to_resolution μ C₀ c₀ hH hp)
      (Real.rpow_nonneg (testSum_nn _ _ _ _ _) _))))⟩
  apply inv_anti₀ (by positivity)
  exact pow_le_pow_left₀ hpos.le (by linarith) _

theorem broad_static (μ : Micro) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ C₀ ≥ threshold μ, ∀ c₀ ≥ c₁,
      ∀ᶠ h₀ : ℕ in atTop, LocalLaw μ C₀ c₀ h₀ := by
  refine ⟨Wide.minimum μ,Wide.minimum_pos μ,fun C₀ hC c₀ hc => ?_⟩
  have ht : Tendsto (fun h₀ : ℕ => 2+(h₀:ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2))
      tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (valid hC hc),eventually_ge_atTop (1:ℕ)] with h₀ q hh
  exact q.local_law hh

end Barrier.Resolution


