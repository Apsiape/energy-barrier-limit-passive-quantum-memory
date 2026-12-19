import Barrier.LevelBudget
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





open Visible
namespace Band
variable {B : Layout} {I D F G : Finset (Fin h.count)} {β : ℝ} {Y E : Alg d} {Z₀ : Finset S}

variable {ℓ : S → ℕ} {g a₀ a₁ a₂ : ℕ} {x y : S} {i : Fin h.count}

variable {p r₀ c₀ e₀ δ ε : ℝ} {n : ℕ}

theorem Budget.weight (b : Budget B μ g n p r₀ c₀ e₀ δ ε)
    (a : Cover B periodic loc R ℓ g lines)
    (hl : Lipschitz periodic loc R ℓ) (hh : Physical μ L periodic loc h R)
    (hD : μ.D = 2) (hg : Scale μ g) (hc : (allCuts h ℓ g).card ≤ n) :
    let V := changeUnitary h R ℓ g μ.β
    let W := entranceWeight h R ℓ g μ.β * exitWeight h R ℓ g μ.β
    let σ := V * bandWeight (total h μ.β (middle h R ℓ g)) W * Vᴴ
    ∀ M : Alg d,
      sn p (M * positivePower σ (1/p)) ≤ (1+6*δ)*sn p (M * boltz (1/p) (μ.β • energy h)) ∧
      sn p (M * boltz (1/p) (μ.β • energy h)) ≤ (1+6*δ)*sn p (M * positivePower σ (1/p)) := by
  have h₁ : (edges h ℓ g).card ≤ n :=
    (Finset.card_le_card (Finset.subset_union_left.trans edge_subset)).trans hc
  have h₂ := b.price_le h₁
  have h₃ := a.comparison hl hh hD hg (one_div_pos.mpr (zero_lt_one.trans b.power)).le b.short
    (h₂.trans b.factorSmall) b.power
  dsimp only
  rw [← change_weight hl hh hg]
  intro M
  obtain ⟨h₄,h₅⟩ := h₃.2 M
  have hn : 1+6*price B μ (edges h ℓ g).card g ≤ 1+6*δ := by gcongr
  exact ⟨h₄.trans (mul_le_mul_of_nonneg_right hn (Schatten.nonneg _ _)),
    h₅.trans (mul_le_mul_of_nonneg_right hn (Schatten.nonneg _ _))⟩

set_option maxHeartbeats 800000 in
theorem Budget.remove (b : Budget B μ g n p r₀ c₀ e₀ δ ε)
    (a : Cover B periodic loc R ℓ g lines)
    (hl : Lipschitz periodic loc R ℓ) (hh : Physical μ L periodic loc h R)
    (hD : μ.D = 2) (hg : Scale μ g) (hc : (allCuts h ℓ g).card ≤ n)
    (hJ : P ⊆ below R ℓ (96*g)) (hR : below R ℓ (204*g) ⊆ U) :
    ∃ Λ, Removes P U p (1/p) (μ.β • energy h) (removalCost δ ε) Λ := by
  have hn := zero_lt_one.trans b.power
  have hj := B.nonneg
  have h₀ : (edges h ℓ g).card ≤ n :=
    (Finset.card_le_card (Finset.subset_union_left.trans edge_subset)).trans hc
  obtain ⟨h₁,h₂⟩ := both_visible a hl hh hg hD
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h₀) hj)
  have hL := entrance_support hl hh hg μ.β
  have hR' := exit_support hl hh hg μ.β
  have h₃ := support_prod (support_mono hL Finset.subset_union_left)
    (support_mono hR' Finset.subset_union_right)
  have hr := zero_le_one.trans b.cutoff
  have hu : 0 ≤ (n:ℝ)*B.J := by positivity
  have h₄ := first_estimate a hl hh hg h₁ h₃ hu b.first_nonneg
    ((mul_le_mul_of_nonneg_left (wave_le a hl hh hc (a₀ := 168*g) (by simp [levels]))
      (by positivity : 0 ≤ 2*r₀)).trans b.first) b.echo
  have h₅ := second_estimate a hl hh hg h₂ hR' hu b.cutoff b.positive
    ((wave_le a hl hh hc (a₀ := 132*g) (r₀ := r₀) (by simp [levels])).trans b.second)
    b.small b.global b.disk
  obtain ⟨ha,hb⟩ := both_after (ℓ := ℓ) hh g μ.β
  have hV := change_support hl hh hg μ.β
  have hP : P ⊆ exitZone R ℓ g := by
    intro x hx
    have he := mem_below.mp (hJ hx)
    exact mem_below.mpr ⟨he.1,by omega⟩
  have hE : (entranceWeight h R ℓ g μ.β).PosDef :=
    (both_tubes hl hh hg μ.β).2.omega_positive _
  have hZ := working_area (R := R) (ℓ := ℓ) (g := g) |>.trans hR
  have hD' : Disjoint (outerEnd R ℓ g) (below R ℓ (168*g)) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    simp only [outerEnd,entrance,outerTube,Finset.mem_union,mem_above,mem_slice,mem_below] at hx hy
    omega
  have ht : below R ℓ (168*g) ⊆ belt R ℓ g ∪ exitZone R ℓ g := by
    intro x hx
    simp only [belt,exitZone,Finset.mem_union,mem_slice,mem_below] at hx ⊢
    grind
  exact band_removal (total_herm _ _ _) (total_herm _ _ _) (middle_in.support _)
    (first_in.support _) exit_away hE h₂.positive hL (support_mono hR' exit_after.1) hD'
    (ends_disjoint.symm.mono_left Finset.subset_union_left) ht ha hb
    (support_mono hR' exit_after.2) first_away.1 first_away.2 h₄ b.tail h₅
    hP (Finset.subset_union_left.trans hZ) (change_unit _ _ _ _ _)
    (support_mono hV (Finset.subset_union_right.trans hZ))
    (disjoint_outer (tubes_away.mono_left hJ) hV)
    (one_div_pos.mpr hn) b.halfTime (one_div_mul_cancel hn.ne')
    ((price_nonneg _ _ _ _).trans b.factor) b.recovery b.recoverySmall b.column b.order
    (b.weight a hl hh hD hg hc)

end Band
end Barrier.Thermal


