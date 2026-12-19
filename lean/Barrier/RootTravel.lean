import Barrier.FarBins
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


variable {A B G A' B' G' : ℝ → Op ι}

variable {A₀ B₀ G₀ : ℝ → Alg d} {C D : ℝ}

variable {K K' : Alg d}

variable {z z' : Point μ L} {Y : Alg d} {u s : ℝ}

variable {A₁ B₁ G₁ : ℝ → Alg d} {C₁ D₁ q₁ q₂ p E F : ℝ}

/-- Transport an expansion at any centre between two ordered times. -/
def Travel (periodic : Bool) (loc : S → Point μ L)
    (A B : ℝ → Alg d) (p q C : ℝ) :=
  ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ u ∈ Set.Icc t (1:ℝ), ∀ (z : Point μ L) (X : Alg d),
    radial periodic loc z q (carry A B t u X) ≤ C * radial periodic loc z p X

theorem Path.travel (hD : μ.D = 2) (ha : Path G₀ A₀ B₀)
    (hc : 0 ≤ C) (hd : 0 ≤ D) (hq : 0 ≤ q)
    (hg : UsesSegments periodic loc N w M C D (q+1) G₀) :
    Travel periodic loc A₀ B₀ (spread N w M C q) q (growth N w M C D) :=
  fun _ ht _ hu z X => ha.radial_bound hD hc hd hq hg z X ht hu

def FarExpansion (periodic : Bool) (loc : S → Point μ L) (z : Point μ L)
    (N w M : ℕ) (j p E : ℝ) (X : Alg d) :=
  ∃ (τ : Type) (_ : Fintype τ) (root : τ → Point μ L) (lines : Finset (Bool × Fin L))
    (V : τ → Alg d), X = ∑ i, V i ∧ Multiplicity root M ∧ NearAxes periodic root lines w ∧
      lines.card ≤ N ∧ (∀ i, Separated periodic (root i) z j) ∧
      ∀ i, radial periodic loc (root i) p (V i) ≤ E

theorem Travel.far (ha : Travel periodic loc A₀ B₀ p q C) (hc : 0 ≤ C)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (hu : u ∈ Set.Icc t (1:ℝ))
    (he : FarExpansion periodic loc z N w M j p E X) :
    FarExpansion periodic loc z N w M j q (C*E) (carry A₀ B₀ t u X) := by
  obtain ⟨τ,hτ,root,lines,V,rfl,hm,hl,hn,hs,hv⟩ := he
  exact ⟨τ,hτ,root,lines,fun i => carry A₀ B₀ t u (V i),
    carry_sum _ _ _ _ _ _,hm,hl,hn,hs,fun i =>
    (ha t ht u hu _ _).trans (mul_le_mul_of_nonneg_left (hv i) hc)⟩

theorem FarExpansion.bound (hD : μ.D = 2) (hq : 0 ≤ q)
    (he : FarExpansion periodic loc z N w M j (q+3) E X) (hE : 0 ≤ E) (Y : Alg d) :
    ‖bracket X Y‖ ≤ 4*loadBound N w M E * Real.exp (-q*j) * radial periodic loc z (q+3) Y := by
  obtain ⟨τ,hτ,root,lines,V,rfl,hm,hl,hn,hs,hv⟩ := he
  exact far_bins hD hm hl hn hs hq hv hE Y

theorem Path.far_change (hD : μ.D = 2) (ha : Path G₀ A₀ B₀) (hb : Path G₁ A₁ B₁)
    (h₀ : Travel periodic loc A₀ B₀ p (q+3) C) (h₁ : Travel periodic loc A₁ B₁ q₁ p D)
    (hc : 0 ≤ C) (hd : 0 ≤ D) (hE : 0 ≤ E) (hq : 0 ≤ q) (hs : s ∈ Set.Icc (0:ℝ) 1)
    (he : ∀ t ∈ Set.Icc (0:ℝ) s, FarExpansion periodic loc z N w M j p E (G₁ t-G₀ t))
    (X : Alg d) :
    ‖carry A₁ B₁ 0 s X - carry A₀ B₀ 0 s X‖ ≤
      (4*loadBound N w M (C*E) * (C*(D*radial periodic loc z q₁ X))) * Real.exp (-q*j) := by
  have hload := loadBound_nonneg N w M (mul_nonneg hc hE)
  have hX := radial_nonneg periodic loc z q₁ X
  refine ha.glide_bound hb X hs (by positivity) ?_
  intro t ht
  have ht' : t ∈ Set.Icc (0:ℝ) 1 := ⟨ht.1,ht.2.trans hs.2⟩
  have hs' : s ∈ Set.Icc t (1:ℝ) := ⟨ht.2,hs.2⟩
  apply ((h₀.far hc ht' hs' (he t ht)).bound hD hq (mul_nonneg hc hE) _).trans
  rw [mul_right_comm _ (C*_)]
  refine mul_le_mul_of_nonneg_left ((h₀ t ht' s hs' _ _).trans ?_) (by positivity)
  exact mul_le_mul_of_nonneg_left (h₁ 0 ⟨le_rfl,zero_le_one⟩ t ht' _ _) hc

end Barrier.Thermal

