import Barrier.EchoScale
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

variable {n : ℕ}

def step (μ : Micro) := ⌈μ.r⌉₊

theorem step_ge (μ : Micro) : μ.r ≤ step μ := Nat.le_ceil _

theorem bracket_supported (hh : Physical μ L periodic loc h R)
    (hx : Supported d (balls periodic loc R P n) X) :
    Supported d (balls periodic loc R P (n + step μ)) (bracket (μ.β • energy h) X) := by
  let Z := balls periodic loc R P
  have ht : Localizes (Z n) X := by obtain ⟨A,rfl⟩ := hx; exact embed_local _ _
  have hm := support_mono hx (balls_mono _ _ _ _ (Nat.le_add_right n (step μ)))
  rw [bracket_sum h _ _ _ ht]
  apply support_iff_miss.mpr
  intro x hx' a b
  show _ * _ = _ * _
  rw [Matrix.sum_mul,Matrix.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  obtain ⟨y,hy,hi'⟩ := Finset.mem_biUnion.mp hi
  obtain ⟨v,hv,hv'⟩ := mem_region.mp (Finset.mem_inter.mp hy).1
  have he : h.supp i ⊆ Z (n + step μ) := by
    intro k hk
    refine Finset.mem_inter.mpr ⟨mem_region.mpr ⟨v,hv,fun l => ?_⟩,hh.live i hk⟩
    have h₁ : distAxis periodic (loc v l) (loc y l) ≤ n := Nat.cast_le.mp (hv' l)
    have h₂ : distAxis periodic (loc y l) (loc k l) ≤ step μ :=
      Nat.cast_le.mp (((hh.bounds.2.2 i).2 y (Finset.mem_filter.mp hi').2 k hk l).trans (step_ge μ))
    exact Nat.cast_le.mpr ((axis_tri periodic _ (loc y l) _).trans (Nat.add_le_add h₁ h₂))
  have hc := (support_iff_miss.mp (support_mono (h.localTerm i) he) x hx' a b).smul_left μ.β
  have hd := support_iff_miss.mp hm x hx' a b
  exact ((hc.mul_left hd).sub_left (hd.mul_left hc)).eq

theorem iterate_supported (hh : Physical μ L periodic loc h R) (hp : P ⊆ R)
    (hx : Supported d P X) (n : ℕ) :
    Supported d (balls periodic loc R P (n*step μ)) ((ad (μ.β • energy h)^n) X) := by
  induction n with
  | zero =>
    rw [pow_zero,one_apply_eq_self]
    exact support_mono hx (clip_contains periodic loc hp (Nat.cast_nonneg _))
  | succ n ih =>
    rw [pow_succ',mul_apply_eq_comp,Nat.succ_mul]
    exact bracket_supported hh ih

theorem remote_commute (h : Interaction d) (a : ℝ) (hx : Supported d U X) :
    Commute (distant h a U) X := by
  obtain ⟨A,rfl⟩ := hx
  show _ * _ = _ * _
  rw [distant,Matrix.sum_mul,Matrix.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split
  · next hi => exact ((local_commute (term_local h i) hi A).smul_left a).eq
  simp

theorem ad_agree (he : agree h h' μ.β U) (hx : Supported d U X) :
    ad (μ.β • energy h) X = ad (μ.β • energy h') X := by
  have aux (h : Interaction d) :
      ad (μ.β • energy h - distant h μ.β U) X = ad (μ.β • energy h) X := by
    rw [ad_apply,ad_apply,bracket,bracket,sub_mul,mul_sub,(remote_commute h μ.β hx).eq]
    abel
  rw [← aux h,← aux h',show μ.β • energy h - distant h μ.β U =
    μ.β • energy h' - distant h' μ.β U from he]

theorem iterate_agree (hh : Physical μ L periodic loc h R)
    (he : agree h h' μ.β (region periodic loc P j ∩ R))
    (hp : P ⊆ R) (hx : Supported d P X) (hn : ((n*step μ:ℕ):ℝ) ≤ j) :
    (ad (μ.β • energy h)^n) X = (ad (μ.β • energy h')^n) X := by
  induction n with
  | zero => rw [pow_zero,pow_zero]
  | succ n ih =>
    have he' : ((n*step μ:ℕ):ℝ) ≤ j :=
      (Nat.cast_le.mpr (Nat.mul_le_mul_right _ (Nat.le_succ n))).trans hn
    rw [pow_succ',pow_succ',mul_apply_eq_comp,mul_apply_eq_comp,← ih he']
    exact ad_agree he (support_mono (iterate_supported hh hp hx n)
      (Finset.inter_subset_inter (region_mono _ _ _ he') (Finset.Subset.refl _)))

end Barrier.Thermal

