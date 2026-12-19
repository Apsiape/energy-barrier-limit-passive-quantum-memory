import Barrier.BandWave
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

theorem Front.charge (a : Front B periodic loc h I lines)
    (hh : Physical μ L periodic loc h R) :
    ∑ i, ‖terms h μ.β I i‖ ≤ I.card * B.J := by
  apply (Finset.sum_le_sum (fun i _ => a.norm hh i)).trans_eq
  simp [nsmul_eq_mul]

theorem Front.visible (a : Front B periodic loc h D lines)
    (hh : Physical μ L periodic loc h R) (hD : μ.D = 2)
    (hp : P ⊆ R) (hi : Contained h I P) (hd : Contained h D P) (hx : Disjoint I D)
    (he : Supported d Z₀ᶜ E) (hu : D.card * B.J ≤ q) :
    OnBand B periodic loc Z₀ q (omega E (total h μ.β I) (total h μ.β D)) := by
  have hv : (∑ i, terms h μ.β D i).IsHermitian := by rw [terms_eq]; exact total_herm _ _ _
  have hr := blended hh hp hi hd hx
  rw [← terms_eq h μ.β D] at hr ⊢
  exact band_bound hD (a.roots hh hd) (total_herm _ _ _) hv hr
    ((norm_sum_le _ _).trans ((a.charge hh).trans hu)) he

def price (B : Layout) (μ : Micro) (n : ℕ) (j : ℝ) :=
  B.price μ * n * Real.exp (-(B.rate μ)*j)

theorem comparison (hh : Physical μ L periodic loc h R) (hD : μ.D = 2)
    (hx : Disjoint I D) (a : Front B periodic loc h (I ∪ D) lines)
    (hd : Apart periodic loc h I D j)
    {s p : ℝ} (hs : 0 ≤ s) (ht : s ≤ B.duration μ) (hj : 0 ≤ j)
    (he : price B μ I.card j ≤ 1/2) (hp : 1 < p) :
    let ε := price B μ I.card j
    let σ := Layout.modifiedWeight (total h μ.β Iᶜ) (total h μ.β (I ∪ D)ᶜ) (total h μ.β I)
    σ.PosDef ∧ ∀ M : Alg d,
      sn p (M * positivePower σ s) ≤ (1+6*ε)*sn p (M * boltz s (μ.β • energy h)) ∧
      sn p (M * boltz s (μ.β • energy h)) ≤ (1+6*ε)*sn p (M * positivePower σ s) := by
  have hv : (∑ i, terms h μ.β I i).IsHermitian := by rw [terms_eq]; exact total_herm _ _ _
  have hu : total h μ.β Iᶜ + ∑ i, terms h μ.β I i = μ.β • energy h := by
    rw [terms_eq,total_compl,sub_add_cancel]
  have h₀ := Layout.weight_comparison hD (interfaces hh hx a hd) (total_herm _ _ _)
    (total_herm _ _ _) hv hu hs ht hj (by rwa [Fintype.card_coe]) hp
  rw [terms_eq,Fintype.card_coe] at h₀
  exact h₀

end Band
end Barrier.Thermal


