import Barrier.VisibleBand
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

namespace Visible
variable {B : Layout} {M₀ : Alg d} {Z₀ : Finset S} {c u₀ : ℝ}

variable {P' I I' : Finset S} {D₀ E₀ F₀ : Alg d}

theorem ends_product (hk : K.IsHermitian) (hl : Tube P K H X) (hr : Tube P' K D₀ Y)
    (he : Supported d I E₀) (hf : Supported d I' F₀)
    (hd : Disjoint (I ∪ P) (I' ∪ P')) :
    omega (E₀+F₀) K (X+Y) = omega E₀ H X * omega F₀ D₀ Y := by
  have h₁ : Disjoint P P' := hd.mono Finset.subset_union_right Finset.subset_union_right
  have h₂ : Disjoint I I' := hd.mono Finset.subset_union_left Finset.subset_union_left
  have h₃ : Disjoint P I' := hd.mono Finset.subset_union_right Finset.subset_union_left
  have hb := (tube_split hk hl hr h₁ 1).2
  have hform : endFactor (E₀+F₀) K (X+Y) = endFactor E₀ H X * endFactor F₀ D₀ Y := by
    rw [endFactor,hb,boltz_out he (disjoint_outer h₂ hf),endFactor,endFactor]
    simp only [mul_assoc]
    rw [← mul_assoc (boltz _ F₀) (rightFlow _ _),
      ← (support_comm (hl.right_support 1) (boltz_support hf _) h₃).eq,mul_assoc]
  rw [omega,hform]
  exact disjoint_gram (hl.end_support he) (hr.end_support hf) hd

theorem ends_traced (hl : Tube P K H X) (he : Supported d I E₀)
    (hd : Disjoint (I ∪ P) (I' ∪ P'))
    (hb : OnBand B periodic loc Z₀ u₀ (omega E₀ H X * omega F₀ D₀ Y))
    (hz : Disjoint I' Z₀) :
    OnBand B periodic loc Z₀ u₀ (omega E₀ H X * averageOut I' (omega F₀ D₀ Y)) := by
  have ha := hb.average hz
  have hx : Disjoint I' (I ∪ P) := hd.symm.mono_left Finset.subset_union_left
  rwa [average_left (disjoint_outer hx (hl.omega_support he))] at ha

end Visible
end Barrier.Thermal

