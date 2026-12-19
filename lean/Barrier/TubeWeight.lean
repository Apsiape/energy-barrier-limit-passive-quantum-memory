import Barrier.TubeSplit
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

open SquareTrace
variable {K D E Y : Alg d} {G G' : ℝ → Alg d} {Q : Finset S}

def endFactor (K H X : Op ι) := boltz (1/2) K * rightFlow (genB H X) 1

def omega (K H X : Op ι) := endFactor K H X * (endFactor K H X)ᴴ

theorem omega_eq {K : Op ι} (hk : K.IsHermitian) (H X : Op ι) :
    let F := rightFlow (genB H X) 1
    omega K H X = boltz (1/2) K * F * Fᴴ * boltz (1/2) K := by
  rw [omega,endFactor,conjTranspose_mul,(boltz_herm hk _).eq,← mul_assoc]
  
theorem Tube.end_support {I : Finset S} (h : Tube P K H X) (he : Supported d I E) :
    Supported d (I ∪ P) (endFactor E H X) :=
  support_prod (support_mono (boltz_support he _) Finset.subset_union_left)
    (support_mono (h.right_support _) Finset.subset_union_right)

theorem Tube.omega_support {I : Finset S} (h : Tube P K H X) (he : Supported d I E) :
    Supported d (I ∪ P) (omega E H X) :=
  support_prod (h.end_support he) (support_adj (h.end_support he))

theorem Tube.omega_positive (h : Tube P K H X) (E : Alg d) : (omega E H X).PosDef := by
  have : Nonempty (Config d) := config_ne d
  exact gram_strict ((Matrix.isUnit_exp _).mul (right_unit (genB_cont h.herm h.localHerm) _))

theorem disjoint_gram {E F : Alg d} (he : Supported d P E) (hf : Supported d Q F)
    (hd : Disjoint P Q) :
    E * F * (E * F)ᴴ = E * Eᴴ * (F * Fᴴ) := by
  have hh := (support_comm (support_adj he) (support_prod hf (support_adj hf)) hd).eq
  rw [conjTranspose_mul,← mul_assoc,mul_assoc E F,mul_assoc E (F * Fᴴ),← hh,← mul_assoc]

theorem tube_weight {I J : Finset S} {Z F : Alg d}
    (hk : K.IsHermitian) (hl : Tube P K H X) (hr : Tube Q K D Y)
    (he : Supported d I E) (hf : Supported d J F) (hz : Supported d R Z)
    (hz' : Z.IsHermitian) (hd : Disjoint (I ∪ P) (J ∪ Q)) (ho : Disjoint R (I ∪ J)) :
    let L := leftFlow (genA H X) 1
    let V := leftFlow (genA D Y) 1
    let G := boltz (1/2) Z
    let r₁ := G * (omega E H X * omega F D Y) * G
    Layout.modifiedWeight (Z+(E+F)) K (X+Y) = L * V * r₁ * (L * V)ᴴ := by
  have h₁ : Disjoint P Q := hd.mono Finset.subset_union_right Finset.subset_union_right
  have h₂ : Disjoint I J := hd.mono Finset.subset_union_left Finset.subset_union_left
  have h₃ : Disjoint P J := hd.mono Finset.subset_union_right Finset.subset_union_left
  have h₄ : Supported d (I ∪ J) (E+F) := support_add (support_mono he Finset.subset_union_left)
    (support_mono hf Finset.subset_union_right)
  obtain ⟨ha,hb⟩ := tube_split hk hl hr h₁ 1
  have hform : Layout.modified (Z+(E+F)) K (X+Y) =
      leftFlow (genA H X) 1 * leftFlow (genA D Y) 1 *
        (boltz (1/2) Z * (endFactor E H X * endFactor F D Y)) := by
    rw [Layout.modified,ha,hb,boltz_out hz (disjoint_outer ho h₄),
      boltz_out he (disjoint_outer h₂ hf),endFactor,endFactor]
    simp only [mul_assoc]
    rw [← mul_assoc (boltz _ F) (rightFlow _ _),
      ← (support_comm (hl.right_support 1) (boltz_support hf _) h₃).eq,mul_assoc]
  dsimp only
  rw [Layout.modifiedWeight,hform,conjTranspose_mul,conjTranspose_mul (boltz _ Z),
    (boltz_herm hz' _).eq,← mul_assoc,← mul_assoc,
    ← mul_assoc _ (boltz _ Z) (endFactor _ _ _ * endFactor _ _ _),
    mul_assoc _ (endFactor _ _ _ * endFactor _ _ _) (_ * _)ᴴ,
    disjoint_gram (hl.end_support he) (hr.end_support hf) hd]
  simp only [omega,mul_assoc]

end Barrier.Thermal

