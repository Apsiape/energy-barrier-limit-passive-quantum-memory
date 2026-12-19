import Barrier.VisibleOrder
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

namespace Visible
variable {C : ℝ} {T M : Alg d}

theorem avg_mono (P : Finset S) (h : X ≤ Y) : averageOut P X ≤ averageOut P Y := by
  induction P using Finset.induction_on with
  | empty => simpa only [avg_empty]
  | @insert x P hx ih =>
    rw [avg_insert hx,avg_insert hx,twirl_pull,twirl_pull]
    exact pull_mono _ ih

theorem avg_smul (P : Finset S) (c : ℝ) (X : Alg d) :
    averageOut P (c • X) = c • averageOut P X := by
  rw [← avg_apply,← Complex.coe_smul,map_smul,avg_apply,Complex.coe_smul]

theorem avg_one (d : Sites S) (P : Finset S) : averageOut P (1 : Alg d) = 1 := by
  induction P using Finset.induction_on with
  | empty => exact avg_empty _
  | @insert x P hx ih => rw [avg_insert hx,ih,twirl_one]

theorem avg_positive (P : Finset S) (h : T.PosDef) : (averageOut P T).PosDef := by
  have : Nonempty (Config d) := config_ne d
  have ht := h.isStrictlyPositive
  obtain ⟨r,hr,he⟩ : ∃ r > 0, (algebraMap ℝ (Alg d)) r ≤ T :=
    (CFC.exists_pos_algebraMap_le_iff T).2 fun _ hx => ht.spectrum_pos hx
  have hh := avg_mono P he
  rw [Algebra.algebraMap_eq_smul_one,avg_smul,avg_one] at hh
  exact ((IsStrictlyPositive.smul hr (isStrictlyPositive_one (A := Alg d))).of_le hh).posDef

theorem Control.average (hm : Control T M C) (hx : Supported d Pᶜ M) :
    Control (averageOut P T) M C := by
  have he := avg_mono P hm
  rw [average_right (support_adj hx),average_left hx,avg_smul] at he
  exact he

theorem avg_inside (P : Finset S) (hx : Supported d Q X) :
    Supported d Q (averageOut P X) := by
  have ha := avg_support Qᶜ (averageOut P X)
  rwa [compl_compl,avg_comm,avg_fixed (s := Qᶜ) (X := X) (by rwa [compl_compl])] at ha

end Visible
end Barrier.Thermal

