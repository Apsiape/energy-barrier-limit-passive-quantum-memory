import Barrier.TubeGenerators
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

theorem calc_add {H : Op ι} (hh : H.IsHermitian) (f : ℝ → ℂ) (X Y : Op ι) :
    adCalc H f (X+Y) = adCalc H f X + adCalc H f Y := by
  apply (rotate hh.eigenvectorUnitary).injective
  change rotate hh.eigenvectorUnitary _ = rotate hh.eigenvectorUnitary _
  ext i j
  simp only [mode_calc hh,map_add,Matrix.add_apply,mul_add]

structure Tube (P : Finset S) (K H X : Alg d) : Prop where
  herm : H.IsHermitian
  localHerm : X.IsHermitian
  base : Supported d P H
  change : Supported d P X
  outside : Supported d Pᶜ (K-H)

theorem Tube.value {V : Alg d} (h : Tube P K H X)
    (hv : Supported d Pᶜ (V-X)) (t : ℝ) (y : ℝ) :
    cutIntegral y (K+t • V) X = cutIntegral y (H+t • X) X := by
  let M := K-H+t • (V-X)
  have hu : Supported d Pᶜ M := support_add h.outside (supported_scale hv _)
  have he : K+t • V = H+t • X + M := by unfold M; rw [smul_sub]; abel
  rw [he]
  exact integral_separate (commute_outside (support_add h.base (supported_scale h.change _)) hu)
    (commute_outside h.change hu).symm y

theorem Tube.modes {V : Alg d} (h : Tube P K H X)
    (hv : Supported d Pᶜ (V-X)) (hk : K.IsHermitian) (hV : V.IsHermitian) (t : ℝ) :
    adCalc (K+t • V) cutA X = genA H X t ∧
    adCalc (K+t • V) cutB X = genB H X t := by
  have hh := segment_herm hk hV t
  have hg := segment_herm h.herm h.localHerm t
  rw [genA,genB,generator_A hh,generator_A hg,generator_B hh,generator_B hg,
    h.value hv,h.value hv]
  exact ⟨rfl,rfl⟩

theorem Tube.unitary_support (h : Tube P K H X) (t : ℝ) :
    Supported d P (leftFlow (genA H X) t) :=
  supported_left (genA_cont h.herm h.localHerm)
    (genA_inside h.herm h.localHerm h.base h.change) t

theorem Tube.right_support (h : Tube P K H X) (t : ℝ) :
    Supported d P (rightFlow (genB H X) t) :=
  supported_right (genB_cont h.herm h.localHerm)
    (genB_inside h.herm h.localHerm h.base h.change) t

theorem disjoint_outer (hd : Disjoint P Q) (hx : Supported d Q X) : Supported d Pᶜ X :=
  support_mono hx (fun _ hy => Finset.mem_compl.mpr (fun hp => Finset.disjoint_left.mp hd hp hy))

theorem tube_split (hk : K.IsHermitian) (hl : Tube P K H X) (hr : Tube Q K D Y)
    (hd : Disjoint P Q) (t : ℝ) :
    leftFlow (genA K (X+Y)) t = leftFlow (genA H X) t * leftFlow (genA D Y) t ∧
    rightFlow (genB K (X+Y)) t = rightFlow (genB H X) t * rightFlow (genB D Y) t := by
  have hv := hl.localHerm.add hr.localHerm
  have h₁ : Supported d Pᶜ (X+Y-X) := by rw [add_sub_cancel_left]; exact disjoint_outer hd hr.change
  have h₂ : Supported d Qᶜ (X+Y-Y) := by rw [add_sub_cancel_right]; exact disjoint_outer hd.symm hl.change
  have ha : genA K (X+Y) = genA H X + genA D Y := by
    funext u
    rw [Pi.add_apply,genA,calc_add (segment_herm hk hv u),(hl.modes h₁ hk hv u).1,(hr.modes h₂ hk hv u).1]
  have hb : genB K (X+Y) = genB H X + genB D Y := by
    funext u
    rw [Pi.add_apply,genB,calc_add (segment_herm hk hv u),(hl.modes h₁ hk hv u).2,(hr.modes h₂ hk hv u).2]
  rw [ha,hb]
  exact ⟨flow_left_split (genA_cont hl.herm hl.localHerm) (genA_cont hr.herm hr.localHerm)
    (genA_inside hl.herm hl.localHerm hl.base hl.change)
    (genA_inside hr.herm hr.localHerm hr.base hr.change) hd t,
    flow_right_split (genB_cont hl.herm hl.localHerm) (genB_cont hr.herm hr.localHerm)
      (genB_inside hl.herm hl.localHerm hl.base hl.change)
      (genB_inside hr.herm hr.localHerm hr.base hr.change) hd t⟩

end Barrier.Thermal

