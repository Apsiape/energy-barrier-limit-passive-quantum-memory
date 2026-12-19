import Barrier.RemoteLayout
noncomputable section
open Matrix MeasureTheory Filter Topology NormedSpace
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
open TwoD TwoD.B
namespace Barrier.Remote
open Block Broad
open Propagation Schatten SquareTrace
set_option linter.unusedSectionVars false
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S} {h : Interaction d}
variable {P Q X F : Finset S} {A B T V : Alg d} {a : Bounds} {β u v c b r t : ℝ}
variable {φ : Alg d →L[ℂ] ℂ} {n k : ℕ}

open Thermal Thermal.Band Thermal.Visible LightCone
variable {μ : Micro} {L : ℕ} {periodic : Bool} {loc : S → Point μ L}
variable {R : Finset S} {ℓ : S → ℕ} {w m : ℕ} {i l : Fin h.count}
variable {I J : Finset (Fin h.count)}


theorem link_local {D E : Alg d} (hd : Supported d P D) (he : Supported d Pᶜ E)
    (ht : Supported d P T) (z : ℂ) :
    Supported d P (Block.link (D+E) (D+E-T) z) := by
  have hD := supported_sub hd ht
  rw [Block.link,show D+E-T = E+(D-T) by abel,flow_split (commute_outside hd he),
    flow_split (commute_outside hD he).symm,Matrix.mul_assoc,
    ← Matrix.mul_assoc (flow E _),flow_cancel',Matrix.one_mul]
  exact support_prod (flow_support hd _) (flow_support hD _)

theorem shell_cross (hh : Physical μ L periodic loc h R) (hl : Lipschitz periodic loc R ℓ)
    (hw : 2*⌊μ.r⌋₊ ≤ w) (_hw' : 0 < w) :
    Contained h (crossing h ℓ (25*w)) (Thermal.Band.slice R ℓ (5*w) (45*w)) := by
  intro i hi x hx
  obtain ⟨ha,hb⟩ := hl.window hh hi hx
  exact mem_slice.mpr ⟨hh.live i hx,by omega,by omega⟩

theorem bridge_local (hh : Physical μ L periodic loc h R) (hl : Lipschitz periodic loc R ℓ)
    (hw : 2*⌊μ.r⌋₊ ≤ w) (hw' : 0 < w) (z : ℂ) :
    let q := bridge hh hl hw hw'
    Supported d (Thermal.Band.slice R ℓ (5*w) (45*w)) (Block.link q.cut q.thin z) := by
  let D := (cuts h ℓ w)ᶜ
  let P := Thermal.Band.slice R ℓ (5*w) (45*w)
  have he : Supported d Pᶜ (total h μ.β D - total h μ.β (part h D P)) := by
    apply split_boltz _ _
    intro i hi
    simp only [D,cuts,Finset.mem_compl,Finset.mem_union,not_or] at hi
    exact no_slice_cut hh hi.1 hi.2
  have hd : Supported d P (total h μ.β (part h D P)) := part_inside.support _
  have ht := (shell_cross hh hl hw hw').support μ.β
  have hu := link_local hd he ht z
  rw [add_sub_cancel] at hu
  have hi : crossing h ℓ (25*w) ⊆ D := by
    intro i hi
    exact Finset.mem_compl.mpr fun hx => Finset.mem_compl.mp
      (bands_kept hw' (cuts_sub hh hl hw hx)) hi
  have hm : D \ crossing h ℓ (25*w) = kept h ℓ w \ cuts h ℓ w := by
    ext i
    simp [D,kept,and_comm]
  rw [← total_diff μ.β hi,hm] at hu
  exact hu

end Barrier.Remote


