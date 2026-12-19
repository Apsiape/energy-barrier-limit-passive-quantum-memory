import Barrier.BlockPhysical
noncomputable section
open Matrix MeasureTheory Filter Topology NormedSpace
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
open TwoD TwoD.B
namespace Barrier.Block
open Propagation Schatten SquareTrace
set_option linter.unusedSectionVars false
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S} {h : Interaction d}
variable {P Q X F : Finset S} {A B T V : Alg d} {a : Bounds} {β u v c b r t : ℝ}
variable {φ : Alg d →L[ℂ] ℂ} {n k : ℕ}

open Thermal Thermal.Band Thermal.Visible LightCone
variable {μ : Micro} {L : ℕ} {periodic : Bool} {loc : S → Point μ L}
variable {R : Finset S} {ℓ : S → ℕ} {w m : ℕ} {i l : Fin h.count}
variable {I J : Finset (Fin h.count)}

theorem kick_in (ha : AfterCut A P) (hx : Supported d P T) (z : ℂ) :
    Supported d P (cKick A z T) := by
  obtain ⟨H,K,_,hh,hk,rfl⟩ := ha
  rw [add_comm,cKick_detach (commute_outside hk hh) (commute_outside hx hh).symm]
  exact cKick_support hk hx _

theorem kick_out (ha : AfterCut A P) (hx : Supported d Pᶜ T) (z : ℂ) :
    Supported d Pᶜ (cKick A z T) := by
  obtain ⟨H,K,_,hh,hk,rfl⟩ := ha
  rw [cKick_detach (commute_outside hk hh).symm (commute_outside hk hx)]
  exact cKick_support hh hx _

theorem cut_after (hh : Physical μ L periodic loc h R)
    (hs : crossing h ℓ m ⊆ cuts h ℓ w) :
    AfterCut (total h β (cuts h ℓ w)ᶜ) (below R ℓ m) := by
  have he : (cuts h ℓ w)ᶜ = (cuts h ℓ w)ᶜ \ crossing h ℓ m := by
    ext i
    simp only [Finset.mem_compl,Finset.mem_sdiff]
    exact ⟨fun hi => ⟨hi,fun h => hi (hs h)⟩,And.left⟩
  rw [he]
  exact after_below hh _ _ _

theorem band_after (hh : Physical μ L periodic loc h R) (hI : I ⊆ bands h ℓ w)
    (hm : 7*w ≤ m ∧ m < 43*w) :
    AfterCut (total h β I) (below R ℓ m) := by
  let P := below R ℓ m
  have hs : Contained h (I \ part h I P) Pᶜ := by
    apply part_other
    intro i hi
    rcases bands_iff.mp (hI hi) with ht|ht
    · refine Or.inl fun x hx => mem_below.mpr ⟨hh.live i hx,?_⟩
      have := ht x hx
      omega
    refine Or.inr fun x hx => Finset.mem_compl.mpr fun he => ?_
    have := ht x hx
    have := (mem_below.mp he).2
    omega
  exact ⟨_,_,total_herm h β _,hs.support β,part_inside.support β,
    (part_pair h I P β).trans (add_comm _ _)⟩

theorem below_mono (R : Finset S) (ℓ : S → ℕ) (hn : n ≤ k) :
    below R ℓ n ⊆ below R ℓ k := fun _ hx =>
  mem_below.mpr ⟨(mem_below.mp hx).1,(mem_below.mp hx).2.trans hn⟩

end Barrier.Block


