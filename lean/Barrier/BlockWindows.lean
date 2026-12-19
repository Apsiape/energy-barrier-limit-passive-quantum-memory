import Barrier.BlockSegment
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

open Thermal Thermal.Band LightCone
variable {μ : Micro} {L : ℕ} {periodic : Bool} {loc : S → Point μ L}
variable {R : Finset S} {ℓ : S → ℕ} {w m : ℕ} {i l : Fin h.count}
variable {I J : Finset (Fin h.count)}

def cuts (h : Interaction d) (ℓ : S → ℕ) (w : ℕ) :=
  crossing h ℓ (5*w) ∪ crossing h ℓ (45*w)

def inside (h : Interaction d) (ℓ : S → ℕ) (w m : ℕ) (i : Fin h.count) :=
  ∀ x ∈ h.supp i, m ≤ ℓ x + 2*w ∧ ℓ x ≤ m + 2*w

def bands (h : Interaction d) (ℓ : S → ℕ) (w : ℕ) :=
  Finset.univ.filter fun i => inside h ℓ w (5*w) i ∨ inside h ℓ w (45*w) i

theorem bands_iff : i ∈ bands h ℓ w ↔
    inside h ℓ w (5*w) i ∨ inside h ℓ w (45*w) i := by simp [bands]

theorem cuts_sub (hh : Physical μ L periodic loc h R) (hl : Lipschitz periodic loc R ℓ)
    (hw : 2*⌊μ.r⌋₊ ≤ w) : cuts h ℓ w ⊆ bands h ℓ w := by
  intro i hi
  have ha (m : ℕ) (hc : i ∈ crossing h ℓ m) : inside h ℓ w m i := by
    intro x hx
    obtain ⟨h₁,h₂⟩ := hl.window hh hc hx
    omega
  exact bands_iff.mpr ((Finset.mem_union.mp hi).imp (ha _) (ha _))

theorem inside_near (hh : Physical μ L periodic loc h R) (hl : Lipschitz periodic loc R ℓ)
    (hw : 2*⌊μ.r⌋₊ ≤ w) (hi : i ∈ crossing h ℓ m)
    (hn : ¬ Disjoint (h.supp l) (region periodic loc (h.supp i) w ∩ R)) :
    inside h ℓ w m l := by
  obtain ⟨x,hx,he⟩ := Finset.not_disjoint_iff.mp hn
  obtain ⟨y,hy,ha⟩ := mem_region.mp (Finset.mem_inter.mp he).1
  have h₁ := hl y (hh.live i hy) x (hh.live l hx) w fun u => by exact_mod_cast ha u
  have h₂ := hl x (hh.live l hx) y (hh.live i hy) w fun u => by
    rw [axis_symmetric]; exact_mod_cast ha u
  obtain ⟨h₃,h₄⟩ := hl.window hh hi hy
  intro z hz
  have := hl.term hh hz hx
  have := hl.term hh hx hz
  omega

theorem near_bands (hh : Physical μ L periodic loc h R) (hl : Lipschitz periodic loc R ℓ)
    (hw : 2*⌊μ.r⌋₊ ≤ w) (hi : i ∈ cuts h ℓ w)
    (hn : ¬ Disjoint (h.supp l) (region periodic loc (h.supp i) w ∩ R)) :
    l ∈ bands h ℓ w :=
  bands_iff.mpr ((Finset.mem_union.mp hi).imp
    (fun hc => inside_near hh hl hw hc hn) (fun hc => inside_near hh hl hw hc hn))

theorem count (hh : Physical μ L periodic loc h R) :
    Fintype.card (cuts h ℓ w) ≤ R.card * μ.z := by
  have ht (i : cuts h ℓ w) : (h.supp i.val).Nonempty :=
    (Finset.mem_union.mp i.property).elim crossing_nonempty crossing_nonempty
  choose f hf using ht
  rw [← Finset.card_univ]
  exact roots_card hh R f hf _ fun i _ => hh.live i (hf i)

end Barrier.Block


