import Barrier.InteriorSmooth
noncomputable section
open Matrix TwoD TwoD.B Set MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier.Nested
open Multi
open SquareTrace Schatten
set_option linter.unusedSectionVars false
variable {A B D : Type} [Fintype A] [Fintype B] [Fintype D]
  [DecidableEq A] [DecidableEq B] [DecidableEq D]
variable {ρ σ τ X Y T U V : Op A} {a b c u v s t p q r : ℝ}
variable {f g : ℝ → Op A}

open Block Propagation
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
variable {H η ξ : Alg d} {B₀ : Block.Circuit d} {m : ℝ} {k : ℕ}

open Thermal Thermal.Visible
open scoped ComplexConjugate
variable {I : Type} [Fintype I] {P Q R : Finset S} {z : ℂ}
variable {J K : I → Alg d} {W G L M N : Alg d}

open Example
variable {Φ Ψ : ChannelSpace d}

open Thermal.Band Schedule
variable {μ : Micro} {n w : ℕ} {loc : S → Point μ n} {periodic : Bool}
variable {ℓ : S → ℕ} {h : Interaction d} {F U D₀ : Finset S}

variable {i j l : ℕ}

theorem block_card (hl : LocalBounds μ n periodic loc h) :
    (Fintype.card (Config d):ℝ) ≤
      Real.exp (regionSize (uniformBounds μ) (Finset.univ : Finset S)) := by
  have := config_ne d
  rw [← Real.log_le_iff_le_exp (by positivity),regionSize,Finset.card_univ]
  have hj := zero_le_one.trans (uniformBounds μ).hJ
  apply (Ancilla.config_log hl).trans
  exact le_add_of_nonneg_left (by positivity)

def offset (ℓ : S → ℕ) (j : ℕ) (x : S) := ℓ x - j

theorem offset_lip (hl : Lipschitz periodic loc R ℓ) (j : ℕ) :
    Lipschitz periodic loc R (offset ℓ j) := by
  intro x hx y hy m hd
  have := hl x hx y hy m hd
  unfold offset
  omega

theorem offset_below (R : Finset S) (ℓ : S → ℕ) (j i : ℕ) :
    below R (offset ℓ j) i = below R ℓ (j+i) := by
  ext x
  rw [mem_below,mem_below,offset,Nat.sub_le_iff_le_add,add_comm i j]

theorem level_ball (hl : Lipschitz periodic loc R ℓ) (ht : t ≤ w)
    (hi : i+w ≤ j) :
    region periodic loc (below R ℓ i) t ∩ R ⊆ below R ℓ j := by
  intro x hx
  obtain ⟨hu,hr⟩ := Finset.mem_inter.mp hx
  obtain ⟨y,hy,hxy⟩ := mem_region.mp hu
  obtain ⟨hy',hi'⟩ := mem_below.mp hy
  have he := hl x hr y hy' w (fun u => by
    rw [axis_symmetric]
    exact_mod_cast (hxy u).trans ht)
  exact mem_below.mpr ⟨hr,he.trans ((Nat.add_le_add_right hi' _).trans hi)⟩

end Barrier.Nested


