import Barrier.DriveCosts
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

namespace Layout
variable (B : Layout)

theorem driver_segments (hh : Physical μ L periodic loc h R)
    (hg : B.Boundary periodic loc R (fun _ => True) (μ.β • energy h - H))
    (hq : 0 ≤ q) (hs : s ∈ Set.Icc (0:ℝ) (1/2)) (hu : s ≤ B.echoTime μ q) :
    UsesSegments periodic loc B.N B.w B.M (B.driver 0) (B.driver (B.high q)) (q+1)
      (rescale s (echoDrive (μ.β • energy h) H)) := by
  intro t ht
  obtain ⟨τ,hτ,root,lines,V,he,hm,hl,hn,hv⟩ := hg
  have hhq := B.high_nonneg hq
  have h₁ := (le_min_iff.mp hu).1
  have h₀ := h₁.trans (smallTime_anti μ hhq)
  rw [drive_sum he]
  refine ⟨_,Or.inl rfl,radial_segment hm hl hn ?_ ?_⟩
  · intro i
    obtain ⟨_,hv',P,hp,hb,hc,hx⟩ := hv i
    exact B.driver_piece hh le_rfl hs ht h₀ hv' hp hb hc hx
  intro i
  obtain ⟨_,hv',P,hp,hb,hc,hx⟩ := hv i
  exact B.driver_piece hh hhq hs ht h₁ hv' hp hb hc hx

theorem driver_travel (hD : μ.D = 2) (hh : Physical μ L periodic loc h R)
    (hg : B.Boundary periodic loc R (fun _ => True) (μ.β • energy h - H))
    (hq : 0 ≤ q) (hs : s ∈ Set.Icc (0:ℝ) (1/2)) (hu : s ≤ B.echoTime μ q) :
    Travel periodic loc (scaled s (ratioFlow (μ.β • energy h) H))
      (scaled s (ratioFlow H (μ.β • energy h))) (B.earlier q) q (B.transport q) :=
  ((echo_path _ _).scaled s).travel hD (B.driver_nonneg _) (B.driver_nonneg _) hq
    (B.driver_segments hh hg hq hs hu)

theorem driver_far (hh : Physical μ L periodic loc h R)
    (hg : B.Boundary periodic loc R (fun a => Separated periodic a z j) (H-H'))
    (hp : 0 ≤ p) (hs : s ∈ Set.Icc (0:ℝ) (1/2)) (hu : s ≤ smallTime μ p)
    (ht : t ∈ Set.Icc (0:ℝ) 1) :
    FarExpansion periodic loc z B.N B.w B.M j p (B.driver p)
      (rescale s (echoDrive (μ.β • energy h) H') t -
       rescale s (echoDrive (μ.β • energy h) H) t) := by
  obtain ⟨τ,hτ,root,lines,V,he,hm,hl,hn,hv⟩ := hg
  refine ⟨τ,hτ,root,lines,_,drive_difference he t s,hm,hl,hn,fun i => (hv i).1,?_⟩
  intro i
  obtain ⟨_,hv',P,h₁,hb,hc,hx⟩ := hv i
  exact B.driver_piece hh hp hs ht hu hv' h₁ hb hc hx

def singlePrice (B : Layout) (μ : Micro) (q : ℝ) :=
  B.transport q * (inputPrice μ B.e (B.earlier q) * B.J)

theorem singlePrice_nonneg (μ : Micro) (q : ℝ) : 0 ≤ B.singlePrice μ q :=
  mul_nonneg (B.transport_nonneg _) (mul_nonneg (inputPrice_nonneg _ _ _) B.nonneg)

theorem single_A (hD : μ.D = 2) (hh : Physical μ L periodic loc h R)
    (hg : Physical μ L periodic loc g₀ R)
    (hl : B.Boundary periodic loc R (fun _ => True) (μ.β • energy h - μ.β • energy g₀))
    (hq : 0 ≤ q) (hs : s ∈ Set.Icc (0:ℝ) (1/2)) (hu : s ≤ B.echoTime μ q)
    (hv : ‖X‖ ≤ B.J) (hp : P ⊆ R) (hne : P.Nonempty)
    (hb : P ⊆ Planar.radius periodic loc z B.e)
    (hc : P.card ≤ (uniformBounds μ).m₀) (hx : Supported d P X) :
    radial periodic loc z q (kick (μ.β • energy h) s (adCalc (μ.β • energy g₀) cutA X)) ≤
      B.singlePrice μ q := by
  rw [echo_scaled _ (energy_herm _ _)]
  apply (B.driver_travel hD hh hl hq hs hu 0 ⟨le_rfl,zero_le_one⟩ 1 ⟨zero_le_one,le_rfl⟩ _ _).trans
  apply mul_le_mul_of_nonneg_left _ (B.transport_nonneg _)
  exact (input_bound hg hp hne hb hc hx hs (le_min_iff.mp hu).2
    (hq.trans (B.earlier_ge hq))).trans (mul_le_mul_of_nonneg_left hv (inputPrice_nonneg _ _ _))

end Layout
end Barrier.Thermal

