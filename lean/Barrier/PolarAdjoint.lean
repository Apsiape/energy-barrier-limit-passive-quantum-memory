import Barrier.PolarCompare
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

variable {G G' A A' : ℝ → Op ι} {pos : Bool} {I : Finset S}

open scoped ComplexConjugate

def half (T : Op ι) := flow (QIT.mlog T) (1/2)

theorem half_pd [Nonempty ι] (T : Op ι) : (half T).PosDef := by
  rw [half,half_real]
  exact boltz_pd (log_herm _) _

theorem half_sq [Nonempty ι] {T : Op ι} (ht : T.PosDef) : half T * half T = T := by
  have he : half T * (half T)ᴴ = T := half_factor ht
  rwa [(half_pd T).isHermitian.eq] at he

theorem half_inv [Nonempty ι] (T : Op ι) : (half T)⁻¹ = flow (-QIT.mlog T) (1/2) :=
  Matrix.inv_eq_left_inv (flow_undo _ _)

theorem half_twist [Nonempty ι] (T X : Op ι) :
    half T * X * (half T)⁻¹ = twist T true X := by rw [half_inv]; rfl

theorem back_twist [Nonempty ι] (T X : Op ι) :
    (half T)⁻¹ * X * half T = twist T false X := by
  rw [half_inv]
  simp only [half,twist,Bool.false_eq_true,ite_false,neg_neg]

theorem wave_adj {K : Op ι} (hk : K.IsHermitian) (t : ℝ) :
    (wave K t)ᴴ = wave K (-t) := by
  have hu := wave_unitary hk t
  exact (Matrix.inv_eq_left_inv hu.1).symm.trans (Matrix.inv_eq_right_inv (wave_pair _ _))

theorem relative_adj {K H : Op ι} (hk : K.IsHermitian) (hh : H.IsHermitian) (t : ℝ) :
    (relativeWave K H t)ᴴ = relativeWave H K t := by
  rw [relativeWave,relativeWave,conjTranspose_mul,wave_adj hh,wave_adj hk,neg_neg]

theorem reversed_norm [Nonempty ι] {K H : Op ι} (hk : K.IsHermitian) (hh : H.IsHermitian)
    (T : Op ι) (t : ℝ) :
    ‖half T * relativeWave H K t * (half T)⁻¹‖ =
      ‖twist T false (relativeWave K H t)‖ := by
  have hi : ((half T)⁻¹).IsHermitian := (half_pd T).isHermitian.inv
  rw [← Matrix.l2_opNorm_conjTranspose,conjTranspose_mul,conjTranspose_mul,
    (half_pd T).isHermitian.eq,hi.eq,relative_adj hh hk,← mul_assoc,back_twist]

theorem physical_energy (hl : Physical μ L periodic loc h R) :
    Supported d R (μ.β • energy h) := by
  have he : inside h μ.β R = μ.β • energy h := by
    rw [inside_eq,energy,Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => ite_eq_left (hl.live i)
  rw [← he]
  exact inside_support _ _ _

theorem WaveCut.support (hc : WaveCut B periodic loc Z₀ I U j h K' V T root)
    (t : ℝ) : Supported d Z₀ (relativeWave (μ.β • energy h) K' t) := by
  have hh := physical_energy hc.localList
  have hg : Supported d Z₀ (∑ i, V i) := by
    apply support_iff_miss.mpr
    intro x hx a b
    show _ * _ = _ * _
    rw [Matrix.sum_mul,Matrix.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    obtain ⟨hp,_,_,hv,_⟩ := hc.input i
    exact (support_iff_miss.mp (support_mono hv hp) x hx a b).eq
  rw [← hc.difference] at hg
  have hk : Supported d Z₀ K' := by simpa only [sub_sub_cancel] using supported_sub hh hg
  exact support_prod (wave_support hh _) (wave_support hk _)

end Visible
end Barrier.Thermal

