import Barrier.AnalyticAtom

noncomputable section
open Matrix TwoD Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier
set_option linter.unusedSectionVars false
variable {A B S : Type} [Fintype A] [Fintype B] [Fintype S]
  [DecidableEq A] [DecidableEq B] [DecidableEq S]


open SquareTrace
namespace Schatten
variable {p q : ℝ} {X Y : Op A}

open Complex.HadamardThreeLines

variable {r θ : ℝ}

theorem curve (hp : 0 < p) (ht : 0 < θ) (he : r/θ = p) (hx : Atom p X) :
    ∃ f : ℂ → Op A, f θ = X ∧ EntryDiff f ∧ (∀ z : ℂ, 0 ≤ z.re → ‖f z‖ ≤ 1) ∧
      (∀ z : ℂ, z.re = 1 → Atom r (f z)) := by
  obtain ⟨U,V,a,hu,hv,ha,hs,rfl⟩ := hx
  let D (z : ℂ) := diagonal fun i => strand (a i) θ z
  refine ⟨fun z => U * D z * V,?_,?_,?_,?_⟩
  · simp only [D,strand_at (ha _) ht]
    rfl
  · have hd : EntryDiff D := by
      intro i j
      simp only [D,diagonal_apply,strand]
      split_ifs <;> fun_prop
    exact ((EntryDiff.const U).mul hd).mul (EntryDiff.const V)
  · intro z hz
    refine mul_contraction (mul_contraction hu (diagonal_contract _ ?_)) hv
    intro i
    apply strand_bound _ ht hz (ha i)
    apply (Real.rpow_le_rpow_iff (ha i) zero_le_one hp).mp
    rw [Real.one_rpow]
    exact (Finset.single_le_sum (f := fun j => a j ^ p)
      (fun j _ => Real.rpow_nonneg (ha j) _) (Finset.mem_univ i)).trans hs
  · intro z hz
    refine ((complex_diag_atom ?_).left hu).right hv
    simp only [strand_norm (ha _) ht hz,← Real.rpow_mul (ha _),one_div,
      show θ⁻¹*r = p by rw [mul_comm,← div_eq_mul_inv,he]]
    exact hs

theorem strip_bound (f : ℂ → ℂ) (hf : Differentiable ℂ f)
    (hb : BddAbove ((norm ∘ f) '' verticalClosedStrip 0 1))
    (h₀ : ∀ z : ℂ, z.re = 0 → ‖f z‖ ≤ 1)
    (h₁ : ∀ z : ℂ, z.re = 1 → ‖f z‖ ≤ 1) (ht : θ ∈ Icc (0:ℝ) 1) :
    ‖f θ‖ ≤ 1 := by
  have h := norm_le_interp_of_mem_verticalClosedStrip' zero_lt_one
    (show (θ : ℂ) ∈ verticalClosedStrip 0 1 from ht) hf.diffContOnCl hb
    (a := 1) (b := 1) h₀ h₁
  simpa only [Real.one_rpow,one_mul] using h

theorem trace_size (X : Op A) (h : ‖X‖ ≤ 1) : ‖trace X‖ ≤ Fintype.card A := by
  rw [trace]
  apply (norm_sum_le _ _).trans
  simpa using (Finset.sum_le_sum (s := Finset.univ) fun i _ => (entry_le X i i).trans h)

theorem atom_product (hr : 1 < r) (hp : 0 < p) (hq : 0 < q)
    (ht : 0 < θ) (ht' : θ < 1) (he : r/θ = p) (he' : r/(1-θ) = q)
    (hx : Atom p X) (hy : Atom q Y) :
    sn r (X*Y) ≤ 1 := by
  obtain ⟨f,hf,df,bf,af⟩ := curve hp ht he hx
  obtain ⟨g,hg,dg,bg,ag⟩ := curve hq (sub_pos.mpr ht') he' hy
  apply sn_lem hr
  intro Z hz
  have hd : EntryDiff (fun z => g (1-z)) := fun i j =>
    (dg i j).comp (differentiable_const _ |>.sub differentiable_id)
  let F := fun z => trace (f z * g (1-z) * Z)
  have hdF : Differentiable ℂ F := ((df.mul hd).mul (EntryDiff.const Z)).trace
  have hc := Real.HolderConjugate.conjExponent hr
  have hb : BddAbove ((norm ∘ F) '' verticalClosedStrip 0 1) := by
    refine ⟨Fintype.card A,?_⟩
    rintro _ ⟨z,hz',rfl⟩
    change z.re ∈ Icc (0:ℝ) 1 at hz'
    exact trace_size _ (mul_contraction (mul_contraction (bf z hz'.1)
      (bg (1-z) (by simpa using hz'.2))) (hz.op hc.symm.pos))
  have hl (z : ℂ) (h : z.re = 0) : ‖F z‖ ≤ 1 :=
    atom_trace hc ((ag (1-z) (by simp [h])).left (bf z h.ge)) hz
  have hu (z : ℂ) (h : z.re = 1) : ‖F z‖ ≤ 1 :=
    atom_trace hc ((af z h).right (bg (1-z) (by simp [h]))) hz
  have hs := strip_bound F hdF hb hl hu ⟨ht.le,ht'.le⟩
  unfold F at hs
  rwa [hf,← Complex.ofReal_one,← Complex.ofReal_sub,hg] at hs

end Schatten
end Barrier

