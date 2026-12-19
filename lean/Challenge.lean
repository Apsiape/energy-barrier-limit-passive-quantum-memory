import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Complex.Trigonometric

import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Energy barrier, DOI 10.5281/zenodo.25401694 v1.0.0. The TwoD blocks are from the released square-tori Statements and StatementsD, restricted to shared declarations. -/
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder
namespace TwoD

abbrev Op (ι : Type) := Matrix ι ι ℂ
def cycleDist {L : ℕ} (a b : Fin L) : ℕ :=
  let n := (a.val - b.val) + (b.val - a.val)
  min n (L - n)

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
def bracket (A B : Op ι) := A * B - B * A
def boltz (β : ℝ) (H : Op ι) := NormedSpace.exp ((-β : ℝ) • H)
def partition (β : ℝ) (H : Op ι) := (trace (boltz β H)).re
def gibbs (β : ℝ) (H : Op ι) := (partition β H)⁻¹ • boltz β H
def G (β : ℝ) (H : Op ι) := (Real.sqrt (partition β H))⁻¹ • boltz (β / 2) H
/-- W is the square root of the weight. -/
def kms (W X Y : Op ι) : ℂ := trace (W * Xᴴ * W * Y)
def kmsNorm (W X : Op ι) := Real.sqrt (kms W X X).re

variable {S : Type} [Fintype S] [DecidableEq S]
/-- Site dimensions and computational tensor basis. -/
structure Sites (S : Type) where
  dim : S → ℕ
  pos : ∀ x, 0 < dim x

abbrev Local (d : Sites S) (x : S) := Fin (d.dim x)
abbrev Config (d : Sites S) := (x : S) → Local d x
abbrev Alg (d : Sites S) := Op (Config d)
abbrev Piece (d : Sites S) (s : Finset S) := (x : s) → Local d x.val

def embed (d : Sites S) (s : Finset S) (A : Op (Piece d s)) : Alg d :=
  Matrix.of fun i j => if ∀ x ∉ s, i x = j x then
    A (fun x => i x.val) (fun x => j x.val) else 0

def site (d : Sites S) (x : S) (A : Op (Local d x)) : Alg d :=
  Matrix.of fun i j => if ∀ y, y ≠ x → i y = j y then A (i x) (j x) else 0

structure Interaction (d : Sites S) where
  count : ℕ
  supp : Fin count → Finset S
  term : Fin count → Alg d
  herm : ∀ i, (term i).IsHermitian
  localTerm : ∀ i, ∃ A, term i = embed d (supp i) A

variable {d : Sites S}

def energy (h : Interaction d) : Alg d := ∑ i, h.term i
def incidence (h : Interaction d) (x : S) :=
  (Finset.univ.filter fun i => x ∈ h.supp i).card

abbrev Labels (d : Sites S) (x : S) := Fin (d.dim x ^ 2)
structure Tests (d : Sites S) where
  F : (x : S) → Labels d x → Op (Local d x)
  herm : ∀ x a, (F x a).IsHermitian
  ortho : ∀ x a b, trace (F x a * F x b) = if a = b then 1 else 0

def letter (F : Tests d) (x : S) (a : Labels d x) := site d x (F.F x a)
structure Channel (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] where
  count : ℕ
  K : Fin count → Matrix κ ι ℂ
  tp : ∑ j, (K j)ᴴ * K j = 1

def Channel.act (E : Channel ι κ) (X : Op ι) : Op κ := ∑ j, E.K j * X * (E.K j)ᴴ
/-- Spectral calculus for ad_H. In the zero eigenspace all gaps are zero.
The last branch is unreachable for a sum of Hermitian terms. -/
def adCalc (H : Op ι) (f : ℝ → ℂ) (A : Op ι) : Op ι :=
  if H = 0 then f 0 • A else
  if h : H.IsHermitian then
    let U : Op ι := h.eigenvectorUnitary
    U * (Matrix.of fun i j =>
      f (h.eigenvalues i - h.eigenvalues j) * (Uᴴ * A * U) i j) * Uᴴ
  else 0

abbrev Path (ι : Type) := ℝ → Op ι → Op ι
end TwoD
end

noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Classical
namespace TwoD

abbrev SuperC (ι : Type) [Fintype ι] [DecidableEq ι] := Op ι →L[ℂ] Op ι
abbrev Propagator (ι : Type) [Fintype ι] [DecidableEq ι] := ℝ → ℝ → SuperC ι

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def TraceDual (L : Op ι → Op ι) (A : SuperC ι) : Prop :=
  ∀ ρ X, trace (A ρ * X) = trace (ρ * L X)

def GibbsStationary (β : ℝ) (H : Op ι) (L : Op ι → Op ι) : Prop :=
  ∀ X, trace (gibbs β H * L X) = 0

/-- State maps on 0 ≤ u ≤ v. Both differential equations hold as map identities. -/
structure Evolves (L : Path ι) (P : Propagator ι) : Prop where
  initial : ∀ u : ℝ, 0 ≤ u → P u u = 1
  forwardAC : ∀ u v : ℝ, 0 ≤ u → u ≤ v →
    AbsolutelyContinuousOnInterval (fun t => P t u) u v
  backwardAC : ∀ u v : ℝ, 0 ≤ u → u ≤ v →
    AbsolutelyContinuousOnInterval (P v) u v
  forward : ∀ u v : ℝ, 0 ≤ u → u ≤ v → ∀ᵐ t ∂volume.restrict (Ioo u v),
    ∃ A, TraceDual (L t) A ∧ HasDerivAt (fun s => P s u) (A * P t u) t
  backward : ∀ u v : ℝ, 0 ≤ u → u ≤ v → ∀ᵐ t ∂volume.restrict (Ioo u v),
    ∃ A, TraceDual (L t) A ∧ HasDerivAt (P v) (-(P v t * A)) t

def rotation (H : Op ι) (t : ℝ) : SuperC ι := LinearMap.toContinuousLinearMap
  { toFun := fun X => NormedSpace.exp ((Complex.I * t) • H) * X *
      NormedSpace.exp ((-(Complex.I * t)) • H)
    map_add' := by intros; simp only [mul_add, add_mul]
    map_smul' := by intros; simp only [mul_smul_comm, smul_mul_assoc, RingHom.id_apply] }

def Rotations (H : Op ι) := ↥(closure (range (rotation H)))

instance rotationsTopology (H : Op ι) : TopologicalSpace (Rotations H) :=
  inferInstanceAs (TopologicalSpace ↥(closure (range (rotation H))))

instance rotationsMeasurable (H : Op ι) : MeasurableSpace (Rotations H) := borel _

instance rotationsBorel (H : Op ι) : BorelSpace (Rotations H) := ⟨rfl⟩

instance rotationsT2 (H : Op ι) : T2Space (Rotations H) :=
  inferInstanceAs (T2Space ↥(closure (range (rotation H))))

def rotMap {H : Op ι} (U : Rotations H) : SuperC ι := U.val

end TwoD
end

noncomputable section
open Matrix MeasureTheory TwoD
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder
namespace Barrier
set_option linter.unusedSectionVars false

variable {A B S M U R E : Type} [Fintype A] [Fintype B] [Fintype S] [Fintype M]
  [Fintype U] [Fintype R] [Fintype E]
  [DecidableEq A] [DecidableEq B] [DecidableEq S] [DecidableEq M]
  [DecidableEq U] [DecidableEq R] [DecidableEq E]

/-- The finite-register convention is computational bases. -/
def State (ρ : Op A) : Prop := ρ.PosSemidef ∧ trace ρ = 1
def Pure (ρ : Op A) : Prop :=
  State ρ ∧ ∃ v : A → ℂ, ρ = Matrix.vecMulVec v (star v)

def H (ρ : Op A) : ℝ :=
  if h : ρ.IsHermitian then ∑ i, -((h.eigenvalues i) * Real.log (h.eigenvalues i)) else 0

def dropR (ρ : Op (A × B)) : Op A := Matrix.of fun a a' => ∑ b, ρ (a,b) (a',b)
def dropL (ρ : Op (A × B)) : Op B := Matrix.of fun b b' => ∑ a, ρ (a,b) (a,b')
def leftTwo (ρ : Op (A × S × B)) : Op (A × S) :=
  dropR (ρ.submatrix (Equiv.prodAssoc A S B) (Equiv.prodAssoc A S B))
def ends (ρ : Op (A × S × B)) : Op (A × B) :=
  Matrix.of fun i j => ∑ s, ρ (i.1,s,i.2) (j.1,s,j.2)

def mi (ρ : Op (A × B)) : ℝ := H (dropR ρ) + H (dropL ρ) - H ρ
/-- Factor order A,S,B with conditioning system S in the middle. -/
def cmi (ρ : Op (A × S × B)) : ℝ :=
  H (leftTwo ρ) + H (dropL ρ) - H ρ - H (dropR (dropL ρ))

def traceNorm (X : Op A) : ℝ := (trace (cfc Real.sqrt (Xᴴ * X))).re
def variation (ρ σ : Op A) := traceNorm (ρ - σ) / 2

structure Prior (n : ℕ) where
  p : Fin n → ℝ
  nonneg : ∀ i, 0 ≤ p i
  norm : ∑ i, p i = 1

def cq {n : ℕ} (p : Prior n) (ρ : Fin n → Op S) : Op (Fin n × S) :=
  Matrix.of fun i j => if i.1 = j.1 then (p.p i.1 : ℂ) * ρ i.1 i.2 j.2 else 0

def formationValues (ρ : Op (A × B)) : Set ℝ :=
  {y | ∃ (n : ℕ) (p : Prior n) (φ : Fin n → Op (A × B)),
    (∀ i, Pure (φ i)) ∧ (∑ i, p.p i • φ i) = ρ ∧
    y = ∑ i, p.p i * H (dropR (φ i))}

def EF (ρ : Op (A × B)) : ℝ := sInf (formationValues ρ)

/-- The left and right parties each hold their entire list. -/
def copies (ρ : Op (A × B)) (n : ℕ) : Op ((Fin n → A) × (Fin n → B)) :=
  Matrix.of fun i j => ∏ k, ρ (i.1 k, i.2 k) (j.1 k, j.2 k)

def EC (ρ : Op (A × B)) : ℝ :=
  sInf {y | ∃ n : ℕ, 1 ≤ n ∧ y = EF (copies ρ n) / (n : ℝ)}

def omegaD (d t : ℝ) := 2*t*Real.log d + (1+t)*Real.binEntropy (t/(1+t))

def smaller (A B : Type) [Fintype A] [Fintype B] : ℝ :=
  (min (Fintype.card A) (Fintype.card B) : ℕ)

def CostAt (C : ℝ) (ρ : Op (A × S × B)) : Prop :=
  ∀ k : ℕ, 1 ≤ k → EC (ends ρ) ≤ H (dropR (dropL ρ)) / (k : ℝ) +
    omegaD (smaller A B) (min 1 (C * k * cmi ρ ^ (1/4 : ℝ)))

def costRate (x : ℝ) := x ^ (1/8 : ℝ) * (1 + |Real.log x|)

def CostOptimized (C : ℝ) (ρ : Op (A × S × B)) : Prop :=
  EC (ends ρ) ≤ C * (1 + Real.log (smaller A B) + H (dropR (dropL ρ))) * costRate (cmi ρ)

/-- Equations (12) and (13). Table 3 allows different absolute constants. -/
def TheoremD_statement : Prop :=
  ∃ C C' : ℝ, 0 < C ∧ 0 < C' ∧
    ∀ (A S B : Type) [Fintype A] [Fintype S] [Fintype B]
      [DecidableEq A] [DecidableEq S] [DecidableEq B]
      (ρ : Op (A × S × B)), State ρ → CostAt C ρ ∧ CostOptimized C' ρ

structure POVM (E : Type) [Fintype E] [DecidableEq E] where
  count : ℕ
  effect : Fin count → Op E
  pos : ∀ z, (effect z).PosSemidef
  complete : ∑ z, effect z = 1

/-- Matrix entries of the partial trace of (I ⊗ M_z)ρ, with Z in the middle. -/
def observe (P : POVM E) (ρ : Op (A × B × E)) : Op (A × Fin P.count × B) :=
  Matrix.of fun i j => if i.2.1 = j.2.1 then
    ∑ e, ∑ f, P.effect i.2.1 e f * ρ (i.1,i.2.2,f) (j.1,j.2.2,e) else 0

def amsu (ψ : Op (A × M × S × U × B)) : Op ((A × M) × S × U) :=
  Matrix.of fun i j => ∑ b, ψ (i.1.1,i.1.2,i.2.1,i.2.2,b) (j.1.1,j.1.2,j.2.1,j.2.2,b)

def oneCopyValues (ψ : Op (A × M × S × U × B)) : Set ℝ :=
  Set.range fun P : POVM B => cmi (observe P (ends (ends ψ)))

/-- Equation (14). IsLeast asserts both attainment and optimality over all finite counts. -/
def TheoremE_statement : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (A M S U B : Type) [Fintype A] [Fintype M] [Fintype S] [Fintype U] [Fintype B]
      [DecidableEq A] [DecidableEq M] [DecidableEq S] [DecidableEq U] [DecidableEq B]
      (ψ : Op (A × M × S × U × B)), Pure ψ →
    ∃ y : ℝ, IsLeast (oneCopyValues ψ) y ∧
      y ≤ 2 * EC (ends ψ) + C * (1 + Real.log (Fintype.card (A × M × S))) *
        cmi (amsu ψ) ^ (1/8 : ℝ)


/- §§2.1–2.2. Fixed parameters and variable systems. -/
structure Micro where
  D : ℕ
  dim : ℕ
  r : ℝ
  J : ℝ
  z : ℕ
  β : ℝ
  occupancy : ℕ
  high : 2 ≤ D
  range_ge : 1 ≤ r
  temp : 0 < β

abbrev Point (m : Micro) (L : ℕ) := Fin m.D → Fin L
def distAxis {L : ℕ} (periodic : Bool) (x y : Fin L) : ℕ :=
  if periodic then cycleDist x y else (x.val - y.val) + (y.val - x.val)

def LocalBounds (m : Micro) (L : ℕ) (periodic : Bool) (loc : S → Point m L)
    {d : Sites S} (h : Interaction d) : Prop :=
  (∀ a, (Finset.univ.filter fun i => loc i = a).card ≤ m.occupancy) ∧
  (∀ i, d.dim i ≤ m.dim ∧ incidence h i ≤ m.z) ∧
  ∀ i, ‖h.term i‖ ≤ m.J ∧ ∀ x ∈ h.supp i, ∀ y ∈ h.supp i,
    ∀ j, (distAxis periodic (loc x j) (loc y j) : ℝ) ≤ m.r

inductive FilterData where
  | time (b : ℝ) (hb : 0 < b)
  | frequency (b : ℝ) (hb : 0 < b) (c : ℂ) (hc : c ≠ 0) (γ : ℝ → ℝ)
      (nonneg : ∀ x, 0 ≤ γ x)
      (bounds : ∃ a C : ℝ, 0 < a ∧ ∀ x ∈ Set.Icc (-1 : ℝ) 1, a ≤ γ x ∧ γ x ≤ C)

structure Bath where
  filter : FilterData
  cd : ℝ
  pos : 0 < cd

def labelLaw : FilterData → Measure ℝ
  | .time .. => (2 : ENNReal)⁻¹ • volume.restrict (Set.Icc (-1 : ℝ) 1)
  | .frequency .. => volume

def mult (β l x : ℝ) : FilterData → ℂ
  | .time b _ => Complex.exp (((-b*x^2-x/4 : ℝ) : ℂ) + Complex.I * l * x / β)
  | .frequency b _ c _ γ _ _ => c * Real.sqrt (γ l) * Real.exp (-b * (x-β*l)^2)

/-- K = βH. adCalc uses the same multiplier for equal eigenvalue differences. -/
def tilt (f : FilterData) (β : ℝ) (K A : Op S) (l : ℝ) : Op S :=
  NormedSpace.exp ((1/4 : ℝ) • K) * adCalc K (fun x => mult β l x f) A *
    NormedSpace.exp ((-1/4 : ℝ) • K)

def kernel (f : FilterData) (β : ℝ) (H A X : Op S) (l v : ℝ) : ℝ :=
  let K := β • H
  let Y := bracket (rotation K v (tilt f β K A l)) X
  (kms (G β H) Y Y).re / Real.cosh (2 * Real.pi * v)

variable {d : Sites S}
def dissipation (f : FilterData) (β : ℝ) (H : Alg d) (F : Tests d) (X : Alg d) : ℝ :=
  ∑ x, ∑ j, ∫ l, (∫ v, kernel f β H (letter F x j) X l v) ∂labelLaw f

/-- Include finiteness so the totalized integral cannot silently drop divergent terms. -/
def FormFinite (f : FilterData) (β : ℝ) (H : Alg d) (F : Tests d) : Prop :=
  ∀ X x j,
    (∀ᵐ l ∂labelLaw f, Integrable (kernel f β H (letter F x j) X l)) ∧
    Integrable (fun l => ∫ v, kernel f β H (letter F x j) X l v) (labelLaw f)

def Dominates (b : Bath) (β : ℝ) (H : Alg d) (F : Tests d) (L : SuperC (Config d)) : Prop :=
  ∃ μ : Measure (Rotations (β • H)), IsProbabilityMeasure μ ∧
    ∀ X, Integrable (fun V => dissipation b.filter β H F (rotMap V X)) μ ∧
      b.cd * (∫ V, dissipation b.filter β H F (rotMap V X) ∂μ) ≤ -(kms (G β H) X (L X)).re

def CPTP (P : SuperC S) : Prop := ∃ c : Channel S S, ∀ X, P X = c.act X

/-- Unital CP in the Heisenberg picture, expressed by the trace dual's Kraus form. -/
def Frozen (L : SuperC S) : Prop :=
  ∀ t : ℝ, 0 ≤ t → ∃ c : Channel S S, ∀ ρ X,
    trace (c.act ρ * X) = trace (ρ * (NormedSpace.exp (t • L)) X)

structure Dynamics (b : Bath) (β : ℝ) (H : Alg d) (F : Tests d)
    (L : ℝ → SuperC (Config d)) (P : Propagator (Config d)) : Prop where
  evolves : Evolves (fun t => L t) P
  channels : ∀ s t : ℝ, 0 ≤ s → s ≤ t → CPTP (P t s)
  compose : ∀ r s t : ℝ, 0 ≤ r → r ≤ s → s ≤ t → P t r = P t s * P s r
  integrable : ∀ T : ℝ, 0 ≤ T → IntegrableOn L (Set.Icc 0 T)
  generator : ∀ᵐ t ∂volume.restrict (Set.Ici (0 : ℝ)), Frozen (L t) ∧ GibbsStationary β H (L t)
  finite : FormFinite b.filter β H F
  floor : ∀ᵐ t ∂volume.restrict (Set.Ici (0 : ℝ)), Dominates b β H F (L t)

/-- Any finite environment is allowed. Definition 2.1 reduces arbitrary dilations to their finite span. -/
def IsDilation (P : SuperC S) (V : Matrix (S × E) S ℂ) : Prop :=
  Vᴴ * V = 1 ∧ ∀ X, dropR (V * X * Vᴴ) = P X

def extend (F : Op A → Op B) (ρ : Op (R × A)) : Op (R × B) :=
  Matrix.of fun i j => F (Matrix.of fun a b => ρ (i.1,a) (j.1,b)) i.2 j.2

def output (V : Matrix (S × E) S ℂ) (ρ : Op (R × S)) :=
  extend (fun X => V * X * Vᴴ) ρ

def advantage (V : Matrix (S × E) S ℂ) (ρ : Op (R × S)) :=
  mi (leftTwo (output V ρ)) - mi (ends (output V ρ))

def clock (T : ℝ) := 1 + Real.log (1+T)
def bDim (D : ℕ) : ℕ := if D = 2 then 4 else 2*D+6
def rate (D : ℕ) (c u : ℝ) : ℝ :=
  if D = 2 then Real.exp (-c * u ^ (1/4 : ℝ))
  else u ^ (-2 / ((D : ℝ)-2)) * Real.log (2+u) ^ (2 + 2*(bDim D : ℝ)/((D : ℝ)-2))

def UniformBound (V : Matrix (S × E) S ℂ) (N bound : ℝ) : Prop :=
  (∃ P : POVM E, ∀ (R : Type) [Fintype R] [DecidableEq R] (ρ : Op (R × S)),
    State ρ → cmi (observe P (output V ρ)) / N ≤ bound) ∧
  (∀ (n : ℕ) (p : Prior n) (ρ : Fin n → Op S), (∀ i, State (ρ i)) →
    advantage V (cq p ρ) / N ≤ bound) ∧
  (∀ (R : Type) [Fintype R] [DecidableEq R] (ρ : Op (R × S)), Pure ρ →
    advantage V ρ / N ≤ bound)

/-- All channels allowed by the fixed parameters. L^D always counts positions. -/
def AtWait (m : Micro) (b : Bath)
    (goal : ∀ (S E : Type) [Fintype S] [DecidableEq S] [Fintype E] [DecidableEq E],
      ℕ → ℝ → SuperC S → Matrix (S × E) S ℂ → Prop) : Prop :=
  ∀ (L : ℕ), 1 ≤ L → ∀ (Vtx : Type) [Fintype Vtx] [DecidableEq Vtx]
    (periodic : Bool) (loc : Vtx → Point m L) (d : Sites Vtx) (h : Interaction d),
    LocalBounds m L periodic loc h →
    ∀ F gen P, Dynamics b m.β (energy h) F gen P →
    ∀ T : ℝ, 0 ≤ T → ∀ (E : Type) [Fintype E] [DecidableEq E]
      (V : Matrix (Config d × E) (Config d) ℂ), IsDilation (P T 0) V →
        goal (Config d) E L T (P T 0) V

def TheoremA_statement : Prop :=
  ∀ (m : Micro) (b : Bath), ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    AtWait m b fun _ _ _ _ _ _ L T _ V =>
      UniformBound V ((L : ℝ)^m.D) (C * rate m.D c (clock T))


/-- Definition 2.6. -/
def bellQ (q : ℕ) : Op (Fin q × Fin q) :=
  Matrix.of fun i j => if i.1 = i.2 ∧ j.1 = j.2 then (q : ℂ)⁻¹ else 0

def BellTest (P : SuperC S) (k : ℕ) (δ : ℝ) : Prop :=
  let q := 2^k
  ∃ (enc : Channel (Fin q) S) (dec : Channel S (Fin q)),
    (q : ℝ)⁻¹ + δ ≤ (trace (bellQ q * extend (dec.act ∘ P ∘ enc.act) (bellQ q))).re

def SecretTest (P : SuperC S) (V : Matrix (S × E) S ℂ) (k : ℕ) : Prop :=
  let q := 2^k
  ∃ (enc : Fin q → Op S) (dec : Fin q → Op S),
    (∀ i, State (enc i)) ∧ (∀ i, (dec i).PosSemidef) ∧ (∑ i, dec i) = 1 ∧
    1 - (∑ i, (trace (dec i * P (enc i))).re) / (q : ℝ) ≤ 1/16 ∧
    let joint : Op (Fin q × S) := Matrix.of fun i j =>
      if i.1 = j.1 then (q : ℂ)⁻¹ * enc i.1 i.2 j.2 else 0
    let me := ends (output V joint)
    variation me (((q : ℝ)⁻¹ • (1 : Op (Fin q))) ⊗ₖ dropL me) ≤ 1/16

def Cutoff (D L k : ℕ) (T c C : ℝ) : Prop :=
  let N := (L : ℝ)^D
  let u := clock T
  (k : ℝ) ≤ C * N * rate D c u ∧
    u ≤ if D = 2 then C * Real.log (2+N/(k : ℝ)) ^ 4
    else C * (L : ℝ)^(D-2) * Real.log (2+(L : ℝ)) ^ bDim D

def TheoremB_statement : Prop :=
  ∀ (m : Micro) (b : Bath), ∃ c : ℝ, 0 < c ∧
    (∃ Cs : ℝ, 0 < Cs ∧ AtWait m b fun _ _ _ _ _ _ L T P V =>
      ∀ k : ℕ, 1 ≤ k → SecretTest P V k → Cutoff m.D L k T c Cs) ∧
    (∀ δ : ℝ, 0 < δ → ∃ Cδ : ℝ, 0 < Cδ ∧ AtWait m b fun _ _ _ _ _ _ L T P _ =>
      ∀ k : ℕ, 1 ≤ k → BellTest P k δ → Cutoff m.D L k T c Cδ)

/-- The time filter at zero Hamiltonian has nonzero mass and its form is finite.
The normalization is uniform in the basis, temperature and window parameter. -/
def Nontriviality_statement : Prop :=
  ∀ (S : Type) [Fintype S] [DecidableEq S] (d : Sites S) (F : Tests d)
    (β a : ℝ), 0 < β → ∀ ha : 0 < a,
      FormFinite (.time a ha) β 0 F ∧ ∀ X : Alg d,
        dissipation (.time a ha) β 0 F X =
          (1/2 : ℝ) * ∑ x, ∑ j,
            let Y := bracket (letter F x j) X
            (kms (G β (0 : Alg d)) Y Y).re

/-- A single active qubit in a box of any allowed dimension and side length.
There is genuine evolution, and the time-zero channel meets the maximal Bell test. -/
def Nonvacuity_statement : Prop :=
  ∀ (D L : ℕ), 2 ≤ D → 1 ≤ L → ∀ (β a : ℝ), 0 < β → ∀ ha : 0 < a,
    ∃ (m : Micro) (b : Bath) (d : Sites Unit) (loc : Unit → Point m L)
      (h : Interaction d) (F : Tests d) (gen : ℝ → SuperC (Config d))
      (P : Propagator (Config d)) (V : Matrix (Config d × Unit) (Config d) ℂ),
      m.D = D ∧ m.β = β ∧ b.filter = .time a ha ∧ d.dim () = 2 ∧
      LocalBounds m L false loc h ∧ energy h = 0 ∧ Dynamics b m.β (energy h) F gen P ∧
      (∀ t : ℝ, 0 < t → P t 0 ≠ 1) ∧ IsDilation (P 0 0) V ∧ BellTest (P 0 0) 1 (1/2)

end Barrier
end

namespace Barrier
theorem TheoremA : TheoremA_statement := by sorry
theorem TheoremB : TheoremB_statement := by sorry
theorem TheoremD : TheoremD_statement := by sorry
theorem TheoremE : TheoremE_statement := by sorry
theorem Nonvacuity : Nonvacuity_statement := by sorry
theorem Nontriviality : Nontriviality_statement := by sorry
end Barrier
