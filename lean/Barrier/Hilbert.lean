import Statements

/- These proof helpers from square-tori are outside the comparator specification. -/
noncomputable section
open Matrix
open scoped Matrix.Norms.L2Operator
namespace TwoD
variable {ι : Type} [Fintype ι] [DecidableEq ι]
def hsSq (A : Op ι) : ℝ := (trace (Aᴴ * A)).re
def hs (A : Op ι) : ℝ := Real.sqrt (hsSq A)
def HC (A : Op ι) := A.IsHermitian ∧ ‖A‖ ≤ 1

end TwoD
