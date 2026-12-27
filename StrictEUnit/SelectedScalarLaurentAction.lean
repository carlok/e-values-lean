-- Modified by Claude (Anthropic) for Lean 4.37.0 / Mathlib v4.37.0: open scoped RatFunc for the algebra of Laurent series over rational functions
import LaurentOrdinaryDerivation
noncomputable section
open scoped RatFunc
namespace StrictEUnit

/-- Transparent spelling of the existing rational Laurent scalar action. -/
abbrev selectedLaurentRationalAct {K : Type*} [Field K]
    (c : RatFunc K) (y : LaurentSeries K) : LaurentSeries K := c • y

theorem selectedLaurentRationalAct_eq_smul {K : Type*} [Field K]
    (c : RatFunc K) (y : LaurentSeries K) :
    selectedLaurentRationalAct c y = c • y := rfl

end StrictEUnit
end
