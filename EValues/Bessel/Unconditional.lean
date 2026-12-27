import EValues.Bessel.Main
import ActualStrictEFrameAvailability
import GeneralStrictEMinimalNonvanishing

/-!
# The two hypotheses, discharged

`EValues/Values` and `EValues/Bessel` take the theorems of André (two E-functions occur in one arithmetic frame) and of Beukers
(relations between values lift to relations between functions) as hypotheses. The ported library proves both.
-/

open StrictEUnit

namespace EValues

local notation "k₀" => IntermediateField.toSubfield (algebraicClosure ℚ ℂ)

/-- Theorem 1.1, first assertion: the ring of strict E-values is a directed union of coordinate rings of algebraic groups. -/
theorem nonempty_hopfTower : Nonempty (HopfTower k₀ Frame.strictEValueAlgebra) :=
  nonempty_hopfTower_strictEValue actualStrictE_commonArithmeticFrameAvailability strictELaurentRelationLifting

/-- `J₀(α) + ξ` is a prime element of the ring of strict E-values for algebraic `α ≠ 0` and `ξ` in the span of the units. -/
theorem prime_J0 (α : k₀) (hα : α ≠ 0) {ξ : Frame.strictEValueAlgebra} (hξ : ξ ∈ unitSpan Frame.strictEValueAlgebra) :
    ∃ x : Frame.strictEValueAlgebra, (x : ℂ) = Bessel.J0 α + ξ ∧ Prime x :=
  Bessel.prime_J0_add actualStrictE_commonArithmeticFrameAvailability strictELaurentRelationLifting α hα hξ

end EValues
