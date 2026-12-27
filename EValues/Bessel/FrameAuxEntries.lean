import EValues.Bessel.FrameAuxTheta
import Stage14StrictERingClosure

/-!
# The entries of the Bessel frame are strict E-functions, for every algebraic `α`
-/

noncomputable section
namespace EValues.Bessel

open StrictEUnit

/-- `J₀ + zg'` is a strict E-function. -/
theorem isStrictEFunction_J0_add_theta_g0 : IsStrictEFunction (fun z => J0 z + z * deriv g0 z) :=
  strictEFunction_add isStrictEFunction_J0 isStrictEFunction_theta_g0

theorem isStrictEFunction_besselEntry (α : AlgebraicComplex) (i j : Fin 2) :
    IsStrictEFunction (besselEntry (α : ℂ) i j) := by
  fin_cases i <;> fin_cases j
  · exact strictEFunction_rescale isStrictEFunction_J0 α
  · exact strictEFunction_rescale isStrictEFunction_g0 α
  · exact strictEFunction_rescale isStrictEFunction_theta_J0 α
  · exact strictEFunction_rescale isStrictEFunction_J0_add_theta_g0 α

end EValues.Bessel
