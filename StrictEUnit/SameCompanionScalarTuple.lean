-- Modified by Claude (Anthropic) for Lean 4.37.0 / Mathlib v4.37.0: imports only
import Mathlib
import Lean.Elab.Tactic.Omega

noncomputable section
namespace StrictEUnit

/-- The last row of the SAME clearing, followed by its leading coefficient. -/
def sameCompanionScalarTuple {K : Type*} [Field K] (r : ℕ) (hr : 0 < r)
    (T : Polynomial K) (U : Matrix (Fin r) (Fin r) (Polynomial K)) :
    Fin (r+1) → Polynomial K :=
  Fin.lastCases T (fun i => -U ⟨r-1, by omega⟩ i)

end StrictEUnit
end
