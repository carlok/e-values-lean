import EValues.Bessel.FrameAuxData
import Stage27PerFunctionFrameAvailability

/-!
# The arithmetic frame of Bessel's equation of order `0`

For `α ≠ 0` algebraic, `F_α(z) = [[J₀(αz), g(αz)], [αzJ₀'(αz), J₀(αz) + αzg'(αz)]]` with `B_α = [[0, 1], [-α²z², 0]]` and
`M = [[0, 1], [0, 0]]` is a `Stage27ArithmeticFrame` over the field `k₀` of algebraic numbers.
-/

noncomputable section
namespace EValues.Bessel

open StrictEUnit

set_option linter.unusedVariables false in
/-- The arithmetic frame of Bessel's equation of order `0`, with argument `αz`. (`α ≠ 0` is not used in the proof.) -/
def besselFrame (α : k₀) (hα : α ≠ 0) : Stage27ArithmeticFrame k₀ (Fin 2) where
  B := besselB α
  M := besselM
  F := besselF α
  strict := isStrictEFunction_besselEntry ⟨α.1, α.2⟩
  rational := besselM_rational
  relation := besselF_relation α
  invertible_at_one := by rw [det_besselF]; exact one_ne_zero

variable (α : k₀) (hα : α ≠ 0)

@[simp] theorem besselFrame_B : (besselFrame α hα).B = besselB α := rfl
@[simp] theorem besselFrame_M : (besselFrame α hα).M = besselM := rfl
@[simp] theorem besselFrame_F : (besselFrame α hα).F = besselF α := rfl

theorem besselFrame_F_00 : ((besselFrame α hα).F 0 0).val.val = fun z => J0 (α * z) := rfl
theorem besselFrame_F_01 : ((besselFrame α hα).F 0 1).val.val = fun z => g0 (α * z) := rfl
theorem besselFrame_F_10 : ((besselFrame α hα).F 1 0).val.val = fun z => α * z * deriv J0 (α * z) := rfl
theorem besselFrame_F_11 :
    ((besselFrame α hα).F 1 1).val.val = fun z => J0 (α * z) + α * z * deriv g0 (α * z) := rfl

/-- The matrix `F_α(1)`. -/
theorem besselFrame_eval_one :
    (besselFrame α hα).F.map (stage14_subfieldEntireEvaluation k₀ 1) =
      !![J0 α, g0 α; α * deriv J0 α, J0 α + α * deriv g0 α] := by
  ext i j
  change besselEntry (α : ℂ) i j 1 = _
  fin_cases i <;> fin_cases j <;> simp

theorem besselFrame_eval_one_00 :
    (besselFrame α hα).F.map (stage14_subfieldEntireEvaluation k₀ 1) 0 0 = J0 α := by
  rw [besselFrame_eval_one]; rfl
theorem besselFrame_eval_one_01 :
    (besselFrame α hα).F.map (stage14_subfieldEntireEvaluation k₀ 1) 0 1 = g0 α := by
  rw [besselFrame_eval_one]; rfl
theorem besselFrame_eval_one_10 :
    (besselFrame α hα).F.map (stage14_subfieldEntireEvaluation k₀ 1) 1 0 = α * deriv J0 α := by
  rw [besselFrame_eval_one]; rfl
theorem besselFrame_eval_one_11 :
    (besselFrame α hα).F.map (stage14_subfieldEntireEvaluation k₀ 1) 1 1 = J0 α + α * deriv g0 α := by
  rw [besselFrame_eval_one]; rfl

/-- `det F_α(z) = 1` for all `z`. -/
theorem det_besselFrame (z : ℂ) :
    ((besselFrame α hα).F.map (stage14_subfieldEntireEvaluation k₀ z)).det = 1 := det_besselF α z

/-- `F_α(0)` is the identity. -/
theorem besselFrame_eval_zero :
    (besselFrame α hα).F.map (stage14_subfieldEntireEvaluation k₀ 0) = 1 := by
  ext i j
  change besselEntry (α : ℂ) i j 0 = _
  fin_cases i <;> fin_cases j <;> simp

/-- The first column `(J₀(αz), αzJ₀'(αz))` solves `zv' = B_α v`, so that the frame covers `J₀(αz)`. -/
def besselFrame_covers : Stage27CoveredFunction k₀ (besselFrame α hα) (fun z => J0 (α * z)) where
  v i := besselEntry (α : ℂ) i 0
  strict i := isStrictEFunction_besselEntry ⟨α.1, α.2⟩ i 0
  solution z i := by
    rw [besselEntry_relation]
    simp only [besselFrame_B, eval₂_besselB]
    fin_cases i <;> simp [Fin.sum_univ_two]
  component := 0
  component_eq := rfl

end EValues.Bessel
