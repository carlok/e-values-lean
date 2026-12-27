import EValues.Bessel.FrameAuxEntries
import Stage17ArithmeticFrameODE

/-!
# The data of the Bessel frame over the field of algebraic numbers

The matrices `B_α`, `M`, `F_α` in the types of the strict E-value library, the relation `zF' = BF - FM`, the rational spectrum
of `M`, and `det F_α = 1`.
-/

noncomputable section
namespace EValues.Bessel

open StrictEUnit

/-- The field of algebraic numbers in `ℂ`, as a subfield. -/
abbrev k₀ : Subfield ℂ := (algebraicClosure ℚ ℂ).toSubfield

/-- The matrix `B_α = [[0, 1], [-α²z², 0]]`. -/
def besselB (α : k₀) : Matrix (Fin 2) (Fin 2) (LaurentPolynomial k₀) :=
  !![0, 1; -(LaurentPolynomial.C (α ^ 2) * LaurentPolynomial.T 2), 0]

/-- The nilpotent matrix `M = [[0, 1], [0, 0]]`. -/
def besselM : Matrix (Fin 2) (Fin 2) k₀ := !![0, 1; 0, 0]

/-- The matrix `F_α` over the entire functions with algebraic Taylor coefficients. -/
def besselF (α : k₀) : Matrix (Fin 2) (Fin 2) (subfieldEntireFunctionAlgebra k₀) :=
  Matrix.of fun i j => strictEFunctionTaylorRealization (besselEntry (α : ℂ) i j)
    (isStrictEFunction_besselEntry ⟨α.1, α.2⟩ i j)

@[simp] theorem besselF_apply (α : k₀) (i j : Fin 2) : (besselF α i j).val.val = besselEntry (α : ℂ) i j := rfl

theorem eval₂_besselB (α : k₀) (z : ℂˣ) (i j : Fin 2) :
    LaurentPolynomial.eval₂ k₀.subtype z (besselB α i j) =
      (!![0, 1; -((α : ℂ) ^ 2 * (z : ℂ) ^ 2), 0] : Matrix (Fin 2) (Fin 2) ℂ) i j := by
  fin_cases i <;> fin_cases j
  · exact map_zero _
  · exact map_one _
  · change LaurentPolynomial.eval₂ k₀.subtype z
      (-(LaurentPolynomial.C (α ^ 2) * LaurentPolynomial.T ((2 : ℕ) : ℤ))) = -((α : ℂ) ^ 2 * (z : ℂ) ^ 2)
    rw [map_neg, LaurentPolynomial.eval₂_C_mul_T_n, map_pow]
    rfl
  · exact map_zero _

theorem coe_besselM (i j : Fin 2) :
    ((besselM i j : k₀) : ℂ) = (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ) i j := by
  fin_cases i <;> fin_cases j <;> rfl

theorem besselF_relation (α : k₀) : Stage17ActualEulerFrameRelation k₀ (besselB α) besselM (besselF α) := by
  intro z i j
  simp only [eval₂_besselB, coe_besselM, besselF_apply]
  exact besselEntry_relation α z i j

theorem besselM_sq : besselM ^ 2 = 0 := by
  rw [pow_two, besselM]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem besselM_rational (a : k₀) (ha : (minpoly k₀ besselM).IsRoot a) : ∃ q : ℚ, (q : k₀) = a := by
  have h : minpoly k₀ besselM ∣ Polynomial.X ^ 2 := minpoly.dvd _ _ <| by
    rw [map_pow, Polynomial.aeval_X]; exact besselM_sq
  have h1 := ha.dvd h
  have h2 : a = 0 := by simpa using h1
  exact ⟨0, by rw [h2, Rat.cast_zero]⟩

theorem map_besselF_apply (α : k₀) (z : ℂ) (i j : Fin 2) :
    ((besselF α).map (stage14_subfieldEntireEvaluation k₀ z)) i j = besselEntry (α : ℂ) i j z := rfl

/-- `det F_α(z) = 1` for all `z`. -/
theorem det_besselF (α : k₀) (z : ℂ) :
    ((besselF α).map (stage14_subfieldEntireEvaluation k₀ z)).det = 1 :=
  det_besselEntry (α : ℂ) z

end EValues.Bessel
