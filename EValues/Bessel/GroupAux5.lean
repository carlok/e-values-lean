import ManuscriptBaseSimplicity
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# The derivation of `k[t,t⁻¹][ℓ]` on `t` and `ℓ`, and the matrix of Bessel's equation
-/

namespace EValues.Bessel

open StrictEUnit

variable {k : Type*} [Field k]

/-- `δ t = t / N`. -/
theorem manuscriptBaseDerivation_t [CharZero k] {N : ℕ} (hN : 0 < N) :
    (N : LaurentLogBase k) * manuscriptBaseDerivation N (Polynomial.C (LaurentPolynomial.T 1)) =
      Polynomial.C (LaurentPolynomial.T 1) := by
  have hN0 : (N : k) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have h : manuscriptBaseDerivation N (Polynomial.C (LaurentPolynomial.T 1) : LaurentLogBase k) =
      (N : k)⁻¹ • Polynomial.C (LaurentPolynomial.T 1) := by
    refine AddMonoidAlgebra.ext (Finsupp.ext fun j ↦ LaurentPolynomial.ext fun n ↦ ?_)
    rw [manuscriptBaseDerivation_coeff, AddMonoidAlgebra.coeff_smul_apply, AddMonoidAlgebra.coeff_smul_apply,
      Polynomial.coeff_C_succ]
    by_cases hj : j = 0
    · subst hj
      rw [Polynomial.coeff_C_zero, LaurentPolynomial.T]
      by_cases hn : n = 1
      · subst hn; simp
      · simp [hn]
    · simp [Polynomial.coeff_C, hj]
  rw [h, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul k, smul_smul, mul_inv_cancel₀ hN0, one_smul]

/-- `δ ℓ = 1`. -/
theorem manuscriptBaseDerivation_l (N : ℕ) :
    manuscriptBaseDerivation N (Polynomial.X : LaurentLogBase k) = 1 := by
  have h1 {n : ℤ} (hn : n ≠ 0) : (1 : LaurentPolynomial k).coeff n = 0 := by
    rw [← LaurentPolynomial.T_zero, LaurentPolynomial.T, AddMonoidAlgebra.coeff_single]
    exact Finsupp.single_eq_of_ne hn
  refine AddMonoidAlgebra.ext (Finsupp.ext fun j ↦ LaurentPolynomial.ext fun n ↦ ?_)
  rw [manuscriptBaseDerivation_coeff]
  rcases j with _ | _ | j
  · simp
  · by_cases hn : n = 0
    · subst hn; simp [Polynomial.coeff_X, Polynomial.coeff_one]
    · rw [zero_add, Polynomial.coeff_X_one, h1 hn]
      simp [Polynomial.coeff_X, Polynomial.coeff_one]
  · simp [Polynomial.coeff_X, Polynomial.coeff_one]

/-- The matrix `[[0, 1], [- α² t^(2N), 0]]` of Bessel's equation of order zero over `k[t,t⁻¹][ℓ]`, for
the derivation `z d/dz`, `z = t^N`. -/
noncomputable def besselMatrix {k : Type*} [Field k] (N : ℕ) (α : k) :
    Matrix (Fin 2) (Fin 2) (LaurentLogBase k) :=
  !![0, 1; -(algebraMap k (LaurentLogBase k) α ^ 2 *
    Polynomial.C (LaurentPolynomial.T 1) ^ (2 * N)), 0]

end EValues.Bessel
