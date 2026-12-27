import EValues.Bessel.GroupAux5
import EValues.Bessel.FrameAuxData

/-!
# The matrix of the ramified Bessel frame

The substitution `z = t^N` takes the matrix `B_α` of `besselFrame` to `besselMatrix N α`.
-/

namespace EValues.Bessel

open StrictEUnit

theorem laurentPowerPullback_C {k : Type*} [Field k] (N : ℕ) (a : k) :
    stage17_laurentPowerPullback k N (LaurentPolynomial.C a) = LaurentPolynomial.C a :=
  LaurentPolynomial.eval₂_C _ _ _

theorem laurentPowerPullback_T {k : Type*} [Field k] (N m : ℕ) :
    stage17_laurentPowerPullback k N (LaurentPolynomial.T (m : ℤ)) =
      LaurentPolynomial.T 1 ^ (m * N) := by
  refine (LaurentPolynomial.eval₂_T_n _ _ m).trans ?_
  rw [Units.val_pow_eq_pow_val, stage17_laurentCoordinateUnit_val, ← pow_mul, mul_comm]

theorem besselB_pullback (N : ℕ) (α : k₀) :
    (besselB α).map (stage17_laurentBasePullback k₀ N) = besselMatrix N α := by
  have h : stage17_laurentBasePullback k₀ N (-(LaurentPolynomial.C (α ^ 2) * LaurentPolynomial.T 2)) =
      -(algebraMap k₀ (LaurentLogBase k₀) α ^ 2 *
        Polynomial.C (LaurentPolynomial.T 1) ^ (2 * N)) := by
    have h1 := laurentPowerPullback_T (k := k₀) N 2
    change Polynomial.C (stage17_laurentPowerPullback k₀ N _) = _
    rw [map_neg, map_mul, laurentPowerPullback_C]
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, h1, map_neg, map_mul, map_pow, map_pow, map_pow]
    rfl
  rw [besselB, besselMatrix]
  ext1 i j
  fin_cases i <;> fin_cases j
  · exact map_zero (stage17_laurentBasePullback k₀ N)
  · exact map_one (stage17_laurentBasePullback k₀ N)
  · exact h
  · exact map_zero (stage17_laurentBasePullback k₀ N)

end EValues.Bessel
