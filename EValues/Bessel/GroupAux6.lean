import EValues.Bessel.GroupAux4
import PVConstantComultiplication

/-!
# The matrix of constants is multiplicative

The chart `R ⊗ (H ⊗ H) → R ⊗[B] (R ⊗[B] R)` of `StrictEUnit.pvTripleChart` sends `Z ⊗ Z` to the matrix
`(Y⁻¹ ⊗ 1 ⊗ 1) (1 ⊗ 1 ⊗ Y)`, hence `Δ Z = Z ⊗ Z`.
-/

open scoped TensorProduct

namespace EValues.Bessel

open StrictEUnit

variable {k B R n : Type*} [Field k] [CommRing B] [CommRing R] [Algebra k B] [Algebra k R]
  [Algebra B R] [IsScalarTower k B R] [Fintype n] [DecidableEq n]
  (dB : Derivation k B B) (d : Derivation k R R)
  (hb : ∀ b, d (algebraMap B R b) = algebraMap B R (dB b))
  (he : Function.Bijective (pvConstantMultiplication dB d hb))
  (A : Matrix n n B) (Y : (Matrix n n R)ˣ)
  (hY : matrixDerivative d (Y : Matrix n n R) = (algebraMap B R).mapMatrix A * (Y : Matrix n n R))

omit [DecidableEq n] in
/-- `1 ⊗ h ⊗ g` in the chart, when `h` is a sum of pure tensors. -/
theorem tripleChart_one_tmul (h g : pvConstantAlgebra dB d hb) (r s : n → R)
    (hh : (h : R ⊗[B] R) = ∑ m, r m ⊗ₜ[B] s m) :
    pvTripleChart (AlgEquiv.ofBijective (pvConstantMultiplication dB d hb) he)
        ((1 : R) ⊗ₜ[k] (h ⊗ₜ[k] g)) =
      ∑ m, r m ⊗ₜ[B] ((s m ⊗ₜ[B] (1 : R)) * (g : R ⊗[B] R)) := by
  rw [pvTripleChart_tmul]
  have h1 : (AlgEquiv.ofBijective (pvConstantMultiplication dB d hb) he) ((1 : R) ⊗ₜ[k] h) =
      ∑ m, r m ⊗ₜ[B] s m := by
    rw [← hh]
    change pvConstantMultiplication dB d hb ((1 : R) ⊗ₜ[k] h) = _
    rw [pvConstantMultiplication_tmul, ← Algebra.TensorProduct.one_def, one_mul]
  rw [h1, TensorProduct.sum_tmul, map_sum, map_sum]
  exact Finset.sum_congr rfl fun m _ ↦ rfl

theorem tripleChart_constMatrix (i j : n) :
    ∑ l, pvTripleChart (AlgEquiv.ofBijective (pvConstantMultiplication dB d hb) he)
        ((1 : R) ⊗ₜ[k] (constMatrix dB d hb A Y hY i l ⊗ₜ[k] constMatrix dB d hb A Y hY l j)) =
      ∑ m, (↑Y⁻¹ : Matrix n n R) i m ⊗ₜ[B] ((1 : R) ⊗ₜ[B] (Y : Matrix n n R) m j) := by
  have h (l : n) : (constMatrix dB d hb A Y hY i l : R ⊗[B] R) =
      ∑ m, (↑Y⁻¹ : Matrix n n R) i m ⊗ₜ[B] (Y : Matrix n n R) m l := by
    rw [constMatrix_coe, pvTransitionUnit_apply]
    exact Finset.sum_congr rfl fun m _ ↦ by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  rw [Finset.sum_congr rfl fun l _ ↦ tripleChart_one_tmul dB d hb he _ _ _ _ (h l),
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← TensorProduct.tmul_sum, one_tmul_eq]
  rfl

/-- The matrix `Z` is multiplicative: `Δ Z = Z ⊗ Z`. -/
theorem comul_constMatrix [Nontrivial R] (hc : ∀ r, d r = 0 → ∃ c : k, algebraMap k R c = r)
    (i j : n) : pvConstantComultiplication dB d hb he hc (constMatrix dB d hb A Y hY i j) =
      ∑ l, constMatrix dB d hb A Y hY i l ⊗ₜ[k] constMatrix dB d hb A Y hY l j := by
  apply Algebra.TensorProduct.includeRight_injective (R := k) (A := R)
    (algebraMap k R).injective
  apply (pvTripleChart (AlgEquiv.ofBijective (pvConstantMultiplication dB d hb) he)).injective
  change pvTripleChart _ ((1 : R) ⊗ₜ[k] _) = pvTripleChart _ ((1 : R) ⊗ₜ[k] _)
  rw [pvConstantComultiplication_spec, TensorProduct.tmul_sum, map_sum, tripleChart_constMatrix,
    constMatrix_coe, pvTransitionUnit_apply, map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, pvMiddleInsertion_tmul]

end EValues.Bessel
