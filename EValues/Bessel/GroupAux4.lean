import CandidateCounit
import MatrixGeneratedCandidate
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# The matrix of constants of a fundamental matrix

For a fundamental matrix `Y` over a differential ring extension `R` of `B`, the entries of
`Z = (Y ⊗ 1)⁻¹ (1 ⊗ Y)` are constants of `R ⊗[B] R` (`StrictEUnit.pvTransitionUnit`). Its relation to
`Y`, its determinant and its value at the identity.
-/

open scoped TensorProduct

namespace EValues.Bessel

open StrictEUnit

section Basic

variable {k B R n : Type*} [Field k] [CommRing B] [CommRing R] [Algebra k B] [Algebra k R]
  [Algebra B R] [IsScalarTower k B R] [Fintype n] [DecidableEq n]
  (dB : Derivation k B B) (d : Derivation k R R)
  (hb : ∀ b, d (algebraMap B R b) = algebraMap B R (dB b))
  (A : Matrix n n B) (Y : (Matrix n n R)ˣ)
  (hY : matrixDerivative d (Y : Matrix n n R) = (algebraMap B R).mapMatrix A * (Y : Matrix n n R))

/-- The matrix `(Y ⊗ 1)⁻¹ (1 ⊗ Y)` over the ring of constants. -/
def constMatrix : Matrix n n (pvConstantAlgebra dB d hb) := fun i j ↦
  ⟨(pvTransitionUnit (B := B) Y : Matrix n n (R ⊗[B] R)) i j,
    pvTransition_entries_mem_constants dB d hb A Y hY i j⟩

theorem constMatrix_coe (i j : n) : (constMatrix dB d hb A Y hY i j : R ⊗[B] R) =
    (pvTransitionUnit (B := B) Y : Matrix n n (R ⊗[B] R)) i j := rfl

theorem pvTransitionUnit_apply (i j : n) :
    (pvTransitionUnit (B := B) Y : Matrix n n (R ⊗[B] R)) i j =
      ∑ l, ((↑Y⁻¹ : Matrix n n R) i l ⊗ₜ[B] (1 : R)) * ((1 : R) ⊗ₜ[B] (Y : Matrix n n R) l j) := by
  rw [pvTransitionUnit, leftFundamentalMatrix, ← map_inv, Units.val_mul, Matrix.mul_apply]
  rfl

/-- `1 ⊗ Y = (Y ⊗ 1) Z`. -/
theorem one_tmul_eq (i j : n) : (1 : R) ⊗ₜ[B] (Y : Matrix n n R) i j =
    ∑ l, ((Y : Matrix n n R) i l ⊗ₜ[B] (1 : R)) *
      (pvTransitionUnit (B := B) Y : Matrix n n (R ⊗[B] R)) l j := by
  have h : (rightFundamentalMatrix (B := B) Y : Matrix n n (R ⊗[B] R)) =
      (leftFundamentalMatrix (B := B) Y : Matrix n n (R ⊗[B] R)) *
        (pvTransitionUnit (B := B) Y : Matrix n n (R ⊗[B] R)) := by
    rw [← Units.val_mul, pvTransitionUnit, mul_inv_cancel_left]
  have h' := congrFun (congrFun h i) j
  rw [Matrix.mul_apply] at h'
  exact h'

theorem one_tmul_eq_multiplication (i j : n) : (1 : R) ⊗ₜ[B] (Y : Matrix n n R) i j =
    ∑ l, ((Y : Matrix n n R) i l ⊗ₜ[B] (1 : R)) *
      pvConstantMultiplication dB d hb ((1 : R) ⊗ₜ[k] constMatrix dB d hb A Y hY l j) := by
  rw [one_tmul_eq]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [pvConstantMultiplication_tmul, ← Algebra.TensorProduct.one_def, one_mul, constMatrix_coe]

/-- If the determinant of `Y` is a scalar, then the determinant of `Z` is one. -/
theorem det_constMatrix {c : k} (hc : algebraMap k R c = (Y : Matrix n n R).det) :
    (constMatrix dB d hb A Y hY).det = 1 := by
  have hl : (leftFundamentalMatrix (B := B) Y : Matrix n n (R ⊗[B] R)).det =
      algebraMap k R c ⊗ₜ[B] (1 : R) := by
    rw [hc]
    exact ((Algebra.TensorProduct.includeLeft : R →ₐ[B] R ⊗[B] R).toRingHom.map_det _).symm
  have hr : (rightFundamentalMatrix (B := B) Y : Matrix n n (R ⊗[B] R)).det =
      algebraMap k R c ⊗ₜ[B] (1 : R) := by
    have h1 : (rightFundamentalMatrix (B := B) Y : Matrix n n (R ⊗[B] R)).det =
        (1 : R) ⊗ₜ[B] (Y : Matrix n n R).det :=
      ((Algebra.TensorProduct.includeRight : R →ₐ[B] R ⊗[B] R).toRingHom.map_det _).symm
    rw [h1, ← hc, IsScalarTower.algebraMap_apply k B R, Algebra.TensorProduct.tmul_one_eq_one_tmul]
  have h : (pvTransitionUnit (B := B) Y : Matrix n n (R ⊗[B] R)).det = 1 := by
    rw [pvTransitionUnit, Units.val_mul, Matrix.det_mul, hr, ← hl, ← Matrix.det_mul,
      Units.inv_mul, Matrix.det_one]
  refine Subtype.ext ?_
  exact ((pvConstantAlgebra dB d hb).val.toRingHom.map_det (constMatrix dB d hb A Y hY)).trans h

/-- The matrix `Z` is the identity at the identity of the group. -/
theorem counit_constMatrix [Nontrivial R] (hc : ∀ r, d r = 0 → ∃ c : k, algebraMap k R c = r)
    (i j : n) : candidateCounit dB d hb hc (constMatrix dB d hb A Y hY i j) =
      (1 : Matrix n n k) i j := by
  apply (algebraMap k R).injective
  rw [candidateCounit_scalar, constMatrix_coe, pvTransitionUnit_apply, map_sum]
  have h : ∀ l, diagonalTensorMul (B := B) (((↑Y⁻¹ : Matrix n n R) i l ⊗ₜ[B] (1 : R)) *
      ((1 : R) ⊗ₜ[B] (Y : Matrix n n R) l j)) = (↑Y⁻¹ : Matrix n n R) i l * (Y : Matrix n n R) l j :=
    fun l ↦ by rw [map_mul, diagonalTensorMul_tmul, diagonalTensorMul_tmul, mul_one, one_mul]
  rw [Finset.sum_congr rfl fun l _ ↦ h l, ← Matrix.mul_apply, Units.inv_mul, Matrix.one_apply,
    Matrix.one_apply]
  split_ifs
  · rw [map_one]
  · rw [map_zero]

end Basic

section Two

variable {k B R : Type*} [Field k] [CommRing B] [CommRing R] [Algebra k R] [Algebra B R]
  (d : Derivation k R R) (Y : Matrix (Fin 2) (Fin 2) R) (g : B)
  (hY : matrixDerivative d Y = (algebraMap B R).mapMatrix !![0, 1; -g, 0] * Y)

include hY in
theorem deriv_row_zero (j : Fin 2) : d (Y 0 j) = Y 1 j := by
  have h := congrFun (congrFun hY 0) j
  rw [matrixDerivative_apply, Matrix.mul_apply, Fin.sum_univ_two] at h
  simpa using h

include hY in
theorem deriv_row_one (j : Fin 2) : d (Y 1 j) = -(algebraMap B R g * Y 0 j) := by
  have h := congrFun (congrFun hY 1) j
  rw [matrixDerivative_apply, Matrix.mul_apply, Fin.sum_univ_two] at h
  simpa using h

include hY in
/-- The determinant of a fundamental matrix is a constant, because the system has trace zero. -/
theorem deriv_det : d Y.det = 0 := by
  rw [Matrix.det_fin_two, map_sub, Derivation.leibniz, Derivation.leibniz, deriv_row_zero d Y g hY,
    deriv_row_zero d Y g hY, deriv_row_one d Y g hY, deriv_row_one d Y g hY]
  simp only [smul_eq_mul]
  ring

end Two

/-- The algebra generated by a matrix and the inverse of its determinant is generated by them as
elements of this algebra. -/
theorem adjoin_candidateMatrix {B L n : Type*} [CommRing B] [Field L] [Algebra B L] [Fintype n]
    [DecidableEq n] (Y : Matrix n n L) (u : matrixGeneratedAlgebra (B := B) Y)
    (hu : (u : L) = Y.det⁻¹) :
    Algebra.adjoin B (insert u
      (Set.range fun p : n × n ↦ candidateMatrix (B := B) Y p.1 p.2)) = ⊤ := by
  have h := Algebra.adjoin_adjoin_coe_preimage (R := B)
    (s := insert Y.det⁻¹ (Set.range fun ij : n × n => Y ij.1 ij.2))
  refine top_le_iff.mp ((ge_of_eq h).trans (Algebra.adjoin_mono ?_))
  rintro x (hx | ⟨p, hp⟩)
  · exact .inl (Subtype.ext (hx.trans hu.symm))
  · exact .inr ⟨p, Subtype.ext hp⟩

end EValues.Bessel
