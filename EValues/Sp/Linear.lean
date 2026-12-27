import EValues.Sp.LinearPoints
import EValues.Tower.LinearAddAux

/-!
# Linear functions on `Sp₂ₘ`

An affine-linear function in the entries, with a linear part different from zero, is a prime element
of the coordinate ring of `Sp₂ₘ`, and some long root subgroup moves it linearly without fixing it.
-/

namespace EValues.Sp

open TauCeti TauCeti.Bialgebra Matrix

universe u

variable (k : Type u) [Field k] {m : ℕ}

/-- `linear` as a trace. -/
theorem linear_eq_trace (M : Matrix (Fin (m + m)) (Fin (m + m)) k) (c : k) : linear k m M c =
    Matrix.trace (M.map (algebraMap k (O k m)) * Matrix.of (x k m)) + algebraMap k (O k m) c := by
  simp only [linear, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.map_apply,
    Matrix.of_apply, Algebra.smul_def]

variable {k}

/-- The value of `linear` at a point over `k`. -/
theorem map_linear (y : O k m →ₐ[k] k) {Y : Matrix (Fin (m + m)) (Fin (m + m)) k}
    (hy : ∀ p q, y (x k m p q) = Y p q) (M : Matrix (Fin (m + m)) (Fin (m + m)) k) (c : k) :
    y (linear k m M c) = (M * Y).trace + c := by
  rw [linear, map_add, AlgHom.commutes, Algebra.algebraMap_self_apply]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, map_sum, map_smul, hy, smul_eq_mul]

/-- The long root vector of `e_j`: the vector field `X ↦ X e_j e_jᵀ J` is locally nilpotent, sends
`tr (M X) + c` to the linear form with the coefficients of the row `j` of `J M` in the entries of
the column `j` of `X`, and kills the entries of this column. -/
theorem exists_long_root [CharZero k] (j : Fin (m + m)) :
    ∃ d : Derivation k (O k m) (CounitAlgebra k (O k m) k), LocNilp (leftInvariantDerivation d) ∧
      (∀ p q, leftInvariantDerivation d (x k m p q) = JFin m k j q • x k m p j) ∧
      ∀ p q, leftInvariantDerivation d (leftInvariantDerivation d (x k m p q)) = 0 := by
  let e : Fin (m + m) → k := Pi.single j 1
  obtain ⟨d, hd, hdx, hdd⟩ := exists_right_locNilp (y := e) (z := (2 : k)⁻¹ • e)
    (by rw [mulVec_smul, dotProduct_smul, dotProduct_JFin_mulVec_self, smul_zero])
  refine ⟨d, hd, fun p q ↦ ?_, hdd⟩
  have he (r) : pair e ((2 : k)⁻¹ • e) r q = if r = j then JFin m k j q else 0 := by
    have h1 : (e ᵥ* JFin m k) q = JFin m k j q := by
      rw [show e = Pi.single j 1 from rfl, single_one_vecMul]; rfl
    rw [pair, smul_vecMul, vecMulVec_smul, smul_vecMulVec, ← add_smul, Matrix.smul_apply,
      vecMulVec_apply, h1]
    norm_num
    simp [e, Pi.single_apply]
  simp [hdx, he]

theorem leftInvariantDerivation_linear {d : Derivation k (O k m) (CounitAlgebra k (O k m) k)}
    {j : Fin (m + m)}
    (hd : ∀ p q, leftInvariantDerivation d (x k m p q) = JFin m k j q • x k m p j)
    (M : Matrix (Fin (m + m)) (Fin (m + m)) k) (c : k) : leftInvariantDerivation d (linear k m M c) =
      ∑ p, (JFin m k * M) j p • x k m p j := by
  rw [linear, map_add, Derivation.map_algebraMap, add_zero, map_sum]
  simp only [map_sum, Derivation.map_smul, hd, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [← Finset.sum_smul, Matrix.mul_apply]
  simp only [mul_comm]

theorem leftInvariantDerivation_linear_linear {d : Derivation k (O k m) (CounitAlgebra k (O k m) k)}
    (hd : ∀ p q, leftInvariantDerivation d (leftInvariantDerivation d (x k m p q)) = 0)
    (M : Matrix (Fin (m + m)) (Fin (m + m)) k) (c : k) :
    leftInvariantDerivation d (leftInvariantDerivation d (linear k m M c)) = 0 := by
  rw [linear, map_add, Derivation.map_algebraMap, add_zero, map_sum, map_sum]
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  rw [map_sum, map_sum]
  exact Finset.sum_eq_zero fun q _ ↦ by
    rw [Derivation.map_smul, Derivation.map_smul, hd, smul_zero]

theorem exists_row_ne_zero {M : Matrix (Fin (m + m)) (Fin (m + m)) k} (hM : M ≠ 0) :
    ∃ j, (JFin m k * M) j ≠ 0 := by
  by_contra! h
  refine hM ?_
  have h1 : JFin m k * M = 0 := funext h
  rw [← neg_neg M, ← one_mul (-M), mul_neg, ← neg_mul, ← JFin_mul_self, Matrix.mul_assoc, h1, mul_zero,
    neg_zero]

variable (k)

/-- Some long root subgroup moves `tr (M X) + c`, `M ≠ 0`, linearly without fixing it. -/
theorem exists_linear_flow [CharZero k] {M : Matrix (Fin (m + m)) (Fin (m + m)) k} (hM : M ≠ 0)
    (c : k) : ∃ d : Derivation k (O k m) (CounitAlgebra k (O k m) k),
      LocNilp (leftInvariantDerivation d) ∧ leftInvariantDerivation d (linear k m M c) ≠ 0 ∧
        leftInvariantDerivation d (leftInvariantDerivation d (linear k m M c)) = 0 := by
  obtain ⟨j, hj⟩ := exists_row_ne_zero hM
  obtain ⟨d, hd, hdx, hdd⟩ := exists_long_root (k := k) j
  refine ⟨d, hd, ?_, ?_⟩
  · rw [leftInvariantDerivation_linear hdx]
    exact (prime_column hj j).ne_zero
  · exact leftInvariantDerivation_linear_linear hdd M c

/-- **Affine-linear functions on `Sp₂ₘ` are prime.** -/
theorem prime_linear [CharZero k] {M : Matrix (Fin (m + m)) (Fin (m + m)) k} (hM : M ≠ 0) (c : k) :
    Prime (linear k m M c) := by
  obtain ⟨j, hj⟩ := exists_row_ne_zero hM
  obtain ⟨d, hd, hdx, hdd⟩ := exists_long_root (k := k) j
  have hD := leftInvariantDerivation_linear hdx M c
  refine prime_of_slice_of_not_dvd _ hd hD ?_ (prime_column hj j) ?_
  · rw [← hD]
    exact leftInvariantDerivation_linear_linear hdd M c
  · rintro ⟨q, hq⟩
    obtain ⟨Y, hY, h0, htr⟩ := exists_trace_ne hj (-c)
    obtain ⟨y, hy⟩ := exists_pt (k := k) hY
    have h1 := congrArg y hq
    rw [map_mul, map_linear y hy, map_sum] at h1
    simp only [map_smul, hy, smul_eq_mul] at h1
    rw [← Matrix.mul_apply, h0, zero_mul] at h1
    exact htr (eq_neg_of_add_eq_zero_left h1)

end EValues.Sp
