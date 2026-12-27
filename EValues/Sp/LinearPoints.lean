import EValues.Sp.LinearColumn

/-!
# A point of `Sp₂ₘ` where a linear form vanishes and a trace avoids a given value

If the row `j` of `J M` is not zero, there is a symplectic matrix `Y` such that the entry `(j, j)`
of `J M Y` is zero and the trace of `M Y` avoids a given value.
-/

namespace EValues.Sp

open TauCeti Matrix

variable {k : Type*} [Field k] {m : ℕ}

/-- The transformation `u ↦ u + a ω(v, u) e + b ω(e, u) v`. It is symplectic if `ω(e, v) = 1` and
`a - b + a b = 0`; then it is diagonal on the plane of `e` and `v`. -/
def diag (e v : Fin (m + m) → k) (a b : k) : Matrix (Fin (m + m)) (Fin (m + m)) k :=
  1 + a • vecMulVec e (v ᵥ* JFin m k) + b • vecMulVec v (e ᵥ* JFin m k)

theorem diag_mem {e v : Fin (m + m) → k} (hev : e ⬝ᵥ JFin m k *ᵥ v = 1) {a b : k}
    (hab : a - b + a * b = 0) : diag e v a b * JFin m k * (diag e v a b)ᵀ = JFin m k := by
  have h (y : Fin (m + m) → k) : JFin m k *ᵥ (y ᵥ* JFin m k) = y := by
    rw [← mulVec_transpose, mulVec_mulVec, JFin_mul_transpose, one_mulVec]
  have hve : v ⬝ᵥ JFin m k *ᵥ e = -1 := by rw [dotProduct_JFin_mulVec_eq_neg, hev]
  have d1 : e ⬝ᵥ (e ᵥ* JFin m k) = 0 := by
    rw [dotProduct_comm, ← dotProduct_mulVec, dotProduct_JFin_mulVec_self]
  have d2 : v ⬝ᵥ (v ᵥ* JFin m k) = 0 := by
    rw [dotProduct_comm, ← dotProduct_mulVec, dotProduct_JFin_mulVec_self]
  have d3 : e ⬝ᵥ (v ᵥ* JFin m k) = -1 := by rw [dotProduct_comm, ← dotProduct_mulVec, hve]
  have d4 : v ⬝ᵥ (e ᵥ* JFin m k) = 1 := by rw [dotProduct_comm, ← dotProduct_mulVec, hev]
  have h1 : diag e v a b * JFin m k = JFin m k - a • vecMulVec e v - b • vecMulVec v e := by
    simp only [diag, add_mul, one_mul, smul_mul_assoc, vecMulVec_mul, vecMul_vecMul, JFin_mul_self,
      vecMul_neg, vecMul_one, vecMulVec_neg, smul_neg]
    abel
  have h2 : (diag e v a b)ᵀ = 1 + a • vecMulVec (v ᵥ* JFin m k) e +
      b • vecMulVec (e ᵥ* JFin m k) v := by
    simp only [diag, transpose_add, transpose_one, transpose_smul, transpose_vecMulVec]
  rw [h1, h2]
  simp only [sub_mul, mul_add, mul_one, mul_smul_comm, smul_mul_assoc, mul_vecMulVec, h,
    vecMulVec_mulVec, d1, d2, d3, d4]
  ext p q
  simp [vecMulVec_apply]
  linear_combination (v p * e q - e p * v q) * hab

/-- If the row `j` of `J M` is not zero, there is a symplectic matrix `Y` such that the entry
`(j, j)` of `J M Y` is zero and the trace of `M Y` avoids a given value. -/
theorem exists_trace_ne [CharZero k] {M : Matrix (Fin (m + m)) (Fin (m + m)) k} {j : Fin (m + m)}
    (hM : (JFin m k * M) j ≠ 0) (c : k) : ∃ Y : Matrix (Fin (m + m)) (Fin (m + m)) k,
      Y * JFin m k * Yᵀ = JFin m k ∧ (JFin m k * M * Y) j j = 0 ∧ (M * Y).trace ≠ c := by
  set e : Fin (m + m) → k := Pi.single j 1 with he
  have hrow (N : Matrix (Fin (m + m)) (Fin (m + m)) k) : e ᵥ* N = N j := by
    rw [he, single_one_vecMul]; rfl
  -- a symplectic matrix `X` whose column `j` is dual to the row `j` of `J M`
  set w : Fin (m + m) → k := -((JFin m k * M) j ᵥ* JFin m k) with hw
  have hwJ : w ᵥ* JFin m k = (JFin m k * M) j := neg_vecMul_JFin_vecMul_JFin _
  have hw0 : w ≠ 0 := fun h ↦ hM (by rw [← hwJ, h, zero_vecMul])
  obtain ⟨g, hg⟩ := GLSymplecticFin.exists_mulVec_eq (K := k) (x := e) (y := w)
    (by simp [he]) hw0
  set X : Matrix (Fin (m + m)) (Fin (m + m)) k := (g : GL (Fin (m + m)) k).1 with hX
  have hX1 : X * JFin m k * Xᵀ = JFin m k := GLSymplecticFin.mem_iff.1 g.2
  have hX2 : Xᵀ * JFin m k * X = JFin m k := GLSymplecticFin.mem_iff'.1 g.2
  have hN : e ᵥ* (JFin m k * (M * X)) = e ᵥ* JFin m k := by
    rw [← Matrix.mul_assoc, ← vecMul_vecMul, hrow, ← hwJ, ← hg, vecMul_vecMul, ← vecMul_transpose,
      vecMul_vecMul, ← Matrix.mul_assoc, hX2]
  -- a vector `v` with `ω(e, v) = 1`
  obtain ⟨v, hv⟩ : ∃ v, e ⬝ᵥ JFin m k *ᵥ v = 1 := by
    obtain ⟨i, hi⟩ := exists_JFin_ne_zero (k := k) j
    refine ⟨Pi.single i (JFin m k j i)⁻¹, ?_⟩
    rw [he, single_one_dotProduct, mulVec_single, Pi.smul_apply, Matrix.col_apply, op_smul_eq_mul,
      mul_inv_cancel₀ hi]
  have htr (a b : k) : (M * (X * diag e v a b)).trace =
      (M * X).trace + a * (v ⬝ᵥ (JFin m k * (M * X)) *ᵥ e) + b := by
    have h1 : e ⬝ᵥ (JFin m k * (M * X)) *ᵥ v = 1 := by
      rw [dotProduct_mulVec, hN, ← dotProduct_mulVec, hv]
    rw [← Matrix.mul_assoc, diag, mul_add, mul_add, mul_one, trace_add, trace_add, mul_smul_comm,
      mul_smul_comm, trace_smul, trace_smul, mul_vecMulVec, mul_vecMulVec, trace_vecMulVec,
      trace_vecMulVec, dotProduct_comm, ← dotProduct_mulVec, mulVec_mulVec, dotProduct_comm _ (e ᵥ* _),
      ← dotProduct_mulVec, mulVec_mulVec, h1, smul_eq_mul, smul_eq_mul, mul_one]
  have hY (a b : k) (hab : a - b + a * b = 0) :
      (X * diag e v a b) * JFin m k * (X * diag e v a b)ᵀ = JFin m k := by
    rw [transpose_mul, Matrix.mul_assoc X, ← Matrix.mul_assoc _ _ Xᵀ, Matrix.mul_assoc X, diag_mem hv hab,
      hX1]
  have hzero (a b : k) : (JFin m k * M * (X * diag e v a b)) j j = 0 := by
    have h1 : (JFin m k * M * (X * diag e v a b)) j = e ᵥ* JFin m k ᵥ* diag e v a b := by
      rw [← hrow (JFin m k * M * (X * diag e v a b)), Matrix.mul_assoc, ← Matrix.mul_assoc M, ← Matrix.mul_assoc (JFin m k), ← vecMul_vecMul, hN]
    have h2 : e ⬝ᵥ JFin m k *ᵥ e = 0 := dotProduct_JFin_mulVec_self e
    have h3 : (e ᵥ* JFin m k) j = 0 := by
      rw [← h2, dotProduct_mulVec, he, dotProduct_single_one]
    rw [h1, diag, vecMul_add, vecMul_add, vecMul_one, vecMul_smul, vecMul_smul, vecMul_vecMulVec,
      vecMul_vecMulVec, ← dotProduct_mulVec, h2]
    simp [h3]
  by_contra! hcon
  have e1 := hcon _ (hY 0 0 (by ring)) (hzero 0 0)
  have e2 := hcon _ (hY 2 (-2) (by ring)) (hzero 2 (-2))
  have e3 := hcon _ (hY (-1) (-1 / 2) (by ring)) (hzero (-1) (-1 / 2))
  rw [htr] at e1 e2 e3
  have : (3 : k) = 0 := by linear_combination (3 : k) * e1 - e2 - 2 * e3
  norm_num at this

end EValues.Sp
