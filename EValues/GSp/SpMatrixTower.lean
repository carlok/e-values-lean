import EValues.GSp.SpMatrix

/-!
# Linear functions on groups of matrices that contain `Sp₂ₘ`

If a ring exhausted by coordinate rings of groups contains the coordinate ring of a group `G` of
matrices of size `2m` that contains `Sp₂ₘ`, then `tr (M X) + ξ` is a prime element of it, for every
matrix `M ≠ 0` and every linear combination `ξ` of units. Here `X` is the generic matrix of `G`.
-/

namespace EValues

open TauCeti TauCeti.Bialgebra Matrix

universe u

theorem JFin_self {k : Type*} [Field k] {m : ℕ} (j : Fin (m + m)) : JFin m k j j = 0 := by
  have h := dotProduct_JFin_mulVec_self (R := k) (Pi.single j 1)
  simpa using h

variable {k : Type u} [Field k] {m : ℕ} {A : Type u} [CommRing A] [HopfAlgebra k A]
  {p : A →ₐc[k] Sp.O k m} {X : Fin (m + m) → Fin (m + m) → A}

/-- The long root vector of `e_j` sends `tr (M X)` to the linear form with the coefficients of the row
`j` of `J M` in the entries of the column `j` of `X`. -/
theorem SpMatrix.long_root_trace {d : Derivation k A (CounitAlgebra k A k)} {j : Fin (m + m)}
    (hd : ∀ a b, leftInvariantDerivation d (X a b) = JFin m k j b • X a j)
    (M : Matrix (Fin (m + m)) (Fin (m + m)) k) :
    leftInvariantDerivation d (∑ a, ∑ b, M a b • X b a) = ∑ b, (JFin m k * M) j b • X b j := by
  simp only [map_sum, Derivation.map_smul, hd, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [← Finset.sum_smul, Matrix.mul_apply]
  simp only [mul_comm]

/-- The long root vector of `e_l` sends a linear form in the entries of the column `j` to the same
form in the entries of the column `l`, up to a scalar. -/
theorem SpMatrix.long_root_column {d : Derivation k A (CounitAlgebra k A k)} {l : Fin (m + m)}
    (hd : ∀ a b, leftInvariantDerivation d (X a b) = JFin m k l b • X a l)
    (r : Fin (m + m) → k) (j : Fin (m + m)) :
    leftInvariantDerivation d (∑ b, r b • X b j) = JFin m k l j • ∑ b, r b • X b l := by
  rw [map_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun b _ ↦ by rw [Derivation.map_smul, hd, smul_comm]

/-- **Theorem 1.4(a) for all connected groups of matrices that contain `Sp₂ₘ`.** -/
theorem HopfTower.prime_incl_trace_add_of_Sp [IsAlgClosed k] [CharZero k] {E : Type u} [CommRing E]
    [IsDomain E] [Algebra k E] (T : HopfTower k E) {i : T.ι} (e : A →ₐc[k] T.O i)
    (he : Function.Injective e) (h : SpMatrix p X) {M : Matrix (Fin (m + m)) (Fin (m + m)) k}
    (hM : M ≠ 0) {ξ : E} (hξ : ξ ∈ unitSpan E) :
    Prime (T.incl i (e (∑ a, ∑ b, M a b • X b a)) + ξ) := by
  have := T.isDomain i
  have : IsDomain A := he.isDomain (e : A →+* T.O i)
  obtain ⟨j, hj⟩ := Sp.exists_row_ne_zero hM
  obtain ⟨d, hd, hdX⟩ := h.exists_long_root j
  -- a second long root subgroup, which moves the entries of the column `j`
  obtain ⟨l, hl⟩ : ∃ l, JFin m k l j ≠ 0 := by
    obtain ⟨l, hl⟩ := Sp.exists_JFin_ne_zero (k := k) j
    refine ⟨l, fun h ↦ hl ?_⟩
    have h1 := congrFun (congrFun (JFin_transpose m k) l) j
    rw [transpose_apply, Matrix.neg_apply, h, neg_zero] at h1
    exact h1
  obtain ⟨d₁, hd₁, hdX₁⟩ := h.exists_long_root l
  refine T.prime_incl_add_of_linear_flow e he d hd (SpMatrix.long_root_trace hdX M) ?_
    (h.prime_column hj j) d₁ hd₁ ?_ ?_ (fun c ↦ ?_) hξ
  · rw [SpMatrix.long_root_column hdX, JFin_self, zero_smul]
  · rw [SpMatrix.long_root_column hdX₁]
    exact smul_ne_zero hl (h.prime_column hj l).ne_zero
  · rw [SpMatrix.long_root_column hdX₁, Derivation.map_smul, SpMatrix.long_root_column hdX₁, JFin_self,
      zero_smul, smul_zero]
  · -- a point of `Sp₂ₘ` where the coefficient vanishes and the trace avoids `c`
    obtain ⟨Y, hY, h0, htr⟩ := Sp.exists_trace_ne hj c
    obtain ⟨y, hy⟩ := Sp.exists_pt (k := k) hY
    have hX (a b) : (y.comp (p : A →ₐ[k] Sp.O k m)) (X a b) = Y a b := by
      rw [← hy, ← h.map]
      rfl
    refine ⟨_, (Sp.reach_of_field y).push p, ?_, ?_⟩
    · rw [map_sum, ← h0, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun b _ ↦ by rw [map_smul, hX, smul_eq_mul]
    · convert htr using 1
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, map_sum, map_smul, hX,
        smul_eq_mul]

/-- The same for the matrix `Φ = P X Q`, with invertible matrices `P`, `Q` over `k`: the elements
`tr (M Φ) + ξ`, `M ≠ 0`, are prime. -/
theorem HopfTower.prime_trace_add_of_Sp [IsAlgClosed k] [CharZero k] {E : Type u} [CommRing E]
    [IsDomain E] [Algebra k E] (T : HopfTower k E) {i : T.ι} (e : A →ₐc[k] T.O i)
    (he : Function.Injective e) (h : SpMatrix p X) {P Q : Matrix (Fin (m + m)) (Fin (m + m)) k}
    (hP : IsUnit P.det) (hQ : IsUnit Q.det) {Φ : Matrix (Fin (m + m)) (Fin (m + m)) E}
    (hΦ : Φ = P.map (algebraMap k E) * (Matrix.of fun a b ↦ T.incl i (e (X a b))) *
      Q.map (algebraMap k E))
    {M : Matrix (Fin (m + m)) (Fin (m + m)) k} (hM : M ≠ 0) {ξ : E} (hξ : ξ ∈ unitSpan E) :
    Prime ((M.map (algebraMap k E) * Φ).trace + ξ) := by
  have hN : Q * M * P ≠ 0 := by
    intro h0
    refine hM ?_
    have h1 := congrArg (fun N ↦ Q⁻¹ * N * P⁻¹) h0
    simpa [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hP, Matrix.nonsing_inv_mul_cancel_left _ _ hQ]
      using h1
  have h1 := T.prime_incl_trace_add_of_Sp e he h hN hξ
  convert h1 using 2
  have h2 : (M.map (algebraMap k E) * Φ).trace = ((Q * M * P).map (algebraMap k E) *
      Matrix.of fun a b ↦ T.incl i (e (X a b))).trace := by
    rw [hΦ, ← Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.map_mul, Matrix.map_mul]
    simp only [Matrix.mul_assoc]
  rw [h2]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply (N := Matrix.of _), map_sum,
    Matrix.map_apply, Matrix.of_apply, Algebra.smul_def, AlgHomClass.commutes, map_mul]

/-- The case of `M` of rank one: the elements `uᵀ Φ v + ξ`, `u, v ≠ 0`, are prime. -/
theorem HopfTower.prime_form_add_of_Sp [IsAlgClosed k] [CharZero k] {E : Type u} [CommRing E]
    [IsDomain E] [Algebra k E] (T : HopfTower k E) {i : T.ι} (e : A →ₐc[k] T.O i)
    (he : Function.Injective e) (h : SpMatrix p X) {P Q : Matrix (Fin (m + m)) (Fin (m + m)) k}
    (hP : IsUnit P.det) (hQ : IsUnit Q.det) {Φ : Matrix (Fin (m + m)) (Fin (m + m)) E}
    (hΦ : Φ = P.map (algebraMap k E) * (Matrix.of fun a b ↦ T.incl i (e (X a b))) *
      Q.map (algebraMap k E))
    {u v : Fin (m + m) → k} (hu : u ≠ 0) (hv : v ≠ 0) {ξ : E} (hξ : ξ ∈ unitSpan E) :
    Prime ((algebraMap k E ∘ u) ⬝ᵥ Φ *ᵥ (algebraMap k E ∘ v) + ξ) := by
  have h1 := T.prime_trace_add_of_Sp e he h hP hQ hΦ (M := vecMulVec v u) (vecMulVec_ne_zero hv hu) hξ
  convert h1 using 2
  have h2 : (vecMulVec v u).map (algebraMap k E) =
      vecMulVec (algebraMap k E ∘ v) (algebraMap k E ∘ u) := by
    ext a b
    simp [vecMulVec_apply]
  rw [h2, vecMulVec_mul, trace_vecMulVec, dotProduct_mulVec, dotProduct_comm]

end EValues
