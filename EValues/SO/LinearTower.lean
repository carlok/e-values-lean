import EValues.SO.LinearExc
import EValues.Tower.FactorisationAux3

/-!
# Theorem 1.4(a) for `SOₙ`

If a ring exhausted by coordinate rings of groups contains the coordinate ring of `SOₙ`, `n ≥ 4`,
then `uᵀ X v + ξ` is a prime element of it for `u, v ≠ 0` and every linear combination `ξ` of units,
unless `n = 4`, `ξ = 0` and `u`, `v` are isotropic; in this case it is not prime. Here `X` is the
generic matrix of `SOₙ`. The last theorem is the same for a matrix `Φ = A X P`, where `A` and `P` are
invertible matrices over `k`: this is the generic matrix, up to a left factor over `k`, of the
special orthogonal group of the symmetric matrix `J = Pᵀ P`, and every invertible symmetric matrix is
of this form.
-/

namespace EValues

open TauCeti TauCeti.Bialgebra Matrix

universe u

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {E : Type u} [CommRing E] [IsDomain E]
  [Algebra k E] {n : ℕ}

/-- **Theorem 1.4(a) for `SOₙ`.** -/
theorem HopfTower.prime_bilin_add_SO (T : HopfTower k E) {i : T.ι} (e : SO.O k n →ₐc[k] T.O i)
    (he : Function.Injective e) (hn : 4 ≤ n) {u v : Fin n → k} (hu : u ≠ 0) (hv : v ≠ 0) {ξ : E}
    (hξ : ξ ∈ unitSpan E) (h : ¬ (n = 4 ∧ ξ = 0 ∧ u ⬝ᵥ u = 0 ∧ v ⬝ᵥ v = 0)) :
    Prime (T.incl i (e (SO.bilin k n u v)) + ξ) := by
  obtain ⟨j, hij, w, hw, rfl⟩ := T.exists_unitSpan_ge i hξ
  rw [← T.incl_trans hij, ← map_add]
  refine T.prime_incl fun l hjl ↦ ?_
  have := T.isDomain l
  have h1 := SO.prime_map_bilin_add ((T.trans hjl).comp ((T.trans hij).comp e))
    ((T.trans_injective hjl).comp ((T.trans_injective hij).comp he)) hn hu hv
    (unitSpan_map (T.trans hjl : T.O j →+* T.O l) hw) (fun h2 ↦ h ⟨h2.1, ?_, h2.2.2⟩)
  · rw [map_add]
    exact h1
  · rw [← T.incl_trans hjl]
    exact (congrArg _ h2.2.1).trans (map_zero _)

/-- For isotropic `u` and `v` the function `uᵀ X v` on `SO₄` is not prime. -/
theorem HopfTower.not_prime_bilin_SO (T : HopfTower k E) {i : T.ι} (e : SO.O k 4 →ₐc[k] T.O i)
    (he : Function.Injective e) {u v : Fin 4 → k} (hu : u ≠ 0) (hv : v ≠ 0) (huu : u ⬝ᵥ u = 0)
    (hvv : v ⬝ᵥ v = 0) : ¬ Prime (T.incl i (e (SO.bilin k 4 u v))) := by
  intro hp
  obtain ⟨y, y', hd, h⟩ := SO.exists_dvd_mul hu hv huu hvv
  have key (y : SO.O k 4) (hy : T.incl i (e (SO.bilin k 4 u v)) ∣ T.incl i (e y)) :
      ∃ (l : T.ι) (f : SO.O k 4 →ₐc[k] T.O l), Function.Injective f ∧
        f (SO.bilin k 4 u v) ∣ f y := by
    obtain ⟨c, hc⟩ := hy
    obtain ⟨l, hil, c', rfl⟩ := T.exists_ge i c
    refine ⟨l, (T.trans hil).comp e, (T.trans_injective hil).comp he, c', T.incl_injective l ?_⟩
    rw [map_mul]
    exact ((T.incl_trans hil _).trans hc).trans (congrArg (· * _) (T.incl_trans hil _).symm)
  have h1 : T.incl i (e (SO.bilin k 4 u v)) ∣ T.incl i (e y) * T.incl i (e y') := by
    rw [← map_mul, ← map_mul]
    exact map_dvd _ (map_dvd _ hd)
  rcases hp.dvd_or_dvd h1 with h2 | h2
  · obtain ⟨l, f, hf, h3⟩ := key _ h2
    have := T.isDomain l
    exact (h _ f hf).1 h3
  · obtain ⟨l, f, hf, h3⟩ := key _ h2
    have := T.isDomain l
    exact (h _ f hf).2 h3

/-- **Theorem 1.4(a) for `SOₙ`, with the exact condition.** -/
theorem HopfTower.prime_bilin_add_SO_iff (T : HopfTower k E) {i : T.ι} (e : SO.O k n →ₐc[k] T.O i)
    (he : Function.Injective e) (hn : 4 ≤ n) {u v : Fin n → k} (hu : u ≠ 0) (hv : v ≠ 0) {ξ : E}
    (hξ : ξ ∈ unitSpan E) : Prime (T.incl i (e (SO.bilin k n u v)) + ξ) ↔
      ¬ (n = 4 ∧ ξ = 0 ∧ u ⬝ᵥ u = 0 ∧ v ⬝ᵥ v = 0) := by
  refine ⟨?_, T.prime_bilin_add_SO e he hn hu hv hξ⟩
  rintro h ⟨rfl, rfl, huu, hvv⟩
  rw [add_zero] at h
  exact T.not_prime_bilin_SO e he hu hv huu hvv h

/-- An invertible symmetric matrix over an algebraically closed field is of the form `Pᵀ P`. -/
theorem exists_transpose_mul_self {J : Matrix (Fin n) (Fin n) k} (hJ : Jᵀ = J) (hd : IsUnit J.det) :
    ∃ P : Matrix (Fin n) (Fin n) k, IsUnit P.det ∧ Pᵀ * P = J := by
  let B : LinearMap.BilinForm k (Fin n → k) := Matrix.toLinearMap₂' k J
  have hBJ (x y) : B x y = x ⬝ᵥ J *ᵥ y := toLinearMap₂'_apply' _ _ _
  have hB : B.IsSymm := ⟨fun x y ↦ by
    rw [hBJ, hBJ, dotProduct_mulVec, ← mulVec_transpose, hJ, dotProduct_comm]⟩
  have hnd : ∀ x, (∀ y, B x y = 0) → x = 0 := by
    intro x hx
    have h1 : x ᵥ* J = 0 := dotProduct_eq_zero _ fun y ↦ by rw [← dotProduct_mulVec, ← hBJ, hx]
    have h2 := congrArg (· ᵥ* J⁻¹) h1
    simpa [vecMul_vecMul, Matrix.mul_nonsing_inv _ hd] using h2
  have hW : (B.restrict ⊤).Nondegenerate := by
    constructor
    · exact fun x hx ↦ Subtype.ext (hnd _ fun y ↦ hx ⟨y, trivial⟩)
    · exact fun x hx ↦ Subtype.ext (hnd _ fun y ↦ (hB.eq _ _).symm.trans (hx ⟨y, trivial⟩))
  obtain ⟨e, -, h1, h2⟩ := exists_orthonormal hB hW
  have hr : Module.finrank k (⊤ : Submodule k (Fin n → k)) = n := by simp
  let Q : Matrix (Fin n) (Fin n) k := Matrix.of fun p q ↦ e (Fin.cast hr.symm q) p
  have hQ : Qᵀ * J * Q = 1 := by
    ext p q
    have h3 : (Qᵀ * J * Q) p q = B (e (Fin.cast hr.symm p)) (e (Fin.cast hr.symm q)) := by
      rw [hBJ, Matrix.mul_assoc, Matrix.mul_apply]
      rfl
    rw [h3]
    rcases eq_or_ne p q with rfl | hpq
    · rw [h1, one_apply_eq]
    · rw [h2 _ _ (by simpa [Fin.ext_iff] using hpq), one_apply_ne hpq]
  have hQd : IsUnit Q.det := Matrix.isUnit_det_of_left_inverse hQ
  refine ⟨Q⁻¹, by rwa [Matrix.isUnit_nonsing_inv_det_iff], ?_⟩
  have h4 : Qᵀ⁻¹ * (Qᵀ * J * Q) * Q⁻¹ = J := by
    rw [Matrix.mul_assoc Qᵀ, Matrix.nonsing_inv_mul_cancel_left _ _ (by rwa [det_transpose]),
      Matrix.mul_nonsing_inv_cancel_right _ _ hQd]
  rw [hQ, Matrix.mul_one] at h4
  rw [transpose_nonsing_inv, h4]

/-- **Theorem 1.4(a) for the special orthogonal group of a symmetric matrix `J`.** Let `J = Pᵀ P` and
`Φ = A X P`, where `X` is the generic matrix of `SOₙ` and `A`, `P` are invertible matrices over `k`.
Then `uᵀ Φ v + ξ` is prime, unless `n = 4`, `ξ = 0`, `vᵀ J v = 0` and `uᵀ Φ J⁻¹ Φᵀ u = 0`, when it is
not. -/
theorem HopfTower.prime_form_add_iff (T : HopfTower k E) {i : T.ι} (e : SO.O k n →ₐc[k] T.O i)
    (he : Function.Injective e) (hn : 4 ≤ n) {J P A : Matrix (Fin n) (Fin n) k} (hP : Pᵀ * P = J)
    (hPd : IsUnit P.det) (hAd : IsUnit A.det) {Φ : Matrix (Fin n) (Fin n) E}
    (hΦ : Φ = A.map (algebraMap k E) * (Matrix.of fun p q ↦ T.incl i (e (SO.x k n p q))) *
      P.map (algebraMap k E))
    {u v : Fin n → k} (hu : u ≠ 0) (hv : v ≠ 0) {ξ : E} (hξ : ξ ∈ unitSpan E) :
    Prime ((algebraMap k E ∘ u) ⬝ᵥ Φ *ᵥ (algebraMap k E ∘ v) + ξ) ↔
      ¬ (n = 4 ∧ ξ = 0 ∧ v ⬝ᵥ J *ᵥ v = 0 ∧ (algebraMap k E ∘ u) ⬝ᵥ
        (Φ * J⁻¹.map (algebraMap k E) * Φᵀ) *ᵥ (algebraMap k E ∘ u) = 0) := by
  set X : Matrix (Fin n) (Fin n) E := Matrix.of fun p q ↦ T.incl i (e (SO.x k n p q)) with hX
  have hu' : u ᵥ* A ≠ 0 := fun h ↦ hu (by
    have h1 := congrArg (· ᵥ* A⁻¹) h
    simpa [vecMul_vecMul, Matrix.mul_nonsing_inv _ hAd] using h1)
  have hv' : P *ᵥ v ≠ 0 := fun h ↦ hv (by
    have h1 := congrArg (P⁻¹ *ᵥ ·) h
    simpa [mulVec_mulVec, Matrix.nonsing_inv_mul _ hPd] using h1)
  have hvm (w : Fin n → k) (M : Matrix (Fin n) (Fin n) k) :
      (algebraMap k E ∘ w) ᵥ* M.map (algebraMap k E) = algebraMap k E ∘ (w ᵥ* M) :=
    funext fun q ↦ (RingHom.map_vecMul (algebraMap k E) M w q).symm
  have hmv (w : Fin n → k) (M : Matrix (Fin n) (Fin n) k) :
      M.map (algebraMap k E) *ᵥ (algebraMap k E ∘ w) = algebraMap k E ∘ (M *ᵥ w) :=
    funext fun q ↦ (RingHom.map_mulVec (algebraMap k E) M w q).symm
  have h1 : (algebraMap k E ∘ u) ⬝ᵥ Φ *ᵥ (algebraMap k E ∘ v) =
      T.incl i (e (SO.bilin k n (u ᵥ* A) (P *ᵥ v))) := by
    have hb (w y : Fin n → k) : (algebraMap k E ∘ w) ⬝ᵥ X *ᵥ (algebraMap k E ∘ y) =
        T.incl i (e (SO.bilin k n w y)) := by
      rw [SO.bilin_eq]
      simp only [map_sum, map_smul]
      simp only [dotProduct, mulVec, hX, Matrix.of_apply, Algebra.smul_def, Function.comp_apply]
      exact Finset.sum_congr rfl fun p _ ↦ congrArg _ (Finset.sum_congr rfl fun q _ ↦ mul_comm _ _)
    rw [hΦ, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, hvm, hmv, hb]
  have hXX : X * Xᵀ = 1 := by
    let G : SO.O k n →+* E := (T.incl i : T.O i →+* E).comp (e : SO.O k n →+* T.O i)
    have h2 := congrArg (fun N ↦ N.map G) (SO.x_mul k n)
    rw [Matrix.map_mul, Matrix.transpose_map, Matrix.map_one _ (map_zero _) (map_one _)] at h2
    exact h2
  have h2 : Φ * J⁻¹.map (algebraMap k E) * Φᵀ = (A * Aᵀ).map (algebraMap k E) := by
    have h3 : P * J⁻¹ * Pᵀ = 1 := by
      rw [← hP, Matrix.mul_inv_rev, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hPd, one_mul,
        Matrix.nonsing_inv_mul _ (by rwa [det_transpose])]
    have h4 : P.map (algebraMap k E) * J⁻¹.map (algebraMap k E) * (P.map (algebraMap k E))ᵀ = 1 := by
      rw [← Matrix.transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, h3,
        Matrix.map_one _ (map_zero _) (map_one _)]
    calc Φ * J⁻¹.map (algebraMap k E) * Φᵀ
        = A.map (algebraMap k E) * (X * (P.map (algebraMap k E) * J⁻¹.map (algebraMap k E) *
            (P.map (algebraMap k E))ᵀ) * Xᵀ) * (A.map (algebraMap k E))ᵀ := by
          rw [hΦ]
          simp only [transpose_mul, Matrix.mul_assoc]
      _ = (A * Aᵀ).map (algebraMap k E) := by
          rw [h4, Matrix.mul_one, hXX, Matrix.mul_one, Matrix.map_mul, Matrix.transpose_map]
  have h3 : (algebraMap k E ∘ u) ⬝ᵥ (Φ * J⁻¹.map (algebraMap k E) * Φᵀ) *ᵥ (algebraMap k E ∘ u) =
      algebraMap k E ((u ᵥ* A) ⬝ᵥ (u ᵥ* A)) := by
    rw [h2, hmv, ← RingHom.map_dotProduct, ← mulVec_mulVec, dotProduct_mulVec,
      mulVec_transpose]
  have h4 : v ⬝ᵥ J *ᵥ v = (P *ᵥ v) ⬝ᵥ (P *ᵥ v) := by
    rw [← hP, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  rw [h1, h3, h4, map_eq_zero_iff _ (algebraMap k E).injective,
    T.prime_bilin_add_SO_iff e he hn hu' hv' hξ, and_comm (a := (P *ᵥ v) ⬝ᵥ (P *ᵥ v) = 0)]

end EValues
