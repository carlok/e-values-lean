import EValues.SL.LinearElim

/-!
# Affine-linear functions are prime modulo `det - 1`

Let `A = k[X] / (det X - 1)`, given by a surjection `ρ` from the polynomial ring in the entries of
an `n × n` matrix, `n ≥ 2`. If `M ≠ 0`, a non-zero function `tr (M X) + c` is prime in `A`.
-/

namespace EValues.SL

open MvPolynomial Matrix

/-- Primality can be read off a presentation. -/
theorem prime_of_dvd_iff {P A S : Type*} [CommRing P] [CommRing A] [CommRing S] {ρ : P →+* A}
    (hρ : Function.Surjective ρ) (θ : P →+* S) {F : S} (hF : Prime F) {l : A} (hl : l ≠ 0)
    (h : ∀ p, l ∣ ρ p ↔ F ∣ θ p) : Prime l := by
  refine ⟨hl, fun hu ↦ hF.not_isUnit ?_, fun a b hab ↦ ?_⟩
  · have := (h 1).1 (hu.dvd)
    rw [map_one] at this
    exact isUnit_of_dvd_one this
  · obtain ⟨p, rfl⟩ := hρ a
    obtain ⟨q, rfl⟩ := hρ b
    rw [← map_mul, h, map_mul] at hab
    rw [h, h]
    exact hF.dvd_or_dvd hab

variable {k : Type*} [Field k] {m : ℕ} {A : Type*} [CommRing A] [Algebra k A]

theorem map_trace_mul {B : Type*} [CommRing B] [Algebra k B] {ι : Type*} [Fintype ι] (φ : A →ₐ[k] B)
    (M : Matrix ι ι k) (T : Matrix ι ι A) (c : k) :
    φ (trace (M.map (algebraMap k A) * T) + algebraMap k A c) =
      trace (M.map (algebraMap k B) * T.map φ) + algebraMap k B c := by
  rw [map_add, φ.commutes]
  congr 1
  simp only [trace, diag_apply, Matrix.mul_apply, map_sum, map_mul, map_apply, φ.commutes]

theorem det_map_algebraMap (Q : Matrix (Fin m) (Fin m) k) (hQ : Q.det = 1) :
    (Q.map (algebraMap k A)).det = 1 := by
  have : (Q.map (algebraMap k A)).det = algebraMap k A Q.det := (RingHom.map_det _ Q).symm
  rw [this, hQ, map_one]

/-- The case where a column operation `Q` has put a zero next to a non-zero entry of `M`. -/
theorem prime_trace_aux (ρ : MvPolynomial (Fin (m + 2) × Fin (m + 2)) k →ₐ[k] A)
    (hρ : Function.Surjective ρ)
    (hker : ∀ p, ρ p = 0 ↔ (mvPolynomialX (Fin (m + 2)) (Fin (m + 2)) k).det - 1 ∣ p)
    {M Q Q' N : Matrix (Fin (m + 2)) (Fin (m + 2)) k} (hQQ : Q * Q' = 1) (hQ : Q.det = 1)
    (hQ' : Q'.det = 1) (hNM : N = M * Q) {a b d : Fin (m + 2)} (hb : b ≠ a) (hNa : N d a ≠ 0)
    (hNb : N d b = 0) (c : k)
    (hne : trace (M.map (algebraMap k A) * of fun i j ↦ ρ (X (i, j))) + algebraMap k A c ≠ 0) :
    Prime (trace (M.map (algebraMap k A) * of fun i j ↦ ρ (X (i, j))) + algebraMap k A c) := by
  set W := filled N c a d with hW
  set θ : MvPolynomial (Fin (m + 2) × Fin (m + 2)) k →ₐ[k] MvPolynomial (Var a d) k :=
    aeval fun p : Fin (m + 2) × Fin (m + 2) ↦
      (Q.map (algebraMap k (MvPolynomial (Var a d) k)) * W) p.1 p.2 with hθ
  have hθX : (mvPolynomialX (Fin (m + 2)) (Fin (m + 2)) k).map θ =
      Q.map (algebraMap k (MvPolynomial (Var a d) k)) * W :=
    mvPolynomialX_mapMatrix_aeval k _
  have hθdet : θ (mvPolynomialX (Fin (m + 2)) (Fin (m + 2)) k).det = W.det := by
    rw [AlgHom.map_det, AlgHom.mapMatrix_apply, hθX, det_mul, det_map_algebraMap Q hQ, one_mul]
  -- the linear function, upstairs
  set l : MvPolynomial (Fin (m + 2) × Fin (m + 2)) k :=
    trace (M.map (algebraMap k _) * mvPolynomialX (Fin (m + 2)) (Fin (m + 2)) k) +
      algebraMap k _ c with hl
  have hρl : ρ l = trace (M.map (algebraMap k A) * of fun i j ↦ ρ (X (i, j))) + algebraMap k A c :=
    map_trace_mul ρ M _ c
  have hθl : θ l = 0 := by
    rw [hl, map_trace_mul, hθX, ← Matrix.mul_assoc, ← Matrix.map_mul, ← hNM]
    exact trace_mul_filled hNa
  rw [← hρl] at hne ⊢
  refine prime_of_dvd_iff (ρ := ρ.toRingHom) hρ θ.toRingHom
    (prime_det_filled (c := c) hb hNb) hne fun p ↦ ⟨?_, ?_⟩
  · rintro ⟨q, hq⟩
    obtain ⟨q, rfl⟩ := hρ q
    have h0 : ρ (p - l * q) = 0 := by
      rw [map_sub, map_mul]
      exact sub_eq_zero.2 hq
    obtain ⟨r, hr⟩ := (hker _).1 h0
    refine ⟨θ r, ?_⟩
    have := congrArg θ hr
    rw [map_sub, map_mul, hθl, zero_mul, sub_zero, map_mul, map_sub, hθdet, map_one] at this
    exact this
  · rintro ⟨q, hq⟩
    -- the generic point of the zero set of the linear function
    let B := A ⧸ Ideal.span {ρ l}
    let π : A →ₐ[k] B := Ideal.Quotient.mkₐ k _
    set Y : Matrix (Fin (m + 2)) (Fin (m + 2)) B :=
      (mvPolynomialX (Fin (m + 2)) (Fin (m + 2)) k).map (π.comp ρ) with hY
    have hYl : trace (M.map (algebraMap k B) * Y) + algebraMap k B c = 0 := by
      rw [hY, ← map_trace_mul]
      exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
    have hYdet : Y.det = 1 := by
      have h1 : (π.comp ρ) ((mvPolynomialX (Fin (m + 2)) (Fin (m + 2)) k).det - 1) = 0 := by
        rw [AlgHom.comp_apply, (hker _).2 dvd_rfl, map_zero]
      rw [map_sub, map_one, AlgHom.map_det] at h1
      exact sub_eq_zero.1 h1
    set Z := Q'.map (algebraMap k B) * Y with hZdef
    have hQZ : Q.map (algebraMap k B) * Z = Y := by
      rw [hZdef, ← Matrix.mul_assoc, ← Matrix.map_mul, hQQ,
        Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul]
    have hZ : trace (N.map (algebraMap k B) * Z) + algebraMap k B c = 0 := by
      rw [hNM, Matrix.map_mul, Matrix.mul_assoc, hQZ, hYl]
    set ι : MvPolynomial (Var a d) k →ₐ[k] B := aeval fun p : Var a d ↦ Z p.1.1 p.1.2 with hι
    have hιW : W.map ι = Z := filled_map hNa Z hZ
    have hιdet : ι (W.det - 1) = 0 := by
      rw [map_sub, map_one, AlgHom.map_det, AlgHom.mapMatrix_apply, hιW, det_mul, hYdet,
        det_map_algebraMap Q' hQ', one_mul, sub_self]
    have hcomp : ι.comp θ = π.comp ρ := by
      refine MvPolynomial.algHom_ext fun p ↦ ?_
      have h1 : (Q.map (algebraMap k (MvPolynomial (Var a d) k)) * W).map ι = Y := by
        rw [Matrix.map_mul, hιW, Matrix.map_map, ← hQZ]
        congr 1
        ext i j
        exact ι.commutes _
      rw [AlgHom.comp_apply, hθ, aeval_X]
      exact congrFun (congrFun h1 p.1) p.2
    have h2 : π (ρ p) = 0 := by
      have h3 := DFunLike.congr_fun hcomp p
      have h4 : θ p = (W.det - 1) * q := hq
      rw [AlgHom.comp_apply, AlgHom.comp_apply, h4, map_mul, hιdet, zero_mul] at h3
      exact h3.symm
    exact Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 h2)

/-- A non-zero function `tr (M X) + c`, `M ≠ 0`, is prime in `k[X] / (det X - 1)`. -/
theorem prime_trace_of_presentation (ρ : MvPolynomial (Fin (m + 2) × Fin (m + 2)) k →ₐ[k] A)
    (hρ : Function.Surjective ρ)
    (hker : ∀ p, ρ p = 0 ↔ (mvPolynomialX (Fin (m + 2)) (Fin (m + 2)) k).det - 1 ∣ p)
    {M : Matrix (Fin (m + 2)) (Fin (m + 2)) k} (hM : M ≠ 0) (c : k)
    (hne : trace (M.map (algebraMap k A) * of fun i j ↦ ρ (X (i, j))) + algebraMap k A c ≠ 0) :
    Prime (trace (M.map (algebraMap k A) * of fun i j ↦ ρ (X (i, j))) + algebraMap k A c) := by
  obtain ⟨d, a, hda⟩ : ∃ d a, M d a ≠ 0 := by
    by_contra! h
    exact hM (Matrix.ext h)
  obtain ⟨b, hb⟩ := exists_ne a
  refine prime_trace_aux ρ hρ hker (M := M) (Q := transvection a b (-(M d b / M d a)))
    (Q' := transvection a b (M d b / M d a)) ?_ (det_transvection_of_ne _ _ hb.symm _)
    (det_transvection_of_ne _ _ hb.symm _) rfl hb (d := d) ?_ ?_ c hne
  · rw [transvection_mul_transvection_same _ _ hb.symm, neg_add_cancel, transvection_zero]
  · rwa [mul_transvection_apply_of_ne _ _ _ _ hb.symm]
  · rw [mul_transvection_apply_same, neg_mul, div_mul_cancel₀ _ hda, add_neg_cancel]

end EValues.SL
