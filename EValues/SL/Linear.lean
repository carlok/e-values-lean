import EValues.Defs
import EValues.SL.LinearPrime
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.PolynomialPresentation
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Tangent.Basic
import TauCeti.RingTheory.Derivation.LocallyNilpotent

/-!
# Linear functions on `SLₙ`

A non-constant affine-linear function in the entries is a prime element of the coordinate ring of
`SLₙ`, `n ≥ 2`, and some root subgroup moves it linearly without fixing it.
-/

namespace EValues.SL

open TauCeti TauCeti.Bialgebra

universe u

variable (k : Type u) [Field k] (n : ℕ)

/-- The coordinate ring of `SLₙ`, as a commutative Hopf algebra. -/
abbrev O : Type u := SpecialLinear.coordinateHopfAlgebra k n

/-- The entry `(i, j)` of the generic matrix of `SLₙ`. -/
noncomputable def x (i j : Fin n) : O k n :=
  (SpecialLinear.polynomialPresentation k n).symm (Ideal.Quotient.mk _ (MvPolynomial.X (i, j)))

/-- The function `X ↦ tr (M X) + c` on `SLₙ`. -/
noncomputable def linear (M : Matrix (Fin n) (Fin n) k) (c : k) : O k n :=
  ∑ i, ∑ j, M i j • x k n j i + algebraMap k (O k n) c

variable {n}

variable (n) in
/-- The entry `x i j` is the image of the entry of the generic matrix of `GLₙ`. -/
theorem x_eq (i j : Fin n) :
    x k n i j = (SpecialLinear.coordinateMap k n).hom (GeneralLinear.genericMatrix k n i j) := by
  rw [x, SpecialLinear.polynomialPresentation_symm_mk, MvPolynomial.aeval_X, Matrix.map_apply]

variable (n) in
/-- The entries generate the coordinate ring. -/
theorem adjoin_x : Algebra.adjoin k (Set.range fun p : Fin n × Fin n ↦ x k n p.1 p.2) = ⊤ := by
  simp only [x_eq]
  exact SpecialLinear.adjoin_range_map_genericMatrix k n

variable {k} in
/-- The left-invariant derivation with matrix `T` at the identity sends the generic matrix `X` to
`X T`. -/
theorem leftInvariantDerivation_x (d : Derivation k (O k n) (CounitAlgebra k (O k n) k))
    (p q : Fin n) : leftInvariantDerivation d (x k n p q) =
      ∑ r, (SpecialLinear.tangentMatrix n d : Matrix (Fin n) (Fin n) k) r q • x k n p r := by
  rw [x_eq, ← BialgHom.map_leftInvariantDerivation,
    GeneralLinear.leftInvariantDerivation_genericMatrix, map_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [map_smul, ← x_eq]
  congr 1

variable {k} in
/-- The point of `SLₙ` with matrix `Y`. -/
noncomputable def pt (Y : Matrix.SpecialLinearGroup (Fin n) k) : O k n →ₐ[k] k :=
  ((SpecialLinear.pointsMulEquiv (R := k) (A := k) n).symm Y).ofConv

variable {k} in
theorem pt_x (Y : Matrix.SpecialLinearGroup (Fin n) k) (i j : Fin n) :
    pt Y (x k n i j) = Y i j := by
  rw [x_eq]
  exact SpecialLinear.ofConv_pointsMulEquiv_symm_genericMatrix k n Y i j

variable {k} in
/-- A non-zero linear form does not vanish on all possible columns of matrices of `SLₙ`. -/
theorem sum_smul_x_ne_zero {v : Fin n → k} (hv : v ≠ 0) (i : Fin n) :
    ∑ p, v p • x k n p i ≠ 0 := by
  intro h
  have key : ∀ Y : Matrix.SpecialLinearGroup (Fin n) k, ∑ p, v p * Y p i = 0 := by
    intro Y
    have := congrArg (pt Y) h
    simpa [map_sum, pt_x] using this
  have hi : v i = 0 := by simpa [Matrix.one_apply] using key 1
  refine hv (funext fun p ↦ ?_)
  by_cases hpi : p = i
  · rw [hpi, hi, Pi.zero_apply]
  · have := key ⟨Matrix.transvection p i 1, Matrix.det_transvection_of_ne p i hpi 1⟩
    simpa [Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply, mul_add,
      Finset.sum_add_distrib, hi] using this

theorem exists_linear_flow [CharZero k] (hn : 2 ≤ n) {M : Matrix (Fin n) (Fin n) k} (hM : M ≠ 0)
    (c : k) : ∃ d : Derivation k (O k n) (CounitAlgebra k (O k n) k),
      LocNilp (leftInvariantDerivation d) ∧ leftInvariantDerivation d (linear k n M c) ≠ 0 ∧
        leftInvariantDerivation d (leftInvariantDerivation d (linear k n M c)) = 0 := by
  obtain ⟨j, hj⟩ : ∃ j, M j ≠ 0 := by
    by_contra! h
    exact hM (funext h)
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
  obtain ⟨i, hij⟩ := exists_ne j
  let d := (SpecialLinear.tangentLieEquivSl (R := k) (B := k) n).symm
    (LieAlgebra.SpecialLinear.single i j hij 1)
  have hd : (SpecialLinear.tangentMatrix n d : Matrix (Fin n) (Fin n) k) = Matrix.single i j 1 := by
    rw [← SpecialLinear.tangentLieEquivSl_apply, LieEquiv.apply_symm_apply,
      LieAlgebra.SpecialLinear.val_single]
  have hx : ∀ p q, leftInvariantDerivation d (x k n p q) = if q = j then x k n p i else 0 := by
    intro p q
    rw [leftInvariantDerivation_x, hd]
    by_cases hq : q = j
    · subst hq
      simp [Matrix.single_apply]
    · simp [hq, Ne.symm hq]
  have hxx : ∀ p q, leftInvariantDerivation d (leftInvariantDerivation d (x k n p q)) = 0 := by
    intro p q
    rw [hx]
    split_ifs
    · rw [hx, ite_eq_right hij]
    · exact map_zero _
  have hl : leftInvariantDerivation d (linear k n M c) = ∑ p, M j p • x k n p i := by
    rw [linear, map_add, Derivation.map_algebraMap, add_zero, map_sum]
    rw [Finset.sum_eq_single j]
    · rw [map_sum]
      exact Finset.sum_congr rfl fun p _ ↦ by rw [Derivation.map_smul, hx, ite_eq_left rfl]
    · intro q _ hq
      rw [map_sum]
      exact Finset.sum_eq_zero fun p _ ↦ by rw [Derivation.map_smul, hx, ite_eq_right hq, smul_zero]
    · exact fun h ↦ (h (Finset.mem_univ _)).elim
  refine ⟨d, ?_, ?_, ?_⟩
  · refine (leftInvariantDerivation d).exists_iterate_eq_zero_of_adjoin_eq_top (adjoin_x k n) ?_
    rintro _ ⟨p, rfl⟩
    exact ⟨2, hxx _ _⟩
  · rw [hl]
    exact sum_smul_x_ne_zero hj i
  · rw [hl, map_sum]
    exact Finset.sum_eq_zero fun p _ ↦ by rw [Derivation.map_smul, hx, ite_eq_right hij, smul_zero]

theorem linear_ne_zero [CharZero k] (hn : 2 ≤ n) {M : Matrix (Fin n) (Fin n) k} (hM : M ≠ 0)
    (c : k) : linear k n M c ≠ 0 := by
  obtain ⟨d, -, h, -⟩ := exists_linear_flow k hn hM c
  exact fun h0 ↦ h (by rw [h0, map_zero])

/-- `linear` as a trace. -/
theorem linear_eq_trace (M : Matrix (Fin n) (Fin n) k) (c : k) : linear k n M c =
    Matrix.trace (M.map (algebraMap k (O k n)) * Matrix.of fun i j ↦ x k n i j) +
      algebraMap k (O k n) c := by
  simp only [linear, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.map_apply,
    Matrix.of_apply, Algebra.smul_def]

theorem prime_linear [CharZero k] (hn : 2 ≤ n) {M : Matrix (Fin n) (Fin n) k} (hM : M ≠ 0) (c : k) :
    Prime (linear k n M c) := by
  have hne := linear_ne_zero k hn hM c
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  let e := (SpecialLinear.polynomialPresentation k (m + 2)).symm
  let ρ : MvPolynomial (Fin (m + 2) × Fin (m + 2)) k →ₐ[k] O k (m + 2) :=
    e.toAlgHom.comp (Ideal.Quotient.mkₐ k _)
  rw [linear_eq_trace] at hne ⊢
  refine prime_trace_of_presentation ρ (e.surjective.comp Ideal.Quotient.mk_surjective)
    (fun p ↦ ?_) hM c hne
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
  exact map_eq_zero_iff _ e.injective

end EValues.SL
