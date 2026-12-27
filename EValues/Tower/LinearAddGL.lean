import EValues.Tower.LinearAddMatrix
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Unipotent.Exponential

/-!
# Theorem 1.4(a) for `GLₙ`

If a ring exhausted by coordinate rings of groups contains the coordinate ring of `GLₙ`, `n ≥ 2`,
then `tr (M X) + ξ` is a prime element of it, for every matrix `M ≠ 0` and every linear combination
`ξ` of units. Here `X` is the generic matrix of `GLₙ`.
-/

namespace EValues

open TauCeti TauCeti.Bialgebra

universe u

namespace GLn

variable (k : Type u) [Field k] (n : ℕ)

/-- The coordinate ring of `GLₙ`, as a commutative Hopf algebra. -/
abbrev O : Type u := GeneralLinear.coordinateHopfAlgebra k n

/-- The entry `(i, j)` of the generic matrix of `GLₙ`. -/
noncomputable def x (i j : Fin n) : O k n := GeneralLinear.genericMatrix k n i j

/-- The function `X ↦ tr (M X) + c` on `GLₙ`. -/
noncomputable def linear (M : Matrix (Fin n) (Fin n) k) (c : k) : O k n :=
  ∑ i, ∑ j, M i j • x k n j i + algebraMap k (O k n) c

variable {k n}

/-- `linear` as a trace. -/
theorem linear_eq_trace (M : Matrix (Fin n) (Fin n) k) (c : k) : linear k n M c =
    Matrix.trace (M.map (algebraMap k (O k n)) * GeneralLinear.genericMatrix k n) +
      algebraMap k (O k n) c := by
  simp only [linear, x, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.map_apply,
    Algebra.smul_def]

variable (n) in
theorem hasRoots : HasRoots k (x k n) where
  counit p q := congrFun (congrFun (GeneralLinear.map_counit_genericMatrix k n) p) q
  root i j hij := by
    let d := (GeneralLinear.tangentLinearEquivMatrix (R := k) (B := k) n).symm (Matrix.single i j 1)
    have hd : GeneralLinear.tangentMatrix n d = Matrix.single i j 1 := by
      rw [← GeneralLinear.tangentLinearEquivMatrix_apply, LinearEquiv.apply_symm_apply]
    refine ⟨d, GeneralLinear.exists_iterate_leftInvariantDerivation_eq_zero n d ?_, fun p q => ?_⟩
    · rw [hd]
      exact ⟨2, by rw [pow_two, Matrix.single_mul_single_of_ne _ _ _ _ hij.symm]⟩
    · rw [x, GeneralLinear.leftInvariantDerivation_genericMatrix, hd]
      by_cases hq : q = j
      · subst hq
        simp [Matrix.single_apply, x]
      · simp [hq, Ne.symm hq]

/-- A non-zero linear form in the variables of one column is a prime polynomial. -/
theorem prime_column_polynomial {r : Fin n → k} (hr : r ≠ 0) (a : Fin n) :
    Prime (∑ p, MvPolynomial.C (r p) * MvPolynomial.X (p, a) : MvPolynomial (Fin n × Fin n) k) := by
  obtain ⟨p, hp⟩ := Function.ne_iff.mp hr
  have hc : (∑ p, MvPolynomial.C (r p) * MvPolynomial.X (p, a) :
      MvPolynomial (Fin n × Fin n) k).coeff (Finsupp.single (p, a) 1) = r p := by
    rw [MvPolynomial.coeff_sum, Finset.sum_eq_single p]
    · simp [MvPolynomial.coeff_C_mul]
    · intro q _ hq
      rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, ite_eq_right, mul_zero]
      exact fun h => hq (congrArg Prod.fst (Finsupp.single_left_injective one_ne_zero h).symm)
    · exact fun h => (h (Finset.mem_univ _)).elim
  have hh : (∑ p, MvPolynomial.C (r p) * MvPolynomial.X (p, a) :
      MvPolynomial (Fin n × Fin n) k).IsHomogeneous 1 :=
    MvPolynomial.IsHomogeneous.sum _ _ _ fun q _ => by
      simpa using (MvPolynomial.isHomogeneous_C _ (r q)).mul (MvPolynomial.isHomogeneous_X k (q, a))
  refine (MvPolynomial.irreducible_of_totalDegree_eq_one (hh.totalDegree fun h => hp ?_)
    fun y hy => ?_).prime
  · rw [← hc, h]
    rfl
  · refine isUnit_iff_ne_zero.mpr ?_
    rintro rfl
    exact hp (by simpa [hc] using hy (Finsupp.single (p, a) 1))

/-- The non-zero linear forms in the entries of one column are prime on `GLₙ`, `n ≥ 2`. -/
theorem prime_column (hn : 2 ≤ n) {r : Fin n → k} (hr : r ≠ 0) (a : Fin n) :
    Prime (∑ p, r p • x k n p a) := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
  obtain ⟨b, hba⟩ := exists_ne a
  obtain ⟨h, h1, -⟩ := exists_sl_vecMul hr hba.symm
  let ℓ : MvPolynomial (Fin n × Fin n) k := ∑ p, MvPolynomial.C (r p) * MvPolynomial.X (p, a)
  let δ : MvPolynomial (Fin n × Fin n) k := (Matrix.mvPolynomialX (Fin n) (Fin n) k).det
  have hℓ : Prime ℓ := prime_column_polynomial hr a
  have hdisj : Disjoint (Submonoid.powers δ : Set (MvPolynomial (Fin n × Fin n) k))
      (Ideal.span {ℓ} : Ideal _) := by
    rw [Set.disjoint_left]
    rintro _ ⟨m, rfl⟩ hm
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp hm
    let ev := MvPolynomial.eval fun p : Fin n × Fin n => h.1 p.1 p.2
    have hδ : ev δ = 1 := by
      rw [RingHom.map_det, ← h.2]
      congr 1
      exact Matrix.mvPolynomialX_mapMatrix_eval h.1
    have hℓ0 : ev ℓ = 0 := by
      rw [← h1]
      simp [ev, ℓ, Matrix.vecMul, dotProduct]
    have := congrArg ev hy
    rw [map_mul, hℓ0, zero_mul] at this
    simp [hδ] at this
  have hp := IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers δ)
    (GeneralLinear.CoordinateRing k n) _ ((Ideal.span_singleton_prime hℓ.ne_zero).mpr hℓ) hdisj
  rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_prime] at hp
  · have h2 := (MulEquiv.prime_iff (GeneralLinear.coordinateHopfAlgebraAlgEquiv k n)).mpr hp
    convert h2 using 1
    rw [← GeneralLinear.coordinateRingMap_apply]
    simp only [ℓ, map_sum, x, GeneralLinear.genericMatrix_apply]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← MvPolynomial.smul_eq_C_mul, map_smul, map_smul]
  · refine (map_ne_zero_iff _ (IsLocalization.injective _ (M := Submonoid.powers δ) ?_)).mpr hℓ.ne_zero
    refine powers_le_nonZeroDivisors_of_noZeroDivisors fun h0 => ?_
    exact Set.disjoint_left.mp hdisj ⟨1, pow_one _⟩ (h0 ▸ zero_mem _)

end GLn

/-- **Theorem 1.4(a) for `GLₙ`.** -/
theorem HopfTower.prime_linear_add_GL {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {E : Type u} [CommRing E] [IsDomain E] [Algebra k E] (T : HopfTower k E) {i : T.ι} {n : ℕ}
    (hn : 2 ≤ n) (e : GLn.O k n →ₐc[k] T.O i) (he : Function.Injective e)
    {M : Matrix (Fin n) (Fin n) k} (hM : M ≠ 0) {ξ : E} (hξ : ξ ∈ unitSpan E) :
    Prime (T.incl i (e (GLn.linear k n M 0)) + ξ) := by
  rw [GLn.linear, map_zero, add_zero]
  exact T.prime_incl_trace_add hn e he (GLn.hasRoots n) (fun _ a hr => GLn.prime_column hn hr a) hM hξ

end EValues
