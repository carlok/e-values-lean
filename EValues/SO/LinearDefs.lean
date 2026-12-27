import EValues.Group.Smooth
import EValues.SO.LinearSlice
import TauCeti.Algebra.AlgebraicGroup.SpecialOrthogonal.Connected
import TauCeti.Algebra.AlgebraicGroup.SpecialOrthogonal.Smooth
import TauCeti.Algebra.AlgebraicGroup.SpecialOrthogonal.Tangent
import TauCeti.Algebra.AlgebraicGroup.Connected.Irreducible
import TauCeti.RingTheory.Derivation.LocallyNilpotent

/-!
# The coordinate ring of `SOₙ`

The coordinate ring `O k n` of the special orthogonal group of the form `x₁² + … + xₙ²`, with the
entries `x p q` of the generic matrix `X`. It is a domain. A skew-symmetric matrix `E` gives the
left-invariant derivation `X ↦ X E`. For `E = t aᵀ - a tᵀ` with `t` isotropic and `a` orthogonal to
`t` it is locally nilpotent, and it sends `uᵀ X w` to `(a · w) uᵀ X t - (t · w) uᵀ X a`.
-/

namespace EValues.SO

open TauCeti TauCeti.Bialgebra Matrix

universe u

variable (k : Type u) [Field k] (n : ℕ)

/-- The coordinate ring of `SOₙ`, as a commutative Hopf algebra. -/
abbrev O : Type u := SpecialOrthogonal.coordinateHopfAlgebra k n

/-- The entry `(p, q)` of the generic matrix of `SOₙ`. -/
noncomputable def x (p q : Fin n) : O k n :=
  (SpecialOrthogonal.coordinateMap k n).hom (GeneralLinear.genericMatrix k n p q)

/-- The function `X ↦ uᵀ X v` on `SOₙ`, linear in `v`. -/
noncomputable def bilin (u : Fin n → k) : (Fin n → k) →ₗ[k] O k n where
  toFun v := ∑ q, v q • ∑ p, u p • x k n p q
  map_add' v w := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c v := by simp only [Pi.smul_apply, smul_assoc, Finset.smul_sum, RingHom.id_apply]

theorem bilin_apply (u v : Fin n → k) : bilin k n u v = ∑ q, v q • ∑ p, u p • x k n p q := rfl

/-- The coordinate ring of `SOₙ` is a domain. -/
instance isDomain [NeZero (2 : k)] : IsDomain (O k n) := by
  let _ : Invertible (2 : k) := invertibleOfNonzero (NeZero.ne _)
  have h1 : IrreducibleSpace (PrimeSpectrum (O k n)) :=
    geometricallyConnectedCommHopfAlgProperty.irreducibleSpace k _
      (SpecialOrthogonal.geometricallyConnectedCommHopfAlgProperty_coordinateHopfAlgebra k n)
  have h2 : IsReduced (O k n) := isReduced_of_smooth k _
  rw [PrimeSpectrum.irreducibleSpace_iff_isPrime_nilradical, nilradical_eq_zero] at h1
  exact IsDomain.of_bot_isPrime _

/-- The generic matrix is orthogonal. -/
theorem x_mul : Matrix.of (x k n) * (Matrix.of (x k n))ᵀ = 1 := by
  have h := ConstantForm.relationMatrix_map k n 1 (SpecialOrthogonal.coordinateMap k n).hom.toAlgHom
  rw [BialgHom.coe_toAlgHom, Matrix.map_one _ (map_zero _) (map_one _), mul_one] at h
  rw [← sub_eq_zero]
  refine Eq.trans h.symm ?_
  ext i j
  exact SpecialOrthogonal.coordinateMap_relationMatrix k n i j

theorem mul_x : (Matrix.of (x k n))ᵀ * Matrix.of (x k n) = 1 :=
  mul_eq_one_comm.1 (x_mul k n)

/-- The entries generate the coordinate ring. -/
theorem adjoin_x : Algebra.adjoin k (Set.range fun p : Fin n × Fin n ↦ x k n p.1 p.2) = ⊤ := by
  have hq : Function.Surjective (SpecialOrthogonal.coordinateMap k n).hom.toAlgHom := by
    rw [BialgHom.coe_toAlgHom, SpecialOrthogonal.coordinateMap_def]
    exact CommHopfAlgCat.mkQuotient_surjective _ _
  refine GeneralLinear.adjoin_range_map_genericMatrix k n hq fun i j ↦ ?_
  have h : ((GeneralLinear.genericMatrix k n).map
      (SpecialOrthogonal.coordinateMap k n).hom.toAlgHom)⁻¹ = (Matrix.of (x k n))ᵀ :=
    Matrix.inv_eq_right_inv (x_mul k n)
  rw [h]
  exact Algebra.subset_adjoin ⟨(j, i), rfl⟩

variable {k n}

/-- The function `uᵀ X v` as the value of the bilinear form of `X`. -/
theorem bilin_eq (u v : Fin n → k) : bilin k n u v = ∑ p, u p • ∑ q, v q • x k n p q := by
  simp only [bilin_apply, Finset.smul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ smul_comm _ _ _

theorem bilin_single (u : Fin n → k) (q : Fin n) :
    bilin k n u (Pi.single q 1) = ∑ p, u p • x k n p q := by
  rw [bilin_apply, Finset.sum_eq_single q]
  · rw [Pi.single_eq_same, one_smul]
  · exact fun r _ hr ↦ by rw [Pi.single_eq_of_ne hr, zero_smul]
  · exact fun h ↦ (h (Finset.mem_univ _)).elim

/-- The functions `uᵀ X w`, for `u ≠ 0`, have no common zero. -/
theorem span_bilin {u : Fin n → k} (hu : u ≠ 0) : Ideal.span (Set.range (bilin k n u)) = ⊤ := by
  obtain ⟨p, hp⟩ := Function.ne_iff.1 hu
  refine Ideal.eq_top_of_isUnit_mem _ (x := algebraMap k (O k n) (u p)) ?_
    ((isUnit_iff_ne_zero.2 hp).map _)
  have h : algebraMap k (O k n) (u p) = ∑ q, x k n p q * bilin k n u (Pi.single q 1) := by
    have h1 (r) : ∑ q, x k n p q * x k n r q = (1 : Matrix (Fin n) (Fin n) (O k n)) p r := by
      rw [← x_mul k n, Matrix.mul_apply]
      rfl
    simp only [bilin_single, Finset.mul_sum, mul_smul_comm]
    rw [Finset.sum_comm]
    simp only [← Finset.smul_sum, h1]
    rw [Finset.sum_eq_single p]
    · rw [one_apply_eq, Algebra.algebraMap_eq_smul_one]
    · exact fun r _ hr ↦ by rw [one_apply_ne hr.symm, smul_zero]
    · exact fun h ↦ (h (Finset.mem_univ _)).elim
  rw [h]
  exact sum_mem fun q _ ↦ Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨_, rfl⟩)

/-- A skew-symmetric matrix `E` gives a tangent vector whose left-invariant vector field is
`X ↦ X E`. -/
theorem exists_right [NeZero (2 : k)] {E : Matrix (Fin n) (Fin n) k} (hE : Eᵀ = -E) :
    ∃ d : Derivation k (O k n) (CounitAlgebra k (O k n) k),
      ∀ p q, leftInvariantDerivation d (x k n p q) = ∑ r, E r q • x k n p r := by
  let _ : Invertible (2 : k) := invertibleOfNonzero (NeZero.ne _)
  let d := (SpecialOrthogonal.tangentLieEquivSo (R := k) (B := k) n).symm
    ⟨E, (LieAlgebra.Orthogonal.mem_so _ _ _).2 hE⟩
  have hd : (SpecialOrthogonal.tangentMatrix n d : Matrix (Fin n) (Fin n) k) = E := by
    rw [← SpecialOrthogonal.tangentLieEquivSo_apply, LieEquiv.apply_symm_apply]
  have hd' : GeneralLinear.tangentMatrix n (derivationComp
      (SpecialOrthogonal.coordinateMap k n).hom d) = E := by
    rw [SpecialOrthogonal.tangentMatrix_apply_coe] at hd
    exact hd
  refine ⟨d, fun p q ↦ ?_⟩
  rw [x, ← BialgHom.map_leftInvariantDerivation, GeneralLinear.leftInvariantDerivation_genericMatrix,
    map_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [map_smul, hd']
  rfl

/-- The vector field `X ↦ X (t aᵀ - a tᵀ)` for isotropic `t` and `a` orthogonal to `t`. It is locally
nilpotent. -/
theorem exists_locNilp [NeZero (2 : k)] {a t : Fin n → k} (ht : t ⬝ᵥ t = 0) (hat : a ⬝ᵥ t = 0) :
    ∃ d : Derivation k (O k n) (CounitAlgebra k (O k n) k), LocNilp (leftInvariantDerivation d) ∧
      ∀ u w, leftInvariantDerivation d (bilin k n u w) =
        (a ⬝ᵥ w) • bilin k n u t - (t ⬝ᵥ w) • bilin k n u a := by
  obtain ⟨d, hd⟩ := exists_right (k := k) (E := vecMulVec t a - vecMulVec a t)
    (by rw [transpose_sub, transpose_vecMulVec, transpose_vecMulVec, neg_sub])
  have h (u w : Fin n → k) : leftInvariantDerivation d (bilin k n u w) =
      (a ⬝ᵥ w) • bilin k n u t - (t ⬝ᵥ w) • bilin k n u a := by
    have h1 (p) : ∑ q, w q • ∑ r, (vecMulVec t a - vecMulVec a t) r q • x k n p r =
        (a ⬝ᵥ w) • ∑ r, t r • x k n p r - (t ⬝ᵥ w) • ∑ r, a r • x k n p r := by
      simp only [Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [← Finset.sum_smul, ← sub_smul]
      congr 1
      simp only [dotProduct, Finset.sum_mul, ← Finset.sum_sub_distrib, Matrix.sub_apply,
        vecMulVec_apply]
      exact Finset.sum_congr rfl fun q _ ↦ by ring
    simp only [bilin_eq, map_sum, Derivation.map_smul, hd]
    simp only [h1]
    simp only [smul_sub, Finset.sum_sub_distrib, Finset.smul_sum, smul_smul, mul_comm,
      mul_left_comm]
  refine ⟨d, ?_, h⟩
  refine (leftInvariantDerivation d).exists_iterate_eq_zero_of_adjoin_eq_top (adjoin_x k n) ?_
  rintro _ ⟨p, rfl⟩
  refine ⟨3, ?_⟩
  have hx : x k n p.1 p.2 = bilin k n (Pi.single p.1 1) (Pi.single p.2 1) := by
    rw [bilin_single, Finset.sum_eq_single p.1]
    · rw [Pi.single_eq_same, one_smul]
    · exact fun r _ hr ↦ by rw [Pi.single_eq_of_ne hr, zero_smul]
    · exact fun h ↦ (h (Finset.mem_univ _)).elim
  have hta : t ⬝ᵥ a = 0 := by rw [dotProduct_comm, hat]
  simp only [hx, Function.iterate_succ_apply, Function.iterate_zero_apply, h, map_sub,
    Derivation.map_smul, ht, hat, hta, zero_smul, smul_zero, sub_zero, zero_sub, map_neg,
    neg_zero]

end EValues.SO
