import EValues.Group.Smooth
import EValues.Defs
import TauCeti.Algebra.AlgebraicGroup.Symplectic.PolynomialPresentation
import TauCeti.Algebra.AlgebraicGroup.Symplectic.Tangent.Basic
import TauCeti.Algebra.AlgebraicGroup.Symplectic.Connected
import TauCeti.Algebra.AlgebraicGroup.Symplectic.Smooth
import TauCeti.Algebra.AlgebraicGroup.Connected.Irreducible

/-!
# The coordinate ring of `Sp₂ₘ`

The coordinate ring `O k m` of the symplectic group of size `2m`, with the entries `x p q` of the
generic matrix `X`. It is a domain. An element `E` of the symplectic Lie algebra gives two
derivations of it: `X ↦ X E`, which is left-invariant, and `X ↦ E X`.
-/

namespace EValues.Sp

open TauCeti TauCeti.Bialgebra Matrix

universe u

variable (k : Type u) [Field k] (m : ℕ)

/-- The coordinate ring of `Sp₂ₘ`, as a commutative Hopf algebra. -/
abbrev O : Type u := Symplectic.coordinateHopfAlgebra k m

/-- The entry `(p, q)` of the generic matrix of `Sp₂ₘ`. -/
noncomputable def x (p q : Fin (m + m)) : O k m :=
  (Symplectic.coordinateMap k m).hom (GeneralLinear.genericMatrix k (m + m) p q)

/-- The function `X ↦ tr (M X) + c` on `Sp₂ₘ`. -/
noncomputable def linear (M : Matrix (Fin (m + m)) (Fin (m + m)) k) (c : k) : O k m :=
  ∑ i, ∑ j, M i j • x k m j i + algebraMap k (O k m) c

/-- The coordinate ring of `Sp₂ₘ` is a domain. -/
instance isDomain : IsDomain (O k m) := by
  have h1 : IrreducibleSpace (PrimeSpectrum (O k m)) :=
    geometricallyConnectedCommHopfAlgProperty.irreducibleSpace k _
      (Symplectic.geometricallyConnectedCommHopfAlgProperty_coordinateHopfAlgebra k m)
  have h2 : IsReduced (O k m) := isReduced_of_smooth k _
  rw [PrimeSpectrum.irreducibleSpace_iff_isPrime_nilradical, nilradical_eq_zero] at h1
  exact IsDomain.of_bot_isPrime _

/-- The generic matrix is symplectic. -/
theorem x_mul : Matrix.of (x k m) * JFin m (O k m) * (Matrix.of (x k m))ᵀ = JFin m (O k m) := by
  have h := ConstantForm.map_genericMatrix_coordinateMap_mul_mul_transpose k (m + m) (JFin m k)
  rwa [JFin_map] at h

/-- The entries generate the coordinate ring. -/
theorem adjoin_x :
    Algebra.adjoin k (Set.range fun p : Fin (m + m) × Fin (m + m) ↦ x k m p.1 p.2) = ⊤ :=
  ConstantForm.adjoin_range_map_genericMatrix k (m + m) (JFin m k)
    ((Matrix.isUnit_iff_isUnit_det _).1 (isUnit_JFin m k))

/-- The presentation of the coordinate ring by the entries. -/
noncomputable def ρ : MvPolynomial (Fin (m + m) × Fin (m + m)) k →ₐ[k] O k m :=
  MvPolynomial.aeval fun p ↦ x k m p.1 p.2

theorem ρ_surjective : Function.Surjective (ρ k m) := by
  rw [← AlgHom.range_eq_top, ρ, ← Algebra.adjoin_range_eq_range_aeval]
  exact adjoin_x k m

theorem ρ_eq (p : MvPolynomial (Fin (m + m) × Fin (m + m)) k) :
    ρ k m p = (Symplectic.polynomialPresentation k m).symm (Ideal.Quotient.mk _ p) :=
  (ConstantForm.polynomialPresentation_symm_mk k (m + m) (JFin m k) _ p).symm

theorem ρ_eq_zero_iff (p : MvPolynomial (Fin (m + m) × Fin (m + m)) k) :
    ρ k m p = 0 ↔ p ∈ ConstantForm.polynomialRelationIdeal k (m + m) (JFin m k) := by
  rw [ρ_eq, EmbeddingLike.map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]

variable {k m}

/-- A symplectic matrix with entries in a `k`-algebra is the value of the generic matrix at a
point. -/
theorem exists_pt {A : Type*} [CommRing A] [Algebra k A] {Y : Matrix (Fin (m + m)) (Fin (m + m)) A}
    (hY : Y * JFin m A * Yᵀ = JFin m A) : ∃ y : O k m →ₐ[k] A, ∀ p q, y (x k m p q) = Y p q := by
  let φ : MvPolynomial (Fin (m + m) × Fin (m + m)) k →ₐ[k] A := MvPolynomial.aeval fun p ↦ Y p.1 p.2
  have hφ : ConstantForm.polynomialRelationIdeal k (m + m) (JFin m k) ≤ RingHom.ker (φ : _ →+* A) := by
    rw [ConstantForm.polynomialRelationIdeal_le_ker_iff, JFin_map]
    have : (mvPolynomialX (Fin (m + m)) (Fin (m + m)) k).map φ = Y := by
      ext i j
      simp [φ]
    rw [this, hY]
  refine ⟨(Ideal.Quotient.liftₐ _ φ fun a ha ↦ hφ ha).comp
    (Symplectic.polynomialPresentation k m).toAlgHom, fun p q ↦ ?_⟩
  have h : x k m p q = ρ k m (MvPolynomial.X (p, q)) := by simp [ρ]
  rw [h, ρ_eq, AlgHom.comp_apply]
  change (Ideal.Quotient.liftₐ _ φ fun a ha ↦ hφ ha) ((Symplectic.polynomialPresentation k m)
    ((Symplectic.polynomialPresentation k m).symm (Ideal.Quotient.mk _ (MvPolynomial.X (p, q))))) = _
  rw [AlgEquiv.apply_symm_apply]
  exact MvPolynomial.aeval_X _ _

theorem algHom_ext_x {K : Type*} [CommRing K] [Algebra k K] {y z : O k m →ₐ[k] K}
    (h : ∀ p q, y (x k m p q) = z (x k m p q)) : y = z := by
  apply AlgHom.ext_of_adjoin_eq_top (adjoin_x k m)
  rintro _ ⟨p, rfl⟩
  exact h _ _

theorem pt_mul {A : Type*} [CommRing A] [Algebra k A] (y : O k m →ₐ[k] A) :
    (Matrix.of fun p q ↦ y (x k m p q)) * JFin m A * (Matrix.of fun p q ↦ y (x k m p q))ᵀ =
      JFin m A := by
  have h := congrArg (fun N ↦ N.map y) (x_mul k m)
  simp only [Matrix.map_mul, Matrix.transpose_map, JFin_map] at h
  exact h

/-- An element `E` of the symplectic Lie algebra gives a derivation with `X ↦ E X`. -/
theorem exists_left {E : Matrix (Fin (m + m)) (Fin (m + m)) k}
    (hE : E * JFin m k + JFin m k * Eᵀ = 0) : ∃ D : Derivation k (O k m) (O k m),
      ∀ p q, D (x k m p q) = ∑ r, E p r • x k m r q := by
  let d : Derivation k (MvPolynomial (Fin (m + m) × Fin (m + m)) k)
      (MvPolynomial (Fin (m + m) × Fin (m + m)) k) :=
    MvPolynomial.mkDerivation k fun p ↦ ∑ r, E p.1 r • MvPolynomial.X (r, p.2)
  have hdX (p q) : d (MvPolynomial.X (p, q)) = ∑ r, E p r • MvPolynomial.X (r, q) :=
    MvPolynomial.mkDerivation_X _ _ _
  have hρX (p q) : ρ k m (MvPolynomial.X (p, q)) = x k m p q := by simp [ρ]
  have hrel (i j : Fin (m + m)) :
      ρ k m (d (ConstantForm.polynomialRelationMatrix k (m + m) (JFin m k) i j)) = 0 := by
    have hEJ : E.map (algebraMap k (O k m)) * JFin m (O k m) +
        JFin m (O k m) * (E.map (algebraMap k (O k m)))ᵀ = 0 := by
      have h := congrArg (fun N ↦ N.map (algebraMap k (O k m))) hE
      simpa only [Matrix.map_add _ (map_add _), Matrix.map_mul, Matrix.transpose_map, JFin_map,
        Matrix.map_zero _ (map_zero _)] using h
    have h1 : ρ k m (d (ConstantForm.polynomialRelationMatrix k (m + m) (JFin m k) i j)) =
        ((E.map (algebraMap k (O k m)) * Matrix.of (x k m)) * JFin m (O k m) * (Matrix.of (x k m))ᵀ +
          Matrix.of (x k m) * JFin m (O k m) *
            (E.map (algebraMap k (O k m)) * Matrix.of (x k m))ᵀ) i j := by
      have hdX' (p q) : ρ k m (d (MvPolynomial.X (p, q))) =
          (E.map (algebraMap k (O k m)) * Matrix.of (x k m)) p q := by
        rw [hdX, map_sum, Matrix.mul_apply]
        exact Finset.sum_congr rfl fun r _ ↦ by
          rw [map_smul, hρX, Algebra.smul_def, Matrix.map_apply, Matrix.of_apply]
      have hJ (a b) : ρ k m (algebraMap k _ (JFin m k a b)) = JFin m (O k m) a b := by
        rw [AlgHom.commutes, ← JFin_map m (algebraMap k (O k m)), Matrix.map_apply]
      have hdJ (a b) : ρ k m (d (algebraMap k _ (JFin m k a b))) = 0 := by
        rw [Derivation.map_algebraMap, map_zero]
      rw [ConstantForm.polynomialRelationMatrix_def, Matrix.sub_apply, map_sub, Matrix.map_apply,
        Derivation.map_algebraMap, sub_zero]
      simp only [Matrix.mul_apply (N := (mvPolynomialX _ _ k)ᵀ), Matrix.mul_apply (N := (JFin m k).map _),
        Matrix.transpose_apply, mvPolynomialX_apply, Matrix.map_apply, map_sum, Derivation.leibniz,
        hdJ, smul_eq_mul, map_add, map_mul, mul_zero, zero_add, hdX', hρX, hJ,
        Matrix.add_apply, Matrix.mul_apply (N := (Matrix.of (x k m))ᵀ),
        Matrix.mul_apply (N := JFin m (O k m)), Matrix.of_apply,
        Matrix.mul_apply (N := (E.map (algebraMap k (O k m)) * Matrix.of (x k m))ᵀ)]
      rw [Finset.sum_add_distrib, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [mul_comm]
      congr 1
      exact Finset.sum_congr rfl fun a _ ↦ mul_comm _ _
    rw [h1]
    have h2 : (E.map (algebraMap k (O k m)) * Matrix.of (x k m)) * JFin m (O k m) *
        (Matrix.of (x k m))ᵀ + Matrix.of (x k m) * JFin m (O k m) *
            (E.map (algebraMap k (O k m)) * Matrix.of (x k m))ᵀ = 0 := by
      rw [Matrix.transpose_mul, ← Matrix.mul_assoc _ (Matrix.of (x k m))ᵀ, x_mul,
        Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.of (x k m)), x_mul, hEJ]
    rw [h2, Matrix.zero_apply]
  have hd : ∀ a, ρ k m a = 0 → ρ k m (d a) = 0 := by
    intro a ha
    rw [ρ_eq_zero_iff, ConstantForm.polynomialRelationIdeal_def] at ha
    induction ha using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨p, rfl⟩ := ha
      exact hrel _ _
    | zero => simp
    | add a b _ _ h1 h2 => rw [map_add, map_add, h1, h2, add_zero]
    | smul a b hb h1 =>
      have hb' : ρ k m b = 0 := by
        rw [ρ_eq_zero_iff, ConstantForm.polynomialRelationIdeal_def]
        exact hb
      rw [smul_eq_mul, d.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul, h1, hb',
        mul_zero, zero_mul, add_zero]
  refine ⟨Derivation.liftOfSurjective (ρ_surjective k m) hd, fun p q ↦ ?_⟩
  rw [← hρX, Derivation.liftOfSurjective_apply, hdX, map_sum]
  exact Finset.sum_congr rfl fun r _ ↦ by rw [map_smul, hρX]

/-- An element `E` of the symplectic Lie algebra gives a tangent vector whose left-invariant vector
field is `X ↦ X E`. -/
theorem exists_right {E : Matrix (Fin (m + m)) (Fin (m + m)) k}
    (hE : E * JFin m k + JFin m k * Eᵀ = 0) :
    ∃ d : Derivation k (O k m) (CounitAlgebra k (O k m) k),
      ∀ p q, leftInvariantDerivation d (x k m p q) = ∑ r, E r q • x k m p r := by
  have hmem : E.submatrix finSumFinEquiv finSumFinEquiv ∈ LieAlgebra.Symplectic.sp (Fin m) k := by
    rw [LieAlgebra.Symplectic.mem_sp_iff_mul_J_add_J_mul_transpose_eq_zero,
      ← JFin_submatrix m (R := k), Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv,
      Matrix.submatrix_mul_equiv]
    exact congrArg (fun N ↦ N.submatrix finSumFinEquiv finSumFinEquiv) hE
  let d := (Symplectic.tangentLieEquivSp (R := k) (B := k) m).symm ⟨_, hmem⟩
  have hd : (Symplectic.tangentMatrix m d : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) k) =
      E.submatrix finSumFinEquiv finSumFinEquiv := by
    rw [← Symplectic.tangentLieEquivSp_apply, LieEquiv.apply_symm_apply]
  have hd' : GeneralLinear.tangentMatrix (m + m) (derivationComp
      (Symplectic.coordinateMap k m).hom d) = E := by
    rw [Symplectic.tangentMatrix_apply_coe] at hd
    have := congrArg (fun N ↦ N.submatrix finSumFinEquiv.symm finSumFinEquiv.symm) hd
    simp only [Matrix.submatrix_submatrix, Equiv.self_comp_symm, Matrix.submatrix_id_id] at this
    exact this
  refine ⟨d, fun p q ↦ ?_⟩
  rw [x, ← BialgHom.map_leftInvariantDerivation, GeneralLinear.leftInvariantDerivation_genericMatrix,
    map_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [map_smul, hd']
  rfl

end EValues.Sp
