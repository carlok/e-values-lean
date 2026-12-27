import EValues.Sp.LinearDefs
import TauCeti.Algebra.AlgebraicGroup.Symplectic.Similitude
import TauCeti.Algebra.AlgebraicGroup.ConstantForm.Similitude.MultiplierKernel
import TauCeti.Algebra.AlgebraicGroup.ConstantForm.Similitude.ScalarIsogeny

/-!
# The coordinate ring of `𝔾ₘ·Sp₂ₘ`

The coordinate ring `O k m` of the group of symplectic similitudes of size `2m`, the pairs of an
invertible matrix `X` and a unit `μ` with `X J Xᵀ = μ J`; for `m ≥ 1` the multiplier `μ` is determined
by `X`, and over an algebraically closed field these are the matrices `t h` with `h` symplectic. The
ring is a domain, since it is contained in the coordinate ring `O(Sp₂ₘ)[t, t⁻¹]` of `𝔾ₘ × Sp₂ₘ`, by
`X ↦ t X`, `μ ↦ t²`.
-/

namespace EValues.GSp

open TauCeti TauCeti.Bialgebra Matrix TensorProduct LaurentPolynomial WithConv

universe u

variable (k : Type u) [Field k] (m : ℕ)

/-- The coordinate ring of `𝔾ₘ·Sp₂ₘ`, as a commutative Hopf algebra. -/
abbrev O : Type u := SymplecticSimilitude.coordinateHopfAlgebra k m

/-- The entry `(p, q)` of the generic matrix of `𝔾ₘ·Sp₂ₘ`. -/
noncomputable def x (p q : Fin (m + m)) : O k m :=
  (ConstantFormSimilitude.coordinateMap k (m + m) (JFin m k)).hom
    (ConstantFormSimilitude.matrixCoord k (m + m) p q)

/-- The multiplier. -/
noncomputable def mult : O k m :=
  (ConstantFormSimilitude.multiplierCoordinateMap k (m + m) (JFin m k)).hom (T 1)

/-- The function `X ↦ tr (M X) + c` on `𝔾ₘ·Sp₂ₘ`. -/
noncomputable def linear (M : Matrix (Fin (m + m)) (Fin (m + m)) k) (c : k) : O k m :=
  ∑ i, ∑ j, M i j • x k m j i + algebraMap k (O k m) c

/-- The coordinate ring of `𝔾ₘ·Sp₂ₘ` is a domain. -/
instance isDomain : IsDomain (O k m) := by
  have h1 : IsDomain (k[T;T⁻¹] ⊗[k] Sp.O k m) := by
    have : IsDomain (AddMonoidAlgebra (Sp.O k m) ℤ) := NoZeroDivisors.to_isDomain _
    exact ((Algebra.TensorProduct.comm k k[T;T⁻¹] (Sp.O k m)).toMulEquiv.trans
      (AddMonoidAlgebra.scalarTensorEquiv k (Sp.O k m) (M := ℤ)).toMulEquiv).isDomain _
  let f : O k m →ₐc[k] k[T;T⁻¹] ⊗[k] Sp.O k m :=
    (ConstantFormSimilitude.scalarMulMap k (m + m) (JFin m k)).hom
  have hf : Function.Injective f :=
    ConstantFormSimilitude.injective_scalarMulMap k (m + m) (JFin m k)
  exact hf.isDomain (f : O k m →+* k[T;T⁻¹] ⊗[k] Sp.O k m)

variable {k m}

/-- The matrix and the multiplier of a point. -/
theorem pointsMulEquiv_fst {A : Type*} [CommRing A] [Algebra k A] (y : O k m →ₐ[k] A) :
    ((ConstantFormSimilitude.pointsMulEquiv k (m + m) (JFin m k) (A := A) (toConv y) :
      GL (Fin (m + m)) A × Aˣ).1 : Matrix (Fin (m + m)) (Fin (m + m)) A) =
      Matrix.of fun p q ↦ y (x k m p q) := by
  rw [ConstantFormSimilitude.pointsMulEquiv_fst]
  rfl

theorem pointsMulEquiv_snd {A : Type*} [CommRing A] [Algebra k A] (y : O k m →ₐ[k] A) :
    ((ConstantFormSimilitude.pointsMulEquiv k (m + m) (JFin m k) (A := A) (toConv y) :
      GL (Fin (m + m)) A × Aˣ).2 : A) = y (mult k m) := by
  rw [ConstantFormSimilitude.pointsMulEquiv_snd]
  rfl

/-- The value of the generic matrix at a point is a similitude. -/
theorem pt_mul {A : Type*} [CommRing A] [Algebra k A] (y : O k m →ₐ[k] A) :
    (Matrix.of fun p q ↦ y (x k m p q)) * JFin m A * (Matrix.of fun p q ↦ y (x k m p q))ᵀ =
      y (mult k m) • JFin m A := by
  have h := (SymplecticSimilitude.mem_pointsSubgroup_iff _).1
    (ConstantFormSimilitude.pointsMulEquiv k (m + m) (JFin m k) (A := A) (toConv y)).2
  rwa [pointsMulEquiv_fst, pointsMulEquiv_snd] at h

variable (k m) in
/-- The generic matrix is a similitude. -/
theorem x_mul : Matrix.of (x k m) * JFin m (O k m) * (Matrix.of (x k m))ᵀ =
    mult k m • JFin m (O k m) :=
  pt_mul (AlgHom.id k (O k m))

variable (k m) in
theorem isUnit_mult : IsUnit (mult k m) := by
  rw [← AlgHom.id_apply (R := k) (mult k m), ← pointsMulEquiv_snd]
  exact Units.isUnit _

/-- A similitude with entries in a `k`-algebra is the value of the generic matrix at a point. -/
theorem exists_pt {A : Type*} [CommRing A] [Algebra k A] {Y : Matrix (Fin (m + m)) (Fin (m + m)) A}
    {c : Aˣ} (hY : Y * JFin m A * Yᵀ = (c : A) • JFin m A) :
    ∃ y : O k m →ₐ[k] A, (∀ p q, y (x k m p q) = Y p q) ∧ y (mult k m) = c := by
  have hdet : IsUnit Y.det := by
    refine Matrix.isUnit_det_of_right_inverse (B := -((↑c⁻¹ : A) • (JFin m A * Yᵀ * JFin m A))) ?_
    rw [Matrix.mul_neg, Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hY, smul_mul_assoc,
      smul_smul, Units.inv_mul, one_smul, JFin_mul_self, neg_neg]
  let g : GL (Fin (m + m)) A × Aˣ := (GeneralLinearGroup.mk'' Y hdet, c)
  have hg : g ∈ SymplecticSimilitude.pointsSubgroup k m A :=
    (SymplecticSimilitude.mem_pointsSubgroup_iff g).2 hY
  let y := (ConstantFormSimilitude.pointsMulEquiv k (m + m) (JFin m k) (A := A)).symm ⟨g, hg⟩
  have hy : ConstantFormSimilitude.pointsMulEquiv k (m + m) (JFin m k) (A := A)
      (toConv y.ofConv) = ⟨g, hg⟩ := MulEquiv.apply_symm_apply _ _
  have h1 := pointsMulEquiv_fst y.ofConv
  have h2 := pointsMulEquiv_snd y.ofConv
  rw [hy] at h1 h2
  exact ⟨y.ofConv, fun p q ↦ (congrFun (congrFun h1 p) q).symm, h2.symm⟩

/-- A point is determined by the matrix and the multiplier. -/
theorem algHom_ext_x {A : Type*} [CommRing A] [Algebra k A] {y z : O k m →ₐ[k] A}
    (h : ∀ p q, y (x k m p q) = z (x k m p q)) (h' : y (mult k m) = z (mult k m)) : y = z := by
  refine ConstantFormSimilitude.coordinateHopfAlgebra_algHom_ext k (m + m) (JFin m k)
    (Prod.ext (Units.ext ?_) (Units.ext ?_))
  · rw [pointsMulEquiv_fst, pointsMulEquiv_fst]
    exact Matrix.ext h
  · rwa [pointsMulEquiv_snd, pointsMulEquiv_snd]

variable (k m)

/-- The group law is the product of matrices. -/
theorem comul_x (i j : Fin (m + m)) :
    Coalgebra.comul (R := k) (x k m i j) = ∑ r, x k m i r ⊗ₜ[k] x k m r j := by
  have h := congrFun (congrFun (ConstantFormSimilitude.map_comul_matrixCoord k (m + m)) i) j
  rw [Matrix.map_apply, Bialgebra.comulAlgHom_apply, Matrix.mul_apply] at h
  rw [x, ← CoalgHomClass.map_comp_comul_apply, h, map_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp [x, Algebra.TensorProduct.tmul_mul_tmul]

/-- The comorphism of the inclusion of `Sp₂ₘ`, the similitudes of multiplier `1`. -/
noncomputable def toSp : O k m →ₐc[k] Sp.O k m :=
  (ConstantFormSimilitude.kernelInclusionCoordinateMap k (m + m) (JFin m k)).hom

theorem toSp_x (i j : Fin (m + m)) : toSp k m (x k m i j) = Sp.x k m i j := by
  let g : HopfAlgebra.points (R := k) (H := ConstantForm.coordinateHopfAlgebra k (m + m) (JFin m k))
    (CommAlgCat.of k (Sp.O k m)) := toConv (AlgHom.id k (Sp.O k m))
  have h := congrArg (fun z : GL (Fin (m + m)) (Sp.O k m) × (Sp.O k m)ˣ ↦ z.1.1 i j)
    (ConstantFormSimilitude.coe_pointsMulEquiv_mapPointsFunctor_kernelInclusionCoordinateMap k (m + m)
      (JFin m k) (CommAlgCat.of k (Sp.O k m)) g)
  have h1 := congrFun (congrFun (pointsMulEquiv_fst (toSp k m : O k m →ₐ[k] Sp.O k m)) i) j
  refine h1.symm.trans (h.trans ?_)
  rw [GeneralLinear.coe_hopfIdealPointsSubgroupMulEquiv_apply, GeneralLinear.pointsMulEquiv_apply,
    ← GeneralLinear.map_genericMatrix_eq_coe_pointToGeneralLinear, Matrix.map_apply, Sp.x,
    Symplectic.coordinateMap_def]
  rfl

end EValues.GSp
