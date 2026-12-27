import EValues.SL.Linear
import EValues.Bessel.SubgroupAux
import TauCeti.Algebra.AlgebraicGroup.Connected.Irreducible
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Tangent.Map
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Connected
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Smooth
import TauCeti.Algebra.AlgebraicGroup.Smooth.CharZero
import TauCeti.RingTheory.KrullDimension.Basic
import TauCeti.Algebra.Lie.GeneralLinear.Finrank

/-!
# Proper algebraic subgroups of `SL₂` at the level of Lie algebras

A closed subgroup of `SL₂` over an algebraically closed field of characteristic zero is `SL₂`
itself, or its Lie algebra has a common eigenvector in `k²`. The group need not be connected.
-/

namespace EValues.Bessel

open TauCeti TauCeti.Bialgebra

universe u v

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k : Type u} [Field k]

/-- The coordinate ring of `SLₙ` is a domain. -/
theorem isDomain_O (n : ℕ) : IsDomain (SL.O k n) := by
  have hH := SpecialLinear.geometricallyConnectedCommHopfAlgProperty_coordinateHopfAlgebra k n
  have : IrreducibleSpace (PrimeSpectrum (SL.O k n)) := 
    geometricallyConnectedCommHopfAlgProperty.irreducibleSpace k _ hH
  have : (⊥ : Ideal (SL.O k n)).IsPrime := by
    simpa using (PrimeSpectrum.irreducibleSpace_iff_isPrime_nilradical.mp
      (inferInstance : IrreducibleSpace (PrimeSpectrum (SL.O k n))))
  exact IsDomain.of_bot_isPrime _

variable {H : Type v} [CommRing H] [HopfAlgebra k H]

/-- A closed subgroup of `SLₙ`, in characteristic zero, whose Lie algebra has the dimension
`n² - 1` is the whole group. -/
theorem injective_of_finrank_le [CharZero k] [Algebra.FiniteType k H] {n : ℕ} (π : SL.O k n →ₐc[k] H)
    (hπ : Function.Surjective π)
    (h : Module.finrank k (LieAlgebra.SpecialLinear.sl (Fin n) k) ≤
      Module.finrank k (Derivation k H (CounitAlgebra k H k))) : Function.Injective π := by
  have := isDomain_O (k := k) n
  have : Algebra.FiniteType k (SL.O k n) :=
    (Algebra.FiniteType.of_surjective (SpecialLinear.polynomialPresentation k n).symm.toAlgHom
      (SpecialLinear.polynomialPresentation k n).symm.surjective)
  have h1 := HopfAlgebra.finrank_lie_eq_ringKrullDim_of_charZero k (SL.O k n)
  have h2 := HopfAlgebra.finrank_lie_eq_ringKrullDim_of_charZero k H
  have : FiniteRingKrullDim (SL.O k n) := .of_ringKrullDim_eq_natCast h1.symm
  refine (RingHom.injective_iff_ringKrullDim_le_of_surjective (π : SL.O k n →+* H) hπ).mpr ?_
  rw [← h1, ← h2, (SpecialLinear.tangentLieEquivSl (R := k) (B := k) n).toLinearEquiv.finrank_eq]
  exact_mod_cast h

/-- The Lie algebra of a subgroup of `SLₙ` acting on `kⁿ`. -/
noncomputable def action {n : ℕ} (π : SL.O k n →ₐc[k] H) :
    Derivation k H (CounitAlgebra k H k) →ₗ⁅k⁆ Module.End k (Fin n → k) :=
  (lieEquivMatrix' (R := k) (n := Fin n)).symm.toLieHom.comp
    (GeneralLinear.tangentMatrixLieHom (π.comp (SpecialLinear.coordinateMap k n).hom))

/-- The matrix of a tangent vector `δ` has the entries `δ (π (x i j))`. -/
theorem action_apply {n : ℕ} (π : SL.O k n →ₐc[k] H)
    (δ : Derivation k H (CounitAlgebra k H k)) (v : Fin n → k) (i : Fin n) :
    action π δ v i = ∑ j, CounitAlgebra.algEquivSelf k H k (δ (π (SL.x k n i j))) * v j := by
  have h : action π δ v = (GeneralLinear.tangentMatrix n (derivationComp
      (π.comp (SpecialLinear.coordinateMap k n).hom) δ)).mulVec v := by
    rw [← GeneralLinear.tangentMatrixLieHom_apply]
    rfl
  rw [h, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [GeneralLinear.tangentMatrix_apply, SL.x_eq]
  rfl

/-- Let `H` be the coordinate ring of a closed subgroup of `SL₂`, with restriction map `π`. Either
the subgroup is all of `SL₂`, or there is a line in `k²` that is stable under its Lie algebra. -/
theorem injective_or_exists_eigenvector [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H]
    (π : SL.O k 2 →ₐc[k] H) (hπ : Function.Surjective π) :
    Function.Injective π ∨ ∃ v : Fin 2 → k, v ≠ 0 ∧
      ∀ δ : Derivation k H (CounitAlgebra k H k), ∃ c : k, ∀ i,
        ∑ j, CounitAlgebra.algEquivSelf k H k (δ (π (SL.x k 2 i j))) * v j = c * v i := by
  by_cases h : Module.finrank k (LieAlgebra.SpecialLinear.sl (Fin 2) k) ≤
      Module.finrank k (Derivation k H (CounitAlgebra k H k))
  · exact .inl (injective_of_finrank_le π hπ h)
  rw [finrank_sl, Fintype.card_fin, not_le] at h
  obtain ⟨v, hv0, hv⟩ := exists_eigenvector_of_finrank_le_two (by omega) (action π)
  refine .inr ⟨v, hv0, fun δ ↦ ?_⟩
  obtain ⟨c, hc⟩ := hv δ
  exact ⟨c, fun i ↦ by rw [← action_apply, hc, Pi.smul_apply, smul_eq_mul]⟩

end EValues.Bessel
