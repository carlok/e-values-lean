import EValues.Group.NilpotentLift
import EValues.Group.Flat
import EValues.Group.ComponentsAux3

/-!
# A uniform bound for the number of components of a preimage

Let `P` be a prime ideal of height one of `A = O(G)`, the ideal of a divisor `Y`, and suppose that
some additive one-parameter subgroup moves `Y`. Then the number of irreducible components of the
preimage of `Y` in a connected group that maps onto `G` is bounded independently of that group.
-/

namespace EValues

open TauCeti.Bialgebra Polynomial

universe u

theorem exists_bound_minimalPrimes {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {A : Type u}
    [CommRing A] [IsDomain A] [HopfAlgebra k A] [Algebra.FiniteType k A] (P : Ideal A) [P.IsPrime]
    (hP : P.height = 1) (d : Derivation k A (CounitAlgebra k A k))
    (hd : LocNilp (leftInvariantDerivation d)) (hmove : ∃ x ∈ P, leftInvariantDerivation d x ∉ P) :
    ∃ N : ℕ, ∀ (C : Type u) [CommRing C] [IsDomain C] [HopfAlgebra k C] [Algebra.FiniteType k C]
      (f : A →ₐc[k] C), Function.Injective f →
        (P.map (f : A →+* C)).minimalPrimes.encard ≤ N := by
  let _ : Algebra ℚ A := Algebra.compHom A (algebraMap ℚ k)
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  set D := leftInvariantDerivation d
  have hD : ∀ a, ∃ n : ℕ, (⇑D)^[n] a = 0 := hd
  let M := FractionRing A
  let L := FractionRing (A ⧸ P)[X]
  have hψ : Function.Injective ((algebraMap (A ⧸ P)[X] L).comp (taylorMod D hD P)) :=
    (IsFractionRing.injective (A ⧸ P)[X] L).comp (taylorMod_injective D hD P hP.le hmove)
  let φ : M →+* L := IsFractionRing.lift hψ
  have hφ : ∀ a, φ (algebraMap A M a) = algebraMap (A ⧸ P)[X] L (taylorMod D hD P a) :=
    fun a ↦ IsFractionRing.lift_algebraMap hψ a
  let _ : Algebra M L := φ.toAlgebra
  have : IsScalarTower k M L := IsScalarTower.of_algebraMap_eq fun x ↦ by
    change _ = φ (algebraMap k M x)
    rw [IsScalarTower.algebraMap_apply k A M, hφ, taylorMod_apply, RingHom.coe_coe,
      AlgHom.commutes, IsScalarTower.algebraMap_apply k (A ⧸ P)[X] L]
    congr 1
    simp [Polynomial.algebraMap_apply]
  have : Algebra.EssFiniteType (A ⧸ P)[X] L :=
    Algebra.EssFiniteType.of_isLocalization L (nonZeroDivisors (A ⧸ P)[X])
  have : Algebra.EssFiniteType k L := Algebra.EssFiniteType.comp k (A ⧸ P)[X] L
  have : Algebra.EssFiniteType M L := Algebra.EssFiniteType.of_comp k M L
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap k M).injective
  refine ⟨Module.finrank M (algebraicClosure M L), fun C _ _ _ _ f hf ↦ ?_⟩
  let _ : Algebra ℚ C := Algebra.compHom C (algebraMap ℚ k)
  have : IsNoetherianRing C := Algebra.FiniteType.isNoetherianRing k C
  obtain ⟨d', hd', hd'f⟩ := exists_locNilp_lift f hf d hd
  have hfl := faithfullyFlat_of_injective f hf
  have hf' : Function.Injective ((algebraMap C (FractionRing C)).comp (f : A →+* C)) :=
    (IsFractionRing.injective C (FractionRing C)).comp hf
  let _ : Algebra M (FractionRing C) := (IsFractionRing.lift hf').toAlgebra
  refine encard_minimalPrimes_le D hD (leftInvariantDerivation d') hd' (f : A →+* C) hd'f P
    (M := M) (L := L) (M' := FractionRing C) hφ (fun a ↦ IsFractionRing.lift_algebraMap hf' a)
    hmove fun Q hQ ↦ ?_
  let _ : Algebra A C := (f : A →+* C).toAlgebra
  have : Module.Flat A C := hfl.flat
  have h := under_eq_and_height_le P hQ
  exact ⟨h.1, h.2.trans hP.le⟩

end EValues
