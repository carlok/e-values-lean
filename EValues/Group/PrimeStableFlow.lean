import EValues.Defs
import TauCeti.RingTheory.Derivation.TaylorExp

/-!
# Following a locally nilpotent vector field

A locally nilpotent derivation of the coordinate ring can be integrated: from every point, with
values in any commutative algebra, one can follow it for any time.
-/

namespace EValues

/-- One can follow a locally nilpotent vector field for any time. -/
theorem LocNilp.exists_isFlow {k : Type*} [Field k] [CharZero k] {C : Type*} [CommRing C]
    [Algebra k C] {D : Derivation k C C} (hD : LocNilp D) {K : Type*} [CommRing K] [Algebra k K]
    (x : C →ₐ[k] K) (c : K) : ∃ y : C →ₐ[k] K, IsFlow D x c y := by
  let : Algebra ℚ C := ((algebraMap k C).comp (algebraMap ℚ k)).toAlgebra
  have hD' : ∀ a, ∃ n, D^[n] a = 0 := hD
  let : Algebra C K := x.toRingHom.toAlgebra
  have : IsScalarTower k C K := IsScalarTower.of_algebraMap_eq fun r => (x.commutes r).symm
  have hxK (b : C) : algebraMap C K b = x b := rfl
  refine ⟨((Polynomial.aeval c : Polynomial C →ₐ[C] K).restrictScalars k).comp
    (D.taylorExpPolynomial hD'), fun a N hN => ?_⟩
  rw [AlgHom.comp_apply, AlgHom.restrictScalars_apply, Polynomial.aeval_def,
    Polynomial.eval₂_eq_sum, Polynomial.sum_eq_of_subset _ (fun i => by simp)
    (Derivation.support_taylorExpPolynomial_subset_range _ hD' hN)]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Derivation.coeff_taylorExpPolynomial]
  have : ((n.factorial : ℚ)⁻¹ • D^[n] a : C) = (n.factorial : k)⁻¹ • D^[n] a := by
    rw [Algebra.smul_def, Algebra.smul_def, RingHom.algebraMap_toAlgebra]
    simp
  rw [this]
  simp [hxK, mul_comm]

end EValues
