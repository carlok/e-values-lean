import EValues.Group.Slice
import EValues.Group.NilpotentLift
import EValues.Group.Flat

/-!
# Prime functions that a one-parameter subgroup moves linearly

The geometric form of the slice criterion. Let `A` be the coordinate ring of an affine algebraic
group `G` over an algebraically closed field of characteristic zero, `f` a prime element of `A`, and
suppose that some additive one-parameter subgroup of `G`, acting by right translation, moves `f`
linearly and does not fix it. Then `f` is a prime element of the coordinate ring of every connected
group that maps onto `G`. No hypothesis on the fundamental group or on the characters is needed.
-/

namespace EValues

open TauCeti.Bialgebra

universe u

theorem prime_map_of_linear_flow {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {A C : Type u}
    [CommRing A] [CommRing C] [IsDomain C] [HopfAlgebra k A] [HopfAlgebra k C]
    [Algebra.FiniteType k C] (φ : A →ₐc[k] C) (hφ : Function.Injective φ)
    (d : Derivation k A (CounitAlgebra k A k)) (hd : LocNilp (leftInvariantDerivation d)) {f : A}
    (hf : Prime f) (h1 : leftInvariantDerivation d f ≠ 0)
    (h2 : leftInvariantDerivation d (leftInvariantDerivation d f) = 0) : Prime (φ f) := by
  obtain ⟨d', hd', h⟩ := exists_locNilp_lift φ hφ d hd
  refine prime_map_of_slice (φ : A →+* C) (faithfullyFlat_of_injective φ hφ).flat hφ
    (leftInvariantDerivation d') hd' hf (h f) ?_ h1
  exact (h _).trans (by rw [h2, map_zero])

end EValues
