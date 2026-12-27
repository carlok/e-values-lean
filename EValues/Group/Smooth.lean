import EValues.Defs
import TauCeti.Algebra.AlgebraicGroup.Smooth.Injective
import TauCeti.Algebra.AlgebraicGroup.Smooth.CharZero
import TauCeti.RingTheory.Smooth.Regular
import TauCeti.RingTheory.Smooth.GeometricallyReduced
import TauCeti.RingTheory.RegularLocalRing.Normal

/-!
# Consequences of smoothness in characteristic zero
-/

namespace EValues

universe u

/-- **Cartier's theorem** for unbundled Hopf algebras: an affine algebraic group in characteristic
zero is smooth. -/
theorem smooth_of_hopf {k : Type u} [Field k] [CharZero k] {A : Type u} [CommRing A]
    [HopfAlgebra k A] [Algebra.FiniteType k A] : Algebra.Smooth k A :=
  (TauCeti.smoothCommHopfAlgProperty_iff _).mp
    (TauCeti.smoothCommHopfAlgProperty_of_charZero k (CommHopfAlgCat.of k A))

/-- The coordinate ring of a connected affine algebraic group in characteristic zero is normal. -/
theorem isIntegrallyClosed_of_hopf {k : Type u} [Field k] [CharZero k] {A : Type u} [CommRing A]
    [IsDomain A] [HopfAlgebra k A] [Algebra.FiniteType k A] : IsIntegrallyClosed A := by
  have : Algebra.Smooth k A := smooth_of_hopf
  have : IsRegularRing A := TauCeti.IsRegularRing.of_smooth (R := k)
  infer_instance

/-- The preimage of a reduced closed subscheme under a surjective homomorphism is reduced. -/
theorem isRadical_map {k : Type u} [Field k] [CharZero k] {A C : Type u} [CommRing A] [CommRing C]
    [HopfAlgebra k A] [HopfAlgebra k C] [Algebra.FiniteType k C] (f : A →ₐc[k] C)
    (hf : Function.Injective f) {I : Ideal A} (hI : I.IsRadical) :
    (I.map (f : A →+* C)).IsRadical := by
  have hs : (f : A →+* C).Smooth :=
    CommHopfAlgCat.Hom.smooth_of_injective_of_charZero (CommHopfAlgCat.ofHom f) hf
  algebraize [(f : A →+* C)]
  have : IsReduced (A ⧸ I) := (Ideal.isRadical_iff_quotient_reduced I).mp hI
  exact (Ideal.isRadical_iff_quotient_reduced _).mpr
    (TauCeti.isReduced_quotient_map_of_smooth A C I)

end EValues

