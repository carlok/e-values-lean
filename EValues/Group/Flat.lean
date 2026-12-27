import EValues.Defs
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Injective

/-!
# Flatness of injective homomorphisms of commutative Hopf algebras
-/

namespace EValues

universe u

/-- An injective homomorphism of commutative Hopf algebras over a field is faithfully flat. -/
theorem faithfullyFlat_of_injective {k : Type u} [Field k] {A C : Type u} [CommRing A] [CommRing C]
    [HopfAlgebra k A] [HopfAlgebra k C] (f : A →ₐc[k] C) (hf : Function.Injective f) :
    (f : A →+* C).FaithfullyFlat :=
  CommHopfAlgCat.Hom.faithfullyFlat_of_injective (CommHopfAlgCat.ofHom f) hf

end EValues
