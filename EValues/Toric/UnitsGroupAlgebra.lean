import EValues.Toric.Defs
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Injective
import TauCeti.Algebra.Bialgebra.GroupLike.Torsion
import TauCeti.Algebra.Bialgebra.GroupLike.Evaluation
import TauCeti.Algebra.MonoidAlgebra.UniqueFactorization

/-!
# The group algebra of the group of characters
-/

namespace EValues

open TauCeti

universe u

variable (k : Type u) [Field k] (A : Type u) [CommRing A] [IsDomain A] [HopfAlgebra k A]
  [Algebra.FiniteType k A]

/-- The group of characters of a connected group is finitely generated. -/
theorem fg_groupLike : Group.FG (GroupLike k A) := by
  have h : Algebra.FiniteType k (MonoidAlgebra k (GroupLike k A)) :=
    CommHopfAlgCat.finiteType_of_injective
      (H := CommHopfAlgCat.of k (MonoidAlgebra k (GroupLike k A))) (K := CommHopfAlgCat.of k A)
      (CommHopfAlgCat.ofHom (MonoidAlgebra.liftGroupLikeBialgHom (R := k) (A := A)))
      (TauCeti.GroupLike.liftGroupLikeBialgHom_injective k A)
  exact MonoidAlgebra.finiteType_iff_fg.mp h

/-- The group algebra of the group of characters of a connected group is factorial. -/
theorem uniqueFactorizationMonoid_groupLike [IsAlgClosed k] [CharZero k] :
    UniqueFactorizationMonoid (MonoidAlgebra k (GroupLike k A)) := by
  have hfg := fg_groupLike k A
  have htf : IsMulTorsionFree (GroupLike k A) :=
    isMulTorsionFree_groupLike_of_isReduced_of_connectedSpace k A
  have h1 : Module.Finite ℤ (Additive (GroupLike k A)) :=
    Module.Finite.iff_addGroup_fg.mpr inferInstance
  have h2 : HasUniqueDiv (Additive (GroupLike k A)) := IsAddTorsionFree.hasUniqueDiv
  exact (MonoidAlgebra.toAdditive k (GroupLike k A)).symm.toMulEquiv.uniqueFactorizationMonoid
    inferInstance

omit [IsDomain A] [Algebra.FiniteType k A] in
/-- The image of the group algebra is the span of the characters. -/
theorem mem_range_liftGroupLike_iff (a : A) :
    a ∈ (MonoidAlgebra.liftGroupLikeBialgHom (R := k) (A := A) :
      MonoidAlgebra k (GroupLike k A) →+* A).range ↔
      a ∈ Submodule.span k {g : A | IsGroupLikeElem k g} := by
  have h := TauCeti.GroupLike.range_liftGroupLikeBialgHom k A
  have h' : Set.range (GroupLike.val (R := k) (A := A)) = {g : A | IsGroupLikeElem k g} :=
    Set.ext fun g ↦ ⟨fun ⟨x, hx⟩ ↦ hx ▸ x.isGroupLikeElem_val, fun hg ↦ ⟨⟨g, hg⟩, rfl⟩⟩
  rw [← h', ← h]
  rfl

/-- A subring of `A` that is the span of the characters is factorial. -/
theorem uniqueFactorizationMonoid_of_mem_iff [IsAlgClosed k] [CharZero k] (S : Subring A)
    (hS : ∀ a, a ∈ S ↔ a ∈ Submodule.span k {g : A | IsGroupLikeElem k g}) :
    UniqueFactorizationMonoid S := by
  have hr : (MonoidAlgebra.liftGroupLikeBialgHom (R := k) (A := A) :
      MonoidAlgebra k (GroupLike k A) →+* A).range = S :=
    Subring.ext fun a ↦ (mem_range_liftGroupLike_iff k A a).trans (hS a).symm
  let f := (MonoidAlgebra.liftGroupLikeBialgHom (R := k) (A := A) :
      MonoidAlgebra k (GroupLike k A) →+* A).rangeRestrict
  have hf : Function.Bijective f :=
    ⟨fun x y h ↦ TauCeti.GroupLike.liftGroupLikeBialgHom_injective k A (congrArg Subtype.val h),
      RingHom.rangeRestrict_surjective _⟩
  rw [← hr]
  exact (RingEquiv.ofBijective f hf).toMulEquiv.uniqueFactorizationMonoid
    (uniqueFactorizationMonoid_groupLike k A)

end EValues
