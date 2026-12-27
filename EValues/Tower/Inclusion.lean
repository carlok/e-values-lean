import EValues.Tower.Basic

/-!
# Inclusions between levels

An inclusion between two levels of a tower, as subrings of the ring, is a homomorphism of Hopf algebras, also when the two
indices are not comparable.
-/

namespace EValues.HopfTower

open TensorProduct

universe u

variable {k : Type u} [Field k] {E : Type u} [CommRing E] [Algebra k E]

/-- A homomorphism of algebras between two levels that is compatible with the maps to the ring respects the comultiplications. -/
theorem comul_of_incl (T : HopfTower k E) (i j : T.ι) (φ : T.O i →ₐ[k] T.O j) (h : ∀ x, T.incl j (φ x) = T.incl i x)
    (x : T.O i) :
    Coalgebra.comul (R := k) (φ x) = TensorProduct.map φ.toLinearMap φ.toLinearMap (Coalgebra.comul (R := k) x) := by
  obtain ⟨l, hi, hj⟩ := T.directed i j
  have hinj : Function.Injective
      (TensorProduct.map (T.trans hj : T.O j →ₗ[k] T.O l) (T.trans hj : T.O j →ₗ[k] T.O l)) :=
    TensorProduct.map_injective_of_flat_flat _ _ (T.trans_injective hj) (T.trans_injective hj)
  have hc : ∀ y, T.trans hj (φ y) = T.trans hi y := fun y => T.incl_injective l (by
    rw [T.incl_trans, h, T.incl_trans])
  apply hinj
  refine (CoalgHomClass.map_comp_comul_apply (T.trans hj) (φ x)).trans ?_
  rw [hc, ← CoalgHomClass.map_comp_comul_apply (T.trans hi) x]
  have e : (T.trans hi : T.O i →ₗ[k] T.O l) = (T.trans hj : T.O j →ₗ[k] T.O l) ∘ₗ φ.toLinearMap :=
    LinearMap.ext fun y => (hc y).symm
  rw [e, TensorProduct.map_comp]
  rfl

end EValues.HopfTower
