import PVConstantHopfAlgebra
import EValues.Values.PVDatumAux3

/-!
# The coaction of the differential Galois group on a Picard–Vessiot ring

Coassociativity and counit law of the coaction `r ↦ e⁻¹ (1 ⊗ r)`, for the comultiplication and the
counit of `StrictEUnit.pvConstantHopfAlgebra`.

The proof of `coaction_coassoc` is adapted from the module `CandidateActionCoassociativity` of the
strict E-value library by Hatsuwr (Apache License 2.0; see `StrictEUnit/NOTICE`), modified by Claude
(Anthropic).
-/

open scoped TensorProduct
open TensorProduct

noncomputable section

namespace EValues.PVAux

open StrictEUnit

attribute [-instance] TensorProduct.leftModule
attribute [local instance 2000] Algebra.toModule

section Chart

variable {k B R H : Type} [CommRing k] [CommRing B] [CommRing R] [CommRing H]
  [Algebra k B] [Algebra k R] [Algebra k H] [Algebra B R] [IsScalarTower k B R]

theorem tripleChart_assoc_pair (e : R ⊗[k] H ≃ₐ[R] R ⊗[B] R) (z : R ⊗[k] H) (h : H) :
    pvTripleChart e (Algebra.TensorProduct.assoc k k k R H H (z ⊗ₜ[k] h)) =
      Algebra.TensorProduct.map (AlgHom.id B R) (e.toAlgHom.restrictScalars B)
        (mixedAlgebraAssoc (k := k) (B := B) (e z ⊗ₜ[k] h)) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [add_tmul, TypedMaps.algEquiv_add, TypedMaps.algHom_add, hx, hy]
  | tmul r g => exact pvTripleChart_tmul e r g h

theorem tripleChart_action_left (e : R ⊗[k] H ≃ₐ[R] R ⊗[B] R) (ρ : R →ₐ[k] R ⊗[k] H)
    (hρ : ∀ r, e (ρ r) = 1 ⊗ₜ[B] r) (z : R ⊗[k] H) :
    pvTripleChart e (Algebra.TensorProduct.assoc k k k R H H
      (Algebra.TensorProduct.map ρ (AlgHom.id k H) z)) = (1 : R) ⊗ₜ[B] e z := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [TypedMaps.algEquiv_add, TypedMaps.algHom_add, tmul_add, hx, hy]
  | tmul r h =>
    simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
    rw [tripleChart_assoc_pair, hρ, mixedAlgebraAssoc_tmul]
    rfl

end Chart

section Constants

variable {k B R : Type} [Field k] [CommRing B] [CommRing R] [Nontrivial R]
  [Algebra k B] [Algebra k R] [Algebra B R] [IsScalarTower k B R]
  (dB : Derivation k B B) (d : Derivation k R R)
  (hb : ∀ b, d (algebraMap B R b) = algebraMap B R (dB b))
  (he : Function.Bijective (pvConstantMultiplication dB d hb))
  (hc : ∀ r, d r = 0 → ∃ c : k, algebraMap k R c = r)

local notation "H" => pvConstantAlgebra dB d hb
local notation "e" => AlgEquiv.ofBijective (pvConstantMultiplication dB d hb) he
local notation "Δ" => pvConstantComultiplication dB d hb he hc

theorem tripleChart_action_right (z : R ⊗[k] H) :
    pvTripleChart e (Algebra.TensorProduct.map (AlgHom.id k R) Δ z) =
      pvMiddleInsertion (k := k) (e z) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [TypedMaps.algEquiv_add, TypedMaps.algHom_add, hx, hy]
  | tmul r h =>
    change pvTripleChart e (r ⊗ₜ[k] Δ h) =
      pvMiddleInsertion (k := k) (pvConstantMultiplication dB d hb (r ⊗ₜ[k] h))
    have hr : pvTripleChart e (r ⊗ₜ[k] (1 : H ⊗[k] H)) = r ⊗ₜ[B] (1 : R ⊗[B] R) :=
      (pvTripleChart e).commutes r
    have ht : r ⊗ₜ[k] Δ h = (r ⊗ₜ[k] (1 : H ⊗[k] H)) * ((1 : R) ⊗ₜ[k] Δ h) := by
      simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [ht, TypedMaps.algEquiv_mul, hr, pvConstantComultiplication_spec,
      pvConstantMultiplication_tmul, TypedMaps.algHom_mul, pvMiddleInsertion_tmul]
    rfl

theorem coaction_coassoc (r : R) :
    Algebra.TensorProduct.assoc k k k R H H
      (Algebra.TensorProduct.map (coaction dB d hb he) (AlgHom.id k H) (coaction dB d hb he r)) =
    Algebra.TensorProduct.map (AlgHom.id k R) Δ (coaction dB d hb he r) := by
  have h : e (coaction dB d hb he r) = 1 ⊗ₜ[B] r := mulEquiv_coaction dB d hb he r
  apply (pvTripleChart e).injective
  rw [tripleChart_action_left e _ (mulEquiv_coaction dB d hb he), tripleChart_action_right, h]
  rfl

theorem coaction_counit (r : R) :
    Algebra.TensorProduct.lift (AlgHom.id k R)
      ((Algebra.ofId k R).comp (candidateCounit dB d hb hc)) (fun _ _ => Commute.all _ _)
      (coaction dB d hb he r) = r :=
  candidateCounit_identity dB d hb hc he r

/-- The coaction for the Hopf structure is coassociative. -/
theorem coactAssoc_coaction :
    @CoactAssoc k _ R H _ _ _ (pvConstantHopfAlgebra dB d hb he hc).toBialgebra
      (coaction dB d hb he) := coaction_coassoc dB d hb he hc

theorem coactUnit_coaction :
    @CoactUnit k _ R H _ _ _ (pvConstantHopfAlgebra dB d hb he hc).toBialgebra
      (coaction dB d hb he) := coaction_counit dB d hb he hc

end Constants

end EValues.PVAux
