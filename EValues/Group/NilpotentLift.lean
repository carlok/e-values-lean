import EValues.Defs
import EValues.Group.NilpotentLiftAux
import TauCeti.Algebra.AlgebraicGroup.Smooth.Injective
import TauCeti.Algebra.AlgebraicGroup.Tangent.FormallySmooth

/-!
# Lifting additive one-parameter subgroups along surjective homomorphisms

Let `f : A → C` be the comorphism of a surjective homomorphism of affine algebraic groups over an
algebraically closed field of characteristic zero, and `d` a tangent vector at the identity whose
left-invariant vector field is locally nilpotent. Then `d` lifts to such a tangent vector.

The homomorphism is smooth, so `d` lifts to a tangent vector `δ`. The left-invariant vector field of
`δ` is locally finite, and its nilpotent part is again a left-invariant vector field, which agrees
with that of `δ` on the image of `f`.
-/

namespace EValues

open TauCeti TauCeti.Bialgebra Module.End

universe u

/-- The generalised eigenspaces of a left-invariant derivation span the coordinate ring. -/
theorem iSup_maxGenEigenspace_leftInvariantDerivation {k : Type u} [Field k] [IsAlgClosed k]
    {C : Type u} [CommRing C] [HopfAlgebra k C] (d : Derivation k C (CounitAlgebra k C k)) :
    ⨆ μ, maxGenEigenspace (leftInvariantDerivation d : C →ₗ[k] C) μ = ⊤ := by
  refine iSup_maxGenEigenspace_eq_top_of_locFinite _ fun z ↦ ?_
  obtain ⟨N, hN, hz⟩ := Subcomodule.exists_finite_subcomodule_mem (R := k) (C := C) z
  refine ⟨N.toSubmodule, hN, hz, fun x hx ↦ ?_⟩
  have hsub := (Subcomodule.subtype N).map_differential d ⟨x, hx⟩
  rw [toLinearMap_leftInvariantDerivation]
  simp only [Subcomodule.subtype_apply] at hsub
  rw [← hsub]
  exact (Comodule.differential (R := k) (H := C) (M := N) d ⟨x, hx⟩).2

/-- **Nilpotent part of a tangent vector.** Let `S` be the semisimple part of the left-invariant
vector field of `δ`. Then the difference is the left-invariant vector field of a tangent vector `d'`,
and it is locally nilpotent. -/
theorem exists_nilpotentPart_tangent {k : Type u} [Field k] [IsAlgClosed k]
    {C : Type u} [CommRing C] [HopfAlgebra k C] (δ : Derivation k C (CounitAlgebra k C k)) :
    ∃ (d' : Derivation k C (CounitAlgebra k C k)) (S : Module.End k C),
      (∀ μ, ∀ z ∈ maxGenEigenspace (leftInvariantDerivation δ : C →ₗ[k] C) μ, S z = μ • z) ∧
      (∀ x, leftInvariantDerivation d' x = leftInvariantDerivation δ x - S x) ∧
      LocNilp (leftInvariantDerivation d') := by
  have hD := iSup_maxGenEigenspace_leftInvariantDerivation δ
  obtain ⟨E, S, hS, hE, hnil⟩ := exists_nilpotentPart (leftInvariantDerivation δ) hD
  let d' : Derivation k C (CounitAlgebra k C k) :=
    (Algebra.linearMap C (CounitAlgebra k C k)).compDer E
  have hd' : E = leftInvariantDerivation d' := by
    refine eq_leftInvariantDerivation E d' (fun h ↦ ?_) (fun h ↦ ?_)
    · exact ((CounitAlgebra.algEquivSelf_apply k C k (d' h)).trans
        (CounitAlgebra.algebraMap_apply k C k (E h))).symm
    · have h1 : (E : C →ₗ[k] C) = (leftInvariantDerivation δ : C →ₗ[k] C) - S :=
        LinearMap.ext hE
      rw [h1, LinearMap.lTensor_sub, LinearMap.sub_apply, hE, map_sub,
        comul_leftInvariantDerivation]
      congr 1
      exact semisimplePart_lTensor hD hS Coalgebra.comul (comul_leftInvariantDerivation δ) h
  exact ⟨d', S, hS, fun x ↦ hd' ▸ hE x, hd' ▸ hnil⟩

/-- For every tangent vector there is one with locally nilpotent left-invariant vector field that
agrees with the given one on every element killed by a power of the latter. -/
theorem exists_locNilp_part {k : Type u} [Field k] [IsAlgClosed k]
    {C : Type u} [CommRing C] [HopfAlgebra k C] (δ : Derivation k C (CounitAlgebra k C k)) :
    ∃ d' : Derivation k C (CounitAlgebra k C k), LocNilp (leftInvariantDerivation d') ∧
      ∀ x, (∃ n : ℕ, (⇑(leftInvariantDerivation δ))^[n] x = 0) →
        leftInvariantDerivation d' x = leftInvariantDerivation δ x := by
  obtain ⟨d', S, hS, hE, hnil⟩ := exists_nilpotentPart_tangent δ
  refine ⟨d', hnil, fun x ⟨n, hn⟩ ↦ ?_⟩
  have hx : x ∈ maxGenEigenspace (leftInvariantDerivation δ : C →ₗ[k] C) 0 := by
    refine (mem_maxGenEigenspace _ _ _).mpr ⟨n, ?_⟩
    rw [zero_smul, sub_zero, pow_apply_eq_iterate]
    exact hn
  rw [hE, hS 0 x hx, zero_smul, sub_zero]

/-- A tangent vector with locally nilpotent left-invariant vector field lifts along a surjective
homomorphism to a tangent vector of the same kind. -/
theorem exists_locNilp_lift {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {A C : Type u}
    [CommRing A] [CommRing C] [HopfAlgebra k A] [HopfAlgebra k C] [Algebra.FiniteType k C]
    (f : A →ₐc[k] C) (hf : Function.Injective f) (d : Derivation k A (CounitAlgebra k A k))
    (hd : LocNilp (leftInvariantDerivation d)) :
    ∃ d' : Derivation k C (CounitAlgebra k C k), LocNilp (leftInvariantDerivation d') ∧
      ∀ a, leftInvariantDerivation d' (f a) = f (leftInvariantDerivation d a) := by
  have hsm := CommHopfAlgCat.Hom.smooth_of_injective_of_charZero (CommHopfAlgCat.ofHom f) hf
  have hfs : f.toAlgHom.toRingHom.FormallySmooth := hsm.formallySmooth
  obtain ⟨δ, hδ⟩ := derivationComp_surjective_of_formallySmooth (B := k) f hfs d
  obtain ⟨d', hnil, hd'⟩ := exists_locNilp_part δ
  refine ⟨d', hnil, fun a ↦ ?_⟩
  obtain ⟨n, hn⟩ := hd a
  rw [hd' (f a) ⟨n, ?_⟩, ← f.map_leftInvariantDerivation, hδ]
  rw [← f.map_iterate_leftInvariantDerivation, hδ, hn, map_zero]

end EValues
