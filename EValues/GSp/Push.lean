import EValues.Group.PrimeStableFlow

/-!
# One-parameter subgroups of a subgroup

Let `H → G` be a homomorphism of groups, with comorphism `p : O(G) → O(H)`. A one-parameter
subgroup of `H` is also one of `G`, and a product of values of one-parameter subgroups of `H` goes to
a product of the same kind in `G`.
-/

namespace EValues

open TauCeti TauCeti.Bialgebra TensorProduct

universe u v w

variable {k : Type u} [Field k] {A : Type v} {B : Type w} [CommRing A] [CommRing B]
  [HopfAlgebra k A] [HopfAlgebra k B]

/-- The vector field on `G` of a one-parameter subgroup of `H` is locally nilpotent. -/
theorem LocNilp.push (p : A →ₐc[k] B) {d : Derivation k B (CounitAlgebra k B k)}
    (hd : LocNilp (leftInvariantDerivation d)) :
    LocNilp (leftInvariantDerivation (derivationComp (B := k) p d)) := by
  set D := leftInvariantDerivation (derivationComp (B := k) p d) with hD
  have hε (n : ℕ) (a : A) : Coalgebra.counit (R := k) ((⇑D)^[n] a) =
      Coalgebra.counit (R := k) ((⇑(leftInvariantDerivation d))^[n] (p a)) := by
    rw [← BialgHom.map_iterate_leftInvariantDerivation, CoalgHomClass.counit_comp_apply]
  -- the coefficients of `Δ a` are killed by one power
  have key (t : A ⊗[k] A) : ∃ N, ∀ n, N ≤ n →
      LinearMap.tensorComponent (Coalgebra.counit (R := k) ∘ₗ D.toLinearMap ^ n) t = 0 := by
    induction t using TensorProduct.inductionOn with
    | tmul a b =>
      obtain ⟨N, hN⟩ := hd (p b)
      refine ⟨N, fun n hn ↦ ?_⟩
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hn
      have h0 : (Coalgebra.counit (R := k) ∘ₗ D.toLinearMap ^ (j + N)) b =
          Coalgebra.counit (R := k) ((⇑D)^[j + N] b) := by
        rw [LinearMap.comp_apply, FunLike.coe_pow_eq_iterate, Derivation.coeFn_coe]
      rw [LinearMap.tensorComponent_tmul, h0, hε, Function.iterate_add_apply, hN,
        iterate_map_zero, map_zero, zero_smul]
    | add s t hs ht =>
      obtain ⟨N, hN⟩ := hs
      obtain ⟨M, hM⟩ := ht
      exact ⟨max N M, fun n hn ↦ by
        rw [map_add, hN n (le_of_max_le_left hn), hM n (le_of_max_le_right hn), add_zero]⟩
  intro a
  obtain ⟨N, hN⟩ := key (Coalgebra.comul (R := k) a)
  exact ⟨N, by rw [hD, iterate_leftInvariantDerivation_apply, hN N le_rfl]⟩

/-- A product of values of one-parameter subgroups of `H` is one in `G`. -/
theorem Reach.push {K : Type*} [CommRing K] [Algebra k K] (p : A →ₐc[k] B) {y : B →ₐ[k] K}
    (hy : Reach k B K y) : Reach k A K (y.comp (p : A →ₐ[k] B)) := by
  induction hy with
  | one =>
    have h : ((Algebra.ofId k K).comp (Bialgebra.counitAlgHom k B)).comp (p : A →ₐ[k] B) =
        (Algebra.ofId k K).comp (Bialgebra.counitAlgHom k A) :=
      AlgHom.ext fun a ↦ congrArg (Algebra.ofId k K) (CoalgHomClass.counit_comp_apply p a)
    rw [h]
    exact .one
  | step x hx d hd c y hy ih =>
    refine .step _ ih (derivationComp (B := k) p d) (hd.push p) c _ fun a N hN ↦ ?_
    change y (p a) = _
    rw [hy (p a) N (by rw [← BialgHom.map_iterate_leftInvariantDerivation, hN, map_zero])]
    exact Finset.sum_congr rfl fun n _ ↦ by
      rw [← BialgHom.map_iterate_leftInvariantDerivation]
      rfl

end EValues
