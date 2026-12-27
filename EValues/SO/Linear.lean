import EValues.SO.LinearForm
import EValues.SO.LinearDefs
import EValues.Toric.Units
import EValues.Group.NilpotentLift
import TauCeti.Algebra.HopfAlgebra.Antipode

/-!
# The functions `uᵀ X v + c` on `SOₙ`

For `n ≥ 4` and `u, v ≠ 0` the function `uᵀ X v + c` is a prime element of the coordinate ring of
`SOₙ`, except when `n = 4`, `c = 0` and `u`, `v` are isotropic. The same holds for `uᵀ X v + ξ` in
the coordinate ring of every connected group that maps onto `SOₙ`, for every linear combination `ξ`
of units.
-/

namespace EValues.SO

open TauCeti TauCeti.Bialgebra Matrix

universe u

section Form

variable {k : Type u} [Field k] {n : ℕ}

theorem dotProductBilin_isSymm :
    LinearMap.BilinForm.IsSymm (dotProductBilin k k : (Fin n → k) →ₗ[k] (Fin n → k) →ₗ[k] k) :=
  ⟨fun x y ↦ dotProduct_comm x y⟩

theorem dotProductBilin_nondegenerate :
    LinearMap.BilinForm.Nondegenerate
      (dotProductBilin k k : (Fin n → k) →ₗ[k] (Fin n → k) →ₗ[k] k) :=
  ⟨fun _ h ↦ dotProduct_eq_zero _ h, fun _ h ↦
    dotProduct_eq_zero _ fun w ↦ (dotProduct_comm _ _).trans (h w)⟩

/-- For `v ≠ 0` some one-parameter subgroup moves all functions `uᵀ X v + c`, `u ≠ 0`, linearly
without fixing them. -/
theorem exists_linear_flow [IsAlgClosed k] [CharZero k] (hn : 4 ≤ n) {v : Fin n → k} (hv : v ≠ 0) :
    ∃ d : Derivation k (O k n) (CounitAlgebra k (O k n) k), LocNilp (leftInvariantDerivation d) ∧
      ∀ (u : Fin n → k) (c : k), u ≠ 0 →
        leftInvariantDerivation d (bilin k n u v + algebraMap k (O k n) c) ≠ 0 ∧
        leftInvariantDerivation d (leftInvariantDerivation d
          (bilin k n u v + algebraMap k (O k n) c)) = 0 := by
  obtain ⟨z, z', s, a, h, hzv, -, haz, hav, -⟩ := exists_triple dotProductBilin_isSymm
    dotProductBilin_nondegenerate (by simpa using hn) hv
  rw [dotProductBilin_apply_apply] at hzv haz hav
  have hzz : z ⬝ᵥ z = 0 := h.zz
  obtain ⟨d, hd, hdx⟩ := exists_locNilp hzz haz
  have h1 (u : Fin n → k) (c : k) : leftInvariantDerivation d
      (bilin k n u v + algebraMap k (O k n) c) = bilin k n u z := by
    rw [map_add, Derivation.map_algebraMap, add_zero, hdx, hav, hzv, one_smul, zero_smul, sub_zero]
  refine ⟨d, hd, fun u c hu ↦ ?_⟩
  rw [h1]
  refine ⟨?_, by rw [hdx, haz, hzz, zero_smul, zero_smul, sub_zero]⟩
  refine h.ne_zero (ξ := 0) (span_bilin hu) fun a t ht hat ↦ ?_
  obtain ⟨d, hd, hdx⟩ := exists_locNilp ht hat
  exact ⟨_, hd, map_zero _, hdx u⟩

end Form

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {n : ℕ} {C : Type u} [CommRing C]
  [IsDomain C] [HopfAlgebra k C] [Algebra.FiniteType k C]

/-- The case that is accessible with left-invariant derivations. -/
theorem prime_map_bilin_add_aux (f : O k n →ₐc[k] C) (hf : Function.Injective f) (hn : 4 ≤ n)
    {u v : Fin n → k} (hu : u ≠ 0) (hv : v ≠ 0) {ξ : C} (hξ : ξ ∈ unitSpan C)
    (h : 5 ≤ n ∨ v ⬝ᵥ v ≠ 0 ∨ ξ ≠ 0) : Prime (f (bilin k n u v) + ξ) := by
  let L : (Fin n → k) →ₗ[k] C := (f : O k n →ₗ[k] C) ∘ₗ bilin k n u
  have hL : Ideal.span (Set.range L) = ⊤ := by
    have h1 := congrArg (Ideal.map (f : O k n →+* C)) (span_bilin hu)
    rw [Ideal.map_span, Ideal.map_top, ← Set.range_comp] at h1
    exact h1
  have hact : Acts (dotProductBilin k k) L ξ := by
    intro a t ht hat
    obtain ⟨d, hd, hdx⟩ := exists_locNilp (k := k) ht hat
    obtain ⟨d', hd', h1⟩ := exists_locNilp_lift f hf d hd
    refine ⟨_, hd', unitSpan_le_invariants hξ d' hd', fun w ↦ ?_⟩
    refine (h1 _).trans ?_
    rw [hdx, map_sub, map_smul, map_smul]
    rfl
  obtain ⟨z, z', s, a, h1, hzv, hz'v, haz, hav, hsv⟩ := exists_triple dotProductBilin_isSymm
    dotProductBilin_nondegenerate (by simpa using hn) hv
  by_cases h2 : 5 ≤ n ∨ v ⬝ᵥ v ≠ 0
  · exact prime_of_symmetric h1 hL hact hzv hz'v (hsv (by simpa using h2)) haz hav
  · rw [← or_assoc] at h
    have hvv : v ⬝ᵥ v = 0 := by
      by_contra h3
      exact h2 (Or.inr h3)
    exact prime_of_symmetric_of_isotropic h1 hL hact (h.resolve_left h2) hvv hzv hz'v
      ((dotProduct_comm v z).trans hzv) haz hav

omit [IsAlgClosed k] [CharZero k] in
/-- The antipode exchanges `u` and `v`. -/
theorem antipode_bilin (u v : Fin n → k) :
    HopfAlgebra.antipode k (bilin k n u v) = bilin k n v u := by
  have hx (p q) : HopfAlgebra.antipode k (x k n p q) = x k n q p := by
    have h1 : (Matrix.of (x k n)).map (HopfAlgebra.antipodeAlgHom k (O k n)) =
        (Matrix.of (x k n))⁻¹ := by
      have h2 := GeneralLinear.map_inv_genericMatrix k n
        (SpecialOrthogonal.coordinateMap k n).hom.toAlgHom
      rw [← GeneralLinear.map_antipode_genericMatrix, Matrix.map_map] at h2
      refine Eq.trans ?_ h2
      ext i j
      exact (BialgHomClass.map_antipode (SpecialOrthogonal.coordinateMap k n).hom _).symm
    have h2 := congrFun (congrFun h1 p) q
    rw [Matrix.inv_eq_right_inv (x_mul k n)] at h2
    exact h2
  rw [bilin_eq, bilin_apply]
  simp only [map_sum, map_smul, hx]

/-- **Theorem 1.4(a) for `SOₙ`, in a connected group that maps onto `SOₙ`.** -/
theorem prime_map_bilin_add (f : O k n →ₐc[k] C) (hf : Function.Injective f) (hn : 4 ≤ n)
    {u v : Fin n → k} (hu : u ≠ 0) (hv : v ≠ 0) {ξ : C} (hξ : ξ ∈ unitSpan C)
    (h : ¬ (n = 4 ∧ ξ = 0 ∧ u ⬝ᵥ u = 0 ∧ v ⬝ᵥ v = 0)) : Prime (f (bilin k n u v) + ξ) := by
  by_cases h1 : 5 ≤ n ∨ v ⬝ᵥ v ≠ 0 ∨ ξ ≠ 0
  · exact prime_map_bilin_add_aux f hf hn hu hv hξ h1
  · push Not at h1
    obtain ⟨h2, h3, rfl⟩ := h1
    have h4 : u ⬝ᵥ u ≠ 0 := fun h4 ↦ h ⟨by omega, rfl, h4, h3⟩
    have h5 := prime_map_bilin_add_aux f hf hn hv hu hξ (Or.inr (Or.inl h4))
    rw [add_zero] at h5 ⊢
    rw [← antipode_bilin, BialgHomClass.map_antipode, ← HopfAlgebra.antipodeAlgEquiv_apply] at h5
    exact (MulEquiv.prime_iff (HopfAlgebra.antipodeAlgEquiv (R := k) (A := C))).1 h5

/-- **The functions `uᵀ X v + c` on `SOₙ` are prime.** -/
theorem prime_bilin_add (hn : 4 ≤ n) {u v : Fin n → k} (hu : u ≠ 0) (hv : v ≠ 0) (c : k)
    (h : ¬ (n = 4 ∧ c = 0 ∧ u ⬝ᵥ u = 0 ∧ v ⬝ᵥ v = 0)) :
    Prime (bilin k n u v + algebraMap k (O k n) c) := by
  let _ : Invertible (2 : k) := invertibleOfNonzero two_ne_zero
  have : Algebra.FiniteType k (O k n) := inferInstance
  refine prime_map_bilin_add (BialgHom.id k (O k n)) Function.injective_id hn hu hv
    (ξ := algebraMap k (O k n) c) ?_ ?_
  · by_cases hc : c = 0
    · rw [hc, map_zero]
      exact zero_mem _
    · exact Subring.subset_closure ((isUnit_iff_ne_zero.2 hc).map _)
  · rwa [map_eq_zero_iff _ (algebraMap k (O k n)).injective]

end EValues.SO
