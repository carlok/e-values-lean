import EValues.Group.ComponentsAux1
import EValues.Group.ComponentsAux2

/-!
# Minimal primes over the extension of a prime ideal moved by a derivation

Let `A ⊆ C` be a flat extension of domains, `P` a prime ideal of height one of `A`, and `D` a locally
nilpotent derivation of `A` that does not preserve `P` and extends to a locally nilpotent derivation
`D'` of `C`. The Taylor expansion of `D` modulo `P` embeds the fraction field `M` of `A` in the
fraction field `L` of `(A ⧸ P)[X]`. The number of minimal primes over `PC` is at most the degree over
`M` of the relative algebraic closure of `M` in `L`.
-/

namespace EValues

open Polynomial TensorProduct

universe u

/-- Minimal primes over the extension of a prime ideal in a flat algebra. -/
theorem under_eq_and_height_le {A C : Type*} [CommRing A] [CommRing C] [Algebra A C]
    [Module.Flat A C] [IsNoetherianRing A] [IsNoetherianRing C] (P : Ideal A) [P.IsPrime] {Q : Ideal C}
    (hQ : Q ∈ (P.map (algebraMap A C)).minimalPrimes) :
    Q.comap (algebraMap A C) = P ∧ Q.height ≤ P.height := by
  have hQp : Q.IsPrime := hQ.1.1
  have hle : P ≤ Q.under A := Ideal.map_le_iff_le_comap.1 hQ.1.2
  have hlies : Q.LiesOver (Q.under A) := ⟨rfl⟩
  obtain ⟨Q', hQ'le, hQ'p, hQ'⟩ := Ideal.exists_ideal_le_liesOver_of_le (q := Q.under A) Q hle
  have h1 : Q ≤ Q' := hQ.2 ⟨hQ'p, Ideal.map_le_iff_le_comap.2 hQ'.over.le⟩ hQ'le
  have h2 : Q' = Q := le_antisymm hQ'le h1
  subst h2
  refine ⟨hQ'.over.symm, (Ideal.height_le_height_add_of_liesOver P Q').trans ?_⟩
  rw [Ideal.minimalPrimes_eq_comap] at hQ
  obtain ⟨q, hq, hqQ⟩ := hQ
  have h3 : Q'.map (Ideal.Quotient.mk (P.map (algebraMap A C))) = q := by
    rw [← hqQ, Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective]
  have : q.IsPrime := hq.1.1
  rw [h3, Ideal.height_eq_zero_iff.2 hq, add_zero]

section

variable {k A C : Type u} [CommRing k] [CommRing A] [Algebra k A] [Algebra ℚ A]
  [CommRing C] [IsDomain C] [Algebra k C] [Algebra ℚ C]
  (D : Derivation k A A) (hD : ∀ a, ∃ n, (⇑D)^[n] a = 0)
  (D' : Derivation k C C) (hD' : ∀ a, ∃ n, (⇑D')^[n] a = 0) (f : A →+* C)
  (hf : ∀ a, D' (f a) = f (D a)) (P : Ideal A)
  {M L M' : Type u} [Field M] [Field L] [Field M'] [Algebra M L] [Algebra M M']
  [Algebra A M] [IsFractionRing A M] [Algebra (A ⧸ P)[X] L] [Algebra C M'] [IsFractionRing C M']
  (hML : ∀ a, algebraMap M L (algebraMap A M a) = algebraMap (A ⧸ P)[X] L (taylorMod D hD P a))
  (hMM' : ∀ a, algebraMap M M' (algebraMap A M a) = algebraMap C M' (f a))

include hf hML hMM' in
/-- A prime ideal `Q` of `C` above `P` gives a point of `M' ⊗ L` with values in the fraction field of
`(C ⧸ Q)[X]`. -/
theorem exists_point [IsFractionRing (A ⧸ P)[X] L] (hmove : ∃ x ∈ P, D x ∉ P)
    (Q : Ideal C) [Q.IsPrime] (hQ : Q.comap f = P) (hQh : Q.height ≤ 1) :
    ∃ (E : Type u) (_ : Field E) (_ : Algebra M E) (u : M' →ₐ[M] E) (v : L →ₐ[M] E) (π : C →+* E),
      RingHom.ker π = Q ∧
      ∀ c, u (algebraMap C M' c) = eval₂ π (v (algebraMap (A ⧸ P)[X] L X)) (taylorHom D' hD' c) := by
  let E := FractionRing (C ⧸ Q)[X]
  let ι : (C ⧸ Q)[X] →+* E := algebraMap _ _
  have hι : Function.Injective ι := IsFractionRing.injective _ _
  have hmove' : ∃ x ∈ Q, D' x ∉ Q := by
    obtain ⟨x, hx, hDx⟩ := hmove
    refine ⟨f x, ?_, fun h ↦ hDx ?_⟩
    · rw [← hQ] at hx
      exact hx
    · rw [hf] at h
      rw [← hQ]
      exact h
  have hu : Function.Injective (ι.comp (taylorMod D' hD' Q)) :=
    hι.comp (taylorMod_injective D' hD' Q hQh hmove')
  let g : A ⧸ P →+* C ⧸ Q := Ideal.quotientMap Q f hQ.ge
  have hg : Function.Injective g := Ideal.quotientMap_injective' hQ.le
  have hv : Function.Injective (ι.comp (mapRingHom g)) := hι.comp (map_injective g hg)
  let u₀ : M' →+* E := IsFractionRing.lift hu
  let v₀ : L →+* E := IsFractionRing.lift hv
  have hu₀ : ∀ c, u₀ (algebraMap C M' c) = ι (taylorMod D' hD' Q c) :=
    fun c ↦ IsFractionRing.lift_algebraMap hu c
  have hv₀ : ∀ p, v₀ (algebraMap (A ⧸ P)[X] L p) = ι (p.map g) :=
    fun p ↦ IsFractionRing.lift_algebraMap hv p
  let _ : Algebra M E := (u₀.comp (algebraMap M M')).toAlgebra
  have hcomm : v₀.comp (algebraMap M L) = u₀.comp (algebraMap M M') := by
    refine IsLocalization.ringHom_ext (nonZeroDivisors A) (RingHom.ext fun a ↦ ?_)
    simp only [RingHom.comp_apply, hML, hMM', hu₀, hv₀, taylorMod_apply,
      taylorHom_map D hD D' hD' f hf, Polynomial.map_map]
    congr 2
  refine ⟨E, inferInstance, inferInstance, { u₀ with commutes' := fun x ↦ rfl },
    { v₀ with commutes' := fun x ↦ RingHom.congr_fun hcomm x },
    ι.comp (Polynomial.C.comp (Ideal.Quotient.mk Q)), ?_, fun c ↦ ?_⟩
  · rw [RingHom.ker_comp_of_injective _ hι, RingHom.ker_comp_of_injective _ C_injective,
      Ideal.mk_ker]
  · change u₀ (algebraMap C M' c) = eval₂ _ (v₀ (algebraMap (A ⧸ P)[X] L X)) _
    rw [hu₀, hv₀, map_X, taylorMod_eq, RingHom.comp_apply, coe_eval₂RingHom, hom_eval₂]

include hD' hf hML hMM' in
/-- The number of minimal primes over `PC` is at most the degree of the relative algebraic closure of
`M` in `L`. -/
theorem encard_minimalPrimes_le [CharZero M] [P.IsPrime] [IsFractionRing (A ⧸ P)[X] L]
    [FiniteDimensional M (algebraicClosure M L)] (hmove : ∃ x ∈ P, D x ∉ P)
    (hQ : ∀ Q ∈ (P.map f).minimalPrimes, Q.comap f = P ∧ Q.height ≤ 1) :
    (P.map f).minimalPrimes.encard ≤ Module.finrank M (algebraicClosure M L) := by
  have hex : ∀ Q : (P.map f).minimalPrimes, ∃ (E : Type u) (_ : Field E) (_ : Algebra M E)
      (u : M' →ₐ[M] E) (v : L →ₐ[M] E) (π : C →+* E), RingHom.ker π = Q ∧
      ∀ c, u (algebraMap C M' c) =
        eval₂ π (v (algebraMap (A ⧸ P)[X] L X)) (taylorHom D' hD' c) := fun Q ↦
    have : (Q : Ideal C).IsPrime := Q.2.1.1
    exists_point D hD D' hD' f hf P hML hMM' hmove Q (hQ Q Q.2).1 (hQ Q Q.2).2
  choose E hE hAE u v π hπ huv using hex
  let Γ : (P.map f).minimalPrimes → Ideal (M' ⊗[M] algebraicClosure M L) := fun Q ↦
    RingHom.ker (prodHom (u Q) ((v Q).comp (algebraicClosure M L).val))
  -- the ring homomorphism `C → M' ⊗ L`, flowing back
  let γ : C →+* M' ⊗[M] L :=
    (eval₂RingHom ((Algebra.TensorProduct.includeLeftRingHom : M' →+* M' ⊗[M] L).comp
      (algebraMap C M')) (-(1 ⊗ₜ algebraMap (A ⧸ P)[X] L X))).comp (taylorHom D' hD')
  have hγ : ∀ a ∈ P, γ (f a) = 0 := by
    intro a ha
    let i : (A ⧸ P)[X] →+* M' ⊗[M] L :=
      (Algebra.TensorProduct.includeRight : L →ₐ[M] M' ⊗[M] L).toRingHom.comp (algebraMap _ L)
    have hi : ((Algebra.TensorProduct.includeLeftRingHom : M' →+* M' ⊗[M] L).comp
        (algebraMap C M')).comp f = i.comp (taylorMod D hD P) := by
      ext1 x
      change (algebraMap C M' (f x)) ⊗ₜ[M] (1 : L) =
        (1 : M') ⊗ₜ[M] (algebraMap _ L (taylorMod D hD P x))
      rw [← hMM', ← hML, Algebra.algebraMap_eq_smul_one (algebraMap A M x),
        Algebra.algebraMap_eq_smul_one (algebraMap A M x), TensorProduct.smul_tmul]
    have hX : -((1 : M') ⊗ₜ[M] algebraMap (A ⧸ P)[X] L X) = i (-X) := by
      rw [map_neg]; rfl
    change eval₂ _ _ (taylorHom D' hD' (f a)) = 0
    rw [taylorHom_map D hD D' hD' f hf, eval₂_map, hi, hX, ← hom_eval₂, taylorMod_eq,
      eval₂_neg_taylorHom, RingHom.comp_apply, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.2 ha, map_zero,
      map_zero]
    exact map_zero _
  have hγQ : ∀ (Q : (P.map f).minimalPrimes) (c : C), prodHom (u Q) (v Q) (γ c) = π Q c := by
    intro Q c
    have : CharZero (E Q) := charZero_of_injective_algebraMap (algebraMap M (E Q)).injective
    have h1 : (prodHom (u Q) (v Q)).comp ((Algebra.TensorProduct.includeLeftRingHom :
        M' →+* M' ⊗[M] L).comp (algebraMap C M')) =
        (eval₂RingHom (π Q) (v Q (algebraMap (A ⧸ P)[X] L X))).comp (taylorHom D' hD') := by
      ext1 x
      refine Eq.trans ?_ (huv Q x)
      change Algebra.TensorProduct.productMap (u Q) (v Q) (algebraMap C M' x ⊗ₜ[M] (1 : L)) = _
      rw [Algebra.TensorProduct.productMap_apply_tmul, map_one, mul_one]
    have h2 : prodHom (u Q) (v Q) (-((1 : M') ⊗ₜ[M] algebraMap (A ⧸ P)[X] L X)) =
        -(v Q (algebraMap (A ⧸ P)[X] L X)) := by
      rw [map_neg]
      change -(Algebra.TensorProduct.productMap (u Q) (v Q) _) = _
      rw [Algebra.TensorProduct.productMap_apply_tmul, map_one, one_mul]
    change prodHom (u Q) (v Q) (eval₂ _ _ (taylorHom D' hD' c)) = _
    rw [hom_eval₂, h1, h2, eval₂_neg_taylorHom]
  have hinj : Function.Injective Γ := by
    intro Q₁ Q₂ h
    obtain ⟨q, hq, h1, h2⟩ := exists_prime_le_ker (u Q₁) (v Q₁) (u Q₂) (v Q₂) h
    have hle : P.map f ≤ q.comap γ := Ideal.map_le_iff_le_comap.2 fun a ha ↦ by
      change γ (f a) ∈ q
      rw [hγ a ha]
      exact q.zero_mem
    have hmem : ∀ Q : (P.map f).minimalPrimes, q ≤ RingHom.ker (prodHom (u Q) (v Q)) →
        q.comap γ = Q := by
      intro Q hqQ
      have h3 : q.comap γ ≤ Q := fun c hc ↦ by
        rw [← hπ Q, RingHom.mem_ker, ← hγQ]
        exact hqQ hc
      exact le_antisymm h3 (Q.2.2 ⟨hq.comap γ, hle⟩ h3)
    exact Subtype.ext ((hmem Q₁ h1).symm.trans (hmem Q₂ h2))
  have hcard : (P.map f).minimalPrimes.encard = (Set.range Γ).encard := by
    rw [← Set.image_univ, hinj.encard_image, Set.encard_univ, ← Set.encard_univ, Set.encard_univ]
    rfl
  rw [hcard, ← Module.finrank_baseChange (R := M') (S := M) (M' := algebraicClosure M L)]
  refine encard_primes_le_finrank M' _ ?_
  rintro _ ⟨Q, rfl⟩
  exact RingHom.ker_isPrime _

end

end EValues
