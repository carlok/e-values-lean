import Mathlib
import TauCeti.FieldTheory.AlgebraicClosure
import TauCeti.FieldTheory.Separable.Regular
import TauCeti.RingTheory.TensorProduct.Reduced

/-!
# Primes of the tensor product of two fields

Let `L/M` be an extension of fields of characteristic zero, `L₀` the relative algebraic closure of
`M` in `L`, and `M'/M` another extension. A prime ideal of `M' ⊗ L` which is the kernel of a map to
a field contains a prime ideal that depends only on its trace on `M' ⊗ L₀`; when `L₀/M` is finite
there are at most `[L₀ : M]` such traces.
-/

namespace EValues

open TensorProduct

/-- A finite algebra over a field `K` has at most as many prime ideals as its dimension. -/
theorem encard_primes_le_finrank (K : Type*) {S : Type*} [Field K] [CommRing S] [Algebra K S]
    [Module.Finite K S] (s : Set (Ideal S)) (hs : ∀ I ∈ s, I.IsPrime) :
    s.encard ≤ Module.finrank K S := by
  by_contra! hlt
  obtain ⟨t, hts, ht⟩ := Set.exists_subset_encard_eq (s := s)
    (k := (Module.finrank K S + 1 : ℕ)) (by simpa using Order.add_one_le_of_lt hlt)
  have htf : t.Finite := Set.finite_of_encard_eq_coe ht
  have := htf.fintype
  have : IsArtinianRing S := IsArtinianRing.of_finite K S
  have hmax : ∀ i : t, (i : Ideal S).IsMaximal := fun i ↦
    have := hs i (hts i.2)
    IsArtinianRing.isMaximal_of_isPrime _
  have hcop : Pairwise (Function.onFun IsCoprime fun i : t ↦ (i : Ideal S)) := fun i j hij ↦
    Ideal.isCoprime_iff_sup_eq.2
      ((hmax i).coprime_of_ne (hmax j) (fun h ↦ hij (Subtype.ext h)))
  let F : S →ₗ[K] (∀ i : t, S ⧸ (i : Ideal S)) :=
    LinearMap.pi fun i ↦ (Ideal.Quotient.mkₐ K (i : Ideal S)).toLinearMap
  have hF : Function.Surjective F := fun x ↦ by
    obtain ⟨y, hy⟩ := Ideal.pi_mkQ_surjective hcop x
    exact ⟨y, by ext i; exact congrFun hy i⟩
  have h1 := LinearMap.finrank_le_finrank_of_surjective hF
  rw [Module.finrank_pi_fintype] at h1
  have h2 : ∀ i : t, 1 ≤ Module.finrank K (S ⧸ (i : Ideal S)) := fun i ↦ by
    have := (hmax i).ne_top
    have : Nontrivial (S ⧸ (i : Ideal S)) := Ideal.Quotient.nontrivial_iff.2 this
    exact Module.finrank_pos
  have h3 : Fintype.card t ≤ ∑ i : t, Module.finrank K (S ⧸ (i : Ideal S)) := by
    simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ h2 i
  have h4 : Fintype.card t = Module.finrank K S + 1 := by
    have := Set.encard_eq_coe_toFinset_card t
    rw [ht] at this
    have := ENat.natCast_inj.1 this
    rw [this, Set.toFinset_card]
  omega

section

variable {M L M' : Type*} [Field M] [Field L] [Field M'] [Algebra M L] [Algebra M M']

/-- The point of `M' ⊗ S` given by points of `M'` and `S`, as a ring homomorphism. -/
abbrev prodHom {S E : Type*} [CommRing S] [Algebra M S] [CommRing E] [Algebra M E]
    (u : M' →ₐ[M] E) (v : S →ₐ[M] E) : M' ⊗[M] S →+* E :=
  (Algebra.TensorProduct.productMap u v : M' ⊗[M] S →ₐ[M] E)

/-- The kernel of `M' ⊗ L → k₁ ⊗ L`. -/
theorem ker_le_ker_productMap {L₀ k₁ E : Type*} [Field L₀] [CommRing k₁] [Field E] [Algebra M L₀]
    [Algebra L₀ L] [IsScalarTower M L₀ L] [Algebra L₀ k₁] [Algebra M k₁] [IsScalarTower M L₀ k₁]
    [Algebra M E] (π : M' →ₐ[M] k₁) (u : M' →ₐ[M] E) (v : L →ₐ[M] E) (w : k₁ →+* E)
    (hu : ∀ x, w (π x) = u x) (hv : ∀ x, w (algebraMap L₀ k₁ x) = v (algebraMap L₀ L x)) :
    RingHom.ker (prodHom
        ((Algebra.TensorProduct.includeLeft : k₁ →ₐ[M] k₁ ⊗[L₀] L).comp π)
        ((Algebra.TensorProduct.includeRight : L →ₐ[L₀] k₁ ⊗[L₀] L).restrictScalars M)) ≤
      RingHom.ker (prodHom u v) := by
  let _ : Algebra L₀ E := ((v : L →+* E).comp (algebraMap L₀ L)).toAlgebra
  let w' : k₁ →ₐ[L₀] E := { w with commutes' := hv }
  let v' : L →ₐ[L₀] E := { (v : L →+* E) with commutes' := fun x ↦ rfl }
  have key : ∀ z, Algebra.TensorProduct.productMap w' v' (Algebra.TensorProduct.productMap
        ((Algebra.TensorProduct.includeLeft : k₁ →ₐ[M] k₁ ⊗[L₀] L).comp π)
        ((Algebra.TensorProduct.includeRight : L →ₐ[L₀] k₁ ⊗[L₀] L).restrictScalars M) z) =
      Algebra.TensorProduct.productMap u v z := by
    intro z
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y =>
      simp only [Algebra.TensorProduct.productMap_apply_tmul, map_mul, AlgHom.comp_apply,
        AlgHom.restrictScalars_apply, Algebra.TensorProduct.includeLeft_apply,
        Algebra.TensorProduct.includeRight_apply, map_one, one_mul, mul_one]
      congr 1
      exact hu x
  intro z hz
  rw [RingHom.mem_ker] at hz ⊢
  exact (key z).symm.trans ((congrArg _ hz).trans (map_zero _))

/-- Two points of `M' ⊗ L` with values in fields and with the same trace on `M' ⊗ L₀`, where `L₀`
is the relative algebraic closure of `M` in `L`, have a common generisation. -/
theorem exists_prime_le_ker [CharZero M] {E₁ E₂ : Type*} [Field E₁] [Field E₂] [Algebra M E₁]
    [Algebra M E₂] (u₁ : M' →ₐ[M] E₁) (v₁ : L →ₐ[M] E₁) (u₂ : M' →ₐ[M] E₂) (v₂ : L →ₐ[M] E₂)
    (h : RingHom.ker (prodHom u₁ (v₁.comp (algebraicClosure M L).val)) =
      RingHom.ker (prodHom u₂ (v₂.comp (algebraicClosure M L).val))) :
    ∃ q : Ideal (M' ⊗[M] L), q.IsPrime ∧
      q ≤ RingHom.ker (prodHom u₁ v₁) ∧
      q ≤ RingHom.ker (prodHom u₂ v₂) := by
  set L₀ := algebraicClosure M L with hL₀
  set g₁ := prodHom u₁ (v₁.comp L₀.val) with hg₁
  set g₂ := prodHom u₂ (v₂.comp L₀.val) with hg₂
  let m : Ideal (M' ⊗[M] L₀) := RingHom.ker g₁
  have hm : m.IsPrime := RingHom.ker_isPrime _
  obtain ⟨k₁, _, _, ρ, hρ, hker⟩ : ∃ (k₁ : Type _) (_ : CommRing k₁) (_ : IsDomain k₁)
      (ρ : M' ⊗[M] L₀ →+* k₁), Function.Surjective ρ ∧ RingHom.ker ρ = m :=
    ⟨(M' ⊗[M] L₀) ⧸ m, inferInstance, inferInstance, Ideal.Quotient.mk m,
      Ideal.Quotient.mk_surjective, Ideal.mk_ker⟩
  let _ : Algebra L₀ k₁ :=
    (ρ.comp (Algebra.TensorProduct.includeRight : L₀ →ₐ[M] M' ⊗[M] L₀).toRingHom).toAlgebra
  let _ : Algebra M k₁ := ((algebraMap L₀ k₁).comp (algebraMap M L₀)).toAlgebra
  have : IsScalarTower M L₀ k₁ := IsScalarTower.of_algebraMap_eq fun x ↦ rfl
  let π : M' →ₐ[M] k₁ :=
    { ρ.comp (Algebra.TensorProduct.includeLeft : M' →ₐ[M] M' ⊗[M] L₀).toRingHom with
      commutes' := fun x ↦ by
        change ρ (algebraMap M M' x ⊗ₜ 1) = ρ (1 ⊗ₜ algebraMap M L₀ x)
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
          TensorProduct.smul_tmul] }
  have hex : IsIntegrallyClosedIn L₀ L :=
    TauCeti.algebraicClosure_eq_bot_iff_isIntegrallyClosedIn.1 (algebraicClosure.algebraicClosure_eq_bot M L)
  have : CharZero L₀ := charZero_of_injective_algebraMap (algebraMap M L₀).injective
  have hdom : IsDomain (k₁ ⊗[L₀] L) :=
    TauCeti.isDomain_tensorProduct_of_isGeometricallyReduced_right hex k₁
  have hnt : Nontrivial (k₁ ⊗[L₀] L) := hdom.toNontrivial
  refine ⟨_, RingHom.ker_isPrime (prodHom
        ((Algebra.TensorProduct.includeLeft : k₁ →ₐ[M] k₁ ⊗[L₀] L).comp π)
        ((Algebra.TensorProduct.includeRight : L →ₐ[L₀] k₁ ⊗[L₀] L).restrictScalars M)), ?_, ?_⟩
  · refine ker_le_ker_productMap (L₀ := L₀) π u₁ v₁ (ρ.liftOfSurjective hρ
      ⟨g₁, hker.le⟩) (fun x ↦ ?_) (fun x ↦ ?_)
    · refine (RingHom.liftOfRightInverse_comp_apply _ _ _ _ _).trans ?_
      simp [hg₁]
    · refine (RingHom.liftOfRightInverse_comp_apply _ _ _ _ _).trans ?_
      simp [hg₁]
  · refine ker_le_ker_productMap (L₀ := L₀) π u₂ v₂ (ρ.liftOfSurjective hρ
      ⟨g₂, hker.le.trans h.le⟩) (fun x ↦ ?_) (fun x ↦ ?_)
    · refine (RingHom.liftOfRightInverse_comp_apply _ _ _ _ _).trans ?_
      simp [hg₂]
    · refine (RingHom.liftOfRightInverse_comp_apply _ _ _ _ _).trans ?_
      simp [hg₂]

end

end EValues
