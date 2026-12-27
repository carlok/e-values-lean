import Mathlib

/-!
# The nilpotent part of a derivation whose generalised eigenspaces span

Let `D` be an endomorphism of a vector space `V` whose generalised eigenspaces span `V`. Its
semisimple part `S` is multiplication by `μ` on the generalised eigenspace of `μ`. It commutes with
every operator that commutes with `D`, the difference `D - S` is locally nilpotent, and if `D` is a
derivation of an algebra, then so is `S`.
-/

namespace EValues

open Module.End Finset

universe u v

section Linear

variable {k : Type u} [Field k] {V : Type v} [AddCommGroup V] [Module k V]

/-- The semisimple part of an endomorphism whose generalised eigenspaces span the space. -/
theorem exists_semisimplePart (D : Module.End k V) (hD : ⨆ μ, D.maxGenEigenspace μ = ⊤) :
    ∃ S : Module.End k V, ∀ μ, ∀ z ∈ D.maxGenEigenspace μ, S z = μ • z := by
  classical
  have hI : DirectSum.IsInternal (fun μ ↦ D.maxGenEigenspace μ) :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top D.independent_maxGenEigenspace hD
  let e := LinearEquiv.ofBijective (DirectSum.coeLinearMap fun μ ↦ D.maxGenEigenspace μ) hI
  let T : (DirectSum k fun μ ↦ D.maxGenEigenspace μ) →ₗ[k] V :=
    DirectSum.toModule k k V fun μ ↦ μ • (D.maxGenEigenspace μ).subtype
  refine ⟨T ∘ₗ e.symm.toLinearMap, fun μ z hz ↦ ?_⟩
  have h : e.symm z = DirectSum.lof k k (fun μ ↦ D.maxGenEigenspace μ) μ ⟨z, hz⟩ := by
    rw [LinearEquiv.symm_apply_eq]
    exact (DirectSum.coeLinearMap_lof (fun μ ↦ D.maxGenEigenspace μ) μ ⟨z, hz⟩).symm
  rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, h, DirectSum.toModule_lof]
  simp

/-- The semisimple part of `D` commutes with every operator that commutes with `D`. -/
theorem semisimplePart_comm {D S : Module.End k V} (hD : ⨆ μ, D.maxGenEigenspace μ = ⊤)
    (hS : ∀ μ, ∀ z ∈ D.maxGenEigenspace μ, S z = μ • z) (P : Module.End k V)
    (hP : ∀ z, P (D z) = D (P z)) (z : V) : P (S z) = S (P z) := by
  have hz : z ∈ ⨆ μ, D.maxGenEigenspace μ := hD ▸ Submodule.mem_top
  induction hz using Submodule.iSup_induction' with
  | mem μ z hz =>
    have hz' : P z ∈ D.maxGenEigenspace μ :=
      map_genEigenspace_le P (LinearMap.ext fun x ↦ (hP x).symm) μ ⊤ ⟨z, hz, rfl⟩
    rw [hS μ z hz, hS μ _ hz', map_smul]
  | zero => simp
  | add _ _ _ _ h h' => simp only [map_add, h, h']

/-- The difference of `D` and its semisimple part is locally nilpotent. -/
theorem sub_semisimplePart_nilp {D S : Module.End k V} (hD : ⨆ μ, D.maxGenEigenspace μ = ⊤)
    (hS : ∀ μ, ∀ z ∈ D.maxGenEigenspace μ, S z = μ • z) (z : V) :
    ∃ n : ℕ, ((D - S) ^ n) z = 0 := by
  have key : ⨆ μ, D.maxGenEigenspace μ ≤ (D - S).maxGenEigenspace 0 := by
    refine iSup_le fun μ z hz ↦ ?_
    have hpow (n : ℕ) : ((D - S) ^ n) z = ((D - μ • (1 : Module.End k V)) ^ n) z ∧
        ((D - μ • (1 : Module.End k V)) ^ n) z ∈ D.maxGenEigenspace μ := by
      induction n with
      | zero => simpa using hz
      | succ n ih =>
        have hc : Commute D ((D - μ • (1 : Module.End k V))) :=
          (Commute.refl D).sub_right ((Commute.one_right D).smul_right μ)
        refine ⟨?_, ?_⟩
        · rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih.1, LinearMap.sub_apply,
            hS μ _ ih.2]
          simp
        · rw [pow_succ', mul_apply_eq_comp]
          exact mapsTo_maxGenEigenspace_of_comm hc μ ih.2
    obtain ⟨n, hn⟩ := (mem_maxGenEigenspace _ _ _).mp hz
    refine (mem_maxGenEigenspace _ _ _).mpr ⟨n, ?_⟩
    rw [zero_smul, sub_zero, (hpow n).1, hn]
  have hz : z ∈ (D - S).maxGenEigenspace 0 := key (hD ▸ Submodule.mem_top)
  simpa using (mem_maxGenEigenspace _ _ _).mp hz

/-- If every vector lies in a finite-dimensional space stable under `D`, and the field is
algebraically closed, then the generalised eigenspaces of `D` span. -/
theorem iSup_maxGenEigenspace_eq_top_of_locFinite [IsAlgClosed k] (D : Module.End k V)
    (h : ∀ z, ∃ N : Submodule k V, Module.Finite k N ∧ z ∈ N ∧ ∀ x ∈ N, D x ∈ N) :
    ⨆ μ, D.maxGenEigenspace μ = ⊤ := by
  refine eq_top_iff.mpr fun z _ ↦ ?_
  obtain ⟨N, hN, hz, hDN⟩ := h z
  have hle : ∀ μ, (maxGenEigenspace (D.restrict hDN) μ).map N.subtype ≤ D.maxGenEigenspace μ :=
    fun μ ↦ map_genEigenspace_le N.subtype (LinearMap.ext fun x ↦ rfl) μ ⊤
  have htop : (⨆ μ, maxGenEigenspace (D.restrict hDN) μ).map N.subtype ≤
      ⨆ μ, D.maxGenEigenspace μ := by
    rw [Submodule.map_iSup]
    exact iSup_mono hle
  rw [iSup_maxGenEigenspace_eq_top] at htop
  exact htop ⟨⟨z, hz⟩, Submodule.mem_top, rfl⟩

/-- An operator that commutes with a coaction-like map `Δ : V → W ⊗ V` through `D` does so through
the semisimple part of `D` as well. -/
theorem semisimplePart_lTensor {W : Type v} [AddCommGroup W] [Module k W] {D S : Module.End k V}
    (hD : ⨆ μ, D.maxGenEigenspace μ = ⊤)
    (hS : ∀ μ, ∀ z ∈ D.maxGenEigenspace μ, S z = μ • z) (Δ : V →ₗ[k] TensorProduct k W V)
    (hΔ : ∀ z, Δ (D z) = D.lTensor W (Δ z)) (z : V) : Δ (S z) = S.lTensor W (Δ z) := by
  classical
  let b := Module.Basis.ofVectorSpace k W
  have hcomp (F : Module.End k V) (t : TensorProduct k W V) (i) :
      TensorProduct.equivFinsuppOfBasisLeft b (F.lTensor W t) i =
        F (TensorProduct.equivFinsuppOfBasisLeft b t i) := by
    induction t with
    | tmul w v => simp
    | add x y hx hy => simp only [map_add, add_apply, hx, hy]
  refine (TensorProduct.equivFinsuppOfBasisLeft b).injective (Finsupp.ext fun i ↦ ?_)
  rw [hcomp]
  exact semisimplePart_comm hD hS
    ((FunLike.evalLinearMap k (_ →₀ V) i).comp ((TensorProduct.equivFinsuppOfBasisLeft b).toLinearMap.comp Δ))
    (fun x ↦ (congrArg (fun t ↦ TensorProduct.equivFinsuppOfBasisLeft b t i) (hΔ x)).trans
      (hcomp D (Δ x) i)) z

end Linear

section Derivation

variable {k : Type u} [Field k] {C : Type v} [CommRing C] [Algebra k C]

/-- Leibniz rule for the powers of `D - (a + b)`. -/
theorem pow_sub_smul_one_mul (D : Derivation k C C) (a b : k) (n : ℕ) (x y : C) :
    (((D : C →ₗ[k] C) - (a + b) • (1 : Module.End k C)) ^ n) (x * y) =
      ∑ ij ∈ antidiagonal n, n.choose ij.1 •
        ((((D : C →ₗ[k] C) - a • (1 : Module.End k C)) ^ ij.1) x *
          (((D : C →ₗ[k] C) - b • (1 : Module.End k C)) ^ ij.2) y) := by
  set A := (D : C →ₗ[k] C) - a • (1 : Module.End k C) with hA
  set B := (D : C →ₗ[k] C) - b • (1 : Module.End k C) with hB
  have key (u v : C) :
      ((D : C →ₗ[k] C) - (a + b) • (1 : Module.End k C)) (u * v) = A u * v + u * B v := by
    simp only [hA, hB, LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self,
      Derivation.coeFn_coe, Derivation.leibniz, smul_eq_mul, add_smul, LinearMap.add_apply]
    simp only [Algebra.smul_def]
    ring
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_antidiagonal_choose_succ_nsmul (M := C) (fun i j => (A ^ i) x * (B ^ j) y) n,
      pow_succ', mul_apply_eq_comp, ih]
    simp only [map_sum, map_nsmul, key, smul_add, sum_add_distrib, pow_succ', mul_apply_eq_comp]
    rw [add_comm]
    congr 1
    refine sum_congr rfl fun ⟨i, j⟩ hij ↦ ?_
    rw [n.choose_symm_of_eq_add (mem_antidiagonal.1 hij).symm]

/-- The generalised eigenspaces of a derivation multiply. -/
theorem mul_mem_maxGenEigenspace (D : Derivation k C C) {a b : k} {x y : C}
    (hx : x ∈ maxGenEigenspace (D : C →ₗ[k] C) a) (hy : y ∈ maxGenEigenspace (D : C →ₗ[k] C) b) :
    x * y ∈ maxGenEigenspace (D : C →ₗ[k] C) (a + b) := by
  rw [Module.End.mem_maxGenEigenspace] at hx hy ⊢
  obtain ⟨m, hm⟩ := hx
  obtain ⟨l, hl⟩ := hy
  refine ⟨m + l - 1, ?_⟩
  rw [pow_sub_smul_one_mul]
  refine sum_eq_zero fun ⟨i, j⟩ hij ↦ ?_
  rcases Nat.le_or_le_of_add_eq_add_pred (mem_antidiagonal.mp hij) with hi | hj
  · rw [Module.End.pow_map_zero_of_le hi hm, zero_mul, smul_zero]
  · rw [Module.End.pow_map_zero_of_le hj hl, mul_zero, smul_zero]

/-- The semisimple part of a derivation is a derivation. -/
theorem semisimplePart_mul (D : Derivation k C C) {S : Module.End k C}
    (hD : ⨆ μ, maxGenEigenspace (D : C →ₗ[k] C) μ = ⊤)
    (hS : ∀ μ, ∀ z ∈ maxGenEigenspace (D : C →ₗ[k] C) μ, S z = μ • z) (x y : C) :
    S (x * y) = x * S y + y * S x := by
  have hx : x ∈ ⨆ μ, maxGenEigenspace (D : C →ₗ[k] C) μ := hD ▸ Submodule.mem_top
  have hy : y ∈ ⨆ μ, maxGenEigenspace (D : C →ₗ[k] C) μ := hD ▸ Submodule.mem_top
  induction hx using Submodule.iSup_induction' with
  | mem a x hx =>
    induction hy using Submodule.iSup_induction' with
    | mem b y hy =>
      rw [hS a x hx, hS b y hy, hS _ _ (mul_mem_maxGenEigenspace D hx hy)]
      simp only [Algebra.smul_def, map_add]
      ring
    | zero => simp
    | add _ _ _ _ h h' => simp only [mul_add, map_add, h, h']; ring
  | zero => simp
  | add _ _ _ _ h h' => simp only [add_mul, map_add, h, h']; ring

/-- The nilpotent part of a derivation whose generalised eigenspaces span. -/
theorem exists_nilpotentPart (D : Derivation k C C)
    (hD : ⨆ μ, maxGenEigenspace (D : C →ₗ[k] C) μ = ⊤) :
    ∃ (E : Derivation k C C) (S : Module.End k C),
      (∀ μ, ∀ z ∈ maxGenEigenspace (D : C →ₗ[k] C) μ, S z = μ • z) ∧
      (∀ x, E x = D x - S x) ∧ ∀ x, ∃ n : ℕ, (⇑E)^[n] x = 0 := by
  obtain ⟨S, hS⟩ := exists_semisimplePart _ hD
  let S' : Derivation k C C := Derivation.mk' S (semisimplePart_mul D hD hS)
  refine ⟨D - S', S, hS, fun x ↦ rfl, fun x ↦ ?_⟩
  obtain ⟨n, hn⟩ := sub_semisimplePart_nilp hD hS x
  refine ⟨n, ?_⟩
  rw [pow_apply_eq_iterate] at hn
  exact hn

end Derivation

end EValues
