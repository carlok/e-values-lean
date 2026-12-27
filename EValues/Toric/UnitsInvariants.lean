import EValues.Toric.Defs
import EValues.Group.NilpotentLift
import EValues.Toric.UnitsToral
import TauCeti.Algebra.AlgebraicGroup.Representation.LieStable
import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Basic
import TauCeti.Algebra.AlgebraicGroup.Hopf.Translation
import TauCeti.Algebra.Coalgebra.Basic

/-!
# The invariants of the one-parameter subgroups are spanned by the characters
-/

namespace EValues

open TauCeti TauCeti.Bialgebra TauCeti.HopfAlgebra Module.End

universe u

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [HopfAlgebra k A]

/-- The conjugate of a left-invariant derivation by a right translation is left-invariant. -/
theorem exists_conj_leftInvariantDerivation (g : WithConv (A →ₐ[k] k))
    (d : Derivation k A (CounitAlgebra k A k)) :
    ∃ d' : Derivation k A (CounitAlgebra k A k), ∀ x, leftInvariantDerivation d' x =
      rightTranslationAlgHom g⁻¹ (leftInvariantDerivation d (rightTranslationAlgHom g x)) := by
  let E : Derivation k A A := Derivation.mk'
    ((rightTranslationAlgHom g⁻¹).toLinearMap ∘ₗ (leftInvariantDerivation d : A →ₗ[k] A) ∘ₗ
      (rightTranslationAlgHom g).toLinearMap) (fun x y ↦ by
        simp [Derivation.leibniz])
  have hE (x : A) : E x =
      rightTranslationAlgHom g⁻¹ (leftInvariantDerivation d (rightTranslationAlgHom g x)) := rfl
  let d' : Derivation k A (CounitAlgebra k A k) :=
    (Algebra.linearMap A (CounitAlgebra k A k)).compDer E
  have hd' : E = leftInvariantDerivation d' := by
    refine eq_leftInvariantDerivation E d' (fun h ↦ ?_) (fun h ↦ ?_)
    · exact ((CounitAlgebra.algEquivSelf_apply k A k (d' h)).trans
        (CounitAlgebra.algebraMap_apply k A k (E h))).symm
    · have h1 : (E : A →ₗ[k] A) = (rightTranslationAlgHom g⁻¹).toLinearMap ∘ₗ
          (leftInvariantDerivation d : A →ₗ[k] A) ∘ₗ (rightTranslationAlgHom g).toLinearMap := rfl
      rw [h1, hE, comul_rightTranslationAlgHom, comul_leftInvariantDerivation,
        comul_rightTranslationAlgHom, LinearMap.lTensor_comp, LinearMap.lTensor_comp]
      rfl
  exact ⟨d', fun x ↦ hd' ▸ hE x⟩

/-- The invariants of the one-parameter subgroups are stable under right translations. -/
theorem rightTranslation_mem_invariants (g : WithConv (A →ₐ[k] k)) {a : A}
    (ha : a ∈ invariants k A) : rightTranslationAlgHom g a ∈ invariants k A := by
  intro d hd
  obtain ⟨d', hd'⟩ := exists_conj_leftInvariantDerivation g d
  have hit (n : ℕ) (x : A) : (⇑(leftInvariantDerivation d'))^[n] x =
      rightTranslationAlgHom g⁻¹
        ((⇑(leftInvariantDerivation d))^[n] (rightTranslationAlgHom g x)) := by
    induction n generalizing x with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, hd', rightTranslationAlgHom_rightTranslationAlgHom_inv,
        Function.iterate_succ_apply']
  have h := ha d' fun x ↦ by
    obtain ⟨n, hn⟩ := hd (rightTranslationAlgHom g x)
    exact ⟨n, by rw [hit, hn, map_zero]⟩
  rw [hd'] at h
  exact (map_eq_zero_iff _ (rightTranslationAlgHom_injective g⁻¹)).mp h

/-- The invariants of the one-parameter subgroups are stable under left-invariant derivations. -/
theorem leftInvariantDerivation_mem_invariants [IsAlgClosed k] [Algebra.FiniteType k A]
    [IsReduced A] (d : Derivation k A (CounitAlgebra k A k)) {a : A}
    (ha : a ∈ invariants k A) : leftInvariantDerivation d a ∈ invariants k A := by
  let N : Subcomodule k A A := Subcomodule.ofBasePointsStable
    (Subalgebra.toSubmodule (invariants k A)) (fun g m hm ↦ by
      rw [Comodule.basePointsRepresentation_apply_eq_tensorComponent, Comodule.instSelf_coact,
        ← rightTranslationAlgHom_apply_eq_tensorComponent]
      exact rightTranslation_mem_invariants g hm)
  have h := N.differential_mem d (m := a) ((Subcomodule.mem_ofBasePointsStable _ _).mpr ha)
  rw [← toLinearMap_leftInvariantDerivation] at h
  exact (Subcomodule.mem_ofBasePointsStable _ _).mp h

/-- An element that is an eigenvector of all left-invariant derivations of a connected group is a
multiple of a character. -/
theorem mem_span_of_forall_eigenvector [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k A]
    [IsDomain A] {v : A}
    (hv : ∀ d : Derivation k A (CounitAlgebra k A k), ∃ μ : k, leftInvariantDerivation d v = μ • v) :
    v ∈ Submodule.span k {g : A | IsGroupLikeElem k g} := by
  by_cases hv0 : v = 0
  · rw [hv0]; exact zero_mem _
  have hconn : geometricallyConnectedCommHopfAlgProperty k (_root_.CommHopfAlgCat.of k A) :=
    (geometricallyConnectedCommHopfAlgProperty_iff_connectedSpace k _).mpr
      (inferInstanceAs (ConnectedSpace (PrimeSpectrum A)))
  obtain ⟨N, hN⟩ := (Submodule.exists_subcomodule_iff_forall_differential_mem_of_geometricallyConnected
    (H := _root_.CommHopfAlgCat.of k A) (M := A) hconn (k ∙ v)).mpr (fun d w hw ↦ by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
      obtain ⟨μ, hμ⟩ := hv d
      have h : Comodule.differential (R := k) (H := A) (M := A) d v = μ • v := by
        rw [← toLinearMap_leftInvariantDerivation]; exact hμ
      rw [map_smul]
      exact Submodule.smul_mem _ _ (h ▸ Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)))
  obtain ⟨c, hc, hcoact⟩ :=
    Comodule.exists_isGroupLikeElem_coact_eq_tmul_of_toSubmodule_eq_span N hv0 hN
  rw [Comodule.instSelf_coact] at hcoact
  rw [TauCeti.Coalgebra.eq_counit_smul_of_comul_eq_tmul hcoact]
  exact Submodule.smul_mem _ _ (Submodule.subset_span hc)

/-- On a connected group, the functions fixed by all additive one-parameter subgroups are linear
combinations of characters. -/
theorem mem_span_of_mem_invariants [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k A]
    [IsDomain A] {a : A} (ha : a ∈ invariants k A) :
    a ∈ Submodule.span k {g : A | IsGroupLikeElem k g} := by
  obtain ⟨N, hN, haN⟩ := Subcomodule.exists_finite_subcomodule_mem (R := k) (C := A) a
  let V : Submodule k A := N.toSubmodule ⊓ Subalgebra.toSubmodule (invariants k A)
  have hfin : FiniteDimensional k N.toSubmodule := hN
  have hVfin : FiniteDimensional k V := Submodule.finiteDimensional_inf_left _ _
  have hV (d : Derivation k A (CounitAlgebra k A k)) :
      ∀ x ∈ V, (leftInvariantDerivation d : A →ₗ[k] A) x ∈ V := by
    intro x hx
    refine ⟨?_, leftInvariantDerivation_mem_invariants d hx.2⟩
    rw [toLinearMap_leftInvariantDerivation]
    exact N.differential_mem d hx.1
  let ρ : Derivation k A (CounitAlgebra k A k) →ₗ[k] Module.End k V :=
    { toFun := fun d ↦ (leftInvariantDerivation d : A →ₗ[k] A).restrict (hV d)
      map_add' := fun d e ↦ LinearMap.ext fun x ↦ Subtype.ext (by simp)
      map_smul' := fun c d ↦ LinearMap.ext fun x ↦ Subtype.ext (by simp) }
  have hρ (d) (x : V) : ((ρ d x : V) : A) = leftInvariantDerivation d x := rfl
  have hss (d) : (ρ d).IsSemisimple := by
    refine isSemisimple_of_iSup_eigenspace_eq_top (eq_top_iff.mpr ?_)
    rw [← iSup_maxGenEigenspace_eq_top (ρ d)]
    refine iSup_mono fun μ v hv ↦ ?_
    obtain ⟨d', S, hS, hE, hnil⟩ := exists_nilpotentPart_tangent d
    have hv' : (v : A) ∈ maxGenEigenspace (leftInvariantDerivation d : A →ₗ[k] A) μ :=
      (show (maxGenEigenspace (ρ d) μ).map V.subtype ≤ maxGenEigenspace _ μ from
        map_genEigenspace_le V.subtype (LinearMap.ext fun x ↦ rfl) μ ⊤) ⟨v, hv, rfl⟩
    have h := hE v
    rw [v.2.2 d' hnil, hS μ _ hv'] at h
    exact mem_eigenspace_iff.mpr (Subtype.ext (sub_eq_zero.mp h.symm))
  have hcomm (d e) : Commute (ρ d) (ρ e) := by
    refine commute_of_forall_isSemisimple (LinearMap.range ρ) ?_ ?_ ⟨d, rfl⟩ ⟨e, rfl⟩
    · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
      refine ⟨⁅x, y⁆, LinearMap.ext fun v ↦ Subtype.ext ?_⟩
      rw [hρ, LieHom.map_lie, Derivation.commutator_apply]
      rfl
    · rintro _ ⟨x, rfl⟩
      exact hss x
  have htop := iSup_iInf_eigenspace_eq_top_of_isSemisimple (fun d ↦ ρ d)
    (fun d e _ ↦ hcomm d e) hss
  have hle : (⊤ : Submodule k V) ≤
      (Submodule.span k {g : A | IsGroupLikeElem k g}).comap V.subtype := by
    rw [← htop]
    refine iSup_le fun χ v hv ↦ mem_span_of_forall_eigenvector fun d ↦ ⟨χ d, ?_⟩
    exact congrArg Subtype.val (mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp hv d))
  exact hle (Submodule.mem_top (x := (⟨a, haN, ha⟩ : V)))

end EValues
