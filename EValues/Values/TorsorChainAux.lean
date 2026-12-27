import EValues.Defs
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.DominantPoints
import Mathlib.RingTheory.Finiteness.Descent

/-!
# Points and orbit maps of a torsor

For a coaction `ρ : S → S ⊗ H` whose canonical map `S ⊗ S → S ⊗ H` is bijective, a `k`-point `y` of `S`
gives an isomorphism `orbit ρ y : S → H`, compatible with equivariant maps. If `H` is of finite type
and `k` is algebraically closed, then such points exist.
-/

open scoped TensorProduct

namespace EValues.TorsorAux

section Points

variable {k : Type} [Field k] {S H : Type} [CommRing S] [Algebra k S] [CommRing H] [Algebra k H]

/-- The canonical map `s ⊗ t ↦ (s ⊗ 1) · ρ t` of a coaction. -/
noncomputable abbrev can (ρ : S →ₐ[k] S ⊗[k] H) : S ⊗[k] S →ₐ[k] S ⊗[k] H :=
  Algebra.TensorProduct.lift (Algebra.TensorProduct.includeLeft : S →ₐ[k] S ⊗[k] H) ρ
    (fun _ _ => Commute.all _ _)

/-- Evaluation of the left factor at a point. -/
noncomputable abbrev ev (H : Type) [CommRing H] [Algebra k H] (y : S →ₐ[k] k) : S ⊗[k] H →ₐ[k] H :=
  Algebra.TensorProduct.lift ((Algebra.ofId k H).comp y) (AlgHom.id k H) (fun _ _ => Commute.all _ _)

/-- The orbit map of a point `y` of a torsor. -/
noncomputable def orbit (ρ : S →ₐ[k] S ⊗[k] H) (y : S →ₐ[k] k) : S →ₐ[k] H := (ev H y).comp ρ

theorem ev_comp_can (ρ : S →ₐ[k] S ⊗[k] H) (y : S →ₐ[k] k) :
    (ev H y).comp (can ρ) = (orbit ρ y).comp (ev S y) := by
  ext s
  · simp [orbit]
  · simp [orbit]

theorem orbit_surjective (ρ : S →ₐ[k] S ⊗[k] H) (y : S →ₐ[k] k)
    (hρ : Function.Bijective (can ρ)) : Function.Surjective (orbit ρ y) := by
  intro h
  obtain ⟨z, hz⟩ := hρ.2 (1 ⊗ₜ h)
  refine ⟨ev S y z, ?_⟩
  have := DFunLike.congr_fun (ev_comp_can ρ y) z
  simp only [AlgHom.comp_apply] at this
  rw [← this, hz]
  simp

theorem orbit_injective (ρ : S →ₐ[k] S ⊗[k] H) (y : S →ₐ[k] k)
    (hρ : Function.Bijective (can ρ)) : Function.Injective (orbit ρ y) := by
  let e : S ⊗[k] S ≃ₐ[k] S ⊗[k] H := AlgEquiv.ofBijective (can ρ) hρ
  let ψ : H →ₐ[k] S := ((ev S y).comp e.symm.toAlgHom).comp Algebra.TensorProduct.includeRight
  have key : (ev S y).comp e.symm.toAlgHom = ψ.comp (ev H y) := by
    ext s
    · have : e.symm (s ⊗ₜ 1) = s ⊗ₜ 1 := by
        rw [AlgEquiv.symm_apply_eq]; simp [e]
      simp [this]
    · simp [ψ]
  refine Function.LeftInverse.injective (g := ψ) fun t => ?_
  have h1 := DFunLike.congr_fun key (ρ t)
  have h2 : e.symm (ρ t) = 1 ⊗ₜ t := by
    rw [AlgEquiv.symm_apply_eq]
    simp [e, ← Algebra.TensorProduct.one_def]
  simp only [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, h2] at h1
  simpa [orbit] using h1.symm

theorem finiteType_of_can [Nontrivial S] [Algebra.FiniteType k H] (ρ : S →ₐ[k] S ⊗[k] H)
    (hρ : Function.Bijective (can ρ)) : Algebra.FiniteType k S := by
  let e : S ⊗[k] S ≃ₐ[S] S ⊗[k] H :=
    AlgEquiv.ofBijective (Algebra.TensorProduct.lift (Algebra.ofId S (S ⊗[k] H)) ρ
      (fun _ _ => Commute.all _ _)) hρ
  have : Algebra.FiniteType S (S ⊗[k] S) := .equiv inferInstance e.symm
  exact .of_finiteType_tensorProduct_of_faithfullyFlat S

theorem nonempty_point [IsAlgClosed k] [Nontrivial S] [Algebra.FiniteType k S] :
    Nonempty (S →ₐ[k] k) := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal S
  let _ : Field (S ⧸ m) := Ideal.Quotient.field m
  have : Module.Finite k (S ⧸ m) := finite_of_finite_type_of_isJacobsonRing k (S ⧸ m)
  exact ⟨(IsAlgClosed.lift : (S ⧸ m) →ₐ[k] k).comp (Ideal.Quotient.mkₐ k m)⟩

/-- Compatibility of the orbit maps with an equivariant map of torsors. -/
theorem orbit_equivariant {S' H' : Type} [CommRing S'] [Algebra k S'] [CommRing H'] [Algebra k H']
    (ρ : S →ₐ[k] S ⊗[k] H) (ρ' : S' →ₐ[k] S' ⊗[k] H') (i : S →ₐ[k] S') (f : H →ₐ[k] H')
    (h : ∀ x, ρ' (i x) = Algebra.TensorProduct.map i f (ρ x)) (y : S' →ₐ[k] k) (x : S) :
    orbit ρ' y (i x) = f (orbit ρ (y.comp i) x) := by
  have : (ev H' y).comp (Algebra.TensorProduct.map i f) = f.comp (ev H (y.comp i)) := by
    ext s
    · simp
    · simp
  have := DFunLike.congr_fun this (ρ x)
  simpa [orbit, h] using this

end Points

/-- Injective homomorphisms of Hopf algebras of finite type are surjective on points. -/
theorem exists_point {k : Type} [Field k] [IsAlgClosed k] {A C : Type} [CommRing A] [CommRing C]
    [HopfAlgebra k A] [HopfAlgebra k C] [Algebra.FiniteType k A] [Algebra.FiniteType k C]
    (f : A →ₐc[k] C) (hf : Function.Injective f) (g : A →ₐ[k] k) :
    ∃ g' : C →ₐ[k] k, ∀ x, g' (f x) = g x := by
  have : Algebra.FiniteType k (CommHopfAlgCat.of k A) := ‹Algebra.FiniteType k A›
  have : Algebra.FiniteType k (CommHopfAlgCat.of k C) := ‹Algebra.FiniteType k C›
  obtain ⟨q, hq⟩ := TauCeti.CommHopfAlgCat.mapPointsFunctor_app_surjective_of_injective k
    (CommHopfAlgCat.ofHom f) hf (WithConv.toConv g)
  refine ⟨q.ofConv, fun x => ?_⟩
  have := congrArg (fun p => p.ofConv x) hq
  exact this

end EValues.TorsorAux
