import EValues.Tower.Basic
import EValues.Group.Flat
import EValues.Values.TorsorChainAux

/-!
# From a chain of torsors to a tower of groups

The ring of values of E-functions is the union of an increasing sequence of subalgebras `S n`, each of
which is the coordinate ring of a torsor under an algebraic group with coordinate ring `H n` (a
differential Galois group). Over an algebraically closed field the torsors have compatible rational
points, and these identify `S n` with `H n`, compatibly with the transition maps
(see the proof of Theorem 1.1(a) in the paper).
-/

open scoped TensorProduct

namespace EValues

/-- An increasing sequence of subalgebras `S n` of `E`, each with the structure of a torsor under an
affine algebraic group with coordinate ring `H n`; the inclusions are equivariant along homomorphisms
of groups. -/
structure TorsorChain (k : Type) [Field k] (E : Type) [CommRing E] [Algebra k E] where
  S : ℕ → Subalgebra k E
  mono : ∀ n, S n ≤ S (n + 1)
  exhaust : ∀ x : E, ∃ n, x ∈ S n
  H : ℕ → Type
  [commRing : ∀ n, CommRing (H n)]
  [hopf : ∀ n, HopfAlgebra k (H n)]
  [finiteType : ∀ n, Algebra.FiniteType k (H n)]
  /-- The action of the group on the torsor. -/
  coact : ∀ n, S n →ₐ[k] S n ⊗[k] H n
  coassoc : ∀ n (x : S n),
    Algebra.TensorProduct.assoc k k k (S n) (H n) (H n)
        (Algebra.TensorProduct.map (coact n) (AlgHom.id k (H n)) (coact n x)) =
      Algebra.TensorProduct.map (AlgHom.id k (S n)) (Bialgebra.comulAlgHom k (H n)) (coact n x)
  counit : ∀ n (x : S n),
    Algebra.TensorProduct.lift (AlgHom.id k (S n))
      ((Algebra.ofId k (S n)).comp (Bialgebra.counitAlgHom k (H n))) (fun _ _ => Commute.all _ _)
      (coact n x) = x
  /-- The action is simply transitive: `s ⊗ t ↦ (s ⊗ 1) · coact t` is bijective. -/
  canonical : ∀ n, Function.Bijective
    (Algebra.TensorProduct.lift (Algebra.TensorProduct.includeLeft : S n →ₐ[k] S n ⊗[k] H n)
      (coact n) (fun _ _ => Commute.all _ _) : S n ⊗[k] S n →ₐ[k] S n ⊗[k] H n)
  trans : ∀ n, H n →ₐc[k] H (n + 1)
  coact_trans : ∀ n (x : S n),
    coact (n + 1) (Subalgebra.inclusion (mono n) x) =
      Algebra.TensorProduct.map (Subalgebra.inclusion (mono n)) (trans n : H n →ₐ[k] H (n + 1))
        (coact n x)

attribute [instance] TorsorChain.commRing TorsorChain.hopf TorsorChain.finiteType

namespace TorsorChain

section Aux

open TorsorAux

variable {k : Type} [Field k] {E : Type} [CommRing E] [Algebra k E] (C : TorsorChain k E)

/-- The inclusion of `S n` in `S (n + 1)`. -/
abbrev inc (n : ℕ) : C.S n →ₐ[k] C.S (n + 1) := Subalgebra.inclusion (C.mono n)

theorem orbit_inc (n : ℕ) (y : C.S (n + 1) →ₐ[k] k) (x : C.S n) :
    orbit (C.coact (n + 1)) y (C.inc n x) =
      C.trans n (orbit (C.coact n) (y.comp (C.inc n)) x) :=
  orbit_equivariant (C.coact n) (C.coact (n + 1)) (C.inc n) (C.trans n : C.H n →ₐ[k] C.H (n + 1))
    (C.coact_trans n) y x

theorem trans_injective' (n : ℕ) (y : C.S (n + 1) →ₐ[k] k) : Function.Injective (C.trans n) := by
  intro a b hab
  obtain ⟨s, rfl⟩ := orbit_surjective (C.coact n) (y.comp (C.inc n)) (C.canonical n) a
  obtain ⟨t, rfl⟩ := orbit_surjective (C.coact n) (y.comp (C.inc n)) (C.canonical n) b
  rw [← C.orbit_inc, ← C.orbit_inc] at hab
  rw [Subalgebra.inclusion_injective (C.mono n)
    (orbit_injective (C.coact (n + 1)) y (C.canonical (n + 1)) hab)]

variable [Nontrivial E]

theorem finiteType_S (n : ℕ) : Algebra.FiniteType k (C.S n) :=
  finiteType_of_can (C.coact n) (C.canonical n)

variable [IsAlgClosed k]

theorem nonempty_point_S (n : ℕ) : Nonempty (C.S n →ₐ[k] k) :=
  have := C.finiteType_S n
  nonempty_point

/-- Every point of `S n` extends to `S (n + 1)`. -/
theorem exists_extension (n : ℕ) (y : C.S n →ₐ[k] k) :
    ∃ y' : C.S (n + 1) →ₐ[k] k, y'.comp (C.inc n) = y := by
  obtain ⟨z⟩ := C.nonempty_point_S (n + 1)
  let θ : C.S n ≃ₐ[k] C.H n := AlgEquiv.ofBijective (orbit (C.coact n) (z.comp (C.inc n)))
    ⟨orbit_injective _ _ (C.canonical n), orbit_surjective _ _ (C.canonical n)⟩
  obtain ⟨g', hg'⟩ := exists_point (C.trans n) (C.trans_injective' n z) (y.comp θ.symm.toAlgHom)
  refine ⟨g'.comp (orbit (C.coact (n + 1)) z), AlgHom.ext fun x => ?_⟩
  rw [AlgHom.comp_apply, AlgHom.comp_apply, C.orbit_inc, hg']
  exact congrArg y (θ.symm_apply_apply x)

/-- A compatible sequence of points. -/
theorem exists_points : ∃ y : ∀ n, C.S n →ₐ[k] k, ∀ n, (y (n + 1)).comp (C.inc n) = y n := by
  choose e he using C.exists_extension
  exact ⟨fun n => Nat.rec (C.nonempty_point_S 0).some (fun n y => e n y) n, fun n => he n _⟩

/-- The composition of the transition maps. -/
noncomputable def transLE {i j : ℕ} (h : i ≤ j) : C.H i →ₐc[k] C.H j :=
  Nat.leRecOn (motive := fun j => C.H i →ₐc[k] C.H j) h (fun {m} f => (C.trans m).comp f)
    (BialgHom.id k (C.H i))

end Aux

end TorsorChain

open TorsorAux in
/-- A chain of torsors over an algebraically closed field of characteristic zero gives a tower of
groups. Its levels are the groups of the chain, and the inclusions in `E` are the inverses of orbit maps:
`S n` is identified with `H n` by the choice of a point `y n`. -/
theorem TorsorChain.exists_hopfTower {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
    {E : Type} [CommRing E] [IsDomain E] [Algebra k E] (C : TorsorChain k E) :
    ∃ (T : HopfTower k E) (y : ∀ n, C.S n →ₐ[k] k), ∀ n, ∃ (i : T.ι) (e : C.H n ≃ₐc[k] T.O i),
      ∀ x : C.S n, T.incl i (e (orbit (C.coact n) (y n) x)) = x := by
  obtain ⟨y, hy⟩ := C.exists_points
  let θ : ∀ n, C.S n ≃ₐ[k] C.H n := fun n => AlgEquiv.ofBijective (orbit (C.coact n) (y n))
    ⟨orbit_injective _ _ (C.canonical n), orbit_surjective _ _ (C.canonical n)⟩
  have hθ (n : ℕ) (x : C.S n) : C.trans n (θ n x) = θ (n + 1) (C.inc n x) := by
    have := C.orbit_inc n (y (n + 1)) x
    rw [hy] at this
    exact this.symm
  let incl : ∀ n, C.H n →ₐ[k] E := fun n => (C.S n).val.comp (θ n).symm.toAlgHom
  have hincl (n : ℕ) (x : C.S n) : incl n (θ n x) = x :=
    congrArg Subtype.val ((θ n).symm_apply_apply x)
  have hsucc (n : ℕ) (x : C.H n) : incl (n + 1) (C.trans n x) = incl n x := by
    obtain ⟨s, rfl⟩ := (θ n).surjective x
    rw [hθ, hincl, hincl]
    rfl
  let T : HopfTower k E := {
    ι := ℕ
    directed := fun i j => ⟨max i j, le_max_left _ _, le_max_right _ _⟩
    O := C.H
    incl := incl
    incl_injective := fun n => Subtype.val_injective.comp (θ n).symm.injective
    trans := fun h => C.transLE h
    incl_trans := by
      intro i j h x
      induction j, h using Nat.le_induction with
      | base => rw [transLE, Nat.leRecOn_self]; rfl
      | succ j h ih => rw [transLE, Nat.leRecOn_succ h, ← ih, ← hsucc j]; rfl
    exhaust := fun x => by
      obtain ⟨n, hn⟩ := C.exhaust x
      exact ⟨n, θ n ⟨x, hn⟩, hincl n ⟨x, hn⟩⟩ }
  exact ⟨T, y, fun n => ⟨n, BialgEquiv.refl k (C.H n), hincl n⟩⟩

/-- A chain of torsors over an algebraically closed field of characteristic zero gives a tower of
groups. -/
theorem TorsorChain.nonempty_hopfTower {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
    {E : Type} [CommRing E] [IsDomain E] [Algebra k E] (C : TorsorChain k E) :
    Nonempty (HopfTower k E) :=
  let ⟨T, _⟩ := C.exists_hopfTower
  ⟨T⟩

end EValues
