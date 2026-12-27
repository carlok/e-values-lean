import Mathlib
import TauCeti.Algebra.AlgebraicGroup.Tangent.InvariantDerivation

/-!
# Basic notions

`k` is a field and an affine algebraic group over `k` is given by its coordinate ring, a commutative
Hopf algebra over `k`. A homomorphism of groups `G' → G` is given by its comorphism
`f : O(G) →ₐc[k] O(G')`; it is surjective exactly when `f` is injective.
-/

namespace EValues

open TauCeti.Bialgebra Finset

universe u v w

/-- The augmentation ideal of a commutative Hopf algebra: the maximal ideal of the identity. -/
abbrev augIdeal (k : Type u) [Field k] (A : Type v) [CommRing A] [HopfAlgebra k A] : Ideal A :=
  RingHom.ker (Bialgebra.counitAlgHom k A : A →+* k)

/-- The coordinate ring `C / A⁺C` of the kernel of the homomorphism with comorphism `f : A → C`. -/
abbrev KernelRing {k : Type u} [Field k] {A C : Type v} [CommRing A] [CommRing C] [HopfAlgebra k A]
    [HopfAlgebra k C] (f : A →ₐc[k] C) : Type v :=
  C ⧸ (augIdeal k A).map (f : A →+* C)

/-- A derivation is locally nilpotent if every element is killed by one of its powers. -/
def LocNilp {k : Type u} [Field k] {C : Type v} [CommRing C] [Algebra k C]
    (D : Derivation k C C) : Prop :=
  ∀ x, ∃ n : ℕ, (⇑D)^[n] x = 0

/-- `y = x · exp(cD)`: the point `y` is obtained from the point `x` by following the vector field
`D` for the time `c`. For a locally nilpotent `D` the sum does not depend on the choice of `N`. -/
def IsFlow {k : Type u} [Field k] {C : Type v} [CommRing C] [Algebra k C] {K : Type w} [CommRing K]
    [Algebra k K] (D : Derivation k C C) (x : C →ₐ[k] K) (c : K) (y : C →ₐ[k] K) : Prop :=
  ∀ (a : C) (N : ℕ), (⇑D)^[N] a = 0 →
    y a = ∑ n ∈ range N, ((n.factorial : k)⁻¹) • (c ^ n * x ((⇑D)^[n] a))

/-- The `K`-points of the group with coordinate ring `A` that are products of values of additive
one-parameter subgroups `𝔾ₐ → G` defined over `k`, at parameters in `K`. -/
inductive Reach (k : Type u) [Field k] (A : Type v) [CommRing A] [HopfAlgebra k A] (K : Type w)
    [CommRing K] [Algebra k K] : (A →ₐ[k] K) → Prop
  | one : Reach k A K ((Algebra.ofId k K).comp (Bialgebra.counitAlgHom k A))
  | step (x : A →ₐ[k] K) (hx : Reach k A K x) (d : Derivation k A (CounitAlgebra k A k))
      (hd : LocNilp (leftInvariantDerivation d)) (c : K) (y : A →ₐ[k] K)
      (hy : IsFlow (leftInvariantDerivation d) x c y) : Reach k A K y

/-- The group with coordinate ring `A` is *unipotently generated* if its generic point, a point
with values in the function field, is a product of values of additive one-parameter subgroups. -/
def UnipotentlyGenerated (k : Type u) [Field k] (A : Type v) [CommRing A] [IsDomain A]
    [HopfAlgebra k A] : Prop :=
  Reach k A (FractionRing A) (IsScalarTower.toAlgHom k A (FractionRing A))

/-- Every irreducible closed subset of the group with coordinate ring `A` has irreducible preimage,
with its reduced structure, in every connected group that maps onto it. -/
def PrimeStable (k : Type u) [Field k] (A : Type v) [CommRing A] [HopfAlgebra k A] : Prop :=
  ∀ (C : Type v) [CommRing C] [IsDomain C] [HopfAlgebra k C] [Algebra.FiniteType k C]
    (f : A →ₐc[k] C), Function.Injective f →
      ∀ P : Ideal A, P.IsPrime → (P.map (f : A →+* C)).IsPrime

end EValues
