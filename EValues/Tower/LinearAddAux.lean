import EValues.Group.PrimeOfSlice
import EValues.Group.PrimeStable
import EValues.Toric.Units
import EValues.Tower.FactorisationAux3

/-!
# Adding a combination of units to a function that a one-parameter subgroup moves linearly

Let `x` be a function on a group `G` that a one-parameter subgroup moves linearly, `x ↦ x + t g`,
and let `G' → G` be a surjective homomorphism with `G'` connected. The one-parameter subgroup lifts
to `G'`, and there it fixes every linear combination `ξ` of units. So it moves `x + ξ` linearly as
well, with the same `g`, and `x + ξ` is a prime function on `G'` as soon as `g` is prime there and
does not divide `x + ξ`. The latter is checked at one point: `ξ` is constant on the products of
values of one-parameter subgroups, so it suffices to find such a product in `G` where `g` vanishes
and `x` avoids a given value. Nothing here is special to `SLₙ`.
-/

namespace EValues

open TauCeti.Bialgebra

universe u v

/-- Let a locally nilpotent derivation move `F` linearly, `D F = G`, `D G = 0`. If `G` is prime and
does not divide `F`, then `F` is prime. -/
theorem prime_of_slice_of_not_dvd {k : Type u} [Field k] [CharZero k] {C : Type v} [CommRing C]
    [IsDomain C] [Algebra k C] (D : Derivation k C C) (hD : LocNilp D) {F G : C} (h1 : D F = G)
    (h2 : D G = 0) (hG : Prime G) (hGF : ¬ G ∣ F) : Prime F := by
  obtain ⟨θ, hF, -, hker⟩ := exists_flow_to_slice D hD h1 h2 hG.ne_zero
  have hdvd : ∀ x, θ x = 0 → F ∣ x := by
    intro x hx
    obtain ⟨n, hn⟩ := hker x hx
    induction n with
    | zero => simpa using hn
    | succ n ih =>
      refine ih ?_
      obtain ⟨y, hy⟩ := hn
      have h3 : G ∣ F * y := ⟨G ^ n * x, by rw [← hy, pow_succ']; ring⟩
      obtain ⟨z, rfl⟩ := (hG.dvd_or_dvd h3).resolve_left hGF
      refine ⟨z, mul_left_cancel₀ hG.ne_zero ?_⟩
      linear_combination hy
  refine ⟨fun h => hGF (h ▸ dvd_zero G), fun h => not_isUnit_zero (hF ▸ h.map θ), fun a b hab => ?_⟩
  have h0 : θ a * θ b = 0 := by
    obtain ⟨c, hc⟩ := hab
    rw [← map_mul, hc, map_mul, hF, zero_mul]
  exact (mul_eq_zero.mp h0).imp (hdvd a) (hdvd b)

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]

/-- A linear combination of units takes the same value at all products of values of one-parameter
subgroups. -/
theorem Reach.apply_unitSpan {C : Type u} [CommRing C] [IsDomain C] [HopfAlgebra k C] {K : Type v}
    [CommRing K] [Algebra k K] {y : C →ₐ[k] K} (hy : Reach k C K y) {ξ : C} (hξ : ξ ∈ unitSpan C) :
    y ξ = algebraMap k K (Bialgebra.counitAlgHom k C ξ) := by
  induction hy with
  | one => rfl
  | step x hx d hd c y hy ih =>
    have h0 : (⇑(leftInvariantDerivation d))^[1] ξ = 0 := unitSpan_le_invariants hξ d hd
    rw [hy ξ 1 h0]
    simp [ih]

variable {A C : Type u} [CommRing A] [CommRing C] [HopfAlgebra k A]
  [HopfAlgebra k C] [Algebra.FiniteType k C]

/-- A product of values of one-parameter subgroups lifts along a surjective homomorphism to a point
of the same kind. -/
theorem Reach.exists_lift {K : Type v} [CommRing K] [Algebra k K] (f : A →ₐc[k] C)
    (hf : Function.Injective f) {x : A →ₐ[k] K} (hx : Reach k A K x) :
    ∃ y : C →ₐ[k] K, Reach k C K y ∧ ∀ a, y (f a) = x a := by
  induction hx with
  | one => exact ⟨_, .one, fun a => by simp⟩
  | step x hx d hd c y hy ih =>
    obtain ⟨x', hr, hx'⟩ := ih
    obtain ⟨d', hd', hdd⟩ := exists_locNilp_lift f hf d hd
    have hit (n : ℕ) (a : A) : (leftInvariantDerivation d')^[n] (f a) =
        f ((leftInvariantDerivation d)^[n] a) := by
      induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hdd]
    obtain ⟨y', hy'⟩ := hd'.exists_isFlow x' c
    refine ⟨y', .step x' hr d' hd' c y' hy', fun a => ?_⟩
    obtain ⟨N, hN⟩ := hd a
    rw [hy a N hN, hy' (f a) N (by rw [hit, hN, map_zero])]
    exact Finset.sum_congr rfl fun n _ => by rw [hit, hx']

/-- Let a one-parameter subgroup of `G` move `x` linearly, `x ↦ x + t g`. Suppose that `g` is prime
on `G'`, and that among the products of values of one-parameter subgroups of `G` there are points
where `g` vanishes and `x` avoids any given value. Then `x + ξ` is prime on `G'` for every linear
combination `ξ` of units of `O(G')`. -/
theorem prime_map_add_of_linear_flow [IsDomain C] (f : A →ₐc[k] C) (hf : Function.Injective f)
    (d : Derivation k A (CounitAlgebra k A k)) (hd : LocNilp (leftInvariantDerivation d)) {x g : A}
    (h1 : leftInvariantDerivation d x = g) (h2 : leftInvariantDerivation d g = 0)
    (hg : Prime (f g)) (hpt : ∀ c : k, ∃ y : A →ₐ[k] k, Reach k A k y ∧ y g = 0 ∧ y x ≠ c)
    {ξ : C} (hξ : ξ ∈ unitSpan C) : Prime (f x + ξ) := by
  obtain ⟨d', hd', h⟩ := exists_locNilp_lift f hf d hd
  refine prime_of_slice_of_not_dvd _ hd' (G := f g) ?_ (by rw [h, h2, map_zero]) hg ?_
  · rw [map_add, h, h1, unitSpan_le_invariants hξ d' hd', add_zero]
  · rintro ⟨z, hz⟩
    obtain ⟨y, hy, hyg, hyx⟩ := hpt (-(Bialgebra.counitAlgHom k C ξ))
    obtain ⟨y', hy', hyy⟩ := hy.exists_lift f hf
    have h3 := congrArg y' hz
    rw [map_add, map_mul, hyy, hyy, hyg, zero_mul, hy'.apply_unitSpan hξ] at h3
    exact hyx (eq_neg_of_add_eq_zero_left h3)

/-- The same in a ring exhausted by coordinate rings of groups. The primality of `g` in all higher
levels is ensured by a second one-parameter subgroup, which moves `g` linearly. -/
theorem HopfTower.prime_incl_add_of_linear_flow {E : Type u} [CommRing E] [IsDomain E] [Algebra k E]
    (T : HopfTower k E) {i : T.ι} (e : A →ₐc[k] T.O i) (he : Function.Injective e)
    (d : Derivation k A (CounitAlgebra k A k)) (hd : LocNilp (leftInvariantDerivation d)) {x g : A}
    (h1 : leftInvariantDerivation d x = g) (h2 : leftInvariantDerivation d g = 0) (hg : Prime g)
    (d₁ : Derivation k A (CounitAlgebra k A k)) (hd₁ : LocNilp (leftInvariantDerivation d₁))
    (h3 : leftInvariantDerivation d₁ g ≠ 0)
    (h4 : leftInvariantDerivation d₁ (leftInvariantDerivation d₁ g) = 0)
    (hpt : ∀ c : k, ∃ y : A →ₐ[k] k, Reach k A k y ∧ y g = 0 ∧ y x ≠ c)
    {ξ : E} (hξ : ξ ∈ unitSpan E) : Prime (T.incl i (e x) + ξ) := by
  obtain ⟨j, hij, v, hv, rfl⟩ := T.exists_unitSpan_ge i hξ
  rw [← T.incl_trans hij, ← map_add]
  refine T.prime_incl fun l hjl => ?_
  have := T.isDomain l
  let f : A →ₐc[k] T.O l := (T.trans hjl).comp ((T.trans hij).comp e)
  have hf : Function.Injective f :=
    (T.trans_injective hjl).comp ((T.trans_injective hij).comp he)
  have := prime_map_add_of_linear_flow f hf d hd h1 h2
    (prime_map_of_linear_flow f hf d₁ hd₁ hg h3 h4) hpt
    (unitSpan_map (T.trans hjl : T.O j →+* T.O l) hv)
  rw [map_add]
  exact this

end EValues
