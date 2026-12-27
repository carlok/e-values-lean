import EValues.Defs

/-!
# Rings exhausted by coordinate rings of algebraic groups

The structure `HopfTower k E` records the property of Theorem 1.1(a) of the paper for a
`k`-algebra `E`: it is the directed union of the coordinate rings of affine algebraic groups, along
comorphisms of surjective homomorphisms. When `E` is a domain, all these groups are connected.
-/

namespace EValues

universe u

/-- `E` is a directed union of coordinate rings `O i` of affine algebraic groups, the inclusions
being comorphisms of surjective homomorphisms of groups. -/
structure HopfTower (k : Type u) [Field k] (E : Type u) [CommRing E] [Algebra k E] where
  /-- The index set. -/
  ι : Type u
  [preorder : Preorder ι]
  directed : ∀ i j : ι, ∃ l, i ≤ l ∧ j ≤ l
  [nonempty : Nonempty ι]
  /-- The coordinate rings. -/
  O : ι → Type u
  [commRing : ∀ i, CommRing (O i)]
  [hopf : ∀ i, HopfAlgebra k (O i)]
  [finiteType : ∀ i, Algebra.FiniteType k (O i)]
  /-- The inclusions into `E`. -/
  incl : ∀ i, O i →ₐ[k] E
  incl_injective : ∀ i, Function.Injective (incl i)
  /-- The transition maps. -/
  trans : ∀ {i j}, i ≤ j → O i →ₐc[k] O j
  incl_trans : ∀ {i j} (h : i ≤ j) (x : O i), incl j (trans h x) = incl i x
  exhaust : ∀ x : E, ∃ i y, incl i y = x

attribute [instance] HopfTower.preorder HopfTower.nonempty HopfTower.commRing HopfTower.hopf
  HopfTower.finiteType

namespace HopfTower

variable {k : Type u} [Field k] {E : Type u} [CommRing E] [Algebra k E] (T : HopfTower k E)

theorem trans_injective {i j : T.ι} (h : i ≤ j) : Function.Injective (T.trans h) := by
  intro x y hxy
  apply T.incl_injective i
  rw [← T.incl_trans h, ← T.incl_trans h, hxy]

theorem isDomain [IsDomain E] (i : T.ι) : IsDomain (T.O i) :=
  (T.incl_injective i).isDomain (T.incl i).toRingHom

/-- An element of `E` lies in every sufficiently large level. -/
theorem exists_ge (i : T.ι) (x : E) : ∃ j, i ≤ j ∧ ∃ y, T.incl j y = x := by
  obtain ⟨l, y, rfl⟩ := T.exhaust x
  obtain ⟨j, hij, hlj⟩ := T.directed i l
  exact ⟨j, hij, T.trans hlj y, T.incl_trans hlj y⟩

/-- Finitely many elements of `E` lie in one level above a given one. -/
theorem exists_ge_finset (i : T.ι) (s : Finset E) :
    ∃ j, i ≤ j ∧ ∀ x ∈ s, ∃ y, T.incl j y = x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨i, le_rfl, by simp⟩
  | insert a s _ ih =>
    obtain ⟨j, hij, hj⟩ := ih
    obtain ⟨l, hjl, y, hy⟩ := T.exists_ge j a
    refine ⟨l, hij.trans hjl, fun x hx => ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ⟨y, hy⟩
    · obtain ⟨z, rfl⟩ := hj x hx
      exact ⟨T.trans hjl z, T.incl_trans hjl z⟩

/-- An element that is prime at all levels above a given one is prime in `E`. -/
theorem prime_incl {i : T.ι} {x : T.O i} (h : ∀ j (hij : i ≤ j), Prime (T.trans hij x)) :
    Prime (T.incl i x) := by
  have h0 := h i le_rfl
  refine ⟨fun h1 => ?_, fun h1 => ?_, fun a b hab => ?_⟩
  · apply h0.ne_zero
    apply T.incl_injective i
    rw [T.incl_trans, h1, map_zero]
  · obtain ⟨v, hv⟩ := h1.exists_right_inv
    obtain ⟨j, hij, w, rfl⟩ := T.exists_ge i v
    refine (h j hij).not_isUnit (IsUnit.of_mul_eq_one w (T.incl_injective j ?_))
    rw [map_mul, T.incl_trans, hv, map_one]
  · obtain ⟨c, hc⟩ := hab
    classical
    obtain ⟨j, hij, hj⟩ := T.exists_ge_finset i {a, b, c}
    obtain ⟨a', rfl⟩ := hj a (by simp)
    obtain ⟨b', rfl⟩ := hj b (by simp)
    obtain ⟨c', rfl⟩ := hj c (by simp)
    have hd : T.trans hij x ∣ a' * b' := by
      refine ⟨c', T.incl_injective j ?_⟩
      rw [map_mul, map_mul, T.incl_trans, hc]
    rcases (h j hij).dvd_or_dvd hd with ⟨e, he⟩ | ⟨e, he⟩
    · left; exact ⟨T.incl j e, by rw [he, map_mul, T.incl_trans]⟩
    · right; exact ⟨T.incl j e, by rw [he, map_mul, T.incl_trans]⟩

end HopfTower

end EValues
