import EValues.Tower.DivisorialProof
import EValues.Tower.Flat
import EValues.Tower.FactorisationAux5

/-!
# Theorems 1.2 and 1.3(a): factorisation in a ring exhausted by coordinate rings of groups
-/

namespace EValues.HopfTower

universe u

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {E : Type u} [CommRing E] [IsDomain E]
  [Algebra k E] (T : HopfTower k E)

include T

/-- Theorem 1.2(a), existence. -/
theorem exists_toric_mul_nonToric {ξ : E} (hξ : ξ ≠ 0) :
    ∃ θ ∈ unitSpan E, ∃ η, NonToric η ∧ ξ = θ * η := by
  obtain ⟨i, x, rfl⟩ := T.exhaust ξ
  have hx : x ≠ 0 := by
    rintro rfl
    exact hξ (map_zero _)
  obtain ⟨θ, hθ, η, hη, rfl⟩ := T.exists_toric_mul_level x hx
  exact ⟨T.incl i θ, unitSpan_map (T.incl i : T.O i →+* E) hθ, T.incl i η,
    (T.nonToric_incl_iff (right_ne_zero_of_mul hx)).mpr hη, map_mul _ _ _⟩

/-- Theorem 1.2(a), uniqueness. -/
theorem associated_of_mul_eq {θ θ' η η' : E} (hθ : θ ∈ unitSpan E) (hθ' : θ' ∈ unitSpan E)
    (h0 : θ ≠ 0) (hη : NonToric η) (hη' : NonToric η') (h : θ * η = θ' * η') :
    Associated θ θ' ∧ Associated η η' := by
  have h0' : θ' ≠ 0 := by
    rintro rfl
    rw [zero_mul] at h
    exact mul_ne_zero h0 hη.1 h
  have key : ∀ {θ θ' η η' : E}, θ ∈ unitSpan E → θ' ∈ unitSpan E → θ ≠ 0 → NonToric η →
      NonToric η' → θ * η = θ' * η' → θ ∣ θ' := by
    clear h h0' hθ hθ' h0 hη hη'
    intro θ θ' η η' hθ hθ' h0 hη hη' h
    obtain ⟨i, -, t, ht, rfl⟩ := T.exists_unitSpan_ge (Classical.arbitrary T.ι) hθ
    obtain ⟨j, hij, t', -, rfl⟩ := T.exists_unitSpan_ge i hθ'
    obtain ⟨l, hjl, e, rfl⟩ := T.exists_ge j η
    obtain ⟨m, hlm, e', rfl⟩ := T.exists_ge l η'
    have hne : t ≠ 0 := by
      rintro rfl
      exact h0 (map_zero _)
    have he' : e' ≠ 0 := by
      rintro rfl
      exact hη'.1 (map_zero _)
    have him := (hij.trans hjl).trans hlm
    have hd : T.tr him t ∣ T.tr (hjl.trans hlm) t' := by
      refine T.dvd_of_mul_eq_level (η := T.tr hlm e) (η' := e')
        (unitSpan_map (T.tr him) ht) (T.tr_ne_zero him hne) ((T.nonToric_incl_iff he').mp hη') ?_
      apply T.incl_injective m
      rw [map_mul, map_mul, T.incl_tr, T.incl_tr, T.incl_tr, h]
    rw [← T.incl_tr him t, ← T.incl_tr (hjl.trans hlm) t']
    exact map_dvd (T.incl m) hd
  have h1 := associated_of_dvd_dvd (key hθ hθ' h0 hη hη' h) (key hθ' hθ h0' hη' hη h.symm)
  exact ⟨h1, Associated.of_mul_left (Associated.of_eq h) h1 h0⟩

/-- Theorem 1.2(b): products of non-toric elements are non-toric. -/
theorem nonToric_mul {η η' : E} (hη : NonToric η) (hη' : NonToric η') : NonToric (η * η') := by
  obtain ⟨i, x, rfl⟩ := T.exhaust η
  obtain ⟨j, hij, y, rfl⟩ := T.exists_ge i η'
  rw [← T.incl_tr hij] at hη ⊢
  have hx : T.tr hij x ≠ 0 := by
    intro h
    exact hη.1 (by rw [h, map_zero])
  have hy : y ≠ 0 := by
    rintro rfl
    exact hη'.1 (map_zero _)
  have := T.isDomain j
  rw [← map_mul, T.nonToric_incl_iff (mul_ne_zero hx hy)]
  intro P hP h1 ht hm
  rcases hP.mem_or_mem hm with h | h
  · exact (T.nonToric_incl_iff hx).mp hη P hP h1 ht h
  · exact (T.nonToric_incl_iff hy).mp hη' P hP h1 ht h

/-- Theorem 1.2(c): a non-toric element has finitely many divisors up to units. -/
theorem finite_divisors {η : E} (hη : NonToric η) :
    {a : Associates E | a ∣ Associates.mk η}.Finite := by
  obtain ⟨i, y, rfl, hy, hst⟩ := T.exists_stable_level hη
  exact T.finite_divisors_of_stable hy hst

/-- Theorem 1.2(c): the factorisations of a non-toric element have bounded length. -/
theorem exists_length_bound {η : E} (hη : NonToric η) :
    ∃ l : ℕ, ∀ s : Multiset E, (∀ a ∈ s, ¬ IsUnit a) → s.prod = η → s.card ≤ l := by
  have hfin := T.finite_divisors hη
  refine ⟨{a : Associates E | a ∣ Associates.mk η}.ncard, fun s hs hsη => ?_⟩
  subst hsη
  have h0 := hη.1
  clear hη
  induction s using Multiset.induction_on with
  | empty => simp
  | cons c s ih =>
    rw [Multiset.prod_cons] at h0 hfin ⊢
    have hle : {a : Associates E | a ∣ Associates.mk s.prod} ⊆
        {a : Associates E | a ∣ Associates.mk (c * s.prod)} := fun a ha =>
      dvd_trans (show a ∣ _ from ha) (Associates.mk_dvd_mk.mpr (dvd_mul_left _ _))
    have hlt : {a : Associates E | a ∣ Associates.mk s.prod} ⊂
        {a : Associates E | a ∣ Associates.mk (c * s.prod)} := by
      refine Set.ssubset_iff_of_subset hle |>.mpr
        ⟨Associates.mk (c * s.prod), dvd_refl (Associates.mk (c * s.prod)), fun h => ?_⟩
      have h1 : c * s.prod ∣ 1 * s.prod := by
        rw [one_mul]
        exact Associates.mk_dvd_mk.mp h
      exact hs c (Multiset.mem_cons_self c s)
        (isUnit_of_dvd_one ((mul_dvd_mul_iff_right (right_ne_zero_of_mul h0)).mp h1))
    have h2 := ih (fun a ha => hs a (Multiset.mem_cons_of_mem ha)) (hfin.subset hle)
      (right_ne_zero_of_mul h0)
    have h3 := Set.ncard_lt_ncard hlt hfin
    rw [Multiset.card_cons]
    lia

/-- Theorem 1.2(c): a non-toric element is a product of irreducible elements. -/
theorem exists_irreducible_factors {η : E} (hη : NonToric η) (hu : ¬ IsUnit η) :
    ∃ s : Multiset E, (∀ a ∈ s, Irreducible a) ∧ s.prod = η := by
  classical
  obtain ⟨l, hl⟩ := T.exists_length_bound hη
  let N : Set ℕ := {n | ∃ s : Multiset E, (∀ a ∈ s, ¬ IsUnit a) ∧ s.prod = η ∧ s.card = n}
  have hne : N.Nonempty := ⟨1, {η}, by simpa using hu, by simp, by simp⟩
  have hbd : BddAbove N := ⟨l, by rintro _ ⟨s, h1, h2, rfl⟩; exact hl s h1 h2⟩
  obtain ⟨s, h1, h2, h3⟩ := Nat.sSup_mem hne hbd
  refine ⟨s, fun a ha => ⟨h1 a ha, fun b c hbc => ?_⟩, h2⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem ha
  have h4 : (b ::ₘ c ::ₘ t).card ∈ N := by
    refine ⟨b ::ₘ c ::ₘ t, ?_, ?_, rfl⟩
    · intro x hx
      rcases Multiset.mem_cons.mp hx with rfl | hx
      · exact hcon.1
      · rcases Multiset.mem_cons.mp hx with rfl | hx
        · exact hcon.2
        · exact h1 x (Multiset.mem_cons_of_mem hx)
    · rw [Multiset.prod_cons, Multiset.prod_cons, ← mul_assoc, ← hbc, ← Multiset.prod_cons, h2]
  have h5 := le_csSup hbd h4
  rw [← h3] at h5
  simp at h5

/-- Theorem 1.3(a): an element is prime in `E` if and only if it is prime at all levels above some
level that contains it. -/
theorem prime_iff {η : E} :
    Prime η ↔ ∃ (i : T.ι) (y : T.O i), T.incl i y = η ∧
      ∀ (j : T.ι) (h : i ≤ j), Prime (T.trans h y) := by
  constructor
  · intro h
    obtain ⟨i, y, rfl⟩ := T.exhaust η
    refine ⟨i, y, rfl, fun j hij => ?_⟩
    rw [← T.incl_trans hij] at h
    refine ⟨fun h0 => h.ne_zero (by rw [h0, map_zero]), fun hu => h.not_isUnit (hu.map (T.incl j)),
      fun a b hab => ?_⟩
    have h1 := map_dvd (T.incl j) hab
    rw [map_mul] at h1
    exact (h.dvd_or_dvd h1).imp T.dvd_of_incl_dvd T.dvd_of_incl_dvd
  · rintro ⟨i, y, rfl, h⟩
    exact T.prime_incl h

end EValues.HopfTower
