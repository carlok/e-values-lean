import EValues.Tower.FactorisationAux2
import EValues.Tower.DivisorialProof
import EValues.Tower.Flat

/-!
# Toric divisors at the levels of a tower
-/

namespace EValues

universe u

theorem unitSpan_map {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) {x : R}
    (hx : x ∈ unitSpan R) : f x ∈ unitSpan S := by
  have : unitSpan R ≤ (unitSpan S).comap f :=
    Subring.closure_le.mpr fun y hy => Subring.subset_closure (IsUnit.map f hy)
  exact this hx

/-- No toric prime of height one contains the element. -/
def NoToricDiv {R : Type u} [CommRing R] (x : R) : Prop :=
  ∀ P : Ideal R, P.IsPrime → P.height = 1 → Toric P → x ∉ P

namespace HopfTower

variable {k : Type u} [Field k] {E : Type u} [CommRing E] [Algebra k E] (T : HopfTower k E)

theorem isNoetherianRing (i : T.ι) : IsNoetherianRing (T.O i) :=
  Algebra.FiniteType.isNoetherianRing k _

theorem level_isIntegrallyClosed [CharZero k] [IsDomain E] (i : T.ι) :
    IsIntegrallyClosed (T.O i) :=
  have := T.isDomain i
  isIntegrallyClosed_of_hopf (k := k)

attribute [local instance] HopfTower.isDomain HopfTower.isNoetherianRing
  HopfTower.level_isIntegrallyClosed

/-- The transition map as a ring homomorphism. -/
abbrev tr {i j : T.ι} (h : i ≤ j) : T.O i →+* T.O j := (T.trans h : T.O i →+* T.O j)

theorem tr_apply {i j : T.ι} (h : i ≤ j) (x : T.O i) : T.tr h x = T.trans h x := rfl

theorem incl_tr {i j : T.ι} (h : i ≤ j) (x : T.O i) : T.incl j (T.tr h x) = T.incl i x :=
  T.incl_trans h x

theorem tr_injective {i j : T.ι} (h : i ≤ j) : Function.Injective (T.tr h) := T.trans_injective h

theorem tr_ne_zero {i j : T.ι} (h : i ≤ j) {x : T.O i} (hx : x ≠ 0) : T.tr h x ≠ 0 :=
  (map_ne_zero_iff _ (T.tr_injective h)).mpr hx

theorem tr_tr {i j l : T.ι} (h : i ≤ j) (h' : j ≤ l) (x : T.O i) :
    T.tr h' (T.tr h x) = T.tr (h.trans h') x := by
  apply T.incl_injective l
  rw [incl_tr, incl_tr, incl_tr]

theorem comap_tr {i j l : T.ι} (h : i ≤ j) (h' : j ≤ l) (Q : Ideal (T.O l)) :
    (Q.comap (T.tr h')).comap (T.tr h) = Q.comap (T.tr (h.trans h')) := by
  ext x
  rw [Ideal.mem_comap, Ideal.mem_comap, Ideal.mem_comap, tr_tr]

theorem tr_faithfullyFlat {i j : T.ι} (h : i ≤ j) : (T.tr h).FaithfullyFlat :=
  faithfullyFlat_of_injective (T.trans h) (T.trans_injective h)

theorem tr_isRadical [CharZero k] {i j : T.ι} (h : i ≤ j) (I : Ideal (T.O i)) (hI : I.IsRadical) :
    (I.map (T.tr h)).IsRadical :=
  isRadical_map (T.trans h) (T.trans_injective h) hI

/-- A linear combination of units of `E` is one at some level. -/
theorem exists_unitSpan_ge (i : T.ι) {u : E} (hu : u ∈ unitSpan E) :
    ∃ j, i ≤ j ∧ ∃ v ∈ unitSpan (T.O j), T.incl j v = u := by
  have two : ∀ x y : E, (∃ j, i ≤ j ∧ ∃ v ∈ unitSpan (T.O j), T.incl j v = x) →
      (∃ j, i ≤ j ∧ ∃ v ∈ unitSpan (T.O j), T.incl j v = y) →
      ∃ j, i ≤ j ∧ ∃ v ∈ unitSpan (T.O j), ∃ w ∈ unitSpan (T.O j),
        T.incl j v = x ∧ T.incl j w = y := by
    rintro _ _ ⟨j, hj, v, hv, rfl⟩ ⟨j', -, w, hw, rfl⟩
    obtain ⟨l, h, h'⟩ := T.directed j j'
    exact ⟨l, hj.trans h, _, unitSpan_map (T.tr h) hv, _, unitSpan_map (T.tr h') hw,
      T.incl_tr h v, T.incl_tr h' w⟩
  refine Subring.closure_induction ?_ ?_ ?_ ?_ ?_ ?_ hu
  · intro x hx
    obtain ⟨j, hij, y, rfl⟩ := T.exists_ge i x
    exact ⟨j, hij, y, Subring.subset_closure (T.isUnit_of_isUnit_incl hx), rfl⟩
  · exact ⟨i, le_rfl, 0, zero_mem _, map_zero _⟩
  · exact ⟨i, le_rfl, 1, one_mem _, map_one _⟩
  · intro x y _ _ hx hy
    obtain ⟨j, hj, v, hv, w, hw, rfl, rfl⟩ := two x y hx hy
    exact ⟨j, hj, v + w, add_mem hv hw, map_add _ _ _⟩
  · rintro _ _ ⟨j, hj, v, hv, rfl⟩
    exact ⟨j, hj, -v, neg_mem hv, map_neg _ _⟩
  · intro x y _ _ hx hy
    obtain ⟨j, hj, v, hv, w, hw, rfl, rfl⟩ := two x y hx hy
    exact ⟨j, hj, v * w, mul_mem hv hw, map_mul _ _ _⟩

variable [IsAlgClosed k] [CharZero k] [IsDomain E]

/-- An element of a level is non-toric in `E` iff no toric prime divisor of the level contains
it. -/
theorem nonToric_incl_iff {i : T.ι} {x : T.O i} (hx : x ≠ 0) :
    NonToric (T.incl i x) ↔ NoToricDiv x := by
  constructor
  · rintro ⟨-, h⟩ P hP h1 ht hxP
    obtain ⟨u, hu, rfl⟩ := T.divisorial.toric_gen i P hP h1 ht
    have hd : u ∣ x := Ideal.mem_span_singleton.mp hxP
    have := T.isUnit_of_isUnit_incl
      (h (T.incl i u) (unitSpan_map (T.incl i : T.O i →+* E) hu) (map_dvd (T.incl i) hd))
    exact hP.ne_top (Ideal.span_singleton_eq_top.mpr this)
  · intro h
    refine ⟨(map_ne_zero_iff _ (T.incl_injective i)).mpr hx, fun u hu hd => ?_⟩
    obtain ⟨j, hij, v, hv, rfl⟩ := T.exists_unitSpan_ge i hu
    rw [← T.incl_tr hij] at hd
    have hd' : v ∣ T.tr hij x := T.dvd_of_incl_dvd hd
    have hx' := T.tr_ne_zero hij hx
    have hv0 : v ≠ 0 := by
      rintro rfl
      exact hx' (zero_dvd_iff.mp hd')
    by_contra hun
    have hun' : ¬ IsUnit v := fun h => hun (h.map (T.incl j))
    obtain ⟨Q, hQ, hQ1, hvQ⟩ := exists_height_one hv0 hun'
    have hxQ : x ∈ Q.comap (T.tr hij) := Ideal.mem_comap.mpr (Ideal.mem_of_dvd Q hd' hvQ)
    have h1 := height_comap (T.tr_faithfullyFlat hij) hQ1 (ne_bot_of_mem hx hxQ)
    exact h _ (hQ.comap _) h1 (T.divisorial.toric_down hij Q hQ hQ1 ⟨v, hv, hv0, hvQ⟩ h1) hxQ

/-- Every non-zero element of a level is the product of a linear combination of units and an
element without toric divisors. -/
theorem exists_toric_mul_level {i : T.ι} (x : T.O i) :
    x ≠ 0 → ∃ θ ∈ unitSpan (T.O i), ∃ η, NoToricDiv η ∧ x = θ * η := by
  refine WellFounded.induction (wellFounded_dvdNotUnit (α := T.O i))
    (C := fun x => x ≠ 0 → ∃ θ ∈ unitSpan (T.O i), ∃ η, NoToricDiv η ∧ x = θ * η) x ?_
  intro x ih hx
  by_cases h : NoToricDiv x
  · exact ⟨1, one_mem _, x, h, (one_mul x).symm⟩
  · unfold NoToricDiv at h
    push Not at h
    obtain ⟨P, hP, h1, ht, hxP⟩ := h
    obtain ⟨u, hu, rfl⟩ := T.divisorial.toric_gen i P hP h1 ht
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.mp hxP
    have hy : y ≠ 0 := right_ne_zero_of_mul hx
    have hun : ¬ IsUnit u := fun h => hP.ne_top (Ideal.span_singleton_eq_top.mpr h)
    obtain ⟨θ, hθ, η, hη, rfl⟩ := ih y ⟨hy, u, hun, mul_comm _ _⟩ hy
    exact ⟨u * θ, mul_mem hu hθ, η, hη, (mul_assoc _ _ _).symm⟩

omit [IsAlgClosed k] in
/-- If `θ η = θ' η'` at a level, with toric `θ` and `η'` without toric divisors, then `θ` divides
`θ'`. -/
theorem dvd_of_mul_eq_level {i : T.ι} {θ θ' η η' : T.O i} (hθ : θ ∈ unitSpan (T.O i)) (h0 : θ ≠ 0)
    (hη' : NoToricDiv η') (h : θ * η = θ' * η') : θ ∣ θ' := by
  refine dvd_of_ordAt_le h0 fun P hP h1 => ?_
  by_cases hθP : θ ∈ P
  · have h2 : η' ∉ P := hη' P hP h1 ⟨θ, hθ, h0, hθP⟩
    calc ordAt P θ ≤ ordAt P (θ * η) := le_ordAt_of_dvd h1 (dvd_mul_right _ _)
      _ = ordAt P θ' := by rw [h, ordAt_mul h1, (ordAt_eq_zero h1).mpr h2, add_zero]
  · rw [(ordAt_eq_zero h1).mpr hθP]
    exact zero_le

end HopfTower

end EValues
