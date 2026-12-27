import EValues.Tower.FactorisationAux4

/-!
# A non-toric element has finitely many divisors
-/

namespace EValues.HopfTower

universe u

variable {k : Type u} [Field k] {E : Type u} [CommRing E] [Algebra k E] (T : HopfTower k E)

attribute [local instance] HopfTower.isDomain HopfTower.isNoetherianRing
  HopfTower.level_isIntegrallyClosed

variable [CharZero k] [IsDomain E]

/-- `m` is the vector of the orders of `a` along the prime divisors of `y`, read at some level. -/
def IsVector {i : T.ι} (y : T.O i) (a : E) (m : T.divs le_rfl y → ℕ) : Prop :=
  ∃ (j : T.ι) (h : i ≤ j) (a' : T.O j), T.incl j a' = a ∧
    ∀ (Q : Ideal (T.O j)) [Q.IsPrime] (P : T.divs le_rfl y), Q.height = 1 →
      Q.comap (T.tr h) = P → ordAt Q a' = m P

omit [CharZero k] [IsDomain E] in
theorem mem_divs_self {i : T.ι} {y : T.O i} {P : Ideal (T.O i)} :
    P ∈ T.divs le_rfl y ↔ P.IsPrime ∧ P.height = 1 ∧ y ∈ P := by
  have : T.tr (le_refl i) y = y := T.incl_injective i (T.incl_tr _ y)
  rw [divs, Set.mem_ofPred_eq, this]

/-- A divisor of an element of a stable level has a vector of orders, bounded by that of the
element. -/
theorem exists_isVector {i : T.ι} {y : T.O i} (hy : y ≠ 0) (hst : T.Stable y) {a : E}
    (ha : a ∣ T.incl i y) :
    ∃ m : T.divs le_rfl y → ℕ, T.IsVector y a m ∧
      ∀ P : T.divs le_rfl y, haveI := P.2.1; (m P : ℕ∞) ≤ ordAt P.1 y := by
  obtain ⟨j, h, a', rfl⟩ := T.exists_ge i a
  rw [← T.incl_tr h] at ha
  have hd : a' ∣ T.tr h y := T.dvd_of_incl_dvd ha
  have hy' := T.tr_ne_zero h hy
  have ha0 : a' ≠ 0 := by
    rintro rfl
    exact hy' (zero_dvd_iff.mp hd)
  have key : ∀ P : T.divs le_rfl y, ∃ n : ℕ, (haveI := P.2.1; (n : ℕ∞) ≤ ordAt P.1 y) ∧
      ∀ (Q : Ideal (T.O j)) [Q.IsPrime], Q.height = 1 → Q.comap (T.tr h) = P →
        ordAt Q a' = n := by
    rintro ⟨P, hP⟩
    have hPp := hP.1
    obtain ⟨Q, hQ, hQP⟩ := T.surjOn_divs le_rfl h y hP
    have hQp := hQ.1
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (mt (ordAt_eq_top hQ.2.1).mp ha0)
    refine ⟨n, ?_, ?_⟩
    · rw [hn, ← ordAt_map (T.tr_faithfullyFlat h) (T.tr_isRadical h) hQ.2.1 hQP
        (ne_bot_of_height_one hP.2.1) y]
      exact le_ordAt_of_dvd hQ.2.1 hd
    · intro Q' hQ'p hQ'1 hQ'P
      have hQ' : Q' ∈ T.divs h y := by
        refine ⟨hQ'p, hQ'1, ?_⟩
        have hyP : y ∈ Q'.comap (T.tr h) := hQ'P ▸ (T.mem_divs_self.mp hP).2.2
        exact hyP
      have : Q' = Q := hst j h hQ' hQ (hQ'P.trans hQP.symm)
      subst this
      exact hn.symm
  choose m hm1 hm2 using key
  exact ⟨m, ⟨j, h, a', rfl, fun Q _ P h1 hP => hm2 P Q h1 hP⟩, hm1⟩

/-- Of two divisors of `y` with the same vector of orders, the first divides the second. -/
theorem dvd_of_isVector {i : T.ι} {y : T.O i} (hy : y ≠ 0) {a b : E}
    (ha : a ∣ T.incl i y) {m : T.divs le_rfl y → ℕ}
    (hva : T.IsVector y a m) (hvb : T.IsVector y b m) : a ∣ b := by
  obtain ⟨j, h, a', rfl, ha'⟩ := hva
  obtain ⟨j', h', b', rfl, hb'⟩ := hvb
  obtain ⟨l, hl, hl'⟩ := T.directed j j'
  rw [← T.incl_tr h] at ha
  have hd : a' ∣ T.tr h y := T.dvd_of_incl_dvd ha
  have ha0 : a' ≠ 0 := by
    rintro rfl
    exact T.tr_ne_zero h hy (zero_dvd_iff.mp hd)
  rw [← T.incl_tr hl a', ← T.incl_tr hl' b']
  refine map_dvd (T.incl l) (dvd_of_ordAt_le (T.tr_ne_zero hl ha0) fun Q hQ h1 => ?_)
  by_cases haQ : T.tr hl a' ∈ Q
  · have hyQ : T.tr (h.trans hl) y ∈ Q := by
      rw [← T.tr_tr h hl]
      exact Ideal.mem_of_dvd Q (map_dvd (T.tr hl) hd) haQ
    have hQd : Q ∈ T.divs (h.trans hl) y := ⟨hQ, h1, hyQ⟩
    have hQj : Q.comap (T.tr hl) ∈ T.divs h y := T.comap_mem_divs h hl hy hQd
    have hQj' : Q.comap (T.tr hl') ∈ T.divs h' y := T.comap_mem_divs h' hl' hy hQd
    have hP : Q.comap (T.tr (h.trans hl)) ∈ T.divs le_rfl y :=
      T.comap_mem_divs le_rfl (h.trans hl) hy hQd
    have hpj := hQj.1
    have hpj' := hQj'.1
    rw [ordAt_map (T.tr_faithfullyFlat hl) (T.tr_isRadical hl) h1 rfl
        (ne_bot_of_height_one hQj.2.1),
      ordAt_map (T.tr_faithfullyFlat hl') (T.tr_isRadical hl') h1 rfl
        (ne_bot_of_height_one hQj'.2.1),
      ha' _ ⟨_, hP⟩ hQj.2.1 (T.comap_tr h hl Q), hb' _ ⟨_, hP⟩ hQj'.2.1 (T.comap_tr h' hl' Q)]
  · rw [(ordAt_eq_zero h1).mpr haQ]
    exact zero_le

/-- An element of a stable level has finitely many divisors in `E`, up to units. -/
theorem finite_divisors_of_stable {i : T.ι} {y : T.O i} (hy : y ≠ 0) (hst : T.Stable y) :
    {a : Associates E | a ∣ Associates.mk (T.incl i y)}.Finite := by
  classical
  have : Finite (T.divs le_rfl y) := (T.finite_divs le_rfl hy).to_subtype
  have := Fintype.ofFinite (T.divs le_rfl y)
  have hb : ∀ P : T.divs le_rfl y, ∃ n : ℕ, haveI := P.2.1; ordAt P.1 y = n := by
    intro P
    have := P.2.1
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (mt (ordAt_eq_top P.2.2.1).mp hy)
    exact ⟨n, hn.symm⟩
  choose n hn using hb
  have hv : ∀ a : Associates E, ∃ m : T.divs le_rfl y → ℕ, a ∣ Associates.mk (T.incl i y) →
      ∃ b : E, Associates.mk b = a ∧ b ∣ T.incl i y ∧ T.IsVector y b m ∧ m ≤ n := by
    intro a
    obtain ⟨b, rfl⟩ := Associates.mk_surjective a
    by_cases hb : b ∣ T.incl i y
    · obtain ⟨m, hm, hle⟩ := T.exists_isVector hy hst hb
      refine ⟨m, fun _ => ⟨b, rfl, hb, hm, fun P => ?_⟩⟩
      have := hle P
      rw [hn P] at this
      exact_mod_cast this
    · exact ⟨0, fun h => absurd (Associates.mk_dvd_mk.mp h) hb⟩
  choose g hg using hv
  refine Set.Finite.of_finite_image (f := g) ((Set.finite_Iic n).subset ?_) ?_
  · rintro _ ⟨a, ha, rfl⟩
    obtain ⟨-, -, -, -, h⟩ := hg a ha
    exact h
  · intro a ha b hb hab
    obtain ⟨a', rfl, had, hav, -⟩ := hg a ha
    obtain ⟨b', rfl, hbd, hbv, -⟩ := hg b hb
    rw [hab] at hav
    exact Associates.mk_eq_mk_iff_associated.mpr
      (associated_of_dvd_dvd (T.dvd_of_isVector hy had hav hbv) (T.dvd_of_isVector hy hbd hbv hav))

end EValues.HopfTower
