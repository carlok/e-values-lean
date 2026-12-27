import EValues.Tower.FactorisationAux3

/-!
# Stable levels and the divisors of a non-toric element
-/

namespace EValues.HopfTower

universe u

variable {k : Type u} [Field k] {E : Type u} [CommRing E] [Algebra k E] (T : HopfTower k E)

attribute [local instance] HopfTower.isDomain HopfTower.isNoetherianRing
  HopfTower.level_isIntegrallyClosed

/-- The primes of height one of the level `j` that contain `y`, an element of the level `i`. -/
def divs {i j : T.ι} (h : i ≤ j) (y : T.O i) : Set (Ideal (T.O j)) :=
  {Q | Q.IsPrime ∧ Q.height = 1 ∧ T.tr h y ∈ Q}

/-- The prime divisors of `y` do not split above the level `i`. -/
def Stable {i : T.ι} (y : T.O i) : Prop :=
  ∀ (j : T.ι) (h : i ≤ j), Set.InjOn (Ideal.comap (T.tr h)) (T.divs h y)

variable [CharZero k] [IsDomain E]

omit [CharZero k] in
theorem finite_divs {i j : T.ι} (h : i ≤ j) {y : T.O i} (hy : y ≠ 0) : (T.divs h y).Finite :=
  finite_height_one (T.tr_ne_zero h hy)

omit [CharZero k] in
theorem comap_mem_divs {i j l : T.ι} (h : i ≤ j) (h' : j ≤ l) {y : T.O i} (hy : y ≠ 0)
    {Q : Ideal (T.O l)} (hQ : Q ∈ T.divs (h.trans h') y) : Q.comap (T.tr h') ∈ T.divs h y := by
  obtain ⟨hQ, h1, hyQ⟩ := hQ
  rw [← T.tr_tr h h'] at hyQ
  have hm : T.tr h y ∈ Q.comap (T.tr h') := hyQ
  exact ⟨hQ.comap _, height_comap (T.tr_faithfullyFlat h') h1 (ne_bot_of_mem (T.tr_ne_zero h hy) hm),
    hm⟩

theorem surjOn_divs {i j l : T.ι} (h : i ≤ j) (h' : j ≤ l) (y : T.O i) :
    Set.SurjOn (Ideal.comap (T.tr h')) (T.divs (h.trans h') y) (T.divs h y) := by
  rintro P ⟨hP, h1, hyP⟩
  have hff := T.tr_faithfullyFlat h'
  obtain ⟨Q0, hQ0⟩ := (RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.mp hff).2 ⟨P, hP⟩
  have hQ0' : Q0.asIdeal.comap (T.tr h') = P := congrArg PrimeSpectrum.asIdeal hQ0
  obtain ⟨Q, hQ, -⟩ := Ideal.exists_minimalPrimes_le (I := P.map (T.tr h')) (J := Q0.asIdeal)
    (Ideal.map_le_iff_le_comap.mpr hQ0'.ge)
  have hc := comap_of_minimal hff hQ
  refine ⟨Q, ⟨hQ.1.1, height_of_minimal hff h1 hQ, ?_⟩, hc⟩
  rw [← T.tr_tr h h', ← Ideal.mem_comap, hc]
  exact hyP

variable [IsAlgClosed k]

/-- The number of prime divisors of an element without toric divisors is bounded. -/
theorem exists_ncard_divs_le {i : T.ι} {y : T.O i} (hy : y ≠ 0) (hn : NoToricDiv y) :
    ∃ N : ℕ, ∀ (j : T.ι) (h : i ≤ j), (T.divs h y).ncard ≤ N := by
  classical
  have hfin : {P : Ideal (T.O i) | P.IsPrime ∧ P.height = 1 ∧ y ∈ P}.Finite := finite_height_one hy
  have hb : ∀ P : Ideal (T.O i), ∃ N : ℕ, P ∈ hfin.toFinset → ∀ (j : T.ι) (h : i ≤ j),
      (P.map (T.tr h)).minimalPrimes.encard ≤ N := by
    intro P
    by_cases hP : P ∈ hfin.toFinset
    · obtain ⟨hp, h1, hyP⟩ := hfin.mem_toFinset.mp hP
      obtain ⟨N, hN⟩ := T.divisorial.bound i P hp h1 fun ht => hn P hp h1 ht hyP
      exact ⟨N, fun _ => hN⟩
    · exact ⟨0, fun h => absurd h hP⟩
  choose N hN using hb
  refine ⟨∑ P ∈ hfin.toFinset, N P, fun j h => ?_⟩
  have hf : ∀ P : Ideal (T.O i), (P.map (T.tr h)).minimalPrimes.Finite := fun P =>
    Ideal.finite_minimalPrimes_of_isNoetherianRing _ _
  have hsub : T.divs h y ⊆ ↑(hfin.toFinset.biUnion fun P => (hf P).toFinset) := by
    intro Q hQ
    have hQ' := hQ
    obtain ⟨hp, h1, hyQ⟩ := hQ
    have hyc : y ∈ Q.comap (T.tr h) := hyQ
    have h0 := ne_bot_of_mem hy hyc
    simp only [Finset.coe_biUnion, Set.Finite.coe_toFinset, Set.mem_iUnion]
    exact ⟨Q.comap (T.tr h), ⟨hp.comap _, height_comap (T.tr_faithfullyFlat h) h1 h0, hyc⟩,
      mem_minimalPrimes_map (T.tr_injective h) h1 h0⟩
  calc (T.divs h y).ncard ≤ (hfin.toFinset.biUnion fun P => (hf P).toFinset).card := by
        rw [← Set.ncard_coe_finset]
        exact Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ ≤ ∑ P ∈ hfin.toFinset, (hf P).toFinset.card := Finset.card_biUnion_le
    _ ≤ ∑ P ∈ hfin.toFinset, N P := by
        refine Finset.sum_le_sum fun P hP => ?_
        have := hN P hP j h
        rw [(hf P).encard_eq_coe_toFinset_card] at this
        exact_mod_cast this

/-- Above every level there is a stable one. -/
theorem exists_stable {i : T.ι} {y : T.O i} (hy : y ≠ 0) (hn : NoToricDiv y) :
    ∃ (j : T.ι) (h : i ≤ j), T.Stable (T.tr h y) := by
  obtain ⟨N, hN⟩ := T.exists_ncard_divs_le hy hn
  let s : Set ℕ := {n | ∃ (j : T.ι) (h : i ≤ j), (T.divs h y).ncard = n}
  have hs : s.Nonempty := ⟨_, i, le_rfl, rfl⟩
  have hbd : BddAbove s := ⟨N, by rintro _ ⟨j, h, rfl⟩; exact hN j h⟩
  obtain ⟨j, h, hj⟩ := Nat.sSup_mem hs hbd
  refine ⟨j, h, fun l h' => ?_⟩
  have heq : T.divs h' (T.tr h y) = T.divs (h.trans h') y := by
    ext Q
    simp only [divs, tr_tr]
  rw [heq]
  have hle : (T.divs (h.trans h') y).ncard ≤ (T.divs h y).ncard := by
    rw [hj]
    exact le_csSup hbd ⟨l, h.trans h', rfl⟩
  intro Q hQ Q' hQ' hQQ
  exact Set.inj_on_of_surj_on_of_ncard_le (fun Q _ => Ideal.comap (T.tr h') Q)
    (fun Q hQ => T.comap_mem_divs h h' hy hQ)
    (fun P hP => by
      obtain ⟨Q, hQ, rfl⟩ := T.surjOn_divs h h' y hP
      exact ⟨Q, hQ, rfl⟩) hle hQ hQ' hQQ (T.finite_divs _ hy)

/-- A non-toric element of `E` comes from a stable level. -/
theorem exists_stable_level {η : E} (hη : NonToric η) :
    ∃ (i : T.ι) (y : T.O i), T.incl i y = η ∧ y ≠ 0 ∧ T.Stable y := by
  obtain ⟨i, y, rfl⟩ := T.exhaust η
  have hy : y ≠ 0 := by
    rintro rfl
    exact hη.1 (map_zero _)
  obtain ⟨j, h, hst⟩ := T.exists_stable hy ((T.nonToric_incl_iff hy).mp hη)
  exact ⟨j, T.tr h y, T.incl_tr h y, T.tr_ne_zero h hy, hst⟩

end EValues.HopfTower
