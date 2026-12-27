import EValues.Tower.FactorisationAux1

/-!
# Primes of height one along a faithfully flat map with reduced fibres
-/

namespace EValues

universe u

variable {R S : Type u} [CommRing R] [CommRing S] {f : R →+* S}

theorem exists_lt_of_flat (hf : f.FaithfullyFlat) {P : Ideal R} {Q : Ideal S} [P.IsPrime]
    [Q.IsPrime] (h : P < Q.comap f) : ∃ Q' : Ideal S, Q'.IsPrime ∧ Q' < Q ∧ Q'.comap f = P := by
  algebraize [f]
  have : Q.LiesOver (Q.comap f) := ⟨rfl⟩
  obtain ⟨Q', hlt, hp, ho⟩ := Ideal.exists_ideal_lt_liesOver_of_lt (R := R) Q h
  exact ⟨Q', hp, hlt, ho.over.symm⟩

theorem exists_mul_of_minimal {I : Ideal S} (hI : I.IsRadical) {Q : Ideal S}
    (hQ : Q ∈ I.minimalPrimes) {x : S} (hx : x ∈ Q) : ∃ s ∉ Q, s * x ∈ I := by
  have := hQ.1.1
  by_contra hcon
  push Not at hcon
  -- the multiplicative set of the elements `s * x ^ n`
  let M : Submonoid S :=
    { carrier := {y | ∃ s ∉ Q, ∃ n : ℕ, y = s * x ^ n}
      one_mem' := ⟨1, (Ideal.ne_top_iff_one Q).mp hQ.1.1.ne_top, 0, by simp⟩
      mul_mem' := by
        rintro _ _ ⟨s, hs, n, rfl⟩ ⟨t, ht, m, rfl⟩
        exact ⟨s * t, fun h => (hQ.1.1.mem_or_mem h).elim hs ht, n + m, by ring⟩ }
  have hd : Disjoint (I : Set S) (M : Set S) := by
    rw [Set.disjoint_left]
    rintro _ hy ⟨s, hs, n, rfl⟩
    refine hcon s hs (hI ⟨n + 1, ?_⟩)
    have : (s * x) ^ (n + 1) = s ^ n * x * (s * x ^ n) := by ring
    rw [this]
    exact I.mul_mem_left _ hy
  obtain ⟨Q', hQ', hle, hdis⟩ := Ideal.exists_le_prime_disjoint I M hd
  have hsub : Q' ≤ Q := by
    intro y hy
    by_contra hyQ
    exact Set.disjoint_left.mp hdis hy ⟨y, hyQ, 0, by simp⟩
  have hxQ' : x ∈ Q' := hQ.2 ⟨hQ', hle⟩ hsub hx
  exact Set.disjoint_left.mp hdis hxQ' ⟨1, (Ideal.ne_top_iff_one Q).mp hQ.1.1.ne_top, 1, by simp⟩

variable [IsDomain R] [IsDomain S]

/-- The trace of a prime of height one is zero or has height one. -/
theorem height_comap (hf : f.FaithfullyFlat) {Q : Ideal S} [Q.IsPrime] (hQ : Q.height = 1)
    (h0 : Q.comap f ≠ ⊥) : (Q.comap f).height = 1 := by
  refine height_one_of h0 fun P hP hlt => ?_
  obtain ⟨Q', hQ', hlt', rfl⟩ := exists_lt_of_flat hf hlt
  have : Q' = ⊥ := by
    by_contra hne
    exact hlt'.ne (eq_of_height_one hQ hlt'.le hne)
  rw [this]
  exact (RingHom.injective_iff_ker_eq_bot f).mp hf.injective

omit [IsDomain R] in
/-- A prime of height one is minimal over the extension of its trace. -/
theorem mem_minimalPrimes_map {Q : Ideal S} [Q.IsPrime] (hf : Function.Injective f)
    (hQ : Q.height = 1) (h0 : Q.comap f ≠ ⊥) : Q ∈ ((Q.comap f).map f).minimalPrimes := by
  refine ⟨⟨‹_›, Ideal.map_comap_le⟩, fun Q' hQ' hle => ?_⟩
  have := hQ'.1
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
  have hxQ' : f x ∈ Q' := hQ'.2 (Ideal.mem_map_of_mem f hx)
  exact (eq_of_height_one hQ hle
    (ne_bot_of_mem ((map_ne_zero_iff f hf).mpr hx0) hxQ')).ge

omit [IsDomain R] [IsDomain S] in
theorem comap_of_minimal (hf : f.FaithfullyFlat) {P : Ideal R} [P.IsPrime] {Q : Ideal S}
    (hQ : Q ∈ (P.map f).minimalPrimes) : Q.comap f = P := by
  have := hQ.1.1
  have hle : P ≤ Q.comap f := Ideal.map_le_iff_le_comap.mp hQ.1.2
  by_contra hne
  obtain ⟨Q', hQ', hlt, h⟩ := exists_lt_of_flat hf (lt_of_le_of_ne hle (Ne.symm hne))
  exact hlt.not_ge (hQ.2 ⟨hQ', Ideal.map_le_iff_le_comap.mpr h.ge⟩ hlt.le)

variable [IsNoetherianRing R] [IsIntegrallyClosed R] [IsNoetherianRing S]

/-- The minimal primes over the extension of a prime of height one have height one. -/
theorem height_of_minimal (hf : f.FaithfullyFlat) {P : Ideal R} [P.IsPrime] (hP : P.height = 1)
    {Q : Ideal S} (hQ : Q ∈ (P.map f).minimalPrimes) : Q.height = 1 := by
  have := hQ.1.1
  have hc := comap_of_minimal hf hQ
  obtain ⟨π, hπ, hπ0, h1⟩ := exists_uniformizer P hP
  have hfπ : f π ≠ 0 := (map_ne_zero_iff f hf.injective).mpr hπ0
  have hQπ : f π ∈ Q := by rw [← Ideal.mem_comap, hc]; exact hπ
  have hmin : Q ∈ (Ideal.span {f π}).minimalPrimes := by
    refine ⟨⟨‹_›, (Ideal.span_singleton_le_iff_mem _).mpr hQπ⟩, fun Q' hQ' hle => ?_⟩
    have hQ'p := hQ'.1
    refine hQ.2 ⟨hQ'.1, Ideal.map_le_iff_le_comap.mpr fun z hz => ?_⟩ hle
    obtain ⟨s, hs, hd⟩ := (ordAt_le_iff hP).mp (h1.trans_le (one_le_ordAt hP hz))
    have h2 : f s * f z ∈ Q' := by
      rw [← map_mul]
      exact Ideal.mem_of_dvd _ (map_dvd f hd) (hQ'.2 (Ideal.mem_span_singleton_self _))
    refine (hQ'p.mem_or_mem h2).resolve_left fun h3 => hs ?_
    rw [← hc]
    exact hle h3
  refine le_antisymm (Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ _ hmin) ?_
  rw [Order.one_le_iff_ne_zero, Ne, Ideal.height_eq_zero_iff,
    IsDomain.minimalPrimes_eq_singleton_bot]
  exact ne_bot_of_mem hfπ hQπ

/-- The order at a prime of height one restricts to the order at its trace. -/
theorem ordAt_map [IsIntegrallyClosed S] (hf : f.FaithfullyFlat)
    (hr : ∀ I : Ideal R, I.IsRadical → (I.map f).IsRadical)
    {P : Ideal R} [P.IsPrime] {Q : Ideal S} [Q.IsPrime] (hQ : Q.height = 1)
    (hc : Q.comap f = P) (h0 : P ≠ ⊥) (x : R) : ordAt Q (f x) = ordAt P x := by
  subst hc
  have hP : (Q.comap f).height = 1 := height_comap hf hQ h0
  have hmin := mem_minimalPrimes_map hf.injective hQ h0
  obtain ⟨π, hπ, hπ0, h1⟩ := exists_uniformizer _ hP
  obtain ⟨ρ, hρ, hρ0, h2⟩ := exists_uniformizer Q hQ
  -- the uniformizer stays a uniformizer
  have h3 : ordAt Q (f π) = 1 := by
    refine le_antisymm ?_ (one_le_ordAt hQ hπ)
    obtain ⟨s, hs, hsρ⟩ := exists_mul_of_minimal (hr _ (Ideal.IsPrime.isRadical ‹_›)) hmin hρ
    have key : ∀ z ∈ (Q.comap f).map f, ordAt Q (f π) ≤ ordAt Q z := by
      intro z hz
      let J : Ideal S :=
        { carrier := {z | ∃ t ∉ Q, f π ∣ t * z}
          zero_mem' := ⟨1, (Ideal.ne_top_iff_one Q).mp ‹Q.IsPrime›.ne_top, by simp⟩
          add_mem' := by
            rintro a b ⟨s, hs, hd⟩ ⟨t, ht, he⟩
            refine ⟨s * t, fun h => (‹Q.IsPrime›.mem_or_mem h).elim hs ht, ?_⟩
            have : s * t * (a + b) = t * (s * a) + s * (t * b) := by ring
            rw [this]
            exact dvd_add (hd.mul_left _) (he.mul_left _)
          smul_mem' := by
            rintro c a ⟨s, hs, hd⟩
            refine ⟨s, hs, ?_⟩
            have : s * (c • a) = c * (s * a) := by rw [smul_eq_mul]; ring
            rw [this]
            exact hd.mul_left _ }
      have hle : (Q.comap f).map f ≤ J := by
        refine Ideal.map_le_iff_le_comap.mpr fun y hy => ?_
        obtain ⟨t, ht, hd⟩ := (ordAt_le_iff hP).mp (h1.trans_le (one_le_ordAt hP hy))
        exact ⟨f t, ht, by rw [← map_mul]; exact map_dvd f hd⟩
      exact (ordAt_le_iff hQ).mpr (hle hz)
    have h4 := key _ hsρ
    rwa [ordAt_mul hQ, (ordAt_eq_zero hQ).mpr hs, zero_add, h2] at h4
  by_cases hx : x = 0
  · rw [hx, map_zero, (ordAt_eq_top hQ).mpr rfl, (ordAt_eq_top hP).mpr rfl]
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (mt (ordAt_eq_top hP).mp hx)
  have h5 : ordAt (Q.comap f) (π ^ n) = ordAt (Q.comap f) x := by
    rw [ordAt_pow hP, h1, ← hn]; simp
  have mono : ∀ a b : R, ordAt (Q.comap f) a ≤ ordAt (Q.comap f) b →
      ordAt Q (f a) ≤ ordAt Q (f b) := by
    intro a b hab
    obtain ⟨s, hs, hd⟩ := (ordAt_le_iff hP).mp hab
    exact (ordAt_le_iff hQ).mpr ⟨f s, hs, by rw [← map_mul]; exact map_dvd f hd⟩
  rw [le_antisymm (mono _ _ h5.ge) (mono _ _ h5.le), map_pow, ordAt_pow hQ, h3, ← hn]
  simp

end EValues
