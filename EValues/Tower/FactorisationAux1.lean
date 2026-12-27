import Mathlib
import TauCeti.RingTheory.SerreCondition.Normal

/-!
# Orders at the primes of height one of a noetherian normal domain
-/

namespace EValues

open IsLocalRing

universe u

variable {R : Type u} [CommRing R]

/-- The order of vanishing at a prime ideal. -/
noncomputable def ordAt (P : Ideal R) [P.IsPrime] (x : R) : ℕ∞ :=
  Ring.ord (Localization.AtPrime P) (algebraMap R (Localization.AtPrime P) x)

section Domain

variable [IsDomain R]

theorem eq_of_height_one {P Q : Ideal R} [P.IsPrime] [Q.IsPrime] (hP : P.height = 1) (h : Q ≤ P)
    (hQ : Q ≠ ⊥) : Q = P := by
  by_contra hne
  have hlt : Q < P := lt_of_le_of_ne h hne
  have h1 : Q.height < 1 := by
    have h2 : P.height ≤ ((1 : ℕ) : ℕ∞) := by rw [hP]; norm_num
    simpa using Ideal.height_le_iff.mp h2 Q ‹_› hlt
  rw [Order.lt_one_iff, Ideal.height_eq_zero_iff, IsDomain.minimalPrimes_eq_singleton_bot]
    at h1
  exact hQ h1

theorem height_one_of {P : Ideal R} [P.IsPrime] (h0 : P ≠ ⊥)
    (h : ∀ Q : Ideal R, Q.IsPrime → Q < P → Q = ⊥) : P.height = 1 := by
  apply le_antisymm
  · have : P.height ≤ ((1 : ℕ) : ℕ∞) := by
      rw [Ideal.height_le_iff]
      intro q hq hlt
      rw [h q hq hlt, Ideal.height_bot]
      norm_num
    simpa using this
  · rw [Order.one_le_iff_ne_zero, Ne, Ideal.height_eq_zero_iff,
      IsDomain.minimalPrimes_eq_singleton_bot]
    exact h0

theorem ne_bot_of_height_one {P : Ideal R} [P.IsPrime] (hP : P.height = 1) : P ≠ ⊥ := by
  rintro rfl
  rw [Ideal.height_bot] at hP
  exact zero_ne_one hP

omit [IsDomain R] in
theorem ne_bot_of_mem {P : Ideal R} {x : R} (hx : x ≠ 0) (h : x ∈ P) : P ≠ ⊥ := by
  rintro rfl
  exact hx (by simpa using h)

/-- Only finitely many primes of height one contain a given non-zero element. -/
theorem finite_height_one [IsNoetherianRing R] {x : R} (hx : x ≠ 0) :
    {P : Ideal R | P.IsPrime ∧ P.height = 1 ∧ x ∈ P}.Finite := by
  refine (Ideal.span {x}).finite_minimalPrimes_of_isNoetherianRing.subset ?_
  rintro P ⟨hP, h1, hxP⟩
  have hle : Ideal.span {x} ≤ P := (Ideal.span_singleton_le_iff_mem _).mpr hxP
  obtain ⟨Q, hQ, hQP⟩ := Ideal.exists_minimalPrimes_le hle
  have := hQ.1.1
  have hxQ : x ∈ Q := hQ.1.2 (Ideal.mem_span_singleton_self x)
  rwa [← eq_of_height_one h1 hQP (ne_bot_of_mem hx hxQ)]

/-- A non-zero non-unit lies in a prime of height one. -/
theorem exists_height_one [IsNoetherianRing R] {x : R} (hx : x ≠ 0) (hu : ¬ IsUnit x) :
    ∃ P : Ideal R, P.IsPrime ∧ P.height = 1 ∧ x ∈ P := by
  have hne : Ideal.span {x} ≠ ⊤ := by rwa [Ne, Ideal.span_singleton_eq_top]
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hne
  obtain ⟨P, hP, -⟩ := Ideal.exists_minimalPrimes_le (J := M) hle
  have hp := hP.1.1
  have hxP : x ∈ P := hP.1.2 (Ideal.mem_span_singleton_self x)
  refine ⟨P, hp, le_antisymm (Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ _ hP) ?_,
    hxP⟩
  rw [Order.one_le_iff_ne_zero, Ne, Ideal.height_eq_zero_iff,
    IsDomain.minimalPrimes_eq_singleton_bot]
  exact ne_bot_of_mem hx hxP

end Domain

section Normal

variable [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R] {P : Ideal R} [P.IsPrime]

theorem isDVR (hP : P.height = 1) : IsDiscreteValuationRing (Localization.AtPrime P) := by
  have : IsIntegrallyClosed (Localization.AtPrime P) :=
    isIntegrallyClosed_of_isLocalization _ P.primeCompl P.primeCompl_le_nonZeroDivisors
  exact IsDiscreteValuationRing.of_ringKrullDim_eq_one (by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height P, hP, WithBot.coe_one])

theorem ordAt_eq (hP : P.height = 1) (x : R) :
    ordAt P x = @IsDiscreteValuationRing.addVal (Localization.AtPrime P) _ _ (isDVR hP)
      (algebraMap R (Localization.AtPrime P) x) := by
  have := isDVR hP
  exact Ring.ord_eq_addVal _

theorem ordAt_mul (hP : P.height = 1) (x y : R) : ordAt P (x * y) = ordAt P x + ordAt P y := by
  have := isDVR hP
  rw [ordAt_eq hP, ordAt_eq hP, ordAt_eq hP, map_mul, IsDiscreteValuationRing.addVal_mul]

theorem ordAt_pow (hP : P.height = 1) (x : R) (n : ℕ) : ordAt P (x ^ n) = n • ordAt P x := by
  have := isDVR hP
  rw [ordAt_eq hP, ordAt_eq hP, map_pow, IsDiscreteValuationRing.addVal_pow]

theorem ordAt_eq_top (hP : P.height = 1) {x : R} : ordAt P x = ⊤ ↔ x = 0 := by
  have := isDVR hP
  rw [ordAt_eq hP, IsDiscreteValuationRing.addVal_eq_top_iff]
  exact map_eq_zero_iff _ (IsLocalization.injective _ P.primeCompl_le_nonZeroDivisors)

theorem ordAt_eq_zero (hP : P.height = 1) {x : R} : ordAt P x = 0 ↔ x ∉ P := by
  have := isDVR hP
  rw [ordAt_eq hP, IsDiscreteValuationRing.addVal_eq_zero_iff]
  exact IsLocalization.AtPrime.isUnit_to_map_iff _ P x

theorem ordAt_le_iff (hP : P.height = 1) {x y : R} :
    ordAt P x ≤ ordAt P y ↔ ∃ s ∉ P, x ∣ s * y := by
  have := isDVR hP
  rw [ordAt_eq hP, ordAt_eq hP, IsDiscreteValuationRing.addVal_le_iff_dvd]
  rw [← Ideal.mem_span_singleton, ← Set.image_singleton, ← Ideal.map_span,
    IsLocalization.algebraMap_mem_map_algebraMap_iff P.primeCompl]
  simp only [Ideal.mem_span_singleton]
  rfl

/-- In a noetherian normal domain divisibility is detected by the orders at the primes of height
one. -/
theorem dvd_of_ordAt_le {x y : R} (hx : x ≠ 0)
    (h : ∀ (P : Ideal R) [P.IsPrime], P.height = 1 → ordAt P x ≤ ordAt P y) : x ∣ y := by
  have hS : Module.SatisfiesSerreS 2 R R :=
    TauCeti.satisfiesSerreS_two_of_forall_isIntegrallyClosed
      (TauCeti.forall_isDomain_and_isIntegrallyClosed_of_isIntegrallyClosed R)
  rw [← Ideal.mem_span_singleton]
  refine hS.mem_span_singleton_of_forall_height_eq_one (mem_nonZeroDivisors_of_ne_zero hx)
    fun P hP hP1 => ?_
  obtain ⟨s, hs, hd⟩ := (ordAt_le_iff hP1).mp (h P hP1)
  exact ⟨s, hs, Ideal.mem_span_singleton.mpr hd⟩

variable (P) in
/-- There is an element of order one. -/
theorem exists_uniformizer (hP : P.height = 1) :
    ∃ π ∈ P, π ≠ 0 ∧ ordAt P π = 1 := by
  have := isDVR hP
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (Localization.AtPrime P)
  obtain ⟨⟨a, s⟩, has⟩ := IsLocalization.surj P.primeCompl ϖ
  have hs : IsUnit (algebraMap R (Localization.AtPrime P) s) := IsLocalization.map_units _ s
  have h1 : ordAt P a = 1 := by
    rw [ordAt_eq hP, ← has, IsDiscreteValuationRing.addVal_mul,
      IsDiscreteValuationRing.addVal_uniformizer hϖ,
      IsDiscreteValuationRing.addVal_eq_zero_iff.mpr hs, add_zero]
  refine ⟨a, ?_, ?_, h1⟩
  · by_contra h
    rw [(ordAt_eq_zero hP).mpr h] at h1
    exact zero_ne_one h1
  · intro h
    rw [(ordAt_eq_top hP).mpr h] at h1
    exact ENat.top_ne_one h1

theorem one_le_ordAt (hP : P.height = 1) {x : R} (hx : x ∈ P) : 1 ≤ ordAt P x := by
  rw [Order.one_le_iff_ne_zero, Ne, ordAt_eq_zero hP]
  exact fun h => h hx

theorem le_ordAt_of_dvd (hP : P.height = 1) {x y : R} (h : x ∣ y) : ordAt P x ≤ ordAt P y :=
  (ordAt_le_iff hP).mpr ⟨1, (Ideal.ne_top_iff_one P).mp ‹P.IsPrime›.ne_top, by simpa using h⟩

end Normal

end EValues
