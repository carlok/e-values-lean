import EValues.Group.Slice

/-!
# Primes from locally nilpotent derivations and a symplectic form

If a locally nilpotent derivation `D` moves `F` linearly, `D F = G`, `D G = 0`, then `F` is prime as
soon as `F` and `G` are coprime in the sense that `F ∣ G x` implies `F ∣ x`. Coprimality can be
tested with other derivations: if `D F = H`, `D H = 0` and `D G = 0`, then `F` and `G` are coprime
after inverting `H`.

The combination of the two shows that all non-zero functions `L w` are prime, for a linear map `L`
from a symplectic space to functions on which the transvections and the short root elements act, if
the functions `L w` have no common zero. This is applied to the linear forms in the entries of one
column of the generic matrix of `Sp₂ₘ`.
-/

namespace EValues

universe u v

/-- If `D F = G`, `D G = 0`, `G ≠ 0` and `G` is a non-zero-divisor modulo `F`, then `F` is prime. -/
theorem prime_of_slice_of_coprime {k : Type u} [Field k] [CharZero k] {C : Type v} [CommRing C]
    [IsDomain C] [Algebra k C] (D : Derivation k C C) (hD : LocNilp D) {F G : C} (h1 : D F = G)
    (h2 : D G = 0) (hG : G ≠ 0) (hco : ∀ x, F ∣ G * x → F ∣ x) : Prime F := by
  obtain ⟨θ, hF, -, hker⟩ := exists_flow_to_slice D hD h1 h2 hG
  have hdvd : ∀ x, θ x = 0 → F ∣ x := by
    intro x hx
    obtain ⟨n, hn⟩ := hker x hx
    induction n with
    | zero => simpa using hn
    | succ n ih => exact ih (hco _ (by rwa [pow_succ', mul_assoc] at hn))
  refine ⟨fun h => hG (by rw [← h1, h, map_zero]), fun h => not_isUnit_zero (hF ▸ h.map θ),
    fun a b hab => ?_⟩
  have h0 : θ a * θ b = 0 := by
    obtain ⟨c, hc⟩ := hab
    rw [← map_mul, hc, map_mul, hF, zero_mul]
  exact (mul_eq_zero.mp h0).imp (hdvd a) (hdvd b)

/-- If `D F = H`, `D H = 0`, `D G = 0`, then `G` divides `b` after multiplication by a power of `H`
as soon as it divides `F b`. -/
theorem exists_dvd_pow_mul {k : Type u} [Field k] [CharZero k] {C : Type v} [CommRing C]
    [Algebra k C] (D : Derivation k C C) (hD : LocNilp D) {F G H : C} (h1 : D F = H)
    (h2 : D H = 0) (h3 : D G = 0) {a b : C} (h : F * b = G * a) : ∃ n : ℕ, G ∣ H ^ n * b := by
  have hF (n : ℕ) : (⇑D)^[n + 1] (F * b) =
      F * (⇑D)^[n + 1] b + ((n + 1 : ℕ) : k) • (H * (⇑D)^[n] b) := by
    induction n with
    | zero => simp [h1, mul_comm]
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, map_add, D.leibniz, Derivation.map_smul, D.leibniz, h1,
        h2, smul_zero, add_zero, ← Function.iterate_succ_apply' (⇑D),
        ← Function.iterate_succ_apply' (⇑D) n b]
      simp only [smul_eq_mul]
      rw [mul_comm ((⇑D)^[n + 1] b) H]
      push_cast
      simp only [add_smul, one_smul]
      ring
  have hG (n : ℕ) : (⇑D)^[n] (G * a) = G * (⇑D)^[n] a := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, D.leibniz, h3, smul_zero, add_zero, smul_eq_mul,
        ← Function.iterate_succ_apply' (⇑D)]
  have key (n : ℕ) : G ∣ F * (⇑D)^[n + 1] b + ((n + 1 : ℕ) : k) • (H * (⇑D)^[n] b) :=
    ⟨(⇑D)^[n + 1] a, by rw [← hF, h, hG]⟩
  obtain ⟨N, hN⟩ := hD b
  have main (i : ℕ) : ∀ n, n + i = N → G ∣ H ^ i * (⇑D)^[n] b := by
    induction i with
    | zero =>
      intro n hn
      rw [add_zero] at hn
      subst hn
      rw [hN, mul_zero]
      exact dvd_zero G
    | succ i ih =>
      intro n hn
      have h5 := ih (n + 1) (by omega)
      have h6 : G ∣ ((n + 1 : ℕ) : k) • (H ^ (i + 1) * (⇑D)^[n] b) := by
        have h7 := dvd_sub ((key n).mul_left (H ^ i)) (h5.mul_left F)
        convert h7 using 1
        rw [mul_add, mul_smul_comm, pow_succ, mul_assoc]
        generalize ((n + 1 : ℕ) : k) • (H ^ i * (H * (⇑D)^[n] b)) = t
        ring
      obtain ⟨q, hq⟩ := h6
      refine ⟨((n + 1 : ℕ) : k)⁻¹ • q, ?_⟩
      rw [mul_smul_comm, ← hq, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr n.succ_ne_zero),
        one_smul]
  exact ⟨N, main N 0 (zero_add N)⟩

/-- Let `V` be a space with a non-degenerate alternating form `ω` and `L` a linear map from `V` to a
domain `C`, whose values have no common zero. Suppose that for `ω y z = 0` the nilpotent
transformation `u ↦ ω u y • z + ω u z • y` of `V` is induced by a locally nilpotent derivation of
`C`. Then the non-zero values of `L` are prime. -/
theorem prime_of_alternating {k : Type u} [Field k] [CharZero k] {C : Type v} [CommRing C]
    [IsDomain C] [Algebra k C] {V : Type*} [AddCommGroup V] [Module k V] (ω : V →ₗ[k] V →ₗ[k] k)
    (halt : ∀ v, ω v v = 0) (hnd : ∀ w, w ≠ 0 → ∃ y, ω w y ≠ 0) (L : V →ₗ[k] C)
    (hL : Ideal.span (Set.range L) = ⊤)
    (hder : ∀ y z, ω y z = 0 → ∃ D : Derivation k C C, LocNilp D ∧
      ∀ u, D (L u) = ω u y • L z + ω u z • L y) {w : V} (hw : L w ≠ 0) : Prime (L w) := by
  have hskew (a b : V) : ω a b = - ω b a := by
    have h := halt (a + b)
    simp only [map_add, LinearMap.add_apply, halt] at h
    linear_combination h
  obtain ⟨y, hy⟩ : ∃ y, ω w y = 1 := by
    obtain ⟨y, hy⟩ := hnd w (fun h => hw (by rw [h, map_zero]))
    exact ⟨(ω w y)⁻¹ • y, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hy]⟩
  have hyw : ω y w = -1 := by rw [hskew, hy]
  have h2 : (2 : k) ≠ 0 := two_ne_zero
  -- the function `L y` is not zero
  have hy0 : L y ≠ 0 := by
    intro h0
    obtain ⟨D, -, hD⟩ := hder w w (halt w)
    have h3 := hD y
    rw [h0, map_zero, hyw, ← add_smul] at h3
    refine (smul_ne_zero ?_ hw) h3.symm
    norm_num
  -- `L w` and `L y` are coprime
  have hco (a b : C) (h : L w * b = L y * a) : L y ∣ b := by
    let I : Ideal C := (Ideal.span {L y}).colon {b}
    have hI (r : C) : r ∈ I ↔ L y ∣ r * b := by
      rw [Submodule.mem_colon_singleton, smul_eq_mul, Ideal.mem_span_singleton]
    have h1 : (1 : C) ∈ I.radical := by
      have hle : Ideal.span (Set.range L) ≤ I.radical := by
        rw [Ideal.span_le]
        rintro _ ⟨u, rfl⟩
        have hwI : L w ∈ I.radical := Ideal.le_radical ((hI _).2 ⟨a, h⟩)
        have hyI : L y ∈ I.radical := Ideal.le_radical ((hI _).2 ⟨b, rfl⟩)
        let z := u + ω y u • w - ω w u • y
        have hyz : ω y z = 0 := by simp [z, halt, hyw]
        have hwz : ω w z = 0 := by simp [z, halt, hy]
        have hzI : L z ∈ I.radical := by
          obtain ⟨D, hDn, hD⟩ := hder y z hyz
          obtain ⟨n, hn⟩ := exists_dvd_pow_mul D hDn (F := L w) (G := L y) (H := L z)
            (by rw [hD, hy, hwz, one_smul, zero_smul, add_zero])
            (by rw [hD, halt, hskew, hyz, neg_zero, zero_smul, zero_smul, add_zero])
            (by rw [hD, halt, hyz, zero_smul, zero_smul, add_zero]) h
          exact ⟨n, (hI _).2 hn⟩
        have hu : L u = L z - ω y u • L w + ω w u • L y := by
          simp only [z, map_sub, map_add, map_smul]
          abel
        rw [SetLike.mem_coe, hu]
        exact add_mem (sub_mem hzI (Submodule.smul_of_tower_mem _ _ hwI))
          (Submodule.smul_of_tower_mem _ _ hyI)
      rw [hL] at hle
      exact hle trivial
    obtain ⟨n, hn⟩ := h1
    simpa [hI] using hn
  obtain ⟨D, hDn, hD⟩ := hder y y (halt y)
  refine prime_of_slice_of_coprime D hDn (F := L w) (G := (2 : k) • L y) ?_ ?_
    (smul_ne_zero h2 hy0) ?_
  · rw [hD, hy, ← add_smul]
    norm_num
  · rw [D.map_smul, hD, halt, zero_smul, add_zero, smul_zero]
  · rintro x ⟨b, hb⟩
    obtain ⟨b', rfl⟩ := hco ((2 : k) • x) b (by rw [← hb, smul_mul_assoc, mul_smul_comm])
    have h3 : (2 : k) • x = L w * b' := by
      refine mul_left_cancel₀ hy0 ?_
      rw [mul_smul_comm, ← smul_mul_assoc, hb]
      ring
    refine ⟨(2 : k)⁻¹ • b', ?_⟩
    rw [mul_smul_comm, ← h3, smul_smul, inv_mul_cancel₀ h2, one_smul]

end EValues
