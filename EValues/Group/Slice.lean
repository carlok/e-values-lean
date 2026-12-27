import EValues.Defs
import TauCeti.RingTheory.Derivation.TaylorExp
import TauCeti.RingTheory.RingHom.Flat

/-!
# A slice criterion for primes to stay prime

Let `φ : A → C` be a flat injective ring homomorphism into a domain, `D` a locally nilpotent
derivation of `C`, and `f` a prime element of `A` that `D` moves linearly: `D f = g` lies in `A`, is
non-zero, and `D g = 0`. Then `f` is a prime element of `C`. Indeed, following `D` for the time
`-f / g` is a ring homomorphism from `C` to its fraction field whose kernel consists of the elements
divisible by `f` after inverting `g`; and `g` is a non-zero-divisor modulo `f`, by flatness.
-/

namespace EValues

universe u v

/-- Let `φ : A → C` be flat, `f` a prime of `A` and `g` an element not divisible by `f`. Then `φ g`
is a non-zero-divisor modulo `φ f`. -/
theorem dvd_of_dvd_mul_of_flat {A C : Type*} [CommRing A] [CommRing C] (φ : A →+* C)
    (hflat : φ.Flat) {f g : A} (hf : Prime f) (hg : ¬ f ∣ g) {x : C} (h : φ f ∣ φ g * x) :
    φ f ∣ x := by
  obtain ⟨y, hy⟩ := h
  have h0 : ∑ i, φ (![g, -f] i) * ![x, y] i = 0 := by
    simp [Fin.sum_univ_two, hy]
  obtain ⟨k, c, z, hz, hc⟩ := hflat.exists_eq_sum_mul_of_sum_mul_eq_zero h0
  have hx := hz 0
  simp only [Matrix.cons_val_zero] at hx
  rw [hx]
  refine Finset.dvd_sum fun j _ => ?_
  have hj := hc j
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hj
  have hd : f ∣ g * c 0 j := ⟨c 1 j, by linear_combination hj⟩
  exact ((map_dvd φ ((hf.dvd_or_dvd hd).resolve_left hg)).mul_right _)

/-- Following a locally nilpotent derivation `D` with `D F = G`, `D G = 0`, `G ≠ 0` for the time
`-F / G` is a ring homomorphism to the fraction field that kills `F` and fixes `G`; an element of
its kernel is divisible by `F` after multiplication by a power of `G`. -/
theorem exists_flow_to_slice {k : Type u} [Field k] [CharZero k] {C : Type v} [CommRing C]
    [IsDomain C] [Algebra k C] (D : Derivation k C C) (hD : LocNilp D) {F G : C} (h1 : D F = G)
    (h2 : D G = 0) (hG : G ≠ 0) :
    ∃ θ : C →+* FractionRing C, θ F = 0 ∧ θ G = algebraMap C (FractionRing C) G ∧
      ∀ x, θ x = 0 → ∃ n : ℕ, F ∣ G ^ n * x := by
  let _ : Algebra ℚ C := Algebra.compHom C (algebraMap ℚ k)
  replace hD : ∀ a, ∃ n, (⇑D)^[n] a = 0 := hD
  let ι := algebraMap C (FractionRing C)
  have hι : Function.Injective ι := IsFractionRing.injective C (FractionRing C)
  have hG' : ι G ≠ 0 := fun h => hG (hι (by rw [h, map_zero]))
  let s : FractionRing C := -(ι F / ι G)
  have hs : ι G * s = -ι F := by simp only [s]; field_simp
  let θ : C →+* FractionRing C :=
    (Polynomial.eval₂RingHom ι s).comp (D.taylorExpPolynomial hD : C →+* Polynomial C)
  have hθ : ∀ (x : C) (N : ℕ), (⇑D)^[N] x = 0 →
      θ x = ∑ i ∈ Finset.range N, ι ((D.taylorExpPolynomial hD x).coeff i) * s ^ i := by
    intro x N hN
    change Polynomial.eval₂ ι s (D.taylorExpPolynomial hD x) = _
    rw [Polynomial.eval₂_eq_sum, Polynomial.sum_eq_of_subset _ (fun i => by rw [map_zero, zero_mul])
      (D.support_taylorExpPolynomial_subset_range hD hN)]
  refine ⟨θ, ?_, ?_, fun x hx => ?_⟩
  · rw [hθ F 2 (by simp [h1, h2])]
    simp [Finset.sum_range_succ, h1]
    linear_combination hs
  · rw [hθ G 1 (by simp [h2])]
    simp [ι]
  · obtain ⟨N, hN⟩ := hD x
    refine ⟨N, ?_⟩
    rcases N with _ | N
    · simp at hN; simp [hN]
    rw [hθ x _ hN, Finset.sum_range_succ'] at hx
    have h3 : ι G ^ (N + 1) * ι x = ι (F * ∑ i ∈ Finset.range N,
        (D.taylorExpPolynomial hD x).coeff (i + 1) * (-F) ^ i * G ^ (N - i)) := by
      have h4 : ι G ^ (N + 1) * ι x = - ∑ i ∈ Finset.range N, ι G ^ (N + 1) *
          (ι ((D.taylorExpPolynomial hD x).coeff (i + 1)) * s ^ (i + 1)) := by
        rw [← Finset.mul_sum]
        have h0 : (D.taylorExpPolynomial hD x).coeff 0 = x := by simp
        rw [h0, pow_zero, mul_one] at hx
        linear_combination ι G ^ (N + 1) * hx
      rw [h4, map_mul, map_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : N + 1 = (i + 1) + (N - i) := by
        have := Finset.mem_range.mp hi; omega
      have h5 : ι G ^ (N + 1) * s ^ (i + 1) = (-ι F) ^ (i + 1) * ι G ^ (N - i) := by
        rw [hi', pow_add, mul_right_comm, ← mul_pow, hs]
      simp only [map_mul, map_pow, map_neg]
      linear_combination (-ι ((D.taylorExpPolynomial hD x).coeff (i + 1))) * h5
    rw [← map_pow, ← map_mul] at h3
    exact ⟨_, hι h3⟩

theorem prime_map_of_slice {k : Type u} [Field k] [CharZero k] {A C : Type v} [CommRing A]
    [CommRing C] [IsDomain C] [Algebra k C] (φ : A →+* C) (hflat : φ.Flat)
    (hinj : Function.Injective φ) (D : Derivation k C C) (hD : LocNilp D) {f g : A} (hf : Prime f)
    (h1 : D (φ f) = φ g) (h2 : D (φ g) = 0) (hg : g ≠ 0) : Prime (φ f) := by
  have hG : φ g ≠ 0 := fun h => hg (hinj (by rw [h, map_zero]))
  obtain ⟨θ, hF, hθG, hker⟩ := exists_flow_to_slice D hD h1 h2 hG
  have hfg : ¬ f ∣ g := by
    rintro ⟨a, rfl⟩
    rw [map_mul, map_mul, hF, zero_mul] at hθG
    exact hG (IsFractionRing.injective C (FractionRing C) (by rw [map_mul, ← hθG, map_zero]))
  have hdvd : ∀ x, θ x = 0 → φ f ∣ x := by
    intro x hx
    obtain ⟨n, hn⟩ := hker x hx
    induction n with
    | zero => simpa using hn
    | succ n ih =>
      exact ih (dvd_of_dvd_mul_of_flat φ hflat hf hfg (by rwa [pow_succ', mul_assoc] at hn))
  refine ⟨fun h => hf.ne_zero (hinj (by rw [h, map_zero])), fun h => ?_, fun a b hab => ?_⟩
  · exact not_isUnit_zero (hF ▸ h.map θ)
  · have h0 : θ a * θ b = 0 := by
      obtain ⟨c, hc⟩ := hab
      rw [← map_mul, hc, map_mul, hF, zero_mul]
    exact (mul_eq_zero.mp h0).imp (hdvd a) (hdvd b)

end EValues

