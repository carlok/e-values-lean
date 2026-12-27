import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Tactic

open Polynomial

namespace EValues.Bessel

variable {k : Type*} [Field k]

/-- Coefficients of `θ p = X p'`. -/
lemma coeff_theta (p : k[X]) (n : ℕ) : (X * derivative p).coeff n = n * p.coeff n := by
  cases n with
  | zero => simp
  | succ n => rw [coeff_X_mul, coeff_derivative]; push_cast; ring

lemma natDegree_theta_le (p : k[X]) : (X * derivative p).natDegree ≤ p.natDegree := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro n hn
  rw [coeff_theta, coeff_eq_zero_of_natDegree_lt hn, mul_zero]

/-- The form of the coefficient `c` of the linear equation: `c = s X^N` with `s² = -γ`. -/
lemma eq_monomial_of_degree {N : ℕ} (hN : 0 < N) [CharZero k] {γ : k} (hγ : γ ≠ 0) {c : k[X]}
    (h0 : c.eval 0 = 0) (hf : (c ^ 2 + C γ * X ^ (2 * N)).natDegree ≤ c.natDegree) :
    ∃ s : k, s ≠ 0 ∧ s ^ 2 + γ = 0 ∧ c = C s * X ^ N := by
  have hsq : ∀ m, c.natDegree ≤ m → (c ^ 2).coeff (2 * m) = c.coeff m ^ 2 := fun m hm => by
    exact coeff_pow_of_natDegree_le hm
  have hdN : c.natDegree = N := by
    rcases lt_trichotomy c.natDegree N with h | h | h
    · exfalso
      have h1 := coeff_eq_zero_of_natDegree_lt (n := 2 * N) (lt_of_le_of_lt hf (by omega))
      rw [coeff_add, hsq N h.le, coeff_eq_zero_of_natDegree_lt h, coeff_C_mul, coeff_X_pow] at h1
      simp at h1
      exact hγ h1
    · exact h
    · exfalso
      have h1 := coeff_eq_zero_of_natDegree_lt (n := 2 * c.natDegree)
        (lt_of_le_of_lt hf (by omega))
      rw [coeff_add, hsq _ le_rfl, coeff_C_mul, coeff_X_pow, ite_eq_right (by omega)] at h1
      have h2 : c.leadingCoeff = 0 := by simpa using h1
      rw [leadingCoeff_eq_zero] at h2
      rw [h2] at h; simp at h
  obtain ⟨s, hs⟩ : ∃ s, s = c.coeff N := ⟨_, rfl⟩
  have hs2 : s ^ 2 + γ = 0 := by
    have h1 := coeff_eq_zero_of_natDegree_lt (n := 2 * N) (lt_of_le_of_lt hf (by omega))
    rw [coeff_add, hsq N hdN.le, coeff_C_mul, coeff_X_pow_self, mul_one, ← hs] at h1
    exact h1
  have hs0 : s ≠ 0 := by
    rintro rfl; apply hγ; simpa using hs2
  refine ⟨s, hs0, hs2, ?_⟩
  have hfac : c ^ 2 + C γ * X ^ (2 * N) = (c - C s * X ^ N) * (c + C s * X ^ N) := by
    have : C γ = - C s ^ 2 := by
      rw [← C_pow, ← C_neg]; congr 1; linear_combination hs2
    rw [this]; ring
  have hplus : (c + C s * X ^ N).coeff N = 2 * s := by
    rw [coeff_add, coeff_C_mul, coeff_X_pow_self, ← hs]; ring
  have hplus0 : (c + C s * X ^ N).coeff N ≠ 0 := by
    rw [hplus]; exact mul_ne_zero two_ne_zero hs0
  by_contra hne
  have hr : c - C s * X ^ N ≠ 0 := sub_ne_zero.mpr hne
  have hq : c + C s * X ^ N ≠ 0 := by
    intro h; rw [h] at hplus0; simp at hplus0
  rw [hfac, natDegree_mul hr hq, hdN] at hf
  have h3 := le_natDegree_of_ne_zero hplus0
  have h4 : (c - C s * X ^ N).natDegree = 0 := by omega
  rw [natDegree_eq_zero] at h4
  obtain ⟨r, h4⟩ := h4
  have h5 := congrArg (eval 0) h4
  simp only [eval_C, eval_sub, h0, eval_mul, eval_pow, eval_X, zero_pow hN.ne', mul_zero,
    sub_zero] at h5
  rw [h5, C_0] at h4
  exact hr h4.symm

/-- The linear equation `θ²b + 2 c θb + (θc + c² + γ X^{2N}) b = 0` has no polynomial solution
`b ≠ 0` with `c(0) = 0`. -/
lemma no_solution_linear {N : ℕ} (hN : 0 < N) [CharZero k] {γ : k} (hγ : γ ≠ 0) {b c : k[X]}
    (hb : b ≠ 0) (h0 : c.eval 0 = 0)
    (h : X * derivative (X * derivative b) + 2 * c * (X * derivative b) +
      (X * derivative c + (c ^ 2 + C γ * X ^ (2 * N))) * b = 0) : False := by
  have hb1 := natDegree_theta_le b
  have hb2 := (natDegree_theta_le (X * derivative b)).trans hb1
  have hdeg : (X * derivative c + (c ^ 2 + C γ * X ^ (2 * N))).natDegree ≤ c.natDegree := by
    by_cases he : X * derivative c + (c ^ 2 + C γ * X ^ (2 * N)) = 0
    · rw [he]; simp
    have h1 : (X * derivative c + (c ^ 2 + C γ * X ^ (2 * N))) * b =
        -(X * derivative (X * derivative b) + C 2 * c * (X * derivative b)) := by
      rw [show (C 2 : k[X]) = 2 from rfl]
      linear_combination h
    have h2 := congrArg natDegree h1
    rw [natDegree_mul he hb, natDegree_neg] at h2
    have h3 : (X * derivative (X * derivative b) + C 2 * c * (X * derivative b)).natDegree ≤
        c.natDegree + b.natDegree := by
      refine natDegree_add_le_of_degree_le (by omega) ?_
      refine natDegree_mul_le.trans (add_le_add ?_ hb1)
      exact natDegree_C_mul_le _ _
    omega
  have hf : (c ^ 2 + C γ * X ^ (2 * N)).natDegree ≤ c.natDegree := by
    have h1 : c ^ 2 + C γ * X ^ (2 * N) =
        (X * derivative c + (c ^ 2 + C γ * X ^ (2 * N))) - X * derivative c := by ring
    rw [h1]
    exact (natDegree_sub_le _ _).trans (max_le hdeg (natDegree_theta_le c))
  obtain ⟨s, hs0, hs2, rfl⟩ := eq_monomial_of_degree hN hγ h0 hf
  have hz : (C s * X ^ N) ^ 2 + C γ * X ^ (2 * N) = 0 := by
    have : C γ = - C s ^ 2 := by
      rw [← C_pow, ← C_neg]; congr 1; linear_combination hs2
    rw [this]; ring
  have hth : X * derivative (C s * X ^ N) = C (N * s) * X ^ N := by
    ext n
    rw [coeff_theta, coeff_C_mul, coeff_C_mul, coeff_X_pow]
    split_ifs with hn
    · rw [hn]; ring
    · simp
  rw [hz, hth, add_zero] at h
  have h1 := congrArg (fun p : k[X] => p.coeff (b.natDegree + N)) h
  have h2 : 2 * (C s * X ^ N) * (X * derivative b) = C (2 * s) * (X * derivative b * X ^ N) := by
    rw [C_mul, show (C 2 : k[X]) = 2 from rfl]; ring
  have h3 : C (N * s) * X ^ N * b = C (N * s) * (b * X ^ N) := by ring
  simp only [h2, h3, coeff_add, coeff_C_mul, coeff_mul_X_pow, coeff_theta, coeff_zero] at h1
  rw [coeff_eq_zero_of_natDegree_lt (show b.natDegree < b.natDegree + N by omega)] at h1
  have h4 : s * b.leadingCoeff * ((2 * b.natDegree + N : ℕ) : k) = 0 := by
    rw [leadingCoeff]; push_cast; linear_combination h1
  have h5 : ((2 * b.natDegree + N : ℕ) : k) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact mul_ne_zero (mul_ne_zero hs0 (leadingCoeff_ne_zero.mpr hb)) h5 h4

/-- No coprime solution `a / b` of the Riccati equation over `k[X]`. -/
lemma no_solution_coprime {N : ℕ} (hN : 0 < N) [CharZero k] {β : k} (hβ : β ≠ 0) {a b : k[X]}
    (hb : b ≠ 0) (hab : IsCoprime a b)
    (h : X * derivative a * b - a * (X * derivative b) + C (N : k) * a ^ 2 +
      C β * X ^ (2 * N) * b ^ 2 = 0) : False := by
  have hN0 : (N : k) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  obtain ⟨c, hc⟩ : b ∣ C (N : k) * a - X * derivative b := by
    refine hab.symm.dvd_of_dvd_mul_left (y := a) (z := C (N : k) * a - X * derivative b) ?_
    exact ⟨-(X * derivative a + C β * X ^ (2 * N) * b), by linear_combination h⟩
  have ha0 : a.eval 0 = 0 := by
    have h1 := congrArg (eval 0) h
    simp only [eval_add, eval_sub, eval_mul, eval_X, zero_mul, mul_zero, eval_C, eval_pow,
      eval_zero, zero_pow (show 2 * N ≠ 0 by omega), sub_zero, zero_add, add_zero] at h1
    simpa [hN0] using h1
  have hb0 : b.eval 0 ≠ 0 := by
    intro hb0
    obtain ⟨u, v, huv⟩ := hab
    have h1 := congrArg (eval 0) huv
    simp [ha0, hb0] at h1
  have hc0 : c.eval 0 = 0 := by
    have h1 := congrArg (eval 0) hc
    simp only [eval_sub, eval_mul, eval_X, zero_mul, ha0, mul_zero, sub_zero] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_left hb0
  have hd := congrArg derivative hc
  simp only [derivative_sub, derivative_C_mul, derivative_mul (f := b)] at hd
  refine no_solution_linear hN (γ := N * β) (mul_ne_zero hN0 hβ) hb hc0 ?_
  refine mul_left_cancel₀ hb ?_
  rw [mul_zero, C_mul]
  linear_combination C (N : k) * h - X * b * hd + (- C (N : k) * a - b * c) * hc

/-- No solution `a / b` of the Riccati equation over `k[X]`. -/
lemma no_solution_ratio {N : ℕ} (hN : 0 < N) [CharZero k] {β : k} (hβ : β ≠ 0) {a b : k[X]}
    (hb : b ≠ 0)
    (h : X * derivative a * b - a * (X * derivative b) + C (N : k) * a ^ 2 +
      C β * X ^ (2 * N) * b ^ 2 = 0) : False := by
  classical
  have hg : EuclideanDomain.gcd a b ≠ 0 := by
    intro h; exact hb (EuclideanDomain.gcd_eq_zero_iff.mp h).2
  obtain ⟨a', ha'⟩ := EuclideanDomain.gcd_dvd_left a b
  obtain ⟨b', hb'⟩ := EuclideanDomain.gcd_dvd_right a b
  have hcop : IsCoprime a' b' := by
    refine ⟨EuclideanDomain.gcdA a b, EuclideanDomain.gcdB a b, mul_left_cancel₀ hg ?_⟩
    have h1 := EuclideanDomain.gcd_eq_gcd_ab a b
    linear_combination -h1 - EuclideanDomain.gcdA a b * ha' - EuclideanDomain.gcdB a b * hb'
  generalize EuclideanDomain.gcd a b = g at *
  subst ha' hb'
  refine no_solution_coprime hN hβ (right_ne_zero_of_mul hb) hcop ?_
  refine mul_left_cancel₀ (pow_ne_zero 2 hg) ?_
  simp only [derivative_mul] at h
  linear_combination h

/-- Reduction from `k[X][Y]` to `k[X]`: comparison of the top coefficients in `Y`. Here `P₁`, `Q₁` are
`N δ P`, `N δ Q` for the derivation `N δ = X ∂_X + N ∂_Y`. -/
lemma no_solution_poly {N : ℕ} (hN : 0 < N) [CharZero k] {β : k} (hβ : β ≠ 0)
    {P P₁ Q Q₁ : k[X][X]} (hQ : Q ≠ 0)
    (hP₁ : ∀ n, P₁.coeff n = X * derivative (P.coeff n) +
      ((N * (n + 1) : ℕ) : k[X]) * P.coeff (n + 1))
    (hQ₁ : ∀ n, Q₁.coeff n = X * derivative (Q.coeff n) +
      ((N * (n + 1) : ℕ) : k[X]) * Q.coeff (n + 1))
    (h : P₁ * Q - P * Q₁ + C (C (N : k)) * P ^ 2 + C (C β * X ^ (2 * N)) * Q ^ 2 = 0) :
    False := by
  have key : ∀ {S S₁ : k[X][X]}, (∀ n, S₁.coeff n = X * derivative (S.coeff n) +
      ((N * (n + 1) : ℕ) : k[X]) * S.coeff (n + 1)) → S₁.natDegree ≤ S.natDegree := by
    intro S S₁ hS
    rw [natDegree_le_iff_coeff_eq_zero]
    intro n hn
    rw [hS, coeff_eq_zero_of_natDegree_lt hn, coeff_eq_zero_of_natDegree_lt (by omega)]
    simp
  have hP := key hP₁
  have hQ' := key hQ₁
  have hNC : (C (N : k) : k[X]) ≠ 0 := by
    rw [Ne, C_eq_zero]; exact Nat.cast_ne_zero.mpr hN.ne'
  have hle : P.natDegree ≤ Q.natDegree := by
    by_contra! hlt
    have h1 := congrArg (fun p : k[X][X] => p.coeff (P.natDegree + P.natDegree)) h
    simp only [coeff_add, coeff_sub, pow_two, coeff_C_mul, coeff_zero] at h1
    rw [coeff_mul_add_eq_of_natDegree_le hP hlt.le,
      coeff_mul_add_eq_of_natDegree_le le_rfl (hQ'.trans hlt.le),
      coeff_mul_add_eq_of_natDegree_le le_rfl le_rfl,
      coeff_mul_add_eq_of_natDegree_le hlt.le hlt.le,
      coeff_eq_zero_of_natDegree_lt hlt, coeff_eq_zero_of_natDegree_lt (hQ'.trans_lt hlt)] at h1
    have h2 : C (N : k) * (P.leadingCoeff * P.leadingCoeff) = 0 := by
      rw [leadingCoeff]; linear_combination h1
    have h3 : P.leadingCoeff = 0 := mul_self_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left hNC)
    rw [leadingCoeff_eq_zero] at h3
    rw [h3] at hlt; simp at hlt
  have h1 := congrArg (fun p : k[X][X] => p.coeff (Q.natDegree + Q.natDegree)) h
  simp only [coeff_add, coeff_sub, pow_two, coeff_C_mul, coeff_zero] at h1
  rw [coeff_mul_add_eq_of_natDegree_le (hP.trans hle) le_rfl,
    coeff_mul_add_eq_of_natDegree_le hle hQ',
    coeff_mul_add_eq_of_natDegree_le hle hle,
    coeff_mul_add_eq_of_natDegree_le le_rfl le_rfl, hP₁, hQ₁,
    coeff_eq_zero_of_natDegree_lt (show P.natDegree < Q.natDegree + 1 by omega),
    coeff_eq_zero_of_natDegree_lt (show Q.natDegree < Q.natDegree + 1 by omega)] at h1
  exact no_solution_ratio hN hβ (a := P.coeff Q.natDegree) (leadingCoeff_ne_zero.mpr hQ)
    (by rw [leadingCoeff]; linear_combination h1)

section Field

variable {L : Type*} [Field L] [Algebra k L]

/-- The derivation `N δ` on the image of `k[X][Y]`, in terms of coefficients. -/
lemma exists_deriv {N : ℕ} (φ : k[X][X] →ₐ[k] L) (δ : Derivation k L L)
    (ht : (N : L) * δ (φ (C X)) = φ (C X)) (hl : δ (φ X) = 1) (P : k[X][X]) :
    ∃ P₁ : k[X][X], φ P₁ = N * δ (φ P) ∧
      ∀ n, P₁.coeff n = X * derivative (P.coeff n) +
      ((N * (n + 1) : ℕ) : k[X]) * P.coeff (n + 1) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    obtain ⟨P₁, h1, h2⟩ := hP
    obtain ⟨Q₁, h3, h4⟩ := hQ
    refine ⟨P₁ + Q₁, by rw [map_add, h1, h3, map_add, map_add, mul_add], fun n => ?_⟩
    rw [coeff_add, h2, h4, coeff_add, coeff_add, derivative_add]; ring
  | monomial n a =>
    have hC : ∀ p : k[X], φ (C p) = aeval (φ (C X)) p := fun p => by
      have : φ.comp (CAlgHom : k[X] →ₐ[k] k[X][X]) = aeval (φ (C X)) := by
        apply Polynomial.algHom_ext; simp
      exact DFunLike.congr_fun this p
    have hδ : N * δ (φ (C a)) = φ (C (X * derivative a)) := by
      rw [hC a, δ.map_aeval, smul_eq_mul, mul_left_comm, ht, C_mul, map_mul, hC (derivative a),
        mul_comm]
    cases n with
    | zero =>
      refine ⟨C (X * derivative a), by rw [monomial_zero_left, hδ], fun m => ?_⟩
      rw [monomial_zero_left, coeff_C, coeff_C, coeff_C, ite_eq_right (Nat.succ_ne_zero m)]
      split_ifs <;> simp
    | succ n =>
      refine ⟨monomial (n + 1) (X * derivative a) + monomial n (((N * (n + 1) : ℕ) : k[X]) * a),
        ?_, fun m => ?_⟩
      · simp only [← C_mul_X_pow_eq_monomial, map_add, map_mul, map_pow, Derivation.leibniz,
          Derivation.leibniz_pow, hl, smul_eq_mul, map_natCast]
        rw [← map_mul φ (C X), ← C_mul, ← hδ]
        simp only [nsmul_eq_mul, add_tsub_cancel_right]
        push_cast; ring
      · simp only [coeff_add, coeff_monomial_apply]
        by_cases h1 : m = n + 1
        · subst h1; simp
        · by_cases h2 : m = n
          · subst h2; simp
          · simp [h1, h2]

/-- The Riccati equation of Bessel's equation has no solution in a field `L` in which every element
is a quotient of elements of (an injective image of) `k[t][ℓ]`, with `t^N = z`, `ℓ = log z`. -/
theorem no_solution_of_quotients [CharZero k] {N : ℕ} (hN : 0 < N) {α : k} (hα : α ≠ 0)
    (φ : k[X][X] →ₐ[k] L) (hφ : Function.Injective φ) (δ : Derivation k L L)
    (ht : (N : L) * δ (φ (C X)) = φ (C X)) (hl : δ (φ X) = 1) {w : L} {P Q : k[X][X]}
    (hQ : Q ≠ 0) (hw : w * φ Q = φ P)
    (h : δ w + w ^ 2 + algebraMap k L α ^ 2 * φ (C X) ^ (2 * N) = 0) : False := by
  obtain ⟨P₁, hP, hP₁⟩ := exists_deriv φ δ ht hl P
  obtain ⟨Q₁, hQ', hQ₁⟩ := exists_deriv φ δ ht hl Q
  have hβ : (N : k) * α ^ 2 ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr hN.ne') (pow_ne_zero 2 hα)
  refine no_solution_poly hN hβ hQ hP₁ hQ₁ (hφ ?_)
  have hCC : ∀ r : k, φ (C (C r)) = algebraMap k L r := fun r => φ.commutes r
  have hd := congrArg δ hw
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at hd
  simp only [map_add, map_sub, map_mul, map_pow, map_zero, hCC, hP, hQ', map_natCast]
  rw [← hd, ← hw]
  linear_combination (N : L) * φ Q ^ 2 * h

end Field

section Laurent

open LaurentPolynomial

/-- Clearing the denominators `T^n` in `k[T;T⁻¹][Y]`. -/
lemma exists_clear (P : (LaurentPolynomial k)[X]) : ∃ (n : ℕ) (P' : k[X][X]),
    P'.map (toLaurent : k[X] →+* k[T;T⁻¹]) = Polynomial.C (T n) * P := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    obtain ⟨n, P', hP'⟩ := hP
    obtain ⟨m, Q', hQ'⟩ := hQ
    refine ⟨n + m, Polynomial.C (X ^ m) * P' + Polynomial.C (X ^ n) * Q', ?_⟩
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, hP', hQ',
      toLaurent_X_pow, Nat.cast_add, T_add, Polynomial.C_mul]
    ring
  | monomial i a =>
    obtain ⟨n, a', ha'⟩ := exists_T_pow a
    refine ⟨n, monomial i a', ?_⟩
    rw [Polynomial.map_monomial, ha', C_mul_monomial, mul_comm]

/-- **Bessel's equation has no solution with `y'/y` in `k(z^{1/N}, log z)`.** Let `L` be the fraction field
of `k[t,t⁻¹][ℓ]` and let `δ` be a derivation of `L` over `k` with `δ t = t / N` and `δ ℓ = 1` (it is
`z d/dz`, with `z = t^N` and `ℓ = log z`). For `α ≠ 0` there is no `w ∈ L` with
`δ w + w² + α² z² = 0`. -/
theorem riccati_no_solution [CharZero k] {L : Type*} [Field L]
    [Algebra (LaurentPolynomial k)[X] L] [IsFractionRing (LaurentPolynomial k)[X] L]
    [Algebra k L] [IsScalarTower k (LaurentPolynomial k)[X] L]
    {N : ℕ} (hN : 0 < N) {α : k} (hα : α ≠ 0) (δ : Derivation k L L)
    (ht : δ (algebraMap (LaurentPolynomial k)[X] L (Polynomial.C (T 1))) =
      algebraMap (LaurentPolynomial k)[X] L (Polynomial.C (T 1)) / (N : L))
    (hl : δ (algebraMap (LaurentPolynomial k)[X] L Polynomial.X) = 1) :
    ¬ ∃ w : L, δ w + w ^ 2 + algebraMap k L α ^ 2 *
      algebraMap (LaurentPolynomial k)[X] L (Polynomial.C (T 1)) ^ (2 * N) = 0 := by
  rintro ⟨w, hw⟩
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  let φ : k[X][X] →ₐ[k] L := (IsScalarTower.toAlgHom k (LaurentPolynomial k)[X] L).comp
    (Polynomial.mapAlgHom toLaurentAlg)
  have hφa : ∀ P : k[X][X], φ P = algebraMap (LaurentPolynomial k)[X] L
    (P.map (toLaurent : k[X] →+* k[T;T⁻¹])) := fun P => rfl
  have hφ : Function.Injective φ :=
    (IsFractionRing.injective (LaurentPolynomial k)[X] L).comp
      (Polynomial.map_injective _ toLaurent_injective)
  have hφt : φ (Polynomial.C X) = algebraMap (LaurentPolynomial k)[X] L (Polynomial.C (T 1)) := by
    rw [hφa, Polynomial.map_C, toLaurent_X]
  have hφl : φ X = algebraMap (LaurentPolynomial k)[X] L X := by
    rw [hφa, Polynomial.map_X]
  obtain ⟨P, Q, hQ, rfl⟩ := IsFractionRing.div_surjective (A := (LaurentPolynomial k)[X]) w
  have hQ0 : Q ≠ 0 := nonZeroDivisors.ne_zero hQ
  obtain ⟨n, P', hP'⟩ := exists_clear P
  obtain ⟨m, Q', hQ'⟩ := exists_clear Q
  have hT : ∀ n : ℕ, (Polynomial.C (T n) : (LaurentPolynomial k)[X]) ≠ 0 := fun n h => by
    have h1 := congrArg (fun p => p * Polynomial.C (T (-n))) h
    simp only [← Polynomial.C_mul, ← T_add, add_neg_cancel, T_zero, zero_mul] at h1
    exact one_ne_zero h1
  have hQ'0 : Q' ≠ 0 := by
    rintro rfl
    rw [Polynomial.map_zero] at hQ'
    exact mul_ne_zero (hT m) hQ0 hQ'.symm
  have hX : ∀ n : ℕ, (Polynomial.C (X ^ n) : k[X][X]) ≠ 0 := fun n => by
    rw [Ne, Polynomial.C_eq_zero]; exact pow_ne_zero n X_ne_zero
  have hQL : algebraMap (LaurentPolynomial k)[X] L Q ≠ 0 := by
    rw [Ne, IsFractionRing.to_map_eq_zero_iff]; exact hQ0
  refine no_solution_of_quotients hN hα φ hφ δ ?_ ?_ (P := Polynomial.C (X ^ m) * P')
    (Q := Polynomial.C (X ^ n) * Q') (mul_ne_zero (hX n) hQ'0) ?_ (by rw [hφt]; exact hw)
  · rw [hφt, ht]; field_simp
  · rw [hφl, hl]
  · simp only [hφa, Polynomial.map_mul, hP', hQ', Polynomial.map_C, toLaurent_X_pow, map_mul]
    field_simp

end Laurent

end EValues.Bessel
