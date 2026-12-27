import EValues.Bessel.FrameAuxBessel
import StrictEFunctionDefinitions

/-!
# `J₀` and `g` are strict E-functions

The differential equations with polynomial coefficients, and the arithmetic of the coefficients
`(-1)^m C(2m,m)/4^m` and `-H_m (-1)^m C(2m,m)/4^m`.
-/

noncomputable section
namespace EValues.Bessel

open StrictEUnit Polynomial

/-- An even series with rational coefficients `q m / (2m)!` of geometric growth, with geometric common denominators, and
with a differential equation, is a strict E-function. -/
theorem isStrictEFunction_of_rat {f : ℂ → ℂ} (q : ℕ → ℚ) (hf : Differentiable ℂ f)
    (hs : ∀ z, HasSum (fun m => (q m : ℂ) * z ^ (2 * m) / ((2 * m).factorial : ℂ)) (f z))
    (hode : HasAlgebraicPolynomialODE f) (C : ℝ) (hC : 1 ≤ C) (hq : ∀ m, |(q m : ℝ)| ≤ C ^ (m + 1))
    (d : ℕ → ℕ) (hd : ∀ n, 0 < d n) (hdC : ∀ n, (d n : ℝ) ≤ C ^ (n + 1))
    (hint : ∀ n m, m ≤ n → ∃ t : ℤ, (d n : ℚ) * q m = t) : IsStrictEFunction f := by
  let a : ℕ → AlgebraicComplex := fun n => if Even n then algebraMap ℚ AlgebraicComplex (q (n / 2)) else 0
  have ha2 (m : ℕ) : a (2 * m) = algebraMap ℚ AlgebraicComplex (q m) := by simp [a]
  have ha0 (n : ℕ) (hn : ¬ Even n) : a n = 0 := by simp [a, hn]
  have hle (n : ℕ) : n / 2 + 1 ≤ n + 1 := by omega
  refine ⟨a, hf, fun z => ?_, hode, C, hC, fun σ n => ?_, d, hd, hdC, fun n j hj => ?_⟩
  · have hinj : Function.Injective (fun m : ℕ => 2 * m) := fun a b h => by simpa using h
    refine (hinj.hasSum_iff (f := fun n => (a n : ℂ) * z ^ n / (n.factorial : ℂ)) fun n hn => ?_).mp ?_
    · have : ¬ Even n := fun h => hn (by obtain ⟨m, rfl⟩ := h; exact ⟨m, by simp; ring⟩)
      simp [ha0 n this]
    · convert hs z using 2 with m
      simp only [Function.comp_apply, ha2]
      simp
  · by_cases h : Even n
    · have : σ (a n) = (q (n / 2) : ℂ) := by simp [a, h]
      rw [this, Complex.norm_ratCast]
      exact (hq _).trans (pow_le_pow_right₀ hC (hle n))
    · rw [ha0 n h, map_zero, norm_zero]
      positivity
  · by_cases h : Even j
    · obtain ⟨t, ht⟩ := hint n (j / 2) (by omega)
      have : ((d n : ℂ) * (a j : ℂ)) = (t : ℂ) := by
        have h1 : (a j : ℂ) = (q (j / 2) : ℂ) := by simp [a, h]
        rw [h1]
        exact_mod_cast ht
      rw [this]
      exact isIntegral_algebraMap (R := ℤ) (x := t)
    · rw [ha0 j h]
      simpa using isIntegral_zero

theorem hasAlgebraicPolynomialODE_J0 : HasAlgebraicPolynomialODE J0 := by
  refine ⟨2, ![X ^ 2, X, X ^ 2], ⟨0, by simp⟩, fun z => ?_⟩
  have h0 := j0Coeff_good.pow_mul_iteratedDeriv 0 z
  have h := theta_theta_J0 z
  have h1 : deriv (fun w => w * deriv J0 w) z = deriv J0 z + z * iteratedDeriv 2 J0 z := by
    rw [deriv_fun_mul (by fun_prop)
      ((differentiable_J0.contDiff (n := 2)).differentiable_deriv_two z), iteratedDeriv_succ, iteratedDeriv_one]
    simp
  rw [h1] at h
  refine (Fin.sum_univ_three _).trans ?_
  change (X ^ 2 : AlgebraicComplex[X]).eval₂ (algebraicClosure ℚ ℂ).val.toRingHom z * iteratedDeriv 0 J0 z +
    (X : AlgebraicComplex[X]).eval₂ (algebraicClosure ℚ ℂ).val.toRingHom z * iteratedDeriv 1 J0 z +
    (X ^ 2 : AlgebraicComplex[X]).eval₂ (algebraicClosure ℚ ℂ).val.toRingHom z * iteratedDeriv 2 J0 z = 0
  rw [eval₂_pow, eval₂_X, iteratedDeriv_zero, iteratedDeriv_one]
  linear_combination h

theorem hasAlgebraicPolynomialODE_g0 : HasAlgebraicPolynomialODE g0 := by
  refine ⟨4, ![X ^ 4, 4 * X ^ 3 - X, 2 * X ^ 4 + X ^ 2, 4 * X ^ 3, X ^ 4], ⟨0, by simp⟩, fun z => ?_⟩
  have hg := g0Coeff_good
  have h0 := hg.pow_mul_iteratedDeriv 0 z
  have h1 := hg.pow_mul_iteratedDeriv 1 z
  have h2 := hg.pow_mul_iteratedDeriv 2 z
  have h3 := hg.pow_mul_iteratedDeriv 3 z
  have h4 := hg.pow_mul_iteratedDeriv 4 z
  let A : ℕ → ℂ := fun m => 2 * (m : ℂ) * (2 * (m : ℂ) * (2 * (m : ℂ) * (2 * (m : ℂ) * g0Coeff m))) +
    (-2) * (2 * (m : ℂ) * (2 * (m : ℂ) * (2 * (m : ℂ) * g0Coeff m)))
  let B : ℕ → ℂ := fun m => 2 * (2 * (m : ℂ) * (2 * (m : ℂ) * g0Coeff m)) + 2 * (2 * (m : ℂ) * g0Coeff m)
  have gA : EvGood A := hg.theta.theta.theta.theta.add (hg.theta.theta.theta.const_mul (-2))
  have gB : EvGood B := (hg.theta.theta.const_mul 2).add (hg.theta.const_mul 2)
  have hA : z ^ 4 * iteratedDeriv 4 g0 z + 4 * (z ^ 3 * iteratedDeriv 3 g0 z) + z ^ 2 * iteratedDeriv 2 g0 z
      - z ^ 1 * iteratedDeriv 1 g0 z = evSum A z := by
    rw [g0, h1, h2, h3, h4]
    refine HasSum.unique ?_ (gA.hasSum z)
    convert ((((hg.iter 4).hasSum z).add (((hg.iter 3).hasSum z).mul_left 4)).add ((hg.iter 2).hasSum z)).sub
      ((hg.iter 1).hasSum z) using 2 with m
    simp only [A, Finset.prod_range_succ, Finset.prod_range_zero]
    push_cast
    ring
  have hB : 2 * (z ^ 2 * iteratedDeriv 2 g0 z) + 4 * (z ^ 1 * iteratedDeriv 1 g0 z) = evSum B z := by
    rw [g0, h1, h2]
    refine HasSum.unique ?_ (gB.hasSum z)
    convert (((hg.iter 2).hasSum z).mul_left 2).add (((hg.iter 1).hasSum z).mul_left 4) using 2 with m
    simp only [B, Finset.prod_range_succ, Finset.prod_range_zero]
    push_cast
    ring
  have hs : evSum (fun m => A (m + 1 + 1)) z + evSum (fun m => B (m + 1)) z + g0 z = 0 := by
    rw [g0, ← evSum_add gA.shift.shift gB.shift, ← evSum_add (gA.shift.shift.add gB.shift) hg]
    have : (fun m => A (m + 1 + 1) + B (m + 1) + g0Coeff m) = fun m => 0 := by
      funext m
      have e1 : (m : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero m
      have e2 : (m : ℂ) + 1 + 1 ≠ 0 := by exact_mod_cast Nat.cast_add_one_ne_zero (R := ℂ) (m + 1)
      simp only [A, B, j0Coeff_succ, harmonic_succ, g0Coeff]
      push_cast
      field_simp
      ring
    rw [this]
    simp [evSum]
  have eA : evSum A z = z ^ 2 * (z ^ 2 * evSum (fun m => A (m + 1 + 1)) z) := by
    rw [gA.evSum_eq_add, gA.shift.evSum_eq_add]
    simp only [A]
    push_cast
    ring
  have eB : evSum B z = z ^ 2 * evSum (fun m => B (m + 1)) z := by
    rw [gB.evSum_eq_add]
    simp [B]
  have e4 : (4 : AlgebraicComplex[X]).eval₂ (algebraicClosure ℚ ℂ).val.toRingHom z = 4 := eval₂_ofNat _ _ _
  have e2 : (2 : AlgebraicComplex[X]).eval₂ (algebraicClosure ℚ ℂ).val.toRingHom z = 2 := eval₂_ofNat _ _ _
  refine (Fin.sum_univ_five _).trans ?_
  change (X ^ 4 : AlgebraicComplex[X]).eval₂ (algebraicClosure ℚ ℂ).val.toRingHom z * iteratedDeriv 0 g0 z +
    (4 * X ^ 3 - X : AlgebraicComplex[X]).eval₂ (algebraicClosure ℚ ℂ).val.toRingHom z * iteratedDeriv 1 g0 z +
    (2 * X ^ 4 + X ^ 2 : AlgebraicComplex[X]).eval₂ (algebraicClosure ℚ ℂ).val.toRingHom z * iteratedDeriv 2 g0 z +
    (4 * X ^ 3 : AlgebraicComplex[X]).eval₂ (algebraicClosure ℚ ℂ).val.toRingHom z * iteratedDeriv 3 g0 z +
    (X ^ 4 : AlgebraicComplex[X]).eval₂ (algebraicClosure ℚ ℂ).val.toRingHom z * iteratedDeriv 4 g0 z = 0
  simp only [eval₂_pow, eval₂_X, eval₂_add, eval₂_sub, eval₂_mul, e4, e2]
  rw [iteratedDeriv_zero]
  linear_combination hA + z ^ 2 * hB + eA + z ^ 2 * eB + z ^ 4 * hs

/-! ### Arithmetic of the coefficients -/

theorem j0Coeff_eq (m : ℕ) :
    j0Coeff m = (((-1) ^ m * (m.centralBinom : ℚ) / 4 ^ m : ℚ) : ℂ) / ((2 * m).factorial : ℂ) := by
  have h : ((2 * m).factorial : ℂ) = m.centralBinom * (m.factorial : ℂ) ^ 2 := by
    have := Nat.choose_mul_factorial_mul_factorial (n := 2 * m) (k := m) (by omega)
    rw [show 2 * m - m = m by omega, ← Nat.centralBinom_eq_two_mul_choose] at this
    rw [← this]
    push_cast
    ring
  have h1 : (m.centralBinom : ℂ) ≠ 0 := by exact_mod_cast m.centralBinom_ne_zero
  have h2 : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
  rw [h, j0Coeff]
  push_cast
  field_simp

theorem centralBinom_le (m : ℕ) : (m.centralBinom : ℝ) ≤ 4 ^ m := by
  rw [Nat.centralBinom_eq_two_mul_choose]
  calc ((2 * m).choose m : ℝ) ≤ 2 ^ (2 * m) := by exact_mod_cast Nat.choose_le_two_pow (2 * m) m
    _ = 4 ^ m := by rw [pow_mul]; norm_num

theorem abs_qJ_le (m : ℕ) : |(((-1) ^ m * (m.centralBinom : ℚ) / 4 ^ m : ℚ) : ℝ)| ≤ 1 := by
  push_cast
  rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (by positivity),
    abs_of_nonneg (by positivity)]
  exact div_le_one_of_le₀ (centralBinom_le m) (by positivity)

/-- A common denominator of `H_0, …, H_n`. -/
theorem lcmUpto_mul_harmonic (n m : ℕ) (h : m ≤ n) :
    ∃ t : ℤ, (Nat.lcmUpto n : ℚ) * harmonic m = t := by
  have hdvd (i : ℕ) (hi : i ∈ Finset.range m) : i + 1 ∣ Nat.lcmUpto n :=
    Finset.dvd_lcm (f := id) (Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hi; omega⟩)
  refine ⟨∑ i ∈ Finset.range m, ((Nat.lcmUpto n / (i + 1) : ℕ) : ℤ), ?_⟩
  rw [harmonic, Finset.mul_sum, Int.cast_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Int.cast_natCast, Nat.cast_div_charZero (hdvd i hi), div_eq_mul_inv]

theorem lcmUpto_le (n : ℕ) : (Nat.lcmUpto n : ℝ) ≤ Real.exp (Real.log 4 + 4) ^ n := by
  have h := Chebyshev.psi_le_const_mul_self (x := (n : ℝ)) (by positivity)
  rw [Chebyshev.psi_eq_log_lcmUpto, Real.log_le_iff_le_exp (by exact_mod_cast Nat.lcmUpto_pos n)] at h
  rwa [← Real.exp_natCast_mul, mul_comm (n : ℝ)]

/-- `J₀` is a strict E-function. -/
theorem isStrictEFunction_J0 : IsStrictEFunction J0 := by
  refine isStrictEFunction_of_rat (fun m => (-1) ^ m * (m.centralBinom : ℚ) / 4 ^ m) differentiable_J0 (fun z => ?_)
    hasAlgebraicPolynomialODE_J0 4 (by norm_num) (fun m => (abs_qJ_le m).trans (one_le_pow₀ (by norm_num)))
    (fun n => 4 ^ n) (fun n => by positivity)
    (fun n => by push_cast; exact pow_le_pow_right₀ (by norm_num) (by omega)) (fun n m h => ?_)
  · refine (j0Coeff_good.hasSum z).congr_fun fun m => ?_
    rw [j0Coeff_eq]
    ring
  · refine ⟨4 ^ (n - m) * ((-1) ^ m * m.centralBinom), ?_⟩
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_sub_cancel_left]
    push_cast
    rw [pow_add]
    field_simp

/-- `g` is a strict E-function. -/
theorem isStrictEFunction_g0 : IsStrictEFunction g0 := by
  have hK : 1 ≤ Real.exp (Real.log 4 + 4) := Real.one_le_exp (by have := Real.log_nonneg (x := 4) (by norm_num); linarith)
  refine isStrictEFunction_of_rat (fun m => -harmonic m * ((-1) ^ m * (m.centralBinom : ℚ) / 4 ^ m)) differentiable_g0
    (fun z => ?_) hasAlgebraicPolynomialODE_g0 (4 * Real.exp (Real.log 4 + 4)) (by linarith) (fun m => ?_)
    (fun n => 4 ^ n * Nat.lcmUpto n) (fun n => Nat.mul_pos (by positivity) (Nat.lcmUpto_pos n))
    (fun n => ?_) (fun n m h => ?_)
  · refine (g0Coeff_good.hasSum z).congr_fun fun m => ?_
    rw [g0Coeff, j0Coeff_eq]
    push_cast
    ring
  · have h1 := abs_qJ_le m
    have h2 := abs_harmonic_le m
    rw [Rat.cast_mul, abs_mul, Rat.cast_neg, abs_neg]
    calc _ ≤ (2 : ℝ) ^ (m + 1) * 1 := mul_le_mul h2 h1 (abs_nonneg _) (by positivity)
      _ ≤ _ := by rw [mul_one]; exact pow_le_pow_left₀ (by norm_num) (by linarith) _
  · push_cast
    calc (4 : ℝ) ^ n * (Nat.lcmUpto n : ℝ) ≤ 4 ^ n * Real.exp (Real.log 4 + 4) ^ n := by
          gcongr; exact lcmUpto_le n
      _ = (4 * Real.exp (Real.log 4 + 4)) ^ n := (mul_pow _ _ _).symm
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (by omega)
  · obtain ⟨t, ht⟩ := lcmUpto_mul_harmonic n m h
    refine ⟨-(4 ^ (n - m) * ((-1) ^ m * m.centralBinom) * t), ?_⟩
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_sub_cancel_left]
    push_cast
    rw [← ht, pow_add]
    field_simp

end EValues.Bessel
