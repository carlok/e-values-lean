import EValues.Bessel.FrameAuxStrict
import EValues.Bessel.FrameAuxMatrix

/-!
# `zJ₀'` and `zg'` are strict E-functions

Their Taylor coefficients are `2m` times those of `J₀` and `g`, and they satisfy
`z²u'' - zu' + z²u = 0` and `z⁴v⁗ + (2z⁴ - 3z²)v'' + 3zv' + (z⁴ - 4z²)v = 0`.
-/

noncomputable section
namespace EValues.Bessel

open StrictEUnit Polynomial

/-- `u = zJ₀'` satisfies `z²u'' - zu' + z²u = 0`. -/
theorem hasAlgebraicPolynomialODE_theta_J0 : HasAlgebraicPolynomialODE (fun z => z * deriv J0 z) := by
  refine ⟨2, ![X ^ 2, -X, X ^ 2], ⟨0, by simp⟩, fun z => ?_⟩
  set u : ℂ → ℂ := fun z => z * deriv J0 z with hu
  have du : Differentiable ℂ u := differentiable_theta_J0
  have hu1 : (fun w => w * deriv u w) = fun w => -w ^ 2 * J0 w := funext theta_theta_J0
  have h2 : z * deriv (fun w => w * deriv u w) z = z * deriv (fun w => -w ^ 2 * J0 w) z := by rw [hu1]
  have h1 : z * deriv u z = -z ^ 2 * J0 z := congrFun hu1 z
  rw [deriv_fun_mul (by fun_prop) ((du.contDiff (n := 2)).differentiable_deriv_two z), deriv_id'',
    deriv_fun_mul (by fun_prop) (differentiable_J0 z), deriv.fun_neg, deriv_pow_field] at h2
  have h3 : u z = z * deriv J0 z := rfl
  refine (Fin.sum_univ_three _).trans ?_
  change (X ^ 2 : AlgebraicComplex[X]).eval₂ (algebraicClosure ℚ ℂ).val.toRingHom z * iteratedDeriv 0 u z +
    (-X : AlgebraicComplex[X]).eval₂ (algebraicClosure ℚ ℂ).val.toRingHom z * iteratedDeriv 1 u z +
    (X ^ 2 : AlgebraicComplex[X]).eval₂ (algebraicClosure ℚ ℂ).val.toRingHom z * iteratedDeriv 2 u z = 0
  rw [eval₂_pow, eval₂_neg, eval₂_X, iteratedDeriv_zero, iteratedDeriv_one, iteratedDeriv_succ,
    iteratedDeriv_one]
  push_cast at h2
  linear_combination h2 - 2 * h1 + z ^ 2 * h3

/-- `v = zg'` satisfies `z⁴v⁗ + (2z⁴ - 3z²)v'' + 3zv' + (z⁴ - 4z²)v = 0`. -/
theorem hasAlgebraicPolynomialODE_theta_g0 : HasAlgebraicPolynomialODE (fun z => z * deriv g0 z) := by
  refine ⟨4, ![X ^ 4 - 4 * X ^ 2, 3 * X, 2 * X ^ 4 - 3 * X ^ 2, 0, X ^ 4], ⟨4, by simp⟩, fun z => ?_⟩
  rw [funext theta_g0]
  set e : ℕ → ℂ := fun m => 2 * (m : ℂ) * g0Coeff m with he
  have hg : EvGood e := g0Coeff_good.theta
  have h1 := hg.pow_mul_iteratedDeriv 1 z
  have h2 := hg.pow_mul_iteratedDeriv 2 z
  have h4 := hg.pow_mul_iteratedDeriv 4 z
  let A : ℕ → ℂ := fun m => 2 * (m : ℂ) * (2 * (m : ℂ) * (2 * (m : ℂ) * (2 * (m : ℂ) * e m))) +
    (-6) * (2 * (m : ℂ) * (2 * (m : ℂ) * (2 * (m : ℂ) * e m))) + 8 * (2 * (m : ℂ) * (2 * (m : ℂ) * e m))
  let B : ℕ → ℂ := fun m => 2 * (2 * (m : ℂ) * (2 * (m : ℂ) * e m)) + (-2) * (2 * (m : ℂ) * e m) + (-4) * e m
  have gA : EvGood A :=
    (hg.theta.theta.theta.theta.add (hg.theta.theta.theta.const_mul (-6))).add (hg.theta.theta.const_mul 8)
  have gB : EvGood B := ((hg.theta.theta.const_mul 2).add (hg.theta.const_mul (-2))).add (hg.const_mul (-4))
  have hA : z ^ 4 * iteratedDeriv 4 (evSum e) z - 3 * (z ^ 2 * iteratedDeriv 2 (evSum e) z)
      + 3 * (z ^ 1 * iteratedDeriv 1 (evSum e) z) = evSum A z := by
    rw [h1, h2, h4]
    refine HasSum.unique ?_ (gA.hasSum z)
    convert (((hg.iter 4).hasSum z).sub (((hg.iter 2).hasSum z).mul_left 3)).add
      (((hg.iter 1).hasSum z).mul_left 3) using 2 with m
    simp only [A, Finset.prod_range_succ, Finset.prod_range_zero]
    push_cast
    ring
  have hB : 2 * (z ^ 2 * iteratedDeriv 2 (evSum e) z) - 4 * evSum e z = evSum B z := by
    rw [h2]
    refine HasSum.unique ?_ (gB.hasSum z)
    convert (((hg.iter 2).hasSum z).mul_left 2).sub ((hg.hasSum z).mul_left 4) using 2 with m
    simp only [B, Finset.prod_range_succ, Finset.prod_range_zero]
    push_cast
    ring
  have hs : evSum (fun m => A (m + 1 + 1)) z + evSum (fun m => B (m + 1)) z + evSum e z = 0 := by
    rw [← evSum_add gA.shift.shift gB.shift, ← evSum_add (gA.shift.shift.add gB.shift) hg]
    have : (fun m => A (m + 1 + 1) + B (m + 1) + e m) = fun m => 0 := by
      funext m
      have e1 : (m : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero m
      have e2 : (m : ℂ) + 1 + 1 ≠ 0 := by exact_mod_cast Nat.cast_add_one_ne_zero (R := ℂ) (m + 1)
      simp only [A, B, he, j0Coeff_succ, harmonic_succ, g0Coeff]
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
    simp [B, he]
  have e4 : (4 : AlgebraicComplex[X]).eval₂ (algebraicClosure ℚ ℂ).val.toRingHom z = 4 := eval₂_ofNat _ _ _
  have e3 : (3 : AlgebraicComplex[X]).eval₂ (algebraicClosure ℚ ℂ).val.toRingHom z = 3 := eval₂_ofNat _ _ _
  have e2 : (2 : AlgebraicComplex[X]).eval₂ (algebraicClosure ℚ ℂ).val.toRingHom z = 2 := eval₂_ofNat _ _ _
  refine (Fin.sum_univ_five _).trans ?_
  change (X ^ 4 - 4 * X ^ 2 : AlgebraicComplex[X]).eval₂ (algebraicClosure ℚ ℂ).val.toRingHom z *
      iteratedDeriv 0 (evSum e) z +
    (3 * X : AlgebraicComplex[X]).eval₂ (algebraicClosure ℚ ℂ).val.toRingHom z * iteratedDeriv 1 (evSum e) z +
    (2 * X ^ 4 - 3 * X ^ 2 : AlgebraicComplex[X]).eval₂ (algebraicClosure ℚ ℂ).val.toRingHom z *
      iteratedDeriv 2 (evSum e) z +
    (0 : AlgebraicComplex[X]).eval₂ (algebraicClosure ℚ ℂ).val.toRingHom z * iteratedDeriv 3 (evSum e) z +
    (X ^ 4 : AlgebraicComplex[X]).eval₂ (algebraicClosure ℚ ℂ).val.toRingHom z * iteratedDeriv 4 (evSum e) z = 0
  simp only [eval₂_pow, eval₂_X, eval₂_sub, eval₂_mul, eval₂_zero, e4, e3, e2]
  rw [iteratedDeriv_zero]
  linear_combination hA + z ^ 2 * hB + eA + z ^ 2 * eB + z ^ 4 * hs

theorem two_mul_natCast_le (m : ℕ) : |(2 * (m : ℝ))| ≤ 2 ^ (m + 1) := by
  rw [abs_of_nonneg (by positivity), pow_succ, mul_comm]
  gcongr
  exact_mod_cast (Nat.lt_two_pow_self (n := m)).le

/-- `zJ₀'` is a strict E-function. -/
theorem isStrictEFunction_theta_J0 : IsStrictEFunction (fun z => z * deriv J0 z) := by
  refine isStrictEFunction_of_rat (fun m => 2 * m * ((-1) ^ m * (m.centralBinom : ℚ) / 4 ^ m))
    differentiable_theta_J0 (fun z => ?_) hasAlgebraicPolynomialODE_theta_J0 4 (by norm_num) (fun m => ?_)
    (fun n => 4 ^ n) (fun n => by positivity)
    (fun n => by push_cast; exact pow_le_pow_right₀ (by norm_num) (by omega)) (fun n m h => ?_)
  · rw [theta_J0]
    refine (j0Coeff_good.theta.hasSum z).congr_fun fun m => ?_
    rw [j0Coeff_eq]
    push_cast
    ring
  · rw [Rat.cast_mul, abs_mul]
    calc _ ≤ (2 : ℝ) ^ (m + 1) * 1 :=
          mul_le_mul (by exact_mod_cast two_mul_natCast_le m) (abs_qJ_le m) (abs_nonneg _) (by positivity)
      _ ≤ _ := by rw [mul_one]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  · refine ⟨4 ^ (n - m) * (2 * m * ((-1) ^ m * m.centralBinom)), ?_⟩
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_sub_cancel_left]
    push_cast
    rw [pow_add]
    field_simp

/-- `zg'` is a strict E-function. -/
theorem isStrictEFunction_theta_g0 : IsStrictEFunction (fun z => z * deriv g0 z) := by
  have hK : 1 ≤ Real.exp (Real.log 4 + 4) := Real.one_le_exp (by have := Real.log_nonneg (x := 4) (by norm_num); linarith)
  refine isStrictEFunction_of_rat (fun m => 2 * m * (-harmonic m * ((-1) ^ m * (m.centralBinom : ℚ) / 4 ^ m)))
    differentiable_theta_g0
    (fun z => ?_) hasAlgebraicPolynomialODE_theta_g0 (4 * Real.exp (Real.log 4 + 4)) (by linarith) (fun m => ?_)
    (fun n => 4 ^ n * Nat.lcmUpto n) (fun n => Nat.mul_pos (by positivity) (Nat.lcmUpto_pos n))
    (fun n => ?_) (fun n m h => ?_)
  · rw [theta_g0]
    refine (g0Coeff_good.theta.hasSum z).congr_fun fun m => ?_
    rw [g0Coeff, j0Coeff_eq]
    push_cast
    ring
  · have h1 := abs_qJ_le m
    have h2 := abs_harmonic_le m
    rw [Rat.cast_mul, abs_mul, Rat.cast_mul (-harmonic m), abs_mul ((-harmonic m : ℚ) : ℝ), Rat.cast_neg, abs_neg]
    calc _ ≤ (2 : ℝ) ^ (m + 1) * (2 ^ (m + 1) * 1) :=
          mul_le_mul (by exact_mod_cast two_mul_natCast_le m) (mul_le_mul h2 h1 (abs_nonneg _) (by positivity))
            (by positivity) (by positivity)
      _ = 4 ^ (m + 1) := by rw [mul_one, ← mul_pow]; norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by linarith) _
  · push_cast
    calc (4 : ℝ) ^ n * (Nat.lcmUpto n : ℝ) ≤ 4 ^ n * Real.exp (Real.log 4 + 4) ^ n := by
          gcongr; exact lcmUpto_le n
      _ = (4 * Real.exp (Real.log 4 + 4)) ^ n := (mul_pow _ _ _).symm
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (by omega)
  · obtain ⟨t, ht⟩ := lcmUpto_mul_harmonic n m h
    refine ⟨-(4 ^ (n - m) * (2 * m * ((-1) ^ m * m.centralBinom)) * t), ?_⟩
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_sub_cancel_left]
    push_cast
    rw [← ht, pow_add]
    field_simp

end EValues.Bessel
