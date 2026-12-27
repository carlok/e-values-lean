import EValues.Bessel.FrameAuxSeries

/-!
# The Bessel function `J₀` and the regular part `g` of a second solution

`J₀(z) = ∑ (-1)^m (z/2)^(2m)/(m!)²`, `g(z) = -∑ (-1)^m H_m (z/2)^(2m)/(m!)²`, with `θ = z d/dz`:
`θ²J₀ = -z²J₀`, `θ²g = -z²g - 2θJ₀`, the Wronskian identity, and the differential equations with polynomial coefficients.
-/

noncomputable section
namespace EValues.Bessel

/-- `(-1)^m / (4^m (m!)²)`, the coefficient of `z^(2m)` in `J₀`. -/
def j0Coeff (m : ℕ) : ℂ := (-1) ^ m / (4 ^ m * (m.factorial : ℂ) ^ 2)

/-- `-H_m (-1)^m / (4^m (m!)²)`, the coefficient of `z^(2m)` in `g`. -/
def g0Coeff (m : ℕ) : ℂ := -((harmonic m : ℚ) : ℂ) * j0Coeff m

/-- The Bessel function of the first kind of order `0`. -/
def J0 : ℂ → ℂ := evSum j0Coeff

/-- The entire function `g` such that `J₀(z) log z + g(z)` is a second solution of Bessel's equation of order `0`. -/
def g0 : ℂ → ℂ := evSum g0Coeff

theorem J0_eq_tsum (z : ℂ) :
    J0 z = ∑' m : ℕ, (-1) ^ m * (z / 2) ^ (2 * m) / (m.factorial : ℂ) ^ 2 := by
  refine tsum_congr fun m => ?_
  rw [j0Coeff, div_pow, pow_mul 2 2 m]
  norm_num
  ring

theorem g0_eq_tsum (z : ℂ) :
    g0 z = -∑' m : ℕ, (-1) ^ m * ((harmonic m : ℚ) : ℂ) * (z / 2) ^ (2 * m) / (m.factorial : ℂ) ^ 2 := by
  rw [← tsum_neg]
  refine tsum_congr fun m => ?_
  rw [g0Coeff, j0Coeff, div_pow, pow_mul 2 2 m]
  norm_num
  ring

/-- `J₀` is Mathlib's `Complex.besselJ 0`. -/
theorem J0_eq_besselJ : J0 = Complex.besselJ 0 := by
  funext z
  rw [Complex.besselJ, Complex.cpow_zero, one_mul, zero_add, Complex.regularizedHGFun, FormalMultilinearSeries.sum]
  refine tsum_congr fun m => ?_
  rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff, Complex.regularizedHGFunSeries_coeff,
    Complex.regularizedHGFunCoeff,
    j0Coeff, smul_eq_mul]
  have h : Complex.Gamma (1 + m) = m.factorial := by rw [add_comm]; exact Complex.Gamma_nat_eq_factorial m
  simp only [Multiset.map_zero, Multiset.prod_zero, Multiset.map_singleton, Multiset.prod_singleton, h]
  have e : (-(z / 2) ^ 2) ^ m = (-1) ^ m * z ^ (2 * m) / 4 ^ m := by
    rw [neg_pow ((z / 2) ^ 2), div_pow, div_pow, ← pow_mul]
    norm_num
    ring
  rw [e]
  field_simp

theorem norm_j0Coeff_le (m : ℕ) : ‖j0Coeff m‖ ≤ 1 ^ (m + 1) / (m.factorial : ℝ) := by
  have h1 : (1 : ℝ) ≤ m.factorial := by exact_mod_cast m.factorial_pos
  have h2 : (1 : ℝ) ≤ 4 ^ m := one_le_pow₀ (by norm_num)
  rw [j0Coeff, norm_div, norm_pow, norm_neg, norm_one, one_pow, one_pow, norm_mul, norm_pow, norm_pow,
    Complex.norm_natCast, Complex.norm_ofNat]
  gcongr
  nlinarith [mul_le_mul h2 h1 (by norm_num) (by positivity)]

theorem j0Coeff_good : EvGood j0Coeff := ⟨1, by norm_num, norm_j0Coeff_le⟩

theorem harmonic_nonneg (m : ℕ) : 0 ≤ harmonic m := Finset.sum_nonneg fun i _ => by positivity

theorem harmonic_le (m : ℕ) : harmonic m ≤ m := by
  calc harmonic m ≤ ∑ i ∈ Finset.range m, (1 : ℚ) :=
        Finset.sum_le_sum fun i _ => inv_le_one_of_one_le₀ (by push_cast; linarith [(Nat.cast_nonneg i : (0 : ℚ) ≤ i)])
    _ = m := by simp

theorem abs_harmonic_le (m : ℕ) : |((harmonic m : ℚ) : ℝ)| ≤ 2 ^ (m + 1) := by
  rw [abs_of_nonneg (by exact_mod_cast harmonic_nonneg m)]
  calc ((harmonic m : ℚ) : ℝ) ≤ m := by exact_mod_cast harmonic_le m
    _ ≤ 2 ^ m := by exact_mod_cast (Nat.lt_two_pow_self (n := m)).le
    _ ≤ 2 ^ (m + 1) := pow_le_pow_right₀ (by norm_num) (by omega)

theorem g0Coeff_good : EvGood g0Coeff := by
  refine j0Coeff_good.mul (D := 2) (by norm_num) fun m => ?_
  rw [norm_neg, Complex.norm_ratCast]
  exact abs_harmonic_le m

theorem differentiable_J0 : Differentiable ℂ J0 := j0Coeff_good.differentiable
theorem differentiable_g0 : Differentiable ℂ g0 := g0Coeff_good.differentiable

@[simp] theorem J0_zero : J0 0 = 1 := by
  rw [J0, j0Coeff_good.evSum_eq_add]; simp [j0Coeff]

@[simp] theorem g0_zero : g0 0 = 0 := by
  rw [g0, g0Coeff_good.evSum_eq_add]; simp [g0Coeff]

theorem j0Coeff_succ (m : ℕ) : j0Coeff (m + 1) = -j0Coeff m / (4 * ((m : ℂ) + 1) ^ 2) := by
  have h : (m : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero m
  have h' : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
  rw [j0Coeff, j0Coeff, Nat.factorial_succ]
  push_cast
  field_simp
  ring

theorem g0Coeff_succ (m : ℕ) :
    g0Coeff (m + 1) = (((harmonic m : ℚ) : ℂ) + 1 / ((m : ℂ) + 1)) * j0Coeff m / (4 * ((m : ℂ) + 1) ^ 2) := by
  rw [g0Coeff, harmonic_succ, j0Coeff_succ]
  push_cast
  rw [one_div]
  ring

theorem theta_J0 (z : ℂ) : z * deriv J0 z = evSum (fun m => 2 * (m : ℂ) * j0Coeff m) z :=
  j0Coeff_good.theta_evSum z

theorem theta_g0 (z : ℂ) : z * deriv g0 z = evSum (fun m => 2 * (m : ℂ) * g0Coeff m) z :=
  g0Coeff_good.theta_evSum z

/-- `θ²J₀ = -z²J₀`. -/
theorem theta_theta_J0 (z : ℂ) : z * deriv (fun w => w * deriv J0 w) z = -z ^ 2 * J0 z := by
  rw [funext theta_J0, j0Coeff_good.theta.theta_evSum, j0Coeff_good.theta.theta.evSum_eq_add]
  have h : (fun m : ℕ => 2 * ((m + 1 : ℕ) : ℂ) * (2 * ((m + 1 : ℕ) : ℂ) * j0Coeff (m + 1))) =
      fun m => (-1) * j0Coeff m := by
    funext m
    have h : (m : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero m
    rw [j0Coeff_succ]
    push_cast
    field_simp
    ring
  rw [h, evSum_const_mul, J0]
  simp

/-- `θ²g = -z²g - 2θJ₀`. -/
theorem theta_theta_g0 (z : ℂ) :
    z * deriv (fun w => w * deriv g0 w) z = -z ^ 2 * g0 z - 2 * (z * deriv J0 z) := by
  rw [funext theta_g0, g0Coeff_good.theta.theta_evSum, theta_J0, g0Coeff_good.theta.theta.evSum_eq_add,
    j0Coeff_good.theta.evSum_eq_add]
  have h : (fun m : ℕ => 2 * ((m + 1 : ℕ) : ℂ) * (2 * ((m + 1 : ℕ) : ℂ) * g0Coeff (m + 1))) =
      fun m => (-1) * g0Coeff m + (-2) * (2 * ((m + 1 : ℕ) : ℂ) * j0Coeff (m + 1)) := by
    funext m
    have h : (m : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero m
    rw [j0Coeff_succ, g0Coeff_succ, g0Coeff]
    push_cast
    field_simp
    ring
  rw [h, evSum_add (g0Coeff_good.const_mul _) (j0Coeff_good.theta.shift.const_mul _), evSum_const_mul,
    evSum_const_mul, g0]
  simp
  ring

/-- `J₀ (J₀ + θg) - g θJ₀ = 1`: the Wronskian of the two solutions, times `z`. -/
theorem wronskian (z : ℂ) : J0 z * (J0 z + z * deriv g0 z) - g0 z * (z * deriv J0 z) = 1 := by
  have dJ := differentiable_J0
  have dg := differentiable_g0
  have dJ' : Differentiable ℂ (fun w => w * deriv J0 w) := by
    rw [funext theta_J0]; exact j0Coeff_good.theta.differentiable
  have dg' : Differentiable ℂ (fun w => w * deriv g0 w) := by
    rw [funext theta_g0]; exact g0Coeff_good.theta.differentiable
  let W : ℂ → ℂ := fun w => J0 w * (J0 w + w * deriv g0 w) - g0 w * (w * deriv J0 w)
  have dW : Differentiable ℂ W := (dJ.mul (dJ.add dg')).sub (dg.mul dJ')
  have key (w : ℂ) : w * deriv W w = 0 := by
    have h : deriv W w = (deriv J0 w * (J0 w + w * deriv g0 w) +
        J0 w * (deriv J0 w + deriv (fun w => w * deriv g0 w) w)) -
        (deriv g0 w * (w * deriv J0 w) + g0 w * deriv (fun w => w * deriv J0 w) w) :=
      (((dJ w).hasDerivAt.fun_mul ((dJ w).hasDerivAt.fun_add (dg' w).hasDerivAt)).fun_sub
        ((dg w).hasDerivAt.fun_mul (dJ' w).hasDerivAt)).deriv
    rw [h]
    linear_combination J0 w * theta_theta_g0 w - g0 w * theta_theta_J0 w
  have h0 : deriv W = 0 := by
    have hc : Continuous (deriv W) := (dW.contDiff (n := 1)).continuous_deriv le_rfl
    refine Continuous.ext_on (dense_compl_singleton (0 : ℂ)) hc continuous_const fun w hw => ?_
    exact (mul_eq_zero.mp (key w)).resolve_left hw
  have h1 := is_const_of_deriv_eq_zero dW (fun w => congrFun h0 w) z 0
  simpa [W] using h1

end EValues.Bessel
