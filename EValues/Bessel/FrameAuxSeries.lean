import Mathlib

/-!
# Even power series with entire sums

`EValues.Bessel.evSum c z = ∑ c m z^(2m)` for coefficients with `‖c m‖ ≤ C^(m+1)/m!`: it is entire, and
`z^i (d/dz)^i` multiplies the coefficients by `2m (2m-1) ⋯ (2m-i+1)`.
-/

noncomputable section
namespace EValues.Bessel

/-- The sum of the even power series with coefficients `c`. -/
def evSum (c : ℕ → ℂ) (z : ℂ) : ℂ := ∑' m, c m * z ^ (2 * m)

/-- Coefficients of growth at most `C^(m+1)/m!`. -/
def EvGood (c : ℕ → ℂ) : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∀ m, ‖c m‖ ≤ C ^ (m + 1) / (m.factorial : ℝ)

theorem EvGood.mul {c : ℕ → ℂ} (hc : EvGood c) {b : ℕ → ℂ} {D : ℝ} (hD : 0 ≤ D)
    (hb : ∀ m, ‖b m‖ ≤ D ^ (m + 1)) : EvGood (fun m => b m * c m) := by
  obtain ⟨C, hC, h⟩ := hc
  refine ⟨D * C, by positivity, fun m => ?_⟩
  rw [norm_mul, mul_pow, mul_div_assoc]
  exact mul_le_mul (hb m) (h m) (norm_nonneg _) (by positivity)

theorem EvGood.add {c b : ℕ → ℂ} (hc : EvGood c) (hb : EvGood b) : EvGood (fun m => c m + b m) := by
  obtain ⟨C, hC, h⟩ := hc
  obtain ⟨D, hD, h'⟩ := hb
  refine ⟨C + D, by positivity, fun m => (norm_add_le _ _).trans ?_⟩
  refine (add_le_add (h m) (h' m)).trans ?_
  rw [← add_div]
  gcongr
  exact pow_add_pow_le hC hD (by omega)

theorem EvGood.const_mul {c : ℕ → ℂ} (hc : EvGood c) (b : ℂ) : EvGood (fun m => b * c m) := by
  refine hc.mul (D := ‖b‖ + 1) (by positivity) fun m => ?_
  calc ‖b‖ ≤ (‖b‖ + 1) := by linarith
    _ ≤ (‖b‖ + 1) ^ (m + 1) := le_self_pow₀ (by linarith [norm_nonneg b]) (by omega)

theorem norm_two_mul_natCast_le (m : ℕ) : ‖(2 * (m : ℂ))‖ ≤ 2 ^ (m + 1) := by
  rw [norm_mul, Complex.norm_natCast, Complex.norm_ofNat, pow_succ, mul_comm]
  gcongr
  exact_mod_cast (Nat.lt_two_pow_self (n := m)).le

theorem EvGood.theta {c : ℕ → ℂ} (hc : EvGood c) : EvGood (fun m => 2 * (m : ℂ) * c m) :=
  hc.mul (D := 2) (by norm_num) norm_two_mul_natCast_le

theorem EvGood.summable_norm {c : ℕ → ℂ} (hc : EvGood c) (r : ℝ) :
    Summable (fun m => ‖c m‖ * r ^ (2 * m)) := by
  obtain ⟨C, hC, h⟩ := hc
  refine Summable.of_nonneg_of_le (fun m => by rw [pow_mul]; positivity) (fun m => ?_)
    ((Real.summable_pow_div_factorial (C * r ^ 2)).mul_left C)
  have h2 : 0 ≤ r ^ (2 * m) := by rw [pow_mul]; positivity
  calc ‖c m‖ * r ^ (2 * m) ≤ C ^ (m + 1) / (m.factorial : ℝ) * r ^ (2 * m) := by gcongr; exact h m
    _ = C * ((C * r ^ 2) ^ m / (m.factorial : ℝ)) := by rw [mul_pow, ← pow_mul]; ring

theorem EvGood.hasSum {c : ℕ → ℂ} (hc : EvGood c) (z : ℂ) :
    HasSum (fun m => c m * z ^ (2 * m)) (evSum c z) := by
  refine (Summable.of_norm ?_).hasSum
  simpa [norm_mul, norm_pow] using hc.summable_norm ‖z‖

theorem EvGood.bound {c : ℕ → ℂ} {R : ℝ} (m : ℕ) (w : ℂ) (hw : w ∈ Metric.ball (0 : ℂ) R) :
    ‖c m * w ^ (2 * m)‖ ≤ ‖c m‖ * R ^ (2 * m) := by
  rw [norm_mul, norm_pow]
  gcongr
  exact (by simpa using hw : ‖w‖ < R).le

theorem EvGood.differentiable {c : ℕ → ℂ} (hc : EvGood c) : Differentiable ℂ (evSum c) := by
  intro z
  have h := Complex.differentiableOn_tsum_of_summable_norm (hc.summable_norm (‖z‖ + 1))
    (F := fun m w => c m * w ^ (2 * m)) (U := Metric.ball 0 (‖z‖ + 1))
    (fun m => by fun_prop) Metric.isOpen_ball (fun m w hw => EvGood.bound m w hw)
  exact h.differentiableAt (Metric.isOpen_ball.mem_nhds (by simp))

/-- `z d/dz` multiplies the coefficient of `z^(2m)` by `2m`. -/
theorem EvGood.theta_evSum {c : ℕ → ℂ} (hc : EvGood c) (z : ℂ) :
    z * deriv (evSum c) z = evSum (fun m => 2 * (m : ℂ) * c m) z := by
  have h := Complex.hasSum_deriv_of_summable_norm (hc.summable_norm (‖z‖ + 1))
    (F := fun m w => c m * w ^ (2 * m)) (U := Metric.ball 0 (‖z‖ + 1))
    (fun m => by fun_prop) Metric.isOpen_ball (fun m w hw => EvGood.bound m w hw)
    (z := z) (by simp)
  have h2 := (h.mul_left z)
  refine h2.unique ?_ 
  convert hc.theta.hasSum z using 2 with m
  rw [deriv_const_mul _ (by fun_prop), deriv_pow_field]
  rcases m with _ | m
  · simp
  · rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega, show 2 * (m + 1) = 2 * m + 1 + 1 by omega, pow_succ z (2 * m + 1)]
    push_cast
    ring

theorem evSum_add {c b : ℕ → ℂ} (hc : EvGood c) (hb : EvGood b) (z : ℂ) :
    evSum (fun m => c m + b m) z = evSum c z + evSum b z := by
  refine ((hc.add hb).hasSum z).unique ?_
  simpa only [add_mul] using (hc.hasSum z).add (hb.hasSum z)

theorem evSum_const_mul (c : ℕ → ℂ) (b z : ℂ) :
    evSum (fun m => b * c m) z = b * evSum c z := by
  simp only [evSum, mul_assoc, tsum_mul_left]

theorem EvGood.shift {c : ℕ → ℂ} (hc : EvGood c) : EvGood (fun m => c (m + 1)) := by
  obtain ⟨C, hC, h⟩ := hc
  refine ⟨C * (C + 1), by positivity, fun m => (h (m + 1)).trans ?_⟩
  have h1 : (m.factorial : ℝ) ≤ ((m + 1).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le (Nat.le_succ m)
  have h2 : C ^ (m + 1 + 1) ≤ (C * (C + 1)) ^ (m + 1) := by
    rw [mul_pow, pow_succ C (m + 1)]
    gcongr
    calc C ≤ C + 1 := by linarith
      _ ≤ (C + 1) ^ (m + 1) := le_self_pow₀ (by linarith) (by omega)
  gcongr

theorem EvGood.evSum_eq_add {c : ℕ → ℂ} (hc : EvGood c) (z : ℂ) :
    evSum c z = c 0 + z ^ 2 * evSum (fun m => c (m + 1)) z := by
  have h := (hc.hasSum z).summable.tsum_eq_zero_add
  unfold evSum
  rw [h, ← tsum_mul_left]
  simp only [mul_zero, pow_zero, mul_one]
  congr 2
  funext m
  rw [mul_add, pow_add]
  ring

theorem EvGood.iter {c : ℕ → ℂ} (hc : EvGood c) (i : ℕ) :
    EvGood (fun m => (∏ j ∈ Finset.range i, (2 * (m : ℂ) - j)) * c m) := by
  induction i with
  | zero => simpa using hc
  | succ i ih =>
    have h := ih.theta.add (ih.const_mul (-(i : ℂ)))
    convert h using 2 with m
    rw [Finset.prod_range_succ]
    ring

/-- `z^i (d/dz)^i` multiplies the coefficient of `z^(2m)` by `2m (2m-1) ⋯ (2m-i+1)`. -/
theorem EvGood.pow_mul_iteratedDeriv {c : ℕ → ℂ} (hc : EvGood c) (i : ℕ) (z : ℂ) :
    z ^ i * iteratedDeriv i (evSum c) z =
      evSum (fun m => (∏ j ∈ Finset.range i, (2 * (m : ℂ) - j)) * c m) z := by
  induction i generalizing z with
  | zero => simp
  | succ i ih =>
    have hd : Differentiable ℂ (iteratedDeriv i (evSum c)) :=
      hc.differentiable.contDiff.differentiable_iteratedDeriv i (WithTop.coe_lt_top _)
    have h1 := (hc.iter i).theta_evSum z
    rw [← funext ih] at h1
    rw [deriv_fun_mul (by fun_prop) (hd z), deriv_pow_field, ← iteratedDeriv_succ] at h1
    have h2 : z * ((i : ℂ) * z ^ (i - 1)) = i * z ^ i := by
      rcases i with _ | i
      · simp
      · rw [Nat.add_sub_cancel, pow_succ]; ring
    have h3 : evSum (fun m => (∏ j ∈ Finset.range (i + 1), (2 * (m : ℂ) - j)) * c m) z =
        evSum (fun m => 2 * (m : ℂ) * ((∏ j ∈ Finset.range i, (2 * (m : ℂ) - j)) * c m)) z
          + -(i : ℂ) * evSum (fun m => (∏ j ∈ Finset.range i, (2 * (m : ℂ) - j)) * c m) z := by
      rw [← evSum_const_mul, ← evSum_add (hc.iter i).theta ((hc.iter i).const_mul _)]
      congr 1
      funext m
      rw [Finset.prod_range_succ]
      ring
    rw [h3, ← h1, ← ih z, pow_succ]
    linear_combination -iteratedDeriv i (evSum c) z * h2

end EValues.Bessel
