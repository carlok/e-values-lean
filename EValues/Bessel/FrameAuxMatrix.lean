import EValues.Bessel.FrameAuxBessel

/-!
# The matrix of solutions of Bessel's equation

`F(z) = [[J₀(z), g(z)], [zJ₀'(z), J₀(z) + z g'(z)]]` satisfies `zF' = BF - FM` with `B = [[0, 1], [-z², 0]]`,
`M = [[0, 1], [0, 0]]`, has determinant `1`, and `F(z) z^M = [[y₁, y₂], [zy₁', zy₂']]` for the solutions `y₁ = J₀` and
`y₂ = J₀ log z + g`.
-/

noncomputable section
namespace EValues.Bessel

/-- The entries of `F_α(z)`, as functions of `z`. -/
def besselEntry (α : ℂ) : Fin 2 → Fin 2 → ℂ → ℂ :=
  ![![fun z => J0 (α * z), fun z => g0 (α * z)],
    ![fun z => α * z * deriv J0 (α * z), fun z => J0 (α * z) + α * z * deriv g0 (α * z)]]

@[simp] theorem besselEntry_00 (α z : ℂ) : besselEntry α 0 0 z = J0 (α * z) := rfl
@[simp] theorem besselEntry_01 (α z : ℂ) : besselEntry α 0 1 z = g0 (α * z) := rfl
@[simp] theorem besselEntry_10 (α z : ℂ) : besselEntry α 1 0 z = α * z * deriv J0 (α * z) := rfl
@[simp] theorem besselEntry_11 (α z : ℂ) :
    besselEntry α 1 1 z = J0 (α * z) + α * z * deriv g0 (α * z) := rfl

theorem mul_deriv_rescale (f : ℂ → ℂ) (α z : ℂ) :
    z * deriv (fun w => f (α * w)) z = α * z * deriv f (α * z) := by
  rw [deriv_comp_mul_left α f z, smul_eq_mul]
  ring

theorem differentiable_theta_J0 : Differentiable ℂ (fun w => w * deriv J0 w) := by
  rw [funext theta_J0]; exact j0Coeff_good.theta.differentiable

theorem differentiable_theta_g0 : Differentiable ℂ (fun w => w * deriv g0 w) := by
  rw [funext theta_g0]; exact g0Coeff_good.theta.differentiable

/-- `z F_α' = B F_α - F_α M`, entry by entry. -/
theorem besselEntry_relation (α z : ℂ) (i j : Fin 2) :
    z * deriv (besselEntry α i j) z =
      (∑ l, (!![0, 1; -(α ^ 2 * z ^ 2), 0] : Matrix (Fin 2) (Fin 2) ℂ) i l * besselEntry α l j z) -
        ∑ l, besselEntry α i l z * (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ) l j := by
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j
  · change z * deriv (fun w => J0 (α * w)) z = _
    rw [mul_deriv_rescale]
    simp
  · change z * deriv (fun w => g0 (α * w)) z = _
    rw [mul_deriv_rescale]
    simp
  · change z * deriv (fun w => α * w * deriv J0 (α * w)) z = _
    rw [mul_deriv_rescale (fun w => w * deriv J0 w), theta_theta_J0]
    simp [mul_pow]
  · change z * deriv (fun w => J0 (α * w) + α * w * deriv g0 (α * w)) z = _
    rw [mul_deriv_rescale (fun w => J0 w + w * deriv g0 w),
      deriv_fun_add (differentiable_J0 _) (differentiable_theta_g0 _), mul_add, theta_theta_g0]
    simp
    ring

/-- `det F_α(z) = 1`. -/
theorem det_besselEntry (α z : ℂ) : (Matrix.of fun i j => besselEntry α i j z).det = 1 := by
  rw [Matrix.det_fin_two]
  exact (by simp : _ = _).trans (wronskian (α * z))

/-- `J₀(z) log z + g(z)` is a solution of Bessel's equation `z²y'' + zy' + z²y = 0`. -/
theorem bessel_second_solution {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    z ^ 2 * iteratedDeriv 2 (fun w => J0 w * Complex.log w + g0 w) z +
      z * deriv (fun w => J0 w * Complex.log w + g0 w) z + z ^ 2 * (J0 z * Complex.log z + g0 z) = 0 := by
  have dJ2 : Differentiable ℂ (deriv J0) := (differentiable_J0.contDiff (n := 2)).differentiable_deriv_two
  have dg2 : Differentiable ℂ (deriv g0) := (differentiable_g0.contDiff (n := 2)).differentiable_deriv_two
  have h1 (w : ℂ) (hw : w ∈ Complex.slitPlane) : HasDerivAt (fun w => J0 w * Complex.log w + g0 w)
      (deriv J0 w * Complex.log w + J0 w * w⁻¹ + deriv g0 w) w :=
    ((differentiable_J0 w).hasDerivAt.fun_mul (Complex.hasDerivAt_log hw)).fun_add (differentiable_g0 w).hasDerivAt
  have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero hz
  have h2 : deriv (deriv fun w => J0 w * Complex.log w + g0 w) z =
      deriv (deriv J0) z * Complex.log z + deriv J0 z * z⁻¹ + (deriv J0 z * z⁻¹ + J0 z * -(z ^ 2)⁻¹) +
        deriv (deriv g0) z := by
    have he : (deriv fun w => J0 w * Complex.log w + g0 w) =ᶠ[nhds z]
        fun w => deriv J0 w * Complex.log w + J0 w * w⁻¹ + deriv g0 w :=
      Filter.eventually_of_mem (Complex.isOpen_slitPlane.mem_nhds hz) fun w hw => (h1 w hw).deriv
    rw [he.deriv_eq]
    exact ((((dJ2 z).hasDerivAt.fun_mul (Complex.hasDerivAt_log hz)).fun_add
      ((differentiable_J0 z).hasDerivAt.fun_mul (hasDerivAt_inv hz0))).fun_add (dg2 z).hasDerivAt).deriv
  have eJ := theta_theta_J0 z
  have eg := theta_theta_g0 z
  rw [deriv_fun_mul (by fun_prop) (dJ2 z), deriv_id''] at eJ
  rw [deriv_fun_mul (by fun_prop) (dg2 z), deriv_id''] at eg
  rw [iteratedDeriv_succ, iteratedDeriv_one, h2, (h1 z hz).deriv]
  have e1 : z ^ 2 * (z ^ 2)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero 2 hz0)
  have e2 : z * z⁻¹ = 1 := mul_inv_cancel₀ hz0
  linear_combination Complex.log z * eJ + eg - J0 z * e1 + (J0 z + 2 * z * deriv J0 z) * e2

end EValues.Bessel
