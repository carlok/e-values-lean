import Mathlib

/-!
# The entire solutions of a linear differential equation with polynomial coefficients

For fixed polynomial coefficients the entire solutions of a non-zero linear differential equation form
a finite-dimensional complex vector space (`finite_sol`), so finitely many Taylor coefficients at the
origin determine a solution (`exists_determined`), and there are countably many solutions with Taylor
coefficients in a given countable set (`countable_sol`).
-/

open Polynomial Finset

namespace EValues.SolSpace

/-- An entire solution of `∑_{i ≤ M} q_i f^{(i)} = 0` whose derivatives of order less than `M` vanish at a
point where `q_M` does not vanish is zero. -/
theorem eq_zero_of_ode {M : ℕ} {q : ℕ → ℂ[X]} {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hode : ∀ z, ∑ i ∈ range (M + 1), (q i).eval z * iteratedDeriv i f z = 0) {c : ℂ}
    (hc : (q M).eval c ≠ 0) (h0 : ∀ i < M, iteratedDeriv i f c = 0) : f = 0 := by
  have hsm : ∀ i (n : ℕ), ContDiffAt ℂ n (iteratedDeriv i f) c := fun i n => by
    have h : ContDiff ℂ ((n + i : ℕ) : WithTop ℕ∞) f := hf.contDiff
    have h2 : ContDiff ℂ n (deriv^[i] f) := h.iterate_deriv' n i
    rw [iteratedDeriv_eq_iterate]
    exact h2.contDiffAt
  have hq : ∀ i (n : ℕ), ContDiffAt ℂ n (fun z => (q i).eval z) c := fun i n =>
    (q i).differentiable.contDiff.contDiffAt
  have hall : ∀ n, iteratedDeriv n f c = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    rcases lt_or_ge n M with hn | hn
    · exact h0 n hn
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hn
    have h1 : iteratedDeriv r (fun z => ∑ i ∈ range (M + 1), (q i).eval z * iteratedDeriv i f z) c = 0 := by
      have : (fun z => ∑ i ∈ range (M + 1), (q i).eval z * iteratedDeriv i f z) = fun _ => 0 := funext hode
      rw [this]; simp
    rw [iteratedDeriv_fun_sum fun i _ => (hq i r).mul (hsm i r)] at h1
    have h2 : ∀ i ∈ range (M + 1), iteratedDeriv r (fun z => (q i).eval z * iteratedDeriv i f z) c =
        if i = M then (q M).eval c * iteratedDeriv (M + r) f c else 0 := by
      intro i hi
      rw [iteratedDeriv_fun_mul (hq i r) (hsm i r)]
      have h3 : ∀ j, iteratedDeriv (r - j) (iteratedDeriv i f) c = iteratedDeriv (r - j + i) f c := by
        intro j
        simp only [iteratedDeriv_eq_iterate, Function.iterate_add_apply]
      simp only [h3]
      have hi' : i ≤ M := Nat.lt_succ_iff.mp (mem_range.mp hi)
      split_ifs with hiM
      · subst hiM
        rw [sum_eq_single 0]
        · simp [add_comm]
        · intro j hj hj0
          have := mem_range.mp hj
          rw [ih _ (by omega), mul_zero]
        · simp
      · refine sum_eq_zero fun j hj => ?_
        have := mem_range.mp hj
        rw [ih _ (by omega), mul_zero]
    rw [sum_congr rfl h2] at h1
    simpa [hc] using h1
  funext z
  rw [← Complex.taylorSeries_eq_of_entire' c z hf]
  simp [hall]

/-- The space of entire solutions. -/
def sol (M : ℕ) (q : ℕ → ℂ[X]) : Submodule ℂ (ℂ → ℂ) where
  carrier := {f | Differentiable ℂ f ∧
    ∀ z, ∑ i ∈ range (M + 1), (q i).eval z * iteratedDeriv i f z = 0}
  zero_mem' := ⟨differentiable_const 0, fun z => by
    refine sum_eq_zero fun i _ => ?_
    have : iteratedDeriv i (0 : ℂ → ℂ) z = 0 := by
      change iteratedDeriv i (fun _ => (0 : ℂ)) z = 0
      simp
    rw [this, mul_zero]⟩
  add_mem' := by
    rintro f g ⟨hf, hf'⟩ ⟨hg, hg'⟩
    refine ⟨hf.add hg, fun z => ?_⟩
    have : ∀ i, iteratedDeriv i (f + g) z = iteratedDeriv i f z + iteratedDeriv i g z := fun i =>
      iteratedDeriv_add hf.contDiff.contDiffAt hg.contDiff.contDiffAt
    simp only [this, mul_add, sum_add_distrib, hf', hg', add_zero]
  smul_mem' := by
    rintro a f ⟨hf, hf'⟩
    refine ⟨hf.const_smul a, fun z => ?_⟩
    have : ∀ i, iteratedDeriv i (a • f) z = a * iteratedDeriv i f z := fun i =>
      iteratedDeriv_const_smul hf.contDiff.contDiffAt a
    simp only [this, mul_left_comm _ a, ← mul_sum, hf', mul_zero]

/-- The derivatives at a point, as linear forms on the space of solutions. -/
noncomputable def der (M : ℕ) (q : ℕ → ℂ[X]) (c : ℂ) (n : ℕ) : sol M q →ₗ[ℂ] ℂ where
  toFun f := iteratedDeriv n f.1 c
  map_add' f g := iteratedDeriv_add f.2.1.contDiff.contDiffAt g.2.1.contDiff.contDiffAt
  map_smul' a f := iteratedDeriv_const_smul f.2.1.contDiff.contDiffAt a

theorem finite_sol {M : ℕ} {q : ℕ → ℂ[X]} (hq : q M ≠ 0) : Module.Finite ℂ (sol M q) := by
  obtain ⟨c, hc⟩ : ∃ c, (q M).eval c ≠ 0 := by
    by_contra! h
    exact hq (Polynomial.funext fun c => by simpa using h c)
  refine Module.Finite.of_injective (LinearMap.pi fun i : Fin M => der M q c i) ?_
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro f hf
  exact Subtype.ext (eq_zero_of_ode f.2.1 f.2.2 hc fun i hi => congrFun hf ⟨i, hi⟩)

/-- Finitely many Taylor coefficients at the origin determine a solution. -/
theorem exists_determined {M : ℕ} {q : ℕ → ℂ[X]} (hq : q M ≠ 0) :
    ∃ N : ℕ, ∀ f ∈ sol M q, (∀ n < N, iteratedDeriv n f 0 = 0) → f = 0 := by
  have := finite_sol hq
  let F : ℕ →o (Submodule ℂ (sol M q))ᵒᵈ :=
    ⟨fun N => OrderDual.toDual (⨅ n : Fin N, LinearMap.ker (der M q 0 n)), fun a b hab => by
      refine OrderDual.toDual_le_toDual.mpr (le_iInf fun n => ?_)
      exact iInf_le (fun n : Fin b => LinearMap.ker (der M q 0 n)) ⟨n.1, n.2.trans_le hab⟩⟩
  obtain ⟨N, hN⟩ := IsArtinian.monotone_stabilizes F
  refine ⟨N, fun f hf h0 => ?_⟩
  have hmem : ∀ m, (⟨f, hf⟩ : sol M q) ∈ (⨅ n : Fin m, LinearMap.ker (der M q 0 n)) := by
    have hNm : (⟨f, hf⟩ : sol M q) ∈ (⨅ n : Fin N, LinearMap.ker (der M q 0 n)) := by
      simp only [Submodule.mem_iInf, LinearMap.mem_ker]
      exact fun n => h0 n n.2
    intro m
    rcases le_total N m with h | h
    · have := OrderDual.toDual.injective (hN m h)
      rwa [← this]
    · simp only [Submodule.mem_iInf, LinearMap.mem_ker]
      exact fun n => h0 n (n.2.trans_le h)
  have hall : ∀ n, iteratedDeriv n f 0 = 0 := fun n => by
    have := hmem (n + 1)
    simp only [Submodule.mem_iInf, LinearMap.mem_ker] at this
    exact this ⟨n, n.lt_succ_self⟩
  funext z
  rw [← Complex.taylorSeries_eq_of_entire' 0 z hf.1]
  simp [hall]

/-- The solutions whose derivatives at the origin lie in a given countable set are countable. -/
theorem countable_sol {M : ℕ} {q : ℕ → ℂ[X]} (hq : q M ≠ 0) {A : Set ℂ} (hA : A.Countable) :
    {f | f ∈ sol M q ∧ ∀ n, iteratedDeriv n f 0 ∈ A}.Countable := by
  obtain ⟨N, hN⟩ := exists_determined hq
  refine Set.MapsTo.countable_of_injOn (f := fun f (n : Fin N) => iteratedDeriv n f 0)
    (t := Set.univ.pi fun _ => A) (fun f hf n _ => hf.2 n) ?_ (Set.countable_univ_pi fun _ => hA)
  intro f hf g hg hfg
  refine sub_eq_zero.mp (hN (f - g) (sub_mem hf.1 hg.1) fun n hn => ?_)
  have h1 : iteratedDeriv n f 0 = iteratedDeriv n g 0 := congrFun hfg ⟨n, hn⟩
  have h2 := (der M q 0 n).map_sub ⟨f, hf.1⟩ ⟨g, hg.1⟩
  change iteratedDeriv n (f - g) 0 = iteratedDeriv n f 0 - iteratedDeriv n g 0 at h2
  rw [h2, h1, sub_self]

/-- The derivatives at the origin of the sum of an exponential generating series. -/
theorem iteratedDeriv_zero_of_hasSum {a : ℕ → ℂ} {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hs : ∀ z : ℂ, HasSum (fun n => a n * z ^ n / (n.factorial : ℂ)) (f z)) (n : ℕ) :
    iteratedDeriv n f 0 = a n := by
  have h1 : HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℂ
      (fun n => a n / (n.factorial : ℂ))) 0 := by
    rw [hasFPowerSeriesAt_iff]
    refine Filter.Eventually.of_forall fun z => ?_
    convert hs z using 2 with n
    · rw [FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul]; ring
    · rw [zero_add]
  have h2 := (hf.analyticAt 0).hasFPowerSeriesAt
  have h3 := congrArg (fun p => p.coeff n) (h2.eq_formalMultilinearSeries h1)
  simp only [FormalMultilinearSeries.coeff_ofScalars] at h3
  exact (div_left_inj₀ (Nat.cast_ne_zero.mpr n.factorial_ne_zero)).mp h3

end EValues.SolSpace
