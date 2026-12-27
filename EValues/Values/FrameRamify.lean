import Mathlib
import FormalAmbientDifferentialField
import FormalMatrixLogRemoval
import LaurentLogBasePoint
import Stage17RamifiedLaurentCoefficients

/-!
# Ramification of the base

For `m ≥ 1` the substitution `t ↦ t ^ m`, `ℓ ↦ ℓ` acts on Laurent polynomials (`powL`), on the base
`k[t, t⁻¹][ℓ]` (`powB`), on Laurent series (`powS`) and on the ambient field `k((t))(ℓ)` (`powR`). It
carries the derivation with `t' = t / N`, `ℓ' = 1` to the one with `t' = t / (N m)`, `ℓ' = 1`, and fixes
the point `t = 1`, `ℓ = 0`.
-/

noncomputable section

open StrictEUnit Polynomial

namespace EValues.Frame

section Base

variable (k : Type) [Field k] (m : ℕ)

/-- Multiplication of exponents by `m`. -/
def scale : ℤ →+ ℤ := AddMonoidHom.mulLeft (m : ℤ)

@[simp] theorem scale_apply (n : ℤ) : scale m n = m * n := rfl

theorem scale_injective {m : ℕ} (hm : m ≠ 0) : Function.Injective (scale m) := fun _ _ h =>
  mul_left_cancel₀ (Int.natCast_ne_zero.mpr hm) h

theorem scale_le {m : ℕ} (hm : m ≠ 0) (a b : ℤ) : scale m a ≤ scale m b ↔ a ≤ b :=
  mul_le_mul_iff_right₀ (by exact_mod_cast Nat.pos_of_ne_zero hm)

/-- `t ↦ t ^ m` on Laurent polynomials. -/
def powL : LaurentPolynomial k →ₐ[k] LaurentPolynomial k :=
  AddMonoidAlgebra.mapDomainAlgHom k k (scale m)

@[simp] theorem powL_single (n : ℤ) (a : k) :
    powL k m (AddMonoidAlgebra.single n a) = AddMonoidAlgebra.single (m * n) a := by
  rw [powL, AddMonoidAlgebra.mapDomainAlgHom_apply, AddMonoidAlgebra.mapDomain_single, scale_apply]

/-- `t ↦ t ^ m`, `ℓ ↦ ℓ` on the base. -/
def powB : LaurentLogBase k →ₐ[k] LaurentLogBase k := Polynomial.mapAlgHom (powL k m)

@[simp] theorem powB_C (p : LaurentPolynomial k) : powB k m (C p) = C (powL k m p) := by
  simp [powB]

@[simp] theorem powB_X : powB k m X = X := by simp [powB]

theorem powB_point (b : LaurentLogBase k) :
    laurentLogBasePoint k (powB k m b) = laurentLogBasePoint k b := by
  induction b using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | monomial j a =>
    rw [← C_mul_X_pow_eq_monomial]
    simp only [map_mul, map_pow, powB_C, powB_X, laurentLogBasePoint_C, laurentLogBasePoint_X]
    congr 1
    induction a using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add f g hf hg => simp only [map_add, hf, hg]
    | single n a => rw [powL_single, laurentEvaluateOne_single, laurentEvaluateOne_single]

theorem coordinateUnit_zpow (n : ℤ) :
    ((stage17_laurentCoordinateUnit k ^ n : (LaurentPolynomial k)ˣ) : LaurentPolynomial k) =
      LaurentPolynomial.T n := by
  have h (j : ℕ) : ((stage17_laurentCoordinateUnit k ^ (j : ℤ) : (LaurentPolynomial k)ˣ) :
      LaurentPolynomial k) = LaurentPolynomial.T j := by
    rw [zpow_natCast, Units.val_pow_eq_pow_val, stage17_laurentCoordinateUnit_val,
      LaurentPolynomial.T_pow, mul_one]
  obtain ⟨j, rfl | rfl⟩ := n.eq_nat_or_neg
  · exact h j
  · rw [zpow_neg]
    refine Units.inv_eq_of_mul_eq_one_right ?_
    rw [h, ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero]

theorem powerPullback_single (N : ℕ) (n : ℤ) (a : k) :
    stage17_laurentPowerPullback k N (AddMonoidAlgebra.single n a) =
      AddMonoidAlgebra.single (N * n) a := by
  rw [LaurentPolynomial.single_eq_C_mul_T, LaurentPolynomial.single_eq_C_mul_T,
    stage17_laurentPowerPullback, LaurentPolynomial.eval₂_C_mul_T, ← coordinateUnit_zpow k (N * n),
    zpow_mul, zpow_natCast]

theorem powB_pullback (N : ℕ) (b : LaurentPolynomial k) :
    powB k m (stage17_laurentBasePullback k N b) = stage17_laurentBasePullback k (N * m) b := by
  change powB k m (C (stage17_laurentPowerPullback k N b)) =
    C (stage17_laurentPowerPullback k (N * m) b)
  rw [powB_C]
  congr 1
  induction b using AddMonoidAlgebra.induction_linear with
  | zero => simp only [map_zero]
  | add f g hf hg => simp only [map_add, hf, hg]
  | single n a =>
    rw [powerPullback_single, powerPullback_single, powL_single]
    congr 1
    push_cast
    ring

end Base

section Ambient

variable (k : Type) [Field k] {m : ℕ} (hm : m ≠ 0)

/-- `t ↦ t ^ m` on Laurent series. -/
def powS : LaurentSeries k →ₐ[k] LaurentSeries k :=
  { HahnSeries.embDomainRingHom (scale m) (scale_injective hm) (scale_le hm) with
    commutes' := fun c => by
      simp only [LaurentSeries.algebraMap_apply]
      exact HahnSeries.embDomainRingHom_C }

theorem powS_coeff (x : LaurentSeries k) (n : ℤ) : (powS k hm x).coeff (m * n) = x.coeff n :=
  HahnSeries.embDomain_coeff

theorem powS_coeff_of_notMem (x : LaurentSeries k) (n : ℤ) (hn : ¬ (m : ℤ) ∣ n) :
    (powS k hm x).coeff n = 0 := by
  refine HahnSeries.embDomain_of_notMem_range ?_
  rintro ⟨a, rfl⟩
  exact hn ⟨a, rfl⟩

@[simp] theorem powS_single (n : ℤ) (a : k) :
    powS k hm (HahnSeries.single n a) = HahnSeries.single (m * n) a :=
  HahnSeries.embDomain_single

theorem powS_injective : Function.Injective (powS k hm) := HahnSeries.embDomain_injective

theorem powS_toSeries (p : LaurentPolynomial k) :
    powS k hm (laurentPolynomialToSeries p) = laurentPolynomialToSeries (powL k m p) := by
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | single n a =>
    rw [powL_single, laurentPolynomialToSeries_single, laurentPolynomialToSeries_single, powS_single]

/-- `t ↦ t ^ m`, `ℓ ↦ ℓ` on the ambient field. -/
def powR : RatFunc (LaurentSeries k) →ₐ[k] RatFunc (LaurentSeries k) :=
  RatFunc.mapAlgHom (Polynomial.mapAlgHom (powS k hm))
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
      (Polynomial.map_injective _ (powS_injective k hm)))

theorem powR_algebraMap (p : Polynomial (LaurentSeries k)) :
    powR k hm (algebraMap _ _ p) = algebraMap _ _ (Polynomial.mapAlgHom (powS k hm) p) := by
  have := RatFunc.map_apply_div (Polynomial.mapAlgHom (powS k hm))
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
      (Polynomial.map_injective _ (powS_injective k hm))) p 1
  simp only [map_one, div_one] at this
  exact this

@[simp] theorem powR_C (a : LaurentSeries k) : powR k hm (RatFunc.C a) = RatFunc.C (powS k hm a) := by
  rw [← RatFunc.algebraMap_C, powR_algebraMap, ← RatFunc.algebraMap_C]
  simp

@[simp] theorem powR_X : powR k hm RatFunc.X = RatFunc.X := by
  rw [← RatFunc.algebraMap_X, powR_algebraMap]
  simp

@[simp] theorem powR_base (b : LaurentLogBase k) :
    powR k hm (formalBaseEmbedding b) = formalBaseEmbedding (powB k m b) := by
  induction b using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
  | monomial j a =>
    rw [← C_mul_X_pow_eq_monomial]
    simp only [map_mul, map_pow, powB_C, powB_X, formalBaseEmbedding_C, formalBaseEmbedding_X,
      powR_C, powR_X, powS_toSeries]

theorem powS_euler (x : LaurentSeries k) :
    laurentEuler (powS k hm x) = HahnSeries.C (m : k) * powS k hm (laurentEuler x) := by
  ext n
  rw [laurentEuler_coeff, HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul]
  by_cases hd : (m : ℤ) ∣ n
  · obtain ⟨a, rfl⟩ := hd
    rw [powS_coeff, powS_coeff, laurentEuler_coeff]
    push_cast
    ring
  · rw [powS_coeff_of_notMem k hm _ _ hd, powS_coeff_of_notMem k hm _ _ hd, mul_zero, mul_zero]

variable [CharZero k]

omit [CharZero k] in
theorem coeff_one_of_ne {n : ℤ} (hn : n ≠ 0) : (1 : LaurentPolynomial k).coeff n = 0 := by
  rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, ite_eq_right hn]

theorem manuscript_X (N : ℕ) :
    manuscriptBaseDerivation (k := k) N (Polynomial.X : LaurentLogBase k) = 1 := by
  ext j n
  rw [manuscriptBaseDerivation_coeff]
  rcases j with _ | _ | j
  · simp [Polynomial.coeff_X]
  · by_cases hn : n = 0
    · subst hn; simp [Polynomial.coeff_X, Polynomial.coeff_one]
    · simp [Polynomial.coeff_X, Polynomial.coeff_one, coeff_one_of_ne k hn]
  · simp [Polynomial.coeff_X, Polynomial.coeff_one]

theorem ambient_X (N : ℕ) (hN : N ≠ 0) :
    formalAmbientDerivation (k := k) N hN RatFunc.X = 1 := by
  rw [← formalBaseEmbedding_X, formalBaseEmbedding_differential, manuscript_X, map_one]

theorem powR_derivation_C (N : ℕ) (hN : N ≠ 0) (a : LaurentSeries k) :
    formalAmbientDerivation (N * m) (mul_ne_zero hN hm) (powR k hm (RatFunc.C a)) =
      powR k hm (formalAmbientDerivation N hN (RatFunc.C a)) := by
  have hm' : (m : k) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have hC (c : k) : RatFunc.C (HahnSeries.C c : LaurentSeries k) =
      algebraMap k (RatFunc (LaurentSeries k)) c := by
    rw [← RatFunc.algebraMap_C]
    exact seriesRationalScalar_eq_algebraMap c
  rw [powR_C, stage17_formalAmbientDerivation_C, stage17_formalAmbientDerivation_C, map_mul,
    AlgHom.commutes, powR_C, powS_euler, map_mul, hC, ← mul_assoc, ← map_mul]
  congr 2
  rw [Nat.cast_mul, mul_inv, mul_assoc, inv_mul_cancel₀ hm', mul_one]

/-- Ramification carries the derivation `δ_N` to `δ_{N m}`. -/
theorem powR_derivation (N : ℕ) (hN : N ≠ 0) (x : RatFunc (LaurentSeries k)) :
    formalAmbientDerivation (N * m) (mul_ne_zero hN hm) (powR k hm x) =
      powR k hm (formalAmbientDerivation N hN x) := by
  have hp (p : Polynomial (LaurentSeries k)) :
      formalAmbientDerivation (N * m) (mul_ne_zero hN hm) (powR k hm (algebraMap _ _ p)) =
        powR k hm (formalAmbientDerivation N hN (algebraMap _ _ p)) := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add, hp, hq]
    | monomial j a =>
      rw [← C_mul_X_pow_eq_monomial]
      simp only [map_mul, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
      simp only [Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, map_add, map_mul, map_pow,
        map_nsmul, powR_X, ambient_X, map_one]
      rw [powR_derivation_C k hm N hN a]
  induction x using RatFunc.induction_on with
  | f p q hq =>
    rw [map_div₀, Derivation.leibniz_div, Derivation.leibniz_div]
    simp only [smul_eq_mul, map_mul, map_sub, map_pow, map_inv₀, hp]

include hm in
theorem powB_derivation (N : ℕ) (hN : N ≠ 0) (b : LaurentLogBase k) :
    powB k m (manuscriptBaseDerivation N b) = manuscriptBaseDerivation (N * m) (powB k m b) := by
  apply formalBaseEmbedding_injective
  rw [← formalBaseEmbedding_differential _ (mul_ne_zero hN hm), ← powR_base k hm, ← powR_base k hm,
    powR_derivation k hm N hN, formalBaseEmbedding_differential N hN]

end Ambient

section Entire

variable (k : Subfield ℂ) {m : ℕ} (hm : m ≠ 0)

theorem entireLaurent_coeff_nat (f : subfieldEntireFunctionAlgebra k) (n : ℕ) :
    (((stage14_subfieldEntireLaurentAlgHom k f).coeff (n : ℤ) : k) : ℂ) =
      entireCauchyCoefficient f.val.val n := by
  rw [stage14_subfieldEntireLaurentAlgHom_apply, HahnSeries.ofPowerSeries_apply_coeff]
  simp [subfieldEntireTaylorSeries]

theorem entireLaurent_coeff_neg (f : subfieldEntireFunctionAlgebra k) (n : ℤ) (hn : n < 0) :
    (stage14_subfieldEntireLaurentAlgHom k f).coeff n = 0 := by
  rw [stage14_subfieldEntireLaurentAlgHom_apply]
  refine HahnSeries.embDomain_of_notMem_range ?_
  rintro ⟨a, rfl⟩
  exact absurd hn (not_lt.mpr (Int.natCast_nonneg _))

/-- Ramification of the Taylor series of an entire function. -/
theorem powS_entire (f : subfieldEntireFunctionAlgebra k) :
    powS k hm (stage14_subfieldEntireLaurentAlgHom k f) =
      stage14_subfieldEntireLaurentAlgHom k (stage17_arithmeticPowerPullback k m hm f) := by
  have hc (j : ℕ) : entireCauchyCoefficient (stage17_arithmeticPowerPullback k m hm f).val.val j =
      if m ∣ j then entireCauchyCoefficient f.val.val (j / m) else 0 :=
    stage17_entirePowerPullback_coefficient m hm f.val j
  ext n
  by_cases hn : n < 0
  · rw [entireLaurent_coeff_neg k _ n hn]
    by_cases hd : (m : ℤ) ∣ n
    · obtain ⟨a, rfl⟩ := hd
      rw [powS_coeff, entireLaurent_coeff_neg]
      by_contra ha
      exact absurd hn (not_lt.mpr (mul_nonneg (Int.natCast_nonneg _) (not_lt.mp ha)))
    · exact congrArg _ (powS_coeff_of_notMem k hm _ n hd)
  · obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp hn)
    rw [entireLaurent_coeff_nat, hc]
    split_ifs with hd
    · obtain ⟨a, rfl⟩ := hd
      rw [Nat.cast_mul, powS_coeff, entireLaurent_coeff_nat,
        Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hm)]
    · rw [powS_coeff_of_notMem k hm _ _ (by exact_mod_cast hd)]
      rfl

theorem pullback_pullback (N : ℕ) (hN : N ≠ 0) (f : subfieldEntireFunctionAlgebra k) :
    stage17_arithmeticPowerPullback k m hm (stage17_arithmeticPowerPullback k N hN f) =
      stage17_arithmeticPowerPullback k (N * m) (mul_ne_zero hN hm) f := by
  apply Subtype.ext
  apply Subtype.ext
  funext z
  change f.val.val ((z ^ m) ^ N) = f.val.val (z ^ (N * m))
  rw [← pow_mul, mul_comm]

theorem ramified_apply (N : ℕ) (hN : N ≠ 0) (f : subfieldEntireFunctionAlgebra k) :
    stage17_ramifiedEntireFormalAlgHom k N hN f = RatFunc.C (stage14_subfieldEntireLaurentAlgHom k
      (stage17_arithmeticPowerPullback k N hN f)) := rfl

theorem powR_entire (N : ℕ) (hN : N ≠ 0) (f : subfieldEntireFunctionAlgebra k) :
    powR k hm (stage17_ramifiedEntireFormalAlgHom k N hN f) =
      stage17_ramifiedEntireFormalAlgHom k (N * m) (mul_ne_zero hN hm) f := by
  rw [ramified_apply, ramified_apply, powR_C, powS_entire, pullback_pullback]

end Entire

end EValues.Frame
