import Mathlib
import TauCeti.RingTheory.Derivation.TaylorExp

/-!
# The Taylor expansion of a locally nilpotent derivation modulo a prime ideal

For a locally nilpotent derivation `D` of a commutative `ℚ`-algebra `A` and an ideal `P`, the map
`a ↦ ∑ (class of Dⁿ a / n!) Xⁿ` from `A` to `(A ⧸ P)[X]` is a ring homomorphism. When `A` is a
domain, `P` is a prime ideal of height at most one and `D` does not map `P` to itself, it is
injective.
-/

namespace EValues

open Polynomial Finset

section

variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A] [Algebra ℚ A]
  (D : Derivation k A A) (hD : ∀ a, ∃ n, (⇑D)^[n] a = 0)

/-- The Taylor expansion as a ring homomorphism. -/
noncomputable abbrev taylorHom : A →+* A[X] := (D.taylorExpPolynomial hD : A →ₐ[k] A[X])

theorem coeff_taylorHom (a : A) (n : ℕ) :
    (taylorHom D hD a).coeff n = (n.factorial : ℚ)⁻¹ • (⇑D)^[n] a :=
  D.coeff_taylorExpPolynomial hD a n

theorem eval₂_taylorHom {B : Type*} [CommRing B] (g : A →+* B) (t : B) {a : A} {N : ℕ}
    (hN : (⇑D)^[N] a = 0) :
    eval₂ g t (taylorHom D hD a) =
      ∑ n ∈ range N, g ((n.factorial : ℚ)⁻¹ • (⇑D)^[n] a) * t ^ n := by
  have hsupp : (taylorHom D hD a).support ⊆ range N :=
    D.support_taylorExpPolynomial_subset_range hD hN
  rw [eval₂_eq_sum, Polynomial.sum_eq_of_subset _ (fun i ↦ by rw [map_zero, zero_mul]) hsupp]
  exact Finset.sum_congr rfl fun n _ ↦ by rw [coeff_taylorHom]

/-- The flow property: flowing for the time `t` and then for the time `s` is flowing for `t + s`. -/
theorem eval₂_eval₂_taylorHom {B : Type*} [CommRing B] [Algebra ℚ B] (g : A →+* B) (s t : B)
    (a : A) :
    eval₂ ((eval₂RingHom g t).comp (taylorHom D hD)) s (taylorHom D hD a) =
      eval₂ g (s + t) (taylorHom D hD a) := by
  obtain ⟨N, hN⟩ := hD a
  have hvan : ∀ n, N ≤ n → (⇑D)^[n] a = 0 := fun n hn ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [Function.iterate_add_apply, hN, iterate_map_zero]
  let F : ℕ → ℕ → B := fun n m ↦
    ((n.factorial : ℚ)⁻¹ * (m.factorial : ℚ)⁻¹) • (g ((⇑D)^[n + m] a) * (s ^ n * t ^ m))
  have h1 : ∀ n ∈ range N, ((eval₂RingHom g t).comp (taylorHom D hD))
      ((n.factorial : ℚ)⁻¹ • (⇑D)^[n] a) * s ^ n = ∑ m ∈ range (N - n), F n m := by
    intro n hn
    have hnN : (⇑D)^[N - n] ((⇑D)^[n] a) = 0 := by
      rw [← Function.iterate_add_apply]
      exact hvan _ (by omega)
    rw [map_rat_smul, RingHom.comp_apply, coe_eval₂RingHom, eval₂_taylorHom D hD g t hnN,
      Finset.smul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [map_rat_smul, ← Function.iterate_add_apply, add_comm m n]
    simp only [F, smul_mul_assoc, smul_smul]
    congr 1
    ring
  rw [eval₂_taylorHom D hD _ s hN, eval₂_taylorHom D hD g (s + t) hN, Finset.sum_congr rfl h1,
    ← Finset.sum_range_diag_flip]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [add_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hnj : n ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hn)
  simp only [F, Nat.add_sub_cancel' hnj, map_rat_smul]
  have hc : ((j.choose n : ℕ) : B) = ((j.choose n : ℕ) : ℚ) • (1 : B) := by
    rw [Nat.cast_smul_eq_nsmul, nsmul_eq_mul, mul_one]
  have hq : ((n.factorial : ℚ)⁻¹ * ((j - n).factorial : ℚ)⁻¹) =
      (j.factorial : ℚ)⁻¹ * (j.choose n : ℕ) := by
    have h0 : (j.factorial : ℚ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
    have h1 : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    have h2 : ((j - n).factorial : ℚ) ≠ 0 := by exact_mod_cast (j - n).factorial_ne_zero
    have h3 : (j.choose n : ℚ) * n.factorial * (j - n).factorial = j.factorial := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hnj
    field_simp
    linarith
  rw [hc, hq, mul_smul_comm, mul_smul_comm, mul_one, smul_mul_assoc, smul_smul,
    mul_comm (j.factorial : ℚ)⁻¹]

/-- Flowing for the time `t` and then for the time `-t` is the identity. -/
theorem eval₂_neg_taylorHom {B : Type*} [CommRing B] [Algebra ℚ B] (g : A →+* B) (t : B) (a : A) :
    eval₂ ((eval₂RingHom g t).comp (taylorHom D hD)) (-t) (taylorHom D hD a) = g a := by
  rw [eval₂_eval₂_taylorHom, neg_add_cancel, eval₂_at_zero, coeff_taylorHom]
  simp

/-- The Taylor expansion modulo the ideal `P`. -/
noncomputable def taylorMod (P : Ideal A) : A →+* (A ⧸ P)[X] :=
  (mapRingHom (Ideal.Quotient.mk P)).comp (taylorHom D hD)

theorem taylorMod_apply (P : Ideal A) (a : A) :
    taylorMod D hD P a = (taylorHom D hD a).map (Ideal.Quotient.mk P) := rfl

theorem taylorMod_eq (P : Ideal A) :
    taylorMod D hD P =
      (eval₂RingHom (C.comp (Ideal.Quotient.mk P)) X).comp (taylorHom D hD) := by
  ext1 a
  rw [taylorMod_apply, RingHom.comp_apply, coe_eval₂RingHom, Polynomial.map]

theorem taylorMod_injective [IsDomain A] (P : Ideal A) [P.IsPrime] (hP : P.height ≤ 1)
    (hmove : ∃ x ∈ P, D x ∉ P) : Function.Injective (taylorMod D hD P) := by
  rw [RingHom.injective_iff_ker_eq_bot]
  have hle : RingHom.ker (taylorMod D hD P) ≤ P := fun x hx ↦ by
    have := congrArg (fun p : (A ⧸ P)[X] ↦ p.coeff 0) (RingHom.mem_ker.1 hx)
    simp only [taylorMod_apply, coeff_map, coeff_taylorHom, coeff_zero] at this
    simpa [Ideal.Quotient.eq_zero_iff_mem] using this
  have hne : RingHom.ker (taylorMod D hD P) ≠ P := fun h ↦ by
    obtain ⟨x, hx, hDx⟩ := hmove
    rw [← h] at hx
    have := congrArg (fun p : (A ⧸ P)[X] ↦ p.coeff 1) (RingHom.mem_ker.1 hx)
    simp only [taylorMod_apply, coeff_map, coeff_taylorHom, coeff_zero] at this
    exact hDx (by simpa [Ideal.Quotient.eq_zero_iff_mem] using this)
  have hlt := lt_of_le_of_ne hle hne
  have : (RingHom.ker (taylorMod D hD P)).IsPrime := RingHom.ker_isPrime _
  have h := (Ideal.height_add_one_le_of_lt_of_isPrime hlt).trans hP
  rw [← Ideal.height_eq_zero_iff_eq_bot]
  have h' : (RingHom.ker (taylorMod D hD P)).height + 1 ≤ 0 + 1 := by simpa using h
  exact nonpos_iff_eq_zero.1 ((ENat.add_le_add_iff_right (by simp)).1 h')

end

/-- Naturality of the Taylor expansion. -/
theorem taylorHom_map {k A C : Type*} [CommRing k] [CommRing A] [Algebra k A] [Algebra ℚ A]
    [CommRing C] [Algebra k C] [Algebra ℚ C]
    (D : Derivation k A A) (hD : ∀ a, ∃ n, (⇑D)^[n] a = 0)
    (D' : Derivation k C C) (hD' : ∀ a, ∃ n, (⇑D')^[n] a = 0) (f : A →+* C)
    (hf : ∀ a, D' (f a) = f (D a)) (a : A) :
    taylorHom D' hD' (f a) = (taylorHom D hD a).map f := by
  ext n
  have h : (⇑D')^[n] (f a) = f ((⇑D)^[n] a) :=
    ((show Function.Semiconj f D D' from fun x ↦ (hf x).symm).iterate_right n a).symm
  rw [coeff_taylorHom, coeff_map, coeff_taylorHom, map_rat_smul, h]

end EValues
