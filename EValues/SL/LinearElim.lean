import EValues.SL.LinearDet

/-!
# Eliminating one variable from the generic matrix by a linear equation

If `N d a ≠ 0`, the equation `tr (N X) + c = 0` can be solved for the entry `(a, d)` of the generic
matrix `X`. The matrix `filled N c a d` is the generic matrix with this entry replaced by the
solution, over the polynomial ring in the other entries. It is the generic solution of the equation,
and `det - 1` is prime at it if the row `d` of `N` has a zero.
-/

namespace EValues.SL

open MvPolynomial Matrix

variable {k : Type*} [Field k] {n : ℕ}

/-- The entries of an `n × n` matrix other than the entry `(a, d)`. -/
abbrev Var (a d : Fin n) : Type := {p : Fin n × Fin n // p ≠ (a, d)}

/-- The generic matrix with the entry `(a, d)` replaced by `0`. -/
noncomputable def holed (k : Type*) [Field k] (a d : Fin n) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Var a d) k) :=
  of fun i j ↦ if h : (i, j) ≠ (a, d) then X ⟨(i, j), h⟩ else 0

/-- The solution of `tr (N X) + c = 0` for the entry `(a, d)` of `X`. -/
noncomputable def solution (N : Matrix (Fin n) (Fin n) k) (c : k) (a d : Fin n) :
    MvPolynomial (Var a d) k :=
  -C (N d a)⁻¹ * (C c + trace (N.map C * holed k a d))

/-- The generic matrix with the entry `(a, d)` replaced by the solution of `tr (N X) + c = 0`. -/
noncomputable def filled (N : Matrix (Fin n) (Fin n) k) (c : k) (a d : Fin n) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Var a d) k) :=
  holed k a d + single a d (solution N c a d)

variable {N : Matrix (Fin n) (Fin n) k} {c : k} {a d : Fin n}

theorem holed_of_ne {i j : Fin n} (h : (i, j) ≠ (a, d)) : holed k a d i j = X ⟨(i, j), h⟩ := by
  rw [holed, of_apply, dite_eq_left h]

theorem holed_self : holed k a d a d = 0 := by
  rw [holed, of_apply, dite_eq_right (by simp)]

theorem filled_of_ne {i j : Fin n} (h : (i, j) ≠ (a, d)) :
    filled N c a d i j = X ⟨(i, j), h⟩ := by
  rw [filled, Matrix.add_apply, holed_of_ne h, single_apply_of_ne, add_zero]
  rintro ⟨rfl, rfl⟩
  exact h rfl

theorem filled_self : filled N c a d a d = solution N c a d := by
  rw [filled, Matrix.add_apply, holed_self, single_apply_same, zero_add]

theorem trace_mul_filled (h : N d a ≠ 0) : trace (N.map C * filled N c a d) + C c = 0 := by
  have h1 : (C (N d a) : MvPolynomial (Var a d) k) * C (N d a)⁻¹ = 1 := by
    rw [← C_mul, mul_inv_cancel₀ h, C_1]
  rw [filled, mul_add, trace_add, trace_mul_single, map_apply, solution, op_smul_eq_mul]
  linear_combination (-(C c + trace (N.map C * holed k a d))) * h1

/-- The matrix `filled N c a d` is the generic solution of `tr (N X) + c = 0`. -/
theorem filled_map {B : Type*} [CommRing B] [Algebra k B] (h : N d a ≠ 0)
    (Z : Matrix (Fin n) (Fin n) B)
    (hZ : trace (N.map (algebraMap k B) * Z) + algebraMap k B c = 0) :
    (filled N c a d).map (aeval fun p : Var a d ↦ Z p.1.1 p.1.2) = Z := by
  set φ : MvPolynomial (Var a d) k →ₐ[k] B := aeval fun p : Var a d ↦ Z p.1.1 p.1.2 with hφ
  have hh : (holed k a d).map φ = Z - single a d (Z a d) := by
    ext i j
    by_cases hij : (i, j) = (a, d)
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hij
      simp [holed_self]
    · rw [map_apply, holed_of_ne hij, Matrix.sub_apply, single_apply_of_ne, sub_zero, hφ, aeval_X]
      rintro ⟨rfl, rfl⟩
      exact hij rfl
  have h1 : algebraMap k B (N d a)⁻¹ * algebraMap k B (N d a) = 1 := by
    rw [← map_mul, inv_mul_cancel₀ h, map_one]
  have hs : φ (solution N c a d) = Z a d := by
    have ht : φ (trace (N.map C * holed k a d)) =
        trace (N.map (algebraMap k B) * (holed k a d).map φ) := by
      rw [AddMonoidHom.map_trace φ, Matrix.map_mul, Matrix.map_map]
      congr 3
      ext i
      exact φ.commutes i
    rw [solution, map_mul, map_neg, map_add, ht, hh, mul_sub, trace_sub, trace_mul_single,
      op_smul_eq_mul, map_apply]
    have hC : ∀ r : k, φ (C r) = algebraMap k B r := φ.commutes
    rw [hC, hC]
    linear_combination (-algebraMap k B (N d a)⁻¹) * hZ + Z a d * h1
  ext i j
  by_cases hij : (i, j) = (a, d)
  · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hij
    rw [map_apply, filled_self, hs]
  · rw [map_apply, filled_of_ne hij, hφ, aeval_X]

/-- If `N d a ≠ 0` and `N d b = 0`, the polynomial `det - 1` is prime at the generic solution of
`tr (N X) + c = 0`. -/
theorem prime_det_filled {m : ℕ} {N : Matrix (Fin (m + 2)) (Fin (m + 2)) k} {c : k}
    {a b d : Fin (m + 2)} (hb : b ≠ a) (hN : N d b = 0) :
    Prime ((filled N c a d).det - 1) := by
  have hbd : (b, d) ≠ (a, d) := fun h ↦ hb (Prod.ext_iff.1 h).1
  let v : Var a d := ⟨(b, d), hbd⟩
  have hholed : ∀ i j, (i, j) ≠ (b, d) → holed k a d i j ∈ supported k ({v}ᶜ : Set (Var a d)) := by
    intro i j hij
    by_cases h : (i, j) = (a, d)
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
      rw [holed_self]
      exact zero_mem _
    · rw [holed_of_ne h, X_mem_supported]
      exact fun h' ↦ hij (Subtype.ext_iff.1 h')
  have hC : ∀ r : k, C r ∈ supported k ({v}ᶜ : Set (Var a d)) := fun r ↦
    Subalgebra.algebraMap_mem _ r
  have hsol : solution N c a d ∈ supported k ({v}ᶜ : Set (Var a d)) := by
    refine mul_mem (neg_mem (hC _)) (add_mem (hC _) (sum_mem fun i _ ↦ ?_))
    rw [diag_apply, Matrix.mul_apply]
    refine sum_mem fun j _ ↦ ?_
    by_cases h : (j, i) = (b, d)
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
      rw [map_apply, hN, C_0, zero_mul]
      exact zero_mem _
    · exact mul_mem (hC _) (hholed _ _ h)
  have hsub : ∀ i j, ((b.succAbove i, d.succAbove j) : Fin (m + 2) × Fin (m + 2)) ≠ (a, d) :=
    fun i j h ↦ Fin.succAbove_ne d j (Prod.ext_iff.1 h).2
  have hminor : (filled N c a d).submatrix b.succAbove d.succAbove =
      of fun i j ↦ X (⟨(b.succAbove i, d.succAbove j), hsub i j⟩ : Var a d) := by
    ext1 i j
    rw [submatrix_apply, filled_of_ne (hsub i j), of_apply]
  have key := irreducible_det_sub_C (A := filled N c a d) (a := b) (b := d) (v := v)
    (filled_of_ne hbd) ?_ ?_ 1 0 ?_ ?_
  · rw [← C_1]
    exact key.prime
  · intro i j hij
    by_cases h : (i, j) = (a, d)
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
      rwa [filled_self]
    · rw [filled_of_ne h, X_mem_supported]
      exact fun h' ↦ hij (Subtype.ext_iff.1 h')
  · rw [hminor]
    refine irreducible_det_X m (fun i j ↦ (⟨_, hsub i j⟩ : Var a d)) fun i j i' j' h ↦ ?_
    have h' := Prod.ext_iff.1 (Subtype.ext_iff.1 h)
    exact ⟨Fin.succAbove_right_injective h'.1, Fin.succAbove_right_injective h'.2⟩
  · rw [hminor, RingHom.map_det]
    refine det_eq_zero_of_row_eq_zero 0 fun j ↦ ?_
    simp
  · rw [RingHom.map_det, det_eq_zero_of_column_eq_zero (b.succAbove 0 |> fun _ ↦ d.succAbove 0)]
    · exact zero_ne_one
    · intro i
      have h : (i, d.succAbove 0) ≠ (a, d) := fun h ↦ Fin.succAbove_ne d 0 (Prod.ext_iff.1 h).2
      rw [RingHom.mapMatrix_apply, map_apply, filled_of_ne h, eval_X, Pi.zero_apply]

end EValues.SL
