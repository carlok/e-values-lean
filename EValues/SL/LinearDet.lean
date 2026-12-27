import Mathlib

/-!
# Irreducibility of determinants of matrices of variables

A determinant is of degree one in a variable that occurs in only one entry. If the corresponding
minor is irreducible, the determinant is irreducible as soon as the minor does not divide it.
-/

namespace EValues.SL

open MvPolynomial

variable {σ R : Type*} [CommRing R]

theorem det_mem_supported {ι : Type*} [Fintype ι] [DecidableEq ι] {s : Set σ}
    {A : Matrix ι ι (MvPolynomial σ R)} (hA : ∀ i j, A i j ∈ supported R s) :
    A.det ∈ supported R s := by
  rw [Matrix.det_apply']
  exact sum_mem fun g _ ↦ mul_mem (intCast_mem _ _) (prod_mem fun i _ ↦ hA _ _)

variable [IsDomain R]

theorem irreducible_det_sub_C {m : ℕ} {A : Matrix (Fin (m + 1)) (Fin (m + 1)) (MvPolynomial σ R)}
    {a b : Fin (m + 1)} {v : σ} (hv : A a b = X v)
    (hA : ∀ i j, (i, j) ≠ (a, b) → A i j ∈ supported R ({v}ᶜ : Set σ))
    (hC : Irreducible (A.submatrix a.succAbove b.succAbove).det) (e : R) (s : σ → R)
    (hs : eval s (A.submatrix a.succAbove b.succAbove).det = 0) (hs' : eval s A.det ≠ e) :
    Irreducible (A.det - C e) := by
  have hnot : ∀ p : MvPolynomial σ R, p ∈ supported R ({v}ᶜ : Set σ) → v ∉ p.vars := by
    intro p hp hv
    exact (mem_supported.1 hp hv) rfl
  have hminor : ∀ i : Fin (m + 1), (A.submatrix i.succAbove b.succAbove).det ∈ supported R ({v}ᶜ : Set σ) := by
    intro i
    refine det_mem_supported fun p q ↦ hA _ _ fun h ↦ ?_
    exact Fin.succAbove_ne b q (Prod.ext_iff.1 h).2
  set u : MvPolynomial σ R := (-1) ^ (a + b : ℕ) with hu
  have huu : IsUnit u := (isUnit_one.neg).pow _
  set f := u * (A.submatrix a.succAbove b.succAbove).det with hf
  set g := (∑ i, (-1) ^ ((a.succAbove i : Fin (m + 1)) + b : ℕ) * A (a.succAbove i) b *
    (A.submatrix (a.succAbove i).succAbove b.succAbove).det) - C e with hg
  have hdet : A.det - C e = f * X v + g := by
    rw [Matrix.det_succ_column A b, Fin.sum_univ_succAbove _ a, hv, hf, hg, hu]
    ring
  have hfi : Irreducible f := (irreducible_isUnit_mul huu).2 hC
  have hneg : ∀ j : ℕ, (-1 : MvPolynomial σ R) ^ j ∈ supported R ({v}ᶜ : Set σ) := fun j ↦
    pow_mem (neg_mem (one_mem _)) _
  rw [hdet]
  refine irreducible_mul_X_add f g v hfi.ne_zero (hnot _ (mul_mem (hneg _) (hminor _)))
    (hnot _ (sub_mem (sum_mem fun i _ ↦ mul_mem (mul_mem (hneg _) (hA _ _ fun h ↦ ?_))
      (hminor _)) (Subalgebra.algebraMap_mem _ e))) (hfi.isRelPrime_iff_not_dvd.2 ?_)
  · exact Fin.succAbove_ne a i (Prod.ext_iff.1 h).1
  · rintro ⟨q, hq⟩
    have h0 : eval s f = 0 := by rw [hf, map_mul, hs, mul_zero]
    have h1 := congrArg (eval s) hdet
    rw [hq] at h1
    simp only [map_sub, map_add, map_mul, h0, zero_mul, add_zero, eval_C] at h1
    exact hs' (sub_eq_zero.1 h1)

/-- The determinant of a square matrix of distinct variables is irreducible. -/
theorem irreducible_det_X (m : ℕ) (f : Fin (m + 1) → Fin (m + 1) → σ)
    (hf : ∀ i j i' j', f i j = f i' j' → i = i' ∧ j = j') :
    Irreducible (Matrix.of fun i j ↦ (X (f i j) : MvPolynomial σ R)).det := by
  classical
  induction m with
  | zero =>
    rw [Matrix.det_fin_one, Matrix.of_apply]
    exact (prime_X (R := R) (i := f 0 0)).irreducible
  | succ m ih =>
    -- a point where the minor vanishes and the determinant does not
    let Y : Matrix (Fin (m + 2)) (Fin (m + 2)) R := (Equiv.swap (0 : Fin (m + 2)) 1).permMatrix R
    let s : σ → R := Function.extend (fun p : Fin (m + 2) × Fin (m + 2) ↦ f p.1 p.2)
      (fun p ↦ Y p.1 p.2) 0
    have hinj : Function.Injective (fun p : Fin (m + 2) × Fin (m + 2) ↦ f p.1 p.2) :=
      fun p q h ↦ Prod.ext (hf _ _ _ _ h).1 (hf _ _ _ _ h).2
    have hsf : ∀ i j, s (f i j) = Y i j := fun i j ↦ hinj.extend_apply _ _ (i, j)
    have key := irreducible_det_sub_C (R := R) (A := Matrix.of fun i j ↦ X (f i j))
      (a := 0) (b := 0) (v := f 0 0) rfl ?_ ?_ 0 s ?_ ?_
    · simpa using key
    · intro i j hij
      rw [Matrix.of_apply, X_mem_supported]
      intro h
      obtain ⟨rfl, rfl⟩ := hf _ _ _ _ h
      exact hij rfl
    · exact ih (fun i j ↦ f (Fin.succAbove 0 i) (Fin.succAbove 0 j)) fun i j i' j' h ↦ by
        have := hf _ _ _ _ h
        exact ⟨Fin.succAbove_right_injective this.1, Fin.succAbove_right_injective this.2⟩
    · rw [RingHom.map_det]
      refine Matrix.det_eq_zero_of_row_eq_zero 0 fun j ↦ ?_
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.submatrix_apply,
        Matrix.of_apply, eval_X, hsf, Y, Fin.succAbove_zero]
      rw [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]
      simp [Fin.succ_ne_zero, eq_comm]
    · rw [RingHom.map_det]
      have : (eval s).mapMatrix (Matrix.of fun i j ↦ (X (f i j) : MvPolynomial σ R)) = Y := by
        ext i j
        simp [hsf]
      rw [this, Matrix.det_permutation]
      simp

end EValues.SL
