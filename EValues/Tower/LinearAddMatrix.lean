import EValues.Tower.LinearAddAux
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Transvection

/-!
# Linear functions on groups of matrices that contain the root subgroups of `SLₙ`

Let `A` be the coordinate ring of a group with a homomorphism to `GLₙ`, given by the matrix `X` of
functions on it, and suppose that the root subgroups of `SLₙ` lift to `A`. If the non-zero linear
forms in the entries of one column of `X` are prime, then in every ring exhausted by coordinate rings
of groups that contains `A`, the elements `tr (M X) + ξ` are prime, for `M ≠ 0` and `ξ` a linear
combination of units. This covers `SLₙ` and `GLₙ`, `n ≥ 2`.
-/

namespace EValues

open TauCeti.Bialgebra Matrix

universe u

section Point

variable {k : Type*} [Field k] {n : ℕ}

/-- For a non-zero row vector `r` there is a matrix `h` of `SLₙ` such that `r h` vanishes at the
index `a` and not at `b`. -/
theorem exists_sl_vecMul {r : Fin n → k} (hr : r ≠ 0) {a b : Fin n} (hab : a ≠ b) :
    ∃ h : Matrix.SpecialLinearGroup (Fin n) k, (r ᵥ* h.1) a = 0 ∧ (r ᵥ* h.1) b ≠ 0 := by
  have htr (r : Fin n → k) {i j : Fin n} (hij : i ≠ j) (c : k) (q : Fin n) :
      (r ᵥ* (Matrix.SpecialLinearGroup.transvection hij c).1) q =
        r q + if q = j then r i * c else 0 := by
    rw [Matrix.SpecialLinearGroup.transvection_coe, vecMul_add, vecMul_one, Pi.add_apply]
    congr 1
    by_cases hq : q = j
    · subst hq; simp [vecMul, dotProduct, single_apply]
    · simp [vecMul, dotProduct, hq, Ne.symm hq]
  -- first make the entry `b` non-zero
  obtain ⟨h₁, h1⟩ : ∃ h : Matrix.SpecialLinearGroup (Fin n) k, (r ᵥ* h.1) b ≠ 0 := by
    by_cases hb : r b = 0
    · obtain ⟨p, hp⟩ := Function.ne_iff.mp hr
      have hpb : p ≠ b := by rintro rfl; exact hp hb
      exact ⟨Matrix.SpecialLinearGroup.transvection hpb 1, by simpa [htr, hb] using hp⟩
    · exact ⟨1, by simpa using hb⟩
  refine ⟨h₁ * Matrix.SpecialLinearGroup.transvection hab.symm
    (-(r ᵥ* h₁.1) a / (r ᵥ* h₁.1) b), ?_, ?_⟩
  · rw [Matrix.SpecialLinearGroup.coe_mul, ← vecMul_vecMul, htr, ite_eq_left rfl]
    field_simp
    ring
  · rw [Matrix.SpecialLinearGroup.coe_mul, ← vecMul_vecMul, htr, ite_eq_right hab.symm, add_zero]
    exact h1

/-- If the row `b` of `M` is not zero, there is a matrix `h` of `SLₙ` such that the entry `(b, a)` of
`M h` is zero and the trace of `M h` avoids a given value. -/
theorem exists_sl_trace_ne [CharZero k] {M : Matrix (Fin n) (Fin n) k} {a b : Fin n} (hab : a ≠ b)
    (hM : M b ≠ 0) (c : k) :
    ∃ h : Matrix.SpecialLinearGroup (Fin n) k, (M * h.1) b a = 0 ∧ (M * h.1).trace ≠ c := by
  obtain ⟨h, h1, h2⟩ := exists_sl_vecMul hM hab
  change (M * h.1) b a = 0 at h1
  change (M * h.1) b b ≠ 0 at h2
  generalize hN : M * h.1 = N at h1 h2
  have hba (t : k) (ht : t ≠ 0) :
      (M * (h * Matrix.SpecialLinearGroup.diag2n hab.symm t ht).1) b a = 0 := by
    rw [Matrix.SpecialLinearGroup.coe_mul, ← Matrix.mul_assoc, hN,
      Matrix.SpecialLinearGroup.diag2n_coe, mul_diagonal, h1, zero_mul]
  have htr (t : k) (ht : t ≠ 0) : (M * (h * Matrix.SpecialLinearGroup.diag2n hab.symm t ht).1).trace =
      N.trace + (t - 1) * N b b + (t⁻¹ - 1) * N a a := by
    rw [Matrix.SpecialLinearGroup.coe_mul, ← Matrix.mul_assoc, hN, Matrix.SpecialLinearGroup.diag2n_coe]
    have (i : Fin n) : (N * diagonal fun k ↦ if k = b then t else if k = a then t⁻¹ else 1) i i =
        N i i + (if i = b then (t - 1) * N i i else 0) + if i = a then (t⁻¹ - 1) * N i i else 0 := by
      rw [mul_diagonal]
      split_ifs with hb ha
      · exact (hab (ha.symm.trans hb)).elim
      all_goals ring
    simp only [trace, diag_apply, this, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
  by_contra! hcon
  have e1 := hcon _ (hba 1 one_ne_zero)
  have e2 := hcon _ (hba (-1) (neg_ne_zero.mpr one_ne_zero))
  have e3 := hcon _ (hba 2 two_ne_zero)
  rw [htr] at e1 e2 e3
  norm_num at e1 e2 e3
  apply h2
  linear_combination (2 / 3 : k) * e3 - (1 / 6 : k) * e2 - (1 / 2 : k) * e1

end Point

variable {k : Type u} [Field k] {n : ℕ} {A : Type u} [CommRing A] [HopfAlgebra k A]

/-- The matrix `X` of functions takes the value `1` at the identity, and the root subgroups of `SLₙ`
lift: the vector field of `Eᵢⱼ` sends `X` to `X Eᵢⱼ`. -/
structure HasRoots (k : Type u) [Field k] {n : ℕ} {A : Type u} [CommRing A] [HopfAlgebra k A]
    (X : Fin n → Fin n → A) : Prop where
  counit : ∀ p q, Bialgebra.counitAlgHom k A (X p q) = (1 : Matrix (Fin n) (Fin n) k) p q
  root : ∀ i j, i ≠ j → ∃ d : Derivation k A (CounitAlgebra k A k),
    LocNilp (leftInvariantDerivation d) ∧
      ∀ p q, leftInvariantDerivation d (X p q) = if q = j then X p i else 0

/-- Every matrix of `SLₙ` is the value of `X` at a product of values of one-parameter subgroups. -/
theorem HasRoots.exists_reach [CharZero k] {X : Fin n → Fin n → A} (hX : HasRoots k X)
    (g : Matrix.SpecialLinearGroup (Fin n) k) :
    ∃ z : A →ₐ[k] k, Reach k A k z ∧ ∀ p q, z (X p q) = g p q := by
  have step : ∀ (g : Matrix.SpecialLinearGroup (Fin n) k) (i j : Fin n) (hij : i ≠ j) (c : k),
      (∃ z : A →ₐ[k] k, Reach k A k z ∧ ∀ p q, z (X p q) = g p q) →
      ∃ z : A →ₐ[k] k, Reach k A k z ∧ ∀ p q, z (X p q) =
        (g * Matrix.SpecialLinearGroup.transvection hij c) p q := by
    rintro g i j hij c ⟨z, hr, hz⟩
    obtain ⟨d, hd, hdx⟩ := hX.root i j hij
    obtain ⟨y, hy⟩ := hd.exists_isFlow z c
    refine ⟨y, .step z hr d hd c y hy, fun p q => ?_⟩
    have h2 : (leftInvariantDerivation d)^[2] (X p q) = 0 := by
      change leftInvariantDerivation d (leftInvariantDerivation d (X p q)) = 0
      rw [hdx]
      split_ifs
      · rw [hdx, ite_eq_right hij]
      · exact map_zero _
    rw [hy _ 2 h2, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.transvection_coe,
      Matrix.mul_add, Matrix.mul_one, Matrix.add_apply]
    by_cases hq : q = j
    · subst hq
      simp [Finset.sum_range_succ, hdx, hz, mul_comm]
    · simp [Finset.sum_range_succ, hdx, hz, hq]
  have hg : g ∈ Subgroup.closure (Set.range (TransvectionStruct.toSpecialLinearGroup :
      TransvectionStruct (Fin n) k → Matrix.SpecialLinearGroup (Fin n) k)) := by
    rw [Matrix.SpecialLinearGroup.closure_range_toSpecialLinearGroup_eq_top_of_field]
    trivial
  induction hg using Subgroup.closure_induction_right with
  | one =>
    refine ⟨_, .one, fun p q => ?_⟩
    rw [AlgHom.comp_apply, hX.counit, Matrix.SpecialLinearGroup.coe_one, Matrix.one_apply]
    split_ifs <;> simp
  | mul_right g hg y hy ih =>
    obtain ⟨t, rfl⟩ := hy
    exact step g t.i t.j t.hij t.c ih
  | mul_inv_cancel g hg y hy ih =>
    obtain ⟨t, rfl⟩ := hy
    have : t.toSpecialLinearGroup⁻¹ = Matrix.SpecialLinearGroup.transvection t.hij (-t.c) := by
      rw [← Matrix.SpecialLinearGroup.transvection_inv]
      rfl
    rw [this]
    exact step g t.i t.j t.hij _ ih

theorem HopfTower.prime_incl_trace_add [IsAlgClosed k] [CharZero k] {E : Type u} [CommRing E]
    [IsDomain E] [Algebra k E] (T : HopfTower k E) {i : T.ι} (hn : 2 ≤ n) (e : A →ₐc[k] T.O i)
    (he : Function.Injective e) {X : Fin n → Fin n → A} (hX : HasRoots k X)
    (hprime : ∀ (r : Fin n → k) (a : Fin n), r ≠ 0 → Prime (∑ p, r p • X p a))
    {M : Matrix (Fin n) (Fin n) k} (hM : M ≠ 0) {ξ : E} (hξ : ξ ∈ unitSpan E) :
    Prime (T.incl i (e (∑ p, ∑ q, M p q • X q p)) + ξ) := by
  obtain ⟨b, hb⟩ : ∃ b, M b ≠ 0 := by
    by_contra! h
    exact hM (funext h)
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
  obtain ⟨a, hab⟩ := exists_ne b
  obtain ⟨d, hd, hdX⟩ := hX.root a b hab
  obtain ⟨d₁, hd₁, hdX₁⟩ := hX.root b a hab.symm
  have hcol (d : Derivation k A (CounitAlgebra k A k)) (q : Fin n) :
      leftInvariantDerivation d (∑ p, M b p • X p q) =
        ∑ p, M b p • leftInvariantDerivation d (X p q) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun p _ => Derivation.map_smul _ _ _
  refine T.prime_incl_add_of_linear_flow e he d hd (g := ∑ p, M b p • X p a) ?_ ?_
    (hprime _ _ hb) d₁ hd₁ ?_ ?_ (fun c => ?_) hξ
  · rw [map_sum, Finset.sum_eq_single b]
    · rw [hcol]
      exact Finset.sum_congr rfl fun p _ => by rw [hdX, ite_eq_left rfl]
    · intro q _ hq
      rw [map_sum]
      exact Finset.sum_eq_zero fun p _ => by rw [Derivation.map_smul, hdX, ite_eq_right hq, smul_zero]
    · exact fun h => (h (Finset.mem_univ _)).elim
  · rw [hcol]
    exact Finset.sum_eq_zero fun p _ => by rw [hdX, ite_eq_right hab, smul_zero]
  · rw [hcol]
    simp only [hdX₁, ite_true]
    exact (hprime _ _ hb).ne_zero
  · rw [hcol]
    simp only [hdX₁, ite_true]
    rw [hcol]
    exact Finset.sum_eq_zero fun p _ => by rw [hdX₁, ite_eq_right hab.symm, smul_zero]
  · obtain ⟨h, h1, h2⟩ := exists_sl_trace_ne hab hb c
    obtain ⟨z, hr, hz⟩ := hX.exists_reach h
    refine ⟨z, hr, ?_, ?_⟩
    · rw [map_sum, ← h1, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun p _ => by rw [map_smul, hz, smul_eq_mul]
    · convert h2 using 1
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, map_sum, map_smul, hz, smul_eq_mul]

end EValues
