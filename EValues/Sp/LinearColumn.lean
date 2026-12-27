import EValues.Sp.LinearSlice
import EValues.Sp.LinearDefs
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Transitivity
import TauCeti.RingTheory.Derivation.LocallyNilpotent

/-!
# Linear forms in the entries of one column of a symplectic matrix are prime

The vector fields of the transformations `u ↦ ω u y • z + ω u z • y`, `ω y z = 0`, of the symplectic
space, acting by left multiplication, connect the linear forms in the entries of one column of the
generic matrix of `Sp₂ₘ`, and these forms have no common zero. Hence all of them are prime.
-/

namespace EValues.Sp

open TauCeti TauCeti.Bialgebra Matrix

universe u

variable {k : Type u} [Field k] {m : ℕ}

/-- The element `y zᵀ J + z yᵀ J` of the symplectic Lie algebra. -/
def pair (y z : Fin (m + m) → k) : Matrix (Fin (m + m)) (Fin (m + m)) k :=
  vecMulVec y (z ᵥ* JFin m k) + vecMulVec z (y ᵥ* JFin m k)

theorem JFin_mul_transpose (R : Type*) [CommRing R] : JFin m R * (JFin m R)ᵀ = 1 := by
  rw [JFin_transpose, Matrix.mul_neg, JFin_mul_self, neg_neg]

theorem pair_mem (y z : Fin (m + m) → k) : pair y z * JFin m k + JFin m k * (pair y z)ᵀ = 0 := by
  have h (y : Fin (m + m) → k) : JFin m k *ᵥ (y ᵥ* JFin m k) = y := by
    rw [← mulVec_transpose, mulVec_mulVec, JFin_mul_transpose, one_mulVec]
  simp only [pair, add_mul, vecMulVec_mul, vecMul_vecMul, JFin_mul_self, transpose_add,
    transpose_vecMulVec, mul_add, mul_vecMulVec, h, vecMul_neg, vecMul_one, vecMulVec_neg]
  abel

theorem vecMul_pair (u y z : Fin (m + m) → k) : (u ᵥ* JFin m k) ᵥ* pair y z =
    (u ⬝ᵥ JFin m k *ᵥ y) • (z ᵥ* JFin m k) + (u ⬝ᵥ JFin m k *ᵥ z) • (y ᵥ* JFin m k) := by
  rw [pair, vecMul_add, vecMul_vecMulVec, vecMul_vecMulVec, dotProduct_mulVec, dotProduct_mulVec]

theorem pair_mul_self {y z : Fin (m + m) → k} (h : y ⬝ᵥ JFin m k *ᵥ z = 0) :
    pair y z * pair y z = 0 := by
  have h' : z ⬝ᵥ JFin m k *ᵥ y = 0 := by rw [dotProduct_JFin_mulVec_eq_neg, h, neg_zero]
  nth_rw 1 [pair]
  rw [add_mul, vecMulVec_mul, vecMulVec_mul, vecMul_pair, vecMul_pair, h, h',
    dotProduct_JFin_mulVec_self, dotProduct_JFin_mulVec_self]
  simp

theorem locNilp_of_sq {D : Derivation k (O k m) (O k m)}
    (h : ∀ p q, D (D (x k m p q)) = 0) : LocNilp D := by
  refine D.exists_iterate_eq_zero_of_adjoin_eq_top (adjoin_x k m) ?_
  rintro _ ⟨p, rfl⟩
  exact ⟨2, h _ _⟩

/-- The nilpotent elements of the symplectic Lie algebra act by left multiplication. -/
theorem exists_left_locNilp {y z : Fin (m + m) → k} (h : y ⬝ᵥ JFin m k *ᵥ z = 0) :
    ∃ D : Derivation k (O k m) (O k m), LocNilp D ∧
      ∀ p q, D (x k m p q) = ∑ r, pair y z p r • x k m r q := by
  obtain ⟨D, hD⟩ := exists_left (pair_mem y z)
  refine ⟨D, locNilp_of_sq fun p q ↦ ?_, hD⟩
  have h2 (p s) : ∑ r, pair y z p r * pair y z r s = 0 := by
    rw [← Matrix.mul_apply, pair_mul_self h, Matrix.zero_apply]
  rw [hD, map_sum]
  simp only [D.map_smul, hD, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, h2, zero_smul, Finset.sum_const_zero]

/-- The nilpotent elements of the symplectic Lie algebra act by right multiplication. -/
theorem exists_right_locNilp {y z : Fin (m + m) → k} (h : y ⬝ᵥ JFin m k *ᵥ z = 0) :
    ∃ d : Derivation k (O k m) (CounitAlgebra k (O k m) k), LocNilp (leftInvariantDerivation d) ∧
      (∀ p q, leftInvariantDerivation d (x k m p q) = ∑ r, pair y z r q • x k m p r) ∧
      ∀ p q, leftInvariantDerivation d (leftInvariantDerivation d (x k m p q)) = 0 := by
  obtain ⟨d, hd⟩ := exists_right (pair_mem y z)
  have h0 (p q) : leftInvariantDerivation d (leftInvariantDerivation d (x k m p q)) = 0 := by
    have h2 (s q) : ∑ r, pair y z r q * pair y z s r = 0 := by
      simp only [mul_comm (pair y z _ q)]
      rw [← Matrix.mul_apply, pair_mul_self h, Matrix.zero_apply]
    rw [hd, map_sum]
    simp only [Derivation.map_smul, hd, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, h2, zero_smul, Finset.sum_const_zero]
  exact ⟨d, locNilp_of_sq h0, hd, h0⟩

variable (k m) in
/-- The linear form `ω(y, X e_j)` in the entries of the column `j` of the generic matrix. -/
noncomputable def col (j : Fin (m + m)) : (Fin (m + m) → k) →ₗ[k] O k m where
  toFun y := ∑ p, (y ᵥ* JFin m k) p • x k m p j
  map_add' y z := by
    rw [add_vecMul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ ↦ by rw [Pi.add_apply, add_smul]
  map_smul' c y := by
    rw [smul_vecMul, RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun p _ ↦ by rw [Pi.smul_apply, smul_assoc]

theorem col_apply (j : Fin (m + m)) (y : Fin (m + m) → k) :
    col k m j y = ∑ p, (y ᵥ* JFin m k) p • x k m p j := rfl

/-- Every row vector is of the form `yᵀ J`. -/
theorem neg_vecMul_JFin_vecMul_JFin (r : Fin (m + m) → k) :
    (-(r ᵥ* JFin m k)) ᵥ* JFin m k = r := by
  rw [neg_vecMul, vecMul_vecMul, JFin_mul_self, vecMul_neg, vecMul_one, neg_neg]

theorem exists_JFin_ne_zero (j : Fin (m + m)) : ∃ i, JFin m k j i ≠ 0 := by
  by_contra! h
  have h1 := congrFun (congrFun (JFin_mul_transpose (m := m) k) j) j
  rw [Matrix.mul_apply, Finset.sum_eq_zero fun i _ ↦ by rw [h i, zero_mul], one_apply_eq] at h1
  exact zero_ne_one h1

/-- The linear forms in the entries of a column have no common zero. -/
theorem span_col (j : Fin (m + m)) : Ideal.span (Set.range (col k m j)) = ⊤ := by
  have hx (p) : x k m p j ∈ Ideal.span (Set.range (col k m j)) := by
    refine Ideal.subset_span ⟨-(Pi.single p 1 ᵥ* JFin m k), ?_⟩
    rw [col_apply, neg_vecMul_JFin_vecMul_JFin, Finset.sum_eq_single p]
    · rw [Pi.single_eq_same, one_smul]
    · exact fun q _ hq ↦ by rw [Pi.single_eq_of_ne hq, zero_smul]
    · exact fun h ↦ (h (Finset.mem_univ _)).elim
  obtain ⟨i, hi⟩ := exists_JFin_ne_zero (k := k) j
  have h := congrFun (congrFun (transpose_mul_JFin_mul_self (x_mul k m)) j) i
  rw [← JFin_map m (algebraMap k (O k m)), Matrix.map_apply] at h
  refine Ideal.eq_top_of_isUnit_mem _ ?_ ((isUnit_iff_ne_zero.2 hi).map (algebraMap k (O k m)))
  rw [← h, Matrix.mul_assoc, Matrix.mul_apply]
  exact sum_mem fun p _ ↦ Ideal.mul_mem_right _ _ (hx p)

/-- The points of `Sp₂ₘ` over `k`. -/
theorem exists_pt_of_mem (g : GLSymplecticFin m k) : ∃ y : O k m →ₐ[k] k,
    ∀ p q, y (x k m p q) = (g : GL (Fin (m + m)) k).1 p q :=
  exists_pt (GLSymplecticFin.mem_iff.1 g.2)

theorem map_col {A : Type*} [CommRing A] [Algebra k A] (y : O k m →ₐ[k] A) (j : Fin (m + m))
    (w : Fin (m + m) → k) : y (col k m j w) = ∑ p, (w ᵥ* JFin m k) p • y (x k m p j) := by
  rw [col_apply, map_sum]
  exact Finset.sum_congr rfl fun p _ ↦ map_smul _ _ _

theorem col_ne_zero {w : Fin (m + m) → k} (hw : w ≠ 0) (j : Fin (m + m)) : col k m j w ≠ 0 := by
  intro h
  obtain ⟨v, hv⟩ : ∃ v, w ⬝ᵥ JFin m k *ᵥ v ≠ 0 := by
    by_contra! h
    exact hw (nondegenerate_JFin.eq_zero_of_ortho h)
  have hv0 : v ≠ 0 := by rintro rfl; simp at hv
  obtain ⟨g, hg⟩ := GLSymplecticFin.exists_mulVec_eq (K := k) (x := Pi.single j 1) (y := v)
    (by simp) hv0
  obtain ⟨y, hy⟩ := exists_pt_of_mem g
  refine hv ?_
  have h1 := map_col y j w
  rw [h, map_zero] at h1
  rw [dotProduct_mulVec, ← hg, h1]
  exact Finset.sum_congr rfl fun p _ ↦ by simp [hy]

/-- **A non-zero linear form in the entries of one column is prime.** -/
theorem prime_col [CharZero k] {w : Fin (m + m) → k} (hw : w ≠ 0) (j : Fin (m + m)) :
    Prime (col k m j w) := by
  let ω : (Fin (m + m) → k) →ₗ[k] (Fin (m + m) → k) →ₗ[k] k := toLinearMap₂' k (JFin m k)
  have hω (a b) : ω a b = a ⬝ᵥ JFin m k *ᵥ b := toLinearMap₂'_apply' _ _ _
  refine prime_of_alternating ω (fun v ↦ by rw [hω, dotProduct_JFin_mulVec_self]) (fun w hw ↦ ?_)
    (col k m j) (span_col j) (fun y z hyz ↦ ?_) (col_ne_zero hw j)
  · by_contra! h
    exact hw (nondegenerate_JFin.eq_zero_of_ortho fun v ↦ by rw [← hω, h])
  · rw [hω] at hyz
    obtain ⟨D, hD, hDx⟩ := exists_left_locNilp hyz
    refine ⟨D, hD, fun u ↦ ?_⟩
    have h := vecMul_pair u y z
    rw [hω, hω, col_apply, map_sum, col_apply, col_apply]
    simp only [D.map_smul, hDx, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have h' := congrFun h r
    rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul] at h'
    rw [← Finset.sum_smul, ← add_smul, ← h']
    rfl

/-- The same for an arbitrary coefficient vector. -/
theorem prime_column [CharZero k] {r : Fin (m + m) → k} (hr : r ≠ 0) (j : Fin (m + m)) :
    Prime (∑ p, r p • x k m p j) := by
  have h := neg_vecMul_JFin_vecMul_JFin r
  rw [← h, ← col_apply]
  refine prime_col (fun h0 ↦ hr ?_) j
  rw [← h, h0, zero_vecMul]

end EValues.Sp
