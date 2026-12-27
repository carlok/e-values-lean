import EValues.GSp.Push
import EValues.Sp.Linear
import EValues.Sp.LinearReach

/-!
# Groups of matrices that contain `Sp₂ₘ`

Let `A` be the coordinate ring of a group `G` with a representation of dimension `2m`, given by the
matrix `X` of functions on `G`, and let `Sp₂ₘ → G` be a homomorphism on which this representation
restricts to the standard one. Examples are `Sp₂ₘ`, `𝔾ₘ·Sp₂ₘ`, `SL₂ₘ`, `GL₂ₘ`. If `G` is connected, then
the non-zero linear forms in the entries of one column of `X` are prime. No equation for `X` is used:
the root subgroups of `Sp₂ₘ` act on the columns of `X⁻¹`, whose entries generate the unit ideal, and
the antipode carries the result to the columns of `X`.
-/

namespace EValues

open TauCeti TauCeti.Bialgebra Matrix TensorProduct

universe u

/-- `X` is the matrix of a representation of the group with coordinate ring `A`, and `p` is the
comorphism of a homomorphism from `Sp₂ₘ` to this group, on which the representation restricts to the
standard one. -/
structure SpMatrix {k : Type u} [Field k] {m : ℕ} {A : Type u} [CommRing A] [HopfAlgebra k A]
    (p : A →ₐc[k] Sp.O k m) (X : Fin (m + m) → Fin (m + m) → A) : Prop where
  comul : ∀ i j, Coalgebra.comul (R := k) (X i j) = ∑ r, X i r ⊗ₜ[k] X r j
  map : ∀ i j, p (X i j) = Sp.x k m i j

namespace SpMatrix

variable {k : Type u} [Field k] {m : ℕ} {A : Type u} [CommRing A] [HopfAlgebra k A]
  {p : A →ₐc[k] Sp.O k m} {X : Fin (m + m) → Fin (m + m) → A}

theorem counit (h : SpMatrix p X) (i j : Fin (m + m)) : Coalgebra.counit (R := k) (X i j) =
    (1 : Matrix (Fin (m + m)) (Fin (m + m)) k) i j := by
  rw [← CoalgHomClass.counit_comp_apply p, h.map]
  exact Sp.counit_x i j

theorem algebraMap_counit (h : SpMatrix p X) (i j : Fin (m + m)) :
    algebraMap k A (Coalgebra.counit (R := k) (X i j)) =
      (1 : Matrix (Fin (m + m)) (Fin (m + m)) A) i j := by
  rw [h.counit, Matrix.one_apply, Matrix.one_apply]
  split_ifs <;> simp

/-- The antipode sends `X` to the inverse matrix. -/
theorem mul_antipode (h : SpMatrix p X) :
    Matrix.of X * (Matrix.of X).map (HopfAlgebra.antipode k) = 1 := by
  ext i j
  have h1 := HopfAlgebra.mul_antipode_lTensor_comul_apply (R := k) (X i j)
  rw [h.comul, map_sum, map_sum, h.algebraMap_counit] at h1
  rw [← h1, Matrix.mul_apply]
  rfl

theorem antipode_mul (h : SpMatrix p X) :
    (Matrix.of X).map (HopfAlgebra.antipode k) * Matrix.of X = 1 :=
  mul_eq_one_comm.1 h.mul_antipode

/-- A tangent vector of `Sp₂ₘ` with the vector field `x ↦ x P` gives the vector field `X ↦ X P`. -/
theorem leftInvariantDerivation_push (h : SpMatrix p X)
    {d : Derivation k (Sp.O k m) (CounitAlgebra k (Sp.O k m) k)}
    {P : Matrix (Fin (m + m)) (Fin (m + m)) k}
    (hd : ∀ i j, leftInvariantDerivation d (Sp.x k m i j) = ∑ r, P r j • Sp.x k m i r)
    (i j : Fin (m + m)) :
    leftInvariantDerivation (derivationComp (B := k) p d) (X i j) = ∑ r, P r j • X i r := by
  have h1 (r) : CounitAlgebra.algEquivSelf k A k (derivationComp (B := k) p d (X r j)) = P r j := by
    rw [← counit_leftInvariantDerivation, ← CoalgHomClass.counit_comp_apply p,
      BialgHom.map_leftInvariantDerivation, h.map, hd, map_sum, Finset.sum_eq_single r]
    · have h2 : Coalgebra.counit (R := k) (Sp.x k m r r) =
          (1 : Matrix (Fin (m + m)) (Fin (m + m)) k) r r := Sp.counit_x r r
      rw [map_smul, h2, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    · intro s _ hs
      have h2 : Coalgebra.counit (R := k) (Sp.x k m r s) =
          (1 : Matrix (Fin (m + m)) (Fin (m + m)) k) r s := Sp.counit_x r s
      rw [map_smul, h2, Matrix.one_apply_ne hs.symm, smul_zero]
    · exact fun h ↦ (h (Finset.mem_univ _)).elim
  rw [leftInvariantDerivation_apply, h.comul, map_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [LinearMap.tensorComponent_tmul, ← h1 r]
  rfl

/-- If a derivation sends `X` to `X P`, it sends `X⁻¹` to `-P X⁻¹`. -/
theorem derivation_antipode (h : SpMatrix p X) {D : Derivation k A A}
    {P : Matrix (Fin (m + m)) (Fin (m + m)) k} (hD : ∀ i j, D (X i j) = ∑ r, P r j • X i r)
    (i j : Fin (m + m)) : D (HopfAlgebra.antipode k (X i j)) =
      -∑ r, P i r • HopfAlgebra.antipode k (X r j) := by
  let S : Matrix (Fin (m + m)) (Fin (m + m)) A := (Matrix.of X).map (HopfAlgebra.antipode k)
  have h3 : Matrix.of X * S.map D + Matrix.of X * P.map (algebraMap k A) * S = 0 := by
    ext i j
    have h1 := congrArg D (congrFun (congrFun h.mul_antipode i) j)
    have h0 : D ((1 : Matrix (Fin (m + m)) (Fin (m + m)) A) i j) = 0 := by
      rw [Matrix.one_apply]
      split_ifs
      · exact D.map_one_eq_zero
      · exact map_zero _
    rw [h0, Matrix.mul_apply, map_sum] at h1
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_add_distrib,
      Matrix.zero_apply, ← h1]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have h2 : D (X i r) = (Matrix.of X * P.map (algebraMap k A)) i r := by
      rw [hD, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun s _ ↦ by
        rw [Algebra.smul_def, mul_comm, Matrix.of_apply, Matrix.map_apply]
    rw [D.leibniz, smul_eq_mul, smul_eq_mul, Matrix.of_apply, h2, mul_comm (S r j)]
    rfl
  have h4 : S.map D = -(P.map (algebraMap k A) * S) := by
    have h5 := congrArg (S * ·) h3
    simp only [mul_add, ← Matrix.mul_assoc, S, h.antipode_mul, one_mul, mul_zero] at h5
    exact eq_neg_of_add_eq_zero_left h5
  have h6 := congrFun (congrFun h4 i) j
  rw [Matrix.neg_apply, Matrix.mul_apply] at h6
  refine h6.trans (congrArg Neg.neg (Finset.sum_congr rfl fun r _ ↦ ?_))
  rw [Algebra.smul_def]
  rfl

/-- **The non-zero linear forms in the entries of one column are prime.** -/
theorem prime_column [CharZero k] [IsDomain A] (h : SpMatrix p X) {r : Fin (m + m) → k} (hr : r ≠ 0)
    (j : Fin (m + m)) : Prime (∑ i, r i • X i j) := by
  -- the linear forms in the entries of the column `j` of `X⁻¹`
  let L : (Fin (m + m) → k) →ₗ[k] A :=
    (Fintype.linearCombination k fun i ↦ HopfAlgebra.antipode k (X i j)) ∘ₗ
      (JFin m k).vecMulLinear
  have hL (w) : L w = ∑ i, (w ᵥ* JFin m k) i • HopfAlgebra.antipode k (X i j) := rfl
  have hS (w) : HopfAlgebra.antipode k (L w) = ∑ i, (w ᵥ* JFin m k) i • X i j := by
    rw [hL, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, TauCeti.HopfAlgebra.antipode_antipode]
  let ω : (Fin (m + m) → k) →ₗ[k] (Fin (m + m) → k) →ₗ[k] k := toLinearMap₂' k (JFin m k)
  have hω (a b) : ω a b = a ⬝ᵥ JFin m k *ᵥ b := toLinearMap₂'_apply' _ _ _
  have hprime (w) (hw : w ≠ 0) : Prime (L w) := by
    refine prime_of_alternating ω (fun v ↦ by rw [hω, dotProduct_JFin_mulVec_self]) (fun w hw ↦ ?_)
      L ?_ (fun y z hyz ↦ ?_) (fun h0 ↦ ?_)
    · by_contra! h
      exact hw (nondegenerate_JFin.eq_zero_of_ortho fun v ↦ by rw [← hω, h])
    · -- no common zero, since `X X⁻¹ = 1`
      have h1 := congrFun (congrFun h.mul_antipode j) j
      rw [Matrix.one_apply_eq, Matrix.mul_apply] at h1
      rw [Ideal.eq_top_iff_one, ← h1]
      refine sum_mem fun i _ ↦ Ideal.mul_mem_left _ _
        (Ideal.subset_span ⟨-(Pi.single i 1 ᵥ* JFin m k), ?_⟩)
      rw [hL, Sp.neg_vecMul_JFin_vecMul_JFin, Finset.sum_eq_single i]
      · rw [Pi.single_eq_same, one_smul]
        rfl
      · exact fun q _ hq ↦ by rw [Pi.single_eq_of_ne hq, zero_smul]
      · exact fun h ↦ (h (Finset.mem_univ _)).elim
    · rw [hω] at hyz
      obtain ⟨d, hd, hdx, -⟩ := Sp.exists_right_locNilp (k := k) (y := -y) (z := z)
        (by rw [neg_dotProduct, hyz, neg_zero])
      refine ⟨leftInvariantDerivation (derivationComp (B := k) p d), hd.push p, fun u ↦ ?_⟩
      have h1 := h.derivation_antipode (h.leftInvariantDerivation_push hdx)
      have h2 := Sp.vecMul_pair u (-y) z
      have h3 (r) : ∑ i, (u ᵥ* JFin m k) i * Sp.pair (-y) z i r =
          ((u ᵥ* JFin m k) ᵥ* Sp.pair (-y) z) r := rfl
      rw [hL, map_sum]
      simp only [Derivation.map_smul, h1, smul_neg, Finset.sum_neg_distrib, Finset.smul_sum,
        smul_smul]
      rw [Finset.sum_comm]
      simp only [← Finset.sum_smul, h3, h2]
      rw [hL, hL, hω, hω, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [smul_smul, smul_smul, ← add_smul, ← neg_smul]
      congr 1
      simp only [mulVec_neg, dotProduct_neg, neg_vecMul, Pi.add_apply, Pi.smul_apply, Pi.neg_apply,
        smul_eq_mul]
      ring
    · -- the restriction to `Sp₂ₘ` is not zero
      have h1 := congrArg p (hS w)
      rw [h0, map_zero, map_zero, map_sum] at h1
      refine Sp.col_ne_zero hw j ?_
      rw [Sp.col_apply, h1]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, h.map]
  have h5 := Sp.neg_vecMul_JFin_vecMul_JFin r
  have h6 : ∑ i, r i • X i j =
      TauCeti.HopfAlgebra.antipodeAlgEquiv (R := k) (L (-(r ᵥ* JFin m k))) := by
    rw [TauCeti.HopfAlgebra.antipodeAlgEquiv_apply, hS, h5]
  rw [h6]
  exact (MulEquiv.prime_iff _).2 (hprime _ fun h0 ↦ hr (by rw [← h5, h0, zero_vecMul]))

/-- The long root vector of `e_j`: the vector field `X ↦ X e_j e_jᵀ J` is locally nilpotent. -/
theorem exists_long_root [CharZero k] (h : SpMatrix p X) (j : Fin (m + m)) :
    ∃ d : Derivation k A (CounitAlgebra k A k), LocNilp (leftInvariantDerivation d) ∧
      ∀ a b, leftInvariantDerivation d (X a b) = JFin m k j b • X a j := by
  obtain ⟨d, hd, hdx, -⟩ := Sp.exists_long_root (k := k) j
  refine ⟨derivationComp (B := k) p d, hd.push p, fun a b ↦ ?_⟩
  let P : Matrix (Fin (m + m)) (Fin (m + m)) k := Matrix.of fun r b ↦ if r = j then JFin m k j b else 0
  rw [h.leftInvariantDerivation_push (P := P) fun a b ↦ by simp [hdx, P]]
  simp [P]

end SpMatrix

end EValues
