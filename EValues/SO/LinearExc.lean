import EValues.SO.Linear

/-!
# The exception for `SO₄`

For isotropic `u, v ≠ 0` in `k⁴` the function `uᵀ X v` on `SO₄` is not prime, neither in the
coordinate ring of `SO₄` nor in that of a connected group that maps onto `SO₄`: with a basis `v`,
`a`, `z`, `z'` of `k⁴` consisting of two orthogonal hyperbolic pairs, the relation
`(Xᵀ u) · (Xᵀ u) = u · u = 0` reads `uᵀ X v · uᵀ X a = - uᵀ X z · uᵀ X z'`, but `uᵀ X v` divides
neither `uᵀ X z` nor `uᵀ X z'`, since a one-parameter subgroup that fixes `uᵀ X z` moves `uᵀ X v`.
-/

namespace EValues

open Module

universe u v

/-- If a locally nilpotent derivation kills `G ≠ 0` and moves `F` to `G`, then `F` does not divide
`G`. -/
theorem not_dvd_of_slice {k : Type u} [Field k] [CharZero k] {C : Type v} [CommRing C]
    [IsDomain C] [Algebra k C] (D : Derivation k C C) (hD : LocNilp D) {F G : C} (h1 : D F = G)
    (h2 : D G = 0) (hG : G ≠ 0) : ¬ F ∣ G := by
  obtain ⟨θ, hF, hθG, -⟩ := exists_flow_to_slice D hD h1 h2 hG
  rintro ⟨a, rfl⟩
  rw [map_mul, hF, zero_mul] at hθG
  exact hG (IsFractionRing.injective C (FractionRing C) (by rw [← hθG, map_zero]))

/-- An isotropic vector in a space of dimension four belongs to a basis that consists of two
orthogonal hyperbolic pairs. -/
theorem exists_two_planes {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {V : Type v}
    [AddCommGroup V] [Module k V] [FiniteDimensional k V] {B : LinearMap.BilinForm k V}
    (hB : B.IsSymm) (hnd : B.Nondegenerate) (hV : finrank k V = 4) {v : V} (hv : v ≠ 0)
    (hvv : B v v = 0) : ∃ z z' a, B z z = 0 ∧ B z' z' = 0 ∧ B z z' = 1 ∧ B z v = 0 ∧ B z' v = 0 ∧ B a z = 0 ∧
      B a z' = 0 ∧ B a v = 1 ∧
      ∀ x w, B x w = B x a * B v w + B x v * B a w + B x z' * B z w + B x z * B z' w := by
  obtain ⟨z, z', s, a₀, h, hzv, hz'v, haz, hav, -⟩ := exists_triple hB hnd hV.ge hv
  have hvz : B v z = 0 := by rw [hB.eq, hzv]
  have hvz' : B v z' = 0 := by rw [hB.eq, hz'v]
  let a₁ := a₀ - B a₀ z' • z
  have h1v : B a₁ v = 1 := by simp [a₁, hav, hzv]
  have h1z : B a₁ z = 0 := by simp [a₁, haz, h.zz]
  have h1z' : B a₁ z' = 0 := by simp [a₁, h.zz']
  have hv1 : B v a₁ = 1 := by rw [hB.eq, h1v]
  let a := a₁ - ((2 : k)⁻¹ * B a₁ a₁) • v
  have hav : B a v = 1 := by simp [a, h1v, hvv]
  have haz : B a z = 0 := by simp [a, h1z, hvz]
  have haz' : B a z' = 0 := by simp [a, h1z', hvz']
  have hva : B v a = 1 := by rw [hB.eq, hav]
  have hza : B z a = 0 := by rw [hB.eq, haz]
  have hz'a : B z' a = 0 := by rw [hB.eq, haz']
  have haa : B a a = 0 := by
    have : B a a = B a₁ a₁ - 2 * (2 : k)⁻¹ * B a₁ a₁ := by
      simp only [a, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, h1v,
        hv1, hvv]
      ring
    rw [this, mul_inv_cancel₀ two_ne_zero, one_mul, sub_self]
  have hli : LinearIndependent k ![v, a, z, z'] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    simp only [Fin.sum_univ_four, Matrix.cons_val] at hg
    have e (y : V) := congrArg (B y) hg
    have e0 := e a
    have e1 := e v
    have e2 := e z'
    have e3 := e z
    simp only [map_add, map_smul, smul_eq_mul, map_zero, hav, haa, haz, haz', hvv, hva, hvz, hvz',
      hz'v, hz'a, h.z'z, h.z'z', hzv, hza, h.zz, h.zz', mul_one, mul_zero, add_zero,
      zero_add] at e0 e1 e2 e3
    intro i
    fin_cases i <;> assumption
  have hspan : Submodule.span k (Set.range ![v, a, z, z']) = ⊤ :=
    hli.span_eq_top_of_card_eq_finrank' (by simp [hV])
  refine ⟨z, z', a, h.zz, h.z'z', h.zz', hzv, hz'v, haz, haz', hav, fun x w ↦ ?_⟩
  have hw : w ∈ Submodule.span k (Set.range ![v, a, z, z']) := hspan ▸ Submodule.mem_top
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨i, rfl⟩ := hw
    fin_cases i <;>
    simp [hav, haa, haz, haz', hvv, hva, hvz, hvz', hz'v, hz'a, h.z'z, h.z'z', hzv, hza, h.zz, h.zz']
  | zero => simp
  | add w w' _ _ h1 h2 =>
    simp only [map_add, h1, h2]
    ring
  | smul c w _ h1 =>
    simp only [map_smul, h1, smul_eq_mul]
    ring

namespace SO

open TauCeti TauCeti.Bialgebra Matrix

variable {k : Type u} [Field k] {n : ℕ}

/-- The relation `(Xᵀ u) · (Xᵀ u) = u · u`. -/
theorem sum_bilin_sq (u : Fin n → k) :
    ∑ q, bilin k n u (Pi.single q 1) * bilin k n u (Pi.single q 1) =
      algebraMap k (O k n) (u ⬝ᵥ u) := by
  have h1 (p r) : ∑ q, x k n p q * x k n r q = (1 : Matrix (Fin n) (Fin n) (O k n)) p r := by
    rw [← x_mul k n, Matrix.mul_apply]
    rfl
  simp only [bilin_single, Finset.sum_mul_sum]
  rw [Finset.sum_comm, dotProduct, map_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.sum_comm, Finset.sum_eq_single p]
  · simp only [smul_mul_smul_comm]
    rw [← Finset.smul_sum, h1, one_apply_eq, Algebra.algebraMap_eq_smul_one]
  · intro r _ hr
    simp only [smul_mul_smul_comm]
    rw [← Finset.smul_sum, h1, one_apply_ne hr.symm, smul_zero]
  · exact fun h ↦ (h (Finset.mem_univ _)).elim

variable [IsAlgClosed k] [CharZero k]

/-- **The exception.** For isotropic `u` and `v` the function `uᵀ X v` on `SO₄` divides a product of
two functions without dividing one of them, in every connected group that maps onto `SO₄`. -/
theorem exists_dvd_mul {u v : Fin 4 → k} (hu : u ≠ 0) (hv : v ≠ 0) (huu : u ⬝ᵥ u = 0)
    (hvv : v ⬝ᵥ v = 0) : ∃ y y' : O k 4, bilin k 4 u v ∣ y * y' ∧
      ∀ (C : Type u) [CommRing C] [IsDomain C] [HopfAlgebra k C] [Algebra.FiniteType k C]
        (f : O k 4 →ₐc[k] C), Function.Injective f →
          ¬ f (bilin k 4 u v) ∣ f y ∧ ¬ f (bilin k 4 u v) ∣ f y' := by
  obtain ⟨z, z', a, hzz, hz'z', hzz', hzv, hz'v, haz, haz', hav, h⟩ :=
    exists_two_planes dotProductBilin_isSymm dotProductBilin_nondegenerate (by simp) hv hvv
  simp only [dotProductBilin_apply_apply] at hzz hz'z' hzz' hzv hz'v haz haz' hav h
  have key (z : Fin 4 → k) (hz : z ≠ 0) (hzz : z ⬝ᵥ z = 0) (hzv : z ⬝ᵥ v = 0) (haz : a ⬝ᵥ z = 0)
      (C : Type u) [CommRing C] [IsDomain C] [HopfAlgebra k C] [Algebra.FiniteType k C]
      (f : O k 4 →ₐc[k] C) (hf : Function.Injective f) :
      ¬ f (bilin k 4 u v) ∣ f (bilin k 4 u z) := by
    obtain ⟨d, hd, hdx⟩ := exists_locNilp (k := k) hzz haz
    obtain ⟨d', hd', h1⟩ := exists_locNilp_lift f hf d hd
    refine not_dvd_of_slice _ hd' ?_ ?_ ?_
    · rw [h1, hdx, hav, hzv, one_smul, zero_smul, sub_zero]
    · rw [h1, hdx, haz, hzz, zero_smul, zero_smul, sub_zero, map_zero]
    · rw [map_ne_zero_iff f hf]
      obtain ⟨d, -, hd⟩ := exists_linear_flow (le_refl 4) hz
      intro h0
      refine (hd u 0 hu).1 ?_
      rw [h0, map_zero, add_zero, map_zero]
  have hz : z ≠ 0 ∧ z' ≠ 0 := by
    constructor <;> rintro rfl <;> simp at hzz'
  refine ⟨bilin k 4 u z, bilin k 4 u z', ⟨- bilin k 4 u a, ?_⟩, fun C _ _ _ _ f hf ↦
    ⟨key z hz.1 hzz hzv haz C f hf, key z' hz.2 hz'z' hz'v haz' C f hf⟩⟩
  have h1 := sum_bilin_sq (k := k) u
  rw [huu, map_zero] at h1
  have h2 (q r : Fin 4) : a q * v r + v q * a r + z' q * z r + z q * z' r =
      if q = r then 1 else 0 := by
    have h3 := h (Pi.single q 1) (Pi.single r 1)
    simp only [single_one_dotProduct, dotProduct_single_one] at h3
    rw [← h3, Pi.single_apply]
    simp only [eq_comm]
  have h4 : (2 : k) • (bilin k 4 u z * bilin k 4 u z' + bilin k 4 u v * bilin k 4 u a) = 0 := by
    rw [← h1]
    have h5 (y y' : Fin 4 → k) : bilin k 4 u y * bilin k 4 u y' = ∑ q, ∑ r, (y q * y' r) •
        (bilin k 4 u (Pi.single q 1) * bilin k 4 u (Pi.single r 1)) := by
      simp only [bilin_single]
      rw [bilin_apply, bilin_apply, Finset.sum_mul_sum]
      simp only [smul_mul_smul_comm]
    have h6 : (2 : k) • (bilin k 4 u z * bilin k 4 u z' + bilin k 4 u v * bilin k 4 u a) =
        bilin k 4 u a * bilin k 4 u v + bilin k 4 u v * bilin k 4 u a +
          bilin k 4 u z' * bilin k 4 u z + bilin k 4 u z * bilin k 4 u z' := by
      rw [two_smul]
      ring
    rw [h6, h5 a, h5 v, h5 z', h5 z]
    simp only [← Finset.sum_add_distrib, ← add_smul, h2, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have h7 := (smul_eq_zero_iff_right (two_ne_zero (α := k))).1 h4
  linear_combination h7

end SO

end EValues
