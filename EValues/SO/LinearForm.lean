import EValues.SO.LinearSlice

/-!
# Hyperbolic planes in the orthogonal space of a vector

Let `B` be a non-degenerate symmetric bilinear form on a space `V` of dimension at least four over
an algebraically closed field of characteristic different from two, and `v ≠ 0`. The orthogonal space
of `v` contains a hyperbolic plane, and a non-degenerate space of dimension three unless
`dim V = 4` and `v` is isotropic.
-/

namespace EValues

open Module

universe u v

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {V : Type v} [AddCommGroup V]
  [Module k V] [FiniteDimensional k V] {B : LinearMap.BilinForm k V}

/-- A subspace on which the form is non-degenerate has an orthonormal basis. -/
theorem exists_orthonormal (hB : B.IsSymm) {W : Submodule k V} (hW : (B.restrict W).Nondegenerate) :
    ∃ e : Fin (finrank k W) → V, (∀ i, e i ∈ W) ∧ (∀ i, B (e i) (e i) = 1) ∧
      ∀ i j, i ≠ j → B (e i) (e j) = 0 := by
  let _ : Invertible (2 : k) := invertibleOfNonzero two_ne_zero
  obtain ⟨b, hb⟩ := LinearMap.BilinForm.exists_orthogonal_basis (B := B.restrict W)
    ⟨fun x y ↦ hB.eq x y⟩
  have h0 (i) : B (b i) (b i) ≠ 0 :=
    LinearMap.IsOrthoᵢ.not_isOrtho_basis_self_of_separatingLeft (B := B.restrict W) hb hW.1 i
  choose r hr using fun i ↦ IsAlgClosed.exists_pow_nat_eq (B (b i) (b i)) two_pos
  have hr0 (i) : r i ≠ 0 := fun h ↦ h0 i (by rw [← hr, h, zero_pow two_ne_zero])
  refine ⟨fun i ↦ (r i)⁻¹ • (b i : V), fun i ↦ W.smul_mem _ (b i).2, fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, ← hr]
    have := hr0 i
    field_simp
  · have h1 : B (b i) (b j) = 0 := hb hij
    simp only [map_smul, LinearMap.smul_apply, h1, smul_zero]

omit [IsAlgClosed k] [CharZero k] [FiniteDimensional k V] in
/-- The orthogonal space of `P` is non-degenerate if every vector has a projection to `P`. -/
theorem nondegenerate_orthogonal (hB : B.IsSymm) (hnd : B.Nondegenerate) {P : Submodule k V}
    (hP : ∀ x, ∃ p ∈ P, x - p ∈ B.orthogonal P) : (B.restrict (B.orthogonal P)).Nondegenerate := by
  have h : ∀ w : B.orthogonal P, (∀ y : B.orthogonal P, B w y = 0) → w = 0 := by
    intro w hw
    refine Subtype.ext (hnd.1 _ fun x ↦ ?_)
    obtain ⟨p, hp, hx⟩ := hP x
    have h1 : B w p = 0 := by rw [hB.eq]; exact w.2 p hp
    have h2 := hw ⟨_, hx⟩
    rwa [map_sub, h1, sub_zero] at h2
  refine ⟨h, fun w hw ↦ h w fun y ↦ ?_⟩
  rw [hB.eq]
  exact hw y

omit [FiniteDimensional k V] in
/-- A hyperbolic plane in the span of two orthonormal vectors. -/
theorem triple_of_orthonormal (hB : B.IsSymm) {e f s : V} (hee : B e e = 1) (hff : B f f = 1)
    (hef : B e f = 0) (hse : B s e = 0) (hsf : B s f = 0) (hss : B s s ≠ 0) :
    ∃ z ∈ Submodule.span k {e, f}, ∃ z' ∈ Submodule.span k {e, f}, Triple B z z' s := by
  obtain ⟨i, hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : k) two_pos
  have hfe : B f e = 0 := by rw [hB.eq, hef]
  have he : e ∈ Submodule.span k {e, f} := Submodule.subset_span (by simp)
  have hf : f ∈ Submodule.span k {e, f} := Submodule.subset_span (by simp)
  refine ⟨e + i • f, add_mem he (Submodule.smul_mem _ _ hf), (2 : k)⁻¹ • (e - i • f),
    Submodule.smul_mem _ _ (sub_mem he (Submodule.smul_mem _ _ hf)), ?_, ?_, ?_, ?_, ?_, ?_, hss⟩ <;>
  simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul, hee, hff, hef, hfe, hse, hsf]
  · linear_combination hi
  · linear_combination (-(2 : k)⁻¹) * hi + mul_inv_cancel₀ (two_ne_zero (α := k))
  · linear_combination (-(2 : k)⁻¹) * hi + mul_inv_cancel₀ (two_ne_zero (α := k))
  · linear_combination ((2 : k)⁻¹ * (2 : k)⁻¹) * hi
  · ring
  · ring

/-- The vectors that are needed for `prime_of_symmetric` and `prime_of_symmetric_of_isotropic`. -/
theorem exists_triple (hB : B.IsSymm) (hnd : B.Nondegenerate) (hV : 4 ≤ finrank k V) {v : V}
    (hv : v ≠ 0) : ∃ z z' s a, Triple B z z' s ∧ B z v = 0 ∧ B z' v = 0 ∧ B a z = 0 ∧ B a v = 1 ∧
      (5 ≤ finrank k V ∨ B v v ≠ 0 → B s v = 0) := by
  -- a complement `P` of a non-degenerate space `W` orthogonal to `v`
  obtain ⟨a, d, hav, hP, hd, h5, hs⟩ : ∃ (a : V) (d : ℕ), B a v = 1 ∧
      (∀ x, ∃ p ∈ Submodule.span k {v, a}, x - p ∈ B.orthogonal (Submodule.span k {v, a})) ∧
      finrank k (Submodule.span k {v, a}) + d ≤ finrank k V ∧
      (5 ≤ finrank k V ∨ B v v ≠ 0 → 3 ≤ d) ∧
      (2 ≤ d ∧ (d < 3 → B (v + a) (v + a) ≠ 0)) := by
    have hmem {a x : V} (h1 : B v x = 0) (h2 : B a x = 0) :
        x ∈ B.orthogonal (Submodule.span k {v, a}) := by
      rw [LinearMap.BilinForm.mem_orthogonal_iff]
      intro y hy
      obtain ⟨c, c', rfl⟩ := Submodule.mem_span_pair.1 hy
      simp [h1, h2]
    by_cases hvv : B v v = 0
    · obtain ⟨y, hy⟩ : ∃ y, B v y ≠ 0 := by
        by_contra! h
        exact hv (hnd.1 v h)
      let y' := (B v y)⁻¹ • y
      have hy' : B v y' = 1 := by simp [y', hy]
      have hy'' : B y' v = 1 := by rw [hB.eq, hy']
      let a := y' - ((2 : k)⁻¹ * B y' y') • v
      have hva : B v a = 1 := by simp [a, hy', hvv]
      have hav : B a v = 1 := by rw [hB.eq, hva]
      have haa : B a a = 0 := by
        have : B a a = B y' y' - 2 * (2 : k)⁻¹ * B y' y' := by
          simp only [a, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hy', hy'', hvv]
          ring
        rw [this, mul_inv_cancel₀ two_ne_zero, one_mul, sub_self]
      have hfr : finrank k (Submodule.span k {v, a}) ≤ 2 := by
        classical
        have := finrank_span_finset_le_card (R := k) ({v, a} : Finset V)
        rw [Finset.coe_pair] at this
        exact this.trans Finset.card_le_two
      refine ⟨a, finrank k V - 2, hav, fun x ↦ ⟨B a x • v + B v x • a, ?_, ?_⟩, by omega,
        fun h ↦ ?_, by omega, fun _ ↦ ?_⟩
      · exact Submodule.mem_span_pair.2 ⟨_, _, rfl⟩
      · exact hmem (by simp [hvv, hva]) (by simp [hav, haa])
      · have := h.resolve_right (fun h ↦ h hvv)
        omega
      · simp only [map_add, LinearMap.add_apply, hvv, hva, hav, haa]
        norm_num
    · refine ⟨(B v v)⁻¹ • v, finrank k V - 1, by simp [hvv], fun x ↦ ⟨((B v v)⁻¹ * B v x) • v, ?_, ?_⟩,
        ?_, fun _ ↦ by omega, by omega, fun h ↦ by omega⟩
      · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
      · have h1 : B v (x - ((B v v)⁻¹ * B v x) • v) = 0 := by
          simp only [map_sub, map_smul, smul_eq_mul]
          field_simp
          ring
        exact hmem h1 (by rw [map_smul, LinearMap.smul_apply, h1, smul_zero])
      · have h1 : Submodule.span k {v, (B v v)⁻¹ • v} = Submodule.span k {v} := by
          refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono (by simp))
          rintro _ (rfl | rfl)
          · exact Submodule.mem_span_singleton_self _
          · exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
        rw [h1, finrank_span_singleton hv]
        omega
  have hW : d ≤ finrank k (B.orthogonal (Submodule.span k {v, a})) := by
    rw [LinearMap.BilinForm.finrank_orthogonal hnd]
    omega
  obtain ⟨e, heW, hee, hef⟩ := exists_orthonormal hB (nondegenerate_orthogonal hB hnd hP)
  have hortho {x} (hx : x ∈ B.orthogonal (Submodule.span k {v, a})) : B x v = 0 ∧ B x a = 0 ∧ B v x = 0 ∧ B a x = 0 := by
    have h1 : B v x = 0 := hx v (Submodule.subset_span (by simp))
    have h2 : B a x = 0 := hx a (Submodule.subset_span (by simp))
    exact ⟨by rw [hB.eq, h1], by rw [hB.eq, h2], h1, h2⟩
  let e0 := e ⟨0, by omega⟩
  let e1 := e ⟨1, by omega⟩
  have hspan : Submodule.span k {e0, e1} ≤ B.orthogonal (Submodule.span k {v, a}) := by
    rw [Submodule.span_le]
    rintro _ (rfl | rfl) <;> exact heW _
  obtain ⟨s, hs0, hs1, hss, hsv⟩ : ∃ s, B s e0 = 0 ∧ B s e1 = 0 ∧ B s s ≠ 0 ∧
      (5 ≤ finrank k V ∨ B v v ≠ 0 → B s v = 0) := by
    by_cases h3 : 3 ≤ d
    · refine ⟨e ⟨2, by omega⟩, hef _ _ (by simp), hef _ _ (by simp), ?_, fun _ ↦ (hortho (heW _)).1⟩
      rw [hee]
      exact one_ne_zero
    · refine ⟨v + a, ?_, ?_, hs.2 (by omega), fun h ↦ absurd (h5 h) h3⟩
      · rw [map_add, LinearMap.add_apply, (hortho (heW _)).2.2.1, (hortho (heW _)).2.2.2, add_zero]
      · rw [map_add, LinearMap.add_apply, (hortho (heW _)).2.2.1, (hortho (heW _)).2.2.2, add_zero]
  obtain ⟨z, hz, z', hz', h⟩ :=
    triple_of_orthonormal hB (hee _) (hee _) (hef _ _ (by simp)) hs0 hs1 hss
  exact ⟨z, z', s, a, h, (hortho (hspan hz)).1, (hortho (hspan hz')).1, (hortho (hspan hz)).2.2.2,
    hav, hsv⟩

end EValues
