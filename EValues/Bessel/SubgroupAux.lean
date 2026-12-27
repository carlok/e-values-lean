import Mathlib

/-!
# Lie algebras of dimension at most two

A Lie algebra of dimension at most two is solvable; by Lie's theorem it has a common eigenvector in
every finite-dimensional representation over an algebraically closed field of characteristic zero.
-/

namespace EValues.Bessel

attribute [local instance 100] LieRing.ofAssociativeRing

/-- A Lie algebra of dimension at most two is solvable. -/
theorem isSolvable_of_finrank_le_two {k L : Type*} [Field k] [LieRing L] [LieAlgebra k L]
    [Module.Finite k L] (h : Module.finrank k L ≤ 2) : LieAlgebra.IsSolvable L := by
  set n := Module.finrank k L with hn
  let b := Module.finBasis k L
  let f : Fin 2 → L := fun i ↦ if hi : (i : ℕ) < Module.finrank k L then b ⟨i, hi⟩ else 0
  have hf : ∀ x : L, ∃ c : Fin 2 → k, ∑ i, c i • f i = x := by
    intro x
    have hx : x ∈ Submodule.span k (Set.range f) := by
      have hle : Set.range b ⊆ Set.range f := by
        rintro _ ⟨i, rfl⟩
        refine ⟨⟨i, lt_of_lt_of_le i.2 h⟩, ?_⟩
        simp only [f, i.2, dite_eq_left, Fin.eta]
      exact Submodule.span_mono hle (b.span_eq ▸ Submodule.mem_top)
    exact (Submodule.mem_span_range_iff_exists_fun k).mp hx
  have hbr : ∀ x y : L, ⁅x, y⁆ ∈ Submodule.span k {⁅f 0, f 1⁆} := by
    intro x y
    obtain ⟨c, rfl⟩ := hf x
    obtain ⟨d, rfl⟩ := hf y
    refine Submodule.mem_span_singleton.mpr ⟨c 0 * d 1 - c 1 * d 0, ?_⟩
    simp only [Fin.sum_univ_two, add_lie, lie_add, smul_lie, lie_smul, lie_self, smul_zero,
      ← lie_skew (f 1) (f 0)]
    module
  have hle : ∀ x ∈ LieAlgebra.derivedSeries k L 1, x ∈ Submodule.span k {⁅f 0, f 1⁆} := by
    intro x hx
    rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
      LieAlgebra.derivedSeriesOfIdeal_zero, ← LieSubmodule.mem_toSubmodule,
      LieSubmodule.lieIdeal_oper_eq_linear_span'] at hx
    refine Submodule.span_le.mpr ?_ hx
    rintro _ ⟨x, -, y, -, rfl⟩
    exact hbr x y
  refine LieAlgebra.IsSolvable.mk (R := k) (k := 2) ?_
  rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
    LieSubmodule.lie_eq_bot_iff]
  intro x hx y hy
  obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp (hle x hx)
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp (hle y hy)
  simp

/-- A Lie algebra of dimension at most two that acts on a finite-dimensional space has a common
eigenvector. -/
theorem exists_eigenvector_of_finrank_le_two {k L V : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    [LieRing L] [LieAlgebra k L] [Module.Finite k L] [AddCommGroup V] [Module k V]
    [Module.Finite k V] [Nontrivial V] (h : Module.finrank k L ≤ 2)
    (φ : L →ₗ⁅k⁆ Module.End k V) : ∃ v : V, v ≠ 0 ∧ ∀ x : L, ∃ c : k, φ x v = c • v := by
  have := isSolvable_of_finrank_le_two h
  let _ : LieRingModule L V := LieRingModule.compLieHom V φ
  have : LieModule k L V := LieModule.compLieHom V φ
  obtain ⟨χ, hχ⟩ := LieModule.exists_nontrivial_weightSpace_of_isSolvable k L V
  obtain ⟨⟨v, hv⟩, hv0⟩ := exists_ne (0 : LieModule.weightSpace V χ)
  rw [LieModule.mem_weightSpace] at hv
  exact ⟨v, fun h0 ↦ hv0 (Subtype.ext h0), fun x ↦ ⟨χ x, hv x⟩⟩

end EValues.Bessel
