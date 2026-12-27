import EValues.SL.Linear
import EValues.Group.PrimeStableFlow
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Transvection
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.MultiplicativeMatrix

/-!
# Points of `SLₙ` with values in a field

Following the left-invariant vector field of the root `(i, j)` for the time `c` multiplies a matrix
on the right by the transvection `1 + c Eᵢⱼ`, and these generate `SLₙ` of a field.
-/

namespace EValues.SL

open TauCeti TauCeti.Bialgebra

universe u

variable {k : Type u} [Field k] {n : ℕ}

/-- The left-invariant vector field of a root subgroup. -/
theorem exists_root {i j : Fin n} (hij : i ≠ j) :
    ∃ d : Derivation k (O k n) (CounitAlgebra k (O k n) k), LocNilp (leftInvariantDerivation d) ∧
      ∀ p q, leftInvariantDerivation d (x k n p q) = if q = j then x k n p i else 0 := by
  let d := (SpecialLinear.tangentLieEquivSl (R := k) (B := k) n).symm
    (LieAlgebra.SpecialLinear.single i j hij 1)
  have hd : (SpecialLinear.tangentMatrix n d : Matrix (Fin n) (Fin n) k) = Matrix.single i j 1 := by
    rw [← SpecialLinear.tangentLieEquivSl_apply, LieEquiv.apply_symm_apply,
      LieAlgebra.SpecialLinear.val_single]
  have hx : ∀ p q, leftInvariantDerivation d (x k n p q) = if q = j then x k n p i else 0 := by
    intro p q
    rw [leftInvariantDerivation_x, hd]
    by_cases hq : q = j
    · subst hq
      simp [Matrix.single_apply]
    · simp [hq, Ne.symm hq]
  refine ⟨d, ?_, hx⟩
  refine (leftInvariantDerivation d).exists_iterate_eq_zero_of_adjoin_eq_top (adjoin_x k n) ?_
  rintro _ ⟨p, rfl⟩
  refine ⟨2, ?_⟩
  change leftInvariantDerivation d (leftInvariantDerivation d (x k n p.1 p.2)) = 0
  rw [hx]
  split_ifs
  · rw [hx, ite_eq_right hij]
  · exact map_zero _

theorem algHom_ext_x {K : Type*} [CommRing K] [Algebra k K] {y z : O k n →ₐ[k] K}
    (h : ∀ p q, y (x k n p q) = z (x k n p q)) : y = z := by
  apply AlgHom.ext_of_adjoin_eq_top (adjoin_x k n)
  rintro _ ⟨p, rfl⟩
  exact h _ _

theorem counit_x (p q : Fin n) :
    Bialgebra.counitAlgHom k (O k n) (x k n p q) = (1 : Matrix (Fin n) (Fin n) k) p q := by
  rw [x_eq]
  exact congrFun (congrFun (GeneralLinear.map_counit_map_genericMatrix (n := n)
    (SpecialLinear.coordinateMap k n).hom) p) q

/-- Every point of `SLₙ` with values in a field is a product of transvections. -/
theorem reach_of_field [CharZero k] {K : Type*} [Field K] [Algebra k K]
    (g : Matrix.SpecialLinearGroup (Fin n) K) :
    ∀ y : O k n →ₐ[k] K, (∀ p q, y (x k n p q) = g p q) → Reach k (O k n) K y := by
  have step : ∀ (g : Matrix.SpecialLinearGroup (Fin n) K) (i j : Fin n) (hij : i ≠ j) (c : K),
      (∃ z : O k n →ₐ[k] K, (∀ p q, z (x k n p q) = g p q) ∧ Reach k (O k n) K z) →
      ∃ z : O k n →ₐ[k] K, (∀ p q, z (x k n p q) =
        (g * Matrix.SpecialLinearGroup.transvection hij c) p q) ∧ Reach k (O k n) K z := by
    rintro g i j hij c ⟨z, hz, hr⟩
    obtain ⟨d, hd, hdx⟩ := exists_root (k := k) hij
    obtain ⟨y, hy⟩ := hd.exists_isFlow z c
    refine ⟨y, fun p q => ?_, .step z hr d hd c y hy⟩
    have h2 : (leftInvariantDerivation d)^[2] (x k n p q) = 0 := by
      change leftInvariantDerivation d (leftInvariantDerivation d (x k n p q)) = 0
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
  have key : ∃ z : O k n →ₐ[k] K, (∀ p q, z (x k n p q) = g p q) ∧ Reach k (O k n) K z := by
    have hg : g ∈ Subgroup.closure (Set.range (Matrix.TransvectionStruct.toSpecialLinearGroup :
        Matrix.TransvectionStruct (Fin n) K → Matrix.SpecialLinearGroup (Fin n) K)) := by
      rw [Matrix.SpecialLinearGroup.closure_range_toSpecialLinearGroup_eq_top_of_field]
      trivial
    induction hg using Subgroup.closure_induction_right with
    | one =>
      refine ⟨_, fun p q => ?_, .one⟩
      rw [AlgHom.comp_apply, counit_x, Matrix.SpecialLinearGroup.coe_one, Matrix.one_apply,
        Matrix.one_apply]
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
  obtain ⟨z, hz, hr⟩ := key
  intro y hy
  rwa [algHom_ext_x (y := y) (z := z) fun p q => by rw [hy, hz]]

end EValues.SL
