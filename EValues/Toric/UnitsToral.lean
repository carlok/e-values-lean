import Mathlib
import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Basic

/-!
# Lie algebras of diagonalisable operators are commutative

A space of endomorphisms of a finite-dimensional vector space over an algebraically closed field
that is stable under commutators and consists of semisimple endomorphisms is commutative.
-/

namespace EValues

open Module.End

universe u v

variable {k : Type u} [Field k] {V : Type v} [AddCommGroup V] [Module k V]

/-- If a semisimple operator `Y` commutes with `YX - XY`, then it commutes with `X`. -/
theorem commute_of_commute_commutator [IsAlgClosed k] [FiniteDimensional k V]
    {X Y : Module.End k V} (hY : Y.IsSemisimple) (h : Commute Y (Y * X - X * Y)) :
    Commute Y X := by
  refine LinearMap.ext fun v ↦ ?_
  have hv : v ∈ ⨆ μ : k, Y.eigenspace μ := hY.iSup_eigenspace_eq_top ▸ Submodule.mem_top
  induction hv using Submodule.iSup_induction' with
  | mem μ v hv =>
    have hv' : Y v = μ • v := mem_eigenspace_iff.mp hv
    have h1 := LinearMap.congr_fun h.eq v
    simp only [mul_apply_eq_comp, LinearMap.sub_apply, map_sub, hv', map_smul] at h1
    have h2 : X v ∈ Y.genEigenspace μ 2 := by
      refine (mem_genEigenspace_nat (k := 2)).mpr ?_
      rw [LinearMap.mem_ker, pow_two, mul_apply_eq_comp]
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, map_sub, map_smul]
      rw [h1, sub_self]
    have h3 : X v ∈ Y.eigenspace μ := by
      rw [← hY.isFinitelySemisimple.genEigenspace_eq_eigenspace (k := 2) μ (by norm_num)]
      exact h2
    rw [mul_apply_eq_comp, mul_apply_eq_comp, hv', map_smul]
    exact mem_eigenspace_iff.mp h3
  | zero => simp
  | add _ _ _ _ h h' => simp only [map_add, h, h']

/-- A space of semisimple operators stable under commutators is commutative. -/
theorem commute_of_forall_isSemisimple [IsAlgClosed k] [FiniteDimensional k V]
    (T : Submodule k (Module.End k V)) (hT : ∀ X ∈ T, ∀ Y ∈ T, X * Y - Y * X ∈ T)
    (hss : ∀ X ∈ T, X.IsSemisimple) {X Y : Module.End k V} (hX : X ∈ T) (hY : Y ∈ T) :
    Commute X Y := by
  let A : Module.End k T :=
    (LinearMap.mulLeft k X - LinearMap.mulRight k X).restrict (p := T) (q := T)
      (fun Z hZ ↦ by simpa using hT X hX Z hZ)
  have hA (Z : T) : ((A Z : T) : Module.End k V) = X * Z - Z * X := rfl
  -- the only eigenvalue of the commutator with `X` is zero
  have h0 (μ : k) (hμ : μ ≠ 0) : A.maxGenEigenspace μ = ⊥ := by
    by_contra hne
    have hev : A.HasEigenvalue μ := HasUnifEigenvalue.lt (f := A) (k := ⊤) (m := 1) zero_lt_one hne
    obtain ⟨Z, hZ⟩ := hev.exists_hasEigenvector
    have h1 : X * (Z : Module.End k V) - Z * X = μ • (Z : Module.End k V) := by
      rw [← hA, hZ.apply_eq_smul]; rfl
    have h2 : (Z : Module.End k V) * X - X * Z = -(μ • (Z : Module.End k V)) := by
      rw [← h1]; abel
    have h3 : Commute (Z : Module.End k V) X :=
      commute_of_commute_commutator (hss _ Z.2) (by
        rw [h2]; exact ((Commute.refl _).smul_right μ).neg_right)
    rw [h3.eq, sub_self] at h1
    exact hZ.2 (Subtype.ext ((smul_eq_zero.mp h1.symm).resolve_left hμ))
  have htop : A.maxGenEigenspace 0 = ⊤ := by
    rw [← iSup_maxGenEigenspace_eq_top A]
    refine le_antisymm (le_iSup _ 0) (iSup_le fun μ ↦ ?_)
    by_cases hμ : μ = 0
    · rw [hμ]
    · rw [h0 μ hμ]; exact bot_le
  -- and the commutator with `X` has square-zero part zero
  have h2 (Z : T) (h : A (A Z) = 0) : A Z = 0 := by
    have h' : X * (X * (Z : Module.End k V) - Z * X) - (X * (Z : Module.End k V) - Z * X) * X = 0 := by
      rw [← hA, ← hA, h]; rfl
    have h3 : Commute X (Z : Module.End k V) :=
      commute_of_commute_commutator (hss _ hX) (sub_eq_zero.mp h')
    exact Subtype.ext (by rw [hA, h3.eq, sub_self]; rfl)
  have h3 (n : ℕ) (Z : T) (h : (A ^ n) Z = 0) : A Z = 0 := by
    induction n with
    | zero => rw [show Z = 0 by simpa using h, map_zero]
    | succ n ih =>
      rcases n with _ | n
      · simpa using h
      · refine ih ?_
        rw [pow_succ', mul_apply_eq_comp]
        refine h2 _ ?_
        rwa [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp] at h
  have hY' : (⟨Y, hY⟩ : T) ∈ A.maxGenEigenspace 0 := htop ▸ Submodule.mem_top
  obtain ⟨n, hn⟩ := (mem_maxGenEigenspace _ _ _).mp hY'
  rw [zero_smul, sub_zero] at hn
  have h4 := congrArg (Subtype.val) (h3 n _ hn)
  exact sub_eq_zero.mp h4

end EValues
