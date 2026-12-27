import EValues.Values.CountableAux
import StrictEFunctionDefinitions

/-!
# Strict E-functions and their values are countable

The Taylor coefficients of a strict E-function are algebraic, there are countably many linear
differential equations with polynomial coefficients over the algebraic numbers, and each of them has
countably many entire solutions with algebraic Taylor coefficients (`EValues.SolSpace.countable_sol`).
-/

open Polynomial Finset

namespace EValues

namespace SolSpace

open StrictEUnit

instance : Countable AlgebraicComplex :=
  ((Algebraic.countable ℚ ℂ).mono fun _ hx => mem_algebraicClosure_iff.mp hx).to_subtype

instance : Countable AlgebraicComplex[X] :=
  Cardinal.mk_le_aleph0_iff.mp (Polynomial.cardinalMk_le_max.trans (by simp))

/-- Every strict E-function is a solution of an equation with non-zero leading coefficient. -/
theorem exists_mem_sol {f : ℂ → ℂ} (hf : IsStrictEFunction f) :
    ∃ x : Σ m : ℕ, Fin (m + 1) → AlgebraicComplex[X], x.2 (Fin.last x.1) ≠ 0 ∧
      f ∈ sol x.1 (fun i => if h : i < x.1 + 1 then
        (x.2 ⟨i, h⟩).map (algebraicClosure ℚ ℂ).val.toRingHom else 0) := by
  obtain ⟨a, hd, -, ⟨m, p, hp, hode⟩, -⟩ := hf
  classical
  obtain ⟨i₀, hi₀⟩ := hp
  let S : Finset (Fin (m + 1)) := univ.filter fun i => p i ≠ 0
  have hS : S.Nonempty := ⟨i₀, by simpa [S] using hi₀⟩
  let M := S.max' hS
  have hM : p M ≠ 0 := by simpa [S] using S.max'_mem hS
  have hlt : ∀ i, M < i → p i = 0 := fun i hi => by
    by_contra h
    exact absurd (S.le_max' i (by simpa [S] using h)) (not_le.mpr hi)
  refine ⟨⟨M.1, fun i => p ⟨i.1, by have := i.2; have := M.2; omega⟩⟩, by simpa using hM, hd, fun z => ?_⟩
  have h1 := hode z
  let G : ℕ → ℂ := fun i => if h : i < m + 1 then
    (p ⟨i, h⟩).eval₂ (algebraicClosure ℚ ℂ).val.toRingHom z * iteratedDeriv i f z else 0
  have h2 : ∑ i ∈ range (m + 1), G i = 0 := by
    rw [sum_range, ← h1]
    exact sum_congr rfl fun i _ => by simp only [G, i.2, dite_true, Fin.eta]
  have h3 : ∑ i ∈ range (M.1 + 1), G i = 0 := by
    rw [← h2]
    refine sum_subset (range_mono (by have := M.2; omega)) fun i hi hi' => ?_
    have hi1 := mem_range.mp hi
    have hi2 : M < ⟨i, hi1⟩ := by
      rw [Fin.lt_def]
      simpa [Nat.lt_succ_iff] using hi'
    simp [G, hlt _ hi2]
  rw [← h3]
  refine sum_congr rfl fun i hi => ?_
  have hi1 := mem_range.mp hi
  have hi2 : i < m + 1 := by have := M.2; omega
  simp only [G, hi1, hi2, dite_true, eval_map]

end SolSpace

open StrictEUnit SolSpace

/-- There are countably many strict E-functions. -/
theorem countable_isStrictEFunction : {f : ℂ → ℂ | StrictEUnit.IsStrictEFunction f}.Countable := by
  have hA : (Set.range fun a : AlgebraicComplex => (a : ℂ)).Countable := Set.countable_range _
  let Q : (Σ m : ℕ, Fin (m + 1) → AlgebraicComplex[X]) → ℕ → ℂ[X] := fun x i =>
    if h : i < x.1 + 1 then (x.2 ⟨i, h⟩).map (algebraicClosure ℚ ℂ).val.toRingHom else 0
  refine Set.Countable.mono (s₂ := ⋃ x : {x : Σ m : ℕ, Fin (m + 1) → AlgebraicComplex[X] //
    x.2 (Fin.last x.1) ≠ 0}, {f | f ∈ sol x.1.1 (Q x.1) ∧
      ∀ n, iteratedDeriv n f 0 ∈ Set.range fun a : AlgebraicComplex => (a : ℂ)}) ?_
    (Set.countable_iUnion fun x => countable_sol ?_ hA)
  · intro f hf
    obtain ⟨x, hx, hfx⟩ := exists_mem_sol hf
    obtain ⟨a, hd, hs, -, -⟩ := hf
    exact Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hfx, fun n => ⟨a n, (iteratedDeriv_zero_of_hasSum hd hs n).symm⟩⟩
  · have : Q x.1 x.1.1 = (x.1.2 (Fin.last x.1.1)).map (algebraicClosure ℚ ℂ).val.toRingHom := by
      simp only [Q, Nat.lt_succ_self, dite_true]; rfl
    rw [this, Ne, Polynomial.map_eq_zero]
    exact x.2

/-- There are countably many values of strict E-functions at algebraic points. -/
theorem countable_isStrictEValue : {u : ℂ | StrictEUnit.IsStrictEValue u}.Countable := by
  have := countable_isStrictEFunction.to_subtype
  refine (Set.countable_range fun x : {f : ℂ → ℂ | IsStrictEFunction f} × AlgebraicComplex =>
    x.1.1 x.2).mono ?_
  rintro u ⟨f, hf, α, rfl⟩
  exact ⟨(⟨f, hf⟩, α), rfl⟩

end EValues
