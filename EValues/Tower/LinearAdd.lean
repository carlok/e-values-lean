import EValues.SL.GeneratedPoints
import EValues.Tower.LinearAddMatrix

/-!
# Theorem 1.4(a) for `SLₙ`

If a ring exhausted by coordinate rings of groups contains the coordinate ring of `SLₙ`, `n ≥ 2`,
then `tr (M X) + ξ` is a prime element of it, for every matrix `M ≠ 0` and every linear combination
`ξ` of units. Here `X` is the generic matrix of `SLₙ`.
-/

namespace EValues

universe u

variable {k : Type u} [Field k]

theorem SL.hasRoots (n : ℕ) : HasRoots k (SL.x k n) where
  counit := SL.counit_x
  root _ _ hij := SL.exists_root hij

/-- The non-zero linear forms in the entries of one column are prime. -/
theorem SL.prime_column [CharZero k] {n : ℕ} (hn : 2 ≤ n) {r : Fin n → k} (hr : r ≠ 0) (a : Fin n) :
    Prime (∑ p, r p • SL.x k n p a) := by
  have hM : (Matrix.of fun i j ↦ if i = a then r j else 0 : Matrix (Fin n) (Fin n) k) ≠ 0 := by
    intro h
    refine hr (funext fun p => ?_)
    simpa using congrFun (congrFun h a) p
  have h := SL.prime_linear k hn hM 0
  rw [SL.linear, map_zero, add_zero, Finset.sum_eq_single a] at h
  · simpa using h
  · intro i _ hi
    simp [hi]
  · exact fun h => (h (Finset.mem_univ _)).elim

/-- **Theorem 1.4(a) for `SLₙ`.** -/
theorem HopfTower.prime_linear_add [IsAlgClosed k] [CharZero k] {E : Type u} [CommRing E]
    [IsDomain E] [Algebra k E] (T : HopfTower k E) {i : T.ι} {n : ℕ} (hn : 2 ≤ n)
    (e : SL.O k n →ₐc[k] T.O i) (he : Function.Injective e) {M : Matrix (Fin n) (Fin n) k}
    (hM : M ≠ 0) {ξ : E} (hξ : ξ ∈ unitSpan E) :
    Prime (T.incl i (e (SL.linear k n M 0)) + ξ) := by
  rw [SL.linear, map_zero, add_zero]
  exact T.prime_incl_trace_add hn e he (SL.hasRoots n) (fun _ a hr => SL.prime_column hn hr a) hM hξ

end EValues
