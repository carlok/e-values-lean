import EValues.Sp.Linear
import EValues.Sp.LinearReach

/-!
# Theorem 1.4(a) for `Sp₂ₘ`

If a ring exhausted by coordinate rings of groups contains the coordinate ring of `Sp₂ₘ`, then
`tr (M X) + ξ` is a prime element of it, for every matrix `M ≠ 0` and every linear combination `ξ`
of units. Here `X` is the generic matrix of `Sp₂ₘ`.
-/

namespace EValues

open TauCeti TauCeti.Bialgebra Matrix

universe u

/-- **Theorem 1.4(a) for `Sp₂ₘ`.** -/
theorem HopfTower.prime_linear_add_Sp {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {E : Type u} [CommRing E] [IsDomain E] [Algebra k E] (T : HopfTower k E) {i : T.ι} {m : ℕ}
    (e : Sp.O k m →ₐc[k] T.O i) (he : Function.Injective e)
    {M : Matrix (Fin (m + m)) (Fin (m + m)) k} (hM : M ≠ 0) {ξ : E} (hξ : ξ ∈ unitSpan E) :
    Prime (T.incl i (e (Sp.linear k m M 0)) + ξ) := by
  obtain ⟨j, hj⟩ := Sp.exists_row_ne_zero hM
  obtain ⟨d, hd, hdx, hdd⟩ := Sp.exists_long_root (k := k) j
  -- a second long root subgroup, which moves the entries of the column `j`
  obtain ⟨l, hl⟩ : ∃ l, JFin m k l j ≠ 0 := by
    obtain ⟨l, hl⟩ := Sp.exists_JFin_ne_zero (k := k) j
    refine ⟨l, fun h ↦ hl ?_⟩
    have h1 := congrFun (congrFun (JFin_transpose m k) l) j
    rw [transpose_apply, Matrix.neg_apply, h, neg_zero] at h1
    exact h1
  obtain ⟨d₁, hd₁, hdx₁, hdd₁⟩ := Sp.exists_long_root (k := k) l
  have hD := Sp.leftInvariantDerivation_linear hdx M 0
  refine T.prime_incl_add_of_linear_flow e he d hd hD ?_ (Sp.prime_column hj j) d₁ hd₁ ?_ ?_
    (fun c ↦ ?_) hξ
  · rw [← hD]
    exact Sp.leftInvariantDerivation_linear_linear hdd M 0
  · have h : leftInvariantDerivation d₁ (∑ p, (JFin m k * M) j p • Sp.x k m p j) =
        JFin m k l j • ∑ p, (JFin m k * M) j p • Sp.x k m p l := by
      rw [map_sum, Finset.smul_sum]
      exact Finset.sum_congr rfl fun p _ ↦ by rw [Derivation.map_smul, hdx₁, smul_comm]
    rw [h]
    exact smul_ne_zero hl (Sp.prime_column hj l).ne_zero
  · rw [map_sum, map_sum]
    exact Finset.sum_eq_zero fun p _ ↦ by rw [Derivation.map_smul, Derivation.map_smul, hdd₁, smul_zero]
  · obtain ⟨Y, hY, h0, htr⟩ := Sp.exists_trace_ne hj c
    obtain ⟨y, hy⟩ := Sp.exists_pt (k := k) hY
    refine ⟨y, Sp.reach_of_field y, ?_, ?_⟩
    · rw [map_sum, ← h0, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun p _ ↦ by rw [map_smul, hy, smul_eq_mul]
    · rwa [Sp.map_linear y hy, add_zero]

end EValues
