import EValues.GSp.Defs
import EValues.GSp.SpMatrixTower

/-!
# Theorem 1.4(a) for `𝔾ₘ·Sp₂ₘ`

If a ring exhausted by coordinate rings of groups contains the coordinate ring of the group
`𝔾ₘ·Sp₂ₘ` of symplectic similitudes, then `tr (M X) + ξ` is a prime element of it, for every matrix
`M ≠ 0` and every linear combination `ξ` of units. Here `X` is the generic matrix of `𝔾ₘ·Sp₂ₘ`. In
particular `uᵀ Φ v + ξ` is prime for `u, v ≠ 0` and `Φ = P X Q`, with invertible `P`, `Q` over `k`.
-/

namespace EValues

open TauCeti TauCeti.Bialgebra Matrix

universe u

/-- The group `𝔾ₘ·Sp₂ₘ` contains `Sp₂ₘ`. -/
theorem GSp.spMatrix (k : Type u) [Field k] (m : ℕ) : SpMatrix (GSp.toSp k m) (GSp.x k m) where
  comul := GSp.comul_x k m
  map := GSp.toSp_x k m

/-- The non-zero linear forms in the entries of one column are prime on `𝔾ₘ·Sp₂ₘ`. -/
theorem GSp.prime_column {k : Type u} [Field k] [CharZero k] {m : ℕ} {r : Fin (m + m) → k}
    (hr : r ≠ 0) (j : Fin (m + m)) : Prime (∑ p, r p • GSp.x k m p j) :=
  (GSp.spMatrix k m).prime_column hr j

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {E : Type u} [CommRing E] [IsDomain E]
  [Algebra k E]

/-- **Theorem 1.4(a) for `𝔾ₘ·Sp₂ₘ`.** -/
theorem HopfTower.prime_linear_add_GSp (T : HopfTower k E) {i : T.ι} {m : ℕ}
    (e : GSp.O k m →ₐc[k] T.O i) (he : Function.Injective e)
    {M : Matrix (Fin (m + m)) (Fin (m + m)) k} (hM : M ≠ 0) {ξ : E} (hξ : ξ ∈ unitSpan E) :
    Prime (T.incl i (e (GSp.linear k m M 0)) + ξ) := by
  rw [GSp.linear, map_zero, add_zero]
  exact T.prime_incl_trace_add_of_Sp e he (GSp.spMatrix k m) hM hξ

/-- **Linear forms on `𝔾ₘ·Sp₂ₘ`**: the matrix is `Φ = P X Q`, with
invertible matrices `P`, `Q` over `k`. -/
theorem HopfTower.prime_form_add_GSp (T : HopfTower k E) {i : T.ι} {m : ℕ}
    (e : GSp.O k m →ₐc[k] T.O i) (he : Function.Injective e)
    {P Q : Matrix (Fin (m + m)) (Fin (m + m)) k} (hP : IsUnit P.det) (hQ : IsUnit Q.det)
    {Φ : Matrix (Fin (m + m)) (Fin (m + m)) E}
    (hΦ : Φ = P.map (algebraMap k E) * (Matrix.of fun a b ↦ T.incl i (e (GSp.x k m a b))) *
      Q.map (algebraMap k E))
    {u v : Fin (m + m) → k} (hu : u ≠ 0) (hv : v ≠ 0) {ξ : E} (hξ : ξ ∈ unitSpan E) :
    Prime ((algebraMap k E ∘ u) ⬝ᵥ Φ *ᵥ (algebraMap k E ∘ v) + ξ) :=
  T.prime_form_add_of_Sp e he (GSp.spMatrix k m) hP hQ hΦ hu hv hξ

end EValues
