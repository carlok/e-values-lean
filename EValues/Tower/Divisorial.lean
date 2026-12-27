import EValues.Tower.Basic
import EValues.Toric.Defs

/-!
# The properties of the divisors of a tower that the factorisation theorems use
-/

namespace EValues.HopfTower

universe u

variable {k : Type u} [Field k] {E : Type u} [CommRing E] [Algebra k E]

/-- The behaviour of prime divisors in a tower of coordinate rings. -/
structure Divisorial (T : HopfTower k E) : Prop where
  /-- A toric prime divisor is the divisor of a linear combination of units. -/
  toric_gen : ∀ (i : T.ι) (P : Ideal (T.O i)), P.IsPrime → P.height = 1 → Toric P →
    ∃ u ∈ unitSpan (T.O i), P = Ideal.span {u}
  /-- A prime divisor lying under a toric one is toric. -/
  toric_down : ∀ {i j : T.ι} (h : i ≤ j) (Q : Ideal (T.O j)), Q.IsPrime → Q.height = 1 → Toric Q →
    (Q.comap (T.trans h : T.O i →+* T.O j)).height = 1 →
      Toric (Q.comap (T.trans h : T.O i →+* T.O j))
  /-- The preimages of a non-toric prime divisor have a bounded number of components. -/
  bound : ∀ (i : T.ι) (P : Ideal (T.O i)), P.IsPrime → P.height = 1 → ¬ Toric P →
    ∃ N : ℕ, ∀ (j : T.ι) (h : i ≤ j),
      (P.map (T.trans h : T.O i →+* T.O j)).minimalPrimes.encard ≤ N

end EValues.HopfTower
