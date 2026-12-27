import EValues.Paper
import EValues.Tower.Splitting
import StrictEValueUnitClassification

/-!
# The units of the ring of values, and what they give for the paper

The description of the units is the main theorem of Hatsuwr's library. With it the span of the units is the ring of exponential
sums.
-/

open StrictEUnit

namespace EValues.Paper

local notation "k₀" => IntermediateField.toSubfield (algebraicClosure ℚ ℂ)
local notation "𝐄" => Frame.strictEValueAlgebra

/-- The units of `𝐄` are the numbers `α e^β` with algebraic `α ≠ 0` and algebraic `β`. -/
theorem isUnit_iff (u : 𝐄) :
    IsUnit u ↔ ∃ α β : ℂ, IsAlgebraic ℚ α ∧ α ≠ 0 ∧ IsAlgebraic ℚ β ∧ (u : ℂ) = α * Complex.exp β := by
  rw [← strictEValueUnit_iff_algebraic_scalar_exp]
  constructor
  · intro h
    obtain ⟨v, hv⟩ := h.exists_right_inv
    have h1 : (u : ℂ) * (v : ℂ) = 1 := congrArg Subtype.val hv
    refine ⟨left_ne_zero_of_mul_eq_one h1, u.2, ?_⟩
    rw [← eq_inv_of_mul_eq_one_right h1]
    exact v.2
  · rintro ⟨h0, hm, hi⟩
    exact IsUnit.of_mul_eq_one ⟨_, hi⟩ (Subtype.ext (mul_inv_cancel₀ h0))

/-- The span of the units of `𝐄` is the ring of exponential sums `∑ c_j e^(β_j)` with algebraic `c_j`, `β_j`. -/
theorem mem_unitSpan_iff (ξ : 𝐄) :
    ξ ∈ unitSpan 𝐄 ↔ ∃ (r : ℕ) (c β : Fin r → k₀), (ξ : ℂ) = ∑ j, (c j : ℂ) * Complex.exp (β j) := by
  constructor
  · intro h
    have h1 : ξ ∈ AddSubgroup.closure (IsUnit.submonoid 𝐄 : Set 𝐄) := by
      rw [← Submonoid.closure_eq (IsUnit.submonoid 𝐄)]
      exact Subring.mem_closure_iff.1 h
    obtain ⟨s, hs⟩ : ∃ s : Multiset (k₀ × k₀), (ξ : ℂ) = (s.map fun p => (p.1 : ℂ) * Complex.exp p.2).sum := by
      clear h
      induction h1 using AddSubgroup.closure_induction with
      | mem x hx =>
        obtain ⟨α, β, hα, -, hβ, h⟩ := (isUnit_iff x).1 hx
        exact ⟨{(⟨α, mem_algebraicClosure_iff.2 hα⟩, ⟨β, mem_algebraicClosure_iff.2 hβ⟩)}, by simpa using h⟩
      | zero => exact ⟨0, by simp⟩
      | add x y _ _ hx hy =>
        obtain ⟨s, hs⟩ := hx
        obtain ⟨t, ht⟩ := hy
        exact ⟨s + t, by rw [Multiset.map_add, Multiset.sum_add, ← hs, ← ht]; rfl⟩
      | neg x _ hx =>
        obtain ⟨s, hs⟩ := hx
        refine ⟨s.map fun p => (-p.1, p.2), ?_⟩
        have h1 : ((s.map fun p => (-p.1, p.2)).map fun p : k₀ × k₀ => (p.1 : ℂ) * Complex.exp p.2) =
            s.map fun p => -((p.1 : ℂ) * Complex.exp p.2) := by
          rw [Multiset.map_map]
          exact Multiset.map_congr rfl fun p _ => by simp
        rw [h1, Multiset.sum_map_neg, ← hs]
        rfl
    obtain ⟨l, rfl⟩ := Quot.exists_rep s
    refine ⟨l.length, fun j => (l.get j).1, fun j => (l.get j).2, hs.trans ?_⟩
    change ((l.map _ : List ℂ) : Multiset ℂ).sum = _
    rw [Multiset.sum_coe, ← List.sum_ofFn]
    congr 1
    exact (List.ofFn_getElem_eq_map l _).symm
  · rintro ⟨r, c, β, h⟩
    obtain ⟨ξ', h', hv⟩ := exists_exp_sum c β
    rwa [show ξ = ξ' from Subtype.ext (h.trans hv.symm)]

/-- A divisor of a non-zero element of the span of the units lies in the span. -/
theorem mem_unitSpan_of_dvd {x θ : 𝐄} (hθ : θ ∈ unitSpan 𝐄) (h0 : θ ≠ 0) (h : x ∣ θ) : x ∈ unitSpan 𝐄 :=
  tower.some.mem_unitSpan_of_dvd hθ h0 h

/-- The span of the units is a splitting multiplicative set. -/
theorem mul_dvd_of_nonToric {η s y : 𝐄} (hη : NonToric η) (hs : s ∈ unitSpan 𝐄) (h0 : s ≠ 0) (h1 : η ∣ y) (h2 : s ∣ y) :
    η * s ∣ y :=
  tower.some.mul_dvd_of_nonToric hη hs h0 h1 h2

end EValues.Paper
