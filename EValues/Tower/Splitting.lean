import EValues.Tower.Factorisation

/-!
# The span of the units is a splitting multiplicative set

Two consequences of the unique decomposition `x = θ η` into an element of the span of the units and a non-toric element: the
span contains the divisors of its non-zero elements, and a non-toric element `η` and an element `s ≠ 0` of the span that both divide `y`
satisfy `η s ∣ y`. So the non-zero elements of the span form a splitting multiplicative set in the sense of Anderson, Anderson and
Zafrullah.
-/

namespace EValues.HopfTower

universe u

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {E : Type u} [CommRing E] [IsDomain E] [Algebra k E]

/-- A divisor of a non-zero element of the span of the units lies in the span. -/
theorem mem_unitSpan_of_dvd (T : HopfTower k E) {x θ : E} (hθ : θ ∈ unitSpan E) (h0 : θ ≠ 0) (h : x ∣ θ) : x ∈ unitSpan E := by
  obtain ⟨y, rfl⟩ := h
  obtain ⟨θ₁, h1, η₁, hη₁, rfl⟩ := T.exists_toric_mul_nonToric (left_ne_zero_of_mul h0)
  obtain ⟨θ₂, h2, η₂, hη₂, rfl⟩ := T.exists_toric_mul_nonToric (right_ne_zero_of_mul h0)
  have h12 : θ₁ * θ₂ ≠ 0 :=
    mul_ne_zero (left_ne_zero_of_mul (left_ne_zero_of_mul h0)) (left_ne_zero_of_mul (right_ne_zero_of_mul h0))
  have h3 := (T.associated_of_mul_eq (mul_mem h1 h2) hθ h12 (T.nonToric_mul hη₁ hη₂)
    (⟨one_ne_zero, fun u _ hu => isUnit_of_dvd_one hu⟩ : NonToric (1 : E)) (by ring)).2
  have h4 : IsUnit η₁ := isUnit_of_mul_isUnit_left (associated_one_iff_isUnit.1 h3)
  exact mul_mem h1 (Subring.subset_closure h4)

/-- If a non-toric element `η` and a non-zero element `s` of the span of the units divide `y`, so does `η s`. -/
theorem mul_dvd_of_nonToric (T : HopfTower k E) {η s y : E} (hη : NonToric η) (hs : s ∈ unitSpan E) (h0 : s ≠ 0) (h1 : η ∣ y)
    (h2 : s ∣ y) : η * s ∣ y := by
  rcases eq_or_ne y 0 with rfl | hy
  · exact dvd_zero _
  obtain ⟨a, rfl⟩ := h1
  obtain ⟨b, hb⟩ := h2
  obtain ⟨θ₁, h3, η₁, hη₁, rfl⟩ := T.exists_toric_mul_nonToric (right_ne_zero_of_mul hy)
  have hb0 : b ≠ 0 := by
    rintro rfl
    exact hy (by rw [hb, mul_zero])
  obtain ⟨θ₂, h4, η₂, hη₂, rfl⟩ := T.exists_toric_mul_nonToric hb0
  have h5 := (T.associated_of_mul_eq h3 (mul_mem hs h4) (left_ne_zero_of_mul (right_ne_zero_of_mul hy)) (T.nonToric_mul hη hη₁) hη₂
    (by linear_combination hb)).1
  have h6 : s ∣ θ₁ := (dvd_mul_right s θ₂).trans h5.symm.dvd
  exact mul_dvd_mul_left η (h6.trans (dvd_mul_right θ₁ η₁))

end EValues.HopfTower
