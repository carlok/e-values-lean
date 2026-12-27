import EValues.Bessel.Unconditional
import EValues.Tower.Factorisation
import AlgebraicScalarExponential

/-!
# The theorems of the paper

Every numbered statement of `paper/verified.tex` about the ring `𝐄` of values of E-functions, for that ring itself and with no
hypotheses. The statements about algebraic groups that the paper also uses are proved in the files named there.

`k₀` is the field of algebraic numbers in `ℂ` and `𝐄` the ring of values of strict E-functions at algebraic points.
-/

open StrictEUnit

namespace EValues.Paper

local notation "k₀" => IntermediateField.toSubfield (algebraicClosure ℚ ℂ)
local notation "𝐄" => Frame.strictEValueAlgebra

/-- What the ring is: its elements are the values of strict E-functions at algebraic points. -/
theorem mem_ring (u : ℂ) :
    u ∈ 𝐄 ↔ ∃ f : ℂ → ℂ, IsStrictEFunction f ∧ ∃ α : AlgebraicComplex, f α = u := Iff.rfl

/-- `𝐄` is a directed union of coordinate rings of algebraic groups along surjective homomorphisms. -/
theorem tower : Nonempty (HopfTower k₀ 𝐄) := nonempty_hopfTower

theorem isIntegrallyClosed : IsIntegrallyClosed 𝐄 := tower.some.isIntegrallyClosed

/-- `𝐄` is coherent: finitely generated ideals are finitely presented. -/
theorem coherent {I : Ideal 𝐄} (hI : I.FG) : Module.FinitePresentation 𝐄 I :=
  tower.some.finitePresentation_of_fg hI

/-- Existence of the decomposition into a part in the span of the units and a part prime to it. -/
theorem exists_decomposition {x : 𝐄} (hx : x ≠ 0) : ∃ θ ∈ unitSpan 𝐄, ∃ η, NonToric η ∧ x = θ * η :=
  tower.some.exists_toric_mul_nonToric hx

/-- Uniqueness of the decomposition, up to units. -/
theorem decomposition_unique {θ θ' η η' : 𝐄} (hθ : θ ∈ unitSpan 𝐄) (hθ' : θ' ∈ unitSpan 𝐄) (h0 : θ ≠ 0)
    (hη : NonToric η) (hη' : NonToric η') (h : θ * η = θ' * η') : Associated θ θ' ∧ Associated η η' :=
  tower.some.associated_of_mul_eq hθ hθ' h0 hη hη' h

theorem nonToric_mul {η η' : 𝐄} (hη : NonToric η) (hη' : NonToric η') : NonToric (η * η') :=
  tower.some.nonToric_mul hη hη'

/-- A non-toric element has finitely many divisors up to units. -/
theorem finite_divisors {η : 𝐄} (hη : NonToric η) : {a : Associates 𝐄 | a ∣ Associates.mk η}.Finite :=
  tower.some.finite_divisors hη

/-- The factorisations of a non-toric element into non-units have bounded length. -/
theorem exists_length_bound {η : 𝐄} (hη : NonToric η) :
    ∃ l : ℕ, ∀ s : Multiset 𝐄, (∀ a ∈ s, ¬ IsUnit a) → s.prod = η → s.card ≤ l :=
  tower.some.exists_length_bound hη

/-- A non-toric non-unit is a product of irreducible elements. -/
theorem exists_irreducible_factors {η : 𝐄} (hη : NonToric η) (hu : ¬ IsUnit η) :
    ∃ s : Multiset 𝐄, (∀ a ∈ s, Irreducible a) ∧ s.prod = η :=
  tower.some.exists_irreducible_factors hη hu

/-- An exponential sum `∑ c_j e^(β_j)` with algebraic `c_j`, `β_j`, as an element of the span of the units. -/
theorem exists_exp_sum {r : ℕ} (c β : Fin r → k₀) :
    ∃ ξ ∈ unitSpan 𝐄, (ξ : ℂ) = ∑ j, (c j : ℂ) * Complex.exp (β j) := by
  have h1 (c β : k₀) : ∃ ξ ∈ unitSpan 𝐄, (ξ : ℂ) = (c : ℂ) * Complex.exp β := by
    by_cases hc : c = 0
    · exact ⟨0, zero_mem _, by simp [hc]⟩
    · obtain ⟨h0, hm, hi⟩ := algebraic_scalar_exp_isStrictEValueUnit ⟨c.1, c.2⟩ ⟨β.1, β.2⟩
        (fun h => hc (Subtype.ext (congrArg Subtype.val h)))
      refine ⟨⟨_, hm⟩, Subring.subset_closure ?_, rfl⟩
      exact IsUnit.of_mul_eq_one ⟨_, hi⟩ (Subtype.ext (mul_inv_cancel₀ h0))
  choose f hf hv using fun j => h1 (c j) (β j)
  exact ⟨∑ j, f j, sum_mem fun j _ => hf j, by rw [AddSubmonoidClass.coe_finsetSum]; exact Finset.sum_congr rfl fun j _ => hv j⟩

/-- `J₀` is given by its usual power series. -/
theorem J0_eq (z : ℂ) : Bessel.J0 z = ∑' m : ℕ, (-1) ^ m * (z / 2) ^ (2 * m) / (m.factorial : ℂ) ^ 2 := Bessel.J0_eq_tsum z

/-- The group of any frame `S` can be made a level of the tower, with `F(1) = C Z`: `C` is an invertible matrix over the algebraic
numbers and `Z` the generic matrix of the group. -/
theorem frame_level (S : Frame.RamFrame) :
    ∃ (T : HopfTower k₀ 𝐄) (i : T.ι) (θ : (S.amb strictELaurentRelationLifting).datum.H ≃ₐc[k₀] T.O i)
      (C : (Matrix S.n S.n k₀)ˣ), ∀ a b, S.value a b = ∑ l, algebraMap k₀ ℂ ((C : Matrix S.n S.n k₀) a l) *
        (T.incl i (θ (S.genMatrix strictELaurentRelationLifting l b)) : ℂ) :=
  exists_hopfTower_strictEValue_of_frame_matrix actualStrictE_commonArithmeticFrameAvailability strictELaurentRelationLifting S

/-- The differential Galois group of Bessel's equation of order `0`, with parameter `α ≠ 0`, is `SL₂`. -/
theorem bessel_group (α : k₀) (hα : α ≠ 0) :
    ∃ e : SL.O k₀ 2 ≃ₐc[k₀]
        ((Frame.ofFrame (Bessel.besselFrame α hα)).amb strictELaurentRelationLifting).datum.H,
      ∀ i j, e (SL.x k₀ 2 i j) =
        (Frame.ofFrame (Bessel.besselFrame α hα)).genMatrix strictELaurentRelationLifting i j :=
  Bessel.exists_equiv_besselFrame actualStrictE_commonArithmeticFrameAvailability strictELaurentRelationLifting α hα

/-- Every non-trivial combination of the four entries of the Bessel frame at `1`, plus an element of the span of the units, is
prime. -/
theorem prime_bessel_entries (α : k₀) (hα : α ≠ 0) {M : Matrix (Fin 2) (Fin 2) k₀} (hM : M ≠ 0) {ξ : 𝐄}
    (hξ : ξ ∈ unitSpan 𝐄) : Prime (∑ i, ∑ j, M i j • Bessel.besselValue α hα i j + ξ) :=
  Bessel.prime_besselFrame_add actualStrictE_commonArithmeticFrameAvailability strictELaurentRelationLifting α hα hM hξ

/-- **`a J₀(α) + b J₀'(α) + ξ` is a prime element of `𝐄`** for algebraic `α ≠ 0`, algebraic `a`, `b`, not both zero, and `ξ` in the
span of the units. -/
theorem prime_J0_deriv_add (α : k₀) (hα : α ≠ 0) {a b : k₀} (hab : a ≠ 0 ∨ b ≠ 0) {ξ : 𝐄} (hξ : ξ ∈ unitSpan 𝐄) :
    ∃ x : 𝐄, (x : ℂ) = a * Bessel.J0 α + b * deriv Bessel.J0 α + ξ ∧ Prime x := by
  have hα' : (α : ℂ) ≠ 0 := fun h => hα (Subtype.ext h)
  obtain ⟨x, hx, hp⟩ := Bessel.prime_J0_deriv_add actualStrictE_commonArithmeticFrameAvailability
    strictELaurentRelationLifting α hα (a := a) (b := b * α⁻¹) (hab.imp_right fun h => mul_ne_zero h (inv_ne_zero hα)) hξ
  refine ⟨x, hx.trans ?_, hp⟩
  push_cast
  field_simp

/-- The same with an explicit exponential sum. -/
theorem prime_J0_deriv_add_exp (α : k₀) (hα : α ≠ 0) {a b : k₀} (hab : a ≠ 0 ∨ b ≠ 0) {r : ℕ} (c β : Fin r → k₀) :
    ∃ x : 𝐄, (x : ℂ) = a * Bessel.J0 α + b * deriv Bessel.J0 α + ∑ j, (c j : ℂ) * Complex.exp (β j) ∧ Prime x := by
  obtain ⟨ξ, hξ, hv⟩ := exists_exp_sum c β
  obtain ⟨x, hx, hp⟩ := prime_J0_deriv_add α hα hab hξ
  exact ⟨x, by rw [hx, hv], hp⟩

/-- `J₀(1)` is a prime element of the ring of values of E-functions. -/
theorem prime_J0_one : ∃ x : 𝐄, (x : ℂ) = Bessel.J0 1 ∧ Prime x := by
  obtain ⟨x, hx, hp⟩ := prime_J0_deriv_add 1 one_ne_zero (a := 1) (b := 0) (Or.inl one_ne_zero) (zero_mem _)
  exact ⟨x, by simpa using hx, hp⟩

end EValues.Paper
