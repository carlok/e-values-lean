import EValues.Values.FrameLevel
import EValues.Bessel.Frame
import EValues.Bessel.Group
import EValues.Bessel.GroupAux7
import EValues.Tower.LinearAdd

/-!
# Values of Bessel functions are prime elements of the ring of E-values

At every non-zero algebraic point `α`: a non-trivial combination
of the entries of `F_α(1)`, with algebraic coefficients, plus an exponential polynomial (an element of the span of
the units), is a prime element of the ring of strict E-values (`prime_besselFrame_add`). In particular
`J₀(α) + ξ` and `a J₀(α) + b α J₀'(α) + ξ`, `(a, b) ≠ (0, 0)`, are prime (`prime_J0_add`, `prime_J0_deriv_add`).

The theorems of André and Beukers are hypotheses here; the port of their proofs is in `port/`.
-/

noncomputable section

open StrictEUnit

namespace EValues.Bessel

open EValues.Frame

local notation "k₀" => IntermediateField.toSubfield (algebraicClosure ℚ ℂ)

theorem map_linear {k A : Type*} [Field k] [CommRing A] [Algebra k A] {n : ℕ} (φ : SL.O k n →ₐ[k] A)
    (N : Matrix (Fin n) (Fin n) k) : φ (SL.linear k n N 0) = ∑ i, ∑ j, N i j • φ (SL.x k n j i) := by
  simp [SL.linear, map_sum]

variable (hAndre : StrictECommonArithmeticFrameAvailability) (hBeukers : StrictELaurentRelationLifting)

include hAndre in
/-- The differential Galois group of Bessel's equation is `SL₂`. -/
theorem exists_equiv_besselFrame (α : k₀) (hα : α ≠ 0) :
    ∃ e : SL.O k₀ 2 ≃ₐc[k₀] ((ofFrame (besselFrame α hα)).amb hBeukers).datum.H,
      ∀ i j, e (SL.x k₀ 2 i j) = (ofFrame (besselFrame α hα)).genMatrix hBeukers i j := by
  have : IsDomain ((ofFrame (besselFrame α hα)).amb hBeukers).datum.H := isDomain_H hAndre hBeukers _
  have : IsDomain ((ofFrame (besselFrame α hα)).amb hBeukers).datum.R := AmbData.isDomain_R _
  exact exists_equiv_H ((ofFrame (besselFrame α hα)).amb hBeukers).datum
    (N := (ofFrame (besselFrame α hα)).N) (Nat.pos_of_ne_zero (ofFrame (besselFrame α hα)).hN) hα AlgEquiv.refl
    (fun _ => rfl) ((ofFrame (besselFrame α hα)).amb hBeukers).A
    (by
      refine (besselB_pullback (ofFrame (besselFrame α hα)).N α).trans ?_
      ext i j : 2
      rfl)
    ((ofFrame (besselFrame α hα)).amb hBeukers).yUnit
    ((ofFrame (besselFrame α hα)).amb hBeukers).yUnit_ode
    ((ofFrame (besselFrame α hα)).amb hBeukers).adjoin_yUnit

/-- The entry `(i, j)` of `F_α(1)`, as an element of the ring of strict E-values. -/
def besselValue (α : k₀) (hα : α ≠ 0) (i j : Fin 2) : strictEValueAlgebra :=
  ⟨(ofFrame (besselFrame α hα)).value i j, (ofFrame (besselFrame α hα)).value_mem i j⟩

include hAndre hBeukers in
/-- A non-trivial combination of the entries of `F_α(1)` plus an exponential polynomial is prime. -/
theorem prime_besselFrame_add (α : k₀) (hα : α ≠ 0) {M : Matrix (Fin 2) (Fin 2) k₀} (hM : M ≠ 0)
    {ξ : strictEValueAlgebra} (hξ : ξ ∈ unitSpan strictEValueAlgebra) :
    Prime (∑ i, ∑ j, M i j • besselValue α hα i j + ξ) := by
  obtain ⟨T, i, θ, C, h⟩ :=
    exists_hopfTower_strictEValue_of_frame_matrix hAndre hBeukers (ofFrame (besselFrame α hα))
  obtain ⟨e, he⟩ := exists_equiv_besselFrame hAndre hBeukers α hα
  let C' : Matrix (Fin 2) (Fin 2) k₀ := C.val
  have hC : IsUnit C' := C.isUnit
  have hM' : M.transpose * C' ≠ 0 := by
    intro h0
    obtain ⟨u, hu⟩ := hC
    apply hM
    have h1 : M.transpose = 0 := by
      calc M.transpose = M.transpose * C' * (↑u⁻¹ : Matrix (Fin 2) (Fin 2) k₀) := by
            rw [← hu, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
        _ = 0 := by rw [h0, Matrix.zero_mul]
    simpa using congrArg Matrix.transpose h1
  let g : SL.O k₀ 2 →ₐc[k₀] T.O i := (e.trans θ).toBialgHom
  have hg (y : SL.O k₀ 2) : g y = θ (e y) := rfl
  have key := HopfTower.prime_linear_add T le_rfl g (e.trans θ).injective hM' hξ
  have hv (a b : Fin 2) : besselValue α hα a b =
      ∑ l, C' a l • T.incl i (g (SL.x k₀ 2 l b)) := by
    apply Subtype.ext
    refine (h a b).trans ?_
    rw [AddSubmonoidClass.coe_finsetSum]
    exact Finset.sum_congr rfl fun (l : Fin 2) _ => congrArg
      (fun t => algebraMap k₀ ℂ (C' a l) * ((T.incl i (θ t) : strictEValueAlgebra) : ℂ)) (he l b).symm
  let φ : SL.O k₀ 2 →ₐ[k₀] strictEValueAlgebra := (T.incl i).comp (g : SL.O k₀ 2 →ₐ[k₀] T.O i)
  have hφ (y : SL.O k₀ 2) : T.incl i (g y) = φ y := rfl
  convert key using 2
  rw [hφ, map_linear φ]
  simp only [hv, hφ, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
  module

include hAndre hBeukers in
/-- **`a J₀(α) + b α J₀'(α) + ξ` is a prime element of the ring of E-values**, for algebraic `α ≠ 0`,
algebraic `(a, b) ≠ (0, 0)` and `ξ` in the span of the units (an exponential polynomial). -/
theorem prime_J0_deriv_add (α : k₀) (hα : α ≠ 0) {a b : k₀} (hab : a ≠ 0 ∨ b ≠ 0)
    {ξ : strictEValueAlgebra} (hξ : ξ ∈ unitSpan strictEValueAlgebra) :
    ∃ x : strictEValueAlgebra, (x : ℂ) = a * J0 α + b * (α * deriv J0 α) + ξ ∧ Prime x := by
  refine ⟨_, ?_, prime_besselFrame_add hAndre hBeukers α hα (M := !![a, 0; b, 0]) ?_ hξ⟩
  · simp only [Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, zero_smul, add_zero]
    change (a : ℂ) * (besselValue α hα 0 0 : ℂ) + (b : ℂ) * (besselValue α hα 1 0 : ℂ) + (ξ : ℂ) = _
    have h0 : (besselValue α hα 0 0 : ℂ) = J0 α := besselFrame_eval_one_00 α hα
    have h1 : (besselValue α hα 1 0 : ℂ) = α * deriv J0 α := besselFrame_eval_one_10 α hα
    rw [h0, h1]
  · intro h
    rcases hab with ha | hb
    · exact ha (by simpa using congrFun (congrFun h 0) 0)
    · exact hb (by simpa using congrFun (congrFun h 1) 0)

include hAndre hBeukers in
/-- **`J₀(α) + ξ` is a prime element of the ring of E-values** for every algebraic `α ≠ 0`; for example `J₀(1)`. -/
theorem prime_J0_add (α : k₀) (hα : α ≠ 0) {ξ : strictEValueAlgebra}
    (hξ : ξ ∈ unitSpan strictEValueAlgebra) :
    ∃ x : strictEValueAlgebra, (x : ℂ) = J0 α + ξ ∧ Prime x := by
  obtain ⟨x, hx, hp⟩ := prime_J0_deriv_add hAndre hBeukers α hα (a := 1) (b := 0) (Or.inl one_ne_zero) hξ
  exact ⟨x, by simpa using hx, hp⟩

end EValues.Bessel
