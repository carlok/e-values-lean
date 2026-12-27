import EValues.Values.Main
import EValues.Values.FrameFund

/-!
# The group of a given frame is a level of the tower

For every ramified frame `S` there is a tower of groups with the ring of strict E-values as its ring and with the
differential Galois group of `S` as one of the levels (`exists_hopfTower_strictEValue_of_frame`). In terms of the
matrices (`exists_hopfTower_strictEValue_of_frame_matrix`): `F(1) = C Z`, where `Z` is the generic matrix
`Y⁻¹ ⊗ Y` of the group and `C` is an invertible matrix of algebraic numbers. An arithmetic frame `D` gives the
ramified frame `ofFrame D`, with the same `F(1)` (`ofFrame_value`).
-/

noncomputable section

open StrictEUnit
open scoped TensorProduct

namespace EValues

open EValues.Frame

attribute [local instance] formalAmbientBaseAlgebra ambientTower

local notation "k₀" => IntermediateField.toSubfield (algebraicClosure ℚ ℂ)

theorem ofFrame_value {n : Type} [Fintype n] [DecidableEq n] (D : Stage27ArithmeticFrame k₀ n) (i j : n) :
    (ofFrame D).value i j = (D.F i j).val.val 1 := rfl

/-- For every frame `S` there is a tower as in `nonempty_hopfTower_strictEValue` with the group of `S` as a
level: its coordinate ring `H` is identified with the ring of the values of `S` by the choice of a point `y` of the
Picard–Vessiot ring over the point `t = 1`, `ℓ = 0` of the base. -/
theorem exists_hopfTower_strictEValue_of_frame (hAndre : StrictECommonArithmeticFrameAvailability)
    (hBeukers : StrictELaurentRelationLifting) (S : RamFrame) :
    ∃ (T : HopfTower k₀ strictEValueAlgebra) (i : T.ι) (y : (S.amb hBeukers).datum.R →ₐ[k₀] k₀)
      (θ : (S.amb hBeukers).datum.H ≃ₐc[k₀] T.O i),
      (∀ b, y (algebraMap (S.amb hBeukers).datum.B (S.amb hBeukers).datum.R b) =
        laurentLogBasePoint k₀ b) ∧
      ∀ r, (S.amb hBeukers).datum.ev r =
        T.incl i (θ (Algebra.TensorProduct.lift
          ((Algebra.ofId k₀ (S.amb hBeukers).datum.H).comp y) (AlgHom.id k₀ (S.amb hBeukers).datum.H)
          (fun _ _ => Commute.all _ _) ((S.amb hBeukers).datum.coaction r))) := by
  obtain ⟨T, hE⟩ := exists_exhausting hBeukers hAndre S
  obtain ⟨W, hW⟩ := exists_hopfTower_of_pvDatum strictEValueAlgebra (dataSeq hBeukers S T)
    (dataHom hBeukers S T) hE
  exact ⟨W, hW 0⟩

/-- The coordinate ring of the group of a frame is a domain: the group is connected. -/
theorem isDomain_H (hAndre : StrictECommonArithmeticFrameAvailability)
    (hBeukers : StrictELaurentRelationLifting) (S : RamFrame) : IsDomain (S.amb hBeukers).datum.H := by
  obtain ⟨T, i, -, θ, -⟩ := exists_hopfTower_strictEValue_of_frame hAndre hBeukers S
  have h : Function.Injective ((T.incl i).comp (θ : (S.amb hBeukers).datum.H →ₐ[k₀] T.O i)) :=
    (T.incl_injective i).comp θ.injective
  exact h.isDomain

/-- The generic matrix `Y⁻¹ ⊗ Y` of the group of a frame. -/
def Frame.RamFrame.genMatrix (S : RamFrame) (hBeukers : StrictELaurentRelationLifting) :
    Matrix S.n S.n (S.amb hBeukers).datum.H :=
  (S.amb hBeukers).datum.transitionMatrix (m := S.n) (S.amb hBeukers).A (S.amb hBeukers).yUnit
    (S.amb hBeukers).yUnit_ode

/-- For every frame `S` there is a tower as in `nonempty_hopfTower_strictEValue` with the group of `S` as a
level, and `F(1) = C Z` with an invertible matrix `C` over the algebraic numbers and the generic matrix `Z` of
the group. -/
theorem exists_hopfTower_strictEValue_of_frame_matrix
    (hAndre : StrictECommonArithmeticFrameAvailability)
    (hBeukers : StrictELaurentRelationLifting) (S : RamFrame) :
    ∃ (T : HopfTower k₀ strictEValueAlgebra) (i : T.ι) (θ : (S.amb hBeukers).datum.H ≃ₐc[k₀] T.O i)
      (C : (Matrix S.n S.n k₀)ˣ), ∀ a b, S.value a b =
        ∑ l, algebraMap k₀ ℂ ((C : Matrix S.n S.n k₀) a l) *
          (T.incl i (θ (S.genMatrix hBeukers l b)) : ℂ) := by
  obtain ⟨T, hE⟩ := exists_exhausting hBeukers hAndre S
  obtain ⟨W, hW⟩ := exists_hopfTower_of_pvDatum_matrix strictEValueAlgebra (dataSeq hBeukers S T)
    (dataHom hBeukers S T) hE
  obtain ⟨i, y, θ, -, h⟩ := hW 0
  refine ⟨W, i, θ, Units.map y.toRingHom.mapMatrix.toMonoidHom (S.amb hBeukers).yUnit, fun a b => ?_⟩
  rw [← S.amb_ev_y' hBeukers]
  exact h S.n (S.amb hBeukers).A (S.amb hBeukers).yUnit (S.amb hBeukers).yUnit_ode a b

end EValues
