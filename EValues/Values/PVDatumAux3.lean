import PVConstantAlgebra
import EValues.Values.PVDatumAux

/-!
# Functoriality of the algebra of constants of `R ⊗[B] R`

A homomorphism `φ : R → R'` of differential rings over a homomorphism `β : B → B'` of the bases gives a
homomorphism of the algebras of constants (`constHom`), compatible with the multiplication maps
`R ⊗[k] H → R ⊗[B] R` (`multiplication_map`) and with the coactions (`coaction_equivariant`).
-/

open scoped TensorProduct

namespace EValues.PVAux

open StrictEUnit

section Single

variable {k B R : Type} [Field k] [CommRing B] [CommRing R]
  [Algebra k B] [Algebra k R] [Algebra B R] [IsScalarTower k B R]
  (dB : Derivation k B B) (d : Derivation k R R)
  (hb : ∀ b, d (algebraMap B R b) = algebraMap B R (dB b))
  (he : Function.Bijective (pvConstantMultiplication dB d hb))

/-- The multiplication map as an equivalence. -/
noncomputable def mulEquiv : R ⊗[k] pvConstantAlgebra dB d hb ≃ₐ[R] R ⊗[B] R :=
  AlgEquiv.ofBijective (pvConstantMultiplication dB d hb) he

theorem mulEquiv_tmul (r : R) (c : pvConstantAlgebra dB d hb) :
    mulEquiv dB d hb he (r ⊗ₜ[k] c) = (r ⊗ₜ[B] (1 : R)) * (c : R ⊗[B] R) := rfl

/-- The coaction `r ↦ e⁻¹ (1 ⊗ r)`. -/
noncomputable def coaction : R →ₐ[k] R ⊗[k] pvConstantAlgebra dB d hb :=
  ((mulEquiv dB d hb he).symm.toAlgHom.restrictScalars k).comp
    ((Algebra.TensorProduct.includeRight : R →ₐ[B] R ⊗[B] R).restrictScalars k)

theorem mulEquiv_coaction (r : R) : mulEquiv dB d hb he (coaction dB d hb he r) = 1 ⊗ₜ[B] r :=
  (mulEquiv dB d hb he).apply_symm_apply _

end Single

section Functor

variable {k B R B' R' : Type} [Field k] [CommRing B] [CommRing R] [CommRing B'] [CommRing R']
  [Algebra k B] [Algebra k R] [Algebra B R] [IsScalarTower k B R]
  [Algebra k B'] [Algebra k R'] [Algebra B' R'] [IsScalarTower k B' R']
  (β : B →ₐ[k] B') (φ : R →ₐ[k] R') (comm : ∀ b, φ (algebraMap B R b) = algebraMap B' R' (β b))

/-- The homomorphism `φ ⊗ φ : R ⊗[B] R → R' ⊗[B'] R'`. -/
noncomputable def sqHom : R ⊗[B] R →ₐ[k] R' ⊗[B'] R' :=
  { pairHom ((Algebra.TensorProduct.includeLeft : R' →ₐ[B'] R' ⊗[B'] R').toRingHom.comp φ.toRingHom)
      ((Algebra.TensorProduct.includeRight : R' →ₐ[B'] R' ⊗[B'] R').toRingHom.comp φ.toRingHom)
      (fun b => by
        change φ (algebraMap B R b) ⊗ₜ[B'] (1 : R') = (1 : R') ⊗ₜ[B'] φ (algebraMap B R b)
        rw [comm, Algebra.TensorProduct.tmul_one_eq_one_tmul]) with
    commutes' := fun c => by
      change (φ (algebraMap k R c) ⊗ₜ[B'] (1 : R')) * ((1 : R') ⊗ₜ[B'] φ 1) = _
      rw [φ.commutes, map_one, Algebra.TensorProduct.tmul_mul_tmul, mul_one, mul_one]
      rfl }

@[simp] theorem sqHom_tmul (r s : R) : sqHom β φ comm (r ⊗ₜ[B] s) = φ r ⊗ₜ[B'] φ s := by
  change (φ r ⊗ₜ[B'] (1 : R')) * ((1 : R') ⊗ₜ[B'] φ s) = _
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

variable (dB : Derivation k B B) (d : Derivation k R R)
  (hb : ∀ b, d (algebraMap B R b) = algebraMap B R (dB b))
  (dB' : Derivation k B' B') (d' : Derivation k R' R')
  (hb' : ∀ b, d' (algebraMap B' R' b) = algebraMap B' R' (dB' b))
  (hφ : ∀ r, φ (d r) = d' (φ r))

include hφ in
theorem sqHom_derivation (z : R ⊗[B] R) :
    relativeTensorDerivation dB' d' hb' (sqHom β φ comm z) =
      sqHom β φ comm (relativeTensorDerivation dB d hb z) := by
  induction z using TensorProduct.inductionOn with
  | tmul r s =>
    rw [sqHom_tmul, relativeTensorDerivation_tmul, relativeTensorDerivation_tmul, map_add, sqHom_tmul,
      sqHom_tmul, hφ, hφ]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

/-- The homomorphism of the algebras of constants. -/
noncomputable def constHom : pvConstantAlgebra dB d hb →ₐ[k] pvConstantAlgebra dB' d' hb' :=
  ((sqHom β φ comm).comp (pvConstantAlgebra dB d hb).val).codRestrict _ fun c => by
    change relativeTensorDerivation dB' d' hb' (sqHom β φ comm (c : R ⊗[B] R)) = 0
    rw [sqHom_derivation β φ comm dB d hb dB' d' hb' hφ,
      show relativeTensorDerivation dB d hb (c : R ⊗[B] R) = 0 from c.2, map_zero]

theorem coe_constHom (c : pvConstantAlgebra dB d hb) :
    (constHom β φ comm dB d hb dB' d' hb' hφ c : R' ⊗[B'] R') = sqHom β φ comm (c : R ⊗[B] R) := rfl

variable (he : Function.Bijective (pvConstantMultiplication dB d hb))
  (he' : Function.Bijective (pvConstantMultiplication dB' d' hb'))

theorem multiplication_map (z : R ⊗[k] pvConstantAlgebra dB d hb) :
    mulEquiv dB' d' hb' he'
        (Algebra.TensorProduct.map φ (constHom β φ comm dB d hb dB' d' hb' hφ) z) =
      sqHom β φ comm (mulEquiv dB d hb he z) := by
  induction z using TensorProduct.inductionOn with
  | tmul r c =>
    rw [Algebra.TensorProduct.map_tmul, mulEquiv_tmul, mulEquiv_tmul, map_mul, sqHom_tmul, map_one,
      coe_constHom]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

theorem coaction_equivariant (r : R) :
    coaction dB' d' hb' he' (φ r) =
      Algebra.TensorProduct.map φ (constHom β φ comm dB d hb dB' d' hb' hφ)
        (coaction dB d hb he r) := by
  apply (mulEquiv dB' d' hb' he').injective
  rw [multiplication_map β φ comm dB d hb dB' d' hb' hφ he he', mulEquiv_coaction, mulEquiv_coaction,
    sqHom_tmul, map_one]

end Functor

end EValues.PVAux
