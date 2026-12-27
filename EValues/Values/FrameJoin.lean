import EValues.Values.FrameRam

/-!
# The sum of two frames

`RamFrame.join S T` is the block sum of two ramified frames, over the common ramification `S.N * T.N`. The
data of `S` map to the data of the sum (`RamFrame.homLeft`).
-/

noncomputable section

open StrictEUnit Polynomial

namespace EValues.Frame

attribute [local instance] formalAmbientBaseAlgebra ambientTower

local notation "k₀" => IntermediateField.toSubfield (algebraicClosure ℚ ℂ)

/-- The block sum of two invertible matrices. -/
def blockUnit {R n m : Type} [CommRing R] [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (U : (Matrix n n R)ˣ) (V : (Matrix m m R)ˣ) : (Matrix (n ⊕ m) (n ⊕ m) R)ˣ where
  val := Matrix.fromBlocks U 0 0 V
  inv := Matrix.fromBlocks (U⁻¹ : (Matrix n n R)ˣ) 0 0 (V⁻¹ : (Matrix m m R)ˣ)
  val_inv := by simp [Matrix.fromBlocks_multiply]
  inv_val := by simp [Matrix.fromBlocks_multiply]

/-- Ramification of the matrix `Z`. -/
def powZ {n : Type} [Fintype n] [DecidableEq n] (m : ℕ) (Z : (Matrix n n (LaurentLogBase k₀))ˣ) :
    (Matrix n n (LaurentLogBase k₀))ˣ :=
  Units.map (powB k₀ m).toRingHom.mapMatrix.toMonoidHom Z

theorem powZ_apply {n : Type} [Fintype n] [DecidableEq n] (m : ℕ)
    (Z : (Matrix n n (LaurentLogBase k₀))ˣ) (i j : n) :
    (powZ m Z : Matrix n n (LaurentLogBase k₀)) i j =
      powB k₀ m ((Z : Matrix n n (LaurentLogBase k₀)) i j) := rfl

theorem powZ_ode {n : Type} [Fintype n] [DecidableEq n] {m : ℕ} (hm : m ≠ 0) {N : ℕ} (hN : N ≠ 0)
    (M : Matrix n n k₀) (Z : (Matrix n n (LaurentLogBase k₀))ˣ)
    (hZ : matrixDerivative (manuscriptBaseDerivation (k := k₀) N)
      (Z : Matrix n n (LaurentLogBase k₀)) =
        ramifiedConstantMatrix M * (Z : Matrix n n (LaurentLogBase k₀))) (i j : n) :
    manuscriptBaseDerivation (k := k₀) (N * m) ((powZ m Z : Matrix n n (LaurentLogBase k₀)) i j) =
      ∑ l, algebraMap k₀ (LaurentLogBase k₀) (M i l) *
        (powZ m Z : Matrix n n (LaurentLogBase k₀)) l j := by
  have h : manuscriptBaseDerivation (k := k₀) N ((Z : Matrix n n (LaurentLogBase k₀)) i j) =
      ∑ l, algebraMap k₀ (LaurentLogBase k₀) (M i l) * (Z : Matrix n n (LaurentLogBase k₀)) l j :=
    congrFun (congrFun hZ i) j
  rw [powZ_apply, ← powB_derivation k₀ hm N hN, h, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_mul, AlgHom.commutes, powZ_apply]

theorem block_map_mul {A C R n m : Type} [CommRing A] [CommRing C] [CommRing R] [Fintype n]
    [Fintype m] (a : A →+* R) (e : C →+* R) (F : Matrix n n A) (F' : Matrix m m A) (U : Matrix n n C)
    (U' : Matrix m m C) : (Matrix.fromBlocks F 0 0 F').map a * (Matrix.fromBlocks U 0 0 U').map e =
      Matrix.fromBlocks (F.map a * U.map e) 0 0 (F'.map a * U'.map e) := by
  rw [Matrix.fromBlocks_map, Matrix.fromBlocks_map, Matrix.fromBlocks_multiply]
  simp

theorem det_mem {B L n : Type} [CommRing B] [CommRing L] [Algebra B L] [Fintype n] [DecidableEq n]
    (A : Subalgebra B L) (M : Matrix n n L) (h : ∀ i j, M i j ∈ A) : M.det ∈ A := by
  have h1 : A.val (Matrix.of fun i j => (⟨M i j, h i j⟩ : A)).det = M.det :=
    A.val.map_det (Matrix.of fun i j => (⟨M i j, h i j⟩ : A))
  rw [← h1]
  exact Subtype.property _

namespace RamFrame

variable (S T : RamFrame)

/-- The block sum of two frames. -/
def join : RamFrame where
  n := S.n ⊕ T.n
  D := stage27_blockFrame S.D T.D
  N := S.N * T.N
  hN := mul_ne_zero S.hN T.hN
  Z := blockUnit (powZ T.N S.Z) (powZ S.N T.Z)
  hZ := by
    have h1 := powZ_ode T.hN S.hN S.D.M S.Z S.hZ
    have h2 := powZ_ode S.hN T.hN T.D.M T.Z T.hZ
    rw [mul_comm] at h2
    ext1 i j
    change manuscriptBaseDerivation (k := k₀) (S.N * T.N)
      (Matrix.fromBlocks (powZ T.N S.Z : Matrix _ _ _) 0 0 (powZ S.N T.Z : Matrix _ _ _) i j) =
      ∑ l, algebraMap k₀ (LaurentLogBase k₀) (Matrix.fromBlocks S.D.M 0 0 T.D.M i l) *
        Matrix.fromBlocks (powZ T.N S.Z : Matrix _ _ _) 0 0 (powZ S.N T.Z : Matrix _ _ _) l j
    rw [Fintype.sum_sum_type]
    rcases i with i | i <;> rcases j with j | j
    · simp [h1]
    · simp
    · simp
    · simp [h2]
  hpt := by
    intro i j
    change laurentLogBasePoint k₀ (Matrix.fromBlocks (powZ T.N S.Z : Matrix _ _ _) 0 0
      (powZ S.N T.Z : Matrix _ _ _) i j) = _
    rw [← Matrix.fromBlocks_one]
    rcases i with i | i <;> rcases j with j | j
    · exact (powB_point k₀ _ _).trans (S.hpt i j)
    · exact map_zero _
    · exact map_zero _
    · exact (powB_point k₀ _ _).trans (T.hpt i j)

theorem Y_eq_mul : S.Y = (S.D.F.map (stage17_ramifiedEntireFormalAlgHom k₀ S.N S.hN)) *
    ((S.Z : Matrix S.n S.n (LaurentLogBase k₀)).map (formalBaseEmbedding (k := k₀))) := by
  ext1 i j
  exact S.Y_apply i j

/-- The fundamental matrix after ramification. -/
theorem Y_map {m : ℕ} (hm : m ≠ 0) {N : ℕ} (hN : N ≠ 0) (h : N = S.N * m) :
    S.Y.map (powR k₀ hm) = (S.D.F.map (stage17_ramifiedEntireFormalAlgHom k₀ N hN)) *
      ((powZ m S.Z : Matrix S.n S.n (LaurentLogBase k₀)).map (formalBaseEmbedding (k := k₀))) := by
  subst h
  ext1 i j
  rw [Matrix.map_apply, Y_apply, map_sum, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_mul, powR_entire k₀ hm S.N S.hN, powR_base]
  rfl

theorem join_Y : (S.join T).Y =
    Matrix.fromBlocks (S.Y.map (powR k₀ T.hN)) 0 0 (T.Y.map (powR k₀ S.hN)) := by
  rw [S.Y_map T.hN (mul_ne_zero S.hN T.hN) rfl, T.Y_map S.hN (mul_ne_zero S.hN T.hN) (mul_comm _ _)]
  exact (S.join T).Y_eq_mul.trans (block_map_mul
    (stage17_ramifiedEntireFormalAlgHom k₀ (S.N * T.N) (mul_ne_zero S.hN T.hN)).toRingHom
    (formalBaseEmbedding (k := k₀)).toRingHom S.D.F T.D.F (powZ T.N S.Z) (powZ S.N T.Z))

variable (hBeukers : StrictELaurentRelationLifting)

theorem join_y_inl (i j : S.n) : powR k₀ T.hN (S.Y i j) = (S.join T).Y (Sum.inl i) (Sum.inl j) := by
  rw [join_Y]; rfl

theorem join_y_inr (i j : T.n) : powR k₀ S.hN (T.Y i j) = (S.join T).Y (Sum.inr i) (Sum.inr j) := by
  rw [join_Y]; rfl

theorem join_det : (S.join T).Y.det = powR k₀ T.hN S.Y.det * powR k₀ S.hN T.Y.det := by
  have h1 : powR k₀ T.hN S.Y.det = (S.Y.map (powR k₀ T.hN)).det := (powR k₀ T.hN).map_det S.Y
  have h2 : powR k₀ S.hN T.Y.det = (T.Y.map (powR k₀ S.hN)).det := (powR k₀ S.hN).map_det T.Y
  rw [h1, h2, join_Y]
  exact Matrix.det_fromBlocks_zero₂₁ _ _ _

/-- The data of the first summand map to the data of the sum. -/
def homLeft : (S.amb hBeukers).datum.Hom ((S.join T).amb hBeukers).datum := by
  have hY : ∀ i j, powR k₀ T.hN ((S.amb hBeukers).Y i j) ∈ ((S.join T).amb hBeukers).R := fun i j => by
    have h : powR k₀ T.hN ((S.amb hBeukers).Y i j) =
      (((S.join T).amb hBeukers).y (Sum.inl i) (Sum.inl j) : RatFunc _) := S.join_y_inl T i j
    rw [h]
    exact Subtype.property _
  have hdi : powR k₀ T.hN (S.amb hBeukers).Y.det⁻¹ ∈ ((S.join T).amb hBeukers).R := by
    have h1 : powR k₀ S.hN T.Y.det ≠ 0 := fun h0 => (S.join T).Y_det (by rw [join_det, h0, mul_zero])
    have h2 : powR k₀ T.hN S.Y.det⁻¹ = powR k₀ S.hN T.Y.det * (S.join T).Y.det⁻¹ := by
      rw [join_det, map_inv₀, mul_inv, mul_left_comm, mul_inv_cancel₀ h1, mul_one]
    have h3 : powR k₀ S.hN T.Y.det ∈ ((S.join T).amb hBeukers).R := by
      have h4 : powR k₀ S.hN T.Y.det = (T.Y.map (powR k₀ S.hN)).det := (powR k₀ S.hN).map_det T.Y
      rw [h4]
      refine det_mem _ _ fun i j => ?_
      have h5 : T.Y.map (powR k₀ S.hN) i j =
        (((S.join T).amb hBeukers).y (Sum.inr i) (Sum.inr j) : RatFunc _) := S.join_y_inr T i j
      rw [h5]
      exact Subtype.property _
    exact h2 ▸ Subalgebra.mul_mem _ h3 (Subtype.property ((S.join T).amb hBeukers).di)
  exact AmbData.hom T.hN rfl hY hdi fun i j => by
    have h : AmbData.φ T.hN hY hdi ((S.amb hBeukers).y i j) =
      ((S.join T).amb hBeukers).y (Sum.inl i) (Sum.inl j) := Subtype.ext (S.join_y_inl T i j)
    rw [h]
    exact ((S.join T).amb_ev_y hBeukers (Sum.inl i) (Sum.inl j)).trans (S.amb_ev_y hBeukers i j).symm

end RamFrame

end EValues.Frame
