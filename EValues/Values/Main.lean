import EValues.Values.FrameValues

/-!
# The ring of values of strict E-functions is a tower of algebraic groups

Theorem 1.1(a) of the paper: under the theorems of André (existence of arithmetic frames) and
of Beukers (lifting of relations), the ring of strict E-values is the directed union of coordinate rings of
algebraic groups along surjective homomorphisms (`nonempty_hopfTower_strictEValue`).
-/

noncomputable section

open StrictEUnit
open scoped TensorProduct

namespace EValues.Frame

local notation "k₀" => IntermediateField.toSubfield (algebraicClosure ℚ ℂ)

/-- The sequence of the frames `S`, `S ⊕ T 0`, `S ⊕ T 0 ⊕ T 1`, … -/
def sums (S : RamFrame) (T : ℕ → RamFrame) : ℕ → RamFrame
  | 0 => S
  | n + 1 => (sums S T n).join (T n)

variable (hBeukers : StrictELaurentRelationLifting)

/-- The data of the frames `sums S T n`. -/
def dataSeq (S : RamFrame) (T : ℕ → RamFrame) (n : ℕ) : PVDatum k₀ ℂ := ((sums S T n).amb hBeukers).datum

/-- The homomorphisms between the data of the frames `sums S T n`. -/
def dataHom (S : RamFrame) (T : ℕ → RamFrame) (n : ℕ) :
    (dataSeq hBeukers S T n).Hom (dataSeq hBeukers S T (n + 1)) :=
  (sums S T n).homLeft (T n) hBeukers

/-- There are countably many frames that, together with a given one, exhaust the strict E-values. -/
theorem exists_exhausting (hAndre : StrictECommonArithmeticFrameAvailability) (S : RamFrame) :
    ∃ T : ℕ → RamFrame,
      ∀ x, x ∈ strictEValueAlgebra ↔ ∃ n r, (dataSeq hBeukers S T n).ev r = x := by
  obtain ⟨u, hu⟩ := countable_isStrictEValue.exists_eq_range ⟨0, strictEValueAlgebra.zero_mem⟩
  have h (n : ℕ) : ∃ T : RamFrame, T.Covers (u n) :=
    exists_ramFrame_covers hAndre (show u n ∈ {u : ℂ | IsStrictEValue u} from hu ▸ ⟨n, rfl⟩)
  choose T hT using h
  refine ⟨T, fun x => ⟨fun hx => ?_, ?_⟩⟩
  · obtain ⟨n, rfl⟩ : x ∈ Set.range u := hu ▸ hx
    obtain ⟨r, hr⟩ := ((hT n).join_right (sums S T n)).exists_ev hBeukers
    exact ⟨n + 1, r, hr⟩
  · rintro ⟨n, r, rfl⟩
    exact (sums S T n).ev_mem hBeukers r

instance : IsAlgClosed k₀ := stage17_algebraicTaylorField_isAlgClosed

end EValues.Frame

namespace EValues

open EValues.Frame

local notation "k₀" => IntermediateField.toSubfield (algebraicClosure ℚ ℂ)

/-- **The first assertion of Theorem 1.1.** The ring of values of strict E-functions is a tower of
algebraic groups over the field of algebraic numbers. -/
theorem nonempty_hopfTower_strictEValue (hAndre : StrictECommonArithmeticFrameAvailability)
    (hBeukers : StrictELaurentRelationLifting) :
    Nonempty (HopfTower k₀ strictEValueAlgebra) := by
  obtain ⟨S, -⟩ := exists_ramFrame_covers hAndre strictEValueAlgebra.zero_mem
  obtain ⟨T, hE⟩ := exists_exhausting hBeukers hAndre S
  exact nonempty_hopfTower_of_pvDatum strictEValueAlgebra (dataSeq hBeukers S T) (dataHom hBeukers S T) hE

end EValues
