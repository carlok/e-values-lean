import EValues.Tower.Divisorial
import EValues.Tower.DivisorialAux
import EValues.Group.Components
import EValues.Toric.StableIdeals
import EValues.Toric.Units

/-!
# The properties of the divisors hold in every tower
-/

namespace EValues.HopfTower

universe u

theorem divisorial {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {E : Type u} [CommRing E]
    [IsDomain E] [Algebra k E] (T : HopfTower k E) : T.Divisorial := by
  have hdom := T.isDomain
  refine ⟨fun i P hP hh ht => ht.exists_eq_span k hh, fun {i j} h Q hQ hh ht hh' => ?_,
    fun i P hP hh ht => ?_⟩
  · have hst := Toric.flowStable (k := k) hh ht
    refine FlowStable.toric (k := k) (fun d hd x hx => ?_) (Ideal.ne_bot_of_height_eq_one hh')
    obtain ⟨d', hd', hdd⟩ := exists_locNilp_lift (T.trans h) (T.trans_injective h) d hd
    have := hst d' hd' (T.trans h x) hx
    rw [hdd] at this
    exact this
  · have hst : ¬ FlowStable k P := fun h => ht (h.toric (Ideal.ne_bot_of_height_eq_one hh))
    unfold FlowStable at hst
    push Not at hst
    obtain ⟨d, hd, hmove⟩ := hst
    obtain ⟨N, hN⟩ := exists_bound_minimalPrimes P hh d hd hmove
    exact ⟨N, fun j h => hN (T.O j) (T.trans h) (T.trans_injective h)⟩

end EValues.HopfTower
