import EValues.Tower.Basic
import EValues.Group.Flat
import EValues.Group.Smooth
import TauCeti.RingTheory.RingHom.Flat
import TauCeti.RingTheory.IntegralClosure.DirectLimit
import TauCeti.RingTheory.Ideal.TensorProduct

/-!
# Theorem 1.1: flatness, normality and coherence
-/

namespace EValues.HopfTower

open TensorProduct

universe u

variable {k : Type u} [Field k] {E : Type u} [CommRing E] [Algebra k E] (T : HopfTower k E)

/-- `E` is flat over every level: a relation in `E` lives in a level that is flat over the given
one, so it is trivial there. -/
theorem flat_incl (i : T.ι) : (T.incl i : T.O i →+* E).Flat := by
  classical
  algebraize [(T.incl i : T.O i →+* E)]
  change Module.Flat (T.O i) E
  refine Module.Flat.of_forall_isTrivialRelation fun {l a x} hax => ?_
  obtain ⟨j, hij, hj⟩ := T.exists_ge_finset i (Finset.univ.image x)
  choose y hy using fun m : Fin l => hj (x m) (by simp)
  have hfl : (T.trans hij : T.O i →+* T.O j).Flat :=
    (faithfullyFlat_of_injective (T.trans hij) (T.trans_injective hij)).flat
  have h0 : ∑ m, (T.trans hij : T.O i →+* T.O j) (a m) * y m = 0 := by
    apply T.incl_injective j
    rw [map_sum, map_zero, ← hax]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_mul, hy, Algebra.smul_def]
    exact congrArg (· * x m) (T.incl_trans hij (a m))
  obtain ⟨n, c, z, hz, hc⟩ := hfl.exists_eq_sum_mul_of_sum_mul_eq_zero h0
  refine ⟨n, c, fun m => T.incl j (z m), fun m => ?_, fun m => ?_⟩
  · rw [← hy m, hz m, map_sum]
    refine Finset.sum_congr rfl fun m' _ => ?_
    rw [map_mul, Algebra.smul_def]
    exact congrArg (· * _) (T.incl_trans hij (c m m'))
  · simpa [smul_eq_mul] using hc m

/-- Theorem 1.1(a): `E` is faithfully flat over every level. -/
theorem faithfullyFlat_incl (i : T.ι) : (T.incl i : T.O i →+* E).FaithfullyFlat := by
  classical
  have hflat := T.flat_incl i
  algebraize [(T.incl i : T.O i →+* E)]
  change Module.FaithfullyFlat (T.O i) E
  refine ⟨fun m hm h => ?_⟩
  rw [Ideal.smul_top_eq_map, Submodule.restrictScalars_eq_top_iff, Ideal.eq_top_iff_one,
    Ideal.mem_map_iff_exists_sum_mul_map] at h
  obtain ⟨a, ha, c, hc⟩ := h
  obtain ⟨j, hij, hj⟩ := T.exists_ge_finset i (Finset.univ.image c)
  choose y hy using fun m : a => hj (c m) (by simp)
  have hff := faithfullyFlat_of_injective (T.trans hij) (T.trans_injective hij)
  have h1 : (1 : T.O j) ∈ m.map (T.trans hij : T.O i →+* T.O j) := by
    have h2 : (1 : T.O j) = ∑ n : a, y n * (T.trans hij : T.O i →+* T.O j) n := by
      apply T.incl_injective j
      rw [map_one, ← hc, map_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [map_mul, hy]
      exact congrArg (c n * ·) (T.incl_trans hij (n : T.O i)).symm
    rw [h2]
    exact Ideal.sum_mem _ fun n _ => Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (ha n.2))
  apply hm.ne_top
  algebraize [(T.trans hij : T.O i →+* T.O j)]
  have h3 := Ideal.comap_map_eq_self_of_faithfullyFlat (B := T.O j) m
  rw [← h3, Ideal.eq_top_iff_one, Ideal.mem_comap, map_one]
  exact h1

/-- Theorem 1.1(a): divisibility in `E` between elements of a level holds in the level. For a domain
this says that `E ∩ Frac (O i) = O i`. -/
theorem dvd_of_incl_dvd {i : T.ι} {x y : T.O i} (h : T.incl i x ∣ T.incl i y) : x ∣ y := by
  have hff := T.faithfullyFlat_incl i
  algebraize [(T.incl i : T.O i →+* E)]
  have h3 := Ideal.comap_map_eq_self_of_faithfullyFlat (B := E) (Ideal.span {x})
  rw [← Ideal.mem_span_singleton, ← h3, Ideal.mem_comap, Ideal.map_span, Set.image_singleton,
    Ideal.mem_span_singleton]
  exact h

/-- Theorem 1.1(a): an element of a level that is a unit of `E` is a unit of the level. -/
theorem isUnit_of_isUnit_incl {i : T.ι} {x : T.O i} (h : IsUnit (T.incl i x)) : IsUnit x :=
  isUnit_of_dvd_one (T.dvd_of_incl_dvd (by rw [map_one]; exact h.dvd))

include T in
/-- Theorem 1.1(b): `E` is integrally closed. -/
theorem isIntegrallyClosed [CharZero k] [IsDomain E] : IsIntegrallyClosed E := by
  have : IsDirectedOrder T.ι := ⟨T.directed⟩
  have : ∀ i, IsDomain (T.O i) := T.isDomain
  have : ∀ i, IsIntegrallyClosed (T.O i) := fun i => isIntegrallyClosed_of_hopf (k := k)
  exact TauCeti.isIntegrallyClosed_of_directed
    (fun i j h => (T.trans h : T.O i →+* T.O j)) (fun i => (T.incl i : T.O i →+* E))
    (fun i j h x => T.incl_trans h x) T.exhaust
    (fun i y hy => ⟨i, le_rfl, by
      have : y = 0 := T.incl_injective i (by rw [map_zero]; exact hy)
      rw [this, map_zero]⟩)

include T in
/-- Theorem 1.1(b): `E` is coherent. -/
theorem finitePresentation_of_fg {I : Ideal E} (hI : I.FG) : Module.FinitePresentation E I := by
  classical
  obtain ⟨s, rfl⟩ := hI
  obtain ⟨i₀⟩ := T.nonempty
  obtain ⟨i, -, hi⟩ := T.exists_ge_finset i₀ s
  have hflat := T.flat_incl i
  algebraize [(T.incl i : T.O i →+* E)]
  choose! g hg using hi
  have : IsNoetherianRing (T.O i) := Algebra.FiniteType.isNoetherianRing k _
  let J : Ideal (T.O i) := Ideal.span (s.image g)
  have hJ : J.map (algebraMap (T.O i) E) = Ideal.span s := by
    rw [Ideal.map_span]
    congr 1
    ext x
    simp only [Finset.coe_image, Set.mem_image, exists_exists_and_eq_and]
    constructor
    · rintro ⟨y, hy, rfl⟩
      have := hg y hy
      rw [show algebraMap (T.O i) E (g y) = y from this]; exact hy
    · exact fun hx => ⟨x, hx, hg x hx⟩
  have : Module.FinitePresentation (T.O i) J := Module.finitePresentation_of_finite _ _
  -- By flatness `E ⊗ J` is isomorphic to `J E`.
  let f : E ⊗[T.O i] J →ₗ[E] E :=
    (AlgebraTensorModule.rid (T.O i) E E).toLinearMap ∘ₗ J.subtype.baseChange E
  have hf : Function.Injective f := (AlgebraTensorModule.rid (T.O i) E E).injective.comp
    (Module.Flat.lTensor_preserves_injective_linearMap _ J.injective_subtype)
  have hrange : LinearMap.range f = Ideal.span (s : Set E) := by
    rw [← hJ, Ideal.map_eq_baseChange_map_rid, LinearMap.range_comp, Submodule.baseChange]
  exact .of_equiv (LinearEquiv.ofInjective f hf ≪≫ₗ LinearEquiv.ofEq _ _ hrange)

/-- Theorem 1.1(b): the Krull dimension of `E` is at least that of every level. -/
theorem ringKrullDim_le (i : T.ι) : ringKrullDim (T.O i) ≤ ringKrullDim E := by
  have hff := T.faithfullyFlat_incl i
  algebraize [(T.incl i : T.O i →+* E)]
  refine iSup_le fun l => ?_
  obtain ⟨P, hP, hPl⟩ := Ideal.exists_isPrime_liesOver_of_faithfullyFlat (B := E) l.last.asIdeal
  obtain ⟨L, hL, -⟩ := Ideal.exists_ltSeries_of_hasGoingDown (S := E) l P
  exact hL ▸ le_iSup (fun p : LTSeries (PrimeSpectrum E) => (p.length : WithBot ℕ∞)) L

end EValues.HopfTower
