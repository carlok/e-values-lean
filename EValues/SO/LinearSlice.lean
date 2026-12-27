import EValues.Sp.LinearSlice
import TauCeti.RingTheory.Derivation.TaylorExp

/-!
# Primes from locally nilpotent derivations and a symmetric form

For elements `G`, `b` of a ring let `conductor G b` be the radical of the ideal of all `r` such that
`G` divides `r b`. It is stable under every locally nilpotent derivation that kills `G`
(`map_mem_conductor`). This is a flexible coprimality test: `G` and `F` are coprime if the
derivations that kill `G` spread `F` to functions without common zero.

Let `L` be a linear map from a space `V` with a symmetric bilinear form `B` to a domain `C`, whose
values have no common zero, such that the nilpotent transformations
`w ↦ B a w • t - B t w • a`, `B t t = 0`, `B a t = 0`, of `V` are induced by locally nilpotent
derivations of `C` that kill `ξ`. The two theorems `prime_of_symmetric` and
`prime_of_symmetric_of_isotropic` say that `L v + ξ` is prime if the orthogonal space of `v` contains
a non-degenerate space of dimension three, and if `v` is isotropic, `ξ ≠ 0` and the orthogonal space
of `v` contains a hyperbolic plane. They are applied to the functions `w ↦ uᵀ X w` on `SOₙ` and on
the groups that map onto `SOₙ`.
-/

namespace EValues

universe u v

section Conductor

variable {C : Type v} [CommRing C]

/-- The radical of the ideal of all `r` such that `G` divides `r b`. -/
def conductor (G b : C) : Ideal C := ((Ideal.span {G}).colon {b}).radical

theorem mem_conductor {G b r : C} : r ∈ conductor G b ↔ ∃ n : ℕ, G ∣ r ^ n * b := by
  rw [conductor, Ideal.mem_radical_iff]
  simp only [Submodule.mem_colon_singleton, smul_eq_mul, Ideal.mem_span_singleton]

theorem mem_conductor_of_dvd {G b r : C} (h : G ∣ r * b) : r ∈ conductor G b :=
  mem_conductor.2 ⟨1, by rwa [pow_one]⟩

theorem dvd_of_conductor_eq_top {G b : C} (h : conductor G b = ⊤) : G ∣ b := by
  obtain ⟨n, hn⟩ := mem_conductor.1 (h ▸ Submodule.mem_top : (1 : C) ∈ conductor G b)
  simpa using hn

/-- A locally nilpotent derivation that kills `G` preserves `conductor G b`. -/
theorem map_mem_conductor {k : Type u} [Field k] [CharZero k] [Algebra k C] (D : Derivation k C C)
    (hD : LocNilp D) {G b r : C} (hG : D G = 0) (hr : r ∈ conductor G b) :
    D r ∈ conductor G b := by
  obtain ⟨n, a, ha⟩ := mem_conductor.1 hr
  let _ : Algebra ℚ C := Algebra.compHom C (algebraMap ℚ k)
  replace hD : ∀ a, ∃ n, (⇑D)^[n] a = 0 := hD
  let ψ := D.taylorExpPolynomial hD
  have hψG : ψ G = Polynomial.C G := by
    ext i
    rw [D.coeff_taylorExpPolynomial, Polynomial.coeff_C]
    rcases i with _ | i
    · simp
    · rw [Function.iterate_succ_apply, hG, iterate_map_zero, smul_zero, ite_eq_right i.succ_ne_zero]
  rw [conductor, Ideal.radical_eq_sInf, Submodule.mem_sInf]
  rintro (p : Ideal C) ⟨(hIp : _ ≤ p), (hp : p.IsPrime)⟩
  by_contra hrp
  let S := Localization.AtPrime p
  let J : Ideal S := Ideal.span {algebraMap C S G}
  let q : C →+* S ⧸ J := (Ideal.Quotient.mk J).comp (algebraMap C S)
  -- `b` is not zero in `S / G S`
  have hb : q b ≠ 0 := by
    intro h
    have h1 : algebraMap C S b ∈ (Ideal.span {G}).map (algebraMap C S) := by
      rw [Ideal.map_span, Set.image_singleton]
      exact Ideal.Quotient.eq_zero_iff_mem.1 h
    obtain ⟨⟨⟨x, hx⟩, s⟩, hs⟩ := (IsLocalization.mem_map_algebraMap_iff p.primeCompl S).1 h1
    rw [← map_mul] at hs
    obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists p.primeCompl S).1 hs
    refine (mul_mem c.2 s.2 : (c * s : C) ∈ p.primeCompl) (hIp ?_)
    rw [Submodule.mem_colon_singleton, smul_eq_mul]
    have h2 : (c * s * b : C) = c * x := by
      rw [← hc]
      ring
    rw [h2]
    exact Ideal.mul_mem_left _ _ hx
  have h0 : ((ψ r).map q) ^ n * (ψ b).map q = 0 := by
    have hq : q G = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span rfl)
    rw [← Polynomial.map_pow, ← Polynomial.map_mul, ← map_pow, ← map_mul, ha, map_mul, hψG,
      Polynomial.map_mul, Polynomial.map_C, hq, Polynomial.C_0, zero_mul]
  have hb' : (ψ b).map q ≠ 0 := by
    intro h
    refine hb ?_
    have h1 := congrArg (fun P : Polynomial (S ⧸ J) ↦ P.coeff 0) h
    simpa [ψ, Polynomial.coeff_map, D.coeff_taylorExpPolynomial] using h1
  have hr' : (ψ r).map q ∉ nonZeroDivisors (Polynomial (S ⧸ J)) := fun h ↦
    hb' ((mul_right_mem_nonZeroDivisors_eq_zero_iff (pow_mem h n)).1 (by rwa [mul_comm] at h0))
  obtain ⟨c, hc, hcr⟩ := Polynomial.notMem_nonZeroDivisors_iff.1 hr'
  have h1 := congrArg (fun P : Polynomial (S ⧸ J) ↦ P.coeff 1) hcr
  have h2 : ((ψ r).map q).coeff 1 = q (D r) := by
    rw [Polynomial.coeff_map, D.coeff_taylorExpPolynomial]
    simp
  have hu : IsUnit (q (D r)) :=
    (IsLocalization.map_units S (⟨D r, hrp⟩ : p.primeCompl)).map (Ideal.Quotient.mk J)
  simp only [AddMonoidAlgebra.coeff_smul_apply, h2, smul_eq_mul, Polynomial.coeff_zero] at h1
  exact hc ((hu.mul_left_eq_zero).1 h1)

end Conductor

section Symmetric

variable {k : Type u} [Field k] {V : Type*} [AddCommGroup V] [Module k V] (B : V →ₗ[k] V →ₗ[k] k)

/-- The vectors `z` and `z'` are isotropic and `B z z' = 1`, and `s` is orthogonal to both and not
isotropic. -/
structure Triple (z z' s : V) : Prop where
  zz : B z z = 0
  zz' : B z z' = 1
  z'z : B z' z = 1
  z'z' : B z' z' = 0
  sz : B s z = 0
  sz' : B s z' = 0
  ss : B s s ≠ 0

variable {B} {z z' s : V}

theorem Triple.swap (h : Triple B z z' s) : Triple B z' z s :=
  ⟨h.z'z', h.z'z, h.zz', h.zz, h.sz', h.sz, h.ss⟩

/-- A subspace that contains `z` and is stable under the transformations
`w ↦ B a w • z' - B z' w • a`, `B a z' = 0`, is the whole space. -/
theorem Triple.eq_top (h : Triple B z z' s) (P : Submodule k V) (hz : z ∈ P)
    (hP : ∀ a, B a z' = 0 → ∀ w ∈ P, B a w • z' - B z' w • a ∈ P) : P = ⊤ := by
  have h1 (a : V) (ha : B a z = 0) (ha' : B a z' = 0) : a ∈ P := by
    have := hP a ha' z hz
    rwa [ha, h.z'z, zero_smul, zero_sub, one_smul, neg_mem_iff] at this
  have h2 : z' ∈ P := by
    have h3 := hP s h.sz' s (h1 s h.sz h.sz')
    have h4 := P.smul_mem (B s s)⁻¹ (add_mem h3 (P.smul_mem (B z' s) (h1 s h.sz h.sz')))
    rwa [sub_add_cancel, smul_smul, inv_mul_cancel₀ h.ss, one_smul] at h4
  refine (Submodule.eq_top_iff'.2 fun w ↦ ?_)
  have h5 : w - B w z' • z - B w z • z' ∈ P := by
    refine h1 _ ?_ ?_
    · simp [h.zz, h.z'z]
    · simp [h.zz', h.z'z']
  have h6 := add_mem (add_mem h5 (P.smul_mem (B w z) h2)) (P.smul_mem (B w z') hz)
  rwa [sub_add_cancel, sub_add_cancel] at h6

variable [CharZero k] {C : Type v} [CommRing C] [Algebra k C]

variable (B) in
/-- The nilpotent transformations `w ↦ B a w • t - B t w • a` are induced, by means of `L`, by
locally nilpotent derivations that kill `ξ`. -/
def Acts (L : V →ₗ[k] C) (ξ : C) : Prop :=
  ∀ a t, B t t = 0 → B a t = 0 → ∃ D : Derivation k C C, LocNilp D ∧ D ξ = 0 ∧
    ∀ w, D (L w) = B a w • L t - B t w • L a

variable {L : V →ₗ[k] C} {ξ : C}

/-- If `G` is killed by the derivations of the transformations `w ↦ B a w • z' - B z' w • a`, and if
`L z` lies in `conductor G b`, then `G` divides `b`. -/
theorem Triple.dvd (h : Triple B z z' s) (hL : Ideal.span (Set.range L) = ⊤) {G b : C}
    (hG : ∀ a, B a z' = 0 → ∃ D : Derivation k C C, LocNilp D ∧ D G = 0 ∧
      ∀ w, D (L w) = B a w • L z' - B z' w • L a) (hz : L z ∈ conductor G b) : G ∣ b := by
  let P : Submodule k V := ((conductor G b).restrictScalars k).comap L
  have hP : P = ⊤ := by
    refine h.eq_top P hz fun a ha w hw ↦ ?_
    obtain ⟨D, hD, hDG, hDL⟩ := hG a ha
    have h1 := map_mem_conductor D hD hDG hw
    rwa [hDL, ← map_smul, ← map_smul, ← map_sub] at h1
  refine dvd_of_conductor_eq_top (top_le_iff.1 ?_)
  rw [← hL, Ideal.span_le]
  rintro _ ⟨w, rfl⟩
  exact (hP ▸ Submodule.mem_top : w ∈ P)

variable [IsDomain C]

omit [CharZero k] in
theorem Triple.ne_zero (h : Triple B z z' s) (hL : Ideal.span (Set.range L) = ⊤)
    (hact : Acts B L ξ) : L z ≠ 0 := by
  intro h0
  have hP : LinearMap.ker L = ⊤ := by
    refine h.eq_top _ h0 fun a ha w hw ↦ ?_
    obtain ⟨D, -, -, hDL⟩ := hact a z' h.z'z' ha
    rw [LinearMap.mem_ker, map_sub, map_smul, map_smul, ← hDL, LinearMap.mem_ker.1 hw, map_zero]
  rw [LinearMap.ker_eq_top.1 hP] at hL
  have h1 : Ideal.span (Set.range (0 : V →ₗ[k] C)) = ⊥ := by
    rw [Ideal.span_eq_bot]
    rintro _ ⟨w, rfl⟩
    rfl
  exact bot_ne_top (h1 ▸ hL)

omit [IsDomain C] in
/-- `L z` and `L z'` are coprime. -/
theorem Triple.coprime (h : Triple B z z' s) (hL : Ideal.span (Set.range L) = ⊤)
    (hact : Acts B L ξ) (n : ℕ) {b : C} (hb : L z ∣ L z' ^ n * b) : L z ∣ b := by
  induction n with
  | zero => simpa using hb
  | succ n ih =>
    refine ih (h.swap.dvd hL (fun a ha ↦ ?_) (mem_conductor_of_dvd (by
      rwa [pow_succ', mul_assoc] at hb)))
    obtain ⟨D, hD, -, hDL⟩ := hact a z h.zz ha
    exact ⟨D, hD, by rw [hDL, ha, h.zz, zero_smul, zero_smul, sub_zero], hDL⟩

/-- `L z` and `ξ` are coprime if `ξ ≠ 0`. -/
theorem Triple.coprime' (h : Triple B z z' s) (hL : Ideal.span (Set.range L) = ⊤)
    (hact : Acts B L ξ) (hξ : ξ ≠ 0) (n : ℕ) {b : C} (hb : L z ∣ ξ ^ n * b) : L z ∣ b := by
  induction n with
  | zero => simpa using hb
  | succ n ih =>
    refine ih ?_
    obtain ⟨y, hy⟩ := hb
    obtain ⟨y', rfl⟩ : ξ ∣ y :=
      h.dvd hL (fun a ha ↦ hact a z' h.z'z' ha) (mem_conductor_of_dvd ⟨ξ ^ n * b, by
        rw [← hy, pow_succ', mul_assoc]⟩)
    refine ⟨y', mul_left_cancel₀ hξ ?_⟩
    linear_combination hy

/-- The common part of the two theorems: `F` is prime if a power of a function `H` that is coprime to
`L z` lies in the ideal of all `r` such that `F` divides `r x`, when this ideal contains `L z`. -/
theorem Triple.prime (h : Triple B z z' s) (hL : Ideal.span (Set.range L) = ⊤)
    (hact : Acts B L ξ) {v a : V} (hzv : B z v = 0) (haz : B a z = 0) (hav : B a v = 1) {H : C}
    (hH : ∀ n b, L z ∣ H ^ n * b → L z ∣ b)
    (hF : ∀ x, L z ∈ conductor (L v + ξ) x → H ∈ conductor (L v + ξ) x) : Prime (L v + ξ) := by
  obtain ⟨D, hD, hDξ, hDL⟩ := hact a z h.zz haz
  have h1 : D (L v + ξ) = L z := by
    rw [map_add, hDξ, add_zero, hDL, hav, hzv, one_smul, zero_smul, sub_zero]
  have hz0 : L z ≠ 0 := h.ne_zero hL hact
  have hF0 : L v + ξ ≠ 0 := fun h0 ↦ hz0 (by rw [← h1, h0, map_zero])
  refine prime_of_slice_of_coprime D hD h1 ?_ hz0 ?_
  · rw [hDL, haz, h.zz, zero_smul, zero_smul, sub_zero]
  · rintro x ⟨c, hc⟩
    obtain ⟨n, c', hc'⟩ := mem_conductor.1 (hF x (mem_conductor_of_dvd ⟨c, hc⟩))
    obtain ⟨c'', rfl⟩ : L z ∣ c := by
      refine hH n c ⟨c', mul_left_cancel₀ hF0 ?_⟩
      linear_combination L z * hc' - H ^ n * hc
    exact ⟨c'', mul_left_cancel₀ hz0 (by linear_combination hc)⟩

/-- `L v + ξ` is prime if the orthogonal space of `v` contains a non-degenerate space of dimension
three. -/
theorem prime_of_symmetric (h : Triple B z z' s) (hL : Ideal.span (Set.range L) = ⊤)
    (hact : Acts B L ξ) {v a : V} (hzv : B z v = 0) (hz'v : B z' v = 0) (hsv : B s v = 0)
    (haz : B a z = 0) (hav : B a v = 1) : Prime (L v + ξ) := by
  refine h.prime hL hact hzv haz hav (H := L z') (fun n b ↦ h.coprime hL hact n) fun x hx ↦ ?_
  obtain ⟨D, hD, hDξ, hDL⟩ := hact s z' h.z'z' h.sz'
  have h0 : D (L v + ξ) = 0 := by
    rw [map_add, hDξ, add_zero, hDL, hsv, hz'v, zero_smul, zero_smul, sub_zero]
  have h1 := map_mem_conductor D hD h0 hx
  rw [hDL, h.sz, h.z'z, zero_smul, zero_sub, one_smul, neg_mem_iff] at h1
  have h2 := map_mem_conductor D hD h0 h1
  rw [hDL] at h2
  have h3 := add_mem h2 (Submodule.smul_of_tower_mem _ (B z' s) h1)
  rw [sub_add_cancel] at h3
  have h4 := Submodule.smul_of_tower_mem _ (B s s)⁻¹ h3
  rwa [smul_smul, inv_mul_cancel₀ h.ss, one_smul] at h4

/-- `L v + ξ` is prime if `ξ ≠ 0`, `v` is isotropic and the orthogonal space of `v` contains a
hyperbolic plane. -/
theorem prime_of_symmetric_of_isotropic (h : Triple B z z' s) (hL : Ideal.span (Set.range L) = ⊤)
    (hact : Acts B L ξ) (hξ : ξ ≠ 0) {v a : V} (hvv : B v v = 0) (hzv : B z v = 0)
    (hz'v : B z' v = 0) (hvz : B v z = 0) (haz : B a z = 0) (hav : B a v = 1) :
    Prime (L v + ξ) := by
  refine h.prime hL hact hzv haz hav (H := ξ) (fun n b ↦ h.coprime' hL hact hξ n) fun x hx ↦ ?_
  obtain ⟨D, hD, hDξ, hDL⟩ := hact z' v hvv hz'v
  have h0 : D (L v + ξ) = 0 := by
    rw [map_add, hDξ, add_zero, hDL, hz'v, hvv, zero_smul, zero_smul, sub_zero]
  have h1 := map_mem_conductor D hD h0 hx
  rw [hDL, h.z'z, hvz, zero_smul, sub_zero, one_smul] at h1
  have h2 : L v + ξ ∈ conductor (L v + ξ) x := mem_conductor_of_dvd ⟨x, rfl⟩
  simpa using sub_mem h2 h1

end Symmetric

end EValues
