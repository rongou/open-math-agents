import OMAReductions.R_Bugeaud08_problem_10_8_variants_exceptional_set_dimH_zero_R1
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Topology.Algebra.Group.Quotient

/-!
A fixed-threshold reduction for the p-adic Littlewood exceptional set.
S-arithmetic Mahler compactness traps the cone orbits with no short vector.
A positive-dimensional trapped slice gives positive real time-one entropy
for a compact jointly ergodic cone probability. Compact cone probabilities
with this joint ergodicity have zero real time-one entropy.
-/

namespace OMA.R_Bugeaud08_problem_10_8_variants_exceptional_set_dimH_zero_R1_H1_R3

/-- Positive-denominator integer vectors short in all four real and `p`-adic coordinates. -/
private def HasShortVector (p : ℕ) (δ ξ : ℝ) : Prop :=
  ∃ (m q : ℕ) (b : ℤ) (r : ℝ), 0 < q ∧ 1 ≤ r ∧
    (q : ℝ) / (r * (p : ℝ) ^ (2 * m)) < δ ∧
    r * |(q : ℝ) * ξ - (b : ℝ)| < δ ∧
    (p : ℝ) ^ (2 * m) * (padicNorm p q : ℝ) < δ ∧
    (padicNorm p b : ℝ) < δ

/-- Membership in the copy of `ℤ[1/p]` in the rationals. -/
private def IsLocalizedInteger (p : ℕ) (x : ℚ) : Prop :=
  ∃ (a : ℤ) (d : ℕ), x = (a : ℚ) / (p : ℚ) ^ d

/-- The four short-vector conditions before replacing localized coefficients by integers. -/
private def HasShortLocalizedVector (p : ℕ) (δ ξ : ℝ) : Prop :=
  ∃ (m : ℕ) (q b : ℚ) (r : ℝ), (q ≠ 0 ∨ b ≠ 0) ∧
    IsLocalizedInteger p q ∧ IsLocalizedInteger p b ∧ 1 ≤ r ∧
    |(q : ℝ)| / (r * (p : ℝ) ^ (2 * m)) < δ ∧
    r * |(q : ℝ) * ξ - (b : ℝ)| < δ ∧
    (p : ℝ) ^ (2 * m) * (padicNorm p q : ℝ) < δ ∧
    (padicNorm p b : ℝ) < δ

private theorem int_of_localized_norm_le_one {p : ℕ} (hp : p.Prime) {x : ℚ}
    (hx : IsLocalizedInteger p x) (hNorm : padicNorm p x ≤ 1) :
    ∃ a : ℤ, (a : ℚ) = x := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨a, d, rfl⟩ := hx
  have hpq : (0 : ℚ) < p := by exact_mod_cast hp.pos
  have hpow : padicNorm p ((p : ℚ) ^ d) = (p : ℚ) ^ (-(d : ℤ)) := by
    rw [padicNorm.eq_zpow_of_nonzero (pow_ne_zero _ hpq.ne'), padicValRat.pow,
      padicValRat.self hp.one_lt, mul_one]
  rw [padicNorm.div, hpow, div_le_iff₀ (zpow_pos hpq _), one_mul] at hNorm
  obtain ⟨b, hb⟩ := padicNorm.dvd_iff_norm_le.mpr hNorm
  refine ⟨b, (eq_div_iff (pow_ne_zero d hpq.ne')).2 ?_⟩
  rw [mul_comm]
  exact_mod_cast hb.symm

/-- For radii at most one, the cone inequalities force localized coefficients to be integers. -/
theorem hasShortVector_of_localized {p : ℕ} (hp : p.Prime) {δ ξ : ℝ} (hδ : δ ≤ 1)
    (h : HasShortLocalizedVector p δ ξ) : HasShortVector p δ ξ := by
  obtain ⟨m, q, b, r, hnonzero, hqLoc, hbLoc, hr, hfirst, hsecond, hthird, hfourth⟩ := h
  have hpow : (1 : ℝ) ≤ (p : ℝ) ^ (2 * m) := one_le_pow₀ (by exact_mod_cast hp.one_lt.le)
  have hqNorm : (padicNorm p q : ℝ) ≤ 1 := by
    have hnormNonneg : (0 : ℝ) ≤ (padicNorm p q : ℝ) :=
      Rat.cast_nonneg.mpr (padicNorm.nonneg q)
    calc
      _ = 1 * (padicNorm p q : ℝ) := (one_mul _).symm
      _ ≤ (p : ℝ) ^ (2 * m) * (padicNorm p q : ℝ) :=
        mul_le_mul_of_nonneg_right hpow hnormNonneg
      _ ≤ 1 := hthird.le.trans hδ
  obtain ⟨a, rfl⟩ := int_of_localized_norm_le_one hp hqLoc (by exact_mod_cast hqNorm)
  obtain ⟨b, rfl⟩ := int_of_localized_norm_le_one hp hbLoc (by exact_mod_cast hfourth.le.trans hδ)
  push_cast at hfirst hsecond
  have haNe : a ≠ 0 := by
    rintro rfl
    have hb : b ≠ 0 := by simpa using hnonzero
    have habs : (1 : ℝ) ≤ |(b : ℝ)| := by
      exact_mod_cast Int.one_le_abs hb
    have hge : 1 ≤ r * |(b : ℝ)| := by nlinarith
    simp only [Int.cast_zero, zero_mul, zero_sub, abs_neg] at hsecond
    exact (not_lt_of_ge hge) (hsecond.trans_le hδ)
  have positive (a b : ℤ) (ha : 0 < a)
      (h₁ : |(a : ℝ)| / (r * (p : ℝ) ^ (2 * m)) < δ)
      (h₂ : r * |(a : ℝ) * ξ - (b : ℝ)| < δ)
      (h₃ : (p : ℝ) ^ (2 * m) * (padicNorm p a : ℝ) < δ)
      (h₄ : (padicNorm p b : ℝ) < δ) : HasShortVector p δ ξ := by
    have hcast : ((a.toNat : ℕ) : ℤ) = a := Int.toNat_of_nonneg ha.le
    have hreal : ((a.toNat : ℕ) : ℝ) = (a : ℝ) := by exact_mod_cast hcast
    have hrat : ((a.toNat : ℕ) : ℚ) = (a : ℚ) := by exact_mod_cast hcast
    have haReal : (0 : ℝ) ≤ a := by exact_mod_cast ha.le
    refine ⟨m, a.toNat, b, r, by omega, hr, ?_, ?_, ?_, h₄⟩
    · simpa only [hreal, abs_of_nonneg haReal] using h₁
    · simpa only [hreal] using h₂
    · simpa only [hrat] using h₃
  rcases lt_or_gt_of_ne haNe with ha | ha
  · refine positive (-a) (-b) (by omega) ?_ ?_ ?_ ?_
    · simpa only [Int.cast_neg, abs_neg] using hfirst
    · have heq : -((a : ℝ) * ξ) - (-(b : ℝ)) = -((a : ℝ) * ξ - (b : ℝ)) := by ring
      simpa only [Int.cast_neg, neg_mul, heq, abs_neg] using hsecond
    · simpa only [Int.cast_neg, padicNorm.neg] using hthird
    · simpa only [Int.cast_neg, padicNorm.neg] using hfourth
  · exact positive a b ha hfirst hsecond hthird hfourth

private theorem one_le_nat_mul_padicNorm (p q : ℕ) (hp : p.Prime) (hq : 0 < q) :
    (1 : ℝ) ≤ (q : ℝ) * (padicNorm p q : ℝ) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hdvd : p ^ padicValNat p q ∣ q := (padicValNat_dvd_iff_le hq.ne').mpr le_rfl
  have hpow : ((p : ℝ) ^ padicValNat p q) ≤ (q : ℝ) := by
    exact_mod_cast Nat.le_of_dvd hq hdvd
  have hnorm : (padicNorm p q : ℝ) = ((p : ℝ) ^ padicValNat p q)⁻¹ := by
    have hq' : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne'
    rw [padicNorm.eq_zpow_of_nonzero hq', padicValRat.of_nat, zpow_neg, zpow_natCast]
    push_cast
    rfl
  have hp₀ : (0 : ℝ) < p := by exact_mod_cast hp.pos
  rw [hnorm, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hp₀ _), one_mul]
  exact hpow

/-- A short vector bounds both the search denominator and the approximation product. -/
theorem short_vector_approximation {p : ℕ} (hp : p.Prime) {δ ξ : ℝ}
    (hδ : 0 < δ) (h : HasShortVector p δ ξ) :
    ∃ q : ℕ, 1 < δ * (q : ℝ) ∧
      (q : ℝ) * (padicNorm p q : ℝ) * distToNearestInt (q * ξ) < δ ^ 3 := by
  obtain ⟨m, q, b, r, hq, hr, hfirst, hsecond, hthird, _⟩ := h
  let a : ℝ := (p : ℝ) ^ (2 * m)
  let v : ℝ := padicNorm p q
  let e : ℝ := |(q : ℝ) * ξ - (b : ℝ)|
  have ha : 1 ≤ a := one_le_pow₀ (by exact_mod_cast hp.one_lt.le)
  have ha₀ : 0 < a := zero_lt_one.trans_le ha
  have hv : 0 ≤ v := Rat.cast_nonneg.mpr (padicNorm.nonneg q)
  have hr₀ : 0 < r := zero_lt_one.trans_le hr
  have he : 0 ≤ e := abs_nonneg _
  have hq₀ : (0 : ℝ) < q := by exact_mod_cast hq
  change (q : ℝ) / (r * a) < δ at hfirst
  change r * e < δ at hsecond
  change a * v < δ at hthird
  have hvδ : v < δ := by
    calc
      v = 1 * v := (one_mul v).symm
      _ ≤ a * v := mul_le_mul_of_nonneg_right ha hv
      _ < δ := hthird
  have hbig : 1 < δ * (q : ℝ) := by
    calc
      1 ≤ (q : ℝ) * v := one_le_nat_mul_padicNorm p q hp hq
      _ < (q : ℝ) * δ := mul_lt_mul_of_pos_left hvδ hq₀
      _ = δ * (q : ℝ) := mul_comm _ _
  have hprod_le : (q : ℝ) / (r * a) * (r * e) ≤ δ * δ :=
    mul_le_mul hfirst.le hsecond.le (mul_nonneg hr₀.le he) hδ.le
  have hprod : (q : ℝ) / (r * a) * (r * e) * (a * v) < δ ^ 3 := by
    calc
      _ ≤ (δ * δ) * (a * v) := mul_le_mul_of_nonneg_right hprod_le (mul_nonneg ha₀.le hv)
      _ < (δ * δ) * δ := mul_lt_mul_of_pos_left hthird (mul_pos hδ hδ)
      _ = δ ^ 3 := by ring
  have hcancel : (q : ℝ) / (r * a) * (r * e) * (a * v) = (q : ℝ) * v * e := by
    field_simp [hr₀.ne', ha₀.ne']
  refine ⟨q, hbig, ?_⟩
  calc
    (q : ℝ) * v * distToNearestInt (q * ξ) ≤ (q : ℝ) * v * e :=
      mul_le_mul_of_nonneg_left (round_le _ b) (mul_nonneg hq₀.le hv)
    _ < δ ^ 3 := hcancel ▸ hprod

/-- The dimension estimate for each fixed-radius cone avoidance set in the unit interval. -/
private def ConeAvoidanceDimensionZero : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
    dimH {ξ : ℝ | ξ ∈ Set.Icc 0 1 ∧ ¬ HasShortLocalizedVector p δ ξ} = 0

private theorem distToNearestInt_add_int (x : ℝ) (z : ℤ) :
    distToNearestInt (x + (z : ℝ)) = distToNearestInt x := by
  unfold distToNearestInt
  rw [round_add_intCast, Int.cast_add, add_sub_add_right_eq_sub]

theorem fixed_threshold_dimension_zero (hCone : ConeAvoidanceDimensionZero) :
    ∀ (p : ℕ), p.Prime → ∀ k : ℕ,
      dimH {ξ : ℝ | ∃ N : ℕ, ∀ q ≥ N,
        (1 : ℝ) / (k + 1) ≤ q * padicNorm p q * distToNearestInt (q * ξ)} = 0 := by
  intro p hp k
  let threshold : ℝ := 1 / ((k : ℝ) + 1)
  let tail (N : ℕ) : Set ℝ := {ξ | ∀ q : ℕ, N ≤ q →
    threshold ≤ q * padicNorm p q * distToNearestInt (q * ξ)}
  have htail (N : ℕ) : dimH (tail N) = 0 := by
    let δ : ℝ := 1 / ((k : ℝ) + (N : ℝ) + 2)
    have hδ : 0 < δ := by dsimp [δ]; positivity
    have hδ_one : δ ≤ 1 := by
      dsimp only [δ]
      apply (div_le_iff₀ (by positivity)).2
      linarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) N]
    have hδ_threshold : δ ≤ threshold := by
      dsimp only [δ, threshold]
      exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) N])
    have hδN : δ * (N : ℝ) ≤ 1 := by
      dsimp only [δ]
      rw [div_mul_eq_mul_div, one_mul]
      exact (div_le_iff₀ (by positivity)).2 (by linarith [Nat.cast_nonneg (α := ℝ) k])
    let slice : Set ℝ := tail N ∩ Set.Icc 0 1
    have hsub : slice ⊆ {ξ : ℝ | ξ ∈ Set.Icc 0 1 ∧ ¬ HasShortLocalizedVector p δ ξ} := by
      rintro ξ ⟨hξ, hIcc⟩
      refine ⟨hIcc, fun hshort => ?_⟩
      obtain ⟨q, hlarge, hsmall⟩ := short_vector_approximation hp hδ
        (hasShortVector_of_localized hp hδ_one hshort)
      have hNq : N ≤ q := by
        by_contra! hq
        have hreal : (q : ℝ) ≤ N := by exact_mod_cast hq.le
        exact (not_lt_of_ge ((mul_le_mul_of_nonneg_left hreal hδ.le).trans hδN)) hlarge
      have hcube : δ ^ 3 ≤ δ := by
        calc
          δ ^ 3 = δ ^ 2 * δ := by ring
          _ ≤ 1 * δ := mul_le_mul_of_nonneg_right
            ((pow_le_pow_left₀ hδ.le hδ_one 2).trans_eq (one_pow 2)) hδ.le
          _ = δ := one_mul _
      exact (not_lt_of_ge (hξ q hNq)) (hsmall.trans_le (hcube.trans hδ_threshold))
    have hSlice : dimH slice = 0 :=
      le_antisymm ((dimH_mono hsub).trans_eq (hCone p hp δ hδ hδ_one)) zero_le
    have hperiodic : ∀ (x : ℝ) (z : ℤ), x + (z : ℝ) ∈ tail N ↔ x ∈ tail N := by
      intro x z
      dsimp only [tail, Set.mem_ofPred_eq]
      have hterm (q : ℕ) : distToNearestInt ((q : ℝ) * (x + (z : ℝ))) =
          distToNearestInt ((q : ℝ) * x) := by
        rw [mul_add]
        simpa only [Int.cast_mul, Int.cast_natCast] using
          distToNearestInt_add_int ((q : ℝ) * x) ((q : ℤ) * z)
      simp only [hterm]
    have hCover : tail N ⊆ ⋃ z : ℤ, (fun x : ℝ => x + (z : ℝ)) '' slice := by
      intro x hx
      let z := ⌊x⌋
      have hxfrac : Int.fract x + (z : ℝ) = x := Int.fract_add_floor x
      have hmem : Int.fract x ∈ tail N := (hperiodic (Int.fract x) z).1 (by rwa [hxfrac])
      have hi : Int.fract x ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩
      exact Set.mem_iUnion.mpr ⟨z, Int.fract x, ⟨hmem, hi⟩, hxfrac⟩
    apply le_antisymm _ zero_le
    refine (dimH_mono hCover).trans ?_
    rw [dimH_iUnion]
    apply iSup_le
    intro z
    have hiso : Isometry (fun x : ℝ => x + (z : ℝ)) := isometry_add_right _
    exact ((hiso.dimH_image slice).trans hSlice).le
  have hset : {ξ : ℝ | ∃ N : ℕ, ∀ q ≥ N,
      (1 : ℝ) / (k + 1) ≤ q * padicNorm p q * distToNearestInt (q * ξ)} = ⋃ N, tail N := by
    ext ξ
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, tail, threshold]
  rw [hset, dimH_iUnion]
  simp [htail]

open scoped MatrixGroups
open Matrix.SpecialLinearGroup

local instance (F : Type) [CommRing F] [TopologicalSpace F] : TopologicalSpace SL(2, F) :=
  inferInstanceAs (TopologicalSpace {M : Matrix (Fin 2) (Fin 2) F // M.det = 1})

/-- The two factors of the ambient group in Einsiedler and Kleinbock. -/
private abbrev OrbitGroup (p : ℕ) [Fact p.Prime] := SL(2, ℝ) × SL(2, ℚ_[p])

/-- The diagonal copy of `SL₂(ℤ[1/p])` in the real and `p`-adic factors. -/
private noncomputable def diagonalLattice (p : ℕ) [hp : Fact p.Prime] : Subgroup (OrbitGroup p) := by
  let realEmbedding : Localization.Away (p : ℤ) →+* ℝ :=
    IsLocalization.Away.lift (p : ℤ) (g := Int.castRingHom ℝ) (by
      apply isUnit_iff_ne_zero.mpr
      simpa using (show (p : ℝ) ≠ 0 from Nat.cast_ne_zero.mpr hp.out.ne_zero))
  let padicEmbedding : Localization.Away (p : ℤ) →+* ℚ_[p] :=
    IsLocalization.Away.lift (p : ℤ) (g := Int.castRingHom ℚ_[p]) (by
      apply isUnit_iff_ne_zero.mpr
      simpa using (show (p : ℚ_[p]) ≠ 0 from Nat.cast_ne_zero.mpr hp.out.ne_zero))
  exact ((map (n := Fin 2) realEmbedding).prod (map (n := Fin 2) padicEmbedding)).range

/-- The homogeneous space with the quotient topology. -/
private abbrev OrbitSpace (p : ℕ) [Fact p.Prime] := OrbitGroup p ⧸ diagonalLattice p

/-- The lower real unipotent, moved by the cone element with `n = -m`
and `r = exp(t) * p^n`. -/
private noncomputable def orbitPoint (p : ℕ) [hp : Fact p.Prime] (ξ : ℝ) (m : ℕ)
    (r : ℝ) (hr : 1 ≤ r) : OrbitSpace p := by
  have hr₀ : r ≠ 0 := (zero_lt_one.trans_le hr).ne'
  have hpℝ : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hpℚ : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  let tScale : ℝ := r * (p : ℝ) ^ m
  have htScale : tScale ≠ 0 := mul_ne_zero hr₀ (pow_ne_zero _ hpℝ)
  let padicScale : ℚ_[p] := (p : ℚ_[p]) ^ m
  have hPadicScale : padicScale ≠ 0 := pow_ne_zero _ hpℚ
  let u : SL(2, ℝ) := transvection (i := (1 : Fin 2)) (j := 0) one_ne_zero ξ
  exact QuotientGroup.mk (s := diagonalLattice p)
    (diag2 tScale⁻¹ (inv_ne_zero htScale) * u, diag2 padicScale⁻¹ (inv_ne_zero hPadicScale))

open Filter Function MeasureTheory Set
open scoped ENNReal

/-- The diagonal cone acting on the arithmetic quotient. -/
private noncomputable def act (p : ℕ) [hp : Fact p.Prime]
    (a : ℕ × {r : ℝ // 1 ≤ r}) (x : OrbitSpace p) : OrbitSpace p :=
  let ht := mul_ne_zero (zero_lt_one.trans_le a.2.property).ne'
    (pow_ne_zero a.1 (Nat.cast_ne_zero.mpr hp.out.ne_zero : (p : ℝ) ≠ 0))
  let hs := pow_ne_zero a.1 (Nat.cast_ne_zero.mpr hp.out.ne_zero : (p : ℚ_[p]) ≠ 0)
  ((diag2 ((a.2 : ℝ) * (p : ℝ) ^ a.1)⁻¹ (inv_ne_zero ht),
    diag2 ((p : ℚ_[p]) ^ a.1)⁻¹ (inv_ne_zero hs)) : OrbitGroup p) • x

private noncomputable def realStep (p : ℕ) [Fact p.Prime] (x : OrbitSpace p) : OrbitSpace p :=
  ((diag2 (Real.exp 1)⁻¹ (inv_ne_zero (Real.exp_ne_zero _)), 1) : OrbitGroup p) • x

/-- The probability is preserved by the cone, and all joint invariant sets have measure zero or one. -/
private def IsErgodicConeProbability (p : ℕ) [Fact p.Prime] [MeasurableSpace (OrbitSpace p)]
    (ν : ProbabilityMeasure (OrbitSpace p)) : Prop :=
  (∀ a, MeasurePreserving (act p a) (ν : Measure (OrbitSpace p)) ν) ∧
  (∀ B : Set (OrbitSpace p), MeasurableSet B →
    (∀ a, act p a ⁻¹' B =ᵐ[(ν : Measure (OrbitSpace p))] B) →
    (ν : Measure (OrbitSpace p)) B = 0 ∨ (ν : Measure (OrbitSpace p)) B = 1)

/-- Shannon entropy rate of a finite measurable real-time partition, optimized over all partitions. -/
private noncomputable def realEntropy (p : ℕ) [Fact p.Prime] [MeasurableSpace (OrbitSpace p)]
    (ν : ProbabilityMeasure (OrbitSpace p)) : ℝ≥0∞ :=
  ⨆ (k : ℕ) (P : Fin k → Set (OrbitSpace p)) (_ : ∀ x : OrbitSpace p, ∃! i, x ∈ P i)
    (_ : ∀ i, MeasurableSet (P i)), ⨅ n : ℕ, ENNReal.ofReal
      ((∑ w : Fin (n+1) → Fin k, Real.negMulLog
        (((ν : Measure (OrbitSpace p)) (⋂ t : Fin (n+1), ((realStep p)^[t.val]) ⁻¹' P (w t))).toReal)) /
        (n+1 : ℝ))

/-- Positive dimension of the trapped slice produces a jointly ergodic compact cone probability
    with positive real-time entropy. -/
def H1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Set (OrbitSpace p)), IsCompact K →
    ∀ [MeasurableSpace (OrbitSpace p)] [BorelSpace (OrbitSpace p)],
    0 < dimH {ξ : ℝ | ξ ∈ Set.Icc 0 1 ∧
      ∀ (m : ℕ) (r : ℝ) (hr : 1 ≤ r), orbitPoint p ξ m r hr ∈ K} →
    ∃ ν : ProbabilityMeasure (OrbitSpace p),
      IsErgodicConeProbability p ν ∧ (ν : Measure (OrbitSpace p)) K = 1 ∧ 0 < realEntropy p ν

/-- A compactly supported jointly ergodic cone probability has zero real-time entropy. -/
def H2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Set (OrbitSpace p)), IsCompact K →
    ∀ [MeasurableSpace (OrbitSpace p)] [BorelSpace (OrbitSpace p)]
      (ν : ProbabilityMeasure (OrbitSpace p)), IsErgodicConeProbability p ν →
        (ν : Measure (OrbitSpace p)) K = 1 → realEntropy p ν = 0


/-- S-arithmetic Mahler compactness for the explicit localized short-vector conditions.
Coordinate vectors in `ℤ[1/p]²` can be multiplied by the unit `p^(-m)` to yield the
four expressions in `HasShortLocalizedVector` (Einsiedler–Kleinbock §2.3). -/
def H3 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (δ : ℝ), 0 < δ → δ ≤ 1 →
    ∃ K : Set (OrbitSpace p), IsCompact K ∧
      ∀ ξ ∈ Set.Icc (0 : ℝ) 1, ¬ HasShortLocalizedVector p δ ξ →
        ∀ (m : ℕ) (r : ℝ) (hr : 1 ≤ r), orbitPoint p ξ m r hr ∈ K

theorem main : H1 → H2 → H3 →
    OMA.R_Bugeaud08_problem_10_8_variants_exceptional_set_dimH_zero_R1.H1 := by
  intro hVariational hRigidity hCompact
  apply fixed_threshold_dimension_zero
  intro p hp δ hδ hδOne
  let : Fact p.Prime := ⟨hp⟩
  let : MeasurableSpace (OrbitSpace p) := borel (OrbitSpace p)
  let : BorelSpace (OrbitSpace p) := ⟨rfl⟩
  obtain ⟨K,hK,hOrbit⟩ := hCompact p δ hδ hδOne
  have hZero : dimH {ξ : ℝ | ξ ∈ Set.Icc 0 1 ∧
      ∀ (m : ℕ) (r : ℝ) (hr : 1 ≤ r), orbitPoint p ξ m r hr ∈ K} = 0 := by
    refine le_antisymm (le_of_not_gt ?_) zero_le
    intro hPos
    obtain ⟨ν,hν,hMass,hEntropy⟩ := hVariational p K hK hPos
    exact hEntropy.ne' (hRigidity p K hK ν hν hMass)
  apply le_antisymm ((dimH_mono ?_).trans_eq hZero) zero_le
  rintro ξ ⟨hUnit,hNoShort⟩
  exact ⟨hUnit,hOrbit ξ hUnit hNoShort⟩

end OMA.R_Bugeaud08_problem_10_8_variants_exceptional_set_dimH_zero_R1_H1_R3
