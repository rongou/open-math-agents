import OMAReductions.R_oeis_a317800_R1



-- Credit: @GunungApi
-- The first two coefficient changes give ordinary integrality and uniqueness modulo two.
-- Paul D. Hanna's OEIS entry specifies the parity pattern. OpenWitness report 10125
-- discusses related parity mathematics under the same PARI-series convention.

-- Source: BinaryExplicit.lean
namespace OMA.A317800.ModTwo

open PowerSeries

abbrev BinarySeries := PowerSeries (ZMod 2)

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

/-- The exponents in the odd component of the binary series. -/
def OddSupport (n : ℕ) : Prop := ∃ j : ℕ, 0 < j ∧ n + 1 = 2 ^ j

/-- The exponents in the square of the odd component. -/
def EvenSupport (n : ℕ) : Prop := ∃ j : ℕ, 1 < j ∧ n + 2 = 2 ^ j

noncomputable def oddSeries : BinarySeries := by
  classical
  exact PowerSeries.mk fun n => if OddSupport n then 1 else 0

noncomputable def candidate : BinarySeries := oddSeries + oddSeries ^ 2

private theorem oddSupport_even (n : ℕ) : ¬ OddSupport (2 * n) := by
  rintro ⟨j, hj, heq⟩
  cases j with
  | zero => omega
  | succ j =>
    rw [pow_succ] at heq
    omega

private theorem evenSupport_odd (n : ℕ) : ¬ EvenSupport (2 * n + 1) := by
  rintro ⟨j, hj, heq⟩
  cases j with
  | zero => omega
  | succ j =>
    rw [pow_succ] at heq
    omega

private theorem evenSupport_even (n : ℕ) :
    EvenSupport (2 * n) ↔ OddSupport n := by
  constructor
  · rintro ⟨j, hj, heq⟩
    cases j with
    | zero => omega
    | succ j =>
      rw [pow_succ] at heq
      exact ⟨j, by omega, by omega⟩
  · rintro ⟨j, hj, heq⟩
    refine ⟨j + 1, by omega, ?_⟩
    rw [pow_succ, ← heq]
    omega

private theorem oddSupport_odd (n : ℕ) :
    OddSupport (2 * n + 1) ↔ n = 0 ∨ OddSupport n := by
  constructor
  · rintro ⟨j, hj, heq⟩
    cases j with
    | zero => omega
    | succ j =>
      rw [pow_succ] at heq
      cases j with
      | zero =>
        simp only [pow_zero] at heq
        exact Or.inl (by omega)
      | succ j =>
        exact Or.inr ⟨j + 1, by omega, by omega⟩
  · rintro (rfl | ⟨j, hj, heq⟩)
    · exact ⟨1, by decide, by decide⟩
    · refine ⟨j + 1, by omega, ?_⟩
      rw [pow_succ, ← heq]
      omega

open Classical in
theorem coeff_oddSeries (n : ℕ) :
    coeff n oddSeries = (if OddSupport n then 1 else 0 : ZMod 2) := by
  classical
  simp [oddSeries]

/-- The explicit series has no coefficients in even degrees. -/
theorem oddSeries_even (n : ℕ) (hn : Even n) : coeff n oddSeries = 0 := by
  classical
  obtain ⟨k, hk⟩ := hn
  have he : n = 2 * k := by omega
  rw [he, coeff_oddSeries, if_neg (oddSupport_even k)]

theorem oddSeries_const : constantCoeff oddSeries = 0 := by
  rw [← coeff_zero_eq_constantCoeff, coeff_oddSeries, if_neg]
  simpa only [Nat.mul_zero] using oddSupport_even 0

theorem oddSeries_linear : coeff 1 oddSeries = 1 := by
  rw [coeff_oddSeries, if_pos]
  exact ⟨1, by decide, by decide⟩

private theorem frobenius_two (x : ZMod 2) : frobenius (ZMod 2) 2 x = x := by
  change x ^ 2 = x
  have h : ∀ y : ZMod 2, y ^ 2 = y := by decide
  exact h x

private theorem square_coeff_even (f : BinarySeries) (n : ℕ) :
    coeff (2 * n) (f ^ 2) = coeff n f := by
  have h :=
    MvPowerSeries.map_frobenius_expand (f := f) 2 (by decide : (2 : ℕ) ≠ 0)
  change MvPowerSeries.coeff (Finsupp.single () (2 * n)) (f ^ 2) =
    MvPowerSeries.coeff (Finsupp.single () n) f
  rw [← h, MvPowerSeries.coeff_map, frobenius_two]
  simpa only [Finsupp.smul_single, Nat.nsmul_eq_mul]
    using MvPowerSeries.coeff_expand_smul 2 (by decide) f (Finsupp.single () n)

private theorem square_coeff_odd (f : BinarySeries) (n : ℕ) :
    coeff (2 * n + 1) (f ^ 2) = 0 := by
  have h :=
    MvPowerSeries.map_frobenius_expand (f := f) 2 (by decide : (2 : ℕ) ≠ 0)
  change MvPowerSeries.coeff (Finsupp.single () (2 * n + 1)) (f ^ 2) = 0
  rw [← h, MvPowerSeries.coeff_map, frobenius_two]
  apply MvPowerSeries.coeff_expand_of_not_dvd 2 (by decide) f (i := ())
  simp only [Finsupp.single_eq_same]
  omega

theorem oddSeries_fixed : oddSeries = X * (1 + oddSeries ^ 2) := by
  classical
  apply PowerSeries.ext
  intro i
  cases i with
  | zero => simp [coeff_zero_eq_constantCoeff, oddSeries_const]
  | succ n =>
    rw [coeff_succ_X_mul, map_add]
    have hn : ∃ k : ℕ, n = 2 * k ∨ n = 2 * k + 1 := ⟨n / 2, by omega⟩
    rcases hn with ⟨k, rfl | rfl⟩
    · rw [square_coeff_even, coeff_oddSeries, coeff_oddSeries, oddSupport_odd, coeff_one]
      by_cases hk : k = 0
      · subst k
        have hno : ¬ OddSupport 0 := by simpa only [Nat.mul_zero] using oddSupport_even 0
        simp [hno]
      · have hk' : 2 * k ≠ 0 := by omega
        simp [hk, hk']
    · rw [square_coeff_odd, coeff_oddSeries, coeff_one]
      have hno : ¬ OddSupport (2 * k + 1 + 1) := by
        rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega]
        exact oddSupport_even _
      simp [hno]

open Classical in
theorem candidate_support (n : ℕ) :
    coeff n candidate = (if OddSupport n ∨ EvenSupport n then 1 else 0 : ZMod 2) := by
  classical
  have h : ∃ k : ℕ, n = 2 * k ∨ n = 2 * k + 1 := ⟨n / 2, by omega⟩
  rcases h with ⟨k, rfl | rfl⟩
  · simp [candidate, square_coeff_even, coeff_oddSeries, oddSupport_even, evenSupport_even]
  · simp [candidate, square_coeff_odd, coeff_oddSeries, evenSupport_odd]

/-- Convert the coefficient support to the predicate in the official statement. -/
theorem support_iff (n : ℕ) :
    (OddSupport n ∨ EvenSupport n) ↔
      n = 1 ∨ ∃ k : ℕ, 1 < k ∧ (n = 2 ^ k - 1 ∨ n = 2 ^ k - 2) := by
  constructor
  · rintro (⟨j, hj, hn⟩ | ⟨j, hj, hn⟩)
    · by_cases hj' : j = 1
      · subst j
        exact Or.inl (by simp only [pow_one] at hn; omega)
      · exact Or.inr ⟨j, by omega, Or.inl (by omega)⟩
    · exact Or.inr ⟨j, hj, Or.inr (by omega)⟩
  · rintro (rfl | ⟨j, hj, hn | hn⟩)
    · exact Or.inl ⟨1, by decide, by decide⟩
    · have hp : 0 < 2 ^ j := Nat.pow_pos (by decide : 0 < (2 : ℕ))
      exact Or.inl ⟨j, by omega, by omega⟩
    · have hp : 2 ≤ 2 ^ j := by
        cases j with
        | zero => omega
        | succ j =>
          rw [pow_succ]
          have hpos : 0 < 2 ^ j := Nat.pow_pos (by decide : 0 < (2 : ℕ))
          omega
      exact Or.inr ⟨j, hj, by omega⟩

open Classical in
theorem candidate_support_exact (n : ℕ) :
    coeff n candidate =
      (if n = 1 ∨ ∃ k : ℕ, 1 < k ∧ (n = 2 ^ k - 1 ∨ n = 2 ^ k - 2)
       then 1 else 0 : ZMod 2) := by
  classical
  by_cases h : OddSupport n ∨ EvenSupport n
  · rw [candidate_support, if_pos h, if_pos ((support_iff n).mp h)]
  · rw [candidate_support, if_neg h, if_neg (fun hn => h ((support_iff n).mpr hn))]

private theorem add_self_zero (v : BinarySeries) : v + v = 0 := by
  have h : (1 : ZMod 2) + 1 = 0 := by decide
  have h' : (1 : BinarySeries) + 1 = 0 := by
    simpa only [map_add, map_one, map_zero] using congrArg (PowerSeries.C (R := ZMod 2)) h
  calc
    v + v = ((1 : BinarySeries) + 1) * v := by ring
    _ = 0 := by rw [h', zero_mul]

private theorem square_add (a b : BinarySeries) : (a + b) ^ 2 = a ^ 2 + b ^ 2 := by
  calc
    (a + b) ^ 2 = a ^ 2 + b ^ 2 + (a * b + a * b) := by ring
    _ = _ := by rw [add_self_zero, add_zero]

theorem candidate_const : constantCoeff candidate = 0 := by
  simp [candidate, oddSeries_const]

/-- The series having the asserted binary coefficients is a compositional involution. -/
theorem candidate_involutive : PowerSeries.subst candidate candidate = X := by
  let s := oddSeries
  have hs : s = (X : BinarySeries) * (1 + s ^ 2) := oddSeries_fixed
  have hu : IsUnit (1 + s) := by
    rw [isUnit_iff_constantCoeff]
    simp [s, oddSeries_const]
  obtain ⟨w, hw⟩ := hu
  let v : BinarySeries := ↑w⁻¹
  have hv : (1 + s) * v = 1 := by
    rw [← hw]
    simp [v]
  have hv2 : (1 + s) ^ 2 * v ^ 2 = 1 := by
    rw [← mul_pow, hv, one_pow]
  let z := s * v
  have hz2 : 1 + z ^ 2 = v ^ 2 := by
    calc
      1 + z ^ 2 = (1 + s) ^ 2 * v ^ 2 + s ^ 2 * v ^ 2 := by
        rw [hv2, show z = s * v by rfl, mul_pow]
      _ = (1 + (s ^ 2 + s ^ 2)) * v ^ 2 := by rw [square_add, one_pow]; ring
      _ = _ := by rw [add_self_zero, add_zero, one_mul]
  have hz : z = candidate * (1 + z ^ 2) := by
    rw [hz2]
    calc
      z = s * v * ((1 + s) * v) := by rw [hv, mul_one]
      _ = candidate * v ^ 2 := by unfold candidate; change _ = (s + s^2) * v^2; ring
  have hD : HasSubst candidate := HasSubst.of_constantCoeff_zero candidate_const
  let ev : BinarySeries →ₐ[ZMod 2] BinarySeries := PowerSeries.substAlgHom hD
  have heX : ev (X : BinarySeries) = candidate := PowerSeries.substAlgHom_X hD
  let y := ev s
  have hy : y = candidate * (1 + y ^ 2) := by
    simpa only [map_mul, map_add, map_one, map_pow, heX] using congrArg ev hs
  have hsum : y + z = candidate * (y + z) ^ 2 := by
    calc
      y + z = candidate * (1 + y ^ 2) + candidate * (1 + z ^ 2) := congrArg₂ (· + ·) hy hz
      _ = candidate * ((1 + 1) + (y ^ 2 + z ^ 2)) := by ring
      _ = _ := by rw [add_self_zero, zero_add, square_add]
  have hprod : (y + z) * (1 + candidate * (y + z)) = 0 := by
    calc
      _ = y + z + candidate * (y + z) ^ 2 := by ring
      _ = 0 := by rw [← hsum, add_self_zero]
  have hnonzero : 1 + candidate * (y + z) ≠ 0 := by
    intro h
    have e := congrArg (PowerSeries.constantCoeff (R := ZMod 2)) h
    simp [candidate_const] at e
  have hyz : y = z := by
    have hzero := (mul_eq_zero.mp hprod).resolve_right hnonzero
    calc
      y = (y + z) + z := by rw [add_assoc, add_self_zero, add_zero]
      _ = z := by rw [hzero, zero_add]
  have hone : 1 + z = v := by
    calc
      1 + z = (1 + s) * v + z := by rw [hv]
      _ = v + (z + z) := by dsimp [z]; ring
      _ = v := by rw [add_self_zero, add_zero]
  have hx : (X : BinarySeries) = s * v ^ 2 := by
    calc
      (X : BinarySeries) = X * ((1 + s) ^ 2 * v ^ 2) := by rw [hv2, mul_one]
      _ = (X * (1 + s ^ 2)) * v ^ 2 := by rw [square_add, one_pow, mul_assoc]
      _ = s * v ^ 2 := by rw [← hs]
  rw [← PowerSeries.coe_substAlgHom hD]
  change ev candidate = X
  change ev (s + s ^ 2) = X
  rw [map_add, map_pow]
  change y + y ^ 2 = X
  rw [hyz]
  calc
    z + z ^ 2 = z * (1 + z) := by ring
    _ = s * v ^ 2 := by rw [hone]; dsimp [z]; ring
    _ = X := hx.symm

end OMA.A317800.ModTwo

-- Source: LiftTools.lean
namespace OMA.A317800

open PowerSeries

/-- The even series determined by an odd series with constant coefficient zero. -/
noncomputable def evenFromOdd {R : Type*} [CommRing R] (S : PowerSeries R) :
    PowerSeries R :=
  S ^ 2 * invOfUnit (1 - 2 * S ^ 2) 1

theorem evenFromOdd_equation {R : Type*} [CommRing R] (S : PowerSeries R)
    (hS : constantCoeff S = 0) :
    evenFromOdd S = S ^ 2 * (1 + 2 * evenFromOdd S) := by
  have hconstant : constantCoeff ((1 : PowerSeries R) - 2 * S ^ 2) = (1 : R) := by
    simp [hS]
  have hu := mul_invOfUnit (1 - 2 * S ^ 2) (1 : Rˣ) (by simpa using hconstant)
  have hproduct : (1 - 2 * S ^ 2) * evenFromOdd S = S ^ 2 := by
    calc
      _ = S ^ 2 * ((1 - 2 * S ^ 2) * invOfUnit (1 - 2 * S ^ 2) 1) := by
        unfold evenFromOdd
        ring
      _ = S ^ 2 := by rw [hu, mul_one]
  linear_combination hproduct

theorem eq_evenFromOdd {R : Type*} [CommRing R] {S C : PowerSeries R}
    (hS : constantCoeff S = 0) (hC : C = S ^ 2 * (1 + 2 * C)) :
    C = evenFromOdd S := by
  have hconstant : constantCoeff ((1 : PowerSeries R) - 2 * S ^ 2) = (1 : R) := by
    simp [hS]
  have hu := mul_invOfUnit (1 - 2 * S ^ 2) (1 : Rˣ) (by simpa using hconstant)
  have hproduct : (1 - 2 * S ^ 2) * C = S ^ 2 := by
    linear_combination hC
  calc
    C = ((1 - 2 * S ^ 2) * invOfUnit (1 - 2 * S ^ 2) 1) * C := by
      rw [hu, one_mul]
    _ = ((1 - 2 * S ^ 2) * C) * invOfUnit (1 - 2 * S ^ 2) 1 := by ring
    _ = evenFromOdd S := by unfold evenFromOdd; rw [hproduct]

theorem map_evenFromOdd {R T : Type*} [CommRing R] [CommRing T] (f : R →+* T)
    {S : PowerSeries R} (hS : constantCoeff S = 0) :
    map f (evenFromOdd S) = evenFromOdd (map f S) := by
  have hzero : constantCoeff (map f S) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
      hS, map_zero]
  apply eq_evenFromOdd hzero
  have h := congrArg (map f) (evenFromOdd_equation S hS)
  simpa only [map_mul, map_pow, map_add, map_one, map_ofNat] using h

/-- Two integral multiples with relatively prime multipliers certify an integral coefficient. -/
theorem integral_from_two_coefficients {q : ℚ} {n : ℕ} (hn : Odd n)
    (h₂ : ∃ z : ℤ, (z : ℚ) = 2 * q)
    (hodd : ∃ z : ℤ, (z : ℚ) = (2 - (n : ℚ)) * q) :
    ∃ z : ℤ, (z : ℚ) = q := by
  obtain ⟨m, hm⟩ := hn
  obtain ⟨a, ha⟩ := h₂
  obtain ⟨b, hb⟩ := hodd
  refine ⟨b + (m : ℤ) * a, ?_⟩
  push_cast
  rw [ha, hb, hm]
  push_cast
  ring

theorem lift_integral_series (S : PowerSeries ℚ)
    (hS : ∀ n, ∃ z : ℤ, (z : ℚ) = coeff n S) :
    ∃ T : PowerSeries ℤ, map (Int.castRingHom ℚ) T = S := by
  classical
  refine ⟨PowerSeries.mk fun n => (hS n).choose, ?_⟩
  ext1 n
  rw [coeff_map, coeff_mk]
  exact (hS n).choose_spec

/-- The composition f(g(X)) when the odd part is S and the even part is determined by S. -/
noncomputable def composeFromOdd {R : Type*} [CommRing R] (S : PowerSeries R) :
    PowerSeries R :=
  (S + evenFromOdd S).subst (S - evenFromOdd S)

theorem constantCoeff_evenFromOdd {R : Type*} [CommRing R] {S : PowerSeries R}
    (hS : constantCoeff S = 0) : constantCoeff (evenFromOdd S) = 0 := by
  simp [evenFromOdd, hS]

theorem map_composeFromOdd {R T : Type*} [CommRing R] [CommRing T] (f : R →+* T)
    {S : PowerSeries R} (hS : constantCoeff S = 0) :
    map f (composeFromOdd S) = composeFromOdd (map f S) := by
  have hinner : constantCoeff (S - evenFromOdd S) = 0 := by
    rw [map_sub, hS, constantCoeff_evenFromOdd hS, sub_zero]
  unfold composeFromOdd
  have hmap := PowerSeries.map_subst (h := f) (HasSubst.of_constantCoeff_zero hinner)
    (S + evenFromOdd S)
  change map f ((S + evenFromOdd S).subst (S - evenFromOdd S)) =
    (map f (S + evenFromOdd S)).subst (map f (S - evenFromOdd S)) at hmap
  rw [hmap]
  simp only [map_add, map_sub, map_evenFromOdd f hS]

private theorem truncate_lift (S : PowerSeries ℚ) (n : ℕ) (hn : 1 < n)
    (hS : ∀ j, Even j → coeff j S = 0) (hS1 : coeff 1 S = 1)
    (lower : ∀ j < n, ∃ z : ℤ, (z : ℚ) = coeff j S) :
    ∃ U : PowerSeries ℤ,
      (∀ j, Even j → coeff j U = 0) ∧
      coeff 1 U = 1 ∧ coeff n U = 0 ∧
      ∀ j < n, coeff j (map (Int.castRingHom ℚ) U) = coeff j S := by
  classical
  let U := PowerSeries.mk fun j => if h : j < n then (lower j h).choose else 0
  have cast_coefficient (j : ℕ) (hj : j < n) : ((coeff j U : ℤ) : ℚ) = coeff j S := by
    simpa only [U, coeff_mk, dif_pos hj] using (lower j hj).choose_spec
  refine ⟨U, ?_, ?_, ?_, ?_⟩
  · intro j he
    by_cases hj : j < n
    · have hz : ((coeff j U : ℤ) : ℚ) = 0 := (cast_coefficient j hj).trans (hS j he)
      exact_mod_cast hz
    · simp [U, coeff_mk, hj]
  · have hone : ((coeff 1 U : ℤ) : ℚ) = 1 := (cast_coefficient 1 hn).trans hS1
    exact_mod_cast hone
  · simp [U, coeff_mk]
  · intro j hj
    simpa [coeff_map] using cast_coefficient j hj

/-- Once the two coefficients in the composition are known, integrality follows by induction. -/
theorem odd_integral_from_variation (S : PowerSeries ℚ)
    (hS : ∀ j, Even j → coeff j S = 0) (hS1 : coeff 1 S = 1)
    (hcomp : composeFromOdd S = X)
    (variation : ∀ (U : PowerSeries ℚ) (n : ℕ), 3 ≤ n → Odd n →
      (∀ j, Even j → coeff j U = 0) → coeff 1 U = 1 →
      (∀ j < n, coeff j S = coeff j U) →
      coeff n (composeFromOdd S - composeFromOdd U) = 2 * coeff n (S - U) ∧
      coeff (n + 1) (composeFromOdd S - composeFromOdd U) =
        (2 - (n : ℚ)) * coeff n (S - U)) :
    ∀ n, ∃ z : ℤ, (z : ℚ) = coeff n S := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n below =>
    by_cases he : Even n
    · exact ⟨0, by simp [hS n he]⟩
    by_cases hn1 : n = 1
    · exact ⟨1, by simp [hn1, hS1]⟩
    have ho : Odd n := Nat.not_even_iff_odd.mp he
    have hn : 3 ≤ n := by
      have hp := Nat.odd_iff.mp ho
      omega
    obtain ⟨U, hU, hU1, hUn, hmatch⟩ :=
      truncate_lift S n (by omega) hS hS1 below
    let i := Int.castRingHom ℚ
    have hUz : constantCoeff U = 0 := by
      simpa only [coeff_zero_eq_constantCoeff_apply] using hU 0 (by simp)
    have hUq : ∀ j, Even j → coeff j (map i U) = 0 := by
      intro j hj
      simp [coeff_map, hU j hj]
    have hUq1 : coeff 1 (map i U) = 1 := by simp [coeff_map, hU1]
    have hdiff : coeff n (S - map i U) = coeff n S := by
      rw [map_sub, coeff_map, hUn, map_zero, sub_zero]
    obtain ⟨h₂, hodd⟩ :=
      variation (map i U) n hn ho hUq hUq1 (fun j hj => (hmatch j hj).symm)
    have hnext : n + 1 ≠ 1 := by omega
    rw [hcomp, ← map_composeFromOdd i hUz, hdiff, map_sub,
      coeff_X, if_neg hn1, coeff_map, zero_sub] at h₂
    rw [hcomp, ← map_composeFromOdd i hUz, hdiff, map_sub,
      coeff_X, if_neg hnext, coeff_map, zero_sub] at hodd
    exact integral_from_two_coefficients ho
      ⟨-coeff n (composeFromOdd U), by simpa [i, Int.cast_neg] using h₂⟩
      ⟨-coeff (n + 1) (composeFromOdd U), by simpa [i, Int.cast_neg] using hodd⟩

end OMA.A317800

-- Source: CompositionJet.lean
namespace OMA.A317800.CoefficientVariation

open PowerSeries

variable {R : Type*} [CommRing R]

/-- Two series agree in all degrees strictly below d. -/
def AgreeBelow (d : ℕ) (f g : PowerSeries R) : Prop :=
  (X : PowerSeries R) ^ d ∣ f - g

theorem agree_iff_coeff {d : ℕ} {f g : PowerSeries R} :
    AgreeBelow d f g ↔ ∀ k < d, coeff k f = coeff k g := by
  rw [AgreeBelow, X_pow_dvd_iff]
  constructor <;> intro h k hk <;>
    simpa only [map_sub, sub_eq_zero] using h k hk

theorem AgreeBelow.trans {d : ℕ} {f g h : PowerSeries R}
    (hf : AgreeBelow d f g) (hg : AgreeBelow d g h) : AgreeBelow d f h := by
  apply agree_iff_coeff.mpr
  intro k hk
  exact ((agree_iff_coeff.mp hf) k hk).trans ((agree_iff_coeff.mp hg) k hk)

theorem AgreeBelow.weaken {a b : ℕ} {f g : PowerSeries R}
    (h : AgreeBelow b f g) (hab : a ≤ b) : AgreeBelow a f g :=
  (pow_dvd_pow (X : PowerSeries R) hab).trans h

theorem AgreeBelow.add {d : ℕ} {f g u v : PowerSeries R}
    (hfg : AgreeBelow d f g) (huv : AgreeBelow d u v) :
    AgreeBelow d (f + u) (g + v) := by
  apply agree_iff_coeff.mpr
  intro k hk
  simp only [map_add, (agree_iff_coeff.mp hfg) k hk, (agree_iff_coeff.mp huv) k hk]

theorem AgreeBelow.sub {d : ℕ} {f g u v : PowerSeries R}
    (hfg : AgreeBelow d f g) (huv : AgreeBelow d u v) :
    AgreeBelow d (f - u) (g - v) := by
  apply agree_iff_coeff.mpr
  intro k hk
  simp only [map_sub, (agree_iff_coeff.mp hfg) k hk, (agree_iff_coeff.mp huv) k hk]

theorem AgreeBelow.mul_right {d : ℕ} {f g : PowerSeries R}
    (h : AgreeBelow d f g) (u : PowerSeries R) : AgreeBelow d (f * u) (g * u) := by
  unfold AgreeBelow at *
  rw [← sub_mul]
  exact h.mul_right u

theorem AgreeBelow.mul_left {d : ℕ} {f g : PowerSeries R}
    (h : AgreeBelow d f g) (u : PowerSeries R) : AgreeBelow d (u * f) (u * g) := by
  unfold AgreeBelow at *
  rw [← mul_sub]
  exact h.mul_left u

private theorem product_order {a b : ℕ} {f g : PowerSeries R}
    (hf : (X : PowerSeries R) ^ a ∣ f) (hg : (X : PowerSeries R) ^ b ∣ g) :
    (X : PowerSeries R) ^ (a + b) ∣ f * g := by
  rw [pow_add]
  exact mul_dvd_mul hf hg

/-- Vanishing of the inner constant terms gains one order from each extra factor. -/
theorem pow_sub_pow_agree {d : ℕ} {u v : PowerSeries R}
    (hu : constantCoeff u = 0) (hv : constantCoeff v = 0)
    (h : AgreeBelow d u v) (i : ℕ) :
    AgreeBelow (d + i) (u ^ (i + 1)) (v ^ (i + 1)) := by
  induction i with
  | zero => simpa only [Nat.add_zero, Nat.zero_add, pow_one] using h
  | succ i ih =>
    have hd : (X : PowerSeries R) ^ d ∣ u - v := h
    have hi : (X : PowerSeries R) ^ (d + i) ∣ u ^ (i + 1) - v ^ (i + 1) := ih
    have hu' : (X : PowerSeries R) ^ (i + 1) ∣ u ^ (i + 1) :=
      pow_dvd_pow_of_dvd (X_dvd_iff.mpr hu) _
    have hv' : (X : PowerSeries R) ^ 1 ∣ v := by simpa using X_dvd_iff.mpr hv
    have h₁ := product_order hd hu'
    have h₂ := product_order hi hv'
    rw [show d + i + 1 = d + (i + 1) by omega] at h₂
    unfold AgreeBelow
    rw [show u ^ (i + 1 + 1) - v ^ (i + 1 + 1) =
      (u - v) * u ^ (i + 1) + (u ^ (i + 1) - v ^ (i + 1)) * v by
        simp only [pow_succ' _ (i + 1)]
        ring]
    exact dvd_add h₁ h₂

/-- With zero constant term in the inner series, outer agreement persists under substitution. -/
theorem subst_agree_outer {d : ℕ} {f g u : PowerSeries R}
    (hu : constantCoeff u = 0) (h : AgreeBelow d f g) :
    AgreeBelow d (f.subst u) (g.subst u) := by
  have hU := HasSubst.of_constantCoeff_zero hu
  unfold AgreeBelow at *
  rw [← subst_sub hU]
  obtain ⟨q, hq⟩ := h
  rw [hq, subst_mul hU, subst_pow hU, subst_X hU]
  exact (pow_dvd_pow_of_dvd (X_dvd_iff.mpr hu) d).mul_right _

/-- An outer remainder divisible by X³ contributes only in degrees at least d+2. -/
private theorem subst_high_agree {d : ℕ} {f u v : PowerSeries R}
    (hu : constantCoeff u = 0) (hv : constantCoeff v = 0)
    (hUV : AgreeBelow d u v) (hF : (X : PowerSeries R) ^ 3 ∣ f) :
    AgreeBelow (d + 2) (f.subst u) (f.subst v) := by
  apply agree_iff_coeff.mpr
  intro k hk
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero hu),
    coeff_subst' (HasSubst.of_constantCoeff_zero hv)]
  apply finsum_congr
  intro m
  by_cases hm : m < 3
  · rw [(X_pow_dvd_iff.mp hF) m hm, zero_smul, zero_smul]
  · have hpow := pow_sub_pow_agree hu hv hUV (m - 1)
    rw [show m - 1 + 1 = m by omega] at hpow
    rw [(agree_iff_coeff.mp hpow) k (by omega)]

/-- Delta times X to the indicated power. -/
noncomputable def atom (n : ℕ) (δ : R) : PowerSeries R := C δ * X ^ n

private theorem atom_coeff (n k : ℕ) (δ : R) :
    coeff k (atom n δ) = if k = n then δ else 0 :=
  coeff_C_mul_X_pow _ _ _

private theorem sum_below {n : ℕ} {f g : PowerSeries R} {δ ε : R}
    (h : AgreeBelow (n + 2) (f - g) (atom n δ - atom (n + 1) ε)) :
    AgreeBelow n f g := by
  apply agree_iff_coeff.mpr
  intro k hk
  have h' := (agree_iff_coeff.mp h) k (by omega)
  simpa only [map_sub, atom_coeff, if_neg (by omega : k ≠ n),
    if_neg (by omega : k ≠ n + 1), sub_zero, sub_eq_zero] using h'

private theorem atom_double (n : ℕ) (δ : R) :
    atom n (2 * δ) = atom n δ + atom n δ := by
  unfold atom
  rw [show (2 : R) * δ = δ + δ by ring, map_add, add_mul]

/-- An inner perturbation δXⁿ−2δXⁿ⁺¹ gives only δXⁿ after substitution into X+X²+O(X³). -/
theorem inner_linearization (n : ℕ) (δ : R) (f u v : PowerSeries R)
    (hF : AgreeBelow 3 f (X + X ^ 2))
    (hU : AgreeBelow 2 u X) (hV : AgreeBelow 2 v X)
    (hδ : AgreeBelow (n + 2) (u - v) (atom n δ - atom (n + 1) (2 * δ))) :
    AgreeBelow (n + 2) (f.subst u - f.subst v) (atom n δ) := by
  have hu : constantCoeff u = 0 := by
    simpa only [coeff_zero_eq_constantCoeff_apply, constantCoeff_X]
      using (agree_iff_coeff.mp hU) 0 (by decide)
  have hv : constantCoeff v = 0 := by
    simpa only [coeff_zero_eq_constantCoeff_apply, constantCoeff_X]
      using (agree_iff_coeff.mp hV) 0 (by decide)
  have hUV : AgreeBelow n u v := sum_below hδ
  let r := f - (X + X ^ 2)
  have hr := subst_high_agree hu hv hUV (show (X : PowerSeries R) ^ 3 ∣ r from hF)
  have eval (w : PowerSeries R) (hw : constantCoeff w = 0) :
      f.subst w = (w + w ^ 2) + r.subst w := by
    have hW := HasSubst.of_constantCoeff_zero hw
    have h := congrArg (PowerSeries.subst w)
      (show f = (X + X ^ 2) + r by dsimp [r]; ring)
    simpa only [subst_add hW, subst_pow hW, subst_X hW] using h
  have hFirst : AgreeBelow (n + 2) (f.subst u - f.subst v)
      ((u - v) * (1 + u + v)) := by
    rw [eval u hu, eval v hv]
    unfold AgreeBelow
    rw [show ((u + u ^ 2) + r.subst u - ((v + v ^ 2) + r.subst v)) -
      (u - v) * (1 + u + v) = r.subst u - r.subst v by ring]
    exact hr
  have hReplace : AgreeBelow (n + 2) ((u - v) * (1 + u + v))
      ((u - v) * (1 + X + X)) := by
    have hsum : AgreeBelow 2 (u + v) (X + X) := hU.add hV
    unfold AgreeBelow
    rw [show (u - v) * (1 + u + v) - (u - v) * (1 + X + X) =
      (u - v) * ((u + v) - (X + X)) by ring]
    exact product_order hUV hsum
  have hCancel : AgreeBelow (n + 2)
      ((atom n δ - atom (n + 1) (2 * δ)) * (1 + X + X)) (atom n δ) := by
    unfold AgreeBelow
    refine ⟨-(C (2 * δ) + C (2 * δ)), ?_⟩
    rw [atom_double]
    unfold atom
    rw [show C (2 * δ) = C δ + C δ by
      rw [show (2 : R) * δ = δ + δ by ring, map_add]]
    simp only [pow_succ]
    ring
  exact hFirst.trans (hReplace.trans ((hδ.mul_right _).trans hCancel))

private theorem const_zero_of_agree_quadratic {u : PowerSeries R}
    (hU : AgreeBelow 3 u (X - X ^ 2)) : constantCoeff u = 0 := by
  simpa only [coeff_zero_eq_constantCoeff_apply, map_sub, map_pow,
    constantCoeff_X, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero]
    using (agree_iff_coeff.mp hU) 0 (by decide)

private theorem agreement_of_quadratic {u : PowerSeries R}
    (hU : AgreeBelow 3 u (X - X ^ 2)) : AgreeBelow 2 u X := by
  apply (hU.weaken (by decide : 2 ≤ 3)).trans
  unfold AgreeBelow
  rw [show (X : PowerSeries R) - X ^ 2 - X = -(X ^ 2) by ring]
  exact ⟨-1, by ring⟩

private theorem one_minus_X_power_agree (n : ℕ) :
    AgreeBelow 2 (((1 : PowerSeries R) - X) ^ n) (1 - C (n : R) * X) := by
  apply agree_iff_coeff.mpr
  intro k hk
  have hk' : k = 0 ∨ k = 1 := by omega
  rcases hk' with rfl | rfl
  · simp [coeff_zero_eq_constantCoeff_apply]
  · have hC : coeff 1 (C (n : R) * X) = (n : R) := by
      simpa using (coeff_C_mul_X_pow (n : R) 1 1)
    simp [coeff_one_pow, hC, coeff_one, coeff_X]

/-- A series X−X²+O(X³) has n-th power Xⁿ−nXⁿ⁺¹+O(Xⁿ⁺²). -/
private theorem power_quadratic_agree (n : ℕ) (hn : 0 < n)
    {u : PowerSeries R} (hU : AgreeBelow 3 u (X - X ^ 2)) :
    AgreeBelow (n + 2) (u ^ n) (X ^ n - C (n : R) * X ^ (n + 1)) := by
  have hu := const_zero_of_agree_quadratic hU
  have hx : constantCoeff ((X : PowerSeries R) - X ^ 2) = 0 := by simp
  have hreplace :=
    pow_sub_pow_agree hu hx hU (n - 1)
  rw [show n - 1 + 1 = n by omega, show 3 + (n - 1) = n + 2 by omega] at hreplace
  apply hreplace.trans
  rw [show (X : PowerSeries R) - X ^ 2 = X * (1 - X) by ring, mul_pow,
    show (X : PowerSeries R) ^ n - C (n : R) * X ^ (n + 1) =
      X ^ n * (1 - C (n : R) * X) by rw [pow_succ']; ring]
  unfold AgreeBelow
  rw [← mul_sub]
  exact product_order (dvd_refl _) (one_minus_X_power_agree n)

/-- In the outer variation, transform the two known monomials by the inner jet. -/
theorem outer_linearization (n : ℕ) (hn : 0 < n) (δ : R)
    (f g u : PowerSeries R) (hU : AgreeBelow 3 u (X - X ^ 2))
    (hδ : AgreeBelow (n + 2) (f - g) (atom n δ + atom (n + 1) (2 * δ))) :
    AgreeBelow (n + 2) (f.subst u - g.subst u)
      (atom n δ + atom (n + 1) ((2 - (n : R)) * δ)) := by
  have hu := const_zero_of_agree_quadratic hU
  have h := subst_agree_outer hu hδ
  have huSub := HasSubst.of_constantCoeff_zero hu
  have hconst (a : R) : PowerSeries.subst u (C a) = C a := by
    simpa only [C_apply] using (PowerSeries.subst_C (a := u) a)
  have heval : (atom n δ + atom (n + 1) (2 * δ)).subst u =
      C δ * u ^ n + C (2 * δ) * u ^ (n + 1) := by
    simp only [atom, subst_add huSub, subst_mul huSub, subst_pow huSub, hconst, subst_X huSub]
  rw [subst_sub huSub, heval] at h
  apply h.trans
  have hn₁ := power_quadratic_agree n hn hU
  have hn₂ := pow_sub_pow_agree hu
    (constantCoeff_X (R := R)) (agreement_of_quadratic hU) n
  rw [show 2 + n = n + 2 by omega] at hn₂
  have hP := (hn₁.mul_left (C δ)).add (hn₂.mul_left (C (2 * δ)))
  unfold atom
  have heq : C δ * (X ^ n - C (n : R) * X ^ (n + 1)) +
      C (2 * δ) * X ^ (n + 1) =
      C δ * X ^ n + C ((2 - (n : R)) * δ) * X ^ (n + 1) := by
    rw [show C ((2 - (n : R)) * δ) = C (2 * δ) - C (n : R) * C δ by
      calc
        _ = C (2 * δ - (n : R) * δ) := by rw [sub_mul]
        _ = _ := by simp only [map_sub, map_mul]]
    ring
  simpa only [heq] using hP


theorem normalized_of_first_coefficients {s : PowerSeries R}
    (h0 : constantCoeff s = 0) (h1 : coeff 1 s = 1) (h2 : coeff 2 s = 0) :
    AgreeBelow 3 s X := by
  apply agree_iff_coeff.mpr
  intro k hk
  have hcases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hcases with rfl | rfl | rfl
  · simpa only [coeff_zero_eq_constantCoeff_apply, constantCoeff_X] using h0
  · simpa [coeff_X] using h1
  · simpa only [coeff_X, if_neg (by decide : (2 : ℕ) ≠ 1)] using h2

private theorem const_zero_of_agree_X {s : PowerSeries R} (hs : AgreeBelow 3 s X) :
    constantCoeff s = 0 := by
  simpa only [coeff_zero_eq_constantCoeff_apply, constantCoeff_X]
    using (agree_iff_coeff.mp hs) 0 (by decide)

private theorem even_order_two {s c : PowerSeries R}
    (hs : AgreeBelow 3 s X) (hc : c = s ^ 2 * (1 + 2 * c)) :
    (X : PowerSeries R) ^ 2 ∣ c := by
  rw [hc]
  have hp := pow_dvd_pow_of_dvd (X_dvd_iff.mpr (const_zero_of_agree_X hs)) 2
  exact hp.mul_right _

private theorem even_low_terms {s c : PowerSeries R}
    (hs : AgreeBelow 3 s X) (hc : c = s ^ 2 * (1 + 2 * c)) :
    AgreeBelow 3 c (X ^ 2) := by
  have hs0 := const_zero_of_agree_X hs
  have hs2 := pow_dvd_pow_of_dvd (X_dvd_iff.mpr hs0) 2
  have hc2 := even_order_two hs hc
  have hlower : AgreeBelow 3 c (s ^ 2) := by
    unfold AgreeBelow
    rw [show c - s ^ 2 = s ^ 2 * (2 * c) by
      calc
        _ = s ^ 2 * (1 + 2 * c) - s ^ 2 := congrArg (fun x => x - s ^ 2) hc
        _ = _ := by ring]
    exact (pow_dvd_pow (X : PowerSeries R) (by decide : 3 ≤ 2 + 2)).trans
      (product_order hs2 (hc2.mul_left 2))
  exact hlower.trans ((pow_sub_pow_agree hs0 (constantCoeff_X (R := R)) hs 1).weaken
    (by decide : 3 ≤ 3 + 1))

/-- Replacing δXⁿ in an odd part forces a 2δXⁿ⁺¹ change in its even part. -/
theorem even_linearization (n : ℕ) (δ : R) (s u c d : PowerSeries R)
    (hs : AgreeBelow 3 s X) (hu : AgreeBelow 3 u X)
    (hc : c = s ^ 2 * (1 + 2 * c)) (hd : d = u ^ 2 * (1 + 2 * d))
    (hδ : AgreeBelow (n + 2) (s - u) (atom n δ)) :
    AgreeBelow (n + 2) (c - d) (atom (n + 1) (2 * δ)) := by
  have hs0 := const_zero_of_agree_X hs
  have hs2 := pow_dvd_pow_of_dvd (X_dvd_iff.mpr hs0) 2
  have hd2 := even_order_two hu hd
  have hdiff : (X : PowerSeries R) ^ n ∣ s - u := by
    apply X_pow_dvd_iff.mpr
    intro k hk
    rw [(agree_iff_coeff.mp hδ) k (by omega), atom_coeff, if_neg (by omega)]
  have hsqdiff : (X : PowerSeries R) ^ n ∣ s ^ 2 - u ^ 2 := by
    rw [show s ^ 2 - u ^ 2 = (s - u) * (s + u) by ring]
    exact hdiff.mul_right _
  have hmain : (c - d) * (1 - 2 * s ^ 2) = (s ^ 2 - u ^ 2) * (1 + 2 * d) := by
    calc
      _ = (s ^ 2 - u ^ 2) * (1 + 2 * d) +
          ((c - s ^ 2 * (1 + 2 * c)) - (d - u ^ 2 * (1 + 2 * d))) := by ring
      _ = _ := by rw [sub_eq_zero.mpr hc, sub_eq_zero.mpr hd, sub_zero, add_zero]
  have hunit : IsUnit (1 - 2 * s ^ 2) := by
    rw [isUnit_iff_constantCoeff]
    simp [hs0]
  obtain ⟨w, hw⟩ := hunit
  have hh : (X : PowerSeries R) ^ n ∣ (c - d) * (w : PowerSeries R) := by
    rw [hw, hmain]
    exact hsqdiff.mul_right _
  obtain ⟨t, ht⟩ := hh
  have hEvenDiff : (X : PowerSeries R) ^ n ∣ c - d := by
    refine ⟨t * (↑w⁻¹ : PowerSeries R), ?_⟩
    calc
      c - d = ((c - d) * (w : PowerSeries R)) * (↑w⁻¹ : PowerSeries R) := by
        simp [mul_assoc]
      _ = _ := by rw [ht, mul_assoc]
  have hEven : AgreeBelow (n + 2) (c - d) (s ^ 2 - u ^ 2) := by
    unfold AgreeBelow
    rw [show (c - d) - (s ^ 2 - u ^ 2) =
        (c - d) * (2 * s ^ 2) + (s ^ 2 - u ^ 2) * (2 * d) by
      calc
        _ = (c - d) * (2 * s ^ 2) + (s ^ 2 - u ^ 2) * (2 * d) +
            ((c - d) * (1 - 2 * s ^ 2) - (s ^ 2 - u ^ 2) * (1 + 2 * d)) := by ring
        _ = _ := by rw [hmain, sub_self, add_zero]]
    exact dvd_add (product_order hEvenDiff (hs2.mul_left 2))
      (product_order hsqdiff (hd2.mul_left 2))
  have hsum : AgreeBelow 2 (s + u) (X + X) :=
    (hs.weaken (by decide : 2 ≤ 3)).add (hu.weaken (by decide : 2 ≤ 3))
  have hprod : AgreeBelow (n + 2) (s ^ 2 - u ^ 2) ((s - u) * (X + X)) := by
    unfold AgreeBelow
    rw [show s ^ 2 - u ^ 2 - (s - u) * (X + X) =
      (s - u) * ((s + u) - (X + X)) by ring]
    exact product_order hdiff hsum
  have hlast := hδ.mul_right ((X : PowerSeries R) + X)
  rw [show atom n δ * (X + X) = atom (n + 1) (2 * δ) by
    rw [atom_double]
    unfold atom
    simp only [pow_succ]
    ring] at hlast
  exact hEven.trans (hprod.trans hlast)

/-- The two-term jet condition follows from equal earlier coefficients and equal degree n+1. -/
theorem two_term_condition (n : ℕ) (s u : PowerSeries R)
    (hbelow : ∀ k < n, coeff k s = coeff k u)
    (hnext : coeff (n + 1) s = coeff (n + 1) u) :
    AgreeBelow (n + 2) (s - u) (atom n (coeff n s - coeff n u)) := by
  apply agree_iff_coeff.mpr
  intro k hk
  by_cases hkn : k < n
  · rw [map_sub, hbelow k hkn, sub_self, atom_coeff, if_neg (by omega)]
  · have hloc : k = n ∨ k = n + 1 := by omega
    rcases hloc with rfl | rfl
    · rw [map_sub, atom_coeff, if_pos rfl]
    · rw [map_sub, hnext, sub_self, atom_coeff, if_neg (by omega)]

/-- The first two coefficients of the composite change are 2δ and (2−n)δ. -/
theorem variation_mod (n : ℕ) (hn : 0 < n) (δ : R) (s u c d : PowerSeries R)
    (hs : AgreeBelow 3 s X) (hu : AgreeBelow 3 u X)
    (hc : c = s ^ 2 * (1 + 2 * c)) (hd : d = u ^ 2 * (1 + 2 * d))
    (hδ : AgreeBelow (n + 2) (s - u) (atom n δ)) :
    AgreeBelow (n + 2) ((s + c).subst (s - c) - (u + d).subst (u - d))
      (atom n (2 * δ) + atom (n + 1) ((2 - (n : R)) * δ)) := by
  have hEven := even_linearization n δ s u c d hs hu hc hd hδ
  have hSe := even_low_terms hs hc
  have hUe := even_low_terms hu hd
  have hB : AgreeBelow 3 (s - c) (X - X ^ 2) := hs.sub hSe
  have hV : AgreeBelow 3 (u - d) (X - X ^ 2) := hu.sub hUe
  have hF : AgreeBelow 3 (u + d) (X + X ^ 2) := hu.add hUe
  have hInner : AgreeBelow (n + 2) ((s - c) - (u - d))
      (atom n δ - atom (n + 1) (2 * δ)) := by
    rw [show s - c - (u - d) = (s - u) - (c - d) by ring]
    exact hδ.sub hEven
  have hOuter : AgreeBelow (n + 2) ((s + c) - (u + d))
      (atom n δ + atom (n + 1) (2 * δ)) := by
    rw [show s + c - (u + d) = (s - u) + (c - d) by ring]
    exact hδ.add hEven
  have hI := inner_linearization n δ (u + d) (s - c) (u - d) hF
    (agreement_of_quadratic hB) (agreement_of_quadratic hV) hInner
  have hO := outer_linearization n hn δ (s + c) (u + d) (s - c) hB hOuter
  have h := hO.add hI
  rw [show ((s + c).subst (s - c) - (u + d).subst (s - c)) +
      ((u + d).subst (s - c) - (u + d).subst (u - d)) =
      (s + c).subst (s - c) - (u + d).subst (u - d) by ring,
    show (atom n δ + atom (n + 1) ((2 - (n : R)) * δ)) + atom n δ =
      atom n (2 * δ) + atom (n + 1) ((2 - (n : R)) * δ) by rw [atom_double]; ring] at h
  exact h

/-- Share the coefficient API between the characteristic-zero and characteristic-two arguments. -/
theorem variation_coefficients (n : ℕ) (hn : 0 < n) (δ : R) (s u c d : PowerSeries R)
    (hs : AgreeBelow 3 s X) (hu : AgreeBelow 3 u X)
    (hc : c = s ^ 2 * (1 + 2 * c)) (hd : d = u ^ 2 * (1 + 2 * d))
    (hδ : AgreeBelow (n + 2) (s - u) (atom n δ)) :
    (coeff n ((s + c).subst (s - c)) - coeff n ((u + d).subst (u - d)) = 2 * δ) ∧
    (coeff (n + 1) ((s + c).subst (s - c)) - coeff (n + 1) ((u + d).subst (u - d)) =
      (2 - (n : R)) * δ) := by
  have h := agree_iff_coeff.mp (variation_mod n hn δ s u c d hs hu hc hd hδ)
  constructor
  · simpa [atom_coeff, show n ≠ n + 1 by omega] using h n (by omega)
  · simpa [atom_coeff, show n + 1 ≠ n by omega] using h (n + 1) (by omega)

end OMA.A317800.CoefficientVariation

-- Source: CompositionVariationLink.lean
namespace OMA.A317800

open PowerSeries

/-- The coefficient variation in the canonical composition determined by an odd part. -/
theorem composeFromOdd_variation {R : Type*} [CommRing R]
    (s u : PowerSeries R) (n : ℕ) (hn : 3 ≤ n) (hodd : Odd n)
    (hs : ∀ j, Even j → coeff j s = 0) (hs1 : coeff 1 s = 1)
    (hu : ∀ j, Even j → coeff j u = 0) (hu1 : coeff 1 u = 1)
    (hbelow : ∀ j < n, coeff j s = coeff j u) :
    coeff n (composeFromOdd s - composeFromOdd u) = 2 * coeff n (s - u) ∧
    coeff (n + 1) (composeFromOdd s - composeFromOdd u) =
      (2 - (n : R)) * coeff n (s - u) := by
  have hs0 : constantCoeff s = 0 := by
    simpa only [coeff_zero_eq_constantCoeff_apply] using hs 0 ⟨0, by decide⟩
  have hu0 : constantCoeff u = 0 := by
    simpa only [coeff_zero_eq_constantCoeff_apply] using hu 0 ⟨0, by decide⟩
  have hsN := CoefficientVariation.normalized_of_first_coefficients hs0 hs1
    (hs 2 ⟨1, by decide⟩)
  have huN := CoefficientVariation.normalized_of_first_coefficients hu0 hu1
    (hu 2 ⟨1, by decide⟩)
  have hnext : Even (n + 1) := by
    obtain ⟨k, hk⟩ := hodd
    exact ⟨k + 1, by omega⟩
  have hδ := CoefficientVariation.two_term_condition n s u hbelow ((hs _ hnext).trans (hu _ hnext).symm)
  have h := CoefficientVariation.variation_coefficients n (by omega)
    (coeff n s - coeff n u) s u (evenFromOdd s) (evenFromOdd u)
    hsN huN (evenFromOdd_equation s hs0) (evenFromOdd_equation u hu0) hδ
  simpa only [composeFromOdd, map_sub] using h

end OMA.A317800

-- Source: SolutionFromVariation.fragment
namespace OMA.A317800

open PowerSeries

/-- Coefficients at the first differing odd degree and at the next degree. -/
def VariationLaw (R : Type*) [CommRing R] : Prop :=
  ∀ (S U : PowerSeries R) (n : ℕ), 3 ≤ n → Odd n →
    (∀ j, Even j → coeff j S = 0) → coeff 1 S = 1 →
    (∀ j, Even j → coeff j U = 0) → coeff 1 U = 1 →
    (∀ j < n, coeff j S = coeff j U) →
    coeff n (composeFromOdd S - composeFromOdd U) = 2 * coeff n (S - U) ∧
    coeff (n + 1) (composeFromOdd S - composeFromOdd U) =
      (2 - (n : R)) * coeff n (S - U)

private theorem two_zero_series : (2 : PowerSeries (ZMod 2)) = 0 := by
  rw [← map_ofNat (PowerSeries.C : ZMod 2 →+* PowerSeries (ZMod 2))]
  rw [show (2 : ZMod 2) = 0 by decide, map_zero]

private theorem evenFromOdd_binary {S : PowerSeries (ZMod 2)} (hS : constantCoeff S = 0) :
    evenFromOdd S = S ^ 2 := by
  symm
  apply eq_evenFromOdd hS
  simp [two_zero_series]

private theorem binary_unique (variation : VariationLaw (ZMod 2))
    (S U : PowerSeries (ZMod 2))
    (hS : ∀ j, Even j → coeff j S = 0) (hS1 : coeff 1 S = 1)
    (hU : ∀ j, Even j → coeff j U = 0) (hU1 : coeff 1 U = 1)
    (hSc : composeFromOdd S = X) (hUc : composeFromOdd U = X) : S = U := by
  apply PowerSeries.ext
  intro n
  induction n using Nat.strong_induction_on with
  | h n below =>
    by_cases he : Even n
    · rw [hS n he, hU n he]
    by_cases h1 : n = 1
    · rw [h1, hS1, hU1]
    have ho : Odd n := Nat.not_even_iff_odd.mp he
    have h3 : 3 ≤ n := by
      have hmod := Nat.odd_iff.mp ho
      omega
    have hnat : (n : ZMod 2) = 1 := by
      obtain ⟨k, hk⟩ := ho
      rw [hk]
      simp [Nat.cast_add, Nat.cast_mul, show (2 : ZMod 2) = 0 by decide]
    have hp := (variation S U n h3 ho hS hS1 hU hU1 below).2
    rw [hSc, hUc, sub_self, map_zero, hnat,
      show (2 : ZMod 2) - 1 = 1 by decide, one_mul, map_sub] at hp
    exact sub_eq_zero.mp hp.symm

open OMA.S_oeis_a317800 (IsSol evenPart oddPart OddPos)

theorem parity_of_variation (varyRat : VariationLaw ℚ) (varyBinary : VariationLaw (ZMod 2)) :
    type_of% @OMA.S_oeis_a317800.main := by
  classical
  intro A hA n _
  obtain ⟨_, hA1, hCequation, hcomp⟩ := hA
  let S := oddPart A
  let E := evenPart A
  have hparts : A = S + E := by
    apply PowerSeries.ext
    intro j
    by_cases hj : Even j <;> simp [S, E, oddPart, evenPart, coeff_mk, hj]
  have hS : ∀ j, Even j → coeff j S = 0 := by
    intro j hj
    simp [S, oddPart, coeff_mk, hj]
  have hS1 : coeff 1 S = 1 := by
    have ho : ¬ Even (1 : ℕ) := by decide
    simp [S, oddPart, coeff_mk, ho, hA1]
  have hSz : constantCoeff S = 0 := by
    simpa only [coeff_zero_eq_constantCoeff_apply] using hS 0 (by simp)
  have hE : E = evenFromOdd S := eq_evenFromOdd hSz hCequation
  have hcomposition : composeFromOdd S = X := by
    unfold composeFromOdd
    rw [← hE, ← hparts]
    exact hcomp
  have hIntegral := odd_integral_from_variation S hS hS1 hcomposition
    (fun T d hd ho hT hT1 hmatch => varyRat S T d hd ho hS hS1 hT hT1 hmatch)
  obtain ⟨U, hU⟩ := lift_integral_series S hIntegral
  let i := Int.castRingHom ℚ
  have hcoeff (j : ℕ) : ((coeff j U : ℤ) : ℚ) = coeff j S := by
    simpa [coeff_map] using congrArg (coeff j) hU
  have hUodd (j : ℕ) (hj : Even j) : coeff j U = 0 := by
    have h := (hcoeff j).trans (hS j hj)
    exact_mod_cast h
  have hU1 : coeff 1 U = 1 := by
    have h := (hcoeff 1).trans hS1
    exact_mod_cast h
  have hUz : constantCoeff U = 0 := by
    simpa only [coeff_zero_eq_constantCoeff_apply] using hUodd 0 (by simp)
  have hUcomp : composeFromOdd U = X := by
    apply map_injective i
      (fun a b h => by exact_mod_cast (show (a : ℚ) = (b : ℚ) from h))
    rw [map_composeFromOdd i hUz, hU, hcomposition, map_X]
  let p := Int.castRingHom (ZMod 2)
  let B := map p U
  have hB (j : ℕ) (hj : Even j) : coeff j B = 0 := by
    simp [B, coeff_map, hUodd j hj]
  have hB1 : coeff 1 B = 1 := by simp [B, coeff_map, hU1]
  have hBz : constantCoeff B = 0 := by
    simpa only [coeff_zero_eq_constantCoeff_apply] using hB 0 (by simp)
  have hBc : composeFromOdd B = X := by
    have h := congrArg (map p) hUcomp
    rw [map_composeFromOdd p hUz, map_X] at h
    exact h
  have hD : composeFromOdd ModTwo.oddSeries = X := by
    unfold composeFromOdd
    rw [evenFromOdd_binary ModTwo.oddSeries_const, sub_eq_add_neg]
    have hneg : -(ModTwo.oddSeries ^ 2) = ModTwo.oddSeries ^ 2 := by
      apply neg_eq_of_add_eq_zero_left
      rw [← two_mul, two_zero_series, zero_mul]
    rw [hneg]
    exact ModTwo.candidate_involutive
  have hBeq : B = ModTwo.oddSeries :=
    binary_unique varyBinary B ModTwo.oddSeries hB hB1 ModTwo.oddSeries_even
      ModTwo.oddSeries_linear hBc hD
  let T := U + evenFromOdd U
  have hTq : map i T = A := by
    unfold T
    rw [map_add, map_evenFromOdd i hUz, hU, hparts, hE]
  have hTp : map p T = ModTwo.candidate := by
    unfold T
    rw [map_add, map_evenFromOdd p hUz]
    change B + evenFromOdd B = ModTwo.candidate
    simpa only [ModTwo.candidate, hBeq, evenFromOdd_binary ModTwo.oddSeries_const]
  let bit : ℤ := if OddPos n then 1 else 0
  have hbit : (bit : ZMod 2) = if OddPos n then 1 else 0 := by
    by_cases hb : OddPos n <;> simp [bit, hb]
  have hresidue : ((coeff n T : ℤ) : ZMod 2) = (bit : ZMod 2) := by
    calc
      _ = coeff n ModTwo.candidate := by
        simpa [coeff_map, p] using congrArg (coeff n) hTp
      _ = (if OddPos n then 1 else 0) := by
        have hsupport := ModTwo.candidate_support_exact n
        by_cases hb : OddPos n
        · have he : n = 1 ∨ ∃ k : ℕ, 1 < k ∧ (n = 2 ^ k - 1 ∨ n = 2 ^ k - 2) :=
            hb
          rw [if_pos hb]
          simpa only [if_pos he] using hsupport
        · have he : ¬ (n = 1 ∨ ∃ k : ℕ, 1 < k ∧ (n = 2 ^ k - 1 ∨ n = 2 ^ k - 2)) :=
            hb
          rw [if_neg hb]
          simpa only [if_neg he] using hsupport
      _ = (bit : ZMod 2) := hbit.symm
  have hmodeq : coeff n T ≡ bit [ZMOD (2 : ℤ)] :=
    (ZMod.intCast_eq_intCast_iff _ _ 2).mp hresidue
  obtain ⟨z, hz⟩ := Int.modEq_iff_dvd.mp hmodeq.symm
  refine ⟨z, ?_⟩
  have hcast := congrArg (fun c : ℤ => (c : ℚ)) hz
  push_cast at hcast
  have hq : ((coeff n T : ℤ) : ℚ) = coeff n A := by
    simpa [coeff_map, i] using congrArg (coeff n) hTq
  rw [← hq]
  by_cases hb : OddPos n <;> simp [bit, hb] at hcast ⊢ <;> linarith

end OMA.A317800

theorem OMA.root : type_of% @OMA.S_oeis_a317800.main :=
  OMA.A317800.parity_of_variation
    OMA.A317800.composeFromOdd_variation
    OMA.A317800.composeFromOdd_variation

open Classical in
theorem OMA.solution : OMA.R_oeis_a317800_R1.H1 := by
  intro A ha
  let f : ℕ → ℤ := fun n =>
    if h : 1 ≤ n then
      2 * (OMA.root A ha n h).choose + (if OMA.S_oeis_a317800.OddPos n then 1 else 0)
    else 0
  refine ⟨PowerSeries.mk f, ?_⟩
  ext n
  rw [PowerSeries.coeff_map, PowerSeries.coeff_mk]
  by_cases hn : 1 ≤ n
  · dsimp [f]
    rw [dif_pos hn]
    have hspec := (OMA.root A ha n hn).choose_spec
    conv_rhs => rw [hspec]
    split_ifs <;> push_cast <;> rfl
  · have hn0 : n = 0 := by omega
    subst hn0
    dsimp [f]
    simpa [PowerSeries.coeff_zero_eq_constantCoeff] using ha.1.symm
