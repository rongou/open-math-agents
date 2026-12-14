import OMAReductions.R_Erdos940_erdos_940_variants_three_powerful_R1_H2_R2_H1_R1
import Mathlib

/-!
# Three-square counts for all admissible odd arguments

This proves the lower-bound step for the coefficient-125 form
in @kumagi's reduction of the three-powerful variant of Erdős 940.

Adapted from @mattdorman's proof of Erdos940.erdos_940.variants.three_powerful.R1.H2.R1.H1
(lefttosolve2/open-math-agents PR #30358). In particular we use its quaternion
lift, Estermann argument, reduction theory, Dirichlet hyperbola estimate
and ellipse count. Here the exponent loss is arbitrary and the odd squarefree
part can also be 1 or 5 modulo 8. This requires the character twisted modulo
four, the even-discriminant root count and a different proof of the geometric
inequality. A direct map via Hurwitz divisors bounds the number of reduced
forms by twice the number of signed three-square representations. It works
in both discriminant cases and avoids a loss from the number of genera.

The Legendre three-square proof below is the ATLAS adaptation retained in
open-math-agents, proofs/oeis-a004215.lean (upstream ATLAS dcb77c85757e945810657e5dce688ae82ff8eb25),
taken from reductions/Erdos338.erdos_338.variants.triangular.R2.lean.
Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. License at end.
-/

namespace Nat

/-- Divisibility step of Ankeny's proof: a small nonzero lattice value divisible
by both `m` and `k` (which are coprime since `m ∣ k + 1`) and below `2 * m * k`
must equal `m * k`. -/
private theorem ankeny_lattice_value_eq {m k : ℕ} (hm : 0 < m) (hk : 0 < k)
    (hmk : m ∣ k + 1) {b : ℤ} (hb : (k : ℤ) ∣ b ^ 2 + (m : ℤ))
    {R X T : ℤ} (hne : ¬ (R = 0 ∧ X = 0 ∧ T = 0))
    (hRX : (m : ℤ) ∣ R - X) (hXT : (k : ℤ) ∣ X - b * T)
    (hlt : (k : ℤ) * R ^ 2 + X ^ 2 + (m : ℤ) * T ^ 2 < 2 * (m : ℤ) * (k : ℤ)) :
    (k : ℤ) * R ^ 2 + X ^ 2 + (m : ℤ) * T ^ 2 = (m : ℤ) * (k : ℤ) := by
  have hmZ : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
  have hkZ : (0 : ℤ) < (k : ℤ) := by exact_mod_cast hk
  have hVnn : (0 : ℤ) ≤ (k : ℤ) * R ^ 2 + X ^ 2 + (m : ℤ) * T ^ 2 := by
    positivity
  have hVne : (k : ℤ) * R ^ 2 + X ^ 2 + (m : ℤ) * T ^ 2 ≠ 0 := by
    intro hV0
    have e1 : (0 : ℤ) ≤ (k : ℤ) * R ^ 2 := by positivity
    have e2 : (0 : ℤ) ≤ X ^ 2 := by positivity
    have e3 : (0 : ℤ) ≤ (m : ℤ) * T ^ 2 := by positivity
    have g1 : (k : ℤ) * R ^ 2 = 0 := le_antisymm (by linarith) e1
    have g2 : X ^ 2 = 0 := le_antisymm (by linarith) e2
    have g3 : (m : ℤ) * T ^ 2 = 0 := le_antisymm (by linarith) e3
    obtain ⟨hR, hX, hT⟩ : (k : ℤ) * R ^ 2 = 0 ∧ X ^ 2 = 0 ∧ (m : ℤ) * T ^ 2 = 0 :=
      ⟨g1, g2, g3⟩
    have hR0 : R = 0 := by
      by_contra hR
      have hpos2 : (0 : ℤ) < (k : ℤ) * R ^ 2 :=
        mul_pos hkZ (sq_pos_of_ne_zero hR)
      linarith
    have hX0 : X = 0 := by
      by_contra hX
      have hpos : (0 : ℤ) < X ^ 2 := sq_pos_of_ne_zero hX
      linarith
    have hT0 : T = 0 := by
      by_contra hT
      have hpos2 : (0 : ℤ) < (m : ℤ) * T ^ 2 :=
        mul_pos hmZ (sq_pos_of_ne_zero hT)
      linarith
    exact hne ⟨hR0, hX0, hT0⟩
  have hVpos : (0 : ℤ) < (k : ℤ) * R ^ 2 + X ^ 2 + (m : ℤ) * T ^ 2 :=
    lt_of_le_of_ne hVnn (Ne.symm hVne)
  -- `k` divides the value, via `X ≡ b * T`.
  have hX : b * T ≡ X [ZMOD (k : ℤ)] := Int.modEq_iff_dvd.mpr hXT
  have hkV : (k : ℤ) ∣ (k : ℤ) * R ^ 2 + X ^ 2 + (m : ℤ) * T ^ 2 := by
    have e1 : (b * T) ^ 2 ≡ X ^ 2 [ZMOD (k : ℤ)] := hX.pow 2
    have e2 : (b * T) ^ 2 + (m : ℤ) * T ^ 2 ≡ X ^ 2 + (m : ℤ) * T ^ 2
        [ZMOD (k : ℤ)] := e1.add_right _
    have hrr : (b * T) ^ 2 + (m : ℤ) * T ^ 2 = (b ^ 2 + (m : ℤ)) * T ^ 2 := by
      ring
    rw [hrr] at e2
    have hzero : (b ^ 2 + (m : ℤ)) * T ^ 2 ≡ 0 [ZMOD (k : ℤ)] :=
      Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hb _)
    have hfin : X ^ 2 + (m : ℤ) * T ^ 2 ≡ 0 [ZMOD (k : ℤ)] := e2.symm.trans hzero
    have hdvd : (k : ℤ) ∣ X ^ 2 + (m : ℤ) * T ^ 2 := by
      have h := hfin.dvd
      rwa [zero_sub, dvd_neg] at h
    have h1 : (k : ℤ) ∣ (k : ℤ) * R ^ 2 := dvd_mul_right _ _
    have h := h1.add hdvd
    rwa [← add_assoc] at h
  -- `m` divides the value, via `R ≡ X` and `k + 1 ≡ 0`.
  have hR : X ≡ R [ZMOD (m : ℤ)] := Int.modEq_iff_dvd.mpr hRX
  have hmV : (m : ℤ) ∣ (k : ℤ) * R ^ 2 + X ^ 2 + (m : ℤ) * T ^ 2 := by
    have e1 : (k : ℤ) * X ^ 2 ≡ (k : ℤ) * R ^ 2 [ZMOD (m : ℤ)] :=
      (Int.ModEq.refl _).mul (hR.pow 2)
    have hmid : (k : ℤ) * X ^ 2 + X ^ 2 ≡ (k : ℤ) * R ^ 2 + X ^ 2
        [ZMOD (m : ℤ)] := e1.add (Int.ModEq.refl _)
    have hring : (k : ℤ) * X ^ 2 + X ^ 2 = ((k : ℤ) + 1) * X ^ 2 := by ring
    rw [hring] at hmid
    have hkm : ((k : ℤ) + 1) * X ^ 2 ≡ 0 [ZMOD (m : ℤ)] := by
      have hcast : (m : ℤ) ∣ ((k : ℤ) + 1) := by exact_mod_cast hmk
      exact Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hcast _)
    have hfin : (k : ℤ) * R ^ 2 + X ^ 2 ≡ 0 [ZMOD (m : ℤ)] :=
      hmid.symm.trans hkm
    have hdvd : (m : ℤ) ∣ (k : ℤ) * R ^ 2 + X ^ 2 := by
      have h := hfin.dvd
      rwa [zero_sub, dvd_neg] at h
    have h2 : (m : ℤ) ∣ (m : ℤ) * T ^ 2 := dvd_mul_right _ _
    exact hdvd.add h2
  -- `(m : ℤ)` and `(k : ℤ)` are coprime since `m ∣ k + 1`, so their product
  -- divides the value.
  have hiso : IsCoprime (m : ℤ) (k : ℤ) := by
    obtain ⟨t, ht⟩ := hmk
    refine ⟨(t : ℤ), -1, ?_⟩
    have h2 : ((k + 1 : ℕ) : ℤ) = ((m * t : ℕ) : ℤ) := by exact_mod_cast ht
    push_cast at h2
    linear_combination -h2
  have hmkV : (m : ℤ) * (k : ℤ)
      ∣ (k : ℤ) * R ^ 2 + X ^ 2 + (m : ℤ) * T ^ 2 := hiso.mul_dvd hmV hkV
  have hmkZ : (0 : ℤ) < (m : ℤ) * (k : ℤ) := mul_pos hmZ hkZ
  obtain ⟨j, hj⟩ := hmkV
  have hjpos : 0 < j := by
    by_contra h
    push Not at h
    have hle : (m : ℤ) * (k : ℤ) * j ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (le_of_lt hmkZ) h
    linarith
  have hjlt : j < 2 := by
    by_contra h
    push Not at h
    have hle : 2 * ((m : ℤ) * (k : ℤ)) ≤ (m : ℤ) * (k : ℤ) * j := by
      calc 2 * ((m : ℤ) * (k : ℤ)) = ((m : ℤ) * (k : ℤ)) * 2 := by ring
        _ ≤ ((m : ℤ) * (k : ℤ)) * j :=
          mul_le_mul_of_nonneg_left h (le_of_lt hmkZ)
    linarith
  have hj1 : j = 1 := by omega
  rw [hj1, mul_one] at hj
  exact hj

/-- Valuation step: if `-d` is not a square in `ZMod p`, then every value of
`X ^ 2 + d * T ^ 2` has even `p`-adic valuation. -/
private theorem even_padicValInt_sq_add_mul_sq_of_not_isSquare {p : ℕ} [Fact p.Prime]
    {d : ℤ} (hd : ¬ IsSquare (-(d : ZMod p))) (X T : ℤ) :
    Even (padicValInt p (X ^ 2 + d * T ^ 2)) := by
  have hp2 : 1 < p := (Fact.out : p.Prime).one_lt
  have hpZ : _root_.Prime (p : ℤ) := Nat.prime_iff_prime_int.mp (Fact.out : p.Prime)
  have key : ∀ N : ℕ, ∀ X T : ℤ, X.natAbs + T.natAbs = N →
      Even (padicValInt p (X ^ 2 + d * T ^ 2)) := by
    intro N
    induction N using Nat.strong_induction_on with
    | h N ih =>
      intro X T hNT
      by_cases h0 : X ^ 2 + d * T ^ 2 = 0
      · rw [h0, padicValInt.zero]
        exact ⟨0, rfl⟩
      by_cases hdvd : (p : ℤ) ∣ X ^ 2 + d * T ^ 2
      · have hT : (p : ℤ) ∣ T := by
          by_contra hT
          have hTz : (T : ZMod p) ≠ 0 := fun hz =>
            hT ((ZMod.intCast_zmod_eq_zero_iff_dvd T p).mp hz)
          have hcast : (X : ZMod p) ^ 2 + (d : ZMod p) * (T : ZMod p) ^ 2 = 0 := by
            have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd
            push_cast at h
            exact h
          set x : ZMod p := (X : ZMod p) with hx
          set t : ZMod p := (T : ZMod p) with ht
          set δ : ZMod p := (d : ZMod p) with hδ
          have hx2 : x ^ 2 = -(δ * t ^ 2) := by linear_combination hcast
          have e2 : (t⁻¹) ^ 2 * t ^ 2 = 1 := by
            rw [← mul_pow, inv_mul_cancel₀ hTz, one_pow]
          have e3 : -(δ * t ^ 2) * (t⁻¹) ^ 2 = -δ := by
            have e4 : -(δ * t ^ 2) * (t⁻¹) ^ 2 = -δ * ((t⁻¹) ^ 2 * t ^ 2) := by
              ring
            rw [e4, e2, mul_one]
          have hsq : -(δ) = (x * t⁻¹) * (x * t⁻¹) := by
            have e : (x * t⁻¹) * (x * t⁻¹) = x ^ 2 * (t⁻¹) ^ 2 := by ring
            rw [e, hx2, e3]
          exact hd ⟨x * t⁻¹, hsq⟩
        have hT2 : (p : ℤ) ∣ d * T ^ 2 :=
          dvd_mul_of_dvd_right (dvd_pow hT two_ne_zero) _
        have hX2 : (p : ℤ) ∣ X ^ 2 := (dvd_add_left hT2).mp hdvd
        have hX : (p : ℤ) ∣ X := hpZ.dvd_of_dvd_pow hX2
        obtain ⟨X', hX'⟩ := hX
        obtain ⟨T', hT'⟩ := hT
        have hfactor : X ^ 2 + d * T ^ 2
            = (p : ℤ) ^ 2 * (X' ^ 2 + d * T' ^ 2) := by
          rw [hX', hT']
          ring
        have hSne : X' ^ 2 + d * T' ^ 2 ≠ 0 := by
          intro hcon
          apply h0
          rw [hfactor, hcon, mul_zero]
        have hpp : padicValInt p ((p : ℤ) ^ 2) = 2 := by
          have h1 : (p : ℤ) ^ 2 = (p : ℤ) * (p : ℤ) := by ring
          have hp0 : (p : ℤ) ≠ 0 := by
            have := hp2
            omega
          rw [h1, padicValInt.mul hp0 hp0, padicValInt.self hp2]
        have hval : padicValInt p (X ^ 2 + d * T ^ 2)
            = 2 + padicValInt p (X' ^ 2 + d * T' ^ 2) := by
          rw [hfactor, padicValInt.mul (by positivity) hSne, hpp]
        have eX : X.natAbs = p * X'.natAbs := by
          rw [hX', Int.natAbs_mul, Int.natAbs_natCast]
        have eT : T.natAbs = p * T'.natAbs := by
          rw [hT', Int.natAbs_mul, Int.natAbs_natCast]
        have hXle : X'.natAbs ≤ X.natAbs := by
          rw [eX]
          exact le_mul_of_one_le_left (Nat.zero_le _) hp2.le
        have hTle : T'.natAbs ≤ T.natAbs := by
          rw [eT]
          exact le_mul_of_one_le_left (Nat.zero_le _) hp2.le
        have hne00 : X ≠ 0 ∨ T ≠ 0 := by
          by_contra hcon
          push Not at hcon
          apply h0
          rw [hcon.1, hcon.2]
          simp
        have hltN : X'.natAbs + T'.natAbs < N := by
          have hXlt : X ≠ 0 → X'.natAbs < X.natAbs := by
            intro hneX
            have hneX' : X' ≠ 0 := by
              intro hcon
              apply hneX
              rw [hX', hcon, mul_zero]
            rw [eX]
            have hpos : 0 < X'.natAbs := Int.natAbs_pos.mpr hneX'
            calc X'.natAbs = 1 * X'.natAbs := (one_mul _).symm
              _ < p * X'.natAbs := by
                rw [one_mul]
                exact lt_mul_of_one_lt_left hpos hp2
          have hTlt : T ≠ 0 → T'.natAbs < T.natAbs := by
            intro hneT
            have hneT' : T' ≠ 0 := by
              intro hcon
              apply hneT
              rw [hT', hcon, mul_zero]
            rw [eT]
            have hpos : 0 < T'.natAbs := Int.natAbs_pos.mpr hneT'
            calc T'.natAbs = 1 * T'.natAbs := (one_mul _).symm
              _ < p * T'.natAbs := by
                rw [one_mul]
                exact lt_mul_of_one_lt_left hpos hp2
          rcases hne00 with hneX | hneT
          · have := hXlt hneX
            omega
          · have := hTlt hneT
            omega
        have ihE := ih _ hltN X' T' rfl
        rw [hval]
        obtain ⟨r, hr⟩ := ihE
        exact ⟨r + 1, by omega⟩
      · rw [padicValInt.eq_zero_of_not_dvd hdvd]
        exact ⟨0, rfl⟩
  exact key _ X T rfl

/-- Two-square step: from `m = R ^ 2 + N` and `k * N = X ^ 2 + m * T ^ 2`,
with `m` squarefree and no prime factor of `k` congruent to `3 mod 4`,
conclude `N` is a sum of two natural squares. -/
private theorem ankeny_exists_two_sq_of_rep {m k : ℕ} (hm : Squarefree m)
    (hk : 0 < k) (hmk : m ∣ k + 1)
    (hk4 : ∀ p : ℕ, p.Prime → p ∣ k → p % 4 ≠ 3)
    {R X T : ℤ} {N : ℕ} (hRm : (m : ℤ) = R ^ 2 + (N : ℤ))
    (hrep : (k : ℤ) * (N : ℤ) = X ^ 2 + (m : ℤ) * T ^ 2) :
    ∃ a c : ℕ, N = a ^ 2 + c ^ 2 := by
  by_cases hN0 : N = 0
  · subst hN0
    exact ⟨0, 0, by simp⟩
  rw [Nat.eq_sq_add_sq_iff]
  intro q hq hq4
  have hqprime : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hqdvdN : q ∣ N := Nat.dvd_of_mem_primeFactors hq
  have : Fact q.Prime := ⟨hqprime⟩
  have hpZq : _root_.Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hqprime
  have hqN : (q : ℤ) ∣ (N : ℤ) := by exact_mod_cast hqdvdN
  have hq0 : (q : ℤ) ≠ 0 := by exact_mod_cast hqprime.ne_zero
  by_cases hqm : (q : ℤ) ∣ (m : ℤ)
  · -- Case `q ∣ m`: derive a contradiction from `-1` being a square mod `q`.
    have hqmN : q ∣ m := Int.natCast_dvd_natCast.mp hqm
    have hqk1 : q ∣ k + 1 := dvd_trans hqmN hmk
    rcases hqmN with ⟨m₁, hm₁⟩
    have hqm1 : ¬ q ∣ m₁ := by
      intro hd
      obtain ⟨t, ht⟩ := hd
      have hqq : q * q ∣ m := ⟨t, by rw [hm₁, ht]; ring⟩
      exact (Nat.squarefree_iff_prime_squarefree.mp hm) q hqprime hqq
    have hR2 : (q : ℤ) ∣ R ^ 2 := by
      have e : R ^ 2 = (m : ℤ) - (N : ℤ) := by omega
      rw [e]
      obtain ⟨a, ha⟩ := hqm
      obtain ⟨b, hb⟩ := hqN
      exact ⟨a - b, by linear_combination ha - hb⟩
    have hR : (q : ℤ) ∣ R := hpZq.dvd_of_dvd_pow hR2
    have hX2 : (q : ℤ) ∣ X ^ 2 := by
      have e : X ^ 2 = (k : ℤ) * (N : ℤ) - (m : ℤ) * T ^ 2 := by omega
      rw [e]
      obtain ⟨a, ha⟩ := dvd_mul_of_dvd_right hqN ((k : ℤ))
      obtain ⟨b, hb⟩ := dvd_mul_of_dvd_right hqm (T ^ 2)
      exact ⟨a - b, by linear_combination ha - hb⟩
    have hX : (q : ℤ) ∣ X := hpZq.dvd_of_dvd_pow hX2
    obtain ⟨R₁, hR₁⟩ := hR
    obtain ⟨X₁, hX₁⟩ := hX
    obtain ⟨N₁, hN₁⟩ := hqdvdN
    have hdiv : (k : ℤ) * (N₁ : ℤ) = (q : ℤ) * X₁ ^ 2 + (m₁ : ℤ) * T ^ 2 := by
      have h := hrep
      rw [hN₁, hm₁, hX₁] at h
      push_cast at h
      have h2 : ((k : ℤ) * (N₁ : ℤ)) * (q : ℤ)
          = ((q : ℤ) * X₁ ^ 2 + (m₁ : ℤ) * T ^ 2) * (q : ℤ) := by
        linear_combination h
      exact mul_right_cancel₀ hq0 h2
    have hNm : (N₁ : ℤ) = (m₁ : ℤ) - (q : ℤ) * R₁ ^ 2 := by
      have h := hRm
      rw [hN₁, hm₁, hR₁] at h
      push_cast at h
      have hcan : ((m₁ : ℤ) - (N₁ : ℤ)) * (q : ℤ)
          = ((q : ℤ) * R₁ ^ 2) * (q : ℤ) := by
        linear_combination h
      have hcan2 := mul_right_cancel₀ hq0 hcan
      omega
    have hdivZ : (k : ZMod q) * ((N₁ : ℕ) : ZMod q)
        = ((m₁ : ℕ) : ZMod q) * (T : ZMod q) ^ 2 := by
      have h := congrArg (fun z : ℤ => (z : ZMod q)) hdiv
      simpa using h
    have hNmZ : ((N₁ : ℕ) : ZMod q) = ((m₁ : ℕ) : ZMod q) := by
      have h := congrArg (fun z : ℤ => (z : ZMod q)) hNm
      simpa using h
    rw [hNmZ] at hdivZ
    have hm1z : ((m₁ : ℕ) : ZMod q) ≠ 0 := by
      intro hz
      apply hqm1
      have hz' : ((((m₁ : ℕ)) : ℤ) : ZMod q) = 0 := by exact_mod_cast hz
      have hdvd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp hz'
      exact Int.natCast_dvd_natCast.mp hdvd
    have hkT : (k : ZMod q) = (T : ZMod q) ^ 2 := by
      have h := hdivZ
      rw [mul_comm ((m₁ : ℕ) : ZMod q) _] at h
      exact mul_right_cancel₀ hm1z h
    have hk1 : ((k : ℕ) : ZMod q) = -1 := by
      have hdvd : (q : ℤ) ∣ ((k : ℕ) : ℤ) + 1 := by exact_mod_cast hqk1
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr hdvd
      have hz2 : ((k : ℕ) : ZMod q) + 1 = 0 := by
        simpa using hz
      linear_combination hz2
    have hsqN : IsSquare (-1 : ZMod q) := ⟨(T : ZMod q), by rw [← hk1, hkT, pow_two]⟩
    exact absurd hq4 (ZMod.exists_sq_eq_neg_one_iff.mp hsqN)
  · -- Case `¬ q ∣ m`: the valuation of `N` is even.
    have hqmB : ¬ q ∣ m := fun hd => hqm (by exact_mod_cast hd)
    have hqk : ¬ q ∣ k := fun hd => (hk4 q hqprime hd) hq4
    have hNq : ((N : ℕ) : ZMod q) = 0 := by
      have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hqN
      exact_mod_cast h
    have hRmZ : ((m : ℕ) : ZMod q) = (R : ZMod q) ^ 2 + ((N : ℕ) : ZMod q) := by
      have h := congrArg (fun z : ℤ => (z : ZMod q)) hRm
      simpa using h
    have hnsqB : ¬ IsSquare (-((((m : ℕ)) : ℤ) : ZMod q)) := by
      intro hs
      have hRz : (R : ZMod q) ≠ 0 := by
        intro hz
        apply hqmB
        have h : ((m : ℕ) : ZMod q) = 0 := by
          rw [hRmZ, hz, hNq]
          simp
        have h' : ((((m : ℕ)) : ℤ) : ZMod q) = 0 := by exact_mod_cast h
        have hdvd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h'
        exact Int.natCast_dvd_natCast.mp hdvd
      obtain ⟨s, hs⟩ := hs
      have hRmz : (R : ZMod q) ^ 2 = ((((m : ℕ)) : ℤ) : ZMod q) := by
        have h := hRmZ
        rw [hNq, add_zero] at h
        exact_mod_cast h.symm
      have hsq1 : (-1 : ZMod q)
          = (s * (R : ZMod q)⁻¹) * (s * (R : ZMod q)⁻¹) := by
        have eR : (R : ZMod q) * (R : ZMod q)⁻¹ = 1 := mul_inv_cancel₀ hRz
        have e : (s * (R : ZMod q)⁻¹) * (s * (R : ZMod q)⁻¹)
            = (s * s) * ((R : ZMod q)⁻¹ * (R : ZMod q)⁻¹) := by ring
        have e3 : ((R : ZMod q)⁻¹ * (R : ZMod q)⁻¹) * (R : ZMod q) ^ 2 = 1 := by
          have e4 : ((R : ZMod q)⁻¹ * (R : ZMod q)⁻¹) * (R : ZMod q) ^ 2
              = ((R : ZMod q) * (R : ZMod q)⁻¹) ^ 2 := by ring
          rw [e4, eR, one_pow]
        have e6 : -((R : ZMod q) ^ 2) * ((R : ZMod q)⁻¹ * (R : ZMod q)⁻¹)
            = -1 := by
          have e7 : -((R : ZMod q) ^ 2) * ((R : ZMod q)⁻¹ * (R : ZMod q)⁻¹)
              = -(((R : ZMod q)⁻¹ * (R : ZMod q)⁻¹) * (R : ZMod q) ^ 2) := by
            ring
          rw [e7, e3]
        rw [e, ← hs, ← hRmz]
        exact e6.symm
      exact (ZMod.exists_sq_eq_neg_one_iff.mp ⟨_, hsq1⟩) hq4
    have hmul : padicValInt q ((k : ℤ) * (N : ℤ))
        = padicValNat q k + padicValNat q N := by
      have hk0 : (k : ℤ) ≠ 0 := by
        have := hk
        omega
      have hN0' : (N : ℤ) ≠ 0 := by
        have := hN0
        omega
      rw [padicValInt.mul hk0 hN0', padicValInt.of_nat, padicValInt.of_nat]
    have heven := even_padicValInt_sq_add_mul_sq_of_not_isSquare (p := q) hnsqB X T
    rw [← hrep, hmul, padicValNat.eq_zero_of_not_dvd hqk, zero_add] at heven
    exact heven

/-- Jacobi step, case `m ≡ 1 (mod 4)`: `-m` is a nonzero square in `ZMod q`. -/
private theorem isSquare_neg_of_one_mod_four_case {q m : ℕ} [Fact q.Prime]
    (hq : q % 4 = 1) (hm : m % 4 = 1) (hdvd : m ∣ q + 1) :
    IsSquare (-((m : ℕ) : ZMod q)) ∧ (-((m : ℕ) : ZMod q)) ≠ 0 := by
  have hqprime : q.Prime := Fact.out
  have hqodd : Odd q := Nat.odd_iff.mpr (by omega)
  have hmodd : Odd m := Nat.odd_iff.mpr (by omega)
  have h2q := hqprime.two_le
  -- `q` does not divide `m`.
  have hqm0 : ((m : ℕ) : ZMod q) ≠ 0 := by
    intro hz
    have hdvdZ : (q : ℤ) ∣ ((m : ℕ) : ℤ) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by exact_mod_cast hz)
    have hdvdN : q ∣ m := Int.natCast_dvd_natCast.mp hdvdZ
    obtain ⟨s, hs⟩ := hdvd
    rcases hdvdN with ⟨t, ht⟩
    have hqq1 : q ∣ q + 1 := ⟨t * s, by rw [hs, ht]; ring⟩
    have hqq1Z : (q : ℤ) ∣ (q : ℤ) + 1 := by exact_mod_cast hqq1
    have hq1Z : (q : ℤ) ∣ 1 := by
      obtain ⟨a, ha⟩ := hqq1Z
      exact ⟨a - 1, by linear_combination ha⟩
    have hq1 : q ∣ 1 := Int.natCast_dvd_natCast.mp hq1Z
    have hle := Nat.le_of_dvd (by norm_num : 0 < 1) hq1
    omega
  -- `q ≡ -1 (mod m)` as integers.
  have hmod : (q : ℤ) % ((m : ℕ) : ℤ) = (-1 : ℤ) % ((m : ℕ) : ℤ) := by
    rw [Int.emod_eq_emod_iff_emod_sub_eq_zero]
    have hcast : ((m : ℕ) : ℤ) ∣ (q : ℤ) + 1 := by exact_mod_cast hdvd
    have h0 : ((q : ℤ) + 1) % ((m : ℕ) : ℤ) = 0 := Int.emod_eq_zero_of_dvd hcast
    have heq : (q : ℤ) - (-1) = (q : ℤ) + 1 := by ring
    rw [heq]
    exact h0
  have hchiq : ZMod.χ₄ (↑q : ZMod 4) = 1 := ZMod.χ₄_nat_one_mod_four hq
  have hchim : ZMod.χ₄ (↑m : ZMod 4) = 1 := ZMod.χ₄_nat_one_mod_four hm
  have hleg : legendreSym q (-((m : ℕ) : ℤ)) = 1 := by
    rw [jacobiSym.legendreSym.to_jacobiSym, jacobiSym.neg _ hqodd, hchiq, one_mul,
      jacobiSym.quadratic_reciprocity_one_mod_four hm hqodd,
      jacobiSym.mod_left' hmod, jacobiSym.at_neg_one hmodd, hchim]
  have hne' : (Int.cast (-((m : ℕ) : ℤ)) : ZMod q) ≠ 0 := by
    intro h
    apply hqm0
    have h3 := h
    simp only [Int.cast_neg, Int.cast_natCast, neg_eq_zero] at h3
    exact h3
  have hsq : IsSquare (-((m : ℕ) : ZMod q)) := by
    have h := (legendreSym.eq_one_iff q hne').mp hleg
    simpa using h
  exact ⟨hsq, by simpa using hqm0⟩

/-- Jacobi step, case `m ≡ 3 (mod 8)`: `-m` is a nonzero square in `ZMod q`. -/
private theorem isSquare_neg_of_three_mod_eight_case {q m : ℕ} [Fact q.Prime]
    (hq : q % 4 = 1) (hm : m % 8 = 3) (hdvd : m ∣ 2 * q + 1) :
    IsSquare (-((m : ℕ) : ZMod q)) ∧ (-((m : ℕ) : ZMod q)) ≠ 0 := by
  have hqprime : q.Prime := Fact.out
  have hqodd : Odd q := Nat.odd_iff.mpr (by omega)
  have hmodd : Odd m := Nat.odd_iff.mpr (by omega)
  have h2q := hqprime.two_le
  -- `q` does not divide `m`.
  have hqm0 : ((m : ℕ) : ZMod q) ≠ 0 := by
    intro hz
    have hdvdZ : (q : ℤ) ∣ ((m : ℕ) : ℤ) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by exact_mod_cast hz)
    have hdvdN : q ∣ m := Int.natCast_dvd_natCast.mp hdvdZ
    obtain ⟨s, hs⟩ := hdvd
    rcases hdvdN with ⟨t, ht⟩
    have hqq1 : q ∣ 2 * q + 1 := ⟨t * s, by rw [hs, ht]; ring⟩
    have hqq1Z : (q : ℤ) ∣ 2 * (q : ℤ) + 1 := by exact_mod_cast hqq1
    have hq1Z : (q : ℤ) ∣ 1 := by
      obtain ⟨a, ha⟩ := hqq1Z
      exact ⟨a - 2, by linear_combination ha⟩
    have hq1 : q ∣ 1 := Int.natCast_dvd_natCast.mp hq1Z
    have hle := Nat.le_of_dvd (by norm_num : 0 < 1) hq1
    omega
  -- `-2 * q ≡ 1 (mod m)` as integers.
  have hmod2 : (-2 * (q : ℤ)) % ((m : ℕ) : ℤ) = (1 : ℤ) % ((m : ℕ) : ℤ) := by
    rw [Int.emod_eq_emod_iff_emod_sub_eq_zero]
    have hdvd2 : ((m : ℕ) : ℤ) ∣ (-2 * (q : ℤ)) - 1 := by
      have hcast : ((m : ℕ) : ℤ) ∣ 2 * (q : ℤ) + 1 := by exact_mod_cast hdvd
      obtain ⟨a, ha⟩ := hcast
      exact ⟨-a, by linear_combination -ha⟩
    exact Int.emod_eq_zero_of_dvd hdvd2
  have hchiq : ZMod.χ₄ (↑q : ZMod 4) = 1 := ZMod.χ₄_nat_one_mod_four hq
  have hchi8 : ZMod.χ₈' (↑m : ZMod 8) = 1 := by
    rw [ZMod.χ₈'_nat_eq_if_mod_eight, if_neg (by omega : ¬ m % 2 = 0),
      if_pos (Or.inr hm)]
  have hJq : jacobiSym ((q : ℤ)) m = 1 := by
    have h2q1 : jacobiSym (-2 * (q : ℤ)) m = 1 := by
      rw [jacobiSym.mod_left' hmod2, jacobiSym.one_left]
    have hsplit := jacobiSym.mul_left (-2 : ℤ) ((q : ℤ)) m
    have hneg2 : jacobiSym (-2 : ℤ) m = 1 := by
      rw [jacobiSym.at_neg_two hmodd]
      exact hchi8
    rw [hsplit, hneg2, one_mul] at h2q1
    exact h2q1
  have hleg : legendreSym q (-((m : ℕ) : ℤ)) = 1 := by
    rw [jacobiSym.legendreSym.to_jacobiSym, jacobiSym.neg _ hqodd, hchiq, one_mul,
      (jacobiSym.quadratic_reciprocity_one_mod_four hq hmodd).symm, hJq]
  have hne' : (Int.cast (-((m : ℕ) : ℤ)) : ZMod q) ≠ 0 := by
    intro h
    apply hqm0
    have h3 := h
    simp only [Int.cast_neg, Int.cast_natCast, neg_eq_zero] at h3
    exact h3
  have hsq : IsSquare (-((m : ℕ) : ZMod q)) := by
    have h := (legendreSym.eq_one_iff q hne').mp hleg
    simpa using h
  exact ⟨hsq, by simpa using hqm0⟩

/-- Jacobi step, case `m ≡ 2 (mod 4)`: then `q ≡ 1 (mod 4)` and `-m` is a
nonzero square in `ZMod q`. Here `m = 2 * m'` with `m'` odd. -/
private theorem isSquare_neg_of_two_mod_four_case {q m : ℕ} [Fact q.Prime]
    (hm : m % 4 = 2) (hdvd : m ∣ q + 1) (hq8 : q % 8 = (m - 1) % 8) :
    q % 4 = 1 ∧ IsSquare (-((m : ℕ) : ZMod q))
      ∧ (-((m : ℕ) : ZMod q)) ≠ 0 := by
  have hqprime : q.Prime := Fact.out
  have hq4 : q % 4 = 1 := by omega
  have hqodd : Odd q := Nat.odd_iff.mpr (by omega)
  have hmeven : Even m := Nat.even_iff.mpr (by omega)
  obtain ⟨m', hm'⟩ := hmeven
  have hm2 : m = 2 * m' := by omega
  have hm'odd : Odd m' := by
    rw [Nat.odd_iff]
    omega
  have h2q := hqprime.two_le
  -- `q` does not divide `m`.
  have hqm0 : ((m : ℕ) : ZMod q) ≠ 0 := by
    intro hz
    have hdvdZ : (q : ℤ) ∣ ((m : ℕ) : ℤ) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by exact_mod_cast hz)
    have hdvdN : q ∣ m := Int.natCast_dvd_natCast.mp hdvdZ
    obtain ⟨s, hs⟩ := hdvd
    rcases hdvdN with ⟨t, ht⟩
    have hqq1 : q ∣ q + 1 := ⟨t * s, by rw [hs, ht]; ring⟩
    have hqq1Z : (q : ℤ) ∣ (q : ℤ) + 1 := by exact_mod_cast hqq1
    have hq1Z : (q : ℤ) ∣ 1 := by
      obtain ⟨a, ha⟩ := hqq1Z
      exact ⟨a - 1, by linear_combination ha⟩
    have hq1 : q ∣ 1 := Int.natCast_dvd_natCast.mp hq1Z
    have hle := Nat.le_of_dvd (by norm_num : 0 < 1) hq1
    omega
  have hmZ : ((m : ℕ) : ℤ) = 2 * ((m' : ℕ) : ℤ) := by exact_mod_cast hm2
  -- `q ≡ -1 (mod m')` as integers.
  have hmod' : (q : ℤ) % ((m' : ℕ) : ℤ) = (-1 : ℤ) % ((m' : ℕ) : ℤ) := by
    rw [Int.emod_eq_emod_iff_emod_sub_eq_zero]
    have hdvd' : m' ∣ q + 1 :=
      dvd_trans ⟨2, by rw [hm2]; ring⟩ hdvd
    have hcast : ((m' : ℕ) : ℤ) ∣ (q : ℤ) + 1 := by exact_mod_cast hdvd'
    have h0 : ((q : ℤ) + 1) % ((m' : ℕ) : ℤ) = 0 := Int.emod_eq_zero_of_dvd hcast
    have heq : (q : ℤ) - (-1) = (q : ℤ) + 1 := by ring
    rw [heq]
    exact h0
  have e1 : (-((m : ℕ) : ℤ)) = -(2 * ((m' : ℕ) : ℤ)) := by rw [hmZ]
  have hchiq : ZMod.χ₄ (↑q : ZMod 4) = 1 := ZMod.χ₄_nat_one_mod_four hq4
  have hleg : legendreSym q (-((m : ℕ) : ℤ)) = 1 := by
    rw [jacobiSym.legendreSym.to_jacobiSym, e1, jacobiSym.neg _ hqodd,
      jacobiSym.mul_left, jacobiSym.at_two hqodd,
      (jacobiSym.quadratic_reciprocity_one_mod_four hq4 hm'odd).symm,
      jacobiSym.mod_left' hmod', jacobiSym.at_neg_one hm'odd]
    have h2 : m' % 2 = 1 := Nat.odd_iff.mp hm'odd
    have hm'4 : m' % 4 = 1 ∨ m' % 4 = 3 := by omega
    rcases hm'4 with h1 | h3
    · have e41 : ZMod.χ₄ (↑q : ZMod 4) = 1 := hchiq
      have e81 : ZMod.χ₈ (↑q : ZMod 8) = 1 := by
        have hq81 : q % 8 = 1 := by omega
        rw [ZMod.χ₈_nat_eq_if_mod_eight, if_neg (by omega : ¬ q % 2 = 0),
          if_pos (by omega : q % 8 = 1 ∨ q % 8 = 7)]
      have e4m : ZMod.χ₄ (↑m' : ZMod 4) = 1 := ZMod.χ₄_nat_one_mod_four h1
      rw [e41, e81, e4m]
      norm_num
    · have e41 : ZMod.χ₄ (↑q : ZMod 4) = 1 := hchiq
      have e85 : ZMod.χ₈ (↑q : ZMod 8) = -1 := by
        have hq85 : q % 8 = 5 := by omega
        rw [ZMod.χ₈_nat_eq_if_mod_eight, if_neg (by omega : ¬ q % 2 = 0),
          if_neg (by omega : ¬ (q % 8 = 1 ∨ q % 8 = 7))]
      have e4m : ZMod.χ₄ (↑m' : ZMod 4) = -1 := by
        rw [ZMod.χ₄_nat_eq_if_mod_four, if_neg (by omega : ¬ m' % 2 = 0),
          if_neg (by omega : ¬ m' % 4 = 1)]
      rw [e41, e85, e4m]
      norm_num
  have hne' : (Int.cast (-((m : ℕ) : ℤ)) : ZMod q) ≠ 0 := by
    intro h
    apply hqm0
    have h3 := h
    simp only [Int.cast_neg, Int.cast_natCast, neg_eq_zero] at h3
    exact h3
  have hsq : IsSquare (-((m : ℕ) : ZMod q)) := by
    have h := (legendreSym.eq_one_iff q hne').mp hleg
    simpa using h
  exact ⟨hq4, hsq, by simpa using hqm0⟩

/-- An odd `a` coprime to `n` is coprime to `4 * n`. -/
private theorem ankeny_coprime_aux {a n : ℕ} (hodd : Odd a)
    (hcop : Nat.Coprime a n) : Nat.Coprime a (4 * n) := by
  have h2 : Nat.Coprime a 2 := by
    obtain ⟨t, ht⟩ := hodd
    have hbez : IsCoprime (((a : ℕ)) : ℤ) (((2 : ℕ)) : ℤ) := by
      refine ⟨1, -(t : ℤ), ?_⟩
      have htZ : ((a : ℕ) : ℤ) = 2 * (t : ℤ) + 1 := by exact_mod_cast ht
      omega
    have h := Int.isCoprime_iff_nat_coprime.mp hbez
    simpa using h
  have h4 : Nat.Coprime a 4 := by
    have h := Nat.coprime_mul_iff_right.mpr ⟨h2, h2⟩
    rwa [show (2 : ℕ) * 2 = 4 from rfl] at h
  exact Nat.coprime_mul_iff_right.mpr ⟨h4, hcop⟩

/-- Dirichlet helper: a residue `a` coprime to `4 * m` yields a prime
`q ≡ a (mod 4 * m)` exceeding `4 * m`. -/
private theorem ankeny_dirichlet_prime {m a : ℕ} (hm : 0 < m)
    (hcop : Nat.Coprime a (4 * m)) :
    ∃ q : ℕ, q.Prime ∧ (4 * m) < q ∧ q % (4 * m) = a % (4 * m) := by
  have hne : NeZero (4 * m) := ⟨by omega⟩
  have hunit : IsUnit ((a : ℕ) : ZMod (4 * m)) :=
    (ZMod.isUnit_iff_coprime a (4 * m)).mpr hcop
  obtain ⟨q, hqgt, hqprime, hqeq⟩ :=
    Nat.forall_exists_prime_gt_and_eq_mod (q := 4 * m) hunit (4 * m)
  exact ⟨q, hqprime, hqgt,
    (ZMod.natCast_eq_natCast_iff' q a (4 * m)).mp hqeq⟩

/-- From `-m` a square mod `q`, get an integer root `b₀` with `q ∣ b₀ ^ 2 + m`. -/
private theorem ankeny_sq_root_mod {q m : ℕ} [NeZero q]
    (hsq : IsSquare (-((m : ℕ) : ZMod q))) :
    ∃ b₀ : ℤ, (q : ℤ) ∣ b₀ ^ 2 + (m : ℤ) := by
  obtain ⟨s, hs⟩ := hsq
  refine ⟨((s.val : ℕ) : ℤ), ?_⟩
  have hsq0 : (((s.val : ℕ)) : ZMod q) = s := ZMod.natCast_zmod_val s
  have hcast : (s ^ 2 + ((m : ℕ) : ZMod q)) = 0 := by
    rw [pow_two, ← hs, neg_add_cancel]
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp only [Int.cast_add, Int.cast_pow, Int.cast_natCast, hsq0]
  exact hcast

/-- The sum-of-squares ball in `Fin 3 → ℝ`: volume, convexity, symmetry,
openness. It is the preimage of the Euclidean ball under `WithLp.toLp`. -/
private theorem volume_setOf_sum_sq_lt_fin_three {r : ℝ} (hr : 0 < r) :
    MeasureTheory.volume {x : Fin 3 → ℝ | ∑ i, (x i) ^ 2 < r ^ 2}
        = ENNReal.ofReal r ^ 3 * ENNReal.ofReal (Real.pi * 4 / 3)
    ∧ Convex ℝ {x : Fin 3 → ℝ | ∑ i, (x i) ^ 2 < r ^ 2}
    ∧ (∀ x ∈ {x : Fin 3 → ℝ | ∑ i, (x i) ^ 2 < r ^ 2},
      -x ∈ {x : Fin 3 → ℝ | ∑ i, (x i) ^ 2 < r ^ 2})
    ∧ IsOpen {x : Fin 3 → ℝ | ∑ i, (x i) ^ 2 < r ^ 2} := by
  have hmem : ∀ x : Fin 3 → ℝ,
      (∑ i, (x i) ^ 2 < r ^ 2)
        ↔ WithLp.toLp 2 x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) r := by
    intro x
    rw [Metric.mem_ball, _root_.dist_zero_right, EuclideanSpace.norm_eq]
    simp only [Real.norm_eq_abs, sq_abs, Fin.sum_univ_three]
    rw [Real.sqrt_lt' hr]
  have hset : {x : Fin 3 → ℝ | ∑ i, (x i) ^ 2 < r ^ 2}
      = WithLp.toLp 2 ⁻¹' Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) r := by
    ext x
    simp only [Set.mem_preimage]
    exact hmem x
  have hvol : MeasureTheory.volume {x : Fin 3 → ℝ | ∑ i, (x i) ^ 2 < r ^ 2}
      = ENNReal.ofReal r ^ 3 * ENNReal.ofReal (Real.pi * 4 / 3) := by
    rw [hset, (PiLp.volume_preserving_toLp (ι := Fin 3)).measure_preimage
      measurableSet_ball.nullMeasurableSet]
    exact EuclideanSpace.volume_ball_fin_three _ _
  have hconv : Convex ℝ {x : Fin 3 → ℝ | ∑ i, (x i) ^ 2 < r ^ 2} := by
    rw [hset]
    exact Convex.linear_preimage (convex_ball _ _)
      (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toLinearMap
  have hsymm : ∀ x ∈ {x : Fin 3 → ℝ | ∑ i, (x i) ^ 2 < r ^ 2},
      -x ∈ {x : Fin 3 → ℝ | ∑ i, (x i) ^ 2 < r ^ 2} := by
    intro x hx
    change ∑ i, ((-x) i) ^ 2 < r ^ 2
    simp only [Pi.neg_apply, neg_sq]
    exact hx
  have hopen : IsOpen {x : Fin 3 → ℝ | ∑ i, (x i) ^ 2 < r ^ 2} := by
    rw [hset]
    exact Continuous.isOpen_preimage (PiLp.continuous_toLp 2 _) _ Metric.isOpen_ball
  exact ⟨hvol, hconv, hsymm, hopen⟩

/-- Minkowski for an ellipsoid in `ℝ³`: a real `3 × 3` matrix with nonzero
determinant sends some nonzero integer vector into the ball of radius `r`,
provided `8 * |det M| < (π * 4 / 3) * r ^ 3`. -/
private theorem exists_int_ne_zero_sum_sq_mulVec_lt
    (M : Matrix (Fin 3) (Fin 3) ℝ) (hdet : M.det ≠ 0)
    (r : ℝ) (hr : 0 < r)
    (hvol : 8 * |M.det| < (Real.pi * 4 / 3) * r ^ 3) :
    ∃ u : Fin 3 → ℤ, u ≠ 0 ∧
      ∑ i, ((M.mulVec (fun i => ((u i : ℤ) : ℝ))) i) ^ 2 < r ^ 2 := by
  obtain ⟨hBvol, hBconv, hBsymm, -⟩ := volume_setOf_sum_sq_lt_fin_three hr
  set f : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) := Matrix.toLin' M with hf
  set S : Set (Fin 3 → ℝ) := f ⁻¹' {x | ∑ i, (x i) ^ 2 < r ^ 2} with hS
  have hSconv : Convex ℝ S := hBconv.linear_preimage f
  have hSsymm : ∀ x ∈ S, -x ∈ S := by
    intro x hx
    have hx' : f x ∈ {x : Fin 3 → ℝ | ∑ i, (x i) ^ 2 < r ^ 2} := hx
    have hneg : f (-x) ∈ {x : Fin 3 → ℝ | ∑ i, (x i) ^ 2 < r ^ 2} := by
      rw [map_neg]
      exact hBsymm _ hx'
    exact hneg
  have hdetf : LinearMap.det f ≠ 0 := by
    rw [hf, LinearMap.det_toLin']
    exact hdet
  have hSvol : MeasureTheory.volume S = ENNReal.ofReal (|M.det|⁻¹) *
      (ENNReal.ofReal r ^ 3 * ENNReal.ofReal (Real.pi * 4 / 3)) := by
    rw [hS,
      MeasureTheory.Measure.addHaar_preimage_linearMap MeasureTheory.volume hdetf,
      hBvol]
    congr 1
    rw [hf, LinearMap.det_toLin', abs_inv]
  have hFvol : MeasureTheory.volume
      (ZSpan.fundamentalDomain (Pi.basisFun ℝ (Fin 3))) = 1 := by
    rw [ZSpan.fundamentalDomain_pi_basisFun, Real.volume_pi_Ico]
    simp
  have hfin : Module.finrank ℝ (Fin 3 → ℝ) = 3 := by simp
  have hDpos : 0 < |M.det| := abs_pos.mpr hdet
  have hlat : MeasureTheory.volume (ZSpan.fundamentalDomain (Pi.basisFun ℝ (Fin 3))) *
      2 ^ Module.finrank ℝ (Fin 3 → ℝ) < MeasureTheory.volume S := by
    rw [hFvol, hfin, one_mul]
    have h2 : (2 : ENNReal) ^ 3 = ENNReal.ofReal 8 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num,
        ENNReal.ofReal_pow (show (0 : ℝ) ≤ 2 by norm_num), ENNReal.ofReal_ofNat]
    rw [h2, hSvol, ← ENNReal.ofReal_pow hr.le,
      ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ r ^ 3),
      ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ |M.det|⁻¹),
      ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    have hmul := mul_lt_mul_of_pos_right hvol (inv_pos.mpr hDpos)
    have hinv : (8 : ℝ) = 8 * |M.det| * |M.det|⁻¹ := by field_simp
    rw [hinv]
    linear_combination hmul
  have : Countable
      ↥((Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 3)))).toAddSubgroup) :=
    inferInstanceAs
      (Countable ↥(Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 3)))))
  obtain ⟨x, hx0, hxS⟩ :=
    MeasureTheory.exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
      (ZSpan.isAddFundamentalDomain' (Pi.basisFun ℝ (Fin 3)) MeasureTheory.volume)
      hSsymm hSconv hlat
  have hymem : (↑x : Fin 3 → ℝ) ∈
      Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 3))) :=
    x.2
  rw [Module.Basis.mem_span_iff_repr_mem] at hymem
  choose u hu using hymem
  have hAlg : ∀ n : ℤ, (algebraMap ℤ ℝ) n = (((n : ℤ)) : ℝ) := fun n => by simp
  have hu' : ∀ i, (((u i : ℤ)) : ℝ) = (↑x : Fin 3 → ℝ) i := by
    intro i
    have h1 := hu i
    rw [Pi.basisFun_repr, hAlg] at h1
    exact h1
  refine ⟨u, ?_, ?_⟩
  · intro hu0
    apply hx0
    have hy0 : (↑x : Fin 3 → ℝ) = 0 := by
      funext i
      have h1 : u i = 0 := by simp [hu0]
      simp only [← hu' i, h1, Int.cast_zero, Pi.zero_apply]
    exact Subtype.ext (by simpa using hy0)
  · have hM : M.mulVec (fun i => ((u i : ℤ) : ℝ)) = f (↑x : Fin 3 → ℝ) := by
      rw [hf, Matrix.toLin'_apply]
      congr 1
      funext i
      exact hu' i
    rw [hM]
    simpa [hS] using hxS

/-- Small lattice point step of Ankeny's proof: for `m > 0`, `k > 0` and `b : ℤ`
there are integers `R, X, T`, not all zero, with `m ∣ R - X`, `k ∣ X - b * T`
and `k * R ^ 2 + X ^ 2 + m * T ^ 2 < 2 * m * k`. -/
private theorem ankeny_exists_small_lattice_point {m k : ℕ} (hm : 0 < m) (hk : 0 < k)
    (b : ℤ) :
    ∃ R X T : ℤ, ¬ (R = 0 ∧ X = 0 ∧ T = 0) ∧ (m : ℤ) ∣ R - X ∧ (k : ℤ) ∣ X - b * T ∧
      (k : ℤ) * R ^ 2 + X ^ 2 + (m : ℤ) * T ^ 2 < 2 * (m : ℤ) * (k : ℤ) := by
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  set M : Matrix (Fin 3) (Fin 3) ℝ :=
    !![Real.sqrt (k : ℝ) * (m : ℝ), Real.sqrt (k : ℝ) * (k : ℝ),
        Real.sqrt (k : ℝ) * ((b : ℤ) : ℝ);
       0, (k : ℝ), ((b : ℤ) : ℝ);
       0, 0, Real.sqrt (m : ℝ)] with hM
  set r : ℝ := Real.sqrt (2 * (m : ℝ) * (k : ℝ)) with hr_def
  have hr_pos : 0 < r := by
    rw [hr_def]
    exact Real.sqrt_pos.mpr (by positivity)
  have hdetM : M.det
      = Real.sqrt (k : ℝ) * (m : ℝ) * ((k : ℝ) * Real.sqrt (m : ℝ)) := by
    rw [Matrix.det_fin_three, hM]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_fin_one, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hsk : (0 : ℝ) < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hkR
  have hsm : (0 : ℝ) < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hmR
  have hdetpos : 0 < M.det := by
    rw [hdetM]
    positivity
  have hdet : M.det ≠ 0 := ne_of_gt hdetpos
  have hsq : Real.sqrt (k : ℝ) * Real.sqrt (m : ℝ)
      = Real.sqrt ((m : ℝ) * (k : ℝ)) := by
    rw [mul_comm ((m : ℝ)) ((k : ℝ))]
    exact (Real.sqrt_mul hkR.le _).symm
  have hsq2 : Real.sqrt (2 * (m : ℝ) * (k : ℝ))
      = Real.sqrt 2 * Real.sqrt ((m : ℝ) * (k : ℝ)) := by
    rw [show 2 * (m : ℝ) * (k : ℝ) = 2 * ((m : ℝ) * (k : ℝ)) by ring,
      Real.sqrt_mul (show (0 : ℝ) ≤ 2 by norm_num)]
  have ht1 : (1 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (show (0 : ℝ) ≤ 1 by norm_num)]
    norm_num
  have h8 : (8 : ℝ) < Real.pi * 4 / 3 * 2 * Real.sqrt 2 := by
    have hpi := Real.pi_gt_three
    have h3 : (3 : ℝ) < Real.pi * Real.sqrt 2 := by
      nlinarith [hpi, ht1, Real.pi_pos,
        Real.sqrt_pos.mpr (show (0 : ℝ) < 2 by norm_num)]
    linarith
  have hr2 : r ^ 2 = 2 * (m : ℝ) * (k : ℝ) := by
    rw [hr_def]
    exact Real.sq_sqrt (by positivity)
  have hvol : 8 * |M.det| < (Real.pi * 4 / 3) * r ^ 3 := by
    have e1 : |M.det|
        = (m : ℝ) * (k : ℝ) * Real.sqrt ((m : ℝ) * (k : ℝ)) := by
      have e1' : Real.sqrt (k : ℝ) * (m : ℝ) * ((k : ℝ) * Real.sqrt (m : ℝ))
          = (m : ℝ) * (k : ℝ) * (Real.sqrt (k : ℝ) * Real.sqrt (m : ℝ)) := by ring
      rw [abs_of_pos hdetpos, hdetM, e1', hsq]
    have e2 : r ^ 3
        = 2 * ((m : ℝ) * (k : ℝ))
          * (Real.sqrt 2 * Real.sqrt ((m : ℝ) * (k : ℝ))) := by
      have er3 : r ^ 3 = r ^ 2 * r := by ring
      rw [er3, hr2, hr_def, hsq2]
      ring
    have hP : (0 : ℝ) < (m : ℝ) * (k : ℝ) * Real.sqrt ((m : ℝ) * (k : ℝ)) := by
      positivity
    have hmain := mul_lt_mul_of_pos_left h8 hP
    rw [e1, e2]
    linear_combination hmain
  obtain ⟨u, hu0, hult⟩ := exists_int_ne_zero_sum_sq_mulVec_lt M hdet r hr_pos hvol
  set T : ℤ := u 2 with hT
  set X : ℤ := (k : ℤ) * u 1 + b * u 2 with hX
  set R : ℤ := (m : ℤ) * u 0 + X with hR
  have e0 : (M.mulVec (fun i => ((u i : ℤ) : ℝ))) 0
      = Real.sqrt (k : ℝ) * ((R : ℤ) : ℝ) := by
    rw [hR, hX]
    push_cast
    rw [hM]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one,
      Matrix.cons_val_one, Matrix.cons_val]
    ring
  have e1 : (M.mulVec (fun i => ((u i : ℤ) : ℝ))) 1 = ((X : ℤ) : ℝ) := by
    rw [hX]
    push_cast
    rw [hM]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one,
      Matrix.cons_val_one, Matrix.cons_val]
    ring
  have e2 : (M.mulVec (fun i => ((u i : ℤ) : ℝ))) 2
      = Real.sqrt (m : ℝ) * ((T : ℤ) : ℝ) := by
    rw [hT, hM]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one,
      Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hksq : Real.sqrt (k : ℝ) ^ 2 = (k : ℝ) := Real.sq_sqrt hkR.le
  have hmsq : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt hmR.le
  rw [Fin.sum_univ_three, e0, e1, e2, mul_pow, mul_pow, hksq, hmsq, hr2] at hult
  have hint : (k : ℤ) * R ^ 2 + X ^ 2 + (m : ℤ) * T ^ 2
      < 2 * (m : ℤ) * (k : ℤ) := by
    exact_mod_cast hult
  have hdivR : (m : ℤ) ∣ R - X := ⟨u 0, by rw [hR]; ring⟩
  have hdivX : (k : ℤ) ∣ X - b * T := ⟨u 1, by rw [hX, hT]; ring⟩
  have hne : ¬ (R = 0 ∧ X = 0 ∧ T = 0) := by
    rintro ⟨hR0, hX0, hT0⟩
    apply hu0
    have hk0 : (k : ℤ) ≠ 0 := by exact_mod_cast hk.ne'
    have hm0 : (m : ℤ) ≠ 0 := by exact_mod_cast hm.ne'
    have hu2 : u 2 = 0 := by
      rw [hT] at hT0
      exact hT0
    have hu1 : u 1 = 0 := by
      have hX' : (k : ℤ) * u 1 + b * u 2 = 0 := by
        rw [← hX]
        exact hX0
      rw [hu2, mul_zero, add_zero] at hX'
      exact eq_zero_of_ne_zero_of_mul_left_eq_zero hk0 hX'
    have hu0' : u 0 = 0 := by
      have hR' : (m : ℤ) * u 0 + X = 0 := by
        rw [← hR]
        exact hR0
      rw [hX0, add_zero] at hR'
      exact eq_zero_of_ne_zero_of_mul_left_eq_zero hm0 hR'
    funext i
    fin_cases i
    · simpa using hu0'
    · simpa using hu1
    · simpa using hu2
  exact ⟨R, X, T, hne, hdivR, hdivX, hint⟩

/-- Three-square assembly: from the auxiliary modulus (`m ∣ k + 1`,
`k ∣ b ^ 2 + m`, no prime factor of `k` is `3 mod 4`), the small lattice value
`m * k` yields `m` as a sum of three natural squares. -/
private theorem ankeny_exists_three_sq_of_aux {m k : ℕ} (hm : Squarefree m)
    (hk : 0 < k) (hmk : m ∣ k + 1) {b : ℤ} (hb : (k : ℤ) ∣ b ^ 2 + (m : ℤ))
    (hk4 : ∀ p : ℕ, p.Prime → p ∣ k → p % 4 ≠ 3) :
    ∃ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = m := by
  have hmpos : 0 < m := Nat.pos_of_ne_zero hm.ne_zero
  obtain ⟨R, X, T, hne, hRX, hXT, hlt⟩ :=
    ankeny_exists_small_lattice_point hmpos hk b
  have hval := ankeny_lattice_value_eq hmpos hk hmk hb hne hRX hXT hlt
  have hmZ : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hmpos
  have hkZ : (0 : ℤ) < (k : ℤ) := by exact_mod_cast hk
  have hRle : R ^ 2 ≤ (m : ℤ) := by
    have h1 : (k : ℤ) * R ^ 2 ≤ (k : ℤ) * (m : ℤ) := by
      have hnn : (0 : ℤ) ≤ X ^ 2 + (m : ℤ) * T ^ 2 := by positivity
      linarith
    exact le_of_mul_le_mul_left h1 hkZ
  have hsq : ((((R.natAbs ^ 2 : ℕ))) : ℤ) = R ^ 2 := by
    exact_mod_cast Int.natAbs_sq R
  have hRnat : R.natAbs ^ 2 ≤ m := by
    have h2 : (((R.natAbs ^ 2 : ℕ)) : ℤ) ≤ ((m : ℕ) : ℤ) := by
      rw [hsq]
      exact hRle
    exact_mod_cast h2
  set N : ℕ := m - R.natAbs ^ 2 with hN
  have hNadd : R.natAbs ^ 2 + N = m := Nat.add_sub_cancel' hRnat
  have hRm : (m : ℤ) = R ^ 2 + (N : ℤ) := by
    have h2 : (N : ℤ) = (m : ℤ) - R ^ 2 := by
      rw [hN, Nat.cast_sub hRnat, hsq]
    linarith
  have hrep : (k : ℤ) * (N : ℤ) = X ^ 2 + (m : ℤ) * T ^ 2 := by
    linear_combination -hval - (k : ℤ) * hRm
  obtain ⟨a, c, hac⟩ := ankeny_exists_two_sq_of_rep hm hk hmk hk4 hRm hrep
  exact ⟨R.natAbs, a, c, by omega⟩

/-- Auxiliary modulus (Dirichlet plus reciprocity): for `m` with
`m % 8 ∈ {1, 2, 3, 5, 6}` there are `k > 0` and `b` with `m ∣ k + 1`,
`k ∣ b ^ 2 + m`, and no prime factor of `k` is `3 mod 4`. -/
private theorem ankeny_exists_aux_modulus {m : ℕ} (hm : 0 < m)
    (hmod : m % 8 = 1 ∨ m % 8 = 2 ∨ m % 8 = 3 ∨ m % 8 = 5 ∨ m % 8 = 6) :
    ∃ k : ℕ, 0 < k ∧ ∃ b : ℤ, m ∣ k + 1 ∧ (k : ℤ) ∣ b ^ 2 + (m : ℤ)
      ∧ ∀ p : ℕ, p.Prime → p ∣ k → p % 4 ≠ 3 := by
  have hcase : m % 4 = 1 ∨ m % 4 = 2 ∨ m % 8 = 3 := by omega
  rcases hcase with h4 | h4 | h8
  · -- Case `m % 4 = 1`: `a = 2 * m - 1`, `k = q`.
    have hm1 : 1 ≤ m := by omega
    have hodd : Odd (2 * m - 1) := Nat.odd_iff.mpr (by omega)
    have hcopm : Nat.Coprime (2 * m - 1) m := by
      have haZ : (((2 * m - 1 : ℕ)) : ℤ) = 2 * (m : ℤ) - 1 := by omega
      have hbez : IsCoprime (((2 * m - 1 : ℕ)) : ℤ) (((m : ℕ)) : ℤ) := ⟨-1, 2, by omega⟩
      have h := Int.isCoprime_iff_nat_coprime.mp hbez
      simpa using h
    have hcop := ankeny_coprime_aux hodd hcopm
    obtain ⟨q, hqprime, hqgt, hqm_eq⟩ := ankeny_dirichlet_prime hm hcop
    have ha4 : (2 * m - 1) % 4 = 1 := by omega
    have ha_lt : 2 * m - 1 < 4 * m := by omega
    rw [Nat.mod_eq_of_lt ha_lt] at hqm_eq
    have hq4 : q % 4 = 1 := by
      have hdiv := Nat.div_add_mod q (4 * m)
      rw [hqm_eq] at hdiv
      have hq : q = (2 * m - 1) + 4 * (m * (q / (4 * m))) := by
        linear_combination -hdiv
      rw [hq, Nat.add_mul_mod_self_left, ha4]
    have hdivm : m ∣ q + 1 := by
      have hdiv := Nat.div_add_mod q (4 * m)
      rw [hqm_eq] at hdiv
      refine ⟨4 * (q / (4 * m)) + 2, ?_⟩
      calc q + 1 = (4 * m * (q / (4 * m)) + (2 * m - 1)) + 1 := by omega
        _ = 4 * m * (q / (4 * m)) + 2 * m := by
          rw [add_assoc, Nat.sub_add_cancel (by omega : 1 ≤ 2 * m)]
        _ = m * (4 * (q / (4 * m)) + 2) := by ring
    have : Fact q.Prime := ⟨hqprime⟩
    have : NeZero q := ⟨hqprime.ne_zero⟩
    obtain ⟨hsq, hne⟩ := isSquare_neg_of_one_mod_four_case hq4 h4 hdivm
    obtain ⟨b₀, hb0⟩ := ankeny_sq_root_mod hsq
    refine ⟨q, hqprime.pos, b₀, hdivm, hb0, ?_⟩
    intro p hpprime hpk
    have h2 := hpprime.two_le
    rcases (Nat.dvd_prime hqprime).mp hpk with h | h
    · omega
    · rw [h]
      omega
  · -- Case `m % 4 = 2`: `a = m - 1`, `k = q`.
    have hm2 : 2 ≤ m := by omega
    have hodd : Odd (m - 1) := Nat.odd_iff.mpr (by omega)
    have hcopm : Nat.Coprime (m - 1) m := by
      have haZ : (((m - 1 : ℕ)) : ℤ) = (m : ℤ) - 1 := by omega
      have hbez : IsCoprime (((m - 1 : ℕ)) : ℤ) (((m : ℕ)) : ℤ) := ⟨-1, 1, by omega⟩
      have h := Int.isCoprime_iff_nat_coprime.mp hbez
      simpa using h
    have hcop := ankeny_coprime_aux hodd hcopm
    obtain ⟨q, hqprime, hqgt, hqm_eq⟩ := ankeny_dirichlet_prime hm hcop
    have ha4 : (m - 1) % 4 = 1 := by omega
    have ha_lt : m - 1 < 4 * m := by omega
    rw [Nat.mod_eq_of_lt ha_lt] at hqm_eq
    have hq4 : q % 4 = 1 := by
      have hdiv := Nat.div_add_mod q (4 * m)
      rw [hqm_eq] at hdiv
      have hq : q = (m - 1) + 4 * (m * (q / (4 * m))) := by
        linear_combination -hdiv
      rw [hq, Nat.add_mul_mod_self_left, ha4]
    have hdivm : m ∣ q + 1 := by
      have hdiv := Nat.div_add_mod q (4 * m)
      rw [hqm_eq] at hdiv
      refine ⟨4 * (q / (4 * m)) + 1, ?_⟩
      calc q + 1 = (4 * m * (q / (4 * m)) + (m - 1)) + 1 := by omega
        _ = 4 * m * (q / (4 * m)) + m := by
          rw [add_assoc, Nat.sub_add_cancel (by omega : 1 ≤ m)]
        _ = m * (4 * (q / (4 * m)) + 1) := by ring
    have hq8 : q % 8 = (m - 1) % 8 := by
      have hdiv := Nat.div_add_mod q (4 * m)
      rw [hqm_eq] at hdiv
      have e8 : 8 * ((m / 2) * (q / (4 * m))) = 4 * (m * (q / (4 * m))) := by
        have hm2eq : m = 2 * (m / 2) := by omega
        calc 8 * ((m / 2) * (q / (4 * m)))
            = 4 * ((2 * (m / 2)) * (q / (4 * m))) := by ring
          _ = 4 * (m * (q / (4 * m))) := by rw [← hm2eq]
      have hq : q = (m - 1) + 8 * ((m / 2) * (q / (4 * m))) := by
        linear_combination -hdiv - e8
      rw [hq, Nat.add_mul_mod_self_left]
    have : Fact q.Prime := ⟨hqprime⟩
    have : NeZero q := ⟨hqprime.ne_zero⟩
    obtain ⟨hq4', hsq, hne⟩ := isSquare_neg_of_two_mod_four_case h4 hdivm hq8
    obtain ⟨b₀, hb0⟩ := ankeny_sq_root_mod hsq
    refine ⟨q, hqprime.pos, b₀, hdivm, hb0, ?_⟩
    intro p hpprime hpk
    have h2 := hpprime.two_le
    rcases (Nat.dvd_prime hqprime).mp hpk with h | h
    · omega
    · rw [h]
      omega
  · -- Case `m % 8 = 3`: `a = (m - 1) / 2`, `k = 2 * q`.
    have hmodd : Odd m := Nat.odd_iff.mpr (by omega)
    have hodd : Odd ((m - 1) / 2) := Nat.odd_iff.mpr (by omega)
    have hcopm : Nat.Coprime ((m - 1) / 2) m := by
      have haZ : 2 * ((((m - 1) / 2 : ℕ)) : ℤ) = (m : ℤ) - 1 := by omega
      have hbez : IsCoprime ((((m - 1) / 2 : ℕ)) : ℤ) (((m : ℕ)) : ℤ) := ⟨-2, 1, by omega⟩
      have h := Int.isCoprime_iff_nat_coprime.mp hbez
      simpa only [Int.natAbs_natCast] using h
    have hcop := ankeny_coprime_aux hodd hcopm
    obtain ⟨q, hqprime, hqgt, hqm_eq⟩ := ankeny_dirichlet_prime hm hcop
    have ha4 : ((m - 1) / 2) % 4 = 1 := by omega
    have ha_lt : (m - 1) / 2 < 4 * m := by omega
    rw [Nat.mod_eq_of_lt ha_lt] at hqm_eq
    have hq4 : q % 4 = 1 := by
      have hdiv := Nat.div_add_mod q (4 * m)
      rw [hqm_eq] at hdiv
      have hq : q = ((m - 1) / 2) + 4 * (m * (q / (4 * m))) := by
        linear_combination -hdiv
      rw [hq, Nat.add_mul_mod_self_left, ha4]
    have hdivm : m ∣ 2 * q + 1 := by
      have hdiv := Nat.div_add_mod q (4 * m)
      rw [hqm_eq] at hdiv
      have e : 2 * ((m - 1) / 2) + 1 = m := by omega
      refine ⟨8 * (q / (4 * m)) + 1, ?_⟩
      calc 2 * q + 1 = 2 * (4 * m * (q / (4 * m)) + (m - 1) / 2) + 1 := by
            omega
        _ = 8 * m * (q / (4 * m)) + (2 * ((m - 1) / 2) + 1) := by ring
        _ = 8 * m * (q / (4 * m)) + m := by rw [e]
        _ = m * (8 * (q / (4 * m)) + 1) := by ring
    have : Fact q.Prime := ⟨hqprime⟩
    have : NeZero q := ⟨hqprime.ne_zero⟩
    obtain ⟨hsq, hne⟩ := isSquare_neg_of_three_mod_eight_case hq4 h8 hdivm
    obtain ⟨b₀, hb0⟩ := ankeny_sq_root_mod hsq
    have hqodd : Odd q := Nat.odd_iff.mpr (by omega)
    obtain ⟨tq, htq⟩ := hqodd
    have hqoddZ : Odd (((q : ℕ)) : ℤ) := ⟨(tq : ℤ), by exact_mod_cast htq⟩
    obtain ⟨tm, htm⟩ := hmodd
    have hmoddZ : Odd (((m : ℕ)) : ℤ) := ⟨(tm : ℤ), by exact_mod_cast htm⟩
    have hqpos : 0 < q := hqprime.pos
    have hcop2q : IsCoprime (((2 : ℕ)) : ℤ) (((q : ℕ)) : ℤ) := ⟨-tq, 1, by omega⟩
    have hdivs : ∀ p : ℕ, p.Prime → p ∣ 2 * q → p % 4 ≠ 3 := by
      intro p hpprime hpk
      have h2 := hpprime.two_le
      rcases (Nat.Prime.dvd_mul hpprime).mp hpk with h | h
      · rcases (Nat.dvd_prime Nat.prime_two).mp h with h1 | h2'
        · omega
        · rw [h2']
          decide
      · rcases (Nat.dvd_prime hqprime).mp h with h1 | h2'
        · omega
        · rw [h2']
          omega
    by_cases hbodd : Odd b₀
    · have h2dvd : (2 : ℤ) ∣ b₀ ^ 2 + (m : ℤ) := by
        have hsq_odd : Odd (b₀ ^ 2) := by
          rw [pow_two]
          exact hbodd.mul hbodd
        have heven2 : Even (b₀ ^ 2 + (m : ℤ)) := hsq_odd.add_odd hmoddZ
        obtain ⟨r, hr⟩ := heven2
        exact ⟨r, by omega⟩
      have h2q : (((2 * q : ℕ)) : ℤ) ∣ b₀ ^ 2 + (m : ℤ) := by
        have h := hcop2q.mul_dvd h2dvd hb0
        have e : (((2 * q : ℕ)) : ℤ) = ((2 : ℕ) : ℤ) * (((q : ℕ)) : ℤ) := by simp
        rw [e]
        exact h
      exact ⟨2 * q, mul_pos (by norm_num) hqprime.pos, b₀, hdivm, h2q, hdivs⟩
    · have heven : Even b₀ := Int.not_odd_iff_even.mp hbodd
      have hbodd' : Odd (b₀ + ((q : ℕ) : ℤ)) := heven.add_odd hqoddZ
      have hqb : (q : ℤ) ∣ (b₀ + ((q : ℕ) : ℤ)) ^ 2 + (m : ℤ) := by
        have e : (b₀ + ((q : ℕ) : ℤ)) ^ 2 + (m : ℤ)
            = (b₀ ^ 2 + (m : ℤ)) + (q : ℤ) * (2 * b₀ + (q : ℤ)) := by ring
        rw [e]
        exact dvd_add hb0 (dvd_mul_right _ _)
      have h2dvd : (2 : ℤ) ∣ (b₀ + ((q : ℕ) : ℤ)) ^ 2 + (m : ℤ) := by
        have hsq_odd : Odd ((b₀ + ((q : ℕ) : ℤ)) ^ 2) := by
          rw [pow_two]
          exact hbodd'.mul hbodd'
        have heven2 : Even ((b₀ + ((q : ℕ) : ℤ)) ^ 2 + (m : ℤ)) :=
          hsq_odd.add_odd hmoddZ
        obtain ⟨r, hr⟩ := heven2
        exact ⟨r, by omega⟩
      have h2q : (((2 * q : ℕ)) : ℤ) ∣ (b₀ + ((q : ℕ) : ℤ)) ^ 2 + (m : ℤ) := by
        have h := hcop2q.mul_dvd h2dvd hqb
        have e : (((2 * q : ℕ)) : ℤ) = ((2 : ℕ) : ℤ) * (((q : ℕ)) : ℤ) := by simp
        rw [e]
        exact h
      exact ⟨2 * q, mul_pos (by norm_num) hqprime.pos, b₀ + ((q : ℕ) : ℤ), hdivm, h2q, hdivs⟩

/-- Squarefree case: every squarefree `m` with `m % 8 ≠ 7` is a sum of three
natural squares. -/
private theorem exists_three_sq_of_squarefree_of_mod_eight_ne_seven {m : ℕ}
    (hm : Squarefree m) (h7 : m % 8 ≠ 7) :
    ∃ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = m := by
  have hmpos : 0 < m := Nat.pos_of_ne_zero hm.ne_zero
  have h4 : ¬ 4 ∣ m := by
    intro hdvd
    have h22 : 2 * 2 ∣ m := by
      have h44 : (4 : ℕ) = 2 * 2 := rfl
      rwa [h44] at hdvd
    exact (Nat.squarefree_iff_prime_squarefree.mp hm) 2 Nat.prime_two h22
  have hmod : m % 8 = 1 ∨ m % 8 = 2 ∨ m % 8 = 3 ∨ m % 8 = 5 ∨ m % 8 = 6 := by
    have h8 : m % 8 < 8 := Nat.mod_lt _ (by norm_num)
    have h0 : m % 8 ≠ 0 := by
      intro h0
      apply h4
      have hdvd8 : 8 ∣ m := Nat.dvd_of_mod_eq_zero h0
      omega
    have h44 : m % 8 ≠ 4 := by
      intro h44
      apply h4
      have hdiv := Nat.div_add_mod m 8
      omega
    omega
  obtain ⟨k, hk, b, hmk, hb, hk4⟩ := ankeny_exists_aux_modulus hmpos hmod
  exact ankeny_exists_three_sq_of_aux hm hk hmk hb hk4

/-- An odd natural is `1`, `3`, `5`, or `7` mod `8`. -/
private theorem odd_mod_eight {c : ℕ} (h : Odd c) :
    c % 8 = 1 ∨ c % 8 = 3 ∨ c % 8 = 5 ∨ c % 8 = 7 := by
  obtain ⟨t, ht⟩ := h
  omega

/-- Legendre's three-square theorem: a natural number `n` is a sum of three
    squares provided it is not of the form `4 ^ a * (8 * b + 7)`.
    Source: Soufiane Mezroui, Abdelmalek Azizi, and M'hammed Ziane,
    "On a Conjecture of Farhi", Journal of Integer Sequences 17 (2014),
    source TeX lines 122-127,
    https://cs.uwaterloo.ca/journals/JIS/VOL17/Mezroui/soufiane4.tex
    (full source SHA-256
    `e3121b115a35156b3aae46f175bfb165ab45588165b59569ce5d9061c52c104f`,
    normalized theorem-span SHA-256
    `fd5d4315a995eda1995848786e22b3563ea1dd2080f3a1598e907d36082a6180`).

    Proves `Wanted` entry `exists_three_squares_of_not_four_pow_mul_eight_mul_add_seven`. -/
theorem exists_three_squares_of_not_four_pow_mul_eight_mul_add_seven
    (n : Nat)
    (h : ¬ ∃ a b : Nat, n = 4 ^ a * (8 * b + 7)) :
    ∃ x y z : Nat, x ^ 2 + y ^ 2 + z ^ 2 = n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, 0, 0, by simp⟩
  obtain ⟨e, n', hn4, hn_eq⟩ :=
    Nat.exists_eq_pow_mul_and_not_dvd hn.ne' 4 (by norm_num)
  have hn'pos : 0 < n' := Nat.pos_of_ne_zero fun h0 => hn.ne' (by rw [hn_eq, h0, mul_zero])
  obtain ⟨m, c, hmpos, hc, hcm, hmsq⟩ := Nat.sq_mul_squarefree_of_pos hn'pos
  have hcodd : Odd c := by
    by_contra hcon
    rw [Nat.not_odd_iff_even] at hcon
    obtain ⟨t, ht⟩ := hcon
    apply hn4
    have h4c : 4 ∣ c ^ 2 := ⟨t * t, by rw [ht]; ring⟩
    have hc2n : c ^ 2 ∣ n' := ⟨m, hcm.symm⟩
    exact dvd_trans h4c hc2n
  have hc2 : c ^ 2 % 8 = 1 := by
    have hodd8 := odd_mod_eight hcodd
    rw [Nat.pow_mod]
    rcases hodd8 with h | h | h | h <;> rw [h]
  have hnm : n' % 8 = m % 8 := by
    have e : (c ^ 2 * m) % 8 = m % 8 := by
      rw [Nat.mul_mod, hc2, Nat.one_mul]
      omega
    rwa [hcm] at e
  have hm7 : m % 8 ≠ 7 := by
    intro hm7
    apply h
    have hnm7 : n' % 8 = 7 := hnm.trans hm7
    have hn'' : n' = 8 * (n' / 8) + 7 := by omega
    refine ⟨e, n' / 8, ?_⟩
    rw [hn_eq, ← hn'']
  obtain ⟨x, y, z, hxyz⟩ :=
    exists_three_sq_of_squarefree_of_mod_eight_ne_seven hmsq hm7
  have h4e : (4 : ℕ) ^ e = (2 ^ e) ^ 2 := by
    have g1 : (4 : ℕ) ^ e = 2 ^ (2 * e) := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
    have g2 : (2 ^ e) ^ 2 = 2 ^ (e * 2) := by
      rw [← pow_mul]
    rw [g1, g2, mul_comm e 2]
  have hfin : (2 ^ e * c * x) ^ 2 + (2 ^ e * c * y) ^ 2 + (2 ^ e * c * z) ^ 2
      = 4 ^ e * n' := by
    rw [← hcm, ← hxyz, h4e]
    ring
  refine ⟨2 ^ e * c * x, 2 ^ e * c * y, 2 ^ e * c * z, ?_⟩
  rw [hn_eq]
  exact hfin

end Nat

section ModQuaternionLift

open Finset BigOperators

namespace E940.QuaternionLift

/-!
### Hurwitz Quaternions and the Elementary Lift `r₃(d * s²) ≥ r₃(d) * φ(s)`
-/

structure HQ where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  par : (a - b) % 2 = 0 ∧ (a - c) % 2 = 0 ∧ (a - d) % 2 = 0

namespace HQ

lemma ext {p q : HQ} (ha : p.a = q.a) (hb : p.b = q.b) (hc : p.c = q.c) (hd : p.d = q.d) :
    p = q := by
  cases p; cases q; dsimp at ha hb hc hd; subst ha hb hc hd; rfl

instance : DecidableEq HQ := fun p q =>
  if h : p.a = q.a ∧ p.b = q.b ∧ p.c = q.c ∧ p.d = q.d then
    isTrue (HQ.ext h.1 h.2.1 h.2.2.1 h.2.2.2)
  else
    isFalse fun heq => h ⟨congrArg HQ.a heq, congrArg HQ.b heq, congrArg HQ.c heq, congrArg HQ.d heq⟩

lemma mul_par_aux (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℤ)
    (h₁ : (a₁ - b₁) % 2 = 0 ∧ (a₁ - c₁) % 2 = 0 ∧ (a₁ - d₁) % 2 = 0)
    (h₂ : (a₂ - b₂) % 2 = 0 ∧ (a₂ - c₂) % 2 = 0 ∧ (a₂ - d₂) % 2 = 0) :
    let x := (a₁ * a₂ - b₁ * b₂ - c₁ * c₂ - d₁ * d₂) / 2
    let y := (a₁ * b₂ + b₁ * a₂ + c₁ * d₂ - d₁ * c₂) / 2
    let z := (a₁ * c₂ - b₁ * d₂ + c₁ * a₂ + d₁ * b₂) / 2
    let w := (a₁ * d₂ + b₁ * c₂ - c₁ * b₂ + d₁ * a₂) / 2
    2 * x = a₁ * a₂ - b₁ * b₂ - c₁ * c₂ - d₁ * d₂ ∧
    2 * y = a₁ * b₂ + b₁ * a₂ + c₁ * d₂ - d₁ * c₂ ∧
    2 * z = a₁ * c₂ - b₁ * d₂ + c₁ * a₂ + d₁ * b₂ ∧
    2 * w = a₁ * d₂ + b₁ * c₂ - c₁ * b₂ + d₁ * a₂ ∧
    (x - y) % 2 = 0 ∧ (x - z) % 2 = 0 ∧ (x - w) % 2 = 0 := by
  set r₁ := (b₁ - a₁) / 2
  set r₂ := (c₁ - a₁) / 2
  set r₃ := (d₁ - a₁) / 2
  set s₁ := (b₂ - a₂) / 2
  set s₂ := (c₂ - a₂) / 2
  set s₃ := (d₂ - a₂) / 2
  have hb₁ : b₁ = a₁ + 2 * r₁ := by omega
  have hc₁ : c₁ = a₁ + 2 * r₂ := by omega
  have hd₁ : d₁ = a₁ + 2 * r₃ := by omega
  have hb₂ : b₂ = a₂ + 2 * s₁ := by omega
  have hc₂ : c₂ = a₂ + 2 * s₂ := by omega
  have hd₂ : d₂ = a₂ + 2 * s₃ := by omega
  have e1 : a₁ * a₂ - b₁ * b₂ - c₁ * c₂ - d₁ * d₂ =
      2 * (-(a₁ * a₂) - a₁ * (s₁ + s₂ + s₃) - a₂ * (r₁ + r₂ + r₃) - 2 * (r₁ * s₁ + r₂ * s₂ + r₃ * s₃)) := by
    rw [hb₁, hc₁, hd₁, hb₂, hc₂, hd₂]; ring
  have e2 : a₁ * b₂ + b₁ * a₂ + c₁ * d₂ - d₁ * c₂ =
      2 * (a₁ * a₂ + a₁ * (s₁ + s₃ - s₂) + a₂ * (r₁ + r₂ - r₃) + 2 * (r₂ * s₃ - r₃ * s₂)) := by
    rw [hb₁, hc₁, hd₁, hb₂, hc₂, hd₂]; ring
  have e3 : a₁ * c₂ - b₁ * d₂ + c₁ * a₂ + d₁ * b₂ =
      2 * (a₁ * a₂ + a₁ * (s₂ + s₁ - s₃) + a₂ * (r₂ + r₃ - r₁) + 2 * (r₃ * s₁ - r₁ * s₃)) := by
    rw [hb₁, hc₁, hd₁, hb₂, hc₂, hd₂]; ring
  have e4 : a₁ * d₂ + b₁ * c₂ - c₁ * b₂ + d₁ * a₂ =
      2 * (a₁ * a₂ + a₁ * (s₃ + s₂ - s₁) + a₂ * (r₃ + r₁ - r₂) + 2 * (r₁ * s₂ - r₂ * s₁)) := by
    rw [hb₁, hc₁, hd₁, hb₂, hc₂, hd₂]; ring
  dsimp only
  rw [e1, e2, e3, e4]
  refine ⟨by omega, by omega, by omega, by omega, ?_, ?_, ?_⟩
  · rw [Int.mul_ediv_cancel_left _ (by decide), Int.mul_ediv_cancel_left _ (by decide)]
    have hsub : -(a₁ * a₂) - a₁ * (s₁ + s₂ + s₃) - a₂ * (r₁ + r₂ + r₃) - 2 * (r₁ * s₁ + r₂ * s₂ + r₃ * s₃) -
        (a₁ * a₂ + a₁ * (s₁ + s₃ - s₂) + a₂ * (r₁ + r₂ - r₃) + 2 * (r₂ * s₃ - r₃ * s₂)) =
        2 * (-(a₁ * a₂) - a₁ * (s₁ + s₃) - a₂ * (r₁ + r₂) - (r₁ * s₁ + r₂ * s₂ + r₃ * s₃ + r₂ * s₃ - r₃ * s₂)) := by ring
    rw [hsub]; omega
  · rw [Int.mul_ediv_cancel_left _ (by decide), Int.mul_ediv_cancel_left _ (by decide)]
    have hsub : -(a₁ * a₂) - a₁ * (s₁ + s₂ + s₃) - a₂ * (r₁ + r₂ + r₃) - 2 * (r₁ * s₁ + r₂ * s₂ + r₃ * s₃) -
        (a₁ * a₂ + a₁ * (s₂ + s₁ - s₃) + a₂ * (r₂ + r₃ - r₁) + 2 * (r₃ * s₁ - r₁ * s₃)) =
        2 * (-(a₁ * a₂) - a₁ * (s₁ + s₂) - a₂ * (r₂ + r₃) - (r₁ * s₁ + r₂ * s₂ + r₃ * s₃ + r₃ * s₁ - r₁ * s₃)) := by ring
    rw [hsub]; omega
  · rw [Int.mul_ediv_cancel_left _ (by decide), Int.mul_ediv_cancel_left _ (by decide)]
    have hsub : -(a₁ * a₂) - a₁ * (s₁ + s₂ + s₃) - a₂ * (r₁ + r₂ + r₃) - 2 * (r₁ * s₁ + r₂ * s₂ + r₃ * s₃) -
        (a₁ * a₂ + a₁ * (s₃ + s₂ - s₁) + a₂ * (r₃ + r₁ - r₂) + 2 * (r₁ * s₂ - r₂ * s₁)) =
        2 * (-(a₁ * a₂) - a₁ * (s₂ + s₃) - a₂ * (r₁ + r₃) - (r₁ * s₁ + r₂ * s₂ + r₃ * s₃ + r₁ * s₂ - r₂ * s₁)) := by ring
    rw [hsub]; omega

def zero : HQ := ⟨0, 0, 0, 0, by omega⟩
def one : HQ := ⟨2, 0, 0, 0, by omega⟩
def neg (q : HQ) : HQ := ⟨-q.a, -q.b, -q.c, -q.d, by have := q.par; omega⟩
def add (p q : HQ) : HQ := ⟨p.a + q.a, p.b + q.b, p.c + q.c, p.d + q.d, by have := p.par; have := q.par; omega⟩
def sub (p q : HQ) : HQ := ⟨p.a - q.a, p.b - q.b, p.c - q.c, p.d - q.d, by have := p.par; have := q.par; omega⟩
def mul (p q : HQ) : HQ :=
  ⟨(p.a * q.a - p.b * q.b - p.c * q.c - p.d * q.d) / 2,
   (p.a * q.b + p.b * q.a + p.c * q.d - p.d * q.c) / 2,
   (p.a * q.c - p.b * q.d + p.c * q.a + p.d * q.b) / 2,
   (p.a * q.d + p.b * q.c - p.c * q.b + p.d * q.a) / 2,
   let h := mul_par_aux p.a p.b p.c p.d q.a q.b q.c q.d p.par q.par
   ⟨h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩⟩
def conj (q : HQ) : HQ := ⟨q.a, -q.b, -q.c, -q.d, by have := q.par; omega⟩
def ofInt (n : ℤ) : HQ := ⟨2 * n, 0, 0, 0, by omega⟩
def ofVec (x y z : ℤ) : HQ := ⟨0, 2 * x, 2 * y, 2 * z, by omega⟩

instance : Zero HQ := ⟨zero⟩
instance : One HQ := ⟨one⟩
instance : Neg HQ := ⟨neg⟩
instance : Add HQ := ⟨add⟩
instance : Sub HQ := ⟨sub⟩
instance : Mul HQ := ⟨mul⟩

@[simp] lemma zero_a : (0 : HQ).a = 0 := rfl
@[simp] lemma zero_b : (0 : HQ).b = 0 := rfl
@[simp] lemma zero_c : (0 : HQ).c = 0 := rfl
@[simp] lemma zero_d : (0 : HQ).d = 0 := rfl
@[simp] lemma one_a : (1 : HQ).a = 2 := rfl
@[simp] lemma one_b : (1 : HQ).b = 0 := rfl
@[simp] lemma one_c : (1 : HQ).c = 0 := rfl
@[simp] lemma one_d : (1 : HQ).d = 0 := rfl
@[simp] lemma add_a (p q : HQ) : (p + q).a = p.a + q.a := rfl
@[simp] lemma add_b (p q : HQ) : (p + q).b = p.b + q.b := rfl
@[simp] lemma add_c (p q : HQ) : (p + q).c = p.c + q.c := rfl
@[simp] lemma add_d (p q : HQ) : (p + q).d = p.d + q.d := rfl
@[simp] lemma sub_a (p q : HQ) : (p - q).a = p.a - q.a := rfl
@[simp] lemma sub_b (p q : HQ) : (p - q).b = p.b - q.b := rfl
@[simp] lemma sub_c (p q : HQ) : (p - q).c = p.c - q.c := rfl
@[simp] lemma sub_d (p q : HQ) : (p - q).d = p.d - q.d := rfl
@[simp] lemma neg_a (q : HQ) : (-q).a = -q.a := rfl
@[simp] lemma neg_b (q : HQ) : (-q).b = -q.b := rfl
@[simp] lemma neg_c (q : HQ) : (-q).c = -q.c := rfl
@[simp] lemma neg_d (q : HQ) : (-q).d = -q.d := rfl
@[simp] lemma conj_a (q : HQ) : (conj q).a = q.a := rfl
@[simp] lemma conj_b (q : HQ) : (conj q).b = -q.b := rfl
@[simp] lemma conj_c (q : HQ) : (conj q).c = -q.c := rfl
@[simp] lemma conj_d (q : HQ) : (conj q).d = -q.d := rfl
@[simp] lemma ofInt_a (n : ℤ) : (ofInt n).a = 2 * n := rfl
@[simp] lemma ofInt_b (n : ℤ) : (ofInt n).b = 0 := rfl
@[simp] lemma ofInt_c (n : ℤ) : (ofInt n).c = 0 := rfl
@[simp] lemma ofInt_d (n : ℤ) : (ofInt n).d = 0 := rfl

lemma two_mul_a (p q : HQ) : 2 * (p * q).a = p.a * q.a - p.b * q.b - p.c * q.c - p.d * q.d :=
  (mul_par_aux p.a p.b p.c p.d q.a q.b q.c q.d p.par q.par).1
lemma two_mul_b (p q : HQ) : 2 * (p * q).b = p.a * q.b + p.b * q.a + p.c * q.d - p.d * q.c :=
  (mul_par_aux p.a p.b p.c p.d q.a q.b q.c q.d p.par q.par).2.1
lemma two_mul_c (p q : HQ) : 2 * (p * q).c = p.a * q.c - p.b * q.d + p.c * q.a + p.d * q.b :=
  (mul_par_aux p.a p.b p.c p.d q.a q.b q.c q.d p.par q.par).2.2.1
lemma two_mul_d (p q : HQ) : 2 * (p * q).d = p.a * q.d + p.b * q.c - p.c * q.b + p.d * q.a :=
  (mul_par_aux p.a p.b p.c p.d q.a q.b q.c q.d p.par q.par).2.2.2.1

lemma mul_assoc' (p q r : HQ) : (p * q) * r = p * (q * r) := by
  apply HQ.ext
  · linarith [show 4 * ((p * q) * r).a = 4 * (p * (q * r)).a by
      linear_combination 2 * (two_mul_a (p * q) r) - 2 * (two_mul_a p (q * r))
        + r.a * two_mul_a p q - r.b * two_mul_b p q - r.c * two_mul_c p q - r.d * two_mul_d p q
        - p.a * two_mul_a q r + p.b * two_mul_b q r + p.c * two_mul_c q r + p.d * two_mul_d q r]
  · linarith [show 4 * ((p * q) * r).b = 4 * (p * (q * r)).b by
      linear_combination 2 * (two_mul_b (p * q) r) - 2 * (two_mul_b p (q * r))
        + r.b * two_mul_a p q + r.a * two_mul_b p q + r.d * two_mul_c p q - r.c * two_mul_d p q
        - p.a * two_mul_b q r - p.b * two_mul_a q r - p.c * two_mul_d q r + p.d * two_mul_c q r]
  · linarith [show 4 * ((p * q) * r).c = 4 * (p * (q * r)).c by
      linear_combination 2 * (two_mul_c (p * q) r) - 2 * (two_mul_c p (q * r))
        + r.c * two_mul_a p q - r.d * two_mul_b p q + r.a * two_mul_c p q + r.b * two_mul_d p q
        - p.a * two_mul_c q r + p.b * two_mul_d q r - p.c * two_mul_a q r - p.d * two_mul_b q r]
  · linarith [show 4 * ((p * q) * r).d = 4 * (p * (q * r)).d by
      linear_combination 2 * (two_mul_d (p * q) r) - 2 * (two_mul_d p (q * r))
        + r.d * two_mul_a p q + r.c * two_mul_b p q - r.b * two_mul_c p q + r.a * two_mul_d p q
        - p.a * two_mul_d q r - p.b * two_mul_c q r + p.c * two_mul_b q r - p.d * two_mul_a q r]

instance : Ring HQ where
  add_assoc p q r := by apply HQ.ext <;> simp [add_assoc]
  zero_add q := by apply HQ.ext <;> simp
  add_zero q := by apply HQ.ext <;> simp
  nsmul := nsmulRec
  add_comm p q := by apply HQ.ext <;> simp [add_comm]
  zsmul := zsmulRec
  neg_add_cancel q := by apply HQ.ext <;> simp
  sub_eq_add_neg p q := by apply HQ.ext <;> simp [sub_eq_add_neg]
  mul_assoc := mul_assoc'
  one_mul q := by
    apply HQ.ext
    · have h := two_mul_a 1 q; simp at h; linarith
    · have h := two_mul_b 1 q; simp at h; linarith
    · have h := two_mul_c 1 q; simp at h; linarith
    · have h := two_mul_d 1 q; simp at h; linarith
  mul_one q := by
    apply HQ.ext
    · have h := two_mul_a q 1; simp at h; linarith
    · have h := two_mul_b q 1; simp at h; linarith
    · have h := two_mul_c q 1; simp at h; linarith
    · have h := two_mul_d q 1; simp at h; linarith
  left_distrib p q r := by
    apply HQ.ext
    · have h1 := two_mul_a p (q + r); have h2 := two_mul_a p q; have h3 := two_mul_a p r; simp at h1 ⊢; linarith
    · have h1 := two_mul_b p (q + r); have h2 := two_mul_b p q; have h3 := two_mul_b p r; simp at h1 ⊢; linarith
    · have h1 := two_mul_c p (q + r); have h2 := two_mul_c p q; have h3 := two_mul_c p r; simp at h1 ⊢; linarith
    · have h1 := two_mul_d p (q + r); have h2 := two_mul_d p q; have h3 := two_mul_d p r; simp at h1 ⊢; linarith
  right_distrib p q r := by
    apply HQ.ext
    · have h1 := two_mul_a (p + q) r; have h2 := two_mul_a p r; have h3 := two_mul_a q r; simp at h1 ⊢; linarith
    · have h1 := two_mul_b (p + q) r; have h2 := two_mul_b p r; have h3 := two_mul_b q r; simp at h1 ⊢; linarith
    · have h1 := two_mul_c (p + q) r; have h2 := two_mul_c p r; have h3 := two_mul_c q r; simp at h1 ⊢; linarith
    · have h1 := two_mul_d (p + q) r; have h2 := two_mul_d p r; have h3 := two_mul_d q r; simp at h1 ⊢; linarith
  zero_mul q := by
    apply HQ.ext
    · have h := two_mul_a 0 q; simp at h ⊢; linarith
    · have h := two_mul_b 0 q; simp at h ⊢; linarith
    · have h := two_mul_c 0 q; simp at h ⊢; linarith
    · have h := two_mul_d 0 q; simp at h ⊢; linarith
  mul_zero q := by
    apply HQ.ext
    · have h := two_mul_a q 0; simp at h ⊢; linarith
    · have h := two_mul_b q 0; simp at h ⊢; linarith
    · have h := two_mul_c q 0; simp at h ⊢; linarith
    · have h := two_mul_d q 0; simp at h ⊢; linarith

/-- Norm as an integer `N(q) = (a² + b² + c² + d²) / 4`. -/
def normZ (q : HQ) : ℤ := (q.a ^ 2 + q.b ^ 2 + q.c ^ 2 + q.d ^ 2) / 4

def norm (q : HQ) : ℕ := (normZ q).toNat

lemma four_mul_normZ (q : HQ) : 4 * normZ q = q.a ^ 2 + q.b ^ 2 + q.c ^ 2 + q.d ^ 2 := by
  have h := q.par
  dsimp only [normZ]
  have hdiv : (4 : ℤ) ∣ q.a ^ 2 + q.b ^ 2 + q.c ^ 2 + q.d ^ 2 := by
    refine ⟨q.a ^ 2 + q.a * ((q.b - q.a) / 2 + (q.c - q.a) / 2 + (q.d - q.a) / 2) +
      ((q.b - q.a) / 2) ^ 2 + ((q.c - q.a) / 2) ^ 2 + ((q.d - q.a) / 2) ^ 2, ?_⟩
    have hb : q.b = q.a + 2 * ((q.b - q.a) / 2) := by omega
    have hc : q.c = q.a + 2 * ((q.c - q.a) / 2) := by omega
    have hd : q.d = q.a + 2 * ((q.d - q.a) / 2) := by omega
    conv_lhs => rw [hb, hc, hd]
    ring
  exact Int.mul_ediv_cancel' hdiv

lemma normZ_nonneg (q : HQ) : 0 ≤ normZ q := by
  have h := four_mul_normZ q
  nlinarith [sq_nonneg q.a, sq_nonneg q.b, sq_nonneg q.c, sq_nonneg q.d]

lemma norm_coe (q : HQ) : (norm q : ℤ) = normZ q :=
  Int.toNat_of_nonneg (normZ_nonneg q)

lemma four_mul_norm (q : HQ) : 4 * (norm q : ℤ) = q.a ^ 2 + q.b ^ 2 + q.c ^ 2 + q.d ^ 2 := by
  rw [norm_coe, four_mul_normZ]

lemma norm_eq_zero_iff (q : HQ) : norm q = 0 ↔ q = 0 := by
  constructor
  · intro h
    have h4 := four_mul_norm q
    rw [h] at h4
    simp only [Nat.cast_zero, mul_zero] at h4
    apply HQ.ext <;> simp <;> nlinarith [sq_nonneg q.a, sq_nonneg q.b, sq_nonneg q.c, sq_nonneg q.d]
  · rintro rfl; simp [norm, normZ]

lemma norm_mul (p q : HQ) : norm (p * q) = norm p * norm q := by
  suffices h : 16 * (norm (p * q) : ℤ) = 16 * ((norm p * norm q : ℕ) : ℤ) by
    exact_mod_cast (mul_left_cancel₀ (by decide : (16 : ℤ) ≠ 0) h)
  push_cast
  have h1 := four_mul_norm (p * q)
  have h2 := four_mul_norm p
  have h3 := four_mul_norm q
  have ha := two_mul_a p q
  have hb := two_mul_b p q
  have hc := two_mul_c p q
  have hd := two_mul_d p q
  linear_combination 4 * h1 - 4 * (norm q : ℤ) * h2 - (p.a ^ 2 + p.b ^ 2 + p.c ^ 2 + p.d ^ 2) * h3
    + (2 * (p * q).a + (p.a * q.a - p.b * q.b - p.c * q.c - p.d * q.d)) * ha
    + (2 * (p * q).b + (p.a * q.b + p.b * q.a + p.c * q.d - p.d * q.c)) * hb
    + (2 * (p * q).c + (p.a * q.c - p.b * q.d + p.c * q.a + p.d * q.b)) * hc
    + (2 * (p * q).d + (p.a * q.d + p.b * q.c - p.c * q.b + p.d * q.a)) * hd

lemma conj_conj (q : HQ) : conj (conj q) = q := by apply HQ.ext <;> simp

lemma conj_mul (p q : HQ) : conj (p * q) = conj q * conj p := by
  apply HQ.ext
  · have h1 := two_mul_a p q; have h2 := two_mul_a (conj q) (conj p); simp at h2 ⊢; linarith
  · have h1 := two_mul_b p q; have h2 := two_mul_b (conj q) (conj p); simp at h2 ⊢; linarith
  · have h1 := two_mul_c p q; have h2 := two_mul_c (conj q) (conj p); simp at h2 ⊢; linarith
  · have h1 := two_mul_d p q; have h2 := two_mul_d (conj q) (conj p); simp at h2 ⊢; linarith

lemma conj_add (p q : HQ) : conj (p + q) = conj p + conj q := by apply HQ.ext <;> simp [add_comm]

lemma norm_conj (q : HQ) : norm (conj q) = norm q := by
  suffices h : 4 * (norm (conj q) : ℤ) = 4 * (norm q : ℤ) by
    exact_mod_cast (mul_left_cancel₀ (by decide : (4 : ℤ) ≠ 0) h)
  rw [four_mul_norm, four_mul_norm]; simp

lemma ofInt_mul (n : ℤ) (q : HQ) : ofInt n * q = ⟨n * q.a, n * q.b, n * q.c, n * q.d, by
    have := q.par
    have h1 : n * q.a - n * q.b = n * (q.a - q.b) := by ring
    have h2 : n * q.a - n * q.c = n * (q.a - q.c) := by ring
    have h3 : n * q.a - n * q.d = n * (q.a - q.d) := by ring
    rw [h1, h2, h3]; simp [Int.mul_emod, this]⟩ := by
  apply HQ.ext
  · have h := two_mul_a (ofInt n) q; simp at h ⊢; linarith
  · have h := two_mul_b (ofInt n) q; simp at h ⊢; linarith
  · have h := two_mul_c (ofInt n) q; simp at h ⊢; linarith
  · have h := two_mul_d (ofInt n) q; simp at h ⊢; linarith

lemma mul_ofInt (q : HQ) (n : ℤ) : q * ofInt n = ofInt n * q := by
  apply HQ.ext
  · have h1 := two_mul_a q (ofInt n); have h2 := two_mul_a (ofInt n) q; simp at h1 h2; linarith
  · have h1 := two_mul_b q (ofInt n); have h2 := two_mul_b (ofInt n) q; simp at h1 h2; linarith
  · have h1 := two_mul_c q (ofInt n); have h2 := two_mul_c (ofInt n) q; simp at h1 h2; linarith
  · have h1 := two_mul_d q (ofInt n); have h2 := two_mul_d (ofInt n) q; simp at h1 h2; linarith

lemma conj_mul_self (q : HQ) : conj q * q = ofInt (norm q : ℤ) := by
  apply HQ.ext
  · have h1 := two_mul_a (conj q) q; have h2 := four_mul_norm q; simp at h1 ⊢; linarith
  · have h1 := two_mul_b (conj q) q; simp at h1 ⊢; linarith
  · have h1 := two_mul_c (conj q) q; simp at h1 ⊢; linarith
  · have h1 := two_mul_d (conj q) q; simp at h1 ⊢; linarith

lemma mul_conj_self (q : HQ) : q * conj q = ofInt (norm q : ℤ) := by
  have := conj_mul_self (conj q)
  rw [conj_conj, norm_conj] at this
  exact this

lemma norm_ofInt (n : ℕ) : norm (ofInt (n : ℤ)) = n ^ 2 := by
  suffices h : 4 * (norm (ofInt (n : ℤ)) : ℤ) = 4 * ((n ^ 2 : ℕ) : ℤ) by
    exact_mod_cast (mul_left_cancel₀ (by decide : (4 : ℤ) ≠ 0) h)
  rw [four_mul_norm]; simp; ring

lemma norm_ofVec (x y z : ℤ) : (norm (ofVec x y z) : ℤ) = x ^ 2 + y ^ 2 + z ^ 2 := by
  have h := four_mul_norm (ofVec x y z)
  have ha : (ofVec x y z).a = 0 := rfl
  have hb : (ofVec x y z).b = 2 * x := rfl
  have hc : (ofVec x y z).c = 2 * y := rfl
  have hd : (ofVec x y z).d = 2 * z := rfl
  rw [ha, hb, hc, hd] at h
  linarith

lemma ofInt_one : ofInt 1 = 1 := by apply HQ.ext <;> simp

lemma norm_one : norm (1 : HQ) = 1 := by
  rw [← ofInt_one]
  simpa using norm_ofInt 1

lemma conj_ofInt (n : ℤ) : conj (ofInt n) = ofInt n := by apply HQ.ext <;> simp

lemma conj_zero : conj 0 = 0 := by apply HQ.ext <;> simp

lemma ofInt_mul_ofInt (m n : ℤ) : ofInt m * ofInt n = ofInt (m * n) := by
  rw [ofInt_mul]; apply HQ.ext <;> simp; ring

lemma mul_left_cancel_of_ne_zero {a b c : HQ} (ha : a ≠ 0) (h : a * b = a * c) : b = c := by
  have h1 : conj a * (a * b) = conj a * (a * c) := congrArg (conj a * ·) h
  rw [← mul_assoc, ← mul_assoc, conj_mul_self, ofInt_mul, ofInt_mul] at h1
  have hna : (norm a : ℤ) ≠ 0 := by
    intro hz
    exact ha ((norm_eq_zero_iff a).mp (by exact_mod_cast hz))
  apply HQ.ext
  · exact mul_left_cancel₀ hna (congrArg HQ.a h1)
  · exact mul_left_cancel₀ hna (congrArg HQ.b h1)
  · exact mul_left_cancel₀ hna (congrArg HQ.c h1)
  · exact mul_left_cancel₀ hna (congrArg HQ.d h1)

lemma mul_right_cancel_of_ne_zero {a b c : HQ} (ha : a ≠ 0) (h : b * a = c * a) : b = c := by
  have h1 : (b * a) * conj a = (c * a) * conj a := congrArg (· * conj a) h
  rw [mul_assoc, mul_assoc, mul_conj_self, mul_ofInt, mul_ofInt, ofInt_mul, ofInt_mul] at h1
  have hna : (norm a : ℤ) ≠ 0 := by
    intro hz
    exact ha ((norm_eq_zero_iff a).mp (by exact_mod_cast hz))
  apply HQ.ext
  · exact mul_left_cancel₀ hna (congrArg HQ.a h1)
  · exact mul_left_cancel₀ hna (congrArg HQ.b h1)
  · exact mul_left_cancel₀ hna (congrArg HQ.c h1)
  · exact mul_left_cancel₀ hna (congrArg HQ.d h1)

/-- Conjugating a pure integer vector `ofVec x y z` by any Hurwitz quaternion `q`
produces another pure integer vector `ofVec x' y' z'`. -/
lemma conj_ofVec_is_ofVec (q : HQ) (x y z : ℤ) :
    ∃ x' y' z' : ℤ, q * ofVec x y z * conj q = ofVec x' y' z' := by
  set w := q * ofVec x y z * conj q
  have hre : w.a = 0 := by
    have hc : conj w = -w := by
      dsimp only [w]
      rw [conj_mul, conj_mul, conj_conj]
      have hv : conj (ofVec x y z) = -(ofVec x y z) := by apply HQ.ext <;> simp [ofVec]
      rw [hv]
      simp [mul_assoc]
    have ha := congrArg HQ.a hc
    simp at ha
    omega
  have hpar := w.par
  rw [hre] at hpar
  refine ⟨w.b / 2, w.c / 2, w.d / 2, ?_⟩
  apply HQ.ext <;> simp only [ofVec] <;> omega

private lemma nearest_two_mul (u m : ℤ) (hm : 0 < m) :
    ∃ k : ℤ, -m ≤ u - 2 * m * k ∧ u - 2 * m * k ≤ m := by
  set k := (u + m) / (2 * m)
  have h1 : (2 * m) * k + (u + m) % (2 * m) = u + m := Int.mul_ediv_add_emod (u + m) (2 * m)
  have h2 : (u + m) % (2 * m) < 2 * m := Int.emod_lt_of_pos _ (by omega)
  have h3 : 0 ≤ (u + m) % (2 * m) := Int.emod_nonneg _ (by omega)
  exact ⟨k, by nlinarith, by nlinarith⟩

/-- Hurwitz right Euclidean division: `x = y * q + r` with `norm r < norm y`. -/
theorem right_euclid (x y : HQ) (hy : y ≠ 0) :
    ∃ q r : HQ, x = y * q + r ∧ norm r < norm y := by
  set m : ℤ := (norm y : ℤ)
  have hm : 0 < m := by
    have h0 : norm y ≠ 0 := fun h => hy ((norm_eq_zero_iff y).mp h)
    dsimp only [m]; exact_mod_cast Nat.pos_of_ne_zero h0
  set u := conj y * x
  obtain ⟨k₀, hk₀l, hk₀u⟩ := nearest_two_mul u.a m hm
  obtain ⟨k₁, hk₁l, hk₁u⟩ := nearest_two_mul u.b m hm
  obtain ⟨k₂, hk₂l, hk₂u⟩ := nearest_two_mul u.c m hm
  obtain ⟨k₃, hk₃l, hk₃u⟩ := nearest_two_mul u.d m hm
  by_cases hall : (u.a - 2 * m * k₀) ^ 2 + (u.b - 2 * m * k₁) ^ 2 +
      (u.c - 2 * m * k₂) ^ 2 + (u.d - 2 * m * k₃) ^ 2 < 4 * m ^ 2
  · let q : HQ := ⟨2 * k₀, 2 * k₁, 2 * k₂, 2 * k₃, by omega⟩
    refine ⟨q, x - y * q, by abel, ?_⟩
    have hmul : conj y * (x - y * q) = u - ofInt m * q := by
      rw [mul_sub, ← mul_assoc, conj_mul_self]
    have hnm : (norm (conj y * (x - y * q)) : ℤ) = m * (norm (x - y * q) : ℤ) := by
      rw [norm_mul, norm_conj]; push_cast; rfl
    have hlt : 4 * (m * (norm (x - y * q) : ℤ)) < 4 * m ^ 2 := by
      rw [← hnm, hmul, four_mul_norm, ofInt_mul]
      simp only [sub_a, sub_b, sub_c, sub_d, q]
      linarith
    have hlt' : (norm (x - y * q) : ℤ) < m := by nlinarith
    dsimp only [m] at hlt'
    exact_mod_cast hlt'
  · have hs0 : (u.a - 2 * m * k₀) ^ 2 ≤ m ^ 2 := by nlinarith
    have hs1 : (u.b - 2 * m * k₁) ^ 2 ≤ m ^ 2 := by nlinarith
    have hs2 : (u.c - 2 * m * k₂) ^ 2 ≤ m ^ 2 := by nlinarith
    have hs3 : (u.d - 2 * m * k₃) ^ 2 ≤ m ^ 2 := by nlinarith
    have he0 : (u.a - 2 * m * k₀) ^ 2 = m ^ 2 := by linarith
    have he1 : (u.b - 2 * m * k₁) ^ 2 = m ^ 2 := by linarith
    have he2 : (u.c - 2 * m * k₂) ^ 2 = m ^ 2 := by linarith
    have he3 : (u.d - 2 * m * k₃) ^ 2 = m ^ 2 := by linarith
    have hd : ∀ (t k : ℤ), (t - 2 * m * k) ^ 2 = m ^ 2 → ∃ s : ℤ, s % 2 = 1 ∧ t = m * s := by
      intro t k ht
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp ht with h | h
      · exact ⟨2 * k + 1, by omega, by linarith⟩
      · exact ⟨2 * k - 1, by omega, by linarith⟩
    obtain ⟨s₀, hs₀, hu₀⟩ := hd u.a k₀ he0
    obtain ⟨s₁, hs₁, hu₁⟩ := hd u.b k₁ he1
    obtain ⟨s₂, hs₂, hu₂⟩ := hd u.c k₂ he2
    obtain ⟨s₃, hs₃, hu₃⟩ := hd u.d k₃ he3
    let q : HQ := ⟨s₀, s₁, s₂, s₃, by omega⟩
    have huq : u = ofInt m * q := by
      rw [ofInt_mul]; apply HQ.ext <;> simp [q, hu₀, hu₁, hu₂, hu₃]
    have hxy : x = y * q := by
      apply mul_left_cancel_of_ne_zero (a := conj y)
      · intro h; exact hy (by have := congrArg conj h; simpa [conj_conj, conj_zero] using this)
      · rw [← mul_assoc, conj_mul_self, ← huq]
    refine ⟨q, 0, by simp [hxy], ?_⟩
    rw [show norm 0 = 0 from (norm_eq_zero_iff 0).mpr rfl]
    dsimp only [m] at hm
    exact_mod_cast hm

/-- Divisibility of a Hurwitz quaternion by an integer `n`. -/
def intDvd (n : ℕ) (q : HQ) : Prop :=
  ∃ q' : HQ, q = ofInt (n : ℤ) * q'

lemma intDvd_iff_coords (n : ℕ) (q : HQ) (hn : Odd n) :
    intDvd n q ↔ ((n : ℤ) ∣ q.a ∧ (n : ℤ) ∣ q.b ∧ (n : ℤ) ∣ q.c ∧ (n : ℤ) ∣ q.d) := by
  constructor
  · rintro ⟨q', hq'⟩
    rw [ofInt_mul] at hq'
    exact ⟨⟨q'.a, congrArg HQ.a hq'⟩, ⟨q'.b, congrArg HQ.b hq'⟩,
      ⟨q'.c, congrArg HQ.c hq'⟩, ⟨q'.d, congrArg HQ.d hq'⟩⟩
  · rintro ⟨⟨a', ha'⟩, ⟨b', hb'⟩, ⟨c', hc'⟩, ⟨d', hd'⟩⟩
    have hpar := q.par
    rw [ha', hb', hc', hd'] at hpar
    have hn2 : (n : ℤ) % 2 = 1 := by obtain ⟨k, rfl⟩ := hn; omega
    have hp' : (a' - b') % 2 = 0 ∧ (a' - c') % 2 = 0 ∧ (a' - d') % 2 = 0 := by
      have h1 : ((n : ℤ) * (a' - b')) % 2 = 0 := by rw [mul_sub]; exact hpar.1
      have h2 : ((n : ℤ) * (a' - c')) % 2 = 0 := by rw [mul_sub]; exact hpar.2.1
      have h3 : ((n : ℤ) * (a' - d')) % 2 = 0 := by rw [mul_sub]; exact hpar.2.2
      rw [Int.mul_emod, hn2, one_mul, Int.emod_emod] at h1 h2 h3
      exact ⟨h1, h2, h3⟩
    refine ⟨⟨a', b', c', d', hp'⟩, ?_⟩
    rw [ofInt_mul]; apply HQ.ext <;> simp [ha', hb', hc', hd']

def leftDvd (q w : HQ) : Prop := ∃ a : HQ, w = q * a

lemma right_ideal_gcd (q₁ q₂ : HQ) (h : q₁ ≠ 0 ∨ q₂ ≠ 0) :
    ∃ g x y : HQ, g = q₁ * x + q₂ * y ∧ leftDvd g q₁ ∧ leftDvd g q₂ := by
  classical
  let S : Set ℕ := {k : ℕ | 0 < k ∧ ∃ x y : HQ, norm (q₁ * x + q₂ * y) = k}
  have hSne : S.Nonempty := by
    rcases h with h₁ | h₂
    · refine ⟨norm q₁, Nat.pos_of_ne_zero (fun hz => h₁ ((norm_eq_zero_iff _).mp hz)), 1, 0, by simp⟩
    · refine ⟨norm q₂, Nat.pos_of_ne_zero (fun hz => h₂ ((norm_eq_zero_iff _).mp hz)), 0, 1, by simp⟩
  set k := Nat.find hSne
  obtain ⟨hkpos, x, y, hxy⟩ := Nat.find_spec hSne
  set g := q₁ * x + q₂ * y
  have hgne : g ≠ 0 := fun hz => by rw [hz, (norm_eq_zero_iff 0).mpr rfl] at hxy; omega
  have hdiv : ∀ z : HQ, (∃ u v : HQ, z = q₁ * u + q₂ * v) → leftDvd g z := by
    rintro z ⟨u, v, rfl⟩
    obtain ⟨t, r, htr, hrlt⟩ := right_euclid (q₁ * u + q₂ * v) g hgne
    have hr0 : r = 0 := by
      by_contra hrne
      have hrpos : 0 < norm r := Nat.pos_of_ne_zero (fun hz => hrne ((norm_eq_zero_iff _).mp hz))
      have hrmem : norm r ∈ S := by
        refine ⟨hrpos, u - x * t, v - y * t, ?_⟩
        have hreq : r = q₁ * (u - x * t) + q₂ * (v - y * t) := by
          have : r = (q₁ * u + q₂ * v) - g * t := eq_sub_of_add_eq' htr.symm
          rw [this]; dsimp only [g]; noncomm_ring
        rw [← hreq]
      exact absurd (Nat.find_min' hSne hrmem) (by omega)
    rw [hr0, add_zero] at htr
    exact ⟨t, htr⟩
  exact ⟨g, x, y, rfl, hdiv q₁ ⟨1, 0, by simp⟩, hdiv q₂ ⟨0, 1, by simp⟩⟩

lemma unique_left_divisor_prime {p : ℕ} (hp : p.Prime) {w q₁ q₂ : HQ}
    (hprim : ¬ intDvd p w) (h1 : leftDvd q₁ w) (h2 : leftDvd q₂ w)
    (hn1 : norm q₁ = p) (hn2 : norm q₂ = p) :
    ∃ u : HQ, norm u = 1 ∧ q₂ = q₁ * u := by
  have hq1ne : q₁ ≠ 0 := fun h => by rw [h, (norm_eq_zero_iff 0).mpr rfl] at hn1; exact hp.ne_zero hn1.symm
  obtain ⟨g, x, y, hg, ⟨a₁, ha₁⟩, ⟨a₂, ha₂⟩⟩ := right_ideal_gcd q₁ q₂ (Or.inl hq1ne)
  have hng_dvd : norm g ∣ p := ⟨norm a₁, by rw [← norm_mul, ← ha₁, hn1]⟩
  rcases hp.eq_one_or_self_of_dvd (norm g) hng_dvd with hg1 | hgp
  · exfalso
    obtain ⟨b₁, hb₁⟩ := h1
    obtain ⟨b₂, hb₂⟩ := h2
    have hgm : g * conj g = 1 := by rw [mul_conj_self, hg1, Nat.cast_one, ofInt_one]
    have hc1 : conj q₁ * w = ofInt (p : ℤ) * b₁ := by
      rw [hb₁, ← mul_assoc, conj_mul_self, hn1]
    have hc2 : conj q₂ * w = ofInt (p : ℤ) * b₂ := by
      rw [hb₂, ← mul_assoc, conj_mul_self, hn2]
    have hgw : w = g * (conj g * w) := by rw [← mul_assoc, hgm, one_mul]
    have hconj_g : conj g = conj x * conj q₁ + conj y * conj q₂ := by
      rw [hg, conj_add, conj_mul, conj_mul]
    have h1' : conj g * w = ofInt (p : ℤ) * (conj x * b₁ + conj y * b₂) := by
      rw [hconj_g, add_mul, mul_assoc, hc1, mul_assoc, hc2, ← mul_ofInt, ← mul_ofInt,
        ← mul_assoc, ← mul_assoc, mul_ofInt, mul_ofInt, ← mul_add]
    have hfinal : w = ofInt (p : ℤ) * (g * (conj x * b₁ + conj y * b₂)) := by
      calc w = g * (conj g * w) := hgw
        _ = g * (ofInt (p : ℤ) * (conj x * b₁ + conj y * b₂)) := by rw [h1']
        _ = (g * ofInt (p : ℤ)) * (conj x * b₁ + conj y * b₂) := (mul_assoc _ _ _).symm
        _ = (ofInt (p : ℤ) * g) * (conj x * b₁ + conj y * b₂) := by rw [mul_ofInt]
        _ = ofInt (p : ℤ) * (g * (conj x * b₁ + conj y * b₂)) := mul_assoc _ _ _
    exact hprim ⟨g * (conj x * b₁ + conj y * b₂), hfinal⟩
  · have ha1u : norm a₁ = 1 := by
      have h := norm_mul g a₁
      rw [← ha₁, hn1, hgp] at h
      have hppos : 0 < p := hp.pos
      nlinarith
    have ha2u : norm a₂ = 1 := by
      have h := norm_mul g a₂
      rw [← ha₂, hn2, hgp] at h
      have hppos : 0 < p := hp.pos
      nlinarith
    refine ⟨conj a₁ * a₂, by rw [norm_mul, norm_conj, ha1u, ha2u, mul_one], ?_⟩
    rw [ha₁, ha₂, mul_assoc, ← mul_assoc a₁, mul_conj_self, ha1u, Nat.cast_one, ofInt_one, one_mul]

lemma exists_left_divisor_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {q : HQ}
    (hdvd : p ∣ norm q) (hprim : ¬ intDvd p q) :
    ∃ r : HQ, norm r = p ∧ leftDvd r q := by
  have hpne : ofInt (p : ℤ) ≠ 0 := fun h => by
    have := congrArg HQ.a h; simp at this; exact hp.ne_zero this
  obtain ⟨g, x, y, hg, ⟨a, ha⟩, ⟨b, hb⟩⟩ := right_ideal_gcd q (ofInt (p : ℤ)) (Or.inr hpne)
  have hng_dvd_p2 : norm g ∣ p ^ 2 := ⟨norm b, by rw [← norm_mul, ← hb, norm_ofInt]⟩
  have hng_cases : norm g = 1 ∨ norm g = p ∨ norm g = p ^ 2 := by
    rw [Nat.dvd_prime_pow hp] at hng_dvd_p2
    obtain ⟨k, hk, hgk⟩ := hng_dvd_p2
    interval_cases k
    · left; simpa using hgk
    · right; left; simpa using hgk
    · right; right; exact hgk
  rcases hng_cases with hg1 | hgp | hgp2
  · exfalso
    have h1 : q * x = g - ofInt (p : ℤ) * y := eq_sub_of_add_eq hg.symm
    have h2 : norm (q * x) = norm (g - ofInt (p : ℤ) * y) := congrArg norm h1
    have h3 : (p : ℤ) ∣ (norm (q * x) : ℤ) := by
      rw [norm_mul, Nat.cast_mul]
      exact dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hdvd) _
    have h4 : (p : ℤ) ∣ 4 * (norm (g - ofInt (p : ℤ) * y) : ℤ) - 4 * (norm g : ℤ) := by
      rw [four_mul_norm, four_mul_norm, ofInt_mul]
      simp only [sub_a, sub_b, sub_c, sub_d]
      refine ⟨-2 * (g.a * y.a + g.b * y.b + g.c * y.c + g.d * y.d) +
        (p : ℤ) * (y.a ^ 2 + y.b ^ 2 + y.c ^ 2 + y.d ^ 2), ?_⟩
      ring
    rw [← h2, hg1, Nat.cast_one, mul_one] at h4
    have h5 : (p : ℤ) ∣ 4 * (norm (q * x) : ℤ) := dvd_mul_of_dvd_right h3 4
    have h6 : (p : ℤ) ∣ 4 := by
      have := dvd_sub h5 h4
      simpa using this
    have hp4 : p ∣ 4 := Int.natCast_dvd_natCast.mp h6
    have hp2' : p ∣ 2 := hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 by simpa using hp4)
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp2')
  · exact ⟨g, hgp, ⟨a, ha⟩⟩
  · exfalso
    have hbu : norm b = 1 := by
      have h := norm_mul g b
      rw [← hb, norm_ofInt, hgp2] at h
      have hp2 : 0 < p ^ 2 := pow_pos hp.pos 2
      nlinarith
    have hg_eq : g = ofInt (p : ℤ) * conj b := by
      calc g = g * (b * conj b) := by rw [mul_conj_self, hbu, Nat.cast_one, ofInt_one, mul_one]
        _ = (g * b) * conj b := (mul_assoc _ _ _).symm
        _ = ofInt (p : ℤ) * conj b := by rw [← hb]
    exact hprim ⟨conj b * a, by rw [ha, hg_eq, mul_assoc]⟩

/-- Unique left factorization for any odd norm `s`: if `w` is not divisible by any prime dividing `s`,
then any two left divisors of `w` of norm `s` differ by a right unit. -/
lemma unique_left_divisor {s : ℕ} (hs : Odd s) :
    ∀ {w q₁ q₂ : HQ},
      (∀ p : ℕ, p.Prime → p ∣ s → ¬ intDvd p w) →
      leftDvd q₁ w → leftDvd q₂ w → norm q₁ = s → norm q₂ = s →
      ∃ u : HQ, norm u = 1 ∧ q₂ = q₁ * u := by
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro w q₁ q₂ hprim h1 h2 hn1 hn2
    by_cases hs1 : s = 1
    · subst hs1
      refine ⟨conj q₁ * q₂, by rw [norm_mul, norm_conj, hn1, hn2, mul_one], ?_⟩
      rw [← mul_assoc, mul_conj_self, hn1, Nat.cast_one, ofInt_one, one_mul]
    · have hs_gt : 1 < s := by obtain ⟨k, rfl⟩ := hs; omega
      obtain ⟨p, hp, hps⟩ := Nat.exists_prime_and_dvd (by omega : s ≠ 1)
      have hp2 : p ≠ 2 := by
        intro h; subst h; obtain ⟨k, hk⟩ := hps; obtain ⟨m, hm⟩ := hs; omega
      obtain ⟨s', rfl⟩ := hps
      have hs'odd : Odd s' := by
        rcases Nat.even_or_odd s' with ⟨k, rfl⟩ | h
        · obtain ⟨m, hm⟩ := hs
          have : p * (k + k) = 2 * (p * k) := by ring
          omega
        · exact h
      have hs'lt : s' < p * s' := by
        have hpos : 0 < s' := by obtain ⟨k, rfl⟩ := hs'odd; omega
        have hp_gt : 1 < p := hp.one_lt
        nlinarith
      have hprim_p : ¬ intDvd p w := hprim p hp (dvd_mul_right p s')
      have hprim_q1 : ¬ intDvd p q₁ := fun ⟨t, ht⟩ => by
        obtain ⟨a, ha⟩ := h1
        exact hprim_p ⟨t * a, by rw [ha, ht, mul_assoc]⟩
      have hprim_q2 : ¬ intDvd p q₂ := fun ⟨t, ht⟩ => by
        obtain ⟨a, ha⟩ := h2
        exact hprim_p ⟨t * a, by rw [ha, ht, mul_assoc]⟩
      obtain ⟨r₁, hr₁n, ⟨q₁', hq₁'⟩⟩ := exists_left_divisor_prime hp hp2 (hn1 ▸ dvd_mul_right p s') hprim_q1
      obtain ⟨r₂, hr₂n, ⟨q₂', hq₂'⟩⟩ := exists_left_divisor_prime hp hp2 (hn2 ▸ dvd_mul_right p s') hprim_q2
      have hr1w : leftDvd r₁ w := by
        obtain ⟨a, ha⟩ := h1; exact ⟨q₁' * a, by rw [ha, hq₁', mul_assoc]⟩
      have hr2w : leftDvd r₂ w := by
        obtain ⟨a, ha⟩ := h2; exact ⟨q₂' * a, by rw [ha, hq₂', mul_assoc]⟩
      obtain ⟨u₀, hu₀n, hr2eq⟩ := unique_left_divisor_prime hp hprim_p hr1w hr2w hr₁n hr₂n
      -- Cancel r₁ from w = r₁ * w'
      obtain ⟨a₁, ha₁⟩ := h1
      obtain ⟨a₂, ha₂⟩ := h2
      have hr1ne : r₁ ≠ 0 := fun h => by rw [h, (norm_eq_zero_iff 0).mpr rfl] at hr₁n; exact hp.ne_zero hr₁n.symm
      set w' := q₁' * a₁
      have hw'_eq2 : w' = (u₀ * q₂') * a₂ := by
        apply mul_left_cancel_of_ne_zero hr1ne
        calc r₁ * w' = (r₁ * q₁') * a₁ := (mul_assoc _ _ _).symm
          _ = w := by rw [← hq₁', ← ha₁]
          _ = (r₂ * q₂') * a₂ := by rw [← hq₂', ← ha₂]
          _ = r₁ * ((u₀ * q₂') * a₂) := by rw [hr2eq]; noncomm_ring
      have hprim' : ∀ l : ℕ, l.Prime → l ∣ s' → ¬ intDvd l w' := by
        intro l hl hls ⟨t, ht⟩
        exact hprim l hl (dvd_mul_of_dvd_right hls p) ⟨r₁ * t, by
          calc w = r₁ * w' := by rw [ha₁, hq₁', mul_assoc]
            _ = r₁ * (ofInt (l : ℤ) * t) := by rw [ht]
            _ = ofInt (l : ℤ) * (r₁ * t) := by rw [← mul_assoc, mul_ofInt, mul_assoc]⟩
      have hq1'n : norm q₁' = s' := by
        have := norm_mul r₁ q₁'; rw [← hq₁', hn1, hr₁n] at this
        exact mul_left_cancel₀ hp.ne_zero this.symm
      have hq2'n : norm (u₀ * q₂') = s' := by
        rw [norm_mul, hu₀n, one_mul]
        have := norm_mul r₂ q₂'; rw [← hq₂', hn2, hr₂n] at this
        exact mul_left_cancel₀ hp.ne_zero this.symm
      obtain ⟨u, hun, hu_eq⟩ := ih s' hs'lt hs'odd hprim' ⟨a₁, rfl⟩ ⟨a₂, hw'_eq2⟩ hq1'n hq2'n
      refine ⟨u, hun, ?_⟩
      rw [hq₂', hr2eq, mul_assoc, hu_eq, hq₁', mul_assoc]

/-!
### Counting Hurwitz units (`card = 24`) and mod-`p` matrix representation `ψ : HQ → M₂(𝔽_p)`
-/

/-- Explicit list of all 24 Hurwitz units `norm u = 1`. -/
def unitsList : List HQ :=
  [⟨2, 0, 0, 0, by omega⟩, ⟨-2, 0, 0, 0, by omega⟩,
   ⟨0, 2, 0, 0, by omega⟩, ⟨0, -2, 0, 0, by omega⟩,
   ⟨0, 0, 2, 0, by omega⟩, ⟨0, 0, -2, 0, by omega⟩,
   ⟨0, 0, 0, 2, by omega⟩, ⟨0, 0, 0, -2, by omega⟩,
   ⟨1, 1, 1, 1, by omega⟩, ⟨1, 1, 1, -1, by omega⟩,
   ⟨1, 1, -1, 1, by omega⟩, ⟨1, 1, -1, -1, by omega⟩,
   ⟨1, -1, 1, 1, by omega⟩, ⟨1, -1, 1, -1, by omega⟩,
   ⟨1, -1, -1, 1, by omega⟩, ⟨1, -1, -1, -1, by omega⟩,
   ⟨-1, 1, 1, 1, by omega⟩, ⟨-1, 1, 1, -1, by omega⟩,
   ⟨-1, 1, -1, 1, by omega⟩, ⟨-1, 1, -1, -1, by omega⟩,
   ⟨-1, -1, 1, 1, by omega⟩, ⟨-1, -1, 1, -1, by omega⟩,
   ⟨-1, -1, -1, 1, by omega⟩, ⟨-1, -1, -1, -1, by omega⟩]

def unitsFinset : Finset HQ := unitsList.toFinset

lemma mem_unitsFinset_iff (u : HQ) : u ∈ unitsFinset ↔ norm u = 1 := by
  constructor
  · intro hu
    rw [unitsFinset, List.mem_toFinset] at hu
    simp only [unitsList, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · intro h1
    have h4 := four_mul_norm u
    rw [h1] at h4
    simp only [Nat.cast_one, mul_one] at h4
    have ha2 : u.a ^ 2 ≤ 4 := by nlinarith [sq_nonneg u.b, sq_nonneg u.c, sq_nonneg u.d]
    have hb2 : u.b ^ 2 ≤ 4 := by nlinarith [sq_nonneg u.a, sq_nonneg u.c, sq_nonneg u.d]
    have hc2 : u.c ^ 2 ≤ 4 := by nlinarith [sq_nonneg u.a, sq_nonneg u.b, sq_nonneg u.d]
    have hd2 : u.d ^ 2 ≤ 4 := by nlinarith [sq_nonneg u.a, sq_nonneg u.b, sq_nonneg u.c]
    have ha : -2 ≤ u.a ∧ u.a ≤ 2 := ⟨by nlinarith, by nlinarith⟩
    have hb : -2 ≤ u.b ∧ u.b ≤ 2 := ⟨by nlinarith, by nlinarith⟩
    have hc : -2 ≤ u.c ∧ u.c ≤ 2 := ⟨by nlinarith, by nlinarith⟩
    have hd : -2 ≤ u.d ∧ u.d ≤ 2 := ⟨by nlinarith, by nlinarith⟩
    have hpar := u.par
    rw [unitsFinset, List.mem_toFinset]
    have hmem : ∀ a b c d : ℤ, u.a = a → u.b = b → u.c = c → u.d = d →
        (∃ h, (⟨a, b, c, d, h⟩ : HQ) ∈ unitsList) → u ∈ unitsList := by
      rintro a b c d ha' hb' hc' hd' ⟨h, hm⟩
      have heq : u = ⟨a, b, c, d, h⟩ := HQ.ext ha' hb' hc' hd'
      rwa [heq]
    rcases u with ⟨a, b, c, d, par⟩
    dsimp only at h4 ha hb hc hd hpar
    have hcases : a = -2 ∨ a = -1 ∨ a = 0 ∨ a = 1 ∨ a = 2 := by omega
    have hb_c : b = -2 ∨ b = -1 ∨ b = 0 ∨ b = 1 ∨ b = 2 := by omega
    have hc_c : c = -2 ∨ c = -1 ∨ c = 0 ∨ c = 1 ∨ c = 2 := by omega
    have hd_c : d = -2 ∨ d = -1 ∨ d = 0 ∨ d = 1 ∨ d = 2 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl <;>
    · rcases hb_c with rfl | rfl | rfl | rfl | rfl <;>
      · rcases hc_c with rfl | rfl | rfl | rfl | rfl <;>
        · rcases hd_c with rfl | rfl | rfl | rfl | rfl <;>
          · first | (exfalso; omega) | (simp [unitsList])

lemma card_unitsFinset : unitsFinset.card = 24 := by decide

/-- Ring homomorphism `ψ : HQ → M₂(ZMod p)` for an odd prime `p` given `a² + b² + 1 = 0` in `ZMod p`. -/
def matMod (p : ℕ) [Fact p.Prime] (a b : ZMod p) (q : HQ) : Matrix (Fin 2) (Fin 2) (ZMod p) :=
  let inv2 : ZMod p := (2 : ZMod p)⁻¹
  let qa : ZMod p := (q.a : ZMod p) * inv2
  let qb : ZMod p := (q.b : ZMod p) * inv2
  let qc : ZMod p := (q.c : ZMod p) * inv2
  let qd : ZMod p := (q.d : ZMod p) * inv2
  !![qa + a * qc - b * qd, -qb + b * qc + a * qd;
     qb + b * qc + a * qd, qa - a * qc + b * qd]

lemma matMod_mul {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {a b : ZMod p} (hab : a ^ 2 + b ^ 2 = -1)
    (q₁ q₂ : HQ) :
    matMod p a b (q₁ * q₂) = matMod p a b q₁ * matMod p a b q₂ := by
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have h2dvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
    exact hp2 ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp h2dvd)
  have hinv2 : (2 : ZMod p) * (2 : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ h2ne
  have ha := congrArg (fun z : ℤ => (z : ZMod p)) (two_mul_a q₁ q₂)
  have hb := congrArg (fun z : ℤ => (z : ZMod p)) (two_mul_b q₁ q₂)
  have hc := congrArg (fun z : ℤ => (z : ZMod p)) (two_mul_c q₁ q₂)
  have hd := congrArg (fun z : ℤ => (z : ZMod p)) (two_mul_d q₁ q₂)
  push_cast at ha hb hc hd
  have ha' : ((q₁ * q₂).a : ZMod p) * (2 : ZMod p)⁻¹ =
      ((q₁.a : ZMod p) * (2 : ZMod p)⁻¹) * ((q₂.a : ZMod p) * (2 : ZMod p)⁻¹) -
      ((q₁.b : ZMod p) * (2 : ZMod p)⁻¹) * ((q₂.b : ZMod p) * (2 : ZMod p)⁻¹) -
      ((q₁.c : ZMod p) * (2 : ZMod p)⁻¹) * ((q₂.c : ZMod p) * (2 : ZMod p)⁻¹) -
      ((q₁.d : ZMod p) * (2 : ZMod p)⁻¹) * ((q₂.d : ZMod p) * (2 : ZMod p)⁻¹) := by
    linear_combination (2 : ZMod p)⁻¹ ^ 2 * ha - ((q₁ * q₂).a : ZMod p) * (2 : ZMod p)⁻¹ * hinv2
  have hb' : ((q₁ * q₂).b : ZMod p) * (2 : ZMod p)⁻¹ =
      ((q₁.a : ZMod p) * (2 : ZMod p)⁻¹) * ((q₂.b : ZMod p) * (2 : ZMod p)⁻¹) +
      ((q₁.b : ZMod p) * (2 : ZMod p)⁻¹) * ((q₂.a : ZMod p) * (2 : ZMod p)⁻¹) +
      ((q₁.c : ZMod p) * (2 : ZMod p)⁻¹) * ((q₂.d : ZMod p) * (2 : ZMod p)⁻¹) -
      ((q₁.d : ZMod p) * (2 : ZMod p)⁻¹) * ((q₂.c : ZMod p) * (2 : ZMod p)⁻¹) := by
    linear_combination (2 : ZMod p)⁻¹ ^ 2 * hb - ((q₁ * q₂).b : ZMod p) * (2 : ZMod p)⁻¹ * hinv2
  have hc' : ((q₁ * q₂).c : ZMod p) * (2 : ZMod p)⁻¹ =
      ((q₁.a : ZMod p) * (2 : ZMod p)⁻¹) * ((q₂.c : ZMod p) * (2 : ZMod p)⁻¹) -
      ((q₁.b : ZMod p) * (2 : ZMod p)⁻¹) * ((q₂.d : ZMod p) * (2 : ZMod p)⁻¹) +
      ((q₁.c : ZMod p) * (2 : ZMod p)⁻¹) * ((q₂.a : ZMod p) * (2 : ZMod p)⁻¹) +
      ((q₁.d : ZMod p) * (2 : ZMod p)⁻¹) * ((q₂.b : ZMod p) * (2 : ZMod p)⁻¹) := by
    linear_combination (2 : ZMod p)⁻¹ ^ 2 * hc - ((q₁ * q₂).c : ZMod p) * (2 : ZMod p)⁻¹ * hinv2
  have hd' : ((q₁ * q₂).d : ZMod p) * (2 : ZMod p)⁻¹ =
      ((q₁.a : ZMod p) * (2 : ZMod p)⁻¹) * ((q₂.d : ZMod p) * (2 : ZMod p)⁻¹) +
      ((q₁.b : ZMod p) * (2 : ZMod p)⁻¹) * ((q₂.c : ZMod p) * (2 : ZMod p)⁻¹) -
      ((q₁.c : ZMod p) * (2 : ZMod p)⁻¹) * ((q₂.b : ZMod p) * (2 : ZMod p)⁻¹) +
      ((q₁.d : ZMod p) * (2 : ZMod p)⁻¹) * ((q₂.a : ZMod p) * (2 : ZMod p)⁻¹) := by
    linear_combination (2 : ZMod p)⁻¹ ^ 2 * hd - ((q₁ * q₂).d : ZMod p) * (2 : ZMod p)⁻¹ * hinv2
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matMod, Matrix.mul_apply, Fin.sum_univ_two] <;>
    simp only [ha', hb', hc', hd']
  · linear_combination -(((q₁.c : ZMod p) * (2 : ZMod p)⁻¹) * ((q₂.c : ZMod p) * (2 : ZMod p)⁻¹) +
      ((q₁.d : ZMod p) * (2 : ZMod p)⁻¹) * ((q₂.d : ZMod p) * (2 : ZMod p)⁻¹)) * hab
  · linear_combination -(((q₁.c : ZMod p) * (2 : ZMod p)⁻¹) * ((q₂.d : ZMod p) * (2 : ZMod p)⁻¹) -
      ((q₁.d : ZMod p) * (2 : ZMod p)⁻¹) * ((q₂.c : ZMod p) * (2 : ZMod p)⁻¹)) * hab
  · linear_combination (((q₁.c : ZMod p) * (2 : ZMod p)⁻¹) * ((q₂.d : ZMod p) * (2 : ZMod p)⁻¹) -
      ((q₁.d : ZMod p) * (2 : ZMod p)⁻¹) * ((q₂.c : ZMod p) * (2 : ZMod p)⁻¹)) * hab
  · linear_combination -(((q₁.c : ZMod p) * (2 : ZMod p)⁻¹) * ((q₂.c : ZMod p) * (2 : ZMod p)⁻¹) +
      ((q₁.d : ZMod p) * (2 : ZMod p)⁻¹) * ((q₂.d : ZMod p) * (2 : ZMod p)⁻¹)) * hab

lemma matMod_add {p : ℕ} [Fact p.Prime] (a b : ZMod p) (q₁ q₂ : HQ) :
    matMod p a b (q₁ + q₂) = matMod p a b q₁ + matMod p a b q₂ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matMod] <;> ring

lemma matMod_eq_zero_iff {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {a b : ZMod p} (hab : a ^ 2 + b ^ 2 = -1)
    (q : HQ) :
    matMod p a b q = 0 ↔ intDvd p q := by
  have hpodd : Odd p := (Fact.out : p.Prime).odd_of_ne_two hp2
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h
    exact hp2 ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 p).mp h))
  rw [intDvd_iff_coords p q hpodd]
  constructor
  · intro hm
    have e00 : (matMod p a b q) 0 0 = 0 := by rw [hm]; rfl
    have e01 : (matMod p a b q) 0 1 = 0 := by rw [hm]; rfl
    have e10 : (matMod p a b q) 1 0 = 0 := by rw [hm]; rfl
    have e11 : (matMod p a b q) 1 1 = 0 := by rw [hm]; rfl
    simp only [matMod, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue] at e00 e01 e10 e11
    have hinv2 : (2 : ZMod p)⁻¹ ≠ 0 := inv_ne_zero h2ne
    have hqa : (q.a : ZMod p) = 0 := by
      have : 2 * ((q.a : ZMod p) * (2 : ZMod p)⁻¹) = 0 := by linear_combination e00 + e11
      rw [mul_comm 2, mul_assoc, inv_mul_cancel₀ h2ne, mul_one] at this; exact this
    have hqb : (q.b : ZMod p) = 0 := by
      have : 2 * ((q.b : ZMod p) * (2 : ZMod p)⁻¹) = 0 := by linear_combination e10 - e01
      rw [mul_comm 2, mul_assoc, inv_mul_cancel₀ h2ne, mul_one] at this; exact this
    have hqc : (q.c : ZMod p) = 0 := by
      have h1 : 2 * (a * ((q.c : ZMod p) * (2 : ZMod p)⁻¹) - b * ((q.d : ZMod p) * (2 : ZMod p)⁻¹)) = 0 := by
        linear_combination e00 - e11
      have h2 : 2 * (b * ((q.c : ZMod p) * (2 : ZMod p)⁻¹) + a * ((q.d : ZMod p) * (2 : ZMod p)⁻¹)) = 0 := by
        linear_combination e01 + e10
      have h3 : (q.c : ZMod p) * (2 : ZMod p)⁻¹ = 0 := by
        have : -2 * ((q.c : ZMod p) * (2 : ZMod p)⁻¹) = 0 := by
          linear_combination a * h1 + b * h2 - 2 * ((q.c : ZMod p) * (2 : ZMod p)⁻¹) * hab
        have : (2 : ZMod p) * ((q.c : ZMod p) * (2 : ZMod p)⁻¹) = 0 := by linear_combination -this
        exact (mul_eq_zero.mp this).resolve_left h2ne
      exact (mul_eq_zero.mp h3).resolve_right hinv2
    have hqd : (q.d : ZMod p) = 0 := by
      have h1 : 2 * (a * ((q.c : ZMod p) * (2 : ZMod p)⁻¹) - b * ((q.d : ZMod p) * (2 : ZMod p)⁻¹)) = 0 := by
        linear_combination e00 - e11
      have h2 : 2 * (b * ((q.c : ZMod p) * (2 : ZMod p)⁻¹) + a * ((q.d : ZMod p) * (2 : ZMod p)⁻¹)) = 0 := by
        linear_combination e01 + e10
      have h3 : (q.d : ZMod p) * (2 : ZMod p)⁻¹ = 0 := by
        have : -2 * ((q.d : ZMod p) * (2 : ZMod p)⁻¹) = 0 := by
          linear_combination -b * h1 + a * h2 - 2 * ((q.d : ZMod p) * (2 : ZMod p)⁻¹) * hab
        have : (2 : ZMod p) * ((q.d : ZMod p) * (2 : ZMod p)⁻¹) = 0 := by linear_combination -this
        exact (mul_eq_zero.mp this).resolve_left h2ne
      exact (mul_eq_zero.mp h3).resolve_right hinv2
    exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hqa,
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hqb,
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hqc,
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hqd⟩
  · rintro ⟨ha, hb, hc, hd⟩
    have ha0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr ha
    have hb0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hb
    have hc0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hc
    have hd0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hd
    ext i j
    fin_cases i <;> fin_cases j <;> simp [matMod, ha0, hb0, hc0, hd0]

lemma matMod_surjective {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {a b : ZMod p} (hab : a ^ 2 + b ^ 2 = -1) :
    Function.Surjective (matMod p a b) := by
  intro M
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h
    exact hp2 ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 p).mp h))
  have hinv2 : (2 : ZMod p) * (2 : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ h2ne
  let xa : ZMod p := (M 0 0 + M 1 1) * (2 : ZMod p)⁻¹
  let xb : ZMod p := (M 1 0 - M 0 1) * (2 : ZMod p)⁻¹
  let xc : ZMod p := -(a * (M 0 0 - M 1 1) + b * (M 0 1 + M 1 0)) * (2 : ZMod p)⁻¹
  let xd : ZMod p := (b * (M 0 0 - M 1 1) - a * (M 0 1 + M 1 0)) * (2 : ZMod p)⁻¹
  let q : HQ := ⟨2 * (xa.val : ℤ), 2 * (xb.val : ℤ), 2 * (xc.val : ℤ), 2 * (xd.val : ℤ), by omega⟩
  refine ⟨q, ?_⟩
  have hq : ∀ z : ZMod p, ((2 * (z.val : ℤ) : ℤ) : ZMod p) * (2 : ZMod p)⁻¹ = z := by
    intro z; push_cast; rw [ZMod.natCast_zmod_val, mul_comm 2, mul_assoc, mul_inv_cancel₀ h2ne, mul_one]
  have h2mul : ∀ z : ZMod p, (2 : ZMod p) * z * (2 : ZMod p)⁻¹ = z := fun z => by
    linear_combination z * hinv2
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matMod, q, h2mul]
  · dsimp only [xa, xc, xd]
    linear_combination (-(M 0 0 - M 1 1) * (2 : ZMod p)⁻¹) * hab + M 0 0 * hinv2
  · dsimp only [xb, xc, xd]
    linear_combination (-(M 0 1 + M 1 0) * (2 : ZMod p)⁻¹) * hab + M 0 1 * hinv2
  · dsimp only [xb, xc, xd]
    linear_combination (-(M 0 1 + M 1 0) * (2 : ZMod p)⁻¹) * hab + M 1 0 * hinv2
  · dsimp only [xa, xc, xd]
    linear_combination ((M 0 0 - M 1 1) * (2 : ZMod p)⁻¹) * hab + M 1 1 * hinv2

lemma matMod_conj {p : ℕ} [Fact p.Prime] (a b : ZMod p) (q : HQ) :
    matMod p a b (conj q) =
      !![(matMod p a b q) 1 1, -(matMod p a b q) 0 1;
         -(matMod p a b q) 1 0, (matMod p a b q) 0 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matMod] <;> ring

lemma matMod_det {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {a b : ZMod p} (hab : a ^ 2 + b ^ 2 = -1)
    (q : HQ) :
    (matMod p a b q).det = (norm q : ZMod p) := by
  have h1 := matMod_mul hp2 hab q (conj q)
  rw [mul_conj_self] at h1
  have h00 := congrFun (congrFun h1 0) 0
  rw [matMod_conj] at h00
  simp only [matMod, ofInt_a, ofInt_b, ofInt_c, ofInt_d, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Fin.isValue] at h00
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h
    exact hp2 ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 p).mp h))
  have hlhs : ((2 * (norm q : ℤ) : ℤ) : ZMod p) * (2 : ZMod p)⁻¹ + a * (0 * (2 : ZMod p)⁻¹) -
      b * (0 * (2 : ZMod p)⁻¹) = (norm q : ZMod p) := by
    push_cast
    rw [mul_comm 2, mul_assoc, mul_inv_cancel₀ h2ne, mul_one]; ring
  rw [Matrix.det_fin_two]
  dsimp only [matMod] at h00 ⊢
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Fin.isValue] at h00 ⊢
  linear_combination -h00 + hlhs

/-!
### Part 2: Mod-`p` Prime-Power Counting and `r₃^ℤ(d * s²) ≥ r₃^ℤ(d) * φ(s)`
-/

private def rowVec {p : ℕ} : Option (ZMod p) → Fin 2 → ZMod p
  | some t => ![1, t]
  | none => ![0, 1]

private lemma rowVec_ne_zero {p : ℕ} [NeZero p] [Fact p.Prime] (α : Option (ZMod p)) :
    rowVec α 0 ≠ 0 ∨ rowVec α 1 ≠ 0 := by
  cases α with
  | some t => left; simp [rowVec]
  | none => right; simp [rowVec]

private lemma rowVec_prop_eq {p : ℕ} [Fact p.Prime] {α β : Option (ZMod p)} {c : ZMod p}
    (hc : c ≠ 0) (h0 : rowVec α 0 = c * rowVec β 0) (h1 : rowVec α 1 = c * rowVec β 1) :
    α = β := by
  cases α with
  | some t =>
    cases β with
    | some s =>
      simp only [rowVec, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
      have hc1 : c = 1 := by linear_combination -h0
      subst hc1; simp only [one_mul] at h1; rw [h1]
    | none =>
      simp only [rowVec, Matrix.cons_val_zero, mul_zero] at h0
      exact absurd h0 one_ne_zero
  | none =>
    cases β with
    | some s =>
      simp only [rowVec, Matrix.cons_val_zero, mul_one] at h0
      exact absurd h0.symm hc
    | none => rfl

/-- Given a rank-1 matrix `M` over `ZMod p` with `det M = 0` and `M ≠ 0`, it factors as `u * wᵀ`. -/
private lemma rank_one_factor {p : ℕ} [Fact p.Prime] {M : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (hdet : M.det = 0) (hne : M ≠ 0) :
    ∃ (u w : Fin 2 → ZMod p), (u 0 ≠ 0 ∨ u 1 ≠ 0) ∧ (w 0 ≠ 0 ∨ w 1 ≠ 0) ∧
      ∀ i j, M i j = u i * w j := by
  rw [Matrix.det_fin_two] at hdet
  by_cases hr0 : M 0 0 ≠ 0 ∨ M 0 1 ≠ 0
  · rcases hr0 with h00 | h01
    · refine ⟨![1, M 1 0 * (M 0 0)⁻¹], ![M 0 0, M 0 1], Or.inl one_ne_zero, Or.inl h00, fun i j => ?_⟩
      fin_cases i <;> fin_cases j <;> simp
      · rw [mul_assoc, inv_mul_cancel₀ h00, mul_one]
      · have hmul : M 1 1 * M 0 0 = M 1 0 * M 0 1 := by linear_combination hdet
        calc M 1 1 = (M 1 1 * M 0 0) * (M 0 0)⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ h00, mul_one]
          _ = M 1 0 * (M 0 0)⁻¹ * M 0 1 := by rw [hmul]; ring
    · refine ⟨![1, M 1 1 * (M 0 1)⁻¹], ![M 0 0, M 0 1], Or.inl one_ne_zero, Or.inr h01, fun i j => ?_⟩
      fin_cases i <;> fin_cases j <;> simp
      · have hmul : M 1 0 * M 0 1 = M 1 1 * M 0 0 := by linear_combination -hdet
        calc M 1 0 = (M 1 0 * M 0 1) * (M 0 1)⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ h01, mul_one]
          _ = M 1 1 * (M 0 1)⁻¹ * M 0 0 := by rw [hmul]; ring
      · rw [mul_assoc, inv_mul_cancel₀ h01, mul_one]
  · push Not at hr0
    have hr1 : M 1 0 ≠ 0 ∨ M 1 1 ≠ 0 := by
      by_contra h
      push Not at h
      apply hne; ext i j; fin_cases i <;> fin_cases j <;> simp [hr0, h]
    refine ⟨![0, 1], ![M 1 0, M 1 1], Or.inr one_ne_zero, hr1, fun i j => ?_⟩
    fin_cases i <;> fin_cases j <;> simp [hr0]

/-- For each `α : Option (ZMod p)`, construct a norm-`p` Hurwitz quaternion `π` whose mod-`p` matrix
factors as `u * (rowVec α)ᵀ` with `u ≠ 0`. -/
private lemma exists_prime_quat_for_row {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {a b : ZMod p} (hab : a ^ 2 + b ^ 2 = -1) (α : Option (ZMod p)) :
    ∃ (π : HQ) (u : Fin 2 → ZMod p),
      norm π = p ∧ (u 0 ≠ 0 ∨ u 1 ≠ 0) ∧
      ∀ i j, matMod p a b π i j = u i * rowVec α j := by
  let E : Matrix (Fin 2) (Fin 2) (ZMod p) := !![rowVec α 0, rowVec α 1; 0, 0]
  obtain ⟨q₀, hq₀⟩ := matMod_surjective hp2 hab E
  have hdet0 : (matMod p a b q₀).det = 0 := by rw [hq₀, Matrix.det_fin_two]; simp [E]
  have hdvd : p ∣ norm q₀ := by
    have h := matMod_det hp2 hab q₀
    rw [hdet0] at h
    exact (ZMod.natCast_eq_zero_iff (norm q₀) p).mp h.symm
  have hEne : E ≠ 0 := by
    intro h
    rcases rowVec_ne_zero α with h0 | h1
    · exact h0 (by simpa [E] using congrFun (congrFun h 0) 0)
    · exact h1 (by simpa [E] using congrFun (congrFun h 0) 1)
  have hprim_q₀ : ¬ intDvd p q₀ := by
    rw [← matMod_eq_zero_iff hp2 hab, hq₀]; exact hEne
  have hprim_cq₀ : ¬ intDvd p (conj q₀) := fun ⟨t, ht⟩ => hprim_q₀ ⟨conj t, by
    have := congrArg conj ht
    rw [conj_conj, conj_mul, conj_ofInt, mul_ofInt] at this; exact this⟩
  have hdvd_c : p ∣ norm (conj q₀) := by rwa [norm_conj]
  obtain ⟨r, hrn, ⟨c, hc⟩⟩ := exists_left_divisor_prime Fact.out hp2 hdvd_c hprim_cq₀
  let π := conj r
  have hπn : norm π = p := by rw [norm_conj, hrn]
  have hq₀_fac : q₀ = conj c * π := by
    have := congrArg conj hc
    rw [conj_conj, conj_mul] at this; exact this
  have hMfac : E = matMod p a b (conj c) * matMod p a b π := by
    rw [← hq₀, hq₀_fac, matMod_mul hp2 hab]
  have hπ_det : (matMod p a b π).det = 0 := by
    rw [matMod_det hp2 hab, hπn, ZMod.natCast_self]
  have hπ_ne : matMod p a b π ≠ 0 := by
    intro h; rw [h, Matrix.mul_zero] at hMfac; exact hEne hMfac
  obtain ⟨u, w, hu, hw, hπ_eq⟩ := rank_one_factor hπ_det hπ_ne
  -- Row 0 of E is rowVec α = (c₀₀ u₀ + c₀₁ u₁) * w, so w is a nonzero multiple of rowVec α!
  set sc : ZMod p := matMod p a b (conj c) 0 0 * u 0 + matMod p a b (conj c) 0 1 * u 1
  have hrow0 : ∀ j : Fin 2, rowVec α j = sc * w j := by
    intro j
    have h := congrFun (congrFun hMfac 0) j
    simp only [E, Matrix.mul_apply, Fin.sum_univ_two, hπ_eq, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Fin.isValue] at h
    fin_cases j <;> simp [sc] at h ⊢ <;> linear_combination h
  have hsc_ne : sc ≠ 0 := by
    intro hsc0
    rcases rowVec_ne_zero α with h0 | h1
    · exact h0 (by rw [hrow0 0, hsc0, zero_mul])
    · exact h1 (by rw [hrow0 1, hsc0, zero_mul])
  refine ⟨π, fun i => u i * sc⁻¹, hπn, ?_, fun i j => ?_⟩
  · rcases hu with h0 | h1
    · exact Or.inl (mul_ne_zero h0 (inv_ne_zero hsc_ne))
    · exact Or.inr (mul_ne_zero h1 (inv_ne_zero hsc_ne))
  · rw [hπ_eq i j, hrow0 j]
    have : sc⁻¹ * sc = 1 := inv_mul_cancel₀ hsc_ne
    linear_combination u i * w j * this.symm

/-- Conjugation action of a rank-1 matrix `P = u * wᵀ` on a matrix `M`:
`(P * M * adj P) i j = (wᵀ M w^⊥) * (u * (u^⊥)ᵀ) i j`. -/
private lemma rank_one_conj_formula {p : ℕ} [Fact p.Prime]
    (P M : Matrix (Fin 2) (Fin 2) (ZMod p)) (u w : Fin 2 → ZMod p)
    (hP : ∀ i j, P i j = u i * w j) (htr : M 0 0 + M 1 1 = 0) :
    let adjP : Matrix (Fin 2) (Fin 2) (ZMod p) := !![P 1 1, -P 0 1; -P 1 0, P 0 0]
    let qval : ZMod p := -M 0 1 * w 0 ^ 2 + 2 * M 0 0 * w 0 * w 1 + M 1 0 * w 1 ^ 2
    let U : Matrix (Fin 2) (Fin 2) (ZMod p) := !![u 0 * u 1, -(u 0 ^ 2); u 1 ^ 2, -(u 0 * u 1)]
    P * M * adjP = qval • U := by
  intro adjP qval U
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [adjP, qval, U, Matrix.mul_apply, Fin.sum_univ_two, hP]
  · linear_combination -u 0 * u 1 * w 0 * w 1 * htr
  · linear_combination u 0 ^ 2 * w 0 * w 1 * htr
  · linear_combination -u 1 ^ 2 * w 0 * w 1 * htr
  · linear_combination u 0 * u 1 * w 0 * w 1 * htr

/-- For odd prime `p`, nonzero traceless `M`, at most 2 values of `α : Option (ZMod p)` annihilate `qval`. -/
private lemma card_good_first_step {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (M : Matrix (Fin 2) (Fin 2) (ZMod p)) (hMne : M ≠ 0) (htr : M 0 0 + M 1 1 = 0) :
    p - 1 ≤ (Finset.univ.filter fun α : Option (ZMod p) =>
      -M 0 1 * rowVec α 0 ^ 2 + 2 * M 0 0 * rowVec α 0 * rowVec α 1 + M 1 0 * rowVec α 1 ^ 2 ≠ 0).card := by
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h
    exact hp2 ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 p).mp h))
  let bad := Finset.univ.filter fun α : Option (ZMod p) =>
    -M 0 1 * rowVec α 0 ^ 2 + 2 * M 0 0 * rowVec α 0 * rowVec α 1 + M 1 0 * rowVec α 1 ^ 2 = 0
  have htot : (Finset.univ : Finset (Option (ZMod p))).card = p + 1 := by
    simp [ZMod.card]
  have hcomp : (Finset.univ.filter fun α : Option (ZMod p) =>
      -M 0 1 * rowVec α 0 ^ 2 + 2 * M 0 0 * rowVec α 0 * rowVec α 1 + M 1 0 * rowVec α 1 ^ 2 ≠ 0).card +
      bad.card = p + 1 := by
    have hun : (Finset.univ.filter fun α : Option (ZMod p) =>
        -M 0 1 * rowVec α 0 ^ 2 + 2 * M 0 0 * rowVec α 0 * rowVec α 1 + M 1 0 * rowVec α 1 ^ 2 ≠ 0) ∪
        bad = Finset.univ := by
      ext α; simp only [bad, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact iff_true_intro (ne_or_eq _ 0)
    have hdj : Disjoint (Finset.univ.filter fun α : Option (ZMod p) =>
        -M 0 1 * rowVec α 0 ^ 2 + 2 * M 0 0 * rowVec α 0 * rowVec α 1 + M 1 0 * rowVec α 1 ^ 2 ≠ 0) bad := by
      rw [Finset.disjoint_left]; intro α h1 h2
      exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    rw [← Finset.card_union_of_disjoint hdj, hun, htot]
  suffices hbad : bad.card ≤ 2 by omega
  -- Count roots of f(t) = M 1 0 * t^2 + 2 * M 0 0 * t - M 0 1 in ZMod p, plus maybe none
  let f : Polynomial (ZMod p) :=
    Polynomial.C (M 1 0) * Polynomial.X ^ 2 + Polynomial.C (2 * M 0 0) * Polynomial.X + Polynomial.C (-M 0 1)
  have hmem_some : ∀ t : ZMod p, some t ∈ bad ↔ f.eval t = 0 := by
    intro t
    dsimp only [bad]
    rw [Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, rowVec, Matrix.cons_val_zero, Matrix.cons_val_one, f,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    constructor <;> intro h <;> linear_combination h
  have hmem_none : none ∈ bad ↔ M 1 0 = 0 := by
    simp [bad, rowVec]
  by_cases h10 : M 1 0 ≠ 0
  · have hfne : f ≠ 0 := by
      intro hf0
      have hc := congrArg (fun g => g.coeff 2) hf0
      simp [f] at hc
      exact h10 hc
    have hdeg : f.natDegree ≤ 2 := by
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
      · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
      · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    have hsub : bad ⊆ f.roots.toFinset.image some := by
      intro α hα
      cases α with
      | none => exact absurd (hmem_none.mp hα) h10
      | some t =>
        rw [Finset.mem_image]
        exact ⟨t, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hfne).mpr ((hmem_some t).mp hα)), rfl⟩
    calc bad.card ≤ (f.roots.toFinset.image some).card := Finset.card_le_card hsub
      _ ≤ f.roots.toFinset.card := Finset.card_image_le
      _ ≤ f.roots.card := Multiset.toFinset_card_le _
      _ ≤ f.natDegree := Polynomial.card_roots' f
      _ ≤ 2 := hdeg
  · push Not at h10
    by_cases h00 : M 0 0 ≠ 0
    · -- Linear polynomial 2 * M 0 0 * t - M 0 1 has at most 1 root, plus none -> ≤ 2
      have hsub : bad ⊆ {none, some (M 0 1 * (2 * M 0 0)⁻¹)} := by
        intro α hα
        cases α with
        | none => simp
        | some t =>
          simp only [Finset.mem_insert, Finset.mem_singleton, Option.some.injEq, reduceCtorEq, false_or]
          have hev := (hmem_some t).mp hα
          simp only [f, h10, map_zero, zero_mul, zero_add, Polynomial.eval_add,
            Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] at hev
          have h2m0 : 2 * M 0 0 ≠ 0 := mul_ne_zero h2ne h00
          have hmul : 2 * M 0 0 * t = M 0 1 := by linear_combination hev
          calc t = (2 * M 0 0 * t) * (2 * M 0 0)⁻¹ := by
                rw [mul_comm (2 * M 0 0), mul_assoc, mul_inv_cancel₀ h2m0, mul_one]
            _ = M 0 1 * (2 * M 0 0)⁻¹ := by rw [hmul]
      exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
    · push Not at h00
      have h11 : M 1 1 = 0 := by linear_combination htr - h00
      have h01 : M 0 1 ≠ 0 := by
        intro h01
        apply hMne; ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11]
      have hsub : bad ⊆ {none} := by
        intro α hα
        cases α with
        | none => simp
        | some t =>
          have hev := (hmem_some t).mp hα
          simp [f, h10, h00] at hev
          exact absurd hev h01
      exact (Finset.card_le_card hsub).trans (by simp)

/-- For nonzero vector `u : Fin 2 → ZMod p`, at least `p` choices of `α : Option (ZMod p)` have `rowVec α · u ≠ 0`. -/
private lemma card_good_next_step {p : ℕ} [Fact p.Prime] (u : Fin 2 → ZMod p) (hu : u 0 ≠ 0 ∨ u 1 ≠ 0) :
    p ≤ (Finset.univ.filter fun α : Option (ZMod p) =>
      rowVec α 0 * u 0 + rowVec α 1 * u 1 ≠ 0).card := by
  let bad := Finset.univ.filter fun α : Option (ZMod p) =>
    rowVec α 0 * u 0 + rowVec α 1 * u 1 = 0
  have hcomp : (Finset.univ.filter fun α : Option (ZMod p) =>
      rowVec α 0 * u 0 + rowVec α 1 * u 1 ≠ 0).card + bad.card = p + 1 := by
    have hun : (Finset.univ.filter fun α : Option (ZMod p) =>
        rowVec α 0 * u 0 + rowVec α 1 * u 1 ≠ 0) ∪ bad = Finset.univ := by
      ext α; simp only [bad, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact iff_true_intro (ne_or_eq _ 0)
    have hdj : Disjoint (Finset.univ.filter fun α : Option (ZMod p) =>
        rowVec α 0 * u 0 + rowVec α 1 * u 1 ≠ 0) bad := by
      rw [Finset.disjoint_left]; intro α h1 h2
      exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    rw [← Finset.card_union_of_disjoint hdj, hun]; simp [ZMod.card]
  suffices hbad : bad.card ≤ 1 by omega
  by_cases hu1 : u 1 ≠ 0
  · have hsub : bad ⊆ {some (-(u 0) * (u 1)⁻¹)} := by
      intro α hα
      simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and] at hα
      cases α with
      | none => simp [rowVec] at hα; exact absurd hα hu1
      | some t =>
        simp only [rowVec, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul] at hα
        simp only [Finset.mem_singleton, Option.some.injEq]
        calc t = (t * u 1) * (u 1)⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hu1, mul_one]
          _ = -(u 0) * (u 1)⁻¹ := by rw [show t * u 1 = -u 0 by linear_combination hα]
    exact (Finset.card_le_card hsub).trans (by simp)
  · push Not at hu1
    have hu0 : u 0 ≠ 0 := hu.resolve_right (not_not.mpr hu1)
    have hsub : bad ⊆ {none} := by
      intro α hα
      simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and] at hα
      cases α with
      | none => simp
      | some t => simp [rowVec, hu1] at hα; exact absurd hα hu0
    exact (Finset.card_le_card hsub).trans (by simp)

/-- Prime-power lifting: for odd prime `p`, `e ≥ 1`, and primitive pure vector `v = ofVec x y z`,
there exists a Finset `S` of `≥ φ(p^e)` pairwise non-left-associate Hurwitz quaternions of norm `p^e`
such that `¬ intDvd p (q * v * conj q)` (and `¬ intDvd p q`) for all `q ∈ S`. -/
lemma exists_prime_pow_lifts {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (e : ℕ) (he : 1 ≤ e)
    (x y z : ℤ) (hprim : ¬ intDvd p (ofVec x y z)) :
    ∃ S : Finset HQ,
      Nat.totient (p ^ e) ≤ S.card ∧
      (∀ q ∈ S, norm q = p ^ e ∧ ¬ intDvd p q ∧ ¬ intDvd p (q * ofVec x y z * conj q)) ∧
      (∀ q₁ ∈ S, ∀ q₂ ∈ S, ∀ u : HQ, norm u = 1 → q₁ = u * q₂ → q₁ = q₂) := by
  classical
  have hp : p.Prime := Fact.out
  obtain ⟨a₀, b₀, _, _, hab₀⟩ := Nat.sq_add_sq_zmodEq p (-1)
  set a : ZMod p := (a₀ : ZMod p)
  set b : ZMod p := (b₀ : ZMod p)
  have hab : a ^ 2 + b ^ 2 = -1 := by
    have h := (ZMod.intCast_eq_intCast_iff _ _ p).mpr hab₀
    simpa [a, b] using h
  -- Choose a canonical prime quaternion π_α for each α : Option (ZMod p)
  choose π u_π hπ_norm hπ_u hπ_mat using fun α : Option (ZMod p) =>
    exists_prime_quat_for_row hp2 hab α
  -- Pairwise non-left-associate property of π_α
  have hπ_nla : ∀ α β : Option (ZMod p), ∀ u : HQ, norm u = 1 → π α = u * π β → α = β := by
    intro α β u hun heq
    have hM := congrArg (matMod p a b) heq
    rw [matMod_mul hp2 hab] at hM
    rcases hπ_u α with hu0 | hu1
    · set c := matMod p a b u 0 0 * u_π β 0 + matMod p a b u 0 1 * u_π β 1
      have h0 : u_π α 0 * rowVec α 0 = c * rowVec β 0 := by
        have h := congrFun (congrFun hM 0) 0
        simp only [Matrix.mul_apply, Fin.sum_univ_two, hπ_mat] at h
        dsimp only [c]; linear_combination h
      have h1 : u_π α 0 * rowVec α 1 = c * rowVec β 1 := by
        have h := congrFun (congrFun hM 0) 1
        simp only [Matrix.mul_apply, Fin.sum_univ_two, hπ_mat] at h
        dsimp only [c]; linear_combination h
      have hc0 : c ≠ 0 := by
        intro hc
        rcases rowVec_ne_zero α with hr0 | hr1
        · rw [hc, zero_mul] at h0; exact mul_ne_zero hu0 hr0 h0
        · rw [hc, zero_mul] at h1; exact mul_ne_zero hu0 hr1 h1
      have hr0' : rowVec α 0 = c * (u_π α 0)⁻¹ * rowVec β 0 := by
        calc rowVec α 0 = (u_π α 0)⁻¹ * (u_π α 0 * rowVec α 0) := by
              rw [← mul_assoc, inv_mul_cancel₀ hu0, one_mul]
          _ = c * (u_π α 0)⁻¹ * rowVec β 0 := by rw [h0]; ring
      have hr1' : rowVec α 1 = c * (u_π α 0)⁻¹ * rowVec β 1 := by
        calc rowVec α 1 = (u_π α 0)⁻¹ * (u_π α 0 * rowVec α 1) := by
              rw [← mul_assoc, inv_mul_cancel₀ hu0, one_mul]
          _ = c * (u_π α 0)⁻¹ * rowVec β 1 := by rw [h1]; ring
      exact rowVec_prop_eq (mul_ne_zero hc0 (inv_ne_zero hu0)) hr0' hr1'
    · set c := matMod p a b u 1 0 * u_π β 0 + matMod p a b u 1 1 * u_π β 1
      have h0 : u_π α 1 * rowVec α 0 = c * rowVec β 0 := by
        have h := congrFun (congrFun hM 1) 0
        simp only [Matrix.mul_apply, Fin.sum_univ_two, hπ_mat] at h
        dsimp only [c]; linear_combination h
      have h1 : u_π α 1 * rowVec α 1 = c * rowVec β 1 := by
        have h := congrFun (congrFun hM 1) 1
        simp only [Matrix.mul_apply, Fin.sum_univ_two, hπ_mat] at h
        dsimp only [c]; linear_combination h
      have hc0 : c ≠ 0 := by
        intro hc
        rcases rowVec_ne_zero α with hr0 | hr1
        · rw [hc, zero_mul] at h0; exact mul_ne_zero hu1 hr0 h0
        · rw [hc, zero_mul] at h1; exact mul_ne_zero hu1 hr1 h1
      have hr0' : rowVec α 0 = c * (u_π α 1)⁻¹ * rowVec β 0 := by
        calc rowVec α 0 = (u_π α 1)⁻¹ * (u_π α 1 * rowVec α 0) := by
              rw [← mul_assoc, inv_mul_cancel₀ hu1, one_mul]
          _ = c * (u_π α 1)⁻¹ * rowVec β 0 := by rw [h0]; ring
      have hr1' : rowVec α 1 = c * (u_π α 1)⁻¹ * rowVec β 1 := by
        calc rowVec α 1 = (u_π α 1)⁻¹ * (u_π α 1 * rowVec α 1) := by
              rw [← mul_assoc, inv_mul_cancel₀ hu1, one_mul]
          _ = c * (u_π α 1)⁻¹ * rowVec β 1 := by rw [h1]; ring
      exact rowVec_prop_eq (mul_ne_zero hc0 (inv_ne_zero hu1)) hr0' hr1'
  -- Helper: matrix U = !![u0*u1, -u0^2; u1^2, -u0*u1] is nonzero when u ≠ 0
  have hU_ne : ∀ u : Fin 2 → ZMod p, (u 0 ≠ 0 ∨ u 1 ≠ 0) →
      (!![u 0 * u 1, -(u 0 ^ 2); u 1 ^ 2, -(u 0 * u 1)] : Matrix (Fin 2) (Fin 2) (ZMod p)) ≠ 0 := by
    intro u hu h0
    rcases hu with h | h
    · have h01 := congrFun (congrFun h0 0) 1
      simp at h01; exact h h01
    · have h10 := congrFun (congrFun h0 1) 0
      simp at h10; exact h h10
  -- Prove by induction on k where e = k + 1, also tracking the rank-1 matrix of q*v*conj q!
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' he
  -- Induction invariant on k: S has ≥ (p-1)*p^k elements, each with q*v*conj q having nonzero mod-p matrix
  -- of the form sc * U(col_q) where col_q is the column vector of matMod q!
  suffices hind : ∀ k : ℕ, ∃ S : Finset HQ,
      (p - 1) * p ^ k ≤ S.card ∧
      (∀ q ∈ S, norm q = p ^ (k + 1) ∧ ¬ intDvd p q ∧ ¬ intDvd p (q * ofVec x y z * conj q) ∧
        ∃ (col : Fin 2 → ZMod p) (sc : ZMod p), (col 0 ≠ 0 ∨ col 1 ≠ 0) ∧ sc ≠ 0 ∧
          matMod p a b (q * ofVec x y z * conj q) =
            sc • !![col 0 * col 1, -(col 0 ^ 2); col 1 ^ 2, -(col 0 * col 1)] ∧
          ∃ rw_ : Fin 2 → ZMod p, (rw_ 0 ≠ 0 ∨ rw_ 1 ≠ 0) ∧ ∀ i j, matMod p a b q i j = col i * rw_ j) ∧
      (∀ q₁ ∈ S, ∀ q₂ ∈ S, ∀ u : HQ, norm u = 1 → q₁ = u * q₂ → q₁ = q₂) by
    obtain ⟨S, hcard, hprop, hnla⟩ := hind k
    refine ⟨S, ?_, fun q hq => ⟨(hprop q hq).1, (hprop q hq).2.1, (hprop q hq).2.2.1⟩, hnla⟩
    have htot : Nat.totient (p ^ (k + 1)) = (p - 1) * p ^ k := by
      rw [Nat.totient_prime_pow hp (Nat.succ_pos k)]; simp [mul_comm]
    rw [htot]; exact hcard
  intro k
  induction k with
  | zero =>
    let Mv := matMod p a b (ofVec x y z)
    have hMv_ne : Mv ≠ 0 := by
      intro h; exact hprim ((matMod_eq_zero_iff hp2 hab _).mp h)
    have hMv_tr : Mv 0 0 + Mv 1 1 = 0 := by
      simp [Mv, matMod, ofVec]
    let good := Finset.univ.filter fun α : Option (ZMod p) =>
      -Mv 0 1 * rowVec α 0 ^ 2 + 2 * Mv 0 0 * rowVec α 0 * rowVec α 1 + Mv 1 0 * rowVec α 1 ^ 2 ≠ 0
    have hgood_card : p - 1 ≤ good.card := card_good_first_step hp2 Mv hMv_ne hMv_tr
    refine ⟨good.image π, ?_, ?_, ?_⟩
    · rw [Finset.card_image_of_injective good (fun α β h => hπ_nla α β 1 norm_one (by simpa using h))]
      simpa using hgood_card
    · intro q hq
      rw [Finset.mem_image] at hq
      obtain ⟨α, hα, rfl⟩ := hq
      have hqval : -Mv 0 1 * rowVec α 0 ^ 2 + 2 * Mv 0 0 * rowVec α 0 * rowVec α 1 +
          Mv 1 0 * rowVec α 1 ^ 2 ≠ 0 := (Finset.mem_filter.mp hα).2
      have hconj_mat : matMod p a b (π α * ofVec x y z * conj (π α)) =
          (-Mv 0 1 * rowVec α 0 ^ 2 + 2 * Mv 0 0 * rowVec α 0 * rowVec α 1 +
            Mv 1 0 * rowVec α 1 ^ 2) •
          !![u_π α 0 * u_π α 1, -(u_π α 0 ^ 2); u_π α 1 ^ 2, -(u_π α 0 * u_π α 1)] := by
        rw [matMod_mul hp2 hab, matMod_mul hp2 hab, matMod_conj]
        exact rank_one_conj_formula (matMod p a b (π α)) Mv (u_π α) (rowVec α) (hπ_mat α) hMv_tr
      have hπ_prim : ¬ intDvd p (π α) := by
        rw [← matMod_eq_zero_iff hp2 hab]
        intro h0
        rcases hπ_u α with hu | hu <;> rcases rowVec_ne_zero α with hr | hr
        · exact mul_ne_zero hu hr (by rw [← hπ_mat α 0 0, h0]; rfl)
        · exact mul_ne_zero hu hr (by rw [← hπ_mat α 0 1, h0]; rfl)
        · exact mul_ne_zero hu hr (by rw [← hπ_mat α 1 0, h0]; rfl)
        · exact mul_ne_zero hu hr (by rw [← hπ_mat α 1 1, h0]; rfl)
      have hw_prim : ¬ intDvd p (π α * ofVec x y z * conj (π α)) := by
        rw [← matMod_eq_zero_iff hp2 hab, hconj_mat]
        intro h0
        exact hU_ne (u_π α) (hπ_u α) ((smul_eq_zero.mp h0).resolve_left hqval)
      exact ⟨by simpa using hπ_norm α, hπ_prim, hw_prim, u_π α, _, hπ_u α, hqval, hconj_mat,
        rowVec α, rowVec_ne_zero α, hπ_mat α⟩
    · intro q₁ hq₁ q₂ hq₂ u hun heq
      rw [Finset.mem_image] at hq₁ hq₂
      obtain ⟨α₁, _, rfl⟩ := hq₁
      obtain ⟨α₂, _, rfl⟩ := hq₂
      rw [hπ_nla α₁ α₂ u hun heq]
  | succ k ih =>
    obtain ⟨S, hScard, hSprop, hSnla⟩ := ih
    -- For each q ∈ S, choose col_q, sc_q, rw_q from hSprop
    let goodNext (q : HQ) (hq : q ∈ S) : Finset (Option (ZMod p)) :=
      let col := (hSprop q hq).2.2.2.choose
      Finset.univ.filter fun α : Option (ZMod p) => rowVec α 0 * col 0 + rowVec α 1 * col 1 ≠ 0
    let pairs := S.attach.sigma fun q => goodNext q.1 q.2
    let f : ((q : {x // x ∈ S}) × Option (ZMod p)) → HQ := fun t => π t.2 * t.1.1
    -- Every element of pairs produces a valid next-level quaternion
    have hpair_prop : ∀ t ∈ pairs,
        norm (f t) = p ^ (k + 2) ∧ ¬ intDvd p (f t) ∧ ¬ intDvd p (f t * ofVec x y z * conj (f t)) ∧
        ∃ (col : Fin 2 → ZMod p) (sc : ZMod p), (col 0 ≠ 0 ∨ col 1 ≠ 0) ∧ sc ≠ 0 ∧
          matMod p a b (f t * ofVec x y z * conj (f t)) =
            sc • !![col 0 * col 1, -(col 0 ^ 2); col 1 ^ 2, -(col 0 * col 1)] ∧
          ∃ rw_ : Fin 2 → ZMod p, (rw_ 0 ≠ 0 ∨ rw_ 1 ≠ 0) ∧ ∀ i j, matMod p a b (f t) i j = col i * rw_ j := by
      intro t ht
      rcases t with ⟨⟨q, hq⟩, α⟩
      have hα : α ∈ goodNext q hq := (Finset.mem_sigma.mp ht).2
      dsimp only [f]
      have hq_norm := (hSprop q hq).1
      set col := (hSprop q hq).2.2.2.choose
      have hcol_spec := (hSprop q hq).2.2.2.choose_spec
      obtain ⟨sc, hcol_ne, hsc_ne, hqv_mat, rw_, hrw_ne, hq_mat⟩ := hcol_spec
      have hdot_ne : rowVec α 0 * col 0 + rowVec α 1 * col 1 ≠ 0 := (Finset.mem_filter.mp hα).2
      set dot := rowVec α 0 * col 0 + rowVec α 1 * col 1
      -- Matrix of π α * q is (dot • u_π α) * rw_ᵀ
      have hprod_mat : ∀ i j, matMod p a b (π α * q) i j = u_π α i * (dot * rw_ j) := by
        intro i j
        rw [matMod_mul hp2 hab]
        simp only [Matrix.mul_apply, Fin.sum_univ_two, hπ_mat, hq_mat]
        dsimp only [dot]; ring
      -- Matrix of (π α * q) * v * conj (π α * q) = π α * (q * v * conj q) * conj (π α)
      have hconj_eq : (π α * q) * ofVec x y z * conj (π α * q) =
          π α * (q * ofVec x y z * conj q) * conj (π α) := by
        rw [conj_mul]; noncomm_ring
      have hconj_mat : matMod p a b ((π α * q) * ofVec x y z * conj (π α * q)) =
          (sc * dot ^ 2) • !![u_π α 0 * u_π α 1, -(u_π α 0 ^ 2); u_π α 1 ^ 2, -(u_π α 0 * u_π α 1)] := by
        rw [hconj_eq, matMod_mul hp2 hab, matMod_mul hp2 hab, matMod_conj, hqv_mat]
        set M := sc • (!![col 0 * col 1, -(col 0 ^ 2); col 1 ^ 2, -(col 0 * col 1)] : Matrix (Fin 2) (Fin 2) (ZMod p))
        have hMtr : M 0 0 + M 1 1 = 0 := by simp [M]
        have hform := rank_one_conj_formula (matMod p a b (π α)) M (u_π α) (rowVec α) (hπ_mat α) hMtr
        rw [hform]
        congr 1
        simp only [M, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val',
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue]
        dsimp only [dot]; ring
      have hnorm : norm (π α * q) = p ^ (k + 2) := by
        rw [norm_mul, hπ_norm, hq_norm, ← pow_succ']
      have hprim_pq : ¬ intDvd p (π α * q) := by
        rw [← matMod_eq_zero_iff hp2 hab]
        intro h0
        rcases hπ_u α with hu | hu <;> rcases hrw_ne with hr | hr
        · exact mul_ne_zero hu (mul_ne_zero hdot_ne hr) (by rw [← hprod_mat 0 0, h0]; rfl)
        · exact mul_ne_zero hu (mul_ne_zero hdot_ne hr) (by rw [← hprod_mat 0 1, h0]; rfl)
        · exact mul_ne_zero hu (mul_ne_zero hdot_ne hr) (by rw [← hprod_mat 1 0, h0]; rfl)
        · exact mul_ne_zero hu (mul_ne_zero hdot_ne hr) (by rw [← hprod_mat 1 1, h0]; rfl)
      have hprim_w : ¬ intDvd p ((π α * q) * ofVec x y z * conj (π α * q)) := by
        rw [← matMod_eq_zero_iff hp2 hab, hconj_mat]
        intro h0
        exact hU_ne (u_π α) (hπ_u α) ((smul_eq_zero.mp h0).resolve_left (mul_ne_zero hsc_ne (pow_ne_zero 2 hdot_ne)))
      refine ⟨hnorm, hprim_pq, hprim_w, u_π α, sc * dot ^ 2, hπ_u α,
        mul_ne_zero hsc_ne (pow_ne_zero 2 hdot_ne), hconj_mat, fun j => dot * rw_ j, ?_, hprod_mat⟩
      rcases hrw_ne with h0 | h1
      · exact Or.inl (mul_ne_zero hdot_ne h0)
      · exact Or.inr (mul_ne_zero hdot_ne h1)
    -- Pairwise non-left-associate on pairs -> also implies f is injective on pairs!
    have hpair_nla : ∀ t₁ ∈ pairs, ∀ t₂ ∈ pairs, ∀ u : HQ, norm u = 1 →
        f t₁ = u * f t₂ → t₁ = t₂ := by
      intro t₁ ht₁ t₂ ht₂ u hun heq
      rcases t₁ with ⟨⟨q₁, hq₁⟩, α₁⟩
      rcases t₂ with ⟨⟨q₂, hq₂⟩, α₂⟩
      dsimp only [f] at heq
      -- Take conjugate: conj q₁ * conj (π α₁) = conj q₂ * (conj (π α₂) * conj u)
      have hc : conj (π α₁ * q₁) = conj q₁ * conj (π α₁) := conj_mul _ _
      have hc2 : conj (π α₁ * q₁) = conj q₂ * (conj (π α₂) * conj u) := by
        rw [heq, conj_mul, conj_mul, mul_assoc]
      have hodd : Odd (p ^ (k + 1)) := Odd.pow (hp.odd_of_ne_two hp2)
      have hprim_c : ∀ l : ℕ, l.Prime → l ∣ p ^ (k + 1) → ¬ intDvd l (conj (π α₁ * q₁)) := by
        intro l hl hldvd ⟨t, ht⟩
        have hlp : l = p := (Nat.prime_dvd_prime_iff_eq hl hp).mp (hl.dvd_of_dvd_pow hldvd)
        subst hlp
        apply (hpair_prop ⟨⟨q₁, hq₁⟩, α₁⟩ ht₁).2.1
        refine ⟨conj t, ?_⟩
        have := congrArg conj ht
        rw [conj_conj, conj_mul, conj_ofInt, mul_ofInt] at this; exact this
      obtain ⟨u₀, hu₀n, hq2c⟩ := unique_left_divisor hodd hprim_c
        ⟨conj (π α₁), hc⟩ ⟨conj (π α₂) * conj u, hc2⟩
        (by rw [norm_conj, (hSprop q₁ hq₁).1]) (by rw [norm_conj, (hSprop q₂ hq₂).1])
      have hq2eq : q₂ = conj u₀ * q₁ := by
        have := congrArg conj hq2c
        rw [conj_conj, conj_mul, conj_conj] at this; exact this
      have hqeq : q₂ = q₁ := hSnla q₂ hq₂ q₁ hq₁ (conj u₀) (by rwa [norm_conj]) hq2eq
      rcases hqeq with rfl
      have hq1ne : q₂ ≠ 0 := fun h => by
        have := (hSprop q₂ hq₁).1; rw [h, (norm_eq_zero_iff 0).mpr rfl] at this
        exact pow_ne_zero _ hp.ne_zero this.symm
      have hπeq : π α₁ = u * π α₂ :=
        mul_right_cancel_of_ne_zero hq1ne (by rw [heq, mul_assoc])
      have hαeq : α₁ = α₂ := hπ_nla α₁ α₂ u hun hπeq
      subst hαeq; rfl
    have hfinj : Set.InjOn f pairs := fun t₁ ht₁ t₂ ht₂ heq =>
      hpair_nla t₁ ht₁ t₂ ht₂ 1 norm_one (by simpa using heq)
    refine ⟨pairs.image f, ?_, ?_, ?_⟩
    · rw [Finset.card_image_of_injOn hfinj, Finset.card_sigma]
      have hge : ∀ q ∈ S.attach, p ≤ (goodNext q.1 q.2).card := fun q _ =>
        card_good_next_step _ (hSprop q.1 q.2).2.2.2.choose_spec.choose_spec.1
      calc (p - 1) * p ^ (k + 1) = (p - 1) * p ^ k * p := by ring
        _ ≤ S.card * p := Nat.mul_le_mul_right p hScard
        _ = ∑ _q ∈ S.attach, p := by rw [Finset.sum_const, Finset.card_attach, smul_eq_mul]
        _ ≤ ∑ q ∈ S.attach, (goodNext q.1 q.2).card := Finset.sum_le_sum hge
    · intro q hq
      rw [Finset.mem_image] at hq
      obtain ⟨t, ht, rfl⟩ := hq
      exact hpair_prop t ht
    · intro q₁ hq₁ q₂ hq₂ u hun heq
      rw [Finset.mem_image] at hq₁ hq₂
      obtain ⟨t₁, ht₁, rfl⟩ := hq₁
      obtain ⟨t₂, ht₂, rfl⟩ := hq₂
      rw [hpair_nla t₁ ht₁ t₂ ht₂ u hun heq]

/-- Multiplying a pure vector `v` by `q * · * conj q` with `gcd(p, norm q) = 1` preserves `¬ intDvd p`. -/
private lemma not_intDvd_conj_of_coprime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {q v : HQ} (hcop : Nat.Coprime p (norm q)) (hv : ¬ intDvd p v) :
    ¬ intDvd p (q * v * conj q) := by
  intro ⟨t, ht⟩
  have hodd : Odd p := hp.odd_of_ne_two hp2
  have h1 : ofInt ((norm q : ℤ) ^ 2) * v = ofInt (p : ℤ) * (conj q * t * q) := by
    calc ofInt ((norm q : ℤ) ^ 2) * v
        = ofInt (norm q : ℤ) * (v * ofInt (norm q : ℤ)) := by
            rw [mul_ofInt, ← mul_assoc, ofInt_mul_ofInt]; ring_nf
      _ = (conj q * q) * (v * (conj q * q)) := by rw [conj_mul_self]
      _ = conj q * (q * v * conj q) * q := by noncomm_ring
      _ = conj q * (ofInt (p : ℤ) * t) * q := by rw [ht]
      _ = ofInt (p : ℤ) * (conj q * t * q) := by
            rw [← mul_assoc (conj q), mul_ofInt]; noncomm_ring
  rw [ofInt_mul, ofInt_mul] at h1
  have hcopZ : IsCoprime (p : ℤ) ((norm q : ℤ) ^ 2) := by
    have : Nat.Coprime p (norm q ^ 2) := hcop.pow_right 2
    simpa [Nat.cast_pow] using this.isCoprime
  have hdiv : ∀ z w : ℤ, (norm q : ℤ) ^ 2 * z = (p : ℤ) * w → (p : ℤ) ∣ z := fun z w h =>
    hcopZ.dvd_of_dvd_mul_left ⟨w, h⟩
  apply hv
  rw [intDvd_iff_coords p v hodd]
  exact ⟨hdiv _ _ (congrArg HQ.a h1), hdiv _ _ (congrArg HQ.b h1),
    hdiv _ _ (congrArg HQ.c h1), hdiv _ _ (congrArg HQ.d h1)⟩

/-- General odd `s` lifting: for odd `s ≥ 1` and pure vector `v = ofVec x y z` not divisible by any
prime dividing `s`, there exist `≥ φ(s)` pairwise non-left-associate Hurwitz quaternions `q` of norm `s`
such that `q * v * conj q` is not divisible by any prime dividing `s`. -/
lemma exists_odd_lifts {s : ℕ} (hs : Odd s) :
    ∀ (x y z : ℤ), (∀ p : ℕ, p.Prime → p ∣ s → ¬ intDvd p (ofVec x y z)) →
      ∃ S : Finset HQ,
        Nat.totient s ≤ S.card ∧
        (∀ q ∈ S, norm q = s ∧ ∀ p : ℕ, p.Prime → p ∣ s → ¬ intDvd p (q * ofVec x y z * conj q)) ∧
        (∀ q₁ ∈ S, ∀ q₂ ∈ S, ∀ u : HQ, norm u = 1 → q₁ = u * q₂ → q₁ = q₂) := by
  classical
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro x y z hprim
    by_cases hs1 : s = 1
    · subst hs1
      refine ⟨{1}, by simp, ?_, by simp⟩
      intro q hq; rw [Finset.mem_singleton.mp hq]
      exact ⟨norm_one, fun p hp hp1 => absurd hp1 hp.not_dvd_one⟩
    · have hspos : 0 < s := by obtain ⟨k, rfl⟩ := hs; omega
      obtain ⟨p, hp, hps⟩ := Nat.exists_prime_and_dvd hs1
      haveI : Fact p.Prime := ⟨hp⟩
      have hp2 : p ≠ 2 := by
        intro h; subst h; obtain ⟨k, hk⟩ := hps; obtain ⟨m, hm⟩ := hs; omega
      set e := s.factorization p
      have he : 1 ≤ e := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp
        ((Nat.support_factorization s).symm ▸ Nat.mem_primeFactors.mpr ⟨hp, hps, hspos.ne'⟩))
      have hpe_dvd : p ^ e ∣ s := Nat.ordProj_dvd s p
      obtain ⟨s', hs'eq⟩ := hpe_dvd
      have hp_ndvd_s' : ¬ p ∣ s' := by
        intro h
        have h1 : p ^ (e + 1) ∣ s := by rw [hs'eq, pow_succ]; exact mul_dvd_mul_left (p ^ e) h
        have hle := (hp.pow_dvd_iff_le_factorization hspos.ne').mp h1
        omega
      have hcop : Nat.Coprime (p ^ e) s' :=
        (hp.coprime_iff_not_dvd.mpr hp_ndvd_s').pow_left e
      have hs'odd : Odd s' := by
        rcases Nat.even_or_odd s' with ⟨k, rfl⟩ | h
        · obtain ⟨m, hm⟩ := hs; rw [hs'eq] at hm
          have : p ^ e * (k + k) = 2 * (p ^ e * k) := by ring
          omega
        · exact h
      have hs'lt : s' < s := by
        have hpe_gt : 1 < p ^ e := one_lt_pow₀ hp.one_lt (by omega)
        have hs'pos : 0 < s' := by obtain ⟨k, rfl⟩ := hs'odd; omega
        rw [hs'eq]; nlinarith
      -- Apply IH to s'
      have hprim_s' : ∀ l : ℕ, l.Prime → l ∣ s' → ¬ intDvd l (ofVec x y z) := fun l hl hls' =>
        hprim l hl (hs'eq ▸ dvd_mul_of_dvd_right hls' (p ^ e))
      obtain ⟨S', hS'card, hS'prop, hS'nla⟩ := ih s' hs'lt hs'odd x y z hprim_s'
      -- For each q' ∈ S', q' * v * conj q' = ofVec x' y' z' is primitive at p -> apply exists_prime_pow_lifts
      have hlift_for : ∀ q' ∈ S', ∃ Sp : Finset HQ,
          Nat.totient (p ^ e) ≤ Sp.card ∧
          (∀ qp ∈ Sp, norm qp = p ^ e ∧ ¬ intDvd p qp ∧
            ¬ intDvd p ((qp * q') * ofVec x y z * conj (qp * q'))) ∧
          (∀ qp₁ ∈ Sp, ∀ qp₂ ∈ Sp, ∀ u : HQ, norm u = 1 → qp₁ = u * qp₂ → qp₁ = qp₂) := by
        intro q' hq'
        obtain ⟨x', y', z', hv'⟩ := conj_ofVec_is_ofVec q' x y z
        have hprim_p' : ¬ intDvd p (ofVec x' y' z') := by
          rw [← hv']
          exact not_intDvd_conj_of_coprime hp hp2
            (by rw [(hS'prop q' hq').1]; exact hp.coprime_iff_not_dvd.mpr hp_ndvd_s')
            (hprim p hp hps)
        obtain ⟨Sp, hSpc, hSpp, hSpn⟩ := exists_prime_pow_lifts hp2 e he x' y' z' hprim_p'
        refine ⟨Sp, hSpc, fun qp hqp => ⟨(hSpp qp hqp).1, (hSpp qp hqp).2.1, ?_⟩, hSpn⟩
        have hconj : (qp * q') * ofVec x y z * conj (qp * q') = qp * ofVec x' y' z' * conj qp := by
          rw [conj_mul, ← hv']; noncomm_ring
        rw [hconj]; exact (hSpp qp hqp).2.2
      choose Sp hSp_card hSp_prop hSp_nla using hlift_for
      let pairs := S'.attach.sigma fun q' => Sp q'.1 q'.2
      let f : ((q' : {x // x ∈ S'}) × HQ) → HQ := fun t => t.2 * t.1.1
      -- Helper: ¬ intDvd l (qp * q') for all l ∣ s'
      have hpair_prim_s' : ∀ t ∈ pairs, ∀ l : ℕ, l.Prime → l ∣ s' →
          ¬ intDvd l (f t * ofVec x y z * conj (f t)) := by
        intro t ht l hl hls'
        rcases t with ⟨⟨q', hq'⟩, qp⟩
        have hqp : qp ∈ Sp q' hq' := (Finset.mem_sigma.mp ht).2
        dsimp only [f]
        have hl2 : l ≠ 2 := by
          intro h; subst h; obtain ⟨k, hk⟩ := hls'; obtain ⟨m, hm⟩ := hs'odd; omega
        have hl_ne_p : l ≠ p := fun h => hp_ndvd_s' (h ▸ hls')
        have hcop_l : Nat.Coprime l (norm qp) := by
          rw [(hSp_prop q' hq' qp hqp).1]
          exact ((Nat.coprime_primes hl hp).mpr hl_ne_p).pow_right e
        have hconj : (qp * q') * ofVec x y z * conj (qp * q') =
            qp * (q' * ofVec x y z * conj q') * conj qp := by
          rw [conj_mul]; noncomm_ring
        rw [hconj]
        exact not_intDvd_conj_of_coprime hl hl2 hcop_l ((hS'prop q' hq').2 l hl hls')
      -- Pairwise non-left-associate on pairs
      have hpair_nla : ∀ t₁ ∈ pairs, ∀ t₂ ∈ pairs, ∀ u : HQ, norm u = 1 →
          f t₁ = u * f t₂ → t₁ = t₂ := by
        intro t₁ ht₁ t₂ ht₂ u hun heq
        rcases t₁ with ⟨⟨q₁', hq₁'⟩, qp₁⟩
        rcases t₂ with ⟨⟨q₂', hq₂'⟩, qp₂⟩
        have hqp₁ : qp₁ ∈ Sp q₁' hq₁' := (Finset.mem_sigma.mp ht₁).2
        have hqp₂ : qp₂ ∈ Sp q₂' hq₂' := (Finset.mem_sigma.mp ht₂).2
        dsimp only [f] at heq
        -- conj (qp₁ * q₁') = conj q₁' * conj qp₁ = conj q₂' * (conj qp₂ * conj u)
        have hc1 : conj (qp₁ * q₁') = conj q₁' * conj qp₁ := conj_mul _ _
        have hc2 : conj (qp₁ * q₁') = conj q₂' * (conj qp₂ * conj u) := by
          rw [heq, conj_mul, conj_mul, mul_assoc]
        have hprim_c : ∀ l : ℕ, l.Prime → l ∣ s' → ¬ intDvd l (conj (qp₁ * q₁')) := by
          intro l hl hls' ⟨t, ht⟩
          apply hpair_prim_s' ⟨⟨q₁', hq₁'⟩, qp₁⟩ ht₁ l hl hls'
          have h1 : qp₁ * q₁' = ofInt (l : ℤ) * conj t := by
            have := congrArg conj ht
            rw [conj_conj, conj_mul, conj_ofInt, mul_ofInt] at this; exact this
          refine ⟨conj t * ofVec x y z * conj (qp₁ * q₁'), ?_⟩
          dsimp only [f]; rw [h1]; noncomm_ring
        obtain ⟨u₀, hu₀n, hq2c⟩ := unique_left_divisor hs'odd hprim_c
          ⟨conj qp₁, hc1⟩ ⟨conj qp₂ * conj u, hc2⟩
          (by rw [norm_conj, (hS'prop q₁' hq₁').1]) (by rw [norm_conj, (hS'prop q₂' hq₂').1])
        have hq2eq : q₂' = conj u₀ * q₁' := by
          have := congrArg conj hq2c
          rw [conj_conj, conj_mul, conj_conj] at this; exact this
        have hqeq : q₂' = q₁' := hS'nla q₂' hq₂' q₁' hq₁' (conj u₀) (by rwa [norm_conj]) hq2eq
        rcases hqeq with rfl
        have hq1ne : q₂' ≠ 0 := fun h => by
          have := (hS'prop q₂' hq₁').1; rw [h, (norm_eq_zero_iff 0).mpr rfl] at this
          obtain ⟨k, hk⟩ := hs'odd; omega
        have hqpeq : qp₁ = u * qp₂ :=
          mul_right_cancel_of_ne_zero hq1ne (by rw [heq, mul_assoc])
        have hqpeq' : qp₁ = qp₂ := hSp_nla q₂' hq₁' qp₁ hqp₁ qp₂ hqp₂ u hun hqpeq
        subst hqpeq'; rfl
      have hfinj : Set.InjOn f pairs := fun t₁ ht₁ t₂ ht₂ heq =>
        hpair_nla t₁ ht₁ t₂ ht₂ 1 norm_one (by simpa using heq)
      refine ⟨pairs.image f, ?_, ?_, ?_⟩
      · rw [Finset.card_image_of_injOn hfinj, Finset.card_sigma, hs'eq, Nat.totient_mul hcop]
        calc Nat.totient (p ^ e) * Nat.totient s'
            = Nat.totient s' * Nat.totient (p ^ e) := mul_comm _ _
          _ ≤ S'.card * Nat.totient (p ^ e) := Nat.mul_le_mul_right _ hS'card
          _ = ∑ _q' ∈ S'.attach, Nat.totient (p ^ e) := by
                rw [Finset.sum_const, Finset.card_attach, smul_eq_mul]
          _ ≤ ∑ q' ∈ S'.attach, (Sp q'.1 q'.2).card :=
                Finset.sum_le_sum fun q' _ => hSp_card q'.1 q'.2
      · intro q hq
        rw [Finset.mem_image] at hq
        obtain ⟨t, ht, rfl⟩ := hq
        rcases t with ⟨⟨q', hq'⟩, qp⟩
        have hqp : qp ∈ Sp q' hq' := (Finset.mem_sigma.mp ht).2
        refine ⟨by dsimp only [f]; rw [norm_mul, (hSp_prop q' hq' qp hqp).1, (hS'prop q' hq').1, ← hs'eq], ?_⟩
        intro l hl hls
        rw [hs'eq] at hls
        rcases hl.dvd_mul.mp hls with hlpe | hls'
        · have hlp : l = p := (Nat.prime_dvd_prime_iff_eq hl hp).mp (hl.dvd_of_dvd_pow hlpe)
          subst hlp; exact (hSp_prop q' hq' qp hqp).2.2
        · exact hpair_prim_s' ⟨⟨q', hq'⟩, qp⟩ ht l hl hls'
      · intro q₁ hq₁ q₂ hq₂ u hun heq
        rw [Finset.mem_image] at hq₁ hq₂
        obtain ⟨t₁, ht₁, rfl⟩ := hq₁
        obtain ⟨t₂, ht₂, rfl⟩ := hq₂
        rw [hpair_nla t₁ ht₁ t₂ ht₂ u hun heq]

/-- Finset of all signed integer representations `(x, y, z) ∈ ℤ³` with `x² + y² + z² = m`. -/
noncomputable def rep3Z (m : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  let box := Finset.Icc (-(m : ℤ)) (m : ℤ)
  (box ×ˢ (box ×ˢ box)).filter fun v => v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 = (m : ℤ)

lemma mem_rep3Z_iff (m : ℕ) (v : ℤ × ℤ × ℤ) :
    v ∈ rep3Z m ↔ v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 = (m : ℤ) := by
  simp only [rep3Z, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, and_iff_right_iff_imp]
  intro h
  have h1 : -(m : ℤ) ≤ v.1 ∧ v.1 ≤ (m : ℤ) := by
    have hsq : v.1 ^ 2 ≤ (m : ℤ) := by nlinarith [sq_nonneg v.2.1, sq_nonneg v.2.2]
    exact ⟨by nlinarith [sq_nonneg (v.1 + 1)], by nlinarith [sq_nonneg (v.1 - 1)]⟩
  have h2 : -(m : ℤ) ≤ v.2.1 ∧ v.2.1 ≤ (m : ℤ) := by
    have hsq : v.2.1 ^ 2 ≤ (m : ℤ) := by nlinarith [sq_nonneg v.1, sq_nonneg v.2.2]
    exact ⟨by nlinarith [sq_nonneg (v.2.1 + 1)], by nlinarith [sq_nonneg (v.2.1 - 1)]⟩
  have h3 : -(m : ℤ) ≤ v.2.2 ∧ v.2.2 ≤ (m : ℤ) := by
    have hsq : v.2.2 ^ 2 ≤ (m : ℤ) := by nlinarith [sq_nonneg v.1, sq_nonneg v.2.1]
    exact ⟨by nlinarith [sq_nonneg (v.2.2 + 1)], by nlinarith [sq_nonneg (v.2.2 - 1)]⟩
  exact ⟨h1, h2, h3⟩

/-- Main Hurwitz quaternion lifting theorem: for squarefree `d` and odd `s`,
`(rep3Z d).card * Nat.totient s ≤ (rep3Z (d * s ^ 2)).card`. -/
theorem r3_mul_sq_ge_mul_totient {d s : ℕ} (hd_sf : Squarefree d) (hs : Odd s) :
    (rep3Z d).card * Nat.totient s ≤ (rep3Z (d * s ^ 2)).card := by
  classical
  -- Every v ∈ rep3Z d is not divisible by any prime p (since d is squarefree!)
  have hprim_v : ∀ v ∈ rep3Z d, ∀ p : ℕ, p.Prime → p ∣ s → ¬ intDvd p (ofVec v.1 v.2.1 v.2.2) := by
    intro v hv p hp hps ⟨t, ht⟩
    have hnd : norm (ofVec v.1 v.2.1 v.2.2) = d := by
      have h1 := norm_ofVec v.1 v.2.1 v.2.2
      rw [(mem_rep3Z_iff d v).mp hv] at h1
      exact_mod_cast h1
    have hsq : p ^ 2 ∣ d := by
      rw [← hnd, ht, norm_mul, norm_ofInt]
      exact dvd_mul_right _ _
    exact hp.not_isUnit (hd_sf p (by simpa [sq] using hsq))
  -- For each v ∈ rep3Z d, get S(v) of size ≥ φ(s) pairwise non-left-associate
  choose S hScard hSprop hSnla using fun (v : {x // x ∈ rep3Z d}) =>
    exists_odd_lifts hs v.1.1 v.1.2.1 v.1.2.2 (hprim_v v.1 v.2)
  -- Expand S(v) by left multiplication by the 24 Hurwitz units -> T(v) of size ≥ 24 * φ(s)
  let T (v : {x // x ∈ rep3Z d}) : Finset HQ := (unitsFinset ×ˢ S v).image fun p => p.1 * p.2
  have hTcard : ∀ v : {x // x ∈ rep3Z d}, 24 * Nat.totient s ≤ (T v).card := by
    intro v
    have hinj : Set.InjOn (fun p : HQ × HQ => p.1 * p.2) ((unitsFinset ×ˢ S v : Finset (HQ × HQ)) : Set (HQ × HQ)) := by
      intro p₁ hp₁ p₂ hp₂ heq
      rw [Finset.mem_coe, Finset.mem_product] at hp₁ hp₂
      have hu₁ : norm p₁.1 = 1 := (mem_unitsFinset_iff _).mp hp₁.1
      have hu₂ : norm p₂.1 = 1 := (mem_unitsFinset_iff _).mp hp₂.1
      dsimp only at heq
      have hq2eq : p₂.2 = (conj p₂.1 * p₁.1) * p₁.2 := by
        calc p₂.2 = (conj p₂.1 * p₂.1) * p₂.2 := by rw [conj_mul_self, hu₂, Nat.cast_one, ofInt_one, one_mul]
          _ = conj p₂.1 * (p₂.1 * p₂.2) := mul_assoc _ _ _
          _ = conj p₂.1 * (p₁.1 * p₁.2) := by rw [heq]
          _ = (conj p₂.1 * p₁.1) * p₁.2 := (mul_assoc _ _ _).symm
      have h2eq : p₂.2 = p₁.2 := hSnla v p₂.2 hp₂.2 p₁.2 hp₁.2 (conj p₂.1 * p₁.1)
        (by rw [norm_mul, norm_conj, hu₂, hu₁, mul_one]) hq2eq
      have hq1ne : p₁.2 ≠ 0 := fun h => by
        have := (hSprop v p₁.2 hp₁.2).1; rw [h, (norm_eq_zero_iff 0).mpr rfl] at this
        obtain ⟨k, hk⟩ := hs; omega
      have h1eq : p₁.1 = p₂.1 := mul_right_cancel_of_ne_zero hq1ne (by rw [heq, h2eq])
      exact Prod.ext h1eq h2eq.symm
    rw [Finset.card_image_of_injOn hinj, Finset.card_product, card_unitsFinset]
    exact Nat.mul_le_mul_left 24 (hScard v)
  have hTprop : ∀ (v : {x // x ∈ rep3Z d}) (q : HQ), q ∈ T v →
      norm q = s ∧ ∀ p : ℕ, p.Prime → p ∣ s → ¬ intDvd p (q * ofVec v.1.1 v.1.2.1 v.1.2.2 * conj q) := by
    intro v q hq
    rw [Finset.mem_image] at hq
    obtain ⟨⟨u, q₀⟩, hmem, rfl⟩ := hq
    rw [Finset.mem_product] at hmem
    have hun : norm u = 1 := (mem_unitsFinset_iff _).mp hmem.1
    refine ⟨by rw [norm_mul, hun, one_mul, (hSprop v q₀ hmem.2).1], ?_⟩
    intro p hp hps ⟨t, ht⟩
    apply (hSprop v q₀ hmem.2).2 p hp hps
    refine ⟨conj u * t * u, ?_⟩
    have huc : conj u * u = 1 := by rw [conj_mul_self, hun, Nat.cast_one, ofInt_one]
    have hcu : u * conj u = 1 := by rw [mul_conj_self, hun, Nat.cast_one, ofInt_one]
    calc q₀ * ofVec v.1.1 v.1.2.1 v.1.2.2 * conj q₀
        = (conj u * u) * (q₀ * ofVec v.1.1 v.1.2.1 v.1.2.2 * conj q₀) * (conj u * u) := by
            rw [huc, one_mul, mul_one]
      _ = conj u * ((u * q₀) * ofVec v.1.1 v.1.2.1 v.1.2.2 * conj (u * q₀)) * u := by
            rw [conj_mul]; noncomm_ring
      _ = conj u * (ofInt (p : ℤ) * t) * u := by rw [ht]
      _ = ofInt (p : ℤ) * (conj u * t * u) := by
            rw [← mul_assoc (conj u), mul_ofInt]; noncomm_ring
  -- Define total domain and map Φ : Σ v, T v → rep3Z (d * s^2)
  let Dom := (rep3Z d).attach.sigma T
  let Φ : ((v : {x // x ∈ rep3Z d}) × HQ) → ℤ × ℤ × ℤ := fun t =>
    let w := t.2 * ofVec t.1.1.1 t.1.1.2.1 t.1.1.2.2 * conj t.2
    (w.b / 2, w.c / 2, w.d / 2)
  have hΦ_vec : ∀ t : ((v : {x // x ∈ rep3Z d}) × HQ),
      ofVec (Φ t).1 (Φ t).2.1 (Φ t).2.2 = t.2 * ofVec t.1.1.1 t.1.1.2.1 t.1.1.2.2 * conj t.2 := by
    intro t
    obtain ⟨x', y', z', h⟩ := conj_ofVec_is_ofVec t.2 t.1.1.1 t.1.1.2.1 t.1.1.2.2
    dsimp only [Φ]
    rw [h]
    apply HQ.ext <;> simp [ofVec]
  have hΦ_mem : ∀ t ∈ Dom, Φ t ∈ rep3Z (d * s ^ 2) := by
    intro t ht
    have hqt : t.2 ∈ T t.1 := (Finset.mem_sigma.mp ht).2
    rw [mem_rep3Z_iff, ← norm_ofVec, hΦ_vec]
    have hnd : norm (ofVec t.1.1.1 t.1.1.2.1 t.1.1.2.2) = d := by
      have h1 := norm_ofVec t.1.1.1 t.1.1.2.1 t.1.1.2.2
      rw [(mem_rep3Z_iff d t.1.1).mp t.1.2] at h1
      exact_mod_cast h1
    rw [norm_mul, norm_mul, norm_conj, (hTprop t.1 t.2 hqt).1, hnd]
    push_cast; ring
  -- Bound every fiber size by ≤ 24 using unique_left_divisor!
  have hfiber : ∀ w ∈ rep3Z (d * s ^ 2), (Dom.filter fun t => Φ t = w).card ≤ 24 := by
    intro w _
    by_cases hemp : (Dom.filter fun t => Φ t = w).Nonempty
    · obtain ⟨t₀, ht₀⟩ := hemp
      obtain ⟨ht₀Dom, hΦ₀⟩ := Finset.mem_filter.mp ht₀
      have hqt₀ : t₀.2 ∈ T t₀.1 := (Finset.mem_sigma.mp ht₀Dom).2
      have hw_eq : ofVec w.1 w.2.1 w.2.2 = t₀.2 * ofVec t₀.1.1.1 t₀.1.1.2.1 t₀.1.1.2.2 * conj t₀.2 := by
        rw [← hΦ₀, hΦ_vec]
      -- Every t in the fiber has t.2 = t₀.2 * u for a unique u ∈ unitsFinset, and t.1 is uniquely determined by t.2!
      have hinj_q : ∀ t ∈ Dom.filter (fun t => Φ t = w), ∃ u ∈ unitsFinset, t.2 = t₀.2 * u := by
        intro t ht
        obtain ⟨htDom, hΦt⟩ := Finset.mem_filter.mp ht
        have hqt : t.2 ∈ T t.1 := (Finset.mem_sigma.mp htDom).2
        have hwt : ofVec w.1 w.2.1 w.2.2 = t.2 * ofVec t.1.1.1 t.1.1.2.1 t.1.1.2.2 * conj t.2 := by
          rw [← hΦt, hΦ_vec]
        have hprim_w : ∀ p : ℕ, p.Prime → p ∣ s → ¬ intDvd p (ofVec w.1 w.2.1 w.2.2) := by
          rw [hw_eq]; exact (hTprop t₀.1 t₀.2 hqt₀).2
        obtain ⟨u, hun, hu_eq⟩ := unique_left_divisor hs hprim_w
          ⟨ofVec t₀.1.1.1 t₀.1.1.2.1 t₀.1.1.2.2 * conj t₀.2, by rw [hw_eq, mul_assoc]⟩
          ⟨ofVec t.1.1.1 t.1.1.2.1 t.1.1.2.2 * conj t.2, by rw [hwt, mul_assoc]⟩
          (hTprop t₀.1 t₀.2 hqt₀).1 (hTprop t.1 t.2 hqt).1
        exact ⟨u, (mem_unitsFinset_iff u).mpr hun, hu_eq⟩
      have hq_inj : Set.InjOn (fun t : ((v : {x // x ∈ rep3Z d}) × HQ) => t.2)
          (Dom.filter fun t => Φ t = w) := by
        intro t₁ ht₁ t₂ ht₂ hqeq
        obtain ⟨ht₁Dom, hΦ₁⟩ := Finset.mem_filter.mp ht₁
        obtain ⟨ht₂Dom, hΦ₂⟩ := Finset.mem_filter.mp ht₂
        have hqne : t₁.2 ≠ 0 := fun h => by
          have := (hTprop t₁.1 t₁.2 (Finset.mem_sigma.mp ht₁Dom).2).1
          rw [h, (norm_eq_zero_iff 0).mpr rfl] at this
          obtain ⟨k, hk⟩ := hs; omega
        have hcqne : conj t₁.2 ≠ 0 := fun h => by
          have := congrArg conj h; rw [conj_conj, conj_zero] at this; exact hqne this
        have hveq : ofVec t₁.1.1.1 t₁.1.1.2.1 t₁.1.1.2.2 = ofVec t₂.1.1.1 t₂.1.1.2.1 t₂.1.1.2.2 := by
          dsimp only at hqeq
          have h1 : t₁.2 * ofVec t₁.1.1.1 t₁.1.1.2.1 t₁.1.1.2.2 * conj t₁.2 =
              t₁.2 * ofVec t₂.1.1.1 t₂.1.1.2.1 t₂.1.1.2.2 * conj t₁.2 := by
            rw [← hΦ_vec t₁, hΦ₁, ← hΦ₂, hΦ_vec t₂, hqeq]
          exact mul_left_cancel_of_ne_zero hqne (mul_right_cancel_of_ne_zero hcqne h1)
        rcases t₁ with ⟨⟨⟨x₁, y₁, z₁⟩, h₁⟩, q₁⟩
        rcases t₂ with ⟨⟨⟨x₂, y₂, z₂⟩, h₂⟩, q₂⟩
        dsimp only at hveq hqeq
        have hb := congrArg HQ.b hveq
        have hc := congrArg HQ.c hveq
        have hd := congrArg HQ.d hveq
        simp only [ofVec] at hb hc hd
        have hx : x₁ = x₂ := by omega
        have hy : y₁ = y₂ := by omega
        have hz : z₁ = z₂ := by omega
        subst hx hy hz hqeq; rfl
      calc (Dom.filter fun t => Φ t = w).card
          = ((Dom.filter fun t => Φ t = w).image fun t => t.2).card :=
              (Finset.card_image_of_injOn hq_inj).symm
        _ ≤ (unitsFinset.image fun u => t₀.2 * u).card := by
              refine Finset.card_le_card fun q hq => ?_
              rw [Finset.mem_image] at hq ⊢
              obtain ⟨t, ht, rfl⟩ := hq
              obtain ⟨u, hu, heq⟩ := hinj_q t ht
              exact ⟨u, hu, heq.symm⟩
        _ ≤ unitsFinset.card := Finset.card_image_le
        _ = 24 := card_unitsFinset
    · rw [Finset.not_nonempty_iff_eq_empty.mp hemp]; simp
  -- Double count Dom via fibers of Φ
  have hcount : Dom.card ≤ 24 * (rep3Z (d * s ^ 2)).card := by
    have hmaps : ∀ t ∈ Dom, Φ t ∈ rep3Z (d * s ^ 2) := hΦ_mem
    have hsum := Finset.card_eq_sum_card_fiberwise hmaps
    rw [hsum]
    calc ∑ w ∈ rep3Z (d * s ^ 2), (Dom.filter fun t => Φ t = w).card
        ≤ ∑ _w ∈ rep3Z (d * s ^ 2), 24 := Finset.sum_le_sum hfiber
      _ = 24 * (rep3Z (d * s ^ 2)).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hDom_ge : 24 * ((rep3Z d).card * Nat.totient s) ≤ Dom.card := by
    rw [Finset.card_sigma]
    calc 24 * ((rep3Z d).card * Nat.totient s)
        = (rep3Z d).card * (24 * Nat.totient s) := by ring
      _ = ∑ _v ∈ (rep3Z d).attach, (24 * Nat.totient s) := by
            rw [Finset.sum_const, Finset.card_attach, smul_eq_mul]
      _ ≤ ∑ v ∈ (rep3Z d).attach, (T v).card := Finset.sum_le_sum fun v _ => hTcard v
  omega

end HQ

end E940.QuaternionLift

end ModQuaternionLift

section ModSiegel

open Complex Real Filter Topology Finset BigOperators
open scoped ComplexOrder

namespace E940.Siegel

/-!
### Part 1: Abel summation and analytic continuation bounds for `LFunction χ`
-/

/-- Partial sums of a nontrivial Dirichlet character are bounded by its modulus. -/
lemma norm_char_partialSum_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (N : ℕ) :
    ‖∑ k ∈ Finset.Icc 1 N, χ k‖ ≤ (q : ℝ) := by
  have hqpos : 0 < q := NeZero.pos q
  have hzero : ∑ j : ZMod q, χ j = 0 := χ.sum_eq_zero_of_ne_one hχ
  have hblock : ∀ m : ℕ, ∑ k ∈ Finset.Ico (m * q + 1) ((m + 1) * q + 1), χ k = 0 := by
    intro m
    have hmq : (m + 1) * q = m * q + q := by ring
    have hbij : ∑ k ∈ Finset.Ico (m * q + 1) ((m + 1) * q + 1), χ k =
        ∑ r ∈ Finset.range q, χ ((m * q + 1 + r : ℕ) : ZMod q) := by
      refine Finset.sum_bij (fun k _ => k - (m * q + 1)) ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_Ico] at hk; rw [Finset.mem_range]; omega
      · intro a ha b hb hab; rw [Finset.mem_Ico] at ha hb; omega
      · intro r hr; rw [Finset.mem_range] at hr
        exact ⟨m * q + 1 + r, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k hk; rw [Finset.mem_Ico] at hk
        congr 1; congr 1; omega
    rw [hbij]
    have hshift : ∑ r ∈ Finset.range q, χ ((m * q + 1 + r : ℕ) : ZMod q) =
        ∑ j : ZMod q, χ j := by
      have heq : (fun r : ℕ => χ ((m * q + 1 + r : ℕ) : ZMod q)) =
          (fun r : ℕ => χ ((r + 1 : ℕ) : ZMod q)) := by
        ext r; congr 1; push_cast; simp [add_comm]
      rw [heq, ← Finset.sum_coe_sort (Finset.range q)]
      refine Fintype.sum_equiv
        (Equiv.ofBijective (fun r : Finset.range q => ((r.1 + 1 : ℕ) : ZMod q)) ?_)
        _ _ (fun _ => rfl)
      constructor
      · intro a b hab
        have ha := Finset.mem_range.mp a.2
        have hb := Finset.mem_range.mp b.2
        have hmod : (a.1 + 1) % q = (b.1 + 1) % q :=
          (ZMod.natCast_eq_natCast_iff' (a.1 + 1) (b.1 + 1) q).mp hab
        apply Subtype.ext
        by_cases ha1 : a.1 + 1 = q
        · by_cases hb1 : b.1 + 1 = q
          · omega
          · rw [ha1, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hmod; omega
        · by_cases hb1 : b.1 + 1 = q
          · rw [hb1, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hmod; omega
          · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod; omega
      · intro z
        by_cases hz : z.val = 0
        · refine ⟨⟨q - 1, Finset.mem_range.mpr (by omega)⟩, ?_⟩
          dsimp only
          rw [show q - 1 + 1 = q by omega, ZMod.natCast_self]
          exact ((ZMod.val_eq_zero z).mp hz).symm
        · refine ⟨⟨z.val - 1, Finset.mem_range.mpr (by have := z.val_lt; omega)⟩, ?_⟩
          dsimp only
          rw [show z.val - 1 + 1 = z.val by omega, ZMod.natCast_zmod_val]
    rw [hshift, hzero]
  have hfull : ∀ M : ℕ, ∑ k ∈ Finset.Ico 1 (M * q + 1), χ k = 0 := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      have hmq : (M + 1) * q = M * q + q := by ring
      have hsplit : Finset.Ico 1 ((M + 1) * q + 1) =
          Finset.Ico 1 (M * q + 1) ∪ Finset.Ico (M * q + 1) ((M + 1) * q + 1) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_union]; omega
      rw [hsplit, Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive 1 (M * q + 1) ((M + 1) * q + 1)),
        ih, hblock M, add_zero]
  set M := N / q with hMdef
  have hdiv : N = M * q + N % q := by
    rw [hMdef, mul_comm]
    exact (Nat.div_add_mod N q).symm
  have hmodlt : N % q < q := Nat.mod_lt N hqpos
  have hIcc : Finset.Icc 1 N = Finset.Ico 1 (N + 1) := rfl
  have hsplit : Finset.Ico 1 (N + 1) = Finset.Ico 1 (M * q + 1) ∪ Finset.Ico (M * q + 1) (N + 1) := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_union]; omega
  rw [hIcc, hsplit, Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive 1 (M * q + 1) (N + 1)),
    hfull M, zero_add]
  calc ‖∑ k ∈ Finset.Ico (M * q + 1) (N + 1), χ k‖
      ≤ ∑ k ∈ Finset.Ico (M * q + 1) (N + 1), ‖χ k‖ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ Finset.Ico (M * q + 1) (N + 1), (1 : ℝ) :=
        Finset.sum_le_sum fun k _ => χ.norm_le_one _
    _ = ((Finset.Ico (M * q + 1) (N + 1)).card : ℝ) := by simp
    _ ≤ (q : ℝ) := by
        rw [Nat.card_Ico]
        exact_mod_cast (show N + 1 - (M * q + 1) ≤ q by omega)

/-- Mean value bound on `((n+1):ℂ)^(-s) - ((n+2):ℂ)^(-s)`. -/
lemma norm_cpow_neg_sub_le (n : ℕ) (s : ℂ) (hs : 0 < s.re) :
    ‖((n + 1 : ℕ) : ℂ) ^ (-s) - ((n + 2 : ℕ) : ℂ) ^ (-s)‖ ≤
      ‖s‖ * ((n + 1 : ℝ) ^ (-(s.re + 1))) := by
  let f : ℝ → ℂ := fun t => (t : ℂ) ^ (-s)
  have hsne : -s ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  have hdiff : ∀ t ∈ Set.Icc ((n + 1 : ℝ)) ((n + 2 : ℝ)),
      HasDerivAt f ((-s) * (t : ℂ) ^ (-s - 1)) t := by
    intro t ht
    have htpos : 0 < t := by linarith [ht.1, show (0 : ℝ) < (n + 1 : ℝ) by positivity]
    have h1 := hasDerivAt_ofReal_cpow_const (x := t) htpos.ne' (r := -s) hsne
    simpa [f, mul_comm] using h1
  have hbound : ∀ t ∈ Set.Icc ((n + 1 : ℝ)) ((n + 2 : ℝ)),
      ‖(-s) * (t : ℂ) ^ (-s - 1)‖ ≤ ‖s‖ * ((n + 1 : ℝ) ^ (-(s.re + 1))) := by
    intro t ht
    have htpos : 0 < t := by linarith [ht.1, show (0 : ℝ) < (n + 1 : ℝ) by positivity]
    rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos htpos]
    simp only [sub_re, neg_re, one_re]
    have hexp : -s.re - 1 = -(s.re + 1) := by ring
    rw [hexp]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg s)
    exact Real.rpow_le_rpow_of_nonpos (by positivity) ht.1 (by linarith)
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (hdiff t ht).hasDerivWithinAt) hbound (convex_Icc _ _)
    (Set.right_mem_Icc.mpr (by linarith : (n + 1 : ℝ) ≤ n + 2))
    (Set.left_mem_Icc.mpr (by linarith : (n + 1 : ℝ) ≤ n + 2))
  have h1 : f (n + 1 : ℝ) = ((n + 1 : ℕ) : ℂ) ^ (-s) := by simp [f]
  have h2 : f (n + 2 : ℝ) = ((n + 2 : ℕ) : ℂ) ^ (-s) := by simp [f]
  rw [h1, h2] at hmvt
  have hdist : ‖(n + 1 : ℝ) - (n + 2 : ℝ)‖ = 1 := by
    rw [show (n + 1 : ℝ) - (n + 2 : ℝ) = -1 by ring, norm_neg, norm_one]
  rw [hdist, mul_one] at hmvt
  exact hmvt

/-- Partial sums of `S(n+1) * ((n+1)^(-s) - (n+2)^(-s))` telescope to `∑ χ(k)/k^s`. -/
lemma abel_partial_sum {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ) (N : ℕ) :
    ∑ n ∈ Finset.range N, (∑ k ∈ Finset.Icc 1 (n + 1), χ k) *
        (((n + 1 : ℕ) : ℂ) ^ (-s) - ((n + 2 : ℕ) : ℂ) ^ (-s)) =
      (∑ k ∈ Finset.Icc 1 N, χ k * ((k : ℂ) ^ (-s))) -
        (∑ k ∈ Finset.Icc 1 N, χ k) * (((N + 1 : ℕ) : ℂ) ^ (-s)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : N + 1 ∉ Finset.Icc 1 N := by simp
    rw [hIcc, Finset.sum_insert hnotmem, Finset.sum_insert hnotmem]
    ring

/-- Helper: `∑ (n + 1 : ℝ)^(-p)` is summable for `p > 1`. -/
lemma summable_nat_add_one_rpow_neg {p : ℝ} (hp : 1 < p) :
    Summable (fun n : ℕ => ((n + 1 : ℝ) ^ (-p))) := by
  have h1 : Summable (fun n : ℕ => ((n : ℝ) ^ (-p))) := by
    rw [Real.summable_nat_rpow]; linarith
  have h2 := (summable_nat_add_iff 1).mpr h1
  simpa [Nat.cast_add, Nat.cast_one] using h2

/-- Helper: telescoping sum `∑ (n + 1 + c)⁻¹ - (n + 2 + c)⁻¹ = (c + 1)⁻¹`. -/
lemma hasSum_inv_sub_inv_shift (c : ℕ) :
    HasSum (fun n : ℕ => (((n + c + 1 : ℝ)⁻¹) - ((n + c + 2 : ℝ)⁻¹))) (((c + 1 : ℝ)⁻¹)) := by
  have hnonneg : ∀ n : ℕ, 0 ≤ (((n + c + 1 : ℝ)⁻¹) - ((n + c + 2 : ℝ)⁻¹)) := fun n =>
    sub_nonneg.mpr (inv_anti₀ (by positivity) (by linarith))
  rw [hasSum_iff_tendsto_nat_of_nonneg hnonneg]
  have hpart : ∀ N : ℕ, ∑ n ∈ Finset.range N, (((n + c + 1 : ℝ)⁻¹) - ((n + c + 2 : ℝ)⁻¹)) =
      ((c + 1 : ℝ)⁻¹) - ((N + c + 1 : ℝ)⁻¹) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast; ring
  simp_rw [hpart]
  have hlim : Tendsto (fun N : ℕ => ((N + c + 1 : ℝ)⁻¹)) atTop (𝓝 0) := by
    refine tendsto_inv_atTop_zero.comp ?_
    have h1 : Tendsto (fun N : ℕ => (N : ℝ) + ((c : ℝ) + 1)) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    convert h1 using 1; ext N; ring
  simpa using tendsto_const_nhds.sub hlim

/-- The Abel-summed series equals `DirichletCharacter.LFunction χ s` for all `0 < s.re`. -/
lemma LFunction_eq_abel_tsum {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    {s : ℂ} (hs : 0 < s.re) :
    DirichletCharacter.LFunction χ s =
      ∑' n : ℕ, (∑ k ∈ Finset.Icc 1 (n + 1), χ k) *
        (((n + 1 : ℕ) : ℂ) ^ (-s) - ((n + 2 : ℕ) : ℂ) ^ (-s)) := by
  let S : ℕ → ℂ := fun n => ∑ k ∈ Finset.Icc 1 (n + 1), χ k
  let term : ℕ → ℂ → ℂ := fun n z => S n * (((n + 1 : ℕ) : ℂ) ^ (-z) - ((n + 2 : ℕ) : ℂ) ^ (-z))
  let g : ℂ → ℂ := fun z => ∑' n : ℕ, term n z
  have hterm_bound : ∀ (n : ℕ) (z : ℂ), 0 < z.re →
      ‖term n z‖ ≤ (q : ℝ) * ‖z‖ * ((n + 1 : ℝ) ^ (-(z.re + 1))) := by
    intro n z hz
    dsimp only [term, S]
    rw [norm_mul]
    have h1 := norm_char_partialSum_le χ hχ (n + 1)
    have h2 := norm_cpow_neg_sub_le n z hz
    calc ‖∑ k ∈ Finset.Icc 1 (n + 1), χ k‖ * ‖((n + 1 : ℕ) : ℂ) ^ (-z) - ((n + 2 : ℕ) : ℂ) ^ (-z)‖
        ≤ (q : ℝ) * (‖z‖ * ((n + 1 : ℝ) ^ (-(z.re + 1)))) :=
          mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = (q : ℝ) * ‖z‖ * ((n + 1 : ℝ) ^ (-(z.re + 1))) := by ring
  let U : Set ℂ := {z : ℂ | 0 < z.re}
  have hUopen : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hUnif : TendstoLocallyUniformlyOn (fun N z => ∑ n ∈ Finset.range N, term n z) g atTop U := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hUopen]
    intro K hKU hKcomp
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · simp [tendstoUniformlyOn_empty]
    obtain ⟨z₀, hz₀K, hz₀min⟩ := hKcomp.exists_isMinOn hKne Complex.continuous_re.continuousOn
    obtain ⟨z₁, hz₁K, hz₁max⟩ := hKcomp.exists_isMaxOn hKne continuous_norm.continuousOn
    set δ := z₀.re
    have hδ : 0 < δ := hKU hz₀K
    set R := ‖z₁‖
    have hMsum : Summable (fun n : ℕ => (q : ℝ) * R * ((n + 1 : ℝ) ^ (-(δ + 1)))) :=
      (summable_nat_add_one_rpow_neg (by linarith)).mul_left _
    refine tendstoUniformlyOn_tsum_nat hMsum fun n z hzK => ?_
    have hzδ : δ ≤ z.re := hz₀min hzK
    have hzR : ‖z‖ ≤ R := hz₁max hzK
    calc ‖term n z‖ ≤ (q : ℝ) * ‖z‖ * ((n + 1 : ℝ) ^ (-(z.re + 1))) :=
          hterm_bound n z (lt_of_lt_of_le hδ hzδ)
      _ ≤ (q : ℝ) * R * ((n + 1 : ℝ) ^ (-(δ + 1))) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hzR (by positivity))
            (Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by linarith))
            (by positivity) (by positivity)
  have hdiffN : ∀ N : ℕ, DifferentiableOn ℂ (fun z => ∑ n ∈ Finset.range N, term n z) U := by
    intro N
    refine DifferentiableOn.fun_sum fun n _ => ?_
    refine (differentiableOn_const _).mul (DifferentiableOn.sub ?_ ?_)
    · intro z _
      have h1 : 0 < (((n + 1 : ℕ) : ℂ)).re := by simp; positivity
      exact ((differentiableAt_const _).cpow differentiableAt_id.neg (Or.inl h1)).differentiableWithinAt
    · intro z _
      have h2 : 0 < (((n + 2 : ℕ) : ℂ)).re := by simp; positivity
      exact ((differentiableAt_const _).cpow differentiableAt_id.neg (Or.inl h2)).differentiableWithinAt
  have hdiffg : DifferentiableOn ℂ g U :=
    hUnif.differentiableOn (Eventually.of_forall hdiffN) hUopen
  have heq_gt : ∀ z : ℂ, 1 < z.re → DirichletCharacter.LFunction χ z = g z := by
    intro z hz
    rw [DirichletCharacter.LFunction_eq_LSeries χ hz]
    have hsumL : Summable (LSeries.term (fun n : ℕ => χ n) z) :=
      DirichletCharacter.LSeriesSummable_of_one_lt_re χ hz
    have hlimL : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range (N + 1), LSeries.term (fun n : ℕ => χ n) z k)
        atTop (𝓝 (LSeries (fun n : ℕ => χ n) z)) :=
      (hsumL.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
    have hsumG : Summable (fun n : ℕ => term n z) :=
      Summable.of_norm_bounded ((summable_nat_add_one_rpow_neg (by linarith : 1 < z.re + 1)).mul_left ((q : ℝ) * ‖z‖))
        (fun n => hterm_bound n z (by linarith))
    have hrewrite : ∀ N : ℕ, ∑ n ∈ Finset.range N, term n z =
        (∑ k ∈ Finset.range (N + 1), LSeries.term (fun n : ℕ => χ n) z k) -
          (∑ k ∈ Finset.Icc 1 N, χ k) * (((N + 1 : ℕ) : ℂ) ^ (-z)) := by
      intro N
      rw [abel_partial_sum χ z N]
      congr 1
      have h0 : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [h0, Finset.sum_insert (by simp), LSeries.term_zero, zero_add]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk0 : k ≠ 0 := by rw [Finset.mem_Icc] at hk; omega
      rw [LSeries.term_of_ne_zero hk0, cpow_neg, div_eq_mul_inv]
    have hrem : Tendsto (fun N : ℕ => (∑ k ∈ Finset.Icc 1 N, χ k) * (((N + 1 : ℕ) : ℂ) ^ (-z)))
        atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (g := fun N : ℕ => (q : ℝ) * (((N + 1 : ℕ) : ℝ) ^ (-z.re)))
        (fun _ => norm_nonneg _) (fun N => ?_) ?_
      · rw [norm_mul, Complex.norm_natCast_cpow_of_pos (Nat.succ_pos N), neg_re]
        exact mul_le_mul_of_nonneg_right (norm_char_partialSum_le χ hχ N) (by positivity)
      · have hpow : Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℝ) ^ (-z.re)) atTop (𝓝 0) :=
          (tendsto_rpow_neg_atTop (by linarith : 0 < z.re)).comp
            ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1))
        simpa using hpow.const_mul (q : ℝ)
    have hlimG' : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, term n z)
        atTop (𝓝 (LSeries (fun n : ℕ => χ n) z - 0)) := by
      simpa only [← hrewrite] using hlimL.sub hrem
    rw [sub_zero] at hlimG'
    exact tendsto_nhds_unique hlimG' hsumG.hasSum.tendsto_sum_nat
  have hUconn : IsPreconnected U := Convex.isPreconnected fun x hx y hy a b ha hb hab => by
    simp only [U, Set.mem_ofPred_eq, add_re, real_smul, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero] at hx hy ⊢
    rcases lt_or_eq_of_le ha with ha' | rfl <;> nlinarith
  have hAnL : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ) U :=
    (DirichletCharacter.differentiable_LFunction hχ).differentiableOn.analyticOnNhd hUopen
  have hAng : AnalyticOnNhd ℂ g U := hdiffg.analyticOnNhd hUopen
  have hEqOn : Set.EqOn (DirichletCharacter.LFunction χ) g U := by
    refine hAnL.eqOn_of_preconnected_of_eventuallyEq hAng hUconn (show (2 : ℂ) ∈ U by simp [U]) ?_
    have hmem : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
    filter_upwards [hmem] with z hz
    exact heq_gt z hz
  exact hEqOn hs

/-- Elementary upper bound `∑' n : ℕ, (n + 1 : ℝ) ^ (-(3/2 : ℝ)) ≤ 3`. -/
lemma tsum_rpow_neg_three_halves_le :
    ∑' n : ℕ, ((n + 1 : ℝ) ^ (-(3 / 2 : ℝ))) ≤ 3 := by
  have hsum : Summable (fun n : ℕ => ((n + 1 : ℝ) ^ (-(3 / 2 : ℝ)))) :=
    summable_nat_add_one_rpow_neg (by norm_num)
  have hstep : ∀ n : ℕ, ((n + 2 : ℝ) ^ (-(3 / 2 : ℝ))) ≤
      2 * ((n + 1 : ℝ) ^ (-(1 / 2 : ℝ)) - (n + 2 : ℝ) ^ (-(1 / 2 : ℝ))) := by
    intro n
    have ha : (0 : ℝ) < n + 1 := by positivity
    have hb : (0 : ℝ) < n + 2 := by positivity
    have hsq1 : 0 < Real.sqrt (n + 1) := Real.sqrt_pos.mpr ha
    have hsq2 : 0 < Real.sqrt (n + 2) := Real.sqrt_pos.mpr hb
    have hr1 : (n + 1 : ℝ) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (n + 1))⁻¹ := by
      rw [Real.rpow_neg ha.le, Real.sqrt_eq_rpow]
    have hr2 : (n + 2 : ℝ) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (n + 2))⁻¹ := by
      rw [Real.rpow_neg hb.le, Real.sqrt_eq_rpow]
    have hr3 : (n + 2 : ℝ) ^ (-(3 / 2 : ℝ)) = ((n + 2) * Real.sqrt (n + 2))⁻¹ := by
      rw [Real.rpow_neg hb.le, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
        Real.rpow_add hb, Real.rpow_one, Real.sqrt_eq_rpow]
    rw [hr1, hr2, hr3]
    have hdiff : (Real.sqrt (n + 1))⁻¹ - (Real.sqrt (n + 2))⁻¹ =
        1 / (Real.sqrt (n + 1) * Real.sqrt (n + 2) * (Real.sqrt (n + 1) + Real.sqrt (n + 2))) := by
      have hsqdiff : Real.sqrt (n + 2) ^ 2 - Real.sqrt (n + 1) ^ 2 = 1 := by
        rw [Real.sq_sqrt hb.le, Real.sq_sqrt ha.le]; ring
      field_simp
      nlinarith [hsqdiff]
    rw [hdiff]
    have hle_sq : Real.sqrt (n + 1) ≤ Real.sqrt (n + 2) := Real.sqrt_le_sqrt (by linarith)
    have hden : Real.sqrt (n + 1) * Real.sqrt (n + 2) * (Real.sqrt (n + 1) + Real.sqrt (n + 2)) ≤
        2 * ((n + 2) * Real.sqrt (n + 2)) := by
      have hs2 : Real.sqrt (n + 2) * Real.sqrt (n + 2) = n + 2 := Real.mul_self_sqrt hb.le
      have hprod : Real.sqrt (n + 1) * (Real.sqrt (n + 1) + Real.sqrt (n + 2)) ≤ 2 * (n + 2) := by
        have hs1 : Real.sqrt (n + 1) * Real.sqrt (n + 1) = n + 1 := Real.mul_self_sqrt ha.le
        nlinarith [hle_sq, hs1, hs2]
      calc Real.sqrt (n + 1) * Real.sqrt (n + 2) * (Real.sqrt (n + 1) + Real.sqrt (n + 2))
          = Real.sqrt (n + 1) * (Real.sqrt (n + 1) + Real.sqrt (n + 2)) * Real.sqrt (n + 2) := by ring
        _ ≤ 2 * (n + 2) * Real.sqrt (n + 2) := mul_le_mul_of_nonneg_right hprod hsq2.le
        _ = 2 * ((n + 2) * Real.sqrt (n + 2)) := by ring
    rw [inv_eq_one_div, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hpart : ∀ N : ℕ, ∑ n ∈ Finset.range (N + 1), ((n + 1 : ℝ) ^ (-(3 / 2 : ℝ))) ≤ 3 := by
    intro N
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_add, Real.one_rpow]
    have htele : ∑ n ∈ Finset.range N, ((n + 2 : ℝ) ^ (-(3 / 2 : ℝ))) ≤
        2 * (1 - ((N + 1 : ℝ) ^ (-(1 / 2 : ℝ)))) := by
      calc ∑ n ∈ Finset.range N, ((n + 2 : ℝ) ^ (-(3 / 2 : ℝ)))
          ≤ ∑ n ∈ Finset.range N, 2 * ((n + 1 : ℝ) ^ (-(1 / 2 : ℝ)) - (n + 2 : ℝ) ^ (-(1 / 2 : ℝ))) :=
            Finset.sum_le_sum fun n _ => hstep n
        _ = 2 * ∑ n ∈ Finset.range N, ((n + 1 : ℝ) ^ (-(1 / 2 : ℝ)) - (n + 2 : ℝ) ^ (-(1 / 2 : ℝ))) := by
            rw [Finset.mul_sum]
        _ = 2 * (1 - ((N + 1 : ℝ) ^ (-(1 / 2 : ℝ)))) := by
            congr 1
            induction N with
            | zero => simp
            | succ N ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
    have hnonneg : (0 : ℝ) ≤ (N + 1 : ℝ) ^ (-(1 / 2 : ℝ)) := by positivity
    have hrew : ∑ k ∈ Finset.range N, (((k + 1 : ℕ) : ℝ) + 1) ^ (-(3 / 2 : ℝ)) =
        ∑ n ∈ Finset.range N, ((n + 2 : ℝ) ^ (-(3 / 2 : ℝ))) := by
      refine Finset.sum_congr rfl fun k _ => ?_; push_cast; ring_nf
    rw [hrew]; linarith
  exact le_of_tendsto ((hsum.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1))
    (Eventually.of_forall hpart)

/-- Explicit bound on `‖LFunction χ s‖` for `1/2 ≤ s.re`. -/
lemma norm_LFunction_le_of_re_ge_half {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    {s : ℂ} (hs : (1 / 2 : ℝ) ≤ s.re) :
    ‖DirichletCharacter.LFunction χ s‖ ≤ 3 * (q : ℝ) * ‖s‖ := by
  rw [LFunction_eq_abel_tsum χ hχ (by linarith)]
  have hsum : Summable (fun n : ℕ => (q : ℝ) * ‖s‖ * ((n + 1 : ℝ) ^ (-(3 / 2 : ℝ)))) :=
    (summable_nat_add_one_rpow_neg (by norm_num)).mul_left _
  have hbound : ∀ n : ℕ, ‖(∑ k ∈ Finset.Icc 1 (n + 1), χ k) *
      (((n + 1 : ℕ) : ℂ) ^ (-s) - ((n + 2 : ℕ) : ℂ) ^ (-s))‖ ≤
      (q : ℝ) * ‖s‖ * ((n + 1 : ℝ) ^ (-(3 / 2 : ℝ))) := by
    intro n
    rw [norm_mul]
    have h1 := norm_char_partialSum_le χ hχ (n + 1)
    have h2 := norm_cpow_neg_sub_le n s (by linarith)
    have h3 : ((n + 1 : ℝ) ^ (-(s.re + 1))) ≤ ((n + 1 : ℝ) ^ (-(3 / 2 : ℝ))) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by linarith)
    calc ‖∑ k ∈ Finset.Icc 1 (n + 1), χ k‖ * ‖((n + 1 : ℕ) : ℂ) ^ (-s) - ((n + 2 : ℕ) : ℂ) ^ (-s)‖
        ≤ (q : ℝ) * (‖s‖ * ((n + 1 : ℝ) ^ (-(s.re + 1)))) :=
          mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ ≤ (q : ℝ) * (‖s‖ * ((n + 1 : ℝ) ^ (-(3 / 2 : ℝ)))) := by gcongr
      _ = (q : ℝ) * ‖s‖ * ((n + 1 : ℝ) ^ (-(3 / 2 : ℝ))) := by ring
  have hnorm_sum : Summable (fun n : ℕ => ‖(∑ k ∈ Finset.Icc 1 (n + 1), χ k) *
      (((n + 1 : ℕ) : ℂ) ^ (-s) - ((n + 2 : ℕ) : ℂ) ^ (-s))‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbound hsum
  calc ‖∑' n : ℕ, (∑ k ∈ Finset.Icc 1 (n + 1), χ k) *
          (((n + 1 : ℕ) : ℂ) ^ (-s) - ((n + 2 : ℕ) : ℂ) ^ (-s))‖
      ≤ ∑' n : ℕ, ‖(∑ k ∈ Finset.Icc 1 (n + 1), χ k) *
          (((n + 1 : ℕ) : ℂ) ^ (-s) - ((n + 2 : ℕ) : ℂ) ^ (-s))‖ :=
        norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' n : ℕ, (q : ℝ) * ‖s‖ * ((n + 1 : ℝ) ^ (-(3 / 2 : ℝ))) :=
        hnorm_sum.tsum_le_tsum hbound hsum
    _ = (q : ℝ) * ‖s‖ * ∑' n : ℕ, ((n + 1 : ℝ) ^ (-(3 / 2 : ℝ))) := tsum_mul_left
    _ ≤ (q : ℝ) * ‖s‖ * 3 := mul_le_mul_of_nonneg_left tsum_rpow_neg_three_halves_le (by positivity)
    _ = 3 * (q : ℝ) * ‖s‖ := by ring

/-- Harmonic sum upper bound `∑_{k=1}^N 1/k ≤ 1 + log N`. -/
lemma harmonic_le_one_add_log (N : ℕ) (hN : 0 < N) :
    ∑ k ∈ Finset.Icc 1 N, ((k : ℝ)⁻¹) ≤ 1 + Real.log (N : ℝ) := by
  induction N with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp
    | succ m =>
      have hm : 0 < m + 1 := Nat.succ_pos m
      have hIcc : Finset.Icc 1 (m + 2) = insert (m + 2) (Finset.Icc 1 (m + 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp)]
      have h1 := ih hm
      have hlog : ((m + 2 : ℝ)⁻¹) ≤ Real.log (m + 2 : ℝ) - Real.log (m + 1 : ℝ) := by
        rw [← Real.log_div (by positivity) (by positivity)]
        have hsub := Real.one_sub_inv_le_log_of_pos
          (div_pos (by positivity : (0 : ℝ) < m + 2) (by positivity : (0 : ℝ) < m + 1))
        have heq : 1 - ((m + 2 : ℝ) / (m + 1 : ℝ))⁻¹ = (m + 2 : ℝ)⁻¹ := by field_simp; ring
        linarith
      have hcast : ((m + 1 + 1 : ℕ) : ℝ) = (m : ℝ) + 2 := by push_cast; ring
      have hcast1 : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      rw [hcast1] at h1
      linarith

/-- Logarithmic upper bound `‖LFunction χ 1‖ ≤ 3 + log q`. -/
lemma norm_LFunction_one_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    ‖DirichletCharacter.LFunction χ 1‖ ≤ 3 + Real.log (q : ℝ) := by
  have hqpos : 0 < q := NeZero.pos q
  rw [LFunction_eq_abel_tsum χ hχ (by simp)]
  let f : ℕ → ℂ := fun n => (∑ k ∈ Finset.Icc 1 (n + 1), χ k) *
    (((n + 1 : ℕ) : ℂ) ^ (-(1 : ℂ)) - ((n + 2 : ℕ) : ℂ) ^ (-(1 : ℂ)))
  have hf_bound : ∀ n : ℕ, ‖f n‖ ≤ (q : ℝ) * (((n + 1 : ℝ)⁻¹) - ((n + 2 : ℝ)⁻¹)) := by
    intro n
    dsimp only [f]
    rw [norm_mul]
    have hdiff : ((n + 1 : ℕ) : ℂ) ^ (-(1 : ℂ)) - ((n + 2 : ℕ) : ℂ) ^ (-(1 : ℂ)) =
        ((((n + 1 : ℝ)⁻¹ - (n + 2 : ℝ)⁻¹ : ℝ)) : ℂ) := by
      simp only [cpow_neg_one, ofReal_sub, ofReal_inv, ofReal_add, ofReal_natCast, ofReal_one,
        Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
      norm_num
    have hnn : 0 ≤ (n + 1 : ℝ)⁻¹ - (n + 2 : ℝ)⁻¹ :=
      sub_nonneg.mpr (inv_anti₀ (by positivity) (by linarith))
    rw [hdiff, Complex.norm_real, Real.norm_of_nonneg hnn]
    exact mul_le_mul_of_nonneg_right (norm_char_partialSum_le χ hχ (n + 1)) hnn
  have htele0 : HasSum (fun n : ℕ => (((n + 1 : ℝ)⁻¹) - ((n + 2 : ℝ)⁻¹))) 1 := by
    simpa using hasSum_inv_sub_inv_shift 0
  have hf_sum : Summable f := Summable.of_norm_bounded (htele0.summable.mul_left _) hf_bound
  rw [← hf_sum.sum_add_tsum_nat_add q]
  have hhead : ∑ n ∈ Finset.range q, f n =
      (∑ k ∈ Finset.Icc 1 q, χ k * ((k : ℂ) ^ (-(1 : ℂ)))) -
        (∑ k ∈ Finset.Icc 1 q, χ k) * (((q + 1 : ℕ) : ℂ) ^ (-(1 : ℂ))) :=
    abel_partial_sum χ 1 q
  have hhead_norm : ‖∑ n ∈ Finset.range q, f n‖ ≤ (1 + Real.log (q : ℝ)) + 1 := by
    rw [hhead]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · calc ‖∑ k ∈ Finset.Icc 1 q, χ k * ((k : ℂ) ^ (-(1 : ℂ)))‖
          ≤ ∑ k ∈ Finset.Icc 1 q, ‖χ k * ((k : ℂ) ^ (-(1 : ℂ)))‖ := norm_sum_le _ _
        _ ≤ ∑ k ∈ Finset.Icc 1 q, ((k : ℝ)⁻¹) := by
            refine Finset.sum_le_sum fun k hk => ?_
            rw [norm_mul, cpow_neg_one, norm_inv, Complex.norm_natCast]
            exact mul_le_of_le_one_left (by positivity) (χ.norm_le_one _)
        _ ≤ 1 + Real.log (q : ℝ) := harmonic_le_one_add_log q hqpos
    · rw [norm_mul, cpow_neg_one, norm_inv, Complex.norm_natCast, Nat.cast_add, Nat.cast_one]
      calc ‖∑ k ∈ Finset.Icc 1 q, χ k‖ * ((q : ℝ) + 1)⁻¹
          ≤ (q : ℝ) * ((q : ℝ) + 1)⁻¹ :=
            mul_le_mul_of_nonneg_right (norm_char_partialSum_le χ hχ q) (by positivity)
        _ ≤ 1 := by rw [mul_inv_le_iff₀ (by positivity)]; linarith
  have htail_norm : ‖∑' n : ℕ, f (n + q)‖ ≤ 1 := by
    have hsum_shift : Summable (fun n : ℕ => f (n + q)) := (summable_nat_add_iff q).mpr hf_sum
    have htele_q := hasSum_inv_sub_inv_shift q
    have hbound_q : ∀ n : ℕ, ‖f (n + q)‖ ≤ (q : ℝ) * (((n + q + 1 : ℝ)⁻¹) - ((n + q + 2 : ℝ)⁻¹)) := by
      intro n
      have h := hf_bound (n + q)
      have he1 : ((n + q : ℕ) : ℝ) + 1 = (n : ℝ) + (q : ℝ) + 1 := by push_cast; ring
      have he2 : ((n + q : ℕ) : ℝ) + 2 = (n : ℝ) + (q : ℝ) + 2 := by push_cast; ring
      rwa [he1, he2] at h
    calc ‖∑' n : ℕ, f (n + q)‖
        ≤ ∑' n : ℕ, ‖f (n + q)‖ := norm_tsum_le_tsum_norm hsum_shift.norm
      _ ≤ ∑' n : ℕ, (q : ℝ) * (((n + q + 1 : ℝ)⁻¹) - ((n + q + 2 : ℝ)⁻¹)) :=
          hsum_shift.norm.tsum_le_tsum hbound_q (htele_q.summable.mul_left _)
      _ = (q : ℝ) * ((q + 1 : ℝ)⁻¹) := by rw [tsum_mul_left, htele_q.tsum_eq]
      _ ≤ 1 := by rw [mul_inv_le_iff₀ (by positivity)]; linarith
  calc ‖(∑ n ∈ Finset.range q, f n) + ∑' n : ℕ, f (n + q)‖
      ≤ ‖∑ n ∈ Finset.range q, f n‖ + ‖∑' n : ℕ, f (n + q)‖ := norm_add_le _ _
    _ ≤ ((1 + Real.log (q : ℝ)) + 1) + 1 := add_le_add hhead_norm htail_norm
    _ = 3 + Real.log (q : ℝ) := by ring

/-- Real characters take values in `{-1, 0, 1}` (in particular real values). -/
lemma real_char_im_eq_zero {q : ℕ} {χ : DirichletCharacter ℂ q} (hχ2 : χ ^ 2 = 1) (k : ZMod q) :
    (χ k).im = 0 ∧ ((χ k).re = 0 ∨ (χ k).re = 1 ∨ (χ k).re = -1) := by
  have hsq : χ k ^ 2 = 0 ∨ χ k ^ 2 = 1 := by
    by_cases hu : IsUnit k
    · right
      have h1 : (χ ^ 2) k = (1 : DirichletCharacter ℂ q) k := congrFun (congrArg DFunLike.coe hχ2) k
      rw [MulChar.pow_apply' χ (by norm_num : (2 : ℕ) ≠ 0), MulChar.one_apply hu] at h1
      exact h1
    · left
      rw [MulChar.map_nonunit χ hu]; simp
  rcases hsq with h0 | h1
  · have hz : χ k = 0 := sq_eq_zero_iff.mp h0
    simp [hz]
  · rcases sq_eq_one_iff.mp h1 with h | h <;> simp [h]

/-- For a real nontrivial character `χ`, `LFunction χ x` is real for real `x > 0`. -/
lemma LFunction_im_eq_zero_of_real {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) (hχ2 : χ ^ 2 = 1) {x : ℝ} (hx : 0 < x) :
    (DirichletCharacter.LFunction χ (x : ℂ)).im = 0 := by
  rw [LFunction_eq_abel_tsum χ hχ (by simpa using hx)]
  have hterm : ∀ n : ℕ, (((∑ k ∈ Finset.Icc 1 (n + 1), χ k) *
      (((n + 1 : ℕ) : ℂ) ^ (-(x : ℂ)) - ((n + 2 : ℕ) : ℂ) ^ (-(x : ℂ))))).im = 0 := by
    intro n
    have hS : (∑ k ∈ Finset.Icc 1 (n + 1), χ k).im = 0 := by
      rw [Complex.im_sum]
      exact Finset.sum_eq_zero fun k _ => (real_char_im_eq_zero hχ2 _).1
    have hc1 : (((n + 1 : ℕ) : ℂ) ^ (-(x : ℂ))).im = 0 := by
      rw [← ofReal_natCast, ← ofReal_neg, ← ofReal_cpow (by positivity), ofReal_im]
    have hc2 : (((n + 2 : ℕ) : ℂ) ^ (-(x : ℂ))).im = 0 := by
      rw [← ofReal_natCast, ← ofReal_neg, ← ofReal_cpow (by positivity), ofReal_im]
    rw [Complex.mul_im, Complex.sub_im, hS, hc1, hc2]; ring
  have hsum : Summable (fun n : ℕ => (∑ k ∈ Finset.Icc 1 (n + 1), χ k) *
      (((n + 1 : ℕ) : ℂ) ^ (-(x : ℂ)) - ((n + 2 : ℕ) : ℂ) ^ (-(x : ℂ)))) := by
    refine Summable.of_norm_bounded ((summable_nat_add_one_rpow_neg (by linarith : 1 < x + 1)).mul_left ((q : ℝ) * ‖(x : ℂ)‖)) ?_
    intro n
    rw [norm_mul]
    have h1 := norm_char_partialSum_le χ hχ (n + 1)
    have h2 := norm_cpow_neg_sub_le n (x : ℂ) (by simpa using hx)
    simp only [ofReal_re] at h2
    calc _ ≤ (q : ℝ) * (‖(x : ℂ)‖ * ((n + 1 : ℝ) ^ (-(x + 1)))) :=
          mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = _ := by ring
  rw [Complex.im_tsum hsum]
  simp_rw [hterm]
  simp

/-- `LFunction χ x` is strictly positive for real `x ≥ 1` when `χ` is real and nontrivial. -/
lemma LFunction_re_pos_of_one_le {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) (hχ2 : χ ^ 2 = 1) {x : ℝ} (hx : 1 ≤ x) :
    0 < (DirichletCharacter.LFunction χ (x : ℂ)).re := by
  have hpos3 : 0 < (DirichletCharacter.LFunction χ (3 : ℂ)).re := by
    rw [DirichletCharacter.LFunction_eq_LSeries χ (by norm_num)]
    have hsum : Summable (LSeries.term (fun n : ℕ => χ n) 3) :=
      DirichletCharacter.LSeriesSummable_of_one_lt_re χ (by norm_num)
    rw [LSeries, ← hsum.sum_add_tsum_nat_add 2]
    have hhead : ∑ n ∈ Finset.range 2, LSeries.term (fun n : ℕ => χ n) 3 n = 1 := by
      rw [Finset.sum_range_succ, Finset.sum_range_one, LSeries.term_zero, zero_add,
        LSeries.term_of_ne_zero one_ne_zero]
      simp
    rw [hhead, add_re, one_re]
    have htail : ‖∑' n : ℕ, LSeries.term (fun n : ℕ => χ n) 3 (n + 2)‖ ≤ 1 / 2 := by
      have hshift : Summable (fun n : ℕ => LSeries.term (fun n : ℕ => χ n) 3 (n + 2)) :=
        (summable_nat_add_iff 2).mpr hsum
      have htele0 : HasSum (fun n : ℕ => (((n + 1 : ℝ)⁻¹) - ((n + 2 : ℝ)⁻¹))) 1 := by
        simpa using hasSum_inv_sub_inv_shift 0
      have hb : ∀ n : ℕ, ‖LSeries.term (fun n : ℕ => χ n) 3 (n + 2)‖ ≤
          (1 / 2 : ℝ) * (((n + 1 : ℝ)⁻¹) - ((n + 2 : ℝ)⁻¹)) := by
        intro n
        rw [LSeries.term_of_ne_zero (by omega), norm_div, Complex.norm_natCast_cpow_of_pos (by omega)]
        have h3 : ((3 : ℂ).re) = 3 := by norm_num
        rw [h3]
        have h1 : ‖χ (n + 2 : ℕ)‖ ≤ 1 := χ.norm_le_one _
        have h2 : ((n + 2 : ℕ) : ℝ) ^ (3 : ℝ) = ((n + 2 : ℝ) ^ 3) := by
          push_cast; exact Real.rpow_natCast _ 3
        rw [h2]
        have hstep : (1 : ℝ) / ((n + 2 : ℝ) ^ 3) ≤ (1 / 2 : ℝ) * (((n + 1 : ℝ)⁻¹) - ((n + 2 : ℝ)⁻¹)) := by
          have hsub : ((n + 1 : ℝ)⁻¹) - ((n + 2 : ℝ)⁻¹) = 1 / ((n + 1 : ℝ) * (n + 2 : ℝ)) := by
            field_simp; ring
          rw [hsub, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
          have hcub : 2 * ((n + 1 : ℝ) * (n + 2)) ≤ (n + 2 : ℝ) ^ 3 := by
            have hsq : 0 ≤ (n : ℝ) ^ 2 := sq_nonneg _
            have hnn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
            nlinarith
          linarith
        exact (div_le_div_of_nonneg_right h1 (by positivity)).trans hstep
      calc ‖∑' n : ℕ, LSeries.term (fun n : ℕ => χ n) 3 (n + 2)‖
          ≤ ∑' n : ℕ, ‖LSeries.term (fun n : ℕ => χ n) 3 (n + 2)‖ := norm_tsum_le_tsum_norm hshift.norm
        _ ≤ ∑' n : ℕ, (1 / 2 : ℝ) * (((n + 1 : ℝ)⁻¹) - ((n + 2 : ℝ)⁻¹)) :=
            hshift.norm.tsum_le_tsum hb (htele0.summable.mul_left _)
        _ = (1 / 2 : ℝ) * ∑' n : ℕ, (((n + 1 : ℝ)⁻¹) - ((n + 2 : ℝ)⁻¹)) := tsum_mul_left
        _ = 1 / 2 := by rw [htele0.tsum_eq, mul_one]
    have hre_le : |(∑' n : ℕ, LSeries.term (fun n : ℕ => χ n) 3 (n + 2)).re| ≤ 1 / 2 :=
      (Complex.abs_re_le_norm _).trans htail
    linarith [(abs_le.mp hre_le).1]
  have hne : ∀ t : ℝ, 1 ≤ t → (DirichletCharacter.LFunction χ (t : ℂ)).re ≠ 0 := by
    intro t ht hzero
    have him : (DirichletCharacter.LFunction χ (t : ℂ)).im = 0 :=
      LFunction_im_eq_zero_of_real hχ hχ2 (by linarith)
    have h0 : DirichletCharacter.LFunction χ (t : ℂ) = 0 := Complex.ext hzero him
    exact DirichletCharacter.LFunction_ne_zero_of_one_le_re (χ := χ) (Or.inl hχ) (by simpa using ht) h0
  by_contra hle
  push Not at hle
  have hlt : (DirichletCharacter.LFunction χ (x : ℂ)).re < 0 := lt_of_le_of_ne hle (hne x hx)
  let g : ℝ → ℝ := fun t => (DirichletCharacter.LFunction χ (t : ℂ)).re
  have hcont : Continuous g :=
    Complex.continuous_re.comp ((DirichletCharacter.differentiable_LFunction hχ).continuous.comp Complex.continuous_ofReal)
  rcases le_total x 3 with hx3 | h3x
  · have h0mem : (0 : ℝ) ∈ Set.Icc (g x) (g 3) := ⟨hlt.le, hpos3.le⟩
    obtain ⟨t, ht, hgt⟩ := intermediate_value_Icc hx3 hcont.continuousOn h0mem
    exact hne t (le_trans hx ht.1) hgt
  · have h0mem : (0 : ℝ) ∈ Set.Icc (g x) (g 3) := ⟨hlt.le, hpos3.le⟩
    obtain ⟨t, ht, hgt⟩ := intermediate_value_Icc' h3x hcont.continuousOn h0mem
    exact hne t (by linarith [ht.1]) hgt

/-- `riemannZeta x` is real and negative for `0 < x < 1`. -/
lemma riemannZeta_neg_of_Ioo {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    (riemannZeta (x : ℂ)).im = 0 ∧ (riemannZeta (x : ℂ)).re < 0 := by
  let Φ : ZMod 2 → ℂ := fun j => if j = 0 then -1 else 1
  have hsumΦ : ∑ j : ZMod 2, Φ j = 0 := by
    rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide, Finset.sum_pair (by decide)]
    simp [Φ]
  have hdiffΦ : Differentiable ℂ (ZMod.LFunction Φ) := fun s =>
    ZMod.differentiableAt_LFunction Φ s (Or.inr hsumΦ)
  have hrel : ∀ s : ℂ, 1 < s.re → ZMod.LFunction Φ s = (1 - (2 : ℂ) ^ (1 - s)) * riemannZeta s := by
    intro s hs
    rw [ZMod.LFunction_eq_LSeries Φ hs, ← LSeries_one_eq_riemannZeta hs]
    have hsum1 : LSeriesSummable (1 : ℕ → ℂ) s := LSeriesSummable_one_iff.mpr hs
    have hterm_eq : ∀ n : ℕ, LSeries.term (fun k : ℕ => Φ k) s n =
        LSeries.term 1 s n - 2 * (if 2 ∣ n then LSeries.term 1 s n else 0) := by
      intro n
      by_cases hn : n = 0
      · subst hn; simp [LSeries.term_zero]
      · simp only [LSeries.term_of_ne_zero hn, Pi.one_apply, Φ]
        by_cases h2 : 2 ∣ n
        · have hz : (n : ZMod 2) = 0 := (ZMod.natCast_eq_zero_iff n 2).mpr h2
          simp [h2, hz]; ring
        · have hz : (n : ZMod 2) ≠ 0 := fun h => h2 ((ZMod.natCast_eq_zero_iff n 2).mp h)
          simp [h2, hz]
    have heven_sum : ∑' n : ℕ, (if 2 ∣ n then LSeries.term 1 s n else 0) =
        (2 : ℂ) ^ (-s) * LSeries 1 s := by
      have heq : (∑' n : ℕ, if 2 ∣ n then LSeries.term 1 s n else 0) =
          ∑' m : ℕ, LSeries.term 1 s (2 * m) := by
        refine tsum_eq_tsum_of_ne_zero_bij (fun m => 2 * m.1) ?_ ?_ ?_
        · intro a b hab; dsimp only at hab; exact Subtype.ext (by omega)
        · intro n hn
          simp only [Function.mem_support, ne_eq] at hn
          by_cases h2 : 2 ∣ n
          · obtain ⟨m, rfl⟩ := h2
            have hm : LSeries.term 1 s (2 * m) ≠ 0 := by
              simpa [dvd_mul_right] using hn
            exact ⟨⟨m, hm⟩, rfl⟩
          · simp [h2] at hn
        · intro m; simp [dvd_mul_right]
      rw [heq, LSeries, ← tsum_mul_left]
      congr 1; ext m
      by_cases hm : m = 0
      · subst hm; simp [LSeries.term_zero]
      · rw [LSeries.term_of_ne_zero (by omega), LSeries.term_of_ne_zero hm]
        simp only [Pi.one_apply, Nat.cast_mul, Nat.cast_ofNat]
        have hcpow : ((2 : ℂ) * (m : ℂ)) ^ s = (2 : ℂ) ^ s * (m : ℂ) ^ s := by
          have := Complex.mul_cpow_ofReal_nonneg (a := (2 : ℝ)) (b := (m : ℝ)) (by norm_num) (by positivity) (r := s)
          simpa using this
        rw [hcpow, cpow_neg]
        ring
    have hsum_if : Summable (fun n : ℕ => if 2 ∣ n then LSeries.term 1 s n else 0) :=
      Summable.of_norm_bounded hsum1.norm (fun n => by split_ifs <;> simp)
    rw [LSeries, show (fun n => LSeries.term (fun k : ℕ => Φ k) s n) =
        (fun n => LSeries.term 1 s n - 2 * (if 2 ∣ n then LSeries.term 1 s n else 0)) from funext hterm_eq,
      hsum1.tsum_sub (hsum_if.mul_left 2), tsum_mul_left, heven_sum]
    have h2pow : (2 : ℂ) ^ (1 - s) = 2 * (2 : ℂ) ^ (-s) := by
      rw [sub_eq_add_neg, Complex.cpow_add _ _ (by norm_num), cpow_one]
    rw [h2pow, LSeries]; ring
  have hrel_all : ∀ s : ℂ, s ≠ 1 → ZMod.LFunction Φ s = (1 - (2 : ℂ) ^ (1 - s)) * riemannZeta s := by
    let U : Set ℂ := {s : ℂ | s ≠ 1}
    have hUopen : IsOpen U := isOpen_ne
    have hUconn : IsPreconnected U :=
      (isConnected_compl_singleton_of_one_lt_rank (by simp) (1 : ℂ)).isPreconnected
    have hAn1 : AnalyticOnNhd ℂ (ZMod.LFunction Φ) U := hdiffΦ.differentiableOn.analyticOnNhd hUopen
    have hAn2 : AnalyticOnNhd ℂ (fun s => (1 - (2 : ℂ) ^ (1 - s)) * riemannZeta s) U := by
      refine DifferentiableOn.analyticOnNhd ?_ hUopen
      intro s hs
      have h1 : DifferentiableAt ℂ (fun z : ℂ => 1 - (2 : ℂ) ^ (1 - z)) s :=
        (differentiableAt_const 1).sub ((differentiableAt_const (2 : ℂ)).cpow
          ((differentiableAt_const 1).sub differentiableAt_id) (Or.inl (by norm_num)))
      exact (h1.mul (differentiableAt_riemannZeta hs)).differentiableWithinAt
    have hEqOn : Set.EqOn (ZMod.LFunction Φ) (fun s => (1 - (2 : ℂ) ^ (1 - s)) * riemannZeta s) U := by
      refine hAn1.eqOn_of_preconnected_of_eventuallyEq hAn2 hUconn (show (2 : ℂ) ≠ 1 by norm_num) ?_
      have hmem : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) :=
        (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
      filter_upwards [hmem] with z hz
      exact hrel z hz
    exact fun s hs => hEqOn hs
  have heta_pos : (ZMod.LFunction Φ (x : ℂ)).im = 0 ∧ 0 < (ZMod.LFunction Φ (x : ℂ)).re := by
    let g : ℂ → ℂ := fun z => ∑' m : ℕ, (((2 * m + 1 : ℕ) : ℂ) ^ (-z) - ((2 * m + 2 : ℕ) : ℂ) ^ (-z))
    let V : Set ℂ := {z : ℂ | 0 < z.re}
    have hVopen : IsOpen V := isOpen_lt continuous_const Complex.continuous_re
    have hterm_b : ∀ (m : ℕ) (z : ℂ), 0 < z.re →
        ‖((2 * m + 1 : ℕ) : ℂ) ^ (-z) - ((2 * m + 2 : ℕ) : ℂ) ^ (-z)‖ ≤
          ‖z‖ * ((2 * m + 1 : ℝ) ^ (-(z.re + 1))) := fun m z hz => by
      simpa [Nat.cast_add, Nat.cast_mul] using norm_cpow_neg_sub_le (2 * m) z hz
    have hUnif : TendstoLocallyUniformlyOn (fun N z => ∑ m ∈ Finset.range N,
        (((2 * m + 1 : ℕ) : ℂ) ^ (-z) - ((2 * m + 2 : ℕ) : ℂ) ^ (-z))) g atTop V := by
      rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hVopen]
      intro K hKV hKcomp
      rcases K.eq_empty_or_nonempty with rfl | hKne
      · simp [tendstoUniformlyOn_empty]
      obtain ⟨z₀, hz₀K, hz₀min⟩ := hKcomp.exists_isMinOn hKne Complex.continuous_re.continuousOn
      obtain ⟨z₁, hz₁K, hz₁max⟩ := hKcomp.exists_isMaxOn hKne continuous_norm.continuousOn
      set δ := z₀.re
      have hδ : 0 < δ := hKV hz₀K
      have hMsum : Summable (fun m : ℕ => ‖z₁‖ * ((m + 1 : ℝ) ^ (-(δ + 1)))) :=
        (summable_nat_add_one_rpow_neg (by linarith)).mul_left _
      refine tendstoUniformlyOn_tsum_nat hMsum fun m z hzK => ?_
      calc ‖((2 * m + 1 : ℕ) : ℂ) ^ (-z) - ((2 * m + 2 : ℕ) : ℂ) ^ (-z)‖
          ≤ ‖z‖ * ((2 * m + 1 : ℝ) ^ (-(z.re + 1))) := hterm_b m z (lt_of_lt_of_le hδ (hz₀min hzK))
        _ ≤ ‖z₁‖ * ((m + 1 : ℝ) ^ (-(δ + 1))) := by
            refine mul_le_mul (hz₁max hzK) ?_ (by positivity) (norm_nonneg _)
            calc ((2 * m + 1 : ℝ) ^ (-(z.re + 1)))
                ≤ ((2 * m + 1 : ℝ) ^ (-(δ + 1))) :=
                  Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) m])
                    (by have hle : z₀.re ≤ z.re := hz₀min hzK; dsimp only [δ]; linarith)
              _ ≤ ((m + 1 : ℝ) ^ (-(δ + 1))) :=
                  Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
    have hdiffg : DifferentiableOn ℂ g V := by
      refine hUnif.differentiableOn (Eventually.of_forall fun N => ?_) hVopen
      refine DifferentiableOn.fun_sum fun m _ => DifferentiableOn.sub ?_ ?_
      · intro z _; exact ((differentiableAt_const _).cpow differentiableAt_id.neg
          (Or.inl (by simp; positivity : 0 < (((2 * m + 1 : ℕ) : ℂ)).re))).differentiableWithinAt
      · intro z _; exact ((differentiableAt_const _).cpow differentiableAt_id.neg
          (Or.inl (by simp; positivity : 0 < (((2 * m + 2 : ℕ) : ℂ)).re))).differentiableWithinAt
    have heq_gt : ∀ z : ℂ, 1 < z.re → ZMod.LFunction Φ z = g z := by
      intro z hz
      rw [ZMod.LFunction_eq_LSeries Φ hz]
      have hsumL := ZMod.LSeriesSummable_of_one_lt_re Φ hz
      have hlimL : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range (2 * N + 1), LSeries.term (fun n : ℕ => Φ n) z k)
          atTop (𝓝 (LSeries (fun n : ℕ => Φ n) z)) :=
        (hsumL.hasSum.tendsto_sum_nat).comp (tendsto_atTop_mono (fun N => show N ≤ 2 * N + 1 by omega) tendsto_id)
      have hsumG : Summable (fun m : ℕ => ((2 * m + 1 : ℕ) : ℂ) ^ (-z) - ((2 * m + 2 : ℕ) : ℂ) ^ (-z)) := by
        refine Summable.of_norm_bounded ((summable_nat_add_one_rpow_neg (by linarith : 1 < z.re + 1)).mul_left ‖z‖) ?_
        intro m
        refine (hterm_b m z (by linarith)).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg z))
        exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
      have hpair : ∀ N : ℕ, ∑ k ∈ Finset.range (2 * N + 1), LSeries.term (fun n : ℕ => Φ n) z k =
          ∑ m ∈ Finset.range N, (((2 * m + 1 : ℕ) : ℂ) ^ (-z) - ((2 * m + 2 : ℕ) : ℂ) ^ (-z)) := by
        intro N
        induction N with
        | zero => simp [LSeries.term_zero]
        | succ N ih =>
          rw [show 2 * (N + 1) + 1 = (2 * N + 1) + 1 + 1 by omega,
            Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
          have h1 : LSeries.term (fun n : ℕ => Φ n) z (2 * N + 1) = ((2 * N + 1 : ℕ) : ℂ) ^ (-z) := by
            rw [LSeries.term_of_ne_zero (by omega)]
            have hz1 : ((2 * N + 1 : ℕ) : ZMod 2) ≠ 0 := by
              rw [ne_eq, ZMod.natCast_eq_zero_iff]; omega
            dsimp only [Φ]
            rw [if_neg hz1, cpow_neg, one_div]
          have h2 : LSeries.term (fun n : ℕ => Φ n) z (2 * N + 1 + 1) = -((2 * N + 2 : ℕ) : ℂ) ^ (-z) := by
            rw [show 2 * N + 1 + 1 = 2 * N + 2 by omega, LSeries.term_of_ne_zero (by omega)]
            have hz2 : ((2 * N + 2 : ℕ) : ZMod 2) = 0 := by
              rw [ZMod.natCast_eq_zero_iff]; omega
            dsimp only [Φ]
            rw [if_pos hz2, cpow_neg, neg_div, one_div]
          rw [h1, h2]; ring
      simp_rw [hpair] at hlimL
      exact tendsto_nhds_unique hlimL hsumG.hasSum.tendsto_sum_nat
    have hVconn : IsPreconnected V := Convex.isPreconnected fun a ha b hb u v hu hv huv => by
      simp only [V, Set.mem_ofPred_eq, add_re, real_smul, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero] at ha hb ⊢
      rcases lt_or_eq_of_le hu with hu' | rfl <;> nlinarith
    have hEqV : ZMod.LFunction Φ (x : ℂ) = g (x : ℂ) := by
      have hEqOn := (hdiffΦ.differentiableOn.analyticOnNhd hVopen).eqOn_of_preconnected_of_eventuallyEq
        (hdiffg.analyticOnNhd hVopen) hVconn (show (2 : ℂ) ∈ V by simp [V])
        (Filter.eventually_of_mem ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp))
          fun z hz => heq_gt z hz)
      exact hEqOn (show (x : ℂ) ∈ V by simpa [V] using hx0)
    rw [hEqV]
    have hsumx : Summable (fun m : ℕ => ((2 * m + 1 : ℕ) : ℂ) ^ (-(x : ℂ)) - ((2 * m + 2 : ℕ) : ℂ) ^ (-(x : ℂ))) := by
      refine Summable.of_norm_bounded ((summable_nat_add_one_rpow_neg (by linarith : 1 < x + 1)).mul_left ‖(x : ℂ)‖) ?_
      intro m
      refine (hterm_b m (x : ℂ) (by simpa using hx0)).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      simp only [ofReal_re]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
    have hreal_m : ∀ m : ℕ, (((2 * m + 1 : ℕ) : ℂ) ^ (-(x : ℂ)) - ((2 * m + 2 : ℕ) : ℂ) ^ (-(x : ℂ))) =
        ((((2 * m + 1 : ℝ) ^ (-x) - (2 * m + 2 : ℝ) ^ (-x) : ℝ)) : ℂ) := by
      intro m
      rw [← ofReal_natCast, ← ofReal_natCast, ← ofReal_neg, ← ofReal_cpow (by positivity),
        ← ofReal_cpow (by positivity), ← ofReal_sub]
      push_cast; rfl
    have hre_pos_m : ∀ m : ℕ, 0 < ((2 * m + 1 : ℝ) ^ (-x) - (2 * m + 2 : ℝ) ^ (-x)) := by
      intro m
      rw [sub_pos]
      exact Real.rpow_lt_rpow_of_neg (by positivity) (by linarith) (by linarith)
    constructor
    · rw [Complex.im_tsum hsumx]
      simp_rw [hreal_m, ofReal_im]
      simp
    · rw [Complex.re_tsum hsumx]
      have hsum_re : Summable (fun m : ℕ => ((2 * m + 1 : ℝ) ^ (-x) - (2 * m + 2 : ℝ) ^ (-x))) := by
        have := Complex.reCLM.summable hsumx
        simp_rw [Complex.reCLM_apply, hreal_m, ofReal_re] at this
        exact this
      have htsum : (∑' m : ℕ, ((((2 * m + 1 : ℕ) : ℂ) ^ (-(x : ℂ)) - ((2 * m + 2 : ℕ) : ℂ) ^ (-(x : ℂ)))).re) =
          ∑' m : ℕ, ((2 * m + 1 : ℝ) ^ (-x) - (2 * m + 2 : ℝ) ^ (-x)) := by
        congr 1; ext m; rw [hreal_m, ofReal_re]
      rw [htsum]
      exact hsum_re.tsum_pos (fun m => (hre_pos_m m).le) 0 (hre_pos_m 0)
  have hxne : (x : ℂ) ≠ 1 := by exact_mod_cast hx1.ne
  have heq := hrel_all (x : ℂ) hxne
  have hfac : (1 - (2 : ℂ) ^ (1 - (x : ℂ))) = ((1 - (2 : ℝ) ^ (1 - x) : ℝ) : ℂ) := by
    rw [← ofReal_one, ← ofReal_sub, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
      ← ofReal_cpow (by norm_num : (0 : ℝ) ≤ 2), ofReal_sub, ofReal_one]
  have hfac_neg : 1 - (2 : ℝ) ^ (1 - x) < 0 := by
    have : (1 : ℝ) < (2 : ℝ) ^ (1 - x) := Real.one_lt_rpow (by norm_num) (by linarith)
    linarith
  rw [hfac] at heq
  have him_eq := congrArg Complex.im heq
  have hre_eq := congrArg Complex.re heq
  simp only [mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, mul_re, sub_zero] at him_eq hre_eq
  rw [heta_pos.1] at him_eq
  have hzim : (riemannZeta (x : ℂ)).im = 0 := by
    rcases mul_eq_zero.mp him_eq.symm with h | h
    · linarith
    · exact h
  have hzre : (riemannZeta (x : ℂ)).re < 0 := by nlinarith [heta_pos.2]
  exact ⟨hzim, hzre⟩

/-!
### Part 2: Estermann's Lemma and Siegel's Theorem
-/

/-- The entire function `z ↦ (z - 1) * riemannZeta z` updated to `1` at `z = 1`. -/
noncomputable def zetaTimesSubOne (z : ℂ) : ℂ :=
  Function.update (fun w : ℂ => (w - 1) * riemannZeta w) 1 1 z

lemma differentiable_zetaTimesSubOne : Differentiable ℂ zetaTimesSubOne := by
  have hcont : ContinuousAt zetaTimesSubOne 1 := by
    rw [Metric.continuousAt_iff]
    intro ε hε
    have hev : zetaTimesSubOne =ᶠ[𝓝[≠] (1 : ℂ)] fun w => (w - 1) * riemannZeta w := by
      filter_upwards [self_mem_nhdsWithin] with w hw
      exact Function.update_of_ne hw _ _
    have htend : Tendsto zetaTimesSubOne (𝓝[≠] (1 : ℂ)) (𝓝 1) :=
      riemannZeta_residue_one.congr' hev.symm
    rw [Metric.tendsto_nhdsWithin_nhds] at htend
    obtain ⟨δ, hδ, hball⟩ := htend ε hε
    refine ⟨δ, hδ, fun w hw => ?_⟩
    rw [show zetaTimesSubOne 1 = 1 from Function.update_self 1 1 _]
    by_cases h1 : w = 1
    · subst h1; simp [zetaTimesSubOne, hε]
    · exact hball h1 hw
  have hdiff_ne : DifferentiableOn ℂ zetaTimesSubOne (Set.univ \ {1}) := by
    intro z hz
    have hne : z ≠ 1 := by simpa using hz.2
    have hev : zetaTimesSubOne =ᶠ[𝓝 z] fun w => (w - 1) * riemannZeta w := by
      filter_upwards [isOpen_ne.mem_nhds hne] with w hw
      exact Function.update_of_ne hw _ _
    have hd : DifferentiableAt ℂ (fun w => (w - 1) * riemannZeta w) z :=
      (differentiableAt_id.sub (differentiableAt_const 1)).mul (differentiableAt_riemannZeta hne)
    exact (hd.congr_of_eventuallyEq hev).differentiableWithinAt
  have hdiffOn : DifferentiableOn ℂ zetaTimesSubOne Set.univ :=
    (Complex.differentiableOn_compl_singleton_and_continuousAt_iff Filter.univ_mem).mp ⟨hdiff_ne, hcont⟩
  exact differentiableOn_univ.mp hdiffOn

lemma zetaTimesSubOne_one : zetaTimesSubOne 1 = 1 := Function.update_self 1 1 _

lemma zetaTimesSubOne_ne_one {z : ℂ} (hz : z ≠ 1) :
    zetaTimesSubOne z = (z - 1) * riemannZeta z := Function.update_of_ne hz _ _

/-- Bound on `‖riemannZeta z‖` on the circle `‖z - 2‖ = 3/2`. -/
lemma exists_zeta_sphere_bound :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ z ∈ Metric.sphere (2 : ℂ) (3 / 2 : ℝ), ‖riemannZeta z‖ ≤ C₀ := by
  have hcomp : IsCompact (Metric.sphere (2 : ℂ) (3 / 2 : ℝ)) := isCompact_sphere _ _
  have hne : (Metric.sphere (2 : ℂ) (3 / 2 : ℝ)).Nonempty :=
    NormedSpace.sphere_nonempty.mpr (by norm_num)
  have hcont : ContinuousOn (fun z => ‖riemannZeta z‖) (Metric.sphere (2 : ℂ) (3 / 2 : ℝ)) := by
    refine ContinuousOn.norm fun z hz => ?_
    have hz1 : z ≠ 1 := by
      intro h
      rw [h, Metric.mem_sphere, dist_eq_norm] at hz
      norm_num at hz
    exact (differentiableAt_riemannZeta hz1).continuousAt.continuousWithinAt
  obtain ⟨z₀, _, hmax⟩ := hcomp.exists_isMaxOn hne hcont
  exact ⟨max 1 ‖riemannZeta z₀‖, le_max_left _ _, fun z hz => (hmax hz).trans (le_max_right _ _)⟩

/-- Convolution of four multiplicative functions with prime values `1, x, y, x*y` in `{-1, 0, 1}` is nonnegative. -/
lemma conv4_prime_pow_nonneg (x y : ℝ) (hx : x = 0 ∨ x = 1 ∨ x = -1) (hy : y = 0 ∨ y = 1 ∨ y = -1)
    (k : ℕ) :
    0 ≤ ∑ a ∈ Finset.range (k + 1), ∑ b ∈ Finset.range (k + 1 - a),
      ∑ c ∈ Finset.range (k + 1 - a - b), x ^ a * y ^ b * (x * y) ^ c := by
  -- Helper: convolution of 1 and (-1) at m is 1 if even, 0 if odd, always ≥ 0
  have h1m1 : ∀ m : ℕ, 0 ≤ ∑ j ∈ Finset.range (m + 1), (-1 : ℝ) ^ j := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · have : ∑ j ∈ Finset.range (r + r + 1 + 1), (-1 : ℝ) ^ j = 0 := by
          clear ih
          induction r with
          | zero => simp [Finset.sum_range_succ]
          | succ r ih' =>
            rw [show (r + 1) + (r + 1) + 1 + 1 = (r + r + 1 + 1) + 1 + 1 by omega,
              Finset.sum_range_succ, Finset.sum_range_succ, ih']
            have h1 : (-1 : ℝ) ^ (r + r + 1 + 1) = 1 := by
              rw [show r + r + 1 + 1 = 2 * (r + 1) by omega, pow_mul]; norm_num
            have h2 : (-1 : ℝ) ^ (r + r + 1 + 1 + 1) = -1 := by
              rw [pow_succ, h1]; norm_num
            linarith
        linarith
      · rw [Finset.sum_range_succ]
        have h1 : (-1 : ℝ) ^ (2 * r + 1 + 1) = 1 := by
          rw [show 2 * r + 1 + 1 = 2 * (r + 1) by omega, pow_mul]; norm_num
        linarith
  -- Helper: alternating triangular sum T(m) = ∑_{b=0}^m ∑_{c=0}^{m-b} (-1)^(b+c)
  have htri_val : ∀ m : ℕ,
      (∑ b ∈ Finset.range (m + 1), ∑ c ∈ Finset.range (m + 1 - b), (-1 : ℝ) ^ (b + c)) =
        if Even m then ((m / 2 + 1 : ℕ) : ℝ) else -((m / 2 + 1 : ℕ) : ℝ) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hsplit : (∑ b ∈ Finset.range (m + 2), ∑ c ∈ Finset.range (m + 2 - b), (-1 : ℝ) ^ (b + c)) =
          (∑ b ∈ Finset.range (m + 1), ∑ c ∈ Finset.range (m + 1 - b), (-1 : ℝ) ^ (b + c)) +
          ((m + 2 : ℕ) : ℝ) * (-1 : ℝ) ^ (m + 1) := by
        rw [Finset.sum_range_succ]
        have hlast : ∑ c ∈ Finset.range (m + 2 - (m + 1)), (-1 : ℝ) ^ ((m + 1) + c) = (-1 : ℝ) ^ (m + 1) := by
          rw [show m + 2 - (m + 1) = 1 by omega]; simp
        rw [hlast]
        have hinner : ∑ b ∈ Finset.range (m + 1), ∑ c ∈ Finset.range (m + 2 - b), (-1 : ℝ) ^ (b + c) =
            (∑ b ∈ Finset.range (m + 1), ∑ c ∈ Finset.range (m + 1 - b), (-1 : ℝ) ^ (b + c)) +
            ∑ _b ∈ Finset.range (m + 1), (-1 : ℝ) ^ (m + 1) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun b hb => ?_
          rw [Finset.mem_range] at hb
          rw [show m + 2 - b = (m + 1 - b) + 1 by omega, Finset.sum_range_succ]
          congr 1; congr 1; omega
        rw [hinner, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast; ring
      rw [hsplit, ih]
      rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · have hev : Even (r + r) := ⟨r, rfl⟩
        have hnev : ¬ Even (r + r + 1) := by intro ⟨t, ht⟩; omega
        rw [if_pos hev, if_neg hnev]
        have hp : (-1 : ℝ) ^ (r + r + 1) = -1 := by
          rw [pow_succ, show r + r = 2 * r by omega, pow_mul]; norm_num
        rw [hp, show (r + r) / 2 = r by omega, show (r + r + 1) / 2 = r by omega]
        push_cast; ring
      · have hnev : ¬ Even (2 * r + 1) := by intro ⟨t, ht⟩; omega
        have hev : Even (2 * r + 1 + 1) := ⟨r + 1, by omega⟩
        rw [if_neg hnev, if_pos hev]
        have hp : (-1 : ℝ) ^ (2 * r + 1 + 1) = 1 := by
          rw [show 2 * r + 1 + 1 = 2 * (r + 1) by omega, pow_mul]; norm_num
        rw [hp, show (2 * r + 1) / 2 = r by omega, show (2 * r + 1 + 1) / 2 = r + 1 by omega]
        push_cast; ring
  have hsum_tri_nn : ∀ n : ℕ,
      0 ≤ ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1 - a),
        ∑ c ∈ Finset.range (n + 1 - a - b), (-1 : ℝ) ^ (b + c) := by
    intro n
    have hrew : (∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1 - a),
        ∑ c ∈ Finset.range (n + 1 - a - b), (-1 : ℝ) ^ (b + c)) =
        ∑ m ∈ Finset.range (n + 1),
          (if Even m then ((m / 2 + 1 : ℕ) : ℝ) else -((m / 2 + 1 : ℕ) : ℝ)) := by
      rw [← Finset.sum_range_reflect (fun m =>
        if Even m then ((m / 2 + 1 : ℕ) : ℝ) else -((m / 2 + 1 : ℕ) : ℝ)) (n + 1)]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [Finset.mem_range] at ha
      have hm : n + 1 - 1 - a = n - a := by omega
      rw [hm, ← htri_val (n - a)]
      have hlen : n - a + 1 = n + 1 - a := by omega
      rw [hlen]
    rw [hrew]
    have hval : ∀ n : ℕ, (∑ m ∈ Finset.range (n + 1),
        (if Even m then ((m / 2 + 1 : ℕ) : ℝ) else -((m / 2 + 1 : ℕ) : ℝ))) =
        if Even n then ((n / 2 + 1 : ℕ) : ℝ) else 0 := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ih]
        rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
        · have hev : Even (r + r) := ⟨r, rfl⟩
          have hnev : ¬ Even (r + r + 1) := by intro ⟨t, ht⟩; omega
          simp only [hev, hnev, ↓reduceIte, show (r + r) / 2 = r by omega, show (r + r + 1) / 2 = r by omega]
          ring
        · have hnev : ¬ Even (2 * r + 1) := by intro ⟨t, ht⟩; omega
          have hev : Even (2 * r + 1 + 1) := ⟨r + 1, by omega⟩
          simp only [hev, hnev, ↓reduceIte]
          ring
    rw [hval n]
    split_ifs <;> positivity
  have hcube_tri : ∀ f : ℕ → ℕ → ℕ → ℝ,
      (∑ a ∈ Finset.range (k + 1), ∑ b ∈ Finset.range (k + 1 - a),
        ∑ c ∈ Finset.range (k + 1 - a - b), f a b c) =
      ∑ p ∈ ((Finset.range (k + 1) ×ˢ Finset.range (k + 1)) ×ˢ Finset.range (k + 1)).filter
        (fun p => p.1.1 + p.1.2 + p.2 ≤ k), f p.1.1 p.1.2 p.2 := by
    intro f
    rw [Finset.sum_filter, Finset.sum_product, Finset.sum_product]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.mem_range] at ha
    rw [← Finset.sum_subset (show Finset.range (k + 1 - a) ⊆ Finset.range (k + 1) by
      intro x hx; rw [Finset.mem_range] at hx ⊢; omega)]
    · refine Finset.sum_congr rfl fun b hb => ?_
      rw [Finset.mem_range] at hb
      rw [← Finset.sum_subset (show Finset.range (k + 1 - a - b) ⊆ Finset.range (k + 1) by
        intro x hx; rw [Finset.mem_range] at hx ⊢; omega)]
      · refine Finset.sum_congr rfl fun c hc => ?_
        rw [Finset.mem_range] at hc
        dsimp only; rw [if_pos (by omega)]
      · intro c hc hnc
        rw [Finset.mem_range] at hc hnc
        dsimp only; rw [if_neg (by omega)]
    · intro b hb hnb
      rw [Finset.mem_range] at hb hnb
      refine Finset.sum_eq_zero fun c _ => by dsimp only; rw [if_neg (by omega)]
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
  · refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun c _ => by positivity
  · refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun c _ => by positivity
  · have hrew : (∑ a ∈ Finset.range (k + 1), ∑ b ∈ Finset.range (k + 1 - a),
        ∑ c ∈ Finset.range (k + 1 - a - b), (0 : ℝ) ^ a * (-1 : ℝ) ^ b * (0 * -1 : ℝ) ^ c) =
        ∑ b ∈ Finset.range (k + 1), (-1 : ℝ) ^ b := by
      rw [Finset.sum_eq_single 0]
      · simp only [pow_zero, one_mul, Nat.sub_zero, zero_mul]
        refine Finset.sum_congr rfl fun b hb => ?_
        rw [Finset.sum_eq_single 0]
        · simp
        · intro c _ hc0; simp [zero_pow hc0]
        · intro h0; exfalso; apply h0; rw [Finset.mem_range] at hb ⊢; omega
      · intro a _ ha0
        refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ => by simp [zero_pow ha0]
      · intro h0; exfalso; exact h0 (Finset.mem_range.mpr (Nat.succ_pos k))
    rw [hrew]; exact h1m1 k
  · refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun c _ => by positivity
  · refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun c _ => by positivity
  · -- (1, -1)
    convert hsum_tri_nn k using 1
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
    rw [one_pow, one_mul, one_mul, pow_add]
  · -- (-1, 0)
    have hrew : (∑ a ∈ Finset.range (k + 1), ∑ b ∈ Finset.range (k + 1 - a),
        ∑ c ∈ Finset.range (k + 1 - a - b), (-1 : ℝ) ^ a * (0 : ℝ) ^ b * (-1 * 0 : ℝ) ^ c) =
        ∑ a ∈ Finset.range (k + 1), (-1 : ℝ) ^ a := by
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [Finset.sum_eq_single 0]
      · simp only [pow_zero, mul_one, Nat.sub_zero, mul_zero]
        rw [Finset.sum_eq_single 0]
        · simp
        · intro c _ hc0; simp [zero_pow hc0]
        · intro h0; exfalso; apply h0; rw [Finset.mem_range] at ha ⊢; omega
      · intro b _ hb0
        refine Finset.sum_eq_zero fun c _ => by simp [zero_pow hb0]
      · intro h0; exfalso; apply h0; rw [Finset.mem_range] at ha ⊢; omega
    rw [hrew]; exact h1m1 k
  · -- (-1, 1): swap (a, b, c) -> (b, a, c) on the cube filter
    have hswap : (∑ a ∈ Finset.range (k + 1), ∑ b ∈ Finset.range (k + 1 - a),
        ∑ c ∈ Finset.range (k + 1 - a - b), (-1 : ℝ) ^ a * (1 : ℝ) ^ b * (-1 * 1 : ℝ) ^ c) =
        ∑ a ∈ Finset.range (k + 1), ∑ b ∈ Finset.range (k + 1 - a),
          ∑ c ∈ Finset.range (k + 1 - a - b), (-1 : ℝ) ^ (b + c) := by
      rw [hcube_tri, hcube_tri]
      refine Finset.sum_bij (fun p _ => ((p.1.2, p.1.1), p.2)) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢; omega
      · intro p₁ _ p₂ _ heq
        rcases p₁ with ⟨⟨a₁, b₁⟩, c₁⟩; rcases p₂ with ⟨⟨a₂, b₂⟩, c₂⟩
        simp only [Prod.mk.injEq] at heq
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := heq; rfl
      · intro q hq
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq
        exact ⟨((q.1.2, q.1.1), q.2), by simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega, rfl⟩
      · intro p _; simp [pow_add]
    rw [hswap]; exact hsum_tri_nn k
  · -- (-1, -1): rotate (a, b, c) -> (c, a, b) on the cube filter
    have hrot : (∑ a ∈ Finset.range (k + 1), ∑ b ∈ Finset.range (k + 1 - a),
        ∑ c ∈ Finset.range (k + 1 - a - b), (-1 : ℝ) ^ a * (-1 : ℝ) ^ b * (-1 * -1 : ℝ) ^ c) =
        ∑ a ∈ Finset.range (k + 1), ∑ b ∈ Finset.range (k + 1 - a),
          ∑ c ∈ Finset.range (k + 1 - a - b), (-1 : ℝ) ^ (b + c) := by
      rw [hcube_tri, hcube_tri]
      refine Finset.sum_bij (fun p _ => ((p.2, p.1.1), p.1.2)) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢; omega
      · intro p₁ _ p₂ _ heq
        rcases p₁ with ⟨⟨a₁, b₁⟩, c₁⟩; rcases p₂ with ⟨⟨a₂, b₂⟩, c₂⟩
        simp only [Prod.mk.injEq] at heq
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := heq; rfl
      · intro q hq
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq
        exact ⟨((q.1.2, q.2), q.1.1), by simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega, rfl⟩
      · intro p _; simp [show (-1 : ℝ) * -1 = 1 by norm_num, pow_add]
    rw [hrot]; exact hsum_tri_nn k

private noncomputable def charToAF {N : ℕ} (χ : DirichletCharacter ℂ N) : ArithmeticFunction ℂ :=
  ⟨fun n => if n = 0 then 0 else χ n, by simp⟩

private lemma charToAF_isMultiplicative {N : ℕ} (χ : DirichletCharacter ℂ N) :
    (charToAF χ).IsMultiplicative := by
  refine ⟨by simp [charToAF], fun {m n} _ => ?_⟩
  by_cases hm : m = 0
  · subst hm; simp [charToAF]
  · by_cases hn : n = 0
    · subst hn; simp [charToAF]
    · have hmn : m * n ≠ 0 := mul_ne_zero hm hn
      simp [charToAF, hm, hn, hmn, map_mul]

private lemma charToAF_LSeries_eq {N : ℕ} (χ : DirichletCharacter ℂ N) (z : ℂ) :
    LSeries (charToAF χ ·) z = LSeries (fun n : ℕ => χ n) z := by
  refine LSeries_congr ?_ z
  intro n hn
  simp [charToAF, hn]

private lemma charToAF_LSeriesSummable {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {z : ℂ} (hz : 1 < z.re) : LSeriesSummable (charToAF χ ·) z := by
  refine (DirichletCharacter.LSeriesSummable_of_one_lt_re χ hz).congr fun n => ?_
  by_cases hn : n = 0
  · subst hn; simp [LSeries.term_zero]
  · simp [charToAF, hn]

private noncomputable def estChi3 {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂]
    (χ₁ : DirichletCharacter ℂ q₁) (χ₂ : DirichletCharacter ℂ q₂) :
    DirichletCharacter ℂ (q₁ * q₂) :=
  DirichletCharacter.changeLevel (dvd_mul_right q₁ q₂) χ₁ *
  DirichletCharacter.changeLevel (dvd_mul_left q₂ q₁) χ₂

private noncomputable def estConv {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂]
    (χ₁ : DirichletCharacter ℂ q₁) (χ₂ : DirichletCharacter ℂ q₂) :
    ArithmeticFunction ℂ :=
  (ArithmeticFunction.zeta : ArithmeticFunction ℂ) *
    charToAF χ₁ * charToAF χ₂ * charToAF (estChi3 χ₁ χ₂)

private lemma zetaAF_LSeriesSummable {z : ℂ} (hz : 1 < z.re) :
    LSeriesSummable (fun n => (ArithmeticFunction.zeta : ArithmeticFunction ℂ) n) z := by
  refine (LSeriesSummable_one_iff.mpr hz).congr fun n => ?_
  by_cases hn : n = 0
  · subst hn; simp [LSeries.term_zero]
  · simp [LSeries.term_of_ne_zero hn, ArithmeticFunction.zeta_apply, hn, one_div]

private lemma zetaAF_LSeries_eq {z : ℂ} (hz : 1 < z.re) :
    LSeries (fun n => (ArithmeticFunction.zeta : ArithmeticFunction ℂ) n) z = riemannZeta z := by
  rw [← LSeries_one_eq_riemannZeta hz]
  refine LSeries_congr ?_ z
  intro n hn
  simp [ArithmeticFunction.zeta_apply, hn]

private lemma estChi3_prime {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂]
    (χ₁ : DirichletCharacter ℂ q₁) (χ₂ : DirichletCharacter ℂ q₂)
    {p : ℕ} (hp : p.Prime) :
    estChi3 χ₁ χ₂ p = χ₁ p * χ₂ p := by
  have : NeZero (q₁ * q₂) := ⟨mul_ne_zero (NeZero.ne q₁) (NeZero.ne q₂)⟩
  dsimp only [estChi3]
  rw [MulChar.mul_apply]
  by_cases h1 : p ∣ q₁
  · have hc1 : χ₁ p = 0 := χ₁.map_nonunit (by
      rw [ZMod.isUnit_iff_coprime]
      intro hcop
      have := Nat.dvd_gcd (dvd_refl p) h1
      rw [hcop] at this
      exact hp.not_dvd_one this)
    have hc3 : DirichletCharacter.changeLevel (dvd_mul_right q₁ q₂) χ₁ p = 0 :=
      (DirichletCharacter.changeLevel (dvd_mul_right q₁ q₂) χ₁).map_nonunit (by
        rw [ZMod.isUnit_iff_coprime]
        intro hcop
        have := Nat.dvd_gcd (dvd_refl p) (dvd_mul_of_dvd_left h1 q₂)
        rw [hcop] at this
        exact hp.not_dvd_one this)
    rw [hc1, hc3, zero_mul, zero_mul]
  · by_cases h2 : p ∣ q₂
    · have hc2 : χ₂ p = 0 := χ₂.map_nonunit (by
        rw [ZMod.isUnit_iff_coprime]
        intro hcop
        have := Nat.dvd_gcd (dvd_refl p) h2
        rw [hcop] at this
        exact hp.not_dvd_one this)
      have hc3 : DirichletCharacter.changeLevel (dvd_mul_left q₂ q₁) χ₂ p = 0 :=
        (DirichletCharacter.changeLevel (dvd_mul_left q₂ q₁) χ₂).map_nonunit (by
          rw [ZMod.isUnit_iff_coprime]
          intro hcop
          have := Nat.dvd_gcd (dvd_refl p) (dvd_mul_of_dvd_right h2 q₁)
          rw [hcop] at this
          exact hp.not_dvd_one this)
      rw [hc2, hc3, mul_zero, mul_zero]
    · have hcop : Nat.Coprime p (q₁ * q₂) :=
        (hp.coprime_iff_not_dvd.mpr h1).mul_right (hp.coprime_iff_not_dvd.mpr h2)
      have hu : IsUnit ((p : ℕ) : ZMod (q₁ * q₂)) := (ZMod.isUnit_iff_coprime p (q₁ * q₂)).mpr hcop
      have hpeq : ((p : ℕ) : ZMod (q₁ * q₂)) = (hu.unit : ZMod (q₁ * q₂)) := hu.unit_spec.symm
      rw [hpeq, DirichletCharacter.changeLevel_eq_cast_of_dvd χ₁ (dvd_mul_right q₁ q₂) hu.unit,
        DirichletCharacter.changeLevel_eq_cast_of_dvd χ₂ (dvd_mul_left q₂ q₁) hu.unit,
        ← hpeq, ZMod.cast_natCast (dvd_mul_right q₁ q₂) p, ZMod.cast_natCast (dvd_mul_left q₂ q₁) p]

private lemma estConv_isMultiplicative {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂]
    (χ₁ : DirichletCharacter ℂ q₁) (χ₂ : DirichletCharacter ℂ q₂) :
    (estConv χ₁ χ₂).IsMultiplicative := by
  have hz : ((ArithmeticFunction.zeta : ArithmeticFunction ℂ)).IsMultiplicative := by
    refine ⟨by simp [ArithmeticFunction.zeta_apply], fun {m n} _ => ?_⟩
    by_cases hm : m = 0
    · subst hm; simp [ArithmeticFunction.zeta_apply]
    · by_cases hn : n = 0
      · subst hn; simp [ArithmeticFunction.zeta_apply]
      · simp [ArithmeticFunction.zeta_apply, hm, hn, mul_ne_zero]
  exact ((hz.mul (charToAF_isMultiplicative χ₁)).mul
    (charToAF_isMultiplicative χ₂)).mul (charToAF_isMultiplicative (estChi3 χ₁ χ₂))

private lemma estConv_prime_pow_nonneg {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂]
    (χ₁ : DirichletCharacter ℂ q₁) (χ₂ : DirichletCharacter ℂ q₂)
    (hχ₁₂ : χ₁ ^ 2 = 1) (hχ₂₂ : χ₂ ^ 2 = 1) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    0 ≤ estConv χ₁ χ₂ (p ^ k) := by
  let χ₃ := estChi3 χ₁ χ₂
  have h1 : ∀ (f g : ArithmeticFunction ℂ) (m : ℕ),
      (f * g) (p ^ m) = ∑ i ∈ Finset.range (m + 1), f (p ^ i) * g (p ^ (m - i)) := by
    intro f g m
    rw [ArithmeticFunction.mul_apply]
    symm
    refine Finset.sum_bij (fun i _ => (p ^ i, p ^ (m - i))) ?_ ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_range] at hi
      rw [Nat.mem_divisorsAntidiagonal]
      exact ⟨by rw [← pow_add, show i + (m - i) = m by omega], pow_ne_zero m hp.ne_zero⟩
    · intro i₁ _ i₂ _ heq
      have hfst : p ^ i₁ = p ^ i₂ := congrArg Prod.fst heq
      exact Nat.pow_right_injective hp.two_le hfst
    · intro x hx
      rw [Nat.mem_divisorsAntidiagonal] at hx
      obtain ⟨i, him, hx1⟩ := (Nat.dvd_prime_pow hp).mp ⟨x.2, hx.1.symm⟩
      have hx2 : x.2 = p ^ (m - i) := by
        apply mul_left_cancel₀ (pow_ne_zero i hp.ne_zero)
        rw [← hx1, hx.1, hx1, ← pow_add, show i + (m - i) = m by omega]
      exact ⟨i, Finset.mem_range.mpr (by omega), Prod.ext hx1.symm hx2.symm⟩
    · intro _ _; rfl
  have hval : ∀ {N : ℕ} (χ : DirichletCharacter ℂ N) (m : ℕ),
      charToAF χ (p ^ m) = (χ p) ^ m := fun {N} χ m => by
    simp [charToAF, hp.ne_zero, map_pow]
  have hstep1 : ∀ m : ℕ, ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) * charToAF χ₁) (p ^ m) =
      ∑ i ∈ Finset.range (m + 1), (χ₁ p) ^ i := fun m => by
    rw [h1]
    have hrev : ∑ i ∈ Finset.range (m + 1), (ArithmeticFunction.zeta : ArithmeticFunction ℂ) (p ^ i) *
        charToAF χ₁ (p ^ (m - i)) = ∑ i ∈ Finset.range (m + 1), (χ₁ p) ^ (m - i) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hval]; simp [ArithmeticFunction.zeta_apply, hp.ne_zero]
    rw [hrev]; exact Finset.sum_range_reflect (fun i => (χ₁ p) ^ i) (m + 1)
  have hstep2 : ∀ m : ℕ, (((ArithmeticFunction.zeta : ArithmeticFunction ℂ) * charToAF χ₁) *
      charToAF χ₂) (p ^ m) =
      ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m + 1 - i), (χ₁ p) ^ i * (χ₂ p) ^ j := fun m => by
    rw [h1]
    have hrev : ∑ j ∈ Finset.range (m + 1),
        ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) * charToAF χ₁) (p ^ j) *
          charToAF χ₂ (p ^ (m - j)) =
        ∑ j ∈ Finset.range (m + 1), ∑ i ∈ Finset.range (m - j + 1), (χ₁ p) ^ i * (χ₂ p) ^ j := by
      have hr := Finset.sum_range_reflect (fun j =>
        ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) * charToAF χ₁) (p ^ (m - j)) *
          charToAF χ₂ (p ^ j)) (m + 1)
      calc ∑ j ∈ Finset.range (m + 1),
            ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) * charToAF χ₁) (p ^ j) *
              charToAF χ₂ (p ^ (m - j))
          = ∑ j ∈ Finset.range (m + 1),
              ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) * charToAF χ₁) (p ^ (m - (m + 1 - 1 - j))) *
                charToAF χ₂ (p ^ (m + 1 - 1 - j)) := by
              refine Finset.sum_congr rfl fun j hj => ?_
              rw [Finset.mem_range] at hj
              rw [show m + 1 - 1 - j = m - j by omega, show m - (m - j) = j by omega]
        _ = ∑ j ∈ Finset.range (m + 1),
              ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) * charToAF χ₁) (p ^ (m - j)) *
                charToAF χ₂ (p ^ j) := hr
        _ = ∑ j ∈ Finset.range (m + 1), ∑ i ∈ Finset.range (m - j + 1), (χ₁ p) ^ i * (χ₂ p) ^ j :=
              Finset.sum_congr rfl fun j _ => by rw [hstep1, hval, Finset.sum_mul]
    rw [hrev, Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun q _ => ⟨q.2, q.1⟩) ?_ ?_ ?_ ?_
    · intro q hq; simp only [Finset.mem_sigma, Finset.mem_range] at hq ⊢; omega
    · intro q₁ _ q₂ _ heq; rcases q₁ with ⟨a₁, b₁⟩; rcases q₂ with ⟨a₂, b₂⟩
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq; obtain ⟨rfl, rfl⟩ := heq; rfl
    · intro q hq; simp only [Finset.mem_sigma, Finset.mem_range] at hq
      exact ⟨⟨q.2, q.1⟩, by simp only [Finset.mem_sigma, Finset.mem_range]; omega, rfl⟩
    · intro _ _; rfl
  have hconv_val : estConv χ₁ χ₂ (p ^ k) =
      ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k + 1 - i),
        ∑ l ∈ Finset.range (k + 1 - i - j), (χ₁ p) ^ i * (χ₂ p) ^ j * (χ₃ p) ^ l := by
    dsimp only [estConv]; rw [h1]
    have h3 : ∑ l ∈ Finset.range (k + 1),
        (((ArithmeticFunction.zeta : ArithmeticFunction ℂ) * charToAF χ₁) *
          charToAF χ₂) (p ^ l) * charToAF χ₃ (p ^ (k - l)) =
        ∑ l ∈ Finset.range (k + 1), ∑ i ∈ Finset.range (k - l + 1),
          ∑ j ∈ Finset.range (k - l + 1 - i), (χ₁ p) ^ i * (χ₂ p) ^ j * (χ₃ p) ^ l := by
      have hr := Finset.sum_range_reflect (fun l =>
        (((ArithmeticFunction.zeta : ArithmeticFunction ℂ) * charToAF χ₁) *
          charToAF χ₂) (p ^ (k - l)) * charToAF χ₃ (p ^ l)) (k + 1)
      calc ∑ l ∈ Finset.range (k + 1),
            (((ArithmeticFunction.zeta : ArithmeticFunction ℂ) * charToAF χ₁) *
              charToAF χ₂) (p ^ l) * charToAF χ₃ (p ^ (k - l))
          = ∑ l ∈ Finset.range (k + 1),
              (((ArithmeticFunction.zeta : ArithmeticFunction ℂ) * charToAF χ₁) *
                charToAF χ₂) (p ^ (k - (k + 1 - 1 - l))) * charToAF χ₃ (p ^ (k + 1 - 1 - l)) := by
              refine Finset.sum_congr rfl fun l hl => ?_
              rw [Finset.mem_range] at hl
              rw [show k + 1 - 1 - l = k - l by omega, show k - (k - l) = l by omega]
        _ = ∑ l ∈ Finset.range (k + 1),
              (((ArithmeticFunction.zeta : ArithmeticFunction ℂ) * charToAF χ₁) *
                charToAF χ₂) (p ^ (k - l)) * charToAF χ₃ (p ^ l) := hr
        _ = ∑ l ∈ Finset.range (k + 1), ∑ i ∈ Finset.range (k - l + 1),
              ∑ j ∈ Finset.range (k - l + 1 - i), (χ₁ p) ^ i * (χ₂ p) ^ j * (χ₃ p) ^ l :=
              Finset.sum_congr rfl fun l _ => by
                rw [hstep2, hval, Finset.sum_mul]
                exact Finset.sum_congr rfl fun i _ => Finset.sum_mul _ _ _
    rw [h3]
    have hcube : ∀ f : ℕ → ℕ → ℕ → ℂ,
        (∑ x ∈ Finset.range (k + 1), ∑ y ∈ Finset.range (k + 1 - x),
          ∑ z ∈ Finset.range (k + 1 - x - y), f x y z) =
        ∑ q ∈ ((Finset.range (k + 1) ×ˢ Finset.range (k + 1)) ×ˢ Finset.range (k + 1)).filter
          (fun q => q.1.1 + q.1.2 + q.2 ≤ k), f q.1.1 q.1.2 q.2 := by
      intro f
      rw [Finset.sum_filter, Finset.sum_product, Finset.sum_product]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [Finset.mem_range] at hx
      rw [← Finset.sum_subset (show Finset.range (k + 1 - x) ⊆ Finset.range (k + 1) by
        intro y hy; rw [Finset.mem_range] at hy ⊢; omega)]
      · refine Finset.sum_congr rfl fun y hy => ?_
        rw [Finset.mem_range] at hy
        rw [← Finset.sum_subset (show Finset.range (k + 1 - x - y) ⊆ Finset.range (k + 1) by
          intro z hz; rw [Finset.mem_range] at hz ⊢; omega)]
        · refine Finset.sum_congr rfl fun z hz => by rw [Finset.mem_range] at hz; dsimp only; rw [if_pos (by omega)]
        · intro z hz hnz; rw [Finset.mem_range] at hz hnz; dsimp only; rw [if_neg (by omega)]
      · intro y hy hny; rw [Finset.mem_range] at hy hny
        exact Finset.sum_eq_zero fun z _ => by dsimp only; rw [if_neg (by omega)]
    have hlhs_eq : (∑ l ∈ Finset.range (k + 1), ∑ i ∈ Finset.range (k - l + 1),
        ∑ j ∈ Finset.range (k - l + 1 - i), (χ₁ p) ^ i * (χ₂ p) ^ j * (χ₃ p) ^ l) =
        ∑ l ∈ Finset.range (k + 1), ∑ i ∈ Finset.range (k + 1 - l),
          ∑ j ∈ Finset.range (k + 1 - l - i), (χ₁ p) ^ i * (χ₂ p) ^ j * (χ₃ p) ^ l := by
      refine Finset.sum_congr rfl fun l hl => ?_
      rw [Finset.mem_range] at hl
      rw [show k - l + 1 = k + 1 - l by omega]
    rw [hlhs_eq, hcube, hcube]
    refine Finset.sum_bij (fun q _ => ((q.1.2, q.2), q.1.1)) ?_ ?_ ?_ ?_
    · intro q hq; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq ⊢; omega
    · intro q₁ _ q₂ _ heq; rcases q₁ with ⟨⟨l₁, i₁⟩, j₁⟩; rcases q₂ with ⟨⟨l₂, i₂⟩, j₂⟩
      simp only [Prod.mk.injEq] at heq; obtain ⟨⟨rfl, rfl⟩, rfl⟩ := heq; rfl
    · intro q hq; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq
      exact ⟨((q.2, q.1.1), q.1.2), by simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega, rfl⟩
    · intro _ _; rfl
  rw [hconv_val, estChi3_prime χ₁ χ₂ hp]
  obtain ⟨hi1, hr1⟩ := real_char_im_eq_zero hχ₁₂ p
  obtain ⟨hi2, hr2⟩ := real_char_im_eq_zero hχ₂₂ p
  have hc1 : χ₁ p = ((χ₁ p).re : ℂ) := Complex.ext rfl (by simpa using hi1)
  have hc2 : χ₂ p = ((χ₂ p).re : ℂ) := Complex.ext rfl (by simpa using hi2)
  rw [hc1, hc2]
  have hcast : (∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k + 1 - i),
      ∑ l ∈ Finset.range (k + 1 - i - j),
        (((χ₁ p).re : ℂ) ^ i * ((χ₂ p).re : ℂ) ^ j * (((χ₁ p).re : ℂ) * ((χ₂ p).re : ℂ)) ^ l)) =
      (((∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k + 1 - i),
        ∑ l ∈ Finset.range (k + 1 - i - j),
          ((χ₁ p).re) ^ i * ((χ₂ p).re) ^ j * (((χ₁ p).re) * ((χ₂ p).re)) ^ l : ℝ)) : ℂ) := by
    push_cast; rfl
  rw [hcast, Complex.zero_le_real]
  exact conv4_prime_pow_nonneg _ _ hr1 hr2 k

/-- Helper 1 for Estermann: the 4-fold Dirichlet convolution `a = ζ * χ₁ * χ₂ * χ₃` is nonnegative,
has `a 1 = 1`, `LSeries a z = ζ(z) L₁(z) L₂(z) L₃(z)` for `Re z > 1`, and abscissa `≤ 1`. -/
private lemma estermann_conv_props {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂]
    (χ₁ : DirichletCharacter ℂ q₁) (χ₂ : DirichletCharacter ℂ q₂)
    (hχ₁₂ : χ₁ ^ 2 = 1) (hχ₂₂ : χ₂ ^ 2 = 1) :
    estConv χ₁ χ₂ 1 = 1 ∧ (∀ n : ℕ, 0 ≤ estConv χ₁ χ₂ n) ∧
      (∀ z : ℂ, 1 < z.re →
        LSeries (estConv χ₁ χ₂ ·) z = riemannZeta z * DirichletCharacter.LFunction χ₁ z *
          DirichletCharacter.LFunction χ₂ z * DirichletCharacter.LFunction (estChi3 χ₁ χ₂) z) ∧
      LSeries.abscissaOfAbsConv (estConv χ₁ χ₂ ·) ≤ 1 := by
  have : NeZero (q₁ * q₂) := ⟨mul_ne_zero (NeZero.ne q₁) (NeZero.ne q₂)⟩
  let χ₃ := estChi3 χ₁ χ₂
  let a := estConv χ₁ χ₂
  have ha_mult : a.IsMultiplicative := estConv_isMultiplicative χ₁ χ₂
  have ha1 : a 1 = 1 := ha_mult.1
  have ha_nonneg : ∀ n : ℕ, 0 ≤ a n := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [a]
    · rw [ha_mult.multiplicative_factorization a hn0]
      exact Finset.prod_nonneg fun p hp =>
        estConv_prime_pow_nonneg χ₁ χ₂ hχ₁₂ hχ₂₂
          (Nat.prime_of_mem_primeFactors (by simpa using hp)) (n.factorization p)
  have hLa_eq : ∀ z : ℂ, 1 < z.re →
      LSeries (a ·) z = riemannZeta z * DirichletCharacter.LFunction χ₁ z *
        DirichletCharacter.LFunction χ₂ z * DirichletCharacter.LFunction χ₃ z := by
    intro z hz
    have hsζ := zetaAF_LSeriesSummable hz
    have hs1 := charToAF_LSeriesSummable χ₁ hz
    have hs2 := charToAF_LSeriesSummable χ₂ hz
    have hs3 := charToAF_LSeriesSummable χ₃ hz
    have hmul1 := ArithmeticFunction.LSeriesSummable_mul hsζ hs1
    have hmul2 := ArithmeticFunction.LSeriesSummable_mul hmul1 hs2
    have h1 : LSeries (a ·) z =
        LSeries (fun n => (ArithmeticFunction.zeta : ArithmeticFunction ℂ) n) z *
        LSeries (fun n => charToAF χ₁ n) z *
        LSeries (fun n => charToAF χ₂ n) z *
        LSeries (fun n => charToAF χ₃ n) z := by
      dsimp only [a, estConv]
      rw [ArithmeticFunction.LSeries_mul' hmul2 hs3, ArithmeticFunction.LSeries_mul' hmul1 hs2,
        ArithmeticFunction.LSeries_mul' hsζ hs1]
    rw [h1, zetaAF_LSeries_eq hz, charToAF_LSeries_eq, charToAF_LSeries_eq, charToAF_LSeries_eq,
      DirichletCharacter.LFunction_eq_LSeries χ₁ hz, DirichletCharacter.LFunction_eq_LSeries χ₂ hz,
      DirichletCharacter.LFunction_eq_LSeries χ₃ hz]
  have habs_le : LSeries.abscissaOfAbsConv (a ·) ≤ 1 := by
    refine LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun x hx => ?_
    have hz : 1 < (x : ℂ).re := by simpa using hx
    exact ArithmeticFunction.LSeriesSummable_mul
      (ArithmeticFunction.LSeriesSummable_mul
        (ArithmeticFunction.LSeriesSummable_mul (zetaAF_LSeriesSummable hz) (charToAF_LSeriesSummable χ₁ hz))
        (charToAF_LSeriesSummable χ₂ hz))
      (charToAF_LSeriesSummable χ₃ hz)
  exact ⟨ha1, ha_nonneg, hLa_eq, habs_le⟩

set_option maxHeartbeats 600000 in
/-- Core Estermann inequality for two real characters `χ₁` (mod `q₁`), `χ₂` (mod `q₂`) whose product `χ₃` (mod `q₁*q₂`) is nontrivial. -/
theorem estermann_ineq :
    ∃ C₁ : ℝ, 1 ≤ C₁ ∧
      ∀ {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂]
        (χ₁ : DirichletCharacter ℂ q₁) (χ₂ : DirichletCharacter ℂ q₂)
        (hχ₁ : χ₁ ≠ 1) (hχ₂ : χ₂ ≠ 1) (hχ₁₂ : χ₁ ^ 2 = 1) (hχ₂₂ : χ₂ ^ 2 = 1),
        letI : NeZero (q₁ * q₂) := ⟨mul_ne_zero (NeZero.ne q₁) (NeZero.ne q₂)⟩
        let χ₃ : DirichletCharacter ℂ (q₁ * q₂) :=
          DirichletCharacter.changeLevel (dvd_mul_right q₁ q₂) χ₁ *
          DirichletCharacter.changeLevel (dvd_mul_left q₂ q₁) χ₂
        χ₃ ≠ 1 →
        ∀ β : ℝ, (7 / 8 : ℝ) ≤ β → β < 1 →
          let lam : ℝ := (DirichletCharacter.LFunction χ₁ 1 *
            DirichletCharacter.LFunction χ₂ 1 * DirichletCharacter.LFunction χ₃ 1).re
          let Fβ : ℝ := (riemannZeta (β : ℂ) * DirichletCharacter.LFunction χ₁ (β : ℂ) *
            DirichletCharacter.LFunction χ₂ (β : ℂ) * DirichletCharacter.LFunction χ₃ (β : ℂ)).re
          ∀ M : ℕ, 1 ≤ M →
            1 - lam * ((2 - β) ^ M) / (1 - β) -
              4 * C₁ * ((q₁ * q₂ : ℝ) ^ 2) * ((3 / 4 : ℝ) ^ M) ≤ Fβ := by
  obtain ⟨C₀, hC₀ge, hC₀⟩ := exists_zeta_sphere_bound
  refine ⟨1331 * C₀ + 54, by linarith, ?_⟩
  intro q₁ q₂ _ _ χ₁ χ₂ hχ₁ hχ₂ hχ₁₂ hχ₂₂ χ₃ hχ₃ β hβl hβu lam Fβ M hM1
  have : NeZero (q₁ * q₂) := ⟨mul_ne_zero (NeZero.ne q₁) (NeZero.ne q₂)⟩
  have hχ₃₂ : χ₃ ^ 2 = 1 := by
    dsimp only [χ₃]
    rw [mul_pow, ← map_pow, ← map_pow, hχ₁₂, hχ₂₂, map_one, map_one, one_mul]
  let a : ArithmeticFunction ℂ := estConv χ₁ χ₂
  obtain ⟨ha1, ha_nonneg, hLa_eq, habs_le⟩ := estermann_conv_props χ₁ χ₂ hχ₁₂ hχ₂₂
  -- Entire function H(z) = zetaTimesSubOne z * L₁ z * L₂ z * L₃ z, and G = dslope H 1
  let H : ℂ → ℂ := fun z => zetaTimesSubOne z * DirichletCharacter.LFunction χ₁ z *
    DirichletCharacter.LFunction χ₂ z * DirichletCharacter.LFunction χ₃ z
  have hHdiff : Differentiable ℂ H :=
    ((differentiable_zetaTimesSubOne.mul (DirichletCharacter.differentiable_LFunction hχ₁)).mul
      (DirichletCharacter.differentiable_LFunction hχ₂)).mul
      (DirichletCharacter.differentiable_LFunction hχ₃)
  let lamC : ℂ := DirichletCharacter.LFunction χ₁ 1 *
    DirichletCharacter.LFunction χ₂ 1 * DirichletCharacter.LFunction χ₃ 1
  have hH1 : H 1 = lamC := by simp [H, lamC, zetaTimesSubOne_one]
  let G : ℂ → ℂ := dslope H 1
  have hGdiff : Differentiable ℂ G := by
    have hOn := (Complex.differentiableOn_dslope (c := (1 : ℂ)) (s := Set.univ) Filter.univ_mem).mpr
      hHdiff.differentiableOn
    exact differentiableOn_univ.mp hOn
  have hG_ne : ∀ z : ℂ, z ≠ 1 →
      G z = riemannZeta z * DirichletCharacter.LFunction χ₁ z *
        DirichletCharacter.LFunction χ₂ z * DirichletCharacter.LFunction χ₃ z - lamC / (z - 1) := by
    intro z hz
    dsimp only [G]
    rw [dslope_of_ne _ hz, slope_def_field, hH1]
    dsimp only [H]
    rw [zetaTimesSubOne_ne_one hz]
    have hsub : z - 1 ≠ 0 := sub_ne_zero.mpr hz
    field_simp
  -- lamC is real
  have hlam_im : lamC.im = 0 := by
    have h1 := LFunction_im_eq_zero_of_real hχ₁ hχ₁₂ one_pos
    have h2 := LFunction_im_eq_zero_of_real hχ₂ hχ₂₂ one_pos
    have h3 := LFunction_im_eq_zero_of_real hχ₃ hχ₃₂ one_pos
    simp only [lamC, ofReal_one] at h1 h2 h3 ⊢
    simp [Complex.mul_im, h1, h2, h3]
  have hlam_eq : lamC = (lam : ℂ) := Complex.ext rfl (by simpa using hlam_im)
  -- Sphere bound on G on |z - 2| = 3/2
  have hG_sphere : ∀ z ∈ Metric.sphere (2 : ℂ) (3 / 2 : ℝ),
      ‖G z‖ ≤ (1331 * C₀ + 54) * ((q₁ * q₂ : ℝ) ^ 2) := by
    intro z hz
    have hdist : ‖z - 2‖ = 3 / 2 := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
    have hzre : (1 / 2 : ℝ) ≤ z.re := by
      have : |z.re - 2| ≤ 3 / 2 := by
        have := Complex.abs_re_le_norm (z - 2)
        simpa [hdist] using this
      linarith [(abs_le.mp this).1]
    have hznorm : ‖z‖ ≤ 7 / 2 := by
      calc ‖z‖ = ‖(z - 2) + 2‖ := by ring_nf
        _ ≤ ‖z - 2‖ + ‖(2 : ℂ)‖ := norm_add_le _ _
        _ = 3 / 2 + 2 := by rw [hdist]; norm_num
        _ = 7 / 2 := by norm_num
    have hz1norm : (1 / 2 : ℝ) ≤ ‖z - 1‖ := by
      have htri : ‖z - 2‖ ≤ ‖z - 1‖ + ‖(-1 : ℂ)‖ := by
        have : z - 2 = (z - 1) + (-1) := by ring
        rw [this]; exact norm_add_le _ _
      rw [hdist, norm_neg, norm_one] at htri
      linarith
    have hz1 : z ≠ 1 := by
      intro h; rw [h, sub_self, norm_zero] at hz1norm; linarith
    rw [hG_ne z hz1]
    have hbζ : ‖riemannZeta z‖ ≤ C₀ := hC₀ z hz
    have hb1 : ‖DirichletCharacter.LFunction χ₁ z‖ ≤ 11 * (q₁ : ℝ) :=
      (norm_LFunction_le_of_re_ge_half χ₁ hχ₁ hzre).trans (by nlinarith [show (0 : ℝ) ≤ q₁ by positivity])
    have hb2 : ‖DirichletCharacter.LFunction χ₂ z‖ ≤ 11 * (q₂ : ℝ) :=
      (norm_LFunction_le_of_re_ge_half χ₂ hχ₂ hzre).trans (by nlinarith [show (0 : ℝ) ≤ q₂ by positivity])
    have hb3 : ‖DirichletCharacter.LFunction χ₃ z‖ ≤ 11 * ((q₁ * q₂ : ℕ) : ℝ) :=
      (norm_LFunction_le_of_re_ge_half χ₃ hχ₃ hzre).trans (by nlinarith [show (0 : ℝ) ≤ (q₁ * q₂ : ℕ) by positivity])
    have hbl1 : ‖DirichletCharacter.LFunction χ₁ 1‖ ≤ 3 * (q₁ : ℝ) := by
      simpa using norm_LFunction_le_of_re_ge_half χ₁ hχ₁ (s := 1) (by norm_num)
    have hbl2 : ‖DirichletCharacter.LFunction χ₂ 1‖ ≤ 3 * (q₂ : ℝ) := by
      simpa using norm_LFunction_le_of_re_ge_half χ₂ hχ₂ (s := 1) (by norm_num)
    have hbl3 : ‖DirichletCharacter.LFunction χ₃ 1‖ ≤ 3 * ((q₁ * q₂ : ℕ) : ℝ) := by
      simpa using norm_LFunction_le_of_re_ge_half χ₃ hχ₃ (s := 1) (by norm_num)
    have hF : ‖riemannZeta z * DirichletCharacter.LFunction χ₁ z *
        DirichletCharacter.LFunction χ₂ z * DirichletCharacter.LFunction χ₃ z‖ ≤
        1331 * C₀ * ((q₁ * q₂ : ℝ) ^ 2) := by
      rw [norm_mul, norm_mul, norm_mul]
      push_cast at hb3
      have h12 : ‖riemannZeta z‖ * ‖DirichletCharacter.LFunction χ₁ z‖ ≤ C₀ * (11 * q₁) :=
        mul_le_mul hbζ hb1 (norm_nonneg _) (by positivity)
      have h123 : ‖riemannZeta z‖ * ‖DirichletCharacter.LFunction χ₁ z‖ *
          ‖DirichletCharacter.LFunction χ₂ z‖ ≤ C₀ * (11 * q₁) * (11 * q₂) :=
        mul_le_mul h12 hb2 (norm_nonneg _) (by positivity)
      have h1234 : ‖riemannZeta z‖ * ‖DirichletCharacter.LFunction χ₁ z‖ *
          ‖DirichletCharacter.LFunction χ₂ z‖ * ‖DirichletCharacter.LFunction χ₃ z‖ ≤
          C₀ * (11 * q₁) * (11 * q₂) * (11 * (q₁ * q₂)) :=
        mul_le_mul h123 hb3 (norm_nonneg _) (by positivity)
      linarith
    have hL : ‖lamC / (z - 1)‖ ≤ 54 * ((q₁ * q₂ : ℝ) ^ 2) := by
      rw [norm_div]
      have hlam_b : ‖lamC‖ ≤ 27 * ((q₁ * q₂ : ℝ) ^ 2) := by
        dsimp only [lamC]; rw [norm_mul, norm_mul]; push_cast at hbl3
        have h12 := mul_le_mul hbl1 hbl2 (norm_nonneg _) (by positivity)
        have h123 := mul_le_mul h12 hbl3 (norm_nonneg _) (by positivity)
        linarith
      calc ‖lamC‖ / ‖z - 1‖ ≤ (27 * ((q₁ * q₂ : ℝ) ^ 2)) / (1 / 2) :=
            div_le_div₀ (by positivity) hlam_b (by norm_num) hz1norm
        _ = 54 * ((q₁ * q₂ : ℝ) ^ 2) := by ring
    exact (norm_sub_le _ _).trans (by linarith)
  -- Taylor series of G centered at 2 evaluated at β
  have hTaylor := Complex.hasSum_taylorSeries_of_entire hGdiff 2 (β : ℂ)
  -- Identify iteratedDeriv m G 2 using equality on {z | 1 < z.re}
  have hEqGt1 : Set.EqOn G (fun z => LSeries (a ·) z - lamC * (z - 1)⁻¹) {z : ℂ | 1 < z.re} := by
    intro z hz
    have hz1 : z ≠ 1 := by intro h; rw [h] at hz; simp at hz
    rw [hG_ne z hz1]
    exact congrArg (· - lamC * (z - 1)⁻¹) (hLa_eq z hz).symm |>.trans (by ring) |> fun h => by
      rw [div_eq_mul_inv]; exact h
  have hOpenGt1 : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have h2mem : (2 : ℂ) ∈ {z : ℂ | 1 < z.re} := by simp
  have hinv_deriv : ∀ m : ℕ, iteratedDeriv m (fun z : ℂ => lamC * (z - 1)⁻¹) (2 : ℂ) =
      lamC * ((-1 : ℂ) ^ m * (m.factorial : ℂ)) := by
    have hgen : ∀ m : ℕ, ∀ z : ℂ, z ≠ 1 →
        iteratedDeriv m (fun w : ℂ => lamC * (w - 1)⁻¹) z =
          lamC * ((-1 : ℂ) ^ m * (m.factorial : ℂ) * (z - 1) ^ (-(m + 1 : ℤ))) := by
      intro m
      induction m with
      | zero => intro z _; simp
      | succ m ih =>
        intro z hz
        rw [iteratedDeriv_succ]
        have hev : iteratedDeriv m (fun w : ℂ => lamC * (w - 1)⁻¹) =ᶠ[𝓝 z]
            fun w => lamC * ((-1 : ℂ) ^ m * (m.factorial : ℂ) * (w - 1) ^ (-(m + 1 : ℤ))) := by
          filter_upwards [isOpen_ne.mem_nhds hz] with w hw
          exact ih w hw
        rw [hev.deriv_eq]
        have hd : HasDerivAt (fun w : ℂ => lamC * ((-1 : ℂ) ^ m * (m.factorial : ℂ) * (w - 1) ^ (-(m + 1 : ℤ))))
            (lamC * ((-1 : ℂ) ^ m * (m.factorial : ℂ) * (((-(m + 1 : ℤ) : ℤ) : ℂ) * (z - 1) ^ (-(m + 1 : ℤ) - 1)))) z := by
          refine HasDerivAt.const_mul _ (HasDerivAt.const_mul _ ?_)
          have hsub : HasDerivAt (fun w : ℂ => w - 1) 1 z :=
            (hasDerivAt_id z).sub_const 1
          have hzpow := hasDerivAt_zpow (-(m + 1 : ℤ)) (z - 1) (Or.inl (sub_ne_zero.mpr hz))
          have hcomp := hzpow.comp z hsub
          simpa only [Function.comp_def, mul_one] using hcomp
        rw [hd.deriv]
        have hexp : (-(m + 1 : ℤ) - 1 : ℤ) = -((m + 1 : ℕ) + 1 : ℤ) := by omega
        rw [hexp, Nat.factorial_succ]
        push_cast
        ring
    intro m
    have h := hgen m 2 (by norm_num)
    rw [show (2 : ℂ) - 1 = 1 by norm_num, one_zpow, mul_one] at h
    exact h
  have hderivG : ∀ m : ℕ,
      iteratedDeriv m G 2 =
        iteratedDeriv m (LSeries (a ·)) 2 - lamC * ((-1 : ℂ) ^ m * (m.factorial : ℂ)) := by
    intro m
    rw [hEqGt1.iteratedDeriv_of_isOpen hOpenGt1 m h2mem]
    have hAn1 : AnalyticAt ℂ (LSeries (a ·)) 2 := by
      have hdiff : DifferentiableOn ℂ (LSeries (a ·)) {z : ℂ | 1 < z.re} := by
        have hEqRhs : Set.EqOn (LSeries (a ·))
            (fun z => riemannZeta z * DirichletCharacter.LFunction χ₁ z *
              DirichletCharacter.LFunction χ₂ z * DirichletCharacter.LFunction χ₃ z)
            {z : ℂ | 1 < z.re} := fun z hz => hLa_eq z hz
        refine DifferentiableOn.congr ?_ hEqRhs
        intro z hz
        have hz1 : z ≠ 1 := by intro h; rw [h] at hz; simp at hz
        exact ((((differentiableAt_riemannZeta hz1).mul
          (DirichletCharacter.differentiable_LFunction hχ₁ z)).mul
          (DirichletCharacter.differentiable_LFunction hχ₂ z)).mul
          (DirichletCharacter.differentiable_LFunction hχ₃ z)).differentiableWithinAt
      exact hdiff.analyticAt (hOpenGt1.mem_nhds h2mem)
    have hinvAn : AnalyticAt ℂ (fun z : ℂ => (z - 1)⁻¹) 2 :=
      (analyticAt_id.sub analyticAt_const).inv (by norm_num)
    have hAn2 : AnalyticAt ℂ (fun z : ℂ => lamC * (z - 1)⁻¹) 2 :=
      analyticAt_const.mul hinvAn
    change iteratedDeriv m ((LSeries (a ·)) - (fun z => lamC * (z - 1)⁻¹)) 2 = _
    rw [iteratedDeriv_sub (hAn1.contDiffAt.of_le le_top) (hAn2.contDiffAt.of_le le_top),
      hinv_deriv m]
  -- Each term in the Taylor series at β:
  let c : ℕ → ℂ := fun m => (m.factorial : ℂ)⁻¹ * ((β : ℂ) - 2) ^ m * iteratedDeriv m G 2
  have hTaylor' : HasSum c (G (β : ℂ)) :=
    hTaylor.congr_fun fun m => by simp [c, smul_eq_mul, mul_assoc]
  -- Split Taylor series at M: G β = (∑_{m < M} c m) + (∑'_{m} c (m + M))
  have hsplit : G (β : ℂ) = (∑ m ∈ Finset.range M, c m) + ∑' m : ℕ, c (m + M) :=
    hTaylor'.tsum_eq.symm.trans (hTaylor'.summable.sum_add_tsum_nat_add M).symm
  -- Real part of head sum:
  have hhead_re : ∀ m : ℕ, (c m).re =
      (((m.factorial : ℝ)⁻¹ * ((-1 : ℂ) ^ m * iteratedDeriv m (LSeries (a ·)) 2).re) - lam) *
        (2 - β) ^ m := by
    intro m
    dsimp only [c]
    rw [hderivG m]
    have hneg : ((β : ℂ) - 2) ^ m = (-1 : ℂ) ^ m * ((2 - β : ℝ) : ℂ) ^ m := by
      rw [← mul_pow]; congr 1; push_cast; ring
    have hfact_ne : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hrew : (m.factorial : ℂ)⁻¹ * ((β : ℂ) - 2) ^ m *
        (iteratedDeriv m (LSeries (a ·)) 2 - lamC * ((-1 : ℂ) ^ m * (m.factorial : ℂ))) =
        ((m.factorial : ℂ)⁻¹ * ((-1 : ℂ) ^ m * iteratedDeriv m (LSeries (a ·)) 2) - lamC) *
          ((2 - β : ℝ) : ℂ) ^ m := by
      rw [hneg]
      have hsq : (-1 : ℂ) ^ m * (-1 : ℂ) ^ m = 1 := by rw [← mul_pow]; norm_num
      field_simp
      linear_combination -lamC * (m.factorial : ℂ) * ((2 - β : ℝ) : ℂ) ^ m * hsq
    rw [hrew, ← ofReal_pow, mul_re, ofReal_im, mul_zero, sub_zero, sub_re, ← ofReal_natCast,
      ← ofReal_inv, mul_re, ofReal_im, zero_mul, sub_zero, hlam_eq, ofReal_re, ofReal_re, ofReal_re]
  have hb_nonneg : ∀ m : ℕ, 0 ≤ ((-1 : ℂ) ^ m * iteratedDeriv m (LSeries (a ·)) 2).re := by
    intro m
    have hlt2 : (1 : EReal) < ((2 : ℝ) : EReal) := by
      change ((1 : ℝ) : EReal) < ((2 : ℝ) : EReal)
      exact EReal.coe_lt_coe_iff.mpr (by norm_num)
    have h := LSeries.iteratedDeriv_alternating ha_nonneg (x := (2 : ℝ))
      (lt_of_le_of_lt habs_le hlt2) m
    have h2c : ((2 : ℝ) : ℂ) = 2 := by norm_num
    rw [h2c] at h
    exact (Complex.le_def.mp h).1
  have hb0_ge_one : 1 ≤ (LSeries (a ·) 2).re := by
    have hsum : Summable (LSeries.term (a ·) 2) := by
      have hz2 : 1 < (2 : ℂ).re := by norm_num
      exact ArithmeticFunction.LSeriesSummable_mul
        (ArithmeticFunction.LSeriesSummable_mul
          (ArithmeticFunction.LSeriesSummable_mul (zetaAF_LSeriesSummable hz2) (charToAF_LSeriesSummable χ₁ hz2))
          (charToAF_LSeriesSummable χ₂ hz2))
        (charToAF_LSeriesSummable χ₃ hz2)
    have hsum_re : Summable (fun n : ℕ => (LSeries.term (a ·) 2 n).re) :=
      Complex.reCLM.summable hsum
    rw [LSeries, Complex.re_tsum hsum]
    have h1 : (LSeries.term (a ·) 2 1).re = 1 := by
      rw [LSeries.term_of_ne_zero one_ne_zero, ha1]; simp
    have hnn : ∀ n : ℕ, 0 ≤ (LSeries.term (a ·) 2 n).re := fun n =>
      (Complex.le_def.mp (LSeries.term_nonneg (ha_nonneg n) 2)).1
    have := hsum_re.le_tsum 1 (fun n _ => hnn n)
    linarith
  have hhead_ge : 1 - lam * ((2 - β) ^ M - 1) / (1 - β) ≤ (∑ m ∈ Finset.range M, c m).re := by
    rw [Complex.re_sum]
    simp_rw [hhead_re]
    -- Split sum of (b_m - lam) * (2 - β)^m
    have hsplit_sum : ∑ m ∈ Finset.range M,
        ((m.factorial : ℝ)⁻¹ * ((-1 : ℂ) ^ m * iteratedDeriv m (LSeries (a ·)) 2).re - lam) *
          (2 - β) ^ m =
        (∑ m ∈ Finset.range M, (m.factorial : ℝ)⁻¹ *
          ((-1 : ℂ) ^ m * iteratedDeriv m (LSeries (a ·)) 2).re * (2 - β) ^ m) -
        lam * (∑ m ∈ Finset.range M, (2 - β) ^ m) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ => by ring
    rw [hsplit_sum]
    have hgeom : ∑ m ∈ Finset.range M, (2 - β) ^ m = ((2 - β) ^ M - 1) / (1 - β) := by
      have hne : (2 - β : ℝ) ≠ 1 := by linarith
      rw [geom_sum_eq hne]
      congr 1; ring
    rw [hgeom]
    have hfirst_ge : (if M = 0 then 0 else 1) ≤ ∑ m ∈ Finset.range M, (m.factorial : ℝ)⁻¹ *
        ((-1 : ℂ) ^ m * iteratedDeriv m (LSeries (a ·)) 2).re * (2 - β) ^ m := by
      cases M with
      | zero => simp
      | succ M =>
        simp only [Nat.succ_ne_zero, ↓reduceIte]
        rw [Finset.sum_range_succ']
        have hrest : 0 ≤ ∑ k ∈ Finset.range M, ((k + 1).factorial : ℝ)⁻¹ *
            ((-1 : ℂ) ^ (k + 1) * iteratedDeriv (k + 1) (LSeries (a ·)) 2).re * (2 - β) ^ (k + 1) :=
          Finset.sum_nonneg fun k _ => mul_nonneg (mul_nonneg (by positivity) (hb_nonneg _))
            (pow_nonneg (by linarith) _)
        simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_mul, mul_one,
          iteratedDeriv_zero]
        linarith
    cases M with
    | zero => omega
    | succ M =>
      simp only [Nat.succ_ne_zero, ↓reduceIte] at hfirst_ge
      rw [← mul_div_assoc]; linarith
  -- Tail bound using Cauchy estimate on sphere 2 (3/2)
  have htail_le : ‖∑' m : ℕ, c (m + M)‖ ≤ 4 * (1331 * C₀ + 54) * ((q₁ * q₂ : ℝ) ^ 2) * ((3 / 4 : ℝ) ^ M) := by
    have hcoeff : ∀ m : ℕ, ‖c m‖ ≤ (1331 * C₀ + 54) * ((q₁ * q₂ : ℝ) ^ 2) * ((3 / 4 : ℝ) ^ m) := by
      intro m
      dsimp only [c]
      rw [norm_mul, norm_mul, norm_inv, Complex.norm_natCast, norm_pow]
      have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le m
        (by norm_num : (0 : ℝ) < 3 / 2) hGdiff.diffContOnCl hG_sphere
      have hβ2 : ‖(β : ℂ) - 2‖ ≤ 9 / 8 := by
        rw [show (β : ℂ) - 2 = ((β - 2 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
          Real.norm_eq_abs, abs_of_neg (by linarith)]
        linarith
      have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
      calc (m.factorial : ℝ)⁻¹ * ‖(β : ℂ) - 2‖ ^ m * ‖iteratedDeriv m G 2‖
          ≤ (m.factorial : ℝ)⁻¹ * (9 / 8 : ℝ) ^ m *
            ((m.factorial : ℝ) * ((1331 * C₀ + 54) * ((q₁ * q₂ : ℝ) ^ 2)) / (3 / 2 : ℝ) ^ m) := by
              refine mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hβ2 m) (by positivity))
                hcauchy (norm_nonneg _) (by positivity)
        _ = (1331 * C₀ + 54) * ((q₁ * q₂ : ℝ) ^ 2) * ((3 / 4 : ℝ) ^ m) := by
              have hdiv : (9 / 8 : ℝ) ^ m / (3 / 2 : ℝ) ^ m = (3 / 4 : ℝ) ^ m := by
                rw [← div_pow]; norm_num
              have hne : (m.factorial : ℝ) ≠ 0 := hfac_pos.ne'
              calc (m.factorial : ℝ)⁻¹ * (9 / 8 : ℝ) ^ m *
                    ((m.factorial : ℝ) * ((1331 * C₀ + 54) * ((q₁ * q₂ : ℝ) ^ 2)) / (3 / 2 : ℝ) ^ m)
                  = ((m.factorial : ℝ)⁻¹ * (m.factorial : ℝ)) *
                    ((1331 * C₀ + 54) * ((q₁ * q₂ : ℝ) ^ 2)) *
                    ((9 / 8 : ℝ) ^ m / (3 / 2 : ℝ) ^ m) := by ring
                _ = (1331 * C₀ + 54) * ((q₁ * q₂ : ℝ) ^ 2) * ((3 / 4 : ℝ) ^ m) := by
                    rw [inv_mul_cancel₀ hne, one_mul, hdiv]
    have hshift : Summable (fun m : ℕ => c (m + M)) := (summable_nat_add_iff M).mpr hTaylor'.summable
    have hgeom_sum : Summable (fun m : ℕ => (1331 * C₀ + 54) * ((q₁ * q₂ : ℝ) ^ 2) * ((3 / 4 : ℝ) ^ (m + M))) := by
      have h1 : Summable (fun m : ℕ => (3 / 4 : ℝ) ^ m) := summable_geometric_of_lt_one (by norm_num) (by norm_num)
      have h2 := (summable_nat_add_iff M).mpr h1
      exact h2.mul_left _
    calc ‖∑' m : ℕ, c (m + M)‖
        ≤ ∑' m : ℕ, ‖c (m + M)‖ := norm_tsum_le_tsum_norm hshift.norm
      _ ≤ ∑' m : ℕ, (1331 * C₀ + 54) * ((q₁ * q₂ : ℝ) ^ 2) * ((3 / 4 : ℝ) ^ (m + M)) :=
          hshift.norm.tsum_le_tsum (fun m => hcoeff (m + M)) hgeom_sum
      _ = (1331 * C₀ + 54) * ((q₁ * q₂ : ℝ) ^ 2) * ((3 / 4 : ℝ) ^ M * ∑' m : ℕ, (3 / 4 : ℝ) ^ m) := by
          simp_rw [pow_add, mul_comm ((3 / 4 : ℝ) ^ _ : ℝ) ((3 / 4 : ℝ) ^ M), ← mul_assoc, tsum_mul_left]
      _ = 4 * (1331 * C₀ + 54) * ((q₁ * q₂ : ℝ) ^ 2) * ((3 / 4 : ℝ) ^ M) := by
          rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring
  -- Combine head and tail with G β = Fβ - lam / (β - 1) = Fβ + lam / (1 - β)
  have hGβ_re : (G (β : ℂ)).re = Fβ + lam / (1 - β) := by
    have hβne : (β : ℂ) ≠ 1 := by exact_mod_cast hβu.ne
    rw [hG_ne (β : ℂ) hβne, sub_re, hlam_eq]
    have hdiv : ((lam : ℂ) / ((β : ℂ) - 1)).re = -(lam / (1 - β)) := by
      rw [show (β : ℂ) - 1 = ((β - 1 : ℝ) : ℂ) by push_cast; rfl, ← ofReal_div, ofReal_re]
      have : β - 1 = -(1 - β) := by ring
      rw [this, div_neg]
    dsimp only [Fβ]; linarith
  have hre_split : (G (β : ℂ)).re = (∑ m ∈ Finset.range M, c m).re + (∑' m : ℕ, c (m + M)).re := by
    rw [hsplit, add_re]
  have htail_re : -(4 * (1331 * C₀ + 54) * ((q₁ * q₂ : ℝ) ^ 2) * ((3 / 4 : ℝ) ^ M)) ≤
      (∑' m : ℕ, c (m + M)).re := by
    have := (abs_le.mp ((Complex.abs_re_le_norm _).trans htail_le)).1
    linarith
  have hcancel : lam * ((2 - β) ^ M - 1) / (1 - β) + lam / (1 - β) = lam * (2 - β) ^ M / (1 - β) := by
    have h1β : (1 - β : ℝ) ≠ 0 := by linarith
    field_simp; ring
  linarith

/-!
### Part 3: Jacobi Dirichlet Characters, Siegel's Theorem, and Dirichlet Hyperbola Limit
-/

/-- Existence of a quadratic nonresidue modulo an odd prime `p`. -/
lemma exists_legendreSym_eq_neg_one (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    ∃ r : ℕ, legendreSym p (r : ℤ) = -1 ∧ Nat.Coprime r p := by
  have hp : p.Prime := Fact.out
  obtain ⟨u, hu⟩ := FiniteField.exists_nonsquare (F := ZMod p) (by
    rw [ZMod.ringChar_zmod_n]; exact hp2)
  have hu0 : u ≠ 0 := by
    intro h; subst h; exact hu ⟨0, by simp⟩
  have hleg : legendreSym p (u.val : ℤ) = -1 := by
    have h1 : (legendreSym p (u.val : ℤ)) = -1 := by
      rw [legendreSym.eq_neg_one_iff]
      simpa [ZMod.natCast_zmod_val] using hu
    exact h1
  have hcop : Nat.Coprime u.val p := by
    rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
    exact isUnit_iff_ne_zero.mpr hu0
  exact ⟨u.val, hleg, hcop⟩

/-- The quadratic Dirichlet character `n ↦ (n | d)` modulo any odd `d ≥ 3`. -/
def jacobiChar (d : ℕ) (hd : 1 < d) : DirichletCharacter ℂ d where
  toFun x := (jacobiSym (x.val : ℤ) d : ℂ)
  map_one' := by
    have : Fact (1 < d) := ⟨hd⟩
    simp [ZMod.val_one, jacobiSym.one_left]
  map_mul' x y := by
    have : NeZero d := ⟨by omega⟩
    have hmod : (((x * y).val : ℤ)) % (d : ℤ) = ((x.val : ℤ) * (y.val : ℤ)) % (d : ℤ) := by
      rw [ZMod.val_mul]
      push_cast
      rw [Int.emod_emod]
    rw [jacobiSym.mod_left' hmod, jacobiSym.mul_left]
    push_cast; rfl
  map_nonunit' x hx := by
    have : NeZero d := ⟨by omega⟩
    have hnc : Nat.gcd x.val d ≠ 1 := by
      intro h; exact hx ((ZMod.isUnit_iff_coprime x.val d).mpr h |> fun h' => by simpa [ZMod.natCast_zmod_val] using h')
    have hgcd : ((x.val : ℤ)).gcd d ≠ 1 := by
      rwa [Int.gcd_natCast_natCast]
    have h0 : jacobiSym (x.val : ℤ) d = 0 := jacobiSym.eq_zero_iff_not_coprime.mpr hgcd
    rw [h0, Int.cast_zero]

lemma jacobiChar_apply_nat (d : ℕ) (hd : 1 < d) (n : ℕ) :
    jacobiChar d hd (n : ZMod d) = (jacobiSym (n : ℤ) d : ℂ) := by
  have : NeZero d := ⟨by omega⟩
  change (jacobiSym ((n : ZMod d).val : ℤ) d : ℂ) = _
  have hmod : ((n % d : ℕ) : ℤ) = (n : ℤ) % (d : ℤ) := by omega
  rw [ZMod.val_natCast, hmod, ← jacobiSym.mod_left]

lemma jacobiChar_sq_eq_one (d : ℕ) (hd : 1 < d) : jacobiChar d hd ^ 2 = 1 := by
  have : NeZero d := ⟨by omega⟩
  ext x
  rw [MulChar.pow_apply' _ (by norm_num : (2 : ℕ) ≠ 0), MulChar.one_apply x.isUnit]
  have hcop : Nat.Coprime (x : ZMod d).val d := by
    rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]; exact x.isUnit
  have hsq : jacobiSym ((x : ZMod d).val : ℤ) d ^ 2 = 1 :=
    jacobiSym.sq_one (by rw [Int.gcd_natCast_natCast]; exact hcop)
  change ((jacobiSym ((x : ZMod d).val : ℤ) d : ℂ) ^ 2) = 1
  exact_mod_cast hsq

/-- If `d₂` is odd squarefree with `q₁ < d₂`, then for any character `χ₁` mod `q₁`,
the product `changeLevel χ₁ * changeLevel (jacobiChar d₂)` mod `q₁ * d₂` is nontrivial. -/
lemma jacobiChar_prod_ne_one {q₁ d₂ : ℕ} [NeZero q₁] (hd₂_sf : Squarefree d₂)
    (hd₂_odd : Odd d₂) (hd₂_gt : q₁ < d₂) (χ₁ : DirichletCharacter ℂ q₁) :
    let hd₂ : 1 < d₂ := by have := NeZero.pos q₁; omega
    DirichletCharacter.changeLevel (dvd_mul_right q₁ d₂) χ₁ *
      DirichletCharacter.changeLevel (dvd_mul_left d₂ q₁) (jacobiChar d₂ hd₂) ≠ 1 := by
  intro hd₂ hEq
  have hq₁pos : 0 < q₁ := NeZero.pos q₁
  have hd₂pos : 0 < d₂ := by omega
  have hndvd : ¬ d₂ ∣ q₁ := fun h => by have := Nat.le_of_dvd hq₁pos h; omega
  -- Find a prime p ∣ d₂ with p ∤ q₁
  have hex_p : ∃ p : ℕ, p.Prime ∧ p ∣ d₂ ∧ ¬ p ∣ q₁ := by
    by_contra hall
    push Not at hall
    have hprod : d₂ = ∏ p ∈ d₂.primeFactors, p := (Nat.prod_primeFactors_of_squarefree hd₂_sf).symm
    have hdvd : d₂ ∣ q₁ := by
      rw [hprod]
      refine Finset.prod_primes_dvd q₁ (fun p hp => Nat.prime_iff.mp (Nat.prime_of_mem_primeFactors hp)) ?_
      intro p hp
      exact hall p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
    exact hndvd hdvd
  obtain ⟨p, hp, hpd₂, hnpq₁⟩ := hex_p
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by
    intro h; subst h; obtain ⟨k, hk⟩ := hpd₂; obtain ⟨m, hm⟩ := hd₂_odd; omega
  obtain ⟨d', hd'⟩ := hpd₂
  have hnpd' : ¬ p ∣ d' := by
    intro h
    have hsq : p * p ∣ d₂ := by rw [hd']; exact mul_dvd_mul_left p h
    exact hp.not_isUnit (hd₂_sf p hsq)
  have hcop_rest : Nat.Coprime p (q₁ * d') :=
    (hp.coprime_iff_not_dvd.mpr hnpq₁).mul_right (hp.coprime_iff_not_dvd.mpr hnpd')
  obtain ⟨r, hleg, hrcop⟩ := exists_legendreSym_eq_neg_one p hp2
  let crt := Nat.chineseRemainder hcop_rest r 1
  set m : ℕ := crt.1
  have hm_p : m ≡ r [MOD p] := crt.2.1
  have hm_rest : m ≡ 1 [MOD q₁ * d'] := crt.2.2
  have hm_q1 : m ≡ 1 [MOD q₁] := hm_rest.of_dvd (dvd_mul_right q₁ d')
  have hm_d' : m ≡ 1 [MOD d'] := hm_rest.of_dvd (dvd_mul_left d' q₁)
  have hm_cop_p : Nat.Coprime m p := by
    rw [Nat.Coprime, Nat.ModEq.gcd_eq hm_p]; exact hrcop
  have hm_cop_rest : Nat.Coprime m (q₁ * d') := by
    rw [Nat.Coprime, Nat.ModEq.gcd_eq hm_rest]; simp
  have hm_cop_all : Nat.Coprime m (q₁ * d₂) := by
    rw [hd', show q₁ * (p * d') = p * (q₁ * d') by ring]
    exact hm_cop_p.mul_right hm_cop_rest
  have hunit : IsUnit ((m : ℕ) : ZMod (q₁ * d₂)) :=
    (ZMod.isUnit_iff_coprime m (q₁ * d₂)).mpr hm_cop_all
  have heval := congrFun (congrArg DFunLike.coe hEq) ((m : ℕ) : ZMod (q₁ * d₂))
  have hmeq : ((m : ℕ) : ZMod (q₁ * d₂)) = (hunit.unit : ZMod (q₁ * d₂)) := hunit.unit_spec.symm
  rw [MulChar.mul_apply, MulChar.one_apply hunit, hmeq,
    DirichletCharacter.changeLevel_eq_cast_of_dvd χ₁ (dvd_mul_right q₁ d₂) hunit.unit,
    DirichletCharacter.changeLevel_eq_cast_of_dvd (jacobiChar d₂ hd₂) (dvd_mul_left d₂ q₁) hunit.unit,
    ← hmeq] at heval
  have hcast1 : (ZMod.cast (m : ZMod (q₁ * d₂)) : ZMod q₁) = (1 : ZMod q₁) := by
    rw [ZMod.cast_natCast (dvd_mul_right q₁ d₂), ← Nat.cast_one, ZMod.natCast_eq_natCast_iff]
    exact hm_q1
  have hcast2 : (ZMod.cast (m : ZMod (q₁ * d₂)) : ZMod d₂) = (m : ZMod d₂) :=
    ZMod.cast_natCast (dvd_mul_left d₂ q₁) m
  rw [hcast1, hcast2, map_one, one_mul, jacobiChar_apply_nat] at heval
  have hjac : jacobiSym (m : ℤ) d₂ = -1 := by
    have : NeZero p := ⟨hp.ne_zero⟩
    have hd'ne : d' ≠ 0 := by intro h; rw [h, mul_zero] at hd'; omega
    have : NeZero d' := ⟨hd'ne⟩
    rw [hd', jacobiSym.mul_right]
    have hjp : jacobiSym (m : ℤ) p = -1 := by
      rw [← jacobiSym.legendreSym.to_jacobiSym]
      have hmod : ((m : ℤ) % (p : ℤ)) = ((r : ℤ) % (p : ℤ)) := by
        exact_mod_cast hm_p
      rw [legendreSym.mod, hmod, ← legendreSym.mod, hleg]
    have hjd' : jacobiSym (m : ℤ) d' = 1 := by
      have hmod : ((m : ℤ) % (d' : ℤ)) = ((1 : ℤ) % (d' : ℤ)) := by
        exact_mod_cast hm_d'
      rw [jacobiSym.mod_left' hmod, jacobiSym.one_left]
    rw [hjp, hjd']; ring
  rw [hjac] at heval
  norm_num at heval

lemma jacobiChar_ne_one {d : ℕ} (hd_sf : Squarefree d) (hd_odd : Odd d) (hd_gt : 1 < d) :
    jacobiChar d hd_gt ≠ 1 := by
  have h := jacobiChar_prod_ne_one (q₁ := 1) hd_sf hd_odd hd_gt (1 : DirichletCharacter ℂ 1)
  intro heq
  apply h
  simp [heq]

/-- Dirichlet hyperbola limit: `(1/X) ∑_{n=1}^X (1 * χ)(n) → L(1, χ)`. -/
theorem tendsto_conv_one_char {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (hχ2 : χ ^ 2 = 1) :
    Tendsto (fun X : ℕ => (∑ n ∈ Finset.Icc 1 X, ∑ k ∈ n.divisors, (χ k).re) / (X : ℝ))
      atTop (𝓝 (DirichletCharacter.LFunction χ 1).re) := by
  -- Step 1: Partial sums ∑_{k=1}^N (χ k).re / k converge to L(1, χ).re
  have hpart_lim : Tendsto (fun N : ℕ => ∑ k ∈ Finset.Icc 1 N, (χ k).re / (k : ℝ))
      atTop (𝓝 (DirichletCharacter.LFunction χ 1).re) := by
    have hL1 := LFunction_eq_abel_tsum χ hχ (s := 1) (by simp)
    have hsum : Summable (fun n : ℕ => (∑ k ∈ Finset.Icc 1 (n + 1), χ k) *
        (((n + 1 : ℕ) : ℂ) ^ (-(1 : ℂ)) - ((n + 2 : ℕ) : ℂ) ^ (-(1 : ℂ)))) := by
      have htele : HasSum (fun n : ℕ => ((n + 1 : ℝ)⁻¹ - (n + 2 : ℝ)⁻¹)) 1 := by
        simpa using hasSum_inv_sub_inv_shift 0
      refine Summable.of_norm_bounded (htele.summable.mul_left (q : ℝ)) fun n => ?_
      rw [norm_mul]
      have h1 := norm_char_partialSum_le χ hχ (n + 1)
      have h2 : ‖((n + 1 : ℕ) : ℂ) ^ (-(1 : ℂ)) - ((n + 2 : ℕ) : ℂ) ^ (-(1 : ℂ))‖ =
          ((n + 1 : ℝ)⁻¹) - ((n + 2 : ℝ)⁻¹) := by
        rw [cpow_neg_one, cpow_neg_one, ← ofReal_natCast, ← ofReal_natCast, ← ofReal_inv,
          ← ofReal_inv, ← ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (sub_nonneg.mpr (inv_anti₀ (by positivity) (by push_cast; linarith)))]
        push_cast; rfl
      rw [h2]
      exact mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr (inv_anti₀ (by positivity) (by linarith)))
    have hlim_abel : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, (∑ k ∈ Finset.Icc 1 (n + 1), χ k) *
        (((n + 1 : ℕ) : ℂ) ^ (-(1 : ℂ)) - ((n + 2 : ℕ) : ℂ) ^ (-(1 : ℂ))))
        atTop (𝓝 (DirichletCharacter.LFunction χ 1)) := by
      rw [hL1]; exact hsum.hasSum.tendsto_sum_nat
    have hrem : Tendsto (fun N : ℕ => (∑ k ∈ Finset.Icc 1 N, χ k) * (((N + 1 : ℕ) : ℂ) ^ (-(1 : ℂ))))
        atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (g := fun N : ℕ => (q : ℝ) * (((N + 1 : ℕ) : ℝ)⁻¹))
        (fun _ => norm_nonneg _) (fun N => ?_) ?_
      · rw [norm_mul, cpow_neg_one, norm_inv, Complex.norm_natCast]
        exact mul_le_mul_of_nonneg_right (norm_char_partialSum_le χ hχ N) (by positivity)
      · have hinv : Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1))
        simpa using hinv.const_mul (q : ℝ)
    have hlimC : Tendsto (fun N : ℕ => ∑ k ∈ Finset.Icc 1 N, χ k * ((k : ℂ) ^ (-(1 : ℂ))))
        atTop (𝓝 (DirichletCharacter.LFunction χ 1)) := by
      have hadd := hlim_abel.add hrem
      rw [add_zero] at hadd
      refine hadd.congr fun N => ?_
      rw [abel_partial_sum χ 1 N]; ring
    have hlimR := (Complex.continuous_re.tendsto _).comp hlimC
    refine hlimR.congr fun N => ?_
    dsimp only [Function.comp_apply]
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [cpow_neg_one, ← ofReal_natCast, ← ofReal_inv, mul_re, ofReal_re, ofReal_im, mul_zero,
      sub_zero, div_eq_mul_inv]
  -- Step 2: Compose with Nat.sqrt
  have hsqrt_lim : Tendsto (fun X : ℕ => ∑ k ∈ Finset.Icc 1 (Nat.sqrt X), (χ k).re / (k : ℝ))
      atTop (𝓝 (DirichletCharacter.LFunction χ 1).re) := by
    refine hpart_lim.comp ?_
    rw [tendsto_atTop_atTop]
    intro b
    refine ⟨b * b, fun n hn => ?_⟩
    exact Nat.le_sqrt.mpr hn
  -- Step 3: Show difference tends to 0 via Dirichlet hyperbola identity
  suffices hdiff : Tendsto (fun X : ℕ =>
      (∑ n ∈ Finset.Icc 1 X, ∑ k ∈ n.divisors, (χ k).re) / (X : ℝ) -
      ∑ k ∈ Finset.Icc 1 (Nat.sqrt X), (χ k).re / (k : ℝ)) atTop (𝓝 0) by
    have := hsqrt_lim.add hdiff
    rw [add_zero] at this
    exact this.congr fun X => by ring
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (g := fun X : ℕ => ((2 * (q : ℝ) + 1) * (Nat.sqrt X : ℝ)) / (X : ℝ))
    (Eventually.of_forall fun _ => norm_nonneg _) ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with X hX1
    set D := Nat.sqrt X
    have hDX : D ≤ X := Nat.sqrt_le_self X
    have hswap : (∑ n ∈ Finset.Icc 1 X, ∑ k ∈ n.divisors, (χ k).re) =
        ∑ k ∈ Finset.Icc 1 X, ((X / k : ℕ) : ℝ) * (χ k).re := by
      have h1 : (∑ n ∈ Finset.Icc 1 X, ∑ k ∈ n.divisors, (χ k).re) =
          ∑ p ∈ (Finset.Icc 1 X).sigma (fun n => n.divisors), (χ p.2).re :=
        Finset.sum_sigma' (Finset.Icc 1 X) (fun n => n.divisors) (fun _ k => (χ k).re)
      have h2 : (∑ k ∈ Finset.Icc 1 X, ((X / k : ℕ) : ℝ) * (χ k).re) =
          ∑ q ∈ (Finset.Icc 1 X).sigma (fun k => Finset.Icc 1 (X / k)), (χ q.1).re := by
        rw [← Finset.sum_sigma' (Finset.Icc 1 X) (fun k => Finset.Icc 1 (X / k)) (fun k _ => (χ k).re)]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]
      rw [h1, h2]
      refine Finset.sum_bij (fun p _ => ⟨p.2, p.1 / p.2⟩) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp ⊢
        obtain ⟨⟨hn1, hnX⟩, ⟨hdvd, hn0⟩⟩ := hp
        have hkpos : 0 < p.2 := Nat.pos_of_dvd_of_pos hdvd (by omega)
        have hkle : p.2 ≤ p.1 := Nat.le_of_dvd (by omega) hdvd
        exact ⟨⟨hkpos, le_trans hkle hnX⟩,
          ⟨Nat.div_pos hkle hkpos, Nat.div_le_div_right hnX⟩⟩
      · intro p₁ hp₁ p₂ hp₂ heq
        simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp₁ hp₂
        rcases p₁ with ⟨n₁, k₁⟩; rcases p₂ with ⟨n₂, k₂⟩
        dsimp only at hp₁ hp₂
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
        obtain ⟨rfl, hdiv⟩ := heq
        have heq_n : n₁ = n₂ := by
          rw [← Nat.mul_div_cancel' hp₁.2.1, ← Nat.mul_div_cancel' hp₂.2.1, hdiv]
        subst heq_n; rfl
      · intro p hp
        simp only [Finset.mem_sigma, Finset.mem_Icc] at hp
        obtain ⟨⟨hk1, hkX⟩, ⟨hm1, hmX⟩⟩ := hp
        have hmul_le : p.1 * p.2 ≤ X := by
          calc p.1 * p.2 ≤ p.1 * (X / p.1) := Nat.mul_le_mul_left p.1 hmX
            _ ≤ X := Nat.mul_div_le X p.1
        refine ⟨⟨p.1 * p.2, p.1⟩, ?_, ?_⟩
        · simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors]
          exact ⟨⟨by nlinarith, hmul_le⟩, dvd_mul_right _ _, by nlinarith⟩
        · have hdiv : p.1 * p.2 / p.1 = p.2 := Nat.mul_div_cancel_left p.2 hk1
          rcases p with ⟨a, b⟩; dsimp only at hdiv ⊢; rw [hdiv]
      · intro _ _; rfl
    have hsplit_k : Finset.Icc 1 X = Finset.Icc 1 D ∪ Finset.Ioc D X := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_Ioc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 D) (Finset.Ioc D X) := by
      rw [Finset.disjoint_left]; intro k h1 h2
      rw [Finset.mem_Icc] at h1; rw [Finset.mem_Ioc] at h2; omega
    rw [hswap, hsplit_k, Finset.sum_union hdisj]
    have hpart1 : |∑ k ∈ Finset.Icc 1 D, (((X / k : ℕ) : ℝ) - (X : ℝ) / (k : ℝ)) * (χ k).re| ≤ (D : ℝ) := by
      calc |∑ k ∈ Finset.Icc 1 D, (((X / k : ℕ) : ℝ) - (X : ℝ) / (k : ℝ)) * (χ k).re|
          ≤ ∑ k ∈ Finset.Icc 1 D, |(((X / k : ℕ) : ℝ) - (X : ℝ) / (k : ℝ)) * (χ k).re| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k ∈ Finset.Icc 1 D, (1 : ℝ) := by
            refine Finset.sum_le_sum fun k hk => ?_
            rw [Finset.mem_Icc] at hk
            rw [abs_mul]
            have hχ1 : |(χ k).re| ≤ 1 := (Complex.abs_re_le_norm _).trans (χ.norm_le_one _)
            have hfrac : |((X / k : ℕ) : ℝ) - (X : ℝ) / (k : ℝ)| ≤ 1 := by
              have hle : ((X / k : ℕ) : ℝ) * (k : ℝ) ≤ (X : ℝ) := by
                exact_mod_cast Nat.div_mul_le_self X k
              have hlt : (X : ℝ) < (((X / k : ℕ) : ℝ) + 1) * (k : ℝ) := by
                have := Nat.lt_mul_div_succ X (by omega : 0 < k)
                have : X < (X / k + 1) * k := by linarith [mul_comm k (X / k + 1)]
                exact_mod_cast this
              have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
              have hdiv_ge : ((X / k : ℕ) : ℝ) ≤ (X : ℝ) / (k : ℝ) := (le_div_iff₀ hkpos).mpr hle
              have hdiv_lt : (X : ℝ) / (k : ℝ) < ((X / k : ℕ) : ℝ) + 1 := (div_lt_iff₀ hkpos).mpr hlt
              rw [abs_le]
              constructor <;> linarith
            exact mul_le_one₀ hfrac (abs_nonneg _) hχ1
        _ = (D : ℝ) := by simp [Nat.card_Icc]
    have hpart2 : |∑ k ∈ Finset.Ioc D X, ((X / k : ℕ) : ℝ) * (χ k).re| ≤ 2 * (q : ℝ) * (D : ℝ) := by
      have hswap2 : (∑ k ∈ Finset.Ioc D X, ((X / k : ℕ) : ℝ) * (χ k).re) =
          ∑ m ∈ Finset.Icc 1 D, ∑ k ∈ Finset.Ioc D (X / m), (χ k).re := by
        have hl : (∑ k ∈ Finset.Ioc D X, ((X / k : ℕ) : ℝ) * (χ k).re) =
            ∑ p ∈ (Finset.Ioc D X).sigma (fun k => Finset.Icc 1 (X / k)), (χ p.1).re := by
          rw [← Finset.sum_sigma' (Finset.Ioc D X) (fun k => Finset.Icc 1 (X / k)) (fun k _ => (χ k).re)]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]
        have hr : (∑ m ∈ Finset.Icc 1 D, ∑ k ∈ Finset.Ioc D (X / m), (χ k).re) =
            ∑ p ∈ (Finset.Icc 1 D).sigma (fun m => Finset.Ioc D (X / m)), (χ p.2).re :=
          Finset.sum_sigma' (Finset.Icc 1 D) (fun m => Finset.Ioc D (X / m)) (fun _ k => (χ k).re)
        rw [hl, hr]
        refine Finset.sum_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
        · intro p hp
          simp only [Finset.mem_sigma, Finset.mem_Ioc, Finset.mem_Icc] at hp ⊢
          obtain ⟨⟨hkD, hkX⟩, ⟨hm1, hmX⟩⟩ := hp
          have hkm : p.1 * p.2 ≤ X := (Nat.mul_le_mul_left p.1 hmX).trans (Nat.mul_div_le X p.1)
          have hDsq : X < (D + 1) * (D + 1) := Nat.lt_succ_sqrt X
          have hmD : p.2 ≤ D := by nlinarith
          have hkXm : p.1 ≤ X / p.2 := (Nat.le_div_iff_mul_le (by omega)).mpr hkm
          exact ⟨⟨hm1, hmD⟩, ⟨hkD, hkXm⟩⟩
        · intro p₁ _ p₂ _ heq
          rcases p₁ with ⟨k₁, m₁⟩; rcases p₂ with ⟨k₂, m₂⟩
          simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
          obtain ⟨rfl, rfl⟩ := heq; rfl
        · intro p hp
          simp only [Finset.mem_sigma, Finset.mem_Ioc, Finset.mem_Icc] at hp
          obtain ⟨⟨hm1, hmD⟩, ⟨hkD, hkXm⟩⟩ := hp
          have hmk : p.2 * p.1 ≤ X := (Nat.mul_le_mul_right p.1 hkXm).trans (Nat.div_mul_le_self X p.1)
          have hkX : p.2 ≤ X := by nlinarith
          have hmXk : p.1 ≤ X / p.2 := (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
          exact ⟨⟨p.2, p.1⟩, by simp only [Finset.mem_sigma, Finset.mem_Ioc, Finset.mem_Icc]; exact ⟨⟨hkD, hkX⟩, ⟨hm1, hmXk⟩⟩, rfl⟩
        · intro _ _; rfl
      rw [hswap2]
      calc |∑ m ∈ Finset.Icc 1 D, ∑ k ∈ Finset.Ioc D (X / m), (χ k).re|
          ≤ ∑ m ∈ Finset.Icc 1 D, |∑ k ∈ Finset.Ioc D (X / m), (χ k).re| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _m ∈ Finset.Icc 1 D, (2 * (q : ℝ)) := by
            refine Finset.sum_le_sum fun m _ => ?_
            by_cases hle : D ≤ X / m
            · have hdiff_sum : ∑ k ∈ Finset.Ioc D (X / m), (χ k).re =
                  (∑ k ∈ Finset.Icc 1 (X / m), χ k - ∑ k ∈ Finset.Icc 1 D, χ k).re := by
                rw [sub_re, Complex.re_sum, Complex.re_sum]
                have hun : Finset.Icc 1 (X / m) = Finset.Icc 1 D ∪ Finset.Ioc D (X / m) := by
                  ext k; simp only [Finset.mem_Icc, Finset.mem_Ioc, Finset.mem_union]; omega
                have hdj : Disjoint (Finset.Icc 1 D) (Finset.Ioc D (X / m)) := by
                  rw [Finset.disjoint_left]; intro k h1 h2
                  rw [Finset.mem_Icc] at h1; rw [Finset.mem_Ioc] at h2; omega
                rw [hun, Finset.sum_union hdj]; ring
              rw [hdiff_sum]
              calc |(∑ k ∈ Finset.Icc 1 (X / m), χ k - ∑ k ∈ Finset.Icc 1 D, χ k).re|
                  ≤ ‖∑ k ∈ Finset.Icc 1 (X / m), χ k - ∑ k ∈ Finset.Icc 1 D, χ k‖ :=
                    Complex.abs_re_le_norm _
                _ ≤ ‖∑ k ∈ Finset.Icc 1 (X / m), χ k‖ + ‖∑ k ∈ Finset.Icc 1 D, χ k‖ :=
                    norm_sub_le _ _
                _ ≤ (q : ℝ) + (q : ℝ) := add_le_add (norm_char_partialSum_le χ hχ _) (norm_char_partialSum_le χ hχ _)
                _ = 2 * (q : ℝ) := by ring
            · have hemp : Finset.Ioc D (X / m) = ∅ := by
                ext k; simp only [Finset.mem_Ioc, Finset.notMem_empty, iff_false]; omega
              rw [hemp, Finset.sum_empty, abs_zero]; positivity
        _ = 2 * (q : ℝ) * (D : ℝ) := by rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; push_cast; ring
    have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX1
    have hrew : ((∑ k ∈ Finset.Icc 1 D, ((X / k : ℕ) : ℝ) * (χ k).re) +
        ∑ k ∈ Finset.Ioc D X, ((X / k : ℕ) : ℝ) * (χ k).re) / (X : ℝ) -
        ∑ k ∈ Finset.Icc 1 D, (χ k).re / (k : ℝ) =
        ((∑ k ∈ Finset.Icc 1 D, (((X / k : ℕ) : ℝ) - (X : ℝ) / (k : ℝ)) * (χ k).re) +
          ∑ k ∈ Finset.Ioc D X, ((X / k : ℕ) : ℝ) * (χ k).re) / (X : ℝ) := by
      have hmulX : (X : ℝ) * ∑ k ∈ Finset.Icc 1 D, (χ k).re / (k : ℝ) =
          ∑ k ∈ Finset.Icc 1 D, ((X : ℝ) / (k : ℝ)) * (χ k).re := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      have hsub : ∑ k ∈ Finset.Icc 1 D, (((X / k : ℕ) : ℝ) - (X : ℝ) / (k : ℝ)) * (χ k).re =
          (∑ k ∈ Finset.Icc 1 D, ((X / k : ℕ) : ℝ) * (χ k).re) -
          ∑ k ∈ Finset.Icc 1 D, ((X : ℝ) / (k : ℝ)) * (χ k).re := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [hsub, ← hmulX]
      field_simp [hXpos.ne']; ring
    rw [Real.norm_eq_abs, hrew, abs_div, abs_of_pos hXpos]
    refine div_le_div_of_nonneg_right ?_ hXpos.le
    calc |(∑ k ∈ Finset.Icc 1 D, (((X / k : ℕ) : ℝ) - (X : ℝ) / (k : ℝ)) * (χ k).re) +
          ∑ k ∈ Finset.Ioc D X, ((X / k : ℕ) : ℝ) * (χ k).re|
        ≤ |∑ k ∈ Finset.Icc 1 D, (((X / k : ℕ) : ℝ) - (X : ℝ) / (k : ℝ)) * (χ k).re| +
          |∑ k ∈ Finset.Ioc D X, ((X / k : ℕ) : ℝ) * (χ k).re| := abs_add_le _ _
      _ ≤ (D : ℝ) + 2 * (q : ℝ) * (D : ℝ) := add_le_add hpart1 hpart2
      _ = (2 * (q : ℝ) + 1) * (D : ℝ) := by ring
  · have h0 : Tendsto (fun X : ℕ => (2 * (q : ℝ) + 1) * (Real.sqrt (X : ℝ))⁻¹) atTop (𝓝 0) := by
      have hsq : Tendsto (fun X : ℕ => Real.sqrt (X : ℝ)) atTop atTop :=
        Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
      simpa using (tendsto_inv_atTop_zero.comp hsq).const_mul (2 * (q : ℝ) + 1)
    refine squeeze_zero (fun X => by positivity) (fun X => ?_) h0
    by_cases hX : X = 0
    · subst hX; simp
    · have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hX
      have hle : (Nat.sqrt X : ℝ) ≤ Real.sqrt (X : ℝ) := by
        rw [Real.le_sqrt (by positivity) hXpos.le, sq]
        exact_mod_cast Nat.sqrt_le X
      have hsqmul : Real.sqrt (X : ℝ) / (X : ℝ) = (Real.sqrt (X : ℝ))⁻¹ := by
        have hsqpos : 0 < Real.sqrt (X : ℝ) := Real.sqrt_pos.mpr hXpos
        rw [div_eq_iff hXpos.ne', inv_mul_eq_div, eq_div_iff hsqpos.ne', Real.mul_self_sqrt hXpos.le]
      calc ((2 * (q : ℝ) + 1) * (Nat.sqrt X : ℝ)) / (X : ℝ)
          ≤ ((2 * (q : ℝ) + 1) * Real.sqrt (X : ℝ)) / (X : ℝ) := by gcongr
        _ = (2 * (q : ℝ) + 1) * (Real.sqrt (X : ℝ) / (X : ℝ)) := by ring
        _ = (2 * (q : ℝ) + 1) * (Real.sqrt (X : ℝ))⁻¹ := by rw [hsqmul]

end E940.Siegel

end ModSiegel

section ModUniform

open Complex Real Filter Topology Finset BigOperators
open scoped ComplexOrder

namespace E940.Siegel

set_option maxHeartbeats 1000000 in
/-- Fix one auxiliary character. All nontrivial quadratic characters whose
product with it is nontrivial satisfy a common lower bound. -/
theorem uniform_siegel (ε : ℝ) (hε : 0 < ε) :
    ∃ (q₁ : ℕ) (_ : NeZero q₁) (χ₁ : DirichletCharacter ℂ q₁) (C : ℝ), 0 < C ∧
      ∀ (d₂ : ℕ) [NeZero d₂] (χ₂ : DirichletCharacter ℂ d₂), χ₂ ≠ 1 → χ₂ ^ 2 = 1 →
        DirichletCharacter.changeLevel (dvd_mul_right q₁ d₂) χ₁ *
          DirichletCharacter.changeLevel (dvd_mul_left d₂ q₁) χ₂ ≠ 1 →
        C * (d₂ : ℝ) ^ (-ε) ≤ (DirichletCharacter.LFunction χ₂ 1).re := by
  obtain ⟨C₁, hC₁ge, hEst⟩ := estermann_ineq
  set η : ℝ := min (1 / 8) (ε / 16)
  have hηpos : 0 < η := lt_min (by norm_num) (by positivity)
  have hηle8 : η ≤ 1 / 8 := min_le_left _ _
  have hηle16 : η ≤ ε / 16 := min_le_right _ _
  -- Step 1: Produce a fixed anchor (q₁, χ₁, β) with F(β) ≤ 0 for all the indicated characters
  have hAnchor : ∃ (q₁ : ℕ) (_ : NeZero q₁) (χ₁ : DirichletCharacter ℂ q₁) (β : ℝ),
      χ₁ ≠ 1 ∧ χ₁ ^ 2 = 1 ∧ 1 - η ≤ β ∧ β < 1 ∧

      ∀ (d₂ : ℕ) [NeZero d₂] (χ₂ : DirichletCharacter ℂ d₂), χ₂ ≠ 1 → χ₂ ^ 2 = 1 →
        DirichletCharacter.changeLevel (dvd_mul_right q₁ d₂) χ₁ *
          DirichletCharacter.changeLevel (dvd_mul_left d₂ q₁) χ₂ ≠ 1 →
        letI : NeZero (q₁ * d₂) := ⟨mul_ne_zero (NeZero.ne q₁) (NeZero.ne d₂)⟩
        let χ₃ : DirichletCharacter ℂ (q₁ * d₂) :=
          DirichletCharacter.changeLevel (dvd_mul_right q₁ d₂) χ₁ *
          DirichletCharacter.changeLevel (dvd_mul_left d₂ q₁) χ₂
        (riemannZeta (β : ℂ) * DirichletCharacter.LFunction χ₁ (β : ℂ) *
          DirichletCharacter.LFunction χ₂ (β : ℂ) *
          DirichletCharacter.LFunction χ₃ (β : ℂ)).re ≤ 0 := by
    by_cases hex : ∃ (q₁ : ℕ) (_ : NeZero q₁) (χ₁ : DirichletCharacter ℂ q₁) (β : ℝ),
        χ₁ ≠ 1 ∧ χ₁ ^ 2 = 1 ∧ 1 - η ≤ β ∧ β < 1 ∧
        DirichletCharacter.LFunction χ₁ (β : ℂ) = 0
    · obtain ⟨q₁, hnz, χ₁, β, hχ₁, hχ₁₂, hβl, hβu, hzero⟩ := hex
      refine ⟨q₁, hnz, χ₁, β, hχ₁, hχ₁₂, hβl, hβu, fun d₂ _ χ₂ _ _ _ => ?_⟩
      simp [hzero]
    · push Not at hex
      set t₀ : ℝ := 1 - η
      have hall_pos : ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q),
          χ ≠ 1 → χ ^ 2 = 1 → 0 < (DirichletCharacter.LFunction χ (t₀ : ℂ)).re := by
        intro q _ χ hχ hχ2
        have hpos1 : 0 < (DirichletCharacter.LFunction χ ((1 : ℝ) : ℂ)).re :=
          LFunction_re_pos_of_one_le hχ hχ2 le_rfl
        have hne : ∀ t ∈ Set.Icc t₀ 1, (DirichletCharacter.LFunction χ (t : ℂ)).re ≠ 0 := by
          intro t ht hzero
          have him : (DirichletCharacter.LFunction χ (t : ℂ)).im = 0 :=
            LFunction_im_eq_zero_of_real hχ hχ2 (by dsimp only [t₀] at ht; linarith [ht.1])
          have h0 : DirichletCharacter.LFunction χ (t : ℂ) = 0 := Complex.ext hzero him
          rcases lt_or_eq_of_le ht.2 with hlt | rfl
          · exact hex q inferInstance χ t hχ hχ2 ht.1 hlt h0
          · exact absurd hzero hpos1.ne'
        by_contra hle
        push Not at hle
        have hlt : (DirichletCharacter.LFunction χ (t₀ : ℂ)).re < 0 :=
          lt_of_le_of_ne hle (hne t₀ ⟨le_rfl, by dsimp only [t₀]; linarith⟩)
        let g : ℝ → ℝ := fun t => (DirichletCharacter.LFunction χ (t : ℂ)).re
        have hcont : Continuous g :=
          Complex.continuous_re.comp ((DirichletCharacter.differentiable_LFunction hχ).continuous.comp Complex.continuous_ofReal)
        obtain ⟨t, ht, hgt⟩ := intermediate_value_Icc (by dsimp only [t₀]; linarith : t₀ ≤ 1)
          hcont.continuousOn ⟨hlt.le, hpos1.le⟩
        exact hne t ht hgt
      have h3sf : Squarefree 3 := (Nat.prime_iff.mp (by decide : Nat.Prime 3)).squarefree
      have h3odd : Odd 3 := ⟨1, rfl⟩
      have h3gt : 1 < 3 := by omega
      have hχ1 : jacobiChar 3 h3gt ≠ 1 := jacobiChar_ne_one h3sf h3odd h3gt
      have hχ12 : jacobiChar 3 h3gt ^ 2 = 1 := jacobiChar_sq_eq_one 3 h3gt
      refine ⟨3, inferInstance, jacobiChar 3 h3gt, t₀, hχ1, hχ12, le_rfl, by dsimp only [t₀]; linarith, ?_⟩
      intro d₂ _ χ₂ hχ2 hχ22 hχ3
      have hd₂ := NeZero.pos d₂
      have : NeZero (3 * d₂) := ⟨by omega⟩
      dsimp only
      let χ₃ : DirichletCharacter ℂ (3 * d₂) :=
        DirichletCharacter.changeLevel (dvd_mul_right 3 d₂) (jacobiChar 3 h3gt) *
        DirichletCharacter.changeLevel (dvd_mul_left d₂ 3) χ₂
      have hχ32 : χ₃ ^ 2 = 1 := by
        dsimp only [χ₃]
        rw [mul_pow, ← map_pow, ← map_pow, hχ12, hχ22, map_one, map_one, one_mul]
      have ⟨hzim, hzre⟩ := riemannZeta_neg_of_Ioo (x := t₀) (by dsimp only [t₀]; linarith) (by dsimp only [t₀]; linarith)
      have hi1 := LFunction_im_eq_zero_of_real hχ1 hχ12 (x := t₀) (by dsimp only [t₀]; linarith)
      have hi2 := LFunction_im_eq_zero_of_real hχ2 hχ22 (x := t₀) (by dsimp only [t₀]; linarith)
      have hi3 := LFunction_im_eq_zero_of_real hχ3 hχ32 (x := t₀) (by dsimp only [t₀]; linarith)
      have hr1 := hall_pos (jacobiChar 3 h3gt) hχ1 hχ12
      have hr2 := hall_pos χ₂ hχ2 hχ22
      have hr3 := hall_pos χ₃ hχ3 hχ32
      have hre_prod : (riemannZeta (t₀ : ℂ) *
          DirichletCharacter.LFunction (jacobiChar 3 h3gt) (t₀ : ℂ) *
          DirichletCharacter.LFunction χ₂ (t₀ : ℂ) *
          DirichletCharacter.LFunction χ₃ (t₀ : ℂ)).re =
          (riemannZeta (t₀ : ℂ)).re *
          (DirichletCharacter.LFunction (jacobiChar 3 h3gt) (t₀ : ℂ)).re *
          (DirichletCharacter.LFunction χ₂ (t₀ : ℂ)).re *
          (DirichletCharacter.LFunction χ₃ (t₀ : ℂ)).re := by
        simp [Complex.mul_re, Complex.mul_im, hzim, hi1, hi2, hi3]
      change (riemannZeta (t₀ : ℂ) * DirichletCharacter.LFunction (jacobiChar 3 h3gt) (t₀ : ℂ) *
        DirichletCharacter.LFunction χ₂ (t₀ : ℂ) *
        DirichletCharacter.LFunction χ₃ (t₀ : ℂ)).re ≤ 0
      rw [hre_prod]
      have hpos123 : 0 < (DirichletCharacter.LFunction (jacobiChar 3 h3gt) (t₀ : ℂ)).re *
          (DirichletCharacter.LFunction χ₂ (t₀ : ℂ)).re *
          (DirichletCharacter.LFunction χ₃ (t₀ : ℂ)).re := by positivity
      nlinarith
  obtain ⟨q₁, hnz₁, χ₁, β, hχ₁, hχ₁₂, hβl, hβu, hFneg⟩ := hAnchor
  have hL1pos : 0 < (DirichletCharacter.LFunction χ₁ 1).re := by
    simpa using LFunction_re_pos_of_one_le hχ₁ hχ₁₂ (x := 1) le_rfl
  let K_exp : ℝ := Real.exp (2 * η) * (8 * C₁) ^ (4 * η) * (3 + 2 / ε) * (q₁ : ℝ) ^ ε *
    (DirichletCharacter.LFunction χ₁ 1).re
  have hKpos : 0 < K_exp := by
    have hq1pos : (0 : ℝ) < (q₁ : ℝ) := Nat.cast_pos.mpr (NeZero.pos q₁)
    positivity
  let c_big : ℝ := (1 - β) / (2 * K_exp)
  have hcbig_pos : 0 < c_big := div_pos (by linarith) (by positivity)
  refine ⟨q₁, inferInstance, χ₁, c_big, hcbig_pos, ?_⟩
  intro d₂ _ χ₂ hχ₂ hχ₂₂ hχ₃
  have hd₂ := NeZero.pos d₂
  have : NeZero (q₁ * d₂) := ⟨mul_ne_zero (NeZero.ne q₁) (NeZero.ne d₂)⟩
  let χ₃ : DirichletCharacter ℂ (q₁ * d₂) :=
    DirichletCharacter.changeLevel (dvd_mul_right q₁ d₂) χ₁ *
    DirichletCharacter.changeLevel (dvd_mul_left d₂ q₁) χ₂
  have hχ₃₂ : χ₃ ^ 2 = 1 := by
    dsimp only [χ₃]
    rw [mul_pow, ← map_pow, ← map_pow, hχ₁₂, hχ₂₂, map_one, map_one, one_mul]
  set Q : ℝ := (q₁ * d₂ : ℝ)
  have hQge1 : 1 ≤ Q := by
    have h1 : (1 : ℝ) ≤ (q₁ : ℝ) := by exact_mod_cast NeZero.pos q₁
    have h2 : (1 : ℝ) ≤ (d₂ : ℝ) := by exact_mod_cast (by omega : 1 ≤ d₂)
    dsimp only [Q]; nlinarith
  have hA_ge : (1 : ℝ) ≤ 8 * C₁ * Q ^ 2 := by nlinarith
  have hlog43 : (1 / 4 : ℝ) ≤ Real.log (4 / 3 : ℝ) := by
    have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 4 / 3)
    linarith
  have hlog43_pos : 0 < Real.log (4 / 3 : ℝ) := by linarith
  set R : ℝ := Real.log (8 * C₁ * Q ^ 2) / Real.log (4 / 3 : ℝ)
  have hRnn : 0 ≤ R := div_nonneg (Real.log_nonneg hA_ge) hlog43_pos.le
  set M : ℕ := Nat.ceil R + 1
  have hM1 : 1 ≤ M := by omega
  have hMge : R ≤ (M : ℝ) := by
    have := Nat.le_ceil R
    dsimp only [M]; push_cast; linarith
  have hMle : (M : ℝ) ≤ R + 2 := by
    have hlt : (Nat.ceil R : ℝ) < R + 1 := Nat.ceil_lt_add_one hRnn
    dsimp only [M]; push_cast; linarith
  have htail : 4 * C₁ * Q ^ 2 * ((3 / 4 : ℝ) ^ M) ≤ 1 / 2 := by
    have hpow : (8 * C₁ * Q ^ 2) ≤ (4 / 3 : ℝ) ^ M := by
      rw [← Real.rpow_natCast (4 / 3 : ℝ) M]
      have h1 : Real.log (8 * C₁ * Q ^ 2) ≤ (M : ℝ) * Real.log (4 / 3 : ℝ) := by
        have := mul_le_mul_of_nonneg_right hMge hlog43_pos.le
        rwa [div_mul_cancel₀ _ hlog43_pos.ne'] at this
      have h2 : Real.exp (Real.log (8 * C₁ * Q ^ 2)) ≤ Real.exp ((M : ℝ) * Real.log (4 / 3 : ℝ)) :=
        Real.exp_le_exp.mpr h1
      rw [Real.exp_log (by linarith)] at h2
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4 / 3)]
      simpa [mul_comm] using h2
    have hinv : (3 / 4 : ℝ) ^ M = ((4 / 3 : ℝ) ^ M)⁻¹ := by
      rw [← inv_pow]; norm_num
    rw [hinv, mul_inv_le_iff₀ (by positivity)]
    linarith
  have hEstM := hEst χ₁ χ₂ hχ₁ hχ₂ hχ₁₂ hχ₂₂ hχ₃ β (by linarith) hβu M hM1
  have hF0 := hFneg d₂ χ₂ hχ₂ hχ₂₂ hχ₃
  have hhalf : (1 / 2 : ℝ) ≤
      (DirichletCharacter.LFunction χ₁ 1 * DirichletCharacter.LFunction χ₂ 1 *
        DirichletCharacter.LFunction χ₃ 1).re * ((2 - β) ^ M) / (1 - β) := by
    dsimp only [Q] at htail
    linarith
  have hi1 : (DirichletCharacter.LFunction χ₁ 1).im = 0 := by
    simpa using LFunction_im_eq_zero_of_real hχ₁ hχ₁₂ one_pos
  have hi2 : (DirichletCharacter.LFunction χ₂ 1).im = 0 := by
    simpa using LFunction_im_eq_zero_of_real hχ₂ hχ₂₂ one_pos
  have hi3 : (DirichletCharacter.LFunction χ₃ 1).im = 0 := by
    simpa using LFunction_im_eq_zero_of_real hχ₃ hχ₃₂ one_pos
  have hlam_re : (DirichletCharacter.LFunction χ₁ 1 * DirichletCharacter.LFunction χ₂ 1 *
      DirichletCharacter.LFunction χ₃ 1).re =
      (DirichletCharacter.LFunction χ₁ 1).re * (DirichletCharacter.LFunction χ₂ 1).re *
      (DirichletCharacter.LFunction χ₃ 1).re := by
    simp [Complex.mul_re, Complex.mul_im, hi1, hi2, hi3]
  rw [hlam_re] at hhalf
  have hL3le : (DirichletCharacter.LFunction χ₃ 1).re ≤ (3 + 2 / ε) * Q ^ (ε / 2) := by
    have h1 : (DirichletCharacter.LFunction χ₃ 1).re ≤ 3 + Real.log Q := by
      have hnorm := norm_LFunction_one_le χ₃ hχ₃
      push_cast at hnorm
      exact (Complex.re_le_norm _).trans hnorm
    have hlogQ : Real.log Q ≤ (2 / ε) * Q ^ (ε / 2) := by
      have hQpos : 0 < Q := by linarith
      have hstep := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hQpos (ε / 2))
      rw [Real.log_rpow hQpos] at hstep
      have h2 : (ε / 2) * Real.log Q ≤ Q ^ (ε / 2) := by linarith
      have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 2 / ε)
      have hcancel : (2 / ε) * ((ε / 2) * Real.log Q) = Real.log Q := by field_simp
      linarith
    have hQpow_ge1 : 1 ≤ Q ^ (ε / 2) := Real.one_le_rpow hQge1 (by positivity)
    nlinarith
  have hpowM : (2 - β) ^ M ≤ Real.exp (2 * η) * (8 * C₁) ^ (4 * η) * Q ^ (ε / 2) := by
    have h2β : 2 - β ≤ Real.exp η := by
      have := Real.add_one_le_exp η
      linarith
    have h1 : (2 - β) ^ M ≤ Real.exp (η * (M : ℝ)) := by
      calc (2 - β) ^ M ≤ (Real.exp η) ^ M := pow_le_pow_left₀ (by linarith) h2β M
        _ = Real.exp ((M : ℝ) * η) := (Real.exp_nat_mul η M).symm
        _ = Real.exp (η * (M : ℝ)) := by ring_nf
    have h2 : η * (M : ℝ) ≤ 2 * η + 4 * η * Real.log (8 * C₁ * Q ^ 2) := by
      have hRle : R ≤ 4 * Real.log (8 * C₁ * Q ^ 2) := by
        dsimp only [R]
        rw [div_le_iff₀ hlog43_pos]
        have hln : 0 ≤ Real.log (8 * C₁ * Q ^ 2) := Real.log_nonneg hA_ge
        nlinarith
      nlinarith
    have h3 : Real.exp (η * (M : ℝ)) ≤ Real.exp (2 * η) * (8 * C₁ * Q ^ 2) ^ (4 * η) := by
      calc Real.exp (η * (M : ℝ))
          ≤ Real.exp (2 * η + 4 * η * Real.log (8 * C₁ * Q ^ 2)) := Real.exp_le_exp.mpr h2
        _ = Real.exp (2 * η) * Real.exp (Real.log (8 * C₁ * Q ^ 2) * (4 * η)) := by
            rw [Real.exp_add]; ring_nf
        _ = Real.exp (2 * η) * (8 * C₁ * Q ^ 2) ^ (4 * η) := by
            rw [Real.rpow_def_of_pos (by linarith)]
    have h4 : (8 * C₁ * Q ^ 2) ^ (4 * η) ≤ (8 * C₁) ^ (4 * η) * Q ^ (ε / 2) := by
      rw [Real.mul_rpow (by positivity) (by positivity)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [show Q ^ 2 = Q ^ (2 : ℝ) by norm_cast, ← Real.rpow_mul (by linarith)]
      exact Real.rpow_le_rpow_of_exponent_le hQge1 (by linarith)
    calc (2 - β) ^ M ≤ Real.exp (η * (M : ℝ)) := h1
      _ ≤ Real.exp (2 * η) * (8 * C₁ * Q ^ 2) ^ (4 * η) := h3
      _ ≤ Real.exp (2 * η) * ((8 * C₁) ^ (4 * η) * Q ^ (ε / 2)) :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = Real.exp (2 * η) * (8 * C₁) ^ (4 * η) * Q ^ (ε / 2) := by ring
  have hL2pos : 0 < (DirichletCharacter.LFunction χ₂ 1).re := by
    simpa using LFunction_re_pos_of_one_le hχ₂ hχ₂₂ (x := 1) le_rfl
  have hL3pos : 0 < (DirichletCharacter.LFunction χ₃ 1).re := by
    simpa using LFunction_re_pos_of_one_le hχ₃ hχ₃₂ (x := 1) le_rfl
  have hQpow : Q ^ (ε / 2) * Q ^ (ε / 2) = (q₁ : ℝ) ^ ε * (d₂ : ℝ) ^ ε := by
    rw [← Real.rpow_add (by linarith), show ε / 2 + ε / 2 = ε by ring]
    dsimp only [Q]
    exact Real.mul_rpow (by positivity) (by positivity)
  have hprod_le : (DirichletCharacter.LFunction χ₁ 1).re * (DirichletCharacter.LFunction χ₂ 1).re *
      (DirichletCharacter.LFunction χ₃ 1).re * (2 - β) ^ M ≤
      (DirichletCharacter.LFunction χ₂ 1).re * K_exp * (d₂ : ℝ) ^ ε := by
    have hmul := mul_le_mul hL3le hpowM (pow_nonneg (by linarith) M) (by positivity)
    have hmul2 := mul_le_mul_of_nonneg_left hmul (mul_pos hL1pos hL2pos).le
    calc (DirichletCharacter.LFunction χ₁ 1).re * (DirichletCharacter.LFunction χ₂ 1).re *
          (DirichletCharacter.LFunction χ₃ 1).re * (2 - β) ^ M
        = ((DirichletCharacter.LFunction χ₁ 1).re * (DirichletCharacter.LFunction χ₂ 1).re) *
          ((DirichletCharacter.LFunction χ₃ 1).re * (2 - β) ^ M) := by ring
      _ ≤ ((DirichletCharacter.LFunction χ₁ 1).re * (DirichletCharacter.LFunction χ₂ 1).re) *
          (((3 + 2 / ε) * Q ^ (ε / 2)) * (Real.exp (2 * η) * (8 * C₁) ^ (4 * η) * Q ^ (ε / 2))) := hmul2
      _ = (DirichletCharacter.LFunction χ₂ 1).re *
          (Real.exp (2 * η) * (8 * C₁) ^ (4 * η) * (3 + 2 / ε) *
            (DirichletCharacter.LFunction χ₁ 1).re) * (Q ^ (ε / 2) * Q ^ (ε / 2)) := by ring
      _ = (DirichletCharacter.LFunction χ₂ 1).re * K_exp * (d₂ : ℝ) ^ ε := by
          rw [hQpow]; dsimp only [K_exp]; ring
  have h1β : 0 < 1 - β := by linarith
  have hhalf' : (1 - β) / 2 ≤ (DirichletCharacter.LFunction χ₂ 1).re * K_exp * (d₂ : ℝ) ^ ε := by
    have hstep : (1 - β) / 2 ≤ (DirichletCharacter.LFunction χ₁ 1).re * (DirichletCharacter.LFunction χ₂ 1).re *
        (DirichletCharacter.LFunction χ₃ 1).re * (2 - β) ^ M := by
      rw [le_div_iff₀ h1β] at hhalf; linarith
    exact hstep.trans hprod_le
  rw [Real.rpow_neg (by positivity)]
  have hd2pow : 0 < (d₂ : ℝ) ^ ε := by positivity
  dsimp only [c_big]
  rw [mul_inv_le_iff₀ hd2pow, div_le_iff₀ (by positivity : (0 : ℝ) < 2 * K_exp)]
  linarith

end E940.Siegel
end ModUniform

namespace E940.Siegel
/-- Lift the nontrivial character modulo four to complex values. -/
noncomputable def chiFour : DirichletCharacter ℂ 4 where
  toFun x := (ZMod.χ₄ x : ℂ)
  map_one' := by simp
  map_mul' x y := by rw [map_mul, Int.cast_mul]
  map_nonunit' x hx := by simp [MulChar.map_nonunit ZMod.χ₄ hx]

noncomputable def twist (d : ℕ) (hd : 1 < d) : DirichletCharacter ℂ (4 * d) :=
  DirichletCharacter.changeLevel (dvd_mul_right 4 d) chiFour *
    DirichletCharacter.changeLevel (dvd_mul_left d 4) (jacobiChar d hd)

def twistVal (d n : ℕ) : ℤ := ZMod.χ₄ (n : ZMod 4) * jacobiSym (n : ℤ) d

lemma twist_apply_nat (d : ℕ) (hd : 1 < d) (n : ℕ) :
    twist d hd (n : ZMod (4*d)) = (twistVal d n : ℂ) := by
  have : NeZero d := ⟨by omega⟩
  have : NeZero (4*d) := ⟨by omega⟩
  have heq : (twistVal d n : ℂ) = chiFour (n : ZMod 4) * jacobiChar d hd (n : ZMod d) := by
    rw [twistVal, Int.cast_mul, jacobiChar_apply_nat]
    rfl
  rw [heq]
  by_cases hu : IsUnit (n : ZMod (4*d))
  · unfold twist
    have hu' : (n : ZMod (4*d)) = (hu.unit : ZMod (4*d)) := hu.unit_spec.symm
    rw [MulChar.mul_apply, hu',
        DirichletCharacter.changeLevel_eq_cast_of_dvd chiFour (dvd_mul_right 4 d) hu.unit,
        DirichletCharacter.changeLevel_eq_cast_of_dvd (jacobiChar d hd) (dvd_mul_left d 4) hu.unit,
        ← hu', ZMod.cast_natCast (dvd_mul_right 4 d), ZMod.cast_natCast (dvd_mul_left d 4)]
  · rw [MulChar.map_nonunit _ hu]
    by_cases h4 : IsUnit (n : ZMod 4)
    · have hdn : ¬ IsUnit (n : ZMod d) := by
        intro hdn
        exact hu ((ZMod.isUnit_iff_coprime _ _).mpr
          (((ZMod.isUnit_iff_coprime _ _).mp h4).mul_right ((ZMod.isUnit_iff_coprime _ _).mp hdn)))
      rw [MulChar.map_nonunit _ hdn, mul_zero]
    · rw [MulChar.map_nonunit _ h4, zero_mul]

lemma twistVal_one (d : ℕ) : twistVal d 1 = 1 := by
  simp [twistVal, jacobiSym.one_left]

lemma twistVal_mul (d a b : ℕ) : twistVal d (a*b) = twistVal d a * twistVal d b := by
  simp only [twistVal, Nat.cast_mul, map_mul, jacobiSym.mul_left]
  ring

lemma twistVal_two (d : ℕ) : twistVal d 2 = 0 := by
  rw [twistVal, ZMod.χ₄_nat_eq_if_mod_four]
  norm_num

lemma twistVal_prime {d : ℕ} (hm : d%4 = 1) (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    twistVal d p = jacobiSym (-(d:ℤ)) p := by
  have ho : Odd p := hp.odd_of_ne_two hp2
  rw [twistVal, show -(d:ℤ) = (-1:ℤ)*d by ring, jacobiSym.mul_left,
      jacobiSym.at_neg_one ho, jacobiSym.quadratic_reciprocity_one_mod_four hm ho]

lemma chiFour_sq_eq_one : chiFour ^ 2 = 1 := by
  ext u
  rw [MulChar.pow_apply' _ two_ne_zero, MulChar.one_apply u.isUnit]
  change ((ZMod.χ₄ (u : ZMod 4) : ℂ) ^ 2) = 1
  have h : ∀ v : (ZMod 4)ˣ, ZMod.χ₄ (v : ZMod 4) ^ 2 = 1 := by decide
  exact_mod_cast h u

lemma twist_sq_eq_one (d : ℕ) (hd : 1 < d) : twist d hd ^ 2 = 1 := by
  rw [twist, mul_pow, ← map_pow, ← map_pow, chiFour_sq_eq_one,
      jacobiChar_sq_eq_one, map_one, map_one, one_mul]

lemma twist_ne_one {d : ℕ} (hsf : Squarefree d) (hm : d%4 = 1) (hd : 1 < d) :
    twist d hd ≠ 1 :=
  jacobiChar_prod_ne_one (q₁ := 4) hsf (Nat.odd_iff.mpr (by omega)) (by omega) chiFour
lemma twist_prod_ne_one {q d : ℕ} [NeZero q] (hsf : Squarefree d) (ho : Odd d)
    (hsize : q * 4 < d) (χ : DirichletCharacter ℂ q) (hd : 1 < d) :
    DirichletCharacter.changeLevel (dvd_mul_right q (4*d)) χ *
      DirichletCharacter.changeLevel (dvd_mul_left (4*d) q) (twist d hd) ≠ 1 := by
  let ψ := DirichletCharacter.changeLevel (dvd_mul_right q 4) χ *
    DirichletCharacter.changeLevel (dvd_mul_left 4 q) chiFour
  have hn := jacobiChar_prod_ne_one hsf ho hsize ψ
  have aux : ∀ (N : ℕ) (hN : q*4*d = N) (ha : q*4 ∣ N) (hb : d ∣ N),
      DirichletCharacter.changeLevel ha ψ *
        DirichletCharacter.changeLevel hb (jacobiChar d hd) ≠ 1 := by
    rintro N rfl ha hb
    exact hn
  have hx := aux (q*(4*d)) (mul_assoc q 4 d) (by rw [← mul_assoc]; exact dvd_mul_right _ _)
    (dvd_trans (dvd_mul_left _ _) (dvd_mul_left (4*d) q))
  dsimp only [ψ] at hx
  rw [map_mul, ← DirichletCharacter.changeLevel_trans, ← DirichletCharacter.changeLevel_trans] at hx
  rw [twist, map_mul, ← mul_assoc (DirichletCharacter.changeLevel (dvd_mul_right q (4*d)) χ), ← DirichletCharacter.changeLevel_trans,
    ← DirichletCharacter.changeLevel_trans]
  exact hx
end E940.Siegel

section ModClassNumber

open Finset BigOperators Filter Topology Matrix

namespace E940.ClassNumber

/-!
### Part 1: Positive Definite Binary Quadratic Forms of Discriminant `-d` and Gauss Reduction
-/

/-- Positive definite binary quadratic form `a x² + b x y + c y²` of discriminant `-d`. -/
structure BQF (d : ℕ) where
  a : ℤ
  b : ℤ
  c : ℤ
  ha : 0 < a
  hc : 0 < c
  hdisc : 4 * a * c - b ^ 2 = (d : ℤ)

namespace BQF

lemma ext {d : ℕ} {f g : BQF d} (ha : f.a = g.a) (hb : f.b = g.b) (hc : f.c = g.c) : f = g := by
  cases f; cases g; dsimp at ha hb hc; subst ha hb hc; rfl

instance (d : ℕ) : DecidableEq (BQF d) := fun f g =>
  if h : f.a = g.a ∧ f.b = g.b ∧ f.c = g.c then
    isTrue (BQF.ext h.1 h.2.1 h.2.2)
  else
    isFalse fun heq => h ⟨congrArg BQF.a heq, congrArg BQF.b heq, congrArg BQF.c heq⟩

def eval {d : ℕ} (f : BQF d) (x y : ℤ) : ℤ :=
  f.a * x ^ 2 + f.b * x * y + f.c * y ^ 2

def conj {d : ℕ} (f : BQF d) : BQF d :=
  ⟨f.a, -f.b, f.c, f.ha, f.hc, by linear_combination f.hdisc⟩

lemma eval_nonneg {d : ℕ} (f : BQF d) (x y : ℤ) : 0 ≤ f.eval x y := by
  have h4 : 4 * f.a * f.eval x y = (2 * f.a * x + f.b * y) ^ 2 + (d : ℤ) * y ^ 2 := by
    dsimp only [eval]; linear_combination y ^ 2 * f.hdisc
  have hd : (0 : ℤ) ≤ (d : ℤ) := Nat.cast_nonneg d
  nlinarith [f.ha, sq_nonneg (2 * f.a * x + f.b * y), sq_nonneg y]

lemma eval_pos {d : ℕ} (hd : 0 < d) (f : BQF d) {x y : ℤ} (hxy : x ≠ 0 ∨ y ≠ 0) :
    0 < f.eval x y := by
  have h4 : 4 * f.a * f.eval x y = (2 * f.a * x + f.b * y) ^ 2 + (d : ℤ) * y ^ 2 := by
    dsimp only [eval]; linear_combination y ^ 2 * f.hdisc
  have hdZ : (0 : ℤ) < (d : ℤ) := by exact_mod_cast hd
  by_cases hy : y = 0
  · subst hy
    have hx : x ≠ 0 := hxy.resolve_right (not_not.mpr rfl)
    have hx2 : 0 < x ^ 2 := by rcases lt_or_gt_of_ne hx with h | h <;> nlinarith
    have hax : 0 < (2 * f.a * x) ^ 2 := by
      have : 2 * f.a * x ≠ 0 := mul_ne_zero (mul_ne_zero (by decide) f.ha.ne') hx
      rcases lt_or_gt_of_ne this with h | h <;> nlinarith
    nlinarith [f.ha]
  · have hy2 : 0 < y ^ 2 := by rcases lt_or_gt_of_ne hy with h | h <;> nlinarith
    nlinarith [f.ha, sq_nonneg (2 * f.a * x + f.b * y)]

def isReduced {d : ℕ} (f : BQF d) : Prop :=
  |f.b| ≤ f.a ∧ f.a ≤ f.c

lemma isReduced_conj {d : ℕ} {f : BQF d} (hf : f.isReduced) : f.conj.isReduced := by
  simpa [isReduced, conj] using hf

/-- Elementary `T_k` action `(a, b, c) ↦ (a, b + 2ka, ak² + bk + c)` corresponding to `[[1, k], [0, 1]]`. -/
def shift {d : ℕ} (f : BQF d) (k : ℤ) (hd : 0 < d) : BQF d :=
  ⟨f.a, f.b + 2 * k * f.a, f.a * k ^ 2 + f.b * k + f.c, f.ha,
    by have := eval_pos hd f (x := k) (y := 1) (Or.inr one_ne_zero); dsimp only [eval] at this; linarith,
    by linear_combination f.hdisc⟩

/-- Elementary `S` action `(a, b, c) ↦ (c, -b, a)` corresponding to `[[0, -1], [1, 0]]`. -/
def swap {d : ℕ} (f : BQF d) : BQF d :=
  ⟨f.c, -f.b, f.a, f.hc, f.ha, by linear_combination f.hdisc⟩

/-- Proper `SL₂(ℤ)` equivalence of binary quadratic forms. -/
def SL2Equiv {d : ℕ} (f g : BQF d) : Prop :=
  ∃ M : Matrix (Fin 2) (Fin 2) ℤ, M.det = 1 ∧
    ∀ x y : ℤ, f.eval (M 0 0 * x + M 0 1 * y) (M 1 0 * x + M 1 1 * y) = g.eval x y

/-- General `GL₂(ℤ)` equivalence of binary quadratic forms. -/
def GL2Equiv {d : ℕ} (f g : BQF d) : Prop :=
  ∃ M : Matrix (Fin 2) (Fin 2) ℤ, (M.det = 1 ∨ M.det = -1) ∧
    ∀ x y : ℤ, f.eval (M 0 0 * x + M 0 1 * y) (M 1 0 * x + M 1 1 * y) = g.eval x y

lemma SL2Equiv.toGL2 {d : ℕ} {f g : BQF d} (h : SL2Equiv f g) : GL2Equiv f g :=
  let ⟨M, hd, he⟩ := h; ⟨M, Or.inl hd, he⟩

lemma SL2Equiv.refl {d : ℕ} (f : BQF d) : SL2Equiv f f :=
  ⟨1, Matrix.det_one, fun x y => by simp⟩

lemma SL2Equiv.trans {d : ℕ} {f g h : BQF d} (h1 : SL2Equiv f g) (h2 : SL2Equiv g h) :
    SL2Equiv f h := by
  obtain ⟨M₁, hd₁, he₁⟩ := h1
  obtain ⟨M₂, hd₂, he₂⟩ := h2
  refine ⟨M₁ * M₂, by rw [Matrix.det_mul, hd₁, hd₂, mul_one], fun x y => ?_⟩
  have hlin : f.eval ((M₁ * M₂) 0 0 * x + (M₁ * M₂) 0 1 * y) ((M₁ * M₂) 1 0 * x + (M₁ * M₂) 1 1 * y) =
      f.eval (M₁ 0 0 * (M₂ 0 0 * x + M₂ 0 1 * y) + M₁ 0 1 * (M₂ 1 0 * x + M₂ 1 1 * y))
        (M₁ 1 0 * (M₂ 0 0 * x + M₂ 0 1 * y) + M₁ 1 1 * (M₂ 1 0 * x + M₂ 1 1 * y)) := by
    simp only [Matrix.mul_apply, Fin.sum_univ_two]; congr 1 <;> ring
  rw [hlin, he₁, he₂]

lemma GL2Equiv.trans {d : ℕ} {f g h : BQF d} (h1 : GL2Equiv f g) (h2 : GL2Equiv g h) :
    GL2Equiv f h := by
  obtain ⟨M₁, hd₁, he₁⟩ := h1
  obtain ⟨M₂, hd₂, he₂⟩ := h2
  refine ⟨M₁ * M₂, ?_, fun x y => ?_⟩
  · rw [Matrix.det_mul]; rcases hd₁ with h1 | h1 <;> rcases hd₂ with h2 | h2 <;> simp [h1, h2]
  · have hlin : f.eval ((M₁ * M₂) 0 0 * x + (M₁ * M₂) 0 1 * y) ((M₁ * M₂) 1 0 * x + (M₁ * M₂) 1 1 * y) =
        f.eval (M₁ 0 0 * (M₂ 0 0 * x + M₂ 0 1 * y) + M₁ 0 1 * (M₂ 1 0 * x + M₂ 1 1 * y))
          (M₁ 1 0 * (M₂ 0 0 * x + M₂ 0 1 * y) + M₁ 1 1 * (M₂ 1 0 * x + M₂ 1 1 * y)) := by
      simp only [Matrix.mul_apply, Fin.sum_univ_two]; congr 1 <;> ring
    rw [hlin, he₁, he₂]

lemma GL2Equiv.symm {d : ℕ} {f g : BQF d} (h : GL2Equiv f g) : GL2Equiv g f := by
  obtain ⟨M, hdet, he⟩ := h
  let N : Matrix (Fin 2) (Fin 2) ℤ := M.det • !![M 1 1, -M 0 1; -M 1 0, M 0 0]
  have hdsq : M.det ^ 2 = 1 := by rcases hdet with h1 | h1 <;> simp [h1]
  have hMN : M * N = 1 := by
    ext i j
    have hdetf : M 0 0 * M 1 1 - M 0 1 * M 1 0 = M.det := (Matrix.det_fin_two M).symm
    fin_cases i <;> fin_cases j <;> simp [N, Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination M.det * hdetf + hdsq
    · ring
    · ring
    · linear_combination M.det * hdetf + hdsq
  refine ⟨N, ?_, fun x y => ?_⟩
  · have h1 : M.det * N.det = 1 := by rw [← Matrix.det_mul, hMN, Matrix.det_one]
    rcases hdet with hd1 | hd1 <;> rw [hd1] at h1
    · left; linarith
    · right; linarith
  · have hx : M 0 0 * (N 0 0 * x + N 0 1 * y) + M 0 1 * (N 1 0 * x + N 1 1 * y) = x := by
      have h00 := congrFun (congrFun hMN 0) 0
      have h01 := congrFun (congrFun hMN 0) 1
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1)] at h00 h01
      linear_combination x * h00 + y * h01
    have hy : M 1 0 * (N 0 0 * x + N 0 1 * y) + M 1 1 * (N 1 0 * x + N 1 1 * y) = y := by
      have h10 := congrFun (congrFun hMN 1) 0
      have h11 := congrFun (congrFun hMN 1) 1
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)] at h10 h11
      linear_combination x * h10 + y * h11
    have h := he (N 0 0 * x + N 0 1 * y) (N 1 0 * x + N 1 1 * y)
    rw [hx, hy] at h
    exact h.symm

lemma sl2Equiv_shift {d : ℕ} (f : BQF d) (k : ℤ) (hd : 0 < d) :
    SL2Equiv f (f.shift k hd) := by
  refine ⟨!![1, k; 0, 1], by simp [Matrix.det_fin_two], fun x y => ?_⟩
  simp [eval, shift]; ring

lemma sl2Equiv_swap {d : ℕ} (f : BQF d) : SL2Equiv f f.swap := by
  refine ⟨!![0, -1; 1, 0], by simp [Matrix.det_fin_two], fun x y => ?_⟩
  simp [eval, swap]; ring

/-- Inductive relation of Gauss reduction steps (`shift` and `swap`). -/
inductive StepEquiv {d : ℕ} (hd : 0 < d) : BQF d → BQF d → Prop
  | refl (f : BQF d) : StepEquiv hd f f
  | shift (f g : BQF d) (k : ℤ) : StepEquiv hd (f.shift k hd) g → StepEquiv hd f g
  | swap (f g : BQF d) : StepEquiv hd f.swap g → StepEquiv hd f g

lemma StepEquiv.toSL2 {d : ℕ} {hd : 0 < d} {f g : BQF d} (h : StepEquiv hd f g) :
    SL2Equiv f g := by
  induction h with
  | refl f => exact SL2Equiv.refl f
  | shift f g k _ ih => exact (sl2Equiv_shift f k hd).trans ih
  | swap f g _ ih => exact (sl2Equiv_swap f).trans ih

/-- Gauss reduction: every `f : BQF d` reduces via `shift` and `swap` steps to a reduced form. -/
theorem exists_reduced_stepEquiv {d : ℕ} (hd : 0 < d) (f : BQF d) :
    ∃ g : BQF d, g.isReduced ∧ StepEquiv hd f g := by
  suffices h : ∀ n : ℕ, ∀ f : BQF d, f.a.toNat ≤ n → ∃ g : BQF d, g.isReduced ∧ StepEquiv hd f g from
    h f.a.toNat f le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro f hfn
    -- Choose k such that |f.b + 2*k*f.a| ≤ f.a
    set m := f.a
    have hm : 0 < m := f.ha
    set k := (-(f.b) + m) / (2 * m)
    have hdiv : (2 * m) * k + (-(f.b) + m) % (2 * m) = -(f.b) + m :=
      Int.mul_ediv_add_emod (-(f.b) + m) (2 * m)
    have hrem_nn : 0 ≤ (-(f.b) + m) % (2 * m) := Int.emod_nonneg _ (by omega)
    have hrem_lt : (-(f.b) + m) % (2 * m) < 2 * m := Int.emod_lt_of_pos _ (by omega)
    set f₁ := f.shift k hd
    have hb1 : |f₁.b| ≤ f₁.a := by
      dsimp only [f₁, shift]
      rw [abs_le]
      constructor <;> nlinarith
    by_cases hac : f₁.a ≤ f₁.c
    · exact ⟨f₁, ⟨hb1, hac⟩, StepEquiv.shift f f₁ k (StepEquiv.refl f₁)⟩
    · have hlt : f₁.swap.a.toNat < n := by
        dsimp only [swap, f₁, shift] at hac ⊢
        omega
      obtain ⟨g, hgr, hstep⟩ := ih f₁.swap.a.toNat hlt f₁.swap le_rfl
      exact ⟨g, hgr, StepEquiv.shift f g k (StepEquiv.swap f₁ g hstep)⟩

/-- Finset of all reduced forms of discriminant `-d`. -/
noncomputable def reducedForms (d : ℕ) : Finset (BQF d) :=
  let boxA := Finset.Icc (1 : ℤ) (d : ℤ)
  let boxB := Finset.Icc (-(d : ℤ)) (d : ℤ)
  let boxC := Finset.Icc (1 : ℤ) (d : ℤ)
  let S : Finset (ℤ × ℤ × ℤ) := (boxA ×ˢ (boxB ×ˢ boxC)).filter fun t =>
    4 * t.1 * t.2.2 - t.2.1 ^ 2 = (d : ℤ) ∧ |t.2.1| ≤ t.1 ∧ t.1 ≤ t.2.2
  S.attach.image fun (t : {p // p ∈ S}) =>
    let h1 := (Finset.mem_product.mp (Finset.mem_filter.mp t.2).1)
    let h2 := (Finset.mem_product.mp h1.2)
    let ha : 0 < t.1.1 := by have := (Finset.mem_Icc.mp h1.1).1; omega
    let hc : 0 < t.1.2.2 := by have := (Finset.mem_Icc.mp h2.2).1; omega
    ⟨t.1.1, t.1.2.1, t.1.2.2, ha, hc, (Finset.mem_filter.mp t.2).2.1⟩

lemma mem_reducedForms_iff {d : ℕ} (hd : 0 < d) (f : BQF d) :
    f ∈ reducedForms d ↔ f.isReduced := by
  constructor
  · intro hf
    simp only [reducedForms, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hf
    obtain ⟨t, ht, heq⟩ := hf
    have hfilt := (Finset.mem_filter.mp ht).2
    have ha := congrArg BQF.a heq
    have hb := congrArg BQF.b heq
    have hc := congrArg BQF.c heq
    dsimp only at ha hb hc
    dsimp only [isReduced]
    rw [← ha, ← hb, ← hc]; exact ⟨hfilt.2.1, hfilt.2.2⟩
  · intro ⟨hba, hac⟩
    have ha_le : f.a ≤ (d : ℤ) := by
      have hb2 : f.b ^ 2 ≤ f.a ^ 2 := by nlinarith [(abs_le.mp hba).1, (abs_le.mp hba).2]
      have h3a2 : 3 * f.a ^ 2 ≤ (d : ℤ) := by nlinarith [f.hdisc, f.ha]
      nlinarith [f.ha]
    have hb_le : -(d : ℤ) ≤ f.b ∧ f.b ≤ (d : ℤ) := by
      have := abs_le.mp hba; constructor <;> linarith
    have hc_le : f.c ≤ (d : ℤ) := by
      have hb2 : f.b ^ 2 ≤ f.a * f.c := by nlinarith [(abs_le.mp hba).1, (abs_le.mp hba).2, f.ha]
      have h3c : 3 * f.a * f.c ≤ (d : ℤ) := by linarith [f.hdisc]
      nlinarith [f.ha, f.hc]
    simp only [reducedForms, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    refine ⟨(f.a, (f.b, f.c)), ?_, BQF.ext rfl rfl rfl⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by linarith [f.ha], ha_le⟩,
      Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr hb_le, Finset.mem_Icc.mpr ⟨by linarith [f.hc], hc_le⟩⟩⟩,
      f.hdisc, hba, hac⟩

/-- Uniqueness of reduced forms under `GL₂(ℤ)` equivalence: if `f, g` are reduced and `GL2Equiv f g`,
then `g = f ∨ g = f.conj`. -/
lemma reduced_gl2Equiv_eq_or_conj {d : ℕ} (hd : 0 < d) {f g : BQF d}
    (hf : f.isReduced) (hg : g.isReduced) (heq : GL2Equiv f g) :
    g = f ∨ g = f.conj := by
  have hmin_ge : ∀ (h : BQF d), h.isReduced → ∀ x y : ℤ, (x ≠ 0 ∨ y ≠ 0) → h.a ≤ h.eval x y := by
    intro h ⟨hba, hac⟩ x y hxy
    have habs : |h.b * x * y| ≤ h.a * |x| * |y| := by
      rw [abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hba (abs_nonneg x)) (abs_nonneg y)
    by_cases hx : x = 0
    · subst hx
      have hy : y ≠ 0 := hxy.resolve_left (not_not.mpr rfl)
      have hy2 : 1 ≤ y ^ 2 := by rcases lt_or_gt_of_ne hy with h1 | h1 <;> nlinarith
      dsimp only [eval]; nlinarith [h.hc]
    · by_cases hy : y = 0
      · subst hy
        have hx2 : 1 ≤ x ^ 2 := by rcases lt_or_gt_of_ne hx with h1 | h1 <;> nlinarith
        dsimp only [eval]; nlinarith [h.ha]
      · have hx1 : 1 ≤ |x| := by
          rcases lt_or_gt_of_ne hx with h1 | h1
          · rw [abs_of_neg h1]; omega
          · rw [abs_of_pos h1]; omega
        have hy1 : 1 ≤ |y| := by
          rcases lt_or_gt_of_ne hy with h1 | h1
          · rw [abs_of_neg h1]; omega
          · rw [abs_of_pos h1]; omega
        have hev : h.eval x y ≥ h.a * x ^ 2 - h.a * |x| * |y| + h.c * y ^ 2 := by
          dsimp only [eval]; linarith [(abs_le.mp habs).1]
        have hsq : h.a * x ^ 2 - h.a * |x| * |y| + h.c * y ^ 2 ≥ h.a * (|x| - |y|) ^ 2 + h.a * |x| * |y| := by
          nlinarith [sq_abs x, sq_abs y, h.ha]
        have hmul : h.a ≤ h.a * |x| * |y| := by
          have hxy1 : 1 ≤ |x| * |y| := by nlinarith [hx1, hy1]
          nlinarith [h.ha]
        nlinarith [sq_nonneg (|x| - |y|), h.ha]
  have hy_ge_c : ∀ (h : BQF d), h.isReduced → ∀ x y : ℤ, y ≠ 0 → h.c ≤ h.eval x y := by
    intro h ⟨hba, hac⟩ x y hy
    by_cases hy1 : |y| = 1
    · have hy2 : y ^ 2 = 1 := by nlinarith [sq_abs y]
      have hbx : -(h.a * x ^ 2) ≤ h.b * x * y := by
        have h1 : |h.b * x * y| ≤ h.a * |x| := by
          rw [abs_mul, abs_mul, hy1, mul_one]
          exact mul_le_mul_of_nonneg_right hba (abs_nonneg x)
        have h2 : |x| ≤ x ^ 2 := by
          have : 0 ≤ |x| * (|x| - 1) := by
            rcases eq_or_ne x 0 with rfl | hx
            · simp
            · have : 1 ≤ |x| := by
                rcases lt_or_gt_of_ne hx with h' | h'
                · rw [abs_of_neg h']; omega
                · rw [abs_of_pos h']; omega
              nlinarith
          nlinarith [sq_abs x]
        linarith [(abs_le.mp h1).1, mul_le_mul_of_nonneg_left h2 h.ha.le]
      dsimp only [eval]; rw [hy2]; linarith
    · have hy2 : 2 ≤ |y| := by
        have h1 : 1 ≤ |y| := by
          rcases lt_or_gt_of_ne hy with h' | h'
          · rw [abs_of_neg h']; omega
          · rw [abs_of_pos h']; omega
        omega
      have h4 : 4 * h.a * h.eval x y = (2 * h.a * x + h.b * y) ^ 2 + (d : ℤ) * y ^ 2 := by
        dsimp only [eval]; linear_combination y ^ 2 * h.hdisc
      have hd3 : 3 * h.a * h.c ≤ (d : ℤ) := by
        have hb2 : h.b ^ 2 ≤ h.a * h.c := by nlinarith [(abs_le.mp hba).1, (abs_le.mp hba).2, h.ha]
        linarith [h.hdisc]
      have hysq : 4 ≤ y ^ 2 := by nlinarith [sq_abs y]
      nlinarith [sq_nonneg (2 * h.a * x + h.b * y), h.ha, h.hc]
  -- Extract a_f = a_g and c_f = c_g
  obtain ⟨M, hdet, hMe⟩ := heq
  have hcol1_ne : M 0 0 ≠ 0 ∨ M 1 0 ≠ 0 := by
    by_contra h; push Not at h
    rw [Matrix.det_fin_two, h.1, h.2] at hdet; norm_num at hdet
  have hcol2_ne : M 0 1 ≠ 0 ∨ M 1 1 ≠ 0 := by
    by_contra h; push Not at h
    rw [Matrix.det_fin_two, h.1, h.2] at hdet; norm_num at hdet
  have hag : f.a ≤ g.a := by
    have h1 := hMe 1 0; simp only [eval, mul_one, mul_zero, add_zero, one_pow, zero_pow two_ne_zero] at h1
    rw [← h1]; exact hmin_ge f hf (M 0 0) (M 1 0) hcol1_ne
  obtain ⟨N, hNdet, hNe⟩ := (GL2Equiv.symm ⟨M, hdet, hMe⟩)
  have hga : g.a ≤ f.a := by
    have hNc1 : N 0 0 ≠ 0 ∨ N 1 0 ≠ 0 := by
      by_contra h; push Not at h; rw [Matrix.det_fin_two, h.1, h.2] at hNdet; norm_num at hNdet
    have h1 := hNe 1 0; simp only [eval, mul_one, mul_zero, add_zero, one_pow, zero_pow two_ne_zero] at h1
    rw [← h1]; exact hmin_ge g hg (N 0 0) (N 1 0) hNc1
  have ha_eq : f.a = g.a := le_antisymm hag hga
  have hcg : f.c ≤ g.c := by
    by_cases h10 : M 1 0 = 0
    · have h11 : M 1 1 ≠ 0 := by
        intro h11; rw [Matrix.det_fin_two, h10, h11] at hdet; norm_num at hdet
      have h2 := hMe 0 1; simp only [eval, mul_zero, zero_add, mul_one, zero_pow two_ne_zero, one_pow] at h2
      rw [← h2]; exact hy_ge_c f hf (M 0 1) (M 1 1) h11
    · have h1 := hMe 1 0; simp only [eval, mul_one, mul_zero, add_zero, one_pow, zero_pow two_ne_zero] at h1
      have hfc_le_ga : f.c ≤ g.a := by rw [← h1]; exact hy_ge_c f hf (M 0 0) (M 1 0) h10
      linarith [hg.2]
  have hgc : g.c ≤ f.c := by
    by_cases h10 : N 1 0 = 0
    · have h11 : N 1 1 ≠ 0 := by
        intro h11; rw [Matrix.det_fin_two, h10, h11] at hNdet; norm_num at hNdet
      have h2 := hNe 0 1; simp only [eval, mul_zero, zero_add, mul_one, zero_pow two_ne_zero, one_pow] at h2
      rw [← h2]; exact hy_ge_c g hg (N 0 1) (N 1 1) h11
    · have h1 := hNe 1 0; simp only [eval, mul_one, mul_zero, add_zero, one_pow, zero_pow two_ne_zero] at h1
      have hgc_le_fa : g.c ≤ f.a := by rw [← h1]; exact hy_ge_c g hg (N 0 0) (N 1 0) h10
      linarith [hf.2]
  have hc_eq : f.c = g.c := le_antisymm hcg hgc
  have hb2 : g.b ^ 2 = f.b ^ 2 := by
    have h1 := f.hdisc; have h2 := g.hdisc; rw [ha_eq, hc_eq] at h1; linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hb2 with hb | hb
  · left; exact BQF.ext ha_eq.symm hb hc_eq.symm
  · right; exact BQF.ext ha_eq.symm hb hc_eq.symm

/-!
### Part 2: Elementary Dirichlet Class Number Lower Bound `h_d ≥ (√d / 8) * L(1, χ_d)`
-/

/-- Representations `(x, y) ∈ ℤ²` of `n` by `f : BQF d`. -/
noncomputable def repForm {d : ℕ} (f : BQF d) (n : ℕ) : Finset (ℤ × ℤ) :=
  let B : ℤ := 2 * (n : ℤ) + 1
  (Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B).filter fun p => f.eval p.1 p.2 = (n : ℤ)

lemma mem_repForm_iff {d : ℕ} (hd : 0 < d) {f : BQF d} (hf : f.isReduced) (n : ℕ) (p : ℤ × ℤ) :
    p ∈ repForm f n ↔ f.eval p.1 p.2 = (n : ℤ) := by
  simp only [repForm, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, and_iff_right_iff_imp]
  intro h
  have h4 : 4 * f.a * (n : ℤ) = (2 * f.a * p.1 + f.b * p.2) ^ 2 + (d : ℤ) * p.2 ^ 2 := by
    rw [← h]; dsimp only [eval]; linear_combination p.2 ^ 2 * f.hdisc
  have hy_sq : p.2 ^ 2 ≤ 4 * f.a * (n : ℤ) := by
    have hd1 : (1 : ℤ) ≤ (d : ℤ) := by exact_mod_cast hd
    nlinarith [sq_nonneg (2 * f.a * p.1 + f.b * p.2), sq_nonneg p.2]
  have hy_sq2 : 3 * p.2 ^ 2 ≤ 4 * (n : ℤ) := by
    have hb2 : f.b ^ 2 ≤ f.a ^ 2 := by nlinarith [(abs_le.mp hf.1).1, (abs_le.mp hf.1).2]
    have h3 : 3 * f.a ^ 2 ≤ (d : ℤ) := by nlinarith [f.hdisc, hf.2, f.ha]
    have h3a : 3 * f.a * p.2 ^ 2 ≤ (d : ℤ) * p.2 ^ 2 := by
      have : 3 * f.a ≤ (d : ℤ) := by nlinarith [f.ha]
      exact mul_le_mul_of_nonneg_right this (sq_nonneg p.2)
    -- Better: 4*a*n = (2ax+by)^2 + d*y^2 ≥ 3*a^2*y^2 -> 4*n ≥ 3*a*y^2 ≥ 3*y^2!
    have h3a2y : 3 * f.a ^ 2 * p.2 ^ 2 ≤ 4 * f.a * (n : ℤ) := by
      nlinarith [sq_nonneg (2 * f.a * p.1 + f.b * p.2), sq_nonneg p.2]
    nlinarith [f.ha, sq_nonneg p.2]
  have hy_le : |p.2| ≤ 2 * (n : ℤ) + 1 := by
    have h1 : p.2 ^ 2 ≤ (2 * (n : ℤ) + 1) ^ 2 := by nlinarith [sq_nonneg p.2]
    rw [abs_le]
    exact ⟨by nlinarith, by nlinarith⟩
  have hx_le : |p.1| ≤ 2 * (n : ℤ) + 1 := by
    have h2ax : (2 * f.a * p.1 + f.b * p.2) ^ 2 ≤ 4 * f.a * (n : ℤ) := by
      have hd0 : (0 : ℤ) ≤ (d : ℤ) := Nat.cast_nonneg d
      nlinarith [sq_nonneg p.2]
    have h2ax_abs : |2 * f.a * p.1 + f.b * p.2| ≤ 2 * f.a * (n : ℤ) + 2 * f.a := by
      have : (2 * f.a * p.1 + f.b * p.2) ^ 2 ≤ (2 * f.a * (n : ℤ) + 2 * f.a) ^ 2 := by
        nlinarith [f.ha, sq_nonneg (n : ℤ)]
      rw [abs_le]; exact ⟨by nlinarith [f.ha], by nlinarith [f.ha]⟩
    have hby_abs : |f.b * p.2| ≤ f.a * (2 * (n : ℤ) + 1) := by
      rw [abs_mul]; exact mul_le_mul hf.1 hy_le (abs_nonneg p.2) f.ha.le
    have h2a_p1 : |2 * f.a * p.1| ≤ |2 * f.a * p.1 + f.b * p.2| + |f.b * p.2| := by
      have := abs_sub (2 * f.a * p.1 + f.b * p.2) (f.b * p.2)
      simpa using this
    have h2a_bound : 2 * f.a * |p.1| ≤ 2 * f.a * (2 * (n : ℤ) + 1) + f.a := by
      have heq : |2 * f.a * p.1| = 2 * f.a * |p.1| := by
        rw [abs_mul, abs_of_pos (by linarith [f.ha])]
      rw [← heq]; linarith
    have h2a_strict : 2 * f.a * |p.1| < 2 * f.a * (2 * (n : ℤ) + 2) := by linarith [f.ha]
    have hp1_lt : |p.1| < 2 * (n : ℤ) + 2 := by nlinarith [f.ha]
    omega
  exact ⟨abs_le.mp hx_le, abs_le.mp hy_le⟩

/-- Number of roots of `b² + d ≡ 0 (mod 4n)` with `0 ≤ b < 2n`. -/
def rootCount (d n : ℕ) : ℕ :=
  ((Finset.range (2 * n)).filter fun b => 4 * n ∣ b ^ 2 + d).card

lemma rootCount_one (d : ℕ) (hd : d % 4 = 3) : rootCount d 1 = 1 := by
  have h : (Finset.range 2).filter (fun b => 4 ∣ b ^ 2 + d) = {1} := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    constructor
    · intro ⟨hb, hdvd⟩
      have hb01 : b = 0 ∨ b = 1 := by omega
      rcases hb01 with rfl | rfl
      · exfalso; obtain ⟨k, hk⟩ := hdvd; omega
      · rfl
    · rintro rfl; exact ⟨by omega, ⟨(d + 1) / 4, by omega⟩⟩
  simpa [rootCount] using congrArg Finset.card h

lemma rootCount_even_eq_zero (d n : ℕ) (hd : d % 8 = 3) (hn : 2 ∣ n) (hn0 : 0 < n) :
    rootCount d n = 0 := by
  rw [rootCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro b _ h4n
  have h8 : 8 ∣ b ^ 2 + d := dvd_trans (by obtain ⟨k, rfl⟩ := hn; exact ⟨k, by ring⟩) h4n
  obtain ⟨k, hk⟩ := h8
  have hbm : b % 8 = 0 ∨ b % 8 = 1 ∨ b % 8 = 2 ∨ b % 8 = 3 ∨ b % 8 = 4 ∨ b % 8 = 5 ∨ b % 8 = 6 ∨ b % 8 = 7 := by omega
  have hsq : (b ^ 2) % 8 = ((b % 8) ^ 2) % 8 := by rw [Nat.pow_mod]
  rcases hbm with h | h | h | h | h | h | h | h <;> rw [h] at hsq <;> omega

/-- For odd `n ≥ 1` and `d ≡ 3 (mod 4)`, `rootCount d n = #{r : ZMod n | r² + d = 0}`. -/
lemma rootCount_odd_eq (d n : ℕ) [NeZero n] (hd : d % 4 = 3) (hn : Odd n) :
    rootCount d n = (Finset.univ.filter fun r : ZMod n => r ^ 2 + (d : ZMod n) = 0).card := by
  have hn0 : 0 < n := NeZero.pos n
  rw [rootCount]
  refine Finset.card_bij (fun b _ => (b : ZMod n)) ?_ ?_ ?_
  · intro b hb
    obtain ⟨_, h4n⟩ := Finset.mem_filter.mp hb
    have hnd : n ∣ b ^ 2 + d := dvd_trans ⟨4, by ring⟩ h4n
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have h0 : ((b ^ 2 + d : ℕ) : ZMod n) = 0 := (ZMod.natCast_eq_zero_iff _ n).mpr hnd
    push_cast at h0; exact h0
  · intro b₁ hb₁ b₂ hb₂ heq
    obtain ⟨hb₁r, h4n₁⟩ := Finset.mem_filter.mp hb₁
    obtain ⟨hb₂r, h4n₂⟩ := Finset.mem_filter.mp hb₂
    rw [Finset.mem_range] at hb₁r hb₂r
    have h41 : 4 ∣ b₁ ^ 2 + d := dvd_trans ⟨n, by ring⟩ h4n₁
    have h42 : 4 ∣ b₂ ^ 2 + d := dvd_trans ⟨n, by ring⟩ h4n₂
    have hb₁odd : b₁ % 2 = 1 := by
      rcases Nat.even_or_odd b₁ with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · obtain ⟨t, ht⟩ := h41
        have : (k + k) ^ 2 = 4 * k ^ 2 := by ring
        omega
      · omega
    have hb₂odd : b₂ % 2 = 1 := by
      rcases Nat.even_or_odd b₂ with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · obtain ⟨t, ht⟩ := h42
        have : (k + k) ^ 2 = 4 * k ^ 2 := by ring
        omega
      · omega
    have hmodn : b₁ % n = b₂ % n := (ZMod.natCast_eq_natCast_iff' b₁ b₂ n).mp heq
    have hcases1 : b₁ = b₁ % n ∨ b₁ = b₁ % n + n := by
      have hdm := Nat.div_add_mod b₁ n
      have hdiv : b₁ / n < 2 := Nat.div_lt_of_lt_mul (by omega)
      interval_cases h : b₁ / n <;> [left; right] <;> omega
    have hcases2 : b₂ = b₂ % n ∨ b₂ = b₂ % n + n := by
      have hdm := Nat.div_add_mod b₂ n
      have hdiv : b₂ / n < 2 := Nat.div_lt_of_lt_mul (by omega)
      interval_cases h : b₂ / n <;> [left; right] <;> omega
    obtain ⟨m, rfl⟩ := hn
    rcases hcases1 with h1 | h1 <;> rcases hcases2 with h2 | h2 <;> omega
  · intro r hr
    have hr0 : r ^ 2 + (d : ZMod n) = 0 := (Finset.mem_filter.mp hr).2
    let b : ℕ := if r.val % 2 = 1 then r.val else r.val + n
    have hbodd : b % 2 = 1 := by
      dsimp only [b]; obtain ⟨m, hm⟩ := hn; split_ifs <;> omega
    have hbrange : b < 2 * n := by
      have := r.val_lt; dsimp only [b]; split_ifs <;> omega
    have hbmod : (b : ZMod n) = r := by
      dsimp only [b]; split_ifs
      · exact ZMod.natCast_zmod_val r
      · push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_self, add_zero]
    have hndvd : n ∣ b ^ 2 + d := by
      rw [← ZMod.natCast_eq_zero_iff]; push_cast; rw [hbmod]; exact hr0
    have h4dvd : 4 ∣ b ^ 2 + d := by
      obtain ⟨k, hk⟩ : ∃ k, b = 2 * k + 1 := ⟨b / 2, by omega⟩
      have : b ^ 2 = 4 * (k ^ 2 + k) + 1 := by rw [hk]; ring
      exact ⟨k ^ 2 + k + (d + 1) / 4, by omega⟩
    have hcop : Nat.Coprime 4 n := by
      have h2 : Nat.Coprime 2 n := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by obtain ⟨m, rfl⟩ := hn; omega)
      simpa using h2.pow_left 2
    exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hbrange, hcop.mul_dvd_of_dvd_of_dvd h4dvd hndvd⟩, hbmod⟩

/-- Multiplicativity of `rootCount d` on coprime `m, n`. -/
lemma rootCount_mul (d m n : ℕ) (hd : d % 8 = 3) (hcop : Nat.Coprime m n) (hm : 0 < m) (hn : 0 < n) :
    rootCount d (m * n) = rootCount d m * rootCount d n := by
  by_cases hm2 : 2 ∣ m
  · rw [rootCount_even_eq_zero d m hd hm2 hm, rootCount_even_eq_zero d (m * n) hd (dvd_mul_of_dvd_left hm2 n) (Nat.mul_pos hm hn), zero_mul]
  · by_cases hn2 : 2 ∣ n
    · rw [rootCount_even_eq_zero d n hd hn2 hn, rootCount_even_eq_zero d (m * n) hd (dvd_mul_of_dvd_right hn2 m) (Nat.mul_pos hm hn), mul_zero]
    · have hmodd : Odd m := Nat.odd_iff.mpr (by omega)
      have hnodd : Odd n := Nat.odd_iff.mpr (by omega)
      have hmnodd : Odd (m * n) := hmodd.mul hnodd
      have : NeZero m := ⟨hm.ne'⟩
      have : NeZero n := ⟨hn.ne'⟩
      have : NeZero (m * n) := ⟨(Nat.mul_pos hm hn).ne'⟩
      rw [rootCount_odd_eq d (m * n) (by omega) hmnodd,
        rootCount_odd_eq d m (by omega) hmodd,
        rootCount_odd_eq d n (by omega) hnodd, ← Finset.card_product]
      let e := ZMod.chineseRemainder hcop
      refine Finset.card_bij (fun r _ => e r) ?_ ?_ ?_
      · intro r hr
        have hr0 : r ^ 2 + (d : ZMod (m * n)) = 0 := (Finset.mem_filter.mp hr).2
        have he := congrArg e hr0
        rw [map_add, map_pow, map_natCast, map_zero] at he
        rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter]
        exact ⟨⟨Finset.mem_univ _, by simpa using congrArg Prod.fst he⟩,
          ⟨Finset.mem_univ _, by simpa using congrArg Prod.snd he⟩⟩
      · intro r₁ _ r₂ _ heq; exact e.injective heq
      · intro p hp
        rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter] at hp
        refine ⟨e.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply p⟩
        apply e.injective
        rw [map_add, map_pow, map_natCast, map_zero, e.apply_symm_apply]
        exact Prod.ext (by simpa using hp.1.2) (by simpa using hp.2.2)

/-- For discriminant -4d, the middle coefficient is even and dividing it by two
identifies the roots with the solutions of t² = -d modulo n, also at even n. -/
lemma rootCount_four_eq (d n : ℕ) [NeZero n] :
    rootCount (4*d) n = (Finset.univ.filter fun r : ZMod n => r ^ 2 + (d : ZMod n) = 0).card := by
  have heven (b : ℕ) (hb : 4*n ∣ b^2 + 4*d) : b = 2 * (b / 2) := by
    have hh : 4 ∣ b^2 + 4*d := dvd_trans (dvd_mul_right 4 n) hb
    rcases Nat.even_or_odd b with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · omega
    · rw [show (2*k+1)^2 = 4*(k^2+k)+1 by ring] at hh
      omega
  rw [rootCount]
  refine Finset.card_bij (fun b _ => (↑(b/2) : ZMod n)) ?_ ?_ ?_
  · intro b hb
    obtain ⟨_, h4n⟩ := Finset.mem_filter.mp hb
    have hd : n ∣ (b/2)^2 + d := by
      apply (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 4))
      rw [show 4*((b/2)^2 + d) = (2 * (b/2))^2 + 4*d by ring, ← heven b h4n]
      exact h4n
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have h0 := (ZMod.natCast_eq_zero_iff _ n).mpr hd
    push_cast at h0
    exact h0
  · intro b hb b' hb' heq
    obtain ⟨h, hd⟩ := Finset.mem_filter.mp hb
    obtain ⟨h', hd'⟩ := Finset.mem_filter.mp hb'
    rw [Finset.mem_range] at h h'
    have hm := (ZMod.natCast_eq_natCast_iff' _ _ n).mp heq
    rw [Nat.mod_eq_of_lt (by omega : b/2 < n), Nat.mod_eq_of_lt (by omega : b'/2 < n)] at hm
    have := heven b hd
    have := heven b' hd'
    omega
  · intro r hr
    have hr0 : r ^ 2 + (d : ZMod n) = 0 := (Finset.mem_filter.mp hr).2
    have hndvd : n ∣ r.val^2 + d := by
      rw [← ZMod.natCast_eq_zero_iff]
      push_cast
      rwa [ZMod.natCast_zmod_val]
    refine ⟨2*r.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := r.val_lt; omega), ?_⟩, ?_⟩
    · rw [show (2*r.val)^2 + 4*d = 4*(r.val^2+d) by ring]
      exact Nat.mul_dvd_mul_left 4 hndvd
    · rw [show 2*r.val/2 = r.val by omega, ZMod.natCast_zmod_val]

lemma rootCount_four_one (d : ℕ) : rootCount (4*d) 1 = 1 := by
  rw [rootCount_four_eq]
  simp [Subsingleton.elim (_ : ZMod 1) (0 : ZMod 1)]

lemma rootCount_four_mul (d m n : ℕ) (hcop : Nat.Coprime m n) (hm : 0 < m) (hn : 0 < n) :
    rootCount (4*d) (m*n) = rootCount (4*d) m * rootCount (4*d) n := by
  have : NeZero m := ⟨hm.ne'⟩
  have : NeZero n := ⟨hn.ne'⟩
  have : NeZero (m * n) := ⟨(Nat.mul_pos hm hn).ne'⟩
  rw [rootCount_four_eq d (m*n), rootCount_four_eq d m, rootCount_four_eq d n, ← Finset.card_product]
  let e := ZMod.chineseRemainder hcop
  refine Finset.card_bij (fun r _ => e r) ?_ ?_ ?_
  · intro r hr
    have hr0 : r ^ 2 + (d : ZMod (m * n)) = 0 := (Finset.mem_filter.mp hr).2
    have he := congrArg e hr0
    rw [map_add, map_pow, map_natCast, map_zero] at he
    rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter]
    exact ⟨⟨Finset.mem_univ _, by simpa using congrArg Prod.fst he⟩,
      ⟨Finset.mem_univ _, by simpa using congrArg Prod.snd he⟩⟩
  · intro r₁ _ r₂ _ heq; exact e.injective heq
  · intro p hp
    rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter] at hp
    refine ⟨e.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply p⟩
    apply e.injective
    rw [map_add, map_pow, map_natCast, map_zero, e.apply_symm_apply]
    exact Prod.ext (by simpa using hp.1.2) (by simpa using hp.2.2)


lemma rootCount_four_prime_pow_not_dvd {d p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hnpd : ¬ p ∣ d) (k : ℕ) (hk : 1 ≤ k) :
    rootCount (4*d) (p^k) = if jacobiSym (-(d:ℤ)) p = 1 then 2 else 0 := by
  have : Fact p.Prime := ⟨hp⟩
  -- Count roots of r² + d = 0 in ZMod (p^k) by induction on k ≥ 1
  have hcount : ∀ m : ℕ, 1 ≤ m →
      have : NeZero (p ^ m) := ⟨pow_ne_zero m hp.ne_zero⟩
      (Finset.univ.filter fun r : ZMod (p ^ m) => r ^ 2 + (d : ZMod (p ^ m)) = 0).card =
        if legendreSym p (-(d : ℤ)) = 1 then 2 else 0 := by
    intro m hm
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hm
    induction j with
    | zero =>
      dsimp only
      have hrew : ∀ (q : ℕ) [NeZero q], q = p →
          (Finset.univ.filter fun r : ZMod q => r ^ 2 + (d : ZMod q) = 0).card =
          (Finset.univ.filter fun r : ZMod p => r ^ 2 + (d : ZMod p) = 0).card := by
        rintro q _ rfl; rfl
      have : NeZero (p ^ (0 + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
      rw [hrew (p ^ (0 + 1)) (by simp)]
      have hdne : ((-(d : ℤ) : ℤ) : ZMod p) ≠ 0 := by
        intro h; apply hnpd
        push_cast at h
        have h0 : ((d : ℕ) : ZMod p) = 0 := by linear_combination -h
        exact (ZMod.natCast_eq_zero_iff d p).mp h0
      by_cases hleg : legendreSym p (-(d : ℤ)) = 1
      · rw [if_pos hleg]
        have hsq : IsSquare ((-(d : ℤ) : ℤ) : ZMod p) := (legendreSym.eq_one_iff p hdne).mp hleg
        obtain ⟨u, hu⟩ := hsq
        have hune : u ≠ 0 := by intro h; subst h; rw [mul_zero] at hu; exact hdne hu
        have hune_neg : u ≠ -u := by
          intro h
          have h2u : (2 : ZMod p) * u = 0 := by linear_combination h
          have h2ne : (2 : ZMod p) ≠ 0 := by
            intro h2; exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 p).mp h2))
          exact hune ((mul_eq_zero.mp h2u).resolve_left h2ne)
        have hset : (Finset.univ.filter fun r : ZMod p => r ^ 2 + (d : ZMod p) = 0) = {u, -u} := by
          ext r
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
          have hu2 : u ^ 2 = -(d : ZMod p) := by
            push_cast at hu; linear_combination -hu
          constructor
          · intro hr
            have hsq_eq : r ^ 2 = u ^ 2 := by linear_combination hr - hu2
            exact sq_eq_sq_iff_eq_or_eq_neg.mp hsq_eq
          · rintro (rfl | rfl) <;> linear_combination hu2
        rw [hset, Finset.card_pair hune_neg]
      · rw [if_neg hleg, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro r _ hr
        apply hleg
        rw [legendreSym.eq_one_iff p hdne]
        refine ⟨r, ?_⟩
        push_cast; linear_combination -hr
    | succ j ih =>
      have : NeZero (p ^ (j + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
      have : NeZero (p ^ (j + 2)) := ⟨pow_ne_zero _ hp.ne_zero⟩
      rw [← ih (by omega)]
      -- Hensel lifting bijection between roots mod p^(j+2) and roots mod p^(j+1)
      let proj : ZMod (p ^ (j + 2)) →+* ZMod (p ^ (j + 1)) :=
        ZMod.castHom (pow_dvd_pow p (by omega)) (ZMod (p ^ (j + 1)))
      have h2p : Nat.Coprime (2 : ℕ) p := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by
        intro h; exact hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h).symm)
      refine Finset.card_bij (fun r _ => proj r) ?_ ?_ ?_
      · intro r hr
        have hr0 : r ^ 2 + (d : ZMod (p ^ (j + 2))) = 0 := (Finset.mem_filter.mp hr).2
        have hp0 := congrArg proj hr0
        rw [map_add, map_pow, map_natCast, map_zero] at hp0
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp0⟩
      · intro r₁ hr₁ r₂ hr₂ hproj
        have h1 : r₁ ^ 2 + (d : ZMod (p ^ (j + 2))) = 0 := (Finset.mem_filter.mp hr₁).2
        have h2 : r₂ ^ 2 + (d : ZMod (p ^ (j + 2))) = 0 := (Finset.mem_filter.mp hr₂).2
        -- Write r₁.val and r₂.val: since proj r₁ = proj r₂, p^(j+1) ∣ (r₁.val - r₂.val) in ℤ
        have hdvd_diff : (p ^ (j + 1) : ℤ) ∣ (r₁.val : ℤ) - (r₂.val : ℤ) := by
          rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
          push_cast
          have h1' : (r₁.val : ZMod (p ^ (j + 1))) = proj r₁ := by
            rw [← map_natCast proj, ZMod.natCast_zmod_val]
          have h2' : (r₂.val : ZMod (p ^ (j + 1))) = proj r₂ := by
            rw [← map_natCast proj, ZMod.natCast_zmod_val]
          rw [h1', h2', hproj, sub_self]
        obtain ⟨t, ht⟩ := hdvd_diff
        have hdiff_sq : (p ^ (j + 2) : ℤ) ∣ (r₁.val : ℤ) ^ 2 - (r₂.val : ℤ) ^ 2 := by
          rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
          push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
          linear_combination h1 - h2
        have hfac : (r₁.val : ℤ) ^ 2 - (r₂.val : ℤ) ^ 2 =
            (p ^ (j + 1) : ℤ) * t * ((r₁.val : ℤ) + (r₂.val : ℤ)) := by
          linear_combination ((r₁.val : ℤ) + (r₂.val : ℤ)) * ht
        rw [hfac, pow_succ] at hdiff_sq
        have hp_dvd_prod : (p : ℤ) ∣ t * ((r₁.val : ℤ) + (r₂.val : ℤ)) := by
          obtain ⟨w, hw⟩ := hdiff_sq
          have hpne : ((p : ℤ) ^ (j + 1)) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
          refine ⟨w, mul_left_cancel₀ hpne ?_⟩
          linear_combination hw
        have hnp_sum : ¬ (p : ℤ) ∣ (r₁.val : ℤ) + (r₂.val : ℤ) := by
          intro hsum
          have hp_r2 : (p : ℤ) ∣ 2 * (r₂.val : ℤ) := by
            have hd2 : (p : ℤ) ∣ (r₁.val : ℤ) - (r₂.val : ℤ) :=
              dvd_trans (dvd_pow_self (p : ℤ) (by omega)) ⟨t, ht⟩
            have : 2 * (r₂.val : ℤ) = ((r₁.val : ℤ) + (r₂.val : ℤ)) - ((r₁.val : ℤ) - (r₂.val : ℤ)) := by ring
            rw [this]; exact dvd_sub hsum hd2
          have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
          have hp_r2' : (p : ℤ) ∣ (r₂.val : ℤ) := by
            rcases hpZ.dvd_mul.mp hp_r2 with h2 | hr2
            · exfalso; exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (by exact_mod_cast h2))
            · exact hr2
          have hp_d : (p : ℤ) ∣ (r₂.val : ℤ) ^ 2 + (d : ℤ) := by
            have h2' : (p ^ (j + 2) : ℤ) ∣ (r₂.val : ℤ) ^ 2 + (d : ℤ) := by
              rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [ZMod.natCast_zmod_val]; exact h2
            exact dvd_trans (dvd_pow_self (p : ℤ) (by omega)) h2'
          have hpd : (p : ℤ) ∣ (d : ℤ) := by
            have := dvd_sub hp_d (dvd_pow hp_r2' two_ne_zero)
            simpa using this
          exact hnpd (Int.natCast_dvd_natCast.mp hpd)
        have hpt : (p : ℤ) ∣ t :=
          ((Nat.prime_iff_prime_int.mp hp).dvd_mul.mp hp_dvd_prod).resolve_right hnp_sum
        have hdvd_full : ((p ^ (j + 2) : ℕ) : ℤ) ∣ (r₁.val : ℤ) - (r₂.val : ℤ) := by
          obtain ⟨t', rfl⟩ := hpt
          exact ⟨t', by push_cast; rw [ht, pow_succ]; ring⟩
        have h0 : (((r₁.val : ℤ) - (r₂.val : ℤ) : ℤ) : ZMod (p ^ (j + 2))) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd_full
        push_cast at h0; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at h0
        exact sub_eq_zero.mp h0
      · intro s hs
        have hs0 : s ^ 2 + (d : ZMod (p ^ (j + 1))) = 0 := (Finset.mem_filter.mp hs).2
        have hdvd_s : (p ^ (j + 1) : ℤ) ∣ (s.val : ℤ) ^ 2 + (d : ℤ) := by
          rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [ZMod.natCast_zmod_val]; exact hs0
        obtain ⟨q, hq⟩ := hdvd_s
        -- Solve 2 * s.val * t + q ≡ 0 (mod p)
        have hs_ne : (2 * (s.val : ZMod p)) ≠ 0 := by
          intro h0
          have h2ne : (2 : ZMod p) ≠ 0 := by
            intro h2; exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 p).mp h2))
          have hs_p : (s.val : ZMod p) = 0 := (mul_eq_zero.mp h0).resolve_left h2ne
          have hp_s : (p : ℤ) ∣ (s.val : ℤ) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp (by simpa using hs_p)
          have hp_sd : (p : ℤ) ∣ (s.val : ℤ) ^ 2 + (d : ℤ) :=
            dvd_trans (dvd_pow_self (p : ℤ) (by omega)) ⟨q, hq⟩
          have hp_d : (p : ℤ) ∣ (d : ℤ) := by
            have := dvd_sub hp_sd (dvd_pow hp_s two_ne_zero); simpa using this
          exact hnpd (Int.natCast_dvd_natCast.mp hp_d)
        let tZ : ZMod p := -((q : ZMod p)) * (2 * (s.val : ZMod p))⁻¹
        let rInt : ℤ := (s.val : ℤ) + (tZ.val : ℤ) * (p ^ (j + 1) : ℤ)
        refine ⟨(rInt : ZMod (p ^ (j + 2))), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · have hr_sq : ((p ^ (j + 2) : ℕ) : ℤ) ∣ rInt ^ 2 + (d : ℤ) := by
            have hlin : (p : ℤ) ∣ q + 2 * (s.val : ℤ) * (tZ.val : ℤ) := by
              rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
              push_cast; rw [ZMod.natCast_zmod_val]
              dsimp only [tZ]
              have : 2 * (s.val : ZMod p) * (-(q : ZMod p) * (2 * (s.val : ZMod p))⁻¹) = -(q : ZMod p) := by
                rw [mul_comm (-(q : ZMod p)), ← mul_assoc, mul_inv_cancel₀ hs_ne, one_mul]
              linear_combination this
            obtain ⟨u, hu⟩ := hlin
            refine ⟨u + (tZ.val : ℤ) ^ 2 * (p ^ j : ℤ), ?_⟩
            dsimp only [rInt]
            have hp2eq : (p ^ (j + 2) : ℤ) = (p ^ (j + 1) : ℤ) * (p : ℤ) := by rw [pow_succ]
            have hp2eq2 : (p ^ (j + 1) : ℤ) ^ 2 = (p ^ (j + 2) : ℤ) * (p ^ j : ℤ) := by
              rw [← pow_mul, ← pow_add]; congr 1; omega
            push_cast
            linear_combination hq + (p ^ (j + 1) : ℤ) * hu + (tZ.val : ℤ) ^ 2 * hp2eq2 - u * hp2eq
          have h0 : ((rInt ^ 2 + (d : ℤ) : ℤ) : ZMod (p ^ (j + 2))) = 0 :=
            (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hr_sq
          push_cast at h0; exact h0
        · rw [map_intCast]
          dsimp only [rInt]
          push_cast
          rw [ZMod.natCast_zmod_val, ← Nat.cast_pow, ZMod.natCast_self, mul_zero, add_zero]
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  rw [rootCount_four_eq, hcount k hk, jacobiSym.legendreSym.to_jacobiSym]

lemma rootCount_four_prime_pow_dvd {d p : ℕ} (hd : d % 4 = 1) (hd_sf : Squarefree d)
    (hp : p.Prime) (hpd : p ∣ 4*d) (k : ℕ) (hk : 1 ≤ k) :
    rootCount (4*d) (p^k) = if k = 1 then 1 else 0 := by
  by_cases hp2 : p = 2
  · subst p
    have : NeZero (2 ^ k) := ⟨pow_ne_zero _ (by decide)⟩
    by_cases hk1 : k = 1
    · rw [hk1, pow_one, if_pos rfl, rootCount_four_eq]
      have hd' : (d : ZMod 2) = 1 := by
        rw [← Nat.cast_one (R := ZMod 2), ZMod.natCast_eq_natCast_iff']
        omega
      rw [hd']
      decide
    · rw [rootCount_four_eq, if_neg hk1, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro r _ hr
      have hpk : 2 ^ k ∣ r.val ^ 2 + d := by
        rw [← ZMod.natCast_eq_zero_iff]
        push_cast
        rw [ZMod.natCast_zmod_val]
        exact hr
      have h4 : 4 ∣ r.val ^ 2 + d := dvd_trans (pow_dvd_pow 2 (show 2 ≤ k by omega)) hpk
      have hsq : r.val ^ 2 % 4 = (r.val % 4) ^ 2 % 4 := Nat.pow_mod _ _ _
      have hm : r.val % 4 = 0 ∨ r.val % 4 = 1 ∨ r.val % 4 = 2 ∨ r.val % 4 = 3 := by omega
      rcases hm with he | he | he | he <;> rw [he] at hsq <;> norm_num at hsq <;> omega
  have hpd' : p ∣ d := by
    refine (hp.dvd_mul.mp hpd).resolve_left (fun hp4 => hp2 ?_)
    exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
      (hp.dvd_of_dvd_pow (show p ∣ 2^2 from hp4))
  by_cases hk1 : k = 1
  · subst hk1
    have : NeZero p := ⟨hp.ne_zero⟩
    rw [pow_one, rootCount_four_eq]
    simp only [↓reduceIte]
    have : Fact p.Prime := ⟨hp⟩
    have hset : (Finset.univ.filter fun r : ZMod p => r ^ 2 + (d : ZMod p) = 0) = {0} := by
      ext r
      have hd0 : (d : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff d p).mpr hpd'
      simp [hd0]
    rw [hset, Finset.card_singleton]
  · have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
    rw [rootCount_four_eq]
    rw [if_neg hk1, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro r _ hr
    have hpk : p ^ k ∣ r.val ^ 2 + d := by
      rw [← ZMod.natCast_eq_zero_iff]; push_cast; rw [ZMod.natCast_zmod_val]; exact hr
    have hp2_dvd : p ^ 2 ∣ r.val ^ 2 + d := dvd_trans (pow_dvd_pow p (by omega)) hpk
    have hp_dvd : p ∣ r.val ^ 2 := by
      have h1 : p ∣ r.val ^ 2 + d := dvd_trans (dvd_pow_self p two_ne_zero) hp2_dvd
      have h2 := Nat.dvd_sub h1 hpd'
      simpa using h2
    have hpr : p ∣ r.val := hp.dvd_of_dvd_pow hp_dvd
    have hp2_r2 : p ^ 2 ∣ r.val ^ 2 := pow_dvd_pow_of_dvd hpr 2
    have hp2_d : p ^ 2 ∣ d := by
      have h2 := Nat.dvd_sub hp2_dvd hp2_r2
      simpa using h2
    exact hp.not_isUnit (hd_sf p (by simpa [sq] using hp2_d))

lemma rootCount_prime_pow_not_dvd {d p : ℕ} (hd : d % 8 = 3) (hp : p.Prime) (hp2 : p ≠ 2)
    (hnpd : ¬ p ∣ d) (k : ℕ) (hk : 1 ≤ k) :
    rootCount d (p ^ k) = if jacobiSym (p : ℤ) d = 1 then 2 else 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have hodd_p : Odd p := hp.odd_of_ne_two hp2
  have hodd_d : Odd d := ⟨d / 2, by omega⟩
  have hrec : legendreSym p (-(d : ℤ)) = jacobiSym (p : ℤ) d := by
    rw [jacobiSym.legendreSym.to_jacobiSym, show -(d : ℤ) = (-1 : ℤ) * (d : ℤ) by ring,
      jacobiSym.mul_left, jacobiSym.at_neg_one hodd_p]
    have hpm : p % 4 = 1 ∨ p % 4 = 3 := by obtain ⟨m, rfl⟩ := hodd_p; omega
    rcases hpm with hp1 | hp3
    · have h1 : ZMod.χ₄ (p : ZMod 4) = 1 := by
        rw [ZMod.χ₄_nat_eq_if_mod_four]; simp [show p % 2 = 1 by omega, hp1]
      rw [h1, one_mul, jacobiSym.quadratic_reciprocity_one_mod_four hp1 hodd_d]
    · have h1 : ZMod.χ₄ (p : ZMod 4) = -1 := by
        rw [ZMod.χ₄_nat_eq_if_mod_four]; simp [show p % 2 = 1 by omega, hp3]
      rw [h1, jacobiSym.quadratic_reciprocity_three_mod_four (show d % 4 = 3 by omega) hp3]
      ring
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  rw [rootCount_odd_eq d (p ^ k) (by omega) (Odd.pow hodd_p),
      ← rootCount_four_eq, rootCount_four_prime_pow_not_dvd hp hp2 hnpd k hk,
      ← jacobiSym.legendreSym.to_jacobiSym, hrec]

lemma rootCount_prime_pow_dvd {d p : ℕ} (hd : d % 8 = 3) (hd_sf : Squarefree d)
    (hp : p.Prime) (hpd : p ∣ d) (k : ℕ) (hk : 1 ≤ k) :
    rootCount d (p ^ k) = if k = 1 then 1 else 0 := by
  have hp2 : p ≠ 2 := by intro h; subst h; obtain ⟨m, hm⟩ := hpd; omega
  have hodd_p : Odd p := hp.odd_of_ne_two hp2
  by_cases hk1 : k = 1
  · subst hk1
    have : NeZero p := ⟨hp.ne_zero⟩
    rw [pow_one, rootCount_odd_eq d p (by omega) hodd_p]
    simp only [↓reduceIte]
    haveI : Fact p.Prime := ⟨hp⟩
    have hset : (Finset.univ.filter fun r : ZMod p => r ^ 2 + (d : ZMod p) = 0) = {0} := by
      ext r
      have hd0 : (d : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff d p).mpr hpd
      simp [hd0]
    rw [hset, Finset.card_singleton]
  · have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
    rw [rootCount_odd_eq d (p ^ k) (by omega) (Odd.pow hodd_p)]
    rw [if_neg hk1, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro r _ hr
    have hpk : p ^ k ∣ r.val ^ 2 + d := by
      rw [← ZMod.natCast_eq_zero_iff]; push_cast; rw [ZMod.natCast_zmod_val]; exact hr
    have hp2_dvd : p ^ 2 ∣ r.val ^ 2 + d := dvd_trans (pow_dvd_pow p (by omega)) hpk
    have hp_dvd : p ∣ r.val ^ 2 := by
      have h1 : p ∣ r.val ^ 2 + d := dvd_trans (dvd_pow_self p two_ne_zero) hp2_dvd
      have h2 := Nat.dvd_sub h1 hpd
      simpa using h2
    have hpr : p ∣ r.val := hp.dvd_of_dvd_pow hp_dvd
    have hp2_r2 : p ^ 2 ∣ r.val ^ 2 := pow_dvd_pow_of_dvd hpr 2
    have hp2_d : p ^ 2 ∣ d := by
      have h2 := Nat.dvd_sub hp2_dvd hp2_r2
      simpa using h2
    exact hp.not_isUnit (hd_sf p (by simpa [sq] using hp2_d))

/-- For all `n ≥ 1`, `(1 * χ_d)(n) = ∑_{m² ∣ n} rootCount d (n / m²)`. -/
lemma conv_eq_sum_sq_div_rootCount {d : ℕ} (hd_sf : Squarefree d) (hd : d % 8 = 3)
    (n : ℕ) (hn : 1 ≤ n) :
    (∑ k ∈ n.divisors, (jacobiSym (k : ℤ) d : ℝ)) =
      ∑ m ∈ n.divisors.filter (fun m => m ^ 2 ∣ n), (rootCount d (n / m ^ 2) : ℝ) := by
  -- Define both sides as ArithmeticFunctions and verify multiplicativity + prime power equality!
  let f : ArithmeticFunction ℝ := ⟨fun k => if k = 0 then 0 else
    ∑ j ∈ k.divisors, (jacobiSym (j : ℤ) d : ℝ), by simp⟩
  let g : ArithmeticFunction ℝ := ⟨fun k => if k = 0 then 0 else
    ∑ m ∈ k.divisors.filter (fun m => m ^ 2 ∣ k), (rootCount d (k / m ^ 2) : ℝ), by simp⟩
  have h1 : f n = ∑ k ∈ n.divisors, (jacobiSym (k : ℤ) d : ℝ) := by simp [f, show n ≠ 0 by omega]
  have h2 : g n = ∑ m ∈ n.divisors.filter (fun m => m ^ 2 ∣ n), (rootCount d (n / m ^ 2) : ℝ) := by
    simp [g, show n ≠ 0 by omega]
  rw [← h1, ← h2]
  have hf_mult : f.IsMultiplicative := by
    refine ⟨by simp [f, jacobiSym.one_left], fun {a b} hcop => ?_⟩
    by_cases ha : a = 0
    · subst ha; simp [f]
    · by_cases hb : b = 0
      · subst hb; simp [f]
      · simp only [f, ArithmeticFunction.coe_mk, mul_ne_zero ha hb, ha, hb, ↓reduceIte]
        have hdiv_eq : (a * b).divisors = (a.divisors ×ˢ b.divisors).image fun p => p.1 * p.2 := by
          ext m
          simp only [Nat.mem_divisors, Finset.mem_image, Finset.mem_product, Prod.exists]
          constructor
          · intro ⟨hm, _⟩
            refine ⟨Nat.gcd m a, Nat.gcd m b, ⟨⟨Nat.gcd_dvd_right m a, ha⟩, ⟨Nat.gcd_dvd_right m b, hb⟩⟩, ?_⟩
            have hmul : Nat.gcd m a * Nat.gcd m b = Nat.gcd m (a * b) := (hcop.gcd_mul m).symm
            rw [hmul, Nat.gcd_eq_left hm]
          · rintro ⟨m₁, m₂, ⟨⟨h1, _⟩, ⟨h2, _⟩⟩, rfl⟩
            exact ⟨mul_dvd_mul h1 h2, mul_ne_zero ha hb⟩
        have hinj : Set.InjOn (fun p : ℕ × ℕ => p.1 * p.2)
            ((a.divisors ×ˢ b.divisors : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
          intro p₁ hp₁ p₂ hp₂ heq
          rw [Finset.mem_coe, Finset.mem_product] at hp₁ hp₂
          have h1a := (Nat.mem_divisors.mp hp₁.1).1
          have h1b := (Nat.mem_divisors.mp hp₁.2).1
          have h2a := (Nat.mem_divisors.mp hp₂.1).1
          have h2b := (Nat.mem_divisors.mp hp₂.2).1
          have hd1 : p₁.1 ∣ p₂.1 := ((hcop.coprime_dvd_left h1a).coprime_dvd_right h2b).dvd_of_dvd_mul_right ⟨p₁.2, heq.symm⟩
          have hd2 : p₂.1 ∣ p₁.1 := ((hcop.coprime_dvd_left h2a).coprime_dvd_right h1b).dvd_of_dvd_mul_right ⟨p₂.2, heq⟩
          have heq1 : p₁.1 = p₂.1 := Nat.dvd_antisymm hd1 hd2
          have hp1pos : 0 < p₁.1 := Nat.pos_of_dvd_of_pos h1a (Nat.pos_of_ne_zero ha)
          have heq2 : p₁.2 = p₂.2 := mul_left_cancel₀ hp1pos.ne' (by dsimp only at heq; rw [← heq1] at heq; exact heq)
          exact Prod.ext heq1 heq2
        rw [hdiv_eq, Finset.sum_image hinj, Finset.sum_product]
        have : ∑ x ∈ a.divisors, ∑ y ∈ b.divisors, (jacobiSym ((x * y : ℕ) : ℤ) d : ℝ) =
            ∑ x ∈ a.divisors, (jacobiSym (x : ℤ) d : ℝ) * ∑ y ∈ b.divisors, (jacobiSym (y : ℤ) d : ℝ) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => by rw [Nat.cast_mul, jacobiSym.mul_left]; push_cast; rfl
        rw [this, ← Finset.sum_mul]
  have hg_mult : g.IsMultiplicative := by
    refine ⟨?_, fun {a b} hcop => ?_⟩
    · simp only [g, ArithmeticFunction.coe_mk, one_ne_zero, ↓reduceIte, Nat.divisors_one]
      rw [show (({1} : Finset ℕ).filter fun m => m ^ 2 ∣ 1) = {1} by decide,
        Finset.sum_singleton, one_pow, Nat.div_one, rootCount_one d (by omega), Nat.cast_one]
    by_cases ha : a = 0
    · subst ha; simp [g]
    · by_cases hb : b = 0
      · subst hb; simp [g]
      · simp only [g, ArithmeticFunction.coe_mk, mul_ne_zero ha hb, ha, hb, ↓reduceIte]
        have hbij : ((a * b).divisors.filter fun m => m ^ 2 ∣ a * b) =
            ((a.divisors.filter fun m₁ => m₁ ^ 2 ∣ a) ×ˢ (b.divisors.filter fun m₂ => m₂ ^ 2 ∣ b)).image
              fun p => p.1 * p.2 := by
          ext m
          simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_image, Finset.mem_product, Prod.exists]
          constructor
          · intro ⟨⟨hmd, _⟩, hm2⟩
            set m₁ := Nat.gcd m a
            set m₂ := Nat.gcd m b
            have hm12 : m₁ * m₂ = m := by rw [← hcop.gcd_mul m, Nat.gcd_eq_left hmd]
            have hm₁a : m₁ ∣ a := Nat.gcd_dvd_right m a
            have hm₂b : m₂ ∣ b := Nat.gcd_dvd_right m b
            rw [← hm12] at hm2
            have hm₁2 : m₁ ^ 2 ∣ a := (hcop.coprime_dvd_left hm₁a |>.pow_left 2).dvd_of_dvd_mul_right
              (dvd_trans ⟨m₂ ^ 2, by ring⟩ hm2)
            have hm₂2 : m₂ ^ 2 ∣ b := (hcop.symm.coprime_dvd_left hm₂b |>.pow_left 2).dvd_of_dvd_mul_left
              (dvd_trans ⟨m₁ ^ 2, by ring⟩ hm2)
            exact ⟨m₁, m₂, ⟨⟨⟨hm₁a, ha⟩, hm₁2⟩, ⟨⟨hm₂b, hb⟩, hm₂2⟩⟩, hm12⟩
          · rintro ⟨m₁, m₂, ⟨⟨⟨hm₁a, _⟩, hm₁2⟩, ⟨⟨hm₂b, _⟩, hm₂2⟩⟩, rfl⟩
            exact ⟨⟨mul_dvd_mul hm₁a hm₂b, mul_ne_zero ha hb⟩,
              by rw [mul_pow]; exact mul_dvd_mul hm₁2 hm₂2⟩
        have hinj : Set.InjOn (fun p : ℕ × ℕ => p.1 * p.2)
            (((a.divisors.filter fun m₁ => m₁ ^ 2 ∣ a) ×ˢ (b.divisors.filter fun m₂ => m₂ ^ 2 ∣ b) : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
          intro p₁ hp₁ p₂ hp₂ heq
          rw [Finset.mem_coe, Finset.mem_product, Finset.mem_filter, Finset.mem_filter] at hp₁ hp₂
          have h1a := (Nat.mem_divisors.mp hp₁.1.1).1
          have h1b := (Nat.mem_divisors.mp hp₁.2.1).1
          have h2a := (Nat.mem_divisors.mp hp₂.1.1).1
          have h2b := (Nat.mem_divisors.mp hp₂.2.1).1
          have hcop12 : Nat.Coprime p₁.1 p₂.2 := (hcop.coprime_dvd_left h1a).coprime_dvd_right h2b
          have hcop21 : Nat.Coprime p₂.1 p₁.2 := (hcop.coprime_dvd_left h2a).coprime_dvd_right h1b
          have hd1 : p₁.1 ∣ p₂.1 := hcop12.dvd_of_dvd_mul_right ⟨p₁.2, heq.symm⟩
          have hd2 : p₂.1 ∣ p₁.1 := hcop21.dvd_of_dvd_mul_right ⟨p₂.2, heq⟩
          have heq1 : p₁.1 = p₂.1 := Nat.dvd_antisymm hd1 hd2
          have hp1pos : 0 < p₁.1 := Nat.pos_of_dvd_of_pos h1a (Nat.pos_of_ne_zero ha)
          have heq2 : p₁.2 = p₂.2 := mul_left_cancel₀ hp1pos.ne' (by dsimp only at heq; rw [← heq1] at heq; exact heq)
          exact Prod.ext heq1 heq2
        rw [hbij, Finset.sum_image hinj, Finset.sum_product]
        have hterm : ∀ m₁ ∈ a.divisors.filter (fun m => m ^ 2 ∣ a),
            ∀ m₂ ∈ b.divisors.filter (fun m => m ^ 2 ∣ b),
              (rootCount d (a * b / (m₁ * m₂) ^ 2) : ℝ) =
                (rootCount d (a / m₁ ^ 2) : ℝ) * (rootCount d (b / m₂ ^ 2) : ℝ) := by
          intro m₁ hm₁ m₂ hm₂
          obtain ⟨h1d, h12⟩ := Finset.mem_filter.mp hm₁
          obtain ⟨h2d, h22⟩ := Finset.mem_filter.mp hm₂
          obtain ⟨a', ha'⟩ := h12
          obtain ⟨b', hb'⟩ := h22
          have hm1pos : 0 < m₁ ^ 2 := pow_pos (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp h1d).1 (Nat.pos_of_ne_zero ha)) 2
          have hm2pos : 0 < m₂ ^ 2 := pow_pos (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp h2d).1 (Nat.pos_of_ne_zero hb)) 2
          have ha'pos : 0 < a' := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at ha'; exact ha ha'
          have hb'pos : 0 < b' := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hb'; exact hb hb'
          have hdiv1 : a / m₁ ^ 2 = a' := by rw [ha', Nat.mul_div_cancel_left _ hm1pos]
          have hdiv2 : b / m₂ ^ 2 = b' := by rw [hb', Nat.mul_div_cancel_left _ hm2pos]
          have hdiv12 : a * b / (m₁ * m₂) ^ 2 = a' * b' := by
            rw [ha', hb', mul_pow, show m₁ ^ 2 * a' * (m₂ ^ 2 * b') = (m₁ ^ 2 * m₂ ^ 2) * (a' * b') by ring,
              Nat.mul_div_cancel_left _ (Nat.mul_pos hm1pos hm2pos)]
          have hcop' : Nat.Coprime a' b' :=
            (hcop.coprime_dvd_left ⟨m₁ ^ 2, by rw [ha', mul_comm]⟩).coprime_dvd_right ⟨m₂ ^ 2, by rw [hb', mul_comm]⟩
          rw [hdiv1, hdiv2, hdiv12, rootCount_mul d a' b' hd hcop' ha'pos hb'pos, Nat.cast_mul]
        rw [Finset.sum_congr rfl fun m₁ hm₁ => Finset.sum_congr rfl fun m₂ hm₂ => hterm m₁ hm₁ m₂ hm₂]
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  -- Compare multiplicative functions f and g on prime powers p^k!
  have hpp : ∀ p k : ℕ, p.Prime → f (p ^ k) = g (p ^ k) := by
    intro p k hp
    have hpk0 : p ^ k ≠ 0 := pow_ne_zero k hp.ne_zero
    simp only [f, g, ArithmeticFunction.coe_mk, hpk0, ↓reduceIte]
    have hdiv_pk : (p ^ k).divisors = (Finset.range (k + 1)).image (p ^ ·) := by
      rw [Nat.divisors_prime_pow hp, Finset.map_eq_image]; rfl
    have hflhs : ∑ j ∈ (p ^ k).divisors, (jacobiSym (j : ℤ) d : ℝ) =
        ∑ i ∈ Finset.range (k + 1), (jacobiSym (p : ℤ) d : ℝ) ^ i := by
      rw [hdiv_pk, Finset.sum_image (fun a _ b _ h => Nat.pow_right_injective hp.two_le h)]
      refine Finset.sum_congr rfl fun i _ => by rw [Nat.cast_pow, jacobiSym.pow_left]; push_cast; rfl
    have hgrhs : ∑ m ∈ (p ^ k).divisors.filter (fun m => m ^ 2 ∣ p ^ k), (rootCount d (p ^ k / m ^ 2) : ℝ) =
        ∑ j ∈ Finset.range (k / 2 + 1), (rootCount d (p ^ (k - 2 * j)) : ℝ) := by
      have hfilt : (p ^ k).divisors.filter (fun m => m ^ 2 ∣ p ^ k) =
          (Finset.range (k / 2 + 1)).image (p ^ ·) := by
        ext m
        simp only [Finset.mem_filter, hdiv_pk, Finset.mem_image, Finset.mem_range]
        constructor
        · rintro ⟨⟨j, hj, rfl⟩, h2⟩
          rw [← pow_mul, Nat.pow_dvd_pow_iff_le_right hp.one_lt] at h2
          exact ⟨j, by omega, rfl⟩
        · rintro ⟨j, hj, rfl⟩
          exact ⟨⟨j, by omega, rfl⟩, by rw [← pow_mul]; exact pow_dvd_pow p (by omega)⟩
      rw [hfilt, Finset.sum_image (fun a _ b _ h => Nat.pow_right_injective hp.two_le h)]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      rw [← pow_mul, Nat.pow_div (by omega) hp.pos, mul_comm j 2]
    rw [hflhs, hgrhs]
    by_cases hp2 : p = 2
    · subst hp2
      have hj2 : jacobiSym (2 : ℤ) d = -1 := by
        rw [jacobiSym.at_two (Nat.odd_iff.mpr (by omega)), ZMod.χ₈_nat_eq_if_mod_eight]
        simp [show d % 2 = 1 by omega, hd]
      simp only [Nat.cast_ofNat, hj2]
      have hlhs_val : ∑ i ∈ Finset.range (k + 1), ((-1 : ℤ) : ℝ) ^ i = if Even k then 1 else 0 := by
        clear hdiv_pk hflhs hgrhs hpk0
        induction k with
        | zero => simp
        | succ k ih =>
          rw [Finset.sum_range_succ, ih]
          rcases Nat.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩
          · have hev : Even (r + r) := ⟨r, rfl⟩
            have hnev : ¬ Even (r + r + 1) := by intro ⟨t, ht⟩; omega
            have hpow : (-1 : ℝ) ^ (r + r + 1) = -1 := by rw [pow_succ, show r + r = 2 * r by omega, pow_mul]; norm_num
            simp [hev, hnev, hpow]
          · have hnev : ¬ Even (2 * r + 1) := by intro ⟨t, ht⟩; omega
            have hev : Even (2 * r + 1 + 1) := ⟨r + 1, by omega⟩
            have hpow : (-1 : ℝ) ^ (2 * r + 1 + 1) = 1 := by rw [show 2 * r + 1 + 1 = 2 * (r + 1) by omega, pow_mul]; norm_num
            simp [hev, hnev, hpow]
      rw [hlhs_val]
      rcases Nat.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · have hev : Even (r + r) := ⟨r, rfl⟩
        rw [if_pos hev, show (r + r) / 2 = r by omega, Finset.sum_eq_single r]
        · rw [show r + r - 2 * r = 0 by omega, pow_zero, rootCount_one d (by omega)]; simp
        · intro j hj hne
          rw [Finset.mem_range] at hj
          have hpos : 0 < r + r - 2 * j := by omega
          have h2dvd : 2 ∣ 2 ^ (r + r - 2 * j) := dvd_pow_self 2 (by omega)
          rw [rootCount_even_eq_zero d _ hd h2dvd (pow_pos (by omega) _)]; simp
        · intro h; exfalso; exact h (Finset.mem_range.mpr (by omega))
      · have hnev : ¬ Even (2 * r + 1) := by intro ⟨t, ht⟩; omega
        rw [if_neg hnev]
        refine (Finset.sum_eq_zero fun j hj => ?_).symm
        rw [Finset.mem_range] at hj
        have hpos : 0 < 2 * r + 1 - 2 * j := by omega
        have h2dvd : 2 ∣ 2 ^ (2 * r + 1 - 2 * j) := dvd_pow_self 2 (by omega)
        rw [rootCount_even_eq_zero d _ hd h2dvd (pow_pos (by omega) _)]; simp
    · by_cases hpd : p ∣ d
      · have hj0 : jacobiSym (p : ℤ) d = 0 := by
          have : NeZero d := ⟨by omega⟩
          rw [jacobiSym.eq_zero_iff_not_coprime, Int.gcd_natCast_natCast]
          intro hcop
          have := Nat.dvd_gcd (dvd_refl p) hpd
          rw [hcop] at this; exact hp.not_dvd_one this
        rw [hj0, Int.cast_zero]
        have hlhs1 : ∑ i ∈ Finset.range (k + 1), (0 : ℝ) ^ i = 1 := by
          rw [Finset.sum_eq_single 0] <;> simp (config := { contextual := true }) [zero_pow]
        rw [hlhs1]
        rw [Finset.sum_eq_single (k / 2)]
        · rcases Nat.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩
          · rw [show (r + r) / 2 = r by omega, show r + r - 2 * r = 0 by omega, pow_zero,
              rootCount_one d (by omega)]; simp
          · rw [show (2 * r + 1) / 2 = r by omega, show 2 * r + 1 - 2 * r = 1 by omega,
              rootCount_prime_pow_dvd hd hd_sf hp hpd 1 le_rfl]; simp
        · intro j hj hne
          rw [Finset.mem_range] at hj
          have hge2 : 2 ≤ k - 2 * j := by omega
          rw [rootCount_prime_pow_dvd hd hd_sf hp hpd _ (by omega), if_neg (by omega)]; simp
        · intro h; exfalso; exact h (Finset.mem_range.mpr (by omega))
      · have hne0 : jacobiSym (p : ℤ) d ≠ 0 := by
          apply jacobiSym.ne_zero
          rw [Int.gcd_natCast_natCast]; exact hp.coprime_iff_not_dvd.mpr hpd
        rcases jacobiSym.trichotomy (p : ℤ) d with h0 | h1 | hm1
        · exact absurd h0 hne0
        · rw [h1, Int.cast_one]
          simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
          rcases Nat.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩
          · rw [show (r + r) / 2 = r by omega, Finset.sum_range_succ, show r + r - 2 * r = 0 by omega,
              pow_zero, rootCount_one d (by omega)]
            have hrest : ∑ j ∈ Finset.range r, (rootCount d (p ^ (r + r - 2 * j)) : ℝ) = 2 * (r : ℝ) := by
              have : ∀ j ∈ Finset.range r, (rootCount d (p ^ (r + r - 2 * j)) : ℝ) = 2 := by
                intro j hj; rw [Finset.mem_range] at hj
                rw [rootCount_prime_pow_not_dvd hd hp hp2 hpd _ (by omega), if_pos h1]; simp
              rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
            rw [hrest]; push_cast; ring
          · rw [show (2 * r + 1) / 2 = r by omega]
            have hall : ∀ j ∈ Finset.range (r + 1), (rootCount d (p ^ (2 * r + 1 - 2 * j)) : ℝ) = 2 := by
              intro j hj; rw [Finset.mem_range] at hj
              rw [rootCount_prime_pow_not_dvd hd hp hp2 hpd _ (by omega), if_pos h1]; simp
            rw [Finset.sum_congr rfl hall, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
        · rw [hm1]
          have hlhs_val : ∑ i ∈ Finset.range (k + 1), ((-1 : ℤ) : ℝ) ^ i = if Even k then 1 else 0 := by
            clear hdiv_pk hflhs hgrhs hpk0
            induction k with
            | zero => simp
            | succ k ih =>
              rw [Finset.sum_range_succ, ih]
              rcases Nat.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩
              · have hev : Even (r + r) := ⟨r, rfl⟩
                have hnev : ¬ Even (r + r + 1) := by intro ⟨t, ht⟩; omega
                have hpow : (-1 : ℝ) ^ (r + r + 1) = -1 := by rw [pow_succ, show r + r = 2 * r by omega, pow_mul]; norm_num
                simp [hev, hnev, hpow]
              · have hnev : ¬ Even (2 * r + 1) := by intro ⟨t, ht⟩; omega
                have hev : Even (2 * r + 1 + 1) := ⟨r + 1, by omega⟩
                have hpow : (-1 : ℝ) ^ (2 * r + 1 + 1) = 1 := by rw [show 2 * r + 1 + 1 = 2 * (r + 1) by omega, pow_mul]; norm_num
                simp [hev, hnev, hpow]
          rw [hlhs_val]
          rcases Nat.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩
          · have hev : Even (r + r) := ⟨r, rfl⟩
            rw [if_pos hev, show (r + r) / 2 = r by omega, Finset.sum_eq_single r]
            · rw [show r + r - 2 * r = 0 by omega, pow_zero, rootCount_one d (by omega)]; simp
            · intro j hj hne
              rw [Finset.mem_range] at hj
              rw [rootCount_prime_pow_not_dvd hd hp hp2 hpd _ (by omega), if_neg (by omega)]; simp
            · intro h; exfalso; exact h (Finset.mem_range.mpr (by omega))
          · have hnev : ¬ Even (2 * r + 1) := by intro ⟨t, ht⟩; omega
            rw [if_neg hnev]
            refine (Finset.sum_eq_zero fun j hj => ?_).symm
            rw [Finset.mem_range] at hj
            rw [rootCount_prime_pow_not_dvd hd hp hp2 hpd _ (by omega), if_neg (by omega)]; simp
  rw [hf_mult.multiplicative_factorization f (by omega), hg_mult.multiplicative_factorization g (by omega)]
  exact Finset.prod_congr rfl fun p hp => hpp p (n.factorization p) (Nat.prime_of_mem_primeFactors (by simpa using hp))

/-- Every root `b ∈ [0, 2n)` of `4n ∣ b² + d` injects into primitive representations of `n` by reduced forms,
hence `∑_{m² ∣ n} rootCount d (n / m²) ≤ ∑_{g ∈ reducedForms d} (repForm g n).card`. -/
lemma sum_sq_div_rootCount_le_repForm {d : ℕ} (hd : 0 < d) (n : ℕ) (hn : 1 ≤ n) :
    (∑ m ∈ n.divisors.filter (fun m => m ^ 2 ∣ n), rootCount d (n / m ^ 2)) ≤
      ∑ g ∈ reducedForms d, (repForm g n).card := by
  classical
  -- Step 1: For any n' ≥ 1, rootCount d n' ≤ ∑ g ∈ reducedForms d, #(primitive reps of n' by g)
  have hprim : ∀ n' : ℕ, 1 ≤ n' →
      rootCount d n' ≤ ∑ g ∈ reducedForms d,
        ((repForm g n').filter fun p => Int.gcd p.1 p.2 = 1).card := by
    intro n' hn'
    let roots := (Finset.range (2 * n')).filter fun b => 4 * n' ∣ b ^ 2 + d
    -- For each b ∈ roots, form f_b = ⟨n', b, (b² + d)/(4n')⟩ and reduce to g_b ∈ reducedForms d via M_b ∈ SL₂(ℤ)
    have hred : ∀ b (hb : b ∈ roots), ∃ (g : BQF d) (M : Matrix (Fin 2) (Fin 2) ℤ),
        g ∈ reducedForms d ∧ M.det = 1 ∧
        ∀ x y : ℤ, (⟨(n' : ℤ), (b : ℤ), (((b ^ 2 + d) / (4 * n') : ℕ) : ℤ),
          by exact_mod_cast hn',
          by
            have h4n := (Finset.mem_filter.mp hb).2
            have hpos : 0 < (b ^ 2 + d) / (4 * n') := Nat.div_pos (Nat.le_of_dvd (by omega) h4n) (by omega)
            exact_mod_cast hpos,
          by
            have h4n := (Finset.mem_filter.mp hb).2
            have hmul : 4 * n' * ((b ^ 2 + d) / (4 * n')) = b ^ 2 + d := Nat.mul_div_cancel' h4n
            have hZ : (4 * (n' : ℤ)) * (((b ^ 2 + d) / (4 * n') : ℕ) : ℤ) = (b : ℤ) ^ 2 + (d : ℤ) := by
              exact_mod_cast hmul
            linarith⟩ : BQF d).eval (M 0 0 * x + M 0 1 * y) (M 1 0 * x + M 1 1 * y) = g.eval x y := by
      intro b hb
      have h4n := (Finset.mem_filter.mp hb).2
      let fb : BQF d := ⟨(n' : ℤ), (b : ℤ), (((b ^ 2 + d) / (4 * n') : ℕ) : ℤ),
        by exact_mod_cast hn',
        by
          have hpos : 0 < (b ^ 2 + d) / (4 * n') := Nat.div_pos (Nat.le_of_dvd (by omega) h4n) (by omega)
          exact_mod_cast hpos,
        by
          have hmul : 4 * n' * ((b ^ 2 + d) / (4 * n')) = b ^ 2 + d := Nat.mul_div_cancel' h4n
          have hZ : (4 * (n' : ℤ)) * (((b ^ 2 + d) / (4 * n') : ℕ) : ℤ) = (b : ℤ) ^ 2 + (d : ℤ) := by
            exact_mod_cast hmul
          linarith⟩
      obtain ⟨g, hgr, hstep⟩ := exists_reduced_stepEquiv hd fb
      obtain ⟨M, hMdet, hMe⟩ := hstep.toSL2
      exact ⟨g, M, (mem_reducedForms_iff hd g).mpr hgr, hMdet, hMe⟩
    choose g_b M_b hg_mem hM_det hM_eq using hred
    -- Map b ∈ roots to ⟨g_b b, (M_b⁻¹) * (1, 0)⟩ = ⟨g_b b, (M 1 1, -M 1 0)⟩
    let Φ : (b : {x // x ∈ roots}) → (g : BQF d) × (ℤ × ℤ) := fun b =>
      ⟨g_b b.1 b.2, (M_b b.1 b.2 1 1, -(M_b b.1 b.2 1 0))⟩
    let Target := (reducedForms d).sigma fun g => (repForm g n').filter fun p => Int.gcd p.1 p.2 = 1
    have hTarget_card : Target.card = ∑ g ∈ reducedForms d, ((repForm g n').filter fun p => Int.gcd p.1 p.2 = 1).card :=
      Finset.card_sigma _ _
    rw [← hTarget_card, rootCount]
    calc roots.card = roots.attach.card := (Finset.card_attach).symm
      _ ≤ Target.card := by
        refine Finset.card_le_card_of_injOn Φ ?_ ?_
        · intro b _
          rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter]
          refine ⟨hg_mem b.1 b.2, ?_, ?_⟩
          · rw [mem_repForm_iff hd ((mem_reducedForms_iff hd _).mp (hg_mem b.1 b.2))]
            have h1 := hM_eq b.1 b.2 (M_b b.1 b.2 1 1) (-(M_b b.1 b.2 1 0))
            have hdet := hM_det b.1 b.2
            rw [Matrix.det_fin_two] at hdet
            have hx : M_b b.1 b.2 0 0 * M_b b.1 b.2 1 1 + M_b b.1 b.2 0 1 * -(M_b b.1 b.2 1 0) = 1 := by linarith
            have hy : M_b b.1 b.2 1 0 * M_b b.1 b.2 1 1 + M_b b.1 b.2 1 1 * -(M_b b.1 b.2 1 0) = 0 := by ring
            rw [hx, hy] at h1
            simp only [eval, mul_one, mul_zero, add_zero, one_pow, zero_pow two_ne_zero] at h1
            exact h1.symm
          · have hdet := hM_det b.1 b.2
            rw [Matrix.det_fin_two] at hdet
            have hcop : IsCoprime (M_b b.1 b.2 1 1) (-(M_b b.1 b.2 1 0)) :=
              ⟨M_b b.1 b.2 0 0, M_b b.1 b.2 0 1, by linarith⟩
            exact Int.isCoprime_iff_gcd_eq_one.mp hcop
        · intro b₁ _ b₂ _ heq
          dsimp only [Φ] at heq
          have hg_eq : g_b b₁.1 b₁.2 = g_b b₂.1 b₂.2 := congrArg Sigma.fst heq
          have hp_eq : (M_b b₁.1 b₁.2 1 1, -(M_b b₁.1 b₁.2 1 0)) = (M_b b₂.1 b₂.2 1 1, -(M_b b₂.1 b₂.2 1 0)) :=
            congrArg Sigma.snd heq
          have h11 : M_b b₁.1 b₁.2 1 1 = M_b b₂.1 b₂.2 1 1 := congrArg Prod.fst hp_eq
          have h10 : M_b b₁.1 b₁.2 1 0 = M_b b₂.1 b₂.2 1 0 := by
            have := congrArg Prod.snd hp_eq; dsimp only at this; omega
          -- Compute K = M₁ * M₂⁻¹: row 1 of K is (0, 1) and det K = 1, so K = [[1, k], [0, 1]]!
          set M₁ := M_b b₁.1 b₁.2
          set M₂ := M_b b₂.1 b₂.2
          have hd₁ := hM_det b₁.1 b₁.2
          have hd₂ := hM_det b₂.1 b₂.2
          rw [Matrix.det_fin_two] at hd₁ hd₂
          set k : ℤ := -(M₁ 0 0 * M₂ 0 1) + M₁ 0 1 * M₂ 0 0
          -- For all u, v: fb₁(u + k*v, v) = fb₂(u, v) via (x, y) = M₂⁻¹ (u, v)
          have hfb_eq : ∀ u v : ℤ,
              ((n' : ℤ) * (u + k * v) ^ 2 + (b₁.1 : ℤ) * (u + k * v) * v + (((b₁.1 ^ 2 + d) / (4 * n') : ℕ) : ℤ) * v ^ 2) =
              ((n' : ℤ) * u ^ 2 + (b₂.1 : ℤ) * u * v + (((b₂.1 ^ 2 + d) / (4 * n') : ℕ) : ℤ) * v ^ 2) := by
            intro u v
            set x : ℤ := M₂ 1 1 * u - M₂ 0 1 * v
            set y : ℤ := -(M₂ 1 0) * u + M₂ 0 0 * v
            have h1 := hM_eq b₁.1 b₁.2 x y
            have h2 := hM_eq b₂.1 b₂.2 x y
            rw [hg_eq] at h1
            have h12 : _ = _ := h1.trans h2.symm
            have hx2 : M₂ 0 0 * x + M₂ 0 1 * y = u := by dsimp only [x, y]; linear_combination u * hd₂
            have hy2 : M₂ 1 0 * x + M₂ 1 1 * y = v := by dsimp only [x, y]; linear_combination v * hd₂
            have hx1 : M₁ 0 0 * x + M₁ 0 1 * y = u + k * v := by
              dsimp only [x, y, k]; rw [← h11, ← h10]; linear_combination u * hd₁
            have hy1 : M₁ 1 0 * x + M₁ 1 1 * y = v := by
              dsimp only [x, y]; rw [h10, h11]; linear_combination v * hd₂
            dsimp only [eval] at h12
            rw [hx1, hy1, hx2, hy2] at h12
            exact h12
          -- Compare coefficient of u*v using (u, v) = (1, 1) and (-1, 1)
          have h11' := hfb_eq 1 1
          have hm11' := hfb_eq (-1) 1
          have hb_diff : (b₂.1 : ℤ) = (b₁.1 : ℤ) + 2 * (n' : ℤ) * k := by linarith
          have hr₁ := Finset.mem_range.mp (Finset.mem_filter.mp b₁.2).1
          have hr₂ := Finset.mem_range.mp (Finset.mem_filter.mp b₂.2).1
          have hk0 : k = 0 := by nlinarith
          have hb_eq : b₁.1 = b₂.1 := by
            rw [hk0] at hb_diff; omega
          exact Subtype.ext hb_eq
  -- Step 2: Sum over square divisors m² ∣ n; scaling primitive reps of n/m² by m gives disjoint reps of n!
  have hdisj_sum : ∀ g ∈ reducedForms d,
      ∑ m ∈ n.divisors.filter (fun m => m ^ 2 ∣ n),
        ((repForm g (n / m ^ 2)).filter fun p => Int.gcd p.1 p.2 = 1).card ≤ (repForm g n).card := by
    intro g hg
    let Dom := (n.divisors.filter fun m => m ^ 2 ∣ n).sigma fun m =>
      (repForm g (n / m ^ 2)).filter fun p => Int.gcd p.1 p.2 = 1
    rw [← Finset.card_sigma]
    refine Finset.card_le_card_of_injOn (fun t => ((t.1 : ℤ) * t.2.1, (t.1 : ℤ) * t.2.2)) ?_ ?_
    · intro t ht
      rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter, Finset.mem_filter] at ht
      obtain ⟨⟨hmd, hm2⟩, hrep, _⟩ := ht
      rw [Finset.mem_coe, mem_repForm_iff hd ((mem_reducedForms_iff hd g).mp hg)]
      have hev := (mem_repForm_iff hd ((mem_reducedForms_iff hd g).mp hg) _ _).mp hrep
      have hmul : (t.1 : ℤ) ^ 2 * ((n / t.1 ^ 2 : ℕ) : ℤ) = (n : ℤ) := by
        exact_mod_cast Nat.mul_div_cancel' hm2
      dsimp only [eval] at hev ⊢
      linear_combination (t.1 : ℤ) ^ 2 * hev + hmul
    · intro t₁ ht₁ t₂ ht₂ heq
      rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter, Finset.mem_filter] at ht₁ ht₂
      have hm1pos : 0 < t₁.1 := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp ht₁.1.1).1 (by omega)
      have hm2pos : 0 < t₂.1 := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp ht₂.1.1).1 (by omega)
      have hx : (t₁.1 : ℤ) * t₁.2.1 = (t₂.1 : ℤ) * t₂.2.1 := congrArg Prod.fst heq
      have hy : (t₁.1 : ℤ) * t₁.2.2 = (t₂.1 : ℤ) * t₂.2.2 := congrArg Prod.snd heq
      have hgcd1 : Int.gcd ((t₁.1 : ℤ) * t₁.2.1) ((t₁.1 : ℤ) * t₁.2.2) = t₁.1 := by
        rw [Int.gcd_mul_left, ht₁.2.2, mul_one]; exact Int.natAbs_natCast t₁.1
      have hgcd2 : Int.gcd ((t₂.1 : ℤ) * t₂.2.1) ((t₂.1 : ℤ) * t₂.2.2) = t₂.1 := by
        rw [Int.gcd_mul_left, ht₂.2.2, mul_one]; exact Int.natAbs_natCast t₂.1
      have hm_eq : t₁.1 = t₂.1 := by rw [← hgcd1, hx, hy, hgcd2]
      rcases t₁ with ⟨m₁, x₁, y₁⟩; rcases t₂ with ⟨m₂, x₂, y₂⟩
      dsimp only at hm_eq hx hy hm1pos; subst hm_eq
      have hmne : (m₁ : ℤ) ≠ 0 := by exact_mod_cast hm1pos.ne'
      have hx' : x₁ = x₂ := mul_left_cancel₀ hmne hx
      have hy' : y₁ = y₂ := mul_left_cancel₀ hmne hy
      subst hx' hy'; rfl
  calc ∑ m ∈ n.divisors.filter (fun m => m ^ 2 ∣ n), rootCount d (n / m ^ 2)
      ≤ ∑ m ∈ n.divisors.filter (fun m => m ^ 2 ∣ n),
          ∑ g ∈ reducedForms d, ((repForm g (n / m ^ 2)).filter fun p => Int.gcd p.1 p.2 = 1).card := by
        refine Finset.sum_le_sum fun m hm => hprim (n / m ^ 2) ?_
        have ⟨hmd, hm2⟩ := Finset.mem_filter.mp hm
        have hmpos : 0 < m ^ 2 := pow_pos (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hmd).1 (by omega)) 2
        exact Nat.div_pos (Nat.le_of_dvd (by omega) hm2) hmpos
    _ = ∑ g ∈ reducedForms d, ∑ m ∈ n.divisors.filter (fun m => m ^ 2 ∣ n),
          ((repForm g (n / m ^ 2)).filter fun p => Int.gcd p.1 p.2 = 1).card := Finset.sum_comm
    _ ≤ ∑ g ∈ reducedForms d, (repForm g n).card := Finset.sum_le_sum hdisj_sum

/-- Elementary upper bound on lattice points in an ellipse `a x² + b x y + c y² ≤ X`. -/
lemma sum_repForm_le_ellipse {d : ℕ} (hd : 0 < d) {f : BQF d} (hf : f.isReduced) (X : ℕ) (hX : 1 ≤ X) :
    (∑ n ∈ Finset.Icc 1 X, ((repForm f n).card : ℝ)) ≤
      (8 / Real.sqrt (d : ℝ)) * (X : ℝ) +
      (2 * Real.sqrt (4 * (f.a : ℝ) / (d : ℝ)) + 2 / Real.sqrt (f.a : ℝ)) * Real.sqrt (X : ℝ) + 1 := by
  have hfa_pos : (0 : ℝ) < (f.a : ℝ) := by exact_mod_cast f.ha
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX
  set Y : ℕ := Nat.floor (Real.sqrt (4 * (f.a : ℝ) * (X : ℝ) / (d : ℝ)))
  set S_y : Finset ℤ := Finset.Icc (-(Y : ℤ)) (Y : ℤ)
  -- For each y ∈ S_y, x lies in an interval of length ≤ 2 * √(X / a)
  let xLo (y : ℤ) : ℤ := Int.ceil ((-(f.b : ℝ) * (y : ℝ) - Real.sqrt (4 * (f.a : ℝ) * (X : ℝ))) / (2 * (f.a : ℝ)))
  let xHi (y : ℤ) : ℤ := Int.floor ((-(f.b : ℝ) * (y : ℝ) + Real.sqrt (4 * (f.a : ℝ) * (X : ℝ))) / (2 * (f.a : ℝ)))
  let Box : Finset (ℤ × ℤ) := S_y.biUnion fun y => (Finset.Icc (xLo y) (xHi y)).image fun x => (x, y)
  have hcard_le : (∑ n ∈ Finset.Icc 1 X, (repForm f n).card) ≤ Box.card := by
    let All := (Finset.Icc 1 X).biUnion fun n => repForm f n
    have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 X : Set ℕ) (fun n => repForm f n) := by
      intro n₁ _ n₂ _ hne
      change Disjoint (repForm f n₁) (repForm f n₂)
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      have h1 := (mem_repForm_iff hd hf n₁ p).mp hp₁
      have h2 := (mem_repForm_iff hd hf n₂ p).mp hp₂
      exact hne (by exact_mod_cast h1.symm.trans h2)
    rw [← Finset.card_biUnion hdisj]
    refine Finset.card_le_card fun p hp => ?_
    rw [Finset.mem_biUnion] at hp
    obtain ⟨n, hn, hp_rep⟩ := hp
    have hnX : n ≤ X := (Finset.mem_Icc.mp hn).2
    have hev : f.eval p.1 p.2 = (n : ℤ) := (mem_repForm_iff hd hf n p).mp hp_rep
    have h4R : (2 * (f.a : ℝ) * (p.1 : ℝ) + (f.b : ℝ) * (p.2 : ℝ)) ^ 2 + (d : ℝ) * (p.2 : ℝ) ^ 2 ≤
        4 * (f.a : ℝ) * (X : ℝ) := by
      have h4Z : (2 * f.a * p.1 + f.b * p.2) ^ 2 + (d : ℤ) * p.2 ^ 2 = 4 * f.a * (n : ℤ) := by
        rw [← hev]; dsimp only [eval]; linear_combination -(p.2 ^ 2 * f.hdisc)
      have h4R' : (2 * (f.a : ℝ) * (p.1 : ℝ) + (f.b : ℝ) * (p.2 : ℝ)) ^ 2 + (d : ℝ) * (p.2 : ℝ) ^ 2 =
          4 * (f.a : ℝ) * (n : ℝ) := by exact_mod_cast h4Z
      have hnXR : (n : ℝ) ≤ (X : ℝ) := by exact_mod_cast hnX
      nlinarith
    have hy_mem : p.2 ∈ S_y := by
      have hysq : (p.2 : ℝ) ^ 2 ≤ 4 * (f.a : ℝ) * (X : ℝ) / (d : ℝ) := by
        rw [le_div_iff₀ hd_pos]; nlinarith [sq_nonneg (2 * (f.a : ℝ) * (p.1 : ℝ) + (f.b : ℝ) * (p.2 : ℝ))]
      have hyabs : |(p.2 : ℝ)| ≤ Real.sqrt (4 * (f.a : ℝ) * (X : ℝ) / (d : ℝ)) := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hysq
      have hyNat : p.2.natAbs ≤ Y := by
        refine Nat.le_floor ?_
        have : (p.2.natAbs : ℝ) = |(p.2 : ℝ)| := by rw [← Int.cast_abs, Int.abs_eq_natAbs]; rfl
        rwa [this]
      rw [Finset.mem_Icc]; omega
    have hx_mem : p.1 ∈ Finset.Icc (xLo p.2) (xHi p.2) := by
      have hsq : (2 * (f.a : ℝ) * (p.1 : ℝ) + (f.b : ℝ) * (p.2 : ℝ)) ^ 2 ≤ 4 * (f.a : ℝ) * (X : ℝ) := by
        nlinarith [sq_nonneg (p.2 : ℝ)]
      have habs : |2 * (f.a : ℝ) * (p.1 : ℝ) + (f.b : ℝ) * (p.2 : ℝ)| ≤ Real.sqrt (4 * (f.a : ℝ) * (X : ℝ)) := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq
      have ⟨hl, hu⟩ := abs_le.mp habs
      rw [Finset.mem_Icc]
      refine ⟨Int.ceil_le.mpr ?_, Int.le_floor.mpr ?_⟩
      · rw [div_le_iff₀ (by positivity)]; linarith
      · rw [le_div_iff₀ (by positivity)]; linarith
    rw [Finset.mem_biUnion]
    exact ⟨p.2, hy_mem, Finset.mem_image.mpr ⟨p.1, hx_mem, by cases p; rfl⟩⟩
  have hBox_card : (Box.card : ℝ) ≤
      (2 * Real.sqrt (4 * (f.a : ℝ) * (X : ℝ) / (d : ℝ)) + 1) *
      (2 * Real.sqrt ((X : ℝ) / (f.a : ℝ)) + 1) := by
    have hstep1 : Box.card ≤ ∑ y ∈ S_y, (Finset.Icc (xLo y) (xHi y)).card := by
      calc Box.card ≤ ∑ y ∈ S_y, ((Finset.Icc (xLo y) (xHi y)).image fun x => (x, y)).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ y ∈ S_y, (Finset.Icc (xLo y) (xHi y)).card := Finset.sum_le_sum fun _ _ => Finset.card_image_le
    have hrow : ∀ y : ℤ, ((Finset.Icc (xLo y) (xHi y)).card : ℝ) ≤ 2 * Real.sqrt ((X : ℝ) / (f.a : ℝ)) + 1 := by
      intro y
      by_cases hle : xLo y ≤ xHi y
      · have hcard : ((Finset.Icc (xLo y) (xHi y)).card : ℝ) = (xHi y : ℝ) - (xLo y : ℝ) + 1 := by
          rw [Int.card_Icc]; have : 0 ≤ xHi y + 1 - xLo y := by omega
          have h1 : ((xHi y + 1 - xLo y).toNat : ℤ) = xHi y + 1 - xLo y := Int.toNat_of_nonneg this
          have h2 : (((xHi y + 1 - xLo y).toNat : ℕ) : ℝ) = (xHi y : ℝ) + 1 - (xLo y : ℝ) := by
            exact_mod_cast h1
          linarith
        rw [hcard]
        have hlo : (-(f.b : ℝ) * (y : ℝ) - Real.sqrt (4 * (f.a : ℝ) * (X : ℝ))) / (2 * (f.a : ℝ)) ≤ (xLo y : ℝ) :=
          Int.le_ceil _
        have hhi : (xHi y : ℝ) ≤ (-(f.b : ℝ) * (y : ℝ) + Real.sqrt (4 * (f.a : ℝ) * (X : ℝ))) / (2 * (f.a : ℝ)) :=
          Int.floor_le _
        have hdiff : (xHi y : ℝ) - (xLo y : ℝ) ≤ Real.sqrt (4 * (f.a : ℝ) * (X : ℝ)) / (f.a : ℝ) := by
          have : (-(f.b : ℝ) * (y : ℝ) + Real.sqrt (4 * (f.a : ℝ) * (X : ℝ))) / (2 * (f.a : ℝ)) -
              (-(f.b : ℝ) * (y : ℝ) - Real.sqrt (4 * (f.a : ℝ) * (X : ℝ))) / (2 * (f.a : ℝ)) =
              Real.sqrt (4 * (f.a : ℝ) * (X : ℝ)) / (f.a : ℝ) := by field_simp; ring
          linarith
        have hsq : Real.sqrt (4 * (f.a : ℝ) * (X : ℝ)) / (f.a : ℝ) = 2 * Real.sqrt ((X : ℝ) / (f.a : ℝ)) := by
          have h1 : Real.sqrt (4 * (f.a : ℝ) * (X : ℝ)) = 2 * Real.sqrt (f.a : ℝ) * Real.sqrt (X : ℝ) := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by norm_num]
          rw [h1, Real.sqrt_div hX_pos.le]
          have hsqa : Real.sqrt (f.a : ℝ) * Real.sqrt (f.a : ℝ) = (f.a : ℝ) := Real.mul_self_sqrt hfa_pos.le
          have hsqapos : 0 < Real.sqrt (f.a : ℝ) := Real.sqrt_pos.mpr hfa_pos
          rw [← hsqa]; field_simp; rw [Real.sq_sqrt (sq_nonneg _)]
        linarith
      · have hemp : Finset.Icc (xLo y) (xHi y) = ∅ := by
          ext x; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
        rw [hemp, Finset.card_empty, Nat.cast_zero]; positivity
    have hSy_card : (S_y.card : ℝ) ≤ 2 * Real.sqrt (4 * (f.a : ℝ) * (X : ℝ) / (d : ℝ)) + 1 := by
      have hc : S_y.card = 2 * Y + 1 := by
        dsimp only [S_y]; rw [Int.card_Icc]; omega
      rw [hc]; push_cast
      have hYle : (Y : ℝ) ≤ Real.sqrt (4 * (f.a : ℝ) * (X : ℝ) / (d : ℝ)) := Nat.floor_le (by positivity)
      linarith
    calc (Box.card : ℝ) ≤ ∑ y ∈ S_y, ((Finset.Icc (xLo y) (xHi y)).card : ℝ) := by exact_mod_cast hstep1
      _ ≤ ∑ _y ∈ S_y, (2 * Real.sqrt ((X : ℝ) / (f.a : ℝ)) + 1) := Finset.sum_le_sum fun y _ => hrow y
      _ = (S_y.card : ℝ) * (2 * Real.sqrt ((X : ℝ) / (f.a : ℝ)) + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * Real.sqrt (4 * (f.a : ℝ) * (X : ℝ) / (d : ℝ)) + 1) * (2 * Real.sqrt ((X : ℝ) / (f.a : ℝ)) + 1) :=
          mul_le_mul_of_nonneg_right hSy_card (by positivity)
  have hprod_eq : (2 * Real.sqrt (4 * (f.a : ℝ) * (X : ℝ) / (d : ℝ)) + 1) *
      (2 * Real.sqrt ((X : ℝ) / (f.a : ℝ)) + 1) =
      (8 / Real.sqrt (d : ℝ)) * (X : ℝ) +
      (2 * Real.sqrt (4 * (f.a : ℝ) / (d : ℝ)) + 2 / Real.sqrt (f.a : ℝ)) * Real.sqrt (X : ℝ) + 1 := by
    have h1 : Real.sqrt (4 * (f.a : ℝ) * (X : ℝ) / (d : ℝ)) =
        Real.sqrt (4 * (f.a : ℝ) / (d : ℝ)) * Real.sqrt (X : ℝ) := by
      rw [show 4 * (f.a : ℝ) * (X : ℝ) / (d : ℝ) = (4 * (f.a : ℝ) / (d : ℝ)) * (X : ℝ) by ring,
        Real.sqrt_mul (by positivity)]
    have h2 : Real.sqrt ((X : ℝ) / (f.a : ℝ)) = Real.sqrt (X : ℝ) / Real.sqrt (f.a : ℝ) :=
      Real.sqrt_div hX_pos.le _
    have h3 : Real.sqrt (4 * (f.a : ℝ) / (d : ℝ)) / Real.sqrt (f.a : ℝ) = 2 / Real.sqrt (d : ℝ) := by
      rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by norm_num]
      have hsqa : Real.sqrt (f.a : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hfa_pos).ne'
      field_simp
    have h4 : Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) = (X : ℝ) := Real.mul_self_sqrt hX_pos.le
    rw [h1, h2]
    have hcross : 2 * (Real.sqrt (4 * (f.a : ℝ) / (d : ℝ)) * Real.sqrt (X : ℝ)) *
        (2 * (Real.sqrt (X : ℝ) / Real.sqrt (f.a : ℝ))) = (8 / Real.sqrt (d : ℝ)) * (X : ℝ) := by
      calc _ = 4 * (Real.sqrt (4 * (f.a : ℝ) / (d : ℝ)) / Real.sqrt (f.a : ℝ)) * (Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ)) := by ring
        _ = 4 * (2 / Real.sqrt (d : ℝ)) * (X : ℝ) := by rw [h3, h4]
        _ = (8 / Real.sqrt (d : ℝ)) * (X : ℝ) := by ring
    linarith [show (2 * (Real.sqrt (4 * (f.a : ℝ) / (d : ℝ)) * Real.sqrt (X : ℝ)) + 1) *
        (2 * (Real.sqrt (X : ℝ) / Real.sqrt (f.a : ℝ)) + 1) =
        2 * (Real.sqrt (4 * (f.a : ℝ) / (d : ℝ)) * Real.sqrt (X : ℝ)) * (2 * (Real.sqrt (X : ℝ) / Real.sqrt (f.a : ℝ))) +
        (2 * Real.sqrt (4 * (f.a : ℝ) / (d : ℝ)) + 2 / Real.sqrt (f.a : ℝ)) * Real.sqrt (X : ℝ) + 1 by ring]
  have hcast : (∑ n ∈ Finset.Icc 1 X, ((repForm f n).card : ℝ)) ≤ (Box.card : ℝ) := by
    exact_mod_cast hcard_le
  linarith

/-- Elementary Dirichlet Class Number Lower Bound:
`(√d / 8) * L(1, jacobiChar d) ≤ (reducedForms d).card` for squarefree `d ≡ 3 (mod 8)`. -/
theorem class_number_lower_bound {d : ℕ} [NeZero d] (hd_gt : 1 < d)
    (hd_sf : Squarefree d) (hd_mod : d % 8 = 3) :
    (Real.sqrt (d : ℝ) / 8) * (DirichletCharacter.LFunction (E940.Siegel.jacobiChar d hd_gt) 1).re ≤
      ((reducedForms d).card : ℝ) := by
  have hd_pos : 0 < d := by omega
  have hd_odd : Odd d := ⟨d / 2, by omega⟩
  let χ := E940.Siegel.jacobiChar d hd_gt
  have hχne : χ ≠ 1 := E940.Siegel.jacobiChar_ne_one hd_sf hd_odd hd_gt
  have hχ2 : χ ^ 2 = 1 := E940.Siegel.jacobiChar_sq_eq_one d hd_gt
  have hlim := E940.Siegel.tendsto_conv_one_char χ hχne hχ2
  -- Define C_err = ∑_{f ∈ reducedForms d} (2*√(4a/d) + 2/√a)
  let C_err : ℝ := ∑ f ∈ reducedForms d, (2 * Real.sqrt (4 * (f.a : ℝ) / (d : ℝ)) + 2 / Real.sqrt (f.a : ℝ))
  let R : ℝ := ((reducedForms d).card : ℝ)
  have hupper : ∀ X : ℕ, 1 ≤ X →
      (∑ n ∈ Finset.Icc 1 X, ∑ k ∈ n.divisors, (χ k).re) / (X : ℝ) ≤
        (8 / Real.sqrt (d : ℝ)) * R + C_err / Real.sqrt (X : ℝ) + R / (X : ℝ) := by
    intro X hX
    have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX
    have hnum : (∑ n ∈ Finset.Icc 1 X, ∑ k ∈ n.divisors, (χ k).re) ≤
        (8 / Real.sqrt (d : ℝ)) * R * (X : ℝ) + C_err * Real.sqrt (X : ℝ) + R := by
      have h1 : (∑ n ∈ Finset.Icc 1 X, ∑ k ∈ n.divisors, (χ k).re) =
          ∑ n ∈ Finset.Icc 1 X, ∑ m ∈ n.divisors.filter (fun m => m ^ 2 ∣ n), (rootCount d (n / m ^ 2) : ℝ) := by
        refine Finset.sum_congr rfl fun n hn => ?_
        have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
        rw [← conv_eq_sum_sq_div_rootCount hd_sf hd_mod n hn1]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp [χ, E940.Siegel.jacobiChar_apply_nat]
      have h2 : (∑ n ∈ Finset.Icc 1 X, ∑ m ∈ n.divisors.filter (fun m => m ^ 2 ∣ n), (rootCount d (n / m ^ 2) : ℝ)) ≤
          ∑ f ∈ reducedForms d, ∑ n ∈ Finset.Icc 1 X, ((repForm f n).card : ℝ) := by
        rw [Finset.sum_comm]
        refine Finset.sum_le_sum fun n hn => ?_
        exact_mod_cast sum_sq_div_rootCount_le_repForm hd_pos n (Finset.mem_Icc.mp hn).1
      have h3 : (∑ f ∈ reducedForms d, ∑ n ∈ Finset.Icc 1 X, ((repForm f n).card : ℝ)) ≤
          ∑ f ∈ reducedForms d, ((8 / Real.sqrt (d : ℝ)) * (X : ℝ) +
            (2 * Real.sqrt (4 * (f.a : ℝ) / (d : ℝ)) + 2 / Real.sqrt (f.a : ℝ)) * Real.sqrt (X : ℝ) + 1) :=
        Finset.sum_le_sum fun f hf => sum_repForm_le_ellipse hd_pos ((mem_reducedForms_iff hd_pos f).mp hf) X hX
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
        Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.sum_mul] at h3
      dsimp only [R, C_err]
      linarith
    have hmul_sq : C_err / Real.sqrt (X : ℝ) * (X : ℝ) = C_err * Real.sqrt (X : ℝ) := by
      have hsqpos : 0 < Real.sqrt (X : ℝ) := Real.sqrt_pos.mpr hXpos
      rw [div_mul_eq_mul_div, div_eq_iff hsqpos.ne', mul_assoc, Real.mul_self_sqrt hXpos.le]
    rw [div_le_iff₀ hXpos]
    calc _ ≤ (8 / Real.sqrt (d : ℝ)) * R * (X : ℝ) + C_err * Real.sqrt (X : ℝ) + R := hnum
      _ = ((8 / Real.sqrt (d : ℝ)) * R + C_err / Real.sqrt (X : ℝ) + R / (X : ℝ)) * (X : ℝ) := by
        rw [add_mul, add_mul, div_mul_cancel₀ _ hXpos.ne', hmul_sq]
  -- Pass to limit as X → ∞
  have hlim_rhs : Tendsto (fun X : ℕ => (8 / Real.sqrt (d : ℝ)) * R + C_err / Real.sqrt (X : ℝ) + R / (X : ℝ))
      atTop (𝓝 ((8 / Real.sqrt (d : ℝ)) * R + 0 + 0)) := by
    refine (tendsto_const_nhds.add ?_).add ?_
    · simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).const_mul C_err
    · simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul R
  rw [add_zero, add_zero] at hlim_rhs
  have hle : (DirichletCharacter.LFunction χ 1).re ≤ (8 / Real.sqrt (d : ℝ)) * R :=
    le_of_tendsto_of_tendsto hlim hlim_rhs (by filter_upwards [Filter.eventually_ge_atTop 1] with X hX; exact hupper X hX)
  have hsqd : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hd_pos)
  rw [div_mul_eq_mul_div, div_le_iff₀ (by norm_num : (0 : ℝ) < 8)]
  have h1 := mul_le_mul_of_nonneg_left hle hsqd.le
  have hcancel : Real.sqrt (d : ℝ) * (8 / Real.sqrt (d : ℝ) * R) = 8 * R := by field_simp
  linarith

/-- The divisor convolution for discriminant -4d. The ramified-prime rule
also applies at 2, where the character vanishes. -/
lemma conv_eq_sum_sq_div_rootCount4 {d : ℕ} (hd_sf : Squarefree d) (hd : d % 4 = 1)
    (f : ℕ → ℤ) (hf1 : f 1 = 1) (hmul : ∀ a b, f (a*b) = f a * f b)
    (hf2 : f 2 = 0)
    (hpval : ∀ (p : ℕ), p.Prime → p ≠ 2 → f p = jacobiSym (-(d:ℤ)) p)
    (n : ℕ) (hn : 1 ≤ n) :
    (∑ k ∈ n.divisors, (f k : ℝ)) =
      ∑ m ∈ n.divisors.filter (fun m => m ^ 2 ∣ n), (rootCount (4*d) (n / m ^ 2) : ℝ) := by
  have hpow : ∀ a i : ℕ, f (a ^ i) = f a ^ i := by
    intro a i
    induction i with
    | zero => simp [hf1]
    | succ i ih => rw [pow_succ, hmul, ih, pow_succ]
  -- Compare the two multiplicative functions on prime powers.
  let F : ArithmeticFunction ℝ := ⟨fun k => if k = 0 then 0 else
    ∑ j ∈ k.divisors, (f j : ℝ), by simp⟩
  let g : ArithmeticFunction ℝ := ⟨fun k => if k = 0 then 0 else
    ∑ m ∈ k.divisors.filter (fun m => m ^ 2 ∣ k), (rootCount (4*d) (k / m ^ 2) : ℝ), by simp⟩
  have h1 : F n = ∑ k ∈ n.divisors, (f k : ℝ) := by simp [F, show n ≠ 0 by omega]
  have h2 : g n = ∑ m ∈ n.divisors.filter (fun m => m ^ 2 ∣ n), (rootCount (4*d) (n / m ^ 2) : ℝ) := by
    simp [g, show n ≠ 0 by omega]
  rw [← h1, ← h2]
  have hf_mult : F.IsMultiplicative := by
    refine ⟨by simp [F, hf1], fun {a b} hcop => ?_⟩
    by_cases ha : a = 0
    · subst ha; simp [F]
    · by_cases hb : b = 0
      · subst hb; simp [F]
      · simp only [F, ArithmeticFunction.coe_mk, mul_ne_zero ha hb, ha, hb, ↓reduceIte]
        have hdiv_eq : (a * b).divisors = (a.divisors ×ˢ b.divisors).image fun p => p.1 * p.2 := by
          ext m
          simp only [Nat.mem_divisors, Finset.mem_image, Finset.mem_product, Prod.exists]
          constructor
          · intro ⟨hm, _⟩
            refine ⟨Nat.gcd m a, Nat.gcd m b, ⟨⟨Nat.gcd_dvd_right m a, ha⟩, ⟨Nat.gcd_dvd_right m b, hb⟩⟩, ?_⟩
            have hmul : Nat.gcd m a * Nat.gcd m b = Nat.gcd m (a * b) := (hcop.gcd_mul m).symm
            rw [hmul, Nat.gcd_eq_left hm]
          · rintro ⟨m₁, m₂, ⟨⟨h1, _⟩, ⟨h2, _⟩⟩, rfl⟩
            exact ⟨mul_dvd_mul h1 h2, mul_ne_zero ha hb⟩
        have hinj : Set.InjOn (fun p : ℕ × ℕ => p.1 * p.2)
            ((a.divisors ×ˢ b.divisors : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
          intro p₁ hp₁ p₂ hp₂ heq
          rw [Finset.mem_coe, Finset.mem_product] at hp₁ hp₂
          have h1a := (Nat.mem_divisors.mp hp₁.1).1
          have h1b := (Nat.mem_divisors.mp hp₁.2).1
          have h2a := (Nat.mem_divisors.mp hp₂.1).1
          have h2b := (Nat.mem_divisors.mp hp₂.2).1
          have hd1 : p₁.1 ∣ p₂.1 := ((hcop.coprime_dvd_left h1a).coprime_dvd_right h2b).dvd_of_dvd_mul_right ⟨p₁.2, heq.symm⟩
          have hd2 : p₂.1 ∣ p₁.1 := ((hcop.coprime_dvd_left h2a).coprime_dvd_right h1b).dvd_of_dvd_mul_right ⟨p₂.2, heq⟩
          have heq1 : p₁.1 = p₂.1 := Nat.dvd_antisymm hd1 hd2
          have hp1pos : 0 < p₁.1 := Nat.pos_of_dvd_of_pos h1a (Nat.pos_of_ne_zero ha)
          have heq2 : p₁.2 = p₂.2 := mul_left_cancel₀ hp1pos.ne' (by dsimp only at heq; rw [← heq1] at heq; exact heq)
          exact Prod.ext heq1 heq2
        rw [hdiv_eq, Finset.sum_image hinj, Finset.sum_product]
        have : ∑ x ∈ a.divisors, ∑ y ∈ b.divisors, (f (x * y) : ℝ) =
            ∑ x ∈ a.divisors, (f x : ℝ) * ∑ y ∈ b.divisors, (f y : ℝ) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => by rw [hmul, Int.cast_mul]
        rw [this, ← Finset.sum_mul]
  have hg_mult : g.IsMultiplicative := by
    refine ⟨?_, fun {a b} hcop => ?_⟩
    · simp only [g, ArithmeticFunction.coe_mk, one_ne_zero, ↓reduceIte, Nat.divisors_one]
      rw [show (({1} : Finset ℕ).filter fun m => m ^ 2 ∣ 1) = {1} by decide,
        Finset.sum_singleton, one_pow, Nat.div_one, rootCount_four_one d, Nat.cast_one]
    by_cases ha : a = 0
    · subst ha; simp [g]
    · by_cases hb : b = 0
      · subst hb; simp [g]
      · simp only [g, ArithmeticFunction.coe_mk, mul_ne_zero ha hb, ha, hb, ↓reduceIte]
        have hbij : ((a * b).divisors.filter fun m => m ^ 2 ∣ a * b) =
            ((a.divisors.filter fun m₁ => m₁ ^ 2 ∣ a) ×ˢ (b.divisors.filter fun m₂ => m₂ ^ 2 ∣ b)).image
              fun p => p.1 * p.2 := by
          ext m
          simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_image, Finset.mem_product, Prod.exists]
          constructor
          · intro ⟨⟨hmd, _⟩, hm2⟩
            set m₁ := Nat.gcd m a
            set m₂ := Nat.gcd m b
            have hm12 : m₁ * m₂ = m := by rw [← hcop.gcd_mul m, Nat.gcd_eq_left hmd]
            have hm₁a : m₁ ∣ a := Nat.gcd_dvd_right m a
            have hm₂b : m₂ ∣ b := Nat.gcd_dvd_right m b
            rw [← hm12] at hm2
            have hm₁2 : m₁ ^ 2 ∣ a := (hcop.coprime_dvd_left hm₁a |>.pow_left 2).dvd_of_dvd_mul_right
              (dvd_trans ⟨m₂ ^ 2, by ring⟩ hm2)
            have hm₂2 : m₂ ^ 2 ∣ b := (hcop.symm.coprime_dvd_left hm₂b |>.pow_left 2).dvd_of_dvd_mul_left
              (dvd_trans ⟨m₁ ^ 2, by ring⟩ hm2)
            exact ⟨m₁, m₂, ⟨⟨⟨hm₁a, ha⟩, hm₁2⟩, ⟨⟨hm₂b, hb⟩, hm₂2⟩⟩, hm12⟩
          · rintro ⟨m₁, m₂, ⟨⟨⟨hm₁a, _⟩, hm₁2⟩, ⟨⟨hm₂b, _⟩, hm₂2⟩⟩, rfl⟩
            exact ⟨⟨mul_dvd_mul hm₁a hm₂b, mul_ne_zero ha hb⟩,
              by rw [mul_pow]; exact mul_dvd_mul hm₁2 hm₂2⟩
        have hinj : Set.InjOn (fun p : ℕ × ℕ => p.1 * p.2)
            (((a.divisors.filter fun m₁ => m₁ ^ 2 ∣ a) ×ˢ (b.divisors.filter fun m₂ => m₂ ^ 2 ∣ b) : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
          intro p₁ hp₁ p₂ hp₂ heq
          rw [Finset.mem_coe, Finset.mem_product, Finset.mem_filter, Finset.mem_filter] at hp₁ hp₂
          have h1a := (Nat.mem_divisors.mp hp₁.1.1).1
          have h1b := (Nat.mem_divisors.mp hp₁.2.1).1
          have h2a := (Nat.mem_divisors.mp hp₂.1.1).1
          have h2b := (Nat.mem_divisors.mp hp₂.2.1).1
          have hcop12 : Nat.Coprime p₁.1 p₂.2 := (hcop.coprime_dvd_left h1a).coprime_dvd_right h2b
          have hcop21 : Nat.Coprime p₂.1 p₁.2 := (hcop.coprime_dvd_left h2a).coprime_dvd_right h1b
          have hd1 : p₁.1 ∣ p₂.1 := hcop12.dvd_of_dvd_mul_right ⟨p₁.2, heq.symm⟩
          have hd2 : p₂.1 ∣ p₁.1 := hcop21.dvd_of_dvd_mul_right ⟨p₂.2, heq⟩
          have heq1 : p₁.1 = p₂.1 := Nat.dvd_antisymm hd1 hd2
          have hp1pos : 0 < p₁.1 := Nat.pos_of_dvd_of_pos h1a (Nat.pos_of_ne_zero ha)
          have heq2 : p₁.2 = p₂.2 := mul_left_cancel₀ hp1pos.ne' (by dsimp only at heq; rw [← heq1] at heq; exact heq)
          exact Prod.ext heq1 heq2
        rw [hbij, Finset.sum_image hinj, Finset.sum_product]
        have hterm : ∀ m₁ ∈ a.divisors.filter (fun m => m ^ 2 ∣ a),
            ∀ m₂ ∈ b.divisors.filter (fun m => m ^ 2 ∣ b),
              (rootCount (4*d) (a * b / (m₁ * m₂) ^ 2) : ℝ) =
                (rootCount (4*d) (a / m₁ ^ 2) : ℝ) * (rootCount (4*d) (b / m₂ ^ 2) : ℝ) := by
          intro m₁ hm₁ m₂ hm₂
          obtain ⟨h1d, h12⟩ := Finset.mem_filter.mp hm₁
          obtain ⟨h2d, h22⟩ := Finset.mem_filter.mp hm₂
          obtain ⟨a', ha'⟩ := h12
          obtain ⟨b', hb'⟩ := h22
          have hm1pos : 0 < m₁ ^ 2 := pow_pos (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp h1d).1 (Nat.pos_of_ne_zero ha)) 2
          have hm2pos : 0 < m₂ ^ 2 := pow_pos (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp h2d).1 (Nat.pos_of_ne_zero hb)) 2
          have ha'pos : 0 < a' := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at ha'; exact ha ha'
          have hb'pos : 0 < b' := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hb'; exact hb hb'
          have hdiv1 : a / m₁ ^ 2 = a' := by rw [ha', Nat.mul_div_cancel_left _ hm1pos]
          have hdiv2 : b / m₂ ^ 2 = b' := by rw [hb', Nat.mul_div_cancel_left _ hm2pos]
          have hdiv12 : a * b / (m₁ * m₂) ^ 2 = a' * b' := by
            rw [ha', hb', mul_pow, show m₁ ^ 2 * a' * (m₂ ^ 2 * b') = (m₁ ^ 2 * m₂ ^ 2) * (a' * b') by ring,
              Nat.mul_div_cancel_left _ (Nat.mul_pos hm1pos hm2pos)]
          have hcop' : Nat.Coprime a' b' :=
            (hcop.coprime_dvd_left ⟨m₁ ^ 2, by rw [ha', mul_comm]⟩).coprime_dvd_right ⟨m₂ ^ 2, by rw [hb', mul_comm]⟩
          rw [hdiv1, hdiv2, hdiv12, rootCount_four_mul d a' b' hcop' ha'pos hb'pos, Nat.cast_mul]
        rw [Finset.sum_congr rfl fun m₁ hm₁ => Finset.sum_congr rfl fun m₂ hm₂ => hterm m₁ hm₁ m₂ hm₂]
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  have hpp : ∀ p k : ℕ, p.Prime → F (p ^ k) = g (p ^ k) := by
    intro p k hp
    have hpk0 : p ^ k ≠ 0 := pow_ne_zero k hp.ne_zero
    simp only [F, g, ArithmeticFunction.coe_mk, hpk0, ↓reduceIte]
    have hdiv_pk : (p ^ k).divisors = (Finset.range (k + 1)).image (p ^ ·) := by
      rw [Nat.divisors_prime_pow hp, Finset.map_eq_image]; rfl
    have hflhs : ∑ j ∈ (p ^ k).divisors, (f j : ℝ) =
        ∑ i ∈ Finset.range (k + 1), (f p : ℝ) ^ i := by
      rw [hdiv_pk, Finset.sum_image (fun a _ b _ h => Nat.pow_right_injective hp.two_le h)]
      refine Finset.sum_congr rfl fun i _ => by rw [hpow, Int.cast_pow]
    have hgrhs : ∑ m ∈ (p ^ k).divisors.filter (fun m => m ^ 2 ∣ p ^ k), (rootCount (4*d) (p ^ k / m ^ 2) : ℝ) =
        ∑ j ∈ Finset.range (k / 2 + 1), (rootCount (4*d) (p ^ (k - 2 * j)) : ℝ) := by
      have hfilt : (p ^ k).divisors.filter (fun m => m ^ 2 ∣ p ^ k) =
          (Finset.range (k / 2 + 1)).image (p ^ ·) := by
        ext m
        simp only [Finset.mem_filter, hdiv_pk, Finset.mem_image, Finset.mem_range]
        constructor
        · rintro ⟨⟨j, hj, rfl⟩, h2⟩
          rw [← pow_mul, Nat.pow_dvd_pow_iff_le_right hp.one_lt] at h2
          exact ⟨j, by omega, rfl⟩
        · rintro ⟨j, hj, rfl⟩
          exact ⟨⟨j, by omega, rfl⟩, by rw [← pow_mul]; exact pow_dvd_pow p (by omega)⟩
      rw [hfilt, Finset.sum_image (fun a _ b _ h => Nat.pow_right_injective hp.two_le h)]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      rw [← pow_mul, Nat.pow_div (by omega) hp.pos, mul_comm j 2]
    rw [hflhs, hgrhs]
    by_cases hpd : p ∣ 4*d
    · have hj0 : f p = 0 := by
        by_cases hp2 : p = 2
        · rwa [hp2]
        have hpd' : p ∣ d := (hp.dvd_mul.mp hpd).resolve_left (by
          intro h
          have hpdiv : p ∣ 2 := hp.dvd_of_dvd_pow (n := 2) h
          exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hpdiv))
        have : NeZero p := ⟨hp.ne_zero⟩
        rw [hpval p hp hp2, jacobiSym.eq_zero_iff_not_coprime]
        change (-(d:ℤ)).natAbs.gcd p ≠ 1
        rw [Int.natAbs_neg, Int.natAbs_natCast, Nat.gcd_eq_right hpd']
        exact hp.ne_one
      rw [hj0, Int.cast_zero]
      have hlhs1 : ∑ i ∈ Finset.range (k + 1), (0 : ℝ) ^ i = 1 := by
        rw [Finset.sum_eq_single 0] <;> simp (config := { contextual := true }) [zero_pow]
      rw [hlhs1]
      rw [Finset.sum_eq_single (k / 2)]
      · rcases Nat.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩
        · rw [show (r + r) / 2 = r by omega, show r + r - 2 * r = 0 by omega, pow_zero,
            rootCount_four_one d]; simp
        · rw [show (2 * r + 1) / 2 = r by omega, show 2 * r + 1 - 2 * r = 1 by omega,
            rootCount_four_prime_pow_dvd hd hd_sf hp hpd 1 le_rfl]; simp
      · intro j hj hne
        rw [Finset.mem_range] at hj
        have hge2 : 2 ≤ k - 2 * j := by omega
        rw [rootCount_four_prime_pow_dvd hd hd_sf hp hpd _ (by omega), if_neg (by omega)]; simp
      · intro h; exfalso; exact h (Finset.mem_range.mpr (by omega))
    · have hp2 : p ≠ 2 := by rintro rfl; exact hpd (dvd_mul_of_dvd_left (by decide) d)
      have hnd : ¬ p ∣ d := fun h => hpd (dvd_mul_of_dvd_right h 4)
      have hne0 : jacobiSym (-(d:ℤ)) p ≠ 0 := by
        apply jacobiSym.ne_zero
        change (-(d:ℤ)).natAbs.gcd p = 1
        rw [Int.natAbs_neg, Int.natAbs_natCast]
        exact (hp.coprime_iff_not_dvd.mpr hnd).symm
      rw [hpval p hp hp2]
      rcases jacobiSym.trichotomy (-(d:ℤ)) p with h0 | h1 | hm1
      · exact absurd h0 hne0
      · rw [h1, Int.cast_one]
        simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
        rcases Nat.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩
        · rw [show (r + r) / 2 = r by omega, Finset.sum_range_succ, show r + r - 2 * r = 0 by omega,
            pow_zero, rootCount_four_one d]
          have hrest : ∑ j ∈ Finset.range r, (rootCount (4*d) (p ^ (r + r - 2 * j)) : ℝ) = 2 * (r : ℝ) := by
            have : ∀ j ∈ Finset.range r, (rootCount (4*d) (p ^ (r + r - 2 * j)) : ℝ) = 2 := by
              intro j hj; rw [Finset.mem_range] at hj
              rw [rootCount_four_prime_pow_not_dvd hp hp2 hnd _ (by omega), if_pos h1]; simp
            rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
          rw [hrest]; push_cast; ring
        · rw [show (2 * r + 1) / 2 = r by omega]
          have hall : ∀ j ∈ Finset.range (r + 1), (rootCount (4*d) (p ^ (2 * r + 1 - 2 * j)) : ℝ) = 2 := by
            intro j hj; rw [Finset.mem_range] at hj
            rw [rootCount_four_prime_pow_not_dvd hp hp2 hnd _ (by omega), if_pos h1]; simp
          rw [Finset.sum_congr rfl hall, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
      · rw [hm1]
        have hlhs_val : ∑ i ∈ Finset.range (k + 1), ((-1 : ℤ) : ℝ) ^ i = if Even k then 1 else 0 := by
          clear hdiv_pk hflhs hgrhs hpk0
          induction k with
          | zero => simp
          | succ k ih =>
            rw [Finset.sum_range_succ, ih]
            rcases Nat.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩
            · have hev : Even (r + r) := ⟨r, rfl⟩
              have hnev : ¬ Even (r + r + 1) := by intro ⟨t, ht⟩; omega
              have hpow : (-1 : ℝ) ^ (r + r + 1) = -1 := by rw [pow_succ, show r + r = 2 * r by omega, pow_mul]; norm_num
              simp [hev, hnev, hpow]
            · have hnev : ¬ Even (2 * r + 1) := by intro ⟨t, ht⟩; omega
              have hev : Even (2 * r + 1 + 1) := ⟨r + 1, by omega⟩
              have hpow : (-1 : ℝ) ^ (2 * r + 1 + 1) = 1 := by rw [show 2 * r + 1 + 1 = 2 * (r + 1) by omega, pow_mul]; norm_num
              simp [hev, hnev, hpow]
        rw [hlhs_val]
        rcases Nat.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩
        · have hev : Even (r + r) := ⟨r, rfl⟩
          rw [if_pos hev, show (r + r) / 2 = r by omega, Finset.sum_eq_single r]
          · rw [show r + r - 2 * r = 0 by omega, pow_zero, rootCount_four_one d]; simp
          · intro j hj hne
            rw [Finset.mem_range] at hj
            rw [rootCount_four_prime_pow_not_dvd hp hp2 hnd _ (by omega), if_neg (by omega)]; simp
          · intro h; exfalso; exact h (Finset.mem_range.mpr (by omega))
        · have hnev : ¬ Even (2 * r + 1) := by intro ⟨t, ht⟩; omega
          rw [if_neg hnev]
          refine (Finset.sum_eq_zero fun j hj => ?_).symm
          rw [Finset.mem_range] at hj
          rw [rootCount_four_prime_pow_not_dvd hp hp2 hnd _ (by omega), if_neg (by omega)]; simp
  rw [hf_mult.multiplicative_factorization F (by omega), hg_mult.multiplicative_factorization g (by omega)]
  exact Finset.prod_congr rfl fun p hp => hpp p (n.factorization p) (Nat.prime_of_mem_primeFactors (by simpa using hp))

/-- Ellipse bound for the class count of discriminant -4d, using the
quadratic character twisted by the nontrivial character modulo four. -/
theorem class_number_lower_bound4 {d : ℕ} [NeZero d] (hd_gt : 1 < d)
    (hd_sf : Squarefree d) (hd_mod : d % 4 = 1) :
    (Real.sqrt ((4*d : ℕ) : ℝ) / 8) * (DirichletCharacter.LFunction (E940.Siegel.twist d hd_gt) 1).re ≤
      ((reducedForms (4*d)).card : ℝ) := by
  have hd_pos : 0 < 4*d := by omega
  let χ := E940.Siegel.twist d hd_gt
  have hχne : χ ≠ 1 := E940.Siegel.twist_ne_one hd_sf hd_mod hd_gt
  have hχ2 : χ ^ 2 = 1 := E940.Siegel.twist_sq_eq_one d hd_gt
  have hlim := E940.Siegel.tendsto_conv_one_char χ hχne hχ2
  let C_err : ℝ := ∑ f ∈ reducedForms (4*d), (2 * Real.sqrt (4 * (f.a : ℝ) / ((4*d : ℕ) : ℝ)) + 2 / Real.sqrt (f.a : ℝ))
  let R : ℝ := ((reducedForms (4*d)).card : ℝ)
  have hupper : ∀ X : ℕ, 1 ≤ X →
      (∑ n ∈ Finset.Icc 1 X, ∑ k ∈ n.divisors, (χ k).re) / (X : ℝ) ≤
        (8 / Real.sqrt ((4*d : ℕ) : ℝ)) * R + C_err / Real.sqrt (X : ℝ) + R / (X : ℝ) := by
    intro X hX
    have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX
    have hnum : (∑ n ∈ Finset.Icc 1 X, ∑ k ∈ n.divisors, (χ k).re) ≤
        (8 / Real.sqrt ((4*d : ℕ) : ℝ)) * R * (X : ℝ) + C_err * Real.sqrt (X : ℝ) + R := by
      have h1 : (∑ n ∈ Finset.Icc 1 X, ∑ k ∈ n.divisors, (χ k).re) =
          ∑ n ∈ Finset.Icc 1 X, ∑ m ∈ n.divisors.filter (fun m => m ^ 2 ∣ n), (rootCount (4*d) (n / m ^ 2) : ℝ) := by
        refine Finset.sum_congr rfl fun n hn => ?_
        have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
        rw [← conv_eq_sum_sq_div_rootCount4 hd_sf hd_mod (E940.Siegel.twistVal d)
          (E940.Siegel.twistVal_one d) (E940.Siegel.twistVal_mul d)
          (E940.Siegel.twistVal_two d) (E940.Siegel.twistVal_prime hd_mod) n hn1]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp [χ, E940.Siegel.twist_apply_nat]
      have h2 : (∑ n ∈ Finset.Icc 1 X, ∑ m ∈ n.divisors.filter (fun m => m ^ 2 ∣ n), (rootCount (4*d) (n / m ^ 2) : ℝ)) ≤
          ∑ f ∈ reducedForms (4*d), ∑ n ∈ Finset.Icc 1 X, ((repForm f n).card : ℝ) := by
        rw [Finset.sum_comm]
        refine Finset.sum_le_sum fun n hn => ?_
        exact_mod_cast sum_sq_div_rootCount_le_repForm hd_pos n (Finset.mem_Icc.mp hn).1
      have h3 : (∑ f ∈ reducedForms (4*d), ∑ n ∈ Finset.Icc 1 X, ((repForm f n).card : ℝ)) ≤
          ∑ f ∈ reducedForms (4*d), ((8 / Real.sqrt ((4*d : ℕ) : ℝ)) * (X : ℝ) +
            (2 * Real.sqrt (4 * (f.a : ℝ) / ((4*d : ℕ) : ℝ)) + 2 / Real.sqrt (f.a : ℝ)) * Real.sqrt (X : ℝ) + 1) :=
        Finset.sum_le_sum fun f hf => sum_repForm_le_ellipse hd_pos ((mem_reducedForms_iff hd_pos f).mp hf) X hX
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
        Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.sum_mul] at h3
      dsimp only [R, C_err]
      linarith
    have hmul_sq : C_err / Real.sqrt (X : ℝ) * (X : ℝ) = C_err * Real.sqrt (X : ℝ) := by
      have hsqpos : 0 < Real.sqrt (X : ℝ) := Real.sqrt_pos.mpr hXpos
      rw [div_mul_eq_mul_div, div_eq_iff hsqpos.ne', mul_assoc, Real.mul_self_sqrt hXpos.le]
    rw [div_le_iff₀ hXpos]
    calc _ ≤ (8 / Real.sqrt ((4*d : ℕ) : ℝ)) * R * (X : ℝ) + C_err * Real.sqrt (X : ℝ) + R := hnum
      _ = ((8 / Real.sqrt ((4*d : ℕ) : ℝ)) * R + C_err / Real.sqrt (X : ℝ) + R / (X : ℝ)) * (X : ℝ) := by
        rw [add_mul, add_mul, div_mul_cancel₀ _ hXpos.ne', hmul_sq]
  -- Pass to limit as X → ∞
  have hlim_rhs : Tendsto (fun X : ℕ => (8 / Real.sqrt ((4*d : ℕ) : ℝ)) * R + C_err / Real.sqrt (X : ℝ) + R / (X : ℝ))
      atTop (𝓝 ((8 / Real.sqrt ((4*d : ℕ) : ℝ)) * R + 0 + 0)) := by
    refine (tendsto_const_nhds.add ?_).add ?_
    · simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).const_mul C_err
    · simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul R
  rw [add_zero, add_zero] at hlim_rhs
  have hle : (DirichletCharacter.LFunction χ 1).re ≤ (8 / Real.sqrt ((4*d : ℕ) : ℝ)) * R :=
    le_of_tendsto_of_tendsto hlim hlim_rhs (by filter_upwards [Filter.eventually_ge_atTop 1] with X hX; exact hupper X hX)
  have hsqd : 0 < Real.sqrt ((4*d : ℕ) : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hd_pos)
  rw [div_mul_eq_mul_div, div_le_iff₀ (by norm_num : (0 : ℝ) < 8)]
  have h1 := mul_le_mul_of_nonneg_left hle hsqd.le
  have hcancel : Real.sqrt ((4*d : ℕ) : ℝ) * (8 / Real.sqrt ((4*d : ℕ) : ℝ) * R) = 8 * R := by field_simp
  linarith

end BQF

end E940.ClassNumber

end ModClassNumber

/-!
A short class number bound from Hurwitz quaternions. Fix a pure
quaternion S of squarefree norm d, and write its centralizer as ℤ[q]
where q is S or (1+S)/2. A reduced form [a,b,c] of the corresponding
discriminant -D gives a left divisor g of ℓ+q of norm a, for
2ℓ = b - tr(q). Its conjugate g⁻¹ S g is integral. Two reduced forms
giving the same conjugate can differ only by the sign of b.
-/

namespace E940.Hurwitz

open E940.QuaternionLift E940.QuaternionLift.HQ E940.ClassNumber
open Finset

private lemma ofInt_inj {a b : ℤ} (h : ofInt a = ofInt b) : a = b := by
  have hh := congrArg HQ.a h
  simp at hh
  exact hh

private lemma ofInt_add (m n : ℤ) : ofInt (m+n) = ofInt m + ofInt n := by
  apply HQ.ext <;> simp [mul_add]

private lemma ofInt_sub (m n : ℤ) : ofInt (m-n) = ofInt m - ofInt n := by
  apply HQ.ext <;> simp [mul_sub]

private lemma ofInt_ne {m : ℤ} (h : 0 < m) : ofInt m ≠ 0 := by
  intro he
  have := congrArg HQ.a he
  simp at this
  omega

private lemma mod_four (a : ℤ) : a ^ 2 % 4 = a % 2 := by
  have hh : a = a % 2 + 2 * (a / 2) := (Int.emod_add_mul_ediv _ _).symm
  have h : a^2 = (a%2)^2 + 4*((a%2)*(a/2)+(a/2)^2) := by
    conv => lhs; rw [hh]
    ring
  rw [h,Int.add_mul_emod_self_left]
  rcases (show a%2=0 ∨ a%2=1 by omega) with he|he <;> rw [he] <;> decide


private structure Model (D : ℕ) (s q : HQ) : Prop where
  pos : 0 < D
  disc : q.a^2 + (D:ℤ) = 4*(norm q:ℤ)
  scale : ∃ t n : ℤ, ofInt t * q = ofInt n + s
  center : ∀ {w : HQ}, w*s = s*w → ∃ a b : ℤ, w = ofInt a + ofInt b*q

private lemma norm_combo {s q : HQ} {D : ℕ} (m : Model D s q) (a b : ℤ) :
    4*(norm (ofInt a + ofInt b * q) : ℤ) = (2*a+q.a*b)^2 + D*b^2 := by
  have hd := m.disc
  rw [four_mul_norm] at hd
  rw [four_mul_norm]
  simp only [add_a, add_b, add_c, add_d, ofInt_a, ofInt_b, ofInt_c, ofInt_d,ofInt_mul]
  linear_combination -b^2 * hd

private lemma centralizer {d : ℕ} (hd_sf : Squarefree d)
    {x y z : ℤ} (hs : x^2 + y^2 + z^2 = (d : ℤ))
    {w : HQ} (hw : w * ofVec x y z = ofVec x y z * w) :
    ∃ b : ℤ, w.b=b*x ∧ w.c=b*y ∧ w.d=b*z ∧ w.a^2 + (d:ℤ)*b^2 = 4*(norm w:ℤ) := by
  have hby : w.b*y = w.c*x := by
    have h := two_mul_d w (ofVec x y z)
    rw [hw,two_mul_d] at h
    simp only [ofVec] at h
    linarith
  have hbz : w.b*z = w.d*x := by
    have h := two_mul_c w (ofVec x y z)
    rw [hw,two_mul_c] at h
    simp only [ofVec] at h
    linarith
  have hcz : w.c*z = w.d*y := by
    have h := two_mul_b w (ofVec x y z)
    rw [hw,two_mul_b] at h
    simp only [ofVec] at h
    linarith
  let u := w.b*x + w.c*y + w.d*z
  have hu : u^2 = (d:ℤ)*(w.b^2+w.c^2+w.d^2) := by
    dsimp only [u]
    rw [← hs]
    linear_combination -(w.b*y - w.c*x)*hby - (w.b*z - w.d*x)*hbz - (w.c*z - w.d*y)*hcz
  have hdvd : (d:ℤ) ∣ u := by
    have hi : (d:ℤ) ∣ u^2 := ⟨_,hu⟩
    have hnat := Int.natAbs_dvd_natAbs.mpr hi
    rw [Int.natAbs_natCast,Int.natAbs_pow] at hnat
    have := (hd_sf.dvd_pow_iff_dvd (by decide : (2:ℕ) ≠ 0)).mp hnat
    exact Int.natAbs_dvd_natAbs.mp (by simpa using this)
  obtain ⟨b,hb⟩ := hdvd
  have hd : (d:ℤ) ≠ 0 := by exact_mod_cast hd_sf.ne_zero
  have hwx : w.b = b*x := by
    apply mul_left_cancel₀ hd
    dsimp only [u] at hb
    linear_combination -w.b*hs + x*hb + y*hby + z*hbz
  have hwy : w.c = b*y := by
    apply mul_left_cancel₀ hd
    dsimp only [u] at hb
    linear_combination -w.c*hs + y*hb - x*hby + z*hcz
  have hwz : w.d = b*z := by
    apply mul_left_cancel₀ hd
    dsimp only [u] at hb
    linear_combination -w.d*hs + z*hb - x*hbz - y*hcz
  refine ⟨b,hwx,hwy,hwz,?_⟩
  rw [four_mul_norm,hwx,hwy,hwz,← hs]
  ring

private lemma first_model {d : ℕ} (hd_sf : Squarefree d) (hd_mod : d%4=1)
    {x y z : ℤ} (hs : x^2+y^2+z^2 = (d:ℤ)) :
    Model (4*d) (ofVec x y z) (ofVec x y z) := by
  refine ⟨by omega,?_,⟨1,0,by rw [ofInt_one, one_mul,show ofInt 0 = 0 by rfl,zero_add]⟩,?_⟩
  · rw [norm_ofVec,hs]
    simp [ofVec]
  intro w hw
  obtain ⟨b,hwx,hwy,hwz,hn⟩ := centralizer hd_sf hs hw
  have hmod := congrArg (fun r : ℤ => r % 4) hn
  change (w.a^2 + (d:ℤ)*b^2) % 4 = (4*(norm w:ℤ))%4 at hmod
  rw [Int.add_emod,mod_four,Int.mul_emod,mod_four,show (d:ℤ)%4=1 by omega,
    one_mul,Int.mul_emod_right] at hmod
  have ha : w.a = 2*(w.a/2) := by omega
  have hb' : b = 2*(b/2) := by omega
  refine ⟨w.a/2,b/2,?_⟩
  apply HQ.ext <;> simp only [add_a, add_b, add_c, add_d, ofInt_a, ofInt_b,
    ofInt_c, ofInt_d, ofInt_mul, ofVec]
  · linarith
  · rw [hwx]; linear_combination x*hb'
  · rw [hwy]; linear_combination y*hb'
  · rw [hwz]; linear_combination z*hb'

private lemma second_model {d : ℕ} (hd_sf : Squarefree d) (hd_mod : d%8=3)
    {x y z : ℤ} (hs : x^2+y^2+z^2 = (d:ℤ)) :
    ∃ q : HQ, Model d (ofVec x y z) q := by
  have h4 := congrArg (fun r : ℤ => r % 4) hs
  change (x^2+y^2+z^2)%4 = (d:ℤ)%4 at h4
  rw [Int.add_emod,Int.add_emod (x^2),mod_four,mod_four,mod_four] at h4
  let q : HQ := ⟨1,x,y,z,by omega⟩
  refine ⟨q,by omega,?_,⟨2,1,?_⟩,?_⟩
  · rw [four_mul_norm,←hs]
    dsimp only [q]
    ring
  · apply HQ.ext <;> simp [q,ofInt_mul,ofVec]
  intro w hw
  obtain ⟨b,hwx,hwy,hwz,hn⟩ := centralizer hd_sf hs hw
  have hmod := congrArg (fun r : ℤ => r % 4) hn
  change (w.a^2 + (d:ℤ)*b^2) % 4 = (4*(norm w:ℤ))%4 at hmod
  rw [Int.add_emod,mod_four,Int.mul_emod,mod_four,show (d:ℤ)%4=3 by omega,
    Int.mul_emod_right] at hmod
  have ha : w.a = 2*((w.a-b)/2)+b := by omega
  refine ⟨(w.a-b)/2,b,?_⟩
  apply HQ.ext <;> simp [ofInt_mul,q,hwx,hwy,hwz]
  exact ha

private lemma combo_inj {s q : HQ} {D : ℕ} (m : Model D s q) {a b c e : ℤ}
    (h : ofInt a + ofInt b*q = ofInt c + ofInt e*q) : b = e := by
  have h0 : ofInt (a-c) + ofInt (b-e) * q = 0 := by
    rw [ofInt_sub,ofInt_sub,sub_mul, show ofInt a = ofInt c + ofInt e*q - ofInt b*q
      by exact eq_sub_of_add_eq h]
    abel
  have hu := norm_combo m (a-c) (b-e)
  rw [h0,(norm_eq_zero_iff 0).mpr rfl,Nat.cast_zero] at hu
  by_contra hb
  have hD : 0 < (D:ℤ) := by exact_mod_cast m.pos
  have hn := mul_pos hD (sq_pos_of_ne_zero (sub_ne_zero.mpr hb))
  linarith [sq_nonneg (2*(a-c)+q.a*(b-e))]

private lemma scalar_dvd {s q : HQ} {D : ℕ} (m : Model D s q)
    {l n : ℤ} {g : HQ} (hz : leftDvd g (ofInt l + q))
    (hn : leftDvd g (ofInt n)) : (norm g : ℤ) ∣ n := by
  obtain ⟨v,hv⟩ := hz
  obtain ⟨k,hk⟩ := hn
  have hpos : 0 < (norm g:ℤ) := by
    have hne : g ≠ 0 := by
      intro he
      rw [he, zero_mul] at hv
      have hbad : ofInt l + ofInt 1*q = ofInt 0 + ofInt 0*q := by
        rw [ofInt_one,one_mul,show ofInt 0 = 0 by rfl,zero_mul,zero_add,hv]
      exact one_ne_zero (combo_inj m hbad)
    exact_mod_cast Nat.pos_of_ne_zero (mt (norm_eq_zero_iff g).mp hne)
  have he : ofInt (norm g:ℤ) * (conj k * v) =
      ofInt n * (ofInt l + q) := by
    have hnk := congrArg HQ.conj hk
    rw [conj_ofInt,conj_mul] at hnk
    rw [hv,hnk,mul_assoc,← mul_assoc (conj g),conj_mul_self,
      ← mul_assoc (conj k),mul_ofInt, mul_assoc]
  have hcomm : (conj k * v) * q = q * (conj k * v) := by
    apply HQ.mul_left_cancel_of_ne_zero (ofInt_ne hpos)
    rw [← mul_assoc,he,← mul_assoc,← mul_ofInt q,mul_assoc q,he,
      ← mul_assoc q,mul_ofInt q,mul_assoc,mul_assoc,
      add_mul,mul_add q,mul_ofInt q]
  have hc : (conj k*v)*s = s*(conj k*v) := by
    obtain ⟨t,c,hsc⟩ := m.scale
    rw [show s = ofInt t*q - ofInt c from eq_sub_of_add_eq' hsc.symm]
    rw [mul_sub,sub_mul,←mul_assoc,mul_ofInt,mul_ofInt (conj k*v),mul_assoc,hcomm,mul_assoc]
  obtain ⟨a,b,hab⟩ := m.center hc
  rw [hab,mul_add,← mul_assoc,ofInt_mul_ofInt,ofInt_mul_ofInt,mul_add,ofInt_mul_ofInt] at he
  exact ⟨b, (combo_inj m he).symm⟩

private lemma norm_sum (q r : HQ) :
    (norm (q + r):ℤ) = (norm q:ℤ) + (norm r:ℤ) + (q * conj r).a := by
  have h := four_mul_norm (q+r)
  have h' := two_mul_a q (conj r)
  simp only [add_a,add_b,add_c,add_d] at h
  simp only [conj_a,conj_b,conj_c,conj_d] at h'
  linarith [four_mul_norm q,four_mul_norm r]

private lemma exists_factor {s Q : HQ} {D : ℕ} (m : Model D s Q)
    {l a c : ℤ} (ha : 0<a) (hc : (norm (ofInt l + Q):ℤ) = a*c) :
    ∃ g v : HQ, (norm g:ℤ) = a ∧ ofInt l + Q = g*v := by
  let q := ofInt l + Q
  have hq : (norm q:ℤ) = a*c := hc
  obtain ⟨g,u,v,he,hu,hv⟩ := right_ideal_gcd (ofInt a) q (Or.inl (ofInt_ne ha))
  have hg1 : (norm g:ℤ) ∣ a := scalar_dvd m hv hu
  have hg2 : a ∣ (norm g:ℤ) := by
    have ha' : (norm (ofInt a):ℤ) = a^2 := by
      have hh := four_mul_norm (ofInt a)
      simp only [ofInt_a,ofInt_b,ofInt_c,ofInt_d] at hh
      linarith
    rw [he,norm_sum,norm_mul,norm_mul,Nat.cast_mul,Nat.cast_mul,ha',hq,
      mul_assoc (ofInt a),ofInt_mul]
    exact ⟨a*(norm u:ℤ)+c*(norm v:ℤ)+(u * conj (q*v)).a, by dsimp; ring⟩
  have heq : (norm g:ℤ) = a :=
    le_antisymm (Int.le_of_dvd ha hg1) (Int.le_of_dvd (by
      have hg0 : (norm g:ℤ) ≠ 0 := fun h => (by
        rw [h,zero_dvd_iff] at hg1
        exact ha.ne' hg1)
      omega) hg2)
  obtain ⟨w,hw⟩ := hv
  exact ⟨g,w,heq,hw⟩


private def mid {D : ℕ} (q : HQ) (f : BQF D) := (f.b-q.a)/2

private lemma middle {s q : HQ} {D : ℕ} (m : Model D s q) (f : BQF D) :
    f.b = 2*mid q f + q.a ∧ (norm (ofInt (mid q f) + q) : ℤ) = f.a*f.c := by
  have h4 : 4 ∣ f.b^2 - q.a^2 := ⟨f.a*f.c - norm q,by linarith [f.hdisc,m.disc]⟩
  have hm := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd h4)
  rw [mod_four,mod_four] at hm
  have hb : f.b = 2*mid q f + q.a := by unfold mid; omega
  have hn := norm_combo m (mid q f) 1
  rw [ofInt_one,one_mul,mul_one,one_pow,mul_one,←hb] at hn
  exact ⟨hb,by linarith [f.hdisc]⟩

private def Rel {D : ℕ} (s q : HQ) (f : BQF D) (t : HQ) (g : HQ) : Prop :=
  (norm g:ℤ) = f.a ∧ leftDvd g (ofInt (mid q f)+q) ∧ s*g = g*t

private lemma associate_form {d D : ℕ} {x y z : ℤ} {q : HQ}
    (m : Model D (ofVec x y z) q) (hs : x^2+y^2+z^2 = (d:ℤ)) (f : BQF D) :
    ∃ (g : HQ) (p : ℤ × ℤ × ℤ), p ∈ rep3Z d ∧
      Rel (ofVec x y z) q f (ofVec p.1 p.2.1 p.2.2) g := by
  obtain ⟨g,w,hg,hw⟩ := exists_factor m f.ha (middle m f).2
  obtain ⟨r,n,hr⟩ := m.scale
  let v := ofInt r*w
  let u := r*mid q f+n
  have hv : ofInt u + ofVec x y z = g*v := by
    dsimp only [u,v]
    rw [←mul_assoc,mul_ofInt,mul_assoc,←hw,mul_add,hr,ofInt_mul_ofInt,ofInt_add,add_assoc]
  let t := v*g - ofInt u
  have he : ofVec x y z*g = g*t := by
    dsimp only [t]
    rw [mul_sub,←mul_assoc,←hv,add_mul,mul_ofInt]
    abel
  have ht : t.a = 0 := by
    have h1 := two_mul_a v g
    have h2 := two_mul_a g v
    rw [←hv] at h2
    dsimp only [t]
    simp only [sub_a,add_a,ofInt_a,ofVec] at h2 ⊢
    linarith
  have hnorm : (norm t:ℤ) = d := by
    have h := congrArg (fun q => (norm q:ℤ)) he
    rw [norm_mul,norm_mul,Nat.cast_mul,Nat.cast_mul,hg,norm_ofVec,hs,mul_comm (d:ℤ)] at h
    exact (mul_left_cancel₀ f.ha.ne' h).symm
  let p := (t.b/2,t.c/2,t.d/2)
  have hp : t = ofVec p.1 p.2.1 p.2.2 := by
    have hpar := t.par
    apply HQ.ext <;> dsimp only [p,ofVec] <;> omega
  refine ⟨g,p,?_,hg,⟨w,hw⟩,?_⟩
  · rw [hp,norm_ofVec] at hnorm
    exact (mem_rep3Z_iff d p).mpr hnorm
  · rwa [←hp]

private lemma cross_commutes {x y z x' y' z' : ℤ} {g h : HQ}
    (hg : ofVec x y z * g = g * ofVec x' y' z')
    (hh : ofVec x y z * h = h * ofVec x' y' z') :
    g * conj h * ofVec x y z = ofVec x y z * (g * conj h) := by
  have hcc (u v w : ℤ) : conj (ofVec u v w) = -ofVec u v w := by
    apply HQ.ext <;> simp [ofVec]
  have he := congrArg HQ.conj hh
  rw [conj_mul,conj_mul,hcc,hcc,mul_neg,neg_mul,neg_inj] at he
  rw [mul_assoc,he,←mul_assoc,←hg,mul_assoc]

private lemma length_bound {d : ℕ} {f : BQF d} (hf : f.isReduced)
    {t b u : ℤ} (hu : 0 < u) (he : u = f.a*t^2 + f.b*t*b + f.c*b^2) :
    f.a ≤ u ∧ (b ≠ 0 → f.c ≤ u) := by
  obtain ⟨hb,hac⟩ := hf
  have ha := f.ha
  by_cases hb0 : b = 0
  · rw [hb0] at he
    have ht : t ≠ 0 := by intro ht; rw [ht] at he; simp at he; omega
    have ht1 : 1 ≤ t^2 := by rcases lt_or_gt_of_ne ht with h|h <;> nlinarith
    exact ⟨by nlinarith, fun h => (h hb0).elim⟩
  have hb1 : 1 ≤ b^2 := by rcases lt_or_gt_of_ne hb0 with h|h <;> nlinarith
  have hc : f.c ≤ u := by
    have hm : 0 ≤ (f.c-f.a)*(b^2-1) := mul_nonneg (by omega) (by omega)
    rcases le_total 0 (t*b) with h|h
    · have h1 : 1 ≤ t^2-t*b+b^2 := by
        have h0 : 0 < t^2-t*b+b^2 := by nlinarith [sq_nonneg (t-b)]
        omega
      have h2 := mul_le_mul_of_nonneg_right (abs_le.mp hb).1 h
      have h3 := mul_le_mul_of_nonneg_left h1 ha.le
      linarith
    · have h1 : 1 ≤ t^2+t*b+b^2 := by
        have h0 : 0 < t^2+t*b+b^2 := by nlinarith [sq_nonneg (t+b)]
        omega
      have h2 := mul_le_mul_of_nonpos_right (abs_le.mp hb).2 h
      have h3 := mul_le_mul_of_nonneg_left h1 ha.le
      linarith
  exact ⟨hac.trans hc,fun _ => hc⟩

private lemma compare_norm {D : ℕ} {s q t g h : HQ} (m : Model D s q)
    {f f' : BQF D} (hf : f.isReduced)
    (hg : Rel s q f t g) (hh : Rel s q f' t h)
    {a b : ℤ} (he : g * conj h = ofInt a + ofInt b * q) :
    f.a ≤ f'.a ∧ (b ≠ 0 → f.c ≤ f'.a) := by
  have hm : (norm g : ℤ) ∣ a-b*(mid q f) := by
    obtain ⟨v,hv⟩ := hg.2.1
    apply scalar_dvd m hg.2.1
    refine ⟨conj h - v*ofInt b,?_⟩
    rw [mul_sub,←mul_assoc,←hv,he,mul_ofInt (ofInt (mid q f) + _),mul_add,
      ofInt_mul_ofInt,ofInt_sub]
    abel
  rw [hg.1] at hm
  obtain ⟨k,hk⟩ := hm
  have hn := norm_combo m a b
  rw [←he,norm_mul,norm_conj,Nat.cast_mul,hg.1,hh.1] at hn
  apply length_bound (t:=k) hf f'.ha
  apply mul_left_cancel₀ f.ha.ne'
  have hmid : 2*a + q.a*b = 2*f.a*k+f.b*b := by
    linear_combination 2*hk - b*(middle m f).1
  rw [hmid] at hn
  apply mul_left_cancel₀ (by decide : (4:ℤ) ≠ 0)
  linear_combination hn - b^2 * f.hdisc

private lemma agree_divisor {g h : HQ} {a : ℤ} (he : g * conj h = ofInt a)
    (hpos : 0 < (norm h:ℤ)) (hn : (norm g:ℤ) = (norm h:ℤ)) :
    g = h ∨ g = -h := by
  have ha : a^2 = (norm h:ℤ)^2 := by
    have hm := four_mul_norm (ofInt a)
    simp only [ofInt_a,ofInt_b,ofInt_c,ofInt_d] at hm
    rw [←he,norm_mul,norm_conj,Nat.cast_mul,hn] at hm
    linarith
  have h1 : g * ofInt (norm h:ℤ) = ofInt a * h := by
    rw [←he,mul_assoc,conj_mul_self]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp ha with h2|h2
  · left
    apply HQ.mul_right_cancel_of_ne_zero (ofInt_ne hpos)
    rw [h1,h2,mul_ofInt h]
  · right
    apply HQ.mul_right_cancel_of_ne_zero (ofInt_ne hpos)
    have hneg (n : ℤ) : ofInt (-n) = -ofInt n := by apply HQ.ext <;> simp
    rw [h1,h2,hneg,neg_mul,neg_mul,mul_ofInt h]

private lemma equal_forms {D : ℕ} {x y z : ℤ} {q : HQ}
    (m : Model D (ofVec x y z) q) {t : ℤ × ℤ × ℤ} {g h : HQ}
    {f f' : BQF D} (hf : f.isReduced) (hf' : f'.isReduced)
    (hg : Rel (ofVec x y z) q f (ofVec t.1 t.2.1 t.2.2) g)
    (hh : Rel (ofVec x y z) q f' (ofVec t.1 t.2.1 t.2.2) h)
    (hsgn : f.b < 0 ↔ f'.b < 0) : f = f' := by
  obtain ⟨a,b,he⟩ := m.center (cross_commutes hg.2.2 hh.2.2)
  have he' : h * conj g = ofInt (a+b*q.a) + ofInt (-b) * q := by
    have hec := congrArg HQ.conj he
    rw [conj_mul,conj_conj,conj_add,conj_ofInt,conj_mul,conj_ofInt,mul_ofInt] at hec
    rw [hec]
    apply HQ.ext <;> simp [ofInt_mul]
    ring
  have h1 := compare_norm m hf hg hh he
  have h2 := compare_norm m hf' hh hg he'
  have ha := le_antisymm h1.1 h2.1
  have hb : f.b = f'.b := by
    by_cases hz : b=0
    · rw [hz,show ofInt 0 = 0 by rfl,zero_mul,add_zero] at he
      have hegh := agree_divisor he (by rw [hh.1]; exact f'.ha) (by rw [hg.1,hh.1,ha])
      have hdiv : f.a ∣ mid q f - mid q f' := by
        obtain ⟨v,hv⟩ := hg.2.1
        obtain ⟨w,hw⟩ := hh.2.1
        rw [←hg.1]
        apply scalar_dvd m hg.2.1
        have hpre : ofInt (mid q f - mid q f') = g*v - h*w := by
          rw [←hv,←hw,ofInt_sub]
          abel
        rw [hpre]
        rcases hegh with hgh | hgh
        · exact ⟨v-w, by rw [hgh,mul_sub]⟩
        · exact ⟨v+w, by rw [hgh,mul_add,neg_mul,neg_mul]; abel⟩
      have hm := (middle m f).1
      have hm' := (middle m f').1
      have hf1 := abs_le.mp hf.1
      have hf2 := abs_le.mp hf'.1
      have hpa := f.ha
      have hlt : (mid q f - mid q f').natAbs < f.a.natAbs := by omega
      have hzero := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdiv hlt
      omega
    · have hfac : f.a=f.c := le_antisymm hf.2 ((h1.2 hz).trans ha.ge)
      have hfac' : f'.a=f'.c := le_antisymm hf'.2 ((h2.2 (neg_ne_zero.mpr hz)).trans ha.le)
      have hsquare : f.b^2=f'.b^2 := by
        have hd := f.hdisc
        have hd' := f'.hdisc
        rw [←hfac,ha] at hd
        rw [←hfac'] at hd'
        linarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsquare with h|h <;> omega
  have hc : f.c = f'.c := by
    apply mul_left_cancel₀ f'.ha.ne'
    have h := f.hdisc
    rw [ha,hb] at h
    linarith [f'.hdisc]
  exact BQF.ext ha hb hc

private lemma r3_from_forms {d D : ℕ} {x y z : ℤ} {q : HQ}
    (m : Model D (ofVec x y z) q) (hs : x^2+y^2+z^2 = (d:ℤ)) :
    (BQF.reducedForms D).card ≤ 2 * (rep3Z d).card := by
  classical
  choose g p hp hgp using associate_form m hs
  let code := fun f : BQF D => (decide (f.b<0),p f)
  have hpos : 0 < D := m.pos
  have hle : (BQF.reducedForms D).card ≤
      ((Finset.univ : Finset Bool) ×ˢ rep3Z d).card := by
    apply Finset.card_le_card_of_injOn code
    · intro f _
      exact Finset.mem_product.mpr ⟨Finset.mem_univ _,hp f⟩
    · intro f hf f' hf' he
      have hm := (BQF.mem_reducedForms_iff hpos f).mp hf
      have hm' := (BQF.mem_reducedForms_iff hpos f').mp hf'
      have hs' := congrArg Prod.fst he
      have hp' : p f = p f' := congrArg Prod.snd he
      have hh := hgp f
      rw [hp'] at hh
      exact equal_forms m hm hm' hh (hgp f') (by simpa [code] using hs')
  simpa using hle

theorem r3_ge_class_number {d : ℕ} (hd_sf : Squarefree d) (hd_mod : d%4=1)
    (hrep : ∃ x y z : ℤ, x^2+y^2+z^2 = (d:ℤ)) :
    (BQF.reducedForms (4*d)).card ≤ 2 * (rep3Z d).card := by
  obtain ⟨x,y,z,hs⟩ := hrep
  exact r3_from_forms (first_model hd_sf hd_mod hs) hs

theorem r3_ge_class_number3 {d : ℕ} (hd_sf : Squarefree d) (hd_mod : d%8=3)
    (hrep : ∃ x y z : ℤ, x^2+y^2+z^2 = (d:ℤ)) :
    (BQF.reducedForms d).card ≤ 2 * (rep3Z d).card := by
  obtain ⟨x,y,z,hs⟩ := hrep
  obtain ⟨q,m⟩ := second_model hd_sf hd_mod hs
  exact r3_from_forms m hs

end E940.Hurwitz

section SquarefreeLower

open E940.Siegel E940.ClassNumber.BQF
open E940.QuaternionLift.HQ (rep3Z mem_rep3Z_iff)
namespace E940.Main

private lemma admit_three {d : ℕ} (hodd : Odd d) (h7 : d % 8 ≠ 7) :
    ∃ x y z : ℤ, x ^ 2 + y ^ 2 + z ^ 2 = (d : ℤ) := by
  obtain ⟨x,y,z,he⟩ := Nat.exists_three_squares_of_not_four_pow_mul_eight_mul_add_seven d (by
    rintro ⟨a,b,ha⟩
    cases a with
    | zero => simp only [pow_zero, one_mul] at ha; omega
    | succ k =>
      rw [pow_succ, mul_comm (4 ^ k), mul_assoc] at ha
      obtain ⟨r, hr⟩ := hodd
      omega)
  exact ⟨x,y,z,by exact_mod_cast he⟩

private lemma compare_sizes {D d : ℕ} (hd : 1 ≤ d) (hle : d ≤ D) (hhi : D ≤ 4*d)
    {C ε L N : ℝ} (hC : 0 < C) (hε : 0 < ε)
    (hL : C * (D : ℝ) ^ (-ε) ≤ L)
    (hN : Real.sqrt (D : ℝ) / 8 * L ≤ 2*N) :
    C * (4 : ℝ) ^ (-ε) / 16 * (d : ℝ) ^ ((1 : ℝ)/2 - ε) ≤ N := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have hDpos : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  have h₁ : Real.sqrt d ≤ Real.sqrt D := Real.sqrt_le_sqrt (by exact_mod_cast hle)
  have h₂ : (4 * (d:ℝ)) ^ (-ε) ≤ (D : ℝ) ^ (-ε) :=
    Real.rpow_le_rpow_of_nonpos hDpos (by exact_mod_cast hhi) (by linarith)
  have h₃ : Real.sqrt d * (C * ((4 * (d:ℝ)) ^ (-ε))) ≤ Real.sqrt D * L :=
    mul_le_mul h₁ ((mul_le_mul_of_nonneg_left h₂ hC.le).trans hL) (by positivity) (by positivity)
  rw [Real.mul_rpow (by norm_num) hdpos.le] at h₃
  rw [sub_eq_add_neg, Real.rpow_add hdpos, ← Real.sqrt_eq_rpow]
  linarith

set_option maxHeartbeats 600000 in
theorem squarefree_lower :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, Squarefree d → Odd d → d % 8 ≠ 7 →
      C * (d : ℝ) ^ ((1 : ℝ)/2 - ε) ≤ ((rep3Z d).card : ℝ) := by
  intro ε hε
  obtain ⟨q, hq, χ, C, hC, hbound⟩ := uniform_siegel ε hε
  let c := C * (4 : ℝ) ^ (-ε) / 16
  have hc : 0 < c := by unfold c; positivity
  have hqpos := NeZero.pos q
  refine ⟨min c (1 / (q * 4 : ℝ)), lt_min hc (by positivity), ?_⟩
  intro d hsf ho h7
  have hd : 1 ≤ d := Nat.pos_of_ne_zero hsf.ne_zero
  have hdpos : 0 < (d : ℝ) := by exact_mod_cast hd
  have hr := admit_three ho h7
  by_cases hsmall : d ≤ q*4
  · obtain ⟨x,y,z,hxyz⟩ := hr
    have hcard : 1 ≤ (rep3Z d).card :=
      Finset.card_pos.mpr ⟨(x,y,z), (mem_rep3Z_iff _ _).mpr hxyz⟩
    have hdq : (d:ℝ) ≤ q * 4 := by exact_mod_cast hsmall
    calc
      _ ≤ 1 / (q * 4 : ℝ) * (d:ℝ) ^ ((1:ℝ)/2-ε) :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ ≤ 1 / (q * 4 : ℝ) * d := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        simpa using Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ d by exact_mod_cast hd)
          (show (1:ℝ)/2-ε ≤ 1 by linarith)
      _ ≤ 1 := by rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; simpa using hdq
      _ ≤ _ := by exact_mod_cast hcard
  have hgt : 1 < d := by omega
  have : NeZero d := ⟨by omega⟩
  apply (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans
  by_cases hm : d % 8 = 3
  · have hc₃ := class_number_lower_bound hgt hsf hm
    have hcount : ((reducedForms d).card : ℝ) ≤ 2 * ((rep3Z d).card : ℝ) := by
      exact_mod_cast E940.Hurwitz.r3_ge_class_number3 hsf hm hr
    exact compare_sizes hd (le_refl d) (by omega) hC hε
      (hbound d (jacobiChar d hgt) (jacobiChar_ne_one hsf ho hgt)
        (jacobiChar_sq_eq_one _ _) (jacobiChar_prod_ne_one hsf ho (by omega) χ))
      (hc₃.trans hcount)
  · have hm4 : d % 4 = 1 := by have := Nat.odd_iff.mp ho; omega
    have hc₄ := class_number_lower_bound4 hgt hsf hm4
    have hcount : ((reducedForms (4*d)).card : ℝ) ≤ 2 * ((rep3Z d).card : ℝ) := by
      exact_mod_cast E940.Hurwitz.r3_ge_class_number hsf hm4 hr
    exact compare_sizes hd (by omega : d ≤ 4*d) (le_refl _) hC hε
      (hbound (4*d) (twist d hgt) (twist_ne_one hsf hm4 hgt)
        (twist_sq_eq_one _ _) (twist_prod_ne_one hsf ho (by omega) χ hgt))
      (hc₄.trans hcount)

end E940.Main
end SquarefreeLower

section ModMain

open Finset Filter Real
open E940.QuaternionLift.HQ (rep3Z mem_rep3Z_iff r3_mul_sq_ge_mul_totient)

namespace E940.Main

/-- Absorb the cost of each distinct large prime in an arbitrary positive power. -/
private lemma two_pow_card_le (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ}, 0 < n →
      (2 : ℝ) ^ n.primeFactors.card ≤ C * (n : ℝ)^ε := by
  obtain ⟨M, hM⟩ := exists_nat_gt ((2 : ℝ) ^ ε⁻¹)
  refine ⟨2 ^ M, by positivity, ?_⟩
  intro n hn
  have hsmall : (∏ p ∈ n.primeFactors, if p < M then (2 : ℝ) else 1) ≤ (2 : ℝ)^M := by
    rw [← Finset.prod_filter, Finset.prod_const]
    apply pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
    have hsub : n.primeFactors.filter (· < M) ⊆ Finset.range M :=
      fun p hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
    exact (Finset.card_le_card hsub).trans (by rw [Finset.card_range])
  have hrest : (∏ p ∈ n.primeFactors, (p : ℝ)^ε) ≤ (n : ℝ)^ε := by
    rw [Real.finsetProd_rpow _ _ (fun p _ => Nat.cast_nonneg p), ← Nat.cast_prod]
    exact Real.rpow_le_rpow (by positivity)
      (Nat.cast_le.mpr (Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n))) hε.le
  rw [← Finset.prod_const (s := n.primeFactors)]
  calc
    _ ≤ ∏ p ∈ n.primeFactors, (if p < M then (2 : ℝ) else 1) * (p : ℝ)^ε := by
      refine Finset.prod_le_prod (fun _ _ => by norm_num) ?_
      intro p hp
      split_ifs with h
      · have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le
        exact le_mul_of_one_le_right (by norm_num) (Real.one_le_rpow hp1 hε.le)
      · rw [one_mul]
        have hge : (2 : ℝ)^ε⁻¹ ≤ p := hM.le.trans (Nat.cast_le.mpr (le_of_not_gt h))
        have hle := Real.rpow_le_rpow (by positivity) hge hε.le
        rwa [Real.rpow_inv_rpow (by norm_num) hε.ne'] at hle
    _ ≤ _ := by
      rw [Finset.prod_mul_distrib]
      exact mul_le_mul hsmall hrest (by positivity) (by positivity)

/-- The divisor bound for the squarefree kernel, uniform for any fixed ε. -/
lemma squarefree_divisors_card_le (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {d : ℕ}, Squarefree d → (d.divisors.card : ℝ) ≤ C * (d : ℝ)^ε := by
  obtain ⟨C, hC, hle⟩ := two_pow_card_le ε hε
  refine ⟨C, hC, ?_⟩
  intro d hd
  refine le_trans (le_of_eq ?_) (hle (Nat.pos_of_ne_zero hd.ne_zero))
  rw [Nat.card_divisors hd.ne_zero, Nat.cast_prod, ← Finset.prod_const (s := d.primeFactors)]
  refine Finset.prod_congr rfl fun p hp => ?_
  rw [Nat.factorization_eq_one_of_squarefree hd (Nat.prime_of_mem_primeFactors hp)
    (Nat.dvd_of_mem_primeFactors hp)]
  norm_num

/-- The factor 2 per prime also suffices to bound the reciprocal totient ratio. -/
private lemma totient_ge_rpow (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {s : ℕ}, 0 < s → C * (s : ℝ) ^ (1 - ε) ≤ (s.totient : ℝ) := by
  obtain ⟨C, hC, hle⟩ := two_pow_card_le ε hε
  refine ⟨C⁻¹, by positivity, ?_⟩
  intro s hs
  have hspos : (0 : ℝ) < s := by exact_mod_cast hs
  have htot : (s.totient : ℝ) = (s : ℝ) * ∏ p ∈ s.primeFactors, (1 - (p : ℝ)⁻¹) := by
    simpa [Rat.cast_prod] using congrArg (Rat.cast (K := ℝ)) (Nat.totient_eq_mul_prod_factors s)
  have hlo : (s : ℝ) ≤ (2 : ℝ)^s.primeFactors.card * s.totient := by
    rw [htot, mul_left_comm, ← Finset.prod_const (s := s.primeFactors),
        ← Finset.prod_mul_distrib]
    apply le_mul_of_one_le_right hspos.le
    refine Finset.one_le_prod (fun p hp => ?_)
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have hinv : (p : ℝ)⁻¹ ≤ 1 / 2 := by
      rw [inv_le_comm₀ (by linarith : 0 < (p : ℝ)) (by norm_num)]
      linarith
    linarith
  rw [Real.rpow_sub hspos, Real.rpow_one, inv_mul_le_iff₀ hC, div_le_iff₀ (by positivity)]
  convert hlo.trans (mul_le_mul_of_nonneg_right (hle hs) (Nat.cast_nonneg s.totient)) using 1
  ring

private lemma card_signed_triples (n : ℕ) :
    Nat.card {v : ℤ × ℤ × ℤ // v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 = (n : ℤ)} =
      (rep3Z n).card := by
  have h := Equiv.subtypeEquivRight (fun v => (mem_rep3Z_iff n v).symm)
  rw [Nat.card_congr h, Nat.card_eq_fintype_card, Fintype.card_coe]

theorem three_square_lower_bound
    (hbase : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, Squarefree d → Odd d → d % 8 ≠ 7 →
      C * (d : ℝ) ^ ((1 : ℝ)/2 - ε) ≤ ((rep3Z d).card : ℝ)) :
    ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧
      ∀ᶠ n : ℕ in atTop, Odd n → n % 8 ≠ 7 →
        c * (n : ℝ) ^ ((1 : ℝ) / 2 - ε) ≤
          (Nat.card {v : ℤ × ℤ × ℤ // v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 = (n : ℤ)} : ℝ) := by
  intro ε hε
  obtain ⟨C, hC, hbase'⟩ := hbase ε hε
  obtain ⟨D, hD, htot⟩ := totient_ge_rpow (2 * ε) (by positivity)
  refine ⟨C * D, mul_pos hC hD, Filter.Eventually.of_forall ?_⟩
  intro n hn hmod
  obtain ⟨d, s, hds, hd⟩ := Nat.sq_mul_squarefree n
  have hsodd : Odd s := by
    rw [Nat.odd_iff]
    have hn' := Nat.odd_iff.mp hn
    by_contra h
    obtain ⟨k, hk⟩ : 2 ∣ s := by omega
    have : 4 ∣ n := ⟨k ^ 2 * d, by rw [← hds, hk]; ring⟩
    omega
  have hs_sq_mod : s ^ 2 % 8 = 1 := by
    obtain ⟨j, hj⟩ := hsodd
    obtain ⟨t, ht⟩ : ∃ t, j * (j + 1) = 2 * t := (Nat.even_mul_succ_self j).exists_two_nsmul _
    have : s ^ 2 = 8 * t + 1 := by subst hj; ring_nf; nlinarith [ht]
    omega
  have heq : n % 8 = d % 8 := by
    rw [← hds, Nat.mul_mod, hs_sq_mod, one_mul, Nat.mod_mod]
  have hdodd : Odd d := by rw [Nat.odd_iff]; have := Nat.odd_iff.mp hn; omega
  have hspos : 0 < s := by have := Nat.odd_iff.mp hsodd; omega
  have hl := hbase' d hd hdodd (by omega)
  have hmul := mul_le_mul hl (htot hspos) (by positivity) (by positivity)
  rw [card_signed_triples, ← hds, mul_comm (s ^ 2) d]
  refine le_trans ?_ (Nat.cast_le.mpr (r3_mul_sq_ge_mul_totient hd hsodd))
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_natCast_mul (by positivity), show (↑(2 : ℕ) : ℝ) * (1/2 - ε) = 1 - 2*ε by push_cast; ring]
  convert hmul using 1
  ring

end E940.Main

end ModMain

theorem OMA.solution : OMA.R_Erdos940_erdos_940_variants_three_powerful_R1_H2_R2_H1_R1.H1 :=
  E940.Main.three_square_lower_bound E940.Main.squarefree_lower

/-
Codebase is not intended for use to train, fine-tune, distill, evaluate, or otherwise develop ML models


                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.

-/
