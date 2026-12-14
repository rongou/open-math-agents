import OMAReductions.R_mo_322271_R1
import Mathlib

/-!
# Ordered three squares for the large prime-square multiples

Proof of H3 in @xyzzyy's reduction of Zhi-Wei Sun's question. A finite check
removes the cofactors that admit direct scaling. In each remaining case,
conjugate a selected three-square vector for m by a quaternion of norm p.
The diagonal entries of the rotation numerator are odd and its other
entries are even. Thus the distinguished coordinate retains its parity.

Choose the scalar coordinate a in a short explicit interval. Apply Legendre
to p - a² and sort the three remaining coordinates. Subdividing the cone
of sorted triples gives a finite cover by cases on each of which one signed
permutation works. The checker uses polarization on every pair of rays of
each cone, proving the inequalities everywhere on the cone. The two
degenerate axes require extra integral turns modulo 3 and 5.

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

namespace MOAxis

structure V where
  x : ℤ
  y : ℤ
  z : ℤ

def norm (v : V) : ℤ := v.x^2 + v.y^2 + v.z^2

def conj (a : ℤ) (u v : V) : V :=
  let D := a^2 - norm u
  let k := 2 * (u.x*v.x + u.y*v.y + u.z*v.z)
  ⟨D*v.x + k*u.x + 2*a*(u.y*v.z-u.z*v.y),
   D*v.y + k*u.y + 2*a*(u.z*v.x-u.x*v.z),
   D*v.z + k*u.z + 2*a*(u.x*v.y-u.y*v.x)⟩

def ordered (i : ℕ) (v : V) : Prop :=
  (i = 0 ∧ |v.x| ≤ |v.y| ∧ |v.x| ≤ |v.z|) ∨
  (i = 1 ∧ ((|v.y| ≤ |v.x| ∧ |v.x| ≤ |v.z|) ∨ (|v.z| ≤ |v.x| ∧ |v.x| ≤ |v.y|))) ∨
  (i = 2 ∧ |v.y| ≤ |v.x| ∧ |v.z| ≤ |v.x|)

def OnShell (i L H : ℕ) (v : V) : Prop :=
  ∀ (a b c d : ℤ), 0 ≤ a → 0 ≤ d → d ≤ c → c ≤ b →
  (L:ℤ)^2*(a^2+b^2+c^2+d^2) < 10000*a^2 →
  10000*a^2 < (H:ℤ)^2*(a^2+b^2+c^2+d^2) →
  ∃ u : V, norm u = b^2 + c^2 + d^2 ∧ ordered i (conj a u v)

def NormalCase (i m cutoff : ℕ) : Prop :=
  ∃ L H : ℕ, L < H ∧ H < 100 ∧ 40000^2*m ≤ (H-L)^4*cutoff^2 ∧
  ∃ v : V, norm v = (m:ℤ) ∧ v.x%2 = (m:ℤ)%2 ∧ OnShell i L H v

end MOAxis

namespace MOAxis

def cutoff (i : ℕ) : ℕ := if i=0 then 14617 else if i=1 then 15618 else 25582

/-- These cases require a rotation instead of direct scaling. The first
two have separate certificates for the vectors (1,0,0) and (0,1,1). -/
def bad : List (ℕ × ℕ) := [
  (0,1),(2,2),(0,5),(0,6),(0,13),(0,14),(0,17),(0,29),(0,30),(0,37),
  (0,42),(0,46),(0,57),(0,65),(0,70),(0,77),(0,85),(0,86),(0,93),(0,113),
  (0,118),(0,133),(0,138),(0,141),(0,142),(0,154),(0,157),(0,158),(0,185),(0,190),
  (0,193),(0,197),(0,214),(0,229),(0,230),(0,237),(0,262),(0,265),(0,277),(0,282),
  (0,334),(0,353),(0,358),(0,366),(0,373),(0,418),(0,422),(0,429),(0,457),(0,485),
  (0,497),(0,502),(0,541),(0,565),(0,574),(0,577),(0,606),(0,617),(0,618),(0,669),
  (0,694),(0,718),(0,753),(0,793),(0,813),(0,865),(0,877),(0,878),(0,910),(0,942),
  (0,997),(0,1030),(0,1037),(0,1038),(0,1073),(0,1129),(0,1178),(0,1198),(0,1213),(0,1297),
  (0,1334),(0,1417),(0,1453),(0,1457),(0,1497),(0,1537),(0,1549),(0,1653),(0,1717),(0,1729),
  (0,1870),(0,1885),(0,2002),(0,2077),(0,2293),(0,2418),(0,2437),(0,2542),(0,2605),(0,2657),
  (0,3385),(0,3658),(0,4349),(0,4405),(0,4678),(0,4953),(0,5317),(0,5538),(0,5713),(0,6490),
  (0,7386),(0,7534),(0,12721),(0,13513),(0,14617),(1,1),(1,2),(1,6),(1,10),(1,13),
  (1,21),(1,22),(1,26),(1,33),(1,34),(1,38),(1,41),(1,46),(1,53),(1,57),
  (1,58),(1,62),(1,69),(1,70),(1,78),(1,82),(1,85),(1,97),(1,102),(1,114),
  (1,122),(1,130),(1,133),(1,134),(1,137),(1,161),(1,177),(1,178),(1,190),(1,201),
  (1,202),(1,213),(1,218),(1,226),(1,233),(1,238),(1,253),(1,254),(1,266),(1,273),
  (1,274),(1,310),(1,330),(1,345),(1,346),(1,357),(1,358),(1,382),(1,385),(1,397),
  (1,410),(1,433),(1,437),(1,454),(1,457),(1,473),(1,498),(1,501),(1,505),(1,518),
  (1,526),(1,538),(1,541),(1,561),(1,562),(1,597),(1,598),(1,614),(1,645),(1,658),
  (1,665),(1,681),(1,730),(1,737),(1,742),(1,762),(1,782),(1,798),(1,826),(1,829),
  (1,857),(1,877),(1,893),(1,933),(1,946),(1,970),(1,977),(1,982),(1,993),(1,1018),
  (1,1042),(1,1082),(1,1090),(1,1093),(1,1113),(1,1177),(1,1201),(1,1254),(1,1318),(1,1353),
  (1,1358),(1,1402),(1,1437),(1,1477),(1,1489),(1,1554),(1,1578),(1,1606),(1,1678),(1,1738),
  (1,1761),(1,1822),(1,1842),(1,1857),(1,1873),(1,2102),(1,2118),(1,2238),(1,2326),(1,2346),
  (1,2410),(1,2433),(1,2522),(1,2578),(1,2589),(1,2762),(1,2773),(1,2797),(1,2914),(1,2946),
  (1,3193),(1,3238),(1,3482),(1,3562),(1,3646),(1,3802),(1,3973),(1,4090),(1,4102),(1,4222),
  (1,4358),(1,4621),(1,4722),(1,5118),(1,5245),(1,5278),(1,5657),(1,6182),(1,6433),(1,7217),
  (1,7654),(1,7778),(1,9106),(1,9121),(1,10642),(1,10938),(1,14422),(1,15409),(1,15618),(2,5),
  (2,10),(2,14),(2,21),(2,22),(2,30),(2,37),(2,42),(2,58),(2,61),(2,73),
  (2,77),(2,78),(2,93),(2,94),(2,105),(2,106),(2,109),(2,130),(2,142),(2,165),
  (2,166),(2,186),(2,197),(2,210),(2,213),(2,217),(2,238),(2,253),(2,281),(2,298),
  (2,301),(2,310),(2,322),(2,337),(2,345),(2,370),(2,394),(2,409),(2,442),(2,462),
  (2,466),(2,478),(2,514),(2,517),(2,538),(2,553),(2,554),(2,613),(2,669),(2,730),
  (2,742),(2,757),(2,777),(2,814),(2,862),(2,886),(2,898),(2,901),(2,994),(2,1045),
  (2,1054),(2,1081),(2,1110),(2,1149),(2,1222),(2,1282),(2,1290),(2,1393),(2,1465),(2,1582),
  (2,1597),(2,1605),(2,1645),(2,1714),(2,1726),(2,1933),(2,2086),(2,2202),(2,2290),(2,2370),
  (2,2382),(2,2446),(2,2557),(2,2626),(2,2710),(2,3178),(2,3742),(2,3781),(2,3790),(2,3817),
  (2,4282),(2,4342),(2,4474),(2,5026),(2,5338),(2,6610),(2,6745),(2,7870),(2,8422),(2,9262),
  (2,9781),(2,11869),(2,12433),(2,13402),(2,14893),(2,25582)]

/-!
## Certifying the bounded cofactors

Only residues 1 and 2 modulo 4 occur. Enumerate them in increasing order.
Each 19-bit record either encodes a triple in base 80 (omitting the known
parity bits), flags a member of the exception list, or gives a nonunit
whose square divides the cofactor. All records are checked in the kernel.
-/

private def smallIndex (k : ℕ) : ℕ := 4 * (k/2) + k%2 + 1

private def smallRow (i m code : ℕ) : Bool :=
  if cutoff i < m then true
  else if 513000 ≤ code then bad[code-513000]? == some (i,m)
  else if 512000 < code then
    let l := code - 512000
    decide (2 ≤ l ∧ m % (l*l) = 0)
  else
    let x := 2*(code % 80) + m % 2
    let y := 2*((code / 80) % 80) + (1 - m%2)
    let z := 2*(code / 6400) + (1 - m%2)
    (x*x + y*y + z*z == m) && (x%2 == m%2) &&
      (((i == 0) && decide (x ≤ y) && decide (y ≤ z)) ||
      ((i == 1) && decide (y ≤ x) && decide (x ≤ z)) ||
      ((i == 2) && decide (y ≤ z) && decide (z ≤ x)))

private lemma smallRow_sound (i m code : ℕ) (hmle : m ≤ cutoff i) (hsf : Squarefree m)
    (h : smallRow i m code = true) :
    (∃ v : V, norm v = (m:ℤ) ∧ v.x % 2 = (m:ℤ)%2 ∧ ordered i v) ∨ (i,m) ∈ bad := by
  unfold smallRow at h
  rw [if_neg (not_lt.mpr hmle)] at h
  split at h
  · exact Or.inr (List.mem_of_getElem? (beq_iff_eq.mp h))
  split at h
  · dsimp only at h
    obtain ⟨hl,hd⟩ := of_decide_eq_true h
    have hu := hsf _ (Nat.dvd_of_mod_eq_zero hd)
    rw [Nat.isUnit_iff] at hu
    omega
  · let x := 2*(code % 80) + m % 2
    let y := 2*((code / 80) % 80) + (1 - m%2)
    let z := 2*(code / 6400) + (1 - m%2)
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq,
      and_assoc, or_assoc] at h
    obtain ⟨hs,hp,ho⟩ := h
    refine Or.inl ⟨⟨x,y,z⟩, ?_, ?_, ?_⟩
    · simp only [norm, sq]
      exact_mod_cast hs
    · change (x : ℤ) % 2 = (m : ℤ) % 2
      exact_mod_cast hp
    · simp only [ordered, abs_of_nonneg (Int.natCast_nonneg _), Int.ofNat_le]
      rcases ho with ⟨rfl,h₁,h₂⟩ | ⟨rfl,h₁,h₂⟩ | ⟨rfl,h₁,h₂⟩
      · exact .inl ⟨rfl,h₁,le_trans h₁ h₂⟩
      · exact .inr (.inl ⟨rfl,.inl ⟨h₁,h₂⟩⟩)
      · exact .inr (.inr ⟨rfl,le_trans h₁ h₂,h₂⟩)

private def smallBlock (i : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | n+1, k, bits =>
    smallRow i (smallIndex k) (bits % 524288) &&
    smallBlock i n (k+1) (bits / 524288)

private lemma smallBlock_sound (i n k bits : ℕ) (h : smallBlock i n k bits = true)
    (j : ℕ) (hlo : k ≤ j) (hhi : j < k + n) :
    ∃ c, smallRow i (smallIndex j) c = true := by
  induction n generalizing k bits with
  | zero => omega
  | succ n ih =>
    rw [smallBlock, Bool.and_eq_true] at h
    by_cases hj : k = j
    · exact ⟨_, hj ▸ h.1⟩
    · exact ih _ _ h.2 (by omega) (by omega)

private def smallSweep (i : ℕ) : ℕ → List ℕ → Bool
  | k, [] => decide (cutoff i < smallIndex k)
  | k, bits::rest => smallBlock i 128 k bits && smallSweep i (k+128) rest

private lemma smallSweep_sound (i k : ℕ) (blocks : List ℕ)
    (h : smallSweep i k blocks = true) (j : ℕ) (hlo : k ≤ j)
    (hhi : smallIndex j ≤ cutoff i) : ∃ c, smallRow i (smallIndex j) c = true := by
  induction blocks generalizing k with
  | nil =>
    rw [smallSweep, decide_eq_true_eq] at h
    unfold smallIndex at h hhi
    omega
  | cons bits rest ih =>
    rw [smallSweep, Bool.and_eq_true] at h
    by_cases hj : j < k+128
    · exact smallBlock_sound i _ _ _ h.1 j hlo hj
    · exact ih _ h.2 (by omega)

private def smallBits0 : List ℕ := [
  0x15f4225e47e80287e930fd23f401fe8058aff115ea3f502fe8018aff0fa815f502457807d00312de22be844b7809741fa8102be804b51097400fc8225bc83f200af50fa007f501c4b507d406fa80bf400c3ef97d40412ca225bc04b28065430fbe21f9044b007d00d0ca821f903e801896a0fa807f500bea00fd003fa00a259403ed007df1fa801f4fffe9ff07df00faa3f4ff43ea806540fa007f40143e807d00bfa7f9f400c25f97d3fb0c942193c4325007d50097e2193c3e80384bf20c8a3f4febe801864a1fa7f3f4fe032007d00309743f4fdc25d004bf0fa7ec1914019517d3f5096a212e8425a87d3f4fa00612e83e802fd007fa7e7f400fe9f904b50064a3f4fc41928032a0fa7e1f4fbc19007d005032a20c943e801fd3eefa7dbf4fb00c807d003fa7d7f4fa800007d3e8,
  0x1932a44e847d790e294fa83644e8071497d41a1f5e238b8be80391350fa007f506471480c9e41c487f400c64f10fb411f54238b807d500fb40193c2328c464f07d4181f4a2328c3e8018e2921c4823ebc47d007d00312fca3ebc064a20e291161c7f505c70f97d005fa82c2c393ea0a8faa0fa0063890870f80c9e119287f400c70d10c9e0161c23890458700b1301c3423890070d00e1f2161263264be8018b0941c2a3f505070a87d003fa8263264470807d013fa8243264064797d411fa00a3868458480c942fa00638683e806897e3fa821f400c64510e15012f27f401458210c94019142323c86450097e2160822c10fe8018b091190a2323c464287d003fa00e323c064007d01112e862c10bea078c8a115fe3f503857f80c8a0fa0062c10457d17d40dfa819f400c3f490aff2,
  0x1f907f400c96c91153428b424b650a2d07d426fa00a5190496c812de228aa251903e801945f21f9023f344a2807d003fa017f4017e80992de0fa84a3f0d48a71145f025a824539096a011532fa006516848a700e3d3fa849f400c967911531fa00e4b6447e1914550259e24b64096780e3d21f863f508fe8018fc811f72a38e10651b7d003259424538be8028e3d0228863f0cc654212d40258a3f401c962811493fa0064538096007d0051c667f400fea117d421228824b3c08a2011492fa841f402c719912ca11f7263f0c3e80192ca01c66238e0471987d003227e24b143e808fd41ffa83c4510889d10fbe21f723f50747dc80ca83fa0064510489d00fbe1fa00bf400c71710fbe0226a3f507089a80ca821c5c2328d089807d0171f683f4017e801913f01946238b8c65187d003,
  0x28f024bb54a3c07d003fa01a5e10cbbf81789122c46580c8bbd1178902bf27f50b8971b11672fa006580c4bbd012f211fa4bf400cafc912f202eea25e104bba8116702bf225e100bb807d01f28e6251e0be80195fe2fa00a4bb4c7e927d003fa85a51e04afa1177f028dc651e00974115fe02be83f4014afa014733fa0065de80974012e84fa859f400caf791775028dc24bb40a370147322bde257e44af78115d41fa4257e43e80194731fa857f50a8a3227d0032bd4251b8caf507d4291f86e4561496f215f412bca24b8d3e80295f40fa007f4034af007d01d1f9a7f400c8ac17d00725bc657bc4a3217d00522b0257bc08ac0115d128c83f50a3e801915d01f9a23f3507e687d00325bc24b8c896f07d42722a665794071ea1469128be24b8c4a2f814690fa0064b8c0a2d112de3,
  0xfa006585c7e803979d32904bf400cd4d11aa91323c252304c8f01aa903534252303e802979d2323266a90be80194874352a25e610d4a87d0032f1ca6a904d4807d0052f2666a900b0691a9f232323f50dbe80596122fa0065e60cb0681a9f1fa86bf400cbc721a9f02f26258350bc98161202f12a6a687ea1a191e1322826a683e801991e02f1c65e604a3c37d00325ee25e60097b812fc0fa00a64648bc7117933321e24bdd0c87819143fa00664644bc707d43328fa7f400c8b3a179323214258344c850191422bfca58340a3e917931320a25208be8019793028fa25e38cc8007d0032f12252084bc4817894fa00e520808b397d4322c062643c4b01816082fa006643c3e80b92f2428f07f400fe802990a12f0825e380bc20190a0fa863f50c0a3c1115d7fa85ff401fe801fd005,
  0x3b6a27710be8019abd338727f4014ed807d0033570277104d5c0179d83246e77100e1c91dbf22c386710c4a4637d43cfa006710c0e1c81dbf138687f400cb0e11dbf03250a5eb00a48919323fa00e76e84b0e01c3e22922276e83e801fd43b38683f50ebe802fd0033552bf4044c9421c3e02f4466ae08e17919321355c664b50b0937d005fa007f401ce1787d43932507f400ce15117a722f44270e44bd101ab333854270e40e15017a7129186585d7e80197a70384a26ab90e1287d0032c2e264b48e1007d0252904e520a0d5491c3402918264b44a4601ab30fa00664b40d548179d535487f400cbce91aa94fa87070bc0c919192832f3a3f4014bce81c2a132462585cfe8019c2a0354826ab84d5207d0032c1aa70940b0917d437323c6585c8d4f9192812c2424bddcb09019280,
  0x358e683684c99419329fa00683680faa11ddd1325b3f400cd63920d503ea825ed90faa01dd35358e26b308d6381f5e1fa00a7d64fe8019f5e03b92a6b304e21b7d003fa0226b300fa787d4413b9c7f4014fa511c52232783f5100c9e01f543fa0067d644fa501c52135847f400cb1311c520fa0165ed87e8069f5422c4c25ed83e80efd0293b9266b097e8019f541358427134fe803fd003389027d3c8e24017b14326e7f50ffe8029dd313b9227d3c4ee481dd30fa0067d3c0c9b91c48438867f400cb0bc7d005326e271340c9b87d0073570a77388e219193c13b8827d143e801993c03886277384e2187d003357a277380d5e817b11290f26b088d5c217b103b7e3f402cedf816260fa0066b084edd11c4812922bf400ce1f11c480fa00bf50f8edd01dc90387c2710cce1f07d43d,
  0x3eda289e44fb6820f3444ca289e43e8019946738b8683e0513007d00341dc283e01077017b1a3282e77898e2e17d00741d267db53ea2222740fa00689bc8e2e01c5c535a27f400d074920f323bbaa89bc4ef111de7341d2289bc1074820f313bc426b58be801a0f3035a2283b8cd6887d003fa00a6b585072120e943ec6689940bdd91de7141c827db4507201de70fa007f4017e80f9c5c33bba7f400d06f920e933ec6283b80fb181f68341be2715d506f81c5c22c4327788fe801a0e923bba3f510ceee87d00341b428390d06d01c5c0fa88477888faf120e90fa00e715d106a81f680fa00677887e802fd02b3bb07f400cd5ec1ad113eb2683904ca091ad10389aa83900eec17d005328227d8cbe801994613bb03f401ceec07d0033eb23f404cfac820df03ea867d8c0e26a1ddd2,
  0x328367e048fb6c2107348083f511920201df16fa0067e04507c31adb732a0bf400d1ff92107241e6e9038514192409347fe2903811ff821071fa00e77d8be801a107041fa671accca827d00347f4277d851fd01c5c944fc677d8107e97d00547ea271ac91fa824090fa0068408d1f807d02f3bbb3f400cd6d92288144fc3f403513f02288035b6290104d6d81f7c132a0290103e8019f7c041f068408513a27d003fa0268408113c923ff13ee468a0c907c123ff0fa00a7db5d13c81df12fa0068fe8507c020fd338c27f400cd6b21df113ee43f4014fb9023f5041dca89e50e30920fd244e827ddcbe801a27e238c2283e10e3087d00338b8a7ddc5137920fd03bce67ddc0d6b1227e044de3f5115137819502fa00683e0cd6b01adb13bc4bf400fe803fd00b44d4271853e80299500,
  0x452e28458514b81f866fa00a845812ca2271f1fa893f402fe801a71f04830671d5114927d0034b323f40152cc8229c14b2869c68120c1229c042186968c4efb327150fa006968c120c0259e338e07f400d0861241d34b282966512ca02413642182780050860259e24524278003e801a41d238e0271d44e3807d0034b1e271d43e802a59e03f0268a5c92c51241d048263f512120981f863fa0068a5c52c507d005451a7f400fea23a59434b0a2966452c281f8623ef8a966412c007d0073bec69060be8019f861451a28430d14687d003481c29060520702594132a0e90600fbe225940fa01a963c8efb022922fa0067e05120221dfb1fa00bf400d20491dfb03ef86963c113f32292048122840992048258a148087f4017e801a58a04510271ad514407d0033ef8296140fbe01c667,
  0x42362a2e4545007d0354e5c6a2e41213a243114b5a696dc521137d007fa00696dc1397125b243c0a7f400d2d6928b414e5c290b11397028b404b5a29ce052d681c7a6454229ce03e801a5b23fa00aa2bc4f0287d003484e2a2bc3e812a29c73f0328a855086428aa14e523f4015394828aa0fa00690b09211225b213c00bf400d2d4125b20420f290b053921273304b50290b012d40211b24e4829089be801a72943f16696b4cf0027d0034b3ca9cb8938f9211b0fa0168a84cfc597d44b4e3e29cb87e8029f902fa007f405cfc581c7a335c13f400d2cf21f9014e34296b4138d07d0054b32a8a84514ba1c7a24e2a28a843e801a72914b3c7f512938807d00338ea3f401ce3a81c7a0452e69c9092cf125a8242222968d108881950bfa0069c9052cf025a814524bf400d20c225a80,
  0x51867f400d51d12a4934b786a93813a111e0f6547427e7c7e802a5bc64e8427e7c3e801aa492fa00ea334551a87d0034b782a334151807d00545566a30d52d6c2a490517c696ddd153327472fa006a91091559212544e7a7f400d45f12747145563f401d155827470517c2a910145f02a3f2486268a867e801a8c814e7a27829d39e87d0034b5ae8aad521892a3f0fa00aa30cd45c92125248622a8e8521881e0f3fa006a8e8145c82125151687f400cfca92a35038eb28aad139731e0f23f2a2a30c4fca81f9a1454c6a30c3e8019f9a05168271d6be808fd0034b50e8aacd153125bc04b6469ce1545797d00d454c296dd1153027336fa0068aac9457828be14542bf400fe802a8be04b6428aac7e803a4313515428aac14550273d14e662a2e4be801fd005514a27829145287d003,
  0x4e98bf4014f02e7d00354b02a988152c022ba44560e9d5892e322bde2579e29d31d5e7824452fa0069d5855e512bde154a67f400d09522bde0579428aae95e5024450519aaa35d152992a5d2578a2af64be801a2ba254a62972cfe802fd0034b8c2af6452e302a5d03f3e6af643e803a2ba04e982972c93a607d005fa006a960d0950212f14560bf400d5271212f03f3e2972c0fcf82bd40549c2a35c552702a534454d2a35c3e801fd00754926af3c515827d003fa02eaf3c1466825c644e8e69100952492bca14e7ae9d311150d2bca0fa00691007e805a125754887f400d092a2a5324e8e290b293a3828d224b78bf401552212a531456028ad4be801aa53054882a938d52207d003519028ad45464025c613f2128ad4151f925c60486c69d305218b28c85fa0069d30151f81dfbd,
  0xfa006afb5522507d00757d07f400d53392d7315ac82972e56b202d73054ce2b5b8d533821392fa00bf4037e801abf2157d02a9b0d5f407d0035abe29d8056af8213904ba07f40156ad12a67557bcab5b85097b28e62fa007f402d6ad028dc754c47f400d46e228e615aaa2a9b016aa828e6054baaafb496a807d03b57c62b590fe801ad69154c42afb4553107d0034b96aafb413ab122ba757bc6b590be802aa6734eac284d113ab02be83fa006b590546e0212f7fa00ff400d2e5a7d00557bc2912855ef02be8254b0a9128115d12d5f157b26a384be801ad5f045742a989115d07d00354ba2b568552e87d44c3bf7ff401d2e5925d0357b2284d055ec82d550fa00684d03e814abde438e1ff400d46b925d02fa00a84aa15ea12751651ae2af8c546b825d0157a82af8c3e801a5d00,
  0x5de86b004be801abfc54eca2977d13b287d003fa00eb004577a12a7b057ee6b0041533c28f045de82bc0c577a02445bfa006bc0c15fb92efe354e27f400d7779244f757ee2bbe515fb828f035dde3f401d77782efe2489e6b6083e801abfc354e23f404553887d003fa00a977c177502efe05ae669150946bd28f015dca2972ed772828f00fa007f401577007d03dfa01bf400d09c92bfc05ae62bbe456b982765342722bbe43e815ad7d157e429d81be801ad7d05adc6a3ad15f437d0034894aa98a55f6a2ef4157c6eb5e0d6b712ef404baa6bbbcbea26a7650fa006a3acfe802a5da357da7f400d2ea92a7135ad26bbbc12e8324459fa016b5e07e803fd00548812b5e03e801aeea057da2a3ac7e809fd0035ad22bb9416b4825da05ac867e57922512a71054ce6b5b913ab32d732,
  0x61122bc5c5844830933fa006bc5c178682a8515802bf400d22c92a85051ea697a4184213093248b229178522c82139b6108291783e801b0931fa022b02c5600a7d00351ea2b02c147a82a71a45892a3d5978417d00560fe2b6313e803ad876fa006c238978402f1214ed47f400d53d92f12060f42c238583d07d00b54f62c238153d825e4460ea2a3d57e801af0854ed42bc34d83807d00354ecab63097819245945b046c210d77f230891fa00ab6305781830890fa006b63016c112f08451e07f400d53b22c0615b043f40156c102c06051b96c2105478125e4157f86c2103e801a5e4051e029756947807d0035dfc2b005177f0307f157e4ea3d4953b1307f057f82bc0d15fe022ce0fa006c1e8553b02f0814eca7f400d77c92f08054e2aa9b27e802b07505df22bc0cd77c82a7b2,
  0xfa00bf513990c82d9b458202c88cfe801b0a71613a2aa29584e87d0035b2c3f40156cb0321e44ee86c88c978ba2904164282bc5dd90a029040fa006c88c53ba12f1c561307f400d90792d9b24ee82bc8453ba024633641e2bc84190782d9b148bc6c288be801ad9b061302aa28d84c07d00364142c2887e802b21e15b226c288147d2321e0640a2aa289902824630fa006b659190007d0054edebf400d222f309d3fa00eaa2816c88321435b18bf407584722f1c261262c8643e801b09d26112a97a553b7a7d00351f42c261147d02f1c0611c6b65896c62309d05e243f401d789032140fa006b658584712a854fa00bf400d786a2c067611c2c83c584702d87851eaac83c1540125e474ede3f4017e801b20a15500297a4fe805fd0035b182c26056c602459757ef2c814178692a852,
  0xfa00ec8dc9916933b33fa016aa511856029048fa006c8dc591682a8f7551e7f400d793133b3267482aa2a59d2030b135e4c2aa50d793033b3148bd3f401fe801b3b30fa00aceb8d54787d003673e2aa5099cf833a94614e6c28a19cd130b1152087f40153b7d30b10fa006aa5019cd02c1a4582a7f400d482132321672a2ceb819ca83232052082a42499c807d043644669df8fe801b3a92582a3f402d60a87d00354f76a4241911933a914bdc69df896cd933a906446284d43e802b0a75fa0069df856cd82c1a15820bf400d23192c1a04bdc2ce9052f707d00548c62ce903e817b39f261442b680be801af2625b22ff513d60827d003643c2b6807e806b39f06126eb68016cb22f26064326ce68522f332282fa006ce68190a22a8f1613a7f400d90c97d0075b2c6bc851608132280,
  0x6464eaa785a9a12daf3677a2aa783e802b3c716a682d50cbe801b3c70521c2cf09148707d0035e396d50c5a9797d0054efced50c12fc12daf16a5e29e205a9782daf0fa007f407fe803b3bd56162bf400d9dc1353e26a542bcae1a9502c24367702c90459dc0353e16a4a2c9043e801b53e06464acf085a9007d003646e2cf08191b87d007fa00ad4e49795a30bb05b4a6b6a9185632c240fa006d4e459d9933bd34efcbf400d6d29323c367662bc8699d98353425b4a2b6a8d6d2833bd261622c8dd7e801b5341675c7f404d3bf27d0035e562d4bc9795833bd0fa8a0c2d8d9d71323c064642d4bc59190290e2fa006d4bc19d7025f8358347f400fe802b52a167526c8b5d3bf1352a05b36ec2d8560d12f3014efc2d4943e801fd00558342cee0560d07d00367522cee019d4825f80,
  0x67982d55c59e6033d144efd6d55c1b5f936d3158522cf319614836d30fa006db38db5f8291846a907f400fe805ac2e1646f2c92d186012c2e0fa01adb389b5d02f3a661802c9063e801b3d12fa026db387e802fd003fa03adb381b5807d0475b5e6c30199e3933d106a7cad535160fc7d005fa006c92c99e38291815821bf400d79aa291805b5e2c92c56d7836c90fa00ec92c1a9f22d9bd6a862db10be801af3095e6a6cf30d48737d0035532adb105920930bb76a7c6db10179a97d00b64822d534592087d451fa007f401d79a836bf158353f400d54ca36bf06a7c2cf301a9f0354835b377f40159dc32f3a26a726dae83e801fd01155326b0a45a9a27d0034bf0bf4035a9c92f3a06162ec300954c9354816a7229e211a9c835480fa006c300554c82c1aa521c7f400d9de933c72,
  0x61947f400dc25130cf46db06bd2419e8b2c2e870942c92e5c250385e2fa00adb88fe801b6dd5708a3f401dc2287d0036db02e164dc2007d0496aae7f40159234355c564a03f5149928030cf2fa006db885aab933db36da67f400d551a30cf16aae2e1647e80bb0cf06496ae1641b69933db2585c2c954be801b85426da62aaa0db6987d0036d92ac954579f933db067a26c9543e802b85405e7e2e13c979f832505fa006db611551836dd1618a7f400db6717d00567a22e13c19e8836d356d9c2a4745b670384a16aa42a4743e801b84a0618a2bcd6be803fd00364962e114192582f3a86a86edb609b6492db93677b2d535d60fd32503fa006db605b6482c1ad6d887f400d79d22db92fa00acf5856d7b7d0075e6aecf581b6212db9158526d55cbe801adb906d883f4015b6207d003,
  0x555a2e7b85ce807d00370d02e7b83e81ab0d9167c06c351992d130d906acc2d5ad1ab3039e92fa006dbb1592d03872170c67f400fe803b872067c02aaa259f007d00d6dce2d5acdb7382db9afa016e790be801af4e270c62e1b4dc3187d003fa00ae7905b7122f4e15b7c6e7903ea29fd00770bc6d5ac5aae32dc33fa007f40156df139df16dc47f400dc2f139df05b7c2e1b416df02dc3270bc2e7685c2f02aad46ac22e7683e801adc316dc42dbb05b7107d0034bf1adbb016199325a4585cec3509c2c93868258662e18d1619835663fa006c3507e802b868170a87f400d5541386806dba6c92e9aabb3566255502e18cd55407d0056ab86db897e801aaad070a82bd24dc2a07d0036dba2e18c9b6e8325a16aa4ed55e1c279325a0fa00ee18c5aae036e70fa006e18c1c278385e3,
  0xfa006ede45b7b02ab734f1bbf400dc3b92dcd155646e2045cf992dcd070ee2e2041c3b82ab7273e62e7e17e801bb74173d2aaac9d86077d00355642edbc955902ab7073dc6d5d4db73c7d00561b22edbc586c832645fa006edbc1cf7139fd170e47f400d7a2539fd073dc2bd4d1cf703b6a070daad5d45c391387c2fa00eed943e801b264470e42cfa95c3907d003fa03ebd4cdcf49387c06ad66e7e09c36a39f34fa00ae1dd3e806b2643fa006e7e05ab5933e57523b3f400d9f29357046ad63f4015ab583264267ca2bd4c19f287d45473c82dbd8be801b26416dd86cfa8dc31b7d00370da2dbd85c36830d9461a86dbd81b76139f3173be2e1dc5cef839f30fa006e1dc1b76038724555a7f400d92d23570173b42cfa83e802b570067b6eb0f4555692aad773aa2b0f43e801b0d92,
  0x61b32ee0dbe801fd0136e002e22cdb8007d0035eb03f40157ac03cff05b9a6d5fcddbf13b88464d26f3e85ab8437053fa006f3e81dbf033dbe71027f400d93493cf505b9a2e22c16e683705264d22d5fc593482f58674043f4047e801b705171022e8305c4087d00376f22e8303e802b886476e86dc01548a03b8816df66cfd11619e3b880fa006e2059dba17d00573fa7f400db7d93886376e82cfaa5dba03a0736df62cfd0db7d83b7e461bc2ee0cbe801b886273fa2bd271cfe87d00376de2ee0c7e803b886161a92ee0c1db51388605ea66cfd0586cb3a070fa006cfd01db502f583fa00bf400d7a993b7e276ca2e2051db28357085ea62dc005db007d0076acd3f4017e801bb7e073f02dbb29cfc07d00364c82e204d93202f58067c12ede49b7b130d9870ee6e1ddd92fb2dcd2,
  0x7a126d6245d063370f3fa006d6241dc913a1b16afebf400de8493a1b077242cff93e803b70f27a122f4609e8483b9c1fa022d5fe3e801bb9c0fa00af4605abfa7d00367f22f46019fc830d9d67df2c9cd5b82a2f6227a083f4015e8207d007fa006cff89d0622f621588e7f400de7f92f6206e0a6cff85abf92c4c279fe2cff81e7f83d1316afe2ee5cbe801bd130588e2f438d62387d00379f42ee5c5e7d03d0947404eee5c1b7dc3890379ea3f4037e802b5842fa006dc28de7807d04f6195ff400ddc41358416e00af43816e6b7d00577102c9cc5dc403890161c66c9cc3e801b8900710c6dc285c40b7d00376fcadc28187193d09177066d5fd5c4313d09061c62ee35187183b920fa006f4109c43033f936e007f400ddbf23a11177062f4105dc183a110fa00af4101b8013cff2,
  0x7738ae27cbe802bd2747d282fa8cfe801ba2517a3a6e27c5876a7d00364f02e27c193c07d00574366fa8c9e8e93d2737d1e2d625df4783ba63fa006fa8c5e8e8389a56e1e7f400de8c23d2727d142c3a29f4503ba6264c9afa651b8793d2717d0a2c3c8be801bd270fa00ebd9cdf4007d00377382c3c85dce03e9e1fa00ac3c81e8c13e9e05bae6bd9c9abfc3b929fa006f488de8c0389a36ae1bf400d6eb93403367fc3f401d9ff03e9435bae2fa6456eb8389a258982fa643e801b4032772e6f4887ea2afd003771aef4881e899389a06b086ee849dcb9340307a262d6251e8983e940fa006ee845dcb83d1d371207f400fe802b27836b082fa3c5ac202c4c664e62fa3c193983d1d2585e2ee5dbe801fd005fa01af4611c4807d0037a1c3f402de8703d1d077246fa1419fca32780,
  0x7440ff401ddd59340d3802a2eeade00a87d00bfa006fadc600807d0537d507f400de961340d261e4bf405df4f3402937a58300b81e960340d164fa6dc78be801b40d07d502e8a93e802fd0035ecebf409593e93d31467fd2dc781e93a4029164fa2f4b1993e87d005fa006e8a8db87c2f6c461e47f400d7b3a3eb217a4e6fab51f5193eb207134b00905879138a417d46300903e801b8a4061e42e8a8587907d0037a4e2e8a81e938401f17d3c6d64cbe803c01f06e286eead1ac4b2de12fa007006857b382f6c171213f400db8a12f6c07d3c2fab45f4f0401506e283f4015b8a02dd7a74402fa8d7e801fd0076b12af4b0df4a27d00371342eeac9c4d03403777426d5ff193c2371927d322eeac5f4c83ea82fa006eeac1dd093719161dabf400de8ea3719077422f4b01dd083ea80,
  0x6b30306e45acc03eb29776a306e43e803bbba4fa00b0108be801c1b4277436d0491d1537d0036504b01086019941b417d6e7f4016017241b4080662f500601982c4cefa006f5001f5b97d0076e3c7f400fe806bbba27d6e306bc1f5b8403367a6c2fb045e9b041aa161c7efb043e801c1aa06e3c2d0485b8f07d003805c3069420170403d177606eed57e802c03d080526bdc51ac7437232fa006ca1c994103d3b374547f400e01497d00577602ca1c7e805b723080522ca1c201483d3b27d64300e0be801bebc274542e2a4dd1507d0037756b00e0601213d3b07d46f00e016f093ebc080482bdc46012040333fa006bdc43e81daf6c7fa00ff400e00f935982fa00ae2a41874640332803e2eed4600f8359816b132eed43e801fd00d7d5a3f4015f5687d0038034300b8e00d03403a,
  0x808e30ce8602383ebca61f8f0ce820df140511fa02f07349f63043350fa006f50220df041c84715c7f400fea2b3bc4183727f402dace93bc408070f070d5c5712f7666b3a2fb063e801c1c83715c2e27f5c5707d003fa00b0130e0dc838ae783686eefd5e9b435a2180843070d2021035a20fa007f40160da141c8161f8bf400dddd141c8083683013060da03ec6577743f401dddd0341727d8230109be801bd453807a6dca1187e27d003835e3070ca0d78341706b1d6eefce0d513d4526b30b070c6019b328c2fa007070c3e802bd451745ebf400e01c23d450834a306e520d28328c06504eeefc60d007d00561f82eefc3e801c047180706dca05d17a7d0037a762dca01e9d841be06b306fb05601c13ec617d782f5011f5e03ec60fa00706e4a01c02f6ca744b3f400ddda941b43,
  0x6e5a7f400dea52405b383a42c419e0e903bc487a8af0d605b96941dc2868830d603e801c05b26e5a2dca29b9687d0037166afb55219f941dc074692dcc89ea517d005867e30d39219f843532fa006dcc85ea503d4f46b447f400e0e694353186742f4db619d043530839a30d38e0e68340dd866a3f404fe801bd4f36b442d071219807d0037a8aafb546023b341787d966fb541c5993d4f2fa00b0d387e803c3493fa0070d381c5983d4f1fa8aff400e0e413d4f07d963f4015f658434928390301587e808b8b827472701583e801c3491fa016d0705c5737d003837cad0701d1c938b80838670d109ea2941d2274722e2a6dd1c83ed03fa0070d105ea2841d216b3abf400db94141d2083862c4187e802bed026e502c4183e81ec33f17d8c6e8f8be801c33f0837c70734dacea7d003,
  0x898a2d072a26287d0037aa83f401626007d0597761eef4ca0ee244de2839b2f551dea7b43672fa006ef4c5d21a44de186b07f400d6e9a7d00783b86c41aa1a73436707792b0d8921ac13d592748671364be801fd00b86b02e92121ac07d00383b8313647e802bd5907da0f13641de4a41e6074862f5035d21844d42fa006e920dea7a7d0057daa7f400e0eba3737077927078521a9944d406522b0d885f6a9435d486a630d883e801bbce47daa3133c5f6a87d00377923133c1de483eda4fa01b0180a0eb944ca17a9e2f5511ea7844ca0fa007018060eb841dc5fa00bf400e02b1435d2fa00f078461a703bce280ac30784202b0435d186927f4017e801c35d080a2ad071e1a227d00365222f550994883eda183a470d60db9443eda086923f401e1a48310b0fa006f55020e9141dc3,
  0xfa0070dd860f58371a389c67f400e032a406f177a6719905d243406f083ccb199022719465f274872dcf17e801c4f21fa00ae31ce27187d00377a6301a95de98465f0fa00efb7e2032941f0389bc7f4016030343713fa00719682032838c2786c4bf400e26f14655086ce2e31c21b384371289bc313b4a26f041f017dbe3f401fe801c1f0089b2713b461b127d00383cc313b420f3041e6774906dcf0a26c93a4d483c2b0db13e802c4e83fa006dcf0626c83737789a87f400da10a3a43a7490301a85d2407d0057aa8b01a8226a13d59686c42d6c4be801c4e8189a8307ace26a07d00380996d6c46030141dc983c26d6c43e805ba4d180c030db0603003a4d0fa0070db02267844de486ba7f400e26514367483c2307ac20f083a439fa00b138c62650435d7fa027138c3e801c4de3,
  0x86ec71404be801ba57374a42f5a0dd2907d00377b0b140461bb17d005749af1404233493a57286ec2f5a0be80ec065bfa007f40a633483a5718cc87f400ddec23a570718e6f5a01f7233eee389dabf4046332141fa27473f01d0fe801c4fc38cc8319e0633207d003718e319e01c63841fa0fa00bf402e32f93eee17dc8af52be1b633eee0fa00701d07e803c4fc16e787f400e32d144fc083e0307ae60f80374138cb4313dd232d04673186e22ef74be801c67308caa319b8e32a87d00389da2ef74632807d0077dc86ef7420351374117abc319b89eaf037410fa00707d4e03503737a86bb3f400fe802b5b627dc8319b81f72032a0377a6b13dc626f335b61749a313dc3e801fd00583d6707d45b96e7d003fa04b07d4227404669186c4f0dd8a0f594669086d830db1e1b6032a00,
  0x8fde30e2863f7845066fa0070e2823f5147fe48a027f400d7b43420428fd431a3023f507d007fa023200c62809420418fca3200c3e801c20408a023142c7e802fd0038cfa3142c233e841fa883e12e970a33c247fe283f46e3451adb37d005fa006e9706279447fe171987f400e0fd147fe08cf06fba69f7714385383f42e344e0fd0468717ddc31fe4be801c6870719831a091c6607d0038cf031fe4633c04079486f671fe4227e1438516e826e34461bb343850fa006e344227e0467d58ce67f400dba0947f4186f62d0c121bd847f40fa00ff4015ba0841fa66b6c6fbcc3e801c07928ce631fbc633987d0038cd2b1fbc1adb14079168566d6ec9eacd407906b6c307aedadb047ea0fa007f401da159467d3fa017f400e33714673668562d0c05a1583eee58cdc2d0c03e802c67d2,
  0x77ce3f4037e805b8d66fa00b205c3e801c9891901030825640407d00380f2f1a58e03f13ef876b76ff401634613bec1fa00f0e29e03f03bec0fa00726106346038d6571993f400e2859497f2870ab1a5864019481228a1631a5822858497f190062fbce7e801c97f08ff2bf401e34137d0038a0cb25e85eb69469148ffc725e83e802c38f17ada308249eb6849750fa0072034e3ff17d00b870a7f400e34397d0058ffc3082423ff0451038d0e32034a343838d628ff26fbce3e801c6912870a3203461c287d00383f4f203423fc938d6083fe7200d62831469108ff230e2923fc845100fa007142d62830343538d047f400e03c9374b1fa00af5a260ff8374b080f230e28e03c8343528fe82e9717e801c80818d043f4017e803fd003686030e289a18034350749b7200ce33ea3ef80,
  0x902e7147ca4c71499d374c2b1a811626d49936fa007147c64c7041fae9024bf400e34b2499d2902e3084c640b84385c8412b084c24c22499d17dfa32084be801c99d08d2c6e999240927d003fa00b208464c4838d69930872084234b13bec7810671a805ae033f022fa007f401634b0481c4870b3f400fe803bf02193083022124c203f020810632660604184204a9024326603e801c81c37ae46e998640437d00392fe2e99824bf8420e49006f205d64bd17d0077df0b2639203f349932fa0070220be802c81c1901a7f400da1aa481c092ea3022064ba84993089f97022024b807d0056b8070e50be801c20e2901a32035e40687d0038d18b0e505ae01469b07df070e501a1a97d0176b80326385ae0049893fa00726383e821c1fac90107f400ddf39374b77df031a591f7c049892,
  0x934430222a4d1045245961e32c8ce58787d007873270248be801bd8108a3e31aa8e28f87d003fa017024865850420ea74c3302481df897d005960a32c8c6582848266fa0072c8c258007d0618d407f400e4ce93bf6271b6b1aa82410945243933a320acbe809bbf61904230e78fe801bbf608d40320ac635007d0037aeeb20ac1d3314b1e07dfaf0e78a28d245241fa00b1a81dd33045240fa0070e78640e246a5471b67f400e4cc149a718a347f401640bb49a7093303f402e4cc038d6bfa00f147d7e801cb14271b62f5f11c6d87d0038a343084d628d04b141932672688debb94b140903832c3ca40e048262fa006f5f0debb846a517dfabf400e34d946a50932632c3c3e802c82608d363f40ae34d84b0a180fd326883e801cb0a0931c6f5f05f7ea7d0038d2cb2c142104b420e7,
  0x7b023f4015ec08409746b94f3290e59414ca919056b2cdc603814ca90fa0072cdc259404b324873cbf400e10c2452e193586f6181d30e452e0963cb32906415a3d8179646732903e801cc9f2843072cb561cf27d00393583f401fe802cc9f19056726d8a10c14c9f0964630875259187d00dfa0073268610c07d0057e0e7f400e29214b32090563084ebe80fcc9508a4830874e29203bf67873c2e9c0be801c6af37e0e32cb4df8387d003963c2e9c0658f0407a09042ee9c024d3946af296327087461ccb3f0c2fa007087424d3846af1fa00bf400e58c946af08d4a72cb41ae517d01196322dd68658c83d8146b943f4017e801c9b118732b14a4635037d0038d4a314a43e803b8e07934470e79a109a48301962832c8d258a048300fa00720ad64d114b2818a3e7f400e58794b280,
  0x8a5c7f400e35a14cbd3995c3089c265704cb368d682dd6aa35a04b3c69952720fcfe801ccbd2fa00b14a6a29707d003966e32d04e59b84cbd177f6720fca04b94cbd099523f4017e805c3ad2fa00720fc604b846b93906a7f400e4d6443ad177f632d047e803c3ad09650f2d04241a946b929948332e0be801bc001906a2f5cc241a87d003936c332e064db046b90843a732e0229243a752993e2f619be802fd007fa006fc45264d13a7518d5e7f400dc7293a7509934332b93e808fd00571ca32cdd5c72838ea1992a2fc44fe801b8ea08d5e2f6197e806fd0039650b32b8e1d194b3c093626fc44a5969483a2874632cdd21d1848308fa006fc4465968483a18a3f3f400e5942483a09362332b864d884ca93fa00b32b82292349bb19060326d97e801c9bb096506f618df83b7d003,
  0x9682b2124641fa7d0039c5432124271507d0059966f390c9e00246c309c4a32729271284cc75fa007390c671007d065997a7f400e35ca422c0780073330641f9484456ebeb3330265e949bba907e33309be801ce3e2997a32d2ce65e87d0037800327289e0004e3e1fa00b38e4e35c94e3e096823272865a084cc73fa0072728235c84538499707f400e4db44b465938032d2c24e004cc72812ef38e4665c13bf6d8747338e43e801ccc71fa00ee3bc665c07d003fa052e3bc3e823cb4647e22720fd9c72c4e34196786e396df8644e340fa00738bc9f8894538190747f400fe802c53807e223f401df88849c539678338bc259e046b96996633308be801fd00590743089ce41d07d003812eb3308629724b461995c7389424dd94b4608d687089ca599349c50fa00720fd24dd846b95,
  0xfa007395c672403d953fa00ff400dec814e524fa01b3f1061160454227b203f404dec804fbf29c8672750be801c5421780a71b20fe802fd003968cf2750672194fbf09984ff401de02943b759c8633ee8672187d005fa0073ee81e02838f4387647f400e4e514fb50fa0171b201d3d14e52093943335864e5038f4274f4333583e801ba7f1876432d5461d907d0039c7c32d54271f038f40998e714f5635a543b739c7272729dec5b48448fa0073934a663946a608d7c7f400e71c943b72998e33934666384cd139c723f401671c843b719c687390d7e801c3b708d7c3f403635f07d00371cb73331671a146c348751314f4fe803ccd119c683f402e71a04cd10fa0072124dec5a422c4907ebf400e71794e481997ab3331266114e4809c5e314f47e802cb5019984314f43e801fd007,
  0xfa00b33817e801ce5c693a873f61242727d0039f922f668a7e484fdd09f887f40164ea14fd358d906f66865a0e40a1cfa006f66824ea04236374fe7f400e36414e5c59f883f40467e2040ab58d90339847e803c2362909c339843e801ccdb674fe33f605d3f87d0039f7e33f603e824c2360998f33380be802cfd339ca4308c5e72904cd19fa007338067dd07d007876e7f400e05317d0059f6a33332a7da840ab3814c30ef127d807d0677e2d3214cbe801cfd30876e33f38e1db87d0039c90b214c629ea4e5c1939e7214c272694e5c08458b3f38a721b40ab0fa007395d272684b5a38a7a7f400e72424fc93fa00b3f3824e783f203936db0ef0629e94b5a299a230ef03e801cfc928a7a3f401629e87d003780ab3f10e5a814b5a084587395ca72414fc9096a0308c525a803f200,
  0x7b3430f185ecd049e33fa0070f182730a3d9f175087f400e7ee97d00dfa0233fb027e9b49e329fba3217467ee8515e19cc2721743e801d15e07508321275d4207d003fa00b39ace2a38423687e23f4564a4eca4fe739cc23f4076730851543fa007f4016429a422cd8d9a7f400e7ec14fe7293b2739ac66701515429fb0339ac27ec04fe7199c0327797e801cfe708d9a33f89236687d003fa00f453ca4ec84b5a99fa6702c0e05344b64390a63453c6429840ab8fa007453c3e802c85848a7b3f400e72e1514a19fa62fc9527e98514a0fa027f401e72e07d0058778345143e801cb6409f9c73f885d3fb7d00393a8b3f881f9014e5c799b672778a7e714e6617e402f6691f9004e660fa007277867e7048581909cbf400e4ea27d00b99b62fc94666d84ce5071e8afc9427e224fdd2,
  0x96d234b6865b484b64aa2c63f402fe801c3cb1a2b2b1b705d3fe7d0039fd831b7027f604b6e4a2bc733d0a735a7d00599caff401e1de551720fa00733d068af13d9f799d47f400e7f3a4b6e3a2bc33fd868af04862296c8b3fd82675146d76a2b2739d4be801c862199d42e3c0267507d0039cd6339d4673584b6e1909d739d43e806cb6e0fa00b45b468ac84e705fa00745b427f3846d757e06bf400e05814ff1396c87f40168aa151683816031544605804fe77a2a83f405fe801cff127b34b3fb15d4237d003fa057458d25b204ff119fc472175672e44ff10a29e30f193e803d1680fa00739ada8a5146d7399ca7f400e73314cef1a2943029b7e802ccef09ccc3f40be733046d72a28a3458cbe801ce70199ca33fb0e8a007d0039cb8f458c5ecd146d708778f458c22a3a3d9f2,
  0x99e874be0a96f946e13a2d0f4001242ec49ed6fa0074be0696f84858d90c47f400e96d146e1299e82fc97667a052f33a5b434000e96d046e11a2e4339fcbe801c6e10a5aa30914e96a87d0039fec339fc7e802fd06ba2c6f39fc273a952f3196dc3400065b7052f30fa0074000273a87d005a2da7f400e2a897d007816a709141d3d843cb68aa234bb8a2a88517c196a1f02e8fe801d17c0a2da34bb868b687d003816a34bb8205a84cf91fa01702e8a36ba4cf9099d4f45b5df90652e92fa00702e867f8945561fa00bf400decfa455609fe232dcc67f8852e909fd8b2dcc28b414ffb299de3f4017e801ce7a2a2d02f690e8b407d0038dae34b90636b84ffb0877974b901ecf94e7a09ce02f690a738043cb3fa0071b70decf852df175093f400e5b4952df0fa00ef69028b1943cb2,
  0xfa03b51e468c09530738dc2351e42370849f71a30234c097e801c9f70fa00b4028df97b7d003a5f03462ca97c07d00ba000739fe21229547409cfe3f401673f853070fa007462c212283d9fda5e67f400e2ab2424a2a000351bc2800049ed9845072dce69799546a1a2f874c08fe801d46a0a5e631b72a97987d003a5d2b519428be13f344fa00ff40362ab14cf98a2f834001fe802c0bf2fa0074c0862ab052fd4fa02ff400e977140bf193da2f69264f687d005a5dc333f929770517c79ce13f401fe801d18617e5e3219ddf9787d0038aa2f156c697223f341a2ee7156c297493f34099e8b0915a5b733c1e2fa0074be12974852fd1a5c87f400e36bc52fd0a2ee32dcde8bb83c1e0fa00b33f8697214b7828796333f83e801ccf96a5c830915697207d0039ceabf401643124b780,
  0x817eb4c58668197d005a31674c582a3c94e8e49a06340506681851906fa007f401ea3c854884a8e87f400e983946eb3a3163523428c584e8e3a60e346546983849f77a2f9346543e801c6eb2a8e83093c6a3a07d003783cb093c2981246eb1fa00b21c56a37946eb096e73520d21e834e8e0fa0073420aa37854881a6047f400ea351548809d0873420643617d013a8d4334202a350424a790d82fce4be801d00f3a8ca34c312a3287d0039d082fce46a3007d06da2ef2fce41e0f1500f2a30c3520c68c3051902fa007520c3e803d00f1a302bf400fe802fd011a5fa751e5267f151900a00a321c468028547e2fa01b21c43e801fd0059cfeb4c3068c0a7d003a5fa34c30297e87d00799e934c09a97c249f7387a03462d21e8040bf6fa00751e4a73fa52fd790c53f400e370949f72,
  0xa32a7f400e12795609493f831bc13e809cd0d6849e34c8061278549c29d1c74c803e801bf3e4a32a358387e802fd003a91a358382a468549c09a1073a4d65c11519a59d1c3525d274707d005fa007f402e5c1050193a6227f400e2b02560919a1031bc0668407d0078dccf1bc029889501927e7235810be801bf3e1a62232e1ce98887d003a910358106a44050190a01e7581022b0155ff287aab525c6681b4d0d3fa007525c22b0055ff1a9067f400fe808d5ff0a01e32e1c280784d0d2817eff4016a419519a1a320357e83e801d19a0a906315946a4187d003a8f2b1594280054cf9d87aa746556986154922a8fc74051267f453116fa007093d698605492199d5ff400ea3f15492087aa3402a61ea84e8e5fa00f4050fe802cb78b9a0674c58be801d4885a8f275234e98137d003,
  0xa64034ca8699007d003970eb4ca82064950231ac1c7f4016a4e1502308192328192064853255fa00758887e806c6f539a1abf400ded9954a63ac1c3f407eb070456a57b662fd0c3e827c6f52ac12758617e801d4a62970e721a02b0227d003a03232818a80c846f50a01f321c73e802d4a60fa00f28186b04851a42fa007281825c38561d1a3347f400ea4b97d005a924b52852b02151a40a92e34656aa4b8549c6ac0835860fe801d3251a3343f401e8cd07d003a62cb5284eaff94e9847e72f5860a983d456a1abfe3525deaff8456a0fa00758606afd14b8c1a9247f400e98b24b8c0fa00b52846afd056133fa01752842a4917d00dabea33448be801ce982a9243f4016af807d0039704b344868caa4e98193f873448298b14e980849e72e1da436556130fa0075838e98b0549c3,
  0xfa00758b16bc504b8caa321bf400e37a956311af0a35286abc28563108dea31be8ebc007d071ac4435e8cbe801d1ae1a94c740a0eb0c37d003fa00b5e8c6503050237a34875e8c2a531579e3a03cb1be861ed54ea22fa007f4016a5307d458ac3a7f400e80cc4ea21a348340a028d207d00b9d30b58b0ab0e9579e1971875e64fe801d79e0ac3a358b06b0e87d003a64a358b02992854a67a03c75e64a74c2562749718346a525c6057943fa0075e647e802d61d7ac307f400fe803c8804a03c31bc2a80f057942970ef46a4eb0c17d00590f6358897e801d7941ac30352aceb0c07d0039d3035e3ca74c0502349a1af344a25bc77d00784a875e3c61ed456270fa0075e3c2064a46f55a6407f400e12a1578a190ecf52ac2b099578a084a834ca8a12a0519aafa00b5e143e801d0232,
  0xac6235edcbe801d63b38df4352d5e37d07d003af3cb5edc7e803d91f0af4675edc281417d0059a2ef646868d4b4d213fa007f40368140563b1a9607f400ebcf259150af4633a9d2bd184d212af32b5eb56a5817d007ac58746ccfe801cd211a96034caaaa5807d0038ade33a9ce2b7854ba0ac44f46ccabcf157b21fa00b5eb52b16057b20fa00746cc6bcf04574187c87f400e992c45740af327f4016436843e93a654b3a9c21f21502d1a352758d8be801d02d087c8352d521f207d003af32358d86bcc840d34af28758d82995243e91a35235eb468d4843e90fa0075eb42bca14b9639a2e7f400ea559425e2af28352ae3e802d7a83a95634cd06a558425e1fa00f4cd03e801c25e09a2e352d47e805fd003af1e352d42bc784b96090f6f15bdabc5140d309d3a31be9274e857a80,
  0xfa0171c10ac92056453fa00764e0ebdb846f5efa023f400ec8f954c42ac7631c102b1d856452b23e364e0ac8f854c41a36675f04fe801d4c409d4e764e061f4a7d003fa05f64e03e802d4ba8af6475f04a753959333b22a340a2ec8a857b28fa0075f046c8807d0057e90bf400e12f259332af64334986bd90488a5a96ab34982442a5933187d234cf8be801d933084bc7f402dfa427d003fa01bf401eb1b159294910a74cf8212f157bc3ac6c364b8ab1b04eac2fa00752fce12f045747fa00bf400ebd694eac1910a364b8244284eac0af5a359006bd6857bc17e903f4017e801d7bc0a03d752fc6b18a7d003a96a352fc2a5a85929190f7746cdaa55c59290af5075eb5eb163488a0fa0076490abcf3563b48df47f400ebd41502d6a960b64906b18957b25af50364902bd40591f2,
  0xa98836ae46a620594749a4c76ae43e801d64f1fa00b4d206b2287d00393d2f4d202693142684af8273ac5ac9c15ab419a4c3f401669305ab40fa0076abcac9c07d459a67c7f400ea5d459472af8236abc6be084d2b3b25cb6abc299f159471b26672868be801d9470a67c35324e99f07d00384c6328686131842681a37076a942c97242680fa03f5f2c7e802cd2b0fa0075f2c28dc1593d5a97e7f400e819153434a370353243e803fd005a06436508a81904a157ac8033ac4fe801d7c64a97e365086a5f87d003b25c365082c9704ba0487d2f3ac4a37fa54c4597362f6bce5cd87d007fa0073ac46c922593d38df53f400ec949534318dfe7f404ebd9353430fa00b5901ec948593d2b248746f4be801d7c61af6e71c10e8cff7d0038dfe3f401637f8593d0ac76746f42bdb94ba00,
  0x943470fe0be803d0413b5723471d2d5c851c28fa0070fe0650d147097a67d3f400fe805d0412943436b34650d0534d381ba36b343e829d0411b56836b0d7e801fd007af9674d21e67fb7d003b28e3471cbe80bd9514fa00b5f54ebe59534d1b55e3471c6d578534d0fa007471c2be5848944ac947f400e9a1a5ac81fa02753262d5505ac80af8cb5f546b25159477b54a35f543e801d9512ac94365317e812fd0039d6232869e75885951187d376b0ca9a197d00bb28435f2deca10564f5fa0076b0c69a18489418ab8bf400fe802c8940af8c71c1268de951c25a06e36ae5281b84a15aa37a32869be801fd005fa00f6530e99f37d003af8c35f2dabe305abe1ac80f6ae4ec9e95abe0a98876530ac99b57d02fa0074d20ec9e847091ac8a7f400ea62147090a67cbf401e8dc357d00,
  0xb590b71386be0e5c493b2ac371382cab0595b69a6075978be801dadc2b59a34118fe802fd003b298ff40d669815adc1aca875978206ec5adc09a6036580669807d005fa00765802b2a154d83fa00ff400ebea94d353aca8341182b2a051cc3afaa371106bea854d82b2a2771103e801dc3f2b59034d22ad6407d00381baf5f2eeca8954d809a56ff401e5d2a5c3f0b2a231c392ca8851cc0fa00770e86b254595b3a99c7f400e75b15ad24974a765326d6195c3509d6c3f401675b0595b2b58630fe17e801d6593a99c3160d2a6707d003974a31c38a5d28595b0b57c73aece81bc56592b29871c3868dec5ad22fa0071c382d5f156591a3847f400eca6156590b57c36b353e806dad20b29833aec7e802d7da1ac9e33aec3e801d7da0a3843160c68e107d003af96b160c2d5c97d005,
  0xb89c371886e2705c5d4afbe7f40169a924a291b5b835fa46d6e04a290fa0075fa42bef94713591293f400ee2497d01dafbe365a82bef85ae63b892353756e24842726fa01734e8fe801dc5d2acb2b160eab2567d003a6a43716129a905c5d1b5ae734e8be802dc5d0b888353752e2205ae60fa00734e86d6b947133b5a4bf400ee1f97d005b5ae3655aad6b856630b87e35374fe803c7132acb277160be801d96538b0672ebd2d6927d003b874371606e1d047130afa13716022c1959652b86a353746e1a857e42fa00753742e1807d007a3853f400ebed159650fa00b71392d69157e40afb436b846bed042722b5a436b843e801dc531a9a67f4016d6437d00384da32ebc2136842720b586f5f7d6a6994ec01b2ac765812ca8b4ec00fa0077138aa69854d85b59a7f400ecab15adc3,
  0xac95ff400ee2ea4d3f4a0963539c282585c676a6aeb228ca8e8a5dde29a743597afe801daf04b8ba7228c644a67d003fa00b228c2d7315dde0a3a274d71ae2e951d65fa01b10092d7304d3f2fa007f4016e2e8596f4a9ba7f400ee2c24d3f1a3a23776468e884d3f08dcf377642a6e951d6487fa71634be801daf01a9ba359a12a6e87d003a6ae3163469ab85dd41a398f16342e2c15dd4087fa3100861fe85c673fa00710083e802d96f1acbcbf400e7601596f084db3773c2d7095c6729d80359a0a76007d005b5c234d70fe801ddca0b5b8b59a06b2f27d003fa00f77142e2994bb4087ddf4d70ae27254e22b8a635fa52e29856636fa0074d706d6e254e21a398bf400e512154e20b89c7f4036b2f14a29394483f401e512047136fa00b7188be801c3fd7afa1765a8e8e627d003,
  0x7d45aa09676bd42cb515c711b8c43778c7e803dc710fa007778c2cb505dde3]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem smallCert0 : smallSweep 0 0 smallBits0 = true := by decide +kernel

private def smallBits1 : List ℕ := [
  0xfa90bf5213e8028af530fb4bf401fe805896a4fa9062be8be801fd48215e0225bcfea40fd0030fa0a2bc0bea4007df412ca7f51fc3ed20af5112c062bc07ea3f7d47dfa0062bc004b2909603fa8f9f400c4b01096a20fb461f413ea3dfd47a12c022594832527d00d0faa61f68fe801fd4790fa0625944322a7d003fa00a1f40c3ea9096000c9461f6883e817d478fa8eff51dbea3a87d52fa007f4017ea3a7d00b0c807f400fea3987d51097461f4043229064a2fa8e41f403e803fd471096a61914be801864020c803f51c3ea37fd003fa8dc1914425a906401fa8dbf51b0258106400fa8d612c0bea357d469fa007f51a3e802fd007fa8cff400c19017d466fa8ca12c03ea327d463064020c947ea317d005fa8c3f5183e8018320003203f517fea2f7d003fa8ba06403ea2e7d45b,
  0x1c3ea44c087d027d49a1f547f5267ea4c11351190ae44c07e8038c946fa00644c00647b0fa041f407f400c70fa7d4971c2aa389107d290faa31c20a386947d017d496fa92a3e94fe8018fa031f40238414642b7d003191ebf525070aa7d49315eae3e94870827d0051c3463869057fb0b095fa0063e947ea490fa011c2a7f400c647a0fa001c207f524457d30c8a51900a3868c70a97d490fa91e32157e8018e15315fea3840c57837d0031c20238688642a7d013fa91df523464020e152fa00a3840bea467d48bfa006323cfe8068e151190a7f400fea450974519007f40144b2b0c8a312dea2bc1464290aff4fa9123214fe8018c8030fc8a25bd457aa7d003fa00e2be9057827d01115f46321484b7a0c80212caa2bc13ea447d487fa00632147ea430c80115e07f400c4b520c800,
  0x28a07f400fea55945f31f72e51410a2a911496fa00a4b158a28112c06fa9545168fe801fd4a928a024b3d7ea547d003fa017f4017e80992d441f68e51688965212ca52288a44c1c7dcb14552fa00651408962a12c051c2b3f400c960214551fa00e5140489ab7d4a7227ea51400898312ca4258a645117e801fd4a6258064b3cfea52fd0032274a44c1be8028e2971f4aff5290960112ca3226abf401c7d7b0fb46fa0064b14c714b7d0051f68bf400c89d212ca2fa9463891c7d53113551c3eff402c89aa12c02fa945f5287e8018e296227464b1447d037d0031c34e44e93e80892c00226a63e9586454113f32260644c13ea507d49ffa0063ebd489a90e157fa00bf400c89810fb441f40bf527bea4e913532260244c0c7d527d017fa939f4017e8018fa05fa9363ebd07d2a7d003,
  0x2ef465dc17ea5cfd003fa01a5795caf5315e072eea657e5496cc146972ee065de90af2b7d4b8fa00657bd8bba9177f3fa96ff400cbb817d4b628bee4b3e7ea5a95f452ee025de8c96a47d01f258b25795be80197753fa00a5dc0fea5a7d0032bc0a5de8889ad145f728aaff52ccaf521775228a0ff4014a2fb15ea5fa0065169caf2a1775128c8bf400caf0215e052bd465dc00a2d314695229cff52c896cb12de62bca63f0e3e80195ea42bc07f52c4a2837d003259ee57bccaf2915e04226b251914af017d4b028b4a4539fe80295ea3fa007f4034a2fa7d01d28aabf400c89fc7d00728a0bf52bfea577d0052580e51910a2d212ca71f5f25794be80195e0225a8a4b15ca2aa7d003fa95a57944a28215e0128b4644ea0898415e00fa9584b3d8962b11358fa0065169096030fbe7,
  0xfa0066a417e8039a9f4352a7f400cbbfc190a7352065dc24c85319146fa9826a693e802990072be9264657e8019a9f3321ea6a410c8037d00335202643d8bc4b7d00528dd26a68cbb8415fe83214a5e39be8059a953fa0066a40cc87a7d4c0320abf400c96f5190063200a5e11cbc231a9522ef4e6a408c8527d4bf2bcb257e63e8019a9512eeae6a404c82a7d0032ee0e6a400c80215fe7fa00a64154af7c190052f08a643d0a2ad15f48fa0065e118bbd31775732007f400caf54190a42be8e51428c8297d4be2efea643ccc8011900428bf251927e80195fe632003f52f7ea5e7d0032ef4a5e117ea5d92de9fa00e6414cbbfa190032eeaa5dc18afa3190a2fa0064b8e3e80b977f528a13f400fe802990022bcae5e113ea5d145592bc0e64144bbaa1900125a93f401fe801fd005,
  0x323326a6a7e8019dbf33b603f4014e12b7d003385ea70e54e10315e0d2f27276e8cd4d412f2b3548e70bd8c82d1db53fa00676c0cd54b7d4c828c9bf400ce17a1c345384abf531ca3761db52fa00e76c08c8cc1c206321f26a6a3e8019db51323ce76c07e802fd0033534ff4044e12a1c34432153f5318e1021c2a5385465dc2cc8a47d005fa007f401cd4fb1c205384a7f400cbbfd15e0c384065e3a7ea62990a925d166a69ce1291c2a42c0726a91be8019a95728dd670bccd4ab7d0033840251e28d4837d0253228e51930bb851c2a3fa9885dea8c8cb7d4c3fa0067094cc8041c20328f13f400cd4fa1c2a2352aa5e3a0a2d61a9563520bf4014b01c1c202fa98464163e8019a9f53214e70944a2867d00322b166a910d4aa1c200320ae6a694d4821789835346643dcc87b1a955,
  0x3e8aa83408ee4b1f545fa006710e0ed8420d5138693f400cfa521f4063b7ee83400bc9e7d4ce353f67d3d4fa2a1c2aafa00a76ea3e8019f5443e9467096bea66fd003fa0227711c97be1c3e83e8a7f4014bced1f4053e8067d3d0edfb1dc96fa00664b64fa291dbf73b88bf400cfa011f4a4fa01670be7e8069a95b3e8027d3cfe80efd029fa9987711be8019db573b7ea76c1fe803fd0032ef5a70964c8f51c209322967d14fe8029f4033b74a5deb4b01e1f4a2fa0065836cedfa1a9fa3b6abf400ce1047d0053b60a70e5cbc267d007385ee7d144edd21f401fa996520afe8019f400353f26a428edaa7d0033854e77110ed821c3473b74676e97ea651ab37384aff402cc91c1db55fa00676c14e17b1dbf43b607f400fea649a9f9fa00a58368eda91aa983552e76e90ed811c2a7,
  0x41a0e7d16913011f40a321fe7712fe801a26a444c02773a8e1a67d003387d689bcd06d3226043e8b26a6b8d4877d0073e8128369d06ab226a3fa00683919068320d573247bf400cfa7c226033891271364bd16226a241b4a76c2cedfd20df63b9328994be801a260241aaa70bf0e12e7d003fa00a89944facb226012f09e6ae2d06d2226003869683418edad1dd38fa007f4017e80fa0df538873f400d06821f5e641b4683910faa31f4a83e94e83694ee4c191ed41aa67d163e801a0d5541a0683414d5267d0033e80e773a106a97d4d23b7527d65906811dd37fa00e83690ee247d4d1fa006710e7e802fd02b3b613f400fea681f4a73b92e70e68fa2b1f5463e9ea8368cfa037d005fa99e7d657e801a0d5338733f401cd4ae7d0033e94bf404cedd41c3e93b88e77120fa7a20d52,
  0x44e8e901151fd22260941d328342d13cb23f56fa0068fc191faa1c48d3b89bf400d1f8223ff547f4683ba4fa2e1dd3c357ba9011106ad1c20ffa00e8fe97e801a27e647e0671370d6167d003fa9aa8fc151fa923ff444cae899611f817d00544c0e836a9137b1f689fa0068fe90eec57d02f44e8bf400cfacd23ff341b53f403513531f54b3e95683925072420f3741ab28fe8fe801a26a744dea76c3513037d003fa0268fc0cfb1c22607323de8fe8906fc20e98fa00a7136cee9d23f52fa0068fc09137a1c52a44cabf400d06d423f5144c0bf4014edd622745fa9a88fc01135217a7d3233e8995be801a2606fa9a65eb31132a7d00341bee89bd5130220e9744d467d8e0fa05227443887683b990723226a5fa006836a0e1ce1c3ec44c07f400fe803fd00b41aae89bd3e8029932c,
  0x47f528fc292c2b27153fa00a9c40d2c03258a747eb3f402fe801a594647e129615cee9f7d0034b14bf4017ea6d227ea44fd26b0bd2c7a271514b0aa9c405141c24098fa0069c400c9e71c5cc3887ff400d2c52259454808e9039cfb1e228883eb3a961592c2a2580644f3290123e801a260b4b146963d4eeee7d00347fee7db6fe802a59444b0a67d178fb6d258a54b00683bad20237d4d9fa006961552c297d0053ba7bf400d2c0117b1e47eae89bebea6c23f584b0029011d1ffb7d00744df289e67e801a26aa4808a963cceec67d00341bf683e251fd323ff744d52778ad074d258a3fa01a7db691fab22749fa0069614d1f8325803fa00bf400fea6ba58a244f2e8fc1cfaa62409547f4a96149137c25802fa9adf4017e801a3ff647eaa96144edaf7d00347e0a83e21135425800,
  0x514029cb992c2d7d0354e2ae9c6a12c0528aa44e20ff537d38fb7d007fa006a2bcd146d28a044e48bf400d2ccc2292a4b1f3f537938d328aa34b3ce96667ea6ea71f748272a294fe801a8a03fa00a9616938837d00347ff69c69fe812a59e84b0b2a2949204d28a024e34bf401513ce27295fa006a294538fa28a014e2abf400d2c7c28a004e20a963e4fb961f68e47e169666138d220f3d3b6c29c917e801a58a94b28e773c138aa7d00338b9a9c419388225809fa016906212c04271f5481327db77e802a3f5bfa007f405d06af20dfe4e207f400d20742288a44f369665d38a97d0054b14e9c4153881271f4480927ddefe801a58a84e202840a913067d0034b00ff401d2c7b2594744e97f5371204c271f34b28a9c413ea6da4099fa006966592c531dc003585ff400ce1f823f5a,
  0x546a7f400d450428a0954606a91112ca628b48515eea8e97e802a58ad4e5329ce23e801aa355fa00ea8c1545a37d00354602a2e5d39747d0053ee5e901391fd728be6514aea8e9138ad28aa8fa0069cba5457b2a3f338c3ff400d1f8728b475168bf401d2c2e2733848316a8e8d4553271fa4e3f2a2e5be801aa3534e5cea8c0d452b7d003515eaa8e89450320ea0fa00a8a5efea70aa3523edbea8c09392428b46fa006a295d13cf2a3514e213f400d457a27337514aaa8c03ea70226af5140aa2bd938fc1f7cd3ba829062fe801a71f94b3d2840b7e808fd0034b016903b1452a241da4e48ea295945027d00d515469cb9d394b27159fa006a2bd5388420d60514a7f400fe802a8b44514069666be803a8aa53e8229616d45292580b41c9ea2957e801fd0054e34ea2bd1132f7d003,
  0x4b657f40155e2a7d0035155696ded5e022a3f957946af15951d42bc065488e963fd394e28b4bfa006af3d5524b28bea57807f400d51842bd444e21aa8c255e292bca5547eea91215e01273da3bedeaf157e801abc0557802af3d3e802fd0035474ea2e691fb02a497fa9c6a296fe803abca4546aea9399399d7d005fa006af3cd51fb2bc0451693f400d45052a3585488aa911d38d62bca34b33a9ce2951d37d4e24809eaf14fe801fd007515f2a2be951ab7d003fa02e9cbad5183241dd4e496af1492d6d2bc0251552a8e9d06b12413efa006af147e805abc01514b3f400d51fa2bc00546aa9667514be28b495460bf4015394d2a3f647ebe9ce27e801a3fff4e35683e40eec97d0034b15aa911551aa2594d4e5d2a2e6151822a35654746a8c19399c28aa9fa0068fc3d45cb2a3f5,
  0xfa006af16914c07d00757813f400d6ad22d5f657b2e96407ea72abd49547f6af8dd6aaa2a53afa00bf4037e801a8d2a5ab46a8c3139ee7d00354756b54195e54241e05aaa7f4015213f2d5f55aa0696df55ecb2bca9fa007f402d6aa92bde74e67bf400d6a812bc09579ee9668114982d5555aa02b5417ea727d03b4223e9c6bfe801aa5395794ea336945a67d003517d6b569120a02a49a578ae8a87be802ad5f35780eb54115e7b2bca8fa006a297551ad28a0dfa00ff400d51857d00551912a93a55e532d55351736b540d4556259ef45082b568be801aa538579eaaf3dd5e037d003549ceb5409450620ea34b29ff401d45f52d5515794ab540513812bd46fa006b5403e814abc07578abf400d2cf7273dbfa00aa93a1397628aac5492eaf3d95e522a5374827ea2e6fe801a8a0c,
  0x4863e8a887e801aef465dcaabb95d5e067d003fa00ebbe556b24259f25aab2a35f177522d55a5aa12bbbdbea73a8c8efa006b5ba1772a2a3fe5169ff400d77022ef455dd4690b4115102bcac5191bf401d5ecd2ee065dca6af66fe801ad5f95dc07f4044e3897d003fa00a96dfd77292ef4457bd2b56a577012eea557816b5b9d5f1c2d559fa007f4015524e7d03dfa01bf400d52c52747d546baa91356b23229325ab4eaf3efe815aeea457b32af8e7e801ad6975aaaebbbcd52267d0035aa0eb5b996afb259f14e5deb56a0fc602eea35ac8aa8eb55e2d2d558fa006bb94fe802aee03fa9cdf400d457f2eea254b12845c16aab2d696fa016bb94be803fd005579f2af8e3e801a108257bcebb947e809fd0035ab4ab569d51862ee0057952b59196afa2d5575aaaab541d5ea42d695,
  0x60f4ab5437ea74ad73bfa006c1e9d83fa2a5de60eabf400d51d83075760e0ac1c1d6aae3089554bbabbe6583d22eeaa5dcb2b5933e801b07f6fa022bb96983aa7d0035df2eb5bad83822efe860f46c2115777c7d00557d16bc0dfe803b0756fa006c1c195f6d2bded60e07f400d7754307f55de8ebbbe583a97d00b5ab56c21118381258144e682c1e97e801aeea960e03f53a113337d0035ddeec1c156b9c307f457c76b592d466f2ef48fa00ab5ba977a328d2efa006c1e915f4528bf0578bbf400d6afd307f35dcaff401538d92d7395dc0ea35f5777b2efe645442c1e8fe801aeea85de8aafb6938897d00348502c1c0d77532ef475ac92c1e896a852bcad517dea8c3d772b30752fa006c1c0977032a5dc57d13f400d6b4c307515abf2c1c07e802ad7385dd4ac1c0145302eea7,
  0xfa00ac23a5844c2eead60ff2b56bfe801b20a7640aabb97551b17d0036400bf401577563200760f52c865590522d7dc454e696e0d842430899fa006c83d9902a2f08a60e13f400d90023075a64146bc3656b9e321455ad3ac23a183fc2efeb640a6c815be801b200664006bbbf15f1f7d0035ddf6c83d7e802a5bd26108eb5e319001321445ac9abc0e9844b320a5fa006bbe6d83847d005fa9d7f400d46e732005fa00ec83d138b2307595dc17f4075781c2a5df579fec2123e801b20a460f4eafb755f6e7d0035ab5ac83cd6b4e3200460eaeaf8f9777d3089760e0ff401d83fb320a3fa006c23995ecf25815fa00bf400d77f43200354c5abbe6983d3320a25add6c211d772d2d7da5de93f4017e801b200260feaa9b33e805fd00351b9ac81456b9d32001fa9d4af17d77cc32000,
  0xfa00eb60b99cfa321e9fa016ce69d849d2d561fa006ce91978463395761313f400d9cd233a9564152c83e983d63093b5e1b6b63319caa339f6640b3f401fe801b20aafa00abc37183867d0036432ece91584753200a672a6c2131907c3395667207f4015781e32149fa006c88dd9ca9339f557dbff400d9c81307fc6428ece9116c162bf2f67202ce69590cb7d04357aa2c8663e801b395560f57f402d5f977d003641eec1c3177f6321e7611d2c816546e83200960e16ce693e802b2148fa006bb9795ef8339f357d1ff400d6b772a71e640aec23a93a417d0056400ece68fe817ad7dd61132a3607e801b39536428ace40d52297d0035dc1ace68be806aef4d5aabec81616b4f339525ae7ace409902b3075bfa006c1c2d90033395157e5bf400d46c07d007fa9d8ce4015fbe2be8f,
  0x6a40aceba56b2935346675ced495fe802b52075e07ed4e57e801b3b3867352a98cda92a7d00364336d4bd9a9027d0056a546c88ed095a33a9967212ce6a9902e35345fa007f407fe803b395a6a407f400d9cfc3520664296ceba1a9293214c5b19ad4bd5a90133b3764472c28afe801b53446a402bc37983af7d003641f6c83f19d4b7d007fa00ad49559c843520561316d4bd17896320acfa006ce6a584ed2f12d6109bf400fea77352a4643d2ce4259d23322896734ed4bcd911c352045de9ec1ebbe801b09db672aff404d15137d0036720ec28a99cfb33a9761276d494d907d352036748aceb99844e352a2fa006ce6a19cd32bc1360ebbf400fe802b52025e256ce91d9cab32288673ead49459c833520164292c816fe801fd005611d7f53b5392b7d0036734abc5ed52c9309da,
  0xfa9debc879b5aa2eff26a552d50e1b58236bf66d746d4be9a9a428f12fa006c83fd9cd63395d6d6a7f400fe805b52aa6d606c23c19cae36b56fa01adac19b5a93520a5e25ec817fe801b6bf5fa026cee2be802fd003fa03adb111a9547d0476a68edae959057308a057fa2cebada9cb7d005fa006dac15a90436bf45782bf400d9d4d309de6a5eebc87583b0352a9fa00edae916c8f353e76113ed4967e801b6bf36a54edac11849f7d00367216cee259d9c321ed6a4aedae8d2e627d00b6a40ea8ed9a97b36b53fa007f401d78972f0906a68bf400d9cfd353e667532c1c41a95336b526415bf401590ce339fb60ffed4963e801fd0116a5eadac05a9037d0036401bf40359cad33a9a67492d4e599c853395b6a54ad4bdd90a63228bfa006b5bc9a97a28bf66a4abf400d9d4c352a7,
  0x708a7f400d916f3854570806bc881a95636c996d92ee1159c22938406fa00ad50efe801b6b5a6465bf401da9067d00370802db3a1a9f57d0496a697f4015b5d4384a56d88ece43d84013534cfa006e1155b64b3840557d2bf400db58436bf96a5f6bc38be80bb6c986d7eecf0ada9cd384a4fa9e2daea7e801aa7246a556e13cdb6237d0036d74edac259030309e06a7d2db123e802b84a36d6aff53c1aa1c35489fa006e114db5fb38403613bff400d2eb27d0056d88ac840184a03534b673fae1149b5d3384026a732daea3e801b395e67676e1147e803fd0036d7eadb11db5833840057bead50e59dc533b3c672babc601a92d36c96fa006d4e69a90536bf76131ff400db5fa3520bfa00ace9359d267d0076d60adae9da9cc2f1cf6a5f2db11be801b6b576a7cff40153b317d003,
  0x73a02e1169b5ae7d00351f66e7913e81ab85e86767ee7695c2543854970a8ee18dd90a939d55fa006e7415c2cb39df46da73f400fe803b6dd9611e6e13e583b27d00d709eee7691a95733c7dfa016d4e7be801b9df36a73ae7411c2a37d003fa00ae1165a9073840957f0ae768d91bf7d007708aeb5bd9903139d53fa007f4015c27b33bde6a69bf400d9c88323ce70a8ae165da9f639d5264342e7409c253385e66159edb12fe801b9d516d932e7405c22b7d003709eae7401c203385476a876d4979b6743552a6a55acebbda9ce36d39fa006e165be802b39606d893f400dc27a36c9a708aa912d9851836b5b7080adac2d9dee7d00560ec6c8dfbe801b85466d7f2e115d54097d0036d9cee1655c22a323cd672be91551c202353ecfa00ee13d9aa1d36d38fa006cf0b1b62436bfa,
  0xfa006db635ce843868a70c73f400db5ff3b6a473beee1b65aabe39e98709f6edbcd79393b6046483ee76a7e801b6ddc73b4ee7b9db69e7d00370956e7425b5af30bc073aaeed94db5877d00573a0ee18e9cefb3b6a2fa006e166dc31c3840c73c8bf400db6ed3b6026d89abc88dced3320b46799aed945b6763b601fa00ee76a3e801bb60073beadb3b5ce837d003fa03ee791d789a33d1d60f6adaeb9c2f436ddbfa00ae13efe806b9e96fa006e18e5cefa39df773aabf400dc2053868873a0bf4015859036d3c6d61ae769dced23840b6a5fee791be801b9d57709f2e741dceaa7d00370bcedb135ce82385e973b46db62d9d7839df670952d53755ed42d6a7fa006e18e1c2a436dda73a07f400d770b7d4f270812c840fe802b9d5670b2ee7419ce81384aa61286d55efe801b9df5,
  0x6a882ed967e801fd01376caef3c0dc31e7d00376c0ff4015db7b33d2073dd2e76b1c2073cf5276e8af3c09cf9c39e9bfa006ede5ddb533cf51613cbf400dc36d3b7e670a9af3c01db2b3b6a876dea917d9db0333b4373d33f4047e801bb7476ab9ae7ba9b7167d00376d4adb143e802b3be24eeaaede59db7a39dfb76caaedbddcead39f39fa006db8b5ce857d0056d89ff400ddb523b6a7708bae1675aa203b7467081aed95ddb2a3b60773bf2ede57e801b3d1f76d46dac41c2a67d00370bd6edbdbe803b854d76ca6c891147b33868b76c06b6359cf243b745fa006c92fddb2939dfafa00bf400ddb013b60673d2ece94d608a39e9976c02edbd5cefc7d0076a4c3f4017e801bb744678fee7429c22e7d00364702e7ba1ced433be173c8eed955c2f53b60570a96edbd1cf4b30b22,
  0x73f16f4399e7ab3b889fa006f3ea1e783387cc73c9bf400ddb7d3cf5876f32f411fe803bb74b79f4acf5c5c2303b7eafa022e7e33e801bd096fa00ae7bb5c3967d00379e0aedbeddb2d3855076e92ee0e5e7d239fdb73b5bf4015cf4e7d007fa006f4119e7aa3cf5773abbf400de7823d09579f46cf349859239f3c76fcee1df1b6a03cff679ea6daecbe801bb7e979e06e1181ab0f7d003679a2f4115e7a92f3b276cb2ee0e1e7813cf5676c13f4037e802b566efa006e7bb19e907d04f73f13f400ddb7c3b6aa73d36f4111ced67d0056d762f3e9560da3b60a61822b00a3e801bcf5576e8ef3c15ce867d0036d622ee0dddbcb323d373c96db145db0436ddffa9e6f3e91a9d132334fa006edbe5aae73cff36da7ff400dc27f39fd973bf6cf345dba33b6a9fa00af3e8dcf4d3b7e7,
  0x76dfaedbfbe802bcffb7a092dbdbfe801be8a777076cee59f42a7d00376d5afa15df4027d0057d146fa655e84c3b92a79ff2f3c2d928936e81fa006fa3d96d82387ce7d007f400db74036de279f52f43a5f4293e94576fd6e7bbdf4012f3b479eb2fa15be801be806fa00ee7441cfee7d0037a12efa3d5dc1d385f1fa00ac3051e7fc3e94477112f3ea990343e8a5fa006c8421db563cf5a73e7bf400de7d43e8057a08ff401ddb2e39f3e70962f4125e84b3d1376acdeee0efe801be8a476e96a4299cfc67d00379feefa3cd92613e80477072c9585c36f3d09873fb6e1b7de8233e8a3fa006f3ea5ceff36c0370c7ff400fe802be80379eaef3c25a9aa3e8a279e0ef4121e7fb7d4f46a886fa14be801fd005fa01adac4dceaf7d00376c17f402de7d33e8015aad6ede6dc3473e800,
  0x7d153f401e00813e9e973d42edc01f4a47d00bfa00700419aac27d0537d013f400ddbf7401f57d32ff405dcfa03b88e6470f00911f47c3b61073ca300697e801be8aa7a312f43b3e802fd0037a137f4095f454401f47d28eede7ddbcf3e9e87707af3eb5f4cb7d005fa00700691f4043cf5d73f1ff400de875401f37d1ef00411aa9a3b92c70966fa3e5dc46353f67a2730068fe801b6c057d14ef4629b7197d00379ff70040dcfef3e9e77d0af0068be803be8097d00ef43adf47b40152fa00700409ab603cffc7d28bf400ddb57401517a1d300405f4533549579e17f4015e89c3d13a6484aede7be801fd0077d1eaf3c31f4037d00377116f4625cfc7385f273ddefa161e7fd3e9477d14ad4c19aae93b74efa006f412df47a387307d0abf400de87439ea07d00afa3ddceb03b88c,
  0x8048f00429f4563b6b26df8300ba3e803c1aa4fa00b00927e801c03377a27b06bcdf4067d003803eefa175f4f53e80d7d297f4015dbf841aa37711eaa566012340298fa0070694de8c67d007708cbf400fe806c1aa2802af00b9dd018401598020f0694a00fb41a0273ac700923e801be9eb8048b06945c3997d00370d26fa3f200d341a007d3d2dbdcbe802c02977d016f3c3e00ab3e8acfa00700b9a00833d1dc6da8bf400de7877d00567c26cfacbe805c01588034b0091df47d3d13d7d332ed987e801bb611802aae744d860b7d0038020aee5f5f4f4401f767a4adb8d200d23b9cc6d9ead5399f42d30d04fa0070069fe81dbcffefa00ff400e008240157fa00b0041ddc964029579f5afa669f4cc3d1db802a6fa16fe801fd00d80207f4015ce897d00379e1aaa56200a93d09d,
  0x8340f0cc0a0d7b41a0973b6afadee014d43351fa02f0cc0561543ba6efa0070cc020d533841773a2bf400de8ef401fc805d3f402e0d2b3e8af835eaf41460d0341be67a27f006b3e801c1aa87d33ae1b95f42f7d003fa00b06961e93e41b4767c2b00e260d7a3a1bf834aaedc0d84a63eb2bfa007f4015f56d39fe37d29bf400e0d523b9cf7a1df00ba9f4f63e94e70f07f401e0d2a41aa780492ee87be801c1b46835470695dcff17d0037a3bb06e55e7b03e9ed834a700e22014c4029a8340706bd9f4ce4015bfa0070042fe802bd1de7d0bbf400e0d0141b4580352f4141db3136e85834030695a01247d005802b2fa8f3e801fd4f58021306bd5cfc97d0038052edbdcdab3a41b4461652ee10600fc41aa579ffef43bdf51d40299fa00706955e8ee41a057d513f400e00d44015a,
  0x866abf400e0d7d41c898660af414df5be4349680716fa40619d2433f7fa9ed010afe801c1b4b8049ae7bda19aa7d0036421b0ce9e19823e9f0867470d11a0d057d0057a2830cc1de82943495fa007070e5f4583cf6386607f400e0dcc433f6835f306e6a19a936e87837cf0696e198141a0b7d33ff404fe801c03db86602f48c1f51f7d0038021b0cc1a0da441be9834b2fa8fde93f433f5fa00ad5b1be803c033cfa0070d111e78939e0670e6bf400e0d7c3eb2d7d51bf40159e94433557a1430cc17e808c33f47d1ff00e2fe801be9effa01706969f56e7d003805370ce920dcb41be87d656ee6060d04433f37a0a30cc1200ae3b6b4fa007006b600863a1c07d47bf400e01754015d8049706be7e802c33538354f0cc0fe81ebb9d0806730ce8be801c1aa9834aef4641f5467d003,
  0x869cf06bf9ce8c7d00389803f40160dce7d059867531315a0e4544c06834bb0736e1a2435854fa007133d6019f41d2a86613f400de9687d0078692f06e760da644ca5837d7070f219fc433fa8049f13157e801fd00b7d79b133d1f4097d0038071b0ceabe802c1b4d8688efadfe017744ca4839130cc2a1a4b4047cfa007133ce19847d0057d5bff400ddc4a43537867ef004420d2e44ca37a146fb0760d0641aad802bf1314fe801c4c038674f06975f5977d0036ddaf070efea7bc03ddfa01b13149c43a44c028660f0d39e19fb43359fa0071314601c644c01fa00bf400e0dcd44c00fa00f0736619d34047b83556e8351b80a41beb7d0c3f4017e801c3497867eb06bf219837d003834170d39a0e1c3ebcd76ccb0cea200d741aac8674bf401e019e43358fa0070d11e19fa41a0c,
  0xfa0071316a26cb465f386b13f400e260444de886936f415a19d644d49899ef1968e0e6e435da7d662eed87e801c6553fa00b1940e26a37d0038994f1968a1a75403e0fa00f136620dcf46552898aff401586d444ca9fa00706e7e267b4655161beff400de9b844c0989a8b19401cf7c44d48808fb0d62a26533d2837d79ff401fe801c35d986756f43d6262b7d003899eb1365e26033ebd0869d2c95aa0d7f44de68661706bffe802c4ca8fa006eeb09c23541c8d6d8b7f400e267a44d47898ab013360e1e7d0058980b0cc3219fd41a0f869331365be801c03df8085b133ddd01b7d0038391706e7a262a388767d6ff0d12fe805c4ca7899470d3aa19ad44d46fa0071315e198544c07898a7f400e01c7433fb8980700bc1dd1143539fa00b133da26293d3bffa0270d623e801c349a,
  0x7d842fb08be801c4e8a74566f43de32ab7d0038cbeb13b6632837d0057744b0d8b20df844deb89bd319b9be80ec367bfa007f40a6271c41c906b00ff400e32fa465588caab1991df5c144cac8ca0bf404619d73b9d67d20b1366fe801c669689b32f465a19af7d0037a7830cc3e32aa3d3c2fa00bf402e3282435dc8cb471969dceb544d4bfa0071991be803c65578caa7f400e2605466958ca0706c061a763a2647a5a7133ee32a9465f67d8df138e7e801c1d2e899f2e8acdd0937d0038ca0319915f4d27d00786a771316e0d5846556899531941a1a4e3e8b5fa0070133e26a4465f5898b3f400fe802c4de989813199120e964335e89b2f196960e1f389168085f138e3e801fd005869d719415f5717d003fa04b070fdf5e841b508369f13666265444caa89a8f196921a9d402a2,
  0x8040b0db35f63947f46fa0071f95e32ad47e078fc07f400e328541e6e89a9b06e8e3f297d007fa0231fbda3f01465fb802cb00e53e801c67398fc02e281be802fd0038cdcf19e221ac74669a869df1f95a0ee747e068cb531942e02197d005fa0071fbd6332444ded8cab3f400e274547f448ca1319ba619b047ea58cd2f13b6e198841dcf8693f1f957e801c7e057a28f1fbd226a67d00389bd7136760d8141bf283a5f138f232d447ea48cc8f196a9e7b44353ffa0071fbce334b47e0473a37f400e328444d4d89d1319ba20d3147ea3fa00ff4016265646737867ff1f94fe801c7e0376eb313b6a33237d0038cb4f0d3be2606465f986c571f94a26f547e028caaf0cc41f5e93eb34fa007f401e32fb47e01fa017f400de96a47e008cc8b19425dc244349f899f719923e802c35dd,
  0x8ca1bf4037e805c97f4fa00b200e3e801c4fcc89b3f1fbea33267d0038cdd725e923f544669d8fe8ff4015dc4d497f3fa00f25c123fcb4371efa0071f96a3f0447e0a89a9ff400dddda47fe88fdef1993619d9497538cd3725c0e32d641bf48068b25e8be801c4f2d8fd4ff401e32ae7d0038090725c0a328641dd18fcaf1fe63e802c97518fc0f25c063f7b47ea9fa00725c020d327d00b8fe8bf400e26cf7d00589c7b078823f5347f488cbf70db3a0e49435e0868a31367fe801c371d8fdeb19e2a3f037d0038cb571fe5e2746467d97762b138fa0ec047fe68fd4b19bade8a447ea8fa0070d3c63f7a465fc8fcabf400e267f47f47fa00b0738a0e2137108839c3196b23f524673a866c31fe5be801c669b8cd33f4017e803fd00389b3b19e263f02405c08fd471317e337447ea7,
  0x8fe9725ea60f604687c9308b2639e00b449759fa00725c264bd347e0d8cabff400e334f3ebd78fdf707b064bab44d5292feb0d64e4b8341f1086c6313907e801c98978fd5713b821ac97d003fa00b2639a33c6405c38ffd325ea24bfa47feb92eaaf505a401c49758fa007f40161b407d4f97d66ff400fe803c687b89d1ef3c6fea7c4989689963200ea4baa497f78ff331fe6fe801c7e0c92f4719e36339e7d0038cd3b25e9e3ff4403e692ea72611a32877d00792e0725c1e3f2d49895fa006ee8a7e802c7fea89c7ff400e4b81497f68cc9afa4261b184371f92e031fbee3fcc7d0058fdf326117e801c34a38ffcedb3fdc2af7d0038cbfb25c19f63a41dd28fd531f96e27477d0178ce76d62a63fa444f2efa00726113e821c65fe8fc13f400e33c547fe98ff2ebd5320e9949755,
  0x9614719bc5a9b14989b8cb6325c323f577d007960a726627e801cb146960072c15e3f2f7d003fa0172c65658293d1eb930932612e58017d005901172c3da01a440487fa00720372406d7d0618fe9bf400e4c4c4b14592ff2f41723ff649939931cf2c15be809cb0068680b26623e801c989a92f532c3d5b8fc7d00389d2325c2e4c244b14492eb3015d633c74b0a5fa00ae2aa23fce4808cfa0072c15640454b0058fcbbf400e4bfc465618fc1bf40161b90499388cfbbf402e32b04b0a4fa00f1f97be801c812a9308f2c3ce34167d00383ba725eaa4c4b466a07d98b200f24b844b0a38392b25c2a401d43544fa0072c14e26814b00390113f400ddced4b0a28ff3719943e802c808b92f4ff40ae26594b00286a86fb593e801c97f992eaf2c1463f067d00392e0f0d3d24bfb4b000,
  0x9632ff40164c4e4c9f48ffdf26632587c497fe92ebb263b61bb94812efa007326923f5847ff0898cbf400e58544c9f39628f324124c264975e931d72c66658cb4b0aa8ff3f3268fe801c81cc8a0df2c16a401f7d003961eff401fe802cb1e8746133268a26d24b149933132c8de58a37d00dfa0073240a4bd67d0058d05ff400e00dd4c951960af32407e80fc4cb59600f32402587b499da8fdff13e0be801cb0a99628b1fc02406e7d0038d19b2c16658534b00993273205f227e84b14886ee325c36582b4993bfa0071f982580347e10fa00bf400e4c4d4687f8cfbf2c65e0d347d0119614b2662a33a04b1e67aa0bf4017e801cb0a8960ab2037640467d0039600b2c163e803cb147869eb200fa5852497fc901b70db4e1b694812cfa0072c65a582a41dd57d037f400e58024993a,
  0x9948bf400e58f547ff29629732b9e64d34c9598d103324264cee4b0ad9647332923e801c8130fa00b2c17664837d003961f72c8ee33f13887f92ebf2663a58cd4ca979934bf4017e805c3862fa00732b9a64fa4b28a992abf400e28604b14c9920b2cb67e803cc958960173291e64d24b1eb8fea320107e801c81ce8d0632c3f264aa7d003933b72087664824c9f799347268b2587d4b0ac963332c8ebe802fd007fa0073269e3ff84b00c99207f400e58f44c9578fd633241fe808fd0059313b266366481467439629325ebfe801cc9f69920307b17e806fd0039331725c3e406f467e27d8533291658cc499dc961f32c3edd1d44c956fa0073241a4c76481cd9025bf400e017d4c9f5961532c66a40be47f51fa00b3291258a44b00b960b332697e801c691f96013143021aa37d003,
  0x9c40707d9a40497d003934fb3895e71297d005836b738e5671012f6dd9331f2c3fe64ad4826ffa00738bda64857d0657dc0ff400e58074b0af92ec332ba9f45f4e345965172c17e654c4b00f993f33895be801ce206995cf2cb72410f7d00389b4f38bd658f63d0affa00b32e2234b84e3449345b2c8f665244e2a5fa0073242e4d3e481d099213f400e0f634e2059952f38bd240983bcf89615b32ba664fc468838fcc72087fe801ce2a4fa00f2c3fa1c317d003fa05338bcfe823ce2049948f268ba4bd84b0ae8cb6b2cb6e654b4e2a3fa007326aa64844b32a8cacbf400fe802ce203993eff401e4d164e2a28a18332ba2591d41fb4900833894be801fd0059934f1fc0e34197d003963373894658564e201992af01d5233524e2009920f0db5a64fb4ca98fa0072614258064b1ec,
  0xfa0071a84a65c54fbf3fa00ff400e71544c9fefa01b38bea40c149b1f93323f404e71cb3d3cd8fe0b38e67e801cfb53995d73ec0fe802fd0039c5ef3ee8a58304e20a8fd6bf401e4d674fb529633f3ec0a71a37d005fa007390de591f4fb5199713f400e4cf049a80fa0173ec0264d6499429c40f38be6717b498039629f38e63e801c99e19c68b2cb7a64867d0039651b32bb271534e3e7994973896658f74e209961ff25c4e712b4e348fa007326b671034b32d73fe3f400e4d3f4c95d993f7324364bb14cb3b9c54bf4016654d4b1ef960bf26647e801ce3e69c4abf403640717d0039c40b32e2a40e846923995d338963e803ce34799217f402e659c49a7ffa00732bae712a467e58ce8bf400e71024c9fc9c54738bde3f3249941965b72c8fbe802c99e09c4a7326b3e801fd007,
  0xfa00b26157e801ce2ad7dcb32c18e65ee7d0039f74b3897658594fc9799857f40167dfa481d49f6ab3f39a58314cc7cfa0073eea2654f4b3309967bf400e7dd24fb589c7d3f4046409a4e34c9c41739367e803c99e37aa170e553e801cfc969f7470829665c67d00389faf38bf3e824ccbdd9f6a7136abe802cb1529f6073ee9fea7d4e2acfa0073f11a7da97d0077d49ff400e7d817d005934632d0760f8c4e4899f6032664e712d7d0679c693268cbe801cc9ff9953ae283e64af7d003961633f11664874e3ea8ffeb326be71cc4fb569c5f33ec1a40e94c95ffa00738bee65ed4fbf59949bf400e596f4cbdcfa00b3f11265764e488933c33ee9671a4466089c4b33896fe801cfb559c413f4015f5777d0039c72f25c5259be407a6996773293a717c4e3e99935b3ee92654e3724d,
  0x998fb263da721e51545fa0073f12e712f4b2939971ff400e7e4c7d00dfa0232d08241124e2af9f9cf453d6350a4fbfb992c33897fe801d15449f75319e663f0c7d003fa00b3f6227e244fc9a9f6b345157ea7dd14059f613f407659214e52bfa007f40165a0f44fd99985bf400e7dfc514a49c8773f3a6663e4e34e9c55b453ce71ce514049062332947e801cfd389f88f20b0df5287d003fa00f38bfa7e4b4e3ed995df4514e7d8451403960c73eeaa71a6514a2fa0073936fe802cfb5a8feaff400e34e251402997bb3f3a27e234c961fa027f401e721d7d0059953f390f3e801d14009f6af2039a659f7d0039f60f333327dfb4fbf992ecb2061659704fc989f88b2ce02712e4e48bfa0073eea67dd346a63901cbf400e71f57d00b9c6973ec267dab4cb3f9f7eb3f1227d834b3cf,
  0x9f9d74b409acd05140a992c7f402fe801d2d51a294f4b406404c7d0039c9bb4b4027e9d4fc9da28af335ba71087d005a280ff401e8a7b4e48ffa007453e67dd64b1f5a2a8bf400e0f3e4e5cc936473f1368a53514a9967a33f62e7d86515e79c69f45167e801d1409a29eb3f3b28a037d0039c91b3937a5a104b3d29fa73390ffe806ce350fa00b3eeb66501498a7fa0074565e8a7a4fb5da28abf400e7e4d515e6a280bf401664d9514a89f7572d0868a5241ddd9c4bff405fe801d15479f9d33f62a8a2a7d003fa0573f1328a024fdd9a29474565a4c534b0b599543453dfe803ccaa2fa0072ce0a72464fbfca2807f400e7dfd514a79f93339377e802d15469c9b7f40be8a01514079683f45657e801cfc9ba28033ec3266177d003936e3453da7dad4cbe09f893395ee7d854cd1d,
  0xa2bd33987a96825168aa5b473f3be8b1c52e96fa00745b66710952df7a5aa7f400e4d43515eba5a072d30a652a4e4919c7434b69e96a94b3d4a2b334b91be801d2d579c9bf4b41e65f17d003a5a03458ebe802fd06b86f974566e7dff52df69c6a32c91a8a2d51689fa0073f8b28a057d0058ce97f400e7dd77d007995e7393827e9e52d569f93b4b41a8acc515eaa29f31481fe801d2df5a2bcf3f63665c97d0039fb174b912290346929fa0174b6967eed4fb5f9f89b3ec3e8aa452d55fa0074b4167e7652df4fa00bf400e726f5140ba2b2f2d306418a483159f7fb4b6928a7c4fd3d9c87ff4017e801d2df39fa774b412668f7d0039f75b3f13a8a544e5cda2a8f4b68e7ec54cbe29f6bb453ea8acb52d53fa0074b40e8a044fbfe8ccb7f400e7247514aafa00f333427e2652d52,
  0xfa03b3f3c68af652d5ba5d2f4b42e65f2546a47add74567be801c6b07fa00b51bce64b37d0038d3934bba65a127d00ba2c770e7e296d4546a3a5c8ff40168ace52f38fa0075194e974b54603a28bbf400e9684546a2a281b3334e1b4752e99a5bef5194a65ca5460299a4338993e801d2d5aa2bd75194697237d003a5b4f4bba2729854600fa00ff40367dd852f37a5aaf272cfe802ccd22fa0074567696fb4b3d5fa02ff400e7d8852df9a5c8b3ec468a567d0058d4cf3f63e96d34fe7d9940bf401fe801d154d997c74bb9e96ab7d003a5beb4b42696834fca0a2a974b9227270515ec9c88345b6a71a94511afa00739602657a4fdde9922bf400e96fa52e97a5aab3f14266904caa5fa00b4bb9a8acd5140d9ca5f4b6a3e801ce5cfa29573f8b626377d0039c7e3f401696aa4e213,
  0xa8deb51966a3037d005930b74be2e977554748a5c972c92640264e671fa007f401e594c52fdaa5e73f400ea37a4e3f5a8cab51e5e7e294ce61a8c0b4b6b68af7547e6a29ff458ffe801d46a89c42b4b4368b6e7d003a5b5751962a32a54747fa00b38e96a3025172da8d473fb3e72994e494fa00751e5a979c4fb63a8ca7f400e7f3f52fd9a8c073f3ca7db17d0139fd9b4bbaea329546a79684b39887e801d4746a5d335195e8b467d003a8c0351e5671aa7d06d9382b4b6b2977452f3aa2db751bd9f7f552e9bfa0074b433e803c6a69a5c93f400fe802fd0119f8a33938e661a5172c939675195a8a5754606fa01b4b92fe801fd005a5bf351bd68a2f7d003a5dcf453fe8a077d007838a30e56a7e78546a5a5b532d3125a8952f39fa00751956972454605a5ab3f400e4c0552e9a,
  0xa8e93f400ea305548899fa873fdc3e809d5f569cba757c1a7ef14ffbfa2aa34c0b3e801d5ff5a8df33ec57e802fd003a8fcf5811296af4ca099fe3f57e969687517cea8d5351bee73117d005fa007f402ea3a455ff4a8cb3f400e97ed54888a8c1351e6a19b97d007a8f2f57e9297765460ba28c34518be801d5ff3a282357c12661b7d003a5bfb3f8ca8b6f547e99329757e8ea35452f3da8e8f272da650455f53fa00757c0ea3cb46b09a2e5bf400fe808ccbe7a5abb1a5f28bbe55f52a8deff40167f8f546aa7aa234be33e801d5f519059357c06a3a37d003a8d4f57c028b47547e8a2bdf4b6ba724a54749a8caf520de1d2452d5efa0074c0aaa37b46ba7749dff400e733852e9da8e8b51be68a3052f3cfa00f51e63e802d15f0a2b3f45187e801d46a99fcff203b2a32b7d003,
  0xabf4f57c2aa3a67d003a8fd7583a27f694ffc1abeaff401697c756137abe0f5236eaffb514b4fa0075197be806d492aac08bf400e96d855ff9a9113f407eafd356098a8f37520f3e827d17d0a28c757ea7e801c08ecabfeb5839eaf837d0038d6b357c26a3065474da2eff58123e802d488bfa00f3eeda8ad15186efa0074c332affa547ecabeabf400e72ea7d005abe0b39b0e4e0c4e2b8a8df75839aafd2546ada2c8357ea3e801d2fdea5bfff401eafaa7d003a8d575811eaf824b1fbabf4739d867e7a4205ea8fd34540e8a8156096fa0074c0b6a41c55ff7abe07f400e974f5474cfa00b52366afa95307cfa01757e9eaf817d00d99c275811be801d5f57abe03f40168a097d0039cd833f15697c63d3d493a0b33852a3f455ff6a2b43520ea1cfd52e9ffa00751e6ea32d5460c,
  0xfa0075862abc295492da8cbff400ebc01578a7a907b333668c1057946af0035e15eaffd7d071ac1335e657e801d5ffca2d275198296b17d003fa00b5e3dab0744e3f99987357eb27f425613a9ce27272e6afad57945fa007f4016af854b5b799237f400ea37f57806a5fbf3fdce8aaa7d00b9c4335e3d6b04c4b01dabff35812fe801d7944ac1cf583aaa41e7d003a8f3b525eea32f4ffc2abf535e156a307578059fb2b5e3d2b02456139fa0074c33be802d488dabe13f400fe803d78a4ac12f38c267f9155f5ba5b635e3ceaffc7d005a2e634b6cbe801d17d1a5ac3523728b497d003a8dfb583a6afd44ff23ac08f5e14e97ef7d007a9077520f6b04b578a2fa0074be42af8455ffaa5e7ff400ea44557802abfef2cbadf7cf56099a8c1b5e146983e57801fa00b01d83e801d7800,
  0x9ce2b33d57e801d9153af28f6440e8aab7d003a8c236468be803d47f1ac2775e8e2bc047d005abf5b6440ab04e52ea4fa007f4036b0c559151abebbf400e9840578aaabe1b64402bca34e677af14f5e16aa4be7d0077dc2758633e801d79e8af0af583b697a17d003af00f5e8debc7b420ffa2beb57ebaa447561dbfa00b5237eb09d55f5efa0075e3e6bc534fde7ac313f400ea3585609dac137f4016bc2b578a9af1eb4b452bc03579e7a30435e167e801d7809a8f3f4c342af867d003af14b58136b07554611ac0975862ebc7a5488faf0ab525f642055311ffa0075e65e9751561daa8e9ff400ebc52579e6abff751e83e802d78a8a911b57eb6bc2a51416fa00f5e163e801d7947af14757c37e805fd00393aaf520fea46e54750af0a75e65a4ed353080af0075e3deb09c52f42,
  0xfa01764b9a42064cd2bfa007646a2c8aa52e06fa023f400ec88259158b23476491e8c6153122af1575e176b0775780db22a75e8efe801d9296b22074b45ab0ee7d003fa05f58143e802d4753ac4574c5c6c88157a8aa5b6b6469e73145794cfa0076491ab04f7d005ac27bf400ebc7d59295af3335238641675627ca8fe35e3f29890591f6a30475863be801d5f60a62dff402eb0c67d003fa01bf401ebc2d547f2af2935e66ebc0559156ac3b76441a8c3957a89fa0074c0ceafff591f5fa00bf400ebccc54891af1f3649127ea45794baf3cf64696afd7579ea9c4d7f4017e801d9155af15364416afaf7d0039f6335e3eebca44ff26af0b35e8e6986855fffaf0136469258af57a88fa0075e66ab0ed591f3ac09bf400ebc7c5780ba911f52876b07655f5fa8d636468e96b246752,
  0xaf33b52886c924591fbb22b35edefe801daaa4fa00b51c16b1177d003b252f6abcea4715aa04a28d35814ac8fc5915baf29bf401665575aaa3fa00758b3abcf6561e0ac31ff400ec8d45aa03b248f64ba68afc5aaa2af1fb5eb72c94b547f4abec36a94be801daa02af477212b298917d003b23ef6a946bcce5aa01a002b588bebd455aa00fa03f646abe802d794efa007586427f445915aac45bf400ea4c054932b22af64ba3e803fd005b220f64926c8fb59337a2fab33d5fe801d4a6fb248b58b36a4217d003a91c35eb6ec8d3591f9ac1df5e17a968b59298af5135210ec8ab7d007fa007646a6c88350103a2c8ff400e73b359159ac3bbf404ebc2e49e48fa00b64922bc0654614ac13f588bbe801d794db22ab583c2b09f7d003b220bf4016740259297af4735863ec8d2579ec,
  0x99e136a967e803daa09b554b07162c8ae5ab48fa0075e406d57a481e2b54abf400fe805d61e2b540b64936bd9657b2e9671f6ae5fe829d79f0b26735e187e801fd007ac32364bb2d52a7d003b23f75edf7e80bd4756fa00b6a962c94d5ab47a610b646b6b0515631ffa0075e682b1675915db5407f400ebcf75933bfa0276abded52949c6eb22175eb7ad501546b6ac2835e8ffe801daaa7b540364e2be812fd003a91c76a95e4e865aa07af0bf6ae56c8fd7d00bb253364baeb00156142fa0076abda7403591fca8ccbf400fe802d79efac1e31a60aafd95ab459fd13646b2c8ad5933ab24936a95be801fd005fa00f64432af897d003af5b76abd697a3549d2a2ab35e67ec94c5ab44b23f35eb76738c5aaa5fa0076492e98b954933ac3bff400ebc575aa05b2353f401ebd1e57b2c,
  0xa8eaf2c6cab1905ac89b27b771112d5cc57813b55f370e97e801d929fb57cf4cacfe802fd003af343f40d6b0525c3f4b555358652c8d75933eaf5bf4055ad5a47d005fa00770e92c8af501a5fa00ff400ec8875c3f3b572f70c12b02a5ac88b27176ae6ad57c591ffac28770e8fe801daa0bb249b64e36b0f17d003af6fb70c0ed55454a73b568ff401ebcf85abe9af51f6443ed5cb5c352fa00770c0ad504593dca624bf400ea3d35c351b55ef70c06afb2578b2b235bf4016c94e5933dac4636ae67e801daaaab554f51c1eb0c97d003b221b6a96aa3ab5aa0ab54af4be6298ba5abe8b540f5211ad57b5ab49fa0076b0debdbe591feb568bf400ea5605632096a3b5288fe806ccf0aa93076abe7e802d93dbac59f6ae63e801d915eb55eb650aad5037d003b25375eb7ec8d67d005,
  0xaf3476abfae1d35abed99ff3f4016bdc05c3f9ac6e346326e1ab5c498fa0076b36ee18346b12b5913f400ec9c77d01db57377139ed5565c359b874b70c26be0f593dffa01771123e801d61e5b86ab583dad5067d003b860b5e90ed5f559201b56975ee07e802dc497b253f52b12ca165ac8bfa0077139ae1aa4b5bea322ff400ee1827d005b87476b36a7db75c358af5237111fe803d947db86a758657e801daaadb860765332a3347d003b271b6a976e1a95c3f7b57d36b0eee1814cfaab54175261ad61c57c6efa00770e9ec9ee7d007a336bf400ebd705c357fa00b70c1ebca95c4959f9fb6b366d57d519b6b573321043e801dc3f6b267bf401629f77d003a64c76abf2d5f44ffcaaf65f71116a4ea5947cac5a364bbed52d5c356fa00770c1ad50559160abe2bf400ebdbf5c3f5,
  0xb587bf400ee2745dd45af20b6ac02b1e14cc91af5c77715ae1ad5dc06b889370eb3e801dc53aaf16b773d6d6467d003fa00b70c32c8d95dd44af0cb71626e24c5dca5fa01b6533ec8b153305fa007f4016d57f5dc05ac0aff400e97f55951eb8753713aabd9956147b254352d92e2245dca4b86b36b0fbe801dc3fbb8613773ced52f7d003b892f64e46d50754a76a34ab71622e1fc5dca3b591752126b1b95c35bfa0077714fe802ddc03b569bf400ee1d45dca2b888f3fdf2d5f65aaafb28fb7714ae24b7d005fa9f96a97fe801daa0fb55fb77146a4247d003fa00f6b372a5b15dc00b58776ae7abc5a57815b555b5eb8ee2235c499fa00770eaad645501a7b54bbf400ec9ef5c35ab86aff4036b11a5ab4eb860ff401ee1fb46bb1fa00b71127e801dc537b888b64e42b02b7d003,
  0xbb8af7716ab2317d003bb80f4c36eee7b5dde8abed37113ac88a7d005bba8b778dee2265ad2ffa0075f30aee5354bb5b5a5bf400e4eb07d013fa00f773e6ee2b57d11bb9eb77662ee034ffcda30f770ebbe801ddca9b8b1364e4e675f7d003bb94b77167e805ddc09b57df5e19eee7a5dd48fa00bf401ee1ae5c53cfa0076b37ee18656009a962bf400eee5250247b8897f4016d5305312ab240771136ee2a5dde6b8a737162fe801ddca8bb94758b5ad61f7d003b87f777162ca185dd47bb8a76a986e24d5aa11bb80764452b0045ac8ffa0077765aee2954939ac28ff400eee015adccb89d370c37e802dc53bbb8036ae82e29c7d00bb55ff39db7e801ddd46a02137715ed66e7d003a93af77656b0f3592a3b5a5771132e1fd5c5d9b8933773dbe803d3267fa007713aed5cf3a772,
  0xfa00764e56e2ee5de8aa6257f400eee7d5f5f6bbb3377b66bc345ae6e9fdbf71142d6705ddebb86bf7d917e801d6503b8a7b773f296b77d003af8e77d41be802dc400bba934cd5eee057d00db240b778ead5815c67cfa0077d912e2c67d005a9097f400eeecc5de89bb9f370c42d5595f555bbbcf7d416d6bf5f5f4b22cb465afe801ddd4bbb95364bd6d5097d003a5dfb7d692eea45c5ddbb8b36b87ae1d75f5f3bb8137d412e29e5c53efa007778e6e1af4fdf0fa00bf400eee7c7d007af8477766ad6205f553b8b177d40ebd235dc0bb56a3f4017e801dc3ffbba8f650ced6977d003b29037d40aeecb5dde9ac0b370ebeee045f551b5afb7d4068c165c35ffa0077d402d5f859205b591ff400eca685c5dcb8a776b382eea35c49ebb94f77666e24e5dcaab2a3f718afe801dc53d,
  0xb58876b887e801d9524fa00b77b72d6717d003bb95bf405eeece7d007beaaf6b112ef455f55abea0ff4016fafb5aab5fa007f4046d55a5493cbec8bf400ee2ef5f737b57e76b38efad35c362bbbd7713c6beb154c56b8a7f718bfe801df5f9bebeb773fafa837d003af03371642ef1d595c2af84b7d6a673685dcaebeb4b7db9fe802df559fa0077d426fafa5df2abeaabf400ee2c75ac93bea0b77676ee2e7d005b2ae3778f2fad259346b5b9f71147e801df697bba976445efaaa7d003b8bbb7db9afa825dd4dfa00f7d6a2e1885de8bb893f5e426e3165f558fa0077d91ee29f5ddecbea07f400fe809d9484b5567713c2faa95f696fa00b70c46fa815f5f7b889ff401fe801dc67dbea0377176972f7d003bb817f4016ef1c5add0b5aff7d91ae2775f557b87ff7d41ed5d15f695,
  0xbea177d436fb9c7d00bfa0078395eca1b60e07ac3d7f400eeef757d16bb9ff77682b1e45632afa00f83bdafafd595c4bed337d933e801df7d9bbe5777b7aa3af7d003af5337dbaefb745dd50fa00b8395aeecf60e06bbc7b6584efaad5ad34fa007f401efa855df2dac82ff400ec9f360f44b290b6ac1ad6c160ea5b2ae77d432fb4c5ddefbebf383957e801e0e05bedcf83bd2a3377d003bbdb76a99ae1d95c403beb537d92eee7f60ea4b5ba37dbaafb245ae71fa00783bcee18960e04bea13f400fe802df5fbbed2f6bb02ef1e60ea3bbb3b778fafafc59208b5cdf8394fe801fd005b8bbf6535667887d003bbd177d42efad47d4fdbec8f8394aef6d60e02bba9b773fefb4b5c4a2fa00783947e803e0e01a2843f400e993560e00bebef52b2ad5aa5f738bb9fb7717ecab95f5fa,
  0x3ea7f60ea7]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem smallCert1 : smallSweep 1 0 smallBits1 = true := by decide +kernel

private def smallBits2 : List ℕ := [
  0x96aff546fe802865450960ff401fe80584bf6faa341f697e801864060c9ea0641c32037d0030640e1f41425d37d519032aff5463ea8b865440c94a12c1825ab064a5fa007f5458258304bf50c8abf400fea8a864050c80a193d0192b019560974a12e9419037d00dfaa29f544fe801864a4096aa12c140c837d003fa00a19150000306404faa240c95425d203205064aa12e93ea8881955fa007f401425aa7d00b032abf400c2582032a40320bf5443ea87fd50e0000a12e8fe80383204faa1bf5433e80184b530654612c0c0caa7d003faa17f54280c827d509064a60c94c00020320306407f5423ea83832a2fa0060640fe802fd00703207f400fea830320200007f54140ca901952faa08064080c817d005faa07f540be80181951faa0206407ea807d00300003f53ffe9f480000,
  0x64162596457d40960912cb22bea03f4c0974812c1212eabe8038af58fa0062c11c578404b5afaa53f400c4b7c032aa0fb5225e5fea9407d59faa4e1f4243f24097e60fab21f923e801896a812e8e0642bea937d0030fd2e2be9c4b2c097470c952191644b047d005097f22bc1c32a406548fa00625e580c857d5250c813f400c3ed404b590fc8e12c27ea9207d5812d4e1f91c3f4b096a7096b20c967e8018974612cae2595fea91fd00312c0e0642432547d0130ca8e1916025fc06547fa00a25bd83f237d522fa0061f69fe806fd52103213f400c25d4096a60faaff4017ea9007e950fa0e259583efb09606faa3e0c963e80187df60c94ff547bea8efd003fa00e1915c3ed37d0110c8ae1f91419047d51c0c80e12e9c3eab07d56fa0061f4183e8304b570ca8bf400c000407df5,
  0xc8bbf400c70850c9e915ff7f54cc4b2e0b139fa00a38924584d0320dfaa64328e3e8018b09a19332323ebea98fd003fa017f4017e8098e1f9161d23266464550c8aa15e1625bec589c064acfa006386a4642d0c80a19293f400c64050c9e8fa00e3842432560b13812d562596c57fd0affa16133f54c3e80187dfb191f212c3032067d00312c16323e7e802897e90ca96326603f4d0af5a19153f401c57ad0c8a9fa0062c3a057857d005190b3f400c4b7d0b13719013f54bc192e0c9480fa17f402c584c096aa15ff21916fe8018aff90c956259680c867d003097f6323e3e808897e815f522bea44b05097490fd322c39c58240c8a8fa0062bc27ea977d52dfa00bf400c4bcc0c80812df225be7ea960195b12fce25e6057fc7d0170fc93f4017e8018b09712d53f54afea957d003,
  0x1613a38e287d067d003fa01a44c2c57870e3d91f6961f9384b7f0c8ad1947638bafea9d0fb4bfa00632174719d0fbea1609bf400c654507dfe1f5f625e7458760654e1c5363ebec70d67d01f096be1f6bbe8018ca8afa00a3843070ae7d003193d638e2470860974d1f4b63e96c71750fa0b1f417f4014584e0b13bfa0063892c651d097ec15ebbf400c3e870fb4a19513f54e7ea9c0c8ac1c3f6328e864560e1fbfaa6e3266fe8018e339161d63ebe8642e7d0031c356386ac64060e29afaa6c0c97864f50faaa1c2b63842fe8028c94bfa007f403471257d01d19473f400c25877d0071613638ba457d67d005191f6323ec3f4e097ebfaa6a328e7e801864ad0faba25bf057867d003191563266858750640d160963216c70d50e299193d2386a83f267d534fa00625e6c70ad0e15a,
  0xfa00645137e8038e3dc1c2bff400c714f12d4c1c67a12c4457b00faae227fa3f36fe802913fd1613e3e97be8018fd2a1f73a4b3f07d2f7d0032275a44eb48a4e7d005faa803f0f04b5812cac1f91644c37e8059153bfa0064b1704b3012c0c1f69bf400c70ff0fb4d1947a1f4408a260fc8b06422328f458770e3db15ffe45133e8018fbec1f5fa3f368719e7d0031c53a453ac89fe0e29dfa00bf54fc7087113fc1f55a25bfc7dce0ca8cfa0063e97489d60fa0d1f4bbf400c71ed0b13d1f41a3893489ae1149bfaa7c38e2c89860960f0fc9e3217be8018fc8a1f7d638bb0651e7d0031c3fa32674642f7d53dfa00e4512c64070fbeb1c676386b47d7e07d5ffa0063ebf3e80b8e15dfaa79f400fe802913fb1f737f54ec7d560ca8b1c21a3f0e864f604bff0fabff401fe801fd005,
  0x258be516bbe8018fd2d25c7bf4014a2af7d0031c22251438a2870e2a02289e458b071ef1469d161424b8f43f291167bfa0063e98096a70e3de1c67ff400c8a7712d4e1f9ba389407d300ca8ffa00e519348aee7d5441f73e44ebfe80192e8c2275e3f377e802fd00319023f40443ed9145fd226be3f0f89657115dc22a7a38bbc3eb17d005fa007f401c962f12c0e1947ff400c96071455d1f91a514343259032b21c7ba4b8f08ac67d5431f5fe4513be8018fc8d25a9a324007e6e7d003229da25984719f7d0251fa564563089ff113fe193de453b425b10ca8efa0063f3707dcf12dec1f87bf400c89d7115db12cc225e808a9e0fd2b2595bf401489af12cad0caa23267fe8019149d258ba4b1747e467d0032581a4b67071ee09750161de328fbeaa10e15f1f9b63843feaa08fc8c,
  0x2bdfe4bdf47d810fab2fa00657bfca2d812fcc0322bf400c976f15fee2bd5e51440a2b015eaf19166389488b170b003fa00a5797fe80195e0f25e5a4bb78a39f7d003fa0224b8fc96a8147ddfaa95f40148a780af6322b1e453c3eaa49473efa00644c44710112f2d1f9bff400c97471167dfa01638bc7e80695f4e226224bdf3e80efd02928bfe32907e80192e8e194824b183e803fd00325dba51e349630097f228b5e516bfe802915de22c5bf5520585115eaefa0065143c8b3e0fbf028a1ff400c190a7d0051c7be1f44c0cb27d007193e2458b471a00e3df25a9ff551fe80192f2c229dff5518a3277d00325d1a453bc7e6f0e201faa8a5193896f711360259fff402c58010af62fa0063f378a2ff12e8d1fa5bf400c8988145fefa00a51bb48b161149f1c3624b17ca2d7115dd,
  0x2be0257c04a43f114031fa62520bfe801915e12c11e25c14a2897d0032bd624bdfc71f115ff015f6a57984bbd87d0072bcc25e3bc96a91487efa0064b904bbb012fce28fbff400cbb880fb53226c652334a3a00b0a422b2257e809681097f42c07e51947e8019789f22cfe3ec0ca4177d003fa00a58378afa812df112cca580fc97bf12f2f28c03f552c96311167ffa007f4017e80f92e9028f1ff400caf800fbf22bfde57c007e981456125b424bdf86432177ff28ac251e3fe8019487d25dbe12c5471a17d0031c7c25debca3ef15e1022c5e44ec8af081775ffa00e5dc3c7dd111362fa006453c7e802fd02b0c82bf400c8b3f147de161e64b404a3281473f25efa519407e707d0052be9e580fbe80192f2e25d1ff401c65217d00325963f404ca3c71460028dde1f6d04b5a12e8f,
  0x226ca588788a7a15ff2322024b90feaa7064b7fa00664404a4400c8161948bf400cbcc8161302c2fe5e3c4bbb1190b122b265e8bcbb89191f0fa00e64187e80194880320225e640a48f7d0032f142389549632146031f56a585fcb0707d0052c0822bc58afa915f52fa0065233cbca07d02f1f42bf400feaa6961ce2f0a3f4034a4181491e25b465e144af81179df2c25e44ed3e8019915028f223845457b37d003fa026520c0af5917801290fe51e44bc7815ff1fa00a64400af311612ffa0065dec4a467097f51c2cbf400c898a190b02eec3f40147daa1487f2ee225e63ca3f012fcf28e82585fbe801914a32c1be4b18c7e717d0032596652338b020178a0faa983e9908b401491d2bea212ed8a30115f51fa0065837cbc2812f30190cbf400fe803fd00b25efe5e143e80294562,
  0x2f463f5548c8f916132fa00a58880d4d919013320c7f402fe80197b1f325223845cd4b17d0032c303f4014d48912fd228b6a1f6e0bd4019330291a244c58c8d119291fa0065810cb07112f3328a2bf400cb0e8116832f0a65e14ca4901aaa12f3c25234489b317a802c43e57993e8019794228f264b4147dab7d0032f00651e4fe802961d0faaa26a944af0a149202c2625eb3cc881114a5fa00664408bd187d005160aff400c8aca1aa01323e25e3c8c8591626e2f32257e8c7e727d00728e866a6c7e801991f12582a5e8c0c8097d003faaa06a444a46812fd1228aa516d3eaa799290fa01a386d8b02114564fa006586008b4112e93fa00bf400cbcf017a7f2f28252340bc29116822be0658384a28a115e3322a3f4017e801961cf2276a38bd4a3c97d00325f0264900b09817802,
  0x384265e154d5c97d0352f0aa64690b07217b21291a64b9187d847d007fa00665080bd411780528f2bf400caf0b1aaa3327025edc0c8aa191542f3c670e88b0e917bbf32486520d3e80197a82fa00a5dc54d5a17d0032f5a26a94fe812946062eeca64e04bc7a1c3522c443f40140cb51ab42fa00664b88bd901aa03faaa9f400cb1381abe1323e65eb44bd1915f55353666a6ccd579193d03266258887e8019c2b2352c66a44cc9497d0033522670988b0c117b20fa016581108b421627032346453dbe80299331fa007f405cd55104b691f6aff400c8a7b15e152f2865838feaa9fd0052c3a252348bcf1179432924251e53e80197a81325c24b198d5297d00325f07f401cb110179e20c8d26a948bbda161d12c4de6440cb0991ab41fa00664b84d50112df51f9cbf400cbb8a1aa02,
  0x354abf400cb0ea1c5323270612c6ca4921ad21227725edcbe802990162c26a0c9afe8019c354fa00e3ec24c8337d003357c67714cc80b7d005323ea6a6d4e182191f52c44665300c9e91ac82fa0066a454bd1a1dc03352cbf400ce15a1c2b43522bf401cbd91146a7387e676eccb1391c2143284264697e801993d22c1ca76c4cd6197d0032f6e26b344a46a15ff6fa00a58610bde017b221f4325ded8963416272fa0066ae4c960c1776628caff400cbcf21c49225f0a70e8cc9c10ca982c3a65edc4d52a17a83292466a953e80199470386a65e3d7e808fd0031c3725145cd5f11c3533216a64e08d5027d00d327a264b8cb1111ac81fa00671108c8fa12e963202bf400fe8029abe22f6425eb4be8039a9642c4e26a450d4b21c2b32c08a5888be801fd005384c67098c7e9b7d003,
  0x3234ff4014a3cc7d0032c1ce7d410c9ea146093b76a6b5c8e10b19296387ea7160c32ae1f4b4fa00665308ee7a1dde33b62bf400cb13a1adc13572a52358bbb41951125f0e773d0d61a0321c328466ae57e80197b2438a666b34fe802fd0032f6e670e94ee521c5d228ad26b0d3e8039c4942c3aa453e4ca397d005fa0067764cbde11c533386abf400cd5031c355329825edccee2a1ad223590664b94e222191f61601677153e801fd0073860a70c17eaaafd003fa02e71110ee0217bc22f46a6b5c4d48b1dd43327a65eb50af340655bfa00665307e8059c215384cbf400ce1fa195102f64658398edb21db642c4e7f4014ed8a193d3291aa58617e8019915635866773ccc8ab7d003389266b348bdb917b2312cd66ae50e1d216273328e264418a30414747fa0066b0ccc8831c493,
  0xfa0066b354ee537d0073bb2bf400caf5d195133eb4a71b08ef1a1ab4722d1264b9cd6921c5d4fa00bf4037e8019c53538c4677b4cee2b7d0033860e5edd4ca3a15ff93eaabf4014bde21c2b73590a71118c8d41ad24fa007f402cee031dc061c697f400ce2c217948329867188cbca4194743842e7d414d6e17d03b327aa7d913e8019db663e96a71394edb37d0033554e6b5cced8b0e3ea3e8ca7d197e8029c6723e82a6530cc884190b8fa006773d4bc7c179e7fa00ff400ce1d37d0053892a70e98ca121951225d326b350eeca17a863b94a6b847e8019c49535a46259b0a4937d0033540e579a4e1ab1c3563270bf401c96851c534328e664b98b0241a967fa006778cfe81492fd73888bf400cd6421ad23fa00a3846cca611f55438b0671888bd1b1c2b632a226469fe80199473,
  0x2beb6641abe8019ae6335aea7139ced8c7d003fa00e71d88eef37d5593bd0a7d19ce33a20f453edca836d8c8351df24fa006773dd06b320d66faab1f400cd6e217b273586ff555cca8a1de8538d87f401cb0ec1f5f62bcd67de13e8019c67435c27f4044ca137d003fa00a77dccd7311780afaaac51e68fad31adc43ed2a70c203eb719514fa007f4014e1847d03dfa01bf400cbc0520ea53888e5edd8bd1c1f695357ce6b84fe8159c218328ea778d7e8019c7122f78a5eb5ceea37d0031917a83954e10c0e3eb3ec8a76edcd6ba1dd4638b0a7d418a46c19475fa00671893e802a0e053bbcbf400cfa5b1df233b62e4b42c193719337fa016836d7e803fd00532a266b5d3e801a0d653ebea83457e809fd0033874e7db90d61b1c673320d2579a8e2ea1f5f532032386f0b09c16138,
  0x38d8a71124a3a61929afa0065ede0efe21adc635c2bf400d07cb195163efaa5e3ecfaac1f874229fa89e98e38a115ec32216778dfe8019db69fa02271b147d0f7d00338ec68395ce313179ea3b6d26b854bcf57d0053ec8e713a3e80399477fa006840d507a320e0732037f400cd6bb1c7143bbce89c18fa347d00b41b6e7804cef4320f462c0966a6ebe801a26b63ef0a71d8cd61c7d00341a2e89998efba1c7b2292527e091077b1de86fa00a7db98ee541dca8fa0066b35cd4b520fe53284ff400ce3621c6753bb2ff4014c9c40af6e3eb4e583a8d70a1c2b93bdaa77dd3e8019adc538e26709a4ef1b7d00335cc65eddcd69320ea63ee6a520e896d61f6963eaae71b10ee041f557fa00683e55072b1dfc338c4bf400cbde31f7d4291b28395be8029f7353ea0e7d41cfb231c713,
  0xfa00a7e314f0321c716faab68fedfe8019ae66386166b365130c7d00341fcff4015077c1c21b3285278055084312e9d44fee83be0ee2d1f914fa00671d94efbb20fe732a2ff400cd5f5211253f0ea8a39beaad1e06425d3a5236d07541c7b4291b676eebe8019adc744f4e782ccd6947d00341f2e77ddbe8029c3fa3bf8a89e9cfbeb1dd493ee6e7d425072c1f875fa00683e5d081b7d00538e2bf400cd5cd22896fa00e5e170f00a227573e973f407507041f7d62c2767d923e8019dfc544e0e84354ef937d00338f667e31106dc17b293f04a516f4b0ed1c71544d6ff401d06b41ae65fa0068a119068c1c499fa00bf400d07f31df2644c2e70c2889b71de8741dee71d90898f0e3ed3beebf4017e8019e0633271283bdfe805fd00338bae7de18fad4227f63b8b27d6a0e15d21085,
  0xfa00e7e595070522759fa01671b21202c1f877fa006782d4eef50e2104526ff400cfc631f9b438e2e845d8bbb71e10435cce840e1200420f493b957f401fe8019dfc7fa00a8435cf00b7d0033edd2899a51fdc229d63f22a8fee0e3b31c7173f04ff40151fb424147fa0068fc610893211c53c0cbf400cfad51c53a38f6a5eb6d13fc146ae4210e78058f05a7d0433b8167e09fe801a27f83beeff402feaae7d00341d52903dcfaad211263bc7258134fc3b2108735a5244c7fe8029e065fa0068a61907cc1c7b53b637f400cfa851ad294512e83964fb9c7d0053efae782d3e817991fc096e27d1abe8019e1033f18a71b1ce3147d00341c12845d7e8068e2af064e29015cd7331f7d73bbd2836e513841627afa006840dcd6bc1dfc64508ff400ce24d7d00738eca70c2d135c226b8,
  0x3c0ce8ab1914c41951a38f6e71da3e802a59f841cb689eabe801a41e82f796773f0d4b77d0034815277de4f05b7d0053ec968a89cfa0e240a93f36a8485913ad24287fa007f407fe8039c7b73bbd7f400ce24e22899480b28346cefe41f8783861a7e599086c1f7d941ad690663e801a1265453ae782d8e38c7d0033f18e845dcd7347d007fa00a899a908e31f9b5384da9642120a41e105fa0068fee5130d1dc0c3c02ff400d077d229d747ed28fc64fc142414838ece7e31cfc8b25818161626a977e8019db6c4224ff404d14747d00335b927de24f033227f932a327805ce3db20eaa3f2ca25c44efbc1f69afa00671d9cd6951adc93c16bf400fe8029f91644f52713acf0821ad2a3f0ee84855205417a8c327b68a61fe801fd0053ee7283e65144c7d0033537a773ecfbec20e0a,
  0x3591a8ad9908e4229d93c03290ddd2c0d1f9b74558e9c464ef1e1e107fa00690b6114750e17228a43f400fe8059adcb4225283970fc8c1951bfa01a7e818efbd211c844f5689eafe801a1305fa02671da7e802fd003fa03a8ab1d21447d0473ee7677de920551c49d3587a96ba3eaaefd005fa0068a625144d20d6c38c57f400d0933190bf3c16e966a4bd1f24327fa00e8485d08bc1c7b844e169016be801a2b16454ee6b370f0837d003421b290664e10f259593f40a7e59d20057d00b38e325eb75211c1de8bfa007f401cfc642126644c37f400d1fdd229394829283bec583122a774238ff40151fb51f9b61f762908e3e801fd0114b0d284ad4d52f7d0034b033f4034e3b420fea3b6da7e814d6e5227fa3f22e7d43108941fa54fa0067e0a5090b211c74544ff400cfa861adca,
  0x38e37f400d1fde25a9a456ce9642cfaaf22b1838bba9ce6521bc1c5ddfa00a9105fe801a720a4b673f401feaaf7d0034256e961ad38dd7d0494b0d7f4014d6e6212683f40e64bbd38b52716afa0069c469098325b39451d7f400cfd2b1f9b8481f690b67e80b9e1082f79a903ed089525bd83bef67806be801a108b3f23284adcd61f7d0034b5d271da914c522bb6454527e81fe802a41ea3c0d29cbe52194240abfa0068ab20e316213064562ff400d2cd57d0053efb671b2cc9c72289b41a3a84d54fcb420f4c480b69016fe801a72a9291be5eb7be803fd003424ce96e212cad2261c3285a90669086d2595a480167dbb1153c22b17fa0069c964e38d25a993c20ff400d095b1dfcafa00a845e4eddf7d0073f192782e0fd032720947ed66ae7be801a12673f4abf4014ed8f7d003,
  0x4b85283bf9130f7d0034801a912dfe81aa43c945632a2ea8fcb5213084b53697321220c1fa58fa00696e2939cd1dfcc3ba9ff400fe803a748947eda970a4a3a97d00d424d284d5d153d258bcfa0169ce6be801a2c563f196961b115b47d003fa00aa2c292d9d17b2f3c21291061216d7d0073e8de5e40539a528abafa007f4015095c212694e237f400d08e528a1a4576e903f0fd042734a41f3a9d0e4efbe1f9b9422568ada3e801a5c784260e83478eef77d0033f4ae71dad21e4211ca453165814509ab241eb38c5a84ae1151511691fa0069cbebe8029dc0f3b8bff400d214522bb7486528ab24a3311f91a4b712966ad39557d0052c0a28a8abe801a130748336840f0eecf7d0033f2d28b018fad71c7ba4b2b69066d2d4d24329fa00e84d59392d1f55efa006970a10934213a5,
  0xfa0069d5e5225c0c8254e7d7f400d21e5244694261284ae8323b1f87d4b992975a1395617952486567e82be801a73eb51756713c0eea87d003421baa33a909ac22bb94527aa2ead2d4e7d005458ae96435158d2432bfa006912e11f8f21309516b7f400cfa601fa5948832845f113ff2748a4b17a970a939062720cfa00e8b023e801a752951616259d471aa7d003fa03e84d6138de229dc4b6767e0b521bd2716cfa00a9c473e806a2c57fa006910652234213a7514d7f400d2ded25d1851437f4014fb9f2734b4257290b6d08961f5ff291c2a312be8019f9ba3f41271db115dc7d0034815a8ada5156525c794e5f676f00d5f820f4e4b5d69d365098424468fa0069cbecfd2c1c53f4580ff400d2cd628bfa4851696bafe8029f91b426ae7e825219512fe14e5568a8afe801a2bb8,
  0x4e9b68a63be801fd01342576840fd13387d0034bad3f401515662400f3f4169156145fe25c7b3c0da96bb4afb21f91dfa0068b2a115dd28bfc4509ff400ce2f0245a7519d6a93ed2caf22cf748972774050985273ec327c3f4047e8019dfce47ede975a4e38f7d0034b53aa33afe802a27ff458129c974fcb622bba44ffe96e3122842414efa006845f545ae7d00532a3ff400cbde82130a51936912e5162c1fa5a3f19aa916d09d425db83b962a362be801a29dd4594ea2c3114777d00341f3e8b027e803aa40b4e2da51e8d455e28abc486f684d6539a624508fa006a8eed15b528a1cfa00bf400d2e3d2a36b4b7b6a8c6cc92922c58488d271db53a6d7d0073b823f4017e8019f9bb4531a71b39144f7d00335afe8b29cfd0525bdb455968ada92d7622cf6457729cbf115161f560,
  0x546da9dae53b0d1ab53fa00684d6d52a62bc1c44c43f400d2e3e1f9bd45952966bfe803a450a4b35e9cbf922d42a54cfa0228ff03e801a5d1bfa00a97824f0377d003517faa98ecfd06213aa15f8e9d8692eb528bfd4e7dbf401539577d007fa006915651fb81c7be45777f400d467625e584865a8b2a4c86228e7a5175a7e8312d4f258bf42616a2eb7e801a45a84b996a33b0ca907d0034bb72975a93ae52a5eb3eca2917dc715b2766951b17f4037e802a8b5dfa0067e0bd522e7d04f3bbe3f400d09ad2130b48a129732d38df7d0055161a912e8fba02108f48836a362fe801a75ca458b276c89388f7d00342752a966d22ac12fe34e69aa38a951de28a1d514daa8ef116542734dfa00684d6951b62a36c459eff400d518e245094b8f670ec914c71de90fa00a978213abd1f9bc,
  0x5143e917e7e802aa68c48a168a643e801a5ef85797aa8c7951b77d0033ea26a3b2d2f057d005458b6af1b52cd82a72b4275684d73eaaf9e10efa0069dae9531e25bde4545ff400d22ad2a54d4e9ba8398915672450b4bcb2af931165525d1c47ee28adb7e801a5c7dfa00ea98f139f77d00348b5297828e390213abfa00a9d86d2c88277094bad6a93f522fc28f1afa0069d5f13b352bdfc4e4bff400d52f62446c32727f401ca2bb28e7b5495a8b2a9098625e5944f627e0c3e801aa4ad489766b38945af7d0033f19e975ad1478245a94eb969ce792edd22cf9548ba97aa13a962766afa006a917545872130c51c57f400fe802abd5c426b65ee092d9f246475481a912ed22852a40d44e22a29bbe801fd005fa01aaf43145377d0035477bf402d162d25dba4ba36a38ad09d52bcbc,
  0x4581bf401d4766245ab57d3aa8efd5e877d00bfa006912f553967d0534ed77f400d20092d60d546dff405d5e5f2be9d5463eafe312286277a93bc86917ebe801abc1e4ba3aa3b33e802fd0033844bf4095162e25ef94bc168a8c109d62464954c7a964453b857d005fa00697d21095f28bff51e37f400cd6e928fba48ab68ab3cfd072415151bbaa98f5527f273ef459569c983e801abf3c57bfaa93f939307d0035175e9782d46771c4044b0e29d5f7e803abdfd4577a96e3d167d2770afa006a33b952577d5604ecd7f400cfc6828e7c48bf289c493a47271704b99bf401523242a5ed3bf02af6b7e801fd007454feafbb1522f7d00351b1a9dd653ae62262257aba780815346245aa51d9697335160622cfafa006a29bd3b5d2a40e4e69ff400d09ae2734f57a1a912f113392752d,
  0x4bd56966c96b2f23f7354b3ea363fe803a5e5cfa00ab597be801a752f57f1aaf43d5f4f7d00351d9a912f92f7d245ac4e603f4015232522cfc54e5a96bc507322905afa006a3db13b5e7d007578dff400fe806aa86b51f7697aad6ab72d56e4b8fea3b356a8f25dbd4e562917efe801a77aa458ba961c9531f7d0034275ab00b12f0625c7f57e7aaf93be802a5efa3f41e9daf13abf2464afa0069dfe5478e09629160d3f400d22ae7d0053ee8697d27e805abf3d54dba7e83d165625f984e4229d877e801abdfe4bcb69783115df7d0034badab5bf53bad2a4af4e3829ce80b07b28f1c48b56a9b755ed72770bfa006aa06fe81dabfdcfa00ff400d2f5522bbefa00aa9df0fab22d6ad4897aafbb522fd25a0142262a29c3e801fd00d4bdf3f401539a87d00348c9290b8152cf24012,
  0x48b5ab63753bae25f9a459faa364152d02c11cfa02e9e2651fba2c07dfa006a40315e8820d754581ff400d54362a90b57d3ff402d5fc72766e5ac1e8a8c922fe2d60f4ef56af1c3e801a45ad38e46bbc3953977d003fa00a9dd715e10258234bdf6a3db52e402eebe48c96b547d3bfd2905bfa007f40153a702a86c57c9ff400d2fa52a72e54c7e846096ba70fac94bf33f401d09d72a7cd48662b00b7e801a77ab4bc1ab0330e31a7d00351bbea42a93909229e22f2ae7e841467825efb51e3a9c4893b862464bfa0069d5ffe802a8fbc52017f400d52582446f57fbaaa2ed38b9228a354efa97d292eb77d005455029018fe801a784957b5ea9b795f777d0034b99eaf6bd6b5722bbf4eeb69157522d62770c4ecdaaa071167e2d6aefa006a9df5225f2130f57abff400d47b62c07c,
  0x388aff400d22601dfd44ecde97d313a21290fb4b5e6b637922d72d7ef57a22b5983e8019e1124eebabc3b916087d003485269130147b725f9b57982a4529482e7d00557f1e6446120aa2bea0fa0069e2696c472a90c57843f400d6ae0278e948bfa8ab492c3a22cfe5dd7eb5e7d3bd62eebf4e9c3f404fe801af09e52156bb9bd3b5f7d0035dc3e9d3852f7e2a72f3f422af94123262905cfa00a97ab7e803a7173fa006aa56d3ac02a7ce57e7ff400d545e2d74f4be97f40156c1f2d92d3edeab0337e808a77ac4e2e69d603e801abf3ffa016a2c49478f7d0035adfea42ad22af25efc4ee1ab60f952f82464c5503ab5bfd5fef27491fa0069783948062effe548c3f400d2e6828e7f580fa90b8be802a90fa4bcba97d2fe81eaa4113bc8a9157be801abfde54822afbbd3b377d003,
  0x52296aa2f948077d0035e1dff40156cbf7d0594f1369dff507d32c1bd5521ab637d3c751f567fa00697d3577b02f1de459fff400ce1dc7d0075ac22904153baf2c11e51edeaa7ed5fc825e5ffaac2b6877e801fd00b5ab82bbc40a49c7d003520bab5487e802b080f5aae2a452d54ae2a90d582da9d38922ff24333fa0069e26d77387d0055805ff400d77102919a4ef5ac1c7d6c97278ea3f2e6bc6396ba81f7e54eb029ce8fe801aa86e4bdfa97ab95fa07d00348c9ab00bd47df2a4b2fa01ab05b552592be015b07eaa5713bfe2d92efa006b03393a49213b0fa00bf400d2fa62d9cdfa00ea91891591273535dffeb60fd52312a5f14f097f4017e801a5efd4bf36a42b1540f7d00354efe7de553c4d2a9ab5823a906916b5828f1f5201bf401d603f2d6b0fa0069dff154862c1bc,
  0xfa006a42b954fe25aa55823ff400d78782d7f14f09a913096d0f308b04bf3ab63815f512a9ad5dec29dffbe801ac1befa00ab0ab154877d0034b906b6af53c4e309effa00ec218147b82c11f52337f4015219a290fdfa006b65fd84081c5e754e63f400d78502f27e5dd82aa7f15f292784d5e31ebb9c5482f25f9d5dce3f401fe801aa90e48bfea990960b77d003552baa45318390241f55aea2b083546f12aa4b5b25e9e273e802ad751fa0069d6096ce72a86f35a6ff400d200b2919b4e926966d52f7f7d0055215a917fd2327213b145646a47abe801b094f5e27eb033d453a7d00351946aa575545f22bc24effab6103e805ac25c5837aa9b84afb528e81fa00697841487e2f13f4ee1ff400d53c025efe5503ec23fd5eb12464efa00aa42b53c26258c5fa02691583e801abfe0,
  0x61162b6d77e801aaaeb5e1e2a42bd487f7d0035ac26b638584f87d005faac4c86c16cc027672553fabc3c7e80eac081fa007f40a52fcf2a9ae4514ff400d7789309f05521ec2b7cfd0a321605229bf40453bb02eec261022b6603e801b08114f13abb9c8ef247d0032ee56b687d84d02f27ffa00bf402d48ce2f31e54fa2837213c762784efa006aa7f7e803a5f9e523d7f400d09d92c2fc582de90b955fa1244735158abc6416d372a7d15e0a2a4537e801b0a8f584ba97ac184a87d0035b39e9e27546527d0075b0829180147e02905f4bdfeb5c08c8dd30950fa006b05bd48572919c51e43f400fe802a78ec5e002aaa6d14a32da6e5535aaa57984802d9cf57fc2a47afe801fd00554f02bcb3960df7d003fa04ac28fd2fa725eff3ee8e915856c702464f521fa7d460c88d2bcc3,
  0x64362aaa75615727673fa006a42c185702c39c613e3f400d22d92c082521febbc4d84317d007fa022c21896d102aaec642c29e003e801a923c5e63ea33d7e802fd0034bf3eaaced548830812585fab6605785122d0264222b6afd3ac27d005fa006b0ab948a72f3be5841ff400d53e92dbad64182c1c896d87320c15549ac2dfd85482f31f640e2c81c7e801a784f640429645d15e27d0035233aaa7f960b8213b34f1da9d88d554e2a871421ce97ac55eda2c2fdfa006b083d48f62a37538e4ff400d6ce82131452476a9b8d612f2db0efa00ff40152f801f9c55e282c8943e801aaa4d57de69784985207d0035215eb0d315ff122628612029c99954602919d4b04eaa57d5e8a278edfa007f401d54d72bfe2fa017f400d77d9322005855abbec95e622c25e4be9ea47b3e802ad7f2,
  0x48b67f4037e805a5d25fa00ac218fe801b3ab15855eaaa79539a7d0035e77eb6d7d6dd7309f25b443f4015525b2c39dfa00e64bed773a22d03fa006ce98585c02a9b055223f400d2fd02aaed553fec84496baa2923d54fa6b0fb184d133a1160ee6b6887e801af28164543f401d61087d0035229ece70590392ab8b61522c2e03e802adbae5b61ece484c83e27850fa006c307d55277d00b582e3f400d51e37d0055869aaa7fd84a930a9151b2a9180948cf25be6644a2c8e43e801b09525b3a2b034985987d0035553aa453d78a12f0034be02b6ff579682db0f523da9e27cc9f528f23fa006bd03955762f14244cf3f400d491e2aa4efa00ac24093b8930b305df66aa58154112a555578eab0d37e801a919e4ece7f4017e803fd0035535e8add560e030bcf4e38eb57112fa82c25f,
  0x587da9d6199179309f3647c29cc21840a2dc4efa0069e00961582c1c252203f400d55c62f0a44eec6ce98983e2307745b75ea47bd54892f45f61702af6dbe801ac39e4bf42a8c9d86107d003fa00ab727555002f2823bab6c81cd9ce12aaee640e6ce709782a2923efa007f40159cb92f3c0585fff400fe803af32164722c32fd6dff324804baeaaacf56d882dbaf612a6c3083e801ac43c5e81ebd2b947927d0035549eaa80191292f004455aec8e456ce97d0075b4e29c4a161a728f24fa006c894be8029dc1b4f1dff400d79b82c2ff5e5a2bc8c985212db1054d2a9e281554f7d00564682b6ffbe801ad7f45873abd03d48f77d0035b6beaa5853a732aa4f3b8d6c90c109637d017555dacec0577b232341fa006bcdc3e821a919f58383f400d559e30c6f4bea2bc3cd60912dc4d,
  0x555dec1c953bb22bf465247ece98d48817d00758562b6d87e801adc4f5e782aaa8184d27d003fa016bd539559f323e244cf6a47c16dd87d0055887acf385903a28e86fa006c357d90127d06155403f400d9dd1352c2672e6ce48d6109322a367246b727be809aaaef57a2e91813e801a923f522a2cee8961807d0035e00ac330147e21c40c5b622b0fb922632dbb0fa00a96e6178a22dcedfa006aacf97a082bfe55784ff400d552833c914be07f401585992c43d48ca7f402d5f532ab8dfa00ea4547e801ad9d35869eb12313c787d003644069e2856e272ef65617a2c290d9d8130b325decaaa589845a24653fa006b6ffd787a28a28faac7f400d6db02f4fe523deaa30fe802ac0845e8bff40ad60e12eec558246c86cfe801a91a055362a42c955777d0035b306b0d3d491f33ab2,
  0x5b93ff4015557833bf33273ab68914920323e36a626aaa85390d2dc50fa006d4c4d9ce22a875587dff400d92412f4615b762bd53d6e77352c35567e9181555012f00664a42c3583e801ac3a06a446b0ac9621f7d00364727f401fe802a5fa35acce915999e492aaf05891ab727d912a7d00dfa006cf6056d897d00557d4ff400d77db325c0676a6aa80be80fb25215b4e6b0fbd6e0033c925e822a29e7e801b3b535e9feaacfd86887d0035e5a6d5149921930daf5aaeec291179b92db12523429e288ca1e2c43efa006aa58d61a82ab8efa00bf400d778b2c085649a2cec0d2cb57d0115b89eb123590da354024f007f4017e801ac4dc5b6c2cf10984fa7d00367566a42cfe803af4ff57c0e8a8e57a30291a15873ea8f2190b230c71fa006c93456e4f2f0a54578ff400d9df92c1c3,
  0x555e3f400d6e5036c1352482cf38da9622dc515eb3ea47c98661355e261846daf0fe801b5224fa00aa942561f87d00342592bd54192912f3c3320fec358555a030e4f5b9dff4017e805b2660fa006c895586d81dfdb4eceff400d6ae42aaf15887ecf60be803a92415571eb72816e9f2dbb26a8a67d1f7e801b25c14b2d6bbc5d62477d0036440acf8857a0932205589bab0fc155292465564866bd2c7e802fd007fa006aad017a802ee2754e6ff400d48d12dcef6a806cec13e808fd0056436abd7b986391c7ca586a2c90cfe801ac43f64ae2bd04be806fd0035b30acf10d9d5a33d325aeaeb74f96e283554255543f5591857230d11fa006b1239917a291a2523e3f400d53eb2dd8d5e8c2c93499d322c4ddfa00ac37fd86b033dd16a6c6c95c7e801b20c552206a9b9d548a7d003,
  0x5b942bda39b5ba7d00367b06dac91b5927d0056120eb77797ad02767864a469cc2d14a62de2dfa006bd5459f117d0655504ff400d7a592d9d65568283c356d8a30e505b4eacf60d6e782aaf261b62c291be801b56825ebdebc3dd52357d0035e5aab72856220325c2fa00ad564d55c830b355e826cfb05921a36d53fa0069e2916e012f5a044c5bf400d90db323455891ec3a7d86892c30352346aad056ec72f1e664c22c90d3e801b0db1fa00ea42d587007d003fa052c9ac3e823b3ab560f8eb66199ee933d33615cabd7bda9da2c440fa006d58c954da2ab9060e4ff400fe802b0d125b8a3f401d156d36cb35e50ab74fd48f917a9e5e0aec9847e801fd0056a9e6b123d48827d003679c6c95c9903b33bf461ac2c380190132dd8e58566ce715a98a2c4defa006d53cd2fd233975,
  0xfa006c30959dab2ee29fa00ff400d9f612c3a3fa01abd54961f9246575e967f404d875033c956a8aaaf6ebe801af6de5dcf2aa31fe802fd0035dc52cfd8586d9308185b9e3f401d9d83325c364d62b72897a0a7d005fa006cf88d7af82f1e758883f400d785435722fa016bd2cd9e9a2c30425c22b0fc9b6822f5a16ac66b661fe801b3ab6455b6aad09863a7d0035ec7ec3a81624830db24eece9e019917b33d34586a6bc1615e8d2dcf1fa006c9ac5b65a1c54e589bff400d9f39291a46418e5ee396eef2c44155547f4015548b2ab916a6cab689be801b0eef523e7f4035b6327d0035e8c6c98499e722f5025b26eb7503e803b3f115eaa3f402d615a322a6fa006b124187282f63f45833f400d9c9336df364cc2aaa8cfd0d327006774ad49d7e802add8f6a4eaa47cfe801fd007,
  0xfa00ad515be801aaaf46daaabda4160947d00355686d5655921b30f8f61d43f401579bb30e5261b66cfd89142f36e94fa006b728d6e792f6df5838ff400d93592de2f67a6bf40456e02357236da0abdcbbe803b57c25ebe2b0fcfe801b0bd6618eadb41587787d003649aaaad0fe824b8604674ced4edbe802b0db35ba82bc66161aa28accfa006c3a859f897d00758923f400d7b207d0056ada6c9ac9870136f3367ce6e16d155527d06764e02915a7e801ac4426d8cace49d62707d0035ed1ebd7c5b6fa33dd4672eec984d2fd32f5035bbbed53d5aaf230ef0fa006d5b4d6f1733f12582eff400d7aa933e73fa00ae1451a93b278566d78ab1245a91325fa661ca2a47d3e801af640555e7f401586627d00352486c3cfdb6d2384244be0ec8e596e512dd906ad06b63a192922c4e0,
  0x4eed2bda4586da30e53fa006cfd8d87512c1c8516dbf400db6837d00dfa022cfb11aaa33572464d66c9d49863b2f00a6ac6adc08fe801af6e05888697ae5b79a7d003fa00ac3f7d7af92f5a34583691825b65b30db4586abf4075930a36cb6fa007f401553c52f77e5220ff400d6ea13874467e26c3a89ab6a2dcf35554ac9acd624925d2b61c06db19be801b27a15ec82a992d3b3d7d003fa00ec95d587a02ab936a58ec9851b60b2f5045bb22bd7c977b527857fa006d5b53e802b6df56a44ff400d7b4836fd36472ee1bd186b230ef1fa027f401d6ef07d0054e57ac9fc3e801aa73a5edbeb1249557a7d0035bc5edbb91872932208676aec30999fb12f64164ea2834bdab422d75afa006d000592e22131b610d3f400d51967d00b6ab2acf6159f122c4e167d86bd54db74a2dbb5,
  0x67432b7789935a386062bd07f402fe801b0f9170e8ae7c1562227d00367f66ca24155ca340524e93adb919c2db7d0055ebe7f401d78a52de31fa006e16d9a98c387456d8cff400d555339eb56adaaa8cb587792dcf45ba86bdcc1b7ea33dd664fe2c95dbe801b102f58926cf39dabba7d00370deae7995aaf3327a228ba6daf1fe806b6df6fa00ad0285845d36b77fa006bd7cda00139e1561e83f400d6ec936fd461acbf40156271354a764412e77157aaa3842625ae7f405fe801b0ef25ed22e7495859c7d003fa056b124d87c8387e45bbc2c9fc5796c33c9761ca6aa5a3e803b2703fa006c35957b702f64258253f400d6f182dbb667c4ad000be802b25265ee5ff40bd9f622dd926486ec3d07e801ac4e26af86a42e13c047d0035eb46c846555a2325c56a80edbe11552b36e95,
  0x4ee36d49e5a051340536b166d53e17afa39eb6fa006ca245ab6b2f6e270acff400d9f3b2de3267e2ae20d5cf332d75c6dfaac3a916ea225e6b61de6c3f87e801ac4456aeeae145d624a7d00348b76bdcc7e802fd06b610d6a47ddb773327a37098ee1bd9938231030fa006d62cdcee37d005708eff400d9e4c7d00768006c41fdcebb39d765bb26d5dd587a133c98589c6d6053e801b09fa65082cec25aa2c7d00364ccab1251ab4317b41fa016c35997b49386a660e569e2a1872a32704fa006c9fc96ef128a2efa00bf400db74b340f16b0c6bd5553bb53568664ea6d000dc32b354085edc3f4017e801b59025bc62cf12187f07d0035568ac3d097ad230bd867a6eb57317b983888461b6ae1e55903d32841fa006cfd916e0333a19618eff400dc30335725fa00ebbeed6e7a35863,
  0xfa03aca24987032de33711aad5b5dcffb341916b02ac30a7e801b9e17fa00ae1bddb88a7d0036e0eac3f89c23c7d00b73b8ee771dc3f3327a464fe7f401591a5328e1fa006d62d1a0792583073a4ff400d7aab371b370d4ed028da002310315163ed60556eca2f7816b206ca4c3e801b707561e86e839561847d0035e6f2c4201b6ac3202bfa00ff40359421310cf61caabc66fe802b5687fa006bd5597a0c2a87bfa02ff400dc3cb2f6445bbc6a91b9ac327d00564056d001187c9340f232387f401fe801add9465122bd2ddaaa47d003680a6e1e597b71388855b80ec3d0d6f193a09570c0ecfd95159735726fa0068463dcf83386076dc8ff400db65c328425ee62bda4d875235864fa00ad05058818357c5586aedc58fe801b89247106a6b3c560bd7d00364f47f40159fda30f92,
  0x712eaee3d9d0737d00576ceec3f8dc3543b62776c4ed62d593fa32529fa007f401dab443a1d573f4ff400d92e4328e2681e6d0291aa05370765bb2ad07859f142aaf8589cae7e9fe801b10326df0ee25d587a27d003554b2e2851872b325c8fa00aca4c5c44336e9870f2ee1961a9dd32667fa006c42057b4a2f6456aa93f400da0a1329806b0cad00156ef27d01364eaae1e5db8b22dd9561b6eee15be801b40f361f26cfb1dab1c7d0036e18ad67c9a02a7d06d73e0edc80d94492906b6b2a7f5595a98d352cafa006e7c1fe803a131e70e8ff400fe802fd01161d4abda5187f132843679d2c9d55c41b38925fa01adc593e801fd00558572d0509a9157d00367f6ac95e193d27d00762062eded9b6fc30f935ef024b991ac5a2dcf6fa006e20d9884036df861853f400db7eb2f6e3,
  0x4e4e3f400d6ecb3b9e670cb2e2ad3e809b28e355376e25d9b6852eece6b3e6af6ffe801b59a461e8ad078be802fd003677f6dca8dd0c32f783770ae89f0955a42f6465b812e1e607de37d005fa007f402d9422386096e04ff400d93ab342315bbcac420915707d00768286cfd9dc4933522b6117aee65be801b29817700ee7c2187ca7d0037138ac3d15c3a430db85b9eeca741232e3b80764d6ecf3a9acaa35866fa006c8e6d6f1a2f5a77106ff400fe808b892676f6eaa331d09b328446dbf3f4015ab6c2f3ca61fc6ededfe801b8a646abd2e1465cf347d0035ee66d050d94713405576ecea47e5c37c35a426b16ad5b6160963a136fa006c3a9988192ab9773feff400d7bc12f6e46526291339ac0b37253fa00eca24fe802b3fb662102db6a7e801b9ff76e22ae74a188687d003,
  0x6e40acfb25b7257d0034277ed078db8142f7846b0cff40157b4b35ae264eaecfda161ad2c4e7fa006e7c27e806b6c1b7124ff400db8b330db96e18ff407dd1133ba86714cac420fe827b423244e46c3d1be801b87496b486f441dd0247d0036d796dc815c41c329827728ed67d3e802b10d2fa00ed0a05aaf5372f3fa006dc31db92a7d56673cd3f400d796e7d00567f6ee20e0fd1032a2068326d5b65dbb438a655ebeeb573fe801b405673c33f401d87047d0036ddd2d05117b9a30f956a8b6ee8d9db8c2db1b651c6edc61929535a43fa006d6555a0f12f6e55892ff400ddb642de35fa00a97af5acd237254fa016ca251b88b7d00d741cec35a7e801b27a67142bf4015b6ad7d00364b92d62d98841341935b27ac3f917b233a1d665302d6a497a0d37077fa006bdcd1a003371b5,
  0xfa006aa5b5b5be2f5a974093f400dc533340f67138ecec35ab6d3234d6828ac4211d1637d0716469adc81be801b42336761abda5dad227d003fa00ad6cc9acab38b057746ee889d6f1b3298376ed2e1be9cf0d310d3fa007f4015e834389c761c13f400d906738a6664f4ef41a1cee57d00b76e32ca749a0ca2dbbb61fcaee8dfe801b42d16b526d0515ac0c7d0035ee6ad566d624c33a1d743aed6559b8db2f6e676cf2f3f21947235a44fa006ce737e802bd1f76e22ff400fe803b7255683c6ca255881a3568a64cd2e2d51b9527d00547f06e7ea7e801ba1d75ec8ee83a1c32d7d00365266c3f9593fb341946800ea3681a1197d00762106bdcd5a9b637117fa006d6a4d872c291ab73eb3f400d94c136cbb681eac936d8869328e455692e285987a3359a5fa00ad49f3e801ba315,
  0x6b2aed67dbe801b42346b48af4921cffd7d00351be2e9017e803b405873af6d6ccdb92b7d00573a56ce7396186310d4fa007f4035ac5c3d0196b033f400de8fc3bbc658932d0a0d87f32c30c6832ad0519d0ec7d0076a77aca74fe801af6e7775aef3ca5ad4a7d00379e52fa1e1b88c342d24ee3ed6065c55b32a22fa00ad62e1aaa637256fa006d0c85acd33a1d8744eff400de8d4291ac6206bf4015a0f23b8a96e54aeeb5da0043b9e86b5c6c3f9be801b71b761cb2f4b9d62747d00371112bdcd9949a25fad6ac76db1b1232f2465e770b2e2ad988423a277fa006d6a51a07b3a3b561e8ff400ddccc373937750ed0023e802ba31665306cfda5b9033d158fa00ec9fdfe801b10357160adca97e805fd00377012d079194e938ba45bbcedc0a594233d2976544271b8dcf5d35ae3,
  0xfa016e2fd5e7bd37433fa006d051de7952f6e8fa023f400da0cb2de385ee6ed0a1114aa3707a773d2d62e5dc553522e45526ca753e801b5b836b52aceeb95e417d003fa05eca25fe802b860c6b34edb1b5c306342d3776eeeeb61872d32a23fa006d6f49881b7d005589d3f400db95338c44683cad0c89dc2d30d1c7174abdcdd61ae343715857aee16be801ba2787a2b3f402dac847d003fa01bf401d87a430dbb681eeeeddde94c3a3b66210ad6a55859f328e6fa006fa961a11a3874bfa00bf400d7b4c373946b666e1471acfb310367a212dca9994c22f7864e587f4017e801bba886e5ead0795d1147d00368506f4e1ddbdd3ea087764ec9d65c4e4340f7653a6d5b6d3c0735ae4fa006ca4d5a16939e1b7458ff400d95113d0b973c36c4215dbb53b94967f72fa6e1dd1c2ab9a,
  0x71116ca755ad4b2a4237476eb0ff3e801b5b84fa00af4ba5d18c7d0036e72add20dcf863ebe87782edcd19b5e7342d46e54ff4015e8ad32a24fa006e2865a0f338c457d4b3f400dc5d33d15a61e92e1475ac352c4ea7a532d0c8da07c359a86b5cafa967e801b5c225b9f697b01b9f27d0035ed32ef2d988433842d74096ef05d9f3e3d299fa03ef442be802b1037fa006dca9d9018373957160ff400d94243ea097085ae3253e803fd0056530ad0799b97b38ba6621aae7733e801bd0ba717eae9297eab3fd0036dfb6dc821a14230bde746ceca4d9530135ae56b706edc6d94ea7d007fa006c4219e99c389c97d2d3f400d6f1c38b07685a7f404d84883e969fa00af509dad23342355e83ae901be801aaafc6e4aee8b21624d7d0036e68bf4015e7e53298567a7ad6cd1c5ab310d5,
  0x683ceef55be803b2a257174e9738dd02640359fa006e9515d2533d478612c3f400fe805b28e86526ee1bf5ad73374d35e6fed0c93e829b892b6210efae67e801fd0076e7cadcaa1acfc7d0036509300c27e80bb4373fa00ad4efda11b3739677652d71c9f4dd30aa0fa006d079dea1438ba76e5eff400d94c33a13bfa026f41ad886b402b95537ee9299ba1a389ca6ad1aca4dfe801b405a778cedb43be812fd0036850ac421d93d538b086b037009a5db167d00b653aaf50a1adc236e9dfa006dcf95e8fd3cf7b6b48ff400fe802b8ce47d5f2bd2f5a16a3bd0679e56fb0e195123bbc86b7a700727e801fd005fa00ef531d87f47d00368646d6cd5d22b3860d5b81adbe31a1b93a4f56832ed53f9cfae37434fa006e1e71e8d536c1e6dc9bf400dc55c372587d553f401da00535a47,
  0x71612d0c95dd95374d4554befa6edb9f32aafe4e6cadc82be801b7397719cad07a3e802fd0036da1ff40d5b97c3437477a0edd48de80e3e96b6530ee325a01357d005fa006d71cdad9b3a595fa00ff400dea6435cc27d236c4221d27b35ae76e86af50a6010d17a084548ad6073e801bed287d196324a9f57d7d0036e4b2e902194eb3e82b7d0f7f401ddc56342376b70ad62ee00bd3bd07fa006d0525ba4238ce561fd3f400dc5ac32987685aacfb359db0310d76544bf4015e9753b9eb748aed6cdbe801b711b7d7d2f46adf5557d00371572ca265a1923856e589d6ee1715557374356b846d0a1993fd3eaaafa006e34d1d1dc3d3d96b52ff400dea3c3ebe97796efb363e806ba27a77336bdce7e802b5b8573d7adcd1fe801ac4eb6b0d6e2ae587a57d0037192add211e94d7d005,
  0x7a992c4225c5fc4021b6b66ff4015eab43a5967d5f706c69f43e3ed29fa006d71d201fd2f6eb61683f400dba1b7d01d6850f004ad5f3235cc371a6b069e986df34238fa016dcf9fe801bbd087111af5325b5c07d003716b2f581dadc33edc8770baee177e802b8ce67d9b2f55a1f5f53725afa006e9795a16b371bb6e05bf400d95137d00577aaece9c5acd53a4f770a3ed0033e803bd3da6b7aaef7dbe801bebea74772d0a1dba6a7d0036864b013a5ad4c2f5ad7d4b6ca75dde5c3541077832e34d5ae122d763fa006dcd21a1ba7d0077107bf400de88635b86fa00af4431f5cd4035a5ed36e20f5a0f43d29b5dd06ef55fe801b42d67d913f4015b9057d0036e2d6fb5e2018538d847494ee9519949c3d0bc6dfbaef2e1d09e40499fa006d6f5588443d5b76b3f3f400d9fde340fa,
  0x6a8c3f400dc69b375747d7d6f5821f66d35cc46e692f55a602753b80e6b70edd70fe801b8ce7748b2cf145c2407d003fa00ad6ce16e7f3ebeb685aee9799ba433a4f8fa01abdcedd1dd32530fa007f4015ea3d1c23974a8ff400de94e405d97daf2f4435adeb3743777972ca761b9553419a61186dcd27e801c035b6e9aaafc11b6b07d0037a716e34da024d323f17729ac3d31b9cc3a6356b84aedc79f645328eafa006ef563e802b8c486a6e3f400dc4e63d6577192f00c2dae3a32a2765272dd219d2cb7d0056b986e951fe801bd51977b4eceec5ad747d003fa00efb861dd1e389cc7d696d6f59db17402bb74596bd2fe02253e96cfa006d0c99cfd7373986e7cff400da11c374d56e5f3f4035d1b5321725bc77f401dc67338a6bfa00aca4e7e801b5c2579e5ae325d886c7d003,
  0x6e90ed0a25f6bd7d0036e556ef7e1d2a43d0be7d41aca765c6c37d00577c8f0716dea8d3a45afa006ceec9b9063d47b7dc33f400e01867d013fa00ebda75a0f536ea06e732e34ddba6b35b887d37aef567e801b8c4971baadcaadc3307d00376c5f0766be805bd6586b3f6dc831a1bb32a28fa00bf401d8845402bcfa006dd21dd1663d5b974b2ff400dded42be156b8ebf40156e083be476df1ed07a9baba38d867d23ad6f5fe801b7399836d6e9a15b97d7d00368472d0c9db9f441b6b7d876ca4ea010e41d4a77a12f50ae029d374d6fa006e92a5eb0433de0719cff400e00e62f6ec7db92e3757e802b5c267aad2fb0edad9c7d00b64107018a7e801ba597834f6f5a9dd27c7d00383456dd495dc2f403fb77beea4801a14438e246e86ed71d7e803bbd09fa006dcfa194ec38430,
  0xfa006ee8f9c5863d51b6e9aff400e0dde3d65962116fa479d2553a63771932fbd61c6eb3d5ba6b84eefcdbe801c1e8a686eedd22186197d00377b52fbae7e802be82e7da5701131ba937d00d77d2ed62fa03152bcd6fa006f5d1dae3b7d0057d5fbf400e0d8e2f6ed6e7d2d0ca1de854017d6eaeae9a1994c54341b6b98afb0f3e801bed2b7ac12e3265bae27d003839f70cf2dc67441a2c674e7018aa0d163bda97dcd30ccad87f635c27fa006e3759922134377fa00bf400de9ee7d00770902f4bb5ab703bd0a68512efa5ddefc3d15e64ffbf4017e801bedca653b2e1c015e1b7d00383956d71da02ed38e257409f00eb1ddbe3ef0871a6ff55a1d22d3ee69fa006bdcf1d31b3757561e9bf400de88735cc574776e39d1cee83a4f977ab2c9d79a16c41dea644c6dd713e801c05da,
  0x64886d6f67e801c341cfa00af5d21b9f57d00365317f405e19e67d0076b8ef0cf31c71335aeb7db97f4015eb054337cfa007f40460365371be7de13f400dbabb3bf86719d3078edae633bc6c71ceaca27593ff435fb7d7daee67fe801b5c286eb8af5aa5d2f47d00364ebee375dbb0a3efa877dcedcfaa0e56310db77bf2efa63e802ba6d6fa00701b29eb7c3d79773b03f400de94f41cac748b6e2af5dbb87d00570d62d71ddd1de3d29e806bb01da7e801b8e266b7125e46dd0007d0037a17ee9c95dead405dbfa00eeda01b95637576685b307b69d11735cc6fa006e97a2033d387f06e41bf400fe809c355b74a92c8491db403bee7fa00add715eadd3d6f84e8aff401fe801b8ec471b0ef4939adec7d00380b17f4015d34341c0c7765aef569a19435b898057ae34e1acfe4067a,
  0x6eaeef5aa9d18f7d00bfa006dcfae1ad63437974bd3f400dc73b3efa9653b6e3761defd3ba8ffa00eefa65bae341fca7477b0d6b3e801bee6b71d8abd309479b7d0036ec2add4a1f5cf41decfa00aeff59e9c738cea6e55ad71e1adc527686fa007f401df6be3d0206d8e7f400dde5e38e278093b00c39a16d4355c80cf6ca76dd31c340fe7d91ae9c9be801b757777e6ef3cc1d2a57d0036e912dcab61a8641c0d7dc36fb5f202c63bee86d7a6e39da038d3ec8dfa006f5f9dd1673a7756b7b3f400fe802b5b8a8377ace9d13c0a3e8cf68652e34e61a5e38ec574d0f01633e801fd00574956e8b3953a37d00351faae3c51ba6c41e8b6b5d6fbd66010f3a6387779ace7521a364071afa006dd227e803b739b71baff400da1bc407b974b3306c75d36b3be497ad530d92e1a0e1c7d8,
  0xfa02ed71e5c763437db7aa3aeff5fe801c049e685b6dcabbe802fd00371e2aef7efe82cb8e2886a1ae97a9eade3743b74c72e148df7ad7d005fa0070d435ba453757870ae7f400ddf9c35cc880e3706ef9f4683c0265bc7ee8b3e03dd35b8b8697afbfe7e801c021f61cc2e39dfe803fd0037ae92e34e9a1953d65b83a9add71ddde73a7767d5fef50ba1b264017ffa0070de2dd3441adea6e5fbf400e0d8f38ec677f0efbaefe805fd00777b57f4016031641ace8683bf4037e801c07ba6b852e3c55d2cd7d003686f2efce1c6ec38f648679ad6f6994c63d8377df52f4bbd886e44cccfa006f5d261afe38d898665bf400debcc3f0487ac17073f5ac383bc6d80d97078f3e802c1f2b5e846c35cbe801c373b71c4ee9a21c6757d0036442b00eb9d3937d005749f6fa97dddbf3bf87,
  0x6b7b7f4015ec1c7d00768022e34ee1a373c027fa006f5fa5eba541d4e89adbf400dc64e3f0e87e093f402d618a4071c8359edd7221a0f4341e80c5b0d937e801ba77774d130806dba6d7d0038345ef01da0f96407bb83c7ac35cfe802b8ec774b37082e9ae1537617fa006d6f6da1bd2aba2898fbf400db68a7d00571bb2d0cadf7d5356938075ee3c59df4d3d8386ad2700ebfe801ba8156b35edc345d36c7d0037af330e0adf7363d0c177faeeda0a0e573edcdfa00ee2afe0405374dafa006e9a257b503a59b86b5bf400dc714359affa00b013b9f50835c2a67f8301b321b763bf8874e4f0d6b7e801befaa77bf7f4015ae647d0036e877022a60e2f41ded5b826d6cf1b9573ef0b71cef07179eb7d3a4fcfa00701dadd3bb3d799fa01bf400ddeae3a6d86b716fc261dd204355d,
  0x6b857194b5acd83b95277f12f01ddddc038ec8fa00eefcebe801b76187df56f5d2dc6ed7d003fa00b13bf604553edce7dcdae9f1e0fe67d01f7d422f55b9f7863c0c6fa007f4015ebcd3d02274db3f400e03b6374db7e132f5ab1ae3d3a816840d6e9a29dfec38f6686ddafae83e801b5c2b83dbaea195b9087d00371c530717e1bee3efab74bd6d6cf5ba1e3bf89774830e32e1aaf3ef0cfa007022abe802b6e046b993f400dde5f44fec7804f07b75df754049f8381f0202dadc67d00561b86dd4abe801c210afa016e1211d1687d00371a76fc265bae43e83174eeeef7f20fbe38a7089c1b0d43a01383743cfa006eff61d2a63d51e71d8ff400fe803bd8d76ec2ecf651d3e34369d6e9170163a042d3d6fbfa00b13e73e801b757984036d07b9f5807d00371ecae9ca20ea77d07f,
  0x650a319eb602503437c86fbadcd3d93d97d00577fb30dbb9d2f63a817fa0070e331ec6c38f67fa027f400ddeaf3bf8a7aa3f022adaa0b3ec9083b3eea199babd421aa6b71b02033e801fd00b74e52f6225c5887d00380b1f0e5afe803bf1887dff6ef7f5e0143d51ffa00ad71ee047d3a6dafa006fc26a1c3e44e0e7e1d3f400e0f47409996eb93f40160db8434bf803a2d07bdd3bc7d00786f1aeff67e801b8e2a780ef06c8162797d003810b707df5c7643d8d8868df0d1bdbb0c3757a6e5feeeb85adee7d011fa006fbfeddf9d3739e89e9bf400da19644d6e71e2ec849fe802c08fa7b072f5fa9d40b2aba36aaaafbd73e801bc02877b5ae39e5f8257d003839fef649e0f1f4661d83e5add72626674391b6e9b7073fdd3453be4cfa00708569d2ce7d00d6e7dbf400deb564657d,
  0x870fbf400e00993c166811f6fc26e0ea83a8b67805313e79c73d35b8e7debb136ffe801c099a8a11b07df9bae57d003fa06ac4243e802b8e2b8403aeff6a042e32a2e74ef2f444e1c8e3beecfa006e34f633377d00561fe3f400de03c3d8d971d93199bbe814c508d6ec32fc7620e803b6346168ee9cabe801c08fb83c7ef5fadd3e47d0038999f087e9ec1d3ebf17818f131fdc78c407bd7e272e39ebe808bc029fa007078fe04a54657efa00bf400e3297435ff71ecef64a1f6703bd0f70c2ad0cb5d433439bb7a0e7f4017e801ba779806c313bf9d1197d0036758ff401ddfc538d8c5aed3140f7e805b8ec971bb6f01e1d27f37619fa006dcfba1c663d977719dbf400e27573d83a80edaf5ab60e30374dc7af36e9f22040641def79f06fc4e7e801c4eae84216e3c61f84d7d003,
  0xfa00b1fc79c7657d003780f2e9cadbb0d407be86e7efc765ecbc47ece8cafff40161c174391dfa0071f9f9f82647e2e74f93f400e33ff3f0eb7ac1ff401df89d3c02a71e32dd72de064389d36b85b027abe801c3a5b686fae83d21ad87d0037a903f4035d40c38d8d7df5bf402dc7b43f2287822f07187e802c512dfa00701b3dc6ee3a59e750cff400e045638eca86dde5dcfdd45b7d00584356f01e5ec453d83b8101ad6cffe801c04a17e31319eb9f6c07d003838230252e1cb63437d74db6e9f25ba1f4224a7e13707b7dea9040a39fa006e3c6604cd44fee6b403f400d6f213c0c8716231a3b7e803b7123fa00af671dadc73bf8b7adfb02037e801ba8187b1b2ceeddb6b37d0036eaf7f4015df763d79c6b996f045e33874210c71a7af6229d3957d007fa006ea19dd2a738bb0,
  0xfa007f40edece43a77b71bbbf400ddfc6374de75032e1c19f4423f22971ed319ebe040738ecb804e6dc0d7e801b761b7af3b07b8227307d0037b116f01e9d4343efaefa00b02533e803c4fef782cf0e339f8c540183fa006fc4edf84e3d9797d607f400d6ed2451cd6b71efc9e21b5040a3a81336e3c69eb7f4206e80306ef7ffe801fd00777fb714379f6217d0038ce1eeeb8e0f48421ac77ddb0e5b5babe4210d74a9ef6721ec6d3a819fa006d71f61c3f38f697e3b3f400fe802b5b8f74e56c4245d2583a6dcfa01af0462047e4689e65006eda17e801fd005843f6ea1a226b87d00371cf702a25e0154099b7e1d70de3e03df3c1676eb9708a6a04f53a8b7fa006eff6e34273d3e2fa017f400e10ae3757c8417af41d1d3bd35ccc8cc3f1a6361cde7d0836186f13203e801bd8da,
  0x646b3f4077e801c0a3b71c5ae3c6fe802fd00384536fc9e5dfee421ad7836ee97bdb6144800f6eafbf4045f7ff7d005fa0070eab23360373a186ca3f400e28bf4689f7b1b6f6231f5323a81a8a11ef6725d39638f6a811fb1feffe801bf2c88403f1348633387d00380f7ee34fe10fe3f18b8fedef0465c73e4099c8d09ee2b0df87647f6ffa006ea1a5bae67d00bfa00ff400e105f46a7d813d71a63a0f9835ccd89863f4015ec953c1688737ad6097e801ba8b87e452f699e32c07d00379faaf5fb632983d8db8fcfff401d79c44391e71d96f55c5eb083c206fa007087f1e03d341a27e09bf400dec1e43afb86b62e39f1f7387d0177b2f308577e802c67ff74d1add733e801bc02b7e277203f9c3ab7d00384497027ae051d7d0057de1eefcf5df4f422ea78192f5abe1b7844eb0,
  0xfa02319747e806bf2c9fa0071a63e290f46a7e6eb9bf400de0164828e8cb0302a2e3f684814f7ae9ff401e04f64238a874bb25f3fe801bda19845d6f5fba3f187d0037b256fcc61d3be3d205838c6e9cb7e802bc169901ff082fdf9153a8b9fa007087f5c7664680074a03f400dbb0e7d0057b07ae39f5f5aa43afc780f6f06e1d347439be7d926dd737e801bdab78129bf4095c6787d00377d3f14af5ecbd4022474f9714d7211263a5017e4f31a8b95ee6374dffa00719ec1c6ef422eb71627f400e28e73a77cfa00af64ade0657d00d8d1df13987e803b437f808a701dc3e801b8ecc7b393f4015d40d7d0038a1bf0e33dc7b52aba6900bf02ca5ec46467608a4daf01edadc8434c2fa006ef5861a617d0077e13bf400ded0c4224c750d31ab35a1703744083d230ed2fe805bd97a,
  0x8cf62dd73a0595213cc7aa4714ff3e801c3a5e83b46f69a640587d003fa00b1a8be27313f3687e27af06e5deb140adb8449af50d3e803bf04ffa007f40161da63dab86d8f3f400e051e3c208903def4bd5f93d434c384676f6c1e28703d83e86986ef58be801b8ecd781971a3c1f7117d0038d3bf02539e88b404048755b2018229373f22b75036ce769ece54995ffa006f01f3e802bd5c27e593f400e26e14224d74aa2ca29240083ed3376c6ff402de08d7d005868470ed33e801c210f8133b20b79d4357d0037b432e3c7226b9466c177fbb0d94a114e4526e83a0708cefe80bbbc73fa006fc9ea28482a7eb75173f400ded3440b798cce2f623610104530d8d31ee3501e0dc359b4fa00b1320be801ba81b7840ee7c5e34287d003fa00ef6729a19838e2e7e3b7f401626193f18c,
  0x8741f13e8a35b77d0058a75bf403584163f22cfa006f01f5d40e3db5789ae7f400dc7b63bf8f7b396e2b1640d032a3271c5f02cae199a421af7e31b0ed37e801c242a8ff82e83dd839e7d00378236e3c75dfef3d97c6b99f0e83e054643881fa00b1adb9f4e349a9ffa00708cf1ed0d466228fee3f400e331143c3bfa00ff40164c383c0cc686631b035e0b53523a7b1bb261c3e801c0b7a8fe431fc861ba17d0037b4d31a64210ff38f6c6ab52dc855c73f3f18d78373f401df8ee4828ffa00720df9ed5c47e318fd03f400de104328f4815b708a77e802bf2ca77e7ef046e1d2f41df3813db02f27e801c3b9c8a6baea1ae40807d0035eb6ee9cba117625c9d74efb1487dec963da1a8d45f087f9ae1844eb2fa0070857da1c046b1e71d9bf400dec1f3c16a7e45706f11f7d83a8ba,
  0x74e5f1b2b64d2843c3c7b436fc9f1ec6f498217ac27f401fe801c099f843ff2c481f98d7d003782d725f47e802c0b7b7517726e3e34014b0d08d63f091ebe805c0900fa006f6731ed357d0058a7fbf400de017435647e6d2d005de0dd44eb38a57ff40f6056e3d16786de6f0473e801bf2cbfa01b2040635187d0037841315271d3bf4238c845db02f29ed8446b1f7b25b0f22e1df63f0effa00721079c7673da1bfa00bf400dbb0f43afe9016306c95870c49b3f8129f14afdf9163c16b7d88bf4017e801ba8bb780fad07d1c6f07d0038165714d79f89f3efb1fa03b266c2112746c5d89c26f69abe815c0adcfa006e9a41ebd03a77e8769bf400decbe7d0078147b08f6e4cb0374428435ef64b634f038ece61feb0efb3e801bdab97e4f71438587ab7d0038a4defcee205bd3d3e5,
  0x6528b1527611ee4238d86fc72107dec9744ff371d9ff4015ed5d43afffa00702f2fe803b43827e773f400e3479424ca71bc290481f7123c02f7b61314ffa0d1b46bbf7e45b270bfe801bc16c7e27f212fa40317d0038449efcc6e4d787d007685c72018a05963a77f9079f19c4fe802c0c1afa0071438a1da7422ee74aa7f400e051f38ecf8a89af64ba41707d00583a0af06efe830adbca86f270efb7e801bf36a8467b1ab41f8507d0038d6df031a61e1e421117819afc4fe29d77d0118a61ef01fa01b33c20afa00720b8236077d0897503bf400e284949bdf71edb07911887245270fa00af6c25ece6466237d2ef02cb3e801bf40877fbee3c7a3fb97d0038d323f401635404242bfa00efbd89e08e4846e8151af623e05e54530ffa00708cf5d436453ae8773bf400e11c64b170,
  0x87423f400e121640c1b7e142f69b21d583e8d8964230946a35b83bf918ff86f06f3e801c83d0fa04b20b8629887d0038a75f2733de0673f36bfa00b2068a36573f22e8d81f19751d1e3498c2fa007f404dd40f3dabb6b9a3f400e05be3c20bfa0172c705dff040a3ffa00ee3c7e4c3941f347b39afceebe801fd00d962e2f624241c07d0038453ef6c2a4dc84b1718fda71fa0fe808c242c7823b08cf9f9663f409fa007f401e1dcf3db59750dbf400fe802c850e81796fd162110043c3d961a2fc9f61e464b0d186acb154f3e801fd005961032c20635907d00396062d6d1240813082d9083efb615e0b640b7c7e637f402dd45e35878fa006f6736060d38d9290483f400da1c146942813df02a3a4da0451327b4d708801f7d943b9e815baf0477e801bd8dffa00b2cc01f9b57d003,
  0x966a3f401fe802fd0038151efceee29114ca2192f0726949e08f4242d8773ef6c2dec707d005fa00732745d437485ae7e1e3f400e2a4f43c3e8d642fc9f9f78a3f40a777af2040e05e63db5a8791b03427e801c69438499708a8241217d00396602fd165e01838bb67e3befa9a227fa3f4a8782daf673a04f8374e3fa00702a3df98e46b2190663f400dba2243b9f9097f091f24e18480b381837f4016056f7d08b8102721083e801c9b41845df1527be803fd0037b25f2d101e0de46d9d847bb266ca28e9483317e6d71a3ce1e6e3c030fa0070f236063546bc08a9dbf400fe806c558c7b57707419f8a07d00778417212ffe802c24cb7ae070d957e801bc16d964c307e1241e87d0038436321579ed857d00574f9efcc72336240ade7e8132c985a99637620fa006f64be4df04b3f0,
  0xfa006fd16a3630389d97e63bf400fe803c0d5990abf091f611783f4a96ec431527dec984238f903e713e97e801c3d7c7b4db1439226bb7d00384a3732ec611ef3889a7837b15003e802fd0077e2830f23a031b49963fa00721301f9b63da1e73cf7f400e10d97d0057e45f013de0f2340725818d7217f9ed5e3c16e7d2532157fe801c24cc932271ab4a1da87d003937c30f72e0520466257e776fcc7605973bf9287563f405e065d310e6fa006fc5061012483d17d073f400e36a747f74fa00af69b5fa0540c1c8467f27341edad49be186e8af06f7e801c54ee7e8b3f401636087d0038d95f1b7b61e1f407c490a1f1577235413f36cfa00f2ce85f8c840a40fa006e3c8258b947e3457e1ff400e01147d00b816fb031ae3f423c20c9372302cb9ece74256a74a0b275bfe801c53b0,
  0x7b57bf402fe801c24cd7841aa998232c37d003fa00afcc7a2a28405e7fa01bf404659d149be2908e327345f9de49aa3fa007f40164eb84b5d07d613f400ded8647e35819771a651e06840c1d76e56f06fa365849824fa00f01163e801c3cde7e8171b7b9d4107d0037b6b709472068546805934a7157762a9f43e1b962472c48dfa2d45450fa0070dbdbe802bd9807e953f400e05bf3dabd7b39f1b045f6243c20d83fab031b205487d005961073274be801c864e848fb1b2c21dd07d0037823f331461ebe4242e5b0befcef1a1c2485af750def3f69f96743c3ffa006f6c321d3138f7090843f400e36cf40cbb86fcac425e4e904562c78063096ea1e4743427fa00b2090fe801bf40b8ab1b2cc0a2a007d0038d782f673e126640b7e7d433f4015e0b743ba08d9ff0e351d45f49b42,
  0x71d0708d05ece843e1cfa0071b541ec713dabe99267f400e4d023c20e7e8b70859241224864f77d4b031b606ad49a04874c7f407fe801c242f966072d605d4387d00383d2f27abe2a504256c87afafcef5e01946b23fa00b0f9adadcb3f0f3fa006f6c365a21373a77e3c3f400e35e14cc028791ff4015a17340cbc7b43ef674205e746e3e900cb2108be801c0b7ffa02f096ee36807d003782df2d10be803bdb5cfa016f0481bb114cd41845e2d632a1ee63c032fa0070342df98f423906e433f400e34f24260a935e6fd16fe802bf2cf8d14b15005f8a17d007964c70254fe801c0d5a8183b21a7a65b17d00378103159f1e0df46c61905c7036a6128e3da1f8a9df1ab4e1e6f4cb62fa00702f3a36f74558e8abbbf400e4df13c16f876a31ba35f80249e5f969c320b8e65894b213,
  0x8ab1f1bcb5e0b846bc37479332ecfe801c68a690ac32d8861c437d0037194f096f3e802fd00b7e2871500a10da43ebb7e63f091fe3fe37d007fa007338c666797d005877e3f400de04146c629034b004ea11f04cb637b4defd173e832c260b7e00b3918be801bda207837f2db022a787d00396ba3159f61da940d5b879bf02f3e5a713f4ab84a3b0996a3f9349efffa00732c4e1f0e371cafa00bf400e58e24e412967472c711ae6a40df98a8a30efc5ed5f424ce99587f4017e801c9825818db2d38a3f1b7d00393ae308f8236a84cde177fc70f73612b63f23190c9ef69bd1551456ccfa006e3c89f8c946a8490a23f400e589240c1e7b61b083164f0843cdf71ee31b7be065e4b0d499446d4a3be801c86ee84b772c21266297d0038aa7ff401dfa063f36efa02302cc1edae7d005,
  0x90ddf0efca128f40d5c8abbff4015e83e3f4acfa00725cda376f4878e87c3bf400e4eb9424cf7b57f33b46653a3f2327841f036ade069213d19c6e73968be801c26aafa00ef69c243287d003961ab0f73a12184ca2483ab2f0701c7b9453b384adabdd2be802c56cdfa0071b7c21f363d9826e613f400ded874c98487a5ff401e64c27d0059340b02cc7e806cb6718197b1577fe801bf36f7b3a30947a405b7d0038dc7ee9cd212de46ede7e81b3364a59823dabf7b6bb08a8e040b7d013fa00727847e805c85b199807f400e06864b710750e3031ba419a3f055fa00b27ac1fa2e35b9796887266d7e801ccc0396c4314b1266a17d00381ab7f40161ebf4256d7e9570f4be595a43ba28acfaf6c3a06d543b03fa0070f9b1ed104b2b499767f400e36314562e8179f199dfe803c0cbd,
  0x9368b2cc1642124e6928ac5f0947e065f38f739066b2784be801c6edf90e7f1439dc6f37d0037b08b21f79fa074b711fa00b27d41edaf43e1e7ae0f27ac7e809c8335fa007f402e12404b7b07e5a3f400dea4543ba381a1b2d1124cb3499668db431550665da468a77e8bafceffe801bc03487afedcaea43507d003fa076f6c3e368140b81845e73990be803c6e407b266e351dfa564562ffa0070f9b62ac84239290c03f400fe802c576c81b571bcba4f80437488dd1f2130e06fd38ed49c8c7338cbe801fd0058499f09201f9907d0039642b096f64c634b2156a83f3918e4df249dc2847c30f2461ee743ebcfa00721a81ed383da218ad9bf400e5ae949f9f8a9e332c51e0e040ae28183efd17666f13c1716b9ab02f43e801c260cfa00b159fa36f87d0038d50b0fc2e656246f7d,
  0x8acff20b9a1f8646c647dcf321d0237bf3bef781abb0f9b994067d005fa0071bcbfe833fd0077d897f400e132e4576d90f1f333d212683f40f8d6eb0f24a06d63db5f7e4672158fe801bda2284d57096f987ae7d00381bf725f5e67694cfc187b9f2180994a549fa0783833f44e58bb43ebdfa0070343a2b6745591fa03ff400e71e249f018dbe2fd17a4d2b4531592e6ff4016360a4b5d3994eb329d7e801c260d93ae71ba422af07d00384a3efcc8671ba7d011781a70fc325b3940d5d8ddbf0cce9ed603f4adfa0073f1ce1f0f453b4fa00ff400e71924b3558ae3b09972662a45453fa016f0707e802c3f5b9caa7036b3e801c3ce196e231b7c6351b7d00393d633ef4e67417d0057e77ff401e12b740dfb815273ecce1e98486f0fa00709be9ece941cba87cdbf400e338c3f370,
  0x90de3f400e365a4e7d28abc33f1d24ff8454f39c64b38c9612904260e998aadc873e801c87907b583221fa37707d003fa00f2823e432940d5e90fbf0fc37e802bf4ae87c3f3ef521d334580cfa0071b7ca06384fb8499d07f400e2b8f7d00554cc7099764da37d00b96f63f401e1dd24360a7b3a7036b7e801c3f5c87a632d61188757d00384adf15787e808bf371589fb27fc205c1426ac782471bf3a013e40dfcfa0070feae1f373dac1750e7f400e345446ee0fa00b09bee43a043b058de5f340462a024274a9cc8721f7fe801cb8507e81ff401667917d0037b6bf031c212df46bc583e731550a36d14cd448cbb32645e593347f78fa00715c7a1e492ee428da07f400e06874701d90d431ab5a1ec03a28c967eaf6c43e803c256f90ac6dcfe7e801b8ed584c1b21313e802fd003,
  0x8a80b0948665db7d003fa00b16172732246ee1840533404a4c8c426ad87cdef6752066040dfdfa007f401650204b8518d0b3f400e2bb73a7869105f342c5fa084a0df7b26b09bf1edb03bf979ce670f4cbe801fd01784b7f3f6d241eb7d0039642efcf0643514b3f68fdb315c7e34cc46e4287b02f6c47e803ccf23fa007338d3e802c701e8af7bf400e2ac9456317e8bf2c71e1dfa4e733939ab21d062b407d00574fab25f63e801c9be6970030920a298b7d0038deff0f9bdf9914e5f487e1aee1ba06af3da23849a33fbcdfa574882ffa00721a8a66f24576e99da7f400ded394cfc284cbb1c1b5dff349e639c78b096fe1fae49fa1fa00b02f4be801c55928d82b2e283e805fd003818432dd8a13564fcc486fd3f401606fe43ebe8ad9f2e00665134e375fa006fd17e37e7373aa,
  0xfa0072247a2bdf3da247e647f400e37497d00799bcb1bcc666534090884c1f2e50237c051614994ef0efd7e801bf411910fe978cfe806fd00381abf3a30a1f874b5d57e95f284be7f524576ffa00a96c5671bb49f03fa00709701adcd4b35787ba3f400e132f453b69f8ebf401641244d0628d96b2e00a06d74ffe387ebb03443e801cd1017504bf402e2b687d0039f84afd1822af14fc2584d5b275d56ed7424d281bfaf69ce1fd649c86fa00715efbe80ec6f8090ca7f400e137e470bdfa00ff40a7e802c3ce384e97221fe67425143496e2733657e801c0d5f9cf073f9521f107d003970a30fc39ecea38f759003333dce5bd94e6948aa87f401e5a237d00dfa0073fe4e1e99485b47e783f400e380f3f37281706fca124e1b456d07b623036ba12b83d84799a8b39e0fe801c3f5d,
  0x7b58745217e801c87928b0bb1b7d237e87d0037806ff4047e802b8f76fa00f15efe06ff4261093ea728245d23640c23fa0072220272837d00590fc3f400fe80bca17f84dfb3fe5250703f4b09fc0afca161ffe7d09587a67f401fe801bf373750eb1fca9f9e17d0038a94b39e122b904b7149035327fc9ed894580e8dc870997e5a9b3c213fa0071c4367fa24b8f1fa00bf400e2b1946ee27e28ed0cea67924e9129fb6b1bf4243a143f5e9d047f4017e801cb8528198307bae1f387d0039408316176739a426ae930f30f4cded1240dfe7e822bdd37e817ca0e0fa006fc51de043483d790d47f400e383746e439facb32c5e12e0458ac9cbeb09bf61ec149be799f8715c83e801ce7348ab27083261dab7d00397143400ce06884274c87d7f21d0a33dd7d005fa017f404dfa3040ae5,
  0x9123ff401642b3516b5fa007342ce0661422f77de37f400fe805c3f5f87ce3333de7eb3488d09728300c79fa0946e44a2ccb2873fe801c26af91063f4035b5c97d0039fdeb2e78250984715d87b07459962aca5012384b83400d3e802c5633fa007f410fe803c25728a453f400e5c513da25a2c2b09bfa66f37d00581a2338f1df992517f49a0c721817e801c70207e8c321a9268817d0039cdcb1bcca7e637d007849a7163f27ff27d00bfa0272e506031e3f412fa00710132385f3db628d473f400dc7444409b74ab72dd92444032a3bfa00b39b9606b04207aa2aeb284c3e801c577087e1f097061ee97d003fa07bf40167e134d1a16b0ff3a58a2c0749c87a2a4b1c1be72ab4d102fa0070344667ba4896e8abc7f400e00ef424d381b5efd1867dc343ec09cd2af07121faf468aa,
  0x8d96f1c6b6059b501c390f2722483e801c3ffe8dbeb2cc262be07d00384c23275de5b3b4ffe5fa00b163f650494d0648e17f2e28e8a9349b49fa0071013650c0457717e963f400debd54594c99eeaf69d61f884409c9f66f15a0e2af2424d4a2eab3a80be801d143690cab1c1c28a1b7d0038b01efd18a13304211a93fe7210a238874896f84a472646a06d851755fa0072d1225c7946f828ddc7f400fe802c0c24fa01b3941e680a4ce86fa00f2824a7f03426119d22715f03e801fd00584d5f2220643f17d00381bff405ce68a940d619a16739e164c65470bf941c307bb21fd73e97ffa007f401df8a4500848b15bf400e137f3c2147b6271a66a65b4456d28ae430948e7edb4b53787ffb15517e801cb8f2fa00b0998236837d003fa023347c620264239690e87036c212424b853,
  0x7e293157965c2a42612fa00f405d21fb07d005fa00715f06685a4b992911a3f400dec9c40d629d36734a4650e83f4b28b0bf4661207004a181fa01734057e801c70c0973c3f401e8b5b7d00393b8f0fc4636d346ee487f5f226fe2b914b8f384ae6bbcd6739b516b6fa0074084e2c574b8548a633f400e4e6c4829aa006b342d1d3ec458108e043f40161fff4fd67819873454fe801ce9b38b1faf626644907d003687171c43fe835c6da68809b3a0965ca148a0e7b6c6f6c52204e4a0e2fa007400d644195012490713f400e7462426b093e0b2e7868b0b40e00942631617fe802c25739945315c8be801d17f5971471a3efe803fd0039f98f4bc5638387d005993b30febe06894cfc5912df1a8ea8ae34a043fa00709bfdfa317d09787d83f400e806a458aea2f4b3a312662c7d007,
  0x87fff0921a4f83488d284e9f1c442511043f619106721d17e801fd02599daee28c1f9937d0039cdcf287462027426b184b8715c8fe802cbad08b29b08829eb864e2d9fa00716182976346b2a9a347f400fe803fd00581a271bcd2688252ec68e0e33a315d4144715f9d4070fec3e801c70229c4732297a44b87d00396cef09c0243ca4ffe686e9b4b9da7dec7d0078df074549e3fe6458affa0072248697134b2ba99813f400e13097d00dfa00b1c6ba1eea43fff9cd2f0970e44414274f90deb284cbe801c57728abcbf401638607d00394303163fa969b4ba319137f3a80e80ba471fd87e231013a5b8b51756fa006fd18e4ffa487948ada7f400e12924594d6ec52fca1e66a44409d84cc33fe5a2c0846f83971e716673e801c897081b6320babe802fd0038e21f289be37e93e840,
  0xfa00b15a162be15026491107284cdbb154a221fa052aa3968c4b44000fa007f40166949427508a813f400e50c148aae8e182fd1924c3e40c269750334cc61f894fe0896a73163ffe801c8657a330b1c1ca65b57d0038170f1013fe805c71fe845f34c65613317d0139d22b282521e9b35a5ffa007405d7e802c594e8dfa7f400e7edc4409e9a16b1c93643f23c2168d517289c238887d005fa00f16677e801c0d639141f2c4ae44697d0037b62b34a4a97db4b7b6941c7338e259d54a182943a32ceaa74134e915fa0072c22e2c30470c1876b3f400e12ba4b8558ae4740852801b531458e2bf342d5dff57d00bfa00b22703e801c6e46961170998a97b37d0039fdef1bf4e13804e9b499953f4017e806c58118b15f40ace8bfb4ea53fa006f6c5638d73da2787ce7f400dedb250125,
  0x994f7f400e5b644eb92a006f06f4245085314684aeb1667a50e946e47973c70fc4fe801c729d975a32ea0a69717d0038b0c3f401fe836cd38199bd33455506a54e9b5fa00b0998dd34e4eaf3fa0072270638b04b5d987f63f400dc6574ea54914bff40161ec34a2c084e0340d4e1f3a517f7748df4c8d7e801ca0e47e64f4bc5fe808fd003a038b4c3da4491425759a487457227f5443f628e35f1c446200045459fa0072e78e13a84559775053f400e059c426b2942672dd9fe802c8a108b1ff1bcd668d24bad19a20b28c3fe801c9fa68809f1618642157d003965774b9dfe803d01c59f713336662ca74702390f2b46b12204f530a6fa0070fec60613471608b33bf400e37c248834912e309c068a444d243a5baf2297e51387d00787bab3ad0be801d19d584c2709712982b7d003,
  0x880032d62a38d87d003976432d12fe802d01c69155f3af8a755248a1197467f40ae43cb3c03bfa00734f462c807d005a2873f400e96ec531e68e0e72e29be803c88358e3ff4b4e296c4546d7fa01b0fecbe801cd244a8d0f51a1e66a57d0038b29f09c0a44b941fde8813f3ad0e392750265a312f25cf5f78f7d007fa007229822ccf45774fa00bf400e5cca4a35f8b3db3aa91fa5a4a222a010efd1961293503a39a527f4017e801c4001943072ec868cc37d003a600f1c6c2386146f8587e2734cca5d4143ec4971eb1c1ce748b48aaffa007282565c2b5300791383f400de0453c21784cc75241a516051a758dc8f1014237ea426149d5e74661be801c71ff9a2ab2221298a37d0039d36bf402ded8b40d649fad3f4037e809fd0059d04f289c658464409ffa00734a4e1fb14bb70,
  0xfa0072ec8a394f427528e187f400e2cf74d421975071c6c6810b4ec329c8374661e69c14b7b8a362b4cdd7e801c26158dfab0949e44e17d003a916f16406757a4b9959049b28ebe1244489739458310147e802bf4b5fa00715f12801c548b78ccfff400e81aa47200941cb34a52446a7d00579fc7289ca12bb4a18487ec722bffe801c5950fa00f3fbe6991b7d0038ae4b0fc525cf24fcca943a7347d62acc470c3914231c93e066343e26fa0071bf56518848b4e99db3f400e2c314d38287b0ff401dfa0b4ea55fa00b40fcdedb34729ea2b932270be801c59ee87ceb40d521fd97d0038e2c3f401680e3549f67dcff02f6213814a2c1a358b3ef6a453052ec8fa0072ef0269224fb8a91247f400e7ded43f638b1632e7921e744a046a614f1c44a98f349fa7a2a532874fe801c26b3,
  0x9d7c7036d7e801cd3838b0c7f404669e97d003946233b20a5ca34680ffa00bf401ea3e448b4f9f717454aa8d63488d5fa00751f228c744ffe9a5cf3f400e38b14729f84e071bcde12e3459efa934f22e7a44927d00d9a20f32ef3e801bf417914c31cbba68d37d0039426b1c44e51b04733d99ef34b766a3944d2e4944475269e750352d89fa00746b1a200156027a5b13f400fe802cbad38e36352b9be805c8a129355b1618e37c3519d79a66734f4be801fd005a92af57cde41ee7d0038b20328c46504b4b17d6b9bb0fecfe803cbc10880a2f676a1b3040c28fa007f4076390047162912e7f400e804450443915ff19c7e8d3b518989732b3aa962ca84b0dd7e96b157a3e801fd007fa00b229862b6b7d0038e49f47012694a4ba34fa02f1552650c24a3608b33ff40165c7b7d00b,
  0x9d86745c2a72367d005fa0070fed2130b4239b91563f400e2c8145776a34eff402e51d85346593b973aa9be803cbc1187a734c663e801d03068af8b06cca67957d0038e403405e2748c503a5994fb470165c2c4a224944e7472924580458b3fa0072298a685c7d00788143f400e5db951a7787e2b1c1d5f9e4440037a567f401639284a36190fcf4cddbe801c26169169f2f1822cd07d00384ccb1c6ca0fa04b9969a7070efee2b1c40d668e53f0f26a71be3f4b6fa007586dfe806c8974a5ed3f400e397748ab1a376b5291e507352f69a06ab1014be802fd09d911ab28ec3e801ca185977830922699937d00393af7289ce1fb27d00593e134d056987c561678e2274124e714651938fa0071bf5a50ea45951fa00ff400e0702440a17e82f351c669724a3ff7b6cf4c8de450954818,
  0x8b02b34a5a81ab517fa422b71640fe801ca186a38ab4bc6a39507d0038ae4f1014e2cf84cfca9173f4d05be802ceb9587ecb289d25cf35157bfa00728ec65de154819a2af7f400e399f7d005943ab2ea167dc64eaf681c0b584628bd54bb739a5cb036dbe801c595287cef58bde1e757d003fa00f22c07e80fcd384914274522e2c3251cf4a358ecfb961d0f4a400fa0073b20e99e352e2aa8ef3f400e518954779fa00b0833e1fda3f41897823f401e8cec501c86a52f581e3e801c8b50fa017f40168bad7d0039d68b2913e509b38d9f996dbf404e8222472a09d40f1c4528db3459f0fa0072ef0a4531546398b167f400e51124d4c1a8c733fe6a818355f88946c31cbbeaf9c4bad4880074c167e801c8beefa02316193e802fd0038e0eb39e2a6a1154bd67df7f34f4e98cc54958,
  0xabfb31668a5e094a2c4a36cff401e73264d2e6fa007f40169a3348b51abe73f400e37c457838a060f5331ab12c4531e9444b291422c5a472a1914c73af97e801fd00ba394b143c2680d7d003939bb161962002504e4fa02722e8251b148a149a66b2737642b64a49ffa0071cbc3e802c57779a847f400e761a3c21a9110f3aa9e7eb648beffa03b09c16b1047d0057e96f28c4fe801d04458b207230fa45597d003a970ff411e5c7c503a6880a74701a97dd4bc12947633f473e803d3505fa007f403650c346daba6293f400e3901458b4a91731c1da1f8b532889d72b2298eb0dc42617fa00b34cd7e801c4004916032ec9220517d0039750b342e6520040d67a0253f401603e84a362a2c37400ea757b4d423fa007414ce69c247e40a90d3f400e12bc489758b342d0d0245a84545c,
  0xfaad33544be801c8c8e979632299238637d003a092b2ec965d434275590a3b457325dba517fbfa00b521aa8ae64ec35fa00715f1fe838d012a9a8e7f400e987d7d0079a70bf401681fb51b189480321d2a9a5b4a187a39eb3b48fe801c559ba984f2f18a8e2b7d003a5d97164122cd14d561ac2334c8e6043854d16916a3101521fb348ab3fa007289d65228549f9879d7f400ea3e5470c68e54341257e802d33288b3e3590de070351d949778728ecbe801c7203971535309e6a617d0038e04f4d2da39784bcb199a9b5e723e805c5953917df463a9ecee440a3fa007351ce8272501c9a33b3f400ea5744ed72fa00f3b21269ea57978a5a77526a668d4505839d9a733defe801ca401946271c94a44937d003fa00b2f40275a346c6d]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem smallCert2 : smallSweep 2 0 smallBits2 = true := by decide +kernel

theorem small_class (i m : ℕ) (hi : i < 3) (hm : 0 < m) (hmle : m ≤ cutoff i)
    (hsf : Squarefree m) (hmod : m % 4 = 1 ∨ m % 4 = 2) :
    (∃ v : V, norm v = (m:ℤ) ∧ v.x % 2 = (m:ℤ)%2 ∧ ordered i v) ∨ (i,m) ∈ bad := by
  obtain ⟨j,hj⟩ : ∃ j, smallIndex j = m := ⟨m/2, by unfold smallIndex; omega⟩
  subst m
  have hc : ∃ c, smallRow i (smallIndex j) c = true := by
    interval_cases i
    · exact smallSweep_sound _ _ _ smallCert0 j (by omega) hmle
    · exact smallSweep_sound _ _ _ smallCert1 j (by omega) hmle
    · exact smallSweep_sound _ _ _ smallCert2 j (by omega) hmle
  obtain ⟨c,hc⟩ := hc
  exact smallRow_sound i _ c hmle hsf hc

end MOAxis

namespace MOAxis

def vmul (k : ℤ) (v : V) : V := ⟨k*v.x, k*v.y, k*v.z⟩

def signI (flag : Bool) (x : ℤ) : ℤ := if flag then -x else x

def r3map (j : ℕ) (v : V) : V :=
  let f := j % 2 == 1
  let g := j / 2 == 1
  let k := 2*(v.x + signI f v.y + signI g v.z)
  ⟨3*v.x-k, 3*v.y-signI f k, 3*v.z-signI g k⟩

def r5map (k : ℕ) (v : V) : V :=
  let s := k % 2 == 1
  let b := v.x
  let c := v.y
  let d := v.z
  if k / 2 == 0 then ⟨3*b+signI s (4*c),3*c-signI s (4*b),5*d⟩
  else if k / 2 == 1 then ⟨3*b+signI s (4*d),5*c,3*d-signI s (4*b)⟩
  else ⟨5*b,3*c+signI s (4*d),3*d-signI s (4*c)⟩

def TurnOK (i L H : ℕ) (v : V) (five : Bool) : Prop :=
  ∀ (a b c d : ℤ), 0 ≤ a → 0 ≤ d → d ≤ c → c ≤ b →
  (L:ℤ)^2*(a^2+b^2+c^2+d^2) < 10000*a^2 →
  10000*a^2 < (H:ℤ)^2*(a^2+b^2+c^2+d^2) →
  (∃ (j : ℕ) (w : V), j < 4 ∧ vmul 3 w = r3map j ⟨b,c,d⟩ ∧ norm w = b^2 + c^2 + d^2) →
  (five = true → ∃ (k : ℕ) (w : V), k < 6 ∧ vmul 5 w = r5map k ⟨b,c,d⟩ ∧ norm w = b^2 + c^2 + d^2) →
  ∃ u : V, norm u = b^2 + c^2 + d^2 ∧ ordered i (conj a u v)

end MOAxis

namespace MOAxis
namespace Cover

structure Q where
  a : ℤ
  u : V


lemma eqV {x y : V} (hx : x.x = y.x) (hy : x.y = y.y) (hz : x.z = y.z) : x = y := by
  cases x; cases y; simp_all

lemma eqQ {x y : Q} (ha : x.a = y.a) (hx : x.u.x = y.u.x)
    (hy : x.u.y = y.u.y) (hz : x.u.z = y.u.z) : x = y := by
  have he := eqV hx hy hz
  cases x; cases y; simp_all

structure Tet where
  A : Q
  B : Q
  C : Q
  D : Q

def mix (k : ℤ) (x : V) (l : ℤ) (y : V) : V :=
  ⟨k*x.x + l*y.x, k*x.y + l*y.y, k*x.z + l*y.z⟩

def join (k : ℤ) (x : Q) (l : ℤ) (y : Q) : Q :=
  ⟨k*x.a + l*y.a, mix k x.u l y.u⟩

def spans (T : Tet) (q : Q) : Prop :=
  ∃ i j k l : ℕ, q = join 1 (join i T.A j T.B) 1 (join k T.C l T.D)

def point : Tet :=
  ⟨⟨1,0,0,0⟩, ⟨0,1,0,0⟩, ⟨0,1,1,0⟩, ⟨0,1,1,1⟩⟩

theorem point_spans (a b c d : ℤ) (ha : 0 ≤ a) (hd : 0 ≤ d) (hc : d ≤ c) (hb : c ≤ b) :
    spans point ⟨a,b,c,d⟩ := by
  refine ⟨a.toNat,(b-c).toNat,(c-d).toNat,d.toNat,?_⟩
  apply eqQ <;> simp only [point, join, mix, mul_zero, mul_one, one_mul] <;> omega

def pick (n : ℕ) (T : Tet) : Tet :=
  if n == 0 then ⟨T.B,T.A,T.C,T.D⟩
  else if n == 1 then ⟨T.C,T.A,T.B,T.D⟩
  else if n == 2 then ⟨T.C,T.B,T.A,T.D⟩
  else if n == 3 then ⟨T.D,T.A,T.B,T.C⟩
  else if n == 4 then ⟨T.D,T.B,T.A,T.C⟩
  else ⟨T.D,T.C,T.A,T.B⟩

theorem pick_spans (n : ℕ) (T : Tet) (q : Q) (h : spans T q) : spans (pick n T) q := by
  obtain ⟨i,j,k,l,rfl⟩ := h
  unfold pick
  split_ifs
  · refine ⟨j,i,k,l,?_⟩; apply eqQ <;> simp only [join,mix,one_mul] <;> ac_rfl
  · refine ⟨k,i,j,l,?_⟩; apply eqQ <;> simp only [join,mix,one_mul] <;> ac_rfl
  · refine ⟨k,j,i,l,?_⟩; apply eqQ <;> simp only [join,mix,one_mul] <;> ac_rfl
  · refine ⟨l,i,j,k,?_⟩; apply eqQ <;> simp only [join,mix,one_mul] <;> ac_rfl
  · refine ⟨l,j,i,k,?_⟩; apply eqQ <;> simp only [join,mix,one_mul] <;> ac_rfl
  · refine ⟨l,k,i,j,?_⟩; apply eqQ <;> simp only [join,mix,one_mul] <;> ac_rfl

def side1 (T : Tet) : Tet := ⟨join 1 T.A 1 T.B,T.B,T.C,T.D⟩
def side2 (T : Tet) : Tet := ⟨T.A,join 1 T.A 1 T.B,T.C,T.D⟩

theorem side_spans (T : Tet) (q : Q) (h : spans T q) :
    spans (side1 T) q ∨ spans (side2 T) q := by
  obtain ⟨i,j,k,l,rfl⟩ := h
  rcases le_total i j with hi|hj
  · left
    refine ⟨i,j-i,k,l,?_⟩
    apply eqQ <;> simp only [side1,join,mix, Nat.cast_sub hi] <;> ring
  · right
    refine ⟨i-j,j,k,l,?_⟩
    apply eqQ <;> simp only [side2,join,mix, Nat.cast_sub hj] <;> ring

def stable (P : Q → Q → Bool) : Prop :=
  (∀ x y, P x y = P y x) ∧
  (∀ x y w i j, 0 ≤ i → 0 ≤ j → P x w → P y w → P (join i x j y) w)

def corners (P : Q → Q → Bool) (T : Tet) : Bool :=
  P T.A T.A && P T.B T.B && P T.C T.C && P T.D T.D &&
  P T.A T.B && P T.A T.C && P T.A T.D && P T.B T.C && P T.B T.D && P T.C T.D

lemma corners_good (P : Q → Q → Bool) (T : Tet) (hs : stable P) (h : corners P T)
    (q : Q) (hq : spans T q) : P q q := by
  simp only [corners,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨haa,hbb⟩,hcc⟩,hdd⟩,hab⟩,hac⟩,had⟩,hbc⟩,hbd⟩,hcd⟩ := h
  obtain ⟨sym,comb⟩ := hs
  have ht (w : Q) (ha : P T.A w) (hb : P T.B w) (hc : P T.C w) (hd : P T.D w) : P q w := by
    obtain ⟨i,j,k,l,rfl⟩ := hq
    exact comb _ _ _ _ _ zero_le_one zero_le_one
      (comb _ _ _ _ _ (by positivity) (by positivity) ha hb)
      (comb _ _ _ _ _ (by positivity) (by positivity) hc hd)
  apply ht
  · rw [sym]; exact ht _ haa (by rwa [sym]) (by rwa [sym]) (by rwa [sym])
  · rw [sym]; exact ht _ hab hbb (by rwa [sym]) (by rwa [sym])
  · rw [sym]; exact ht _ hac hbc hcc (by rwa [sym])
  · rw [sym]; exact ht _ had hbd hcd hdd

def size (k : ℕ) (q r : Q) : ℤ :=
  (k:ℤ)^2 * (q.a*r.a + q.u.x*r.u.x + q.u.y*r.u.y + q.u.z*r.u.z) - 10000*q.a*r.a

def barred (k : ℕ) (lo : Bool) (q r : Q) : Bool :=
  decide (0 ≤ signI lo (size k q r))

lemma barred_stable (k : ℕ) (lo : Bool) : stable (barred k lo) := by
  have hs (x y : Q) : size k x y = size k y x := by unfold size; ring
  constructor
  · intro x y; unfold barred; rw [hs]
  intro x y w i j hi hj hx hy
  have h : signI lo (size k (join i x j y) w) =
      i * signI lo (size k x w) + j * signI lo (size k y w) := by
    cases lo <;> simp only [signI,size,join,mix, Bool.false_eq_true, if_false, if_true] <;> ring
  simp only [barred, decide_eq_true_eq] at hx hy ⊢
  rw [h]
  exact add_nonneg (mul_nonneg hi hx) (mul_nonneg hj hy)

def dot (u v : V) := u.x*v.x + u.y*v.y + u.z*v.z

def polar (v : V) (q r : Q) : V :=
  let D := q.a*r.a - dot q.u r.u
  let k := dot q.u v
  let j := dot r.u v
  ⟨D*v.x + k*r.u.x + j*q.u.x + q.a*(r.u.y*v.z-r.u.z*v.y) + r.a*(q.u.y*v.z-q.u.z*v.y),
   D*v.y + k*r.u.y + j*q.u.y + q.a*(r.u.z*v.x-r.u.x*v.z) + r.a*(q.u.z*v.x-q.u.x*v.z),
   D*v.z + k*r.u.z + j*q.u.z + q.a*(r.u.x*v.y-r.u.y*v.x) + r.a*(q.u.x*v.y-q.u.y*v.x)⟩

lemma polar_self (q : Q) (v : V) : polar v q q = conj q.a q.u v := by
  apply eqV <;> simp only [polar,conj,norm,dot] <;> ring

lemma polar_sym (q r : Q) (v : V) : polar v q r = polar v r q := by
  apply eqV <;> simp only [polar,dot] <;> ring

set_option maxHeartbeats 800000 in
lemma polar_lin (q r s : Q) (v : V) (i j : ℤ) :
    polar v (join i q j r) s = mix i (polar v q s) j (polar v r s) := by
  apply eqV <;> simp only [polar,dot,join,mix] <;> ring

def switch (n : ℕ) (u : V) : V :=
  if n == 0 then u
  else if n == 1 then ⟨u.y,u.x,u.z⟩
  else if n == 2 then ⟨u.z,u.y,u.x⟩
  else if n == 3 then ⟨u.x,u.z,u.y⟩
  else if n == 4 then ⟨u.y,u.z,u.x⟩
  else ⟨u.z,u.x,u.y⟩

def vary (n : ℕ) (u : V) : V :=
  let w := switch (n/8) u
  ⟨signI (n%2 == 1) w.x, signI (n/2%2 == 1) w.y, signI (n/4%2 == 1) w.z⟩

def orient (n : ℕ) (q : Q) : Q := ⟨q.a,vary n q.u⟩

def linear (f : Q → Q) : Prop :=
  ∀ (i : ℤ) (x : Q) (j : ℤ) (y : Q), f (join i x j y) = join i (f x) j (f y)

lemma switch_mix (n : ℕ) (x y : V) (i j : ℤ) :
    switch n (mix i x j y) = mix i (switch n x) j (switch n y) := by
  unfold switch
  split_ifs <;> rfl

lemma sign_mix (s : Bool) (x y i j : ℤ) :
    signI s (i*x+j*y) = i*signI s x + j*signI s y := by
  cases s <;> simp [signI]; ring

lemma orient_lin (n : ℕ) : linear (orient n) := by
  intro i x j y
  simp only [orient,join,vary,switch_mix]
  simp only [mix,sign_mix]

lemma vary_norm (n : ℕ) (u : V) : norm (vary n u) = norm u := by
  have sq (s : Bool) (x : ℤ) : (signI s x)^2 = x^2 := by cases s <;> simp [signI]
  simp only [vary,norm,sq]
  unfold switch
  split_ifs <;> simp only <;> ring

lemma vary_scale (n : ℕ) (k : ℤ) (v : V) : vary n (vmul k v) = vmul k (vary n v) := by
  have h : switch (n/8) (vmul k v) = vmul k (switch (n/8) v) := by
    unfold switch
    split_ifs <;> rfl
  have h' (s : Bool) (x : ℤ) : signI s (k*x) = k*signI s x := by cases s <;> simp [signI]
  simp only [vary,h]
  simp only [vmul,h']

def dominates (s : Bool) (x y : ℤ) : Bool := decide (|x| ≤ signI s y)

lemma dominates_mix (s : Bool) (x y z w i j : ℤ)
    (hi : 0 ≤ i) (hj : 0 ≤ j) (h : dominates s x y) (k : dominates s z w) :
    dominates s (i*x+j*z) (i*y+j*w) := by
  simp only [dominates,decide_eq_true_eq,sign_mix] at h k ⊢
  apply (abs_add_le ..).trans
  rw [abs_mul, abs_mul, abs_of_nonneg hi, abs_of_nonneg hj]
  exact add_le_add (mul_le_mul_of_nonneg_left h hi) (mul_le_mul_of_nonneg_left k hj)

lemma dominates_le {s : Bool} {x y : ℤ} (h : dominates s x y) : |x| ≤ |y| := by
  apply (of_decide_eq_true h : |x| ≤ signI s y).trans
  cases s
  · exact le_abs_self _
  · exact neg_le_abs _

def success (i n : ℕ) (v : V) : Bool :=
  let s := n%2 == 1
  let t := n/2%2 == 1
  if i == 0 then dominates s v.x v.y && dominates t v.x v.z
  else if i == 2 then dominates s v.y v.x && dominates s v.z v.x
  else if n/4%2 == 0 then dominates s v.y v.x && dominates t v.x v.z
  else dominates s v.z v.x && dominates t v.x v.y

lemma success_mix {i n : ℕ} {u v : V} {k l : ℤ} (hk : 0 ≤ k) (hl : 0 ≤ l)
    (hu : success i n u) (hv : success i n v) : success i n (mix k u l v) := by
  simp only [success,mix] at hu hv ⊢
  split_ifs at hu hv ⊢ <;> simp only [Bool.and_eq_true] at hu hv ⊢ <;>
    exact ⟨dominates_mix _ _ _ _ _ _ _ hk hl hu.1 hv.1,
      dominates_mix _ _ _ _ _ _ _ hk hl hu.2 hv.2⟩

lemma success_order {i n : ℕ} {v : V} (hi : i < 3) (h : success i n v) : ordered i v := by
  simp only [success,beq_iff_eq] at h
  split_ifs at h <;> simp only [Bool.and_eq_true] at h
  · exact .inl ⟨by omega, dominates_le h.1, dominates_le h.2⟩
  · exact .inr (.inr ⟨by omega, dominates_le h.1, dominates_le h.2⟩)
  · exact .inr (.inl ⟨by omega, .inl ⟨dominates_le h.1, dominates_le h.2⟩⟩)
  · exact .inr (.inl ⟨by omega, .inr ⟨dominates_le h.1, dominates_le h.2⟩⟩)

def goal (i n : ℕ) (v : V) (f : Q → Q) (x y : Q) : Bool :=
  success i n (polar v (orient (n/8) (f x)) (orient (n/8) (f y)))

lemma goal_stable (i n : ℕ) (v : V) (f : Q → Q) (hf : linear f) :
    stable (goal i n v f) := by
  constructor
  · intro x y; unfold goal; rw [polar_sym]
  intro x y w k l hk hl hx hy
  unfold goal
  rw [hf,orient_lin,polar_lin]
  exact success_mix hk hl hx hy

def reflect3 (n : ℕ) (q : Q) : Q := ⟨3*q.a,r3map n q.u⟩
def reflect5 (n : ℕ) (q : Q) : Q := ⟨5*q.a,r5map n q.u⟩

set_option maxHeartbeats 600000 in
lemma reflect3_lin (n : ℕ) : linear (reflect3 n) := by
  intro i x j y
  simp only [reflect3,join,mix,r3map,signI]
  split_ifs <;> apply eqQ <;> simp only <;> ring

set_option maxHeartbeats 600000 in
lemma reflect5_lin (n : ℕ) : linear (reflect5 n) := by
  intro i x j y
  simp only [reflect5,join,mix,r5map,signI]
  split_ifs <;> apply eqQ <;> simp only <;> ring

lemma conj_scale (a k : ℤ) (u v : V) :
    conj (k*a) (vmul k u) v = vmul (k^2) (conj a u v) := by
  apply eqV <;> simp only [conj,vmul,norm] <;> ring

lemma order_scale (i : ℕ) (k : ℤ) (hk : 0 < k) (v : V) (h : ordered i (vmul k v)) :
    ordered i v := by
  simpa only [ordered,vmul,abs_mul,abs_of_pos hk,mul_le_mul_iff_right₀ hk] using h

def delivers (i : ℕ) (v : V) (q : Q) : Prop :=
  ∃ u : V, norm u = norm q.u ∧ ordered i (conj q.a u v)

def usable (q : Q) (f : Q → Q) : Prop :=
  ∃ (k : ℤ) (u : V), 0 < k ∧ norm u = norm q.u ∧ f q = ⟨k*q.a,vmul k u⟩

lemma use_goal (i n : ℕ) (v : V) (f : Q → Q) (T : Tet) (q : Q) (hi : i < 3)
    (hq : spans T q) (hf : linear f) (hu : usable q f) (h : corners (goal i n v f) T) :
    delivers i v q := by
  have hh := corners_good _ _ (goal_stable i n v f hf) h q hq
  obtain ⟨k,u,hk,hu,he⟩ := hu
  unfold goal at hh
  rw [he,polar_self] at hh
  change success i n (conj (k*q.a) (vary (n/8) (vmul k u)) v) at hh
  rw [vary_scale,conj_scale] at hh
  exact ⟨vary (n/8) u,(vary_norm ..).trans hu,
    order_scale i _ (sq_pos_of_pos hk) _ (success_order hi hh)⟩

def good (i L H : ℕ) (three five : Bool) (q : Q) : Prop :=
  i < 3 ∧ size L q q < 0 ∧ 0 < size H q q ∧
  (three = true → ∃ j < 4, usable q (reflect3 j)) ∧
  (five = true → ∃ j < 6, usable q (reflect5 j))

inductive Plan where
| lo
| hi
| use (n : ℕ)
| th (a b c d : ℕ)
| fv (a b c d e f : ℕ)
| branch (n : ℕ) (l r : Plan)

open Plan

def run (i L H : ℕ) (v : V) (three five : Bool) : Plan → Tet → Bool
| lo, T => corners (barred L false) T
| hi, T => corners (barred H true) T
| use n, T => corners (goal i n v id) T
| th a b c d, T =>
    three && corners (goal i a v (reflect3 0)) T && corners (goal i b v (reflect3 1)) T &&
      corners (goal i c v (reflect3 2)) T && corners (goal i d v (reflect3 3)) T
| fv a b c d e f, T =>
    five && corners (goal i a v (reflect5 0)) T && corners (goal i b v (reflect5 1)) T &&
      corners (goal i c v (reflect5 2)) T && corners (goal i d v (reflect5 3)) T &&
      corners (goal i e v (reflect5 4)) T && corners (goal i f v (reflect5 5)) T
| branch n l r, T => run i L H v three five l (side1 (pick n T)) &&
    run i L H v three five r (side2 (pick n T))

theorem works (i L H : ℕ) (v : V) (three five : Bool) (q : Q)
    (h : good i L H three five q) (P : Plan) (T : Tet) (sp : spans T q)
    (ck : run i L H v three five P T) : delivers i v q := by
  induction P generalizing T with
  | lo =>
    have h' := corners_good _ _ (barred_stable L false) ck _ sp
    exact ((not_lt_of_ge (of_decide_eq_true h' : 0 ≤ size L q q)) h.2.1).elim
  | hi =>
    have h' := corners_good _ _ (barred_stable H true) ck _ sp
    exact ((not_lt_of_ge (neg_nonneg.mp (of_decide_eq_true h' : 0 ≤ -size H q q))) h.2.2.1).elim
  | use n =>
    exact use_goal i n v id T q h.1 sp (fun _ _ _ _ => rfl)
      ⟨1,q.u,one_pos,rfl,by simp [vmul]⟩ ck
  | th a b c d =>
    simp only [run,Bool.and_eq_true] at ck
    obtain ⟨⟨⟨⟨hu,ha⟩,hb⟩,hc⟩,hd⟩ := ck
    obtain ⟨j,hj,hv⟩ := h.2.2.2.1 hu
    interval_cases j
    · exact use_goal i a v _ T q h.1 sp (reflect3_lin _) hv ha
    · exact use_goal i b v _ T q h.1 sp (reflect3_lin _) hv hb
    · exact use_goal i c v _ T q h.1 sp (reflect3_lin _) hv hc
    · exact use_goal i d v _ T q h.1 sp (reflect3_lin _) hv hd
  | fv a b c d e f =>
    simp only [run,Bool.and_eq_true] at ck
    obtain ⟨⟨⟨⟨⟨⟨hu,ha⟩,hb⟩,hc⟩,hd⟩,he⟩,hf⟩ := ck
    obtain ⟨j,hj,hv⟩ := h.2.2.2.2 hu
    interval_cases j
    · exact use_goal i a v _ T q h.1 sp (reflect5_lin _) hv ha
    · exact use_goal i b v _ T q h.1 sp (reflect5_lin _) hv hb
    · exact use_goal i c v _ T q h.1 sp (reflect5_lin _) hv hc
    · exact use_goal i d v _ T q h.1 sp (reflect5_lin _) hv hd
    · exact use_goal i e v _ T q h.1 sp (reflect5_lin _) hv he
    · exact use_goal i f v _ T q h.1 sp (reflect5_lin _) hv hf
  | branch n l r hl hr =>
    simp only [run,Bool.and_eq_true] at ck
    rcases side_spans _ _ (pick_spans n T q sp) with hs|hs
    · exact hl _ hs ck.1
    · exact hr _ hs ck.2

theorem shell (i L H : ℕ) (v : V) (P : Plan) (hi : i < 3)
    (ck : run i L H v false false P point) : OnShell i L H v := by
  intro a b c d ha hd hc hb hlo hhi
  apply works i L H v false false ⟨a,b,c,d⟩ _ P point (point_spans a b c d ha hd hc hb) ck
  refine ⟨hi,?_,?_,by simp,by simp⟩
  · simpa only [size,sub_neg,pow_two, mul_assoc] using hlo
  · simpa only [size,sub_pos,pow_two, mul_assoc] using hhi

theorem turn (i L H : ℕ) (v : V) (five : Bool) (P : Plan) (hi : i < 3)
    (ck : run i L H v true five P point) : TurnOK i L H v five := by
  intro a b c d ha hd hc hb hlo hhi h3 h5
  apply works i L H v true five ⟨a,b,c,d⟩ _ P point (point_spans a b c d ha hd hc hb) ck
  refine ⟨hi,?_,?_,?_,?_⟩
  · simpa only [size,sub_neg,pow_two, mul_assoc] using hlo
  · simpa only [size,sub_pos,pow_two, mul_assoc] using hhi
  · intro _
    obtain ⟨j,w,hj,he,hn⟩ := h3
    exact ⟨j,hj,3,w,by decide,hn,by simp only [reflect3,he]⟩
  · intro hf
    obtain ⟨j,w,hj,he,hn⟩ := h5 hf
    exact ⟨j,hj,5,w,by decide,hn,by simp only [reflect5,he]⟩

structure Entry where
  key : ℕ × ℕ
  L : ℕ
  H : ℕ
  v : V
  tree : Plan

def Entry.valid (e : Entry) : Bool :=
  let i := e.key.1
  let m := e.key.2
  decide (i < 3) && decide (e.L < e.H) && decide (e.H < 100) &&
  decide (40000^2*m ≤ (e.H-e.L)^4*(cutoff i)^2) &&
  decide (norm e.v = (m:ℤ)) && decide (e.v.x % 2 = (m:ℤ)%2) &&
  run i e.L e.H e.v false false e.tree point

lemma Entry.sound (e : Entry) (h : e.valid) :
    NormalCase e.key.1 e.key.2 (cutoff e.key.1) := by
  simp only [Entry.valid, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hi,hL⟩,hH⟩,hw⟩,hn⟩,hp⟩,ht⟩ := h
  exact ⟨e.L,e.H,hL,hH,hw,e.v,hn,hp,shell _ _ _ _ _ hi ht⟩

lemma all_cases (es : List Entry) (h : es.all Entry.valid) (t : ℕ × ℕ)
    (ht : t ∈ es.map Entry.key) : NormalCase t.1 t.2 (cutoff t.1) := by
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp ht
  exact e.sound (List.all_eq_true.mp h _ he)

end Cover
open Cover Cover.Plan

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def coverBatch0 : List Entry := [
  ⟨(0,5),82,85,⟨1,0,2⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 hi (use 17)) (use 17)) (branch 3 (use 264) (use 17))) lo)) lo) lo) lo)⟩,
  ⟨(0,6),82,85,⟨2,1,1⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 hi (use 144)) (branch 1 (use 113) (use 88))) (branch 3 (use 88) (branch 1 (use 113) (use 88)))) lo)) lo) lo) lo)⟩,
  ⟨(0,13),82,86,⟨3,0,2⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 hi (use 152)) (use 152)) (use 152)) lo)) lo) lo) lo)⟩,
  ⟨(0,14),82,86,⟨2,1,3⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 hi (use 280)) (branch 1 (use 17) (use 280))) (branch 3 (use 264) (branch 1 (use 17) (use 264)))) lo)) lo) lo) lo)⟩,
  ⟨(0,17),82,86,⟨1,0,4⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 hi (use 17)) (use 17)) (branch 3 (use 264) (use 17))) lo)) lo) lo) lo)⟩,
  ⟨(0,29),76,80,⟨3,2,4⟩,(branch 0 (branch 2 (branch 4 (branch 0 (branch 4 lo (use 305)) (branch 1 (branch 4 (branch 4 hi (use 120)) (branch 3 (branch 4 (use 128) (use 120)) (use 120))) (use 305))) lo) lo) lo)⟩,
  ⟨(0,30),82,86,⟨2,1,5⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 hi (use 17)) (use 17)) (branch 3 (use 264) (use 17))) lo)) lo) lo) lo)⟩,
  ⟨(0,37),82,87,⟨1,0,6⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 hi (use 17)) (use 200)) (use 209)) (branch 3 (use 264) (use 209))) lo)) lo) lo) lo)⟩,
  ⟨(0,42),82,87,⟨4,1,5⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 hi (use 152)) (use 280)) (branch 1 (use 17) (use 280))) (branch 3 (use 280) (branch 1 (use 17) (use 280)))) lo)) lo) lo) lo)⟩,
  ⟨(0,46),82,87,⟨6,1,3⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 hi (use 152)) (use 152)) (use 152)) (use 152)) lo)) lo) lo) lo)⟩,
  ⟨(0,57),82,87,⟨5,4,4⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 hi (use 88)) (use 88)) (branch 1 (use 49) (use 88))) (branch 3 (use 120) (branch 1 (use 49) (use 120)))) lo)) lo) lo) lo)⟩,
  ⟨(0,65),82,87,⟨1,0,8⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 hi (use 17)) (use 200)) (use 209)) (branch 3 (use 264) (use 209))) lo)) lo) lo) lo)⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem coverBatch0_ok : coverBatch0.all Entry.valid := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def coverBatch1 : List Entry := [
  ⟨(0,70),82,87,⟨6,3,5⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 hi (use 88)) (use 88)) (branch 1 (use 49) (use 88))) (branch 3 (use 144) (use 120))) lo)) lo) lo) lo)⟩,
  ⟨(0,77),76,81,⟨5,4,6⟩,(branch 0 (branch 2 (branch 4 (branch 0 (branch 4 lo (use 305)) (branch 1 (branch 4 (branch 4 hi (use 120)) (branch 3 (branch 4 (use 128) (use 120)) (use 120))) (use 305))) lo) lo) lo)⟩,
  ⟨(0,85),82,88,⟨7,0,6⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 hi (use 152)) (use 152)) (use 152)) (use 152)) lo)) lo) lo) lo)⟩,
  ⟨(0,86),82,88,⟨6,1,7⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 hi (use 152)) (use 280)) (use 280)) (use 280)) lo)) lo) lo) lo)⟩,
  ⟨(0,93),82,88,⟨5,2,8⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 hi (use 49)) (use 17)) (use 17)) (branch 3 (use 264) (use 17))) lo)) lo) lo) lo)⟩,
  ⟨(0,113),82,88,⟨7,0,8⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 hi (use 152)) (use 280)) (use 280)) (use 280)) lo)) lo) lo) lo)⟩,
  ⟨(0,118),82,88,⟨6,1,9⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 hi (use 49)) (use 17)) (use 17)) (branch 3 (use 264) (use 17))) lo)) lo) lo) lo)⟩,
  ⟨(0,133),82,88,⟨9,4,6⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 hi (use 88)) (use 88)) (branch 1 (use 49) (use 88))) (branch 3 (use 144) (branch 1 (use 49) (use 88)))) lo)) lo) lo) lo)⟩,
  ⟨(0,138),82,88,⟨4,1,11⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 hi (use 17)) (use 17)) (use 17)) (branch 3 (use 264) (use 17))) lo)) lo) lo) lo)⟩,
  ⟨(0,141),82,88,⟨5,4,10⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 hi (use 49)) (use 49)) (use 49)) (branch 3 (branch 4 (use 136) (use 17)) (use 17))) lo)) lo) lo) lo)⟩,
  ⟨(0,142),80,86,⟨6,5,9⟩,(branch 0 (branch 2 (branch 4 (branch 0 (branch 4 lo (use 305)) (branch 1 (branch 4 (branch 4 (branch 4 hi (use 88)) (use 120)) (branch 3 (branch 4 (use 128) (use 120)) (use 120))) (use 305))) lo) lo) lo)⟩,
  ⟨(0,154),82,88,⟨8,3,9⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 hi (use 88)) (use 88)) (use 120)) (branch 3 (use 280) (use 120))) lo)) lo) lo) lo)⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem coverBatch1_ok : coverBatch1.all Entry.valid := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def coverBatch2 : List Entry := [
  ⟨(0,157),82,88,⟨3,2,12⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 hi (use 17)) (use 17)) (use 17)) (branch 3 (use 264) (use 17))) lo)) lo) lo) lo)⟩,
  ⟨(0,158),82,88,⟨10,3,7⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 hi (use 88)) (use 88)) (use 88)) (use 152)) lo)) lo) lo) lo)⟩,
  ⟨(0,185),82,89,⟨11,0,8⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 hi (use 152)) (use 152)) (use 152)) (use 152)) lo)) lo) lo) lo)⟩,
  ⟨(0,190),82,89,⟨10,3,9⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 hi (use 88)) (use 88)) (branch 1 (use 49) (use 88))) (branch 3 (use 144) (use 120))) lo)) lo) lo) lo)⟩,
  ⟨(0,193),82,89,⟨7,0,12⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 hi (use 17)) (use 17)) (use 17)) (branch 3 (use 264) (use 17))) lo)) lo) lo) lo)⟩,
  ⟨(0,197),82,89,⟨1,0,14⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 hi (use 17)) (use 200)) (use 200)) (use 264)) lo)) lo) lo) lo)⟩,
  ⟨(0,214),82,89,⟨6,3,13⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 hi (use 17)) (use 17)) (use 17)) (branch 3 (use 264) (use 17))) lo)) lo) lo) lo)⟩,
  ⟨(0,229),76,83,⟨7,6,12⟩,(branch 0 (branch 2 (branch 4 (branch 0 (branch 4 lo (use 305)) (branch 1 (branch 4 (branch 4 (branch 4 hi (use 88)) (use 120)) (branch 3 (branch 4 (use 128) (use 120)) (use 120))) (use 305))) lo) lo) lo)⟩,
  ⟨(0,230),82,89,⟨2,1,15⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 hi (use 17)) (use 200)) (use 200)) (use 264)) lo)) lo) lo) lo)⟩,
  ⟨(0,237),82,89,⟨13,2,8⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 hi (use 88)) (use 88)) (use 88)) (use 152)) lo)) lo) lo) lo)⟩,
  ⟨(0,262),82,89,⟨6,1,15⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 hi (use 17)) (use 17)) (use 17)) (branch 3 (use 264) (use 17))) lo)) lo) lo) lo)⟩,
  ⟨(0,265),82,89,⟨11,0,12⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 hi (use 152)) (use 280)) (use 280)) (use 280)) lo)) lo) lo) lo)⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem coverBatch2_ok : coverBatch2.all Entry.valid := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def coverBatch3 : List Entry := [
  ⟨(0,277),82,89,⟨9,0,14⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 hi (use 152)) (use 280)) (use 280)) (use 280)) lo)) lo) lo) lo)⟩,
  ⟨(0,282),76,83,⟨8,7,13⟩,(branch 0 (branch 2 (branch 4 (branch 0 (branch 4 lo (use 305)) (branch 1 (branch 4 (branch 4 (branch 4 hi (use 88)) (use 120)) (branch 3 (branch 4 (use 128) (use 120)) (use 120))) (use 305))) lo) lo) lo)⟩,
  ⟨(0,334),82,90,⟨6,3,17⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 hi (use 17)) (use 17)) (use 17)) (use 17)) (branch 3 (use 264) (use 17))) lo)) lo) lo) lo)⟩,
  ⟨(0,353),82,90,⟨5,2,18⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 hi (use 17)) (use 17)) (use 17)) (use 17)) (branch 3 (use 264) (use 17))) lo)) lo) lo) lo)⟩,
  ⟨(0,358),82,90,⟨14,9,9⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 hi (use 88)) (use 88)) (use 88)) (branch 1 (use 49) (use 88))) (branch 3 (use 88) (branch 1 (use 49) (use 88)))) lo)) lo) lo) lo)⟩,
  ⟨(0,366),82,90,⟨2,1,19⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 hi (use 17)) (use 17)) (use 200)) (use 200)) (use 264)) lo)) lo) lo) lo)⟩,
  ⟨(0,373),82,90,⟨7,0,18⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 hi (use 17)) (use 17)) (use 17)) (use 17)) (branch 3 (use 264) (use 17))) lo)) lo) lo) lo)⟩,
  ⟨(0,418),76,84,⟨12,7,15⟩,(branch 0 (branch 2 (branch 4 (branch 0 (branch 4 lo (use 305)) (branch 1 (branch 4 (branch 4 (branch 4 hi (use 88)) (use 120)) (branch 3 (branch 4 (use 128) (use 120)) (use 120))) (use 305))) lo) lo) lo)⟩,
  ⟨(0,422),82,90,⟨6,5,19⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 hi (use 17)) (use 17)) (use 17)) (use 17)) (branch 3 (use 264) (use 17))) lo)) lo) lo) lo)⟩,
  ⟨(0,429),82,90,⟨13,2,16⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 hi (use 152)) (use 152)) (use 280)) (use 280)) (use 280)) lo)) lo) lo) lo)⟩,
  ⟨(0,457),82,90,⟨13,12,12⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 hi (use 88)) (use 88)) (use 88)) (branch 1 (use 49) (use 88))) (branch 3 (use 120) (branch 1 (use 49) (use 120)))) lo)) lo) lo) lo)⟩,
  ⟨(0,485),82,90,⟨1,0,22⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 hi (use 17)) (use 17)) (use 200)) (use 200)) (use 264)) lo)) lo) lo) lo)⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem coverBatch3_ok : coverBatch3.all Entry.valid := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def coverBatch4 : List Entry := [
  ⟨(0,497),82,90,⟨3,2,22⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 hi (use 17)) (use 17)) (use 200)) (use 200)) (use 264)) lo)) lo) lo) lo)⟩,
  ⟨(0,502),82,90,⟨18,3,13⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 hi (use 152)) (use 88)) (use 88)) (use 88)) (use 152)) lo)) lo) lo) lo)⟩,
  ⟨(0,541),82,90,⟨19,6,12⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 hi (use 152)) (use 88)) (use 88)) (use 88)) (use 152)) lo)) lo) lo) lo)⟩,
  ⟨(0,565),82,91,⟨9,0,22⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 (branch 4 hi (use 17)) (use 17)) (use 17)) (use 17)) (use 17)) (branch 3 (use 264) (use 17))) lo)) lo) lo) lo)⟩,
  ⟨(0,574),82,91,⟨18,5,15⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 (branch 4 hi (use 152)) (use 152)) (use 88)) (use 88)) (use 88)) (use 152)) lo)) lo) lo) lo)⟩,
  ⟨(0,577),82,91,⟨1,0,24⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 (branch 4 hi (use 17)) (use 17)) (use 17)) (use 200)) (use 200)) (use 264)) lo)) lo) lo) lo)⟩,
  ⟨(0,606),71,80,⟨14,11,17⟩,(branch 0 (branch 2 (branch 4 (branch 0 (branch 4 (branch 4 (use 10) (use 241)) (use 305)) (branch 1 (branch 4 (branch 4 hi (use 120)) (branch 3 (branch 4 (use 128) (use 120)) (use 120))) (use 305))) lo) lo) lo)⟩,
  ⟨(0,617),82,91,⟨5,4,24⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 (branch 4 hi (use 17)) (use 17)) (use 17)) (use 17)) (use 17)) (branch 3 (use 264) (use 17))) lo)) lo) lo) lo)⟩,
  ⟨(0,618),82,91,⟨8,5,23⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 (branch 4 hi (use 17)) (use 17)) (use 17)) (use 17)) (use 17)) (branch 3 (use 264) (use 17))) lo)) lo) lo) lo)⟩,
  ⟨(0,669),76,85,⟨13,10,20⟩,(branch 0 (branch 2 (branch 4 (branch 0 (branch 4 lo (use 305)) (branch 1 (branch 4 (branch 4 (branch 4 hi (use 88)) (use 120)) (branch 3 (branch 4 (use 128) (use 120)) (use 120))) (use 305))) lo) lo) lo)⟩,
  ⟨(0,694),82,91,⟨18,3,19⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 (branch 4 hi (use 88)) (use 152)) (use 152)) (use 280)) (use 280)) (use 280)) lo)) lo) lo) lo)⟩,
  ⟨(0,718),76,85,⟨14,9,21⟩,(branch 0 (branch 2 (branch 4 (branch 0 (branch 4 lo (use 305)) (branch 1 (branch 4 (branch 4 (branch 4 hi (use 88)) (use 120)) (branch 3 (branch 4 (use 128) (use 120)) (use 120))) (use 305))) lo) lo) lo)⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem coverBatch4_ok : coverBatch4.all Entry.valid := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def coverBatch5 : List Entry := [
  ⟨(0,753),76,85,⟨13,10,22⟩,(branch 0 (branch 2 (branch 4 (branch 0 (branch 4 lo (use 305)) (branch 1 (branch 4 (branch 4 (branch 4 hi (use 88)) (use 120)) (branch 3 (branch 4 (use 128) (use 120)) (use 120))) (use 305))) lo) lo) lo)⟩,
  ⟨(0,793),82,91,⟨3,0,28⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 (branch 4 hi (use 17)) (use 17)) (use 17)) (use 200)) (use 200)) (use 264)) lo)) lo) lo) lo)⟩,
  ⟨(0,813),82,91,⟨5,2,28⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 (branch 4 hi (use 17)) (use 17)) (use 17)) (use 200)) (use 209)) (branch 3 (use 264) (use 209))) lo)) lo) lo) lo)⟩,
  ⟨(0,865),82,91,⟨9,0,28⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 (branch 4 hi (use 17)) (use 17)) (use 17)) (use 17)) (use 17)) (branch 3 (use 264) (use 17))) lo)) lo) lo) lo)⟩,
  ⟨(0,877),71,81,⟨21,6,20⟩,(branch 0 (branch 2 (branch 4 (branch 0 (branch 4 (use 17) (branch 1 (branch 4 (use 177) (use 17)) (use 17))) (branch 1 (branch 4 (branch 4 hi (branch 1 (use 49) hi)) (branch 3 (use 152) (use 120))) (branch 5 (use 17) (branch 1 (use 177) (use 17))))) lo) lo) lo)⟩,
  ⟨(0,878),71,81,⟨26,9,11⟩,(branch 0 (branch 2 (branch 4 (branch 0 (branch 4 (use 138) (branch 1 (branch 4 (use 177) (use 49)) (use 49))) (branch 1 (branch 4 (branch 4 hi (use 88)) (use 144)) (branch 5 (use 49) (branch 1 (use 144) (use 49))))) lo) lo) lo)⟩,
  ⟨(0,910),71,81,⟨18,15,19⟩,(branch 0 (branch 2 (branch 4 (branch 0 (branch 4 (branch 4 (use 10) (use 241)) (use 305)) (branch 1 (branch 4 (branch 4 hi (use 120)) (branch 3 (branch 4 (use 128) (use 120)) (use 120))) (use 305))) lo) lo) lo)⟩,
  ⟨(0,942),82,92,⟨10,1,29⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 (branch 4 (branch 4 hi (use 17)) (use 17)) (use 17)) (use 17)) (use 17)) (use 17)) (branch 3 (use 264) (use 17))) lo)) lo) lo) lo)⟩,
  ⟨(0,997),76,86,⟨15,14,24⟩,(branch 0 (branch 2 (branch 4 (branch 0 (branch 4 lo (use 305)) (branch 1 (branch 4 (branch 4 (branch 4 hi (use 88)) (use 120)) (branch 3 (branch 4 (use 128) (use 120)) (use 120))) (use 305))) lo) lo) lo)⟩,
  ⟨(0,1030),82,92,⟨18,9,25⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 (branch 4 (branch 4 hi (use 88)) (use 88)) (use 152)) (use 152)) (use 280)) (branch 1 (use 17) (use 280))) (branch 3 (use 264) (branch 1 (use 17) (use 264)))) lo)) lo) lo) lo)⟩,
  ⟨(0,1037),82,92,⟨3,2,32⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 (branch 4 (branch 4 hi (use 17)) (use 17)) (use 17)) (use 17)) (use 200)) (use 200)) (use 264)) lo)) lo) lo) lo)⟩,
  ⟨(0,1038),82,92,⟨22,5,23⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 (branch 4 (branch 4 hi (use 88)) (use 88)) (use 152)) (use 152)) (use 280)) (use 280)) (use 280)) lo)) lo) lo) lo)⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem coverBatch5_ok : coverBatch5.all Entry.valid := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def coverBatch6 : List Entry := [
  ⟨(0,1073),71,81,⟨29,6,14⟩,(branch 0 (branch 2 (branch 4 (branch 0 (branch 4 (use 138) (branch 1 (branch 4 (use 144) (use 113)) (use 113))) (branch 1 (branch 4 (branch 4 hi (use 152)) (use 152)) (branch 5 (use 49) (branch 1 (use 144) (use 49))))) lo) lo) lo)⟩,
  ⟨(0,1129),71,81,⟨29,12,12⟩,(branch 0 (branch 2 (branch 4 (branch 0 (branch 4 (use 49) (branch 1 (branch 4 (use 120) (use 49)) (use 49))) (branch 1 (branch 4 (branch 4 hi (use 144)) (use 144)) (branch 5 (use 49) (branch 1 (use 88) (use 49))))) lo) lo) lo)⟩,
  ⟨(0,1178),82,92,⟨8,5,33⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 (branch 4 (branch 4 hi (use 17)) (use 17)) (use 17)) (use 17)) (use 17)) (use 17)) (branch 3 (use 264) (use 17))) lo)) lo) lo) lo)⟩,
  ⟨(0,1198),71,81,⟨30,3,17⟩,(branch 0 (branch 2 (branch 4 (branch 0 (branch 4 (use 138) (branch 1 (branch 4 (use 144) (use 113)) (use 113))) (branch 1 (branch 4 (branch 4 hi (use 152)) (use 152)) (branch 5 (use 49) (branch 1 (use 144) (use 81))))) lo) lo) lo)⟩,
  ⟨(0,1213),76,86,⟨21,14,24⟩,(branch 0 (branch 2 (branch 4 (branch 0 (branch 4 lo (use 305)) (branch 1 (branch 4 (branch 4 (branch 4 hi (use 88)) (use 120)) (branch 3 (branch 4 (use 128) (use 120)) (use 120))) (use 305))) lo) lo) lo)⟩,
  ⟨(0,1297),82,92,⟨1,0,36⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 (branch 4 (branch 4 hi (use 17)) (use 17)) (use 17)) (use 17)) (use 200)) (use 200)) (use 264)) lo)) lo) lo) lo)⟩,
  ⟨(0,1334),76,86,⟨18,13,29⟩,(branch 0 (branch 2 (branch 4 (branch 0 (branch 4 lo (use 305)) (branch 1 (branch 4 (branch 4 (branch 4 hi (use 88)) (use 120)) (branch 3 (branch 4 (use 128) (use 120)) (use 120))) (use 305))) lo) lo) lo)⟩,
  ⟨(0,1417),75,86,⟨21,20,24⟩,(branch 0 (branch 2 (branch 4 (branch 0 (branch 4 (branch 4 (use 10) (use 241)) (use 305)) (branch 1 (branch 4 (branch 4 (branch 4 hi (use 88)) (use 120)) (branch 3 (branch 4 (use 128) (use 120)) (use 120))) (use 305))) lo) lo) lo)⟩,
  ⟨(0,1453),82,93,⟨3,0,38⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 (branch 4 (branch 4 hi (use 17)) (use 17)) (use 17)) (use 17)) (use 200)) (use 200)) (use 264)) lo)) lo) lo) lo)⟩,
  ⟨(0,1457),76,87,⟨19,14,30⟩,(branch 0 (branch 2 (branch 4 (branch 0 (branch 4 lo (use 305)) (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 hi (use 88)) (use 88)) (use 120)) (branch 3 (branch 4 (use 128) (use 120)) (use 120))) (use 305))) lo) lo) lo)⟩,
  ⟨(0,1497),76,87,⟨25,14,26⟩,(branch 0 (branch 2 (branch 4 (branch 0 (branch 4 lo (use 305)) (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 hi (use 88)) (use 88)) (use 120)) (branch 3 (branch 4 (use 128) (use 120)) (use 120))) (use 305))) lo) lo) lo)⟩,
  ⟨(0,1537),76,87,⟨21,14,30⟩,(branch 0 (branch 2 (branch 4 (branch 0 (branch 4 lo (use 305)) (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 hi (use 88)) (use 88)) (use 120)) (branch 3 (branch 4 (use 128) (use 120)) (use 120))) (use 305))) lo) lo) lo)⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem coverBatch6_ok : coverBatch6.all Entry.valid := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def coverBatch7 : List Entry := [
  ⟨(0,1549),75,86,⟨21,18,28⟩,(branch 0 (branch 2 (branch 4 (branch 0 (branch 4 (branch 4 (use 10) (use 241)) (use 305)) (branch 1 (branch 4 (branch 4 (branch 4 hi (use 88)) (use 120)) (branch 3 (branch 4 (use 128) (use 120)) (use 120))) (use 305))) lo) lo) lo)⟩,
  ⟨(0,1653),75,86,⟨31,4,26⟩,(branch 0 (branch 2 (branch 4 (branch 0 (branch 4 (use 17) (branch 1 (branch 4 (use 177) (use 17)) (use 17))) (branch 1 (branch 4 (branch 4 (branch 4 hi (use 88)) (use 88)) (use 152)) (branch 5 (use 17) (branch 1 (use 177) (use 17))))) lo) lo) lo)⟩,
  ⟨(0,1717),82,93,⟨9,6,40⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 (branch 4 (branch 4 hi (use 17)) (use 17)) (use 17)) (use 17)) (use 17)) (use 17)) (branch 3 (use 264) (use 17))) lo)) lo) lo) lo)⟩,
  ⟨(0,1729),82,93,⟨33,8,24⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 (branch 4 (branch 4 hi (use 152)) (use 152)) (use 152)) (use 88)) (use 88)) (use 88)) (use 152)) lo)) lo) lo) lo)⟩,
  ⟨(0,1870),82,93,⟨18,5,39⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 (branch 4 (branch 4 hi (use 17)) (use 17)) (use 17)) (use 17)) (use 17)) (use 17)) (branch 3 (use 264) (use 17))) lo)) lo) lo) lo)⟩,
  ⟨(0,1885),76,87,⟨27,16,30⟩,(branch 0 (branch 2 (branch 4 (branch 0 (branch 4 lo (use 305)) (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 hi (use 88)) (use 88)) (use 120)) (branch 3 (branch 4 (use 128) (use 120)) (use 120))) (use 305))) lo) lo) lo)⟩,
  ⟨(0,2002),82,94,⟨36,9,25⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 (branch 4 (branch 4 hi (use 152)) (use 152)) (use 152)) (use 88)) (use 88)) (use 88)) (use 152)) lo)) lo) lo) lo)⟩,
  ⟨(0,2077),76,88,⟨27,18,32⟩,(branch 0 (branch 2 (branch 4 (branch 0 (branch 4 lo (use 305)) (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 hi (use 88)) (use 88)) (use 120)) (branch 3 (branch 4 (use 128) (use 120)) (use 120))) (use 305))) lo) lo) lo)⟩,
  ⟨(0,2293),71,83,⟨41,6,24⟩,(branch 0 (branch 2 (branch 4 (branch 0 (branch 4 (use 17) (branch 1 (branch 4 (use 177) (use 113)) (use 49))) (branch 1 (branch 4 (branch 4 (branch 4 hi (use 88)) (use 88)) (use 152)) (branch 5 (use 49) (branch 1 (use 144) (use 49))))) lo) lo) lo)⟩,
  ⟨(0,2418),82,94,⟨4,1,49⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 (branch 4 (branch 4 hi (use 17)) (use 17)) (use 17)) (use 17)) (use 200)) (use 200)) (use 264)) lo)) lo) lo) lo)⟩,
  ⟨(0,2437),82,94,⟨23,12,42⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 (branch 4 (branch 4 hi (use 24)) (use 24)) (use 280)) (use 17)) (use 17)) (use 17)) (branch 3 (use 264) (use 17))) lo)) lo) lo) lo)⟩,
  ⟨(0,2542),71,83,⟨42,7,27⟩,(branch 0 (branch 2 (branch 4 (branch 0 (branch 4 (use 17) (branch 1 (branch 4 (use 177) (use 49)) (use 49))) (branch 1 (branch 4 (branch 4 (branch 4 hi (use 88)) (use 88)) (use 152)) (branch 5 (use 49) (branch 1 (use 144) (use 49))))) lo) lo) lo)⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem coverBatch7_ok : coverBatch7.all Entry.valid := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def coverBatch8 : List Entry := [
  ⟨(0,2605),71,83,⟨45,16,18⟩,(branch 0 (branch 2 (branch 4 (branch 0 (branch 4 (use 202) (branch 1 (branch 4 (use 177) (use 49)) (use 49))) (branch 1 (branch 4 (branch 4 (branch 4 hi (use 144)) (use 144)) (use 144)) (branch 5 (use 49) (branch 1 (branch 4 (use 177) (use 88)) (use 49))))) lo) lo) lo)⟩,
  ⟨(0,2657),76,88,⟨27,22,38⟩,(branch 0 (branch 2 (branch 4 (branch 0 (branch 4 lo (use 305)) (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 hi (use 88)) (use 88)) (use 120)) (branch 3 (branch 4 (use 128) (use 120)) (use 120))) (use 305))) lo) lo) lo)⟩,
  ⟨(0,3385),71,84,⟨45,8,36⟩,(branch 0 (branch 2 (branch 4 (branch 0 (branch 4 (use 17) (branch 1 (branch 4 (use 177) (use 17)) (use 17))) (branch 1 (branch 4 (branch 4 (branch 4 hi (use 88)) (use 88)) (use 152)) (branch 5 (use 17) (branch 1 (use 177) (use 17))))) lo) lo) lo)⟩,
  ⟨(0,3658),71,84,⟨36,29,39⟩,(branch 0 (branch 2 (branch 4 (branch 0 (branch 4 (branch 4 (use 10) (use 241)) (use 305)) (branch 1 (branch 4 (branch 4 (branch 4 hi (use 88)) (use 120)) (branch 3 (branch 4 (use 128) (use 120)) (use 120))) (use 305))) lo) lo) lo)⟩,
  ⟨(0,4349),71,85,⟨37,26,48⟩,(branch 0 (branch 2 (branch 4 (branch 0 (branch 4 (branch 4 (use 10) (branch 3 lo (use 10))) (use 305)) (branch 1 (branch 4 (branch 4 (branch 4 hi (use 88)) (use 120)) (branch 3 (branch 4 (use 128) (use 120)) (use 120))) (use 305))) lo) lo) lo)⟩,
  ⟨(0,4405),71,85,⟨57,16,30⟩,(branch 0 (branch 2 (branch 4 (branch 0 (branch 4 (use 17) (branch 1 (branch 4 (use 177) (use 49)) (use 49))) (branch 1 (branch 4 (branch 4 (branch 4 hi (use 88)) (use 88)) (use 152)) (branch 5 (use 49) (branch 1 (use 144) (use 49))))) lo) lo) lo)⟩,
  ⟨(0,4678),71,85,⟨54,9,41⟩,(branch 0 (branch 2 (branch 4 (branch 0 (branch 4 (use 17) (branch 1 (branch 4 (use 177) (use 49)) (use 49))) (branch 1 (branch 4 (branch 4 (branch 4 hi (use 88)) (use 88)) (use 152)) (branch 5 (use 24) (branch 1 (use 177) (use 49))))) lo) lo) lo)⟩,
  ⟨(0,4953),71,85,⟨35,32,52⟩,(branch 0 (branch 2 (branch 4 (branch 0 (branch 4 (branch 4 (use 10) (use 241)) (use 305)) (branch 1 (branch 4 (branch 4 (branch 4 hi (use 88)) (use 120)) (branch 3 (branch 4 (use 128) (use 120)) (use 120))) (use 305))) lo) lo) lo)⟩,
  ⟨(0,5317),71,86,⟨39,36,50⟩,(branch 0 (branch 2 (branch 4 (branch 0 (branch 4 (branch 4 (use 10) (use 241)) (use 305)) (branch 1 (branch 4 (branch 4 (branch 4 hi (use 88)) (use 120)) (branch 3 (branch 4 (use 128) (use 120)) (use 120))) (use 305))) lo) lo) lo)⟩,
  ⟨(0,5538),71,86,⟨52,25,47⟩,(branch 0 (branch 2 (branch 4 (branch 0 (branch 4 (use 17) (branch 1 (branch 4 (use 128) (use 17)) (use 17))) (branch 1 (branch 4 (branch 4 (branch 4 hi (use 88)) (branch 1 (use 49) (use 88))) (branch 3 (branch 4 (use 128) (use 88)) (use 120))) (branch 5 (use 17) (branch 1 (branch 4 (use 128) (use 17)) (use 17))))) lo) lo) lo)⟩,
  ⟨(0,5713),71,86,⟨33,32,60⟩,(branch 0 (branch 2 (branch 4 (branch 0 (branch 4 (branch 4 (use 10) (branch 3 lo (use 10))) (use 305)) (branch 1 (branch 4 (branch 4 (branch 4 hi (use 88)) (use 120)) (branch 3 (branch 4 (use 128) (use 120)) (use 120))) (use 305))) lo) lo) lo)⟩,
  ⟨(0,6490),71,86,⟨36,35,63⟩,(branch 0 (branch 2 (branch 4 (branch 0 (branch 4 (branch 4 (use 10) (branch 3 lo (use 10))) (use 305)) (branch 1 (branch 4 (branch 4 (branch 4 hi (use 88)) (use 120)) (branch 3 (branch 4 (use 128) (use 120)) (use 120))) (use 305))) lo) lo) lo)⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem coverBatch8_ok : coverBatch8.all Entry.valid := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def coverBatch9 : List Entry := [
  ⟨(0,7386),71,87,⟨44,31,67⟩,(branch 0 (branch 2 (branch 4 (branch 0 (branch 4 (branch 4 (use 10) (branch 3 lo (use 10))) (use 305)) (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 hi (use 88)) (use 88)) (use 120)) (branch 3 (branch 4 (use 128) (use 120)) (use 120))) (use 305))) lo) lo) lo)⟩,
  ⟨(0,7534),71,87,⟨54,37,57⟩,(branch 0 (branch 2 (branch 4 (branch 0 (branch 4 (branch 4 (use 10) (use 241)) (use 305)) (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 hi (use 88)) (use 88)) (use 120)) (branch 3 (branch 4 (use 128) (use 120)) (use 120))) (use 305))) lo) lo) lo)⟩,
  ⟨(0,12721),71,89,⟨61,54,78⟩,(branch 0 (branch 2 (branch 4 (branch 0 (branch 4 (branch 4 (use 10) (use 241)) (use 305)) (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 hi (use 88)) (use 88)) (use 120)) (branch 3 (branch 4 (use 128) (use 120)) (use 120))) (use 305))) lo) lo) lo)⟩,
  ⟨(0,13513),71,89,⟨99,24,56⟩,(branch 0 (branch 2 (branch 4 (branch 0 (branch 4 (use 17) (branch 1 (branch 4 (use 177) (use 49)) (use 49))) (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 hi (use 88)) (use 88)) (use 88)) (use 152)) (branch 5 (use 49) (branch 1 (use 144) (use 49))))) lo) lo) lo)⟩,
  ⟨(0,14617),71,90,⟨75,44,84⟩,(branch 0 (branch 2 (branch 4 (branch 0 (branch 4 (branch 4 (use 10) (branch 3 lo (use 10))) (use 305)) (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 hi (use 88)) (use 88)) (use 88)) (use 120)) (branch 3 (branch 4 (use 128) (use 120)) (use 120))) (use 305))) lo) lo) lo)⟩,
  ⟨(1,1),79,81,⟨1,0,0⟩,(branch 0 (branch 2 (branch 4 (branch 0 (branch 4 lo (branch 1 lo lo)) (branch 1 (branch 4 (branch 4 hi (use 74)) (use 74)) (branch 5 (branch 2 (use 74) (branch 1 (branch 4 lo (use 10)) (use 74))) (branch 1 (branch 4 (branch 4 (branch 4 (branch 4 lo (branch 5 (branch 2 lo (branch 1 (branch 0 lo (branch 1 (branch 2 (branch 4 (branch 2 (branch 4 (use 74) (branch 3 lo (use 74))) (branch 1 lo (branch 3 (use 74) lo))) (branch 1 (branch 4 (use 74) (branch 3 lo (use 74))) (branch 1 lo (branch 3 (use 74) lo)))) lo) lo)) lo)) (use 74))) (branch 1 (branch 4 lo (branch 3 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (use 74) lo) lo) lo) lo)) lo) lo)) (branch 1 (use 74) (branch 3 lo (branch 1 (branch 4 (branch 2 (branch 2 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 (use 74) lo) lo) lo) lo) lo) lo) lo) lo) lo))))) (branch 3 (use 74) (branch 1 (branch 4 lo (branch 3 (branch 4 (branch 2 (branch 2 (branch 4 (use 74) lo) lo) lo) lo) lo)) (use 74)))) (branch 5 (branch 2 (branch 4 lo (branch 3 (branch 3 (branch 2 lo (branch 1 (branch 4 (use 74) lo) lo)) (branch 1 lo (branch 1 (branch 4 (use 74) lo) lo))) lo)) (branch 1 (branch 0 (branch 4 lo (branch 3 (use 74) lo)) (branch 3 (branch 4 (use 74) (branch 1 lo (use 74))) (branch 3 (use 74) (branch 1 lo (use 74))))) (branch 3 lo (branch 1 (branch 5 (use 74) (branch 3 lo (use 74))) lo)))) (use 74))) (branch 1 (branch 4 lo (branch 3 (branch 4 (branch 0 lo (branch 1 (use 74) lo)) lo) lo)) (branch 1 (use 74) (branch 3 lo (branch 1 (branch 4 (branch 2 (branch 2 (branch 4 (use 74) lo) lo) lo) lo) lo)))))))) lo) lo) lo)⟩,
  ⟨(1,2),84,86,⟨0,1,1⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 hi (use 93)) (branch 1 (use 0) (use 93))) (branch 3 (branch 4 (branch 2 (use 76) (branch 3 lo (use 76))) (branch 3 (use 0) (branch 3 (use 76) (use 0)))) (branch 1 (use 0) (branch 3 (branch 4 (use 93) (use 0)) (use 0))))) lo)) lo) lo) lo)⟩,
  ⟨(1,6),95,98,⟨2,1,1⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 (branch 4 (branch 4 (branch 2 (branch 2 (branch 4 (branch 2 (branch 4 (branch 4 (branch 4 (branch 4 (branch 2 hi (use 80)) (use 80)) (use 80)) (use 80)) (use 80)) (use 80)) (use 80)) (use 80)) (use 80)) (use 112)) (use 112)) (branch 1 lo (use 112))) lo) lo) lo) lo) lo)) lo) lo) lo)⟩,
  ⟨(1,10),95,98,⟨0,1,3⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 (branch 4 (branch 4 (branch 2 (branch 2 (branch 4 (branch 2 (branch 4 (branch 4 (branch 4 (branch 4 (branch 2 hi (use 64)) (use 64)) (use 64)) (use 64)) (use 64)) (use 64)) (use 64)) (use 64)) (use 64)) (use 64)) (use 64)) (branch 1 lo (use 64))) lo) lo) lo) lo) lo)) lo) lo) lo)⟩,
  ⟨(1,13),94,98,⟨3,0,2⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 (branch 4 (branch 4 (branch 2 (branch 2 (branch 4 (branch 2 (branch 4 (branch 4 (branch 4 (branch 4 (branch 2 hi (use 80)) (use 80)) (use 80)) (use 80)) (use 80)) (use 80)) (use 80)) (use 80)) (use 80)) (use 80)) (branch 5 (branch 2 (use 80) (branch 1 (branch 0 (use 16) (branch 1 (branch 2 (branch 4 lo (use 16)) (use 16)) (use 16))) (use 16))) (branch 1 (use 16) (branch 1 (branch 0 (use 16) (branch 1 (branch 2 (branch 5 lo (branch 3 (use 16) lo)) (use 16)) (use 16))) (use 16))))) (branch 1 (branch 4 (branch 2 (branch 2 (use 336) (branch 3 lo (use 336))) (branch 3 lo (branch 3 (use 80) lo))) (branch 3 lo (branch 3 (branch 4 (use 80) (branch 1 lo (use 80))) (branch 3 (use 80) (branch 1 lo (use 80)))))) (branch 1 (branch 4 (use 16) (branch 1 lo (use 16))) (branch 3 (use 80) (branch 1 lo (use 16)))))) (branch 3 lo (branch 1 lo lo))) lo) lo) lo) lo)) lo) lo) lo)⟩,
  ⟨(1,21),82,86,⟨1,2,4⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 hi (use 81)) (use 113)) (branch 3 (branch 4 (branch 2 (branch 2 (use 184) (use 44)) (use 252)) (branch 3 (branch 4 (use 12) (use 145)) (use 252))) (use 113))) lo)) lo) lo) lo)⟩,
  ⟨(1,22),90,94,⟨2,3,3⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 (branch 4 (branch 4 hi (use 12)) (use 12)) (use 12)) (use 12)) (use 12)) (use 60)) lo) lo)) lo) lo) lo)⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem coverBatch9_ok : coverBatch9.all Entry.valid := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def coverBatch10 : List Entry := [
  ⟨(1,26),93,97,⟨0,1,5⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 (branch 4 (branch 4 (branch 2 (branch 2 (branch 4 (branch 2 (branch 4 hi (use 64)) (use 64)) (use 64)) (use 64)) (use 64)) (use 64)) (use 64)) (branch 1 (branch 4 (branch 2 (branch 2 (branch 2 (branch 0 (use 320) (branch 5 lo (branch 1 (use 64) lo))) (use 320)) (use 320)) (use 64)) (use 64)) (use 64))) (branch 3 lo (use 145))) lo) lo) lo) lo)) lo) lo) lo)⟩,
  ⟨(1,33),82,86,⟨1,4,4⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 hi (branch 5 (use 17) (use 44))) (branch 1 (use 113) (branch 1 (use 44) (use 17)))) (branch 3 (branch 4 (branch 2 (branch 2 (branch 5 lo (branch 3 (branch 4 (branch 4 (branch 2 (branch 2 (branch 0 (use 93) (branch 1 (branch 4 (use 76) (use 93)) (use 93))) (use 93)) (use 93)) (use 93)) (use 93)) (use 93))) (use 0)) (use 0)) (branch 3 (use 17) (use 0))) (branch 1 (use 113) (branch 3 (use 0) (use 17))))) lo)) lo) lo) lo)⟩,
  ⟨(1,34),90,94,⟨4,3,3⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 (branch 4 (branch 4 hi (use 48)) (use 48)) (use 48)) (use 48)) (branch 5 (use 140) (branch 1 (use 16) (use 176)))) (branch 1 lo (branch 1 (use 28) lo))) lo) lo)) lo) lo) lo)⟩,
  ⟨(1,38),90,94,⟨2,3,5⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 (branch 4 (branch 4 hi (use 0)) (use 192)) (branch 1 (use 288) (use 192))) (branch 3 (use 81) (branch 1 (use 12) (use 81)))) (use 12)) (branch 1 lo (use 12))) lo) lo)) lo) lo) lo)⟩,
  ⟨(1,41),90,95,⟨3,4,4⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 (branch 4 (branch 4 (branch 2 (branch 2 (branch 4 hi (use 12)) (use 12)) (use 12)) (use 12)) (use 12)) (use 12)) (use 12)) (use 12)) (use 60)) lo) lo)) lo) lo) lo)⟩,
  ⟨(1,46),90,95,⟨6,1,3⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 (branch 4 (branch 4 (branch 2 (branch 2 (branch 4 hi (use 80)) (use 80)) (use 80)) (use 80)) (use 80)) (use 80)) (use 80)) (branch 5 (use 268) (branch 1 (use 376) (use 220)))) (branch 1 lo (branch 1 (branch 4 (use 376) lo) lo))) lo) lo)) lo) lo) lo)⟩,
  ⟨(1,53),82,87,⟨1,4,6⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 hi (use 81)) (use 81)) (use 113)) (branch 3 (branch 4 (branch 2 (branch 2 (use 176) (use 236)) (use 252)) (branch 3 (use 76) (use 252))) (use 113))) lo)) lo) lo) lo)⟩,
  ⟨(1,57),90,95,⟨5,4,4⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 (branch 4 (branch 4 (branch 2 (branch 2 (branch 4 hi (use 48)) (use 48)) (use 48)) (use 48)) (use 48)) (use 48)) (use 48)) (branch 5 (use 140) (branch 1 (use 16) (use 176)))) (branch 1 lo (branch 1 (use 28) lo))) lo) lo)) lo) lo) lo)⟩,
  ⟨(1,58),82,87,⟨0,3,7⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 hi (branch 3 (use 0) hi)) (branch 5 (branch 2 (use 0) (use 29)) (branch 1 hi (use 29)))) (branch 1 (branch 4 (use 128) (branch 3 (branch 4 (branch 4 (use 29) (use 128)) (use 128)) (use 128))) (branch 1 (branch 4 (use 145) (use 29)) (branch 3 (use 0) (use 29))))) (branch 3 (branch 4 (branch 2 (branch 2 (use 145) (branch 5 lo (use 281))) (branch 3 (use 29) (branch 1 (branch 4 (use 145) (use 29)) (use 29)))) (branch 3 (use 29) (branch 3 (branch 4 (use 145) (use 29)) (use 29)))) (branch 1 (branch 4 (use 128) (branch 3 (branch 4 (use 76) (use 128)) (use 128))) (branch 3 (use 145) (use 29))))) lo)) lo) lo) lo)⟩,
  ⟨(1,62),82,87,⟨2,3,7⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 hi (use 81)) (use 81)) (use 113)) (branch 3 (branch 4 (branch 2 (branch 2 (use 184) (use 252)) (use 252)) (branch 3 (branch 4 (use 12) (use 145)) (use 252))) (use 113))) lo)) lo) lo) lo)⟩,
  ⟨(1,69),93,98,⟨1,2,8⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 (branch 4 (branch 4 (branch 2 (branch 2 (branch 4 (branch 2 (branch 4 (branch 4 (branch 4 (branch 4 (branch 2 hi (use 64)) (use 64)) (use 64)) (use 64)) (use 64)) (use 64)) (use 64)) (use 64)) (use 64)) (use 64)) (use 64)) (branch 1 (branch 4 (use 160) (use 81)) (use 64))) (branch 3 lo (branch 1 lo lo))) lo) lo) lo) lo)) lo) lo) lo)⟩,
  ⟨(1,70),71,76,⟨6,3,5⟩,(branch 0 (branch 2 (branch 4 (branch 0 (branch 4 (branch 4 (use 93) (branch 3 lo (use 93))) (branch 1 (branch 4 (branch 4 (use 81) (use 81)) (branch 1 (use 369) (use 81))) (branch 3 (use 157) (use 294)))) (branch 1 (branch 4 (branch 4 hi (branch 1 (branch 4 (branch 2 (branch 5 (use 337) (branch 3 hi (use 337))) hi) hi) hi)) (branch 3 (branch 4 (branch 2 (branch 2 (branch 5 (use 81) (branch 3 hi (branch 1 (branch 4 (branch 2 (branch 0 hi (branch 3 (use 81) hi)) hi) hi) hi))) hi) hi) hi) (branch 1 (branch 4 (use 337) hi) hi))) (branch 5 (branch 2 (branch 4 (use 285) (branch 3 (use 132) (use 285))) (use 294)) (branch 1 (branch 4 (use 81) (branch 5 (use 208) (branch 1 (use 28) (use 208)))) (branch 1 (use 208) (branch 1 (use 184) (use 208))))))) lo) lo) lo)⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem coverBatch10_ok : coverBatch10.all Entry.valid := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def coverBatch11 : List Entry := [
  ⟨(1,78),82,87,⟨2,5,7⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 hi (branch 3 (use 17) hi)) (branch 5 (use 17) (use 44))) (branch 1 (use 81) (branch 1 (branch 4 (use 304) (use 76)) (use 29)))) (branch 3 (branch 4 (branch 2 (branch 2 (use 184) (use 236)) (use 252)) (branch 3 (use 76) (use 252))) (branch 1 (use 113) (branch 3 (use 252) (use 76))))) lo)) lo) lo) lo)⟩,
  ⟨(1,82),93,98,⟨0,1,9⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 (branch 4 (branch 4 (branch 2 (branch 2 (branch 4 (branch 2 (branch 4 (branch 4 (branch 4 (branch 4 (branch 2 hi (use 64)) (use 64)) (use 64)) (use 64)) (use 64)) (use 64)) (use 64)) (use 64)) (use 64)) (use 64)) (use 64)) (branch 1 (branch 4 (branch 2 (branch 2 (branch 2 (branch 0 (use 320) (branch 5 lo (branch 1 (use 64) lo))) (use 320)) (use 320)) (use 64)) (use 64)) (use 64))) (branch 3 lo (use 153))) lo) lo) lo) lo)) lo) lo) lo)⟩,
  ⟨(1,85),82,87,⟨9,0,2⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 hi (branch 3 (branch 4 (branch 2 (branch 2 (branch 4 (use 80) hi) hi) hi) hi) hi)) (branch 5 (branch 2 (use 144) (branch 1 (branch 0 (use 336) (branch 1 (branch 4 (use 80) (branch 1 (branch 4 (branch 2 hi (use 80)) (use 80)) (use 80))) (branch 3 (use 80) (branch 1 (branch 4 (branch 4 (branch 4 hi (use 80)) (use 80)) (use 80)) (use 80))))) (use 336))) (branch 1 hi (branch 1 (branch 0 hi (branch 1 (branch 4 (use 80) (branch 1 hi (use 80))) (branch 3 (use 80) (branch 1 hi (use 80))))) hi)))) (use 80)) (branch 3 (branch 4 (branch 2 (branch 2 (branch 5 lo (branch 3 (use 132) (use 66))) (use 132)) (use 132)) (branch 3 (branch 4 (use 268) (use 132)) (use 132))) (use 80))) lo)) lo) lo) lo)⟩,
  ⟨(1,97),90,96,⟨5,6,6⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 (branch 4 (branch 4 (branch 2 (branch 2 (branch 4 hi (use 12)) (use 12)) (use 12)) (use 12)) (use 12)) (use 12)) (use 12)) (use 12)) (use 60)) lo) lo)) lo) lo) lo)⟩,
  ⟨(1,102),82,88,⟨10,1,1⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 hi (branch 3 (branch 4 (branch 2 (branch 2 (branch 4 (use 80) hi) hi) hi) hi) hi)) (branch 5 (branch 2 (use 132) (branch 1 (branch 0 (use 132) (branch 1 (branch 4 (use 80) (use 132)) (use 132))) (use 132))) (branch 1 (use 132) (branch 1 (branch 0 (use 132) (branch 1 (branch 4 (use 80) (use 132)) (use 132))) (use 132))))) (use 80)) (branch 3 (use 74) (use 80))) lo)) lo) lo) lo)⟩,
  ⟨(1,114),84,90,⟨4,7,7⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 hi (use 12)) (use 12)) (use 12)) (use 60)) (branch 3 (branch 4 (branch 2 (branch 2 (branch 5 lo (branch 3 (branch 4 (use 0) lo) lo)) (branch 5 lo (branch 1 (branch 4 (use 0) (use 76)) (use 76)))) (use 60)) (use 60)) (use 60))) lo)) lo) lo) lo)⟩,
  ⟨(1,122),82,88,⟨4,5,9⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 hi (branch 3 (use 81) hi)) (use 12)) (branch 1 (use 81) (use 12))) (branch 3 (branch 4 (branch 2 (use 184) (use 60)) (branch 3 (use 113) (branch 3 (use 12) (use 113)))) (branch 1 (use 113) (branch 3 (use 252) (use 113))))) lo)) lo) lo) lo)⟩,
  ⟨(1,130),82,88,⟨0,7,9⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 hi (use 273)) (branch 5 (branch 2 (use 0) (use 29)) (branch 1 (use 273) (use 29)))) (branch 1 (branch 4 (use 0) (branch 3 (use 29) (use 0))) (branch 1 (branch 4 (use 273) (use 29)) (branch 3 (use 0) (use 29))))) (branch 3 (branch 4 (branch 2 (use 273) (branch 3 (use 221) (use 273))) (branch 3 (use 205) (branch 3 (use 273) (use 205)))) (branch 1 (use 205) (branch 3 (branch 4 (use 273) (use 29)) (use 29))))) lo)) lo) lo) lo)⟩,
  ⟨(1,133),67,73,⟨9,4,6⟩,(branch 0 (branch 2 (branch 4 (branch 0 (branch 4 (branch 4 (branch 3 lo (use 93)) (branch 3 (branch 4 (branch 2 (use 106) (use 145)) (use 145)) (use 145))) (branch 1 (branch 4 (use 81) (branch 1 (use 106) (use 81))) (branch 3 (use 157) (use 294)))) (branch 1 (branch 4 hi (branch 3 (branch 4 (branch 2 (branch 2 (branch 5 (use 81) (branch 3 hi (branch 1 (branch 4 (branch 2 (branch 0 hi (branch 3 (branch 4 (branch 4 (branch 2 (branch 2 (branch 4 (branch 2 (branch 4 (branch 2 (branch 0 hi (branch 1 (branch 4 (use 66) hi) hi)) hi) hi) hi) hi) hi) hi) hi) hi) hi)) hi) hi) hi))) hi) hi) hi) hi)) (branch 5 (branch 2 (branch 4 (branch 5 (branch 4 (use 132) (use 184)) hi) (use 208)) (use 208)) (branch 1 (branch 4 (use 81) (use 208)) (use 208))))) (branch 3 lo (branch 1 (branch 2 (branch 4 (use 354) lo) lo) lo))) (branch 5 (branch 2 (branch 2 (branch 4 (branch 4 (use 354) lo) lo) lo) lo) lo)) (branch 4 (branch 4 (branch 4 (branch 4 (branch 4 (branch 2 (branch 2 (branch 5 (use 354) (branch 3 lo (branch 1 (branch 4 (branch 2 (branch 0 lo (branch 3 (branch 4 (branch 4 (branch 2 (branch 2 (branch 4 (branch 2 (branch 4 (branch 2 (branch 0 lo (branch 1 (branch 4 (use 81) lo) lo)) lo) lo) lo) lo) lo) lo) lo) lo) lo)) lo) lo) lo))) lo) lo) lo) lo) lo) lo) lo))⟩,
  ⟨(1,134),90,96,⟨2,3,11⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 (branch 4 (branch 4 (branch 2 (branch 2 (branch 4 hi (use 81)) (use 81)) (use 81)) (use 81)) (use 81)) (use 81)) (use 113)) (use 113)) (use 369)) lo) lo)) lo) lo) lo)⟩,
  ⟨(1,137),82,88,⟨1,6,10⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 hi (use 288)) (branch 5 (use 17) (branch 1 (use 288) (use 44)))) (branch 1 (use 113) (branch 1 (branch 4 (use 288) (use 29)) (use 29)))) (branch 3 (branch 4 (branch 2 (branch 2 (use 288) (branch 5 lo (branch 1 (use 288) (use 76)))) (branch 3 (use 76) (branch 1 (branch 4 (use 288) (use 44)) (use 44)))) (branch 3 (use 76) (branch 3 (branch 4 (use 288) (use 44)) (use 0)))) (branch 1 (branch 4 (use 177) (use 29)) (branch 3 (use 288) (use 29))))) lo)) lo) lo) lo)⟩,
  ⟨(1,161),82,88,⟨5,6,10⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 hi (use 12)) (use 12)) (branch 1 (use 81) (use 12))) (branch 3 (branch 4 (use 184) (branch 3 (use 113) (use 184))) (branch 1 (use 113) (branch 3 (use 184) (use 113))))) lo)) lo) lo) lo)⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem coverBatch11_ok : coverBatch11.all Entry.valid := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def coverBatch12 : List Entry := [
  ⟨(1,177),90,96,⟨7,8,8⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 (branch 4 (branch 4 (branch 2 (branch 2 (branch 4 hi (use 12)) (use 12)) (use 12)) (use 12)) (use 12)) (use 12)) (use 12)) (use 12)) (branch 1 lo (use 60))) lo) lo)) lo) lo) lo)⟩,
  ⟨(1,178),90,96,⟨12,3,5⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 (branch 4 (branch 4 (branch 2 (branch 2 (branch 4 hi (use 80)) (use 80)) (use 80)) (use 80)) (use 80)) (use 80)) (use 80)) (branch 5 (use 140) (branch 1 (use 80) (use 132)))) (branch 1 lo (branch 1 (branch 4 (use 376) lo) lo))) lo) lo)) lo) lo) lo)⟩,
  ⟨(1,190),64,70,⟨10,3,9⟩,(branch 0 (branch 2 (branch 4 (branch 0 (branch 4 (branch 4 (use 93) (branch 3 (branch 4 (branch 2 (branch 4 (use 369) (use 93)) (use 93)) (use 93)) (use 93))) (branch 1 (branch 4 (branch 4 (use 81) (use 81)) (branch 1 (branch 4 (use 369) (use 145)) (use 166))) (branch 3 (branch 4 (branch 5 (use 157) (branch 3 (use 166) (branch 1 (branch 4 hi (use 166)) (use 166)))) (use 166)) (branch 1 (branch 4 (branch 2 (branch 4 (use 369) (use 145)) (use 145)) (use 145)) (use 166))))) (branch 1 hi (branch 5 (branch 2 hi (branch 1 (branch 4 (branch 2 (branch 4 (use 208) (use 132)) hi) hi) hi)) (branch 1 (branch 4 (use 81) (branch 5 (use 230) hi)) (branch 1 (branch 4 (use 369) (use 230)) (branch 1 hi (use 230))))))) (branch 3 lo (branch 1 (branch 2 (branch 4 (branch 4 (use 354) (use 145)) (branch 1 (branch 4 (use 106) (use 60)) (use 145))) lo) lo))) (branch 5 (branch 2 (branch 2 (branch 4 (branch 4 (use 354) (branch 5 (use 60) lo)) (branch 1 (branch 4 (use 106) (use 60)) (branch 1 lo (use 60)))) lo) lo) lo)) (branch 4 (branch 4 (branch 4 (branch 4 (branch 4 (branch 2 (branch 2 (branch 5 (use 98) (branch 3 lo (use 98))) lo) lo) lo) lo) lo) lo) lo))⟩,
  ⟨(1,201),82,89,⟨1,10,10⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 hi (use 93)) (use 93)) (branch 1 (use 49) (use 93))) (branch 3 (branch 4 (branch 2 (branch 2 (branch 5 lo (use 93)) (use 76)) (branch 3 (use 0) (use 76))) (branch 3 (use 17) (branch 3 (use 76) (use 0)))) (branch 1 (use 49) (branch 3 (branch 4 (use 93) (use 0)) (use 17))))) lo)) lo) lo) lo)⟩,
  ⟨(1,202),82,89,⟨0,9,11⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 hi (use 273)) (branch 5 (branch 2 (use 0) (use 29)) (use 93))) (branch 1 (branch 4 (use 0) (branch 3 (use 29) (use 0))) (branch 1 (branch 4 (use 273) (use 29)) (branch 3 (use 0) (use 29))))) (branch 3 (branch 4 (branch 2 (use 257) (branch 3 (use 221) (use 76))) (branch 3 (use 205) (branch 3 (use 76) (use 205)))) (branch 1 (use 205) (branch 3 (branch 4 (use 273) (use 29)) (use 29))))) lo)) lo) lo) lo)⟩,
  ⟨(1,213),90,97,⟨7,8,10⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 (branch 4 (branch 4 (branch 2 (branch 2 (branch 4 (branch 2 (branch 4 hi (use 12)) (use 12)) (use 12)) (use 12)) (use 12)) (use 12)) (use 12)) (use 12)) (use 12)) (use 12)) (branch 1 lo (use 192))) lo) lo)) lo) lo) lo)⟩,
  ⟨(1,218),82,89,⟨4,9,11⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 hi (branch 3 (use 17) hi)) (branch 5 (use 17) (use 12))) (branch 1 (use 17) (branch 1 (branch 4 (use 0) (use 76)) (use 17)))) (branch 3 (branch 4 (use 184) (branch 3 (use 76) (branch 3 (use 176) (use 76)))) (branch 1 (use 29) (branch 3 (use 0) (use 76))))) lo)) lo) lo) lo)⟩,
  ⟨(1,226),90,97,⟨8,9,9⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 (branch 4 (branch 4 (branch 2 (branch 2 (branch 4 (branch 2 (branch 4 hi (use 12)) (use 12)) (use 12)) (use 12)) (use 12)) (use 12)) (use 12)) (use 12)) (use 12)) (use 12)) (branch 1 lo (use 60))) lo) lo)) lo) lo) lo)⟩,
  ⟨(1,233),82,89,⟨5,8,12⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 hi (use 192)) (use 12)) (use 192)) (branch 3 (branch 4 (branch 2 (use 184) (use 60)) (branch 3 (use 76) (branch 3 (use 44) (use 76)))) (use 192))) lo)) lo) lo) lo)⟩,
  ⟨(1,238),82,89,⟨6,9,11⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 hi (use 12)) (use 12)) (use 192)) (branch 3 (branch 4 (use 184) (use 192)) (use 192))) lo)) lo) lo) lo)⟩,
  ⟨(1,253),82,89,⟨3,10,12⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 hi (branch 3 (use 17) hi)) (branch 5 (use 17) (use 44))) (branch 1 (use 113) (branch 1 (use 44) (use 17)))) (branch 3 (branch 4 (branch 2 (use 304) (use 252)) (branch 3 (use 76) (use 252))) (branch 1 (use 113) (branch 3 (use 252) (use 76))))) lo)) lo) lo) lo)⟩,
  ⟨(1,254),82,89,⟨2,9,13⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 hi (use 81)) (use 81)) (use 113)) (branch 3 (branch 4 (branch 2 (use 288) (use 252)) (branch 3 (use 76) (use 252))) (use 113))) lo)) lo) lo) lo)⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem coverBatch12_ok : coverBatch12.all Entry.valid := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def coverBatch13 : List Entry := [
  ⟨(1,266),90,97,⟨4,5,15⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 (branch 4 (branch 4 (branch 2 (branch 2 (branch 4 (branch 2 (branch 4 hi (use 0)) (use 0)) (use 160)) (use 81)) (use 81)) (use 81)) (use 81)) (use 81)) (use 81)) (use 113)) (use 113)) lo) lo)) lo) lo) lo)⟩,
  ⟨(1,273),90,97,⟨1,4,16⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 (branch 4 (branch 4 (branch 2 (branch 2 (branch 4 (branch 2 (branch 4 hi (use 64)) (use 64)) (use 64)) (use 64)) (use 64)) (use 64)) (use 64)) (use 160)) (use 160)) (branch 5 (use 177) (branch 1 (use 160) (use 44)))) (branch 1 lo (branch 1 (branch 4 (branch 4 (use 160) lo) lo) lo))) lo) lo)) lo) lo) lo)⟩,
  ⟨(1,274),82,89,⟨16,3,3⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 hi (use 80)) (use 80)) (use 80)) (branch 3 (branch 4 (branch 2 (branch 2 (branch 5 lo (branch 3 (use 132) (use 66))) (branch 5 lo (branch 1 (use 132) (use 66)))) (branch 3 (use 98) (branch 1 (use 112) (use 98)))) (branch 3 (use 106) (branch 3 (use 80) (use 106)))) (use 120))) lo)) lo) lo) lo)⟩,
  ⟨(1,310),82,89,⟨6,7,15⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 hi (use 81)) (use 12)) (use 12)) (branch 3 (branch 4 (branch 2 (branch 2 (use 184) (use 369)) (use 369)) (use 113)) (use 113))) lo)) lo) lo) lo)⟩,
  ⟨(1,330),90,97,⟨4,5,17⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 (branch 4 (branch 4 (branch 2 (branch 2 (branch 4 (branch 2 (branch 4 hi (use 0)) (use 0)) (use 160)) (use 81)) (use 81)) (use 81)) (use 81)) (use 81)) (use 113)) (use 113)) (use 113)) lo) lo)) lo) lo) lo)⟩,
  ⟨(1,345),82,89,⟨7,10,14⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 hi (use 12)) (use 12)) (use 192)) (branch 3 (branch 4 (use 184) (branch 3 (use 113) (use 60))) (branch 1 (use 113) (branch 3 (use 60) (use 113))))) lo)) lo) lo) lo)⟩,
  ⟨(1,346),90,97,⟨12,9,11⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 (branch 4 (branch 4 (branch 2 (branch 2 (branch 4 (branch 2 (branch 4 hi (use 48)) (use 48)) (use 48)) (use 48)) (use 48)) (use 48)) (use 48)) (use 48)) (use 204)) (branch 5 (use 140) (use 208))) (branch 1 lo (branch 1 (use 208) lo))) lo) lo)) lo) lo) lo)⟩,
  ⟨(1,357),82,89,⟨1,10,16⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 hi (use 288)) (branch 5 (branch 2 (use 0) (use 29)) (branch 1 (use 288) (use 29)))) (branch 1 (branch 4 (use 49) (branch 3 (use 29) (use 49))) (branch 1 (branch 4 (use 273) (use 29)) (branch 3 (use 0) (use 29))))) (branch 3 (branch 4 (use 273) (branch 3 (use 44) (use 273))) (branch 1 (branch 4 (use 49) (use 29)) (branch 3 (use 273) (use 29))))) lo)) lo) lo) lo)⟩,
  ⟨(1,358),82,89,⟨18,3,5⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 hi (use 80)) (use 80)) (use 80)) (branch 3 (branch 4 (branch 2 (branch 2 (branch 5 lo (branch 3 (branch 4 (branch 4 (branch 2 (branch 2 (branch 0 (use 74) (branch 1 (branch 4 (use 80) (use 74)) (use 74))) (use 74)) (use 66)) (use 66)) (use 66)) (use 66))) (use 132)) (use 132)) (branch 3 (use 294) (use 132))) (branch 1 (use 16) (branch 3 (use 132) (branch 3 (use 80) (use 132)))))) lo)) lo) lo) lo)⟩,
  ⟨(1,382),82,90,⟨6,11,15⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 hi (branch 1 (use 12) hi)) (branch 3 (use 17) (branch 1 (use 12) (use 17)))) (branch 5 (use 17) (use 12))) (branch 1 (use 29) (branch 1 (branch 4 (use 0) (use 76)) (use 29)))) (branch 3 (branch 4 (use 184) (branch 3 (use 76) (branch 3 (use 44) (use 76)))) (branch 1 (use 29) (branch 3 (use 0) (use 76))))) lo)) lo) lo) lo)⟩,
  ⟨(1,385),90,98,⟨5,6,18⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 (branch 4 (branch 4 (branch 2 (branch 2 (branch 4 (branch 2 (branch 4 (branch 4 (branch 4 (branch 4 (branch 2 hi (use 0)) (use 0)) (use 0)) (use 0)) (use 0)) (use 0)) (use 160)) (use 81)) (use 81)) (use 81)) (use 81)) (use 81)) (use 81)) (use 113)) (use 113)) lo) lo)) lo) lo) lo)⟩,
  ⟨(1,397),90,98,⟨3,8,18⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 (branch 4 (branch 4 (branch 2 (branch 2 (branch 4 (branch 2 (branch 4 (branch 4 (branch 4 (branch 4 (branch 2 hi (use 0)) (use 0)) (use 0)) (use 0)) (use 0)) (use 0)) (use 160)) (use 81)) (use 81)) (use 81)) (use 81)) (use 81)) (use 81)) (use 81)) (use 113)) lo) lo)) lo) lo) lo)⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem coverBatch13_ok : coverBatch13.all Entry.valid := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def coverBatch14 : List Entry := [
  ⟨(1,410),82,90,⟨8,11,15⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 hi (use 12)) (use 12)) (use 12)) (use 192)) (branch 3 (branch 4 (use 184) (branch 3 (use 113) (use 60))) (branch 1 (use 221) (branch 3 (use 60) (use 113))))) lo)) lo) lo) lo)⟩,
  ⟨(1,433),82,90,⟨3,10,18⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 hi (branch 1 (branch 4 (use 288) hi) hi)) (use 81)) (use 81)) (use 113)) (branch 3 (branch 4 (branch 2 (branch 2 (use 288) (use 44)) (use 252)) (branch 3 (use 76) (use 252))) (branch 1 (branch 4 (use 113) (use 29)) (branch 3 (use 113) (use 76))))) lo)) lo) lo) lo)⟩,
  ⟨(1,437),82,90,⟨9,10,16⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 hi (use 12)) (use 12)) (use 12)) (branch 1 (use 81) (use 12))) (branch 3 (branch 4 (use 184) (branch 3 (use 81) (use 184))) (branch 1 (use 81) (branch 3 (use 184) (use 81))))) lo)) lo) lo) lo)⟩,
  ⟨(1,454),90,98,⟨2,3,21⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 (branch 4 (branch 4 (branch 2 (branch 2 (branch 4 (branch 2 (branch 4 (branch 4 (branch 4 (branch 4 (branch 2 hi (use 64)) (use 64)) (use 64)) (use 64)) (use 64)) (use 64)) (use 64)) (use 64)) (use 64)) (use 64)) (use 64)) (use 168)) (branch 3 (use 113) (use 168))) (branch 5 (use 128) (branch 1 (use 168) (use 177)))) (branch 1 lo (branch 1 (branch 4 (use 168) lo) lo))) lo) lo)) lo) lo) lo)⟩,
  ⟨(1,457),90,98,⟨13,12,12⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 (branch 4 (branch 4 (branch 2 (branch 2 (branch 4 (branch 2 (branch 4 (branch 4 (branch 4 (branch 4 (branch 2 hi (use 48)) (use 48)) (use 48)) (use 48)) (use 48)) (use 48)) (use 48)) (use 48)) (use 48)) (use 48)) (use 48)) (use 48)) (use 48)) (branch 5 (use 140) (branch 1 (use 16) (use 176)))) (branch 1 lo (branch 1 (use 28) lo))) lo) lo)) lo) lo) lo)⟩,
  ⟨(1,473),82,90,⟨7,10,18⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 hi (branch 1 (use 288) hi)) (use 81)) (use 12)) (use 81)) (branch 3 (branch 4 (branch 2 (branch 2 (use 184) (use 60)) (use 60)) (use 113)) (use 113))) lo)) lo) lo) lo)⟩,
  ⟨(1,498),82,90,⟨4,11,19⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 hi (use 288)) (use 81)) (use 81)) (use 113)) (branch 3 (branch 4 (branch 2 (branch 2 (use 184) (use 44)) (use 252)) (branch 3 (use 76) (use 252))) (use 113))) lo)) lo) lo) lo)⟩,
  ⟨(1,501),82,90,⟨7,14,16⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 hi (branch 1 (use 12) hi)) (branch 3 (use 17) (branch 1 (use 12) (use 81)))) (branch 5 (use 17) (use 12))) (branch 1 (use 17) (branch 1 (branch 4 (use 0) (use 76)) (use 17)))) (branch 3 (branch 4 (branch 2 (branch 2 (branch 5 lo (branch 3 (use 176) (use 176))) (use 176)) (use 184)) (branch 3 (use 113) (use 184))) (branch 1 (use 93) (branch 3 (use 0) (use 113))))) lo)) lo) lo) lo)⟩,
  ⟨(1,505),82,90,⟨9,10,18⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 hi (use 12)) (use 12)) (use 12)) (branch 1 (use 81) (use 12))) (branch 3 (branch 4 (use 184) (branch 3 (use 81) (use 184))) (branch 1 (use 81) (branch 3 (use 184) (use 81))))) lo)) lo) lo) lo)⟩,
  ⟨(1,518),82,90,⟨6,11,19⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 hi (branch 1 (use 288) hi)) (use 81)) (use 81)) (use 81)) (branch 3 (branch 4 (branch 2 (branch 2 (use 184) (use 252)) (use 252)) (branch 3 (use 221) (use 252))) (use 113))) lo)) lo) lo) lo)⟩,
  ⟨(1,526),90,98,⟨6,7,21⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 (branch 4 (branch 4 (branch 2 (branch 2 (branch 4 (branch 2 (branch 4 (branch 4 (branch 4 (branch 4 (branch 2 hi (use 0)) (use 0)) (use 0)) (use 0)) (use 0)) (use 0)) (use 160)) (use 81)) (use 81)) (use 81)) (use 81)) (use 81)) (use 81)) (use 113)) (use 113)) lo) lo)) lo) lo) lo)⟩,
  ⟨(1,538),90,98,⟨4,9,21⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 (branch 4 (branch 4 (branch 2 (branch 2 (branch 4 (branch 2 (branch 4 (branch 4 (branch 4 (branch 4 (branch 2 hi (use 0)) (use 0)) (use 0)) (use 0)) (use 0)) (use 0)) (use 160)) (use 81)) (use 81)) (use 81)) (use 81)) (use 81)) (use 81)) (use 81)) (use 113)) lo) lo)) lo) lo) lo)⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem coverBatch14_ok : coverBatch14.all Entry.valid := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def coverBatch15 : List Entry := [
  ⟨(1,541),87,95,⟨21,0,10⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 (branch 4 (branch 4 (branch 2 (branch 2 (branch 4 hi (use 80)) (use 80)) (use 80)) (use 80)) (use 80)) (use 80)) (use 80)) (branch 5 (branch 2 (use 80) (use 220)) (use 268))) (branch 1 lo (branch 1 (use 140) (branch 3 (use 80) (use 220))))) (branch 3 (branch 4 (branch 2 (branch 2 (branch 5 lo (branch 3 (branch 4 (branch 4 (branch 2 (branch 2 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 2 (use 336) lo) lo) lo) lo) lo) lo)) lo) lo) lo) lo) lo)) (use 132)) (use 132)) (use 132)) (branch 1 lo (use 140)))) lo)) lo) lo) lo)⟩,
  ⟨(1,561),90,98,⟨13,14,14⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 (branch 4 (branch 4 (branch 2 (branch 2 (branch 4 (branch 2 (branch 4 (branch 4 (branch 4 (branch 4 (branch 2 hi (use 12)) (use 12)) (use 12)) (use 12)) (use 12)) (use 12)) (use 12)) (use 12)) (use 12)) (use 12)) (use 12)) (use 12)) (use 12)) (use 12)) (branch 1 lo (use 60))) lo) lo)) lo) lo) lo)⟩,
  ⟨(1,562),90,98,⟨16,9,15⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 (branch 4 (branch 4 (branch 2 (branch 2 (branch 4 (branch 2 (branch 4 (branch 4 (branch 4 (branch 4 (branch 2 hi (use 16)) (use 16)) (use 16)) (use 16)) (use 16)) (use 16)) (use 16)) (use 48)) (use 48)) (use 48)) (use 204)) (use 204)) (use 204)) (branch 5 (use 140) (use 208))) (branch 1 lo (branch 1 (use 208) lo))) lo) lo)) lo) lo) lo)⟩,
  ⟨(1,597),82,90,⟨7,8,22⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 hi (branch 1 (branch 4 (use 288) hi) hi)) (use 81)) (use 113)) (use 113)) (branch 3 (branch 4 (branch 2 (use 312) (use 252)) (use 12)) (use 12))) lo)) lo) lo) lo)⟩,
  ⟨(1,598),82,90,⟨6,11,21⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 hi (branch 1 (branch 4 (use 288) hi) hi)) (use 81)) (use 81)) (use 113)) (branch 3 (branch 4 (branch 2 (branch 2 (use 184) (use 44)) (use 252)) (branch 3 (branch 4 (use 12) (use 145)) (use 252))) (use 113))) lo)) lo) lo) lo)⟩,
  ⟨(1,614),85,93,⟨10,15,17⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 (branch 4 (branch 4 hi (use 12)) (use 12)) (use 12)) (use 12)) (use 12)) (use 192)) (branch 3 (branch 4 (branch 2 (branch 2 (branch 5 lo (branch 3 (use 60) lo)) (use 60)) (use 60)) (use 192)) (use 192))) lo)) lo) lo) lo)⟩,
  ⟨(1,645),82,91,⟨7,14,20⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 (branch 4 hi (branch 5 (use 224) (use 81))) (branch 1 (use 288) (branch 1 (use 81) (use 224)))) (branch 3 (use 17) (branch 1 (use 44) (use 17)))) (branch 5 (use 17) (use 12))) (branch 1 (use 81) (branch 1 (branch 4 (use 304) (use 76)) (use 29)))) (branch 3 (branch 4 (branch 2 (branch 2 (use 184) (use 252)) (use 252)) (branch 3 (use 76) (use 252))) (branch 1 (use 113) (branch 3 (use 252) (use 76))))) lo)) lo) lo) lo)⟩,
  ⟨(1,658),85,94,⟨12,15,17⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 (branch 4 (branch 4 hi (use 12)) (use 12)) (use 12)) (use 12)) (use 12)) (use 192)) (branch 3 (branch 4 (branch 2 (branch 2 (branch 5 lo (branch 3 (use 60) lo)) (use 60)) (use 60)) (branch 3 (use 81) (use 60))) (branch 1 (use 81) (branch 3 (use 60) (use 81))))) lo)) lo) lo) lo)⟩,
  ⟨(1,665),82,91,⟨9,10,22⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 (branch 4 hi (use 192)) (branch 1 (branch 4 (use 176) (use 192)) (use 192))) (use 81)) (use 12)) (use 12)) (branch 3 (branch 4 (branch 2 (branch 2 (use 184) (use 369)) (use 369)) (use 113)) (use 113))) lo)) lo) lo) lo)⟩,
  ⟨(1,681),85,94,⟨13,16,16⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 (branch 4 (branch 4 hi (use 12)) (use 12)) (use 12)) (use 12)) (use 12)) (use 60)) (branch 3 (branch 4 (branch 2 (branch 2 (branch 5 lo (branch 3 (use 60) lo)) (use 60)) (use 60)) (use 60)) (use 60))) lo)) lo) lo) lo)⟩,
  ⟨(1,730),82,91,⟨12,15,19⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 (branch 4 hi (use 12)) (use 12)) (use 12)) (use 12)) (use 192)) (branch 3 (branch 4 (branch 2 (branch 2 (branch 5 lo (branch 3 (use 60) (use 176))) (use 60)) (use 60)) (branch 3 (use 81) (use 60))) (branch 1 (use 81) (branch 3 (use 60) (use 81))))) lo)) lo) lo) lo)⟩,
  ⟨(1,737),82,91,⟨9,16,20⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 (branch 4 hi (use 240)) (use 240)) (branch 3 (use 17) (use 304))) (use 12)) (use 192)) (branch 3 (branch 4 (use 184) (branch 3 (use 76) (use 184))) (use 192))) lo)) lo) lo) lo)⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem coverBatch15_ok : coverBatch15.all Entry.valid := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def coverBatch16 : List Entry := [
  ⟨(1,742),82,91,⟨6,9,25⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 (branch 4 hi (use 81)) (use 81)) (use 81)) (use 81)) (use 113)) (branch 3 (branch 4 (branch 2 (branch 2 (branch 5 lo (use 160)) (branch 5 lo (use 296))) (branch 3 (use 29) (branch 1 (branch 4 (use 160) (use 12)) (use 29)))) (branch 3 (use 12) (branch 3 (use 369) (use 12)))) (branch 1 (branch 4 (use 177) (use 29)) (branch 3 (branch 4 (use 113) (use 145)) (branch 3 (branch 4 (use 12) (use 145)) (use 145)))))) lo)) lo) lo) lo)⟩,
  ⟨(1,762),82,91,⟨8,13,23⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 (branch 4 hi (use 192)) (branch 1 (use 288) (use 192))) (use 81)) (use 81)) (use 81)) (branch 3 (branch 4 (branch 2 (branch 2 (use 184) (use 252)) (use 252)) (branch 3 (branch 4 (use 12) (use 145)) (use 252))) (use 113))) lo)) lo) lo) lo)⟩,
  ⟨(1,782),85,94,⟨14,15,19⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 (branch 4 (branch 4 hi (use 12)) (use 12)) (use 12)) (use 12)) (use 12)) (branch 1 (use 81) (use 192))) (branch 3 (branch 4 (branch 2 (branch 2 (branch 5 lo (branch 3 (use 60) lo)) (use 60)) (use 60)) (branch 3 (use 81) (use 60))) (branch 1 (use 81) (branch 3 (use 60) (use 81))))) lo)) lo) lo) lo)⟩,
  ⟨(1,798),82,91,⟨10,13,23⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 (branch 4 hi (use 192)) (branch 1 (use 304) (use 192))) (branch 3 (use 81) (branch 1 (use 12) (use 81)))) (use 12)) (branch 1 (use 81) (use 12))) (branch 3 (branch 4 (branch 2 (use 184) (use 60)) (branch 3 (use 113) (branch 3 (use 12) (use 113)))) (branch 1 (use 113) (branch 3 (use 252) (use 113))))) lo)) lo) lo) lo)⟩,
  ⟨(1,826),88,97,⟨4,9,27⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 (branch 4 (branch 4 (branch 2 (branch 2 (branch 4 (branch 2 (branch 4 hi (use 64)) (use 64)) (use 81)) (use 81)) (use 81)) (use 81)) (use 81)) (use 81)) (use 81)) (branch 5 (branch 2 (use 81) (use 76)) (branch 1 (use 81) (use 44)))) (branch 1 lo (branch 1 (branch 4 (use 113) (use 44)) (branch 3 (use 113) (use 76))))) (branch 3 (branch 4 (branch 2 (branch 2 (branch 5 lo (use 160)) (branch 5 lo (use 296))) (branch 3 lo (branch 1 (branch 4 (use 160) lo) lo))) (branch 3 lo (branch 3 (branch 4 (use 160) lo) lo))) (branch 1 lo (branch 3 (branch 4 (use 160) lo) lo)))) lo)) lo) lo) lo)⟩,
  ⟨(1,829),87,96,⟨19,12,18⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 (branch 4 (branch 4 (branch 2 (branch 2 (branch 4 hi (use 48)) (use 48)) (use 48)) (use 48)) (use 48)) (use 48)) (use 204)) (branch 5 (use 140) (use 208))) (branch 1 lo (branch 1 (use 208) (use 140)))) (branch 3 (branch 4 (branch 2 (branch 2 (branch 5 lo (branch 3 (use 28) lo)) (use 28)) (branch 3 lo (use 28))) (branch 3 (use 184) (branch 3 (use 28) (use 81)))) (branch 1 lo (branch 3 (branch 4 (use 28) (use 81)) (use 184))))) lo)) lo) lo) lo)⟩,
  ⟨(1,857),82,91,⟨5,16,24⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 (branch 4 hi (use 0)) (use 288)) (use 81)) (use 81)) (use 113)) (branch 3 (branch 4 (branch 2 (branch 2 (use 184) (use 236)) (use 252)) (branch 3 (use 76) (use 252))) (use 113))) lo)) lo) lo) lo)⟩,
  ⟨(1,877),85,94,⟨27,2,12⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 (branch 4 (branch 4 hi (use 80)) (use 80)) (use 80)) (use 80)) (branch 5 (branch 2 (use 16) (use 220)) (use 268))) (branch 1 (branch 4 (use 16) (branch 3 (use 220) (use 16))) (branch 1 (use 140) (branch 3 (use 16) (use 140))))) (branch 3 (branch 4 (branch 2 (branch 2 (branch 5 lo (branch 3 (use 166) lo)) (use 132)) (use 132)) (use 132)) (branch 1 (branch 4 (use 16) (use 132)) (use 132)))) lo)) lo) lo) lo)⟩,
  ⟨(1,893),85,94,⟨13,18,20⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 (branch 4 (branch 4 hi (use 12)) (use 12)) (use 12)) (use 12)) (use 12)) (use 192)) (branch 3 (branch 4 (branch 2 (branch 2 (branch 5 lo (branch 3 (use 60) lo)) (use 60)) (use 60)) (use 192)) (use 192))) lo)) lo) lo) lo)⟩,
  ⟨(1,933),82,91,⟨7,10,28⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 (branch 4 hi (use 81)) (use 81)) (use 81)) (use 81)) (use 113)) (branch 3 (branch 4 (branch 2 (branch 2 (branch 5 lo (use 160)) (branch 5 lo (use 296))) (branch 3 (use 29) (branch 1 (branch 4 (use 160) (use 12)) (use 29)))) (branch 3 (use 12) (branch 3 (use 369) (use 12)))) (branch 1 (branch 4 (branch 2 (use 177) (use 12)) (use 12)) (branch 3 (branch 4 (use 113) (use 12)) (use 12))))) lo)) lo) lo) lo)⟩,
  ⟨(1,946),85,94,⟨12,19,21⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 (branch 4 (branch 4 hi (use 12)) (use 12)) (use 12)) (use 12)) (use 12)) (use 192)) (branch 3 (branch 4 (branch 2 (branch 2 (branch 5 lo (branch 3 (use 60) lo)) (use 60)) (use 60)) (use 192)) (use 192))) lo)) lo) lo) lo)⟩,
  ⟨(1,970),82,91,⟨4,15,27⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 (branch 4 hi (branch 5 (branch 2 hi (use 0)) (use 0))) (branch 1 (branch 4 (use 160) (branch 3 (use 0) hi)) (branch 1 (use 0) (branch 3 hi (use 0))))) (use 81)) (use 81)) (use 113)) (branch 3 (branch 4 (branch 2 (branch 2 (use 288) (branch 5 lo (branch 1 (use 288) (use 125)))) (branch 3 (use 29) (branch 1 (branch 4 (use 288) (use 29)) (use 29)))) (branch 3 (use 76) (branch 3 (branch 4 (use 288) (use 44)) (use 76)))) (branch 1 (branch 4 (use 128) (use 29)) (branch 3 (use 288) (use 76))))) lo)) lo) lo) lo)⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem coverBatch16_ok : coverBatch16.all Entry.valid := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def coverBatch17 : List Entry := [
  ⟨(1,977),82,91,⟨13,18,22⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 (branch 4 hi (use 12)) (use 12)) (use 12)) (use 12)) (use 192)) (branch 3 (branch 4 (branch 2 (branch 2 (branch 5 lo (branch 3 (use 60) (use 176))) (use 60)) (use 60)) (use 192)) (use 192))) lo)) lo) lo) lo)⟩,
  ⟨(1,982),82,91,⟨30,1,9⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 (branch 4 hi (use 376)) (use 80)) (use 80)) (branch 5 (branch 2 (use 80) (branch 1 (branch 0 (use 16) (branch 1 (branch 4 (use 132) (use 16)) (use 16))) (use 80))) (branch 1 (use 80) (branch 1 (branch 0 (use 80) (branch 1 (branch 4 (use 132) (use 80)) (use 80))) (use 80))))) (branch 1 (branch 4 (use 80) (branch 3 (use 220) (use 80))) (branch 1 (use 140) (branch 3 (use 80) (use 140))))) (branch 3 (branch 4 (branch 2 (branch 2 (branch 5 lo (branch 3 (use 132) (use 66))) (use 132)) (use 132)) (use 132)) (use 132))) lo)) lo) lo) lo)⟩,
  ⟨(1,993),82,91,⟨11,14,26⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 (branch 4 hi (use 192)) (branch 1 (use 288) (use 192))) (use 81)) (use 12)) (use 81)) (branch 3 (branch 4 (branch 2 (use 184) (use 60)) (use 113)) (use 113))) lo)) lo) lo) lo)⟩,
  ⟨(1,1018),82,92,⟨8,15,27⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 (branch 4 (branch 4 hi (use 0)) (use 192)) (branch 1 (use 288) (use 192))) (use 81)) (use 81)) (use 113)) (branch 3 (branch 4 (branch 2 (branch 2 (use 184) (use 252)) (use 252)) (branch 3 (branch 4 (use 12) (use 145)) (use 252))) (use 113))) lo)) lo) lo) lo)⟩,
  ⟨(1,1042),82,92,⟨12,13,27⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 (branch 4 (branch 4 hi (use 192)) (use 192)) (branch 1 (branch 4 (use 176) (use 192)) (use 192))) (use 12)) (use 12)) (branch 1 (use 221) (use 12))) (branch 3 (branch 4 (branch 2 (use 184) (use 60)) (use 113)) (use 113))) lo)) lo) lo) lo)⟩,
  ⟨(1,1082),82,92,⟨4,21,25⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 (branch 4 (branch 4 hi (use 32)) (use 32)) (use 288)) (branch 3 (use 17) (use 288))) (branch 5 (use 17) (use 44))) (branch 1 (use 113) (branch 1 (use 44) (use 17)))) (branch 3 (branch 4 (branch 2 (use 304) (use 252)) (branch 3 (use 76) (use 252))) (branch 1 (use 113) (branch 3 (use 252) (use 29))))) lo)) lo) lo) lo)⟩,
  ⟨(1,1090),79,89,⟨0,19,27⟩,(branch 0 (branch 2 (branch 4 (branch 0 (branch 4 lo (branch 1 lo lo)) (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 hi (use 273)) (branch 5 (branch 2 (use 0) (use 29)) (branch 1 (use 273) (use 29)))) (branch 1 (branch 4 (use 0) (branch 3 (use 29) (use 0))) (branch 1 (branch 4 (use 273) (use 29)) (branch 3 (use 0) (use 29))))) (branch 3 (branch 4 (use 273) (branch 3 (use 205) (use 273))) (branch 1 (use 205) (branch 3 (use 273) (use 29))))) (branch 5 (branch 2 (use 205) (branch 1 (branch 4 lo (branch 3 (branch 4 (branch 2 (branch 2 (branch 3 (use 29) (branch 1 lo (use 29))) lo) lo) lo) lo)) (use 205))) (branch 1 (branch 4 (branch 4 (branch 4 (branch 4 lo (use 76)) (use 76)) (use 221)) (use 205)) (branch 1 (branch 4 lo (branch 3 (branch 4 (branch 0 lo (branch 1 (branch 5 (use 76) (branch 3 lo (use 76))) lo)) lo) lo)) (use 205)))))) lo) lo) lo)⟩,
  ⟨(1,1093),82,92,⟨7,12,30⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 (branch 4 (branch 4 hi (use 81)) (use 81)) (use 81)) (use 81)) (use 81)) (use 113)) (branch 3 (branch 4 (branch 2 (branch 2 (branch 5 lo (use 160)) (branch 5 lo (use 312))) (branch 3 (use 29) (branch 1 (branch 4 (use 160) (use 12)) (use 29)))) (branch 3 (branch 4 (use 12) (use 145)) (branch 3 (use 369) (use 145)))) (branch 1 (branch 4 (use 177) (use 29)) (branch 3 (branch 4 (use 113) (use 145)) (branch 3 (branch 4 (use 12) (use 145)) (use 145)))))) lo)) lo) lo) lo)⟩,
  ⟨(1,1113),86,96,⟨29,4,16⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 (branch 4 (branch 4 (branch 2 (branch 2 (branch 4 hi (use 80)) (use 80)) (use 80)) (use 80)) (use 80)) (use 80)) (use 80)) (branch 5 (use 268) (branch 1 (use 376) (use 220)))) (branch 1 (use 208) (branch 1 (branch 4 (branch 4 (use 376) (use 16)) (use 140)) (use 140)))) (branch 3 (branch 4 (branch 2 (branch 2 (branch 5 lo (branch 3 (branch 4 (branch 4 (branch 2 (branch 2 (branch 0 lo (branch 1 (branch 4 (use 166) (branch 3 lo (use 166))) lo)) lo) lo) lo) lo) lo)) (use 166)) (use 166)) (use 294)) (branch 1 lo (use 294)))) lo)) lo) lo) lo)⟩,
  ⟨(1,1177),82,92,⟨9,14,30⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 (branch 4 (branch 4 hi (use 0)) (use 192)) (branch 1 (branch 4 (use 288) (use 192)) (use 192))) (use 81)) (use 81)) (use 113)) (branch 3 (branch 4 (branch 2 (branch 2 (use 184) (use 252)) (use 252)) (branch 3 (branch 4 (use 12) (use 145)) (use 252))) (use 113))) lo)) lo) lo) lo)⟩,
  ⟨(1,1201),84,94,⟨15,20,24⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 (branch 4 (branch 4 hi (use 12)) (use 12)) (use 12)) (use 12)) (use 12)) (use 192)) (branch 3 (branch 4 (branch 2 (branch 2 (branch 5 lo (branch 3 (use 60) lo)) (use 60)) (use 60)) (use 192)) (use 192))) lo)) lo) lo) lo)⟩,
  ⟨(1,1254),84,94,⟨14,23,23⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 (branch 4 (branch 4 hi (use 12)) (use 12)) (use 12)) (use 12)) (use 12)) (use 60)) (branch 3 (branch 4 (branch 2 (branch 2 (branch 5 lo (branch 3 (branch 4 (use 0) lo) lo)) (branch 5 lo (branch 1 (branch 4 (use 0) (use 76)) (use 76)))) (use 60)) (use 60)) (use 60))) lo)) lo) lo) lo)⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem coverBatch17_ok : coverBatch17.all Entry.valid := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def coverBatch18 : List Entry := [
  ⟨(1,1318),82,92,⟨6,21,29⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 (branch 4 (branch 4 hi (use 32)) (use 0)) (use 288)) (branch 3 (use 0) (use 288))) (branch 5 (use 17) (use 44))) (branch 1 (use 113) (branch 1 (use 44) (use 17)))) (branch 3 (branch 4 (branch 2 (branch 2 (use 176) (use 236)) (use 252)) (branch 3 (use 76) (use 252))) (branch 1 (use 113) (branch 3 (use 252) (use 29))))) lo)) lo) lo) lo)⟩,
  ⟨(1,1353),82,92,⟨13,20,28⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 (branch 4 (branch 4 hi (use 240)) (use 240)) (use 192)) (use 192)) (use 12)) (use 192)) (branch 3 (branch 4 (use 184) (branch 3 (use 76) (use 60))) (use 192))) lo)) lo) lo) lo)⟩,
  ⟨(1,1358),82,92,⟨6,19,31⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 (branch 4 (branch 4 hi (use 0)) (use 0)) (use 288)) (use 81)) (use 81)) (use 113)) (branch 3 (branch 4 (branch 2 (branch 2 (use 184) (use 236)) (use 252)) (branch 3 (use 76) (use 252))) (use 113))) lo)) lo) lo) lo)⟩,
  ⟨(1,1402),82,92,⟨12,13,33⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 (branch 4 (branch 4 hi (use 192)) (use 192)) (branch 1 (branch 4 (use 288) (use 192)) (use 192))) (use 81)) (use 12)) (use 12)) (branch 3 (branch 4 (branch 2 (use 312) (use 252)) (branch 3 (use 256) (use 252))) (use 113))) lo)) lo) lo) lo)⟩,
  ⟨(1,1437),82,92,⟨13,22,28⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 (branch 4 (branch 4 hi (use 240)) (use 240)) (use 240)) (branch 3 (use 17) (use 304))) (use 12)) (use 192)) (branch 3 (branch 4 (use 184) (branch 3 (use 76) (use 60))) (use 192))) lo)) lo) lo) lo)⟩,
  ⟨(1,1477),84,94,⟨15,24,26⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 (branch 4 (branch 4 hi (use 12)) (use 12)) (use 12)) (use 12)) (use 12)) (use 192)) (branch 3 (branch 4 (branch 2 (branch 2 (branch 5 lo (branch 3 (branch 4 (use 0) lo) lo)) (branch 5 lo (branch 1 (branch 4 (use 0) (use 76)) (use 76)))) (use 60)) (use 192)) (use 192))) lo)) lo) lo) lo)⟩,
  ⟨(1,1489),82,92,⟨7,12,36⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 (branch 4 (branch 4 hi (use 81)) (use 81)) (use 81)) (use 81)) (use 81)) (use 113)) (branch 3 (branch 4 (branch 2 (branch 2 (branch 5 lo (use 160)) (branch 5 lo (use 296))) (branch 3 (use 29) (branch 1 (branch 4 (use 160) (use 12)) (use 29)))) (branch 3 (use 12) (branch 3 (branch 4 (use 160) (use 12)) (use 12)))) (branch 1 (branch 4 (use 177) (use 29)) (branch 3 (branch 4 (use 160) (branch 1 (use 29) (use 145))) (branch 3 (branch 4 (use 12) (use 145)) (branch 1 (use 29) (use 145))))))) lo)) lo) lo) lo)⟩,
  ⟨(1,1554),85,96,⟨20,23,25⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 (branch 4 (branch 4 (branch 2 (branch 2 (branch 4 hi (use 12)) (use 12)) (use 12)) (use 12)) (use 12)) (use 12)) (use 12)) (use 12)) (branch 1 (use 81) (use 192))) (branch 3 (branch 4 (branch 2 (branch 2 (branch 5 lo (branch 3 (use 60) lo)) (use 60)) (use 60)) (branch 3 (use 81) (use 60))) (branch 1 (use 81) (branch 3 (use 60) (use 81))))) lo)) lo) lo) lo)⟩,
  ⟨(1,1578),82,93,⟨16,19,31⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 (branch 4 (branch 4 hi (use 12)) (use 12)) (use 12)) (use 12)) (use 12)) (branch 1 (use 81) (use 12))) (branch 3 (branch 4 (use 184) (branch 3 (use 113) (use 184))) (branch 1 (use 221) (branch 3 (use 184) (use 113))))) lo)) lo) lo) lo)⟩,
  ⟨(1,1606),82,93,⟨18,21,29⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 (branch 4 (branch 4 hi (use 12)) (use 12)) (use 12)) (use 12)) (use 12)) (branch 1 (use 81) (use 12))) (branch 3 (branch 4 (use 184) (branch 3 (use 81) (use 60))) (branch 1 (use 81) (branch 3 (use 60) (use 81))))) lo)) lo) lo) lo)⟩,
  ⟨(1,1678),85,96,⟨18,25,27⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 (branch 4 (branch 4 (branch 2 (branch 2 (branch 4 hi (use 12)) (use 12)) (use 12)) (use 12)) (use 12)) (use 12)) (use 12)) (use 12)) (use 192)) (branch 3 (branch 4 (branch 2 (branch 2 (branch 5 lo (branch 3 (use 60) lo)) (use 60)) (use 60)) (use 192)) (use 192))) lo)) lo) lo) lo)⟩,
  ⟨(1,1738),82,93,⟨12,15,37⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 (branch 4 (branch 4 hi (use 0)) (use 192)) (branch 1 (branch 4 (use 288) (use 192)) (use 192))) (use 81)) (use 81)) (use 113)) (branch 3 (branch 4 (branch 2 (use 312) (use 252)) (branch 3 (branch 4 (use 12) (use 145)) (use 252))) (use 113))) lo)) lo) lo) lo)⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem coverBatch18_ok : coverBatch18.all Entry.valid := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def coverBatch19 : List Entry := [
  ⟨(1,1761),82,93,⟨11,22,34⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 (branch 4 (branch 4 hi (use 0)) (branch 5 (use 224) (use 17))) (branch 1 (use 288) (use 192))) (branch 3 (use 81) (branch 1 (use 44) (use 81)))) (branch 5 (use 81) (use 12))) (branch 1 (use 81) (branch 1 (use 12) (use 29)))) (branch 3 (branch 4 (branch 2 (branch 2 (use 184) (use 252)) (use 252)) (branch 3 (use 76) (use 252))) (branch 1 (use 113) (branch 3 (use 252) (use 76))))) lo)) lo) lo) lo)⟩,
  ⟨(1,1822),82,93,⟨2,27,33⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 (branch 4 (branch 4 hi (use 32)) (use 32)) (branch 1 (branch 4 (branch 2 (branch 2 (branch 2 (branch 0 (use 0) (branch 5 (use 44) (branch 1 (branch 4 (branch 4 (branch 2 (branch 0 (use 108) (branch 1 (branch 2 (branch 2 (branch 2 (branch 0 (use 108) (branch 3 hi (use 160))) (use 108)) (use 108)) (use 108)) (use 108))) (use 108)) (use 108)) (use 108)) (use 160)))) (use 0)) (use 0)) (use 0)) (use 0)) (use 32))) (use 93)) (use 93)) (branch 1 (use 49) (branch 1 (use 44) (use 17)))) (branch 3 (branch 4 (use 273) (branch 3 (use 49) (use 236))) (branch 1 (use 49) (use 44)))) lo)) lo) lo) lo)⟩,
  ⟨(1,1842),82,93,⟨16,25,31⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 (branch 4 (branch 4 hi (use 240)) (use 12)) (use 12)) (use 12)) (use 12)) (use 192)) (branch 3 (branch 4 (use 184) (branch 3 (use 76) (use 60))) (use 192))) lo)) lo) lo) lo)⟩,
  ⟨(1,1857),82,93,⟨5,26,34⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 (branch 4 (branch 4 hi (use 32)) (use 0)) (use 288)) (branch 3 (use 0) (use 288))) (branch 5 (use 17) (use 44))) (branch 1 (use 113) (branch 1 (use 44) (use 17)))) (branch 3 (branch 4 (branch 2 (use 304) (use 252)) (branch 3 (use 76) (use 252))) (branch 1 (use 113) (branch 3 (use 252) (use 29))))) lo)) lo) lo) lo)⟩,
  ⟨(1,1873),85,96,⟨3,10,42⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 (branch 4 (branch 4 (branch 2 (branch 2 (branch 4 hi (use 64)) (use 64)) (use 64)) (use 64)) (use 64)) (use 160)) (use 160)) (branch 5 (use 177) (branch 1 (use 160) (use 44)))) (branch 1 (branch 4 (branch 2 (branch 5 lo (branch 3 (use 49) lo)) (use 128)) (use 177)) (branch 1 (branch 4 (branch 4 (use 160) (use 44)) (use 44)) (use 177)))) (branch 3 (branch 4 (branch 2 (branch 2 (branch 5 lo (use 168)) (branch 5 lo (use 168))) (branch 3 lo (branch 1 (use 168) lo))) (branch 3 (branch 4 (use 12) (branch 1 lo (use 12))) (branch 3 (use 168) (branch 1 lo (use 44))))) (branch 1 (branch 4 (branch 2 lo (use 76)) (use 76)) (branch 3 (branch 4 (branch 4 (use 168) (use 44)) (branch 1 (use 29) (use 44))) (branch 3 (use 44) (branch 1 (use 29) (use 44))))))) lo)) lo) lo) lo)⟩,
  ⟨(1,2102),82,93,⟨14,15,41⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 (branch 4 (branch 4 hi (use 0)) (use 192)) (branch 1 (branch 4 (use 288) (use 192)) (use 192))) (use 81)) (use 12)) (use 12)) (branch 3 (branch 4 (branch 2 (use 312) (use 252)) (use 12)) (use 12))) lo)) lo) lo) lo)⟩,
  ⟨(1,2118),82,93,⟨10,13,43⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 (branch 4 (branch 4 hi (use 81)) (use 81)) (use 81)) (use 113)) (use 113)) (use 113)) (branch 3 (branch 4 (branch 2 (branch 2 (branch 5 lo (use 168)) (branch 5 lo (use 296))) (branch 3 (use 12) (branch 1 (branch 4 (branch 4 (use 168) (use 12)) (use 12)) (use 12)))) (branch 3 (use 12) (branch 3 (use 369) (use 12)))) (branch 1 (use 177) (branch 3 (branch 4 (use 113) (use 256)) (branch 3 (use 369) (use 256)))))) lo)) lo) lo) lo)⟩,
  ⟨(1,2238),82,94,⟨22,23,35⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 (branch 4 (branch 4 hi (use 12)) (use 12)) (use 12)) (use 12)) (use 12)) (branch 1 (use 81) (use 12))) (branch 3 (branch 4 (use 184) (branch 3 (use 81) (use 60))) (branch 1 (use 81) (branch 3 (use 60) (use 81))))) lo)) lo) lo) lo)⟩,
  ⟨(1,2326),82,94,⟨6,21,43⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 (branch 4 (branch 4 hi (use 64)) (use 64)) (branch 1 (branch 4 (use 160) (use 81)) (use 64))) (branch 3 (use 0) (branch 1 (branch 4 (use 160) (use 0)) (use 0)))) (branch 5 (use 81) (branch 1 (branch 4 (use 288) (use 0)) (use 44)))) (branch 1 (use 113) (branch 1 (branch 4 (use 288) (use 44)) (use 29)))) (branch 3 (branch 4 (branch 2 (branch 2 (branch 5 lo (branch 3 (branch 4 (use 160) (use 44)) (use 145))) (branch 5 lo (branch 1 (branch 4 (use 160) (use 44)) (use 44)))) (branch 3 (use 29) (branch 1 (branch 4 (use 160) (use 29)) (use 29)))) (branch 3 (use 76) (branch 3 (branch 4 (use 288) (use 12)) (use 76)))) (branch 1 (branch 4 (use 128) (use 29)) (branch 3 (use 288) (use 76))))) lo)) lo) lo) lo)⟩,
  ⟨(1,2346),82,94,⟨4,31,37⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 (branch 4 (branch 4 hi (use 32)) (use 32)) (branch 1 (branch 4 (branch 2 (branch 2 (branch 2 (branch 0 (use 0) (branch 5 (use 44) (branch 1 (use 0) (use 160)))) (use 0)) (use 0)) (use 0)) (use 0)) (use 32))) (branch 3 (use 17) (use 44))) (branch 5 (use 17) (use 44))) (branch 1 (use 49) (use 93))) (branch 3 (branch 4 (use 273) (branch 3 (use 49) (use 236))) (branch 1 (use 49) (use 44)))) lo)) lo) lo) lo)⟩,
  ⟨(1,2410),78,90,⟨48,5,9⟩,(branch 0 (branch 2 (branch 4 (branch 0 (branch 4 lo (branch 1 lo lo)) (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 hi (use 80)) (use 80)) (use 80)) (use 80)) (branch 3 (branch 4 (branch 2 (branch 2 (branch 5 (use 74) (branch 3 (use 132) (use 66))) (use 132)) (use 132)) (branch 3 (branch 4 (use 284) (use 132)) (use 132))) (use 80))) (branch 5 (branch 2 (use 16) (branch 1 (branch 4 lo (use 246)) (use 16))) (branch 1 (branch 4 (branch 4 (branch 4 (use 74) (branch 1 (branch 4 lo (use 74)) (use 74))) (branch 3 (use 74) (branch 1 (branch 4 lo (use 74)) (use 74)))) (branch 5 (branch 2 (branch 4 lo (use 74)) (use 310)) (branch 1 (use 74) (use 284)))) (branch 1 (branch 4 lo (branch 3 (use 310) lo)) (branch 1 (use 16) (branch 3 lo (use 16)))))))) lo) lo) lo)⟩,
  ⟨(1,2433),82,94,⟨7,28,40⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 (branch 4 (branch 4 hi (use 32)) (use 0)) (use 288)) (branch 3 (use 0) (use 288))) (branch 5 (use 17) (use 44))) (branch 1 (use 113) (branch 1 (use 44) (use 17)))) (branch 3 (branch 4 (branch 2 (use 288) (use 252)) (branch 3 (use 76) (use 252))) (branch 1 (use 113) (branch 3 (use 252) (use 29))))) lo)) lo) lo) lo)⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem coverBatch19_ok : coverBatch19.all Entry.valid := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def coverBatch20 : List Entry := [
  ⟨(1,2522),82,94,⟨12,23,43⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 (branch 4 (branch 4 hi (use 0)) (use 192)) (branch 1 (branch 4 (use 288) (branch 3 (use 44) (use 0))) (use 192))) (use 81)) (use 81)) (use 113)) (branch 3 (branch 4 (branch 2 (branch 2 (use 184) (use 44)) (use 252)) (branch 3 (branch 4 (use 12) (use 145)) (use 252))) (use 113))) lo)) lo) lo) lo)⟩,
  ⟨(1,2578),84,96,⟨20,33,33⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 (branch 4 (branch 4 (branch 2 (branch 2 (branch 4 hi (use 12)) (use 12)) (use 12)) (use 12)) (use 12)) (use 12)) (use 12)) (use 12)) (use 60)) (branch 3 (branch 4 (branch 2 (branch 2 (branch 5 lo (branch 3 (branch 4 (use 0) lo) lo)) (branch 5 lo (branch 1 (branch 4 (use 0) (use 76)) (use 76)))) (use 60)) (use 60)) (use 60))) lo)) lo) lo) lo)⟩,
  ⟨(1,2589),82,94,⟨19,28,38⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 (branch 4 (branch 4 hi (use 240)) (use 12)) (use 12)) (use 12)) (use 12)) (use 192)) (branch 3 (branch 4 (use 184) (branch 3 (use 76) (use 60))) (use 192))) lo)) lo) lo) lo)⟩,
  ⟨(1,2762),82,94,⟨20,29,39⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 (branch 4 (branch 4 hi (use 240)) (use 12)) (use 12)) (use 12)) (use 12)) (use 192)) (branch 3 (branch 4 (use 184) (branch 3 (use 76) (use 60))) (use 192))) lo)) lo) lo) lo)⟩,
  ⟨(1,2773),82,94,⟨9,24,46⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 (branch 4 (branch 4 hi (use 0)) (use 0)) (branch 1 (branch 4 (use 288) (use 0)) (use 0))) (use 81)) (use 81)) (use 113)) (branch 3 (branch 4 (branch 2 (branch 2 (branch 5 lo (use 176)) (use 44)) (use 252)) (branch 3 (use 76) (use 252))) (branch 1 (branch 4 (use 113) (use 29)) (branch 3 (use 113) (use 76))))) lo)) lo) lo) lo)⟩,
  ⟨(1,2797),82,94,⟨13,18,48⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 (branch 4 (branch 4 hi (use 81)) (use 81)) (use 81)) (use 81)) (use 81)) (use 113)) (branch 3 (branch 4 (branch 2 (branch 2 (branch 5 lo (use 160)) (branch 5 lo (use 312))) (branch 3 (use 29) (branch 1 (branch 4 (use 160) (use 12)) (use 29)))) (branch 3 (branch 4 (use 12) (use 145)) (branch 3 (use 369) (use 145)))) (branch 1 (branch 4 (branch 2 (use 177) (use 29)) (use 29)) (branch 3 (branch 4 (use 113) (use 145)) (branch 3 (use 12) (use 145)))))) lo)) lo) lo) lo)⟩,
  ⟨(1,2914),82,94,⟨12,13,51⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 (branch 4 (branch 4 hi (use 81)) (use 113)) (use 113)) (use 113)) (use 113)) (use 369)) (branch 3 (branch 4 (branch 2 (branch 2 (branch 5 lo (use 168)) (branch 5 lo (use 296))) (branch 3 (use 12) (branch 1 (use 296) (use 12)))) (branch 3 (use 12) (branch 3 (use 296) (use 12)))) (branch 1 (use 76) (branch 3 (branch 4 (branch 4 (use 168) (use 145)) (use 256)) (branch 3 (use 369) (use 256)))))) lo)) lo) lo) lo)⟩,
  ⟨(1,2946),82,94,⟨16,17,49⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 (branch 4 (branch 4 hi (use 0)) (use 192)) (branch 1 (branch 4 (use 288) (branch 3 (use 81) (use 0))) (use 192))) (use 81)) (use 113)) (use 113)) (branch 3 (branch 4 (branch 2 (use 312) (use 252)) (use 12)) (use 12))) lo)) lo) lo) lo)⟩,
  ⟨(1,3193),82,95,⟨23,30,42⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 (branch 4 (branch 4 (branch 2 (branch 2 (branch 4 hi (use 240)) (use 240)) (use 12)) (use 12)) (use 12)) (use 12)) (use 12)) (use 12)) (branch 1 (use 81) (use 12))) (branch 3 (branch 4 (use 184) (branch 3 (use 113) (use 60))) (branch 1 (use 221) (branch 3 (use 60) (use 113))))) lo)) lo) lo) lo)⟩,
  ⟨(1,3238),82,95,⟨22,27,45⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 (branch 4 (branch 4 (branch 2 (branch 2 (branch 4 hi (use 0)) (use 0)) (use 240)) (use 192)) (use 12)) (use 12)) (use 12)) (use 12)) (branch 1 (use 81) (use 12))) (branch 3 (branch 4 (use 184) (branch 3 (use 113) (use 184))) (branch 1 (use 113) (branch 3 (use 184) (use 113))))) lo)) lo) lo) lo)⟩,
  ⟨(1,3482),82,95,⟨16,25,51⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 (branch 4 (branch 4 (branch 2 (branch 2 (branch 4 hi (use 0)) (use 0)) (use 0)) (use 0)) (use 192)) (branch 1 (branch 4 (use 288) (use 192)) (use 192))) (use 81)) (use 81)) (use 81)) (branch 3 (branch 4 (branch 2 (branch 2 (use 184) (use 252)) (use 252)) (branch 3 (branch 4 (use 12) (use 145)) (use 252))) (use 113))) lo)) lo) lo) lo)⟩,
  ⟨(1,3562),82,95,⟨24,31,45⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 (branch 4 (branch 4 (branch 2 (branch 2 (branch 4 hi (use 240)) (use 240)) (use 12)) (use 12)) (use 12)) (use 12)) (use 12)) (use 12)) (branch 1 (use 81) (use 12))) (branch 3 (branch 4 (use 184) (branch 3 (use 113) (use 60))) (branch 1 (use 221) (branch 3 (use 60) (use 113))))) lo)) lo) lo) lo)⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem coverBatch20_ok : coverBatch20.all Entry.valid := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def coverBatch21 : List Entry := [
  ⟨(1,3646),84,97,⟨30,35,39⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 (branch 4 (branch 4 (branch 2 (branch 2 (branch 4 (branch 2 (branch 4 hi (use 12)) (use 12)) (use 12)) (use 12)) (use 12)) (use 12)) (use 12)) (use 12)) (use 12)) (use 12)) (branch 1 (use 81) (use 192))) (branch 3 (branch 4 (branch 2 (branch 2 (branch 5 lo (branch 3 (use 60) lo)) (use 60)) (use 60)) (branch 3 (use 81) (use 60))) (branch 1 (use 81) (branch 3 (use 60) (use 81))))) lo)) lo) lo) lo)⟩,
  ⟨(1,3802),82,95,⟨24,25,51⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 (branch 4 (branch 4 (branch 2 (branch 2 (branch 4 hi (use 0)) (use 0)) (use 192)) (use 192)) (use 192)) (branch 1 (branch 4 (use 176) (use 192)) (use 192))) (use 12)) (use 12)) (branch 1 (use 221) (use 12))) (branch 3 (branch 4 (branch 2 (use 184) (use 60)) (use 81)) (use 113))) lo)) lo) lo) lo)⟩,
  ⟨(1,3973),82,95,⟨15,38,48⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 (branch 4 (branch 4 (branch 2 (branch 2 (branch 4 hi (use 32)) (use 32)) (use 32)) (branch 3 (branch 4 (use 81) (use 32)) (use 32))) (branch 5 (use 224) (branch 1 (use 0) (use 44)))) (branch 1 (use 288) (branch 1 (use 81) (use 224)))) (branch 3 (use 17) (branch 1 (use 44) (use 17)))) (branch 5 (use 17) (use 12))) (branch 1 (use 17) (branch 1 (branch 4 (use 60) (use 76)) (use 17)))) (branch 3 (branch 4 (branch 2 (use 304) (use 252)) (branch 3 (use 76) (use 252))) (branch 1 (use 113) (branch 3 (use 60) (use 76))))) lo)) lo) lo) lo)⟩,
  ⟨(1,4090),82,95,⟨20,21,57⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 (branch 4 (branch 4 (branch 2 (branch 2 (branch 4 hi (use 0)) (use 0)) (use 192)) (use 192)) (use 192)) (branch 1 (branch 4 (use 288) (use 192)) (use 192))) (use 81)) (use 12)) (use 12)) (branch 3 (branch 4 (branch 2 (use 312) (use 252)) (branch 3 (use 256) (use 252))) (use 113))) lo)) lo) lo) lo)⟩,
  ⟨(1,4102),82,95,⟨18,23,57⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 (branch 4 (branch 4 (branch 2 (branch 2 (branch 4 hi (use 0)) (use 0)) (use 0)) (use 0)) (use 192)) (branch 1 (branch 4 (use 288) (use 192)) (use 192))) (use 81)) (use 81)) (use 113)) (branch 3 (branch 4 (branch 2 (use 312) (use 252)) (branch 3 (branch 4 (use 12) (use 145)) (use 252))) (use 113))) lo)) lo) lo) lo)⟩,
  ⟨(1,4222),84,97,⟨26,39,45⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 (branch 4 (branch 4 (branch 2 (branch 2 (branch 4 (branch 2 (branch 4 hi (use 240)) (use 240)) (use 240)) (use 240)) (use 12)) (use 12)) (use 12)) (use 12)) (use 12)) (use 12)) (use 192)) (branch 3 (branch 4 (branch 2 (branch 2 (branch 5 lo (branch 3 (use 60) lo)) (use 60)) (use 60)) (use 192)) (use 192))) lo)) lo) lo) lo)⟩,
  ⟨(1,4358),82,96,⟨22,25,57⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 (branch 4 (branch 4 (branch 2 (branch 2 (branch 4 hi (use 0)) (use 0)) (use 192)) (use 192)) (use 192)) (branch 1 (branch 4 (use 176) (use 192)) (use 192))) (use 81)) (use 12)) (use 12)) (branch 3 (branch 4 (branch 2 (branch 2 (use 184) (use 252)) (use 252)) (branch 3 (branch 4 (use 12) (use 145)) (use 252))) (use 113))) lo)) lo) lo) lo)⟩,
  ⟨(1,4621),82,96,⟨11,30,60⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 (branch 4 (branch 4 (branch 2 (branch 2 (branch 4 hi (use 160)) (use 160)) (use 288)) (use 288)) (branch 5 (branch 2 (use 288) (use 0)) (use 0))) (branch 1 (branch 4 (use 160) (branch 3 (use 0) (use 160))) (branch 1 (use 0) (branch 3 (use 160) (use 0))))) (use 81)) (use 81)) (use 113)) (branch 3 (branch 4 (branch 2 (branch 2 (branch 5 lo (use 312)) (branch 5 lo (branch 1 (use 312) (use 44)))) (branch 3 (use 29) (branch 1 (branch 4 (use 160) (use 44)) (use 29)))) (branch 3 (use 76) (branch 3 (branch 4 (use 288) (use 12)) (use 76)))) (branch 1 (branch 4 (use 128) (use 29)) (branch 3 (use 288) (use 76))))) lo)) lo) lo) lo)⟩,
  ⟨(1,4722),82,96,⟨20,29,59⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 (branch 4 (branch 4 (branch 2 (branch 2 (branch 4 hi (use 0)) (use 0)) (use 0)) (use 0)) (use 192)) (branch 1 (branch 4 (use 288) (use 192)) (use 192))) (use 81)) (use 81)) (use 81)) (branch 3 (branch 4 (branch 2 (branch 2 (use 184) (use 252)) (use 252)) (branch 3 (branch 4 (use 12) (use 145)) (use 252))) (use 113))) lo)) lo) lo) lo)⟩,
  ⟨(1,5118),82,96,⟨26,31,59⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 (branch 4 (branch 4 (branch 2 (branch 2 (branch 4 hi (use 0)) (use 0)) (use 192)) (use 192)) (use 192)) (branch 1 (use 304) (use 192))) (use 81)) (use 12)) (use 81)) (branch 3 (branch 4 (branch 2 (use 184) (use 60)) (use 113)) (use 113))) lo)) lo) lo) lo)⟩,
  ⟨(1,5245),82,96,⟨27,40,54⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 (branch 4 (branch 4 (branch 2 (branch 2 (branch 4 hi (use 0)) (use 0)) (use 240)) (use 240)) (use 12)) (use 12)) (use 12)) (use 12)) (use 192)) (branch 3 (branch 4 (use 184) (branch 3 (use 76) (use 60))) (use 192))) lo)) lo) lo) lo)⟩,
  ⟨(1,5278),82,96,⟨18,27,65⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 (branch 4 (branch 4 (branch 2 (branch 2 (branch 4 hi (use 0)) (use 0)) (use 0)) (use 0)) (use 192)) (branch 1 (branch 4 (use 288) (branch 3 (use 44) (use 0))) (use 192))) (use 81)) (use 81)) (use 113)) (branch 3 (branch 4 (branch 2 (branch 2 (branch 5 lo (use 184)) (use 252)) (use 252)) (branch 3 (branch 4 (use 12) (use 145)) (use 252))) (use 113))) lo)) lo) lo) lo)⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem coverBatch21_ok : coverBatch21.all Entry.valid := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def coverBatch22 : List Entry := [
  ⟨(1,5657),82,96,⟨25,26,66⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 (branch 4 (branch 4 (branch 2 (branch 2 (branch 4 hi (use 0)) (use 0)) (use 192)) (use 192)) (use 192)) (branch 1 (branch 4 (use 288) (use 192)) (use 192))) (use 81)) (use 12)) (use 12)) (branch 3 (branch 4 (branch 2 (use 312) (use 252)) (branch 3 (use 256) (use 252))) (use 113))) lo)) lo) lo) lo)⟩,
  ⟨(1,6182),82,97,⟨18,37,67⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 (branch 4 (branch 4 (branch 2 (branch 2 (branch 4 (branch 2 (branch 4 hi (use 0)) (use 0)) (use 0)) (use 0)) (use 0)) (use 0)) (use 192)) (branch 1 (branch 4 (use 288) (branch 3 (use 44) (use 0))) (use 192))) (use 81)) (use 81)) (use 113)) (branch 3 (branch 4 (branch 2 (branch 2 (use 184) (use 44)) (use 252)) (branch 3 (use 76) (use 252))) (use 113))) lo)) lo) lo) lo)⟩,
  ⟨(1,6433),74,89,⟨23,48,60⟩,(branch 0 (branch 2 (branch 4 (branch 0 (branch 4 (branch 4 (use 60) (branch 3 lo (use 60))) (branch 1 (branch 4 (use 184) (branch 1 lo (use 273))) (branch 3 (use 60) (branch 1 lo (use 60))))) (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 hi (branch 3 (use 17) hi)) (branch 5 (use 17) (use 12))) (branch 1 (use 29) (branch 1 (branch 4 (use 0) (use 76)) (use 29)))) (branch 3 (branch 4 (use 184) (branch 3 (use 76) (branch 3 (use 176) (use 76)))) (branch 1 (use 29) (branch 3 (use 0) (use 76))))) (branch 5 (branch 2 (use 29) (branch 1 (branch 4 lo (use 205)) (use 93))) (branch 1 (branch 4 (use 184) (use 93)) (branch 1 (branch 4 lo (branch 3 (use 205) (branch 1 (use 93) (use 205)))) (use 93)))))) lo) lo) lo)⟩,
  ⟨(1,7217),82,97,⟨39,40,64⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 (branch 4 (branch 4 (branch 2 (branch 2 (branch 4 (branch 2 (branch 4 hi (use 12)) (use 12)) (use 12)) (use 12)) (use 12)) (use 12)) (use 12)) (use 12)) (use 12)) (use 12)) (branch 1 (use 81) (use 12))) (branch 3 (branch 4 (use 184) (branch 3 (use 81) (use 60))) (branch 1 (use 81) (branch 3 (use 60) (use 81))))) lo)) lo) lo) lo)⟩,
  ⟨(1,7654),82,97,⟨18,21,83⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 (branch 4 (branch 4 (branch 2 (branch 2 (branch 4 (branch 2 (branch 4 hi (use 64)) (use 64)) (use 81)) (use 81)) (use 81)) (use 81)) (use 113)) (use 113)) (use 113)) (use 113)) (use 369)) (branch 3 (branch 4 (branch 2 (branch 2 (branch 5 lo (use 168)) (branch 5 lo (use 296))) (branch 3 (use 12) (branch 1 (use 296) (use 12)))) (branch 3 (use 12) (branch 3 (use 296) (use 12)))) (branch 1 (use 177) (branch 3 (branch 4 (branch 4 (use 168) (use 145)) (use 256)) (branch 3 (use 369) (use 256)))))) lo)) lo) lo) lo)⟩,
  ⟨(1,7778),82,98,⟨40,47,63⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 (branch 4 (branch 4 (branch 2 (branch 2 (branch 4 (branch 2 (branch 4 (branch 4 (branch 4 (branch 4 (branch 2 hi (use 0)) (use 240)) (use 240)) (use 240)) (use 12)) (use 12)) (use 12)) (use 12)) (use 12)) (use 12)) (use 12)) (use 12)) (use 12)) (use 12)) (branch 1 (use 81) (use 12))) (branch 3 (branch 4 (use 184) (branch 3 (use 81) (use 60))) (branch 1 (use 81) (branch 3 (use 60) (use 81))))) lo)) lo) lo) lo)⟩,
  ⟨(1,9106),82,98,⟨32,39,81⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 (branch 4 (branch 4 (branch 2 (branch 2 (branch 4 (branch 2 (branch 4 (branch 4 (branch 4 (branch 4 (branch 2 hi (use 0)) (use 0)) (use 0)) (use 0)) (use 0)) (use 0)) (use 0)) (use 0)) (use 192)) (use 192)) (use 192)) (branch 1 (branch 4 (use 176) (use 192)) (use 192))) (use 81)) (use 12)) (branch 1 (use 221) (use 12))) (branch 3 (branch 4 (branch 2 (branch 2 (use 184) (use 60)) (use 60)) (use 113)) (use 113))) lo)) lo) lo) lo)⟩,
  ⟨(1,9121),82,98,⟨43,54,66⟩,(branch 0 (branch 2 (branch 4 (branch 0 lo (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 (branch 4 (branch 4 (branch 2 (branch 2 (branch 4 (branch 2 (branch 4 (branch 4 (branch 4 (branch 4 (branch 2 hi (use 240)) (use 12)) (use 12)) (use 12)) (use 12)) (use 12)) (use 12)) (use 12)) (use 12)) (use 12)) (use 12)) (use 12)) (use 12)) (use 12)) (use 192)) (branch 3 (branch 4 (branch 2 (branch 2 (branch 5 lo (branch 3 (use 60) (branch 1 (branch 4 (branch 2 (branch 0 (use 60) (branch 3 lo (use 60))) (use 60)) (use 60)) (use 60)))) (use 60)) (use 60)) (branch 3 (use 81) (use 60))) (branch 1 (use 81) (branch 3 (use 60) (use 81))))) lo)) lo) lo) lo)⟩,
  ⟨(1,10642),76,93,⟨36,61,75⟩,(branch 0 (branch 2 (branch 4 (branch 0 (branch 4 lo (branch 1 (branch 4 (use 184) (branch 1 lo (use 273))) (branch 3 (use 60) (branch 1 lo (use 60))))) (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 (branch 4 (branch 4 hi (use 240)) (use 240)) (use 240)) (branch 3 (use 17) (use 304))) (use 12)) (use 192)) (branch 3 (branch 4 (use 184) (branch 3 (use 76) (use 60))) (use 192))) (branch 5 (branch 2 (use 113) (branch 1 (branch 4 lo (use 113)) (use 113))) (branch 1 (branch 4 (use 184) (branch 5 (branch 2 (use 93) (use 269)) (use 113))) (branch 1 (branch 4 lo (branch 3 (use 221) lo)) (branch 1 (use 113) (branch 3 lo (use 269)))))))) lo) lo) lo)⟩,
  ⟨(1,10938),78,95,⟨16,49,91⟩,(branch 0 (branch 2 (branch 4 (branch 0 (branch 4 lo (branch 1 lo lo)) (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 (branch 4 (branch 4 (branch 2 (branch 2 (branch 4 hi (use 0)) (use 0)) (use 0)) (use 0)) (use 0)) (branch 1 (branch 4 (use 288) (use 0)) (use 0))) (use 81)) (use 81)) (use 113)) (branch 3 (branch 4 (branch 2 (branch 2 (branch 5 (use 145) (use 312)) (use 44)) (use 252)) (branch 3 (use 76) (use 252))) (branch 1 (branch 4 (use 113) (use 29)) (branch 3 (use 113) (use 76))))) (branch 5 (branch 2 (branch 4 (use 128) (use 29)) (branch 1 (branch 4 lo (use 29)) (use 29))) (branch 1 (branch 4 (branch 4 (branch 4 (branch 4 (use 273) (use 125)) (use 125)) (use 76)) (use 76)) (branch 1 (branch 4 lo (use 76)) (use 76)))))) lo) lo) lo)⟩,
  ⟨(1,14422),78,96,⟨30,61,99⟩,(branch 0 (branch 2 (branch 4 (branch 0 (branch 4 lo (branch 1 lo lo)) (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 (branch 4 (branch 4 (branch 2 (branch 2 (branch 4 hi (use 0)) (use 0)) (use 0)) (use 0)) (branch 5 (use 224) (use 17))) (branch 1 (use 288) (use 192))) (use 81)) (use 81)) (use 113)) (branch 3 (branch 4 (branch 2 (branch 2 (use 184) (use 252)) (use 252)) (branch 3 (use 76) (use 252))) (use 113))) (branch 5 (branch 2 (branch 4 (use 192) (use 29)) (branch 1 (branch 4 lo (use 29)) (use 29))) (branch 1 (branch 4 (branch 4 (branch 4 (use 273) (use 332)) (use 332)) (branch 5 (use 93) (use 76))) (branch 1 (branch 4 lo (use 93)) (branch 1 (use 76) (use 93))))))) lo) lo) lo)⟩,
  ⟨(1,15409),80,98,⟨71,72,72⟩,(branch 0 (branch 2 (branch 4 (branch 0 (branch 4 lo (branch 1 lo lo)) (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 (branch 4 (branch 4 (branch 2 (branch 2 (branch 4 (branch 2 (branch 4 (branch 4 (branch 4 (branch 4 (branch 2 hi (use 12)) (use 12)) (use 12)) (use 12)) (use 12)) (use 12)) (use 12)) (use 12)) (use 12)) (use 12)) (use 12)) (use 12)) (use 12)) (use 12)) (branch 1 (use 81) (use 60))) (branch 3 (branch 4 (branch 2 (branch 2 (branch 5 (use 184) (branch 3 (use 60) (branch 1 (branch 4 (branch 2 (branch 0 (use 60) (branch 3 lo (use 60))) (use 60)) (use 60)) (use 60)))) (branch 5 (use 81) (use 60))) (branch 3 (use 81) (branch 1 (use 60) (use 81)))) (branch 3 (use 81) (branch 3 (use 60) (use 81)))) (branch 1 (use 81) (branch 3 (branch 4 (use 60) (use 81)) (use 81))))) (branch 5 (branch 2 (use 81) (branch 1 (branch 4 lo (use 60)) (use 81))) (branch 1 (branch 4 (use 184) (branch 5 (use 60) (use 81))) (branch 1 (branch 4 lo (use 60)) (branch 1 (use 81) (use 60))))))) lo) lo) lo)⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem coverBatch22_ok : coverBatch22.all Entry.valid := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def coverBatch23 : List Entry := [
  ⟨(1,15618),78,96,⟨28,65,103⟩,(branch 0 (branch 2 (branch 4 (branch 0 (branch 4 lo (branch 1 lo lo)) (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 (branch 4 (branch 4 (branch 4 (branch 2 (branch 2 (branch 4 hi (use 0)) (use 0)) (use 0)) (use 0)) (branch 5 (use 224) (use 17))) (branch 1 (use 288) (use 192))) (use 81)) (use 81)) (use 113)) (branch 3 (branch 4 (branch 2 (branch 2 (use 184) (use 236)) (use 252)) (branch 3 (use 76) (use 252))) (use 113))) (branch 5 (branch 2 (branch 4 (use 192) (use 29)) (branch 1 (branch 4 lo (use 29)) (use 29))) (branch 1 (branch 4 (branch 4 (branch 4 (use 273) (use 76)) (use 76)) (use 76)) (branch 1 (branch 4 lo (use 93)) (use 76)))))) lo) lo) lo)⟩,
  ⟨(2,5),71,73,⟨1,0,2⟩,(branch 0 (branch 2 (branch 4 (branch 0 (use 64) (branch 1 (branch 4 hi (use 64)) (use 64))) lo) lo) lo)⟩,
  ⟨(2,10),71,74,⟨0,1,3⟩,(branch 0 (branch 2 (branch 4 (branch 0 (use 64) (branch 1 (branch 4 hi (use 345)) (use 64))) lo) lo) lo)⟩,
  ⟨(2,14),71,74,⟨2,1,3⟩,(branch 0 (branch 2 (branch 4 (branch 0 (use 64) (branch 1 (branch 4 hi (use 64)) (use 64))) lo) lo) lo)⟩,
  ⟨(2,21),71,74,⟨1,2,4⟩,(branch 0 (branch 2 (branch 4 (branch 0 (use 64) (branch 1 (branch 4 hi (use 64)) (use 64))) lo) lo) lo)⟩,
  ⟨(2,22),71,74,⟨2,3,3⟩,(branch 0 (branch 2 (branch 4 (branch 0 (use 96) (branch 1 (branch 4 hi (use 96)) (use 96))) lo) lo) lo)⟩,
  ⟨(2,30),71,74,⟨2,1,5⟩,(branch 0 (branch 2 (branch 4 (branch 0 (use 64) (branch 1 (branch 4 hi (use 64)) (use 64))) lo) lo) lo)⟩,
  ⟨(2,37),71,75,⟨1,0,6⟩,(branch 0 (branch 2 (branch 4 (branch 0 (use 64) (branch 1 (branch 4 hi (use 64)) (use 64))) lo) lo) lo)⟩,
  ⟨(2,42),71,75,⟨4,1,5⟩,(branch 0 (branch 2 (branch 4 (branch 0 (use 64) (branch 1 (branch 4 hi (use 64)) (use 64))) lo) lo) lo)⟩,
  ⟨(2,58),71,75,⟨0,3,7⟩,(branch 0 (branch 2 (branch 4 (branch 0 (use 345) (branch 1 (branch 4 hi (use 345)) (use 345))) lo) lo) lo)⟩,
  ⟨(2,61),71,75,⟨5,0,6⟩,(branch 0 (branch 2 (branch 4 (branch 0 (use 64) (branch 1 (branch 4 hi (use 64)) (use 64))) lo) lo) lo)⟩,
  ⟨(2,73),71,75,⟨3,0,8⟩,(branch 0 (branch 2 (branch 4 (branch 0 (use 64) (branch 1 (branch 4 hi (use 64)) (use 64))) lo) lo) lo)⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem coverBatch23_ok : coverBatch23.all Entry.valid := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def coverBatch24 : List Entry := [
  ⟨(2,77),71,75,⟨3,2,8⟩,(branch 0 (branch 2 (branch 4 (branch 0 (use 64) (branch 1 (branch 4 hi (use 64)) (use 64))) lo) lo) lo)⟩,
  ⟨(2,78),71,75,⟨2,5,7⟩,(branch 0 (branch 2 (branch 4 (branch 0 (use 345) (branch 1 (branch 4 hi (use 96)) (use 96))) lo) lo) lo)⟩,
  ⟨(2,93),71,75,⟨5,2,8⟩,(branch 0 (branch 2 (branch 4 (branch 0 (use 64) (branch 1 (branch 4 hi (use 64)) (use 64))) lo) lo) lo)⟩,
  ⟨(2,94),71,75,⟨2,3,9⟩,(branch 0 (branch 2 (branch 4 (branch 0 (use 64) (branch 1 (branch 4 hi (use 64)) (use 64))) lo) lo) lo)⟩,
  ⟨(2,105),75,80,⟨1,2,10⟩,(branch 0 (branch 2 (branch 4 (branch 0 (use 64) (branch 1 (branch 4 (branch 4 hi (use 360)) (use 64)) (use 64))) lo) lo) lo)⟩,
  ⟨(2,106),75,80,⟨0,5,9⟩,(branch 0 (branch 2 (branch 4 (branch 0 (use 345) (branch 1 (branch 4 (branch 4 hi (use 345)) (use 81)) (use 81))) lo) lo) lo)⟩,
  ⟨(2,109),75,80,⟨3,0,10⟩,(branch 0 (branch 2 (branch 4 (branch 0 (use 64) (branch 1 (branch 4 (branch 4 hi (use 64)) (use 64)) (use 64))) lo) lo) lo)⟩,
  ⟨(2,130),75,80,⟨0,3,11⟩,(branch 0 (branch 2 (branch 4 (branch 0 (use 64) (branch 1 (branch 4 (branch 4 hi (use 345)) (use 345)) (use 64))) lo) lo) lo)⟩,
  ⟨(2,142),75,80,⟨6,5,9⟩,(branch 0 (branch 2 (branch 4 (branch 0 (branch 4 (use 0) (use 64)) (branch 1 (branch 4 (branch 4 hi (use 64)) (use 64)) (use 64))) lo) lo) lo)⟩,
  ⟨(2,165),75,80,⟨1,8,10⟩,(branch 0 (branch 2 (branch 4 (branch 0 (use 345) (branch 1 (branch 4 (branch 4 hi (use 96)) (use 96)) (use 96))) lo) lo) lo)⟩,
  ⟨(2,166),75,80,⟨6,3,11⟩,(branch 0 (branch 2 (branch 4 (branch 0 (use 64) (branch 1 (branch 4 (branch 4 hi (use 64)) (use 64)) (use 64))) lo) lo) lo)⟩,
  ⟨(2,186),75,80,⟨4,1,13⟩,(branch 0 (branch 2 (branch 4 (branch 0 (use 64) (branch 1 (branch 4 (branch 4 hi (use 64)) (use 64)) (use 64))) lo) lo) lo)⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem coverBatch24_ok : coverBatch24.all Entry.valid := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def coverBatch25 : List Entry := [
  ⟨(2,197),75,80,⟨1,0,14⟩,(branch 0 (branch 2 (branch 4 (branch 0 (use 64) (branch 1 (branch 4 (branch 4 hi (use 64)) (use 64)) (use 64))) lo) lo) lo)⟩,
  ⟨(2,210),75,80,⟨4,5,13⟩,(branch 0 (branch 2 (branch 4 (branch 0 (use 64) (branch 1 (branch 4 (branch 4 hi (use 360)) (use 64)) (use 64))) lo) lo) lo)⟩,
  ⟨(2,213),75,80,⟨1,4,14⟩,(branch 0 (branch 2 (branch 4 (branch 0 (use 64) (branch 1 (branch 4 (branch 4 hi (use 345)) (use 64)) (use 64))) lo) lo) lo)⟩,
  ⟨(2,217),75,80,⟨3,8,12⟩,(branch 0 (branch 2 (branch 4 (branch 0 (use 345) (branch 1 (branch 4 (branch 4 hi (use 96)) (use 96)) (use 96))) lo) lo) lo)⟩,
  ⟨(2,238),75,80,⟨2,3,15⟩,(branch 0 (branch 2 (branch 4 (branch 0 (use 64) (branch 1 (branch 4 (branch 4 hi (use 360)) (use 64)) (use 64))) lo) lo) lo)⟩,
  ⟨(2,253),75,80,⟨3,10,12⟩,(branch 0 (branch 2 (branch 4 (branch 0 (branch 4 (use 153) (use 81)) (branch 1 (branch 4 (branch 4 hi (use 96)) (use 96)) (use 96))) lo) lo) lo)⟩,
  ⟨(2,281),75,81,⟨3,4,16⟩,(branch 0 (branch 2 (branch 4 (branch 0 (use 64) (branch 1 (branch 4 (branch 4 hi (use 360)) (use 64)) (use 64))) lo) lo) lo)⟩,
  ⟨(2,298),75,81,⟨0,3,17⟩,(branch 0 (branch 2 (branch 4 (branch 0 (use 64) (branch 1 (branch 4 (branch 4 hi (use 345)) (use 64)) (use 64))) lo) lo) lo)⟩,
  ⟨(2,301),75,81,⟨3,6,16⟩,(branch 0 (branch 2 (branch 4 (branch 0 (use 64) (branch 1 (branch 4 (branch 4 hi (use 360)) (use 64)) (use 64))) lo) lo) lo)⟩,
  ⟨(2,310),75,81,⟨2,9,15⟩,(branch 0 (branch 2 (branch 4 (branch 0 (use 345) (branch 1 (branch 4 (branch 4 hi (use 96)) (use 96)) (use 96))) lo) lo) lo)⟩,
  ⟨(2,322),75,81,⟨4,9,15⟩,(branch 0 (branch 2 (branch 4 (branch 0 (use 345) (branch 1 (branch 4 (branch 4 hi (use 96)) (use 96)) (use 96))) lo) lo) lo)⟩,
  ⟨(2,337),75,81,⟨3,2,18⟩,(branch 0 (branch 2 (branch 4 (branch 0 (use 64) (branch 1 (branch 4 (branch 4 hi (use 64)) (use 64)) (use 64))) lo) lo) lo)⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem coverBatch25_ok : coverBatch25.all Entry.valid := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def coverBatch26 : List Entry := [
  ⟨(2,345),75,81,⟨5,8,16⟩,(branch 0 (branch 2 (branch 4 (branch 0 (use 64) (branch 1 (branch 4 (branch 4 hi (use 96)) (use 64)) (use 64))) lo) lo) lo)⟩,
  ⟨(2,370),75,81,⟨0,3,19⟩,(branch 0 (branch 2 (branch 4 (branch 0 (use 64) (branch 1 (branch 4 (branch 4 hi (use 345)) (use 64)) (use 64))) lo) lo) lo)⟩,
  ⟨(2,394),75,81,⟨12,5,15⟩,(branch 0 (branch 2 (branch 4 (branch 0 (branch 4 (use 0) (use 64)) (branch 1 (branch 4 (branch 4 hi (use 64)) (use 64)) (use 64))) lo) lo) lo)⟩,
  ⟨(2,409),75,81,⟨3,0,20⟩,(branch 0 (branch 2 (branch 4 (branch 0 (use 64) (branch 1 (branch 4 (branch 4 hi (use 64)) (use 64)) (use 64))) lo) lo) lo)⟩,
  ⟨(2,442),75,81,⟨0,1,21⟩,(branch 0 (branch 2 (branch 4 (branch 0 (use 64) (branch 1 (branch 4 (branch 4 hi (use 345)) (use 64)) (use 64))) lo) lo) lo)⟩,
  ⟨(2,462),75,81,⟨2,13,17⟩,(branch 0 (branch 2 (branch 4 (branch 0 (use 345) (branch 1 (branch 4 (branch 4 hi (use 96)) (use 96)) (use 96))) lo) lo) lo)⟩,
  ⟨(2,466),75,81,⟨0,5,21⟩,(branch 0 (branch 2 (branch 4 (branch 0 (use 64) (branch 1 (branch 4 (branch 4 hi (use 345)) (use 64)) (use 64))) lo) lo) lo)⟩,
  ⟨(2,478),75,81,⟨6,1,21⟩,(branch 0 (branch 2 (branch 4 (branch 0 (use 64) (branch 1 (branch 4 (branch 4 hi (use 64)) (use 64)) (use 64))) lo) lo) lo)⟩,
  ⟨(2,514),75,81,⟨8,3,21⟩,(branch 0 (branch 2 (branch 4 (branch 0 (use 64) (branch 1 (branch 4 (branch 4 hi (use 64)) (use 64)) (use 64))) lo) lo) lo)⟩,
  ⟨(2,517),75,81,⟨9,6,20⟩,(branch 0 (branch 2 (branch 4 (branch 0 (use 64) (branch 1 (branch 4 (branch 4 hi (use 64)) (use 64)) (use 64))) lo) lo) lo)⟩,
  ⟨(2,538),71,78,⟨0,3,23⟩,(branch 0 (branch 2 (branch 4 (branch 0 (use 64) (branch 1 (branch 4 (branch 4 hi (use 345)) (use 64)) (use 64))) lo) lo) lo)⟩,
  ⟨(2,553),71,78,⟨3,12,20⟩,(branch 0 (branch 2 (branch 4 (branch 0 (use 345) (branch 1 (branch 4 (branch 4 hi (use 96)) (use 96)) (use 96))) lo) lo) lo)⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem coverBatch26_ok : coverBatch26.all Entry.valid := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def coverBatch27 : List Entry := [
  ⟨(2,554),71,78,⟨0,5,23⟩,(branch 0 (branch 2 (branch 4 (branch 0 (use 64) (branch 1 (branch 4 (branch 4 hi (use 345)) (use 64)) (use 64))) lo) lo) lo)⟩,
  ⟨(2,613),71,78,⟨1,6,24⟩,(branch 0 (branch 2 (branch 4 (branch 0 (use 64) (branch 1 (branch 4 (branch 4 hi (use 345)) (use 64)) (use 64))) lo) lo) lo)⟩,
  ⟨(2,669),71,78,⟨11,8,22⟩,(branch 0 (branch 2 (branch 4 (branch 0 (use 64) (branch 1 (branch 4 (branch 4 hi (use 64)) (use 64)) (use 64))) lo) lo) lo)⟩,
  ⟨(2,730),71,78,⟨0,1,27⟩,(branch 0 (branch 2 (branch 4 (branch 0 (use 64) (branch 1 (branch 4 (branch 4 hi (use 345)) (use 64)) (use 64))) lo) lo) lo)⟩,
  ⟨(2,742),71,78,⟨2,3,27⟩,(branch 0 (branch 2 (branch 4 (branch 0 (use 64) (branch 1 (branch 4 (branch 4 hi (use 360)) (use 64)) (use 64))) lo) lo) lo)⟩,
  ⟨(2,757),71,78,⟨9,0,26⟩,(branch 0 (branch 2 (branch 4 (branch 0 (use 64) (branch 1 (branch 4 (branch 4 hi (use 64)) (use 64)) (use 64))) lo) lo) lo)⟩,
  ⟨(2,777),71,78,⟨1,10,26⟩,(branch 0 (branch 2 (branch 4 (branch 0 (use 64) (branch 1 (branch 4 (branch 4 hi (use 345)) (use 345)) (use 64))) lo) lo) lo)⟩,
  ⟨(2,814),71,78,⟨2,9,27⟩,(branch 0 (branch 2 (branch 4 (branch 0 (use 64) (branch 1 (branch 4 (branch 4 hi (use 345)) (use 64)) (use 64))) lo) lo) lo)⟩,
  ⟨(2,862),71,78,⟨18,3,23⟩,(branch 0 (branch 2 (branch 4 (branch 0 (use 64) (branch 1 (branch 4 (branch 4 hi (use 0)) (use 64)) (use 64))) lo) lo) lo)⟩,
  ⟨(2,886),71,78,⟨6,3,29⟩,(branch 0 (branch 2 (branch 4 (branch 0 (use 64) (branch 1 (branch 4 (branch 4 hi (use 64)) (use 64)) (use 64))) lo) lo) lo)⟩,
  ⟨(2,898),71,78,⟨0,13,27⟩,(branch 0 (branch 2 (branch 4 (branch 0 (use 345) (branch 1 (branch 4 (branch 4 hi (use 345)) (use 81)) (use 81))) lo) lo) lo)⟩,
  ⟨(2,901),71,78,⟨1,0,30⟩,(branch 0 (branch 2 (branch 4 (branch 0 (use 64) (branch 1 (branch 4 (branch 4 hi (use 64)) (use 64)) (use 64))) lo) lo) lo)⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem coverBatch27_ok : coverBatch27.all Entry.valid := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def coverBatch28 : List Entry := [
  ⟨(2,994),71,79,⟨12,3,29⟩,(branch 0 (branch 2 (branch 4 (branch 0 (use 64) (branch 1 (branch 4 (branch 4 hi (use 64)) (use 64)) (use 64))) lo) lo) lo)⟩,
  ⟨(2,1045),71,79,⟨1,12,30⟩,(branch 0 (branch 2 (branch 4 (branch 0 (use 345) (branch 1 (branch 4 (branch 4 hi (use 345)) (use 345)) (use 345))) lo) lo) lo)⟩,
  ⟨(2,1054),71,79,⟨6,17,27⟩,(branch 0 (branch 2 (branch 4 (branch 0 (use 345) (branch 1 (branch 4 (branch 4 hi (use 96)) (use 96)) (use 96))) lo) lo) lo)⟩,
  ⟨(2,1081),71,79,⟨9,10,30⟩,(branch 0 (branch 2 (branch 4 (branch 0 (use 64) (branch 1 (branch 4 (branch 4 hi (use 360)) (use 64)) (use 64))) lo) lo) lo)⟩,
  ⟨(2,1110),71,79,⟨10,7,31⟩,(branch 0 (branch 2 (branch 4 (branch 0 (use 64) (branch 1 (branch 4 (branch 4 hi (use 64)) (use 64)) (use 64))) lo) lo) lo)⟩,
  ⟨(2,1149),71,79,⟨5,10,32⟩,(branch 0 (branch 2 (branch 4 (branch 0 (use 64) (branch 1 (branch 4 (branch 4 hi (use 360)) (use 64)) (use 64))) lo) lo) lo)⟩,
  ⟨(2,1222),71,79,⟨6,15,31⟩,(branch 0 (branch 2 (branch 4 (branch 0 (use 64) (branch 1 (branch 4 (branch 4 hi (use 96)) (use 64)) (use 64))) lo) lo) lo)⟩,
  ⟨(2,1282),71,79,⟨12,7,33⟩,(branch 0 (branch 2 (branch 4 (branch 0 (use 64) (branch 1 (branch 4 (branch 4 hi (use 64)) (use 64)) (use 64))) lo) lo) lo)⟩,
  ⟨(2,1290),71,79,⟨4,7,35⟩,(branch 0 (branch 2 (branch 4 (branch 0 (use 64) (branch 1 (branch 4 (branch 4 hi (use 360)) (use 64)) (use 64))) lo) lo) lo)⟩,
  ⟨(2,1393),71,79,⟨3,22,30⟩,(branch 0 (branch 2 (branch 4 (branch 0 (use 345) (branch 1 (branch 4 (branch 4 hi (use 96)) (use 96)) (use 96))) lo) lo) lo)⟩,
  ⟨(2,1465),71,79,⟨5,12,36⟩,(branch 0 (branch 2 (branch 4 (branch 0 (use 64) (branch 1 (branch 4 (branch 4 hi (use 360)) (use 64)) (use 64))) lo) lo) lo)⟩,
  ⟨(2,1582),71,79,⟨6,5,39⟩,(branch 0 (branch 2 (branch 4 (branch 0 (use 64) (branch 1 (branch 4 (branch 4 hi (use 64)) (use 64)) (use 64))) lo) lo) lo)⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem coverBatch28_ok : coverBatch28.all Entry.valid := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def coverBatch29 : List Entry := [
  ⟨(2,1597),71,79,⟨3,12,38⟩,(branch 0 (branch 2 (branch 4 (branch 0 (use 64) (branch 1 (branch 4 (branch 4 hi (use 345)) (use 64)) (use 64))) lo) lo) lo)⟩,
  ⟨(2,1605),71,79,⟨1,2,40⟩,(branch 0 (branch 2 (branch 4 (branch 0 (use 64) (branch 1 (branch 4 (branch 4 hi (use 360)) (use 64)) (use 64))) lo) lo) lo)⟩,
  ⟨(2,1645),71,79,⟨3,6,40⟩,(branch 0 (branch 2 (branch 4 (branch 0 (use 64) (branch 1 (branch 4 (branch 4 hi (use 360)) (use 64)) (use 64))) lo) lo) lo)⟩,
  ⟨(2,1714),71,80,⟨12,7,39⟩,(branch 0 (branch 2 (branch 4 (branch 0 (use 64) (branch 1 (branch 4 (branch 4 hi (use 64)) (use 64)) (use 64))) lo) lo) lo)⟩,
  ⟨(2,1726),71,80,⟨6,3,41⟩,(branch 0 (branch 2 (branch 4 (branch 0 (use 64) (branch 1 (branch 4 (branch 4 hi (use 64)) (use 64)) (use 64))) lo) lo) lo)⟩,
  ⟨(2,1933),71,80,⟨3,18,40⟩,(branch 0 (branch 2 (branch 4 (branch 0 (use 345) (branch 1 (branch 4 (branch 4 hi (use 345)) (use 96)) (use 96))) lo) lo) lo)⟩,
  ⟨(2,2086),71,80,⟨6,5,45⟩,(branch 0 (branch 2 (branch 4 (branch 0 (use 64) (branch 1 (branch 4 (branch 4 hi (use 64)) (use 64)) (use 64))) lo) lo) lo)⟩,
  ⟨(2,2202),71,80,⟨8,17,43⟩,(branch 0 (branch 2 (branch 4 (branch 0 (use 64) (branch 1 (branch 4 (branch 4 hi (use 360)) (use 64)) (use 64))) lo) lo) lo)⟩,
  ⟨(2,2290),71,80,⟨0,9,47⟩,(branch 0 (branch 2 (branch 4 (branch 0 (use 64) (branch 1 (branch 4 (branch 4 hi (use 345)) (use 64)) (use 64))) lo) lo) lo)⟩,
  ⟨(2,2370),71,80,⟨8,25,41⟩,(branch 0 (branch 2 (branch 4 (branch 0 (use 345) (branch 1 (branch 4 (branch 4 hi (use 96)) (use 96)) (use 96))) lo) lo) lo)⟩,
  ⟨(2,2382),71,80,⟨2,13,47⟩,(branch 0 (branch 2 (branch 4 (branch 0 (use 64) (branch 1 (branch 4 (branch 4 hi (use 345)) (use 64)) (use 64))) lo) lo) lo)⟩,
  ⟨(2,2446),71,80,⟨6,3,49⟩,(branch 0 (branch 2 (branch 4 (branch 0 (use 64) (branch 1 (branch 4 (branch 4 hi (use 64)) (use 64)) (use 64))) lo) lo) lo)⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem coverBatch29_ok : coverBatch29.all Entry.valid := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def coverBatch30 : List Entry := [
  ⟨(2,2557),71,80,⟨3,28,42⟩,(branch 0 (branch 2 (branch 4 (branch 0 (use 345) (branch 1 (branch 4 (branch 4 hi (use 360)) (use 96)) (use 81))) lo) lo) lo)⟩,
  ⟨(2,2626),71,80,⟨0,5,51⟩,(branch 0 (branch 2 (branch 4 (branch 0 (use 64) (branch 1 (branch 4 (branch 4 hi (use 345)) (use 64)) (use 64))) lo) lo) lo)⟩,
  ⟨(2,2710),71,81,⟨10,3,51⟩,(branch 0 (branch 2 (branch 4 (branch 0 (use 64) (branch 1 (branch 4 (branch 4 hi (use 64)) (use 64)) (use 64))) lo) lo) lo)⟩,
  ⟨(2,3178),71,81,⟨8,33,45⟩,(branch 0 (branch 2 (branch 4 (branch 0 (use 345) (branch 1 (branch 4 (branch 4 hi (use 96)) (use 96)) (use 96))) lo) lo) lo)⟩,
  ⟨(2,3742),71,81,⟨6,15,59⟩,(branch 0 (branch 2 (branch 4 (branch 0 (use 64) (branch 1 (branch 4 (branch 4 hi (use 345)) (use 64)) (use 64))) lo) lo) lo)⟩,
  ⟨(2,3781),71,81,⟨9,10,60⟩,(branch 0 (branch 2 (branch 4 (branch 0 (use 64) (branch 1 (branch 4 (branch 4 hi (use 360)) (use 64)) (use 64))) lo) lo) lo)⟩,
  ⟨(2,3790),71,81,⟨6,27,55⟩,(branch 0 (branch 2 (branch 4 (branch 0 (use 345) (branch 1 (branch 4 (branch 4 hi (use 345)) (use 96)) (use 96))) lo) lo) lo)⟩,
  ⟨(2,3817),71,81,⟨1,30,54⟩,(branch 0 (branch 2 (branch 4 (branch 0 (use 345) (branch 1 (branch 4 (branch 4 hi (use 345)) (use 81)) (use 81))) lo) lo) lo)⟩,
  ⟨(2,4282),75,86,⟨12,13,63⟩,(branch 0 (branch 2 (branch 4 (branch 0 (use 64) (branch 1 (branch 4 (branch 4 (branch 4 hi (use 360)) (use 360)) (use 64)) (use 64))) lo) lo) lo)⟩,
  ⟨(2,4342),75,86,⟨2,33,57⟩,(branch 0 (branch 2 (branch 4 (branch 0 (use 345) (branch 1 (branch 4 (branch 4 (branch 4 hi (use 345)) (use 345)) (use 81)) (use 81))) lo) lo) lo)⟩,
  ⟨(2,4474),75,86,⟨0,35,57⟩,(branch 0 (branch 2 (branch 4 (branch 0 (use 345) (branch 1 (branch 4 (branch 4 (branch 4 hi (use 345)) (use 345)) (use 81)) (use 81))) lo) lo) lo)⟩,
  ⟨(2,5026),75,86,⟨12,11,69⟩,(branch 0 (branch 2 (branch 4 (branch 0 (use 64) (branch 1 (branch 4 (branch 4 (branch 4 hi (use 64)) (use 64)) (use 64)) (use 64))) lo) lo) lo)⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem coverBatch30_ok : coverBatch30.all Entry.valid := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def coverBatch31 : List Entry := [
  ⟨(2,5338),75,86,⟨0,37,63⟩,(branch 0 (branch 2 (branch 4 (branch 0 (use 345) (branch 1 (branch 4 (branch 4 (branch 4 hi (use 345)) (use 345)) (use 81)) (use 81))) lo) lo) lo)⟩,
  ⟨(2,6610),71,83,⟨0,43,69⟩,(branch 0 (branch 2 (branch 4 (branch 0 (use 345) (branch 1 (branch 4 (branch 4 (branch 4 hi (use 345)) (use 345)) (use 81)) (use 81))) lo) lo) lo)⟩,
  ⟨(2,6745),71,83,⟨9,42,70⟩,(branch 0 (branch 2 (branch 4 (branch 0 (use 345) (branch 1 (branch 4 (branch 4 (branch 4 hi (use 352)) (use 96)) (use 96)) (use 96))) lo) lo) lo)⟩,
  ⟨(2,7870),71,83,⟨6,47,75⟩,(branch 0 (branch 2 (branch 4 (branch 0 (use 345) (branch 1 (branch 4 (branch 4 (branch 4 hi (use 360)) (use 360)) (use 96)) (use 81))) lo) lo) lo)⟩,
  ⟨(2,8422),45,57,⟨22,63,63⟩,(branch 0 (branch 2 (branch 4 (branch 0 (use 96) hi) (branch 3 (use 0) (use 81))) (use 113)) (branch 4 (branch 4 (branch 4 (use 81) lo) lo) lo))⟩,
  ⟨(2,9262),71,84,⟨10,51,81⟩,(branch 0 (branch 2 (branch 4 (branch 0 (use 345) (branch 1 (branch 4 (branch 4 (branch 4 hi (use 352)) (use 96)) (use 96)) (use 96))) lo) lo) lo)⟩,
  ⟨(2,9781),71,84,⟨9,22,96⟩,(branch 0 (branch 2 (branch 4 (branch 0 (use 64) (branch 1 (branch 4 (branch 4 (branch 4 hi (use 360)) (use 360)) (use 64)) (use 64))) lo) lo) lo)⟩,
  ⟨(2,11869),71,85,⟨13,6,108⟩,(branch 0 (branch 2 (branch 4 (branch 0 (use 64) (branch 1 (branch 4 (branch 4 (branch 4 hi (use 64)) (use 64)) (use 64)) (use 64))) lo) lo) lo)⟩,
  ⟨(2,12433),71,85,⟨9,56,96⟩,(branch 0 (branch 2 (branch 4 (branch 0 (use 345) (branch 1 (branch 4 (branch 4 (branch 4 hi (use 360)) (use 360)) (use 96)) (use 81))) lo) lo) lo)⟩,
  ⟨(2,13402),71,85,⟨24,55,99⟩,(branch 0 (branch 2 (branch 4 (branch 0 (use 345) (branch 1 (branch 4 (branch 4 (branch 4 hi (use 96)) (use 96)) (use 96)) (use 96))) lo) lo) lo)⟩,
  ⟨(2,14893),71,85,⟨27,50,108⟩,(branch 0 (branch 2 (branch 4 (branch 0 (use 64) (branch 1 (branch 4 (branch 4 (branch 4 hi (use 96)) (use 96)) (use 64)) (use 64))) lo) lo) lo)⟩,
  ⟨(2,25582),71,87,⟨2,63,147⟩,(branch 0 (branch 2 (branch 4 (branch 0 (use 345) (branch 1 (branch 4 (branch 4 (branch 4 (branch 2 hi (use 360)) (use 345)) (use 345)) (use 345)) (use 345))) lo) lo) lo)⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem coverBatch31_ok : coverBatch31.all Entry.valid := by decide +kernel


private def Covered (xs : List (ℕ × ℕ)) : Prop :=
  ∀ t ∈ xs, NormalCase t.1 t.2 (cutoff t.1)

private lemma combine {xs ys : List (ℕ × ℕ)} (a : Covered xs) (b : Covered ys) :
    Covered (xs ++ ys) := by
  intro t ht
  rcases List.mem_append.mp ht with h|h
  · exact a t h
  · exact b t h

private theorem coverBatch0_cover : Covered (coverBatch0.map Entry.key) := all_cases _ coverBatch0_ok
private theorem coverBatch1_cover : Covered (coverBatch1.map Entry.key) := all_cases _ coverBatch1_ok
private theorem coverBatch2_cover : Covered (coverBatch2.map Entry.key) := all_cases _ coverBatch2_ok
private theorem coverBatch3_cover : Covered (coverBatch3.map Entry.key) := all_cases _ coverBatch3_ok
private theorem coverBatch4_cover : Covered (coverBatch4.map Entry.key) := all_cases _ coverBatch4_ok
private theorem coverBatch5_cover : Covered (coverBatch5.map Entry.key) := all_cases _ coverBatch5_ok
private theorem coverBatch6_cover : Covered (coverBatch6.map Entry.key) := all_cases _ coverBatch6_ok
private theorem coverBatch7_cover : Covered (coverBatch7.map Entry.key) := all_cases _ coverBatch7_ok
private theorem coverBatch8_cover : Covered (coverBatch8.map Entry.key) := all_cases _ coverBatch8_ok
private theorem coverBatch9_cover : Covered (coverBatch9.map Entry.key) := all_cases _ coverBatch9_ok
private theorem coverBatch10_cover : Covered (coverBatch10.map Entry.key) := all_cases _ coverBatch10_ok
private theorem coverBatch11_cover : Covered (coverBatch11.map Entry.key) := all_cases _ coverBatch11_ok
private theorem coverBatch12_cover : Covered (coverBatch12.map Entry.key) := all_cases _ coverBatch12_ok
private theorem coverBatch13_cover : Covered (coverBatch13.map Entry.key) := all_cases _ coverBatch13_ok
private theorem coverBatch14_cover : Covered (coverBatch14.map Entry.key) := all_cases _ coverBatch14_ok
private theorem coverBatch15_cover : Covered (coverBatch15.map Entry.key) := all_cases _ coverBatch15_ok
private theorem coverBatch16_cover : Covered (coverBatch16.map Entry.key) := all_cases _ coverBatch16_ok
private theorem coverBatch17_cover : Covered (coverBatch17.map Entry.key) := all_cases _ coverBatch17_ok
private theorem coverBatch18_cover : Covered (coverBatch18.map Entry.key) := all_cases _ coverBatch18_ok
private theorem coverBatch19_cover : Covered (coverBatch19.map Entry.key) := all_cases _ coverBatch19_ok
private theorem coverBatch20_cover : Covered (coverBatch20.map Entry.key) := all_cases _ coverBatch20_ok
private theorem coverBatch21_cover : Covered (coverBatch21.map Entry.key) := all_cases _ coverBatch21_ok
private theorem coverBatch22_cover : Covered (coverBatch22.map Entry.key) := all_cases _ coverBatch22_ok
private theorem coverBatch23_cover : Covered (coverBatch23.map Entry.key) := all_cases _ coverBatch23_ok
private theorem coverBatch24_cover : Covered (coverBatch24.map Entry.key) := all_cases _ coverBatch24_ok
private theorem coverBatch25_cover : Covered (coverBatch25.map Entry.key) := all_cases _ coverBatch25_ok
private theorem coverBatch26_cover : Covered (coverBatch26.map Entry.key) := all_cases _ coverBatch26_ok
private theorem coverBatch27_cover : Covered (coverBatch27.map Entry.key) := all_cases _ coverBatch27_ok
private theorem coverBatch28_cover : Covered (coverBatch28.map Entry.key) := all_cases _ coverBatch28_ok
private theorem coverBatch29_cover : Covered (coverBatch29.map Entry.key) := all_cases _ coverBatch29_ok
private theorem coverBatch30_cover : Covered (coverBatch30.map Entry.key) := all_cases _ coverBatch30_ok
private theorem coverBatch31_cover : Covered (coverBatch31.map Entry.key) := all_cases _ coverBatch31_ok

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem regular : ∀ t ∈ bad.drop 2, NormalCase t.1 t.2 (cutoff t.1) :=
  (combine (combine (combine (combine (combine coverBatch0_cover coverBatch1_cover) (combine coverBatch2_cover coverBatch3_cover)) (combine (combine coverBatch4_cover coverBatch5_cover) (combine coverBatch6_cover coverBatch7_cover))) (combine (combine (combine coverBatch8_cover coverBatch9_cover) (combine coverBatch10_cover coverBatch11_cover)) (combine (combine coverBatch12_cover coverBatch13_cover) (combine coverBatch14_cover coverBatch15_cover)))) (combine (combine (combine (combine coverBatch16_cover coverBatch17_cover) (combine coverBatch18_cover coverBatch19_cover)) (combine (combine coverBatch20_cover coverBatch21_cover) (combine coverBatch22_cover coverBatch23_cover))) (combine (combine (combine coverBatch24_cover coverBatch25_cover) (combine coverBatch26_cover coverBatch27_cover)) (combine (combine coverBatch28_cover coverBatch29_cover) (combine coverBatch30_cover coverBatch31_cover)))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem turn₀ : TurnOK 0 55 75 ⟨1,0,0⟩ true :=
  turn _ _ _ _ _ (branch 0 (branch 2 (branch 4 (branch 0 (branch 4 (branch 4 (fv 74 10 75 2 138 66) (branch 3 (use 66) (fv 74 10 75 2 130 66))) (branch 1 (use 66) (branch 3 (fv 74 2 75 2 130 66) (use 66)))) (branch 1 (branch 4 hi (branch 3 (branch 4 (branch 2 (branch 2 (branch 5 (use 138) (branch 3 hi (branch 1 (branch 4 (branch 2 (branch 0 hi (branch 3 (branch 4 (branch 4 (branch 2 (branch 2 (th 1 11 0 2) hi) hi) hi) hi) hi)) hi) hi) hi))) hi) hi) hi) hi)) (branch 5 (branch 2 (branch 4 (fv 74 10 130 2 130 66) (use 138)) (use 138)) (use 138)))) (branch 3 (branch 4 lo (branch 3 (branch 4 (use 11) (branch 1 lo (use 11))) (branch 4 (use 11) lo))) (branch 1 (branch 2 (use 66) (branch 3 (branch 4 lo (use 66)) (use 66))) (branch 3 (branch 3 (use 66) (branch 1 (branch 4 lo (fv 128 130 75 64 66 128)) (fv 128 130 66 64 66 138))) (branch 3 (use 66) (branch 1 (branch 4 lo (use 66)) (use 66))))))) (branch 5 (branch 2 (branch 2 (use 66) (branch 3 lo (use 66))) (branch 1 (use 75) (branch 3 lo (use 75)))) (branch 3 lo (branch 5 (branch 2 lo (use 11)) (use 11))))) (branch 4 (branch 4 (branch 4 (branch 4 (branch 4 (branch 2 (branch 2 (branch 5 (use 66) (th 75 138 66 130)) (branch 5 (use 66) (th 65 138 66 130))) (branch 3 (use 66) (branch 1 lo (use 66)))) lo) lo) lo) lo) lo)) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem turn₂ : TurnOK 2 65 75 ⟨0,1,1⟩ false :=
  turn _ _ _ _ _ (branch 0 (branch 2 (branch 4 (branch 0 (use 81) (branch 1 (branch 4 hi (branch 3 (branch 4 (branch 2 (th 16 0 1 17) hi) hi) hi)) (use 81))) (use 64)) (use 64)) (branch 4 (branch 4 (branch 4 (branch 4 (branch 4 (branch 2 (th 16 0 1 17) lo) lo) lo) lo) lo) lo)) (by decide) (by decide +kernel)

end MOAxis

namespace MOAxis

/-- An integral scaled rotation descends if all coordinates are multiples
of the scale. -/
private theorem divideTurn (s n : ℤ) (hs : s ≠ 0) (v : V)
    (hx : s ∣ v.x) (hy : s ∣ v.y) (hz : s ∣ v.z)
    (hn : norm v = s^2*n) : ∃ w : V, vmul s w = v ∧ norm w = n := by
  obtain ⟨x, hx⟩ := hx
  obtain ⟨y, hy⟩ := hy
  obtain ⟨z, hz⟩ := hz
  refine ⟨⟨x, y, z⟩, ?_, ?_⟩
  · change V.mk (s*x) (s*y) (s*z) = v
    rw [← hx, ← hy, ← hz]
  · rw [norm, hx, hy, hz] at hn
    apply mul_left_cancel₀ (pow_ne_zero 2 hs)
    simp only [norm]
    linear_combination hn

/-- At norm 0 or 2 modulo 3 some signed body diagonal has inner product
divisible by 3. Reflection in its perpendicular plane preserves the lattice
at this vector. -/
theorem r3exists (b c d : ℤ) (hr : (b^2+c^2+d^2)%3≠1) :
    ∃ (j : ℕ) (w : V), j < 4 ∧ vmul 3 w = r3map j ⟨b,c,d⟩ ∧ norm w = b^2 + c^2 + d^2 := by
  have check : ∀ x y z : ZMod 3, x^2+y^2+z^2 ≠ 1 →
      x+y+z = 0 ∨ x-y+z = 0 ∨ x+y-z = 0 ∨ x-y-z = 0 := by decide
  have h : ((b^2+c^2+d^2 : ℤ) : ZMod 3) ≠ 1 := by
    rw [ne_eq, ← Int.cast_one (R := ZMod 3), ZMod.intCast_eq_intCast_iff']
    norm_num at hr ⊢
    exact hr
  push_cast at h
  have options : (3:ℤ) ∣ b+c+d ∨ (3:ℤ) ∣ b-c+d ∨ (3:ℤ) ∣ b+c-d ∨ (3:ℤ) ∣ b-c-d := by
    have conv (x : ℤ) : (3 : ℤ) ∣ x ↔ (x : ZMod 3) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd x 3).symm
    simp only [conv]
    push_cast
    exact check b c d h
  have enough (j : ℕ) (hj : j < 4)
      (hx : 3 ∣ (r3map j ⟨b,c,d⟩).x) (hy : 3 ∣ (r3map j ⟨b,c,d⟩).y)
      (hz : 3 ∣ (r3map j ⟨b,c,d⟩).z) :
      ∃ (i : ℕ) (w : V), i < 4 ∧ vmul 3 w = r3map i ⟨b,c,d⟩ ∧ norm w = b^2+c^2+d^2 := by
    have hn : norm (r3map j ⟨b,c,d⟩) = 3^2*(b^2+c^2+d^2) := by
      interval_cases j <;> norm_num [r3map, signI, norm] <;> ring
    obtain ⟨w, hw, hw'⟩ := divideTurn 3 _ (by decide) _ hx hy hz hn
    exact ⟨j,w,hj,hw,hw'⟩
  rcases options with he|he|he|he
  · apply enough 0 (by decide) <;> norm_num [r3map, signI] <;> omega
  · apply enough 1 (by decide) <;> norm_num [r3map, signI] <;> omega
  · apply enough 2 (by decide) <;> norm_num [r3map, signI] <;> omega
  · apply enough 3 (by decide) <;> norm_num [r3map, signI] <;> omega

/-- When the norm is a square modulo 5, one coordinate pair admits an
integral turn by the 3-4-5 rotation or its inverse. -/
theorem r5exists (b c d : ℤ)
    (hr : (b^2+c^2+d^2)%5=0 ∨ (b^2+c^2+d^2)%5=1 ∨ (b^2+c^2+d^2)%5=4) :
    ∃ (k : ℕ) (w : V), k < 6 ∧ vmul 5 w = r5map k ⟨b,c,d⟩ ∧ norm w = b^2 + c^2 + d^2 := by
  have check : ∀ x y z : ZMod 5, x^2+y^2+z^2 = 0 ∨ x^2+y^2+z^2 = 1 ∨ x^2+y^2+z^2 = 4 →
      3*x+4*y = 0 ∨ 3*x-4*y = 0 ∨ 3*x+4*z = 0 ∨ 3*x-4*z = 0 ∨ 3*y+4*z = 0 ∨ 3*y-4*z = 0 := by
    decide +kernel
  have h : ((b^2+c^2+d^2 : ℤ) : ZMod 5) = 0 ∨ ((b^2+c^2+d^2 : ℤ) : ZMod 5) = 1 ∨
      ((b^2+c^2+d^2 : ℤ) : ZMod 5) = 4 := by
    rw [← Int.cast_zero (R := ZMod 5), ← Int.cast_one (R := ZMod 5), ← Int.cast_ofNat (R := ZMod 5) (n := 4)]
    simp only [ZMod.intCast_eq_intCast_iff']
    norm_num at hr ⊢
    exact hr
  push_cast at h
  have options : (5:ℤ) ∣ 3*b+4*c ∨ (5:ℤ) ∣ 3*b-4*c ∨ (5:ℤ) ∣ 3*b+4*d ∨ (5:ℤ) ∣ 3*b-4*d ∨
      (5:ℤ) ∣ 3*c+4*d ∨ (5:ℤ) ∣ 3*c-4*d := by
    have conv (x : ℤ) : (5 : ℤ) ∣ x ↔ (x : ZMod 5) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd x 5).symm
    simp only [conv]
    push_cast
    exact check b c d h
  have enough (j : ℕ) (hj : j < 6)
      (hx : 5 ∣ (r5map j ⟨b,c,d⟩).x) (hy : 5 ∣ (r5map j ⟨b,c,d⟩).y)
      (hz : 5 ∣ (r5map j ⟨b,c,d⟩).z) :
      ∃ (i : ℕ) (w : V), i < 6 ∧ vmul 5 w = r5map i ⟨b,c,d⟩ ∧ norm w = b^2+c^2+d^2 := by
    have hn : norm (r5map j ⟨b,c,d⟩) = 5^2*(b^2+c^2+d^2) := by
      interval_cases j <;> norm_num [r5map, signI, norm] <;> ring
    obtain ⟨w, hw, hw'⟩ := divideTurn 5 _ (by decide) _ hx hy hz hn
    exact ⟨j,w,hj,hw,hw'⟩
  rcases options with he|he|he|he|he|he
  · apply enough 0 (by decide) <;> norm_num [r5map, signI] <;> omega
  · apply enough 1 (by decide) <;> norm_num [r5map, signI] <;> omega
  · apply enough 2 (by decide) <;> norm_num [r5map, signI] <;> omega
  · apply enough 3 (by decide) <;> norm_num [r5map, signI] <;> omega
  · apply enough 4 (by decide) <;> norm_num [r5map, signI] <;> omega
  · apply enough 5 (by decide) <;> norm_num [r5map, signI] <;> omega

end MOAxis

section MOScalarSelection
namespace MOAxis

/-- An interval of width strictly greater than k contains k successive naturals.
The endpoints are specified by squared inequalities to avoid any rounding of real numbers. -/
private theorem window {p L H k : ℕ} (hlh : L < H) (hu : H < 100)
    (hlen : 10000 * k^2 < (H-L)^2 * p) :
    ∃ b : ℕ, ∀ i : Fin k, L^2*p < 10000*(b+i.val)^2 ∧
      10000*(b+i.val)^2 < H^2*p ∧ (b+i.val)^2 ≤ p := by
  let t := Nat.sqrt (L^2*p / 10000)
  have hlo : L^2*p < 10000*(t+1)^2 := by
    rw [mul_comm 10000, ← Nat.div_lt_iff_lt_mul (by decide : 0 < 10000)]
    exact Nat.lt_succ_sqrt' _
  have ht : 10000*t^2 ≤ L^2*p := by
    rw [mul_comm 10000, ← Nat.le_div_iff_mul_le (by decide : 0 < 10000), sq]
    exact Nat.sqrt_le _
  have hcross : 10000*t*k ≤ L*(H-L)*p := by
    apply (Nat.pow_le_pow_iff_left (by decide : (2 : ℕ) ≠ 0)).mp
    calc
      _ = (10000 * t^2)*(10000 * k^2) := by ring
      _ ≤ (L^2*p)*((H-L)^2*p) := Nat.mul_le_mul ht hlen.le
      _ = _ := by ring
  have hh : 10000*(t+k)^2 < H^2*p := by
    calc
      _ = 10000*t^2 + 2*(10000*t*k) + 10000*k^2 := by ring
      _ < L^2*p + 2*(L*(H-L)*p) + (H-L)^2*p := by omega
      _ = (L+(H-L))^2*p := by ring
      _ = _ := by rw [Nat.add_sub_of_le hlh.le]
  refine ⟨t+1, fun i => ?_⟩
  have hupp : 10000*(t+1+i.val)^2 < H^2*p :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)) hh
  refine ⟨lt_of_lt_of_le hlo (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)), hupp, ?_⟩
  have hle : H^2*p ≤ 10000*p := Nat.mul_le_mul_right p (Nat.pow_le_pow_left hu.le 2)
  omega

/-- Test the starting point modulo 60. The residual is computed as p + 59a² here,
so the finite calculation never subtracts natural numbers. -/
private theorem select_residue {p L H k : ℕ} (hlh : L < H) (hu : H < 100)
    (hlen : 10000 * k^2 < (H-L)^2 * p) (F : ℕ → Prop)
    (cover : ∀ n : Fin 60, ∃ i : Fin k, F ((p % 60 + 59*(n.val + i.val)^2) % 60)) :
    ∃ a : ℕ, L^2*p < 10000*a^2 ∧ 10000*a^2 < H^2*p ∧ F ((p-a^2)%60) := by
  obtain ⟨b, hb⟩ := window hlh hu hlen
  obtain ⟨i, hi⟩ := cover ⟨b % 60, Nat.mod_lt _ (by decide)⟩
  obtain ⟨hlo, hhi, his⟩ := hb i
  refine ⟨b+i.val, hlo, hhi, ?_⟩
  have heq : p - (b+i.val)^2 ≡ p % 60 + 59*(b%60 + i.val)^2 [MOD 60] := by
    have h : p - (b+i.val)^2 ≡ p + 59*(b+i.val)^2 [MOD 60] := by
      change _ % 60 = _ % 60
      rw [show p + 59*(b+i.val)^2 = (p - (b+i.val)^2) + 60*(b+i.val)^2 by omega,
        Nat.add_mul_mod_self_left]
    exact h.trans ((Nat.mod_modEq p 60).symm.add
      ((((Nat.mod_modEq b 60).symm.add_right i.val).pow 2).mul_left 59))
  exact heq.symm ▸ hi

theorem scalar_regular {p m cutoff L H : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hm : 0 < m)
    (hcut : cutoff^2 < p^2*m) (hlh : L < H) (hu : H < 100)
    (hwidth : 40000^2*m ≤ (H-L)^4*cutoff^2) :
    ∃ a : ℕ, L^2*p < 10000*a^2 ∧ 10000*a^2 < H^2*p ∧
      ((p-a^2)%4=1 ∨ (p-a^2)%4=2) := by
  have hlen : 10000*2^2 < (H-L)^2*p := by
    apply (Nat.pow_lt_pow_iff_left (by decide : (2 : ℕ) ≠ 0)).mp
    apply (Nat.mul_lt_mul_right hm).mp
    calc
      _ = 40000^2*m := by norm_num
      _ ≤ _ := hwidth
      _ < (H-L)^4*(p^2*m) :=
        Nat.mul_lt_mul_of_pos_left hcut (pow_pos (Nat.sub_pos_of_lt hlh) _)
      _ = _ := by ring
  have cover : ∀ r : Fin 60, r.val%2 = 1 → ∀ n : Fin 60, ∃ i : Fin 2,
      ((r.val + 59*(n.val + i.val)^2)%60)%4 = 1 ∨
      ((r.val + 59*(n.val + i.val)^2)%60)%4 = 2 := by decide +kernel
  have hpodd : (p%60)%2=1 := by rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 60)]
                                exact hp.eq_two_or_odd.resolve_left hp2
  obtain ⟨a, hlo, hhi, hg⟩ := select_residue hlh hu hlen (fun v => v%4=1 ∨ v%4=2)
    (cover ⟨p%60, Nat.mod_lt _ (by decide)⟩ hpodd)
  rw [Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 60)] at hg
  exact ⟨a, hlo, hhi, hg⟩

private theorem residue_coprime {p : ℕ} (hp : p.Prime) (hlarge : 14617 < p) :
    Nat.gcd (p % 60) 30 = 1 := by
  rw [Nat.ModEq.gcd_eq ((Nat.mod_modEq p 60).of_dvd (by decide : 30 ∣ 60))]
  exact (hp.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd (by decide) h; omega)).gcd_eq_one

theorem scalar_three {p : ℕ} (hp : p.Prime) (hlarge : 14617 < p) :
    ∃ a : ℕ, 65^2*p < 10000*a^2 ∧ 10000*a^2 < 75^2*p ∧
      ((p-a^2)%4=1 ∨ (p-a^2)%4=2) ∧ (p-a^2)%3≠1 := by
  have hlen : 10000*6^2 < (75-65)^2*p := by omega
  have cover : ∀ r : Fin 60, Nat.gcd r.val 30 = 1 → ∀ n : Fin 60, ∃ i : Fin 6,
      let v := (r.val + 59*(n.val + i.val)^2)%60
      (v%4=1 ∨ v%4=2) ∧ v%3≠1 := by decide +kernel
  obtain ⟨a, hlo, hhi, hg⟩ := select_residue (by decide : 65 < 75) (by decide) hlen
    (fun v => (v%4=1 ∨ v%4=2) ∧ v%3≠1)
    (cover ⟨p%60, Nat.mod_lt _ (by decide)⟩ (residue_coprime hp hlarge))
  rw [Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 60), Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 60)] at hg
  exact ⟨a, hlo, hhi, hg⟩

theorem scalar_three_five {p : ℕ} (hp : p.Prime) (hlarge : 14617 < p) :
    ∃ a : ℕ, 55^2*p < 10000*a^2 ∧ 10000*a^2 < 75^2*p ∧
      ((p-a^2)%4=1 ∨ (p-a^2)%4=2) ∧ (p-a^2)%3≠1 ∧
      ((p-a^2)%5=0 ∨ (p-a^2)%5=1 ∨ (p-a^2)%5=4) := by
  have hlen : 10000*24^2 < (75-55)^2*p := by omega
  have cover : ∀ r : Fin 60, Nat.gcd r.val 30 = 1 → ∀ n : Fin 60, ∃ i : Fin 24,
      let v := (r.val + 59*(n.val + i.val)^2)%60
      (v%4=1 ∨ v%4=2) ∧ v%3≠1 ∧ (v%5=0 ∨ v%5=1 ∨ v%5=4) := by decide +kernel
  obtain ⟨a, hlo, hhi, hg⟩ := select_residue (by decide : 55 < 75) (by decide) hlen
    (fun v => (v%4=1 ∨ v%4=2) ∧ v%3≠1 ∧ (v%5=0 ∨ v%5=1 ∨ v%5=4))
    (cover ⟨p%60, Nat.mod_lt _ (by decide)⟩ (residue_coprime hp hlarge))
  rw [Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 60), Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 60),
    Nat.mod_mod_of_dvd _ (by decide : 5 ∣ 60)] at hg
  exact ⟨a, hlo, hhi, hg⟩

end MOAxis
end MOScalarSelection

namespace MOAxis
open OMA.S_mo_322271

private theorem abs_order (i : Fin 3) (n : ℕ) (v : V)
    (hn : norm v = (n:ℤ)) (hp : v.x%2 = (n:ℤ)%2) (ho : ordered i.val v) :
    Rep n (fun x y z => (![x,y,z] : Fin 3 → ℕ) i % 2 = n % 2) := by
  have he : v.x.natAbs^2 + v.y.natAbs^2 + v.z.natAbs^2 = n := by
    apply Int.ofNat_inj.mp
    push_cast
    simpa only [norm, sq_abs] using hn
  have he' : v.x.natAbs%2 = n%2 := by omega
  have hx : (v.x.natAbs : ℤ) = |v.x| := Int.natCast_natAbs _
  have hy : (v.y.natAbs : ℤ) = |v.y| := Int.natCast_natAbs _
  have hz : (v.z.natAbs : ℤ) = |v.z| := Int.natCast_natAbs _
  rcases ho with ⟨hi,h1,h2⟩ | ⟨hi,hh⟩ | ⟨hi,h1,h2⟩
  · have : i = 0 := Fin.ext hi
    subst i
    rcases le_total |v.y| |v.z| with h | h
    · exact ⟨_,_,_, by omega, by omega, he, he'⟩
    · exact ⟨v.x.natAbs,v.z.natAbs,v.y.natAbs,by omega,by omega,by omega,he'⟩
  · have : i = 1 := Fin.ext hi
    subst i
    rcases hh with hh | hh
    · exact ⟨v.y.natAbs,v.x.natAbs,v.z.natAbs,by omega,by omega,by omega,he'⟩
    · exact ⟨v.z.natAbs,v.x.natAbs,v.y.natAbs,by omega,by omega,by omega,he'⟩
  · have : i = 2 := Fin.ext hi
    subst i
    rcases le_total |v.y| |v.z| with h | h
    · exact ⟨v.y.natAbs,v.z.natAbs,v.x.natAbs,by omega,by omega,by omega,he'⟩
    · exact ⟨v.z.natAbs,v.y.natAbs,v.x.natAbs,by omega,by omega,by omega,he'⟩

private theorem norm_conj (a : ℤ) (u v : V) :
    norm (conj a u v) = (a^2 + norm u)^2 * norm v := by
  simp only [norm, conj]
  ring

private theorem finish {i : Fin 3} {p m : ℕ} (a : ℤ) (u v : V)
    (hn : a^2 + norm u = (p:ℤ)) (hv : norm v = (m:ℤ))
    (hpar : v.x%2 = (m:ℤ)%2) (ho : ordered i.val (conj a u v)) :
    Rep (p^2*m) (fun x y z => (![x,y,z] : Fin 3 → ℕ) i % 2 = (p^2*m)%2) := by
  refine abs_order _ _ (conj a u v) ?_ ?_ ho
  · rw [norm_conj, hn, hv]; push_cast; rfl
  · have hx : (conj a u v).x = (p:ℤ)*v.x +
        2*((u.x*v.x+u.y*v.y+u.z*v.z) * u.x + a*(u.y*v.z-u.z*v.y)-norm u*v.x) := by
      rw [← hn]
      simp only [conj]
      ring
    have hy : ((p:ℤ)*v.x)%2 = ((p:ℤ)^2*(m:ℤ))%2 := by
      rw [Int.mul_emod, hpar, Int.mul_emod ((p:ℤ)^2), pow_two, Int.mul_emod (p:ℤ) (p:ℤ)]
      have hp : (p:ℤ)%2 = 0 ∨ (p:ℤ)%2 = 1 := by omega
      rcases hp with h|h <;> simp [h]
    rw [hx]
    push_cast
    omega

private theorem sorted_three (r : ℕ) (hr : r%4=1 ∨ r%4=2) :
    ∃ b c d : ℤ, 0 ≤ d ∧ d ≤ c ∧ c ≤ b ∧ b^2 + c^2 + d^2 = (r:ℤ) := by
  obtain ⟨x,y,z,hxyz⟩ := Nat.exists_three_squares_of_not_four_pow_mul_eight_mul_add_seven r (by
    rintro ⟨a,b,ha⟩
    cases a with
    | zero => simp only [pow_zero, one_mul] at ha; omega
    | succ k => rw [pow_succ, mul_comm (4 ^ k), mul_assoc] at ha; omega)
  have he : (x:ℤ)^2+(y:ℤ)^2+(z:ℤ)^2 = (r:ℤ) := by exact_mod_cast hxyz
  rcases le_total x y with h | h
  · rcases le_total z x with k | k
    · exact ⟨y,x,z,by omega,by omega,by omega,by omega⟩
    rcases le_total z y with j | j
    · exact ⟨y,z,x,by omega,by omega,by omega,by omega⟩
    · exact ⟨z,y,x,by omega,by omega,by omega,by omega⟩
  · rcases le_total z y with k | k
    · exact ⟨x,y,z,by omega,by omega,by omega,he⟩
    rcases le_total z x with j | j
    · exact ⟨x,z,y,by omega,by omega,by omega,by omega⟩
    · exact ⟨z,x,y,by omega,by omega,by omega,by omega⟩
end MOAxis

namespace MOAxis
open OMA.S_mo_322271

/-- Fill in the three remaining quaternion coordinates by Legendre.
The support condition allows the ordinary and reflected covers to use
the same construction. -/
private theorem build {i : Fin 3} {p m L H a : ℕ} (v : V)
    (hv : norm v = (m:ℤ)) (hpar : v.x%2 = (m:ℤ)%2) (hH : H<100)
    (hl : L^2*p < 10000*a^2) (hu : 10000*a^2 < H^2*p)
    (hr : (p-a^2)%4=1 ∨ (p-a^2)%4=2)
    (hc : ∀ b c d : ℤ, 0 ≤ d → d ≤ c → c ≤ b → b^2+c^2+d^2 = ↑(p-a^2) →
        (L:ℤ)^2*((a:ℤ)^2+b^2+c^2+d^2) < 10000*(a:ℤ)^2 →
        10000*(a:ℤ)^2 < (H:ℤ)^2*((a:ℤ)^2+b^2+c^2+d^2) →
        ∃ u : V, norm u = b^2+c^2+d^2 ∧ ordered i.val (conj a u v)) :
    Rep (p^2*m) (fun x y z => (![x,y,z] : Fin 3 → ℕ) i % 2 = (p^2*m)%2) := by
  have ha : a^2 ≤ p := by
    have := Nat.mul_le_mul_right p (Nat.pow_le_pow_left hH.le 2)
    norm_num at this
    omega
  obtain ⟨b,c,d,hd,hdc,hcb,hr'⟩ := sorted_three _ hr
  have he : (a:ℤ)^2 + b^2 + c^2 + d^2 = p := by
    rw [Nat.cast_sub ha, Nat.cast_pow] at hr'
    linarith
  obtain ⟨u,hn,ho⟩ := hc b c d hd hdc hcb hr'
    (by rw [he]; exact_mod_cast hl) (by rw [he]; exact_mod_cast hu)
  exact finish _ _ _ (by rw [hn]; linarith) hv hpar ho

private theorem scale {i : Fin 3} {p m : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (v : V)
    (hn : norm v = (m:ℤ)) (hpar : v.x%2 = (m:ℤ)%2) (ho : ordered i.val v) :
    Rep (p^2*m) (fun x y z => (![x,y,z] : Fin 3 → ℕ) i % 2 = (p^2*m)%2) := by
  obtain ⟨x,y,z,hxy,hyz,he,hpi⟩ := abs_order i m v hn hpar ho
  have hodd := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  have heq : p^2*m%2=m%2 := by rw [Nat.mul_mod, Nat.pow_mod, hodd]; simp
  have hmul (a : ℕ) : p*a%2=a%2 := by rw [Nat.mul_mod, hodd]; simp
  refine ⟨p*x,p*y,p*z,Nat.mul_le_mul_left _ hxy,Nat.mul_le_mul_left _ hyz,?_,?_⟩
  · rw [← he]; ring
  · dsimp only
    rw [heq, show (![p*x,p*y,p*z] : Fin 3 → ℕ) i = p * (![x,y,z] : Fin 3 → ℕ) i by
      fin_cases i <;> rfl, hmul, hpi]

end MOAxis

namespace MOAxis
open OMA.S_mo_322271

private theorem close_cases
    (regular : ∀ t ∈ bad.drop 2, NormalCase t.1 t.2 (cutoff t.1))
    (turn₀ : TurnOK 0 55 75 ⟨1,0,0⟩ true)
    (turn₂ : TurnOK 2 65 75 ⟨0,1,1⟩ false) :
    OMA.R_mo_322271_R1.H3 := by
  intro i p m hp hm hlim hsf hbig hmod
  have hc : (![14617,15618,25582] : Fin 3 → ℕ) i = cutoff i.val := by fin_cases i <;> rfl
  rw [hc] at hlim hbig
  have hp2 : p ≠ 2 := by rintro rfl; norm_num [show 2^2 = (4:ℕ) by decide] at hmod
  have hpm : p ^ 2 % 4 = 1 := by
    have := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
    rw [Nat.pow_mod]
    rcases (show p%4 = 1 ∨ p%4 = 3 by omega) with h|h <;> rw [h] <;> decide
  rw [Nat.mul_mod, hpm, one_mul, Nat.mod_mod] at hmod
  rcases small_class i.val m i.isLt hm hlim hsf hmod with ⟨v,hv,hpar,ho⟩ | he
  · exact scale hp hp2 _ hv hpar ho
  have cases' : (i.val,m) ∈ (0,1) :: (2,2) :: bad.drop 2 := he
  rw [List.mem_cons, List.mem_cons] at cases'
  rcases cases' with h|h|h
  · obtain ⟨hi,hm'⟩ := Prod.mk.inj h
    have : i = 0 := Fin.ext hi
    subst i m
    change 14617^2 < p^2*1 at hbig
    have hl : 14617 < p := by
      by_contra! h
      have := Nat.pow_le_pow_left h 2
      omega
    obtain ⟨a,hal,hau,hr,hthree,hfive⟩ := scalar_three_five hp hl
    apply build (a := a) (L := 55) (H := 75) ⟨1,0,0⟩ (by decide) (by decide)
      (by decide) hal hau hr
    intro b c d hd hdc hcb heq hlow hhigh
    exact turn₀ a b c d (by positivity) hd hdc hcb hlow hhigh
      (r3exists b c d (by rw [heq]; omega)) (fun _ => r5exists b c d (by rw [heq]; omega))
  · obtain ⟨hi,hm'⟩ := Prod.mk.inj h
    have : i = 2 := Fin.ext hi
    subst i m
    change 25582^2 < p^2*2 at hbig
    have hl : 14617 < p := by
      by_contra! h
      have := Nat.pow_le_pow_left h 2
      omega
    obtain ⟨a,hal,hau,hr,hthree⟩ := scalar_three hp hl
    apply build (a := a) (L := 65) (H := 75) ⟨0,1,1⟩ (by decide) (by decide)
      (by decide) hal hau hr
    intro b c d hd hdc hcb heq hlow hhigh
    exact turn₂ a b c d (by positivity) hd hdc hcb hlow hhigh
      (r3exists b c d (by rw [heq]; omega)) (by simp)
  · obtain ⟨L,H,hlh,hu,hw,v,hv,hpar,hcover⟩ := regular (i.val,m) h
    obtain ⟨a,hal,hau,hr⟩ := scalar_regular hp hp2 hm hbig hlh hu hw
    apply build v hv hpar hu hal hau hr
    exact fun b c d hd hdc hcb _ => hcover a b c d (by positivity) hd hdc hcb

end MOAxis

theorem OMA.solution : OMA.R_mo_322271_R1.H3 :=
  MOAxis.close_cases MOAxis.regular MOAxis.turn₀ MOAxis.turn₂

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
