import OMAReductions.R_BealConjecture_beal_conjecture_R3_H1_R3_H1_R1
import Mathlib

-- Reduction BealConjecture.beal_conjecture.R3.H1.R3.H1.R1.H1.R1 of step BealConjecture.beal_conjecture.R3.H1.R3.H1.R1.H1
-- Credit: @njridings (Gemini of the Forge / Antigravity)
-- Apache-2.0

/-!
Complete Clean-Room Real Taylor Sharpening, Mod-32 Parity Lock, Exact 5-Adic Valuation, and
Mod-243 3-Adic Collapse Reduction of `BealConjecture.beal_conjecture.R3.H1.R3.H1.R1.H1`
(`Y^2 ≠ 9*s^10 + 800*m₁*s^8 + 27840*m₁^2*s^6 + 460800*m₁^3*s^4 + 3456000*m₁^4*s^2 + 8294400*m₁^5`,
with `0 < s`, `Odd s`, `¬ 3 ∣ s`, `m₁ ≠ 0`, `IsCoprime m₁ s`, `-7*s^2 < 30*m₁`,
`m₁ % 3 = 0 ∨ m₁ % 3 = 2`, and `5 ∣ s → m₁ % 5 = 1 ∨ m₁ % 5 = 4`).

Proves unconditionally inside `Helpers`:
1. **Sharper real lower bound (`-10 * s^2 < 43 * m₁`, improving `-7/30` to `-10/43`):**
   Via the exact all-negative shifted Taylor expansion in `D = -10 * s^2 - 43 * m₁`:
   `43^5 * P_A(m₁, s) = -(59044013*s^10 + 34359303200*D*s^8 + 17126301120*D^2*s^6 + 3202099200*D^3*s^4 + 266112000*D^4*s^2 + 8294400*D^5)`.
2. **Exact 2-adic / 5-adic invariants and difference-of-squares factorization:**
   * `Odd Y`, `5 ∣ s ↔ (5 : ℤ) ∣ Y`, and `5 ∣ s → ¬ (25 : ℤ) ∣ Y`.
   * `(Y - 3*s^5) * (Y + 3*s^5) = 160 * m₁ * (5*s^8 + 174*m₁*s^6 + 2880*m₁^2*s^4 + 21600*m₁^3*s^2 + 51840*m₁^4)`.
   * Exact mod-32 parity lock: `(2 : ℤ) ∣ m₁ → (32 : ℤ) ∣ Y - 3*s^5 ∨ (32 : ℤ) ∣ Y + 3*s^5`,
     and `¬ (2 : ℤ) ∣ m₁ → (32 : ℤ) ∣ Y - (3*s^5 + 16) ∨ (32 : ℤ) ∣ Y + (3*s^5 + 16)`.
3. **Mod-243 3-adic collapse (`3 ∣ m₁` kills 7 of 9 classes mod 27 and collapses `m₁ % 27 = 9`
   to 2 of 81 classes mod 243):** Splits cleanly into three disjoint walls:
   * `H1` (`27 ∣ m₁`, `m₁ = 27 * k`, `Y = 3 * Y₁`, `¬ 3 ∣ Y₁`): divided quintic in `(k, s, Y₁)`
     with `-10*s^2 < 1161*k` (`k < 0 → 11 ≤ s`), `5 ∣ s → k % 5 ∈ {2, 3}`, and mod-32 lock.
   * `H2` (`m₁ % 27 = 9` → `m₁ = 9 * s^2 + 81 * k`, `k % 3 ∈ {1, 2}`, `Y = 9 * Y₂`): divided
     quintic in `(k, s, Y₂)` with `(3 : ℤ) ∣ Y₂ ↔ k % 3 = 2`, `-397*s^2 < 3483*k` (`k < 0 → 5 ≤ s`),
     and `IsCoprime k s`.
   * `H3` (`m₁ % 3 = 2`, `¬ 3 ∣ Y`): sharpened real bound `-10*s^2 < 43*m₁`, exact 5-adic
     valuations, difference-of-squares factorization, and mod-32 parity lock.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R3_H1_R3_H1_R1_H1_R1

/-- `27 ∣ m₁` wall (`m₁ = 27 * k`, `Y = 3 * Y₁`, `¬ 3 ∣ Y₁`): exact divided quintic with
`-10*s^2 < 1161*k` (`k < 0 → 11 ≤ s`), `5 ∣ s → k % 5 ∈ {2, 3}`, exact 5-adic valuation on
`Y₁`, and exact mod-32 parity lock. -/
def H1 : Prop :=
  ∀ s : ℕ, ∀ k Y₁ : ℤ,
    0 < s → Odd s → ¬ 3 ∣ s → k ≠ 0 → IsCoprime k (s : ℤ) →
    -10 * (s : ℤ) ^ 2 < 1161 * k → (k < 0 → 11 ≤ s) →
    (5 ∣ s → k % 5 = 2 ∨ k % 5 = 3) →
    Odd Y₁ → ¬ (3 : ℤ) ∣ Y₁ → (5 ∣ s ↔ (5 : ℤ) ∣ Y₁) → (5 ∣ s → ¬ (25 : ℤ) ∣ Y₁) →
    ((2 : ℤ) ∣ k → (32 : ℤ) ∣ 3 * Y₁ - 3 * (s : ℤ) ^ 5 ∨ (32 : ℤ) ∣ 3 * Y₁ + 3 * (s : ℤ) ^ 5) →
    (¬ (2 : ℤ) ∣ k → (32 : ℤ) ∣ 3 * Y₁ - (3 * (s : ℤ) ^ 5 + 16) ∨
      (32 : ℤ) ∣ 3 * Y₁ + (3 * (s : ℤ) ^ 5 + 16)) →
    Y₁ ^ 2 ≠ (s : ℤ) ^ 10 + 2400 * k * (s : ℤ) ^ 8 + 2255040 * k ^ 2 * (s : ℤ) ^ 6 +
      1007769600 * k ^ 3 * (s : ℤ) ^ 4 + 204073344000 * k ^ 4 * (s : ℤ) ^ 2 +
      13223952691200 * k ^ 5

/-- `m₁ % 27 = 9` wall collapsed mod `243` (`m₁ = 9 * s^2 + 81 * k`, `k % 3 ∈ {1, 2}`,
`Y = 9 * Y₂`): exact divided quintic with `(3 : ℤ) ∣ Y₂ ↔ k % 3 = 2`,
`-397*s^2 < 3483*k` (`k < 0 → 5 ≤ s`), `IsCoprime k s`, and exact 5-adic valuation on `Y₂`. -/
def H2 : Prop :=
  ∀ s : ℕ, ∀ k Y₂ : ℤ,
    0 < s → Odd s → ¬ 3 ∣ s → k ≠ 0 → IsCoprime k (s : ℤ) →
    (k % 3 = 1 ∨ k % 3 = 2) →
    -397 * (s : ℤ) ^ 2 < 3483 * k → (k < 0 → 5 ≤ s) →
    (5 ∣ s → k % 5 = 1 ∨ k % 5 = 4) →
    Odd Y₂ → ((3 : ℤ) ∣ Y₂ ↔ k % 3 = 2) →
    (5 ∣ s ↔ (5 : ℤ) ∣ Y₂) → (5 ∣ s → ¬ (25 : ℤ) ∣ Y₂) →
    Y₂ ^ 2 ≠ 89 * (s : ℤ) ^ 10 + 800 * k * (s : ℤ) ^ 8 +
      27840 * ((s : ℤ) ^ 2 + 9 * k) ^ 2 * (s : ℤ) ^ 6 +
      4147200 * ((s : ℤ) ^ 2 + 9 * k) ^ 3 * (s : ℤ) ^ 4 +
      279936000 * ((s : ℤ) ^ 2 + 9 * k) ^ 4 * (s : ℤ) ^ 2 +
      6046617600 * ((s : ℤ) ^ 2 + 9 * k) ^ 5

/-- `m₁ % 3 = 2` wall (`¬ 3 ∣ m₁`, `¬ 3 ∣ Y`): sharpened real bound `-10*s^2 < 43*m₁`,
exact 5-adic valuation on `Y`, exact difference-of-squares factorization, and exact mod-32
parity lock. -/
def H3 : Prop :=
  ∀ s : ℕ, ∀ m₁ Y : ℤ,
    0 < s → Odd s → ¬ 3 ∣ s → m₁ ≠ 0 → IsCoprime m₁ (s : ℤ) →
    m₁ % 3 = 2 → -10 * (s : ℤ) ^ 2 < 43 * m₁ →
    (5 ∣ s → m₁ % 5 = 1 ∨ m₁ % 5 = 4) →
    Odd Y → ¬ (3 : ℤ) ∣ Y → (5 ∣ s ↔ (5 : ℤ) ∣ Y) → (5 ∣ s → ¬ (25 : ℤ) ∣ Y) →
    ((2 : ℤ) ∣ m₁ → (32 : ℤ) ∣ Y - 3 * (s : ℤ) ^ 5 ∨ (32 : ℤ) ∣ Y + 3 * (s : ℤ) ^ 5) →
    (¬ (2 : ℤ) ∣ m₁ → (32 : ℤ) ∣ Y - (3 * (s : ℤ) ^ 5 + 16) ∨
      (32 : ℤ) ∣ Y + (3 * (s : ℤ) ^ 5 + 16)) →
    (Y - 3 * (s : ℤ) ^ 5) * (Y + 3 * (s : ℤ) ^ 5) =
      160 * m₁ * (5 * (s : ℤ) ^ 8 + 174 * m₁ * (s : ℤ) ^ 6 + 2880 * m₁ ^ 2 * (s : ℤ) ^ 4 +
        21600 * m₁ ^ 3 * (s : ℤ) ^ 2 + 51840 * m₁ ^ 4) →
    Y ^ 2 ≠ 9 * (s : ℤ) ^ 10 + 800 * m₁ * (s : ℤ) ^ 8 + 27840 * m₁ ^ 2 * (s : ℤ) ^ 6 +
      460800 * m₁ ^ 3 * (s : ℤ) ^ 4 + 3456000 * m₁ ^ 4 * (s : ℤ) ^ 2 + 8294400 * m₁ ^ 5

section Helpers

private theorem real_bound_sharp {s : ℕ} {m₁ Y : ℤ} (hs : 0 < s)
    (heq : Y ^ 2 = 9 * (s : ℤ) ^ 10 + 800 * m₁ * (s : ℤ) ^ 8 + 27840 * m₁ ^ 2 * (s : ℤ) ^ 6 +
      460800 * m₁ ^ 3 * (s : ℤ) ^ 4 + 3456000 * m₁ ^ 4 * (s : ℤ) ^ 2 + 8294400 * m₁ ^ 5) :
    -10 * (s : ℤ) ^ 2 < 43 * m₁ := by
  by_contra hle
  have hle' : 43 * m₁ ≤ -10 * (s : ℤ) ^ 2 := le_of_not_gt hle
  set D : ℤ := -10 * (s : ℤ) ^ 2 - 43 * m₁
  have hD0 : 0 ≤ D := by dsimp only [D]; linarith only [hle']
  have hid : 43 ^ 5 * Y ^ 2 =
      -(59044013 * (s : ℤ) ^ 10 + 34359303200 * D * (s : ℤ) ^ 8 +
        17126301120 * D ^ 2 * (s : ℤ) ^ 6 + 3202099200 * D ^ 3 * (s : ℤ) ^ 4 +
        266112000 * D ^ 4 * (s : ℤ) ^ 2 + 8294400 * D ^ 5) := by
    rw [heq]; dsimp only [D]; ring
  have hs_pos : (1 : ℤ) ≤ (s : ℤ) := by exact_mod_cast hs
  have hs2 : (1 : ℤ) ≤ (s : ℤ) ^ 2 := by nlinarith only [hs_pos]
  have hs4 : (1 : ℤ) ≤ (s : ℤ) ^ 4 := by nlinarith only [hs2]
  have hs6 : (1 : ℤ) ≤ (s : ℤ) ^ 6 := by nlinarith only [hs2, hs4]
  have hs8 : (1 : ℤ) ≤ (s : ℤ) ^ 8 := by nlinarith only [hs2, hs6]
  have hs10 : (1 : ℤ) ≤ (s : ℤ) ^ 10 := by nlinarith only [hs2, hs8]
  have hD2 : 0 ≤ D ^ 2 := sq_nonneg D
  have hD3 : 0 ≤ D ^ 3 := by nlinarith only [hD0, hD2]
  have hD4 : 0 ≤ D ^ 4 := by nlinarith only [hD2]
  have hD5 : 0 ≤ D ^ 5 := by nlinarith only [hD0, hD4]
  have ht1 : 0 ≤ D * (s : ℤ) ^ 8 := mul_nonneg hD0 (by linarith only [hs8])
  have ht2 : 0 ≤ D ^ 2 * (s : ℤ) ^ 6 := mul_nonneg hD2 (by linarith only [hs6])
  have ht3 : 0 ≤ D ^ 3 * (s : ℤ) ^ 4 := mul_nonneg hD3 (by linarith only [hs4])
  have ht4 : 0 ≤ D ^ 4 * (s : ℤ) ^ 2 := mul_nonneg hD4 (by linarith only [hs2])
  have hY2 : 0 ≤ Y ^ 2 := sq_nonneg Y
  linarith only [hid, hs10, ht1, ht2, ht3, ht4, hD5, hY2]

private theorem dvd32_of_dvd64_mul {x y : ℤ} (hx : (2 : ℤ) ∣ x) (hy : (2 : ℤ) ∣ y)
    (hdiff : ¬ (4 : ℤ) ∣ x - y) (h64 : (64 : ℤ) ∣ x * y) :
    (32 : ℤ) ∣ x ∨ (32 : ℤ) ∣ y := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  have h16 : (16 : ℤ) ∣ a * b := by
    obtain ⟨k, hk⟩ := h64
    have h4 : 4 * (a * b) = 4 * (16 * k) := by linear_combination hk
    exact ⟨k, by linarith only [h4]⟩
  have hab_odd : (a - b) % 2 = 1 := by
    by_contra hne
    exact hdiff ⟨(a - b) / 2, by omega⟩
  have h16_nat : 16 ∣ a.natAbs * b.natAbs := by
    rw [← Int.natAbs_mul]
    exact Int.natCast_dvd.mp (show ((16 : ℕ) : ℤ) ∣ a * b from h16)
  by_cases ha : a % 2 = 1
  · right
    have hcop : Nat.Coprime 16 a.natAbs := by
      apply Nat.coprime_of_dvd
      intro p hp hp16 hpa
      have hp2 : p = 2 := by
        have h2p := hp.dvd_of_dvd_pow (show p ∣ 2 ^ 4 from by simpa using hp16)
        exact (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)).mp h2p
      subst hp2
      obtain ⟨m, hm⟩ : (2 : ℤ) ∣ a := Int.natCast_dvd.mpr hpa
      omega
    obtain ⟨m, hm⟩ : (16 : ℤ) ∣ b := Int.natCast_dvd.mpr (hcop.dvd_of_dvd_mul_left h16_nat)
    exact ⟨m, by rw [hm]; ring⟩
  · left
    have hb : b % 2 = 1 := by omega
    have hcop : Nat.Coprime 16 b.natAbs := by
      apply Nat.coprime_of_dvd
      intro p hp hp16 hpb
      have hp2 : p = 2 := by
        have h2p := hp.dvd_of_dvd_pow (show p ∣ 2 ^ 4 from by simpa using hp16)
        exact (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)).mp h2p
      subst hp2
      obtain ⟨m, hm⟩ : (2 : ℤ) ∣ b := Int.natCast_dvd.mpr hpb
      omega
    obtain ⟨m, hm⟩ : (16 : ℤ) ∣ a := Int.natCast_dvd.mpr (hcop.dvd_of_dvd_mul_right h16_nat)
    exact ⟨m, by rw [hm]; ring⟩

private theorem pa_basic_invariants {s : ℕ} {m₁ Y : ℤ}
    (hsO : Odd s) (hcop : IsCoprime m₁ (s : ℤ))
    (heq : Y ^ 2 = 9 * (s : ℤ) ^ 10 + 800 * m₁ * (s : ℤ) ^ 8 + 27840 * m₁ ^ 2 * (s : ℤ) ^ 6 +
      460800 * m₁ ^ 3 * (s : ℤ) ^ 4 + 3456000 * m₁ ^ 4 * (s : ℤ) ^ 2 + 8294400 * m₁ ^ 5) :
    Odd Y ∧ (5 ∣ s ↔ (5 : ℤ) ∣ Y) ∧ (5 ∣ s → ¬ (25 : ℤ) ∣ Y) ∧
    (Y - 3 * (s : ℤ) ^ 5) * (Y + 3 * (s : ℤ) ^ 5) =
      160 * m₁ * (5 * (s : ℤ) ^ 8 + 174 * m₁ * (s : ℤ) ^ 6 + 2880 * m₁ ^ 2 * (s : ℤ) ^ 4 +
        21600 * m₁ ^ 3 * (s : ℤ) ^ 2 + 51840 * m₁ ^ 4) ∧
    ((2 : ℤ) ∣ m₁ → (32 : ℤ) ∣ Y - 3 * (s : ℤ) ^ 5 ∨ (32 : ℤ) ∣ Y + 3 * (s : ℤ) ^ 5) ∧
    (¬ (2 : ℤ) ∣ m₁ → (32 : ℤ) ∣ Y - (3 * (s : ℤ) ^ 5 + 16) ∨
      (32 : ℤ) ∣ Y + (3 * (s : ℤ) ^ 5 + 16)) := by
  have hs_odd_z : (s : ℤ) % 2 = 1 := by obtain ⟨k, hk⟩ := hsO; omega
  have hs_pow_odd : ∀ n : ℕ, (s : ℤ) ^ n % 2 = 1 := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      obtain ⟨a, ha⟩ : ∃ a : ℤ, (s : ℤ) ^ k = 2 * a + 1 := ⟨(s : ℤ) ^ k / 2, by omega⟩
      obtain ⟨b, hb⟩ : ∃ b : ℤ, (s : ℤ) = 2 * b + 1 := ⟨(s : ℤ) / 2, by omega⟩
      have hmul : (s : ℤ) ^ (k + 1) = 2 * (2 * a * b + a + b) + 1 := by
        rw [pow_succ, ha, hb]; ring
      omega
  have hY_odd : Odd Y := by
    have hY2_2 : Y ^ 2 % 2 = 1 := by
      have hs10 := hs_pow_odd 10
      have : Y ^ 2 - 9 * (s : ℤ) ^ 10 =
          2 * (400 * m₁ * (s : ℤ) ^ 8 + 13920 * m₁ ^ 2 * (s : ℤ) ^ 6 +
               230400 * m₁ ^ 3 * (s : ℤ) ^ 4 + 1728000 * m₁ ^ 4 * (s : ℤ) ^ 2 +
               4147200 * m₁ ^ 5) := by linear_combination heq
      omega
    by_cases hY2 : Y % 2 = 1
    · exact ⟨Y / 2, by omega⟩
    · exfalso
      have h2 : Y = 2 * (Y / 2) := by omega
      have hsq : Y ^ 2 = 2 * (2 * (Y / 2) ^ 2) := by
        conv_lhs => rw [h2]
        ring
      omega
  have h5_iff : 5 ∣ s ↔ (5 : ℤ) ∣ Y := by
    constructor
    · intro h5s
      have h5sz : (5 : ℤ) ∣ (s : ℤ) := Int.natCast_dvd_natCast.mpr h5s
      have h5Y2 : (5 : ℤ) ∣ Y ^ 2 := by
        rw [heq]
        refine dvd_add (dvd_add (dvd_add (dvd_add (dvd_add ?_ ?_) ?_) ?_) ?_) ?_
        · exact dvd_mul_of_dvd_right (dvd_pow h5sz (by omega)) _
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : (5 : ℤ) ∣ 800) _) _
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : (5 : ℤ) ∣ 27840) _) _
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : (5 : ℤ) ∣ 460800) _) _
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : (5 : ℤ) ∣ 3456000) _) _
        · exact dvd_mul_of_dvd_left (by decide : (5 : ℤ) ∣ 8294400) _
      have h5Y_nat : 5 ∣ Y.natAbs ^ 2 := by
        rw [← Int.natAbs_pow]
        exact Int.natCast_dvd.mp (show ((5 : ℕ) : ℤ) ∣ Y ^ 2 from h5Y2)
      exact Int.natCast_dvd.mpr ((by decide : Nat.Prime 5).dvd_of_dvd_pow h5Y_nat)
    · intro h5Y
      by_contra hn5s
      have hY5 : (Y : ZMod 5) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd Y 5).mpr h5Y
      have hs5 : (s : ZMod 5) ≠ 0 := fun h => hn5s ((ZMod.natCast_eq_zero_iff s 5).mp h)
      have h := congrArg (Int.cast (R := ZMod 5)) heq
      push_cast at h
      have h0 : (9 : ZMod 5) = 4 := by decide
      have h1 : (800 : ZMod 5) = 0 := by decide
      have h2 : (27840 : ZMod 5) = 0 := by decide
      have h3 : (460800 : ZMod 5) = 0 := by decide
      have h4 : (3456000 : ZMod 5) = 0 := by decide
      have h5 : (8294400 : ZMod 5) = 0 := by decide
      rw [hY5, h0, h1, h2, h3, h4, h5] at h
      have hgoal : (0 : ZMod 5) = 4 * (s : ZMod 5) ^ 10 := by linear_combination h
      have hchk : ∀ x : ZMod 5, x ≠ 0 → (0 : ZMod 5) ≠ 4 * x ^ 10 := by decide
      exact hchk (s : ZMod 5) hs5 hgoal
  have hn25Y : 5 ∣ s → ¬ (25 : ℤ) ∣ Y := by
    intro h5s h25Y
    obtain ⟨s1, hs1⟩ := h5s
    obtain ⟨y1, hy1⟩ := h25Y
    have hs_eq : (s : ℤ) = 5 * (s1 : ℤ) := by exact_mod_cast hs1
    have hn5m : ¬ (5 : ℤ) ∣ m₁ := by
      intro ⟨m0, hm0⟩
      obtain ⟨u, v, huv⟩ := hcop
      have h5_1 : 5 * (u * m0 + v * (s1 : ℤ)) = 1 := by
        rw [hm0, hs_eq] at huv; linear_combination huv
      omega
    have hdiv125 : (125 : ℤ) ∣ 8294400 * m₁ ^ 5 := by
      have h1 : 8294400 * m₁ ^ 5 = 125 * (5 * y1 ^ 2 - 703125 * (s1 : ℤ) ^ 10 -
          2500000 * m₁ * (s1 : ℤ) ^ 8 - 3480000 * m₁ ^ 2 * (s1 : ℤ) ^ 6 -
          2304000 * m₁ ^ 3 * (s1 : ℤ) ^ 4 - 691200 * m₁ ^ 4 * (s1 : ℤ) ^ 2) := by
        have hsub : Y ^ 2 = (25 * y1) ^ 2 := by rw [hy1]
        rw [hs_eq] at heq
        linear_combination -heq + hsub
      exact ⟨_, h1⟩
    have hdiv5 : (5 : ℤ) ∣ 331776 * m₁ ^ 5 := by
      obtain ⟨k, hk⟩ := hdiv125
      exact ⟨k, by linarith only [hk]⟩
    have h5m_pow : 5 ∣ m₁.natAbs ^ 5 := by
      have habs : ((331776 : ℤ) * m₁ ^ 5).natAbs = 331776 * m₁.natAbs ^ 5 := by
        rw [Int.natAbs_mul, Int.natAbs_pow]; rfl
      have h1 : 5 ∣ 331776 * m₁.natAbs ^ 5 := by
        rw [← habs]
        exact Int.natCast_dvd.mp (show ((5 : ℕ) : ℤ) ∣ 331776 * m₁ ^ 5 from hdiv5)
      exact ((by decide : Nat.Coprime 5 331776)).dvd_of_dvd_mul_left h1
    exact hn5m (Int.natCast_dvd.mpr ((by decide : Nat.Prime 5).dvd_of_dvd_pow h5m_pow))
  have hdos : (Y - 3 * (s : ℤ) ^ 5) * (Y + 3 * (s : ℤ) ^ 5) =
      160 * m₁ * (5 * (s : ℤ) ^ 8 + 174 * m₁ * (s : ℤ) ^ 6 + 2880 * m₁ ^ 2 * (s : ℤ) ^ 4 +
        21600 * m₁ ^ 3 * (s : ℤ) ^ 2 + 51840 * m₁ ^ 4) := by
    linear_combination heq
  have hY_odd_z : Y % 2 = 1 := by obtain ⟨k, hk⟩ := hY_odd; omega
  have hs5_odd := hs_pow_odd 5
  have hs8_odd := hs_pow_odd 8
  have hmod32_even : (2 : ℤ) ∣ m₁ →
      (32 : ℤ) ∣ Y - 3 * (s : ℤ) ^ 5 ∨ (32 : ℤ) ∣ Y + 3 * (s : ℤ) ^ 5 := by
    intro ⟨m0, hm0⟩
    have h64 : (64 : ℤ) ∣ (Y - 3 * (s : ℤ) ^ 5) * (Y + 3 * (s : ℤ) ^ 5) := by
      refine ⟨5 * m0 * (5 * (s : ℤ) ^ 8 + 174 * m₁ * (s : ℤ) ^ 6 + 2880 * m₁ ^ 2 * (s : ℤ) ^ 4 +
        21600 * m₁ ^ 3 * (s : ℤ) ^ 2 + 51840 * m₁ ^ 4), ?_⟩
      rw [hdos, hm0]; ring
    have hdiff : ¬ (4 : ℤ) ∣ (Y - 3 * (s : ℤ) ^ 5) - (Y + 3 * (s : ℤ) ^ 5) := by
      intro ⟨k, hk⟩; omega
    exact dvd32_of_dvd64_mul ⟨(Y - 3 * (s : ℤ) ^ 5) / 2, by omega⟩
      ⟨(Y + 3 * (s : ℤ) ^ 5) / 2, by omega⟩ hdiff h64
  have hmod32_odd : ¬ (2 : ℤ) ∣ m₁ →
      (32 : ℤ) ∣ Y - (3 * (s : ℤ) ^ 5 + 16) ∨ (32 : ℤ) ∣ Y + (3 * (s : ℤ) ^ 5 + 16) := by
    intro hnm2
    have hm1_odd : m₁ % 2 = 1 := by
      by_contra hne; exact hnm2 ⟨m₁ / 2, by omega⟩
    obtain ⟨a, ha⟩ : ∃ a : ℤ, m₁ = 2 * a + 1 := ⟨m₁ / 2, by omega⟩
    obtain ⟨b, hb⟩ : ∃ b : ℤ, (s : ℤ) ^ 8 = 2 * b + 1 := ⟨(s : ℤ) ^ 8 / 2, by omega⟩
    obtain ⟨c, hc⟩ : ∃ c : ℤ, (s : ℤ) ^ 5 = 2 * c + 1 := ⟨(s : ℤ) ^ 5 / 2, by omega⟩
    have h64 : (64 : ℤ) ∣ (Y - (3 * (s : ℤ) ^ 5 + 16)) * (Y + (3 * (s : ℤ) ^ 5 + 16)) := by
      have h1 : (Y - (3 * (s : ℤ) ^ 5 + 16)) * (Y + (3 * (s : ℤ) ^ 5 + 16)) =
          (Y - 3 * (s : ℤ) ^ 5) * (Y + 3 * (s : ℤ) ^ 5) - 96 * (s : ℤ) ^ 5 - 256 := by ring
      rw [h1, hdos]
      refine ⟨50 * a * b + 25 * a + 25 * b - 3 * c + 7 +
          5 * (2 * a + 1) * (87 * (2 * a + 1) * (s : ℤ) ^ 6 +
            1440 * (2 * a + 1) ^ 2 * (s : ℤ) ^ 4 + 10800 * (2 * a + 1) ^ 3 * (s : ℤ) ^ 2 +
            25920 * (2 * a + 1) ^ 4), ?_⟩
      rw [ha, hb, hc]; ring
    have hdiff : ¬ (4 : ℤ) ∣ (Y - (3 * (s : ℤ) ^ 5 + 16)) - (Y + (3 * (s : ℤ) ^ 5 + 16)) := by
      intro ⟨k, hk⟩; omega
    exact dvd32_of_dvd64_mul ⟨(Y - (3 * (s : ℤ) ^ 5 + 16)) / 2, by omega⟩
      ⟨(Y + (3 * (s : ℤ) ^ 5 + 16)) / 2, by omega⟩ hdiff h64
  exact ⟨hY_odd, h5_iff, hn25Y, hdos, hmod32_even, hmod32_odd⟩

private theorem coprime_nine_pow {s : ℕ} (h3s : ¬ 3 ∣ s) : Nat.Coprime 9 (s ^ 8) := by
  apply Nat.Coprime.pow_right
  apply Nat.coprime_of_dvd
  intro p hp hp9 hps
  have hp3 : p = 3 := by
    have h3p := hp.dvd_of_dvd_pow (show p ∣ 3 ^ 2 from by simpa using hp9)
    exact (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)).mp h3p
  subst hp3
  exact h3s hps

private theorem branch_dvd27 (hH1 : H1)
    {s : ℕ} {m₁ m2 Y Y₁ : ℤ}
    (hs : 0 < s) (hsO : Odd s) (h3s : ¬ 3 ∣ s) (hm0 : m₁ ≠ 0) (hcop : IsCoprime m₁ (s : ℤ))
    (hsharp : -10 * (s : ℤ) ^ 2 < 43 * m₁) (h5s : 5 ∣ s → m₁ % 5 = 1 ∨ m₁ % 5 = 4)
    (hY₁ : Y = 3 * Y₁) (hm2 : m₁ = 9 * m2)
    (hY1_odd : Odd Y₁) (hY1_5iff : 5 ∣ s ↔ (5 : ℤ) ∣ Y₁) (hY1_n25 : 5 ∣ s → ¬ (25 : ℤ) ∣ Y₁)
    (hmod32_even : (2 : ℤ) ∣ m₁ → (32 : ℤ) ∣ Y - 3 * (s : ℤ) ^ 5 ∨ (32 : ℤ) ∣ Y + 3 * (s : ℤ) ^ 5)
    (hmod32_odd : ¬ (2 : ℤ) ∣ m₁ → (32 : ℤ) ∣ Y - (3 * (s : ℤ) ^ 5 + 16) ∨
      (32 : ℤ) ∣ Y + (3 * (s : ℤ) ^ 5 + 16))
    (hY1_mod3 : (Y₁ : ZMod 3) ^ 2 = 1 + 2 * (m2 : ZMod 3))
    (hm2_0 : m2 % 3 = 0)
    (hY1_eq : Y₁ ^ 2 = (s : ℤ) ^ 10 + 800 * m2 * (s : ℤ) ^ 8 + 250560 * m2 ^ 2 * (s : ℤ) ^ 6 +
      37324800 * m2 ^ 3 * (s : ℤ) ^ 4 + 2519424000 * m2 ^ 4 * (s : ℤ) ^ 2 +
      54419558400 * m2 ^ 5) :
    False := by
  obtain ⟨k, hk⟩ : ∃ k : ℤ, m2 = 3 * k := ⟨m2 / 3, by omega⟩
  have hm1_27 : m₁ = 27 * k := by rw [hm2, hk]; ring
  have hk0 : k ≠ 0 := fun h => hm0 (by rw [hm1_27, h]; ring)
  have hcop_k : IsCoprime k (s : ℤ) := by
    obtain ⟨u, v, huv⟩ := hm1_27 ▸ hcop
    exact ⟨27 * u, v, by linear_combination huv⟩
  have hsharp_k : -10 * (s : ℤ) ^ 2 < 1161 * k := by
    rw [hm1_27] at hsharp; linarith only [hsharp]
  have hk_neg_s : k < 0 → 11 ≤ s := by
    intro hkneg
    have hk1 : k ≤ -1 := by omega
    have h1 : (1161 : ℤ) < 10 * (s : ℤ) ^ 2 := by linarith only [hsharp_k, hk1]
    have hs11z : (11 : ℤ) ≤ (s : ℤ) := by
      by_contra hlt
      have hs0 : (0 : ℤ) ≤ (s : ℤ) := Int.natCast_nonneg s
      nlinarith only [h1, hs0, hlt]
    exact_mod_cast hs11z
  have hk5 : 5 ∣ s → k % 5 = 2 ∨ k % 5 = 3 := by
    intro h5
    have h1 := h5s h5
    rw [hm1_27] at h1; omega
  have hn3Y1 : ¬ (3 : ℤ) ∣ Y₁ := by
    intro h3Y1
    have h0 : (Y₁ : ZMod 3) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd Y₁ 3).mpr h3Y1
    have hm0z : (m2 : ZMod 3) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd m2 3).mpr ⟨k, hk⟩
    rw [h0, hm0z] at hY1_mod3
    exact absurd hY1_mod3 (by decide)
  have h2_iff : (2 : ℤ) ∣ k ↔ (2 : ℤ) ∣ m₁ := by
    rw [hm1_27]
    constructor
    · exact fun h => dvd_mul_of_dvd_right h 27
    · intro ⟨t, ht⟩; exact ⟨k / 2, by omega⟩
  have hY1_div : Y₁ ^ 2 = (s : ℤ) ^ 10 + 2400 * k * (s : ℤ) ^ 8 +
      2255040 * k ^ 2 * (s : ℤ) ^ 6 + 1007769600 * k ^ 3 * (s : ℤ) ^ 4 +
      204073344000 * k ^ 4 * (s : ℤ) ^ 2 + 13223952691200 * k ^ 5 := by
    rw [hk] at hY1_eq; linear_combination hY1_eq
  exact hH1 s k Y₁ hs hsO h3s hk0 hcop_k hsharp_k hk_neg_s hk5 hY1_odd hn3Y1 hY1_5iff hY1_n25
    (fun h2k => hY₁ ▸ hmod32_even (h2_iff.mp h2k))
    (fun hn2k => hY₁ ▸ hmod32_odd (fun h => hn2k (h2_iff.mpr h)))
    hY1_div

private theorem branch_mod27_eq9 (hH2 : H2)
    {s : ℕ} {m₁ m2 Y₁ : ℤ}
    (hs : 0 < s) (hsO : Odd s) (h3s : ¬ 3 ∣ s) (hcop : IsCoprime m₁ (s : ℤ))
    (hsharp : -10 * (s : ℤ) ^ 2 < 43 * m₁) (h5s : 5 ∣ s → m₁ % 5 = 1 ∨ m₁ % 5 = 4)
    (hm2 : m₁ = 9 * m2) (hs3_ne : (s : ZMod 3) ≠ 0)
    (hY1_odd : Odd Y₁) (hY1_5iff : 5 ∣ s ↔ (5 : ℤ) ∣ Y₁) (hY1_n25 : 5 ∣ s → ¬ (25 : ℤ) ∣ Y₁)
    (hY1_mod3 : (Y₁ : ZMod 3) ^ 2 = 1 + 2 * (m2 : ZMod 3))
    (hm2_1 : m2 % 3 = 1)
    (hY1_eq : Y₁ ^ 2 = (s : ℤ) ^ 10 + 800 * m2 * (s : ℤ) ^ 8 + 250560 * m2 ^ 2 * (s : ℤ) ^ 6 +
      37324800 * m2 ^ 3 * (s : ℤ) ^ 4 + 2519424000 * m2 ^ 4 * (s : ℤ) ^ 2 +
      54419558400 * m2 ^ 5) :
    False := by
  have h3Y1 : (3 : ℤ) ∣ Y₁ := by
    have hm1z : (m2 : ZMod 3) = 1 := by
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd (m2 - 1) 3).mpr ⟨(m2 - 1) / 3, by omega⟩
      push_cast at hz; linear_combination hz
    rw [hm1z] at hY1_mod3
    have hY1_0 : (Y₁ : ZMod 3) = 0 := by
      have hchk : ∀ z : ZMod 3, z ^ 2 = 1 + 2 * 1 → z = 0 := by decide
      exact hchk (Y₁ : ZMod 3) hY1_mod3
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd Y₁ 3).mp hY1_0
  obtain ⟨Y₂, hY₂⟩ := h3Y1
  have h9_diff : (9 : ℤ) ∣ m2 - (s : ℤ) ^ 2 := by
    have h9_mul : (9 : ℤ) ∣ (s : ℤ) ^ 8 * ((s : ℤ) ^ 2 - m2) := by
      have h1 : (s : ℤ) ^ 8 * ((s : ℤ) ^ 2 - m2) = 9 * (Y₂ ^ 2 - 89 * m2 * (s : ℤ) ^ 8 -
          27840 * m2 ^ 2 * (s : ℤ) ^ 6 - 4147200 * m2 ^ 3 * (s : ℤ) ^ 4 -
          279936000 * m2 ^ 4 * (s : ℤ) ^ 2 - 6046617600 * m2 ^ 5) := by
        rw [hY₂] at hY1_eq; linear_combination -hY1_eq
      exact ⟨_, h1⟩
    have h9_nat : 9 ∣ s ^ 8 * ((s : ℤ) ^ 2 - m2).natAbs := by
      have habs : ((s : ℤ) ^ 8 * ((s : ℤ) ^ 2 - m2)).natAbs = s ^ 8 * ((s : ℤ) ^ 2 - m2).natAbs := by
        rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
      rw [← habs]
      exact Int.natCast_dvd.mp (show ((9 : ℕ) : ℤ) ∣ (s : ℤ) ^ 8 * ((s : ℤ) ^ 2 - m2) from h9_mul)
    obtain ⟨t, ht⟩ : (9 : ℤ) ∣ (s : ℤ) ^ 2 - m2 :=
      Int.natCast_dvd.mpr ((coprime_nine_pow h3s).dvd_of_dvd_mul_left h9_nat)
    exact ⟨-t, by linarith only [ht]⟩
  obtain ⟨k, hk⟩ := h9_diff
  have hm2_eq : m2 = (s : ℤ) ^ 2 + 9 * k := by linarith only [hk]
  have hm1_eq : m₁ = 9 * (s : ℤ) ^ 2 + 81 * k := by rw [hm2, hm2_eq]; ring
  have hY2_eq : Y₂ ^ 2 = 89 * (s : ℤ) ^ 10 + 800 * k * (s : ℤ) ^ 8 +
      27840 * ((s : ℤ) ^ 2 + 9 * k) ^ 2 * (s : ℤ) ^ 6 +
      4147200 * ((s : ℤ) ^ 2 + 9 * k) ^ 3 * (s : ℤ) ^ 4 +
      279936000 * ((s : ℤ) ^ 2 + 9 * k) ^ 4 * (s : ℤ) ^ 2 +
      6046617600 * ((s : ℤ) ^ 2 + 9 * k) ^ 5 := by
    have h9 : 9 * Y₂ ^ 2 = 9 * (89 * (s : ℤ) ^ 10 + 800 * k * (s : ℤ) ^ 8 +
        27840 * ((s : ℤ) ^ 2 + 9 * k) ^ 2 * (s : ℤ) ^ 6 +
        4147200 * ((s : ℤ) ^ 2 + 9 * k) ^ 3 * (s : ℤ) ^ 4 +
        279936000 * ((s : ℤ) ^ 2 + 9 * k) ^ 4 * (s : ℤ) ^ 2 +
        6046617600 * ((s : ℤ) ^ 2 + 9 * k) ^ 5) := by
      rw [hY₂, hm2_eq] at hY1_eq; linear_combination hY1_eq
    linarith only [h9]
  have hY2_mod3 : (Y₂ : ZMod 3) ^ 2 = 2 + 2 * (k : ZMod 3) := by
    have h := congrArg (Int.cast (R := ZMod 3)) hY2_eq
    push_cast at h
    have hs_sq : (s : ZMod 3) ^ 2 = 1 := by
      have hchk : ∀ x : ZMod 3, x ≠ 0 → x ^ 2 = 1 := by decide
      exact hchk (s : ZMod 3) hs3_ne
    have hs8 : (s : ZMod 3) ^ 8 = 1 := by
      rw [show (s : ZMod 3) ^ 8 = ((s : ZMod 3) ^ 2) ^ 4 by ring, hs_sq, one_pow]
    have hs10 : (s : ZMod 3) ^ 10 = 1 := by
      rw [show (s : ZMod 3) ^ 10 = ((s : ZMod 3) ^ 2) ^ 5 by ring, hs_sq, one_pow]
    have c0 : (89 : ZMod 3) = 2 := by decide
    have c1 : (800 : ZMod 3) = 2 := by decide
    have c2 : (27840 : ZMod 3) = 0 := by decide
    have c3 : (4147200 : ZMod 3) = 0 := by decide
    have c4 : (279936000 : ZMod 3) = 0 := by decide
    have c5 : (6046617600 : ZMod 3) = 0 := by decide
    rw [hs10, hs8, c0, c1, c2, c3, c4, c5] at h
    linear_combination h
  have hk_mod3 : k % 3 = 1 ∨ k % 3 = 2 := by
    by_contra hne
    have hk0_3 : k % 3 = 0 := by omega
    have hkz : (k : ZMod 3) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd k 3).mpr ⟨k / 3, by omega⟩
    rw [hkz] at hY2_mod3
    have hchk : ∀ z : ZMod 3, z ^ 2 ≠ 2 + 2 * 0 := by decide
    exact hchk (Y₂ : ZMod 3) hY2_mod3
  have hk0 : k ≠ 0 := by intro h; subst h; omega
  have hcop_k : IsCoprime k (s : ℤ) := by
    obtain ⟨u, v, huv⟩ := hm1_eq ▸ hcop
    exact ⟨81 * u, 9 * u * (s : ℤ) + v, by linear_combination huv⟩
  have hsharp_k : -397 * (s : ℤ) ^ 2 < 3483 * k := by
    rw [hm1_eq] at hsharp; linarith only [hsharp]
  have hk_neg_s : k < 0 → 5 ≤ s := by
    intro hkneg
    have hk1 : k ≤ -1 := by omega
    have h1 : (3483 : ℤ) < 397 * (s : ℤ) ^ 2 := by linarith only [hsharp_k, hk1]
    have hs3z : (3 : ℤ) ≤ (s : ℤ) := by
      by_contra hlt
      have hs0 : (0 : ℤ) ≤ (s : ℤ) := Int.natCast_nonneg s
      nlinarith only [h1, hs0, hlt]
    have hs3 : 3 ≤ s := by exact_mod_cast hs3z
    have hs_ne3 : s ≠ 3 := fun h => h3s (by subst h; exact dvd_refl 3)
    obtain ⟨j, hj⟩ := hsO
    omega
  have hk5 : 5 ∣ s → k % 5 = 1 ∨ k % 5 = 4 := by
    intro h5
    obtain ⟨s1, hs1⟩ := h5
    have h1 := h5s ⟨s1, hs1⟩
    have hs_eq : (s : ℤ) = 5 * (s1 : ℤ) := by exact_mod_cast hs1
    have h5m : m₁ - 81 * k = 5 * (45 * (s1 : ℤ) ^ 2) := by
      rw [hm1_eq, hs_eq]; ring
    omega
  have hY2_odd : Odd Y₂ := by
    obtain ⟨j, hj⟩ := hY1_odd
    have : Y₂ % 2 = 1 := by omega
    exact ⟨Y₂ / 2, by omega⟩
  have hY2_3iff : (3 : ℤ) ∣ Y₂ ↔ k % 3 = 2 := by
    constructor
    · intro h3Y2
      have h0 : (Y₂ : ZMod 3) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd Y₂ 3).mpr h3Y2
      rw [h0] at hY2_mod3
      rcases hk_mod3 with h1 | h2
      · have hkz : (k : ZMod 3) = 1 := by
          have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd (k - 1) 3).mpr ⟨(k - 1) / 3, by omega⟩
          push_cast at hz; linear_combination hz
        rw [hkz] at hY2_mod3
        exact absurd hY2_mod3 (by decide)
      · exact h2
    · intro hk2
      have hkz : (k : ZMod 3) = 2 := by
        have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd (k - 2) 3).mpr ⟨(k - 2) / 3, by omega⟩
        push_cast at hz; linear_combination hz
      rw [hkz] at hY2_mod3
      have hY2_0 : (Y₂ : ZMod 3) = 0 := by
        have hchk : ∀ z : ZMod 3, z ^ 2 = 2 + 2 * 2 → z = 0 := by decide
        exact hchk (Y₂ : ZMod 3) hY2_mod3
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd Y₂ 3).mp hY2_0
  have hY2_5iff : 5 ∣ s ↔ (5 : ℤ) ∣ Y₂ := by
    rw [hY1_5iff, hY₂]
    constructor
    · intro h5
      have habs : ((3 : ℤ) * Y₂).natAbs = 3 * Y₂.natAbs := by rw [Int.natAbs_mul]; rfl
      have h5n : 5 ∣ 3 * Y₂.natAbs := by
        rw [← habs]; exact Int.natCast_dvd.mp (show ((5 : ℕ) : ℤ) ∣ 3 * Y₂ from h5)
      exact Int.natCast_dvd.mpr (((by decide : Nat.Coprime 5 3)).dvd_of_dvd_mul_left h5n)
    · exact fun h => dvd_mul_of_dvd_right h 3
  have hY2_n25 : 5 ∣ s → ¬ (25 : ℤ) ∣ Y₂ := fun h5 h25 => hY1_n25 h5 (hY₂ ▸ dvd_mul_of_dvd_right h25 3)
  exact hH2 s k Y₂ hs hsO h3s hk0 hcop_k hk_mod3 hsharp_k hk_neg_s hk5 hY2_odd hY2_3iff
    hY2_5iff hY2_n25 hY2_eq

private theorem branch_dvd3 (hH1 : H1) (hH2 : H2)
    {s : ℕ} {m₁ Y : ℤ}
    (hs : 0 < s) (hsO : Odd s) (h3s : ¬ 3 ∣ s) (hm0 : m₁ ≠ 0) (hcop : IsCoprime m₁ (s : ℤ))
    (hsharp : -10 * (s : ℤ) ^ 2 < 43 * m₁) (h5s : 5 ∣ s → m₁ % 5 = 1 ∨ m₁ % 5 = 4)
    (hYO : Odd Y) (h5iff : 5 ∣ s ↔ (5 : ℤ) ∣ Y) (hn25Y : 5 ∣ s → ¬ (25 : ℤ) ∣ Y)
    (hmod32_even : (2 : ℤ) ∣ m₁ → (32 : ℤ) ∣ Y - 3 * (s : ℤ) ^ 5 ∨ (32 : ℤ) ∣ Y + 3 * (s : ℤ) ^ 5)
    (hmod32_odd : ¬ (2 : ℤ) ∣ m₁ → (32 : ℤ) ∣ Y - (3 * (s : ℤ) ^ 5 + 16) ∨
      (32 : ℤ) ∣ Y + (3 * (s : ℤ) ^ 5 + 16))
    (h3m : m₁ % 3 = 0)
    (heq : Y ^ 2 = 9 * (s : ℤ) ^ 10 + 800 * m₁ * (s : ℤ) ^ 8 + 27840 * m₁ ^ 2 * (s : ℤ) ^ 6 +
      460800 * m₁ ^ 3 * (s : ℤ) ^ 4 + 3456000 * m₁ ^ 4 * (s : ℤ) ^ 2 + 8294400 * m₁ ^ 5) :
    False := by
  have h3m_dvd : (3 : ℤ) ∣ m₁ := ⟨m₁ / 3, by omega⟩
  have h3Y : (3 : ℤ) ∣ Y := by
    have h3Y2 : (3 : ℤ) ∣ Y ^ 2 := by
      rw [heq]
      refine dvd_add (dvd_add (dvd_add (dvd_add (dvd_add ?_ ?_) ?_) ?_) ?_) ?_
      · exact dvd_mul_of_dvd_left (by decide : (3 : ℤ) ∣ 9) _
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h3m_dvd _) _
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : (3 : ℤ) ∣ 27840) _) _
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : (3 : ℤ) ∣ 460800) _) _
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : (3 : ℤ) ∣ 3456000) _) _
      · exact dvd_mul_of_dvd_left (by decide : (3 : ℤ) ∣ 8294400) _
    have h3Y_nat : 3 ∣ Y.natAbs ^ 2 := by
      rw [← Int.natAbs_pow]
      exact Int.natCast_dvd.mp (show ((3 : ℕ) : ℤ) ∣ Y ^ 2 from h3Y2)
    exact Int.natCast_dvd.mpr ((by decide : Nat.Prime 3).dvd_of_dvd_pow h3Y_nat)
  obtain ⟨Y₁, hY₁⟩ := h3Y
  have h9m : (9 : ℤ) ∣ m₁ := by
    have h9_rhs : (9 : ℤ) ∣ 800 * m₁ * (s : ℤ) ^ 8 := by
      obtain ⟨m', hm'⟩ := h3m_dvd
      have h1 : 800 * m₁ * (s : ℤ) ^ 8 = 9 * (Y₁ ^ 2 - (s : ℤ) ^ 10 - 27840 * m' ^ 2 * (s : ℤ) ^ 6 -
          1382400 * m' ^ 3 * (s : ℤ) ^ 4 - 31104000 * m' ^ 4 * (s : ℤ) ^ 2 -
          223948800 * m' ^ 5) := by
        rw [hm']
        rw [hm', hY₁] at heq
        linear_combination -heq
      exact ⟨_, h1⟩
    have h9_nat : 9 ∣ 800 * m₁.natAbs * s ^ 8 := by
      have habs : ((800 : ℤ) * m₁ * (s : ℤ) ^ 8).natAbs = 800 * m₁.natAbs * s ^ 8 := by
        rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]; rfl
      rw [← habs]
      exact Int.natCast_dvd.mp (show ((9 : ℕ) : ℤ) ∣ 800 * m₁ * (s : ℤ) ^ 8 from h9_rhs)
    have hcop_800 : Nat.Coprime 9 800 := by decide
    have h9_m1 : 9 ∣ 800 * m₁.natAbs := (coprime_nine_pow h3s).dvd_of_dvd_mul_right h9_nat
    exact Int.natCast_dvd.mpr (hcop_800.dvd_of_dvd_mul_left h9_m1)
  obtain ⟨m2, hm2⟩ := h9m
  have hY1_eq : Y₁ ^ 2 = (s : ℤ) ^ 10 + 800 * m2 * (s : ℤ) ^ 8 + 250560 * m2 ^ 2 * (s : ℤ) ^ 6 +
      37324800 * m2 ^ 3 * (s : ℤ) ^ 4 + 2519424000 * m2 ^ 4 * (s : ℤ) ^ 2 +
      54419558400 * m2 ^ 5 := by
    have h9 : 9 * Y₁ ^ 2 = 9 * ((s : ℤ) ^ 10 + 800 * m2 * (s : ℤ) ^ 8 +
        250560 * m2 ^ 2 * (s : ℤ) ^ 6 + 37324800 * m2 ^ 3 * (s : ℤ) ^ 4 +
        2519424000 * m2 ^ 4 * (s : ℤ) ^ 2 + 54419558400 * m2 ^ 5) := by
      rw [hY₁, hm2] at heq; linear_combination heq
    linarith only [h9]
  have hs3_ne : (s : ZMod 3) ≠ 0 := fun h => h3s ((ZMod.natCast_eq_zero_iff s 3).mp h)
  have hY1_mod3 : (Y₁ : ZMod 3) ^ 2 = 1 + 2 * (m2 : ZMod 3) := by
    have h := congrArg (Int.cast (R := ZMod 3)) hY1_eq
    push_cast at h
    have hs_sq : (s : ZMod 3) ^ 2 = 1 := by
      have hchk : ∀ x : ZMod 3, x ≠ 0 → x ^ 2 = 1 := by decide
      exact hchk (s : ZMod 3) hs3_ne
    have hs8 : (s : ZMod 3) ^ 8 = 1 := by
      rw [show (s : ZMod 3) ^ 8 = ((s : ZMod 3) ^ 2) ^ 4 by ring, hs_sq, one_pow]
    have hs10 : (s : ZMod 3) ^ 10 = 1 := by
      rw [show (s : ZMod 3) ^ 10 = ((s : ZMod 3) ^ 2) ^ 5 by ring, hs_sq, one_pow]
    have c1 : (800 : ZMod 3) = 2 := by decide
    have c2 : (250560 : ZMod 3) = 0 := by decide
    have c3 : (37324800 : ZMod 3) = 0 := by decide
    have c4 : (2519424000 : ZMod 3) = 0 := by decide
    have c5 : (54419558400 : ZMod 3) = 0 := by decide
    rw [hs10, hs8, c1, c2, c3, c4, c5] at h
    linear_combination h
  have hm2_mod3 : m2 % 3 = 0 ∨ m2 % 3 = 1 := by
    by_contra hne
    have hm2_2 : m2 % 3 = 2 := by omega
    have hm2z : (m2 : ZMod 3) = 2 := by
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd (m2 - 2) 3).mpr ⟨(m2 - 2) / 3, by omega⟩
      push_cast at hz; linear_combination hz
    rw [hm2z] at hY1_mod3
    have hchk : ∀ z : ZMod 3, z ^ 2 ≠ 1 + 2 * 2 := by decide
    exact hchk (Y₁ : ZMod 3) hY1_mod3
  have hY1_odd : Odd Y₁ := by
    obtain ⟨j, hj⟩ := hYO
    have : Y₁ % 2 = 1 := by omega
    exact ⟨Y₁ / 2, by omega⟩
  have hY1_5iff : 5 ∣ s ↔ (5 : ℤ) ∣ Y₁ := by
    rw [h5iff, hY₁]
    constructor
    · intro h5
      have habs : ((3 : ℤ) * Y₁).natAbs = 3 * Y₁.natAbs := by rw [Int.natAbs_mul]; rfl
      have h5n : 5 ∣ 3 * Y₁.natAbs := by
        rw [← habs]; exact Int.natCast_dvd.mp (show ((5 : ℕ) : ℤ) ∣ 3 * Y₁ from h5)
      exact Int.natCast_dvd.mpr (((by decide : Nat.Coprime 5 3)).dvd_of_dvd_mul_left h5n)
    · exact fun h => dvd_mul_of_dvd_right h 3
  have hY1_n25 : 5 ∣ s → ¬ (25 : ℤ) ∣ Y₁ := fun h5s h25 => hn25Y h5s (hY₁ ▸ dvd_mul_of_dvd_right h25 3)
  rcases hm2_mod3 with hm2_0 | hm2_1
  · exact branch_dvd27 hH1 hs hsO h3s hm0 hcop hsharp h5s hY₁ hm2 hY1_odd hY1_5iff hY1_n25
      hmod32_even hmod32_odd hY1_mod3 hm2_0 hY1_eq
  · exact branch_mod27_eq9 hH2 hs hsO h3s hcop hsharp h5s hm2 hs3_ne hY1_odd hY1_5iff hY1_n25
      hY1_mod3 hm2_1 hY1_eq

private theorem branch_mod3_eq2 (hH3 : H3)
    {s : ℕ} {m₁ Y : ℤ}
    (hs : 0 < s) (hsO : Odd s) (h3s : ¬ 3 ∣ s) (hm0 : m₁ ≠ 0) (hcop : IsCoprime m₁ (s : ℤ))
    (hsharp : -10 * (s : ℤ) ^ 2 < 43 * m₁) (h5s : 5 ∣ s → m₁ % 5 = 1 ∨ m₁ % 5 = 4)
    (hYO : Odd Y) (h5iff : 5 ∣ s ↔ (5 : ℤ) ∣ Y) (hn25Y : 5 ∣ s → ¬ (25 : ℤ) ∣ Y)
    (hdos : (Y - 3 * (s : ℤ) ^ 5) * (Y + 3 * (s : ℤ) ^ 5) =
      160 * m₁ * (5 * (s : ℤ) ^ 8 + 174 * m₁ * (s : ℤ) ^ 6 + 2880 * m₁ ^ 2 * (s : ℤ) ^ 4 +
        21600 * m₁ ^ 3 * (s : ℤ) ^ 2 + 51840 * m₁ ^ 4))
    (hmod32_even : (2 : ℤ) ∣ m₁ → (32 : ℤ) ∣ Y - 3 * (s : ℤ) ^ 5 ∨ (32 : ℤ) ∣ Y + 3 * (s : ℤ) ^ 5)
    (hmod32_odd : ¬ (2 : ℤ) ∣ m₁ → (32 : ℤ) ∣ Y - (3 * (s : ℤ) ^ 5 + 16) ∨
      (32 : ℤ) ∣ Y + (3 * (s : ℤ) ^ 5 + 16))
    (hm3 : m₁ % 3 = 2)
    (heq : Y ^ 2 = 9 * (s : ℤ) ^ 10 + 800 * m₁ * (s : ℤ) ^ 8 + 27840 * m₁ ^ 2 * (s : ℤ) ^ 6 +
      460800 * m₁ ^ 3 * (s : ℤ) ^ 4 + 3456000 * m₁ ^ 4 * (s : ℤ) ^ 2 + 8294400 * m₁ ^ 5) :
    False := by
  have hn3Y : ¬ (3 : ℤ) ∣ Y := by
    intro h3Y
    have hY3 : (Y : ZMod 3) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd Y 3).mpr h3Y
    have hs3 : (s : ZMod 3) ≠ 0 := fun h => h3s ((ZMod.natCast_eq_zero_iff s 3).mp h)
    have hs_sq : (s : ZMod 3) ^ 2 = 1 := by
      have hchk : ∀ x : ZMod 3, x ≠ 0 → x ^ 2 = 1 := by decide
      exact hchk (s : ZMod 3) hs3
    have hs8 : (s : ZMod 3) ^ 8 = 1 := by
      rw [show (s : ZMod 3) ^ 8 = ((s : ZMod 3) ^ 2) ^ 4 by ring, hs_sq, one_pow]
    have hm3z : (m₁ : ZMod 3) = 2 := by
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd (m₁ - 2) 3).mpr ⟨(m₁ - 2) / 3, by omega⟩
      push_cast at hz; linear_combination hz
    have h := congrArg (Int.cast (R := ZMod 3)) heq
    push_cast at h
    have c0 : (9 : ZMod 3) = 0 := by decide
    have c1 : (800 : ZMod 3) = 2 := by decide
    have c2 : (27840 : ZMod 3) = 0 := by decide
    have c3 : (460800 : ZMod 3) = 0 := by decide
    have c4 : (3456000 : ZMod 3) = 0 := by decide
    have c5 : (8294400 : ZMod 3) = 0 := by decide
    rw [hY3, hs8, hm3z, c0, c1, c2, c3, c4, c5] at h
    have hbad : (0 : ZMod 3) = 2 * 2 := by linear_combination h
    exact absurd hbad (by decide)
  exact hH3 s m₁ Y hs hsO h3s hm0 hcop hm3 hsharp h5s hYO hn3Y h5iff hn25Y
    hmod32_even hmod32_odd hdos heq

end Helpers

theorem main : H1 → H2 → H3 → OMA.R_BealConjecture_beal_conjecture_R3_H1_R3_H1_R1.H1 := by
  intro hH1 hH2 hH3 s m₁ Y hs hsO h3s hm0 hcop _ hm3 h5s heq
  have hsharp := real_bound_sharp hs heq
  obtain ⟨hYO, h5iff, hn25Y, hdos, hmod32_even, hmod32_odd⟩ := pa_basic_invariants hsO hcop heq
  rcases hm3 with h0 | h2
  · exact branch_dvd3 hH1 hH2 hs hsO h3s hm0 hcop hsharp h5s hYO h5iff hn25Y
      hmod32_even hmod32_odd h0 heq
  · exact branch_mod3_eq2 hH3 hs hsO h3s hm0 hcop hsharp h5s hYO h5iff hn25Y
      hdos hmod32_even hmod32_odd h2 heq

end OMA.R_BealConjecture_beal_conjecture_R3_H1_R3_H1_R1_H1_R1
