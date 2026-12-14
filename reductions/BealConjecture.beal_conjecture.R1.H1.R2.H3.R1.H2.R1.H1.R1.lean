import OMAReductions.R_BealConjecture_beal_conjecture_R1_H1_R2_H3_R1_H2_R1
import Mathlib

-- Reduction BealConjecture.beal_conjecture.R1.H1.R2.H3.R1.H2.R1.H1.R1
-- of step BealConjecture.beal_conjecture.R1.H1.R2.H3.R1.H2.R1.H1
-- Credit: @njridings (Gemini of the Forge / Antigravity)
-- Apache-2.0

/-!
# Complete Mod-25 Unramified Elimination, 5-Adic Valuation Collapse (`625 ∣ w`), and Congruence Tower
Reduction of `BealConjecture.beal_conjecture.R1.H1.R2.H3.R1.H2.R1.H1`

Proves unconditionally in `main` for the ramified `(3, 3, 5)` Eisenstein quintic
`a^5 = w * Q(u, w)` where `Q(u, w) = 5*u^4 - 270*u^3*w + 98415*u*w^3 - 531441*w^4`:
1. **Unconditional mod-25 elimination of `¬ (5 : ℤ) ∣ w`:**
   When `5 ∤ w`, `IsCoprime w Q(u, w)` yields `w = x^5` and `Q(u, w) = y^5` with `5 ∤ x`.
   In `ZMod 25`, `w = x^5 ∈ {1, 7, 18, 24}`, and direct 25-case checks prove
   `Q(u, w) ∉ {0, 1, 7, 18, 24}` for all `u : ZMod 25`, ruling out `¬ (5 : ℤ) ∣ w` completely.
2. **Exact 5-adic valuation collapse (`625 ∣ w`, `5 ∥ Q`, `5 ∣ a`) and `b`-quintic:**
   With `5 ∣ w` and `¬ 5 ∣ u`, `Q(u, 5*w₁) = 5 * Q₁(u, w₁)` with `Q₁ ≡ u^4 ≡ 1 (mod 5)`,
   forcing `w = 625 * x^5`, `Q = 5 * y^5`, `(a : ℤ) = 5 * x * y` (`0 < x * y`),
   `IsCoprime u x`, `IsCoprime x y`, and both reduced quintics:
   * `y^5 = b^2 - 854296875*b*x^10 + 145964630126953125*x^20`,
   * `y^5 = u^4 - 33750*u^3*x^5 + 4805419921875*u*x^15 - 16218292236328125*x^20`.
3. **Unconditional congruence tower:**
   * `y % 30 = 1` (`y % 2 = 1`, `y % 3 = 1`, `y % 5 = 1`), `¬ (11 : ℤ) ∣ y`.
   * `u % 25 ∈ {1, 7, 18, 24}`, `b % 25 ∈ {1, 24}`, `b % 11 ∈ {1, 7}` with `b % 11 = 1 ↔ 11 ∣ x`.
   * `y^5 % 2187 = b^2 % 2187` and `y^5 % 625 = b^2 % 625`.
4. **Sharp 2-adic parity split:**
   * `H1` (`(2 : ℤ) ∣ x`, i.e., `Even a`): proves `u % 2 = 1`, **`b % 24 = 1`**, and **`y % 240 = 1`**.
   * `H2` (`x % 2 = 1`, i.e., `Odd a`): proves `y % 30 = 1`, **`y % 8 = (b + 2) % 8`**, and the exact
     mod-4 `(u, x)` law `(u % 2 = 1 → y % 4 = (u * x) % 4) ∧ (u % 4 = 0 → y % 4 = 3) ∧ (u % 4 = 2 → y % 4 = 1)`.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R1_H1_R2_H3_R1_H2_R1_H1_R1

/-- Even-`x` (`2 ∣ x`, `Even a`) branch after full mod-25 elimination of `5 ∤ w` and exact
`w = 625 * x^5`, `Q = 5 * y^5` collapse, with `b % 24 = 1`, `y % 240 = 1`,
`u % 25 ∈ {1, 7, 18, 24}`, `b % 25 ∈ {1, 24}`, `b % 11 ∈ {1, 7}`, `¬ 11 ∣ y`,
`y^5 % 2187 = b^2 % 2187`, `y^5 % 625 = b^2 % 625`, and the exact `b`-quintic identity. -/
def H1 : Prop :=
  ∀ a b t : ℕ, ∀ u x y : ℤ,
    0 < a → 7 ≤ b → 0 < t → a.Coprime b → ¬ 3 ∣ b →
    (∀ q : ℕ, q.Prime → q ∣ b → q % 6 = 1) →
    (a : ℤ) = 5 * x * y → 0 < x * y →
    IsCoprime u x → IsCoprime x y →
    ¬ (3 : ℤ) ∣ u → ¬ (5 : ℤ) ∣ u → ¬ (5 : ℤ) ∣ y → ¬ (11 : ℤ) ∣ y →
    (2 : ℤ) ∣ x → u % 2 = 1 → b % 24 = 1 → y % 240 = 1 →
    (u % 25 = 1 ∨ u % 25 = 7 ∨ u % 25 = 18 ∨ u % 25 = 24) →
    (b % 25 = 1 ∨ b % 25 = 24) →
    (b % 11 = 1 ∨ b % 11 = 7) →
    (b % 11 = 1 → (11 : ℤ) ∣ x) →
    (b % 11 = 7 → ¬ (11 : ℤ) ∣ x) →
    y ^ 5 % 2187 = (b : ℤ) ^ 2 % 2187 → y ^ 5 % 625 = (b : ℤ) ^ 2 % 625 →
    (b : ℤ) = u ^ 2 - 16875 * u * x ^ 5 + 284765625 * x ^ 10 →
    y ^ 5 = (b : ℤ) ^ 2 - 854296875 * (b : ℤ) * x ^ 10 + 145964630126953125 * x ^ 20 →
    y ^ 5 ≠ u ^ 4 - 33750 * u ^ 3 * x ^ 5 + 4805419921875 * u * x ^ 15 -
      16218292236328125 * x ^ 20

/-- Odd-`x` (`x % 2 = 1`, `Odd a`) branch after full mod-25 elimination of `5 ∤ w` and exact
`w = 625 * x^5`, `Q = 5 * y^5` collapse, with `y % 30 = 1`, `y % 8 = (b + 2) % 8`,
exact mod-4 `(u, x)` law on `y`, `u % 25 ∈ {1, 7, 18, 24}`, `b % 25 ∈ {1, 24}`,
`b % 11 ∈ {1, 7}`, `¬ 11 ∣ y`, `y^5 % 2187 = b^2 % 2187`, `y^5 % 625 = b^2 % 625`. -/
def H2 : Prop :=
  ∀ a b t : ℕ, ∀ u x y : ℤ,
    0 < a → 7 ≤ b → 0 < t → a.Coprime b → ¬ 3 ∣ b →
    (∀ q : ℕ, q.Prime → q ∣ b → q % 6 = 1) →
    (a : ℤ) = 5 * x * y → 0 < x * y →
    IsCoprime u x → IsCoprime x y →
    ¬ (3 : ℤ) ∣ u → ¬ (5 : ℤ) ∣ u → ¬ (5 : ℤ) ∣ y → ¬ (11 : ℤ) ∣ y →
    x % 2 = 1 → y % 30 = 1 → y % 8 = ((b : ℤ) + 2) % 8 →
    (u % 2 = 1 → y % 4 = (u * x) % 4) →
    (u % 4 = 0 → y % 4 = 3) →
    (u % 4 = 2 → y % 4 = 1) →
    (u % 25 = 1 ∨ u % 25 = 7 ∨ u % 25 = 18 ∨ u % 25 = 24) →
    (b % 25 = 1 ∨ b % 25 = 24) →
    (b % 11 = 1 ∨ b % 11 = 7) →
    (b % 11 = 1 → (11 : ℤ) ∣ x) →
    (b % 11 = 7 → ¬ (11 : ℤ) ∣ x) →
    y ^ 5 % 2187 = (b : ℤ) ^ 2 % 2187 → y ^ 5 % 625 = (b : ℤ) ^ 2 % 625 →
    (b : ℤ) = u ^ 2 - 16875 * u * x ^ 5 + 284765625 * x ^ 10 →
    y ^ 5 = (b : ℤ) ^ 2 - 854296875 * (b : ℤ) * x ^ 10 + 145964630126953125 * x ^ 20 →
    y ^ 5 ≠ u ^ 4 - 33750 * u ^ 3 * x ^ 5 + 4805419921875 * u * x ^ 15 -
      16218292236328125 * x ^ 20

section Helpers

private theorem coprime_mul_eq_pow_both {a b c e : ℕ} (hcop : a.Coprime b)
    (hmul : a * b = c ^ e) : ∃ u v : ℕ, a = u ^ e ∧ b = v ^ e := by
  obtain ⟨u, hu⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hcop.gcd_eq_one) hmul
  obtain ⟨v, hv⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hcop.symm.gcd_eq_one)
    ((Nat.mul_comm b a).trans hmul)
  exact ⟨u, v, hu, hv⟩

private theorem int_pow5_inj {a b : ℤ} (h : a ^ 5 = b ^ 5) : a = b := by
  have habs : a.natAbs = b.natAbs := (Nat.pow_left_inj (by decide : 5 ≠ 0)).mp (by
    have h1 := congrArg Int.natAbs h
    simpa only [Int.natAbs_pow] using h1)
  rcases Int.natAbs_eq a with ha | ha <;> rcases Int.natAbs_eq b with hb | hb
  · rw [ha, hb, habs]
  · rw [ha, hb, habs] at h
    have hneg : (-(b.natAbs : ℤ)) ^ 5 = -((b.natAbs : ℤ) ^ 5) := by ring
    rw [hneg] at h
    have h0 : (b.natAbs : ℤ) ^ 5 = 0 := by linarith only [h]
    have hb0 : (b.natAbs : ℤ) = 0 := eq_zero_of_pow_eq_zero h0
    rw [ha, hb, habs, hb0]; ring
  · rw [ha, hb, habs] at h
    have hneg : (-(b.natAbs : ℤ)) ^ 5 = -((b.natAbs : ℤ) ^ 5) := by ring
    rw [hneg] at h
    have h0 : (b.natAbs : ℤ) ^ 5 = 0 := by linarith only [h]
    have hb0 : (b.natAbs : ℤ) = 0 := eq_zero_of_pow_eq_zero h0
    rw [ha, hb, habs, hb0]; ring
  · rw [ha, hb, habs]

private theorem int_coprime_mul_eq_pow5 {a b c : ℤ} (hcop : IsCoprime a b)
    (h : a * b = c ^ 5) : ∃ x y : ℤ, a = x ^ 5 ∧ b = y ^ 5 := by
  have hnat : a.natAbs * b.natAbs = c.natAbs ^ 5 := by
    have h1 := congrArg Int.natAbs h
    simpa only [Int.natAbs_mul, Int.natAbs_pow] using h1
  have hcop_nat : a.natAbs.Coprime b.natAbs := Int.isCoprime_iff_gcd_eq_one.mp hcop
  obtain ⟨u, v, hu, hv⟩ := coprime_mul_eq_pow_both hcop_nat hnat
  let x : ℤ := if 0 ≤ a then (u : ℤ) else -(u : ℤ)
  let y : ℤ := if 0 ≤ b then (v : ℤ) else -(v : ℤ)
  refine ⟨x, y, ?_, ?_⟩
  · dsimp only [x]
    split_ifs with ha
    · have := Int.natAbs_of_nonneg ha; rw [hu] at this; simpa only [Nat.cast_pow] using this.symm
    · have hneg : (a.natAbs : ℤ) = -a := by rcases Int.natAbs_eq a with h1 | h1 <;> omega
      rw [hu] at hneg
      have hcast : (u : ℤ) ^ 5 = -a := by exact_mod_cast hneg
      linear_combination hcast
  · dsimp only [y]
    split_ifs with hb
    · have := Int.natAbs_of_nonneg hb; rw [hv] at this; simpa only [Nat.cast_pow] using this.symm
    · have hneg : (b.natAbs : ℤ) = -b := by rcases Int.natAbs_eq b with h1 | h1 <;> omega
      rw [hv] at hneg
      have hcast : (v : ℤ) ^ 5 = -b := by exact_mod_cast hneg
      linear_combination hcast

private theorem zmod25_pow5_unit :
    ∀ x : ZMod 25, 5 * x ≠ 0 → (x ^ 5 = 1 ∨ x ^ 5 = 7 ∨ x ^ 5 = 18 ∨ x ^ 5 = 24) := by
  decide

private theorem zmod25_pow5_all :
    ∀ y : ZMod 25, y ^ 5 = 0 ∨ y ^ 5 = 1 ∨ y ^ 5 = 7 ∨ y ^ 5 = 18 ∨ y ^ 5 = 24 := by
  decide

private theorem zmod25_unram_kill (c : ZMod 25) (hc : c = 1 ∨ c = 7 ∨ c = 18 ∨ c = 24) :
    ∀ u : ZMod 25,
      let q := 5 * u ^ 4 - 270 * u ^ 3 * c + 98415 * u * c ^ 3 - 531441 * c ^ 4
      q ≠ 0 ∧ q ≠ 1 ∧ q ≠ 7 ∧ q ≠ 18 ∧ q ≠ 24 := by
  rcases hc with rfl | rfl | rfl | rfl <;> decide

private theorem zmod25_ram_u :
    ∀ u : ZMod 25, 5 * u ≠ 0 →
      u ^ 4 ≠ 0 ∧ u ^ 4 ≠ 7 ∧ u ^ 4 ≠ 18 ∧ u ^ 4 ≠ 24 ∧
      (u ^ 4 = 1 → u = 1 ∨ u = 7 ∨ u = 18 ∨ u = 24) := by
  decide

private theorem zmod25_ram_y :
    ∀ y : ZMod 25, y ^ 5 = 1 → 5 * (y - 1) = 0 := by
  decide

private theorem zmod3_pow5_eq_one : ∀ y : ZMod 3, y ^ 5 = 1 → y = 1 := by decide

private theorem zmod16_pow5_eq_one : ∀ y : ZMod 16, y ^ 5 = 1 → y = 1 := by decide

private theorem zmod11_pow5_all :
    ∀ z : ZMod 11, z ^ 5 = 0 ∨ z ^ 5 = 1 ∨ z ^ 5 = 10 := by
  decide

private theorem zmod11_pow5_eq_zero : ∀ z : ZMod 11, z ^ 5 = 0 → z = 0 := by decide

private theorem zmod11_law (x5 : ZMod 11) (hx5 : x5 = 0 ∨ x5 = 1 ∨ x5 = 10) :
    ∀ u : ZMod 11,
      let b : ZMod 11 := u ^ 2 + 10 * u * x5 + x5 ^ 2
      let y5 : ZMod 11 := b ^ 2 + 8 * b * x5 ^ 2 + 4 * x5 ^ 4
      b ≠ 0 → (y5 = 0 ∨ y5 = 1 ∨ y5 = 10) →
      (b = 1 ∧ x5 = 0 ∧ y5 = 1) ∨ (b = 7 ∧ (x5 = 1 ∨ x5 = 10) ∧ y5 = 10) := by
  rcases hx5 with rfl | rfl | rfl <;> decide

private theorem zmod8_odd_pow10 :
    ∀ x : ZMod 8, 4 * x ≠ 0 → x ^ 10 = 1 ∧ x ^ 20 = 1 := by
  decide

private theorem zmod8_odd_b_law :
    ∀ b y : ZMod 8, 4 * b ≠ 0 → y ^ 5 = b ^ 2 - 3 * b + 5 → y = b + 2 := by
  decide

private theorem zmod4_odd_x_law (u x : ZMod 4) (hx : x = 1 ∨ x = 3) :
    ∀ y : ZMod 4,
      y ^ 5 = u ^ 4 - 2 * u ^ 3 * x ^ 5 + 3 * u * x ^ 15 - x ^ 20 →
      (y = 1 ∨ y = 3) ∧
      ((u = 1 ∨ u = 3) → y = u * x) ∧
      (u = 0 → y = 3) ∧
      (u = 2 → y = 1) := by
  have hu : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 :=
    (by decide : ∀ z : ZMod 4, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3) u
  rcases hx with rfl | rfl <;> rcases hu with rfl | rfl | rfl | rfl <;> decide

private theorem emod4_eq_of_dvd {y z : ℤ} (h : (4 : ℤ) ∣ y - z) : y % 4 = z % 4 := by
  obtain ⟨k, hk⟩ := h
  omega

private theorem zmod_eq_to_dvd (m : ℕ) {z r : ℤ}
    (h : (z : ZMod m) = (r : ZMod m)) : (m : ℤ) ∣ z - r := by
  have hz0 : ((z - r : ℤ) : ZMod m) = 0 := by push_cast; linear_combination h
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd (z - r) m).mp hz0

private theorem five_mul_zmod25_ne_zero {z : ℤ} (h5 : ¬ (5 : ℤ) ∣ z) :
    5 * (z : ZMod 25) ≠ 0 := by
  intro h0
  have h0' : ((5 * z : ℤ) : ZMod 25) = 0 := by push_cast; exact h0
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (5 * z) 25).mp h0'
  exact h5 ⟨k, by omega⟩

private theorem four_mul_zmod8_ne_zero {z : ℤ} (h2 : ¬ (2 : ℤ) ∣ z) :
    4 * (z : ZMod 8) ≠ 0 := by
  intro h0
  have h0' : ((4 * z : ℤ) : ZMod 8) = 0 := by push_cast; exact h0
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (4 * z) 8).mp h0'
  exact h2 ⟨k, by omega⟩

private theorem five_dvd_w {a : ℕ} {u w : ℤ} (hcop : IsCoprime u w)
    (heq : (a : ℤ) ^ 5 = w * (5 * u ^ 4 - 270 * u ^ 3 * w + 98415 * u * w ^ 3 - 531441 * w ^ 4)) :
    (5 : ℤ) ∣ w := by
  by_contra h5w
  set Q : ℤ := 5 * u ^ 4 - 270 * u ^ 3 * w + 98415 * u * w ^ 3 - 531441 * w ^ 4
  have hcop_wQ : IsCoprime w Q := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hne
    have hqw : (q : ℤ) ∣ w := dvd_trans (Int.ofNat_dvd.mpr hqd) (Int.gcd_dvd_left _ _)
    have hqQ : (q : ℤ) ∣ Q := dvd_trans (Int.ofNat_dvd.mpr hqd) (Int.gcd_dvd_right _ _)
    have hq_ne5 : q ≠ 5 := by rintro rfl; exact h5w hqw
    have hq_int : Prime (q : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hq)
    have hq5u4 : (q : ℤ) ∣ 5 * u ^ 4 := by
      obtain ⟨j, hj⟩ := hqw
      obtain ⟨c, hc⟩ := hqQ
      refine ⟨c + j * (270 * u ^ 3 - 98415 * u * w ^ 2 + 531441 * w ^ 3), ?_⟩
      dsimp only [Q] at hc
      linear_combination hc + (270 * u ^ 3 - 98415 * u * w ^ 2 + 531441 * w ^ 3) * hj
    have hqu : (q : ℤ) ∣ u := hq_int.dvd_of_dvd_pow ((hq_int.dvd_mul.mp hq5u4).resolve_left fun h5 =>
      hq_ne5 ((Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 5)).mp
        (by exact_mod_cast h5 : q ∣ 5)))
    have hqg : q ∣ Int.gcd u w := Int.dvd_gcd hqu hqw
    rw [Int.isCoprime_iff_gcd_eq_one.mp hcop] at hqg
    exact hq.ne_one (Nat.eq_one_of_dvd_one hqg)
  obtain ⟨x, y, hx, hy⟩ := int_coprime_mul_eq_pow5 hcop_wQ heq.symm
  have h5x : ¬ (5 : ℤ) ∣ x := fun h => h5w (hx ▸ dvd_pow h (by decide))
  have hx5 : (x : ZMod 25) ^ 5 = 1 ∨ (x : ZMod 25) ^ 5 = 7 ∨
      (x : ZMod 25) ^ 5 = 18 ∨ (x : ZMod 25) ^ 5 = 24 :=
    zmod25_pow5_unit (x : ZMod 25) (five_mul_zmod25_ne_zero h5x)
  have hwZ : (w : ZMod 25) = (x : ZMod 25) ^ 5 := by rw [hx]; push_cast; rfl
  rw [← hwZ] at hx5
  have hkill := zmod25_unram_kill (w : ZMod 25) hx5 (u : ZMod 25)
  have hQZ : (y : ZMod 25) ^ 5 =
      5 * (u : ZMod 25) ^ 4 - 270 * (u : ZMod 25) ^ 3 * (w : ZMod 25) +
      98415 * (u : ZMod 25) * (w : ZMod 25) ^ 3 - 531441 * (w : ZMod 25) ^ 4 := by
    have h1 := congrArg (fun z : ℤ => (z : ZMod 25)) hy
    dsimp only [Q] at h1
    push_cast at h1
    exact h1.symm
  rcases zmod25_pow5_all (y : ZMod 25) with hy0 | hy1 | hy7 | hy18 | hy24
  · exact hkill.1 (hQZ.symm.trans hy0)
  · exact hkill.2.1 (hQZ.symm.trans hy1)
  · exact hkill.2.2.1 (hQZ.symm.trans hy7)
  · exact hkill.2.2.2.1 (hQZ.symm.trans hy18)
  · exact hkill.2.2.2.2 (hQZ.symm.trans hy24)

private theorem mod11_constraints {b : ℕ} {u x y : ℤ}
    (hq6 : ∀ q : ℕ, q.Prime → q ∣ b → q % 6 = 1)
    (hb_x : (b : ℤ) = u ^ 2 - 16875 * u * x ^ 5 + 284765625 * x ^ 10)
    (hy_b_poly : y ^ 5 = (b : ℤ) ^ 2 - 854296875 * (b : ℤ) * x ^ 10 +
      145964630126953125 * x ^ 20) :
    (b % 11 = 1 ∨ b % 11 = 7) ∧ (b % 11 = 1 → (11 : ℤ) ∣ x) ∧
    (b % 11 = 7 → ¬ (11 : ℤ) ∣ x) ∧ ¬ (11 : ℤ) ∣ y := by
  have h11b : ¬ 11 ∣ b := fun h => by have := hq6 11 (by decide) h; omega
  have hb11_ne : (b : ZMod 11) ≠ 0 := fun h0 => by
    have h0' : ((b : ℤ) : ZMod 11) = 0 := by simpa only [Int.cast_natCast] using h0
    exact h11b (by exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd (b : ℤ) 11).mp h0')
  have hb11_eq : (b : ZMod 11) = (u : ZMod 11) ^ 2 + 10 * (u : ZMod 11) * (x : ZMod 11) ^ 5 +
      ((x : ZMod 11) ^ 5) ^ 2 := by
    have h11d : (11 : ℤ) ∣ (b : ℤ) - (u ^ 2 + 10 * u * x ^ 5 + (x ^ 5) ^ 2) :=
      ⟨-1535 * u * x ^ 5 + 25887784 * x ^ 10, by linear_combination hb_x⟩
    have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 11).mpr h11d
    push_cast at h0
    linear_combination h0
  have hy11_eq : (y : ZMod 11) ^ 5 = (b : ZMod 11) ^ 2 +
      8 * (b : ZMod 11) * ((x : ZMod 11) ^ 5) ^ 2 + 4 * ((x : ZMod 11) ^ 5) ^ 4 := by
    have h11d : (11 : ℤ) ∣ y ^ 5 - ((b : ℤ) ^ 2 + 8 * (b : ℤ) * (x ^ 5) ^ 2 +
        4 * (x ^ 5) ^ 4) :=
      ⟨-77663353 * (b : ℤ) * x ^ 10 + 13269511829723011 * x ^ 20, by linear_combination hy_b_poly⟩
    have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 11).mpr h11d
    push_cast at h0
    linear_combination h0
  have hlaw := zmod11_law ((x : ZMod 11) ^ 5) (zmod11_pow5_all (x : ZMod 11)) (u : ZMod 11)
    (by rw [← hb11_eq]; exact hb11_ne)
    (by rw [← hb11_eq, ← hy11_eq]; exact zmod11_pow5_all (y : ZMod 11))
  rw [← hb11_eq, ← hy11_eq] at hlaw
  rcases hlaw with ⟨hb1, hx0, hy1⟩ | ⟨hb7, hxnz, hy10⟩
  · have hb_m : b % 11 = 1 := by
      obtain ⟨k, hk⟩ := zmod_eq_to_dvd 11 (z := (b : ℤ)) (r := 1) (by simpa using hb1)
      omega
    have h11x : (11 : ℤ) ∣ x :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd x 11).mp (zmod11_pow5_eq_zero (x : ZMod 11) hx0)
    have h11y : ¬ (11 : ℤ) ∣ y := fun hy11 => by
      have hy0 : (y : ZMod 11) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd y 11).mpr hy11
      rw [hy0] at hy1
      exact absurd hy1 (by decide)
    exact ⟨Or.inl hb_m, fun _ => h11x, fun h7 => by omega, h11y⟩
  · have hb_m : b % 11 = 7 := by
      obtain ⟨k, hk⟩ := zmod_eq_to_dvd 11 (z := (b : ℤ)) (r := 7) (by simpa using hb7)
      omega
    have h11x : ¬ (11 : ℤ) ∣ x := fun hx11 => by
      have hx0 : (x : ZMod 11) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd x 11).mpr hx11
      rw [hx0] at hxnz
      rcases hxnz with h | h <;> exact absurd h (by decide)
    have h11y : ¬ (11 : ℤ) ∣ y := fun hy11 => by
      have hy0 : (y : ZMod 11) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd y 11).mpr hy11
      rw [hy0] at hy10
      exact absurd hy10 (by decide)
    exact ⟨Or.inr hb_m, fun h1' => by omega, fun _ => h11x, h11y⟩

private theorem even_x_branch {b : ℕ} {u x y : ℤ}
    (hcop_ux : IsCoprime u x) (h3u : ¬ (3 : ℤ) ∣ u)
    (hy_mod3 : y % 3 = 1) (hy_mod5 : y % 5 = 1)
    (hb_x : (b : ℤ) = u ^ 2 - 16875 * u * x ^ 5 + 284765625 * x ^ 10)
    (hy_poly : y ^ 5 = u ^ 4 - 33750 * u ^ 3 * x ^ 5 + 4805419921875 * u * x ^ 15 -
      16218292236328125 * x ^ 20)
    (h2x : (2 : ℤ) ∣ x) :
    u % 2 = 1 ∧ b % 24 = 1 ∧ y % 240 = 1 := by
  obtain ⟨x₁, hx₁⟩ := h2x
  have hu_odd : u % 2 = 1 := by
    by_contra h0
    have h2u : (2 : ℤ) ∣ u := ⟨u / 2, by omega⟩
    have h2g : 2 ∣ Int.gcd u x := Int.dvd_gcd h2u ⟨x₁, hx₁⟩
    rw [Int.isCoprime_iff_gcd_eq_one.mp hcop_ux] at h2g; omega
  have hb_mod24 : b % 24 = 1 := by
    have hu3 : u % 3 = 1 ∨ u % 3 = 2 := by
      rcases (by omega : u % 3 = 0 ∨ u % 3 = 1 ∨ u % 3 = 2) with h0 | h1' | h2'
      · exact False.elim (h3u ⟨u / 3, by omega⟩)
      · left; exact h1'
      · right; exact h2'
    obtain ⟨k, hk⟩ : ∃ k : ℤ, (b : ℤ) - u ^ 2 = 24 * k :=
      ⟨-22500 * u * x₁ ^ 5 + 12150000000 * x₁ ^ 10, by
        have hb_x' := hb_x; rw [hx₁] at hb_x'; linear_combination hb_x'⟩
    obtain ⟨qu, hqu⟩ : ∃ qu : ℤ, u = 12 * qu + u % 12 := ⟨u / 12, by omega⟩
    rcases (by omega : u % 12 = 1 ∨ u % 12 = 5 ∨ u % 12 = 7 ∨ u % 12 = 11) with
        hr | hr | hr | hr
    · obtain ⟨m, hm⟩ : ∃ m : ℤ, u ^ 2 = 24 * m + 1 := ⟨6 * qu ^ 2 + qu, by rw [hqu, hr]; ring⟩
      omega
    · obtain ⟨m, hm⟩ : ∃ m : ℤ, u ^ 2 = 24 * m + 1 :=
        ⟨6 * qu ^ 2 + 5 * qu + 1, by rw [hqu, hr]; ring⟩
      omega
    · obtain ⟨m, hm⟩ : ∃ m : ℤ, u ^ 2 = 24 * m + 1 :=
        ⟨6 * qu ^ 2 + 7 * qu + 2, by rw [hqu, hr]; ring⟩
      omega
    · obtain ⟨m, hm⟩ : ∃ m : ℤ, u ^ 2 = 24 * m + 1 :=
        ⟨6 * qu ^ 2 + 11 * qu + 5, by rw [hqu, hr]; ring⟩
      omega
  have hu4_16 : u ^ 4 % 16 = 1 := by
    obtain ⟨q, hq⟩ : ∃ q : ℤ, u = 2 * q + 1 := ⟨u / 2, by omega⟩
    rcases (by omega : q % 2 = 0 ∨ q % 2 = 1) with h0 | h1'
    · obtain ⟨k, hk⟩ : ∃ k : ℤ, q = 2 * k := ⟨q / 2, by omega⟩
      obtain ⟨m, hm⟩ : ∃ m : ℤ, u ^ 4 = 16 * m + 1 :=
        ⟨16 * k ^ 4 + 16 * k ^ 3 + 6 * k ^ 2 + k, by rw [hq, hk]; ring⟩
      omega
    · obtain ⟨k, hk⟩ : ∃ k : ℤ, q = 2 * k + 1 := ⟨q / 2, by omega⟩
      obtain ⟨m, hm⟩ : ∃ m : ℤ, u ^ 4 = 16 * m + 1 :=
        ⟨16 * k ^ 4 + 48 * k ^ 3 + 54 * k ^ 2 + 27 * k + 5, by rw [hq, hk]; ring⟩
      omega
  have hy5_16 : (y : ZMod 16) ^ 5 = 1 := by
    have h16d : (16 : ℤ) ∣ y ^ 5 - u ^ 4 := by
      refine ⟨-67500 * u ^ 3 * x₁ ^ 5 + 9841500000000000 * u * x₁ ^ 15 -
        1062882000000000000000 * x₁ ^ 20, ?_⟩
      have hy_poly' := hy_poly
      rw [hx₁] at hy_poly'
      linear_combination hy_poly'
    clear hb_x hy_poly
    have h16u : (16 : ℤ) ∣ u ^ 4 - 1 := ⟨(u ^ 4 - 1) / 16, by omega⟩
    have h16y : (16 : ℤ) ∣ y ^ 5 - 1 := by
      have : y ^ 5 - 1 = (y ^ 5 - u ^ 4) + (u ^ 4 - 1) := by ring
      rw [this]; exact dvd_add h16d h16u
    have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (y ^ 5 - 1) 16).mpr h16y
    push_cast at h0
    linear_combination h0
  clear hb_x hy_poly
  have hy_mod16 : y % 16 = 1 := by
    obtain ⟨k, hk⟩ := zmod_eq_to_dvd 16 (r := 1)
      (by simpa using zmod16_pow5_eq_one (y : ZMod 16) hy5_16)
    omega
  exact ⟨hu_odd, hb_mod24, by omega⟩

private theorem odd_x_branch {b : ℕ} {u x y : ℤ}
    (hq6 : ∀ q : ℕ, q.Prime → q ∣ b → q % 6 = 1)
    (hy_mod3 : y % 3 = 1) (hy_mod5 : y % 5 = 1)
    (hy_b_poly : y ^ 5 = (b : ℤ) ^ 2 - 854296875 * (b : ℤ) * x ^ 10 +
      145964630126953125 * x ^ 20)
    (hy_poly : y ^ 5 = u ^ 4 - 33750 * u ^ 3 * x ^ 5 + 4805419921875 * u * x ^ 15 -
      16218292236328125 * x ^ 20)
    (h2x : ¬ (2 : ℤ) ∣ x) :
    x % 2 = 1 ∧ y % 30 = 1 ∧ y % 8 = ((b : ℤ) + 2) % 8 ∧
    (u % 2 = 1 → y % 4 = (u * x) % 4) ∧
    (u % 4 = 0 → y % 4 = 3) ∧
    (u % 4 = 2 → y % 4 = 1) := by
  have hy8_eq : (y : ZMod 8) ^ 5 = (b : ZMod 8) ^ 2 - 3 * (b : ZMod 8) + 5 := by
    have hx8 := zmod8_odd_pow10 (x : ZMod 8) (four_mul_zmod8_ne_zero h2x)
    have h8d : (8 : ℤ) ∣ y ^ 5 - ((b : ℤ) ^ 2 - 3 * (b : ℤ) * x ^ 10 + 5 * x ^ 20) :=
      ⟨-106787109 * (b : ℤ) * x ^ 10 + 18245578765869140 * x ^ 20, by
        linear_combination hy_b_poly⟩
    have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mpr h8d
    push_cast at h0
    rw [hx8.1, hx8.2] at h0
    linear_combination h0
  have hy_z4_eq : (y : ZMod 4) ^ 5 =
      (u : ZMod 4) ^ 4 - 2 * (u : ZMod 4) ^ 3 * (x : ZMod 4) ^ 5 +
      3 * (u : ZMod 4) * (x : ZMod 4) ^ 15 - (x : ZMod 4) ^ 20 := by
    have h4d : (4 : ℤ) ∣ y ^ 5 - (u ^ 4 - 2 * u ^ 3 * x ^ 5 + 3 * u * x ^ 15 - x ^ 20) :=
      ⟨-8437 * u ^ 3 * x ^ 5 + 1201354980468 * u * x ^ 15 - 4054573059082031 * x ^ 20,
        by linear_combination hy_poly⟩
    have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mpr h4d
    push_cast at h0
    linear_combination h0
  clear hy_b_poly hy_poly
  have hx_odd : x % 2 = 1 := by
    by_contra h0; exact h2x ⟨x / 2, by omega⟩
  have hy_mod8 : y % 8 = ((b : ℤ) + 2) % 8 := by
    have h2b : ¬ (2 : ℤ) ∣ (b : ℤ) := fun h => by
      have h2bN : 2 ∣ b := by exact_mod_cast h
      have := hq6 2 (by decide) h2bN
      omega
    have hb8_ne : 4 * (b : ZMod 8) ≠ 0 := by
      simpa only [Int.cast_natCast] using four_mul_zmod8_ne_zero h2b
    have hy8 := zmod8_odd_b_law (b : ZMod 8) (y : ZMod 8) hb8_ne hy8_eq
    obtain ⟨k, hk⟩ := zmod_eq_to_dvd 8 (z := y) (r := (b : ℤ) + 2) (by simpa using hy8)
    omega
  have hx_z4 : (x : ZMod 4) = 1 ∨ (x : ZMod 4) = 3 := by
    rcases (by omega : x % 4 = 1 ∨ x % 4 = 3) with h | h
    · left
      have h0 : ((x - 1 : ℤ) : ZMod 4) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd (x - 1) 4).mpr ⟨(x - 1) / 4, by omega⟩
      push_cast at h0; linear_combination h0
    · right
      have h0 : ((x - 3 : ℤ) : ZMod 4) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd (x - 3) 4).mpr ⟨(x - 3) / 4, by omega⟩
      push_cast at h0; linear_combination h0
  have hlaw4 := zmod4_odd_x_law (u : ZMod 4) (x : ZMod 4) hx_z4 (y : ZMod 4) hy_z4_eq
  have hy_odd : y % 2 = 1 := by
    rcases hlaw4.1 with h | h
    · obtain ⟨k, hk⟩ := zmod_eq_to_dvd 4 (r := 1) (by simpa using h); omega
    · obtain ⟨k, hk⟩ := zmod_eq_to_dvd 4 (r := 3) (by simpa using h); omega
  have hy_mod30 : y % 30 = 1 := by omega
  have hmod4_odd : u % 2 = 1 → y % 4 = (u * x) % 4 := fun huo => by
    have huz : (u : ZMod 4) = 1 ∨ (u : ZMod 4) = 3 := by
      rcases (by omega : u % 4 = 1 ∨ u % 4 = 3) with h | h
      · left
        have h0 : ((u - 1 : ℤ) : ZMod 4) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd (u - 1) 4).mpr ⟨(u - 1) / 4, by omega⟩
        push_cast at h0; linear_combination h0
      · right
        have h0 : ((u - 3 : ℤ) : ZMod 4) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd (u - 3) 4).mpr ⟨(u - 3) / 4, by omega⟩
        push_cast at h0; linear_combination h0
    have hyz : (y : ZMod 4) = (u : ZMod 4) * (x : ZMod 4) := hlaw4.2.1 huz
    have h0 : ((y - u * x : ℤ) : ZMod 4) = 0 := by push_cast; linear_combination hyz
    exact emod4_eq_of_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd (y - u * x) 4).mp h0)
  have hmod4_0 : u % 4 = 0 → y % 4 = 3 := fun hu0 => by
    have huz : (u : ZMod 4) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd u 4).mpr ⟨u / 4, by omega⟩
    obtain ⟨k, hk⟩ := zmod_eq_to_dvd 4 (r := 3) (by simpa using hlaw4.2.2.1 huz)
    omega
  have hmod4_2 : u % 4 = 2 → y % 4 = 1 := fun hu2 => by
    have huz : (u : ZMod 4) = 2 := by
      have h0 : ((u - 2 : ℤ) : ZMod 4) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd (u - 2) 4).mpr ⟨(u - 2) / 4, by omega⟩
      push_cast at h0; linear_combination h0
    obtain ⟨k, hk⟩ := zmod_eq_to_dvd 4 (r := 1) (by simpa using hlaw4.2.2.2 huz)
    omega
  exact ⟨hx_odd, hy_mod30, hy_mod8, hmod4_odd, hmod4_0, hmod4_2⟩

end Helpers

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R1_H1_R2_H3_R1_H2_R1.H1 := by
  intro h1 h2 a b t u w ha hb ht _ht_ne hab _htb h3b _h3t _hb6 _hbO hq6 _h2adic hcop h3u _hw0 hb_eq _hq5 _ht_eq heq
  have h5w : (5 : ℤ) ∣ w := five_dvd_w hcop heq
  have hp5 : Prime (5 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide : Nat.Prime 5)
  have h5u : ¬ (5 : ℤ) ∣ u := fun h5u' => by
    have h5g : 5 ∣ Int.gcd u w := Int.dvd_gcd h5u' h5w
    rw [Int.isCoprime_iff_gcd_eq_one.mp hcop] at h5g; omega
  obtain ⟨w₁, hw₁⟩ := h5w
  set Q₁ : ℤ := u ^ 4 - 270 * u ^ 3 * w₁ + 2460375 * u * w₁ ^ 3 - 66430125 * w₁ ^ 4
  have hQ_5 : 5 * u ^ 4 - 270 * u ^ 3 * w + 98415 * u * w ^ 3 - 531441 * w ^ 4 = 5 * Q₁ := by
    dsimp only [Q₁]; rw [hw₁]; ring
  have h5a : (5 : ℤ) ∣ (a : ℤ) := hp5.dvd_of_dvd_pow (n := 5)
    ⟨w₁ * (5 * Q₁), by rw [hQ_5, hw₁] at heq; linear_combination heq⟩
  obtain ⟨a₁, ha₁⟩ := h5a
  have h5_not_Q₁ : ¬ (5 : ℤ) ∣ Q₁ := fun ⟨c, hc⟩ => by
    have h5u4 : (5 : ℤ) ∣ u ^ 4 := ⟨c + 54 * u ^ 3 * w₁ - 492075 * u * w₁ ^ 3 + 13286025 * w₁ ^ 4,
      by dsimp only [Q₁] at hc; linear_combination hc⟩
    exact h5u (hp5.dvd_of_dvd_pow h5u4)
  have hw₁Q₁ : w₁ * Q₁ = 125 * a₁ ^ 5 := by
    have h25 : 25 * (w₁ * Q₁) = 25 * (125 * a₁ ^ 5) := by
      rw [hQ_5, hw₁, ha₁] at heq; linear_combination -heq
    linarith only [h25]
  have hcop_125_Q₁ : IsCoprime (125 : ℤ) Q₁ := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hne
    have hq125 : q ∣ 5 ^ 3 := by
      have h1' : (q : ℤ) ∣ 125 := dvd_trans (Int.ofNat_dvd.mpr hqd) (Int.gcd_dvd_left _ _)
      have h2' : q ∣ 125 := by exact_mod_cast h1'
      simpa only [show (125 : ℕ) = 5 ^ 3 by decide] using h2'
    have hq5 : q = 5 :=
      (Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 5)).mp (hq.dvd_of_dvd_pow hq125)
    have hqQ₁ : (q : ℤ) ∣ Q₁ := dvd_trans (Int.ofNat_dvd.mpr hqd) (Int.gcd_dvd_right _ _)
    rw [hq5] at hqQ₁
    exact h5_not_Q₁ hqQ₁
  have h125_w₁ : (125 : ℤ) ∣ w₁ := hcop_125_Q₁.dvd_of_dvd_mul_right ⟨a₁ ^ 5, hw₁Q₁⟩
  obtain ⟨W, hW⟩ := h125_w₁
  have hWQ₁ : W * Q₁ = a₁ ^ 5 := by
    have h125 : 125 * (W * Q₁) = 125 * a₁ ^ 5 := by rw [hW] at hw₁Q₁; linear_combination hw₁Q₁
    linarith only [h125]
  have hw_625 : w = 625 * W := by rw [hw₁, hW]; ring
  have hcop_WQ₁ : IsCoprime W Q₁ := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hne
    have hqW : (q : ℤ) ∣ W := dvd_trans (Int.ofNat_dvd.mpr hqd) (Int.gcd_dvd_left _ _)
    have hqQ₁ : (q : ℤ) ∣ Q₁ := dvd_trans (Int.ofNat_dvd.mpr hqd) (Int.gcd_dvd_right _ _)
    have hq_int : Prime (q : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hq)
    have hqw₁ : (q : ℤ) ∣ w₁ := by rw [hW]; exact dvd_mul_of_dvd_right hqW 125
    have hqu4 : (q : ℤ) ∣ u ^ 4 := by
      obtain ⟨j, hj⟩ := hqw₁
      obtain ⟨c, hc⟩ := hqQ₁
      refine ⟨c + j * (270 * u ^ 3 - 2460375 * u * w₁ ^ 2 + 66430125 * w₁ ^ 3), ?_⟩
      dsimp only [Q₁] at hc
      linear_combination hc + (270 * u ^ 3 - 2460375 * u * w₁ ^ 2 + 66430125 * w₁ ^ 3) * hj
    have hqu : (q : ℤ) ∣ u := hq_int.dvd_of_dvd_pow hqu4
    have hqw : (q : ℤ) ∣ w := by rw [hw_625]; exact dvd_mul_of_dvd_right hqW 625
    have hqg : q ∣ Int.gcd u w := Int.dvd_gcd hqu hqw
    rw [Int.isCoprime_iff_gcd_eq_one.mp hcop] at hqg
    exact hq.ne_one (Nat.eq_one_of_dvd_one hqg)
  obtain ⟨x, y, hx_eq, hy_eq⟩ := int_coprime_mul_eq_pow5 hcop_WQ₁ hWQ₁
  have hw_x : w = 625 * x ^ 5 := by rw [hw_625, hx_eq]
  have ha_xy : (a : ℤ) = 5 * x * y := by
    have hxy_a₁ : x * y = a₁ := int_pow5_inj (by rw [mul_pow, ← hx_eq, ← hy_eq, hWQ₁])
    rw [ha₁, ← hxy_a₁]; ring
  have hxy_pos : 0 < x * y := by
    have haZ : (0 : ℤ) < (a : ℤ) := Int.natCast_pos.mpr ha
    linarith only [haZ, ha_xy]
  have hcop_ux : IsCoprime u x := by
    obtain ⟨c1, c2, hc⟩ := hcop
    exact ⟨c1, c2 * (625 * x ^ 4), by rw [hw_x] at hc; linear_combination hc⟩
  have hcop_xy : IsCoprime x y := by
    obtain ⟨c1, c2, hc⟩ := hcop_WQ₁
    rw [hx_eq, hy_eq] at hc
    exact ⟨c1 * x ^ 4, c2 * y ^ 4, by linear_combination hc⟩
  have h5y : ¬ (5 : ℤ) ∣ y := fun h => h5_not_Q₁ (hy_eq ▸ dvd_pow h (by decide))
  have hb_x : (b : ℤ) = u ^ 2 - 16875 * u * x ^ 5 + 284765625 * x ^ 10 := by
    rw [hb_eq, hw_x]; ring
  have hy_poly : y ^ 5 = u ^ 4 - 33750 * u ^ 3 * x ^ 5 + 4805419921875 * u * x ^ 15 -
      16218292236328125 * x ^ 20 := by
    have h1' : Q₁ = u ^ 4 - 33750 * u ^ 3 * x ^ 5 + 4805419921875 * u * x ^ 15 -
        16218292236328125 * x ^ 20 := by
      dsimp only [Q₁]; rw [hW, hx_eq]; ring
    rw [← hy_eq, h1']
  have hy_b_poly : y ^ 5 = (b : ℤ) ^ 2 - 854296875 * (b : ℤ) * x ^ 10 +
      145964630126953125 * x ^ 20 := by
    rw [hy_poly, hb_x]; ring
  have hy_mod2187 : y ^ 5 % 2187 = (b : ℤ) ^ 2 % 2187 := by
    obtain ⟨k, hk⟩ : ∃ k : ℤ, y ^ 5 - (b : ℤ) ^ 2 = 2187 * k :=
      ⟨-390625 * (b : ℤ) * x ^ 10 + 66741943359375 * x ^ 20, by linear_combination hy_b_poly⟩
    omega
  have hy_mod625 : y ^ 5 % 625 = (b : ℤ) ^ 2 % 625 := by
    obtain ⟨k, hk⟩ : ∃ k : ℤ, y ^ 5 - (b : ℤ) ^ 2 = 625 * k :=
      ⟨-1366875 * (b : ℤ) * x ^ 10 + 233543408203125 * x ^ 20, by linear_combination hy_b_poly⟩
    omega
  have hu4_z25 : (y : ZMod 25) ^ 5 = (u : ZMod 25) ^ 4 := by
    have h25 : (25 : ℤ) ∣ y ^ 5 - u ^ 4 := ⟨25 * (-54 * u ^ 3 * x ^ 5 + 7688671875 * u * x ^ 15 -
      25949267578125 * x ^ 20), by linear_combination hy_poly⟩
    have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (y ^ 5 - u ^ 4) 25).mpr h25
    push_cast at h0
    linear_combination h0
  have hram_u := zmod25_ram_u (u : ZMod 25) (five_mul_zmod25_ne_zero h5u)
  have hy5_eq1_25 : (y : ZMod 25) ^ 5 = 1 := by
    rcases zmod25_pow5_all (y : ZMod 25) with h0 | h1' | h7 | h18 | h24
    · exact False.elim (hram_u.1 (hu4_z25.symm.trans h0))
    · exact h1'
    · exact False.elim (hram_u.2.1 (hu4_z25.symm.trans h7))
    · exact False.elim (hram_u.2.2.1 (hu4_z25.symm.trans h18))
    · exact False.elim (hram_u.2.2.2.1 (hu4_z25.symm.trans h24))
  have hy_mod5 : y % 5 = 1 := by
    have h0 := zmod25_ram_y (y : ZMod 25) hy5_eq1_25
    have h0' : ((5 * (y - 1) : ℤ) : ZMod 25) = 0 := by push_cast; exact h0
    obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (5 * (y - 1)) 25).mp h0'
    omega
  have hu_mod25 : u % 25 = 1 ∨ u % 25 = 7 ∨ u % 25 = 18 ∨ u % 25 = 24 := by
    have hu4_1 : (u : ZMod 25) ^ 4 = 1 := hu4_z25.symm.trans hy5_eq1_25
    rcases hram_u.2.2.2.2 hu4_1 with h | h | h | h
    · left; obtain ⟨k, hk⟩ := zmod_eq_to_dvd 25 (r := 1) (by simpa using h); omega
    · right; left; obtain ⟨k, hk⟩ := zmod_eq_to_dvd 25 (r := 7) (by simpa using h); omega
    · right; right; left; obtain ⟨k, hk⟩ := zmod_eq_to_dvd 25 (r := 18) (by simpa using h); omega
    · right; right; right; obtain ⟨k, hk⟩ := zmod_eq_to_dvd 25 (r := 24) (by simpa using h); omega
  have hb_mod25 : b % 25 = 1 ∨ b % 25 = 24 := by
    obtain ⟨k, hk⟩ : ∃ k : ℤ, (b : ℤ) - u ^ 2 = 25 * k :=
      ⟨-675 * u * x ^ 5 + 11390625 * x ^ 10, by linear_combination hb_x⟩
    obtain ⟨qu, hqu⟩ : ∃ qu : ℤ, u = 25 * qu + u % 25 := ⟨u / 25, by omega⟩
    rcases hu_mod25 with hr | hr | hr | hr
    · left
      obtain ⟨m, hm⟩ : ∃ m : ℤ, u ^ 2 = 25 * m + 1 := ⟨25 * qu ^ 2 + 2 * qu, by rw [hqu, hr]; ring⟩
      omega
    · right
      obtain ⟨m, hm⟩ : ∃ m : ℤ, u ^ 2 = 25 * m + 24 :=
        ⟨25 * qu ^ 2 + 14 * qu + 1, by rw [hqu, hr]; ring⟩
      omega
    · right
      obtain ⟨m, hm⟩ : ∃ m : ℤ, u ^ 2 = 25 * m + 24 :=
        ⟨25 * qu ^ 2 + 36 * qu + 12, by rw [hqu, hr]; ring⟩
      omega
    · left
      obtain ⟨m, hm⟩ : ∃ m : ℤ, u ^ 2 = 25 * m + 1 :=
        ⟨25 * qu ^ 2 + 48 * qu + 23, by rw [hqu, hr]; ring⟩
      omega
  have hmod11 := mod11_constraints hq6 hb_x hy_b_poly
  have hy_mod3 : y % 3 = 1 := by
    have h3u_z : (u : ZMod 3) ≠ 0 := fun h0 =>
      h3u ((ZMod.intCast_zmod_eq_zero_iff_dvd u 3).mp h0)
    have hu4_3 : (u : ZMod 3) ^ 4 = 1 := by
      have : ∀ z : ZMod 3, z ≠ 0 → z ^ 4 = 1 := by decide
      exact this (u : ZMod 3) h3u_z
    have hy5_3 : (y : ZMod 3) ^ 5 = (u : ZMod 3) ^ 4 := by
      have h3d : (3 : ℤ) ∣ y ^ 5 - u ^ 4 := ⟨9 * (-1250 * u ^ 3 * x ^ 5 +
        177978515625 * u * x ^ 15 - 600677490234375 * x ^ 20), by linear_combination hy_poly⟩
      have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (y ^ 5 - u ^ 4) 3).mpr h3d
      push_cast at h0
      linear_combination h0
    obtain ⟨k, hk⟩ := zmod_eq_to_dvd 3 (r := 1)
      (by simpa using zmod3_pow5_eq_one (y : ZMod 3) (hy5_3.trans hu4_3))
    omega
  by_cases h2x : (2 : ℤ) ∣ x
  · obtain ⟨hu_odd, hb_mod24, hy_mod240⟩ :=
      even_x_branch hcop_ux h3u hy_mod3 hy_mod5 hb_x hy_poly h2x
    exact h1 a b t u x y ha hb ht hab h3b hq6 ha_xy hxy_pos hcop_ux hcop_xy h3u h5u h5y
      hmod11.2.2.2 h2x hu_odd hb_mod24 hy_mod240 hu_mod25 hb_mod25 hmod11.1 hmod11.2.1
      hmod11.2.2.1 hy_mod2187 hy_mod625 hb_x hy_b_poly hy_poly
  · obtain ⟨hx_odd, hy_mod30, hy_mod8, hmod4_odd, hmod4_0, hmod4_2⟩ :=
      odd_x_branch hq6 hy_mod3 hy_mod5 hy_b_poly hy_poly h2x
    exact h2 a b t u x y ha hb ht hab h3b hq6 ha_xy hxy_pos hcop_ux hcop_xy h3u h5u h5y
      hmod11.2.2.2 hx_odd hy_mod30 hy_mod8 hmod4_odd hmod4_0 hmod4_2 hu_mod25 hb_mod25 hmod11.1
      hmod11.2.1 hmod11.2.2.1 hy_mod2187 hy_mod625 hb_x hy_b_poly hy_poly

end OMA.R_BealConjecture_beal_conjecture_R1_H1_R2_H3_R1_H2_R1_H1_R1
