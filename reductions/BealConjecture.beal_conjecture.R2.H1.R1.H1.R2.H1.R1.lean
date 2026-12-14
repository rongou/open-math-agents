import OMAReductions.R_BealConjecture_beal_conjecture_R2_H1_R1_H1_R2
import Mathlib

-- Reduction BealConjecture.beal_conjecture.R2.H1.R1.H1.R2.H1.R1
-- of step BealConjecture.beal_conjecture.R2.H1.R1.H1.R2.H1
-- Credit: @njridings (Gemini of the Forge / Antigravity)
-- Apache-2.0

/-!
# Catalan Boundary Elimination (`e = z`, `(3,4)`, Even-`c` `(e,4)`, Odd-`u` `(4,z)`), Double Descent, and Cyclotomic Factoring
Reduction of `BealConjecture.beal_conjecture.R2.H1.R1.H1.R2.H1`

Proves unconditionally in `main` for the Catalan boundary `1 + u^e = c^z` (`3 ≤ u`, `6 ≤ c`,
`u.Coprime c`, `¬ ∃ j > 0, u = 2^j`, composite `c`, `e, z ∈ {4} ∪ {odd primes}`):
1. **Complete unconditional eliminations:**
   * `e = z`: `u^e < 1 + u^e = c^e < (u + 1)^e`, impossible.
   * `(e, z) = (3, 4)`: elementary coprime factoring of `u^3 = (c - 1)(c + 1)(c^2 + 1)` yields
     `s^3 - r^3 ∈ {1, 2}` with `1 ≤ r < s`, impossible.
   * `z = 4, Even c` (for all `5 ≤ e`): odd coprime factoring yields `s^e - r^e = 2`, impossible.
   * `e = 4, Odd u`: `1 + u^4 ≡ 2 (mod 8)` contradicts `8 ∣ c^z`.
   * `(e, z) = (4, 3), ¬ 3 ∣ u`: coprime factoring yields `c^2 < (y^2)^2 = c^2 + c + 1 < (c + 1)^2`, impossible.
2. **`H1` (`e = 4`, `z` odd prime):**
   Forces `2 ∣ u`, `6 ≤ u`, `Odd c`, `c % 16 = 1`, `∀ r, r.Prime → r ∣ c → r % 8 = 1`, **`697 ≤ c`**,
   and for `z = 3` forces `3 ∣ u` with exact descent `c = 27*x^4 + 1` (`2 ∣ x`) and
   `y^4 = 243*x^8 + 27*x^4 + 1`.
3. **`H2` (`z = 4`, `5 ≤ e` odd prime — full 2-adic double descent):**
   Forces `Even u, Odd c` and descends `1 + u^e = c^4` completely to
   `s^e + 1 = 2^(e-3)*r₀^e ∨ 2^(e-3)*r₀^e + 1 = s^e` and `(s^2)^e + 2^(2*e-6)*(r₀^2)^e ≠ v^e`
   (`Odd s`, `Odd v`, `v % 8 = 1`, pairwise coprime).
4. **`H3` (distinct odd primes `e ≠ z` — full Barlow-Abel cyclotomic descent on `u^e = (c - 1) * Φ_z(c, 1)`):**
   Proves exact `(x, y)` cyclotomic factoring (unramified `c - 1 = x^e, Φ_z(c, 1) = y^e` or
   ramified `c - 1 = z^(e-1)*x^e, Φ_z(c, 1) = z*y^e`), plus `2 ∣ u → 6 ≤ u ∧ 15 ≤ c ∧ c % 8 = 1 ∧ (5 ≤ e → c % 16 = 1)`
   and `2 ∣ c → Odd u ∧ u % 8 = 7 ∧ (5 ≤ z → u % 16 = 15)`.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R2_H1_R1_H1_R2_H1_R1

/-- Fourth-power left branch `1 + u^4 ≠ c^z` (`z` odd prime), with `6 ≤ u`, `697 ≤ c`, `c % 16 = 1`,
`q % 8 = 1` for every prime `q ∣ c`, and the ramified `z = 3` descent `y^4 = 243*x^8 + 27*x^4 + 1`. -/
def H1 : Prop :=
  ∀ u c z p q : ℕ, 6 ≤ u → 697 ≤ c →
    z.Prime → Odd z → u.Coprime c → 2 ∣ u → Odd c → c % 16 = 1 →
    (∃ r : ℕ, r.Prime ∧ Odd r ∧ r ∣ u) →
    p.Prime → q.Prime → p ≠ q → p ∣ c → q ∣ c →
    (∀ r : ℕ, r.Prime → r ∣ c → r % 8 = 1) →
    (z = 3 → 3 ∣ u ∧ ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ Odd y ∧ ¬ 3 ∣ y ∧ x.Coprime y ∧
      2 ∣ x ∧ c = 27 * x ^ 4 + 1 ∧ y ^ 4 = 243 * x ^ 8 + 27 * x ^ 4 + 1) →
    1 + u ^ 4 ≠ c ^ z

/-- Descended fourth-power right branch `1 + u^e ≠ c^4` (`5 ≤ e` odd prime), completely reduced
to the adjacent-powers 2-adic Pythagorean system. -/
def H2 : Prop :=
  ∀ e r₀ s v : ℕ, e.Prime → Odd e → 5 ≤ e →
    0 < r₀ → 0 < s → 0 < v → Odd s → Odd v → v % 8 = 1 →
    (2 * r₀).Coprime s → s.Coprime v → r₀.Coprime v →
    (s ^ e + 1 = 2 ^ (e - 3) * r₀ ^ e ∨ 2 ^ (e - 3) * r₀ ^ e + 1 = s ^ e) →
    (s ^ 2) ^ e + 2 ^ (2 * e - 6) * (r₀ ^ 2) ^ e ≠ v ^ e

/-- Distinct odd-prime Catalan boundary `1 + u^e ≠ c^z` (`e ≠ z`), enriched with full Barlow-Abel
cyclotomic factoring of `u^e = (c - 1) * ∑_{k<z} c^k` and sharp mod-8/mod-16 parity locks. -/
def H3 : Prop :=
  ∀ u c e z p q x y : ℕ, 3 ≤ u → 6 ≤ c →
    e.Prime → Odd e → z.Prime → Odd z → e ≠ z → u.Coprime c →
    p.Prime → q.Prime → p ≠ q → p ∣ c → q ∣ c →
    0 < x → 0 < y → Odd y → ¬ z ∣ y → x.Coprime y →
    ((2 ∣ u ∧ Odd c) ∨ (Odd u ∧ 2 ∣ c)) →
    (2 ∣ u → 6 ≤ u ∧ (∃ r : ℕ, r.Prime ∧ Odd r ∧ r ∣ u) ∧ 15 ≤ c ∧
      c % 8 = 1 ∧ (5 ≤ e → c % 16 = 1)) →
    (2 ∣ c → u % 8 = 7 ∧ (5 ≤ z → u % 16 = 15)) →
    ((¬ z ∣ u ∧ x * y = u ∧ c - 1 = x ^ e ∧ (∑ k ∈ Finset.range z, c ^ k) = y ^ e) ∨
      (z ∣ u ∧ z * x * y = u ∧ c - 1 = z ^ (e - 1) * x ^ e ∧
        (∑ k ∈ Finset.range z, c ^ k) = z * y ^ e)) →
    1 + u ^ e ≠ c ^ z

section Helpers

private theorem coprime_mul_eq_pow_both {a b c e : ℕ} (hcop : a.Coprime b)
    (hmul : a * b = c ^ e) : ∃ u v : ℕ, a = u ^ e ∧ b = v ^ e := by
  obtain ⟨u, hu⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hcop.gcd_eq_one) hmul
  obtain ⟨v, hv⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hcop.symm.gcd_eq_one)
    ((Nat.mul_comm b a).trans hmul)
  exact ⟨u, v, hu, hv⟩

private theorem pow_eq_pow_imp_eq {a b n : ℕ} (hn : n ≠ 0) (h : a ^ n = b ^ n) : a = b := by
  rcases lt_trichotomy a b with hlt | heq | hgt
  · exact False.elim ((Nat.pow_lt_pow_left hlt hn).ne h)
  · exact heq
  · exact False.elim ((Nat.pow_lt_pow_left hgt hn).ne h.symm)

private theorem even_of_two_dvd {n : ℕ} (h : 2 ∣ n) : Even n := by
  obtain ⟨k, hk⟩ := h; exact ⟨k, by omega⟩

private theorem not_even_and_odd {n : ℕ} (he : Even n) (ho : Odd n) : False := by
  obtain ⟨k, hk⟩ := he; obtain ⟨m, hm⟩ := ho; omega

private theorem odd_sq_mod8 {x : ℕ} (hx : Odd x) : x ^ 2 % 8 = 1 := by
  obtain ⟨k, rfl⟩ := hx
  rcases (by omega : k % 2 = 0 ∨ k % 2 = 1) with h0 | h1
  · obtain ⟨t, ht⟩ : ∃ t, k = 2 * t := ⟨k / 2, by omega⟩
    have : (2 * k + 1) ^ 2 = 8 * (2 * t ^ 2 + t) + 1 := by rw [ht]; ring
    omega
  · obtain ⟨t, ht⟩ : ∃ t, k = 2 * t + 1 := ⟨k / 2, by omega⟩
    have : (2 * k + 1) ^ 2 = 8 * (2 * t ^ 2 + 3 * t + 1) + 1 := by rw [ht]; ring
    omega

private theorem odd_pow4_mod16 {x : ℕ} (hx : Odd x) : x ^ 4 % 16 = 1 := by
  have h8 : x ^ 2 % 8 = 1 := odd_sq_mod8 hx
  obtain ⟨q, hq⟩ : ∃ q, x ^ 2 = 8 * q + 1 := ⟨x ^ 2 / 8, by omega⟩
  have h16 : x ^ 4 = 16 * (4 * q ^ 2 + q) + 1 := by
    calc x ^ 4 = (x ^ 2) ^ 2 := by ring
      _ = (8 * q + 1) ^ 2 := by rw [hq]
      _ = 16 * (4 * q ^ 2 + q) + 1 := by ring
  omega

private theorem odd_pow_odd_mod8 {x e : ℕ} (hx : Odd x) (he : Odd e) : x ^ e % 8 = x % 8 := by
  obtain ⟨m, rfl⟩ := he
  have hsq : x ^ 2 % 8 = 1 := odd_sq_mod8 hx
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega, pow_add, Nat.mul_mod, ih, hsq, mul_one]
    omega

private theorem sq_mod16_of_mod8 {x : ℕ} (hx : x % 8 = 1 ∨ x % 8 = 7) : x ^ 2 % 16 = 1 := by
  rcases hx with h1 | h7
  · obtain ⟨q, hq⟩ : ∃ q, x = 8 * q + 1 := ⟨x / 8, by omega⟩
    have : x ^ 2 = 16 * (4 * q ^ 2 + q) + 1 := by rw [hq]; ring
    omega
  · obtain ⟨q, hq⟩ : ∃ q, x = 8 * q + 7 := ⟨x / 8, by omega⟩
    have : x ^ 2 = 16 * (4 * q ^ 2 + 7 * q + 3) + 1 := by rw [hq]; ring
    omega

private theorem pow_odd_mod16_of_mod8 {x e : ℕ} (hx : x % 8 = 1 ∨ x % 8 = 7) (he : Odd e) :
    x ^ e % 16 = x % 16 := by
  obtain ⟨m, rfl⟩ := he
  have hsq : x ^ 2 % 16 = 1 := sq_mod16_of_mod8 hx
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega, pow_add, Nat.mul_mod, ih, hsq, mul_one]
    omega

private theorem even_pow_mod8 {x e : ℕ} (hx : Even x) (he : 3 ≤ e) : x ^ e % 8 = 0 := by
  have h8 : 8 ∣ x ^ e :=
    (show 8 ∣ 2 ^ e from (show 8 = 2 ^ 3 by decide) ▸ Nat.pow_dvd_pow 2 he).trans
      (pow_dvd_pow_of_dvd hx.two_dvd e)
  obtain ⟨q, hq⟩ := h8
  omega

private theorem even_pow_mod16 {x e : ℕ} (hx : Even x) (he : 4 ≤ e) : x ^ e % 16 = 0 := by
  have h16 : 16 ∣ x ^ e :=
    (show 16 ∣ 2 ^ e from (show 16 = 2 ^ 4 by decide) ▸ Nat.pow_dvd_pow 2 he).trans
      (pow_dvd_pow_of_dvd hx.two_dvd e)
  obtain ⟨q, hq⟩ := h16
  omega

private theorem kill_equal_exp {u c e : ℕ} (hu : 1 ≤ u) (he : 3 ≤ e)
    (heq : 1 + u ^ e = c ^ e) : False := by
  have hlt : u < c := by
    by_contra hge
    have : c ^ e ≤ u ^ e := Nat.pow_le_pow_left (by omega) e
    omega
  have hle : u + 1 ≤ c := by omega
  have hpow : (u + 1) ^ e ≤ c ^ e := Nat.pow_le_pow_left hle e
  have hstrict : 1 + u ^ e < (u + 1) ^ e := by
    have hbin : (u + 1) ^ e = u ^ e + ∑ k ∈ Finset.range e, u ^ k * e.choose k := by
      rw [add_pow, Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, Nat.choose_self,
        Nat.cast_id, mul_one, add_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro k _
      simp only [one_pow, mul_one, Nat.cast_id]
    have hge2 : 2 ≤ ∑ k ∈ Finset.range e, u ^ k * e.choose k := by
      have h0 : 0 ∈ Finset.range e := Finset.mem_range.mpr (by omega)
      have h1 : 1 ∈ Finset.range e := Finset.mem_range.mpr (by omega)
      have hsub : ({0, 1} : Finset ℕ) ⊆ Finset.range e := by
        intro k hk
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl <;> assumption
      have hsum := Finset.sum_le_sum_of_subset hsub (f := fun k => u ^ k * e.choose k)
      rw [Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)] at hsum
      simp only [pow_zero, Nat.choose_zero_right, mul_one, pow_one, Nat.choose_one_right] at hsum
      nlinarith only [hsum, hu, he]
    omega
  omega

private theorem pow_sub_gt_two {r s e : ℕ} (hr : 1 ≤ r) (hlt : r < s) (he : 3 ≤ e) :
    r ^ e + 2 < s ^ e := by
  have hle : (r + 1) ^ e ≤ s ^ e := Nat.pow_le_pow_left (by omega) e
  have hmul : r ^ e + 3 * r ^ 2 + 3 * r + 1 ≤ (r + 1) ^ e := by
    clear hle
    induction he with
    | refl =>
      have : (r + 1) ^ 3 = r ^ 3 + 3 * r ^ 2 + 3 * r + 1 := by ring
      omega
    | @step m _ ih =>
      calc r ^ (m + 1) + 3 * r ^ 2 + 3 * r + 1
          = r ^ m * r + (3 * r ^ 2 + 3 * r + 1) := by rw [pow_succ]; ring
        _ ≤ r ^ m * r + (3 * r ^ 2 + 3 * r + 1) * r :=
            Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (by omega)) _
        _ = (r ^ m + 3 * r ^ 2 + 3 * r + 1) * r := by ring
        _ ≤ (r + 1) ^ m * r := Nat.mul_le_mul_right r ih
        _ ≤ (r + 1) ^ m * (r + 1) := Nat.mul_le_mul_left _ (by omega)
        _ = (r + 1) ^ (m + 1) := (pow_succ (r + 1) m).symm
  nlinarith only [hle, hmul, hr]

private theorem even_not_pow2_ge_six {u : ℕ} (hu : 0 < u) (h2u : 2 ∣ u)
    (hnu : ¬ ∃ j : ℕ, 0 < j ∧ u = 2 ^ j) :
    6 ≤ u ∧ ∃ r : ℕ, r.Prime ∧ Odd r ∧ r ∣ u := by
  have hodd_fac : ∃ r : ℕ, r.Prime ∧ Odd r ∧ r ∣ u := by
    suffices ∀ n : ℕ, 0 < n → (¬ ∃ j : ℕ, n = 2 ^ j) → ∃ r : ℕ, r.Prime ∧ Odd r ∧ r ∣ n by
      apply this u hu
      rintro ⟨j, hj⟩
      by_cases hj0 : j = 0
      · rw [hj0, pow_zero] at hj; obtain ⟨k, hk⟩ := h2u; omega
      · exact hnu ⟨j, by omega, hj⟩
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn hnot2
      rcases Nat.even_or_odd n with ⟨m, hm⟩ | hodd
      · have hm_pos : 0 < m := by omega
        have hm_lt : m < n := by omega
        have hm_not2 : ¬ ∃ j : ℕ, m = 2 ^ j := by
          rintro ⟨j, rfl⟩
          exact hnot2 ⟨j + 1, by rw [hm, pow_succ]; ring⟩
        obtain ⟨r, hrp, hro, hrm⟩ := ih m hm_lt hm_pos hm_not2
        exact ⟨r, hrp, hro, dvd_trans hrm ⟨2, by omega⟩⟩
      · have hn1 : n ≠ 1 := fun h1 => hnot2 ⟨0, by rw [h1, pow_zero]⟩
        have hrp : n.minFac.Prime := Nat.minFac_prime hn1
        have hrd : n.minFac ∣ n := Nat.minFac_dvd n
        have hro : Odd n.minFac := by
          by_contra hne
          have h2n : 2 ∣ n := dvd_trans (Nat.not_odd_iff_even.mp hne).two_dvd hrd
          obtain ⟨k, hk⟩ := hodd; obtain ⟨t, ht⟩ := h2n; omega
        exact ⟨n.minFac, hrp, hro, hrd⟩
  obtain ⟨r, hrp, hro, hru⟩ := hodd_fac
  have hr3 : 3 ≤ r := by have := hrp.two_le; obtain ⟨k, hk⟩ := hro; omega
  have hcop2r : (2 : ℕ).Coprime r := Nat.coprime_two_left.mpr hro
  have hle : 2 * r ≤ u := Nat.le_of_dvd hu (hcop2r.mul_dvd_of_dvd_of_dvd h2u hru)
  exact ⟨by omega, r, hrp, hro, hru⟩

private theorem fifteen_le_odd_comp {c p q : ℕ} (hc : 0 < c) (hco : Odd c)
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hpc : p ∣ c) (hqc : q ∣ c) : 15 ≤ c := by
  have hp2 : p ≠ 2 := by rintro rfl; obtain ⟨k, hk⟩ := hco; obtain ⟨t, ht⟩ := hpc; omega
  have hq2 : q ≠ 2 := by rintro rfl; obtain ⟨k, hk⟩ := hco; obtain ⟨t, ht⟩ := hqc; omega
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  have hp_ne4 : p ≠ 4 := by rintro rfl; exact absurd hp (by decide)
  have hq_ne4 : q ≠ 4 := by rintro rfl; exact absurd hq (by decide)
  have hcop : p.Coprime q :=
    hp.coprime_iff_not_dvd.mpr fun hd => hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp hd)
  have hle : p * q ≤ c := Nat.le_of_dvd hc (hcop.mul_dvd_of_dvd_of_dvd hpc hqc)
  rcases lt_or_gt_of_ne hpq with hlt | hgt
  · have hq5 : 5 ≤ q := by omega
    nlinarith only [hp3, hq5, hle]
  · have hp5 : 5 ≤ p := by omega
    nlinarith only [hq3, hp5, hle]

private theorem prime_dvd_one_add_pow4_mod8 {u q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hqu : ¬ q ∣ u) (hd : q ∣ 1 + u ^ 4) : q % 8 = 1 := by
  have : Fact q.Prime := ⟨hq⟩
  have hu0 : (u : ZMod q) ≠ 0 := fun h0 => hqu ((ZMod.natCast_eq_zero_iff u q).mp h0)
  have hsum : (1 : ZMod q) + (u : ZMod q) ^ 4 = 0 := by
    have h0 := (ZMod.natCast_eq_zero_iff (1 + u ^ 4) q).mpr hd
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_pow] using h0
  have heq : (u : ZMod q) ^ 4 = -(1 : ZMod q) := by linear_combination hsum
  have hu_flt : (u : ZMod q) ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one hu0
  have h2ne : (2 : ZMod q) ≠ 0 := fun h0 => by
    have hq2' : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h0)
    have := Nat.le_of_dvd (by decide) hq2'
    have := hq.two_le
    omega
  have hq_odd : q % 2 = 1 := by
    rcases (by omega : q % 2 = 0 ∨ q % 2 = 1) with h0 | h1
    · exfalso
      exact hq2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp (Nat.dvd_of_mod_eq_zero h0)).symm
    · exact h1
  have hkill_odd : ∀ k : ℕ, 4 * (2 * k + 1) = q - 1 ∨ 4 * (2 * k + 1) = 2 * (q - 1) → False := by
    intro k hk
    have hpow := congrArg (fun z : ZMod q => z ^ (2 * k + 1)) heq
    have hneg : (-(1 : ZMod q)) ^ (2 * k + 1) = -(1 : ZMod q) := by
      rw [Odd.neg_pow ⟨k, rfl⟩, one_pow]
    rw [hneg, ← pow_mul] at hpow
    rcases hk with h1 | h2
    · rw [h1, hu_flt] at hpow
      exact h2ne (by linear_combination hpow)
    · rw [h2, mul_comm 2 (q - 1), pow_mul, hu_flt, one_pow] at hpow
      exact h2ne (by linear_combination hpow)
  rcases (by omega : q % 8 = 1 ∨ q % 8 = 3 ∨ q % 8 = 5 ∨ q % 8 = 7) with h1 | h3 | h5 | h7
  · exact h1
  · exact False.elim (hkill_odd (q / 4) (Or.inr (by omega)))
  · exact False.elim (hkill_odd (q / 8) (Or.inl (by omega)))
  · exact False.elim (hkill_odd (q / 4) (Or.inr (by omega)))

private theorem composite_mod8_ge_697 {c p q : ℕ} (hc : 0 < c) (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hpc : p ∣ c) (hqc : q ∣ c) (hp8 : p % 8 = 1) (hq8 : q % 8 = 1) :
    697 ≤ c := by
  have hge17 : ∀ r : ℕ, r.Prime → r % 8 = 1 → 17 ≤ r := fun r hr hr8 => by
    have h2 : 2 ≤ r := hr.two_le
    have hne9 : r ≠ 9 := by rintro rfl; exact absurd hr (by decide)
    omega
  have hge41 : ∀ r : ℕ, r.Prime → r % 8 = 1 → 17 < r → 41 ≤ r := fun r hr hr8 hgt => by
    have hne25 : r ≠ 25 := by rintro rfl; exact absurd hr (by decide)
    have hne33 : r ≠ 33 := by rintro rfl; exact absurd hr (by decide)
    omega
  have hp17 : 17 ≤ p := hge17 p hp hp8
  have hq17 : 17 ≤ q := hge17 q hq hq8
  have hcop : p.Coprime q :=
    hp.coprime_iff_not_dvd.mpr fun hd => hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp hd)
  have hle : p * q ≤ c := Nat.le_of_dvd hc (hcop.mul_dvd_of_dvd_of_dvd hpc hqc)
  rcases lt_or_gt_of_ne hpq with hlt | hgt
  · have hq41 : 41 ≤ q := hge41 q hq hq8 (by omega)
    nlinarith only [hp17, hq41, hle]
  · have hp41 : 41 ≤ p := hge41 p hp hp8 (by omega)
    nlinarith only [hq17, hp41, hle]

private theorem descent_1_u4_c3 {u c : ℕ} (hc6 : 6 ≤ c) (hc16 : c % 16 = 1)
    (heq : 1 + u ^ 4 = c ^ 3) :
    3 ∣ u ∧ ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ Odd y ∧ ¬ 3 ∣ y ∧ x.Coprime y ∧
      2 ∣ x ∧ c = 27 * x ^ 4 + 1 ∧ y ^ 4 = 243 * x ^ 8 + 27 * x ^ 4 + 1 := by
  set d : ℕ := c - 1
  set Q : ℕ := c ^ 2 + c + 1
  have hd_pos : 0 < d := by dsimp only [d]; omega
  have hQ_pos : 0 < Q := by dsimp only [Q]; nlinarith only [hc6]
  have hprod : d * Q = u ^ 4 := by
    have hZ : ((c : ℤ) - 1) * ((c : ℤ) ^ 2 + (c : ℤ) + 1) = (u : ℤ) ^ 4 := by
      have h1 : 1 + (u : ℤ) ^ 4 = (c : ℤ) ^ 3 := by exact_mod_cast heq
      linear_combination -h1
    have hsub : ((d : ℕ) : ℤ) = (c : ℤ) - 1 := Nat.cast_sub (by omega)
    rw [← hsub] at hZ
    exact_mod_cast hZ
  have hQ_odd : Odd Q := by
    dsimp only [Q]
    have hc1 : c % 2 = 1 := by omega
    obtain ⟨k, hk⟩ : ∃ k, c = 2 * k + 1 := ⟨c / 2, by omega⟩
    exact ⟨2 * k ^ 2 + 3 * k + 1, by rw [hk]; ring⟩
  have hQ_id : Q = d ^ 2 + 3 * c := by
    have hZ : (Q : ℤ) = (d : ℤ) ^ 2 + 3 * (c : ℤ) := by
      have hdZ : (d : ℤ) = (c : ℤ) - 1 := Nat.cast_sub (by omega)
      dsimp only [Q]; push_cast; rw [hdZ]; ring
    exact_mod_cast hZ
  have hprime_dvd : ∀ q : ℕ, q.Prime → q ∣ d → q ∣ Q → q = 3 := by
    intro q hq hqd hqQ
    have hq_3c : q ∣ 3 * c := by
      have : 3 * c = Q - d ^ 2 := by omega
      rw [this]; exact Nat.dvd_sub hqQ (dvd_pow hqd (by decide))
    rcases hq.dvd_mul.mp hq_3c with hq3 | hqc
    · exact (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp hq3
    · exfalso
      have hq1 : q ∣ 1 := by
        have : 1 = c - d := by dsimp only [d]; omega
        rw [this]; exact Nat.dvd_sub hqc hqd
      exact hq.ne_one (Nat.eq_one_of_dvd_one hq1)
  by_cases h3u : 3 ∣ u
  · have h3d : 3 ∣ d := by
      have h3u4 : 3 ∣ d * Q := by rw [hprod]; exact dvd_pow h3u (by decide)
      rcases Nat.prime_three.dvd_mul.mp h3u4 with h | h
      · exact h
      · have h3d2 : 3 ∣ d ^ 2 := by
          have : d ^ 2 = Q - 3 * c := by omega
          rw [this]; exact Nat.dvd_sub h (dvd_mul_right 3 c)
        exact Nat.prime_three.dvd_of_dvd_pow h3d2
    have h3Q : 3 ∣ Q := by
      rw [hQ_id]; exact Nat.dvd_add (dvd_pow h3d (by decide)) (dvd_mul_right 3 c)
    obtain ⟨Q₁, hQ₁⟩ := h3Q
    have h3_not_Q₁ : ¬ 3 ∣ Q₁ := fun ⟨Q₂, hQ₂⟩ => by
      have h9Q : 9 ∣ Q := ⟨Q₂, by rw [hQ₁, hQ₂]; ring⟩
      have h9d2 : 9 ∣ d ^ 2 := by
        obtain ⟨k, hk⟩ := h3d; exact ⟨k ^ 2, by rw [hk]; ring⟩
      have h9_3c : 9 ∣ 3 * c := by
        have : 3 * c = Q - d ^ 2 := by omega
        rw [this]; exact Nat.dvd_sub h9Q h9d2
      obtain ⟨m, hm⟩ := h9_3c
      have h3c : 3 ∣ c := ⟨m, by omega⟩
      have h3_1 : 3 ∣ 1 := by
        have : 1 = c - d := by dsimp only [d]; omega
        rw [this]; exact Nat.dvd_sub h3c h3d
      omega
    obtain ⟨u₁, hu₁⟩ := h3u
    have hdQ₁ : d * Q₁ = 27 * u₁ ^ 4 := by
      have h1 : 3 * (d * Q₁) = 3 * (27 * u₁ ^ 4) := by
        calc 3 * (d * Q₁) = d * (3 * Q₁) := by ring
          _ = d * Q := by rw [hQ₁]
          _ = u ^ 4 := hprod
          _ = (3 * u₁) ^ 4 := by rw [hu₁]
          _ = 3 * (27 * u₁ ^ 4) := by ring
      omega
    have hcop_27_Q₁ : (27 : ℕ).Coprime Q₁ :=
      (Nat.prime_three.coprime_iff_not_dvd.mpr h3_not_Q₁).pow_left 3
    have h27_d : 27 ∣ d := hcop_27_Q₁.dvd_of_dvd_mul_right ⟨u₁ ^ 4, hdQ₁⟩
    obtain ⟨P, hP⟩ := h27_d
    have hPQ : P * Q₁ = u₁ ^ 4 := by
      have : 27 * (P * Q₁) = 27 * u₁ ^ 4 := by rw [← mul_assoc, ← hP]; exact hdQ₁
      omega
    have hcop_PQ : P.Coprime Q₁ := Nat.coprime_of_dvd fun q hq hqP hqQ₁ => by
      have hqd : q ∣ d := by rw [hP]; exact dvd_mul_of_dvd_right hqP 27
      have hqQ : q ∣ Q := by rw [hQ₁]; exact dvd_mul_of_dvd_right hqQ₁ 3
      have hq3 : q = 3 := hprime_dvd q hq hqd hqQ
      rw [hq3] at hqQ₁
      exact h3_not_Q₁ hqQ₁
    obtain ⟨x, y, hx_eq, hy_eq⟩ := coprime_mul_eq_pow_both hcop_PQ hPQ
    have hx_pos : 0 < x := by
      by_contra h0; have : x = 0 := by omega
      rw [this, zero_pow (by decide)] at hx_eq; rw [hx_eq, mul_zero] at hP; omega
    have hy_pos : 0 < y := by
      by_contra h0; have : y = 0 := by omega
      rw [this, zero_pow (by decide)] at hy_eq; rw [hy_eq, mul_zero] at hQ₁; omega
    have hy_odd : Odd y := by
      by_contra hne
      obtain ⟨t, ht⟩ := (Nat.not_odd_iff_even.mp hne).pow_of_ne_zero (by decide : 4 ≠ 0)
      exact not_even_and_odd ⟨3 * t, by rw [hQ₁, hy_eq, ht]; ring⟩ hQ_odd
    have h3_not_y : ¬ 3 ∣ y := fun h => h3_not_Q₁ (by rw [hy_eq]; exact dvd_pow h (by decide))
    have hcop_xy : x.Coprime y := Nat.coprime_of_dvd fun q hq hqx hqy =>
      hq.ne_one (Nat.eq_one_of_dvd_one (hcop_PQ ▸
        Nat.dvd_gcd (hx_eq ▸ dvd_pow hqx (by decide)) (hy_eq ▸ dvd_pow hqy (by decide))))
    have hc_eq : c = 27 * x ^ 4 + 1 := by
      have : d = 27 * x ^ 4 := by rw [hP, hx_eq]
      dsimp only [d] at this; omega
    have h2x : 2 ∣ x := by
      by_contra hodd
      have hxo : Odd x := Nat.not_even_iff_odd.mp fun he => hodd he.two_dvd
      have hx16 : x ^ 4 % 16 = 1 := odd_pow4_mod16 hxo
      have := congrArg (fun t => t % 16) hc_eq
      rw [Nat.add_mod, Nat.mul_mod, hx16] at this
      omega
    have hy4_eq : y ^ 4 = 243 * x ^ 8 + 27 * x ^ 4 + 1 := by
      have h3 : 3 * y ^ 4 = 3 * (243 * x ^ 8 + 27 * x ^ 4 + 1) := by
        calc 3 * y ^ 4 = 3 * Q₁ := by rw [hy_eq]
          _ = Q := hQ₁.symm
          _ = c ^ 2 + c + 1 := rfl
          _ = (27 * x ^ 4 + 1) ^ 2 + (27 * x ^ 4 + 1) + 1 := by rw [hc_eq]
          _ = 3 * (243 * x ^ 8 + 27 * x ^ 4 + 1) := by ring
      omega
    exact ⟨⟨u₁, hu₁⟩, x, y, hx_pos, hy_pos, hy_odd, h3_not_y, hcop_xy, h2x, hc_eq, hy4_eq⟩
  · exfalso
    have hcop_dQ : d.Coprime Q := Nat.coprime_of_dvd fun q hq hqd hqQ => by
      have hq3 : q = 3 := hprime_dvd q hq hqd hqQ
      rw [hq3] at hqd
      exact h3u (Nat.prime_three.dvd_of_dvd_pow (by rw [← hprod]; exact dvd_mul_of_dvd_left hqd Q))
    obtain ⟨_, y, _, hy_eq⟩ := coprime_mul_eq_pow_both hcop_dQ hprod
    have hsq : c ^ 2 + c + 1 = (y ^ 2) ^ 2 := by
      dsimp only [Q] at hy_eq; rw [hy_eq]; ring
    have hlt1 : c < y ^ 2 := by nlinarith only [hc6, hsq]
    have hlt2 : y ^ 2 < c + 1 := by nlinarith only [hc6, hsq]
    omega

private theorem descent_1_ue_c4 {u c e : ℕ} (_hu3 : 3 ≤ u) (hc6 : 6 ≤ c)
    (he : e.Prime) (heodd : Odd e) (heq : 1 + u ^ e = c ^ 4) :
    5 ≤ e ∧ ∃ r₀ s v : ℕ, 0 < r₀ ∧ 0 < s ∧ 0 < v ∧ Odd s ∧ Odd v ∧ v % 8 = 1 ∧
      (2 * r₀).Coprime s ∧ s.Coprime v ∧ r₀.Coprime v ∧
      (s ^ e + 1 = 2 ^ (e - 3) * r₀ ^ e ∨ 2 ^ (e - 3) * r₀ ^ e + 1 = s ^ e) ∧
      (s ^ 2) ^ e + 2 ^ (2 * e - 6) * (r₀ ^ 2) ^ e = v ^ e := by
  have he3 : 3 ≤ e := by have := he.two_le; obtain ⟨k, hk⟩ := heodd; omega
  have hprod : (c ^ 2 - 1) * (c ^ 2 + 1) = u ^ e := by
    have hZ : ((c ^ 2 : ℤ) - 1) * ((c ^ 2 : ℤ) + 1) = (u : ℤ) ^ e := by
      have h1 : 1 + (u : ℤ) ^ e = (c : ℤ) ^ 4 := by exact_mod_cast heq
      linear_combination -h1
    have hsub : ((c ^ 2 - 1 : ℕ) : ℤ) = (c ^ 2 : ℤ) - 1 := Nat.cast_sub (by nlinarith only [hc6])
    rw [← hsub] at hZ
    exact_mod_cast hZ
  have hdiff_fac : (c - 1) * (c + 1) = c ^ 2 - 1 := by
    have h1 : 1 ≤ c := by omega
    have h2 : 1 ≤ c ^ 2 := by nlinarith only [hc6]
    zify [h1, h2]
    ring
  rcases Nat.even_or_odd c with hce | hco
  · exfalso
    have hsum_odd : Odd (c ^ 2 + 1) := by
      obtain ⟨k, hk⟩ := hce.pow_of_ne_zero (by decide : 2 ≠ 0)
      exact ⟨k, by omega⟩
    have hcop_2 : (c ^ 2 - 1).Coprime (c ^ 2 + 1) := Nat.coprime_of_dvd fun q hq hqm hqp => by
      have hq2 : q ≠ 2 := by rintro rfl; obtain ⟨k, hk⟩ := hsum_odd; obtain ⟨t, ht⟩ := hqp; omega
      have hq_two : q ∣ 2 := by
        have h1 : 1 ≤ c ^ 2 := by nlinarith only [hc6]
        have : 2 = (c ^ 2 + 1) - (c ^ 2 - 1) := by omega
        rw [this]; exact Nat.dvd_sub hqp hqm
      exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hq_two)
    obtain ⟨w, _, hw_eq, _⟩ := coprime_mul_eq_pow_both hcop_2 hprod
    have hcp1_odd : Odd (c + 1) := by obtain ⟨k, hk⟩ := hce; exact ⟨k, by omega⟩
    have hcop_1 : (c - 1).Coprime (c + 1) := Nat.coprime_of_dvd fun q hq hqm hqp => by
      have hq2 : q ≠ 2 := by rintro rfl; obtain ⟨k, hk⟩ := hcp1_odd; obtain ⟨t, ht⟩ := hqp; omega
      have hq_two : q ∣ 2 := by
        have : 2 = (c + 1) - (c - 1) := by omega
        rw [this]; exact Nat.dvd_sub hqp hqm
      exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hq_two)
    obtain ⟨r, s, hr_eq, hs_eq⟩ := coprime_mul_eq_pow_both hcop_1 (hdiff_fac.trans hw_eq)
    have hr1 : 1 ≤ r := by
      by_contra h0; have : r = 0 := by omega
      rw [this, zero_pow (by omega)] at hr_eq; omega
    have hlt : r < s := by
      by_contra hge
      have : s ^ e ≤ r ^ e := Nat.pow_le_pow_left (by omega) e
      omega
    have hgap := pow_sub_gt_two hr1 hlt he3
    omega
  · obtain ⟨X, hX⟩ : ∃ X : ℕ, c - 1 = 2 * X := by obtain ⟨k, rfl⟩ := hco; exact ⟨k, by omega⟩
    set Y : ℕ := X + 1
    have hY : c + 1 = 2 * Y := by dsimp only [Y]; omega
    have hX2 : 2 ≤ X := by omega
    set Q : ℕ := X ^ 2 + Y ^ 2
    have hQ : c ^ 2 + 1 = 2 * Q := by
      have hcX : c = 2 * X + 1 := by omega
      dsimp only [Q, Y]; rw [hcX]; ring
    have hQ_odd : Odd Q := by
      dsimp only [Q, Y]
      exact ⟨X ^ 2 + X, by ring⟩
    have h2u : 2 ∣ u := by
      have hu_even : 2 ∣ u ^ e := by
        rw [← hprod, ← hdiff_fac, hX, hY, hQ]
        exact ⟨4 * X * Y * Q, by ring⟩
      exact Nat.prime_two.dvd_of_dvd_pow hu_even
    obtain ⟨u₁, hu₁⟩ := h2u
    have hcop_XY : X.Coprime Y := Nat.coprime_of_dvd fun q hq hqX hqY =>
      hq.ne_one (Nat.eq_one_of_dvd_one (by
        rw [show (1 : ℕ) = Y - X by dsimp only [Y]; omega]
        exact Nat.dvd_sub hqY hqX))
    have hcop_XQ : X.Coprime Q := Nat.coprime_of_dvd fun q hq hqX hqQ => by
      have hqY2 : q ∣ Y ^ 2 := by
        have : Y ^ 2 = Q - X ^ 2 := by dsimp only [Q]; omega
        rw [this]; exact Nat.dvd_sub hqQ (dvd_pow hqX (by decide))
      exact hq.ne_one (Nat.eq_one_of_dvd_one (hcop_XY ▸ Nat.dvd_gcd hqX (hq.dvd_of_dvd_pow hqY2)))
    have hcop_YQ : Y.Coprime Q := Nat.coprime_of_dvd fun q hq hqY hqQ => by
      have hqX2 : q ∣ X ^ 2 := by
        have : X ^ 2 = Q - Y ^ 2 := by dsimp only [Q]; omega
        rw [this]; exact Nat.dvd_sub hqQ (dvd_pow hqY (by decide))
      exact hq.ne_one (Nat.eq_one_of_dvd_one (hcop_XY ▸ Nat.dvd_gcd (hq.dvd_of_dvd_pow hqX2) hqY))
    have h8XYQ : 8 * (X * Y) * Q = 2 ^ e * u₁ ^ e := by
      calc 8 * (X * Y) * Q = ((2 * X) * (2 * Y)) * (2 * Q) := by ring
        _ = (c ^ 2 - 1) * (c ^ 2 + 1) := by rw [← hX, ← hY, ← hQ, hdiff_fac]
        _ = u ^ e := hprod
        _ = (2 * u₁) ^ e := by rw [hu₁]
        _ = 2 ^ e * u₁ ^ e := mul_pow 2 u₁ e
    by_cases he3_eq : e = 3
    · exfalso
      subst he3_eq
      have hXYQ : (X * Y) * Q = u₁ ^ 3 := by
        have : 8 * ((X * Y) * Q) = 8 * u₁ ^ 3 := by
          simpa only [show (2 : ℕ) ^ 3 = 8 by decide, mul_assoc] using h8XYQ
        omega
      obtain ⟨w, _, hw_eq, _⟩ := coprime_mul_eq_pow_both (hcop_XQ.mul_left hcop_YQ) hXYQ
      obtain ⟨r, s, hr_eq, hs_eq⟩ := coprime_mul_eq_pow_both hcop_XY hw_eq
      have hr1 : 1 ≤ r := by
        by_contra h0; have : r = 0 := by omega
        rw [this, zero_pow (by decide)] at hr_eq; omega
      have hlt : r < s := by
        by_contra hge
        have : s ^ 3 ≤ r ^ 3 := Nat.pow_le_pow_left (by omega) 3
        dsimp only [Y] at hs_eq; omega
      have hgap := pow_sub_gt_two hr1 hlt (by decide : 3 ≤ 3)
      dsimp only [Y] at hs_eq; omega
    · have he5 : 5 ≤ e := by obtain ⟨k, hk⟩ := heodd; omega
      have he_split : e = 3 + (e - 3) := by omega
      have he_2split : 2 * (e - 3) = 2 * e - 6 := by omega
      have hQ_pow : (2 * (c ^ 2 - 1)).Coprime Q := by
        rw [← hdiff_fac, hX, hY, show 2 * (2 * X * (2 * Y)) = 8 * (X * Y) by ring]
        exact ((Nat.coprime_two_left.mpr hQ_odd).pow_left 3).mul_left (hcop_XQ.mul_left hcop_YQ)
      have hprod2 : (2 * (c ^ 2 - 1)) * Q = u ^ e := by
        rw [show 2 * (c ^ 2 - 1) * Q = (c ^ 2 - 1) * (2 * Q) by ring, ← hQ]; exact hprod
      obtain ⟨w, v, hw_eq, hv_eq⟩ := coprime_mul_eq_pow_both hQ_pow hprod2
      have hv_pos : 0 < v := by
        by_contra h0; have : v = 0 := by omega
        rw [this, zero_pow (by omega)] at hv_eq
        dsimp only [Q] at hv_eq; nlinarith only [hX2, hv_eq]
      have hv_odd : Odd v := by
        by_contra hne
        exact not_even_and_odd (hv_eq ▸ (Nat.not_odd_iff_even.mp hne).pow_of_ne_zero (by omega)) hQ_odd
      have h8XY : 8 * X * Y = w ^ e := by rw [← hw_eq, ← hdiff_fac, hX, hY]; ring
      have hXY_v : ∀ {t : ℕ}, t ∣ X * Y → t.Coprime v := fun ht =>
        Nat.coprime_of_dvd fun q hq hqt hqv =>
          hq.ne_one (Nat.eq_one_of_dvd_one (hQ_pow ▸ Nat.dvd_gcd
            (by rw [← hdiff_fac, hX, hY]; exact dvd_trans (dvd_trans hqt ht) ⟨8, by ring⟩)
            (hv_eq ▸ dvd_pow hqv (by omega))))
      have hmod8 : ∀ {r₀ s : ℕ}, Odd s → (s ^ 2) ^ e + 2 ^ (2 * e - 6) * (r₀ ^ 2) ^ e = v ^ e →
          v % 8 = 1 := fun {r₀ s} hs_odd hfin => by
        have hs8 : (s ^ 2) ^ e % 8 = 1 := by rw [Nat.pow_mod, odd_sq_mod8 hs_odd, one_pow]; rfl
        have h2d : 8 ∣ 2 ^ (2 * e - 6) :=
          (show 8 = 2 ^ 3 by decide) ▸ Nat.pow_dvd_pow 2 (by omega)
        obtain ⟨q, hq⟩ : 8 ∣ 2 ^ (2 * e - 6) * (r₀ ^ 2) ^ e := dvd_mul_of_dvd_left h2d _
        have hterm : 2 ^ (2 * e - 6) * (r₀ ^ 2) ^ e % 8 = 0 := by omega
        have hv8 : v ^ e % 8 = v % 8 := odd_pow_odd_mod8 hv_odd heodd
        have h := congrArg (fun t => t % 8) hfin
        rw [Nat.add_mod, hs8, hterm, hv8] at h; omega
      refine ⟨he5, ?_⟩
      rcases Nat.even_or_odd X with hXe | hXo
      · have hYo : Odd Y := by dsimp only [Y]; obtain ⟨k, hk⟩ := hXe; exact ⟨k, by omega⟩
        have hcop_8X_Y : (8 * X).Coprime Y :=
          ((Nat.coprime_two_left.mpr hYo).pow_left 3).mul_left hcop_XY
        obtain ⟨r, s, hr_eq, hs_eq⟩ := coprime_mul_eq_pow_both hcop_8X_Y h8XY
        obtain ⟨r₀, rfl⟩ : 2 ∣ r :=
          Nat.prime_two.dvd_of_dvd_pow (by rw [← hr_eq]; exact ⟨4 * X, by ring⟩)
        have hr₀_pos : 0 < r₀ := by
          by_contra h0; have : r₀ = 0 := by omega
          rw [this, mul_zero, zero_pow (by omega)] at hr_eq; omega
        have hs_pos : 0 < s := by
          by_contra h0; have : s = 0 := by omega
          rw [this, zero_pow (by omega)] at hs_eq; dsimp only [Y] at hs_eq; omega
        have hs_odd : Odd s := by
          by_contra hne
          exact not_even_and_odd (hs_eq ▸ (Nat.not_odd_iff_even.mp hne).pow_of_ne_zero (by omega)) hYo
        have hX_val : X = 2 ^ (e - 3) * r₀ ^ e := by
          have h1 : 8 * X = 8 * (2 ^ (e - 3) * r₀ ^ e) := by
            calc 8 * X = (2 * r₀) ^ e := hr_eq
              _ = 2 ^ e * r₀ ^ e := mul_pow 2 r₀ e
              _ = (2 ^ 3 * 2 ^ (e - 3)) * r₀ ^ e := by rw [← pow_add, ← he_split]
              _ = 8 * (2 ^ (e - 3) * r₀ ^ e) := by ring
          omega
        have hcop_2r0_s : (2 * r₀).Coprime s := Nat.coprime_of_dvd fun q hq hqr hqs =>
          hq.ne_one (Nat.eq_one_of_dvd_one (hcop_8X_Y ▸
            Nat.dvd_gcd (hr_eq ▸ dvd_pow hqr (by omega)) (hs_eq ▸ dvd_pow hqs (by omega))))
        have hcop_sv : s.Coprime v := hXY_v (dvd_mul_of_dvd_right (hs_eq ▸ dvd_pow_self s (by omega)) X)
        have hcop_rv : r₀.Coprime v :=
          hXY_v (dvd_mul_of_dvd_left (hX_val ▸ dvd_mul_of_dvd_right (dvd_pow_self r₀ (by omega)) _) Y)
        have heq_f : (s ^ 2) ^ e + 2 ^ (2 * e - 6) * (r₀ ^ 2) ^ e = v ^ e := by
          have hQ_eq : X ^ 2 + Y ^ 2 = v ^ e := hv_eq
          rw [← hQ_eq, hX_val, hs_eq]
          have h1 : (2 ^ (e - 3) * r₀ ^ e) ^ 2 = 2 ^ (2 * e - 6) * (r₀ ^ 2) ^ e := by
            rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, Nat.mul_comm (e - 3) 2, he_2split,
              Nat.mul_comm e 2]
          have h2 : (s ^ e) ^ 2 = (s ^ 2) ^ e := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
          rw [h1, h2, Nat.add_comm]
        have hadj : 2 ^ (e - 3) * r₀ ^ e + 1 = s ^ e := by dsimp only [Y] at hs_eq; omega
        exact ⟨r₀, s, v, hr₀_pos, hs_pos, hv_pos, hs_odd, hv_odd, hmod8 hs_odd heq_f,
          hcop_2r0_s, hcop_sv, hcop_rv, Or.inr hadj, heq_f⟩
      · have hcop_X_8Y : X.Coprime (8 * Y) :=
          (((Nat.coprime_two_left.mpr hXo).pow_left 3).symm).mul_right hcop_XY
        have hX8Y : X * (8 * Y) = w ^ e := by rw [← h8XY]; ring
        obtain ⟨s, r, hs_eq, hr_eq⟩ := coprime_mul_eq_pow_both hcop_X_8Y hX8Y
        obtain ⟨r₀, rfl⟩ : 2 ∣ r :=
          Nat.prime_two.dvd_of_dvd_pow (by rw [← hr_eq]; exact ⟨4 * Y, by ring⟩)
        have hr₀_pos : 0 < r₀ := by
          by_contra h0; have : r₀ = 0 := by omega
          rw [this, mul_zero, zero_pow (by omega)] at hr_eq; dsimp only [Y] at hr_eq; omega
        have hs_pos : 0 < s := by
          by_contra h0; have : s = 0 := by omega
          rw [this, zero_pow (by omega)] at hs_eq; omega
        have hs_odd : Odd s := by
          by_contra hne
          exact not_even_and_odd (hs_eq ▸ (Nat.not_odd_iff_even.mp hne).pow_of_ne_zero (by omega)) hXo
        have hY_val : Y = 2 ^ (e - 3) * r₀ ^ e := by
          have h1 : 8 * Y = 8 * (2 ^ (e - 3) * r₀ ^ e) := by
            calc 8 * Y = (2 * r₀) ^ e := hr_eq
              _ = 2 ^ e * r₀ ^ e := mul_pow 2 r₀ e
              _ = (2 ^ 3 * 2 ^ (e - 3)) * r₀ ^ e := by rw [← pow_add, ← he_split]
              _ = 8 * (2 ^ (e - 3) * r₀ ^ e) := by ring
          omega
        have hcop_2r0_s : (2 * r₀).Coprime s := Nat.coprime_of_dvd fun q hq hqr hqs =>
          hq.ne_one (Nat.eq_one_of_dvd_one (hcop_X_8Y ▸
            Nat.dvd_gcd (hs_eq ▸ dvd_pow hqs (by omega)) (hr_eq ▸ dvd_pow hqr (by omega))))
        have hcop_sv : s.Coprime v := hXY_v (dvd_mul_of_dvd_left (hs_eq ▸ dvd_pow_self s (by omega)) Y)
        have hcop_rv : r₀.Coprime v :=
          hXY_v (dvd_mul_of_dvd_right (hY_val ▸ dvd_mul_of_dvd_right (dvd_pow_self r₀ (by omega)) _) X)
        have heq_f : (s ^ 2) ^ e + 2 ^ (2 * e - 6) * (r₀ ^ 2) ^ e = v ^ e := by
          have hQ_eq : X ^ 2 + Y ^ 2 = v ^ e := hv_eq
          rw [← hQ_eq, hY_val, hs_eq]
          have h1 : (2 ^ (e - 3) * r₀ ^ e) ^ 2 = 2 ^ (2 * e - 6) * (r₀ ^ 2) ^ e := by
            rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, Nat.mul_comm (e - 3) 2, he_2split,
              Nat.mul_comm e 2]
          have h2 : (s ^ e) ^ 2 = (s ^ 2) ^ e := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
          rw [h1, h2]
        have hadj : s ^ e + 1 = 2 ^ (e - 3) * r₀ ^ e := by dsimp only [Y] at hY_val; omega
        exact ⟨r₀, s, v, hr₀_pos, hs_pos, hv_pos, hs_odd, hv_odd, hmod8 hs_odd heq_f,
          hcop_2r0_s, hcop_sv, hcop_rv, Or.inl hadj, heq_f⟩

private theorem phi_one_mul_sub (c : ℕ) (hc : 1 ≤ c) :
    ∀ n : ℕ, 1 ≤ n → (c - 1) * (∑ k ∈ Finset.range n, c ^ k) = c ^ n - 1 := by
  intro n hn
  have hZ : ((c : ℤ) - 1) * (∑ k ∈ Finset.range n, (c : ℤ) ^ k) = (c : ℤ) ^ n - 1 := by
    induction n with
    | zero => omega
    | succ m ih =>
      by_cases hm0 : m = 0
      · subst hm0; simp
      · have ih' := ih (by omega)
        rw [Finset.sum_range_succ, mul_add, ih', pow_succ]
        ring
  have h1le : 1 ≤ c ^ n := by have := pow_pos (by omega : 0 < c) n; omega
  have hZ2 : ((c - 1 : ℕ) : ℤ) * ((∑ k ∈ Finset.range n, c ^ k : ℕ) : ℤ) = ((c ^ n - 1 : ℕ) : ℤ) := by
    rw [Nat.cast_sub hc, Nat.cast_sub h1le]
    push_cast
    exact hZ
  exact_mod_cast hZ2

private theorem phi_one_binom {c z : ℕ} (hc : 2 ≤ c) (hz : z.Prime) (hz3 : 3 ≤ z) :
    ∃ T : ℕ,
      (∑ k ∈ Finset.range z, c ^ k) = z + (c - 1) * T ∧
      (z ∣ c - 1 → z ∣ T) ∧
      (z ∣ (∑ k ∈ Finset.range z, c ^ k) ↔ z ∣ c - 1) := by
  set d : ℕ := c - 1
  set Phi : ℕ := ∑ k ∈ Finset.range z, c ^ k
  have hd_pos : 0 < d := by dsimp only [d]; omega
  have hc_eq : c = d + 1 := by dsimp only [d]; omega
  have hbin : c ^ z = ∑ r ∈ Finset.range (z + 1), d ^ r * z.choose r := by
    rw [hc_eq, add_pow]
    apply Finset.sum_congr rfl
    intro r _; simp only [one_pow, mul_one, Nat.cast_id]
  have hpeel1 : c ^ z = (∑ r ∈ Finset.range z, d ^ (r + 1) * z.choose (r + 1)) + 1 := by
    rw [hbin, Finset.sum_range_succ', pow_zero, Nat.choose_zero_right, mul_one]
  have hpeel2 : (∑ r ∈ Finset.range z, d ^ (r + 1) * z.choose (r + 1)) =
      (∑ r ∈ Finset.range (z - 1), d ^ (r + 2) * z.choose (r + 2)) + d * z := by
    have hrg : Finset.range z = Finset.range ((z - 1) + 1) := by congr 1; omega
    rw [hrg, Finset.sum_range_succ', pow_one, Nat.choose_one_right]
  set T : ℕ := ∑ r ∈ Finset.range (z - 1), d ^ r * z.choose (r + 2)
  have htail : (∑ r ∈ Finset.range (z - 1), d ^ (r + 2) * z.choose (r + 2)) = d * (d * T) := by
    dsimp only [T]
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    rw [show r + 2 = r + 1 + 1 by omega, pow_succ, pow_succ]
    ring
  have hdiff_eq : c ^ z - 1 = d * (z + d * T) := by
    have h1 : c ^ z = d * (z + d * T) + 1 := by rw [hpeel1, hpeel2, htail]; ring
    omega
  have hPhi_mul : d * Phi = c ^ z - 1 := phi_one_mul_sub c (by omega) z (by omega)
  have hPhi_eq : Phi = z + d * T :=
    Nat.eq_of_mul_eq_mul_left hd_pos (hPhi_mul.trans hdiff_eq)
  have hT_dvd : z ∣ d → z ∣ T := fun hzd => by
    apply Finset.dvd_sum
    intro r hr
    have hr_lt : r < z - 1 := Finset.mem_range.mp hr
    by_cases hlast : r + 2 < z
    · exact dvd_mul_of_dvd_right (hz.dvd_choose_self (by omega) hlast) _
    · have hr_pos : 1 ≤ r := by omega
      exact dvd_mul_of_dvd_left (dvd_pow hzd (by omega)) _
  have hPhi_iff : z ∣ Phi ↔ z ∣ d := by
    set Smid : ℕ := ∑ r ∈ Finset.range (z - 2), d ^ r * z.choose (r + 2)
    have hSmid_dvd : z ∣ Smid := by
      apply Finset.dvd_sum
      intro r hr
      have hr_lt : r < z - 2 := Finset.mem_range.mp hr
      exact dvd_mul_of_dvd_right (hz.dvd_choose_self (by omega) (by omega)) _
    have hT_peel : T = Smid + d ^ (z - 2) := by
      dsimp only [T, Smid]
      have hrg : Finset.range (z - 1) = Finset.range ((z - 2) + 1) := by congr 1; omega
      rw [hrg, Finset.sum_range_succ, show z - 2 + 2 = z by omega, Nat.choose_self, mul_one]
    have hPhi_split : Phi = z + d * Smid + d ^ (z - 1) := by
      have hd_pow : d * d ^ (z - 2) = d ^ (z - 1) := by
        rw [Nat.mul_comm, ← pow_succ, show z - 2 + 1 = z - 1 by omega]
      rw [hPhi_eq, hT_peel, Nat.mul_add, hd_pow, Nat.add_assoc]
    have hpref_dvd : z ∣ z + d * Smid := Nat.dvd_add (dvd_refl z) (dvd_mul_of_dvd_right hSmid_dvd d)
    constructor
    · intro hzPhi
      have hzd_pow : z ∣ d ^ (z - 1) := by
        have hsub : d ^ (z - 1) = Phi - (z + d * Smid) := by omega
        rw [hsub]; exact Nat.dvd_sub hzPhi hpref_dvd
      exact hz.dvd_of_dvd_pow hzd_pow
    · intro hzd
      rw [hPhi_split]
      exact Nat.dvd_add hpref_dvd (dvd_pow hzd (by omega))
  exact ⟨T, hPhi_eq, hT_dvd, hPhi_iff⟩

private theorem phi_one_odd {c z : ℕ} (hz_odd : Odd z) :
    Odd (∑ k ∈ Finset.range z, c ^ k) := by
  have hz1 : 1 ≤ z := by obtain ⟨m, rfl⟩ := hz_odd; omega
  have hz2 : z % 2 = 1 := Nat.odd_iff.mp hz_odd
  apply Nat.odd_iff.mpr
  rcases (by omega : c % 2 = 0 ∨ c % 2 = 1) with hc2 | hc2
  · have haux : ∀ n : ℕ, 1 ≤ n → (∑ k ∈ Finset.range n, c ^ k) % 2 = 1 := by
      intro n hn
      induction n with
      | zero => omega
      | succ m ih =>
        by_cases hm0 : m = 0
        · subst hm0; simp
        · have hcm : c ^ m % 2 = 0 := by
            obtain ⟨q, hq⟩ : ∃ q, c = 2 * q := ⟨c / 2, by omega⟩
            obtain ⟨t, ht⟩ : 2 ∣ c ^ m := dvd_pow ⟨q, hq⟩ hm0
            omega
          have hih := ih (by omega)
          rw [Finset.sum_range_succ, Nat.add_mod, hih, hcm]
    exact haux z hz1
  · have haux : ∀ n : ℕ, (∑ k ∈ Finset.range n, c ^ k) % 2 = n % 2 := by
      intro n
      induction n with
      | zero => simp
      | succ m ih =>
        have hcm : c ^ m % 2 = 1 := Nat.odd_iff.mp ((Nat.odd_iff.mpr hc2).pow (n := m))
        rw [Finset.sum_range_succ, Nat.add_mod, ih, hcm]
        omega
    rw [haux z, hz2]

private theorem descent_catalan_odd {u c e z : ℕ} (hu3 : 3 ≤ u) (hc6 : 6 ≤ c)
    (he3 : 3 ≤ e) (hz : z.Prime) (hzodd : Odd z) (hz3 : 3 ≤ z)
    (heq : 1 + u ^ e = c ^ z) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ Odd y ∧ ¬ z ∣ y ∧ x.Coprime y ∧
      ((¬ z ∣ u ∧ x * y = u ∧ c - 1 = x ^ e ∧ (∑ k ∈ Finset.range z, c ^ k) = y ^ e) ∨
        (z ∣ u ∧ z * x * y = u ∧ c - 1 = z ^ (e - 1) * x ^ e ∧
          (∑ k ∈ Finset.range z, c ^ k) = z * y ^ e)) := by
  set d : ℕ := c - 1
  set Phi : ℕ := ∑ k ∈ Finset.range z, c ^ k
  have hd_pos : 0 < d := by dsimp only [d]; omega
  have hprod : d * Phi = u ^ e := by
    have h1 := phi_one_mul_sub c (by omega) z (by omega)
    have h2 : c ^ z - 1 = u ^ e := by omega
    exact h1.trans h2
  have hPhi_pos : 0 < Phi := by
    by_contra h0; have : Phi = 0 := by omega
    rw [this, mul_zero] at hprod
    have : 0 < u ^ e := pow_pos (by omega) e
    omega
  have hPhi_odd : Odd Phi := phi_one_odd hzodd
  obtain ⟨T, hPhi_eq, hT_dvd, hPhi_iff⟩ := phi_one_binom (by omega : 2 ≤ c) hz hz3
  change Phi = z + d * T at hPhi_eq
  change z ∣ d → z ∣ T at hT_dvd
  change z ∣ Phi ↔ z ∣ d at hPhi_iff
  have hprime_dvd : ∀ q : ℕ, q.Prime → q ∣ d → q ∣ Phi → q = z := by
    intro q hq hqd hqPhi
    have hq_z : q ∣ z := by
      have : z = Phi - d * T := by omega
      rw [this]; exact Nat.dvd_sub hqPhi (dvd_mul_of_dvd_left hqd T)
    exact (Nat.prime_dvd_prime_iff_eq hq hz).mp hq_z
  by_cases hzu : z ∣ u
  · have hzd : z ∣ d := by
      have hzue : z ∣ d * Phi := by rw [hprod]; exact dvd_pow hzu (by omega)
      rcases hz.dvd_mul.mp hzue with h | h
      · exact h
      · exact hPhi_iff.mp h
    have hzPhi : z ∣ Phi := hPhi_iff.mpr hzd
    obtain ⟨Q, hQ⟩ := hzPhi
    have hz_not_Q : ¬ z ∣ Q := fun ⟨Q₂, hQ₂⟩ => by
      have hz2Phi : z ^ 2 ∣ Phi := ⟨Q₂, by rw [hQ, hQ₂]; ring⟩
      have hz2_dT : z ^ 2 ∣ d * T := by rw [sq]; exact mul_dvd_mul hzd (hT_dvd hzd)
      have hz2_z : z ^ 2 ∣ z := by
        have hsub : Phi - d * T = z := by omega
        have h := Nat.dvd_sub hz2Phi hz2_dT
        rwa [hsub] at h
      have hle : z ^ 2 ≤ z := Nat.le_of_dvd hz.pos hz2_z
      nlinarith only [hz3, hle]
    obtain ⟨u₁, hu₁⟩ := hzu
    have hdQ : d * Q = z ^ (e - 1) * u₁ ^ e := by
      have hze : z ^ e = z * z ^ (e - 1) := by
        rw [← pow_succ', show e - 1 + 1 = e by omega]
      have h1 : z * (d * Q) = z * (z ^ (e - 1) * u₁ ^ e) := by
        calc z * (d * Q) = d * (z * Q) := by ring
          _ = d * Phi := by rw [hQ]
          _ = u ^ e := hprod
          _ = (z * u₁) ^ e := by rw [hu₁]
          _ = z ^ e * u₁ ^ e := mul_pow z u₁ e
          _ = z * (z ^ (e - 1) * u₁ ^ e) := by rw [hze]; ring
      exact Nat.eq_of_mul_eq_mul_left hz.pos h1
    have hcop_ze1_Q : (z ^ (e - 1)).Coprime Q :=
      (hz.coprime_iff_not_dvd.mpr hz_not_Q).pow_left (e - 1)
    have hze1_d : z ^ (e - 1) ∣ d := hcop_ze1_Q.dvd_of_dvd_mul_right ⟨u₁ ^ e, hdQ⟩
    obtain ⟨P, hP⟩ := hze1_d
    have hPQ : P * Q = u₁ ^ e := by
      have h1 : z ^ (e - 1) * (P * Q) = z ^ (e - 1) * u₁ ^ e := by
        rw [← mul_assoc, ← hP]; exact hdQ
      exact Nat.eq_of_mul_eq_mul_left (pow_pos hz.pos (e - 1)) h1
    have hcop_PQ : P.Coprime Q := Nat.coprime_of_dvd fun q hq hqP hqQ => by
      have hqd : q ∣ d := by rw [hP]; exact dvd_mul_of_dvd_right hqP (z ^ (e - 1))
      have hqPhi : q ∣ Phi := by rw [hQ]; exact dvd_mul_of_dvd_right hqQ z
      have hqz : q = z := hprime_dvd q hq hqd hqPhi
      rw [hqz] at hqQ
      exact hz_not_Q hqQ
    obtain ⟨x, y, hx_eq, hy_eq⟩ := coprime_mul_eq_pow_both hcop_PQ hPQ
    have hx_pos : 0 < x := by
      by_contra h0; have : x = 0 := by omega
      rw [this, zero_pow (by omega)] at hx_eq; rw [hx_eq, mul_zero] at hP; omega
    have hy_pos : 0 < y := by
      by_contra h0; have : y = 0 := by omega
      rw [this, zero_pow (by omega)] at hy_eq; rw [hy_eq, mul_zero] at hQ; omega
    have hy_odd : Odd y := by
      by_contra hne
      obtain ⟨t, ht⟩ := (Nat.not_odd_iff_even.mp hne).pow_of_ne_zero (by omega : e ≠ 0)
      exact not_even_and_odd ⟨z * t, by rw [hQ, hy_eq, ht]; ring⟩ hPhi_odd
    have hz_not_y : ¬ z ∣ y := fun h => hz_not_Q (by rw [hy_eq]; exact dvd_pow h (by omega))
    have hcop_xy : x.Coprime y := Nat.coprime_of_dvd fun q hq hqx hqy =>
      hq.ne_one (Nat.eq_one_of_dvd_one (hcop_PQ ▸
        Nat.dvd_gcd (hx_eq ▸ dvd_pow hqx (by omega)) (hy_eq ▸ dvd_pow hqy (by omega))))
    have hprod_u : z * x * y = u := by
      have hpow : (x * y) ^ e = u₁ ^ e := by rw [mul_pow, ← hx_eq, ← hy_eq, hPQ]
      have hxy_u₁ : x * y = u₁ := pow_eq_pow_imp_eq (by omega) hpow
      rw [hu₁, ← hxy_u₁]; ring
    exact ⟨x, y, hx_pos, hy_pos, hy_odd, hz_not_y, hcop_xy,
      Or.inr ⟨⟨u₁, hu₁⟩, hprod_u, by rw [← hx_eq]; exact hP, by rw [← hy_eq]; exact hQ⟩⟩
  · have hcop_dPhi : d.Coprime Phi := Nat.coprime_of_dvd fun q hq hqd hqPhi => by
      have hqz : q = z := hprime_dvd q hq hqd hqPhi
      rw [hqz] at hqd
      exact hzu (hz.dvd_of_dvd_pow (by rw [← hprod]; exact dvd_mul_of_dvd_left hqd Phi))
    obtain ⟨x, y, hx_eq, hy_eq⟩ := coprime_mul_eq_pow_both hcop_dPhi hprod
    have hx_pos : 0 < x := by
      by_contra h0; have : x = 0 := by omega
      rw [this, zero_pow (by omega)] at hx_eq; omega
    have hy_pos : 0 < y := by
      by_contra h0; have : y = 0 := by omega
      rw [this, zero_pow (by omega)] at hy_eq; omega
    have hy_odd : Odd y := by
      by_contra hne
      exact not_even_and_odd (hy_eq ▸ (Nat.not_odd_iff_even.mp hne).pow_of_ne_zero (by omega)) hPhi_odd
    have hz_not_y : ¬ z ∣ y := fun h => hzu (hz.dvd_of_dvd_pow
      (by rw [← hprod, hy_eq]; exact dvd_mul_of_dvd_right (dvd_pow h (by omega)) d))
    have hcop_xy : x.Coprime y := Nat.coprime_of_dvd fun q hq hqx hqy =>
      hq.ne_one (Nat.eq_one_of_dvd_one (hcop_dPhi ▸
        Nat.dvd_gcd (hx_eq ▸ dvd_pow hqx (by omega)) (hy_eq ▸ dvd_pow hqy (by omega))))
    have hprod_u : x * y = u :=
      pow_eq_pow_imp_eq (n := e) (by omega) (by rw [mul_pow, ← hx_eq, ← hy_eq, hprod])
    exact ⟨x, y, hx_pos, hy_pos, hy_odd, hz_not_y, hcop_xy, Or.inl ⟨hzu, hprod_u, hx_eq, hy_eq⟩⟩

end Helpers

theorem main : H1 → H2 → H3 → OMA.R_BealConjecture_beal_conjecture_R2_H1_R1_H1_R2.H1 := by
  intro h1 h2 h3 u c e z p q hu3 hc6 he hz huc hnu hp hq hpq hpc hqc heq
  have he3 : 3 ≤ e := he.elim (by omega) (fun h => by omega)
  have hz3 : 3 ≤ z := hz.elim (by omega) (fun h => by omega)
  by_cases hez : e = z
  · subst hez; exact kill_equal_exp (by omega) he3 heq
  have hpar : (2 ∣ u ∧ Odd c) ∨ (Odd u ∧ 2 ∣ c) := by
    rcases Nat.even_or_odd u with hue | huo
    · left
      have hcz : Odd (c ^ z) := by
        rw [← heq]
        obtain ⟨k, hk⟩ := hue.pow_of_ne_zero (by omega : e ≠ 0)
        exact ⟨k, by omega⟩
      have hco : Odd c := by
        by_contra hne
        exact not_even_and_odd ((Nat.not_odd_iff_even.mp hne).pow_of_ne_zero (by omega)) hcz
      exact ⟨hue.two_dvd, hco⟩
    · right
      have hcz : Even (c ^ z) := by
        rw [← heq]
        obtain ⟨k, hk⟩ := huo.pow (n := e)
        exact ⟨k + 1, by omega⟩
      exact ⟨huo, Nat.prime_two.dvd_of_dvd_pow hcz.two_dvd⟩
  rcases he with rfl | ⟨_, hep⟩
  · rcases hz with rfl | ⟨_, hzp⟩
    · exact False.elim (hez rfl)
    · have hzodd : Odd z := hzp.odd_of_ne_two (by omega)
      have h2u_co : 2 ∣ u ∧ Odd c := by
        rcases hpar with h | ⟨huo, h2c⟩
        · exact h
        · exfalso
          have hu8 : u ^ 4 % 8 = 1 := by have := odd_pow4_mod16 huo; omega
          have hc8 : c ^ z % 8 = 0 := even_pow_mod8 (even_of_two_dvd h2c) hz3
          have h := congrArg (fun t => t % 8) heq
          rw [Nat.add_mod, hu8, hc8] at h; omega
      obtain ⟨hu6, hodd_u⟩ := even_not_pow2_ge_six (by omega) h2u_co.1 hnu
      have hc16 : c % 16 = 1 := by
        have hu16 : u ^ 4 % 16 = 0 := even_pow_mod16 (even_of_two_dvd h2u_co.1) (by omega)
        have h16 := congrArg (fun t => t % 16) heq
        rw [Nat.add_mod, hu16, add_zero] at h16
        have hcz16 : c ^ z % 16 = 1 := by omega
        have hc8 : c % 8 = 1 := by
          have : c ^ z % 8 = 1 := by omega
          rwa [odd_pow_odd_mod8 h2u_co.2 hzodd] at this
        have hcz16' : c ^ z % 16 = c % 16 := pow_odd_mod16_of_mod8 (Or.inl hc8) hzodd
        omega
      have hr8 : ∀ r : ℕ, r.Prime → r ∣ c → r % 8 = 1 := fun r hr hrc => by
        have hr2 : r ≠ 2 := by
          rintro rfl; obtain ⟨k, hk⟩ := h2u_co.2; obtain ⟨t, ht⟩ := hrc; omega
        have hru : ¬ r ∣ u := fun h => hr.ne_one (Nat.eq_one_of_dvd_one (huc ▸ Nat.dvd_gcd h hrc))
        have hd : r ∣ 1 + u ^ 4 := by rw [heq]; exact dvd_pow hrc (by omega)
        exact prime_dvd_one_add_pow4_mod8 hr hr2 hru hd
      have hc697 : 697 ≤ c :=
        composite_mod8_ge_697 (by omega) hp hq hpq hpc hqc (hr8 p hp hpc) (hr8 q hq hqc)
      have hz3_desc : z = 3 → 3 ∣ u ∧ ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ Odd y ∧ ¬ 3 ∣ y ∧
          x.Coprime y ∧ 2 ∣ x ∧ c = 27 * x ^ 4 + 1 ∧ y ^ 4 = 243 * x ^ 8 + 27 * x ^ 4 + 1 := by
        rintro rfl; exact descent_1_u4_c3 hc6 hc16 heq
      exact h1 u c z p q hu6 hc697 hzp hzodd huc h2u_co.1 h2u_co.2 hc16 hodd_u hp hq hpq hpc hqc
        hr8 hz3_desc heq
  · have heodd : Odd e := hep.odd_of_ne_two (by omega)
    rcases hz with rfl | ⟨_, hzp⟩
    · obtain ⟨he5, r₀, s, v, hr₀, hs, hv, hso, hvo, hv8, hcop1, hcop2, hcop3, hadj, heqf⟩ :=
        descent_1_ue_c4 hu3 hc6 hep heodd heq
      exact h2 e r₀ s v hep heodd he5 hr₀ hs hv hso hvo hv8 hcop1 hcop2 hcop3 hadj heqf
    · have hzodd : Odd z := hzp.odd_of_ne_two (by omega)
      obtain ⟨x, y, hx, hy, hyo, hzy, hxy, hcases⟩ :=
        descent_catalan_odd hu3 hc6 he3 hzp hzodd hz3 heq
      have hlock_u : 2 ∣ u → 6 ≤ u ∧ (∃ r : ℕ, r.Prime ∧ Odd r ∧ r ∣ u) ∧ 15 ≤ c ∧
          c % 8 = 1 ∧ (5 ≤ e → c % 16 = 1) := fun h2u => by
        obtain ⟨hu6, hodd_u⟩ := even_not_pow2_ge_six (by omega) h2u hnu
        have hco : Odd c := by
          rcases hpar with ⟨_, hco⟩ | ⟨huo, _⟩
          · exact hco
          · exact False.elim (not_even_and_odd (even_of_two_dvd h2u) huo)
        have hc15 : 15 ≤ c := fifteen_le_odd_comp (by omega) hco hp hq hpq hpc hqc
        have hc8 : c % 8 = 1 := by
          have hu8 : u ^ e % 8 = 0 := even_pow_mod8 (even_of_two_dvd h2u) he3
          have hc8' : c ^ z % 8 = c % 8 := odd_pow_odd_mod8 hco hzodd
          have h := congrArg (fun t => t % 8) heq
          rw [Nat.add_mod, hu8, hc8'] at h; omega
        refine ⟨hu6, hodd_u, hc15, hc8, fun he5 => ?_⟩
        have hu16 : u ^ e % 16 = 0 := even_pow_mod16 (even_of_two_dvd h2u) (by omega)
        have hcz16 : c ^ z % 16 = c % 16 := pow_odd_mod16_of_mod8 (Or.inl hc8) hzodd
        have h := congrArg (fun t => t % 16) heq
        rw [Nat.add_mod, hu16, hcz16] at h; omega
      have hlock_c : 2 ∣ c → u % 8 = 7 ∧ (5 ≤ z → u % 16 = 15) := fun h2c => by
        have huo : Odd u := by
          rcases hpar with ⟨_, hco⟩ | ⟨huo, _⟩
          · exact False.elim (not_even_and_odd (even_of_two_dvd h2c) hco)
          · exact huo
        have hu8 : u % 8 = 7 := by
          have hu8' : u ^ e % 8 = u % 8 := odd_pow_odd_mod8 huo heodd
          have hc8 : c ^ z % 8 = 0 := even_pow_mod8 (even_of_two_dvd h2c) hz3
          have h := congrArg (fun t => t % 8) heq
          rw [Nat.add_mod, hu8', hc8] at h; omega
        refine ⟨hu8, fun hz5 => ?_⟩
        have hu16 : u ^ e % 16 = u % 16 := pow_odd_mod16_of_mod8 (Or.inr hu8) heodd
        have hc16 : c ^ z % 16 = 0 := even_pow_mod16 (even_of_two_dvd h2c) (by omega)
        have h := congrArg (fun t => t % 16) heq
        rw [Nat.add_mod, hu16, hc16] at h; omega
      exact h3 u c e z p q x y hu3 hc6 hep heodd hzp hzodd hez huc hp hq hpq hpc hqc
        hx hy hyo hzy hxy hpar hlock_u hlock_c hcases heq

end OMA.R_BealConjecture_beal_conjecture_R2_H1_R1_H1_R2_H1_R1
