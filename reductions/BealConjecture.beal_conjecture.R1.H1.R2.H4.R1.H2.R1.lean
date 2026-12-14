import OMAReductions.R_BealConjecture_beal_conjecture_R1_H1_R2_H4_R1
import Mathlib

-- Reduction BealConjecture.beal_conjecture.R1.H1.R2.H4.R1.H2.R1
-- of step BealConjecture.beal_conjecture.R1.H1.R2.H4.R1.H2
-- Credit: @njridings (Gemini of the Forge / Antigravity)
-- Apache-2.0

/-!
# Barlow-Abel Cyclotomic Descent, `2^q ∣ c - a`, and Mod-`2p` Prime-Factor Law for `a^p + b^q ≠ c^p`
Reduction of `BealConjecture.beal_conjecture.R1.H1.R2.H4.R1.H2`

Proves unconditionally in `main` for the mixed-equal odd-prime Beal wall `a^p + b^q = c^p`
(`0 < a < c`, `0 < b`, `2 ≤ c`, pairwise coprime, `5 ≤ p, q` distinct odd primes):
1. **Exact cyclotomic factorization (`(c - a) * Φ_p(c, a) = b^q`):**
   With `Φ = ∑_{k < p} c^k * a^(p - 1 - k)`, proves `0 < Φ`, `Odd Φ`, `(c - a) * Φ = b^q`,
   `Φ = p * a^(p - 1) + (c - a) * T` (`p ∣ c - a → p ∣ T`), and exact `p`-adic valuation
   `p ∥ Φ` whenever `p ∣ b`.
2. **Exact 2-adic lock:**
   When `2 ∣ b`, `Odd Φ` forces **`2^q ∣ c - a`** (`32 ∣ c - a`) and **`2 ∣ u`**.
   When `¬ 2 ∣ b`, proves **`Odd u`** and **`Odd v`**.
3. **Universal mod-`2p` cyclotomic prime-divisor law:**
   Every prime `r ∣ v` satisfies `r ≠ 2`, `r ≠ p`, `r ∣ c^p - a^p`, `¬ r ∣ c - a`, forcing
   `orderOf ((c : ZMod r) / (a : ZMod r)) = p`, hence **`r % (2 * p) = 1`** and **`v % (2 * p) = 1`**.
4. **Clean 2-way ramification split:**
   * `H1` (unramified `¬ p ∣ b`): `c - a = u^q`, `Φ_p(c, a) = v^q`, `u * v = b`, `u.Coprime v`.
   * `H2` (ramified `p ∣ b`): `c - a = p^(q - 1) * u^q`, `Φ_p(c, a) = p * v^q`, `p * u * v = b`, `u.Coprime v`.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R1_H1_R2_H4_R1_H2_R1

/-- Unramified (`¬ p ∣ b`) mixed-equal branch `a^p + b^q ≠ c^p` (`5 ≤ p, q` distinct odd primes)
after Barlow-Abel cyclotomic descent (`c - a = u^q`, `Φ_p(c, a) = v^q`, `u * v = b`), with
`∀ r.Prime ∣ v → r % (2*p) = 1`, `v % (2*p) = 1`, and `2 ∣ b → 2^q ∣ c - a ∧ 2 ∣ u`. -/
def H1 : Prop :=
  ∀ a b c p q u v : ℕ, 0 < a → 0 < b → 2 ≤ c → a < c →
    a.Coprime b → a.Coprime c → b.Coprime c →
    p.Prime → q.Prime → 5 ≤ p → 5 ≤ q → p ≠ q →
    ¬ p ∣ b → 0 < u → 0 < v → u * v = b → u.Coprime v →
    Odd v → ¬ p ∣ v → (∀ r : ℕ, r.Prime → r ∣ v → r % (2 * p) = 1) → v % (2 * p) = 1 →
    (a + b) % 3 = c % 3 →
    c - a = u ^ q →
    (∑ k ∈ Finset.range p, c ^ k * a ^ (p - 1 - k)) = v ^ q →
    (2 ∣ b → 2 ^ q ∣ c - a ∧ 2 ∣ u) →
    (¬ 2 ∣ b → Odd u) →
    a ^ p + b ^ q ≠ c ^ p

/-- Ramified (`p ∣ b`) mixed-equal branch `a^p + b^q ≠ c^p` (`5 ≤ p, q` distinct odd primes)
after Barlow-Abel cyclotomic descent (`c - a = p^(q-1)*u^q`, `Φ_p(c, a) = p*v^q`, `p*u*v = b`),
with `∀ r.Prime ∣ v → r % (2*p) = 1`, `v % (2*p) = 1`, and `2 ∣ b → 2^q ∣ c - a ∧ 2 ∣ u`. -/
def H2 : Prop :=
  ∀ a b c p q u v : ℕ, 0 < a → 0 < b → 2 ≤ c → a < c →
    a.Coprime b → a.Coprime c → b.Coprime c →
    p.Prime → q.Prime → 5 ≤ p → 5 ≤ q → p ≠ q →
    p ∣ b → 0 < u → 0 < v → p * u * v = b → u.Coprime v →
    Odd v → ¬ p ∣ v → (∀ r : ℕ, r.Prime → r ∣ v → r % (2 * p) = 1) → v % (2 * p) = 1 →
    (a + b) % 3 = c % 3 →
    c - a = p ^ (q - 1) * u ^ q →
    (∑ k ∈ Finset.range p, c ^ k * a ^ (p - 1 - k)) = p * v ^ q →
    (2 ∣ b → 2 ^ q ∣ c - a ∧ 2 ∣ u) →
    (¬ 2 ∣ b → Odd u) →
    a ^ p + b ^ q ≠ c ^ p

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

private theorem not_even_and_odd {n : ℕ} (he : Even n) (ho : Odd n) : False := by
  obtain ⟨k, hk⟩ := he; obtain ⟨m, hm⟩ := ho; omega

private theorem phi_mul_sub (c a : ℕ) (hlt : a < c) :
    ∀ n : ℕ, 1 ≤ n → (c - a) * (∑ k ∈ Finset.range n, c ^ k * a ^ (n - 1 - k)) = c ^ n - a ^ n := by
  intro n hn
  have hZ : ((c : ℤ) - (a : ℤ)) *
      (∑ k ∈ Finset.range n, (c : ℤ) ^ k * (a : ℤ) ^ (n - 1 - k)) = (c : ℤ) ^ n - (a : ℤ) ^ n := by
    induction n with
    | zero => omega
    | succ m ih =>
      by_cases hm0 : m = 0
      · subst hm0; simp
      · have ih' := ih (by omega)
        have hstep : (∑ k ∈ Finset.range (m + 1), (c : ℤ) ^ k * (a : ℤ) ^ (m - k)) =
            (a : ℤ) * (∑ k ∈ Finset.range m, (c : ℤ) ^ k * (a : ℤ) ^ (m - 1 - k)) + (c : ℤ) ^ m := by
          rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, Finset.mul_sum]
          congr 1
          apply Finset.sum_congr rfl
          intro k hk
          have hkm : k < m := Finset.mem_range.mp hk
          rw [show m - k = (m - 1 - k) + 1 by omega, pow_succ]
          ring
        rw [show m + 1 - 1 = m by omega, hstep]
        linear_combination (a : ℤ) * ih'
  have hle_pow : a ^ n ≤ c ^ n := Nat.pow_le_pow_left hlt.le n
  have hZ2 : ((c - a : ℕ) : ℤ) * ((∑ k ∈ Finset.range n, c ^ k * a ^ (n - 1 - k) : ℕ) : ℤ) =
      ((c ^ n - a ^ n : ℕ) : ℤ) := by
    rw [Nat.cast_sub hlt.le, Nat.cast_sub hle_pow]
    push_cast
    exact hZ
  exact_mod_cast hZ2

private theorem phi_binom_expansion {a c p : ℕ} (hlt : a < c) (hp : p.Prime) (hp5 : 5 ≤ p) :
    ∃ T : ℕ,
      (∑ k ∈ Finset.range p, c ^ k * a ^ (p - 1 - k)) = p * a ^ (p - 1) + (c - a) * T ∧
      (p ∣ c - a → p ∣ T) ∧
      (p ∣ (∑ k ∈ Finset.range p, c ^ k * a ^ (p - 1 - k)) ↔ p ∣ c - a) := by
  set d : ℕ := c - a
  set Phi : ℕ := ∑ k ∈ Finset.range p, c ^ k * a ^ (p - 1 - k)
  have hd_pos : 0 < d := by dsimp only [d]; omega
  have hc_eq : c = d + a := by dsimp only [d]; omega
  have hbin : c ^ p = ∑ r ∈ Finset.range (p + 1), d ^ r * a ^ (p - r) * p.choose r := by
    rw [hc_eq]; exact add_pow d a p
  have hpeel1 : c ^ p =
      (∑ r ∈ Finset.range p, d ^ (r + 1) * a ^ (p - (r + 1)) * p.choose (r + 1)) + a ^ p := by
    rw [hbin, Finset.sum_range_succ', pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, mul_one]
  have hpeel2 :
      (∑ r ∈ Finset.range p, d ^ (r + 1) * a ^ (p - (r + 1)) * p.choose (r + 1)) =
      (∑ r ∈ Finset.range (p - 1), d ^ (r + 2) * a ^ (p - (r + 2)) * p.choose (r + 2)) +
      d * (p * a ^ (p - 1)) := by
    have hrg : Finset.range p = Finset.range ((p - 1) + 1) := by congr 1; omega
    rw [hrg, Finset.sum_range_succ', pow_one, Nat.choose_one_right]
    ring
  set T : ℕ := ∑ r ∈ Finset.range (p - 1), d ^ r * a ^ (p - (r + 2)) * p.choose (r + 2)
  have htail :
      (∑ r ∈ Finset.range (p - 1), d ^ (r + 2) * a ^ (p - (r + 2)) * p.choose (r + 2)) =
      d * (d * T) := by
    dsimp only [T]
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    rw [show r + 2 = r + 1 + 1 by omega, pow_succ, pow_succ]
    ring
  have hdiff_eq : c ^ p - a ^ p = d * (p * a ^ (p - 1) + d * T) := by
    have h1 : c ^ p = d * (p * a ^ (p - 1) + d * T) + a ^ p := by
      rw [hpeel1, hpeel2, htail]; ring
    omega
  have hPhi_mul : d * Phi = c ^ p - a ^ p := phi_mul_sub c a hlt p (by omega)
  have hPhi_eq : Phi = p * a ^ (p - 1) + d * T :=
    Nat.eq_of_mul_eq_mul_left hd_pos (hPhi_mul.trans hdiff_eq)
  have hT_dvd : p ∣ d → p ∣ T := fun hpd => by
    apply Finset.dvd_sum
    intro r hr
    have hr_lt : r < p - 1 := Finset.mem_range.mp hr
    by_cases hlast : r + 2 < p
    · exact dvd_mul_of_dvd_right (hp.dvd_choose_self (by omega) hlast) _
    · have hr_pos : 1 ≤ r := by omega
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow hpd (Nat.ne_of_gt hr_pos)) _) _
  have hPhi_iff : p ∣ Phi ↔ p ∣ d := by
    set Smid : ℕ := ∑ r ∈ Finset.range (p - 2), d ^ r * a ^ (p - (r + 2)) * p.choose (r + 2)
    have hSmid_dvd : p ∣ Smid := by
      apply Finset.dvd_sum
      intro r hr
      have hr_lt : r < p - 2 := Finset.mem_range.mp hr
      exact dvd_mul_of_dvd_right (hp.dvd_choose_self (by omega) (by omega)) _
    have hT_peel : T = Smid + d ^ (p - 2) := by
      dsimp only [T, Smid]
      have hrg : Finset.range (p - 1) = Finset.range ((p - 2) + 1) := by congr 1; omega
      rw [hrg, Finset.sum_range_succ, show p - 2 + 2 = p by omega,
        Nat.sub_self, pow_zero, mul_one, Nat.choose_self, mul_one]
    have hPhi_split : Phi = p * a ^ (p - 1) + d * Smid + d ^ (p - 1) := by
      have hd_pow : d * d ^ (p - 2) = d ^ (p - 1) := by
        rw [Nat.mul_comm, ← pow_succ, show p - 2 + 1 = p - 1 by omega]
      rw [hPhi_eq, hT_peel, Nat.mul_add, hd_pow, Nat.add_assoc]
    have hpref_dvd : p ∣ p * a ^ (p - 1) + d * Smid :=
      Nat.dvd_add (dvd_mul_right p _) (dvd_mul_of_dvd_right hSmid_dvd d)
    constructor
    · intro hpPhi
      have hpd_pow : p ∣ d ^ (p - 1) := by
        have hsub : d ^ (p - 1) = Phi - (p * a ^ (p - 1) + d * Smid) := by omega
        rw [hsub]; exact Nat.dvd_sub hpPhi hpref_dvd
      exact hp.dvd_of_dvd_pow hpd_pow
    · intro hpd
      rw [hPhi_split]
      exact Nat.dvd_add hpref_dvd (dvd_pow hpd (by omega))
  exact ⟨T, hPhi_eq, hT_dvd, hPhi_iff⟩

private theorem phi_odd {a c p : ℕ} (hac : a.Coprime c) (hp_odd : Odd p) :
    Odd (∑ k ∈ Finset.range p, c ^ k * a ^ (p - 1 - k)) := by
  have hstep_gen : ∀ m : ℕ,
      (∑ k ∈ Finset.range (m + 1), c ^ k * a ^ (m - k)) =
      a * (∑ k ∈ Finset.range m, c ^ k * a ^ (m - 1 - k)) + c ^ m := by
    intro m
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro k hk
    have hkm : k < m := Finset.mem_range.mp hk
    rw [show m - k = (m - 1 - k) + 1 by omega, pow_succ]
    ring
  have hp1 : 1 ≤ p := by obtain ⟨m, rfl⟩ := hp_odd; omega
  have hp2 : p % 2 = 1 := Nat.odd_iff.mp hp_odd
  have hnot_both : ¬ (a % 2 = 0 ∧ c % 2 = 0) := fun ⟨ha2, hc2⟩ => by
    have h2g : 2 ∣ Nat.gcd a c := Nat.dvd_gcd ⟨a / 2, by omega⟩ ⟨c / 2, by omega⟩
    rw [hac] at h2g; omega
  apply Nat.odd_iff.mpr
  rcases (by omega : a % 2 = 0 ∨ a % 2 = 1) with ha2 | ha2 <;>
    rcases (by omega : c % 2 = 0 ∨ c % 2 = 1) with hc2 | hc2
  · omega
  · have haux : ∀ n : ℕ, 1 ≤ n → (∑ k ∈ Finset.range n, c ^ k * a ^ (n - 1 - k)) % 2 = 1 := by
      intro n hn
      induction n with
      | zero => omega
      | succ m ih =>
        by_cases hm0 : m = 0
        · subst hm0; simp
        · have hcm : c ^ m % 2 = 1 := Nat.odd_iff.mp ((Nat.odd_iff.mpr hc2).pow (n := m))
          have hih := ih (by omega)
          rw [show m + 1 - 1 = m by omega, hstep_gen m, Nat.add_mod, Nat.mul_mod, ha2, hih, hcm]
    exact haux p hp1
  · have haux : ∀ n : ℕ, 1 ≤ n → (∑ k ∈ Finset.range n, c ^ k * a ^ (n - 1 - k)) % 2 = 1 := by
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
          rw [show m + 1 - 1 = m by omega, hstep_gen m, Nat.add_mod, Nat.mul_mod, ha2, hih, hcm]
    exact haux p hp1
  · have haux : ∀ n : ℕ, (∑ k ∈ Finset.range n, c ^ k * a ^ (n - 1 - k)) % 2 = n % 2 := by
      intro n
      induction n with
      | zero => simp
      | succ m ih =>
        by_cases hm0 : m = 0
        · subst hm0; simp
        · have hcm : c ^ m % 2 = 1 := Nat.odd_iff.mp ((Nat.odd_iff.mpr hc2).pow (n := m))
          rw [show m + 1 - 1 = m by omega, hstep_gen m, Nat.add_mod, Nat.mul_mod, ha2, ih, hcm]
          omega
    rw [haux p, hp2]

private theorem prime_dvd_phi_mod2p {a c p r : ℕ} (hlt : a < c) (hp : p.Prime) (hpodd : Odd p)
    (hr : r.Prime) (hr2 : r ≠ 2) (hra : ¬ r ∣ a) (hrc : ¬ r ∣ c) (hrca : ¬ r ∣ c - a)
    (hd : r ∣ c ^ p - a ^ p) : r % (2 * p) = 1 := by
  have : Fact r.Prime := ⟨hr⟩
  have ha0 : (a : ZMod r) ≠ 0 := fun h0 => hra ((ZMod.natCast_eq_zero_iff a r).mp h0)
  have hc0 : (c : ZMod r) ≠ 0 := fun h0 => hrc ((ZMod.natCast_eq_zero_iff c r).mp h0)
  have hle_pow : a ^ p ≤ c ^ p := Nat.pow_le_pow_left hlt.le p
  have hdiff : (c : ZMod r) ^ p = (a : ZMod r) ^ p := by
    have h0 := (ZMod.natCast_eq_zero_iff (c ^ p - a ^ p) r).mpr hd
    rw [Nat.cast_sub hle_pow, Nat.cast_pow, Nat.cast_pow] at h0
    linear_combination h0
  set w : ZMod r := (c : ZMod r) / (a : ZMod r)
  have hw0 : w ≠ 0 := div_ne_zero hc0 ha0
  have hw1 : w ≠ 1 := fun h1 => by
    have hcaZ : (c : ZMod r) = (a : ZMod r) := (div_eq_one_iff_eq ha0).mp h1
    have h0 : ((c - a : ℕ) : ZMod r) = 0 := by rw [Nat.cast_sub hlt.le]; linear_combination hcaZ
    exact hrca ((ZMod.natCast_eq_zero_iff (c - a) r).mp h0)
  have hwp : w ^ p = 1 := by
    dsimp only [w]
    rw [div_pow, hdiff]
    exact div_self (pow_ne_zero p ha0)
  have hord : orderOf w = p := by
    rcases (Nat.dvd_prime hp).mp (orderOf_dvd_of_pow_eq_one hwp) with h | h
    · exact absurd (orderOf_eq_one_iff.mp h) hw1
    · exact h
  have hp_dvd : p ∣ r - 1 := hord ▸ ZMod.orderOf_dvd_card_sub_one hw0
  have h2_dvd : 2 ∣ r - 1 := by
    obtain ⟨k, hk⟩ := hr.odd_of_ne_two hr2
    exact ⟨k, by omega⟩
  have h2p_dvd : 2 * p ∣ r - 1 :=
    (Nat.coprime_two_left.mpr hpodd).mul_dvd_of_dvd_of_dvd h2_dvd hp_dvd
  obtain ⟨k, hk⟩ := h2p_dvd
  have hr2_le : 2 ≤ r := hr.two_le
  have hp2_le : 2 ≤ p := hp.two_le
  have hr_eq : r = 2 * p * k + 1 := by omega
  rw [hr_eq, Nat.mul_add_mod]
  exact Nat.mod_eq_of_lt (by omega)

private theorem mod_eq_one_of_prime_dvd_mod_eq_one {m : ℕ} (hm : 2 ≤ m) :
    ∀ v : ℕ, 0 < v → (∀ r : ℕ, r.Prime → r ∣ v → r % m = 1) → v % m = 1 := by
  intro v
  induction v using Nat.strong_induction_on with
  | h v ih =>
    intro hv hpr
    by_cases hv1 : v = 1
    · rw [hv1]; exact Nat.mod_eq_of_lt (by omega)
    · set r := v.minFac
      have hrp : r.Prime := Nat.minFac_prime hv1
      have hrv : r ∣ v := Nat.minFac_dvd v
      obtain ⟨d, hd⟩ := hrv
      have hd_pos : 0 < d := by
        by_contra h0; have : d = 0 := by omega
        rw [this, mul_zero] at hd; omega
      have hd_lt : d < v := by
        have hr2 : 2 ≤ r := hrp.two_le
        nlinarith only [hd, hd_pos, hr2]
      have hr1 : r % m = 1 := hpr r hrp ⟨d, hd⟩
      have hd1 : d % m = 1 :=
        ih d hd_lt hd_pos (fun l hl hld => hpr l hl (dvd_trans hld ⟨r, by rw [hd, mul_comm]⟩))
      rw [hd, Nat.mul_mod, hr1, hd1, mul_one]
      exact Nat.mod_eq_of_lt (by omega)

end Helpers

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R1_H1_R2_H4_R1.H2 := by
  intro h1 h2 a b c p q ha hb hc2 hlt hab hac hbc hp hq hp5 hq5 hpq _h2abc hmod3 _hwall heq
  have hpodd : Odd p := hp.odd_of_ne_two (by omega)
  set d : ℕ := c - a
  set Phi : ℕ := ∑ k ∈ Finset.range p, c ^ k * a ^ (p - 1 - k)
  have hd_pos : 0 < d := by dsimp only [d]; omega
  have hprod : d * Phi = b ^ q := by
    have h1' := phi_mul_sub c a hlt p (by omega)
    have h2' : c ^ p - a ^ p = b ^ q := by omega
    exact h1'.trans h2'
  have hPhi_pos : 0 < Phi := by
    by_contra h0; have : Phi = 0 := by omega
    rw [this, mul_zero] at hprod
    have : 0 < b ^ q := pow_pos hb q
    omega
  have hPhi_odd : Odd Phi := phi_odd hac hpodd
  obtain ⟨T, hPhi_eq, hT_dvd, hPhi_iff⟩ := phi_binom_expansion hlt hp hp5
  change Phi = p * a ^ (p - 1) + d * T at hPhi_eq
  change p ∣ d → p ∣ T at hT_dvd
  change p ∣ Phi ↔ p ∣ d at hPhi_iff
  have hprime_dvd : ∀ r : ℕ, r.Prime → r ∣ d → r ∣ Phi → r = p := by
    intro r hr hrd hrPhi
    have hr_pa : r ∣ p * a ^ (p - 1) := by
      have : p * a ^ (p - 1) = Phi - d * T := by omega
      rw [this]; exact Nat.dvd_sub hrPhi (dvd_mul_of_dvd_left hrd T)
    rcases hr.dvd_mul.mp hr_pa with hrp | hra
    · exact (Nat.prime_dvd_prime_iff_eq hr hp).mp hrp
    · exfalso
      have hra' : r ∣ a := hr.dvd_of_dvd_pow hra
      have hrc' : r ∣ c := by
        have : c = a + d := by dsimp only [d]; omega
        rw [this]; exact Nat.dvd_add hra' hrd
      exact hr.ne_one (Nat.eq_one_of_dvd_one (hac ▸ Nat.dvd_gcd hra' hrc'))
  have h2b_ca : 2 ∣ b → 2 ^ q ∣ d := fun h2b => by
    have h2q_dvd : 2 ^ q ∣ d * Phi := by rw [hprod]; exact pow_dvd_pow_of_dvd h2b q
    exact ((Nat.coprime_two_left.mpr hPhi_odd).pow_left q).dvd_of_dvd_mul_right h2q_dvd
  have hprime_v_mod : ∀ {v : ℕ}, v ∣ Phi → Odd v → ¬ p ∣ v →
      (∀ r : ℕ, r.Prime → r ∣ v → r % (2 * p) = 1) ∧ v % (2 * p) = 1 := by
    intro v hvPhi hv_odd hp_nv
    have hv_pos : 0 < v := Nat.pos_of_dvd_of_pos hvPhi hPhi_pos
    have hpr : ∀ r : ℕ, r.Prime → r ∣ v → r % (2 * p) = 1 := fun r hr hrv => by
      have hrPhi : r ∣ Phi := dvd_trans hrv hvPhi
      have hr2 : r ≠ 2 := by rintro rfl; obtain ⟨k, hk⟩ := hv_odd; obtain ⟨t, ht⟩ := hrv; omega
      have hrp : r ≠ p := by rintro rfl; exact hp_nv hrv
      have hrca : ¬ r ∣ d := fun h => hrp (hprime_dvd r hr h hrPhi)
      have hrb : r ∣ b := hr.dvd_of_dvd_pow (by rw [← hprod]; exact dvd_mul_of_dvd_right hrPhi d)
      have hra : ¬ r ∣ a := fun h => hr.ne_one (Nat.eq_one_of_dvd_one (hab ▸ Nat.dvd_gcd h hrb))
      have hrc : ¬ r ∣ c := fun h => hr.ne_one (Nat.eq_one_of_dvd_one (hbc ▸ Nat.dvd_gcd hrb h))
      have hd : r ∣ c ^ p - a ^ p := by
        have : c ^ p - a ^ p = b ^ q := by omega
        rw [this]; exact dvd_pow hrb (by omega)
      exact prime_dvd_phi_mod2p hlt hp hpodd hr hr2 hra hrc hrca hd
    exact ⟨hpr, mod_eq_one_of_prime_dvd_mod_eq_one (by omega) v hv_pos hpr⟩
  by_cases hpb : p ∣ b
  · have hp_not_a : ¬ p ∣ a := fun hpa =>
      hp.ne_one (Nat.eq_one_of_dvd_one (hab ▸ Nat.dvd_gcd hpa hpb))
    have hpd : p ∣ d := by
      have hpbq : p ∣ d * Phi := by rw [hprod]; exact dvd_pow hpb (by omega)
      rcases hp.dvd_mul.mp hpbq with h | h
      · exact h
      · exact hPhi_iff.mp h
    have hpPhi : p ∣ Phi := hPhi_iff.mpr hpd
    obtain ⟨Q₁, hQ₁⟩ := hpPhi
    have hp_not_Q₁ : ¬ p ∣ Q₁ := fun ⟨Q₂, hQ₂⟩ => by
      have hp2Phi : p ^ 2 ∣ Phi := ⟨Q₂, by rw [hQ₁, hQ₂]; ring⟩
      have hp2_dT : p ^ 2 ∣ d * T := by rw [sq]; exact mul_dvd_mul hpd (hT_dvd hpd)
      have hp2_pa : p ^ 2 ∣ p * a ^ (p - 1) := by
        have : p * a ^ (p - 1) = Phi - d * T := by omega
        rw [this]; exact Nat.dvd_sub hp2Phi hp2_dT
      obtain ⟨m, hm⟩ := hp2_pa
      have hpa_pow : p ∣ a ^ (p - 1) := ⟨m, by
        have h1' : p * a ^ (p - 1) = p * (p * m) := by rw [hm]; ring
        exact Nat.eq_of_mul_eq_mul_left hp.pos h1'⟩
      exact hp_not_a (hp.dvd_of_dvd_pow hpa_pow)
    obtain ⟨b₁, hb₁⟩ := hpb
    have hdQ₁ : d * Q₁ = p ^ (q - 1) * b₁ ^ q := by
      have hpq_eq : p ^ q = p * p ^ (q - 1) := by rw [← pow_succ', show q - 1 + 1 = q by omega]
      have h1' : p * (d * Q₁) = p * (p ^ (q - 1) * b₁ ^ q) := by
        calc p * (d * Q₁) = d * (p * Q₁) := by ring
          _ = d * Phi := by rw [hQ₁]
          _ = b ^ q := hprod
          _ = (p * b₁) ^ q := by rw [hb₁]
          _ = p ^ q * b₁ ^ q := mul_pow p b₁ q
          _ = p * (p ^ (q - 1) * b₁ ^ q) := by rw [hpq_eq]; ring
      exact Nat.eq_of_mul_eq_mul_left hp.pos h1'
    have hcop_pq1_Q₁ : (p ^ (q - 1)).Coprime Q₁ :=
      (hp.coprime_iff_not_dvd.mpr hp_not_Q₁).pow_left (q - 1)
    have hpq1_d : p ^ (q - 1) ∣ d := hcop_pq1_Q₁.dvd_of_dvd_mul_right ⟨b₁ ^ q, hdQ₁⟩
    obtain ⟨P, hP⟩ := hpq1_d
    have hPQ₁ : P * Q₁ = b₁ ^ q := by
      have h1' : p ^ (q - 1) * (P * Q₁) = p ^ (q - 1) * b₁ ^ q := by
        rw [← mul_assoc, ← hP]; exact hdQ₁
      exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos (q - 1)) h1'
    have hcop_PQ₁ : P.Coprime Q₁ := Nat.coprime_of_dvd fun r hr hrP hrQ₁ => by
      have hrd : r ∣ d := by rw [hP]; exact dvd_mul_of_dvd_right hrP (p ^ (q - 1))
      have hrPhi : r ∣ Phi := by rw [hQ₁]; exact dvd_mul_of_dvd_right hrQ₁ p
      have hrp : r = p := hprime_dvd r hr hrd hrPhi
      rw [hrp] at hrQ₁
      exact hp_not_Q₁ hrQ₁
    obtain ⟨u, v, hu_eq, hv_eq⟩ := coprime_mul_eq_pow_both hcop_PQ₁ hPQ₁
    have hu_pos : 0 < u := by
      by_contra h0; have : u = 0 := by omega
      rw [this, zero_pow (by omega)] at hu_eq; rw [hu_eq, mul_zero] at hP
      exact absurd hP hd_pos.ne'
    have hv_pos : 0 < v := by
      by_contra h0; have : v = 0 := by omega
      rw [this, zero_pow (by omega)] at hv_eq; rw [hv_eq, mul_zero] at hQ₁; omega
    have hv_odd : Odd v := by
      by_contra hne
      obtain ⟨t, ht⟩ := (Nat.not_odd_iff_even.mp hne).pow_of_ne_zero (by omega : q ≠ 0)
      exact not_even_and_odd ⟨p * t, by rw [hQ₁, hv_eq, ht]; ring⟩ hPhi_odd
    have hp_not_v : ¬ p ∣ v := fun h => hp_not_Q₁ (by rw [hv_eq]; exact dvd_pow h (by omega))
    have hcop_uv : u.Coprime v := Nat.coprime_of_dvd fun r hr hru hrv =>
      hr.ne_one (Nat.eq_one_of_dvd_one (hcop_PQ₁ ▸
        Nat.dvd_gcd (hu_eq.symm ▸ dvd_pow hru (by omega)) (hv_eq.symm ▸ dvd_pow hrv (by omega))))
    have hprod_b : p * u * v = b := by
      have hpow : (u * v) ^ q = b₁ ^ q := by rw [mul_pow, ← hu_eq, ← hv_eq, hPQ₁]
      have huv_b₁ : u * v = b₁ := pow_eq_pow_imp_eq (by omega) hpow
      rw [hb₁, ← huv_b₁]; ring
    have hv_dvd_Phi : v ∣ Phi := by
      rw [hQ₁, hv_eq]; exact dvd_mul_of_dvd_right (dvd_pow_self v (by omega)) p
    obtain ⟨hpr_v, hv_mod⟩ := hprime_v_mod hv_dvd_Phi hv_odd hp_not_v
    have h2b_lock : 2 ∣ b → 2 ^ q ∣ c - a ∧ 2 ∣ u := fun h2b => by
      refine ⟨h2b_ca h2b, ?_⟩
      have h2_puv : 2 ∣ p * u * v := by rw [hprod_b]; exact h2b
      have h2_pu : 2 ∣ p * u := (Nat.coprime_two_left.mpr hv_odd).dvd_of_dvd_mul_right h2_puv
      exact (Nat.coprime_two_left.mpr hpodd).dvd_of_dvd_mul_left h2_pu
    have hnb_lock : ¬ 2 ∣ b → Odd u := fun hnb => by
      by_contra hne
      obtain ⟨t, ht⟩ := Nat.not_odd_iff_even.mp hne
      exact hnb ⟨p * t * v, by rw [← hprod_b, ht]; ring⟩
    exact h2 a b c p q u v ha hb hc2 hlt hab hac hbc hp hq hp5 hq5 hpq ⟨b₁, hb₁⟩ hu_pos hv_pos
      hprod_b hcop_uv hv_odd hp_not_v hpr_v hv_mod hmod3 (by rw [← hu_eq]; exact hP)
      (by rw [← hv_eq]; exact hQ₁) h2b_lock hnb_lock heq
  · have hcop_dPhi : d.Coprime Phi := Nat.coprime_of_dvd fun r hr hrd hrPhi => by
      have hrp : r = p := hprime_dvd r hr hrd hrPhi
      rw [hrp] at hrd
      exact hpb (hp.dvd_of_dvd_pow (by rw [← hprod]; exact dvd_mul_of_dvd_left hrd Phi))
    obtain ⟨u, v, hu_eq, hv_eq⟩ := coprime_mul_eq_pow_both hcop_dPhi hprod
    have hu_pos : 0 < u := by
      by_contra h0; have : u = 0 := by omega
      rw [this, zero_pow (by omega)] at hu_eq
      exact absurd hu_eq hd_pos.ne'
    have hv_pos : 0 < v := by
      by_contra h0; have : v = 0 := by omega
      rw [this, zero_pow (by omega)] at hv_eq; omega
    have hv_odd : Odd v := by
      by_contra hne
      exact not_even_and_odd
        (hv_eq.symm ▸ (Nat.not_odd_iff_even.mp hne).pow_of_ne_zero (by omega)) hPhi_odd
    have hp_not_v : ¬ p ∣ v := fun h => hpb (hp.dvd_of_dvd_pow
      (by rw [← hprod, hv_eq]; exact dvd_mul_of_dvd_right (dvd_pow h (by omega)) d))
    have hcop_uv : u.Coprime v := Nat.coprime_of_dvd fun r hr hru hrv =>
      hr.ne_one (Nat.eq_one_of_dvd_one (hcop_dPhi ▸
        Nat.dvd_gcd (hu_eq.symm ▸ dvd_pow hru (by omega)) (hv_eq.symm ▸ dvd_pow hrv (by omega))))
    have hprod_b : u * v = b :=
      pow_eq_pow_imp_eq (n := q) (by omega) (by rw [mul_pow, ← hu_eq, ← hv_eq, hprod])
    have hv_dvd_Phi : v ∣ Phi := by rw [hv_eq]; exact dvd_pow_self v (by omega)
    obtain ⟨hpr_v, hv_mod⟩ := hprime_v_mod hv_dvd_Phi hv_odd hp_not_v
    have h2b_lock : 2 ∣ b → 2 ^ q ∣ c - a ∧ 2 ∣ u := fun h2b => by
      refine ⟨h2b_ca h2b, ?_⟩
      have h2_uv : 2 ∣ u * v := by rw [hprod_b]; exact h2b
      exact (Nat.coprime_two_left.mpr hv_odd).dvd_of_dvd_mul_right h2_uv
    have hnb_lock : ¬ 2 ∣ b → Odd u := fun hnb => by
      by_contra hne
      obtain ⟨t, ht⟩ := Nat.not_odd_iff_even.mp hne
      exact hnb ⟨t * v, by rw [← hprod_b, ht]; ring⟩
    exact h1 a b c p q u v ha hb hc2 hlt hab hac hbc hp hq hp5 hq5 hpq hpb hu_pos hv_pos
      hprod_b hcop_uv hv_odd hp_not_v hpr_v hv_mod hmod3 hu_eq hv_eq h2b_lock hnb_lock heq

end OMA.R_BealConjecture_beal_conjecture_R1_H1_R2_H4_R1_H2_R1
