import OMAReductions.R_BealConjecture_beal_conjecture_R2_H1_R1_H2_R1
import Mathlib

-- Reduction BealConjecture.beal_conjecture.R2.H1.R1.H2.R1.H3.R1
-- of step BealConjecture.beal_conjecture.R2.H1.R1.H2.R1.H3
-- Credit: @njridings (Gemini of the Forge / Antigravity)
-- Apache-2.0

/-!
# Simultaneous `j`-th Power, `i`-th Power, Gaussian `ℤ[i]` `l`-th Power Descent, and
Fermat Quartic Exclusion Reduction of `BealConjecture.beal_conjecture.R2.H1.R1.H2.R1.H3`

Proves unconditionally in `main`:
1. **Fermat quartic descent (`no_four_fourth_add_fourth_eq_sq` & `no_sq_sub_and_add_sq`):**
   Self-contained pure-`ℕ` infinite descent proving `4 * X ^ 4 + Y ^ 4 ≠ Z ^ 2` (`0 < X, 0 < Y`,
   `X.Coprime Y`, `Odd Y`), which immediately kills `M ^ 2 - N ^ 2 = B ^ 2 ∧ M ^ 2 + N ^ 2 = C ^ 2`.
2. **Simultaneous exact perfect-power descents on `(M, N)`:**
   * From `b ^ j = (M - N) * (M + N)` (odd coprime): extracts `0 < r < s` odd coprime with
     `r * s = b`, `M - N = r ^ j`, `M + N = s ^ j`, `2 * M = s ^ j + r ^ j`,
     `2 * N = s ^ j - r ^ j`, and `2 * p ^ l = s ^ (2 * j) + r ^ (2 * j)`.
   * From `a ^ i = 2 * M * N` (opposite parities): extracts `0 < u, 0 < v` with `2 * u * v = a`
     and `(Even M ∧ Odd N ∧ M = 2 ^ (i - 1) * u ^ i ∧ N = v ^ i)` or
     `(Odd M ∧ Even N ∧ M = u ^ i ∧ N = 2 ^ (i - 1) * v ^ i)`.
   * Mod 4 kills `Even j ∧ Even M ∧ Odd N`.
3. **Unconditional elimination of `Even l ∧ (Even i ∨ Even j)`:**
   * `Even l ∧ Even j` dies via `no_sq_sub_and_add_sq`.
   * `Even l ∧ Even i` dies via `no_four_fourth_add_fourth_eq_sq`.
   Hence EVERY surviving `Even l` case satisfies `Odd i ∧ 3 ≤ i ∧ Odd j ∧ 3 ≤ j`!
4. **Gaussian integer `ℤ[i]` (`Zsqrtd (-1)`) `l`-th power descent on `M ^ 2 + N ^ 2 = p ^ l`:**
   Uses Mathlib's `EuclideanDomain GaussianInt` + explicit coprimality `IsCoprime z (star z)`
   to extract `IsCoprime x y`, `x ^ 2 + y ^ 2 = p`, and exact `l`-th power representation.
5. **Clean two-way split:**
   * `H1` (`Odd l`, `3 ≤ l`): zero unit obstruction in `ℤ[i]`, giving
     `(⟨x, y⟩ : Zsqrtd (-1)) ^ l ≠ ⟨M, N⟩` with `x ∣ M`, `y ∣ N`, `Even j → Odd M ∧ Even N`,
     and both `(r, s)` and `(u, v)` perfect-power factorizations.
   * `H2` (`Even l`, `l = 2 * k`, `1 ≤ k`, with `Odd i ∧ 3 ≤ i ∧ Odd j ∧ 3 ≤ j` proved!):
     exact `ℤ[i]` `(2 * k)`-th power factorization `e * ⟨x, y⟩ ^ (2 * k) ≠ ⟨M, N⟩`
     (`e ∈ {1, -1, ⟨0, 1⟩, ⟨0, -1⟩}`) with both `(r, s)` and `(u, v)` factorizations.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R2_H1_R1_H2_R1_H3_R1

/-- Odd-`l` (`3 ≤ l`, `Odd l`) branch of `R2.H1.R1.H2.R1.H3`: simultaneous `j`-th power
descent `M - N = r^j, M + N = s^j` (`2 * p^l = s^(2*j) + r^(2*j)`), `i`-th power descent
`{M, N} = {2^(i-1) * u^i, v^i}`, mod-4 parity lock `Even j → Odd M ∧ Even N`, and zero-unit
Gaussian `ℤ[i]` `l`-th power descent `(⟨x, y⟩ : Zsqrtd (-1)) ^ l ≠ ⟨M, N⟩` (`x^2 + y^2 = p`,
`x ∣ M`, `y ∣ N`). -/
def H1 : Prop :=
  ∀ a b i j p l M N r s u v : ℕ, ∀ x y : ℤ,
    0 < a → 0 < b → 2 ≤ i → 2 ≤ j → 3 ≤ l → Odd l →
    Nat.Coprime a b → Even a → Odd b →
    (¬ ∃ t : ℕ, 0 < t ∧ a = 2 ^ t) → (¬ ∃ t : ℕ, 0 < t ∧ b = 2 ^ t) →
    2 < p → p.Prime → p % 4 = 1 → Nat.Coprime i j →
    0 < N → N < M → M.Coprime N →
    0 < r → r < s → Odd r → Odd s → r.Coprime s → r * s = b →
    M - N = r ^ j → M + N = s ^ j → 2 * p ^ l = s ^ (2 * j) + r ^ (2 * j) →
    0 < u → 0 < v → 2 * u * v = a →
    ((Even M ∧ Odd N ∧ Odd v ∧ (2 * u).Coprime v ∧ M = 2 ^ (i - 1) * u ^ i ∧ N = v ^ i) ∨
     (Odd M ∧ Even N ∧ Odd u ∧ u.Coprime (2 * v) ∧ M = u ^ i ∧ N = 2 ^ (i - 1) * v ^ i)) →
    (Even j → Odd M ∧ Even N) →
    IsCoprime x y → x ^ 2 + y ^ 2 = (p : ℤ) → x ∣ (M : ℤ) → y ∣ (N : ℤ) →
    (⟨x, y⟩ : Zsqrtd (-1)) ^ l ≠ ⟨(M : ℤ), (N : ℤ)⟩

/-- Even-`l` (`l = 2 * k`, `1 ≤ k`) branch of `R2.H1.R1.H2.R1.H3` after unconditional Fermat
quartic elimination of `Even l ∧ (Even i ∨ Even j)`: both `i` and `j` are forced ODD (`3 ≤ i`,
`3 ≤ j`), with simultaneous `(r, s)` `j`-th power descent `2 * (p^k)^2 = s^(2*j) + r^(2*j)`,
`(u, v)` `i`-th power descent, and Gaussian `ℤ[i]` `(2 * k)`-th power descent
`e * (⟨x, y⟩ : Zsqrtd (-1)) ^ (2 * k) ≠ ⟨M, N⟩` (`e ∈ {1, -1, ⟨0, 1⟩, ⟨0, -1⟩}`). -/
def H2 : Prop :=
  ∀ a b i j p k M N r s u v : ℕ, ∀ e : Zsqrtd (-1), ∀ x y : ℤ,
    0 < a → 0 < b → 3 ≤ i → Odd i → 3 ≤ j → Odd j → 1 ≤ k →
    Nat.Coprime a b → Even a → Odd b →
    (¬ ∃ t : ℕ, 0 < t ∧ a = 2 ^ t) → (¬ ∃ t : ℕ, 0 < t ∧ b = 2 ^ t) →
    2 < p → p.Prime → p % 4 = 1 → Nat.Coprime i j →
    0 < N → N < M → M.Coprime N →
    0 < r → r < s → Odd r → Odd s → r.Coprime s → r * s = b →
    M - N = r ^ j → M + N = s ^ j → 2 * p ^ (2 * k) = s ^ (2 * j) + r ^ (2 * j) →
    0 < u → 0 < v → 2 * u * v = a →
    ((Even M ∧ Odd N ∧ Odd v ∧ (2 * u).Coprime v ∧ M = 2 ^ (i - 1) * u ^ i ∧ N = v ^ i) ∨
     (Odd M ∧ Even N ∧ Odd u ∧ u.Coprime (2 * v) ∧ M = u ^ i ∧ N = 2 ^ (i - 1) * v ^ i)) →
    (e = 1 ∨ e = -1 ∨ e = ⟨0, 1⟩ ∨ e = ⟨0, -1⟩) →
    IsCoprime x y → x ^ 2 + y ^ 2 = (p : ℤ) →
    e * (⟨x, y⟩ : Zsqrtd (-1)) ^ (2 * k) ≠ ⟨(M : ℤ), (N : ℤ)⟩

section Helpers

private theorem coprime_prime_of_ne {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    p.Coprime q :=
  hp.coprime_iff_not_dvd.mpr fun h => hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)

private theorem pow_mod2_of_zero {x k : ℕ} (hk : 0 < k) (h : x % 2 = 0) : x ^ k % 2 = 0 :=
  Nat.mod_eq_zero_of_dvd (dvd_pow ⟨x / 2, by omega⟩ hk.ne')

private theorem pow_mod2_of_one {x k : ℕ} (h : x % 2 = 1) : x ^ k % 2 = 1 :=
  Nat.odd_iff.mp (Nat.odd_iff.mpr h).pow

private theorem odd_of_pow_odd {x : ℕ} (k : ℕ) (hk : 0 < k) (h : Odd (x ^ k)) : Odd x := by
  rw [Nat.odd_iff] at h ⊢
  by_contra h0; have he : x % 2 = 0 := by omega
  have := pow_mod2_of_zero hk he; omega

private theorem pos_of_pow_pos {x : ℕ} (k : ℕ) (hk : 0 < k) (h : 0 < x ^ k) : 0 < x := by
  by_contra h0; have hx : x = 0 := by omega
  rw [hx, zero_pow hk.ne'] at h; omega

private theorem mod4_sq_of_odd {n : ℕ} (h : n % 2 = 1) : n ^ 2 % 4 = 1 := by
  rw [Nat.pow_mod]
  rcases (by omega : n % 4 = 1 ∨ n % 4 = 3) with e | e <;> rw [e]

private theorem mod4_sq_of_even {n : ℕ} (h : n % 2 = 0) : n ^ 2 % 4 = 0 := by
  rw [Nat.pow_mod]
  rcases (by omega : n % 4 = 0 ∨ n % 4 = 2) with e | e <;> rw [e]

private theorem mod4_pow4_of_odd {n : ℕ} (h : n % 2 = 1) : n ^ 4 % 4 = 1 := by
  rw [show n ^ 4 = (n ^ 2) ^ 2 by ring, Nat.pow_mod, mod4_sq_of_odd h]

private theorem mod4_pow4_of_even {n : ℕ} (h : n % 2 = 0) : n ^ 4 % 4 = 0 := by
  rw [show n ^ 4 = (n ^ 2) ^ 2 by ring, Nat.pow_mod, mod4_sq_of_even h]

private theorem coprime_mul_eq_pow_both {a b c k : ℕ} (hcop : a.Coprime b)
    (hmul : a * b = c ^ k) : ∃ x y : ℕ, a = x ^ k ∧ b = y ^ k := by
  obtain ⟨x, hx⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hcop.gcd_eq_one) hmul
  obtain ⟨y, hy⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hcop.symm.gcd_eq_one)
    ((Nat.mul_comm b a).trans hmul)
  exact ⟨x, y, hx, hy⟩

private theorem coprime_mul_eq_prime_pow_mul_pow {P Q p e n k : ℕ} (hp : p.Prime) (hk : 0 < k)
    (hcop : P.Coprime Q) (heq : P * Q = p ^ e * n ^ k) :
    (∃ x y : ℕ, P = x ^ k ∧ Q = p ^ e * y ^ k ∧ x.Coprime y ∧ ¬ p ∣ x) ∨
    (∃ x y : ℕ, P = p ^ e * x ^ k ∧ Q = y ^ k ∧ x.Coprime y ∧ ¬ p ∣ y) := by
  by_cases hP : p ∣ P
  · right
    have hQ : ¬ p ∣ Q := fun h => by
      have hg := Nat.dvd_gcd hP h; rw [hcop.gcd_eq_one] at hg
      exact hp.ne_one (Nat.eq_one_of_dvd_one hg)
    have hpe : p ^ e ∣ P := ((hp.coprime_iff_not_dvd.mpr hQ).pow_left e).dvd_of_dvd_mul_right ⟨n ^ k, heq⟩
    set P' := P / p ^ e
    have hP'_eq : P = p ^ e * P' := (Nat.mul_div_cancel' hpe).symm
    have hP'Q : P' * Q = n ^ k := Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos e)
      (by calc p ^ e * (P' * Q) = (p ^ e * P') * Q := by ring
        _ = P * Q := by rw [← hP'_eq]
        _ = p ^ e * n ^ k := heq)
    have hcop' : P'.Coprime Q := hcop.coprime_dvd_left ⟨p ^ e, hP'_eq.trans (mul_comm _ _)⟩
    obtain ⟨x, y, hx, hy⟩ := coprime_mul_eq_pow_both hcop' hP'Q
    have hxy : x.Coprime y := by
      have h1 : (x ^ k).Coprime (y ^ k) := by rw [← hx, ← hy]; exact hcop'
      rwa [Nat.coprime_pow_left_iff hk, Nat.coprime_pow_right_iff hk] at h1
    exact ⟨x, y, by rw [hP'_eq, hx], hy, hxy, fun h => hQ (by rw [hy]; exact dvd_pow h hk.ne')⟩
  · left
    have hpe : p ^ e ∣ Q := ((hp.coprime_iff_not_dvd.mpr hP).pow_left e).dvd_of_dvd_mul_left ⟨n ^ k, heq⟩
    set Q' := Q / p ^ e
    have hQ'_eq : Q = p ^ e * Q' := (Nat.mul_div_cancel' hpe).symm
    have hPQ' : P * Q' = n ^ k := Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos e)
      (by calc p ^ e * (P * Q') = P * (p ^ e * Q') := by ring
        _ = P * Q := by rw [← hQ'_eq]
        _ = p ^ e * n ^ k := heq)
    have hcop' : P.Coprime Q' := hcop.coprime_dvd_right ⟨p ^ e, hQ'_eq.trans (mul_comm _ _)⟩
    obtain ⟨x, y, hx, hy⟩ := coprime_mul_eq_pow_both hcop' hPQ'
    have hxy : x.Coprime y := by
      have h1 : (x ^ k).Coprime (y ^ k) := by rw [← hx, ← hy]; exact hcop'
      rwa [Nat.coprime_pow_left_iff hk, Nat.coprime_pow_right_iff hk] at h1
    exact ⟨x, y, hx, by rw [hQ'_eq, hy], hxy, fun h => hP (by rw [hx]; exact dvd_pow h hk.ne')⟩

private theorem no_four_fourth_add_fourth_eq_sq : ∀ Z : ℕ, ∀ X Y : ℕ,
    0 < X → 0 < Y → X.Coprime Y → Odd Y → 4 * X ^ 4 + Y ^ 4 ≠ Z ^ 2 := fun Z =>
  Nat.strong_induction_on Z fun Z ih X Y hX hY hXY hYo heq => by
    have hY1 : Y % 2 = 1 := Nat.odd_iff.mp hYo
    have hY2_odd : Y ^ 2 % 2 = 1 := pow_mod2_of_one hY1
    have hY4_odd : Y ^ 4 % 2 = 1 := pow_mod2_of_one hY1
    have hZ1 : Z % 2 = 1 :=
      Nat.odd_iff.mp (odd_of_pow_odd 2 (by decide) (Nat.odd_iff.mpr (by omega)))
    have hY2_lt : Y ^ 2 < Z := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
      (by have := pow_pos hX 4; linarith [show (Y ^ 2) ^ 2 = Y ^ 4 by ring])
    set P := (Z + Y ^ 2) / 2
    set Q := (Z - Y ^ 2) / 2
    have hP2 : 2 * P = Z + Y ^ 2 := by omega
    have hQ2 : 2 * Q = Z - Y ^ 2 := by omega
    have hPQ_add : P + Q = Z := by omega
    have hPQ_sub : P - Q = Y ^ 2 := by omega
    have hP_pos : 0 < P := by omega
    have hQ_pos : 0 < Q := by omega
    have hPQ_mul : P * Q = X ^ 4 := by
      have hZ : (2 * (P : ℤ)) * (2 * (Q : ℤ)) = 4 * (X : ℤ) ^ 4 := by
        have hPZ : 2 * (P : ℤ) = (Z : ℤ) + (Y : ℤ) ^ 2 := by exact_mod_cast hP2
        have hQZ : 2 * (Q : ℤ) = (Z : ℤ) - (Y : ℤ) ^ 2 := by
          have h2 : 2 * (Q : ℤ) + (Y : ℤ) ^ 2 = (Z : ℤ) := by exact_mod_cast (by omega : 2 * Q + Y ^ 2 = Z)
          linarith
        have heqZ : 4 * (X : ℤ) ^ 4 + (Y : ℤ) ^ 4 = (Z : ℤ) ^ 2 := by exact_mod_cast heq
        rw [hPZ, hQZ]; linear_combination -heqZ
      have h4 : 4 * (P * Q) = 4 * X ^ 4 := by
        exact_mod_cast (by linear_combination hZ : (4 * (P * Q) : ℤ) = 4 * X ^ 4)
      omega
    have hcop_PQ : P.Coprime Q := Nat.coprime_of_dvd fun q hq hqP hqQ => by
      have hqY : q ∣ Y := hq.dvd_of_dvd_pow (by rw [← hPQ_sub]; exact Nat.dvd_sub hqP hqQ)
      have hqX : q ∣ X := hq.dvd_of_dvd_pow (by rw [← hPQ_mul]; exact dvd_mul_of_dvd_left hqP Q)
      have hg := Nat.dvd_gcd hqX hqY; rw [hXY.gcd_eq_one] at hg
      exact hq.ne_one (Nat.eq_one_of_dvd_one hg)
    obtain ⟨c, d, hc, hd⟩ := coprime_mul_eq_pow_both hcop_PQ hPQ_mul
    have hc_pos : 0 < c := pos_of_pow_pos 4 (by decide) (by omega)
    have hd_pos : 0 < d := pos_of_pow_pos 4 (by decide) (by omega)
    have hcd : c.Coprime d := by
      have h1 : (c ^ 4).Coprime (d ^ 4) := by rw [← hc, ← hd]; exact hcop_PQ
      rwa [Nat.coprime_pow_left_iff (by decide : 0 < 4), Nat.coprime_pow_right_iff (by decide : 0 < 4)] at h1
    have hd_lt_c : d < c := (Nat.pow_lt_pow_iff_left (by decide : 4 ≠ 0)).mp (by
      have := pow_pos hY 2; omega)
    have hc_lt_Z : c < Z := by
      have := Nat.le_self_pow (by decide : 4 ≠ 0) c; omega
    have hc4_sub : c ^ 4 = d ^ 4 + Y ^ 2 := by omega
    have hcd_par : c % 2 = 1 ∧ d % 2 = 0 := by
      have hY2_4 := mod4_sq_of_odd hY1
      rcases (by omega : c % 2 = 0 ∨ c % 2 = 1) with hc0 | hc1 <;>
        rcases (by omega : d % 2 = 0 ∨ d % 2 = 1) with hd0 | hd1
      · have := mod4_pow4_of_even hc0; have := mod4_pow4_of_even hd0; omega
      · have := mod4_pow4_of_even hc0; have := mod4_pow4_of_odd hd1; omega
      · exact ⟨hc1, hd0⟩
      · have := mod4_pow4_of_odd hc1; have := mod4_pow4_of_odd hd1; omega
    set d0 := d / 2
    have hd_eq : d = 2 * d0 := by omega
    have hd0_pos : 0 < d0 := by omega
    have hd2_lt : d ^ 2 < c ^ 2 := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mpr hd_lt_c
    have hfac : (c ^ 2 - d ^ 2) * (c ^ 2 + d ^ 2) = Y ^ 2 := by
      have hZ : ((c ^ 2 - d ^ 2 : ℕ) : ℤ) * ((c ^ 2 + d ^ 2 : ℕ) : ℤ) = (Y : ℤ) ^ 2 := by
        rw [Nat.cast_sub hd2_lt.le]; push_cast
        have h1 : (c : ℤ) ^ 4 = (d : ℤ) ^ 4 + (Y : ℤ) ^ 2 := by exact_mod_cast hc4_sub
        linear_combination h1
      exact_mod_cast hZ
    have hc2_odd : c ^ 2 % 2 = 1 := pow_mod2_of_one hcd_par.1
    have hd2_ev : d ^ 2 % 2 = 0 := pow_mod2_of_zero (by decide) hcd_par.2
    have hcop_cd2 : (c ^ 2 - d ^ 2).Coprime (c ^ 2 + d ^ 2) := Nat.coprime_of_dvd fun q hq h1 h2 => by
      have hq_ne2 : q ≠ 2 := by rintro rfl; obtain ⟨k, hk⟩ := h1; omega
      have hq2c : q ∣ 2 * c ^ 2 := by
        rw [show 2 * c ^ 2 = (c ^ 2 - d ^ 2) + (c ^ 2 + d ^ 2) by omega]; exact dvd_add h1 h2
      have hq2d : q ∣ 2 * d ^ 2 := by
        rw [show 2 * d ^ 2 = (c ^ 2 + d ^ 2) - (c ^ 2 - d ^ 2) by omega]; exact Nat.dvd_sub h2 h1
      have hqc : q ∣ c := hq.dvd_of_dvd_pow ((coprime_prime_of_ne hq Nat.prime_two hq_ne2).dvd_of_dvd_mul_left hq2c)
      have hqd : q ∣ d := hq.dvd_of_dvd_pow ((coprime_prime_of_ne hq Nat.prime_two hq_ne2).dvd_of_dvd_mul_left hq2d)
      have hg := Nat.dvd_gcd hqc hqd; rw [hcd.gcd_eq_one] at hg
      exact hq.ne_one (Nat.eq_one_of_dvd_one hg)
    obtain ⟨r, s, hr, hs⟩ := coprime_mul_eq_pow_both hcop_cd2 hfac
    have hr_lt_s : r < s := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp (by
      have := pow_pos hd_pos 2; omega)
    have hro : r % 2 = 1 := Nat.odd_iff.mp (odd_of_pow_odd 2 (by decide) (Nat.odd_iff.mpr (by rw [← hr]; omega)))
    have hso : s % 2 = 1 := Nat.odd_iff.mp (odd_of_pow_odd 2 (by decide) (Nat.odd_iff.mpr (by rw [← hs]; omega)))
    have hrs : r.Coprime s := by
      have h1 : (r ^ 2).Coprime (s ^ 2) := by rw [← hr, ← hs]; exact hcop_cd2
      rwa [Nat.coprime_pow_left_iff (by decide : 0 < 2), Nat.coprime_pow_right_iff (by decide : 0 < 2)] at h1
    set A := (s + r) / 2
    set B := (s - r) / 2
    have hA2 : 2 * A = s + r := by omega
    have hB2 : 2 * B = s - r := by omega
    have hA_pos : 0 < A := by omega
    have hB_pos : 0 < B := by omega
    have hAB_sq : A ^ 2 + B ^ 2 = c ^ 2 := by
      have hZ : (2 * (A : ℤ)) ^ 2 + (2 * (B : ℤ)) ^ 2 = 4 * (c : ℤ) ^ 2 := by
        have hAZ : 2 * (A : ℤ) = (s : ℤ) + (r : ℤ) := by exact_mod_cast hA2
        have hBZ : 2 * (B : ℤ) = (s : ℤ) - (r : ℤ) := by
          have h2 : 2 * (B : ℤ) + (r : ℤ) = (s : ℤ) := by exact_mod_cast (by omega : 2 * B + r = s)
          linarith
        have hsr : (s : ℤ) ^ 2 + (r : ℤ) ^ 2 = 2 * (c : ℤ) ^ 2 := by
          exact_mod_cast (by omega : s ^ 2 + r ^ 2 = 2 * c ^ 2)
        rw [hAZ, hBZ]; linear_combination 2 * hsr
      have h4 : 4 * (A ^ 2 + B ^ 2) = 4 * c ^ 2 := by
        exact_mod_cast (by linear_combination hZ : (4 * (A ^ 2 + B ^ 2) : ℤ) = 4 * c ^ 2)
      omega
    have hAB_mul : A * B = 2 ^ 1 * d0 ^ 2 := by
      have hZ : (2 * (A : ℤ)) * (2 * (B : ℤ)) = 8 * (d0 : ℤ) ^ 2 := by
        have hAZ : 2 * (A : ℤ) = (s : ℤ) + (r : ℤ) := by exact_mod_cast hA2
        have hBZ : 2 * (B : ℤ) = (s : ℤ) - (r : ℤ) := by
          have h2 : 2 * (B : ℤ) + (r : ℤ) = (s : ℤ) := by exact_mod_cast (by omega : 2 * B + r = s)
          linarith
        have hsr : (s : ℤ) ^ 2 - (r : ℤ) ^ 2 = 2 * (d : ℤ) ^ 2 := by
          have h2 : (r : ℤ) ^ 2 + 2 * (d : ℤ) ^ 2 = (s : ℤ) ^ 2 := by
            exact_mod_cast (by omega : r ^ 2 + 2 * d ^ 2 = s ^ 2)
          linarith
        have hdZ : (d : ℤ) = 2 * (d0 : ℤ) := by exact_mod_cast hd_eq
        rw [hAZ, hBZ]; rw [hdZ] at hsr; linear_combination hsr
      have h4 : 4 * (A * B) = 4 * (2 ^ 1 * d0 ^ 2) := by
        exact_mod_cast (by linear_combination hZ : (4 * (A * B) : ℤ) = 4 * (2 ^ 1 * d0 ^ 2))
      omega
    have hcop_AB : A.Coprime B := Nat.coprime_of_dvd fun q hq hqA hqB => by
      have hqs : q ∣ s := by rw [show s = A + B by omega]; exact dvd_add hqA hqB
      have hqr : q ∣ r := by rw [show r = A - B by omega]; exact Nat.dvd_sub hqA hqB
      have hg := Nat.dvd_gcd hqr hqs; rw [hrs.gcd_eq_one] at hg
      exact hq.ne_one (Nat.eq_one_of_dvd_one hg)
    rcases coprime_mul_eq_prime_pow_mul_pow Nat.prime_two (by decide) hcop_AB hAB_mul with
      ⟨Y', X', hA_eq, hB_eq, hYX, hY'2⟩ | ⟨X', Y', hA_eq, hB_eq, hXY', hY'2⟩
    · rw [pow_one] at hB_eq
      have hX'p : 0 < X' := pos_of_pow_pos 2 (by decide) (by omega)
      have hY'p : 0 < Y' := pos_of_pow_pos 2 (by decide) (by omega)
      have h4eq : 4 * X' ^ 4 + Y' ^ 4 = c ^ 2 := by
        rw [hA_eq, hB_eq] at hAB_sq
        linarith [show (2 * X' ^ 2) ^ 2 = 4 * X' ^ 4 by ring, show (Y' ^ 2) ^ 2 = Y' ^ 4 by ring]
      exact ih c hc_lt_Z X' Y' hX'p hY'p hYX.symm (Nat.odd_iff.mpr (by omega)) h4eq
    · rw [pow_one] at hA_eq
      have hX'p : 0 < X' := pos_of_pow_pos 2 (by decide) (by omega)
      have hY'p : 0 < Y' := pos_of_pow_pos 2 (by decide) (by omega)
      have h4eq : 4 * X' ^ 4 + Y' ^ 4 = c ^ 2 := by
        rw [hA_eq, hB_eq] at hAB_sq
        linarith [show (2 * X' ^ 2) ^ 2 = 4 * X' ^ 4 by ring, show (Y' ^ 2) ^ 2 = Y' ^ 4 by ring]
      exact ih c hc_lt_Z X' Y' hX'p hY'p hXY' (Nat.odd_iff.mpr (by omega)) h4eq

private theorem no_sq_sub_and_add_sq {M N B C : ℕ} (hN : 0 < N) (hNM : N < M)
    (hMN : M.Coprime N) (hNe : N % 2 = 0)
    (hBo : Odd B) (hCo : Odd C) (hsub : M ^ 2 - N ^ 2 = B ^ 2) (hadd : M ^ 2 + N ^ 2 = C ^ 2) :
    False := by
  have hB1 : B % 2 = 1 := Nat.odd_iff.mp hBo
  have hC1 : C % 2 = 1 := Nat.odd_iff.mp hCo
  have hNM2 : N ^ 2 < M ^ 2 := Nat.pow_lt_pow_left hNM (by decide)
  have hB_lt_C : B < C := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp (by
    have := pow_pos hN 2; omega)
  have hBC : B.Coprime C := Nat.coprime_of_dvd fun q hq hqB hqC => by
    have hq_ne2 : q ≠ 2 := by rintro rfl; obtain ⟨k, hk⟩ := hqB; omega
    have hq2M : q ∣ 2 * M ^ 2 := by
      rw [show 2 * M ^ 2 = B ^ 2 + C ^ 2 by omega]
      exact dvd_add (dvd_pow hqB (by decide)) (dvd_pow hqC (by decide))
    have hq2N : q ∣ 2 * N ^ 2 := by
      rw [show 2 * N ^ 2 = C ^ 2 - B ^ 2 by omega]
      exact Nat.dvd_sub (dvd_pow hqC (by decide)) (dvd_pow hqB (by decide))
    have hqM : q ∣ M := hq.dvd_of_dvd_pow ((coprime_prime_of_ne hq Nat.prime_two hq_ne2).dvd_of_dvd_mul_left hq2M)
    have hqN : q ∣ N := hq.dvd_of_dvd_pow ((coprime_prime_of_ne hq Nat.prime_two hq_ne2).dvd_of_dvd_mul_left hq2N)
    have hg := Nat.dvd_gcd hqM hqN; rw [hMN.gcd_eq_one] at hg
    exact hq.ne_one (Nat.eq_one_of_dvd_one hg)
  set n0 := N / 2
  have hN_eq : N = 2 * n0 := by omega
  have hn0_pos : 0 < n0 := by omega
  set A := (C + B) / 2
  set D := (C - B) / 2
  have hA2 : 2 * A = C + B := by omega
  have hD2 : 2 * D = C - B := by omega
  have hA_pos : 0 < A := by omega
  have hD_pos : 0 < D := by omega
  have hAD_sq : A ^ 2 + D ^ 2 = M ^ 2 := by
    have hZ : (2 * (A : ℤ)) ^ 2 + (2 * (D : ℤ)) ^ 2 = 4 * (M : ℤ) ^ 2 := by
      have hAZ : 2 * (A : ℤ) = (C : ℤ) + (B : ℤ) := by exact_mod_cast hA2
      have hDZ : 2 * (D : ℤ) = (C : ℤ) - (B : ℤ) := by
        have h2 : 2 * (D : ℤ) + (B : ℤ) = (C : ℤ) := by exact_mod_cast (by omega : 2 * D + B = C)
        linarith
      have hBC2 : (C : ℤ) ^ 2 + (B : ℤ) ^ 2 = 2 * (M : ℤ) ^ 2 := by
        exact_mod_cast (by omega : C ^ 2 + B ^ 2 = 2 * M ^ 2)
      rw [hAZ, hDZ]; linear_combination 2 * hBC2
    have h4 : 4 * (A ^ 2 + D ^ 2) = 4 * M ^ 2 := by
      exact_mod_cast (by linear_combination hZ : (4 * (A ^ 2 + D ^ 2) : ℤ) = 4 * M ^ 2)
    omega
  have hAD_mul : A * D = 2 ^ 1 * n0 ^ 2 := by
    have hZ : (2 * (A : ℤ)) * (2 * (D : ℤ)) = 8 * (n0 : ℤ) ^ 2 := by
      have hAZ : 2 * (A : ℤ) = (C : ℤ) + (B : ℤ) := by exact_mod_cast hA2
      have hDZ : 2 * (D : ℤ) = (C : ℤ) - (B : ℤ) := by
        have h2 : 2 * (D : ℤ) + (B : ℤ) = (C : ℤ) := by exact_mod_cast (by omega : 2 * D + B = C)
        linarith
      have hBC2 : (C : ℤ) ^ 2 - (B : ℤ) ^ 2 = 2 * (N : ℤ) ^ 2 := by
        have h2 : (B : ℤ) ^ 2 + 2 * (N : ℤ) ^ 2 = (C : ℤ) ^ 2 := by
          exact_mod_cast (by omega : B ^ 2 + 2 * N ^ 2 = C ^ 2)
        linarith
      have hNZ : (N : ℤ) = 2 * (n0 : ℤ) := by exact_mod_cast hN_eq
      rw [hAZ, hDZ]; rw [hNZ] at hBC2; linear_combination hBC2
    have h4 : 4 * (A * D) = 4 * (2 ^ 1 * n0 ^ 2) := by
      exact_mod_cast (by linear_combination hZ : (4 * (A * D) : ℤ) = 4 * (2 ^ 1 * n0 ^ 2))
    omega
  have hcop_AD : A.Coprime D := Nat.coprime_of_dvd fun q hq hqA hqD => by
    have hqC : q ∣ C := by rw [show C = A + D by omega]; exact dvd_add hqA hqD
    have hqB : q ∣ B := by rw [show B = A - D by omega]; exact Nat.dvd_sub hqA hqD
    have hg := Nat.dvd_gcd hqB hqC; rw [hBC.gcd_eq_one] at hg
    exact hq.ne_one (Nat.eq_one_of_dvd_one hg)
  rcases coprime_mul_eq_prime_pow_mul_pow Nat.prime_two (by decide) hcop_AD hAD_mul with
    ⟨Y, X, hA_eq, hD_eq, hYX, hY2⟩ | ⟨X, Y, hA_eq, hD_eq, hXY, hY2⟩
  · rw [pow_one] at hD_eq
    have hXp : 0 < X := pos_of_pow_pos 2 (by decide) (by omega)
    have hYp : 0 < Y := pos_of_pow_pos 2 (by decide) (by omega)
    have h4eq : 4 * X ^ 4 + Y ^ 4 = M ^ 2 := by
      rw [hA_eq, hD_eq] at hAD_sq
      linarith [show (2 * X ^ 2) ^ 2 = 4 * X ^ 4 by ring, show (Y ^ 2) ^ 2 = Y ^ 4 by ring]
    exact no_four_fourth_add_fourth_eq_sq M X Y hXp hYp hYX.symm (Nat.odd_iff.mpr (by omega)) h4eq
  · rw [pow_one] at hA_eq
    have hXp : 0 < X := pos_of_pow_pos 2 (by decide) (by omega)
    have hYp : 0 < Y := pos_of_pow_pos 2 (by decide) (by omega)
    have h4eq : 4 * X ^ 4 + Y ^ 4 = M ^ 2 := by
      rw [hA_eq, hD_eq] at hAD_sq
      linarith [show (2 * X ^ 2) ^ 2 = 4 * X ^ 4 by ring, show (Y ^ 2) ^ 2 = Y ^ 4 by ring]
    exact no_four_fourth_add_fourth_eq_sq M X Y hXp hYp hXY (Nat.odd_iff.mpr (by omega)) h4eq

private theorem z1_norm_pow (w : GaussianInt) : ∀ n : ℕ, (w ^ n).norm = w.norm ^ n := by
  intro n
  induction n with
  | zero => rw [pow_zero, pow_zero, Zsqrtd.norm_one]
  | succ k ih => rw [pow_succ, pow_succ, Zsqrtd.norm_mul, ih]

private theorem z1_odd_pow_dvd (X Y : ℤ) : ∀ k : ℕ,
    X ∣ ((⟨X, Y⟩ : Zsqrtd (-1)) ^ (2 * k + 1)).re ∧
    Y ∣ ((⟨X, Y⟩ : Zsqrtd (-1)) ^ (2 * k + 1)).im := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨⟨rx, hrx⟩, ⟨ry, hry⟩⟩ := ih
    set R : ℤ := ((⟨X, Y⟩ : Zsqrtd (-1)) ^ (2 * k + 1)).re
    set I : ℤ := ((⟨X, Y⟩ : Zsqrtd (-1)) ^ (2 * k + 1)).im
    have hpow : (⟨X, Y⟩ : Zsqrtd (-1)) ^ (2 * (k + 1) + 1) =
        (⟨X, Y⟩ : Zsqrtd (-1)) ^ (2 * k + 1) * ((⟨X, Y⟩ : Zsqrtd (-1)) * ⟨X, Y⟩) := by
      rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, pow_add, sq]
    rw [hpow]
    constructor
    · refine ⟨rx * (X ^ 2 - Y ^ 2) - 2 * I * Y, ?_⟩
      simp only [Zsqrtd.re_mul, Zsqrtd.im_mul]
      dsimp only [R, I] at hrx ⊢
      linear_combination (X ^ 2 - Y ^ 2) * hrx
    · refine ⟨2 * R * X + ry * (X ^ 2 - Y ^ 2), ?_⟩
      simp only [Zsqrtd.re_mul, Zsqrtd.im_mul]
      dsimp only [R, I] at hry ⊢
      linear_combination (X ^ 2 - Y ^ 2) * hry

private theorem gaussian_unit_cases {u : GaussianInt} (hu : IsUnit u) :
    u = 1 ∨ u = -1 ∨ u = ⟨0, 1⟩ ∨ u = ⟨0, -1⟩ := by
  have h1 : u.norm = 1 := (Zsqrtd.norm_eq_one_iff' (by decide : (-1 : ℤ) ≤ 0) u).mpr hu
  have hsq : u.re ^ 2 + u.im ^ 2 = 1 := by rw [Zsqrtd.norm_def] at h1; linarith
  have hre : u.re = -1 ∨ u.re = 0 ∨ u.re = 1 := by
    by_contra h
    have hge : u.re ≤ -2 ∨ 2 ≤ u.re := by omega
    rcases hge with h' | h' <;> nlinarith [sq_nonneg u.im]
  have him : u.im = -1 ∨ u.im = 0 ∨ u.im = 1 := by
    by_contra h
    have hge : u.im ≤ -2 ∨ 2 ≤ u.im := by omega
    rcases hge with h' | h' <;> nlinarith [sq_nonneg u.re]
  rcases hre with hr | hr | hr <;> rcases him with hi | hi | hi
  · rw [hr, hi] at hsq; norm_num at hsq
  · right; left; apply Zsqrtd.ext
    · simp only [Zsqrtd.re_neg, Zsqrtd.re_one, hr]
    · simp only [Zsqrtd.im_neg, Zsqrtd.im_one, hi]; ring
  · rw [hr, hi] at hsq; norm_num at hsq
  · right; right; right; apply Zsqrtd.ext <;> simp only [hr, hi]
  · rw [hr, hi] at hsq; norm_num at hsq
  · right; right; left; apply Zsqrtd.ext <;> simp only [hr, hi]
  · rw [hr, hi] at hsq; norm_num at hsq
  · left; apply Zsqrtd.ext
    · simp only [Zsqrtd.re_one, hr]
    · simp only [Zsqrtd.im_one, hi]
  · rw [hr, hi] at hsq; norm_num at hsq

private theorem gaussian_unit_pow4 {u : GaussianInt}
    (hu : u = 1 ∨ u = -1 ∨ u = ⟨0, 1⟩ ∨ u = ⟨0, -1⟩) : u ^ 4 = 1 := by
  have h4 : u ^ 4 = (u * u) * (u * u) := by ring
  rw [h4]
  rcases hu with rfl | rfl | rfl | rfl
  · ring
  · ring
  · apply Zsqrtd.ext
    · simp only [Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_one]; ring
    · simp only [Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.im_one]; ring
  · apply Zsqrtd.ext
    · simp only [Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_one]; ring
    · simp only [Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.im_one]; ring

private theorem gaussian_pow_descent {M N p l : ℕ} (hp_prime : p.Prime) (hp : Odd p) (hl : 0 < l)
    (hcop : M.Coprime N) (heq : M ^ 2 + N ^ 2 = p ^ l) :
    ∃ (e : Zsqrtd (-1)) (x y : ℤ),
      (e = 1 ∨ e = -1 ∨ e = ⟨0, 1⟩ ∨ e = ⟨0, -1⟩) ∧
      IsCoprime x y ∧ x ^ 2 + y ^ 2 = (p : ℤ) ∧
      e * (⟨x, y⟩ : Zsqrtd (-1)) ^ l = ⟨(M : ℤ), (N : ℤ)⟩ := by
  let z : GaussianInt := ⟨(M : ℤ), (N : ℤ)⟩
  have hnorm : z.norm = (p : ℤ) ^ l := by
    rw [Zsqrtd.norm_def]; dsimp only [z]
    have hZ : (M : ℤ) ^ 2 + (N : ℤ) ^ 2 = (p : ℤ) ^ l := by exact_mod_cast heq
    linarith
  have hprod : z * star z = (p : GaussianInt) ^ l := by
    rw [← Zsqrtd.norm_eq_mul_conj, hnorm, Int.cast_pow, Int.cast_natCast]
  have hcop_z : IsCoprime z (star z) := by
    have h2m : z + star z = ((2 * (M : ℤ) : ℤ) : GaussianInt) := by
      apply Zsqrtd.ext
      · simp only [Zsqrtd.re_add, Zsqrtd.re_star, Zsqrtd.re_intCast, z]; ring
      · simp only [Zsqrtd.im_add, Zsqrtd.im_star, Zsqrtd.im_intCast, z]; ring
    have h2n : (z - star z) * (⟨0, -1⟩ : GaussianInt) = ((2 * (N : ℤ) : ℤ) : GaussianInt) := by
      apply Zsqrtd.ext
      · simp only [Zsqrtd.re_mul, Zsqrtd.re_sub, Zsqrtd.im_sub, Zsqrtd.re_star, Zsqrtd.im_star,
          Zsqrtd.re_intCast, z]; ring
      · simp only [Zsqrtd.im_mul, Zsqrtd.re_sub, Zsqrtd.im_sub, Zsqrtd.re_star, Zsqrtd.im_star,
          Zsqrtd.im_intCast, z]; ring
    obtain ⟨a1, a2, ha⟩ := Nat.isCoprime_iff_coprime.mpr hcop
    have h2_lin : ((a1 : GaussianInt) + (a2 : GaussianInt) * ⟨0, -1⟩) * z +
        ((a1 : GaussianInt) - (a2 : GaussianInt) * ⟨0, -1⟩) * star z = (2 : GaussianInt) := by
      have h1 : (a1 : GaussianInt) * ((2 * (M : ℤ) : ℤ) : GaussianInt) +
          (a2 : GaussianInt) * ((2 * (N : ℤ) : ℤ) : GaussianInt) = (2 : GaussianInt) := by
        have hZ : a1 * (2 * (M : ℤ)) + a2 * (2 * (N : ℤ)) = 2 := by linear_combination 2 * ha
        simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat] using
          congrArg (Int.cast (R := GaussianInt)) hZ
      rw [← h2m, ← h2n] at h1
      linear_combination h1
    have hcop2p : IsCoprime (2 : ℤ) ((p : ℤ) ^ l) := by
      have h1 := Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_two_left.mpr hp).pow_right l)
      simpa only [Nat.cast_ofNat, Nat.cast_pow] using h1
    obtain ⟨c1, c2, hc⟩ := hcop2p
    have hcG : (c1 : GaussianInt) * (2 : GaussianInt) +
        (c2 : GaussianInt) * (p : GaussianInt) ^ l = 1 := by
      simpa only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_ofNat,
        Int.cast_one] using congrArg (Int.cast (R := GaussianInt)) hc
    rw [← h2_lin, ← hprod] at hcG
    exact ⟨(c1 : GaussianInt) * ((a1 : GaussianInt) + (a2 : GaussianInt) * ⟨0, -1⟩) +
      (c2 : GaussianInt) * star z,
      (c1 : GaussianInt) * ((a1 : GaussianInt) - (a2 : GaussianInt) * ⟨0, -1⟩), by
        linear_combination hcG⟩
  let _ := IsBezout.toGCDDomain GaussianInt
  obtain ⟨w, u, hu⟩ := exists_associated_pow_of_mul_eq_pow
    (gcd_isUnit_iff_isRelPrime.mpr hcop_z.isRelPrime) hprod
  have hue := gaussian_unit_cases u.isUnit
  have huN : (u : GaussianInt).norm = 1 :=
    (Zsqrtd.norm_eq_one_iff' (by decide : (-1 : ℤ) ≤ 0) (u : GaussianInt)).mpr u.isUnit
  have hwN : w.norm = (p : ℤ) := by
    have h1 := congrArg Zsqrtd.norm hu
    rw [Zsqrtd.norm_mul, z1_norm_pow, huN, mul_one, hnorm] at h1
    have hnat : w.norm.natAbs ^ l = p ^ l := by
      have h2 := congrArg Int.natAbs h1
      simpa only [Int.natAbs_pow, Int.natAbs_natCast] using h2
    have habs : w.norm.natAbs = p := (Nat.pow_left_inj hl.ne').mp hnat
    have hnn := Zsqrtd.norm_nonneg (by decide : (-1 : ℤ) ≤ 0) w
    omega
  have hsq : w.re ^ 2 + w.im ^ 2 = (p : ℤ) := by
    rw [Zsqrtd.norm_def] at hwN; linarith
  have hcop_w : IsCoprime w.re w.im := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hne
    have hqr : (q : ℤ) ∣ w.re := dvd_trans (Int.ofNat_dvd.mpr hqd) (Int.gcd_dvd_left _ _)
    have hqi : (q : ℤ) ∣ w.im := dvd_trans (Int.ofNat_dvd.mpr hqd) (Int.gcd_dvd_right _ _)
    obtain ⟨kr, hkr⟩ := hqr
    obtain ⟨ki, hki⟩ := hqi
    have hqp : (q : ℤ) ^ 2 ∣ (p : ℤ) := ⟨kr ^ 2 + ki ^ 2, by rw [← hsq, hkr, hki]; ring⟩
    have hq2p : q ^ 2 ∣ p := Int.natCast_dvd_natCast.mp (by simpa only [Nat.cast_pow] using hqp)
    have hq_eq_p : q = p :=
      (Nat.prime_dvd_prime_iff_eq hq hp_prime).mp (dvd_trans (dvd_pow_self q (by decide : 2 ≠ 0)) hq2p)
    rw [hq_eq_p] at hq2p
    have hle : p ^ 2 ≤ p := Nat.le_of_dvd hp_prime.pos hq2p
    have hp2 := hp_prime.two_le
    nlinarith
  have hw_eq : (⟨w.re, w.im⟩ : Zsqrtd (-1)) = w := by apply Zsqrtd.ext <;> rfl
  exact ⟨(u : GaussianInt), w.re, w.im, hue, hcop_w, hsq, by rw [hw_eq, mul_comm]; exact hu⟩

private theorem gaussian_odd_pow_descent {M N p l : ℕ} (hp_prime : p.Prime) (hp : Odd p)
    (hl_odd : Odd l) (hcop : M.Coprime N) (heq : M ^ 2 + N ^ 2 = p ^ l) :
    ∃ x y : ℤ, IsCoprime x y ∧ x ^ 2 + y ^ 2 = (p : ℤ) ∧
      x ∣ (M : ℤ) ∧ y ∣ (N : ℤ) ∧
      (⟨x, y⟩ : Zsqrtd (-1)) ^ l = ⟨(M : ℤ), (N : ℤ)⟩ := by
  have hl_pos : 0 < l := hl_odd.pos
  obtain ⟨e, x0, y0, he, _, hsq0, heq0⟩ := gaussian_pow_descent hp_prime hp hl_pos hcop heq
  have he4 := gaussian_unit_pow4 he
  have he_abs : ∃ e0 : GaussianInt, e0.norm = 1 ∧ e0 ^ l = e := by
    have heN : e.norm = 1 := by
      rcases he with rfl | rfl | rfl | rfl <;>
        (rw [Zsqrtd.norm_def]; simp)
    have hl4 : l % 4 = 1 ∨ l % 4 = 3 := by obtain ⟨k, rfl⟩ := hl_odd; omega
    rcases hl4 with h1 | h3
    · refine ⟨e, heN, ?_⟩
      have hl_eq : l = 4 * (l / 4) + 1 := by omega
      rw [hl_eq, pow_add, pow_mul, he4, one_pow, one_mul, pow_one]
    · refine ⟨e ^ 3, by rw [z1_norm_pow, heN, one_pow], ?_⟩
      have h3l : 3 * l = 4 * (3 * (l / 4) + 2) + 1 := by omega
      rw [← pow_mul, h3l, pow_add, pow_mul, he4, one_pow, one_mul, pow_one]
  obtain ⟨e0, he0N, he0_pow⟩ := he_abs
  set w : GaussianInt := e0 * ⟨x0, y0⟩
  have hw_pow : w ^ l = ⟨(M : ℤ), (N : ℤ)⟩ := by
    dsimp only [w]; rw [mul_pow, he0_pow]; exact heq0
  have hsq : w.re ^ 2 + w.im ^ 2 = (p : ℤ) := by
    have h1 : w.norm = (p : ℤ) := by
      dsimp only [w]; rw [Zsqrtd.norm_mul, he0N, one_mul, Zsqrtd.norm_def]; linarith
    rw [Zsqrtd.norm_def] at h1; linarith
  have hcop_w : IsCoprime w.re w.im := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hne
    have hqr : (q : ℤ) ∣ w.re := dvd_trans (Int.ofNat_dvd.mpr hqd) (Int.gcd_dvd_left _ _)
    have hqi : (q : ℤ) ∣ w.im := dvd_trans (Int.ofNat_dvd.mpr hqd) (Int.gcd_dvd_right _ _)
    obtain ⟨kr, hkr⟩ := hqr
    obtain ⟨ki, hki⟩ := hqi
    have hqp : (q : ℤ) ^ 2 ∣ (p : ℤ) := ⟨kr ^ 2 + ki ^ 2, by rw [← hsq, hkr, hki]; ring⟩
    have hq2p : q ^ 2 ∣ p := Int.natCast_dvd_natCast.mp (by simpa only [Nat.cast_pow] using hqp)
    have hq_eq_p : q = p :=
      (Nat.prime_dvd_prime_iff_eq hq hp_prime).mp (dvd_trans (dvd_pow_self q (by decide : 2 ≠ 0)) hq2p)
    rw [hq_eq_p] at hq2p
    have hle : p ^ 2 ≤ p := Nat.le_of_dvd hp_prime.pos hq2p
    have hp2 := hp_prime.two_le
    nlinarith
  have hw_eq : (⟨w.re, w.im⟩ : Zsqrtd (-1)) = w := by apply Zsqrtd.ext <;> rfl
  have hdvd := z1_odd_pow_dvd w.re w.im (l / 2)
  have hl_eq : 2 * (l / 2) + 1 = l := by obtain ⟨k, rfl⟩ := hl_odd; omega
  rw [hl_eq, hw_eq, hw_pow] at hdvd
  exact ⟨w.re, w.im, hcop_w, hsq, hdvd.1, hdvd.2, by rw [hw_eq]; exact hw_pow⟩

end Helpers

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R2_H1_R1_H2_R1.H3 := by
  intro h1 h2 a b i j p l m n ha hb hi hj hl hab ha_ev hb_odd hna hnb hp2 hp_prime hp4 hij
    hn_pos hnm hmn_gcd hmn_par hbj hai hpl
  set M : ℕ := m.toNat
  set N : ℕ := n.toNat
  have hM_eq : (M : ℤ) = m := Int.toNat_of_nonneg (by omega)
  have hN_eq : (N : ℤ) = n := Int.toNat_of_nonneg (by omega)
  have hN_pos : 0 < N := by omega
  have hNM : N < M := by omega
  have hMN_cop : M.Coprime N := by
    change Nat.gcd M N = 1
    have h1 : M = m.natAbs := by omega
    have h2 : N = n.natAbs := by omega
    rw [h1, h2]; exact hmn_gcd
  have hMN_par : (M % 2 = 0 ∧ N % 2 = 1) ∨ (M % 2 = 1 ∧ N % 2 = 0) := by omega
  have hbjN : M ^ 2 - N ^ 2 = b ^ j := by
    have hZ : (M : ℤ) ^ 2 - (N : ℤ) ^ 2 = (b : ℤ) ^ j := by rw [hM_eq, hN_eq]; exact hbj.symm
    have hle : N ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left hNM.le 2
    have h2 : ((M ^ 2 - N ^ 2 : ℕ) : ℤ) = ((b ^ j : ℕ) : ℤ) := by
      rw [Nat.cast_sub hle]; push_cast; exact hZ
    exact_mod_cast h2
  have haiN : 2 * M * N = a ^ i := by
    have hZ : 2 * (M : ℤ) * (N : ℤ) = (a : ℤ) ^ i := by rw [hM_eq, hN_eq]; exact hai.symm
    exact_mod_cast hZ
  have hplN : M ^ 2 + N ^ 2 = p ^ l := by
    have hZ : (M : ℤ) ^ 2 + (N : ℤ) ^ 2 = (p : ℤ) ^ l := by rw [hM_eq, hN_eq]; exact hpl.symm
    exact_mod_cast hZ
  have hsub_mul : (M - N) * (M + N) = b ^ j := by
    have hZ : ((M - N : ℕ) : ℤ) * ((M + N : ℕ) : ℤ) = (b : ℤ) ^ j := by
      rw [Nat.cast_sub hNM.le]; push_cast; rw [hM_eq, hN_eq]; linear_combination -hbj
    exact_mod_cast hZ
  have hsub_odd : (M - N) % 2 = 1 := by rcases hMN_par with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  have hadd_odd : (M + N) % 2 = 1 := by rcases hMN_par with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  have hcop_rs_pre : (M - N).Coprime (M + N) := Nat.coprime_of_dvd fun q hq hq1 hq2 => by
    have hq_ne2 : q ≠ 2 := by rintro rfl; obtain ⟨t, ht⟩ := hq1; omega
    have hq2M : q ∣ 2 * M := by rw [show 2 * M = (M - N) + (M + N) by omega]; exact dvd_add hq1 hq2
    have hq2N : q ∣ 2 * N := by rw [show 2 * N = (M + N) - (M - N) by omega]; exact Nat.dvd_sub hq2 hq1
    have hqM : q ∣ M := (coprime_prime_of_ne hq Nat.prime_two hq_ne2).dvd_of_dvd_mul_left hq2M
    have hqN : q ∣ N := (coprime_prime_of_ne hq Nat.prime_two hq_ne2).dvd_of_dvd_mul_left hq2N
    have hg := Nat.dvd_gcd hqM hqN; rw [hMN_cop.gcd_eq_one] at hg
    exact hq.ne_one (Nat.eq_one_of_dvd_one hg)
  obtain ⟨r, s, hr_eq, hs_eq⟩ := coprime_mul_eq_pow_both hcop_rs_pre hsub_mul
  have hr_pos : 0 < r := pos_of_pow_pos j (by omega) (by omega)
  have hs_pos : 0 < s := pos_of_pow_pos j (by omega) (by omega)
  have hrs_lt : r < s := (Nat.pow_lt_pow_iff_left (by omega : j ≠ 0)).mp (by omega)
  have hro : Odd r := odd_of_pow_odd j (by omega) (Nat.odd_iff.mpr (by rw [← hr_eq]; exact hsub_odd))
  have hso : Odd s := odd_of_pow_odd j (by omega) (Nat.odd_iff.mpr (by rw [← hs_eq]; exact hadd_odd))
  have hrs_cop : r.Coprime s := by
    have h1 : (r ^ j).Coprime (s ^ j) := by rw [← hr_eq, ← hs_eq]; exact hcop_rs_pre
    rwa [Nat.coprime_pow_left_iff (by omega : 0 < j), Nat.coprime_pow_right_iff (by omega : 0 < j)] at h1
  have hrs_mul : r * s = b := (Nat.pow_left_inj (by omega : j ≠ 0)).mp (by
    rw [mul_pow, ← hr_eq, ← hs_eq, hsub_mul])
  have h2pl : 2 * p ^ l = s ^ (2 * j) + r ^ (2 * j) := by
    have hZ : 2 * (p : ℤ) ^ l = (s : ℤ) ^ (2 * j) + (r : ℤ) ^ (2 * j) := by
      have h1 : (M : ℤ) - (N : ℤ) = (r : ℤ) ^ j := by
        have := congrArg (fun x : ℕ => (x : ℤ)) hr_eq
        rw [Nat.cast_sub hNM.le, Nat.cast_pow] at this; exact this
      have h2 : (M : ℤ) + (N : ℤ) = (s : ℤ) ^ j := by exact_mod_cast hs_eq
      have h3 : (M : ℤ) ^ 2 + (N : ℤ) ^ 2 = (p : ℤ) ^ l := by exact_mod_cast hplN
      have hs2 : (s : ℤ) ^ (2 * j) = ((s : ℤ) ^ j) ^ 2 := by rw [mul_comm, pow_mul]
      have hr2 : (r : ℤ) ^ (2 * j) = ((r : ℤ) ^ j) ^ 2 := by rw [mul_comm, pow_mul]
      rw [hs2, hr2]
      linear_combination -2 * h3 + ((M : ℤ) + (N : ℤ) + (s : ℤ) ^ j) * h2 +
        ((M : ℤ) - (N : ℤ) + (r : ℤ) ^ j) * h1
    exact_mod_cast hZ
  have h_even_j_par : Even j → Odd M ∧ Even N := by
    rintro ⟨j0, hj0⟩
    rcases hMN_par with ⟨hMe, hNo⟩ | ⟨hMo, hNe⟩
    · exfalso
      have hM4 := mod4_sq_of_even hMe
      have hN4 := mod4_sq_of_odd hNo
      have hbj4 : b ^ j % 4 = 1 := by
        rw [show j = j0 * 2 by omega, pow_mul]
        exact mod4_sq_of_odd (Nat.odd_iff.mp (hb_odd.pow))
      have hle : N ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left hNM.le 2
      omega
    · exact ⟨Nat.odd_iff.mpr hMo, even_iff_two_dvd.mpr ⟨N / 2, by omega⟩⟩
  have huv_ex : ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ 2 * u * v = a ∧
      ((Even M ∧ Odd N ∧ Odd v ∧ (2 * u).Coprime v ∧ M = 2 ^ (i - 1) * u ^ i ∧ N = v ^ i) ∨
       (Odd M ∧ Even N ∧ Odd u ∧ u.Coprime (2 * v) ∧ M = u ^ i ∧ N = 2 ^ (i - 1) * v ^ i)) := by
    rcases hMN_par with ⟨hMe, hNo⟩ | ⟨hMo, hNe⟩
    · have hcop2MN : (2 * M).Coprime N :=
        (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hNo)).mul_left hMN_cop
      obtain ⟨U, V, hU_eq, hV_eq⟩ := coprime_mul_eq_pow_both hcop2MN haiN
      have hU_pos : 0 < U := pos_of_pow_pos i (by omega) (by omega)
      have hV_pos : 0 < V := pos_of_pow_pos i (by omega) (by omega)
      have hUV_mul : U * V = a := (Nat.pow_left_inj (by omega : i ≠ 0)).mp (by
        rw [mul_pow, ← hU_eq, ← hV_eq, haiN])
      have hUV_cop : U.Coprime V := by
        have h1 : (U ^ i).Coprime (V ^ i) := by rw [← hU_eq, ← hV_eq]; exact hcop2MN
        rwa [Nat.coprime_pow_left_iff (by omega : 0 < i), Nat.coprime_pow_right_iff (by omega : 0 < i)] at h1
      have hVo : Odd V := odd_of_pow_odd i (by omega) (Nat.odd_iff.mpr (by rw [← hV_eq]; exact hNo))
      have hUe : U % 2 = 0 := by
        by_contra h1
        have := pow_mod2_of_one (k := i) (by omega : U % 2 = 1)
        omega
      set u := U / 2
      have hU_2u : U = 2 * u := by omega
      have hM_eq' : M = 2 ^ (i - 1) * u ^ i := by
        have h1 : 2 * M = 2 * (2 ^ (i - 1) * u ^ i) := by
          rw [hU_eq, hU_2u, mul_pow, ← mul_assoc, ← pow_succ', show i - 1 + 1 = i by omega]
        omega
      exact ⟨u, V, by omega, hV_pos, by rw [← hU_2u]; exact hUV_mul,
        Or.inl ⟨even_iff_two_dvd.mpr ⟨M / 2, by omega⟩, Nat.odd_iff.mpr hNo, hVo,
          hU_2u ▸ hUV_cop, hM_eq', hV_eq⟩⟩
    · have hcopM2N : M.Coprime (2 * N) :=
        (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hMo)).mul_right hMN_cop
      have hmul' : M * (2 * N) = a ^ i := by rw [← haiN]; ring
      obtain ⟨U, V, hU_eq, hV_eq⟩ := coprime_mul_eq_pow_both hcopM2N hmul'
      have hU_pos : 0 < U := pos_of_pow_pos i (by omega) (by omega)
      have hV_pos : 0 < V := pos_of_pow_pos i (by omega) (by omega)
      have hUV_mul : U * V = a := (Nat.pow_left_inj (by omega : i ≠ 0)).mp (by
        rw [mul_pow, ← hU_eq, ← hV_eq, hmul'])
      have hUV_cop : U.Coprime V := by
        have h1 : (U ^ i).Coprime (V ^ i) := by rw [← hU_eq, ← hV_eq]; exact hcopM2N
        rwa [Nat.coprime_pow_left_iff (by omega : 0 < i), Nat.coprime_pow_right_iff (by omega : 0 < i)] at h1
      have hUo : Odd U := odd_of_pow_odd i (by omega) (Nat.odd_iff.mpr (by rw [← hU_eq]; exact hMo))
      have hVe : V % 2 = 0 := by
        by_contra h1
        have := pow_mod2_of_one (k := i) (by omega : V % 2 = 1)
        omega
      set v := V / 2
      have hV_2v : V = 2 * v := by omega
      have hN_eq' : N = 2 ^ (i - 1) * v ^ i := by
        have h1 : 2 * N = 2 * (2 ^ (i - 1) * v ^ i) := by
          rw [hV_eq, hV_2v, mul_pow, ← mul_assoc, ← pow_succ', show i - 1 + 1 = i by omega]
        omega
      exact ⟨U, v, hU_pos, by omega, by rw [show 2 * U * v = U * (2 * v) by ring, ← hV_2v]; exact hUV_mul,
        Or.inr ⟨Nat.odd_iff.mpr hMo, even_iff_two_dvd.mpr ⟨N / 2, by omega⟩, hUo,
          hV_2v ▸ hUV_cop, hU_eq, hN_eq'⟩⟩
  obtain ⟨u, v, hu_pos, hv_pos, huv_mul, huv_cases⟩ := huv_ex
  have hp_odd : Odd p := hp_prime.odd_of_ne_two (by omega)
  rcases Nat.even_or_odd l with hl_ev | hl_odd
  · obtain ⟨k, hk_eq⟩ := hl_ev
    have hk_eq' : l = 2 * k := by omega
    have hk_pos : 1 ≤ k := by omega
    have hi_odd : Odd i := by
      by_contra hi_not
      obtain ⟨i0, hi0⟩ := Nat.not_odd_iff_even.mp hi_not
      have hi_eq : i = 2 * i0 := by omega
      rcases huv_cases with ⟨_, _, hVo, _, hM_u, hN_v⟩ | ⟨_, _, hUo, _, hM_u, hN_v⟩
      · set X := 2 ^ (i0 - 1) * u ^ i0
        set Y := v ^ i0
        have hM_2X : M = 2 * X ^ 2 := by
          dsimp only [X]
          rw [hM_u, mul_pow, ← pow_mul, ← pow_mul, ← mul_assoc, ← pow_succ',
            show (i0 - 1) * 2 + 1 = i - 1 by omega, show i0 * 2 = i by omega]
        have hN_Y : N = Y ^ 2 := by
          dsimp only [Y]; rw [hN_v, ← pow_mul, show i0 * 2 = i by omega]
        have hXY_cop : X.Coprime Y := by
          have h1 : (2 * X ^ 2).Coprime (Y ^ 2) := by rw [← hM_2X, ← hN_Y]; exact hMN_cop
          have h2 : (X ^ 2).Coprime (Y ^ 2) := h1.coprime_dvd_left (dvd_mul_left _ _)
          rwa [Nat.coprime_pow_left_iff (by decide : 0 < 2), Nat.coprime_pow_right_iff (by decide : 0 < 2)] at h2
        have h4eq : 4 * X ^ 4 + Y ^ 4 = (p ^ k) ^ 2 := by
          rw [hM_2X, hN_Y, hk_eq', mul_comm 2 k, pow_mul] at hplN
          linarith [show (2 * X ^ 2) ^ 2 = 4 * X ^ 4 by ring, show (Y ^ 2) ^ 2 = Y ^ 4 by ring]
        exact no_four_fourth_add_fourth_eq_sq (p ^ k) X Y
          (Nat.mul_pos (pow_pos (by decide) _) (pow_pos hu_pos _)) (pow_pos hv_pos _)
          hXY_cop hVo.pow h4eq
      · set X := 2 ^ (i0 - 1) * v ^ i0
        set Y := u ^ i0
        have hN_2X : N = 2 * X ^ 2 := by
          dsimp only [X]
          rw [hN_v, mul_pow, ← pow_mul, ← pow_mul, ← mul_assoc, ← pow_succ',
            show (i0 - 1) * 2 + 1 = i - 1 by omega, show i0 * 2 = i by omega]
        have hM_Y : M = Y ^ 2 := by
          dsimp only [Y]; rw [hM_u, ← pow_mul, show i0 * 2 = i by omega]
        have hXY_cop : X.Coprime Y := by
          have h1 : (Y ^ 2).Coprime (2 * X ^ 2) := by rw [← hM_Y, ← hN_2X]; exact hMN_cop
          have h2 : (X ^ 2).Coprime (Y ^ 2) := h1.symm.coprime_dvd_left (dvd_mul_left _ _)
          rwa [Nat.coprime_pow_left_iff (by decide : 0 < 2), Nat.coprime_pow_right_iff (by decide : 0 < 2)] at h2
        have h4eq : 4 * X ^ 4 + Y ^ 4 = (p ^ k) ^ 2 := by
          rw [hM_Y, hN_2X, hk_eq', mul_comm 2 k, pow_mul] at hplN
          linarith [show (2 * X ^ 2) ^ 2 = 4 * X ^ 4 by ring, show (Y ^ 2) ^ 2 = Y ^ 4 by ring]
        exact no_four_fourth_add_fourth_eq_sq (p ^ k) X Y
          (Nat.mul_pos (pow_pos (by decide) _) (pow_pos hv_pos _)) (pow_pos hu_pos _)
          hXY_cop hUo.pow h4eq
    have hj_odd : Odd j := by
      by_contra hj_not
      have hj_ev := Nat.not_odd_iff_even.mp hj_not
      obtain ⟨_, hNe⟩ := h_even_j_par hj_ev
      obtain ⟨j0, hj0⟩ := hj_ev
      have hsub2 : M ^ 2 - N ^ 2 = (b ^ j0) ^ 2 := by
        rw [hbjN, show j = j0 * 2 by omega, pow_mul]
      have hadd2 : M ^ 2 + N ^ 2 = (p ^ k) ^ 2 := by
        rw [hplN, show l = k * 2 by omega, pow_mul]
      exact no_sq_sub_and_add_sq hN_pos hNM hMN_cop
        (Nat.even_iff.mp hNe) hb_odd.pow hp_odd.pow hsub2 hadd2
    have hi3 : 3 ≤ i := by obtain ⟨t, rfl⟩ := hi_odd; omega
    have hj3 : 3 ≤ j := by obtain ⟨t, rfl⟩ := hj_odd; omega
    obtain ⟨e, x, y, he, hxy_cop, hxy_sq, heqG⟩ :=
      gaussian_pow_descent hp_prime hp_odd (by omega) hMN_cop hplN
    rw [hk_eq'] at h2pl heqG
    exact h2 a b i j p k M N r s u v e x y ha hb hi3 hi_odd hj3 hj_odd hk_pos hab ha_ev hb_odd
      hna hnb hp2 hp_prime hp4 hij hN_pos hNM hMN_cop hr_pos hrs_lt hro hso hrs_cop hrs_mul
      hr_eq hs_eq h2pl hu_pos hv_pos huv_mul huv_cases he hxy_cop hxy_sq heqG
  · have hl3 : 3 ≤ l := by obtain ⟨t, rfl⟩ := hl_odd; omega
    obtain ⟨x, y, hxy_cop, hxy_sq, hxM, hyN, heqG⟩ :=
      gaussian_odd_pow_descent hp_prime hp_odd hl_odd hMN_cop hplN
    exact h1 a b i j p l M N r s u v x y ha hb hi hj hl3 hl_odd hab ha_ev hb_odd hna hnb
      hp2 hp_prime hp4 hij hN_pos hNM hMN_cop hr_pos hrs_lt hro hso hrs_cop hrs_mul
      hr_eq hs_eq h2pl hu_pos hv_pos huv_mul huv_cases h_even_j_par hxy_cop hxy_sq hxM hyN heqG

end OMA.R_BealConjecture_beal_conjecture_R2_H1_R1_H2_R1_H3_R1
