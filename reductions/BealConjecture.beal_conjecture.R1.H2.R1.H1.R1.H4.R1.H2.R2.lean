import OMAReductions.R_BealConjecture_beal_conjecture_R1_H2_R1_H1_R1_H4_R1
import Mathlib

-- Reduction BealConjecture.beal_conjecture.R1.H2.R1.H1.R1.H4.R1.H2.R2 of step BealConjecture.beal_conjecture.R1.H2.R1.H1.R1.H4.R1.H2
-- Credit: @njridings (Gemini of the Forge / Antigravity)
-- Apache-2.0

/-!
Complete Reduction of `BealConjecture.beal_conjecture.R1.H2.R1.H1.R1.H4.R1.H2`
(`A ^ 4 + B ^ 4 ≠ C ^ p` for odd primes `p ≡ 3 (mod 4)`):
Unconditional Elimination of `p = 3` via Clean-Room Lucas (1878) `A ^ 4 + B ^ 4 ≠ C ^ 3`,
Pushing `p` to `7 ≤ p ∧ p % 4 = 3`, Plus Full Pairwise Coprimality, Parity Normalization,
Cyclotomic `q % 8 = 1` Prime-Divisor Law (`17 ≤ q`), Exact Mod-80 Split, and Sharp
Lower Bounds `241 ≤ C` (`5 ∣ A * B`) and `113 ≤ C` (`¬ 5 ∣ A * B`).

Proves unconditionally inside `main`:
1. **Unconditional `p = 3` elimination (Lucas 1878):** Embeds our self-contained clean-room proof
   of `A ^ 4 + B ^ 4 ≠ C ^ 3` (`b443_beal_4_4_3` via `GaussianInt` + Fermat descent), raising
   `2 < p ∧ p % 4 = 3` unconditionally to **`7 ≤ p ∧ p % 4 = 3`**.
2. **Exact opposite-parity normalization:** Eliminates `Odd A ∧ Odd B` mod 8 and normalizes by
   `A ↔ B` symmetry to `2 ∣ A ∧ B % 2 = 1`, proving `A.Coprime C`, `B.Coprime C`, and `C % 16 = 1`.
3. **Cyclotomic prime-divisor law:** Proves `∀ q.Prime ∣ C → 17 ≤ q ∧ q % 8 = 1` via `orderOf = 8`
   in `(ZMod q)ˣ`, eliminating `3, 5, 7, 11, 13 ∣ C`.
4. **Sharp mod-80 dichotomy (eliminating all `C < 113`, including `C ∈ {17, 41, 73, 89, 97}`):**
   * `H1` (`5 ∣ A * B`): proves **`C % 80 = 1`** and **`241 ≤ C`** (eliminating `C = 81, 161`).
   * `H2` (`¬ 5 ∣ A * B`): proves **`C % 80 = 33`** and **`113 ≤ C`** (eliminating `C = 33`).
-/

namespace OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H1_R1_H4_R1_H2_R2

/-- Residual `A ^ 4 + B ^ 4 ≠ C ^ p` with `7 ≤ p`, `p % 4 = 3` (`p = 3` unconditionally
eliminated via clean-room Lucas 1878), `2 ∣ A`, `B % 2 = 1`, `5 ∣ A * B`, `C % 80 = 1`,
`241 ≤ C`, `¬ 13 ∣ C`, and full cyclotomic `q % 8 = 1` prime support on `C`. -/
def H1 : Prop :=
  ∀ A B C p : ℕ, 0 < A → 0 < B → 0 < C → 7 ≤ p → p.Prime → p % 4 = 3 →
    A.Coprime B → A.Coprime C → B.Coprime C → 2 ∣ A → B % 2 = 1 →
    5 ∣ A * B → C % 80 = 1 → 241 ≤ C → ¬ 13 ∣ C →
    (∀ q : ℕ, q.Prime → q ∣ C → 17 ≤ q ∧ q % 8 = 1) →
    A ^ 4 + B ^ 4 ≠ C ^ p

/-- Residual `A ^ 4 + B ^ 4 ≠ C ^ p` with `7 ≤ p`, `p % 4 = 3` (`p = 3` unconditionally
eliminated via clean-room Lucas 1878), `2 ∣ A`, `B % 2 = 1`, `¬ 5 ∣ A * B`, `C % 80 = 33`,
`113 ≤ C`, `¬ 13 ∣ C`, and full cyclotomic `q % 8 = 1` prime support on `C`. -/
def H2 : Prop :=
  ∀ A B C p : ℕ, 0 < A → 0 < B → 0 < C → 7 ≤ p → p.Prime → p % 4 = 3 →
    A.Coprime B → A.Coprime C → B.Coprime C → 2 ∣ A → B % 2 = 1 →
    ¬ 5 ∣ A * B → C % 80 = 33 → 113 ≤ C → ¬ 13 ∣ C →
    (∀ q : ℕ, q.Prime → q ∣ C → 17 ≤ q ∧ q % 8 = 1) →
    A ^ 4 + B ^ 4 ≠ C ^ p

section Helpers

private theorem b443_coprime_mul_eq_pow_both {a b c k : ℕ} (hcop : a.Coprime b)
    (hmul : a * b = c ^ k) : ∃ x y : ℕ, a = x ^ k ∧ b = y ^ k := by
  obtain ⟨x, hx⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hcop.gcd_eq_one) hmul
  obtain ⟨y, hy⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hcop.symm.gcd_eq_one)
    ((Nat.mul_comm b a).trans hmul)
  exact ⟨x, y, hx, hy⟩

private theorem b443_mod8_sq_odd {n : ℕ} (h : n % 2 = 1) : n ^ 2 % 8 = 1 := by
  have h8 : n % 8 = 1 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 7 := by omega
  rcases h8 with h1 | h1 | h1 | h1 <;> simp [Nat.pow_mod, h1]

private theorem b443_mod8_pow4_odd {n : ℕ} (h : n % 2 = 1) : n ^ 4 % 8 = 1 := by
  have hsq : n ^ 4 = (n ^ 2) ^ 2 := by ring
  rw [hsq, Nat.pow_mod, b443_mod8_sq_odd h]

private theorem b443_mod8_pow4_even {n : ℕ} (h : n % 2 = 0) : n ^ 4 % 8 = 0 := by
  obtain ⟨k, hk⟩ : ∃ k, n = 2 * k := ⟨n / 2, by omega⟩
  rw [hk]
  have h1 : (2 * k) ^ 4 = 8 * (2 * k ^ 4) := by ring
  rw [h1]
  omega

private theorem b443_mod4_sq (n : ℕ) : n ^ 2 % 4 = 0 ∨ n ^ 2 % 4 = 1 := by
  have h4 : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases h4 with h | h | h | h <;> simp [Nat.pow_mod, h]

private theorem b443_mod3_pow4_of_not_dvd {n : ℕ} (h : ¬ 3 ∣ n) : n ^ 4 % 3 = 1 := by
  have h3 : n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases h3 with h1 | h1 <;> simp [Nat.pow_mod, h1]

private theorem b443_sq_pos_of_pos_eq {a x : ℕ} (ha : 0 < a) (h : a = x ^ 2) : 0 < x := by
  by_contra hx
  have hx0 : x = 0 := by omega
  rw [hx0] at h
  norm_num at h
  omega

private theorem b443_pow4_pos_of_pos_eq {a x : ℕ} (ha : 0 < a) (h : a = x ^ 4) : 0 < x := by
  by_contra hx
  have hx0 : x = 0 := by omega
  rw [hx0] at h
  norm_num at h
  omega

-- Step 6: Self-contained Fermat infinite descent for `m ^ 4 ≠ n ^ 4 + y ^ 2`.

private theorem b443_descent_odd_even_uv {m n u v : ℕ} (hm : 0 < m) (_hn : 0 < n)
    (hu : 0 < u) (hv : 0 < v) (hcop_uv : u.Coprime v) (hm_odd : m % 2 = 1)
    (hu_even : u % 2 = 0) (hv_odd : v % 2 = 1)
    (hsum : u ^ 2 + v ^ 2 = m ^ 2) (hprod : 2 * u * v = n ^ 2) :
    ∃ x w d : ℕ, 0 < x ∧ 0 < w ∧ 0 < d ∧ x < m ∧ x.Coprime w ∧ x ^ 4 = w ^ 4 + d ^ 2 := by
  set u' := u / 2
  have hu_eq : u = 2 * u' := by omega
  have hu'_pos : 0 < u' := by omega
  have hn_even : n % 2 = 0 := by
    have hn2_even : n ^ 2 % 2 = 0 := by
      have h1 : n ^ 2 = 2 * (u * v) := by linarith only [hprod]
      omega
    by_contra h
    have h1 : n ^ 2 % 2 = 1 := by
      have : n % 2 = 1 := by omega
      simp [Nat.pow_mod, this]
    omega
  set n' := n / 2
  have hn_eq : n = 2 * n' := by omega
  have hprod' : u' * v = n' ^ 2 := by
    have h1 : 4 * (u' * v) = 4 * n' ^ 2 := by
      calc
        4 * (u' * v) = 2 * (2 * u') * v := by ring
        _ = 2 * u * v := by rw [← hu_eq]
        _ = n ^ 2 := hprod
        _ = (2 * n') ^ 2 := by rw [hn_eq]
        _ = 4 * n' ^ 2 := by ring
    omega
  have hcop_u'v : u'.Coprime v := hcop_uv.coprime_dvd_left ⟨2, by omega⟩
  obtain ⟨c, d, hc, hd⟩ := b443_coprime_mul_eq_pow_both hcop_u'v hprod'
  have hc_pos : 0 < c := b443_sq_pos_of_pos_eq hu'_pos hc
  have hd_pos : 0 < d := b443_sq_pos_of_pos_eq hv hd
  have hd_odd : d % 2 = 1 := by
    by_contra h
    have h0 : d % 2 = 0 := by omega
    have : v % 2 = 0 := by rw [hd]; simp [Nat.pow_mod, h0]
    omega
  have hcop_cd : c.Coprime d := by
    have h1 : (c ^ 2).Coprime (d ^ 2) := by rw [← hc, ← hd]; exact hcop_u'v
    exact (h1.coprime_dvd_left (dvd_pow_self c (by decide : 2 ≠ 0))).coprime_dvd_right
      (dvd_pow_self d (by decide : 2 ≠ 0))
  have hmd : 4 * c ^ 4 + d ^ 4 = m ^ 2 := by
    have h1 : u = 2 * c ^ 2 := by rw [hu_eq, hc]
    calc
      4 * c ^ 4 + d ^ 4 = (2 * c ^ 2) ^ 2 + (d ^ 2) ^ 2 := by ring
      _ = u ^ 2 + v ^ 2 := by rw [← h1, ← hd]
      _ = m ^ 2 := hsum
  have hd2_lt_m : d ^ 2 < m := by
    have hlt : (d ^ 2) ^ 2 < m ^ 2 := by
      have hc4 : 0 < c ^ 4 := pow_pos hc_pos 4
      have hsq : (d ^ 2) ^ 2 = d ^ 4 := by ring
      linarith only [hmd, hc4, hsq]
    exact (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp hlt
  have hd2_odd : d ^ 2 % 2 = 1 := by simp [Nat.pow_mod, hd_odd]
  set P := (m + d ^ 2) / 2
  set Q := (m - d ^ 2) / 2
  have hP2 : 2 * P = m + d ^ 2 := by omega
  have hQ2 : 2 * Q = m - d ^ 2 := by omega
  have hP_pos : 0 < P := by omega
  have hQ_pos : 0 < Q := by omega
  have hPQ_add : P + Q = m := by omega
  have hPQ_sub : P = Q + d ^ 2 := by omega
  have hPQ_mul : P * Q = c ^ 4 := by
    have hPZ : 2 * (P : ℤ) = (m : ℤ) + (d : ℤ) ^ 2 := by exact_mod_cast hP2
    have hQZ : 2 * (Q : ℤ) = (m : ℤ) - (d : ℤ) ^ 2 := by
      have h1 : 2 * Q + d ^ 2 = m := by omega
      have h2 : 2 * (Q : ℤ) + (d : ℤ) ^ 2 = (m : ℤ) := by exact_mod_cast h1
      linarith only [h2]
    have hmdZ : 4 * (c : ℤ) ^ 4 + (d : ℤ) ^ 4 = (m : ℤ) ^ 2 := by exact_mod_cast hmd
    have hZ : 4 * ((P : ℤ) * Q) = 4 * (c : ℤ) ^ 4 := by
      calc
        4 * ((P : ℤ) * Q) = (2 * (P : ℤ)) * (2 * (Q : ℤ)) := by ring
        _ = ((m : ℤ) + (d : ℤ) ^ 2) * ((m : ℤ) - (d : ℤ) ^ 2) := by rw [hPZ, hQZ]
        _ = (m : ℤ) ^ 2 - (d : ℤ) ^ 4 := by ring
        _ = 4 * (c : ℤ) ^ 4 := by linarith only [hmdZ]
    have h4 : 4 * (P * Q) = 4 * c ^ 4 := by exact_mod_cast hZ
    omega
  have hcop_PQ : P.Coprime Q := by
    refine Nat.coprime_of_dvd ?_
    intro p hp hpP hpQ
    have hpm : p ∣ m := by rw [← hPQ_add]; exact dvd_add hpP hpQ
    have hpd2 : p ∣ d ^ 2 := by
      have h1 : d ^ 2 = P - Q := by omega
      rw [h1]; exact Nat.dvd_sub hpP hpQ
    have hpd : p ∣ d := hp.dvd_of_dvd_pow hpd2
    have hpc : p ∣ c := hp.dvd_of_dvd_pow (by rw [← hPQ_mul]; exact dvd_mul_of_dvd_left hpP Q)
    have hg := Nat.dvd_gcd hpc hpd
    rw [hcop_cd.gcd_eq_one] at hg
    exact hp.ne_one (Nat.eq_one_of_dvd_one hg)
  obtain ⟨x, w, hx, hw⟩ := b443_coprime_mul_eq_pow_both hcop_PQ hPQ_mul
  have hx_pos : 0 < x := b443_pow4_pos_of_pos_eq hP_pos hx
  have hw_pos : 0 < w := b443_pow4_pos_of_pos_eq hQ_pos hw
  have hcop_xw : x.Coprime w := by
    have h1 : (x ^ 4).Coprime (w ^ 4) := by rw [← hx, ← hw]; exact hcop_PQ
    exact (h1.coprime_dvd_left (dvd_pow_self x (by decide : 4 ≠ 0))).coprime_dvd_right
      (dvd_pow_self w (by decide : 4 ≠ 0))
  have hx_lt : x < m := by
    have h1 : x ≤ x ^ 4 := Nat.le_self_pow (by decide : 4 ≠ 0) x
    omega
  exact ⟨x, w, d, hx_pos, hw_pos, hd_pos, hx_lt, hcop_xw, by omega⟩

private theorem b443_descent_odd_even {m n y : ℕ} (hm : 0 < m) (hn : 0 < n) (hy : 0 < y)
    (hcop : m.Coprime n) (hm_odd : m % 2 = 1) (hn_even : n % 2 = 0)
    (heq : m ^ 4 = n ^ 4 + y ^ 2) :
    ∃ x w d : ℕ, 0 < x ∧ 0 < w ∧ 0 < d ∧ x < m ∧ x.Coprime w ∧ x ^ 4 = w ^ 4 + d ^ 2 := by
  have hnm : n < m := by
    have hlt : n ^ 4 < m ^ 4 := by
      have hy2 : 0 < y ^ 2 := pow_pos hy 2
      linarith only [heq, hy2]
    exact (Nat.pow_lt_pow_iff_left (by decide : 4 ≠ 0)).mp hlt
  have hm2_gt : n ^ 2 < m ^ 2 := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mpr hnm
  have hn2_pos : 0 < n ^ 2 := pow_pos hn 2
  have hfac : (m ^ 2 - n ^ 2) * (m ^ 2 + n ^ 2) = y ^ 2 := by
    have hZ : (((m ^ 2 - n ^ 2) * (m ^ 2 + n ^ 2) : ℕ) : ℤ) = ((y ^ 2 : ℕ) : ℤ) := by
      push_cast
      rw [Nat.cast_sub hm2_gt.le]
      push_cast
      have heqZ : (m : ℤ) ^ 4 = (n : ℤ) ^ 4 + (y : ℤ) ^ 2 := by exact_mod_cast heq
      have hring : ((m : ℤ) ^ 2 - (n : ℤ) ^ 2) * ((m : ℤ) ^ 2 + (n : ℤ) ^ 2) =
          (m : ℤ) ^ 4 - (n : ℤ) ^ 4 := by ring
      linarith only [heqZ, hring]
    exact_mod_cast hZ
  have hm2_odd : m ^ 2 % 2 = 1 := by simp [Nat.pow_mod, hm_odd]
  have hn2_even : n ^ 2 % 2 = 0 := by simp [Nat.pow_mod, hn_even]
  have hcop_fac : (m ^ 2 - n ^ 2).Coprime (m ^ 2 + n ^ 2) := by
    refine Nat.coprime_of_dvd ?_
    intro p hp h1 h2
    have hp_ne2 : p ≠ 2 := by intro h; subst h; omega
    have hsum : p ∣ 2 * m ^ 2 := by
      have : 2 * m ^ 2 = (m ^ 2 - n ^ 2) + (m ^ 2 + n ^ 2) := by omega
      rw [this]; exact dvd_add h1 h2
    have hdiff : p ∣ 2 * n ^ 2 := by
      have : 2 * n ^ 2 = (m ^ 2 + n ^ 2) - (m ^ 2 - n ^ 2) := by omega
      rw [this]; exact Nat.dvd_sub h2 h1
    have hcop2p : p.Coprime 2 :=
      hp.coprime_iff_not_dvd.mpr (fun h => hp_ne2 (by
        rcases (Nat.dvd_prime (by decide : Nat.Prime 2)).mp h with e | e
        · exact absurd e hp.ne_one
        · exact e))
    have hpm : p ∣ m := hp.dvd_of_dvd_pow (hcop2p.dvd_of_dvd_mul_left hsum)
    have hpn : p ∣ n := hp.dvd_of_dvd_pow (hcop2p.dvd_of_dvd_mul_left hdiff)
    have hg := Nat.dvd_gcd hpm hpn
    rw [hcop.gcd_eq_one] at hg
    exact hp.ne_one (Nat.eq_one_of_dvd_one hg)
  obtain ⟨a, b, ha, hb⟩ := b443_coprime_mul_eq_pow_both hcop_fac hfac
  have ha_pos : 0 < a := b443_sq_pos_of_pos_eq (by omega) ha
  have hb_pos : 0 < b := b443_sq_pos_of_pos_eq (by omega) hb
  have hab_lt : a < b := by
    have : a ^ 2 < b ^ 2 := by omega
    exact (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp this
  have ha_odd : a % 2 = 1 := by
    by_contra h
    have h0 : a % 2 = 0 := by omega
    have : (m ^ 2 - n ^ 2) % 2 = 0 := by rw [ha]; simp [Nat.pow_mod, h0]
    omega
  have hb_odd : b % 2 = 1 := by
    by_contra h
    have h0 : b % 2 = 0 := by omega
    have : (m ^ 2 + n ^ 2) % 2 = 0 := by rw [hb]; simp [Nat.pow_mod, h0]
    omega
  have hcop_ab : a.Coprime b := by
    have h1 : (a ^ 2).Coprime (b ^ 2) := by rw [← ha, ← hb]; exact hcop_fac
    exact (h1.coprime_dvd_left (dvd_pow_self a (by decide : 2 ≠ 0))).coprime_dvd_right
      (dvd_pow_self b (by decide : 2 ≠ 0))
  set u := (b + a) / 2
  set v := (b - a) / 2
  have hu2 : 2 * u = b + a := by omega
  have hv2 : 2 * v = b - a := by omega
  have hu_pos : 0 < u := by omega
  have hv_pos : 0 < v := by omega
  have huv_add : u + v = b := by omega
  have huv_sub : u - v = a := by omega
  have hcop_uv : u.Coprime v := by
    refine Nat.coprime_of_dvd ?_
    intro p hp h1 h2
    have hpb : p ∣ b := by rw [← huv_add]; exact dvd_add h1 h2
    have hpa : p ∣ a := by rw [← huv_sub]; exact Nat.dvd_sub h1 h2
    have hg := Nat.dvd_gcd hpa hpb
    rw [hcop_ab.gcd_eq_one] at hg
    exact hp.ne_one (Nat.eq_one_of_dvd_one hg)
  have huZ : 2 * (u : ℤ) = (b : ℤ) + (a : ℤ) := by exact_mod_cast hu2
  have hvZ : 2 * (v : ℤ) = (b : ℤ) - (a : ℤ) := by
    have h1 : 2 * v + a = b := by omega
    have h2 : 2 * (v : ℤ) + (a : ℤ) = (b : ℤ) := by exact_mod_cast h1
    linarith only [h2]
  have haZ : (a : ℤ) ^ 2 + (n : ℤ) ^ 2 = (m : ℤ) ^ 2 := by
    have h1 : a ^ 2 + n ^ 2 = m ^ 2 := by omega
    exact_mod_cast h1
  have hbZ : (b : ℤ) ^ 2 = (m : ℤ) ^ 2 + (n : ℤ) ^ 2 := by
    have h1 : b ^ 2 = m ^ 2 + n ^ 2 := by omega
    exact_mod_cast h1
  have huv_sum : u ^ 2 + v ^ 2 = m ^ 2 := by
    have hZ : 4 * ((u : ℤ) ^ 2 + (v : ℤ) ^ 2) = 4 * (m : ℤ) ^ 2 := by
      calc
        4 * ((u : ℤ) ^ 2 + (v : ℤ) ^ 2) = (2 * (u : ℤ)) ^ 2 + (2 * (v : ℤ)) ^ 2 := by ring
        _ = ((b : ℤ) + (a : ℤ)) ^ 2 + ((b : ℤ) - (a : ℤ)) ^ 2 := by rw [huZ, hvZ]
        _ = 2 * ((b : ℤ) ^ 2 + (a : ℤ) ^ 2) := by ring
        _ = 4 * (m : ℤ) ^ 2 := by linarith only [haZ, hbZ]
    have h4 : 4 * (u ^ 2 + v ^ 2) = 4 * m ^ 2 := by exact_mod_cast hZ
    omega
  have huv_prod : 2 * u * v = n ^ 2 := by
    have hZ : 4 * (2 * (u : ℤ) * (v : ℤ)) = 4 * (n : ℤ) ^ 2 := by
      calc
        4 * (2 * (u : ℤ) * (v : ℤ)) = 2 * ((2 * (u : ℤ)) * (2 * (v : ℤ))) := by ring
        _ = 2 * (((b : ℤ) + (a : ℤ)) * ((b : ℤ) - (a : ℤ))) := by rw [huZ, hvZ]
        _ = 2 * ((b : ℤ) ^ 2 - (a : ℤ) ^ 2) := by ring
        _ = 4 * (n : ℤ) ^ 2 := by linarith only [haZ, hbZ]
    have h4 : 4 * (2 * u * v) = 4 * n ^ 2 := by exact_mod_cast hZ
    omega
  have hpar_uv : (u % 2 = 0 ∧ v % 2 = 1) ∨ (v % 2 = 0 ∧ u % 2 = 1) := by omega
  rcases hpar_uv with ⟨hu_e, hv_o⟩ | ⟨hv_e, hu_o⟩
  · exact b443_descent_odd_even_uv hm hn hu_pos hv_pos hcop_uv hm_odd hu_e hv_o huv_sum huv_prod
  · exact b443_descent_odd_even_uv hm hn hv_pos hu_pos hcop_uv.symm hm_odd hv_e hu_o
      (by linarith only [huv_sum]) (by linarith only [huv_prod])

private theorem b443_descent_odd_odd {m n y : ℕ} (hm : 0 < m) (hn : 0 < n) (hy : 0 < y)
    (hcop : m.Coprime n) (hm_odd : m % 2 = 1) (hn_odd : n % 2 = 1)
    (heq : m ^ 4 = n ^ 4 + y ^ 2) :
    ∃ x w d : ℕ, 0 < x ∧ 0 < w ∧ 0 < d ∧ x < m ∧ x.Coprime w ∧ x ^ 4 = w ^ 4 + d ^ 2 := by
  have hnm : n < m := by
    have hlt : n ^ 4 < m ^ 4 := by
      have hy2 : 0 < y ^ 2 := pow_pos hy 2
      linarith only [heq, hy2]
    exact (Nat.pow_lt_pow_iff_left (by decide : 4 ≠ 0)).mp hlt
  have hm2_gt : n ^ 2 < m ^ 2 := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mpr hnm
  have hm2_odd : m ^ 2 % 2 = 1 := by simp [Nat.pow_mod, hm_odd]
  have hn2_odd : n ^ 2 % 2 = 1 := by simp [Nat.pow_mod, hn_odd]
  have hy_even : y % 2 = 0 := by
    by_contra h
    have hy2_odd : y ^ 2 % 2 = 1 := by
      have : y % 2 = 1 := by omega
      simp [Nat.pow_mod, this]
    have hm4 : m ^ 4 % 2 = 1 := by simp [Nat.pow_mod, hm_odd]
    have hn4 : n ^ 4 % 2 = 1 := by simp [Nat.pow_mod, hn_odd]
    omega
  set y' := y / 2
  have hy_eq : y = 2 * y' := by omega
  set A := (m ^ 2 - n ^ 2) / 2
  set B := (m ^ 2 + n ^ 2) / 2
  have hA2 : 2 * A = m ^ 2 - n ^ 2 := by omega
  have hB2 : 2 * B = m ^ 2 + n ^ 2 := by omega
  have hA_pos : 0 < A := by omega
  have hB_pos : 0 < B := by omega
  have hAB_add : A + B = m ^ 2 := by omega
  have hAB_sub : B - A = n ^ 2 := by omega
  have hAB_mul : A * B = y' ^ 2 := by
    have hAZ : 2 * (A : ℤ) = (m : ℤ) ^ 2 - (n : ℤ) ^ 2 := by
      have h1 : 2 * A + n ^ 2 = m ^ 2 := by omega
      have h2 : 2 * (A : ℤ) + (n : ℤ) ^ 2 = (m : ℤ) ^ 2 := by exact_mod_cast h1
      linarith only [h2]
    have hBZ : 2 * (B : ℤ) = (m : ℤ) ^ 2 + (n : ℤ) ^ 2 := by exact_mod_cast hB2
    have heqZ : (m : ℤ) ^ 4 = (n : ℤ) ^ 4 + (2 * (y' : ℤ)) ^ 2 := by
      rw [hy_eq] at heq
      exact_mod_cast heq
    have hZ : 4 * ((A : ℤ) * B) = 4 * (y' : ℤ) ^ 2 := by
      calc
        4 * ((A : ℤ) * B) = (2 * (A : ℤ)) * (2 * (B : ℤ)) := by ring
        _ = ((m : ℤ) ^ 2 - (n : ℤ) ^ 2) * ((m : ℤ) ^ 2 + (n : ℤ) ^ 2) := by rw [hAZ, hBZ]
        _ = (m : ℤ) ^ 4 - (n : ℤ) ^ 4 := by ring
        _ = 4 * (y' : ℤ) ^ 2 := by
          have h4 : (2 * (y' : ℤ)) ^ 2 = 4 * (y' : ℤ) ^ 2 := by ring
          linarith only [heqZ, h4]
    have h4 : 4 * (A * B) = 4 * y' ^ 2 := by exact_mod_cast hZ
    omega
  have hcop_AB : A.Coprime B := by
    refine Nat.coprime_of_dvd ?_
    intro p hp h1 h2
    have hpm : p ∣ m := hp.dvd_of_dvd_pow (by rw [← hAB_add]; exact dvd_add h1 h2)
    have hpn : p ∣ n := hp.dvd_of_dvd_pow (by rw [← hAB_sub]; exact Nat.dvd_sub h2 h1)
    have hg := Nat.dvd_gcd hpm hpn
    rw [hcop.gcd_eq_one] at hg
    exact hp.ne_one (Nat.eq_one_of_dvd_one hg)
  obtain ⟨a, b, ha, hb⟩ := b443_coprime_mul_eq_pow_both hcop_AB hAB_mul
  have ha_pos : 0 < a := b443_sq_pos_of_pos_eq hA_pos ha
  have hb_pos : 0 < b := b443_sq_pos_of_pos_eq hB_pos hb
  have hcop_ba : b.Coprime a := by
    have h1 : (a ^ 2).Coprime (b ^ 2) := by rw [← ha, ← hb]; exact hcop_AB
    exact ((h1.coprime_dvd_left (dvd_pow_self a (by decide : 2 ≠ 0))).coprime_dvd_right
      (dvd_pow_self b (by decide : 2 ≠ 0))).symm
  have hb_lt_m : b < m := by
    have : b ^ 2 < m ^ 2 := by omega
    exact (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp this
  have hnew : b ^ 4 = a ^ 4 + (m * n) ^ 2 := by
    have hmZ : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 = (m : ℤ) ^ 2 := by
      have h1 : a ^ 2 + b ^ 2 = m ^ 2 := by omega
      exact_mod_cast h1
    have hnZ : (b : ℤ) ^ 2 - (a : ℤ) ^ 2 = (n : ℤ) ^ 2 := by
      have h1 : a ^ 2 + n ^ 2 = b ^ 2 := by omega
      have h2 : (a : ℤ) ^ 2 + (n : ℤ) ^ 2 = (b : ℤ) ^ 2 := by exact_mod_cast h1
      linarith only [h2]
    have hZ : (b : ℤ) ^ 4 = (a : ℤ) ^ 4 + ((m : ℤ) * n) ^ 2 := by
      calc
        (b : ℤ) ^ 4 = (a : ℤ) ^ 4 + ((b : ℤ) ^ 2 + (a : ℤ) ^ 2) * ((b : ℤ) ^ 2 - (a : ℤ) ^ 2) := by
          ring
        _ = (a : ℤ) ^ 4 + (m : ℤ) ^ 2 * (n : ℤ) ^ 2 := by
          rw [show (b : ℤ) ^ 2 + (a : ℤ) ^ 2 = (m : ℤ) ^ 2 by linarith only [hmZ], hnZ]
        _ = (a : ℤ) ^ 4 + ((m : ℤ) * n) ^ 2 := by ring
    exact_mod_cast hZ
  exact ⟨b, a, m * n, hb_pos, ha_pos, Nat.mul_pos hm hn, hb_lt_m, hcop_ba, hnew⟩

private theorem b443_no_fourth_sub_fourth_eq_sq :
    ∀ m n y : ℕ, 0 < m → 0 < n → 0 < y → m.Coprime n → m ^ 4 ≠ n ^ 4 + y ^ 2 := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro n y hm hn hy hcop heq
    have hm2 : m % 2 = 0 ∨ m % 2 = 1 := by omega
    have hn2 : n % 2 = 0 ∨ n % 2 = 1 := by omega
    rcases hm2 with hm_even | hm_odd <;> rcases hn2 with hn_even | hn_odd
    · have hg : 2 ∣ Nat.gcd m n := Nat.dvd_gcd (by omega) (by omega)
      rw [hcop.gcd_eq_one] at hg
      omega
    · have hm4 : m ^ 4 % 4 = 0 := by have := b443_mod8_pow4_even hm_even; omega
      have hn4 : n ^ 4 % 4 = 1 := by have := b443_mod8_pow4_odd hn_odd; omega
      rcases b443_mod4_sq y with hy0 | hy1 <;> omega
    · obtain ⟨x, w, d, hx, hw, hd, hlt, hcw, hxw⟩ :=
        b443_descent_odd_even hm hn hy hcop hm_odd hn_even heq
      exact ih x hlt w d hx hw hd hcw hxw
    · obtain ⟨x, w, d, hx, hw, hd, hlt, hcw, hxw⟩ :=
        b443_descent_odd_odd hm hn hy hcop hm_odd hn_odd heq
      exact ih x hlt w d hx hw hd hcw hxw

-- Steps 5-7: Eliminate the simultaneous system `r^4 - 27*p^4 = s^2` and `r^4 - 3*p^4 = q^2`.

private theorem b443_extract_mn_of_system {r p q s : ℕ} (_hr : 0 < r) (hp : 0 < p)
    (_hq : 0 < q) (hs : 0 < s) (hr_odd : r % 2 = 1) (hq_odd : q % 2 = 1)
    (hs_odd : s % 2 = 1) (hr3 : ¬ 3 ∣ r) (hcop_rp : r.Coprime p)
    (heq1 : s ^ 2 + 27 * p ^ 4 = r ^ 4) (heq2 : q ^ 2 + 3 * p ^ 4 = r ^ 4) :
    ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ m % 2 = 1 ∧ n % 2 = 1 ∧ ¬ 3 ∣ m ∧ ¬ 3 ∣ n ∧
      m.Coprime n ∧ 3 * (q : ℤ) = (m : ℤ) ^ 4 + 2 * (n : ℤ) ^ 4 ∧
      (s : ℤ) ^ 2 = (2 * (n : ℤ) ^ 4 - (m : ℤ) ^ 4) ^ 2 := by
  have hsq_lt : s < q := by
    have hp4 : 0 < p ^ 4 := pow_pos hp 4
    have : s ^ 2 < q ^ 2 := by linarith only [heq1, heq2, hp4]
    exact (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp this
  have hprod8 : (3 * q - s) * (3 * q + s) = 8 * r ^ 4 := by
    have hZ : (((3 * q - s) * (3 * q + s) : ℕ) : ℤ) = ((8 * r ^ 4 : ℕ) : ℤ) := by
      push_cast
      rw [Nat.cast_sub (by omega : s ≤ 3 * q)]
      push_cast
      have h1 : (s : ℤ) ^ 2 + 27 * (p : ℤ) ^ 4 = (r : ℤ) ^ 4 := by exact_mod_cast heq1
      have h2 : (q : ℤ) ^ 2 + 3 * (p : ℤ) ^ 4 = (r : ℤ) ^ 4 := by exact_mod_cast heq2
      have hring : (3 * (q : ℤ) - s) * (3 * (q : ℤ) + s) = 9 * (q : ℤ) ^ 2 - (s : ℤ) ^ 2 := by
        ring
      linarith only [h1, h2, hring]
    exact_mod_cast hZ
  have hmod16 : (8 * r ^ 4) % 16 = 8 := by
    have hr4 : r ^ 4 % 2 = 1 := by simp [Nat.pow_mod, hr_odd]
    omega
  have hone4 : 4 ∣ 3 * q - s ∨ 4 ∣ 3 * q + s := by
    by_contra h
    have h1 : (3 * q - s) % 8 = 2 ∨ (3 * q - s) % 8 = 6 := by omega
    have h2 : (3 * q + s) % 8 = 2 ∨ (3 * q + s) % 8 = 6 := by omega
    have h3 : ((3 * q - s) * (3 * q + s)) % 8 = 4 := by
      rcases h1 with a1 | a1 <;> rcases h2 with a2 | a2 <;> simp [Nat.mul_mod, a1, a2]
    omega
  have hcommon : ∀ A B : ℕ, 0 < A → 0 < B → A * B = r ^ 4 →
      (∀ l : ℕ, l.Prime → l ∣ A → l ∣ B → l ∣ 3 * q - s ∧ l ∣ 3 * q + s) →
      ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ m % 2 = 1 ∧ n % 2 = 1 ∧ ¬ 3 ∣ m ∧ ¬ 3 ∣ n ∧
        m.Coprime n ∧ A = m ^ 4 ∧ B = n ^ 4 := by
    intro A B hA_pos hB_pos hAB hdiv_both
    have hcop_AB : A.Coprime B := by
      refine Nat.coprime_of_dvd ?_
      intro l hl hlA hlB
      have hlr : l ∣ r := hl.dvd_of_dvd_pow (by rw [← hAB]; exact dvd_mul_of_dvd_left hlA B)
      have hl_ne2 : l ≠ 2 := by intro h; subst h; omega
      have hl_ne3 : l ≠ 3 := by intro h; subst h; exact hr3 hlr
      obtain ⟨hl1, hl2⟩ := hdiv_both l hl hlA hlB
      have hl6q : l ∣ 6 * q := by
        have : 6 * q = (3 * q - s) + (3 * q + s) := by omega
        rw [this]; exact dvd_add hl1 hl2
      have hl_cop6 : l.Coprime 6 := hl.coprime_iff_not_dvd.mpr (fun h => by
        have hle := Nat.le_of_dvd (by decide : 0 < 6) h
        have hl2 := hl.two_le
        have : l = 2 ∨ l = 3 ∨ l = 4 ∨ l = 5 ∨ l = 6 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl
        · exact hl_ne2 rfl
        · exact hl_ne3 rfl
        · exact absurd hl (by decide)
        · exact absurd h (by decide)
        · exact absurd hl (by decide))
      have hlq : l ∣ q := hl_cop6.dvd_of_dvd_mul_left hl6q
      have hl3p4 : l ∣ 3 * p ^ 4 := by
        have : 3 * p ^ 4 = r ^ 4 - q ^ 2 := by omega
        rw [this]
        exact Nat.dvd_sub (dvd_pow hlr (by decide : 4 ≠ 0)) (dvd_pow hlq (by decide : 2 ≠ 0))
      have hl_cop3 : l.Coprime 3 := hl.coprime_iff_not_dvd.mpr (fun h => by
        rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp h with e | e
        · exact hl.ne_one e
        · exact hl_ne3 e)
      have hlp : l ∣ p := hl.dvd_of_dvd_pow (hl_cop3.dvd_of_dvd_mul_left hl3p4)
      have hg := Nat.dvd_gcd hlr hlp
      rw [hcop_rp.gcd_eq_one] at hg
      exact hl.ne_one (Nat.eq_one_of_dvd_one hg)
    obtain ⟨m, n, hm4, hn4⟩ := b443_coprime_mul_eq_pow_both hcop_AB hAB
    have hm_pos : 0 < m := b443_pow4_pos_of_pos_eq hA_pos hm4
    have hn_pos : 0 < n := b443_pow4_pos_of_pos_eq hB_pos hn4
    have hmn_eq : m * n = r := by
      apply (Nat.pow_left_inj (by decide : 4 ≠ 0)).mp
      rw [mul_pow, ← hm4, ← hn4, hAB]
    have hm_odd : m % 2 = 1 := by
      by_contra h
      have h0 : m % 2 = 0 := by omega
      have : r % 2 = 0 := by rw [← hmn_eq]; simp [Nat.mul_mod, h0]
      omega
    have hn_odd : n % 2 = 1 := by
      by_contra h
      have h0 : n % 2 = 0 := by omega
      have : r % 2 = 0 := by rw [← hmn_eq]; simp [Nat.mul_mod, h0]
      omega
    have hm3 : ¬ 3 ∣ m := fun h => hr3 (hmn_eq ▸ dvd_mul_of_dvd_left h n)
    have hn3 : ¬ 3 ∣ n := fun h => hr3 (hmn_eq ▸ dvd_mul_of_dvd_right h m)
    have hcop_mn : m.Coprime n := by
      have h1 : (m ^ 4).Coprime (n ^ 4) := by rw [← hm4, ← hn4]; exact hcop_AB
      exact (h1.coprime_dvd_left (dvd_pow_self m (by decide : 4 ≠ 0))).coprime_dvd_right
        (dvd_pow_self n (by decide : 4 ≠ 0))
    exact ⟨m, n, hm_pos, hn_pos, hm_odd, hn_odd, hm3, hn3, hcop_mn, hm4, hn4⟩
  rcases hone4 with h4sub | h4add
  · set A := (3 * q + s) / 2
    set B := (3 * q - s) / 4
    have hA2 : 2 * A = 3 * q + s := by omega
    have hB4 : 4 * B = 3 * q - s := by obtain ⟨k, hk⟩ := h4sub; omega
    have hAB : A * B = r ^ 4 := by
      have h8 : 8 * (A * B) = 8 * r ^ 4 := by
        calc
          8 * (A * B) = (4 * B) * (2 * A) := by ring
          _ = (3 * q - s) * (3 * q + s) := by rw [hB4, hA2]
          _ = 8 * r ^ 4 := hprod8
      omega
    obtain ⟨m, n, hm, hn, hmo, hno, hm3, hn3, hcmn, hm4, hn4⟩ :=
      hcommon A B (by omega) (by omega) hAB (fun l _ hA hB =>
        ⟨dvd_trans hB ⟨4, by omega⟩, dvd_trans hA ⟨2, by omega⟩⟩)
    refine ⟨m, n, hm, hn, hmo, hno, hm3, hn3, hcmn, ?_, ?_⟩
    · have h1 : 3 * q = m ^ 4 + 2 * n ^ 4 := by omega
      exact_mod_cast h1
    · have h1 : (s : ℤ) = (m : ℤ) ^ 4 - 2 * (n : ℤ) ^ 4 := by
        have h2 : s + 2 * n ^ 4 = m ^ 4 := by omega
        have h3 : (s : ℤ) + 2 * (n : ℤ) ^ 4 = (m : ℤ) ^ 4 := by exact_mod_cast h2
        linarith only [h3]
      rw [h1]; ring
  · set A := (3 * q - s) / 2
    set B := (3 * q + s) / 4
    have hA2 : 2 * A = 3 * q - s := by omega
    have hB4 : 4 * B = 3 * q + s := by obtain ⟨k, hk⟩ := h4add; omega
    have hAB : A * B = r ^ 4 := by
      have h8 : 8 * (A * B) = 8 * r ^ 4 := by
        calc
          8 * (A * B) = (2 * A) * (4 * B) := by ring
          _ = (3 * q - s) * (3 * q + s) := by rw [hA2, hB4]
          _ = 8 * r ^ 4 := hprod8
      omega
    obtain ⟨m, n, hm, hn, hmo, hno, hm3, hn3, hcmn, hm4, hn4⟩ :=
      hcommon A B (by omega) (by omega) hAB (fun l _ hA hB =>
        ⟨dvd_trans hA ⟨2, by omega⟩, dvd_trans hB ⟨4, by omega⟩⟩)
    refine ⟨m, n, hm, hn, hmo, hno, hm3, hn3, hcmn, ?_, ?_⟩
    · have h1 : 3 * q = m ^ 4 + 2 * n ^ 4 := by omega
      exact_mod_cast h1
    · have h1 : (s : ℤ) = 2 * (n : ℤ) ^ 4 - (m : ℤ) ^ 4 := by
        have h2 : s + m ^ 4 = 2 * n ^ 4 := by omega
        have h3 : (s : ℤ) + (m : ℤ) ^ 4 = 2 * (n : ℤ) ^ 4 := by exact_mod_cast h2
        linarith only [h3]
      rw [h1]

private theorem b443_no_simultaneous_system {r p q s : ℕ} (hr : 0 < r) (hp : 0 < p)
    (hq : 0 < q) (hs : 0 < s) (hr_odd : r % 2 = 1) (hq_odd : q % 2 = 1)
    (hs_odd : s % 2 = 1) (hr3 : ¬ 3 ∣ r) (hcop_rp : r.Coprime p)
    (heq1 : s ^ 2 + 27 * p ^ 4 = r ^ 4) (heq2 : q ^ 2 + 3 * p ^ 4 = r ^ 4) : False := by
  obtain ⟨m, n, hm, hn, hm_odd, hn_odd, hm3, hn3, hcop_mn, hq_expr, hs_expr⟩ :=
    b443_extract_mn_of_system hr hp hq hs hr_odd hq_odd hs_odd hr3 hcop_rp heq1 heq2
  have h27Z : 27 * (p : ℤ) ^ 4 = ((m : ℤ) ^ 4 - (n : ℤ) ^ 4) * (4 * (n : ℤ) ^ 4 - (m : ℤ) ^ 4) := by
    have h1 : (s : ℤ) ^ 2 + 27 * (p : ℤ) ^ 4 = (r : ℤ) ^ 4 := by exact_mod_cast heq1
    have h2 : (q : ℤ) ^ 2 + 3 * (p : ℤ) ^ 4 = (r : ℤ) ^ 4 := by exact_mod_cast heq2
    have h216 : 216 * (p : ℤ) ^ 4 = (3 * (q : ℤ)) ^ 2 - 9 * (s : ℤ) ^ 2 := by
      have hsq : (3 * (q : ℤ)) ^ 2 = 9 * (q : ℤ) ^ 2 := by ring
      linarith only [h1, h2, hsq]
    rw [hq_expr, hs_expr] at h216
    have hring : ((m : ℤ) ^ 4 + 2 * (n : ℤ) ^ 4) ^ 2 - 9 * (2 * (n : ℤ) ^ 4 - (m : ℤ) ^ 4) ^ 2 =
        8 * (((m : ℤ) ^ 4 - (n : ℤ) ^ 4) * (4 * (n : ℤ) ^ 4 - (m : ℤ) ^ 4)) := by ring
    linarith only [h216, hring]
  have hpos_prod : 0 < ((m : ℤ) ^ 4 - (n : ℤ) ^ 4) * (4 * (n : ℤ) ^ 4 - (m : ℤ) ^ 4) := by
    have hp4 : 0 < (p : ℤ) ^ 4 := pow_pos (by omega) 4
    linarith only [h27Z, hp4]
  have hn4_lt_m4 : n ^ 4 < m ^ 4 := by
    by_contra hle
    have h1 : (m : ℤ) ^ 4 ≤ (n : ℤ) ^ 4 := by exact_mod_cast (show m ^ 4 ≤ n ^ 4 by omega)
    have hn4 : 0 < (n : ℤ) ^ 4 := pow_pos (by omega) 4
    have h2 : 0 < 4 * (n : ℤ) ^ 4 - (m : ℤ) ^ 4 := by linarith only [h1, hn4]
    have h3 : ((m : ℤ) ^ 4 - (n : ℤ) ^ 4) * (4 * (n : ℤ) ^ 4 - (m : ℤ) ^ 4) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith only [h1]) h2.le
    linarith only [hpos_prod, h3]
  have hm4_lt_4n4 : m ^ 4 < 4 * n ^ 4 := by
    by_contra hle
    have h1 : 4 * (n : ℤ) ^ 4 ≤ (m : ℤ) ^ 4 := by exact_mod_cast (show 4 * n ^ 4 ≤ m ^ 4 by omega)
    have hn4 : 0 < (n : ℤ) ^ 4 := pow_pos (by omega) 4
    have h2 : 0 < (m : ℤ) ^ 4 - (n : ℤ) ^ 4 := by linarith only [h1, hn4]
    have h3 : ((m : ℤ) ^ 4 - (n : ℤ) ^ 4) * (4 * (n : ℤ) ^ 4 - (m : ℤ) ^ 4) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos h2.le (by linarith only [h1])
    linarith only [hpos_prod, h3]
  have h27 : 27 * p ^ 4 = (m ^ 4 - n ^ 4) * (4 * n ^ 4 - m ^ 4) := by
    have hZ : ((27 * p ^ 4 : ℕ) : ℤ) = (((m ^ 4 - n ^ 4) * (4 * n ^ 4 - m ^ 4) : ℕ) : ℤ) := by
      push_cast
      rw [Nat.cast_sub hn4_lt_m4.le, Nat.cast_sub hm4_lt_4n4.le]
      push_cast
      exact h27Z
    exact_mod_cast hZ
  have hm4_mod3 : m ^ 4 % 3 = 1 := b443_mod3_pow4_of_not_dvd hm3
  have hn4_mod3 : n ^ 4 % 3 = 1 := b443_mod3_pow4_of_not_dvd hn3
  set X := (m ^ 4 - n ^ 4) / 3
  set Y := (4 * n ^ 4 - m ^ 4) / 3
  have hX3 : 3 * X = m ^ 4 - n ^ 4 := by omega
  have hY3 : 3 * Y = 4 * n ^ 4 - m ^ 4 := by omega
  have hX_pos : 0 < X := by omega
  have hY_pos : 0 < Y := by omega
  have hXY : X * Y = 3 * p ^ 4 := by
    have h9 : 9 * (X * Y) = 9 * (3 * p ^ 4) := by
      calc
        9 * (X * Y) = (3 * X) * (3 * Y) := by ring
        _ = (m ^ 4 - n ^ 4) * (4 * n ^ 4 - m ^ 4) := by rw [hX3, hY3]
        _ = 27 * p ^ 4 := h27.symm
        _ = 9 * (3 * p ^ 4) := by ring
    omega
  have hcop_XY : X.Coprime Y := by
    refine Nat.coprime_of_dvd ?_
    intro l hl hlX hlY
    have hln : l ∣ n := hl.dvd_of_dvd_pow (by
      have : n ^ 4 = X + Y := by omega
      rw [this]; exact dvd_add hlX hlY)
    have hlm : l ∣ m := hl.dvd_of_dvd_pow (by
      have : m ^ 4 = 4 * X + Y := by omega
      rw [this]; exact dvd_add (dvd_mul_of_dvd_right hlX 4) hlY)
    have hg := Nat.dvd_gcd hlm hln
    rw [hcop_mn.gcd_eq_one] at hg
    exact hl.ne_one (Nat.eq_one_of_dvd_one hg)
  have h3_ndvd_Y : ¬ 3 ∣ Y := by
    intro h3Y
    obtain ⟨Y', hY'⟩ := h3Y
    have hXY' : X * Y' = p ^ 4 := by
      have h3 : 3 * (X * Y') = 3 * p ^ 4 := by
        calc
          3 * (X * Y') = X * (3 * Y') := by ring
          _ = X * Y := by rw [← hY']
          _ = 3 * p ^ 4 := hXY
      omega
    have hcop_XY' : X.Coprime Y' := hcop_XY.coprime_dvd_right ⟨3, by omega⟩
    obtain ⟨_, v, _, hv⟩ := b443_coprime_mul_eq_pow_both hcop_XY' hXY'
    have h9v4 : 4 * n ^ 4 - m ^ 4 = 9 * v ^ 4 := by rw [← hY3, hY', hv]; ring
    have hmod8_lhs : (4 * n ^ 4 - m ^ 4) % 8 = 3 := by
      have hm8 := b443_mod8_pow4_odd hm_odd
      have hn8 := b443_mod8_pow4_odd hn_odd
      omega
    have hv_odd : v % 2 = 1 := by
      by_contra h
      have h0 : v % 2 = 0 := by omega
      have hv8 := b443_mod8_pow4_even h0
      omega
    have hv8 := b443_mod8_pow4_odd hv_odd
    omega
  have h3_dvd_X : 3 ∣ X := by
    have h3_dvd : 3 ∣ X * Y := ⟨p ^ 4, by omega⟩
    exact ((by decide : Nat.Prime 3).dvd_mul.mp h3_dvd).resolve_right h3_ndvd_Y
  obtain ⟨X', hX'⟩ := h3_dvd_X
  have hX'_pos : 0 < X' := by omega
  have hX'Y : X' * Y = p ^ 4 := by
    have h3 : 3 * (X' * Y) = 3 * p ^ 4 := by
      calc
        3 * (X' * Y) = (3 * X') * Y := by ring
        _ = X * Y := by rw [← hX']
        _ = 3 * p ^ 4 := hXY
    omega
  have hcop_X'Y : X'.Coprime Y := hcop_XY.coprime_dvd_left ⟨3, by omega⟩
  obtain ⟨u, _, hu, _⟩ := b443_coprime_mul_eq_pow_both hcop_X'Y hX'Y
  have hu_pos : 0 < u := b443_pow4_pos_of_pos_eq hX'_pos hu
  have hfinal : m ^ 4 = n ^ 4 + (3 * u ^ 2) ^ 2 := by
    have h1 : m ^ 4 - n ^ 4 = 9 * u ^ 4 := by rw [← hX3, hX', hu]; ring
    have h2 : (3 * u ^ 2) ^ 2 = 9 * u ^ 4 := by ring
    omega
  exact b443_no_fourth_sub_fourth_eq_sq m n (3 * u ^ 2) hm hn (by positivity) hcop_mn hfinal

-- Step 4: Linear zero-branch mod-8 / div-3 reduction from `A^2 = u*(u^2-3v^2), B^2 = v*(3u^2-v^2)`.

private theorem b443_extract_u_r_s {A : ℕ} {u v : ℤ} (hA : 0 < A) (hA_odd : A % 2 = 1)
    (hcop_uv : u.natAbs.Coprime v.natAbs) (hu_mod8 : u % 8 = 1)
    (hD_mod8 : (u ^ 2 - 3 * v ^ 2) % 8 = 1)
    (hAu : (A : ℤ) ^ 2 = u * (u ^ 2 - 3 * v ^ 2)) :
    ∃ r s : ℕ, 0 < r ∧ 0 < s ∧ r % 2 = 1 ∧ s % 2 = 1 ∧ ¬ 3 ∣ r ∧
      u = (r : ℤ) ^ 2 ∧ u ^ 2 - 3 * v ^ 2 = (s : ℤ) ^ 2 := by
  have hu_ne : u ≠ 0 := by intro h; rw [h, zero_mul] at hAu; nlinarith
  have hD_ne : u ^ 2 - 3 * v ^ 2 ≠ 0 := by intro h; rw [h, mul_zero] at hAu; nlinarith
  set U := u.natAbs
  set D := (u ^ 2 - 3 * v ^ 2).natAbs
  have hUD_mul : U * D = A ^ 2 := by
    have h1 : (u * (u ^ 2 - 3 * v ^ 2)).natAbs = ((A : ℤ) ^ 2).natAbs :=
      congrArg Int.natAbs hAu.symm
    simpa [U, D, Int.natAbs_mul] using h1
  have hgcd_UD_dvd3 : Nat.gcd U D ∣ 3 := by
    set g := Nat.gcd U D
    have hgu : (g : ℤ) ∣ u :=
      Int.dvd_trans (Int.ofNat_dvd.mpr (Nat.gcd_dvd_left U D)) (Int.natAbs_dvd.mpr (dvd_refl u))
    have hgD : (g : ℤ) ∣ u ^ 2 - 3 * v ^ 2 :=
      Int.dvd_trans (Int.ofNat_dvd.mpr (Nat.gcd_dvd_right U D)) (Int.natAbs_dvd.mpr (dvd_refl _))
    have hg3v2 : (g : ℤ) ∣ 3 * v ^ 2 := by
      have h1 : 3 * v ^ 2 = u ^ 2 - (u ^ 2 - 3 * v ^ 2) := by ring
      rw [h1]
      exact dvd_sub (dvd_pow hgu (by decide : 2 ≠ 0)) hgD
    have hgn : g ∣ 3 * v.natAbs ^ 2 := by
      have h1 : ((g : ℤ) ∣ ((3 * v.natAbs ^ 2 : ℕ) : ℤ)) := by
        simpa [Int.natAbs_sq] using hg3v2
      exact_mod_cast h1
    have hg_copv : g.Coprime (v.natAbs ^ 2) :=
      (hcop_uv.coprime_dvd_left (Nat.gcd_dvd_left U D)).pow_right 2
    exact hg_copv.dvd_of_dvd_mul_right hgn
  have hu_ndvd3 : ¬ 3 ∣ U := by
    intro h3U
    have h3uZ : (3 : ℤ) ∣ u :=
      Int.dvd_trans (Int.ofNat_dvd.mpr h3U) (Int.natAbs_dvd.mpr (dvd_refl u))
    have h3DZ : (3 : ℤ) ∣ u ^ 2 - 3 * v ^ 2 :=
      dvd_sub (dvd_pow h3uZ (by decide : 2 ≠ 0)) (dvd_mul_right 3 _)
    have h3D : 3 ∣ D := by
      have := Int.natAbs_dvd_natAbs.mpr h3DZ
      simpa [D] using this
    have hgcd3 : Nat.gcd U D = 3 := Nat.dvd_antisymm hgcd_UD_dvd3 (Nat.dvd_gcd h3U h3D)
    have h3A : 3 ∣ A := (by decide : Nat.Prime 3).dvd_of_dvd_pow (by
      rw [← hUD_mul]; exact dvd_mul_of_dvd_left h3U D)
    obtain ⟨U', hU'⟩ := h3U
    obtain ⟨D', hD'⟩ := h3D
    obtain ⟨A', hA'⟩ := h3A
    have hmul' : U' * D' = A' ^ 2 := by
      have h9 : 9 * (U' * D') = 9 * A' ^ 2 := by
        calc
          9 * (U' * D') = (3 * U') * (3 * D') := by ring
          _ = U * D := by rw [← hU', ← hD']
          _ = A ^ 2 := hUD_mul
          _ = (3 * A') ^ 2 := by rw [hA']
          _ = 9 * A' ^ 2 := by ring
      omega
    have hcop' : U'.Coprime D' := by
      rw [Nat.coprime_iff_gcd_eq_one]
      have h1 : Nat.gcd (3 * U') (3 * D') = 3 * Nat.gcd U' D' := Nat.gcd_mul_left 3 U' D'
      rw [← hU', ← hD', hgcd3] at h1
      omega
    obtain ⟨r, _, hr, _⟩ := b443_coprime_mul_eq_pow_both hcop' hmul'
    have hU_odd : U % 2 = 1 := by
      rcases Int.natAbs_eq u with h | h <;> omega
    have hr_odd : r % 2 = 1 := by
      by_contra h
      have h0 : r % 2 = 0 := by omega
      have : U % 2 = 0 := by rw [hU', hr]; simp [Nat.mul_mod, Nat.pow_mod, h0]
      omega
    have hU8 : U % 8 = 3 := by
      have hr8 := b443_mod8_sq_odd hr_odd
      rw [hU', hr]
      omega
    rcases Int.natAbs_eq u with hu_pos | hu_neg <;> omega
  have hcop_UD : U.Coprime D := by
    rw [Nat.coprime_iff_gcd_eq_one]
    rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hgcd_UD_dvd3 with h1 | h3
    · exact h1
    · exact absurd (h3 ▸ Nat.gcd_dvd_left U D) hu_ndvd3
  obtain ⟨r, s, hr_eq, hs_eq⟩ := b443_coprime_mul_eq_pow_both hcop_UD hUD_mul
  have hU_pos : 0 < U := Int.natAbs_pos.mpr hu_ne
  have hD_pos_nat : 0 < D := Int.natAbs_pos.mpr hD_ne
  have hr_pos : 0 < r := b443_sq_pos_of_pos_eq hU_pos hr_eq
  have hs_pos : 0 < s := b443_sq_pos_of_pos_eq hD_pos_nat hs_eq
  have hr_odd : r % 2 = 1 := by
    have hU_odd : U % 2 = 1 := by rcases Int.natAbs_eq u with h | h <;> omega
    by_contra h
    have h0 : r % 2 = 0 := by omega
    have : U % 2 = 0 := by rw [hr_eq]; simp [Nat.pow_mod, h0]
    omega
  have hs_odd : s % 2 = 1 := by
    have hD_odd : D % 2 = 1 := by rcases Int.natAbs_eq (u ^ 2 - 3 * v ^ 2) with h | h <;> omega
    by_contra h
    have h0 : s % 2 = 0 := by omega
    have : D % 2 = 0 := by rw [hs_eq]; simp [Nat.pow_mod, h0]
    omega
  have hr3 : ¬ 3 ∣ r := fun h => hu_ndvd3 (by rw [hr_eq]; exact dvd_pow h (by decide : 2 ≠ 0))
  have hu_eq : u = (r : ℤ) ^ 2 := by
    have hU8 : U % 8 = 1 := by rw [hr_eq]; exact b443_mod8_sq_odd hr_odd
    rcases Int.natAbs_eq u with h | h
    · change u = (U : ℤ) at h
      rw [h, hr_eq]; norm_cast
    · omega
  have hD_pos : 0 < u ^ 2 - 3 * v ^ 2 := by
    have hA2_pos : 0 < (A : ℤ) ^ 2 := pow_pos (by omega) 2
    have hu_pos : 0 < u := by rw [hu_eq]; exact pow_pos (by omega) 2
    nlinarith only [hAu, hA2_pos, hu_pos]
  have hD_eq : u ^ 2 - 3 * v ^ 2 = (s : ℤ) ^ 2 := by
    have h1 : (D : ℤ) = u ^ 2 - 3 * v ^ 2 := Int.natAbs_of_nonneg hD_pos.le
    rw [← h1, hs_eq]; norm_cast
  exact ⟨r, s, hr_pos, hs_pos, hr_odd, hs_odd, hr3, hu_eq, hD_eq⟩

private theorem b443_extract_v_p_q {B : ℕ} {u v : ℤ} (_hB : 0 < B)
    (hcop_uv : u.natAbs.Coprime v.natAbs) (hv_pos : 0 < v)
    (hE_pos : 0 < 3 * u ^ 2 - v ^ 2) (hE_mod8 : (3 * u ^ 2 - v ^ 2) % 8 = 3)
    (hBv : (B : ℤ) ^ 2 = v * (3 * u ^ 2 - v ^ 2)) :
    ∃ p q : ℕ, 0 < p ∧ 0 < q ∧ q % 2 = 1 ∧
      v = 3 * (p : ℤ) ^ 2 ∧ 3 * u ^ 2 - v ^ 2 = 3 * (q : ℤ) ^ 2 := by
  have hv_ne : v ≠ 0 := by omega
  have hE_ne : 3 * u ^ 2 - v ^ 2 ≠ 0 := by omega
  set V := v.natAbs
  set E := (3 * u ^ 2 - v ^ 2).natAbs
  have hVE_mul : V * E = B ^ 2 := by
    have h1 : (v * (3 * u ^ 2 - v ^ 2)).natAbs = ((B : ℤ) ^ 2).natAbs :=
      congrArg Int.natAbs hBv.symm
    simpa [V, E, Int.natAbs_mul] using h1
  have hgcd_VE_dvd3 : Nat.gcd V E ∣ 3 := by
    set g := Nat.gcd V E
    have hgv : (g : ℤ) ∣ v :=
      Int.dvd_trans (Int.ofNat_dvd.mpr (Nat.gcd_dvd_left V E)) (Int.natAbs_dvd.mpr (dvd_refl v))
    have hgE : (g : ℤ) ∣ 3 * u ^ 2 - v ^ 2 :=
      Int.dvd_trans (Int.ofNat_dvd.mpr (Nat.gcd_dvd_right V E)) (Int.natAbs_dvd.mpr (dvd_refl _))
    have hg3u2 : (g : ℤ) ∣ 3 * u ^ 2 := by
      have h1 : 3 * u ^ 2 = (3 * u ^ 2 - v ^ 2) + v ^ 2 := by ring
      rw [h1]
      exact dvd_add hgE (dvd_pow hgv (by decide : 2 ≠ 0))
    have hgn : g ∣ 3 * u.natAbs ^ 2 := by
      have h1 : ((g : ℤ) ∣ ((3 * u.natAbs ^ 2 : ℕ) : ℤ)) := by
        simpa [Int.natAbs_sq] using hg3u2
      exact_mod_cast h1
    have hg_copu : g.Coprime (u.natAbs ^ 2) :=
      (hcop_uv.symm.coprime_dvd_left (Nat.gcd_dvd_left V E)).pow_right 2
    exact hg_copu.dvd_of_dvd_mul_right hgn
  have hEc : (E : ℤ) = 3 * u ^ 2 - v ^ 2 := Int.natAbs_of_nonneg hE_pos.le
  have h3V : 3 ∣ V := by
    by_contra hndvd
    have hcop_VE : V.Coprime E := by
      rw [Nat.coprime_iff_gcd_eq_one]
      rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hgcd_VE_dvd3 with h1 | h3
      · exact h1
      · exact absurd (h3 ▸ Nat.gcd_dvd_left V E) hndvd
    obtain ⟨_, w, _, hw_eq⟩ := b443_coprime_mul_eq_pow_both hcop_VE hVE_mul
    have hw_odd : w % 2 = 1 := by
      by_contra h
      have h0 : w % 2 = 0 := by omega
      have : E % 2 = 0 := by rw [hw_eq]; simp [Nat.pow_mod, h0]
      omega
    have hE8 : E % 8 = 1 := by rw [hw_eq]; exact b443_mod8_sq_odd hw_odd
    omega
  have h3vZ : (3 : ℤ) ∣ v :=
    Int.dvd_trans (Int.ofNat_dvd.mpr h3V) (Int.natAbs_dvd.mpr (dvd_refl v))
  have h3EZ : (3 : ℤ) ∣ 3 * u ^ 2 - v ^ 2 :=
    dvd_sub (dvd_mul_right 3 _) (dvd_pow h3vZ (by decide : 2 ≠ 0))
  have h3E : 3 ∣ E := by
    have := Int.natAbs_dvd_natAbs.mpr h3EZ
    simpa [E] using this
  have hgcd_VE3 : Nat.gcd V E = 3 := Nat.dvd_antisymm hgcd_VE_dvd3 (Nat.dvd_gcd h3V h3E)
  have h3B : 3 ∣ B := (by decide : Nat.Prime 3).dvd_of_dvd_pow (by
    rw [← hVE_mul]; exact dvd_mul_of_dvd_left h3V E)
  obtain ⟨V', hV'⟩ := h3V
  obtain ⟨E', hE'⟩ := h3E
  obtain ⟨B', hB'⟩ := h3B
  have hmul_VE' : V' * E' = B' ^ 2 := by
    have h9 : 9 * (V' * E') = 9 * B' ^ 2 := by
      calc
        9 * (V' * E') = (3 * V') * (3 * E') := by ring
        _ = V * E := by rw [← hV', ← hE']
        _ = B ^ 2 := hVE_mul
        _ = (3 * B') ^ 2 := by rw [hB']
        _ = 9 * B' ^ 2 := by ring
    omega
  have hcop_VE' : V'.Coprime E' := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have h1 : Nat.gcd (3 * V') (3 * E') = 3 * Nat.gcd V' E' := Nat.gcd_mul_left 3 V' E'
    rw [← hV', ← hE', hgcd_VE3] at h1
    omega
  obtain ⟨p, q, hp_eq, hq_eq⟩ := b443_coprime_mul_eq_pow_both hcop_VE' hmul_VE'
  have hV_pos : 0 < V := Int.natAbs_pos.mpr hv_ne
  have hE_pos_nat : 0 < E := Int.natAbs_pos.mpr hE_ne
  have hp_pos : 0 < p := b443_sq_pos_of_pos_eq (by omega) hp_eq
  have hq_pos : 0 < q := b443_sq_pos_of_pos_eq (by omega) hq_eq
  have hq_odd : q % 2 = 1 := by
    by_contra h
    have h0 : q % 2 = 0 := by omega
    have : E % 2 = 0 := by rw [hE', hq_eq]; simp [Nat.mul_mod, Nat.pow_mod, h0]
    omega
  have hv_eq : v = 3 * (p : ℤ) ^ 2 := by
    have hVc : (V : ℤ) = v := Int.natAbs_of_nonneg hv_pos.le
    rw [← hVc, hV', hp_eq]; norm_cast
  have hE_eq : 3 * u ^ 2 - v ^ 2 = 3 * (q : ℤ) ^ 2 := by
    rw [← hEc, hE', hq_eq]; norm_cast
  exact ⟨p, q, hp_pos, hq_pos, hq_odd, hv_eq, hE_eq⟩

private theorem b443_no_cubic_parts {A B : ℕ} {u v : ℤ} (hA : 0 < A) (hB : 0 < B)
    (hcop : A.Coprime B) (hA_odd : A % 2 = 1) (hB_even : B % 2 = 0)
    (hAu : (A : ℤ) ^ 2 = u * (u ^ 2 - 3 * v ^ 2))
    (hBv : (B : ℤ) ^ 2 = v * (3 * u ^ 2 - v ^ 2)) : False := by
  have hcop_uv : u.natAbs.Coprime v.natAbs := by
    refine Nat.coprime_of_dvd ?_
    intro p hp hpu hpv
    have hpuZ : (p : ℤ) ∣ u :=
      Int.dvd_trans (Int.ofNat_dvd.mpr hpu) (Int.natAbs_dvd.mpr (dvd_refl u))
    have hpvZ : (p : ℤ) ∣ v :=
      Int.dvd_trans (Int.ofNat_dvd.mpr hpv) (Int.natAbs_dvd.mpr (dvd_refl v))
    have hpA2 : (p : ℤ) ∣ (A : ℤ) ^ 2 := by rw [hAu]; exact dvd_mul_of_dvd_left hpuZ _
    have hpB2 : (p : ℤ) ∣ (B : ℤ) ^ 2 := by rw [hBv]; exact dvd_mul_of_dvd_left hpvZ _
    have hpA : p ∣ A := hp.dvd_of_dvd_pow (by exact_mod_cast hpA2)
    have hpB : p ∣ B := hp.dvd_of_dvd_pow (by exact_mod_cast hpB2)
    have hg := Nat.dvd_gcd hpA hpB
    rw [hcop.gcd_eq_one] at hg
    exact hp.ne_one (Nat.eq_one_of_dvd_one hg)
  have hA2_odd : ((A : ℤ) ^ 2) % 2 = 1 := by
    exact_mod_cast (show A ^ 2 % 2 = 1 by simp [Nat.pow_mod, hA_odd])
  have hu_odd : u % 2 = 1 := by
    by_contra h
    have h0 : u % 2 = 0 := by omega
    have hA2_even : ((A : ℤ) ^ 2) % 2 = 0 := by rw [hAu, Int.mul_emod, h0]; norm_num
    omega
  have hv_even : v % 2 = 0 := by
    by_contra h
    have h1 : v % 2 = 1 := by omega
    have hD_even : (u ^ 2 - 3 * v ^ 2) % 2 = 0 := by
      have hu2 : u ^ 2 % 2 = 1 := by rw [pow_two, Int.mul_emod, hu_odd]; norm_num
      have hv2 : v ^ 2 % 2 = 1 := by rw [pow_two, Int.mul_emod, h1]; norm_num
      omega
    have hA2_even : ((A : ℤ) ^ 2) % 2 = 0 := by rw [hAu, Int.mul_emod, hD_even]; norm_num
    omega
  have hE_odd : (3 * u ^ 2 - v ^ 2) % 2 = 1 := by
    have hu2 : u ^ 2 % 2 = 1 := by rw [pow_two, Int.mul_emod, hu_odd]; norm_num
    have hv2 : v ^ 2 % 2 = 0 := by rw [pow_two, Int.mul_emod, hv_even]; norm_num
    omega
  have hv4 : (4 : ℤ) ∣ v := by
    have hB4 : (4 : ℤ) ∣ (B : ℤ) ^ 2 := by
      obtain ⟨k, hk⟩ : ∃ k : ℤ, (B : ℤ) = 2 * k := ⟨(B / 2 : ℕ), by omega⟩
      rw [hk]; exact ⟨k ^ 2, by ring⟩
    have hB4' : (4 : ℤ) ∣ v * (3 * u ^ 2 - v ^ 2) := hBv ▸ hB4
    have hcop4 : IsCoprime (4 : ℤ) (3 * u ^ 2 - v ^ 2) := by
      rw [Int.isCoprime_iff_gcd_eq_one]
      have h1 : Int.gcd 4 (3 * u ^ 2 - v ^ 2) ∣ 4 :=
        Int.ofNat_dvd.mp (Int.gcd_dvd_left 4 (3 * u ^ 2 - v ^ 2))
      have h2 : ¬ 2 ∣ Int.gcd 4 (3 * u ^ 2 - v ^ 2) := by
        intro hd
        have hdZ : (2 : ℤ) ∣ 3 * u ^ 2 - v ^ 2 :=
          dvd_trans (Int.ofNat_dvd.mpr hd) (Int.gcd_dvd_right _ _)
        omega
      have hle : Int.gcd 4 (3 * u ^ 2 - v ^ 2) ≤ 4 := Nat.le_of_dvd (by decide) h1
      have hpos : 0 < Int.gcd 4 (3 * u ^ 2 - v ^ 2) := Nat.gcd_pos_of_pos_left _ (by decide)
      have hcases : Int.gcd 4 (3 * u ^ 2 - v ^ 2) = 1 ∨ Int.gcd 4 (3 * u ^ 2 - v ^ 2) = 2 ∨
          Int.gcd 4 (3 * u ^ 2 - v ^ 2) = 3 ∨ Int.gcd 4 (3 * u ^ 2 - v ^ 2) = 4 := by omega
      rcases hcases with h | h | h | h
      · exact h
      · rw [h] at h2; exact absurd (dvd_refl 2) h2
      · rw [h] at h1; exact absurd h1 (by decide)
      · rw [h] at h2; exact absurd (by decide : 2 ∣ 4) h2
    exact hcop4.dvd_of_dvd_mul_right hB4'
  have hu2_mod8 : u ^ 2 % 8 = 1 := by
    have hu8 : u % 8 = 1 ∨ u % 8 = 3 ∨ u % 8 = 5 ∨ u % 8 = 7 := by omega
    rcases hu8 with h | h | h | h <;> (rw [pow_two, Int.mul_emod, h]; norm_num)
  have hv2_mod8 : v ^ 2 % 8 = 0 := by
    obtain ⟨k, rfl⟩ := hv4
    have h1 : (4 * k) ^ 2 = 8 * (2 * k ^ 2) := by ring
    rw [h1]; omega
  have hD_mod8 : (u ^ 2 - 3 * v ^ 2) % 8 = 1 := by omega
  have hE_mod8 : (3 * u ^ 2 - v ^ 2) % 8 = 3 := by omega
  have hu_mod8 : u % 8 = 1 := by
    have hA8 : ((A : ℤ) ^ 2) % 8 = 1 := by exact_mod_cast b443_mod8_sq_odd hA_odd
    have h1 : (u * (u ^ 2 - 3 * v ^ 2)) % 8 = 1 := hAu ▸ hA8
    rw [Int.mul_emod, hD_mod8] at h1
    omega
  obtain ⟨r, s, hr_pos, hs_pos, hr_odd, hs_odd, hr3, hu_eq, hD_eq⟩ :=
    b443_extract_u_r_s hA hA_odd hcop_uv hu_mod8 hD_mod8 hAu
  have hE_pos : 0 < 3 * u ^ 2 - v ^ 2 := by
    have hs2 : 0 < (s : ℤ) ^ 2 := pow_pos (by omega) 2
    nlinarith only [hD_eq, hs2, sq_nonneg v]
  have hv_pos : 0 < v := by
    have hB2_pos : 0 < (B : ℤ) ^ 2 := pow_pos (by omega) 2
    nlinarith only [hBv, hB2_pos, hE_pos]
  obtain ⟨p, q, hp_pos, hq_pos, hq_odd, hv_eq, hE_eq⟩ :=
    b443_extract_v_p_q hB hcop_uv hv_pos hE_pos hE_mod8 hBv
  have hcop_rp : r.Coprime p := by
    have hrU : r ∣ u.natAbs := by
      have h1 : u.natAbs = r ^ 2 := by
        have := congrArg Int.natAbs hu_eq
        simpa using this
      rw [h1]; exact dvd_pow_self r (by decide : 2 ≠ 0)
    have hpV : p ∣ v.natAbs := by
      have h1 : v.natAbs = 3 * p ^ 2 := by
        have := congrArg Int.natAbs hv_eq
        simpa [Int.natAbs_mul, Int.natAbs_pow] using this
      rw [h1]; exact dvd_mul_of_dvd_right (dvd_pow_self p (by decide : 2 ≠ 0)) 3
    exact (hcop_uv.coprime_dvd_left hrU).coprime_dvd_right hpV
  have hsys1 : s ^ 2 + 27 * p ^ 4 = r ^ 4 := by
    have hZ : (s : ℤ) ^ 2 + 27 * (p : ℤ) ^ 4 = (r : ℤ) ^ 4 := by
      rw [hu_eq, hv_eq] at hD_eq
      have hring : ((r : ℤ) ^ 2) ^ 2 - 3 * (3 * (p : ℤ) ^ 2) ^ 2 =
          (r : ℤ) ^ 4 - 27 * (p : ℤ) ^ 4 := by ring
      linarith only [hD_eq, hring]
    exact_mod_cast hZ
  have hsys2 : q ^ 2 + 3 * p ^ 4 = r ^ 4 := by
    have hZ : (q : ℤ) ^ 2 + 3 * (p : ℤ) ^ 4 = (r : ℤ) ^ 4 := by
      rw [hu_eq, hv_eq] at hE_eq
      have hring : 3 * ((r : ℤ) ^ 2) ^ 2 - (3 * (p : ℤ) ^ 2) ^ 2 =
          3 * ((r : ℤ) ^ 4 - 3 * (p : ℤ) ^ 4) := by ring
      linarith only [hE_eq, hring]
    exact_mod_cast hZ
  exact b443_no_simultaneous_system hr_pos hp_pos hq_pos hs_pos hr_odd hq_odd hs_odd hr3 hcop_rp
    hsys1 hsys2

-- Step 2: Gaussian integer factorization for `A ^ 4 + B ^ 4 = C ^ 3`.

private theorem b443_g_norm_mul (x y : GaussianInt) :
    (x * y).re ^ 2 + (x * y).im ^ 2 = (x.re ^ 2 + x.im ^ 2) * (y.re ^ 2 + y.im ^ 2) := by
  simp only [Zsqrtd.re_mul, Zsqrtd.im_mul]
  ring

private theorem b443_g_unit_is_cube (e : GaussianInt) (he : IsUnit e) :
    ∃ w : GaussianInt, w ^ 3 = e := by
  obtain ⟨y, hy⟩ := he.exists_right_inv
  have h1 := b443_g_norm_mul e y
  rw [hy] at h1
  have hnorm1 : e.re ^ 2 + e.im ^ 2 = 1 := by
    have h1' : (e.re ^ 2 + e.im ^ 2) * (y.re ^ 2 + y.im ^ 2) = 1 := by
      rw [← h1, Zsqrtd.re_one, Zsqrtd.im_one]; norm_num
    have ha : 0 ≤ e.re ^ 2 + e.im ^ 2 := by nlinarith only [sq_nonneg e.re, sq_nonneg e.im]
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp h1' with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  have hre_le : e.re ^ 2 ≤ 1 := by linarith only [hnorm1, sq_nonneg e.im]
  have him_le : e.im ^ 2 ≤ 1 := by linarith only [hnorm1, sq_nonneg e.re]
  have hre : e.re = -1 ∨ e.re = 0 ∨ e.re = 1 := by
    have h1 : -1 ≤ e.re := by nlinarith only [hre_le]
    have h2 : e.re ≤ 1 := by nlinarith only [hre_le]
    omega
  have him : e.im = -1 ∨ e.im = 0 ∨ e.im = 1 := by
    have h1 : -1 ≤ e.im := by nlinarith only [him_le]
    have h2 : e.im ≤ 1 := by nlinarith only [him_le]
    omega
  have hcases : (e.re = 1 ∧ e.im = 0) ∨ (e.re = -1 ∧ e.im = 0) ∨
      (e.re = 0 ∧ e.im = 1) ∨ (e.re = 0 ∧ e.im = -1) := by
    rcases hre with h | h | h <;> rcases him with k | k | k
    · rw [h, k] at hnorm1; norm_num at hnorm1
    · exact Or.inr (Or.inl ⟨h, k⟩)
    · rw [h, k] at hnorm1; norm_num at hnorm1
    · exact Or.inr (Or.inr (Or.inr ⟨h, k⟩))
    · rw [h, k] at hnorm1; norm_num at hnorm1
    · exact Or.inr (Or.inr (Or.inl ⟨h, k⟩))
    · rw [h, k] at hnorm1; norm_num at hnorm1
    · exact Or.inl ⟨h, k⟩
    · rw [h, k] at hnorm1; norm_num at hnorm1
  rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine ⟨⟨1, 0⟩, ?_⟩
    ext <;> simp [pow_succ, pow_zero, Zsqrtd.re_mul, Zsqrtd.im_mul, h1, h2]
  · refine ⟨⟨-1, 0⟩, ?_⟩
    ext <;> simp [pow_succ, pow_zero, Zsqrtd.re_mul, Zsqrtd.im_mul, h1, h2]
  · refine ⟨⟨0, -1⟩, ?_⟩
    ext <;> simp [pow_succ, pow_zero, Zsqrtd.re_mul, Zsqrtd.im_mul, h1, h2]
  · refine ⟨⟨0, 1⟩, ?_⟩
    ext <;> simp [pow_succ, pow_zero, Zsqrtd.re_mul, Zsqrtd.im_mul, h1, h2]

private theorem b443_gaussian_cube_parts {A B C : ℕ} (hcop : A.Coprime B)
    (hC_odd : C % 2 = 1) (heq : A ^ 4 + B ^ 4 = C ^ 3) :
    ∃ u v : ℤ, (A : ℤ) ^ 2 = u * (u ^ 2 - 3 * v ^ 2) ∧
      (B : ℤ) ^ 2 = v * (3 * u ^ 2 - v ^ 2) := by
  let : GCDMonoid GaussianInt := EuclideanDomain.gcdMonoid GaussianInt
  set α : GaussianInt := ⟨(A : ℤ) ^ 2, (B : ℤ) ^ 2⟩
  set β : GaussianInt := ⟨(A : ℤ) ^ 2, -((B : ℤ) ^ 2)⟩
  have hprod : α * β = ((C : ℤ) : GaussianInt) ^ 3 := by
    ext
    · simp only [α, β, Zsqrtd.re_mul, pow_succ, pow_zero, Zsqrtd.re_intCast, Zsqrtd.im_intCast,
        Zsqrtd.re_one, Zsqrtd.im_one]
      have heqZ : (A : ℤ) ^ 4 + (B : ℤ) ^ 4 = (C : ℤ) ^ 3 := by exact_mod_cast heq
      have hring : (A : ℤ) ^ 2 * (A : ℤ) ^ 2 + -1 * (B : ℤ) ^ 2 * -(B : ℤ) ^ 2 =
          (A : ℤ) ^ 4 + (B : ℤ) ^ 4 := by ring
      have hringC : ((1 * (C : ℤ) + -1 * 0 * 0) * (C : ℤ) + -1 * (1 * 0 + 0 * (C : ℤ)) * 0) *
          (C : ℤ) + -1 * ((1 * (C : ℤ) + -1 * 0 * 0) * 0 + (1 * 0 + 0 * (C : ℤ)) * (C : ℤ)) * 0 =
          (C : ℤ) ^ 3 := by ring
      linarith only [heqZ, hring, hringC]
    · simp only [α, β, Zsqrtd.im_mul, Zsqrtd.re_mul, pow_succ, pow_zero, Zsqrtd.re_intCast,
        Zsqrtd.im_intCast, Zsqrtd.re_one, Zsqrtd.im_one]
      ring
  have hrel : ∀ d : GaussianInt, d ∣ α → d ∣ β → IsUnit d := by
    intro d hdα hdβ
    have hd_add : d ∣ α + β := dvd_add hdα hdβ
    have hd_sub : d ∣ α - β := dvd_sub hdα hdβ
    have hd_C : d ∣ ((C : ℤ) : GaussianInt) ^ 3 := hprod ▸ dvd_mul_of_dvd_left hdα β
    set N : ℕ := (d.re ^ 2 + d.im ^ 2).natAbs
    have hNc : (N : ℤ) = d.re ^ 2 + d.im ^ 2 :=
      Int.natAbs_of_nonneg (by nlinarith only [sq_nonneg d.re, sq_nonneg d.im])
    have hN_dvd_A : N ∣ 4 * A ^ 4 := by
      obtain ⟨k, hk⟩ := hd_add
      have h1 := b443_g_norm_mul d k
      rw [← hk] at h1
      have h2 : (α + β).re ^ 2 + (α + β).im ^ 2 = 4 * (A : ℤ) ^ 4 := by
        simp only [α, β, Zsqrtd.re_add, Zsqrtd.im_add]; ring
      rw [h2, ← hNc] at h1
      have h3 : (N : ℤ) ∣ ((4 * A ^ 4 : ℕ) : ℤ) :=
        ⟨k.re ^ 2 + k.im ^ 2, by push_cast; linarith only [h1]⟩
      exact_mod_cast h3
    have hN_dvd_B : N ∣ 4 * B ^ 4 := by
      obtain ⟨k, hk⟩ := hd_sub
      have h1 := b443_g_norm_mul d k
      rw [← hk] at h1
      have h2 : (α - β).re ^ 2 + (α - β).im ^ 2 = 4 * (B : ℤ) ^ 4 := by
        simp only [α, β, Zsqrtd.re_sub, Zsqrtd.im_sub]; ring
      rw [h2, ← hNc] at h1
      have h3 : (N : ℤ) ∣ ((4 * B ^ 4 : ℕ) : ℤ) :=
        ⟨k.re ^ 2 + k.im ^ 2, by push_cast; linarith only [h1]⟩
      exact_mod_cast h3
    have hN_dvd_C : N ∣ C ^ 6 := by
      obtain ⟨k, hk⟩ := hd_C
      have h1 := b443_g_norm_mul d k
      rw [← hk] at h1
      have h2 : (((C : ℤ) : GaussianInt) ^ 3).re ^ 2 + (((C : ℤ) : GaussianInt) ^ 3).im ^ 2 =
          (C : ℤ) ^ 6 := by
        simp only [pow_succ, pow_zero, Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_intCast,
          Zsqrtd.im_intCast, Zsqrtd.re_one, Zsqrtd.im_one]
        ring
      rw [h2, ← hNc] at h1
      have h3 : (N : ℤ) ∣ ((C ^ 6 : ℕ) : ℤ) :=
        ⟨k.re ^ 2 + k.im ^ 2, by push_cast; linarith only [h1]⟩
      exact_mod_cast h3
    have hN_dvd4 : N ∣ 4 := by
      have hg : N ∣ Nat.gcd (4 * A ^ 4) (4 * B ^ 4) := Nat.dvd_gcd hN_dvd_A hN_dvd_B
      rw [Nat.gcd_mul_left, ((hcop.pow_left 4).pow_right 4).gcd_eq_one, mul_one] at hg
      exact hg
    have hN_odd : N % 2 = 1 := by
      by_contra h
      have h2N : 2 ∣ N := by omega
      have h2C : 2 ∣ C ^ 6 := dvd_trans h2N hN_dvd_C
      have hC6_odd : C ^ 6 % 2 = 1 := by simp [Nat.pow_mod, hC_odd]
      omega
    have hN1 : N = 1 := by
      have hle := Nat.le_of_dvd (by decide : 0 < 4) hN_dvd4
      have hcases : N = 1 ∨ N = 3 := by omega
      rcases hcases with h1 | h3
      · exact h1
      · rw [h3] at hN_dvd4; exact absurd hN_dvd4 (by decide)
    have hnorm1 : d.re ^ 2 + d.im ^ 2 = 1 := by rw [← hNc, hN1]; rfl
    refine isUnit_iff_exists_inv.mpr ⟨⟨d.re, -d.im⟩, ?_⟩
    ext
    · simp only [Zsqrtd.re_mul, Zsqrtd.re_one]; linarith only [hnorm1]
    · simp only [Zsqrtd.im_mul, Zsqrtd.im_one]; ring
  have hgcd_unit : IsUnit (gcd α β) := hrel (gcd α β) (gcd_dvd_left α β) (gcd_dvd_right α β)
  obtain ⟨w, hw⟩ := exists_associated_pow_of_mul_eq_pow hgcd_unit hprod
  obtain ⟨e, he⟩ := hw
  obtain ⟨u0, hu0⟩ := b443_g_unit_is_cube (e : GaussianInt) e.isUnit
  set z : GaussianInt := w * u0
  have hz3 : z ^ 3 = α := by
    dsimp [z]
    rw [mul_pow, hu0, he]
  refine ⟨z.re, z.im, ?_, ?_⟩
  · have hre := congrArg Zsqrtd.re hz3
    simp only [α, pow_succ, pow_zero, Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_one,
      Zsqrtd.im_one] at hre
    linarith only [hre]
  · have him := congrArg Zsqrtd.im hz3
    simp only [α, pow_succ, pow_zero, Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_one,
      Zsqrtd.im_one] at him
    linarith only [him]

private theorem b443_beal_4_4_3_odd_even {A B C : ℕ} (hA : 0 < A) (hB : 0 < B)
    (hcop : A.Coprime B) (hA_odd : A % 2 = 1) (hB_even : B % 2 = 0)
    (heq : A ^ 4 + B ^ 4 = C ^ 3) : False := by
  have hC_odd : C % 2 = 1 := by
    by_contra h
    have h0 : C % 2 = 0 := by omega
    have hC3 : C ^ 3 % 2 = 0 := by simp [Nat.pow_mod, h0]
    have hA4 : A ^ 4 % 2 = 1 := by simp [Nat.pow_mod, hA_odd]
    have hB4 : B ^ 4 % 2 = 0 := by simp [Nat.pow_mod, hB_even]
    omega
  obtain ⟨u, v, hAu, hBv⟩ := b443_gaussian_cube_parts hcop hC_odd heq
  exact b443_no_cubic_parts hA hB hcop hA_odd hB_even hAu hBv

private theorem b443_beal_4_4_3 {A B C : ℕ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (hcop : A.Coprime B) : A ^ 4 + B ^ 4 ≠ C ^ 3 := by
  have _ := hC
  intro heq
  have hA2 : A % 2 = 0 ∨ A % 2 = 1 := by omega
  have hB2 : B % 2 = 0 ∨ B % 2 = 1 := by omega
  rcases hA2 with hA_even | hA_odd <;> rcases hB2 with hB_even | hB_odd
  · have hg : 2 ∣ Nat.gcd A B := Nat.dvd_gcd (by omega) (by omega)
    rw [hcop.gcd_eq_one] at hg
    omega
  · exact b443_beal_4_4_3_odd_even (C := C) hB hA hcop.symm hB_odd hA_even (by rw [add_comm]; exact heq)
  · exact b443_beal_4_4_3_odd_even (C := C) hA hB hcop hA_odd hB_even heq
  · have hA4 : A ^ 4 % 8 = 1 := b443_mod8_pow4_odd hA_odd
    have hB4 : B ^ 4 % 8 = 1 := b443_mod8_pow4_odd hB_odd
    have hC3 : C ^ 3 % 8 = 2 := by omega
    have hC8 : C % 8 = 0 ∨ C % 8 = 1 ∨ C % 8 = 2 ∨ C % 8 = 3 ∨
        C % 8 = 4 ∨ C % 8 = 5 ∨ C % 8 = 6 ∨ C % 8 = 7 := by omega
    rcases hC8 with h | h | h | h | h | h | h | h <;>
      (have : C ^ 3 % 8 = (C % 8) ^ 3 % 8 := Nat.pow_mod C 3 8; rw [h] at this; omega)

-- Section 2: Elementary parity, coprimality, mod-16, mod-5, and cyclotomic q % 8 = 1 laws

private theorem coprime_of_pow4_add_pow4 {A B C p : ℕ} (hp : p ≠ 0)
    (hcop : A.Coprime B) (heq : A ^ 4 + B ^ 4 = C ^ p) :
    A.Coprime C ∧ B.Coprime C := by
  have aux : ∀ X Y : ℕ, X.Coprime Y → X ^ 4 + Y ^ 4 = C ^ p → X.Coprime C := by
    intro X Y hXY hE
    by_contra hnot
    obtain ⟨q, hq, hqX, hqC⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnot
    have hqX4 : q ∣ X ^ 4 := dvd_pow hqX (by decide)
    have hqCp : q ∣ C ^ p := dvd_pow hqC hp
    have hqY4 : q ∣ Y ^ 4 := by
      obtain ⟨u, hu⟩ := hqX4
      obtain ⟨v, hv⟩ := hqCp
      have huv : u ≤ v := Nat.le_of_mul_le_mul_left (show q * u ≤ q * v by omega) hq.pos
      obtain ⟨w, hw⟩ := Nat.exists_eq_add_of_le huv
      exact ⟨w, by rw [hw, mul_add] at hv; omega⟩
    have hqY : q ∣ Y := hq.dvd_of_dvd_pow hqY4
    have hqg : q ∣ X.gcd Y := Nat.dvd_gcd hqX hqY
    rw [hXY.gcd_eq_one] at hqg
    exact hq.ne_one (Nat.eq_one_of_dvd_one hqg)
  exact ⟨aux A B hcop heq, aux B A hcop.symm (by rw [add_comm]; exact heq)⟩

private theorem zmod16_pow3_eq_one :
    ∀ x : ZMod 16, x ^ 3 = 1 → x = 1 := by decide

private theorem zmod16_pow4_of_even {A : ℕ} (hA : 2 ∣ A) : (A : ZMod 16) ^ 4 = 0 := by
  obtain ⟨k, rfl⟩ := hA
  have h16 : ((2 * k) ^ 4 : ℕ) = 16 * k ^ 4 := by ring
  have h0 : (((2 * k) ^ 4 : ℕ) : ZMod 16) = 0 :=
    (ZMod.natCast_eq_zero_iff _ 16).mpr ⟨k ^ 4, h16⟩
  push_cast at h0 ⊢
  exact h0

private theorem zmod16_pow4_of_odd {B : ℕ} (hB : B % 2 = 1) : (B : ZMod 16) ^ 4 = 1 := by
  have h1 : B % 16 = 1 ∨ B % 16 = 3 ∨ B % 16 = 5 ∨ B % 16 = 7 ∨
      B % 16 = 9 ∨ B % 16 = 11 ∨ B % 16 = 13 ∨ B % 16 = 15 := by omega
  have hcast : (B : ZMod 16) = ((B % 16 : ℕ) : ZMod 16) := by
    have hm : (16 : ZMod 16) = 0 := by decide
    have h := congrArg (fun n : ℕ => (n : ZMod 16)) (Nat.div_add_mod B 16).symm
    push_cast at h
    rw [hm, zero_mul, zero_add] at h
    exact h
  rw [hcast]
  rcases h1 with h | h | h | h | h | h | h | h <;> rw [h] <;> decide

private theorem zmod16_pow_mod4_eq_three {C p : ℕ} (hp4 : 4 ≤ p) (hp3 : p % 4 = 3)
    (hC : (C : ZMod 16) ^ p = 1) : C % 16 = 1 := by
  have hC_odd : C % 2 = 1 := by
    by_contra h
    have h2C : 2 ∣ C := by omega
    have h4 : (C : ZMod 16) ^ 4 = 0 := zmod16_pow4_of_even h2C
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hp4
    rw [ht, pow_add, h4, zero_mul] at hC
    exact absurd hC (by decide)
  have hC4 : (C : ZMod 16) ^ 4 = 1 := zmod16_pow4_of_odd hC_odd
  have hp_eq : p = 4 * (p / 4) + 3 := by omega
  have hC3 : (C : ZMod 16) ^ 3 = 1 := by
    rw [hp_eq, pow_add, pow_mul, hC4, one_pow, one_mul] at hC
    exact hC
  have hC1 : (C : ZMod 16) = ((1 : ℕ) : ZMod 16) := by
    simpa using zmod16_pow3_eq_one (C : ZMod 16) hC3
  exact (ZMod.natCast_eq_natCast_iff' C 1 16).mp hC1

private theorem prime_dvd_pow4_sum_mod8 {A B C p q : ℕ} (hp : p ≠ 0)
    (hcop : A.Coprime B) (heq : A ^ 4 + B ^ 4 = C ^ p) (hC_odd : C % 2 = 1)
    (hq : q.Prime) (hqC : q ∣ C) : 17 ≤ q ∧ q % 8 = 1 := by
  have hq_ne2 : q ≠ 2 := by
    rintro rfl
    obtain ⟨k, hk⟩ := hqC
    omega
  have hq_sum : q ∣ A ^ 4 + B ^ 4 := by
    rw [heq]; exact dvd_trans hqC (dvd_pow_self C hp)
  have : Fact q.Prime := ⟨hq⟩
  have hsum0 : (A : ZMod q) ^ 4 + (B : ZMod q) ^ 4 = 0 := by
    have h := (ZMod.natCast_eq_zero_iff (A ^ 4 + B ^ 4) q).mpr hq_sum
    push_cast at h
    exact h
  have hB0 : (B : ZMod q) ≠ 0 := by
    intro hb0
    rw [hb0, zero_pow (by decide : 4 ≠ 0), add_zero] at hsum0
    have ha0 : (A : ZMod q) = 0 := by
      by_contra hne
      exact pow_ne_zero 4 hne hsum0
    have hqA : q ∣ A := (ZMod.natCast_eq_zero_iff A q).mp ha0
    have hqB : q ∣ B := (ZMod.natCast_eq_zero_iff B q).mp hb0
    have hqg : q ∣ A.gcd B := Nat.dvd_gcd hqA hqB
    rw [hcop.gcd_eq_one] at hqg
    exact hq.ne_one (Nat.eq_one_of_dvd_one hqg)
  set z : ZMod q := (A : ZMod q) / (B : ZMod q)
  have hz4 : z ^ 4 = -1 := by
    dsimp only [z]
    rw [div_pow, div_eq_iff (pow_ne_zero 4 hB0)]
    linear_combination hsum0
  have hz8 : z ^ 8 = 1 := by
    calc
      z ^ 8 = (z ^ 4) ^ 2 := by ring
      _ = (-1) ^ 2 := by rw [hz4]
      _ = 1 := by ring
  have hz_ne0 : z ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by decide : 8 ≠ 0)] at hz8
    exact zero_ne_one hz8
  have hneg1_ne1 : (-1 : ZMod q) ≠ 1 := by
    intro h
    have h2 : ((2 : ℕ) : ZMod q) = 0 := by
      push_cast
      linear_combination -h
    have hq2 : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp h2
    exact hq_ne2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hq2)
  have hdvd8 : orderOf z ∣ 8 := orderOf_dvd_of_pow_eq_one hz8
  have hndvd4 : ¬ orderOf z ∣ 4 := by
    intro h4
    have h1 : z ^ 4 = 1 := orderOf_dvd_iff_pow_eq_one.mp h4
    rw [hz4] at h1
    exact hneg1_ne1 h1
  have hord8 : orderOf z = 8 := by
    have hle : orderOf z ≤ 8 := Nat.le_of_dvd (by decide) hdvd8
    have hpos : 0 < orderOf z := orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨8, by decide, hz8⟩)
    have hcases : orderOf z = 1 ∨ orderOf z = 2 ∨ orderOf z = 4 ∨ orderOf z = 8 := by
      have : orderOf z = 1 ∨ orderOf z = 2 ∨ orderOf z = 3 ∨ orderOf z = 4 ∨
          orderOf z = 5 ∨ orderOf z = 6 ∨ orderOf z = 7 ∨ orderOf z = 8 := by omega
      rcases this with h | h | h | h | h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · rw [h] at hdvd8; exact absurd hdvd8 (by decide)
      · exact Or.inr (Or.inr (Or.inl h))
      · rw [h] at hdvd8; exact absurd hdvd8 (by decide)
      · rw [h] at hdvd8; exact absurd hdvd8 (by decide)
      · rw [h] at hdvd8; exact absurd hdvd8 (by decide)
      · exact Or.inr (Or.inr (Or.inr h))
    rcases hcases with h | h | h | h
    · exact absurd (by rw [h]; exact one_dvd 4) hndvd4
    · exact absurd (by rw [h]; decide) hndvd4
    · exact absurd (by rw [h]) hndvd4
    · exact h
  have h8q : 8 ∣ q - 1 := by
    simpa [hord8] using ZMod.orderOf_dvd_card_sub_one hz_ne0
  have hq2 : 2 ≤ q := hq.two_le
  have hq8 : q % 8 = 1 := by obtain ⟨k, hk⟩ := h8q; omega
  have hq17 : 17 ≤ q := by
    by_contra hlt
    have hq9 : q = 9 := by omega
    subst hq9
    exact absurd hq (by decide)
  exact ⟨hq17, hq8⟩

private theorem zmod5_pow4_eq : ∀ x : ZMod 5, x = 0 ∨ x ^ 4 = 1 := by decide

private theorem zmod5_pow3_eq_one : ∀ x : ZMod 5, x ^ 3 = 1 → x = 1 := by decide

private theorem zmod5_pow3_eq_two : ∀ x : ZMod 5, x ^ 3 = 2 → x = 3 := by decide

private theorem mod5_split_of_mod4_eq_three {A B C p : ℕ} (hp3 : p % 4 = 3)
    (h5C : ¬ 5 ∣ C) (heq : A ^ 4 + B ^ 4 = C ^ p) :
    (5 ∣ A * B ∧ C % 5 = 1) ∨ (¬ 5 ∣ A * B ∧ C % 5 = 3) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hC5_ne0 : (C : ZMod 5) ≠ 0 := by
    intro h0
    exact h5C ((ZMod.natCast_eq_zero_iff C 5).mp h0)
  have hC4 : (C : ZMod 5) ^ 4 = 1 := (zmod5_pow4_eq (C : ZMod 5)).resolve_left hC5_ne0
  have hp_eq : p = 4 * (p / 4) + 3 := by omega
  have hCp_eq : (C : ZMod 5) ^ p = (C : ZMod 5) ^ 3 := by
    rw [hp_eq, pow_add, pow_mul, hC4, one_pow, one_mul]
  have hmod5 : (A : ZMod 5) ^ 4 + (B : ZMod 5) ^ 4 = (C : ZMod 5) ^ 3 := by
    have h := congrArg (fun n : ℕ => (n : ZMod 5)) heq
    push_cast at h
    rw [hCp_eq] at h
    exact h
  rcases zmod5_pow4_eq (A : ZMod 5) with hA0 | hA1 <;> rcases zmod5_pow4_eq (B : ZMod 5) with hB0 | hB1
  · exfalso
    rw [hA0, hB0] at hmod5
    have h0 : (C : ZMod 5) ^ 3 = 0 := by simpa using hmod5.symm
    exact pow_ne_zero 3 hC5_ne0 h0
  · left
    have h5A : 5 ∣ A := (ZMod.natCast_eq_zero_iff A 5).mp hA0
    rw [hA0, hB1] at hmod5
    have hC3 : (C : ZMod 5) ^ 3 = 1 := by simpa using hmod5.symm
    have hC1 : (C : ZMod 5) = ((1 : ℕ) : ZMod 5) := by simpa using zmod5_pow3_eq_one _ hC3
    exact ⟨dvd_mul_of_dvd_left h5A B, (ZMod.natCast_eq_natCast_iff' C 1 5).mp hC1⟩
  · left
    have h5B : 5 ∣ B := (ZMod.natCast_eq_zero_iff B 5).mp hB0
    rw [hA1, hB0] at hmod5
    have hC3 : (C : ZMod 5) ^ 3 = 1 := by simpa using hmod5.symm
    have hC1 : (C : ZMod 5) = ((1 : ℕ) : ZMod 5) := by simpa using zmod5_pow3_eq_one _ hC3
    exact ⟨dvd_mul_of_dvd_right h5B A, (ZMod.natCast_eq_natCast_iff' C 1 5).mp hC1⟩
  · right
    have h5nAB : ¬ 5 ∣ A * B := by
      intro h5AB
      rcases (by decide : Nat.Prime 5).dvd_mul.mp h5AB with h5A | h5B
      · have h0 : (A : ZMod 5) = 0 := (ZMod.natCast_eq_zero_iff A 5).mpr h5A
        rw [h0] at hA1; exact absurd hA1 (by norm_num)
      · have h0 : (B : ZMod 5) = 0 := (ZMod.natCast_eq_zero_iff B 5).mpr h5B
        rw [h0] at hB1; exact absurd hB1 (by norm_num)
    rw [hA1, hB1] at hmod5
    have hC3 : (C : ZMod 5) ^ 3 = 2 := by
      have h2 : (1 : ZMod 5) + 1 = 2 := by norm_num
      rw [h2] at hmod5; exact hmod5.symm
    have hC3' : (C : ZMod 5) = ((3 : ℕ) : ZMod 5) := by simpa using zmod5_pow3_eq_two _ hC3
    exact ⟨h5nAB, (ZMod.natCast_eq_natCast_iff' C 3 5).mp hC3'⟩

private theorem solve_even_odd (h1 : H1) (h2 : H2) {A B C p : ℕ}
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hp7 : 7 ≤ p) (hp : p.Prime)
    (hp3 : p % 4 = 3) (hcop : A.Coprime B) (hA_even : 2 ∣ A) (hB_odd : B % 2 = 1)
    (heq : A ^ 4 + B ^ 4 = C ^ p) : False := by
  obtain ⟨hAC, hBC⟩ := coprime_of_pow4_add_pow4 hp.ne_zero hcop heq
  have hC16 : C % 16 = 1 := by
    have hmod16 : (C : ZMod 16) ^ p = 1 := by
      have h := congrArg (fun n : ℕ => (n : ZMod 16)) heq
      push_cast at h
      rw [zmod16_pow4_of_even hA_even, zmod16_pow4_of_odd hB_odd, zero_add] at h
      exact h.symm
    exact zmod16_pow_mod4_eq_three (by omega) hp3 hmod16
  have hC_odd : C % 2 = 1 := by omega
  have hC_gt1 : 1 < C := by
    by_contra hle
    have hC1 : C = 1 := by omega
    rw [hC1, one_pow] at heq
    have hA2 : 2 ≤ A := Nat.le_of_dvd hA hA_even
    have hA4 : 16 ≤ A ^ 4 := by
      calc
        16 = 2 ^ 4 := by decide
        _ ≤ A ^ 4 := Nat.pow_le_pow_left hA2 4
    omega
  have hsupp : ∀ q : ℕ, q.Prime → q ∣ C → 17 ≤ q ∧ q % 8 = 1 :=
    fun q hq hqC => prime_dvd_pow4_sum_mod8 hp.ne_zero hcop heq hC_odd hq hqC
  have h3nC : ¬ 3 ∣ C := fun h => by have := (hsupp 3 (by decide) h).1; omega
  have h5nC : ¬ 5 ∣ C := fun h => by have := (hsupp 5 (by decide) h).1; omega
  have h7nC : ¬ 7 ∣ C := fun h => by have := (hsupp 7 (by decide) h).1; omega
  have h13nC : ¬ 13 ∣ C := fun h => by have := (hsupp 13 (by decide) h).1; omega
  rcases mod5_split_of_mod4_eq_three hp3 h5nC heq with ⟨h5AB, hC5⟩ | ⟨h5nAB, hC5⟩
  · have hC80 : C % 80 = 1 := by omega
    have hC241 : 241 ≤ C := by
      by_contra hlt
      have hcases : C = 81 ∨ C = 161 := by omega
      rcases hcases with rfl | rfl
      · exact h3nC (by decide)
      · exact h7nC (by decide)
    exact h1 A B C p hA hB hC hp7 hp hp3 hcop hAC hBC hA_even hB_odd h5AB
      hC80 hC241 h13nC hsupp heq
  · have hC80 : C % 80 = 33 := by omega
    have hC113 : 113 ≤ C := by
      by_contra hlt
      have hC33 : C = 33 := by omega
      subst hC33
      exact h3nC (by decide)
    exact h2 A B C p hA hB hC hp7 hp hp3 hcop hAC hBC hA_even hB_odd h5nAB
      hC80 hC113 h13nC hsupp heq

end Helpers

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H1_R1_H4_R1.H2 := by
  intro h1 h2 A B C p hA hB hC hp2 hp hcop hp3 heq
  have hA_pos : 0 < A := Nat.pos_of_ne_zero hA
  have hB_pos : 0 < B := Nat.pos_of_ne_zero hB
  have hC_pos : 0 < C := Nat.pos_of_ne_zero hC
  by_cases hp_eq3 : p = 3
  · rw [hp_eq3] at heq
    exact b443_beal_4_4_3 hA_pos hB_pos hC_pos hcop heq
  have hp7 : 7 ≤ p := by omega
  have hA2 : A % 2 = 0 ∨ A % 2 = 1 := by omega
  have hB2 : B % 2 = 0 ∨ B % 2 = 1 := by omega
  rcases hA2 with hA_even | hA_odd <;> rcases hB2 with hB_even | hB_odd
  · have h2g : 2 ∣ A.gcd B := Nat.dvd_gcd ⟨A / 2, by omega⟩ ⟨B / 2, by omega⟩
    rw [hcop.gcd_eq_one] at h2g
    omega
  · exact solve_even_odd h1 h2 hA_pos hB_pos hC_pos hp7 hp hp3 hcop ⟨A / 2, by omega⟩ hB_odd heq
  · exact solve_even_odd h1 h2 hB_pos hA_pos hC_pos hp7 hp hp3 hcop.symm ⟨B / 2, by omega⟩ hA_odd
      (by rw [add_comm]; exact heq)
  · exfalso
    have hA4 : A ^ 4 % 8 = 1 := b443_mod8_pow4_odd hA_odd
    have hB4 : B ^ 4 % 8 = 1 := b443_mod8_pow4_odd hB_odd
    have hCp8 : C ^ p % 8 = 2 := by omega
    have hC_even : C % 2 = 0 := by
      by_contra hodd
      have h1' : C % 2 = 1 := by omega
      have hCp2 : C ^ p % 2 = 1 := by rw [Nat.pow_mod, h1', one_pow]; rfl
      omega
    obtain ⟨m, hm⟩ : ∃ m : ℕ, C = 2 * m := ⟨C / 2, by omega⟩
    have h8Cp : 8 ∣ C ^ p := by
      have h23 : 2 ^ 3 ∣ 2 ^ p := pow_dvd_pow 2 (by omega)
      have h2p : 2 ^ p ∣ C ^ p := by rw [hm, mul_pow]; exact dvd_mul_right (2 ^ p) (m ^ p)
      exact dvd_trans h23 h2p
    obtain ⟨q, hq⟩ := h8Cp
    omega

end OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H1_R1_H4_R1_H2_R2
