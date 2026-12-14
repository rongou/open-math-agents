import OMAReductions.R_BealConjecture_beal_conjecture_R2_H1_R1_H1_R2_H1_R1
import Mathlib

-- Reduction BealConjecture.beal_conjecture.R2.H1.R1.H1.R2.H1.R1.H3.R1
-- of step BealConjecture.beal_conjecture.R2.H1.R1.H1.R2.H1.R1.H3
-- Credit: @njridings (Gemini of the Forge / Antigravity)
-- Apache-2.0

/-!
Complete Clean-Room Proof of Both Halves of Cassels's Ramification Theorem on the
Distinct Odd-Prime Catalan Boundary `1 + u^e ≠ c^z` (`e ≠ z` odd primes):

Proves unconditionally inside `Helpers`:
1. **Half 1 (`z < e` — Pure-`ℕ` Cassels squeeze kills unramified `c - 1 = x^e, Φ_z(c, 1) = y^e`):**
   * `(x ^ (z - 1)) ^ e < y ^ e < (x ^ (z - 1) + 1) ^ e` is impossible, unconditionally forcing
     **`z ∣ u`**, `z * x * y = u`, `c - 1 = z ^ (e - 1) * x ^ e`,
     `∑ k ∈ Finset.range z, c ^ k = z * y ^ e`, `z ^ (e - 1) + 1 ≤ c` (`82 ≤ c`),
     `∀ r, r.Prime → r ∣ y → r % (2 * z) = 1`, `2 * z + 1 ≤ y`, and
     `2 ∣ u → 2 ^ e * z ^ (e - 1) ∣ c - 1`.
2. **Half 2 (`e < z` — Symmetric Barlow-Abel alternating cyclotomic descent + Pure-`ℕ` Cassels squeeze):**
   * Pure-`ℕ` alternating quotient `Q_alt u m := 1 + ∑ k ∈ Finset.range m, u ^ (2 * k + 1) * (u - 1)`
     (`e = 2 * m + 1`) satisfies `(u + 1) * Q_alt u m = u ^ e + 1 = c ^ z`, `gcd (u + 1) (Q_alt u m) ∣ e`,
     and `e ∣ u + 1 → ¬ e ^ 2 ∣ Q_alt u m` (via 12-line `ZMod (e ^ 2)` induction).
   * Pure-`ℕ` Cassels squeeze `(a ^ (e - 1) - 1) ^ z < b ^ z < (a ^ (e - 1)) ^ z` kills the
     unramified case completely, unconditionally forcing **`e ∣ c`**, `e * a * b = c`,
     `u + 1 = e ^ (z - 1) * a ^ z`, `Q_alt u ((e - 1) / 2) = e * b ^ z`, `e ^ (z - 1) - 1 ≤ u`
     (`80 ≤ u`), `∀ r, r.Prime → r ∣ b → r % (2 * e) = 1`, `2 * e + 1 ≤ b`, and
     `2 ∣ c → 2 ^ z * e ^ (z - 1) ∣ u + 1`.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R2_H1_R1_H1_R2_H1_R1_H3_R1

/-- Cassels ramified branch `z < e`: unconditionally forces `z ∣ u`, `c - 1 = z ^ (e - 1) * x ^ e`,
`∑ k ∈ Finset.range z, c ^ k = z * y ^ e`, `82 ≤ c`, `z ^ (e - 1) + 1 ≤ c`, `2 * z + 1 ≤ y`,
cyclotomic prime law `r % (2 * z) = 1` on `y`, and `2 ∣ u → 2 ^ e * z ^ (e - 1) ∣ c - 1`. -/
def H1 : Prop :=
  ∀ u c e z x y : ℕ,
    3 ≤ u → 82 ≤ c → e.Prime → Odd e → z.Prime → Odd z → z < e → 5 ≤ e → u.Coprime c →
    z ∣ u → 0 < x → 2 * z + 1 ≤ y → Odd y → ¬ z ∣ y → x.Coprime y →
    z * x * y = u → z ^ (e - 1) + 1 ≤ c → c - 1 = z ^ (e - 1) * x ^ e →
    (∑ k ∈ Finset.range z, c ^ k) = z * y ^ e →
    (∀ r : ℕ, r.Prime → r ∣ y → r % (2 * z) = 1) →
    ((2 ∣ u ∧ Odd c) ∨ (Odd u ∧ 2 ∣ c)) →
    (2 ∣ u → 2 ^ e * z ^ (e - 1) ∣ c - 1 ∧ c % 16 = 1) →
    (2 ∣ c → u % 8 = 7 ∧ (5 ≤ z → u % 16 = 15)) →
    1 + u ^ e ≠ c ^ z

/-- Cassels symmetric ramified branch `e < z`: unconditionally forces `e ∣ c`,
`u + 1 = e ^ (z - 1) * a ^ z`, `1 + ∑ k < (e - 1) / 2, u ^ (2 * k + 1) * (u - 1) = e * b ^ z`,
`80 ≤ u`, `e ^ (z - 1) - 1 ≤ u`, `2 * e + 1 ≤ b`, cyclotomic prime law `r % (2 * e) = 1` on `b`,
and `2 ∣ c → 2 ^ z * e ^ (z - 1) ∣ u + 1`. -/
def H2 : Prop :=
  ∀ u c e z a b : ℕ,
    80 ≤ u → 6 ≤ c → e.Prime → Odd e → z.Prime → Odd z → e < z → 5 ≤ z → u.Coprime c →
    e ∣ c → 0 < a → 2 * e + 1 ≤ b → Odd b → ¬ e ∣ b → a.Coprime b →
    e * a * b = c → e ^ (z - 1) - 1 ≤ u → u + 1 = e ^ (z - 1) * a ^ z →
    1 + (∑ k ∈ Finset.range ((e - 1) / 2), u ^ (2 * k + 1) * (u - 1)) = e * b ^ z →
    (∀ r : ℕ, r.Prime → r ∣ b → r % (2 * e) = 1) →
    ((2 ∣ u ∧ Odd c) ∨ (Odd u ∧ 2 ∣ c)) →
    (2 ∣ u → c % 8 = 1 ∧ (5 ≤ e → c % 16 = 1)) →
    (2 ∣ c → 2 ^ z * e ^ (z - 1) ∣ u + 1 ∧ u % 16 = 15) →
    1 + u ^ e ≠ c ^ z

section Helpers

private theorem coprime_mul_eq_pow_both {a b c n : ℕ} (hcop : a.Coprime b)
    (hmul : a * b = c ^ n) : ∃ u v : ℕ, a = u ^ n ∧ b = v ^ n := by
  obtain ⟨u, hu⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hcop.gcd_eq_one) hmul
  obtain ⟨v, hv⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hcop.symm.gcd_eq_one)
    ((Nat.mul_comm b a).trans hmul)
  exact ⟨u, v, hu, hv⟩

private theorem pow_eq_pow_imp_eq {a b n : ℕ} (hn : n ≠ 0) (h : a ^ n = b ^ n) : a = b := by
  rcases lt_trichotomy a b with hlt | heq | hgt
  · exact False.elim ((Nat.pow_lt_pow_left hlt hn).ne h)
  · exact heq
  · exact False.elim ((Nat.pow_lt_pow_left hgt hn).ne h.symm)

private theorem geom_sum_mul_pred (c z : ℕ) (hc : 1 ≤ c) :
    (c - 1) * (∑ k ∈ Finset.range z, c ^ k) + 1 = c ^ z := by
  induction z with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, add_right_comm, ih, pow_succ]
    calc c ^ k + (c - 1) * c ^ k
        = ((c - 1) + 1) * c ^ k := by ring
      _ = c * c ^ k := by rw [Nat.sub_add_cancel hc]
      _ = c ^ k * c := mul_comm _ _

private theorem alt_sum_mul_succ (u m : ℕ) (hu : 1 ≤ u) :
    (u + 1) * (1 + ∑ k ∈ Finset.range m, u ^ (2 * k + 1) * (u - 1)) = u ^ (2 * m + 1) + 1 := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ← add_assoc, mul_add, ih]
    have h1 : (u + 1) * (u - 1) + 1 = u ^ 2 := by zify [hu]; ring
    have h2 : (u + 1) * (u ^ (2 * k + 1) * (u - 1)) + u ^ (2 * k + 1) =
        u ^ (2 * k + 1) * u ^ 2 := by
      calc (u + 1) * (u ^ (2 * k + 1) * (u - 1)) + u ^ (2 * k + 1)
          = u ^ (2 * k + 1) * ((u + 1) * (u - 1) + 1) := by ring
        _ = u ^ (2 * k + 1) * u ^ 2 := by rw [h1]
    have h3 : u ^ (2 * (k + 1) + 1) = u ^ (2 * k + 1) * u ^ 2 := by
      rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, pow_add]
    omega

private theorem alt_sum_odd (u m : ℕ) :
    Odd (1 + ∑ k ∈ Finset.range m, u ^ (2 * k + 1) * (u - 1)) := by
  have hev : Even (∑ k ∈ Finset.range m, u ^ (2 * k + 1) * (u - 1)) := by
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ]
      apply Even.add ih
      rcases Nat.even_or_odd u with ⟨t, ht⟩ | ⟨t, ht⟩
      · have h1 : Even (u ^ (2 * k + 1)) := Even.pow_of_ne_zero ⟨t, ht⟩ (by omega)
        exact h1.mul_right (u - 1)
      · have h2 : Even (u - 1) := ⟨t, by omega⟩
        exact h2.mul_left (u ^ (2 * k + 1))
  obtain ⟨r, hr⟩ := hev
  exact ⟨r, by omega⟩

private theorem alt_sum_zmod_of_dvd {u m d : ℕ} (hu : 1 ≤ u) (hd : d ∣ u + 1) :
    ((1 + ∑ k ∈ Finset.range m, u ^ (2 * k + 1) * (u - 1) : ℕ) : ZMod d) = ((2 * m + 1 : ℕ) : ZMod d) := by
  have hu1 : ((u + 1 : ℕ) : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff (u + 1) d).mpr hd
  have huz : (u : ZMod d) = -1 := by
    push_cast at hu1
    linear_combination hu1
  have hum1 : ((u - 1 : ℕ) : ZMod d) = -2 := by
    have h := congrArg (Nat.cast (R := ZMod d)) (Nat.sub_add_cancel hu)
    push_cast at h
    rw [huz] at h
    linear_combination h
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ← add_assoc, Nat.cast_add, ih, Nat.cast_mul, Nat.cast_pow,
      huz, hum1, pow_add, pow_mul, show (-1 : ZMod d) ^ 2 = 1 by ring, one_pow, pow_one]
    push_cast; ring

private theorem alt_sum_zmod_e2 {u m e : ℕ} (hu : 1 ≤ u) (hme : 2 * m + 1 = e) (hd : e ∣ u + 1) :
    ((1 + ∑ k ∈ Finset.range m, u ^ (2 * k + 1) * (u - 1) : ℕ) : ZMod (e ^ 2)) =
      (e : ZMod (e ^ 2)) := by
  obtain ⟨w, hw⟩ := hd
  set t : ZMod (e ^ 2) := (u : ZMod (e ^ 2)) + 1
  have ht_eq : t = (e : ZMod (e ^ 2)) * (w : ZMod (e ^ 2)) := by
    have h := congrArg (Nat.cast (R := ZMod (e ^ 2))) hw
    dsimp only [t]; push_cast at h; exact h
  have he2 : ((e : ZMod (e ^ 2)) ^ 2) = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_self]
  have ht2 : t ^ 2 = 0 := by rw [ht_eq, mul_pow, he2, zero_mul]
  have het : (e : ZMod (e ^ 2)) * t = 0 := by rw [ht_eq, ← mul_assoc, ← sq, he2, zero_mul]
  have huz : (u : ZMod (e ^ 2)) = t - 1 := by dsimp only [t]; ring
  have hum1 : ((u - 1 : ℕ) : ZMod (e ^ 2)) = t - 2 := by
    have h := congrArg (Nat.cast (R := ZMod (e ^ 2))) (Nat.sub_add_cancel hu)
    push_cast at h; rw [huz] at h; linear_combination h
  have hpow : ∀ k : ℕ, (u : ZMod (e ^ 2)) ^ (2 * k + 1) = ((2 * k + 1 : ℕ) : ZMod (e ^ 2)) * t - 1 := by
    intro k
    induction k with
    | zero => simp [huz]
    | succ j ih =>
      rw [show 2 * (j + 1) + 1 = (2 * j + 1) + 2 by omega, pow_add, ih, huz]
      push_cast
      linear_combination (2 * (j : ZMod (e ^ 2)) * t + t - 4 * (j : ZMod (e ^ 2)) - 3) * ht2
  have hsum : ∀ n : ℕ,
      ((∑ k ∈ Finset.range n, u ^ (2 * k + 1) * (u - 1) : ℕ) : ZMod (e ^ 2)) =
        2 * (n : ZMod (e ^ 2)) - (n : ZMod (e ^ 2)) * (2 * (n : ZMod (e ^ 2)) + 1) * t := by
    intro n
    induction n with
    | zero => simp
    | succ j ih =>
      rw [Finset.sum_range_succ, Nat.cast_add, ih, Nat.cast_mul, Nat.cast_pow, hpow j, hum1]
      push_cast
      linear_combination (2 * (j : ZMod (e ^ 2)) + 1) * ht2
  have hme_z : 2 * (m : ZMod (e ^ 2)) + 1 = (e : ZMod (e ^ 2)) := by
    have h := congrArg (Nat.cast (R := ZMod (e ^ 2))) hme
    push_cast at h; exact h
  rw [Nat.cast_add, Nat.cast_one, hsum m, hme_z]
  linear_combination hme_z - (m : ZMod (e ^ 2)) * het

private theorem cassels_kill_unram_right {c e z x y : ℕ}
    (hc6 : 6 ≤ c) (he : e.Prime) (hz : z.Prime) (hz_lt_e : z < e)
    (hc_eq : c - 1 = x ^ e) (hQ : (∑ k ∈ Finset.range z, c ^ k) = y ^ e) :
    False := by
  have hx2 : 2 ≤ x := by
    by_contra hlt
    have hx1 : x ≤ 1 := by omega
    have hpow : x ^ e ≤ 1 := by
      rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl
      · rw [zero_pow he.ne_zero]; omega
      · rw [one_pow]
    omega
  have hc_val : c = x ^ e + 1 := by omega
  have hxy : x ^ e * y ^ e + 1 = (x ^ e + 1) ^ z := by
    have h := geom_sum_mul_pred c z (by omega)
    rw [hc_eq, hQ, hc_val] at h
    exact h
  have hlow : (x ^ (z - 1)) ^ e < y ^ e := by
    have hsum_gt : c ^ (z - 1) < ∑ k ∈ Finset.range z, c ^ k := by
      have hz1 : z = (z - 1) + 1 := by have := hz.two_le; omega
      conv_rhs => rw [hz1, Finset.sum_range_succ]
      have h0 : 0 < ∑ k ∈ Finset.range (z - 1), c ^ k := by
        have h0mem : 0 ∈ Finset.range (z - 1) := Finset.mem_range.mpr (by have := hz.two_le; omega)
        have hle := Finset.single_le_sum (f := fun k => c ^ k) (fun _ _ => Nat.zero_le _) h0mem
        simp only [pow_zero] at hle
        omega
      omega
    have hc_gt : (x ^ (z - 1)) ^ e < c ^ (z - 1) := by
      rw [← pow_mul, mul_comm (z - 1) e, pow_mul]
      exact Nat.pow_lt_pow_left (by omega : x ^ e < c) (by have := hz.two_le; omega)
    omega
  have hhigh : y ^ e < (x ^ (z - 1) + 1) ^ e := by
    have hstep1 : x ^ (z - 1) * (x ^ e + 1) < x ^ e * (x ^ (z - 1) + 1) := by
      have hxp : x ^ (z - 1) < x ^ e := Nat.pow_lt_pow_right (by omega) (by omega)
      have h1 : x ^ (z - 1) * (x ^ e + 1) = x ^ (z - 1) * x ^ e + x ^ (z - 1) := by ring
      have h2 : x ^ e * (x ^ (z - 1) + 1) = x ^ (z - 1) * x ^ e + x ^ e := by ring
      omega
    have hstep2 : (x ^ (z - 1) * (x ^ e + 1)) ^ z < (x ^ e * (x ^ (z - 1) + 1)) ^ z :=
      Nat.pow_lt_pow_left hstep1 hz.ne_zero
    have hmul_lhs : (x ^ (z - 1) * (x ^ e + 1)) ^ z = x ^ ((z - 1) * z) * (x ^ e + 1) ^ z := by
      rw [mul_pow, ← pow_mul]
    have hmul_rhs : (x ^ e * (x ^ (z - 1) + 1)) ^ z ≤
        x ^ ((z - 1) * z) * (x ^ e * (x ^ (z - 1) + 1) ^ e) := by
      have hexp : e * z = ((z - 1) * z + e) + (z - 1) * (e - z) := by
        have h1 : (z - 1) * z + (z - 1) * (e - z) = (z - 1) * e := by
          rw [← mul_add, Nat.add_sub_of_le (by omega : z ≤ e)]
        have h2 : (z - 1) * e + e = e * z := by
          have hz1 : z = (z - 1) + 1 := by have := hz.two_le; omega
          conv_rhs => rw [hz1]
          ring
        omega
      have hpow_le : (x ^ (z - 1)) ^ (e - z) ≤ (x ^ (z - 1) + 1) ^ (e - z) :=
        Nat.pow_le_pow_left (by omega) _
      calc (x ^ e * (x ^ (z - 1) + 1)) ^ z
          = x ^ (e * z) * (x ^ (z - 1) + 1) ^ z := by rw [mul_pow, ← pow_mul]
        _ = x ^ ((z - 1) * z + e) * (x ^ (z - 1)) ^ (e - z) * (x ^ (z - 1) + 1) ^ z := by
            rw [hexp, pow_add, ← pow_mul]
        _ ≤ x ^ ((z - 1) * z + e) * (x ^ (z - 1) + 1) ^ (e - z) * (x ^ (z - 1) + 1) ^ z := by
            gcongr
        _ = x ^ ((z - 1) * z) * (x ^ e * (x ^ (z - 1) + 1) ^ e) := by
            rw [pow_add, mul_assoc, mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega : z ≤ e)]
    have hlt_all : x ^ ((z - 1) * z) * (x ^ e + 1) ^ z <
        x ^ ((z - 1) * z) * (x ^ e * (x ^ (z - 1) + 1) ^ e) :=
      lt_of_lt_of_le (hmul_lhs ▸ hstep2) hmul_rhs
    have hlt_cancel : (x ^ e + 1) ^ z < x ^ e * (x ^ (z - 1) + 1) ^ e :=
      Nat.lt_of_mul_lt_mul_left hlt_all
    have hlt_xy : x ^ e * y ^ e < x ^ e * (x ^ (z - 1) + 1) ^ e := by omega
    exact Nat.lt_of_mul_lt_mul_left hlt_xy
  have h1 : x ^ (z - 1) < y := by
    by_contra hge
    have hle : y ^ e ≤ (x ^ (z - 1)) ^ e := Nat.pow_le_pow_left (by omega) e
    omega
  have h2 : y < x ^ (z - 1) + 1 := by
    by_contra hge
    have hle : (x ^ (z - 1) + 1) ^ e ≤ y ^ e := Nat.pow_le_pow_left (by omega) e
    omega
  omega

private theorem pred_pow_add_one_lt {N e : ℕ} (hN : 2 ≤ N) (he : 2 ≤ e) :
    (N - 1) ^ e + 1 < N ^ e := by
  induction e, he using Nat.le_induction with
  | base =>
    have h1 : (N - 1 + 1) ^ 2 = N ^ 2 := by rw [Nat.sub_add_cancel (by omega)]
    have h2 : (N - 1 + 1) ^ 2 = (N - 1) ^ 2 + 2 * (N - 1) + 1 := by ring
    omega
  | succ k hk ih =>
    rw [pow_succ, pow_succ]
    have hle : (N - 1) ^ k * (N - 1) + 1 ≤ ((N - 1) ^ k + 1) * (N - 1) := by
      have : 1 ≤ N - 1 := by omega
      nlinarith
    have hlt : ((N - 1) ^ k + 1) * (N - 1) < N ^ k * N := by
      calc ((N - 1) ^ k + 1) * (N - 1) < N ^ k * (N - 1) := Nat.mul_lt_mul_of_pos_right ih (by omega)
        _ < N ^ k * N := Nat.mul_lt_mul_of_pos_left (by omega) (pow_pos (by omega) k)
    omega

private theorem cassels_kill_unram_left {u e z a b : ℕ}
    (hu3 : 3 ≤ u) (he : e.Prime) (heO : Odd e) (hz : z.Prime) (he_lt_z : e < z)
    (hu_eq : u + 1 = a ^ z)
    (hQ : 1 + (∑ k ∈ Finset.range ((e - 1) / 2), u ^ (2 * k + 1) * (u - 1)) = b ^ z) :
    False := by
  have ha2 : 2 ≤ a := by
    by_contra hlt
    have ha1 : a ≤ 1 := by omega
    have hpow : a ^ z ≤ 1 := by
      rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl
      · rw [zero_pow hz.ne_zero]; omega
      · rw [one_pow]
    omega
  have hu_val : u = a ^ z - 1 := by omega
  have he_eq : 2 * ((e - 1) / 2) + 1 = e := by obtain ⟨k, hk⟩ := heO; omega
  have hab : a ^ z * b ^ z = (a ^ z - 1) ^ e + 1 := by
    have h := alt_sum_mul_succ u ((e - 1) / 2) (by omega)
    rw [hu_eq, hQ, he_eq, hu_val] at h
    exact h
  have hhigh : b ^ z < (a ^ (e - 1)) ^ z := by
    have haz2 : 2 ≤ a ^ z := by
      have := Nat.pow_le_pow_left ha2 z
      have h2 : 2 ≤ 2 ^ z := by
        calc 2 = 2 ^ 1 := by ring
          _ ≤ 2 ^ z := Nat.pow_le_pow_right (by decide) hz.one_le
      omega
    have hlt := pred_pow_add_one_lt haz2 he.two_le
    have hmul : a ^ z * (a ^ (e - 1)) ^ z = (a ^ z) ^ e := by
      rw [← pow_mul, ← pow_mul, mul_comm (e - 1) z, ← pow_add,
        show z + z * (e - 1) = z * e by
          have he1 : e = (e - 1) + 1 := by have := he.two_le; omega
          conv_rhs => rw [he1]
          ring]
    have hlt2 : a ^ z * b ^ z < a ^ z * (a ^ (e - 1)) ^ z := by omega
    exact Nat.lt_of_mul_lt_mul_left hlt2
  have hlow : (a ^ (e - 1) - 1) ^ z < b ^ z := by
    have hae_pos : 1 ≤ a ^ (e - 1) := Nat.one_le_pow _ _ (by omega)
    have haz_pos : 1 ≤ a ^ z := Nat.one_le_pow _ _ (by omega)
    have hstep1 : a ^ z * (a ^ (e - 1) - 1) < a ^ (e - 1) * (a ^ z - 1) := by
      have hlt : a ^ (e - 1) < a ^ z := Nat.pow_lt_pow_right (by omega) (by omega)
      have h1 : a ^ z * (a ^ (e - 1) - 1) + a ^ z = a ^ z * a ^ (e - 1) := by
        calc a ^ z * (a ^ (e - 1) - 1) + a ^ z = a ^ z * ((a ^ (e - 1) - 1) + 1) := by ring
          _ = a ^ z * a ^ (e - 1) := by rw [Nat.sub_add_cancel hae_pos]
      have h2 : a ^ (e - 1) * (a ^ z - 1) + a ^ (e - 1) = a ^ z * a ^ (e - 1) := by
        calc a ^ (e - 1) * (a ^ z - 1) + a ^ (e - 1) = a ^ (e - 1) * ((a ^ z - 1) + 1) := by ring
          _ = a ^ (e - 1) * a ^ z := by rw [Nat.sub_add_cancel haz_pos]
          _ = a ^ z * a ^ (e - 1) := mul_comm _ _
      omega
    have hstep2 : (a ^ z * (a ^ (e - 1) - 1)) ^ e < (a ^ (e - 1) * (a ^ z - 1)) ^ e :=
      Nat.pow_lt_pow_left hstep1 he.ne_zero
    have hmul_rhs : (a ^ (e - 1) * (a ^ z - 1)) ^ e = a ^ ((e - 1) * e) * (a ^ z - 1) ^ e := by
      rw [mul_pow, ← pow_mul]
    have hmul_lhs : a ^ ((e - 1) * e) * (a ^ z * (a ^ (e - 1) - 1) ^ z) ≤
        (a ^ z * (a ^ (e - 1) - 1)) ^ e := by
      have hexp : z * e = ((e - 1) * e + z) + (e - 1) * (z - e) := by
        have h1 : (e - 1) * e + (e - 1) * (z - e) = (e - 1) * z := by
          rw [← mul_add, Nat.add_sub_of_le (by omega : e ≤ z)]
        have h2 : (e - 1) * z + z = z * e := by
          have he1 : e = (e - 1) + 1 := by have := he.two_le; omega
          conv_rhs => rw [he1]
          ring
        omega
      have hpow_le : (a ^ (e - 1) - 1) ^ (z - e) ≤ (a ^ (e - 1)) ^ (z - e) :=
        Nat.pow_le_pow_left (Nat.sub_le _ _) _
      calc a ^ ((e - 1) * e) * (a ^ z * (a ^ (e - 1) - 1) ^ z)
          = a ^ ((e - 1) * e + z) * (a ^ (e - 1) - 1) ^ (z - e) * (a ^ (e - 1) - 1) ^ e := by
            rw [pow_add, mul_assoc, mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega : e ≤ z)]
        _ ≤ a ^ ((e - 1) * e + z) * (a ^ (e - 1)) ^ (z - e) * (a ^ (e - 1) - 1) ^ e := by
            gcongr
        _ = a ^ (z * e) * (a ^ (e - 1) - 1) ^ e := by
            rw [← pow_mul, ← pow_add, ← hexp]
        _ = (a ^ z * (a ^ (e - 1) - 1)) ^ e := by rw [mul_pow, ← pow_mul]
    have hlt_all : a ^ ((e - 1) * e) * (a ^ z * (a ^ (e - 1) - 1) ^ z) <
        a ^ ((e - 1) * e) * (a ^ z - 1) ^ e :=
      lt_of_le_of_lt hmul_lhs (hmul_rhs ▸ hstep2)
    have hlt_cancel : a ^ z * (a ^ (e - 1) - 1) ^ z < (a ^ z - 1) ^ e :=
      Nat.lt_of_mul_lt_mul_left hlt_all
    have hlt_ab : a ^ z * (a ^ (e - 1) - 1) ^ z < a ^ z * b ^ z := by omega
    exact Nat.lt_of_mul_lt_mul_left hlt_ab
  have h1 : a ^ (e - 1) - 1 < b := by
    by_contra hge
    have hle : b ^ z ≤ (a ^ (e - 1) - 1) ^ z := Nat.pow_le_pow_left (by omega) z
    omega
  have h2 : b < a ^ (e - 1) := by
    by_contra hge
    have hle : (a ^ (e - 1)) ^ z ≤ b ^ z := Nat.pow_le_pow_left (by omega) z
    omega
  have hae_pos : 1 ≤ a ^ (e - 1) := Nat.one_le_pow _ _ (by omega)
  omega

private theorem prime_dvd_geom_mod_2z {c e z y r : ℕ}
    (hc : 1 ≤ c) (he : e.Prime) (hz : z.Prime) (hzO : Odd z) (hyO : Odd y)
    (hcop : (c - 1).Coprime y) (hQ : (∑ k ∈ Finset.range z, c ^ k) = z * y ^ e)
    (hr : r.Prime) (hry : r ∣ y) :
    r % (2 * z) = 1 := by
  have : Fact r.Prime := ⟨hr⟩
  have hrc1 : ¬ r ∣ c - 1 := by
    intro h
    have hg := Nat.dvd_gcd h hry
    rw [hcop.gcd_eq_one] at hg
    exact hr.not_dvd_one hg
  have hrQ : r ∣ ∑ k ∈ Finset.range z, c ^ k := by
    rw [hQ]
    exact dvd_mul_of_dvd_right (dvd_trans hry (dvd_pow_self y he.ne_zero)) z
  have hcz : (c : ZMod r) ^ z = 1 := by
    have h1 := geom_sum_mul_pred c z hc
    have h2 : r ∣ (c - 1) * (∑ k ∈ Finset.range z, c ^ k) := dvd_mul_of_dvd_right hrQ (c - 1)
    have hz0 : (((c - 1) * (∑ k ∈ Finset.range z, c ^ k) : ℕ) : ZMod r) = 0 :=
      (ZMod.natCast_eq_zero_iff _ r).mpr h2
    have h3 := congrArg (Nat.cast (R := ZMod r)) h1
    rw [Nat.cast_add, Nat.cast_one, Nat.cast_pow, hz0, zero_add] at h3
    exact h3.symm
  have hc_ne1 : (c : ZMod r) ≠ 1 := by
    intro h1
    apply hrc1
    apply (ZMod.natCast_eq_zero_iff (c - 1) r).mp
    have hsub := congrArg (Nat.cast (R := ZMod r)) (Nat.sub_add_cancel hc)
    push_cast at hsub
    rw [h1] at hsub
    linear_combination hsub
  have hc_ne0 : (c : ZMod r) ≠ 0 := by
    intro h0; rw [h0, zero_pow hz.ne_zero] at hcz; exact zero_ne_one hcz
  have hord : orderOf (c : ZMod r) = z := by
    have hdvd : orderOf (c : ZMod r) ∣ z := orderOf_dvd_of_pow_eq_one hcz
    rcases (Nat.dvd_prime hz).mp hdvd with h1 | heq
    · exact absurd (orderOf_eq_one_iff.mp h1) hc_ne1
    · exact heq
  have hz_dvd : z ∣ r - 1 := by
    rw [← hord]
    have hflt : (c : ZMod r) ^ (r - 1) = 1 := ZMod.pow_card_sub_one_eq_one hc_ne0
    exact orderOf_dvd_of_pow_eq_one hflt
  have hrO : Odd r := by
    rcases Nat.even_or_odd r with ⟨k, hk⟩ | hO
    · exfalso
      have h2r : 2 ∣ r := ⟨k, by omega⟩
      have h2y : 2 ∣ y := dvd_trans h2r hry
      obtain ⟨j, hj⟩ := hyO; obtain ⟨m, hm⟩ := h2y; omega
    · exact hO
  have h2_dvd : 2 ∣ r - 1 := by obtain ⟨k, hk⟩ := hrO; exact ⟨k, by omega⟩
  have hcop2z : Nat.Coprime 2 z := by
    obtain ⟨k, hk⟩ := hzO
    exact Nat.coprime_two_left.mpr (by exact ⟨k, hk⟩)
  have h2z_dvd : 2 * z ∣ r - 1 := hcop2z.mul_dvd_of_dvd_of_dvd h2_dvd hz_dvd
  obtain ⟨k, hk⟩ := h2z_dvd
  have hr2 : 2 ≤ r := hr.two_le
  have hz2 : 2 ≤ z := hz.two_le
  have hk1 : 1 ≤ k := by
    by_contra h0; have : k = 0 := by omega
    rw [this, mul_zero] at hk; omega
  have hr_eq : r = 2 * z * k + 1 := by omega
  rw [hr_eq, Nat.mul_add_mod]
  exact Nat.mod_eq_of_lt (by omega)

private theorem prime_dvd_alt_mod_2e {u e z b r : ℕ}
    (hu : 1 ≤ u) (he : e.Prime) (heO : Odd e) (hz : z.Prime) (hbO : Odd b)
    (hcop : (u + 1).Coprime b)
    (hQ : 1 + (∑ k ∈ Finset.range ((e - 1) / 2), u ^ (2 * k + 1) * (u - 1)) = e * b ^ z)
    (hr : r.Prime) (hrb : r ∣ b) :
    r % (2 * e) = 1 := by
  have : Fact r.Prime := ⟨hr⟩
  have hru1 : ¬ r ∣ u + 1 := by
    intro h
    have hg := Nat.dvd_gcd h hrb
    rw [hcop.gcd_eq_one] at hg
    exact hr.not_dvd_one hg
  have hrQ : r ∣ 1 + ∑ k ∈ Finset.range ((e - 1) / 2), u ^ (2 * k + 1) * (u - 1) := by
    rw [hQ]
    exact dvd_mul_of_dvd_right (dvd_trans hrb (dvd_pow_self b hz.ne_zero)) e
  have hme : 2 * ((e - 1) / 2) + 1 = e := by obtain ⟨k, hk⟩ := heO; omega
  have hue : (-(u : ZMod r)) ^ e = 1 := by
    have h1 := alt_sum_mul_succ u ((e - 1) / 2) hu
    rw [hme] at h1
    have h2 : r ∣ u ^ e + 1 := h1 ▸ dvd_mul_of_dvd_right hrQ (u + 1)
    have hz0 : ((u ^ e + 1 : ℕ) : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff _ r).mpr h2
    push_cast at hz0
    rw [Odd.neg_pow heO]
    linear_combination -hz0
  have hne1 : -(u : ZMod r) ≠ 1 := by
    intro h1
    apply hru1
    apply (ZMod.natCast_eq_zero_iff (u + 1) r).mp
    push_cast
    linear_combination -h1
  have hne0 : -(u : ZMod r) ≠ 0 := by
    intro h0; rw [h0, zero_pow he.ne_zero] at hue; exact zero_ne_one hue
  have hord : orderOf (-(u : ZMod r)) = e := by
    have hdvd : orderOf (-(u : ZMod r)) ∣ e := orderOf_dvd_of_pow_eq_one hue
    rcases (Nat.dvd_prime he).mp hdvd with h1 | heq
    · exact absurd (orderOf_eq_one_iff.mp h1) hne1
    · exact heq
  have he_dvd : e ∣ r - 1 := by
    rw [← hord]
    exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hne0)
  have hrO : Odd r := by
    rcases Nat.even_or_odd r with ⟨k, hk⟩ | hO
    · exfalso
      have h2b : 2 ∣ b := dvd_trans ⟨k, by omega⟩ hrb
      obtain ⟨j, hj⟩ := hbO; obtain ⟨m, hm⟩ := h2b; omega
    · exact hO
  have h2_dvd : 2 ∣ r - 1 := by obtain ⟨k, hk⟩ := hrO; exact ⟨k, by omega⟩
  have hcop2e : Nat.Coprime 2 e := Nat.coprime_two_left.mpr heO
  have h2e_dvd : 2 * e ∣ r - 1 := hcop2e.mul_dvd_of_dvd_of_dvd h2_dvd he_dvd
  obtain ⟨k, hk⟩ := h2e_dvd
  have hr2 : 2 ≤ r := hr.two_le
  have he2 : 2 ≤ e := he.two_le
  have hk1 : 1 ≤ k := by
    by_contra h0; have : k = 0 := by omega
    rw [this, mul_zero] at hk; omega
  have hr_eq : r = 2 * e * k + 1 := by omega
  rw [hr_eq, Nat.mul_add_mod]
  exact Nat.mod_eq_of_lt (by omega)

private theorem branch_z_lt_e (hH1 : H1)
    {u c e z x y : ℕ}
    (hu3 : 3 ≤ u) (hc6 : 6 ≤ c) (he : e.Prime) (heO : Odd e) (hz : z.Prime) (hzO : Odd z)
    (hz_lt_e : z < e) (hcop : u.Coprime c)
    (hx : 0 < x) (hy : 0 < y) (hyO : Odd y) (hnzy : ¬ z ∣ y) (hxy : x.Coprime y)
    (hpar : (2 ∣ u ∧ Odd c) ∨ (Odd u ∧ 2 ∣ c))
    (h2u : 2 ∣ u → 6 ≤ u ∧ (∃ r : ℕ, r.Prime ∧ Odd r ∧ r ∣ u) ∧ 15 ≤ c ∧
      c % 8 = 1 ∧ (5 ≤ e → c % 16 = 1))
    (h2c : 2 ∣ c → u % 8 = 7 ∧ (5 ≤ z → u % 16 = 15))
    (hfac : (¬ z ∣ u ∧ x * y = u ∧ c - 1 = x ^ e ∧ (∑ k ∈ Finset.range z, c ^ k) = y ^ e) ∨
      (z ∣ u ∧ z * x * y = u ∧ c - 1 = z ^ (e - 1) * x ^ e ∧
        (∑ k ∈ Finset.range z, c ^ k) = z * y ^ e))
    (heq : 1 + u ^ e = c ^ z) :
    False := by
  have he5 : 5 ≤ e := by
    have hz3 : 3 ≤ z := by obtain ⟨k, hk⟩ := hzO; have := hz.two_le; omega
    obtain ⟨m, hm⟩ := heO; omega
  rcases hfac with ⟨_, _, hc_eq, hQ⟩ | ⟨hzu, hzxy, hc_eq, hQ⟩
  · exact cassels_kill_unram_right hc6 he hz hz_lt_e hc_eq hQ
  · have hc_low : z ^ (e - 1) + 1 ≤ c := by
      have hx1 : 1 ≤ x ^ e := Nat.one_le_pow e x hx
      have : z ^ (e - 1) ≤ z ^ (e - 1) * x ^ e := Nat.le_mul_of_pos_right _ hx1
      omega
    have hc82 : 82 ≤ c := by
      have hz3 : 3 ≤ z := by obtain ⟨k, hk⟩ := hzO; have := hz.two_le; omega
      have h1 : 81 ≤ z ^ 4 := by
        rw [show (81 : ℕ) = 3 ^ 4 by decide]
        exact Nat.pow_le_pow_left hz3 4
      have h2 : z ^ 4 ≤ z ^ (e - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hcop_c1_y : (c - 1).Coprime y := by
      rw [hc_eq]
      apply Nat.Coprime.mul_left
      · exact (hz.coprime_iff_not_dvd.mpr hnzy).pow_left (e - 1)
      · exact hxy.pow_left e
    have hy_primes : ∀ r : ℕ, r.Prime → r ∣ y → r % (2 * z) = 1 :=
      fun r hr hry => prime_dvd_geom_mod_2z (by omega) he hz hzO hyO hcop_c1_y hQ hr hry
    have hy_gt1 : 1 < y := by
      by_contra hle
      have hy1 : y = 1 := by omega
      rw [hy1, one_pow, mul_one] at hQ
      have hc_gt_z : z < c := by
        have h1 : z ≤ z ^ (e - 1) := by
          calc z = z ^ 1 := (pow_one z).symm
            _ ≤ z ^ (e - 1) := Nat.pow_le_pow_right hz.one_le (by omega)
        omega
      have hsum_ge : c ≤ ∑ k ∈ Finset.range z, c ^ k := by
        have h1mem : 1 ∈ Finset.range z := Finset.mem_range.mpr hz.one_lt
        have hle := Finset.single_le_sum (f := fun k => c ^ k) (fun _ _ => Nat.zero_le _) h1mem
        simpa using hle
      omega
    have hy_low : 2 * z + 1 ≤ y := by
      obtain ⟨r, hr, hry⟩ := Nat.exists_prime_and_dvd (by omega : y ≠ 1)
      have hrm := hy_primes r hr hry
      have hr_le : r ≤ y := Nat.le_of_dvd hy hry
      have hr2 : 2 ≤ r := hr.two_le
      have hz2 : 2 ≤ z := hz.two_le
      have hr_ge : 2 * z + 1 ≤ r := by
        by_contra hlt
        have hne : r ≠ 2 * z := fun h => by rw [h, Nat.mod_self] at hrm; omega
        have hmod := Nat.mod_eq_of_lt (show r < 2 * z by omega)
        omega
      omega
    have h2u_lock : 2 ∣ u → 2 ^ e * z ^ (e - 1) ∣ c - 1 ∧ c % 16 = 1 := by
      intro h2u'
      have h16 : c % 16 = 1 := (h2u h2u').2.2.2.2 he5
      have h2x : 2 ∣ x := by
        rw [← hzxy] at h2u'
        have hp2 : Nat.Prime 2 := by decide
        rcases hp2.dvd_mul.mp h2u' with h2zx | h2y
        · rcases hp2.dvd_mul.mp h2zx with h2z | h2x'
          · exfalso; obtain ⟨k, hk⟩ := hzO; obtain ⟨j, hj⟩ := h2z; omega
          · exact h2x'
        · exfalso; obtain ⟨k, hk⟩ := hyO; obtain ⟨j, hj⟩ := h2y; omega
      have h2ex : 2 ^ e ∣ x ^ e := pow_dvd_pow_of_dvd h2x e
      obtain ⟨k, hk⟩ := h2ex
      exact ⟨⟨k, by rw [hc_eq, hk]; ring⟩, h16⟩
    exact hH1 u c e z x y hu3 hc82 he heO hz hzO hz_lt_e he5 hcop hzu hx hy_low hyO hnzy hxy
      hzxy hc_low hc_eq hQ hy_primes hpar h2u_lock h2c heq

private theorem branch_e_lt_z (hH2 : H2)
    {u c e z : ℕ}
    (hu3 : 3 ≤ u) (hc6 : 6 ≤ c) (he : e.Prime) (heO : Odd e) (hz : z.Prime) (hzO : Odd z)
    (he_lt_z : e < z) (hcop : u.Coprime c)
    (hpar : (2 ∣ u ∧ Odd c) ∨ (Odd u ∧ 2 ∣ c))
    (h2u : 2 ∣ u → 6 ≤ u ∧ (∃ r : ℕ, r.Prime ∧ Odd r ∧ r ∣ u) ∧ 15 ≤ c ∧
      c % 8 = 1 ∧ (5 ≤ e → c % 16 = 1))
    (h2c : 2 ∣ c → u % 8 = 7 ∧ (5 ≤ z → u % 16 = 15))
    (heq : 1 + u ^ e = c ^ z) :
    False := by
  have hz5 : 5 ≤ z := by
    have he3 : 3 ≤ e := by obtain ⟨k, hk⟩ := heO; have := he.two_le; omega
    obtain ⟨m, hm⟩ := hzO; omega
  set m := (e - 1) / 2
  have hme : 2 * m + 1 = e := by obtain ⟨k, hk⟩ := heO; omega
  set Q := 1 + ∑ k ∈ Finset.range m, u ^ (2 * k + 1) * (u - 1)
  have hmul_cz : (u + 1) * Q = c ^ z := by
    have h := alt_sum_mul_succ u m (by omega)
    rw [hme] at h
    dsimp only [Q]
    rw [h, add_comm, heq]
  have hQO : Odd Q := alt_sum_odd u m
  have hgcd_dvd_e : Nat.gcd (u + 1) Q ∣ e := by
    set d := Nat.gcd (u + 1) Q
    have hd1 : d ∣ u + 1 := Nat.gcd_dvd_left _ _
    have hd2 : d ∣ Q := Nat.gcd_dvd_right _ _
    have hQz : (Q : ZMod d) = ((2 * m + 1 : ℕ) : ZMod d) := alt_sum_zmod_of_dvd (by omega) hd1
    rw [hme] at hQz
    have hQ0 : (Q : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff Q d).mpr hd2
    rw [hQ0] at hQz
    exact (ZMod.natCast_eq_zero_iff e d).mp hQz.symm
  by_cases heu : e ∣ u + 1
  · have heQ : e ∣ Q := by
      have hQz : (Q : ZMod e) = ((2 * m + 1 : ℕ) : ZMod e) := alt_sum_zmod_of_dvd (by omega) heu
      rw [hme] at hQz
      apply (ZMod.natCast_eq_zero_iff Q e).mp
      rw [hQz]
      exact (ZMod.natCast_eq_zero_iff e e).mpr (dvd_refl e)
    have hne2Q : ¬ e ^ 2 ∣ Q := by
      intro h2
      have hQz : (Q : ZMod (e ^ 2)) = (e : ZMod (e ^ 2)) := alt_sum_zmod_e2 (by omega) hme heu
      have h0 : (Q : ZMod (e ^ 2)) = 0 := (ZMod.natCast_eq_zero_iff Q (e ^ 2)).mpr h2
      rw [h0] at hQz
      have hdv : e ^ 2 ∣ e := (ZMod.natCast_eq_zero_iff e (e ^ 2)).mp hQz.symm
      have hle := Nat.le_of_dvd he.pos hdv
      have he2 : 2 ≤ e := he.two_le
      nlinarith
    obtain ⟨Q', hQ'⟩ := heQ
    have hneQ' : ¬ e ∣ Q' := fun h => hne2Q (by obtain ⟨k, hk⟩ := h; exact ⟨k, by rw [hQ', hk]; ring⟩)
    have hec : e ∣ c := he.dvd_of_dvd_pow (hmul_cz ▸ dvd_mul_of_dvd_left heu Q)
    obtain ⟨c1, hc1⟩ := hec
    have hcz_div : (u + 1) * Q' = e ^ (z - 1) * c1 ^ z := by
      have h1 : e * ((u + 1) * Q') = e * (e ^ (z - 1) * c1 ^ z) := by
        calc e * ((u + 1) * Q') = (u + 1) * (e * Q') := by ring
          _ = c ^ z := by rw [← hQ', hmul_cz]
          _ = e ^ z * c1 ^ z := by rw [hc1, mul_pow]
          _ = e * (e ^ (z - 1) * c1 ^ z) := by
              have hz_pow : e ^ z = e * e ^ (z - 1) := by
                conv_lhs => rw [show z = (z - 1) + 1 by omega, pow_succ]
                ring
              rw [hz_pow]; ring
      exact Nat.eq_of_mul_eq_mul_left he.pos h1
    have hcop_eQ' : (e ^ (z - 1)).Coprime Q' := (he.coprime_iff_not_dvd.mpr hneQ').pow_left (z - 1)
    have hezm1_u1 : e ^ (z - 1) ∣ u + 1 :=
      hcop_eQ'.dvd_of_dvd_mul_right (hcz_div ▸ dvd_mul_right (e ^ (z - 1)) (c1 ^ z))
    obtain ⟨U', hU'⟩ := hezm1_u1
    have hU'Q' : U' * Q' = c1 ^ z := by
      have h1 : e ^ (z - 1) * (U' * Q') = e ^ (z - 1) * c1 ^ z := by
        rw [← mul_assoc, ← hU', hcz_div]
      exact Nat.eq_of_mul_eq_mul_left (pow_pos he.pos _) h1
    have hcop_U'Q' : U'.Coprime Q' := by
      apply Nat.coprime_of_dvd
      intro q hq hqU hqQ'
      have hqd : q ∣ Nat.gcd (u + 1) Q :=
        Nat.dvd_gcd (hU' ▸ dvd_mul_of_dvd_right hqU _) (hQ' ▸ dvd_mul_of_dvd_right hqQ' _)
      have hqe : q = e := (Nat.prime_dvd_prime_iff_eq hq he).mp (dvd_trans hqd hgcd_dvd_e)
      subst hqe
      exact hneQ' hqQ'
    obtain ⟨a, b, hU'_a, hQ'_b⟩ := coprime_mul_eq_pow_both hcop_U'Q' hU'Q'
    have hu1_eq : u + 1 = e ^ (z - 1) * a ^ z := by rw [hU', hU'_a]
    have hQ_eq : Q = e * b ^ z := by rw [hQ', hQ'_b]
    have hab_c : e * a * b = c := by
      have hab_c1 : a * b = c1 := pow_eq_pow_imp_eq hz.ne_zero (by rw [mul_pow, ← hU'_a, ← hQ'_b, hU'Q'])
      rw [hc1, ← hab_c1]; ring
    have ha0 : 0 < a := by
      by_contra h0; have : a = 0 := by omega
      rw [this, zero_pow hz.ne_zero, mul_zero] at hu1_eq; omega
    have hbO : Odd b := by
      rcases Nat.even_or_odd b with ⟨k, hk⟩ | hO
      · exfalso
        have h2Q : 2 ∣ Q := hQ_eq ▸ dvd_mul_of_dvd_right (dvd_pow ⟨k, by omega⟩ hz.ne_zero) e
        obtain ⟨j, hj⟩ := hQO; obtain ⟨t, ht⟩ := h2Q; omega
      · exact hO
    have hneb : ¬ e ∣ b := fun h => hneQ' (hQ'_b ▸ dvd_pow h hz.ne_zero)
    have hcop_ab : a.Coprime b := by
      apply Nat.coprime_of_dvd
      intro q hq hqa hqb
      have hqU : q ∣ U' := hU'_a ▸ dvd_pow hqa hz.ne_zero
      have hqQ' : q ∣ Q' := hQ'_b ▸ dvd_pow hqb hz.ne_zero
      have hg := Nat.dvd_gcd hqU hqQ'
      rw [hcop_U'Q'.gcd_eq_one] at hg
      exact hq.not_dvd_one hg
    have hu_low : e ^ (z - 1) - 1 ≤ u := by
      have ha1 : 1 ≤ a ^ z := Nat.one_le_pow z a ha0
      have : e ^ (z - 1) ≤ e ^ (z - 1) * a ^ z := Nat.le_mul_of_pos_right _ ha1
      omega
    have hu80 : 80 ≤ u := by
      have he3 : 3 ≤ e := by obtain ⟨k, hk⟩ := heO; have := he.two_le; omega
      have h1 : 81 ≤ e ^ 4 := by
        rw [show (81 : ℕ) = 3 ^ 4 by decide]
        exact Nat.pow_le_pow_left he3 4
      have h2 : e ^ 4 ≤ e ^ (z - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hcop_u1_b : (u + 1).Coprime b := by
      rw [hu1_eq]
      apply Nat.Coprime.mul_left
      · exact (he.coprime_iff_not_dvd.mpr hneb).pow_left (z - 1)
      · exact hcop_ab.pow_left z
    have hb_primes : ∀ r : ℕ, r.Prime → r ∣ b → r % (2 * e) = 1 :=
      fun r hr hrb => prime_dvd_alt_mod_2e (by omega) he heO hz hbO hcop_u1_b hQ_eq hr hrb
    have hb_gt1 : 1 < b := by
      by_contra hle
      have hb1 : b = 1 := by
        have hb0 : b ≠ 0 := fun h0 => by
          rw [h0, zero_pow hz.ne_zero, mul_zero] at hQ_eq
          obtain ⟨j, hj⟩ := hQO; omega
        omega
      rw [hb1, one_pow, mul_one] at hQ_eq
      have hu_gt_e : e < u := by
        have he3 : 3 ≤ e := by obtain ⟨k, hk⟩ := heO; have := he.two_le; omega
        have h1 : e ^ 2 ≤ e ^ (z - 1) := Nat.pow_le_pow_right he.one_le (by omega)
        have h2 : e ^ 2 ≤ u + 1 := by omega
        nlinarith
      have hQ_gt_u : u < Q := by
        have h0mem : 0 ∈ Finset.range m := Finset.mem_range.mpr (by have := he.two_le; obtain ⟨k, hk⟩ := heO; omega)
        have hle := Finset.single_le_sum (f := fun k => u ^ (2 * k + 1) * (u - 1))
          (fun _ _ => Nat.zero_le _) h0mem
        simp only [mul_zero, zero_add, pow_one] at hle
        have : u ≤ u * (u - 1) := Nat.le_mul_of_pos_right u (by omega)
        omega
      omega
    have hb_low : 2 * e + 1 ≤ b := by
      obtain ⟨r, hr, hrb⟩ := Nat.exists_prime_and_dvd (by omega : b ≠ 1)
      have hrm := hb_primes r hr hrb
      have hr_le : r ≤ b := Nat.le_of_dvd (by omega) hrb
      have hr2 : 2 ≤ r := hr.two_le
      have he2 : 2 ≤ e := he.two_le
      have hr_ge : 2 * e + 1 ≤ r := by
        by_contra hlt
        have hne : r ≠ 2 * e := fun h => by rw [h, Nat.mod_self] at hrm; omega
        have hmod := Nat.mod_eq_of_lt (show r < 2 * e by omega)
        omega
      omega
    have h2c_lock : 2 ∣ c → 2 ^ z * e ^ (z - 1) ∣ u + 1 ∧ u % 16 = 15 := by
      intro h2c'
      have h16 : u % 16 = 15 := (h2c h2c').2 hz5
      have h2a : 2 ∣ a := by
        rw [← hab_c] at h2c'
        have hp2 : Nat.Prime 2 := by decide
        rcases hp2.dvd_mul.mp h2c' with h2ea | h2b
        · rcases hp2.dvd_mul.mp h2ea with h2e | h2a'
          · exfalso; obtain ⟨k, hk⟩ := heO; obtain ⟨j, hj⟩ := h2e; omega
          · exact h2a'
        · exfalso; obtain ⟨k, hk⟩ := hbO; obtain ⟨j, hj⟩ := h2b; omega
      obtain ⟨k, hk⟩ := pow_dvd_pow_of_dvd h2a z
      exact ⟨⟨k, by rw [hu1_eq, hk]; ring⟩, h16⟩
    exact hH2 u c e z a b hu80 hc6 he heO hz hzO he_lt_z hz5 hcop ⟨c1, hc1⟩ ha0 hb_low hbO hneb
      hcop_ab hab_c hu_low hu1_eq hQ_eq hb_primes hpar
      (fun h => ⟨(h2u h).2.2.2.1, (h2u h).2.2.2.2⟩) h2c_lock heq
  · have hcop_u1Q : (u + 1).Coprime Q := by
      apply Nat.coprime_of_dvd
      intro q hq hq1 hqQ
      have hqe : q = e := (Nat.prime_dvd_prime_iff_eq hq he).mp
        (dvd_trans (Nat.dvd_gcd hq1 hqQ) hgcd_dvd_e)
      subst hqe
      exact heu hq1
    obtain ⟨a, b, hu_a, hQ_b⟩ := coprime_mul_eq_pow_both hcop_u1Q hmul_cz
    exact cassels_kill_unram_left hu3 he heO hz he_lt_z hu_a hQ_b

end Helpers

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R2_H1_R1_H1_R2_H1_R1.H3 := by
  intro hH1 hH2 u c e z _p _q x y hu3 hc6 he heO hz hzO hez hcop _hp _hq _hpq _hpc _hqc
    hx hy hyO hnzy hxy hpar h2u h2c hfac heq
  rcases lt_or_gt_of_ne hez with he_lt_z | hz_lt_e
  · exact branch_e_lt_z hH2 hu3 hc6 he heO hz hzO he_lt_z hcop hpar h2u h2c heq
  · exact branch_z_lt_e hH1 hu3 hc6 he heO hz hzO hz_lt_e hcop hx hy hyO hnzy hxy hpar h2u h2c hfac heq

end OMA.R_BealConjecture_beal_conjecture_R2_H1_R1_H1_R2_H1_R1_H3_R1
