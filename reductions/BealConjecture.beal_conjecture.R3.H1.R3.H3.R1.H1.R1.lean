import OMAReductions.R_BealConjecture_beal_conjecture_R3_H1_R3_H3_R1
import Mathlib

-- Reduction BealConjecture.beal_conjecture.R3.H1.R3.H3.R1.H1.R1
-- of step BealConjecture.beal_conjecture.R3.H1.R3.H3.R1.H1
-- Credit: @njridings (Gemini of the Forge / Antigravity)
-- Apache-2.0

/-!
# Barlow–Abel Cyclotomic Descent, Sharp `4j ∣ q - 1` Law, and Quadratic-Residue Ramification Kill for `(4, j, 4)`
Reduction of `BealConjecture.beal_conjecture.R3.H1.R3.H3.R1.H1`

Decomposes the descended `(4, j, 4)` (`5 ≤ j` odd prime) conjunction into three sharpened,
Barlow–Abel-descended walls (`H1`–`H3`):
1. **`H1` (`Even b` branch `(s^2)^j + 2^(2*j-6) * (r₀^2)^j ≠ v^j`, `5 ≤ j`):**
   Factors `v^j - (s^2)^j = (v - s^2) * Q` (`Odd Q`), proves `s^2 < v`, `17 ≤ v`, `2*j + 1 ≤ r₀`,
   `2^(2*j-6) ∣ v - s^2`, `s^2 % 16 = v % 16`, `7 ≤ j → 256 ∣ v - s^2`, prime-support law
   `∀ q.Prime ∣ v → q % 4 = 1` (from `v^j = (s^j)^2 + (2^(j-3)*r₀^j)^2`), universal mod-`2j`
   prime law on `y`, and exact unramified/ramified `2j`-th power descent:
   `v = s^2 + 2^(2*j-6) * x^(2*j)` (`¬ j ∣ r₀`) or `v = s^2 + 2^(2*j-6) * j^(2*j-1) * x^(2*j)`
   (`j ∣ r₀`).
2. **`H2` (`Odd b` branch at `j = 5`: `(r^2)^5 + (s^2)^5 ≠ 2 * v^5`):**
   Factors `(r^2)^5 + (s^2)^5 = (r^2 + s^2) * Q` with `M = (r^2 + s^2)/2`, proves `q % 4 = 1` for
   all primes `q ∣ x`, sharp **`q % 20 = 1`** for all primes `q ∣ y` (forcing **`41 ≤ y`** and
   **`205 ≤ v`**), and splits into unramified (`¬ 5 ∣ v`, forcing `13 ≤ x`, **`533 ≤ v`**,
   `r^2 + s^2 = 2 * x^5`) vs ramified (`5 ∣ v`, forcing `r^2 + s^2 = 1250 * x^5`).
3. **`H3` (`Odd b` branch at `7 ≤ j`: `(r^2)^j + (s^2)^j ≠ 2 * v^j`):**
   Proves the unconditional quadratic-residue ramification kill **`j % 4 = 3 → ¬ j ∣ v`**,
   `q % 4 = 1` for all primes `q ∣ x`, sharp **`q % (4*j) = 1`** for all primes `q ∣ y`
   (forcing **`4*j + 1 ≤ y`**), and full Barlow–Abel unramified (`r^2 + s^2 = 2 * x^j`, `5 ≤ x`)
   vs ramified (`j % 4 = 1`, `r^2 + s^2 = 2 * j^(j-1) * x^j`) descent.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R3_H1_R3_H3_R1_H1_R1

/-- `Even b` descended `(4, j, 4)` branch (`5 ≤ j` odd prime) with `2^(2*j-6) ∣ v - s^2`,
`s^2 % 16 = v % 16`, `17 ≤ v`, `2*j + 1 ≤ r₀`, `∀ q.Prime ∣ v → q % 4 = 1`, universal mod-`2j`
prime law on `y`, and full unramified/ramified Barlow–Abel `2j`-th power descent. -/
def H1 : Prop :=
  ∀ j r₀ s v x y : ℕ, j.Prime → Odd j → 5 ≤ j →
    0 < r₀ → 0 < s → 0 < v → 0 < x → 0 < y →
    s ^ 2 < v → 17 ≤ v → 2 * j + 1 ≤ r₀ →
    Odd s → Odd v → v % 8 = 1 → s ^ 2 % 16 = v % 16 →
    (∀ q : ℕ, q.Prime → q ∣ v → q % 4 = 1) →
    2 ^ (2 * j - 6) ∣ v - s ^ 2 → (7 ≤ j → 256 ∣ v - s ^ 2) →
    (2 * r₀).Coprime s → s.Coprime v → r₀.Coprime v →
    x.Coprime y → Odd y → ¬ j ∣ y → 2 * j + 1 ≤ y →
    (∀ q : ℕ, q.Prime → q ∣ y → q % (2 * j) = 1) → y % (2 * j) = 1 →
    ((¬ j ∣ r₀ ∧ r₀ = x * y ∧ v = s ^ 2 + 2 ^ (2 * j - 6) * x ^ (2 * j) ∧
        (∑ k ∈ Finset.range j, v ^ k * (s ^ 2) ^ (j - 1 - k)) = y ^ (2 * j)) ∨
      (j ∣ r₀ ∧ r₀ = j * x * y ∧
        v = s ^ 2 + 2 ^ (2 * j - 6) * j ^ (2 * j - 1) * x ^ (2 * j) ∧
        (∑ k ∈ Finset.range j, v ^ k * (s ^ 2) ^ (j - 1 - k)) = j * y ^ (2 * j))) →
    (s ^ 2) ^ j + 2 ^ (2 * j - 6) * (r₀ ^ 2) ^ j ≠ v ^ j

/-- `Odd b` descended `(4, 5, 4)` branch with full Barlow–Abel descent (`r^2 + s^2 = 2 * x^5` with
`13 ≤ x`, `533 ≤ v` unramified, or `5 ∣ v ∧ r^2 + s^2 = 1250 * x^5`, `205 ≤ v` ramified), mod-4
prime law on `x`, and sharp mod-20 prime law (`41 ≤ y`) on `y`. -/
def H2 : Prop :=
  ∀ r s v x y : ℕ, 0 < r → r < s → 0 < v → 0 < x → 0 < y →
    205 ≤ v → Odd r → Odd s → Odd v → v % 4 = 1 →
    r.Coprime s → r.Coprime v → s.Coprime v →
    x.Coprime y → Odd x → Odd y → ¬ 5 ∣ y →
    (∀ q : ℕ, q.Prime → q ∣ x → q % 4 = 1) → x % 4 = 1 →
    41 ≤ y → (∀ q : ℕ, q.Prime → q ∣ y → q % 20 = 1) → y % 20 = 1 →
    ((¬ 5 ∣ v ∧ 13 ≤ x ∧ 533 ≤ v ∧ v = x * y ∧ r ^ 2 + s ^ 2 = 2 * x ^ 5 ∧
        (∑ k ∈ Finset.range 5, (r ^ 2 : ℤ) ^ k * (-(s ^ 2 : ℤ)) ^ (4 - k)) = (y : ℤ) ^ 5) ∨
      (5 ∣ v ∧ v = 5 * x * y ∧ r ^ 2 + s ^ 2 = 1250 * x ^ 5 ∧
        (∑ k ∈ Finset.range 5, (r ^ 2 : ℤ) ^ k * (-(s ^ 2 : ℤ)) ^ (4 - k)) = 5 * (y : ℤ) ^ 5)) →
    (r ^ 2) ^ 5 + (s ^ 2) ^ 5 ≠ 2 * v ^ 5

/-- `Odd b` descended `(4, j, 4)` branch (`7 ≤ j` odd prime) with unconditional quadratic-residue
ramification kill `j % 4 = 3 → ¬ j ∣ v`, mod-4 prime law on `x`, sharp mod-`4j` prime law
(`4*j + 1 ≤ y`) on `y`, and full Barlow–Abel unramified/ramified descent. -/
def H3 : Prop :=
  ∀ j r s v x y : ℕ, j.Prime → Odd j → 7 ≤ j →
    0 < r → r < s → 0 < v → 0 < x → 0 < y →
    Odd r → Odd s → Odd v → v % 4 = 1 →
    r.Coprime s → r.Coprime v → s.Coprime v →
    x.Coprime y → Odd x → Odd y → ¬ j ∣ y →
    (j % 4 = 3 → ¬ j ∣ v) →
    (∀ q : ℕ, q.Prime → q ∣ x → q % 4 = 1) → x % 4 = 1 →
    4 * j + 1 ≤ y → (∀ q : ℕ, q.Prime → q ∣ y → q % (4 * j) = 1) → y % (4 * j) = 1 →
    ((¬ j ∣ v ∧ 5 ≤ x ∧ v = x * y ∧ r ^ 2 + s ^ 2 = 2 * x ^ j ∧
        (∑ k ∈ Finset.range j, (r ^ 2 : ℤ) ^ k * (-(s ^ 2 : ℤ)) ^ (j - 1 - k)) = (y : ℤ) ^ j) ∨
      (j % 4 = 1 ∧ j ∣ v ∧ v = j * x * y ∧ r ^ 2 + s ^ 2 = 2 * j ^ (j - 1) * x ^ j ∧
        (∑ k ∈ Finset.range j, (r ^ 2 : ℤ) ^ k * (-(s ^ 2 : ℤ)) ^ (j - 1 - k)) =
          (j : ℤ) * (y : ℤ) ^ j)) →
    (r ^ 2) ^ j + (s ^ 2) ^ j ≠ 2 * v ^ j

section Helpers

private theorem coprime_mul_eq_pow_both {a b c e : ℕ} (hcop : a.Coprime b)
    (hmul : a * b = c ^ e) : ∃ u v : ℕ, a = u ^ e ∧ b = v ^ e := by
  obtain ⟨u, hu⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hcop.gcd_eq_one) hmul
  obtain ⟨v, hv⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hcop.symm.gcd_eq_one)
    ((Nat.mul_comm b a).trans hmul)
  exact ⟨u, v, hu, hv⟩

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

private theorem lb_of_gt_one_mod {m v : ℕ} (_hm : 2 ≤ m) (hv1 : 1 < v) (hvmod : v % m = 1) :
    m + 1 ≤ v := by
  have hdiv : m * (v / m) + v % m = v := Nat.div_add_mod v m
  rw [hvmod] at hdiv
  have hq : 1 ≤ v / m := by
    by_contra h0
    have hz : v / m = 0 := Nat.lt_one_iff.mp (Nat.not_le.mp h0)
    rw [hz, mul_zero, zero_add] at hdiv
    omega
  nlinarith only [hdiv, hq]

private theorem sub_phi_mul (a b : ℕ) {n : ℕ} (hn : 1 ≤ n) (hba : b ≤ a) :
    (a - b) * (∑ k ∈ Finset.range n, a ^ k * b ^ (n - 1 - k)) = a ^ n - b ^ n := by
  have hZ : ∀ m : ℕ, 1 ≤ m →
      ((a : ℤ) - (b : ℤ)) * (∑ k ∈ Finset.range m, (a : ℤ) ^ k * (b : ℤ) ^ (m - 1 - k)) =
      (a : ℤ) ^ m - (b : ℤ) ^ m := by
    intro m hm
    induction m with
    | zero => omega
    | succ k ih =>
      by_cases hk0 : k = 0
      · subst hk0
        simp only [Nat.zero_add, Finset.sum_range_one, Nat.sub_self, pow_zero, mul_one, pow_one]
      · have ih' := ih (by omega)
        have hstep : (∑ i ∈ Finset.range (k + 1), (a : ℤ) ^ i * (b : ℤ) ^ (k - i)) =
            (b : ℤ) * (∑ i ∈ Finset.range k, (a : ℤ) ^ i * (b : ℤ) ^ (k - 1 - i)) +
            (a : ℤ) ^ k := by
          rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, Finset.mul_sum]
          congr 1
          apply Finset.sum_congr rfl
          intro i hi
          have hik : i < k := Finset.mem_range.mp hi
          rw [show k - i = (k - 1 - i) + 1 by omega, pow_succ]
          ring
        rw [show k + 1 - 1 = k by omega, hstep]
        linear_combination (b : ℤ) * ih'
  have h1 := hZ n hn
  have hbn : b ^ n ≤ a ^ n := Nat.pow_le_pow_left hba n
  have hcast : (((a - b) * (∑ k ∈ Finset.range n, a ^ k * b ^ (n - 1 - k)) : ℕ) : ℤ) =
      (((a ^ n - b ^ n : ℕ) : ℤ)) := by
    rw [Nat.cast_mul, Nat.cast_sub hba, Nat.cast_sub hbn, Nat.cast_sum]
    simp only [Nat.cast_mul, Nat.cast_pow]
    exact h1
  exact_mod_cast hcast

private theorem sum_mod_two_eq_card (S : Finset ℕ) (f : ℕ → ℕ)
    (hf : ∀ k ∈ S, f k % 2 = 1) : (∑ k ∈ S, f k) % 2 = S.card % 2 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have hfa : f a % 2 = 1 := hf a (Finset.mem_insert_self a s)
    have hfs : (∑ k ∈ s, f k) % 2 = s.card % 2 :=
      ih (fun k hk => hf k (Finset.mem_insert_of_mem hk))
    omega

private theorem sub_phi_odd {a b n : ℕ} (ha : Odd a) (hb : Odd b) (hn : Odd n) :
    Odd (∑ k ∈ Finset.range n, a ^ k * b ^ (n - 1 - k)) := by
  rw [Nat.odd_iff]
  have hcard := sum_mod_two_eq_card (Finset.range n) (fun k => a ^ k * b ^ (n - 1 - k))
    (fun k _ => Nat.odd_iff.mp ((ha.pow).mul (hb.pow)))
  rw [Finset.card_range, Nat.odd_iff.mp hn] at hcard
  exact hcard

private theorem sub_phi_binom {a b p : ℕ} (hba : b < a) (hp : p.Prime) (hp3 : 3 ≤ p) :
    ∃ T : ℕ,
      (∑ k ∈ Finset.range p, a ^ k * b ^ (p - 1 - k)) = p * b ^ (p - 1) + (a - b) * T ∧
      (p ∣ a - b → p ∣ T) ∧
      (p ∣ (∑ k ∈ Finset.range p, a ^ k * b ^ (p - 1 - k)) ↔ p ∣ a - b) ∧
      0 < T := by
  set d : ℕ := a - b
  set Q : ℕ := ∑ k ∈ Finset.range p, a ^ k * b ^ (p - 1 - k)
  have hd_pos : 0 < d := by dsimp only [d]; omega
  have ha_eq : a = d + b := by dsimp only [d]; omega
  have hbin : a ^ p = ∑ r ∈ Finset.range (p + 1), d ^ r * b ^ (p - r) * p.choose r := by
    rw [ha_eq]; exact add_pow d b p
  have hpeel1 : a ^ p - b ^ p =
      ∑ r ∈ Finset.range p, d ^ (r + 1) * b ^ (p - (r + 1)) * p.choose (r + 1) := by
    rw [hbin, Finset.sum_range_succ', pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right,
      mul_one, Nat.add_sub_cancel]
  have hpeel2 :
      (∑ r ∈ Finset.range p, d ^ (r + 1) * b ^ (p - (r + 1)) * p.choose (r + 1)) =
      (∑ r ∈ Finset.range (p - 1), d ^ (r + 2) * b ^ (p - (r + 2)) * p.choose (r + 2)) +
      d * (p * b ^ (p - 1)) := by
    have hrg : Finset.range p = Finset.range ((p - 1) + 1) := by congr 1; omega
    rw [hrg, Finset.sum_range_succ', pow_one, Nat.choose_one_right]
    ring
  set T : ℕ := ∑ r ∈ Finset.range (p - 1), d ^ r * b ^ (p - (r + 2)) * p.choose (r + 2)
  have htail :
      (∑ r ∈ Finset.range (p - 1), d ^ (r + 2) * b ^ (p - (r + 2)) * p.choose (r + 2)) =
      d * (d * T) := by
    dsimp only [T]
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    rw [show r + 2 = r + 1 + 1 by omega, pow_succ, pow_succ]
    ring
  have hQ_mul : d * Q = a ^ p - b ^ p := sub_phi_mul a b (by omega) (by omega)
  have hQ_eq : Q = p * b ^ (p - 1) + d * T := by
    apply Nat.eq_of_mul_eq_mul_left hd_pos
    rw [hQ_mul, hpeel1, hpeel2, htail]
    ring
  have hT_dvd : p ∣ d → p ∣ T := fun hpd => by
    apply Finset.dvd_sum
    intro r hr
    have hr_lt : r < p - 1 := Finset.mem_range.mp hr
    by_cases hlast : r + 2 < p
    · exact dvd_mul_of_dvd_right (hp.dvd_choose_self (by omega) hlast) _
    · have hr_pos : 1 ≤ r := by omega
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow hpd (by omega)) _) _
  set Smid : ℕ := ∑ r ∈ Finset.range (p - 2), d ^ r * b ^ (p - (r + 2)) * p.choose (r + 2)
  have hSmid_dvd : p ∣ Smid := by
    apply Finset.dvd_sum
    intro r hr
    have hr_lt : r < p - 2 := Finset.mem_range.mp hr
    exact dvd_mul_of_dvd_right (hp.dvd_choose_self (by omega) (by omega)) _
  have hT_peel : T = Smid + d ^ (p - 2) := by
    dsimp only [T, Smid]
    have hrg : Finset.range (p - 1) = Finset.range ((p - 2) + 1) := by congr 1; omega
    rw [hrg, Finset.sum_range_succ, show p - 2 + 2 = p by omega, Nat.sub_self, pow_zero,
      mul_one, Nat.choose_self, mul_one]
  have hT_pos : 0 < T := by
    have hpow : 1 ≤ d ^ (p - 2) := Nat.one_le_pow _ _ hd_pos
    omega
  have hQ_split : Q = (p * b ^ (p - 1) + d * Smid) + d ^ (p - 1) := by
    have hd_pow : d * d ^ (p - 2) = d ^ (p - 1) := by
      rw [mul_comm, ← pow_succ, show p - 2 + 1 = p - 1 by omega]
    rw [hQ_eq, hT_peel, mul_add, hd_pow, add_assoc]
  have hpref_dvd : p ∣ p * b ^ (p - 1) + d * Smid :=
    dvd_add (dvd_mul_right p _) (dvd_mul_of_dvd_right hSmid_dvd d)
  have hQ_iff : p ∣ Q ↔ p ∣ d := by
    constructor
    · intro hpQ
      rw [hQ_split] at hpQ
      exact hp.dvd_of_dvd_pow ((Nat.dvd_add_right hpref_dvd).mp hpQ)
    · intro hpd
      rw [hQ_split]
      exact dvd_add hpref_dvd (dvd_pow hpd (by omega))
  exact ⟨T, hQ_eq, hT_dvd, hQ_iff, hT_pos⟩

private theorem prime_dvd_sub_phi_mod2p {a b p q : ℕ} (hba : b < a) (hp : p.Prime) (hpodd : Odd p)
    (hq : q.Prime) (hq2 : q ≠ 2) (hqa : ¬ q ∣ a) (hqb : ¬ q ∣ b) (hqab : ¬ q ∣ a - b)
    (hd : q ∣ a ^ p - b ^ p) : q % (2 * p) = 1 := by
  have : Fact q.Prime := ⟨hq⟩
  have ha0 : (a : ZMod q) ≠ 0 := fun h0 => hqa ((ZMod.natCast_eq_zero_iff a q).mp h0)
  have hb0 : (b : ZMod q) ≠ 0 := fun h0 => hqb ((ZMod.natCast_eq_zero_iff b q).mp h0)
  have hpow_eq : (a : ZMod q) ^ p = (b : ZMod q) ^ p := by
    have h0 := (ZMod.natCast_eq_zero_iff (a ^ p - b ^ p) q).mpr hd
    have hbn : b ^ p ≤ a ^ p := Nat.pow_le_pow_left (by omega) p
    have hnat : (a ^ p - b ^ p) + b ^ p = a ^ p := Nat.sub_add_cancel hbn
    have hc := congrArg (Nat.cast : ℕ → ZMod q) hnat
    rw [Nat.cast_add, h0, zero_add, Nat.cast_pow, Nat.cast_pow] at hc
    exact hc.symm
  set w : ZMod q := (a : ZMod q) / (b : ZMod q)
  have hw0 : w ≠ 0 := div_ne_zero ha0 hb0
  have hw1 : w ≠ 1 := fun h1 => by
    have habZ : (a : ZMod q) = (b : ZMod q) := (div_eq_one_iff_eq hb0).mp h1
    have hnat : (a - b) + b = a := Nat.sub_add_cancel (by omega)
    have hc := congrArg (Nat.cast : ℕ → ZMod q) hnat
    rw [Nat.cast_add, habZ] at hc
    have h0 : ((a - b : ℕ) : ZMod q) = 0 := by linear_combination hc
    exact hqab ((ZMod.natCast_eq_zero_iff (a - b) q).mp h0)
  have hwp : w ^ p = 1 := by
    dsimp only [w]
    rw [div_pow, hpow_eq]
    exact div_self (pow_ne_zero p hb0)
  have hord : orderOf w = p := by
    rcases (Nat.dvd_prime hp).mp (orderOf_dvd_of_pow_eq_one hwp) with h | h
    · exact absurd (orderOf_eq_one_iff.mp h) hw1
    · exact h
  have hp_dvd : p ∣ q - 1 := hord ▸ ZMod.orderOf_dvd_card_sub_one hw0
  have h2_dvd : 2 ∣ q - 1 := by
    obtain ⟨k, hk⟩ := hq.odd_of_ne_two hq2
    exact ⟨k, by omega⟩
  have h2p_dvd : 2 * p ∣ q - 1 :=
    (Nat.coprime_two_left.mpr hpodd).mul_dvd_of_dvd_of_dvd h2_dvd hp_dvd
  obtain ⟨k, hk⟩ := h2p_dvd
  have hq2_le : 2 ≤ q := hq.two_le
  have hp2_le : 2 ≤ p := hp.two_le
  have hq_eq : q = 2 * p * k + 1 := by omega
  rw [hq_eq, Nat.mul_add_mod]
  exact Nat.mod_eq_of_lt (by omega)

private theorem prime_dvd_sq_add_sq_mod4 {r s q : ℕ} (hrs : r.Coprime s) (hq : q.Prime)
    (hqodd : Odd q) (hd : q ∣ r ^ 2 + s ^ 2) : q % 4 = 1 := by
  have : Fact q.Prime := ⟨hq⟩
  have hqs : ¬ q ∣ s := fun hs => by
    have hr2 : q ∣ r ^ 2 := (Nat.dvd_add_left (dvd_pow hs (by decide))).mp hd
    exact hq.not_dvd_one (hrs.gcd_eq_one ▸ Nat.dvd_gcd (hq.dvd_of_dvd_pow hr2) hs)
  have hs0 : (s : ZMod q) ≠ 0 := fun h0 => hqs ((ZMod.natCast_eq_zero_iff s q).mp h0)
  have hsum : (r : ZMod q) ^ 2 + (s : ZMod q) ^ 2 = 0 := by
    have h0 := (ZMod.natCast_eq_zero_iff (r ^ 2 + s ^ 2) q).mpr hd
    simpa only [Nat.cast_add, Nat.cast_pow] using h0
  set w : ZMod q := (r : ZMod q) / (s : ZMod q)
  have hw2 : w ^ 2 = -1 := by
    dsimp only [w]
    rw [div_pow]
    have hr_eq : (r : ZMod q) ^ 2 = -((s : ZMod q) ^ 2) := by linear_combination hsum
    rw [hr_eq, neg_div, div_self (pow_ne_zero 2 hs0)]
  have hw0 : w ≠ 0 := fun h0 => by
    rw [h0, zero_pow (by decide)] at hw2
    exact one_ne_zero (neg_eq_zero.mp hw2.symm)
  have hw2_ne1 : w ^ 2 ≠ 1 := fun h1 => by
    have h1n : (1 : ZMod q) = -1 := h1.symm.trans hw2
    have h20 : ((2 : ℕ) : ZMod q) = 0 := by
      calc ((2 : ℕ) : ZMod q) = 1 + 1 := by push_cast; ring
        _ = 1 + (-1) := by nth_rw 2 [h1n]
        _ = 0 := add_neg_cancel 1
    have hq2 : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp h20
    have hq_le : q ≤ 2 := Nat.le_of_dvd (by decide) hq2
    obtain ⟨k, hk⟩ := hqodd
    have := hq.two_le
    omega
  have hw4 : w ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hw2]
    ring
  have hord4 : orderOf w ∣ 4 := orderOf_dvd_of_pow_eq_one hw4
  have hord_pos : 0 < orderOf w := Nat.pos_of_dvd_of_pos hord4 (by decide)
  have hord_le : orderOf w ≤ 4 := Nat.le_of_dvd (by decide) hord4
  have hord_ne1 : orderOf w ≠ 1 := fun h1 => by
    have : w = 1 := orderOf_eq_one_iff.mp h1
    exact hw2_ne1 (by rw [this]; ring)
  have hord_ne2 : orderOf w ≠ 2 := fun h2 => by
    have := pow_orderOf_eq_one w
    rw [h2] at this
    exact hw2_ne1 this
  have hord_eq : orderOf w = 4 := by
    rcases (by omega : orderOf w = 1 ∨ orderOf w = 2 ∨ orderOf w = 3 ∨ orderOf w = 4) with
      h | h | h | h
    · exact absurd h hord_ne1
    · exact absurd h hord_ne2
    · rw [h] at hord4; exact absurd hord4 (by decide)
    · exact h
  have h4_dvd : 4 ∣ q - 1 := hord_eq ▸ ZMod.orderOf_dvd_card_sub_one hw0
  obtain ⟨k, hk⟩ := h4_dvd
  have hq2_le : 2 ≤ q := hq.two_le
  omega

private theorem alt_phi_mul_add (a b : ℕ) {p : ℕ} (hpodd : Odd p) :
    ((a : ℤ) + (b : ℤ)) * (∑ k ∈ Finset.range p, (a : ℤ) ^ k * (-(b : ℤ)) ^ (p - 1 - k)) =
    (a : ℤ) ^ p + (b : ℤ) ^ p := by
  have hp1 : 1 ≤ p := by obtain ⟨m, rfl⟩ := hpodd; omega
  have hgen : ∀ n : ℕ, 1 ≤ n →
      ((a : ℤ) + (b : ℤ)) * (∑ k ∈ Finset.range n, (a : ℤ) ^ k * (-(b : ℤ)) ^ (n - 1 - k)) =
      (a : ℤ) ^ n - (-(b : ℤ)) ^ n := by
    intro n hn
    induction n with
    | zero => omega
    | succ m ih =>
      by_cases hm0 : m = 0
      · subst hm0
        simp only [Nat.zero_add, Finset.sum_range_one, Nat.sub_self, pow_zero, mul_one, pow_one]
        ring
      · have ih' := ih (by omega)
        have hstep : (∑ k ∈ Finset.range (m + 1), (a : ℤ) ^ k * (-(b : ℤ)) ^ (m - k)) =
            (-(b : ℤ)) * (∑ k ∈ Finset.range m, (a : ℤ) ^ k * (-(b : ℤ)) ^ (m - 1 - k)) +
            (a : ℤ) ^ m := by
          rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, Finset.mul_sum]
          congr 1
          apply Finset.sum_congr rfl
          intro k hk
          have hkm : k < m := Finset.mem_range.mp hk
          rw [show m - k = (m - 1 - k) + 1 by omega, pow_succ]
          ring
        rw [show m + 1 - 1 = m by omega, hstep]
        linear_combination (-(b : ℤ)) * ih'
  have h1 := hgen p hp1
  rw [hpodd.neg_pow] at h1
  linear_combination h1

private theorem alt_phi_odd_of_odd {a b p : ℕ} (ha : Odd a) (hb : Odd b) (hpodd : Odd p) :
    (∑ k ∈ Finset.range p, (a : ℤ) ^ k * (-(b : ℤ)) ^ (p - 1 - k)) % 2 = 1 := by
  have hstep : ∀ m : ℕ,
      (∑ k ∈ Finset.range (m + 1), (a : ℤ) ^ k * (-(b : ℤ)) ^ (m - k)) =
      (-(b : ℤ)) * (∑ k ∈ Finset.range m, (a : ℤ) ^ k * (-(b : ℤ)) ^ (m - 1 - k)) +
      (a : ℤ) ^ m := by
    intro m
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro k hk
    have hkm : k < m := Finset.mem_range.mp hk
    rw [show m - k = (m - 1 - k) + 1 by omega, pow_succ]
    ring
  have hb2 : b % 2 = 1 := Nat.odd_iff.mp hb
  have hbZ : (-(b : ℤ)) % 2 = 1 := by omega
  have hp2 : (p : ℤ) % 2 = 1 := by exact_mod_cast Nat.odd_iff.mp hpodd
  have haux : ∀ n : ℕ,
      (∑ k ∈ Finset.range n, (a : ℤ) ^ k * (-(b : ℤ)) ^ (n - 1 - k)) % 2 = (n : ℤ) % 2 := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      by_cases hm0 : m = 0
      · subst hm0; simp
      · have ham : ((a : ℤ) ^ m) % 2 = 1 := by
          have : (a ^ m) % 2 = 1 := Nat.odd_iff.mp (ha.pow (n := m))
          exact_mod_cast this
        have hmul : ((-(b : ℤ)) *
            (∑ k ∈ Finset.range m, (a : ℤ) ^ k * (-(b : ℤ)) ^ (m - 1 - k))) % 2 = (m : ℤ) % 2 := by
          have h1 := Int.mul_emod (-(b : ℤ))
            (∑ k ∈ Finset.range m, (a : ℤ) ^ k * (-(b : ℤ)) ^ (m - 1 - k)) 2
          rw [hbZ, ih] at h1
          omega
        rw [show m + 1 - 1 = m by omega, hstep m]
        have h2 := Int.add_emod ((-(b : ℤ)) *
          (∑ k ∈ Finset.range m, (a : ℤ) ^ k * (-(b : ℤ)) ^ (m - 1 - k))) ((a : ℤ) ^ m) 2
        rw [hmul, ham] at h2
        push_cast; omega
  rw [haux p, hp2]

private theorem alt_phi_binom {a b p : ℕ} (ha : 0 < a) (hp : p.Prime) (hpodd : Odd p) (hp3 : 3 ≤ p) :
    ∃ T : ℤ,
      (∑ k ∈ Finset.range p, (a : ℤ) ^ k * (-(b : ℤ)) ^ (p - 1 - k)) =
        (p : ℤ) * (b : ℤ) ^ (p - 1) + ((a : ℤ) + (b : ℤ)) * T ∧
      ((p : ℤ) ∣ (a : ℤ) + (b : ℤ) → (p : ℤ) ∣ T) ∧
      ((p : ℤ) ∣ (∑ k ∈ Finset.range p, (a : ℤ) ^ k * (-(b : ℤ)) ^ (p - 1 - k)) ↔
        (p : ℤ) ∣ (a : ℤ) + (b : ℤ)) := by
  set d : ℤ := (a : ℤ) + (b : ℤ)
  set Phi : ℤ := ∑ k ∈ Finset.range p, (a : ℤ) ^ k * (-(b : ℤ)) ^ (p - 1 - k)
  have hd_ne : d ≠ 0 := by dsimp only [d]; omega
  have ha_eq : (a : ℤ) = d + (-(b : ℤ)) := by dsimp only [d]; ring
  have hbin : (a : ℤ) ^ p =
      ∑ r ∈ Finset.range (p + 1), d ^ r * (-(b : ℤ)) ^ (p - r) * (p.choose r : ℤ) := by
    rw [ha_eq]; exact add_pow d (-(b : ℤ)) p
  have hpeel1 : (a : ℤ) ^ p + (b : ℤ) ^ p =
      ∑ r ∈ Finset.range p, d ^ (r + 1) * (-(b : ℤ)) ^ (p - (r + 1)) * (p.choose (r + 1) : ℤ) := by
    rw [hbin, Finset.sum_range_succ', pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right,
      Nat.cast_one, mul_one, hpodd.neg_pow]
    ring
  have hp1_even : Even (p - 1) := by obtain ⟨k, rfl⟩ := hpodd; exact ⟨k, by omega⟩
  have hnb_even : (-(b : ℤ)) ^ (p - 1) = (b : ℤ) ^ (p - 1) := by
    obtain ⟨k, hk⟩ := hp1_even
    rw [hk, show k + k = 2 * k by omega, pow_mul, pow_mul, show (-(b : ℤ)) ^ 2 = (b : ℤ) ^ 2 by ring]
  have hpeel2 :
      (∑ r ∈ Finset.range p, d ^ (r + 1) * (-(b : ℤ)) ^ (p - (r + 1)) * (p.choose (r + 1) : ℤ)) =
      (∑ r ∈ Finset.range (p - 1), d ^ (r + 2) * (-(b : ℤ)) ^ (p - (r + 2)) * (p.choose (r + 2) : ℤ)) +
      d * ((p : ℤ) * (b : ℤ) ^ (p - 1)) := by
    have hrg : Finset.range p = Finset.range ((p - 1) + 1) := by congr 1; omega
    rw [hrg, Finset.sum_range_succ', pow_one, Nat.choose_one_right, hnb_even]
    ring
  set T : ℤ := ∑ r ∈ Finset.range (p - 1), d ^ r * (-(b : ℤ)) ^ (p - (r + 2)) * (p.choose (r + 2) : ℤ)
  have htail :
      (∑ r ∈ Finset.range (p - 1), d ^ (r + 2) * (-(b : ℤ)) ^ (p - (r + 2)) * (p.choose (r + 2) : ℤ)) =
      d * (d * T) := by
    dsimp only [T]
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    rw [show r + 2 = r + 1 + 1 by omega, pow_succ, pow_succ]
    ring
  have hPhi_mul : d * Phi = (a : ℤ) ^ p + (b : ℤ) ^ p := alt_phi_mul_add a b hpodd
  have hPhi_eq : Phi = (p : ℤ) * (b : ℤ) ^ (p - 1) + d * T := by
    apply mul_left_cancel₀ hd_ne
    rw [hPhi_mul, hpeel1, hpeel2, htail]
    ring
  have hT_dvd : (p : ℤ) ∣ d → (p : ℤ) ∣ T := fun hpd => by
    apply Finset.dvd_sum
    intro r hr
    have hr_lt : r < p - 1 := Finset.mem_range.mp hr
    by_cases hlast : r + 2 < p
    · exact dvd_mul_of_dvd_right (Int.ofNat_dvd.mpr (hp.dvd_choose_self (by omega) hlast)) _
    · have hr_pos : 1 ≤ r := by omega
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow hpd (Nat.ne_of_gt hr_pos)) _) _
  have hPhi_iff : (p : ℤ) ∣ Phi ↔ (p : ℤ) ∣ d := by
    set Smid : ℤ :=
      ∑ r ∈ Finset.range (p - 2), d ^ r * (-(b : ℤ)) ^ (p - (r + 2)) * (p.choose (r + 2) : ℤ)
    have hSmid_dvd : (p : ℤ) ∣ Smid := by
      apply Finset.dvd_sum
      intro r hr
      have hr_lt : r < p - 2 := Finset.mem_range.mp hr
      exact dvd_mul_of_dvd_right (Int.ofNat_dvd.mpr (hp.dvd_choose_self (by omega) (by omega))) _
    have hT_peel : T = Smid + d ^ (p - 2) := by
      dsimp only [T, Smid]
      have hrg : Finset.range (p - 1) = Finset.range ((p - 2) + 1) := by congr 1; omega
      rw [hrg, Finset.sum_range_succ, show p - 2 + 2 = p by omega, Nat.sub_self, pow_zero,
        mul_one, Nat.choose_self, Nat.cast_one, mul_one]
    have hPhi_split : Phi = (p : ℤ) * (b : ℤ) ^ (p - 1) + d * Smid + d ^ (p - 1) := by
      have hd_pow : d * d ^ (p - 2) = d ^ (p - 1) := by
        rw [mul_comm, ← pow_succ, show p - 2 + 1 = p - 1 by omega]
      rw [hPhi_eq, hT_peel, mul_add, hd_pow, add_assoc]
    have hpref_dvd : (p : ℤ) ∣ (p : ℤ) * (b : ℤ) ^ (p - 1) + d * Smid :=
      dvd_add (dvd_mul_right (p : ℤ) _) (dvd_mul_of_dvd_right hSmid_dvd d)
    have hpZ : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
    constructor
    · intro hpPhi
      have hpd_pow : (p : ℤ) ∣ d ^ (p - 1) := by
        have hsub : d ^ (p - 1) = Phi - ((p : ℤ) * (b : ℤ) ^ (p - 1) + d * Smid) := by
          linear_combination -hPhi_split
        rw [hsub]; exact dvd_sub hpPhi hpref_dvd
      exact hpZ.dvd_of_dvd_pow hpd_pow
    · intro hpd
      rw [hPhi_split]
      exact dvd_add hpref_dvd (dvd_pow hpd (by omega))
  exact ⟨T, hPhi_eq, hT_dvd, hPhi_iff⟩

private theorem prime_dvd_alt_phi_mod2p {a b p r : ℕ} (hp : p.Prime) (hpodd : Odd p)
    (hr : r.Prime) (hr2 : r ≠ 2) (hra : ¬ r ∣ a) (hrb : ¬ r ∣ b) (hrab : ¬ r ∣ a + b)
    (hd : r ∣ a ^ p + b ^ p) : r % (2 * p) = 1 := by
  have : Fact r.Prime := ⟨hr⟩
  have ha0 : (a : ZMod r) ≠ 0 := fun h0 => hra ((ZMod.natCast_eq_zero_iff a r).mp h0)
  have hb0 : (b : ZMod r) ≠ 0 := fun h0 => hrb ((ZMod.natCast_eq_zero_iff b r).mp h0)
  have hnb0 : -(b : ZMod r) ≠ 0 := neg_ne_zero.mpr hb0
  have hsum : (a : ZMod r) ^ p + (b : ZMod r) ^ p = 0 := by
    have h0 := (ZMod.natCast_eq_zero_iff (a ^ p + b ^ p) r).mpr hd
    simpa only [Nat.cast_add, Nat.cast_pow] using h0
  set w : ZMod r := (a : ZMod r) / (-(b : ZMod r))
  have hw0 : w ≠ 0 := div_ne_zero ha0 hnb0
  have hw1 : w ≠ 1 := fun h1 => by
    have habZ : (a : ZMod r) = -(b : ZMod r) := (div_eq_one_iff_eq hnb0).mp h1
    have h0 : ((a + b : ℕ) : ZMod r) = 0 := by push_cast; linear_combination habZ
    exact hrab ((ZMod.natCast_eq_zero_iff (a + b) r).mp h0)
  have hwp : w ^ p = 1 := by
    dsimp only [w]
    rw [div_pow, hpodd.neg_pow]
    have ha_eq : (a : ZMod r) ^ p = -((b : ZMod r) ^ p) := by linear_combination hsum
    rw [ha_eq]
    exact div_self (neg_ne_zero.mpr (pow_ne_zero p hb0))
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

private theorem q_gt_one_unram {a b p Q : ℕ} (ha : 0 < a) (hab_lt : a < b) (hp3 : 3 ≤ p)
    (hQ_mul : (a + b) * Q = a ^ p + b ^ p) : 1 < Q := by
  have hb2 : 2 ≤ b := by omega
  have hb2_sq : 4 ≤ b ^ 2 := by nlinarith only [hb2]
  have hb3_gt : b < b ^ 3 := by nlinarith only [hb2, hb2_sq]
  have hb3_le : b ^ 3 ≤ b ^ p := Nat.pow_le_pow_right (by omega) hp3
  have ha1_le : a ≤ a ^ p := Nat.le_self_pow (by omega) a
  have hgt : a + b < a ^ p + b ^ p := by omega
  have hQ_gt : (a + b) * 1 < (a + b) * Q := by rw [mul_one, hQ_mul]; exact hgt
  exact Nat.lt_of_mul_lt_mul_left hQ_gt

private theorem q_gt_p_ram {a b p Q : ℕ} (hab_lt : a < b) (hp3 : 3 ≤ p)
    (hp3_ab : p ^ 3 ∣ a + b) (hQ_mul : (a + b) * Q = a ^ p + b ^ p) : p < Q := by
  have hab_pos : 0 < a + b := by omega
  have hp3_le : p ^ 3 ≤ a + b := Nat.le_of_dvd hab_pos hp3_ab
  have h2b : p ^ 3 < 2 * b := by omega
  have hp2 : 9 ≤ p ^ 2 := by nlinarith only [hp3]
  have hp3_ge : 9 * p ≤ p ^ 3 := by nlinarith only [hp2, hp3]
  have hb_ge : 4 * p ≤ b := by omega
  have hb2 : 2 * p < b ^ 2 := by nlinarith only [hp3, hb_ge]
  have hb3_le : b ^ 3 ≤ b ^ p := Nat.pow_le_pow_right (by omega) hp3
  have hb3_gt : p * (a + b) < b ^ 3 := by
    have h1 : p * (a + b) < p * (2 * b) := by nlinarith only [hp3, hab_lt]
    have h2 : p * (2 * b) = (2 * p) * b := by ring
    have h3 : (2 * p) * b < b ^ 2 * b := Nat.mul_lt_mul_of_pos_right hb2 (by omega)
    have h4 : b ^ 2 * b = b ^ 3 := by ring
    omega
  have hQ_gt : (a + b) * p < (a + b) * Q := by rw [hQ_mul, mul_comm]; omega
  exact Nat.lt_of_mul_lt_mul_left hQ_gt

private theorem prime_ge13_of_mod4_ne5 {q : ℕ} (hq : q.Prime) (hq4 : q % 4 = 1) (hq5 : q ≠ 5) :
    13 ≤ q := by
  by_contra hlt
  have h2 : 2 ≤ q := hq.two_le
  rcases (by omega : q = 5 ∨ q = 9) with rfl | rfl
  · exact hq5 rfl
  · exact absurd hq (by decide)

private theorem prime_ge41_of_mod20 {q : ℕ} (hq : q.Prime) (hq20 : q % 20 = 1) : 41 ≤ q := by
  by_contra hlt
  have h2 : 2 ≤ q := hq.two_le
  have : q = 21 := by omega
  rw [this] at hq
  exact absurd hq (by decide)

private theorem mod_4j_of_mod2j_mod4 {j q : ℕ} (hjodd : Odd j) (hj2 : 2 ≤ j) (hq2 : 2 ≤ q)
    (h2j : q % (2 * j) = 1) (h4 : q % 4 = 1) : q % (4 * j) = 1 := by
  have hjd : j ∣ q - 1 := by
    have hdiv : 2 * j * (q / (2 * j)) + q % (2 * j) = q := Nat.div_add_mod q (2 * j)
    rw [h2j] at hdiv
    refine ⟨2 * (q / (2 * j)), ?_⟩
    have hsub : q - 1 = 2 * j * (q / (2 * j)) := by omega
    rw [hsub]; ring
  have h4d : 4 ∣ q - 1 := ⟨(q - 1) / 4, by omega⟩
  have hcop4j : Nat.Coprime 4 j := by
    have h2j_cop : Nat.Coprime 2 j := Nat.coprime_two_left.mpr hjodd
    simpa only [show (2 : ℕ) ^ 2 = 4 by rfl] using h2j_cop.pow_left 2
  obtain ⟨k, hk⟩ := hcop4j.mul_dvd_of_dvd_of_dvd h4d hjd
  have hq_eq : q = 4 * j * k + 1 := by omega
  rw [hq_eq, Nat.mul_add_mod]
  exact Nat.mod_eq_of_lt (by omega)

private theorem even_branch_descent (h1 : H1) {j r₀ s v : ℕ}
    (hj : j.Prime) (hjodd : Odd j) (hj5 : 5 ≤ j)
    (hr0 : 0 < r₀) (hs : 0 < s) (hv : 0 < v) (hsodd : Odd s) (hvodd : Odd v) (hv8 : v % 8 = 1)
    (h2rs : (2 * r₀).Coprime s) (hsv : s.Coprime v) (hrv : r₀.Coprime v)
    (heq : (s ^ 2) ^ j + 2 ^ (2 * j - 6) * (r₀ ^ 2) ^ j = v ^ j) : False := by
  have hrs : r₀.Coprime s := (Nat.coprime_mul_iff_left.mp h2rs).2
  have hv_pr : ∀ q : ℕ, q.Prime → q ∣ v → q % 4 = 1 := fun q hq hqv => by
    have hqodd : Odd q := by
      by_contra hne
      have h2q : 2 ∣ q := ⟨q / 2, by rw [Nat.odd_iff] at hne; omega⟩
      have h2v : 2 ∣ v := dvd_trans h2q hqv
      obtain ⟨k, hk⟩ := hvodd; obtain ⟨m, hm⟩ := h2v; omega
    have hsum_sq : (s ^ j) ^ 2 + (2 ^ (j - 3) * r₀ ^ j) ^ 2 = v ^ j := by
      have h1a : (s ^ j) ^ 2 = (s ^ 2) ^ j := by rw [← pow_mul, ← pow_mul, mul_comm]
      have h2a : (2 ^ (j - 3) * r₀ ^ j) ^ 2 = 2 ^ (2 * j - 6) * (r₀ ^ 2) ^ j := by
        rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, show (j - 3) * 2 = 2 * j - 6 by omega,
          mul_comm j 2]
      rw [h1a, h2a, heq]
    have hcop_sq : (s ^ j).Coprime (2 ^ (j - 3) * r₀ ^ j) := by
      have h2s : (2 : ℕ).Coprime s := (Nat.coprime_mul_iff_left.mp h2rs).1
      exact ((h2s.symm.pow_right (j - 3)).mul_right (hrs.symm.pow_right j)).pow_left j
    exact prime_dvd_sq_add_sq_mod4 hcop_sq hq hqodd (hsum_sq ▸ dvd_pow hqv (by omega))
  have hterm_pos : 0 < 2 ^ (2 * j - 6) * (r₀ ^ 2) ^ j := by positivity
  have hs2_lt_v : s ^ 2 < v := by
    by_contra hle
    have hpow : v ^ j ≤ (s ^ 2) ^ j := Nat.pow_le_pow_left (by omega) j
    omega
  set d : ℕ := v - s ^ 2
  set Q : ℕ := ∑ k ∈ Finset.range j, v ^ k * (s ^ 2) ^ (j - 1 - k)
  have hd_pos : 0 < d := by dsimp only [d]; omega
  have hmul : d * Q = 2 ^ (2 * j - 6) * r₀ ^ (2 * j) := by
    have h1a := sub_phi_mul v (s ^ 2) (Nat.le_trans (by decide : 1 ≤ 5) hj5) hs2_lt_v.le
    have hsub : v ^ j - (s ^ 2) ^ j = 2 ^ (2 * j - 6) * (r₀ ^ 2) ^ j := by omega
    rw [hsub, ← pow_mul] at h1a
    exact h1a
  have hQ_odd : Odd Q := sub_phi_odd hvodd (hsodd.pow) hjodd
  have h2Q : Nat.Coprime (2 ^ (2 * j - 6)) Q := (Nat.coprime_two_left.mpr hQ_odd).pow_left _
  have h2pow_dvd : 2 ^ (2 * j - 6) ∣ d :=
    h2Q.dvd_of_dvd_mul_right ⟨r₀ ^ (2 * j), hmul⟩
  have h16_dvd : 16 ∣ d := dvd_trans (pow_dvd_pow 2 (by omega : 4 ≤ 2 * j - 6)) h2pow_dvd
  have h256_dvd : 7 ≤ j → 256 ∣ d := fun hj7 =>
    dvd_trans (pow_dvd_pow 2 (by omega : 8 ≤ 2 * j - 6)) h2pow_dvd
  have hs2_mod16 : s ^ 2 % 16 = v % 16 := by
    obtain ⟨k, hk⟩ := h16_dvd
    have hv_eq : v = s ^ 2 + 16 * k := by dsimp only [d] at hk; omega
    omega
  have hv17 : 17 ≤ v := by
    have h16_le : 16 ≤ d := Nat.le_of_dvd hd_pos h16_dvd
    have hs2_ge : 1 ≤ s ^ 2 := Nat.one_le_pow 2 s hs
    dsimp only [d] at h16_le
    omega
  obtain ⟨T, hQ_eq, hT_dvd, hQ_iff, hT_pos⟩ := sub_phi_binom hs2_lt_v hj (by omega)
  have hQ_gt_j : j < Q := by
    have hs_ge : 1 ≤ (s ^ 2) ^ (j - 1) := Nat.one_le_pow _ _ (Nat.one_le_pow 2 s hs)
    have h1j : j ≤ j * (s ^ 2) ^ (j - 1) := Nat.le_mul_of_pos_right j hs_ge
    have h2j : 0 < d * T := Nat.mul_pos hd_pos hT_pos
    exact Nat.lt_of_le_of_lt h1j (by dsimp only [Q]; rw [hQ_eq]; exact Nat.lt_add_of_pos_right h2j)
  have hgcd_dvd : ∀ q : ℕ, q.Prime → q ∣ d → q ∣ Q → q = j := by
    intro q hq hqd hqQ
    have hq_j : q ∣ j * (s ^ 2) ^ (j - 1) := by
      have hsub : j * (s ^ 2) ^ (j - 1) + d * T = Q := hQ_eq.symm
      exact (Nat.dvd_add_left (dvd_mul_of_dvd_left hqd T)).mp (hsub.symm ▸ hqQ)
    rcases hq.dvd_mul.mp hq_j with hqj | hqs
    · exact ((hj.dvd_iff_eq hq.ne_one).mp hqj).symm
    · have hqs1 : q ∣ s := hq.dvd_of_dvd_pow (hq.dvd_of_dvd_pow hqs)
      have hqv : q ∣ v := by
        have hsum : d + s ^ 2 = v := Nat.sub_add_cancel hs2_lt_v.le
        rw [← hsum]
        exact dvd_add hqd (dvd_pow hqs1 (by decide))
      exact absurd (hsv.gcd_eq_one ▸ Nat.dvd_gcd hqs1 hqv) hq.not_dvd_one
  have hQ_prime_mod : ∀ q : ℕ, q.Prime → q ∣ Q → q ≠ j → q % (2 * j) = 1 := by
    intro q hq hqQ hqj
    have hq2 : q ≠ 2 := fun h2 => by
      subst h2
      obtain ⟨k, hk⟩ := hQ_odd
      obtain ⟨m, hm⟩ := hqQ
      omega
    have hqd_n : ¬ q ∣ d := fun hqd => hqj (hgcd_dvd q hq hqd hqQ)
    have hq_sub : q ∣ v ^ j - (s ^ 2) ^ j := by
      rw [← sub_phi_mul v (s ^ 2) (by omega) hs2_lt_v.le]
      exact dvd_mul_of_dvd_right hqQ d
    have hqv_n : ¬ q ∣ v := fun hqv => by
      have hqs2 : q ∣ (s ^ 2) ^ j := by
        have hnat : (v ^ j - (s ^ 2) ^ j) + (s ^ 2) ^ j = v ^ j :=
          Nat.sub_add_cancel (Nat.pow_le_pow_left hs2_lt_v.le j)
        exact (Nat.dvd_add_right hq_sub).mp (hnat.symm ▸ dvd_pow hqv (by omega))
      have hqs1 : q ∣ s := hq.dvd_of_dvd_pow (hq.dvd_of_dvd_pow hqs2)
      exact hq.not_dvd_one (hsv.gcd_eq_one ▸ Nat.dvd_gcd hqs1 hqv)
    have hqs2_n : ¬ q ∣ s ^ 2 := fun hqs2 => by
      have hqs1 : q ∣ s := hq.dvd_of_dvd_pow hqs2
      have hqvj : q ∣ v ^ j := by
        have hnat : (v ^ j - (s ^ 2) ^ j) + (s ^ 2) ^ j = v ^ j :=
          Nat.sub_add_cancel (Nat.pow_le_pow_left hs2_lt_v.le j)
        rw [← hnat]
        exact dvd_add hq_sub (dvd_pow hqs2 (by omega))
      exact hq.not_dvd_one (hsv.gcd_eq_one ▸ Nat.dvd_gcd hqs1 (hq.dvd_of_dvd_pow hqvj))
    exact prime_dvd_sub_phi_mod2p hs2_lt_v hj hjodd hq hq2 hqv_n hqs2_n hqd_n hq_sub
  have ⟨d0, hd0⟩ := h2pow_dvd
  have hmul0 : d0 * Q = r₀ ^ (2 * j) := by
    have h2pos : 0 < 2 ^ (2 * j - 6) := by positivity
    apply Nat.eq_of_mul_eq_mul_left h2pos
    have h1a : 2 ^ (2 * j - 6) * (d0 * Q) = d * Q := by rw [hd0]; ring
    rw [h1a, hmul]
  by_cases hjr : j ∣ r₀
  · have hj_dq : j ∣ d * Q := by
      rw [hmul]
      exact dvd_mul_of_dvd_right (dvd_pow hjr (by omega)) _
    have hjd : j ∣ d := by
      rcases hj.dvd_mul.mp hj_dq with h | h
      · exact h
      · exact hQ_iff.mp h
    have hjQ : j ∣ Q := hQ_iff.mpr hjd
    have hjs_n : ¬ j ∣ s := fun hjs =>
      hj.not_dvd_one (hrs.gcd_eq_one ▸ Nat.dvd_gcd hjr hjs)
    have hj2Q_n : ¬ j ^ 2 ∣ Q := fun hj2Q => by
      have hj2_dT : j ^ 2 ∣ d * T := by
        have ⟨a1, ha1⟩ := hjd
        obtain ⟨a2, ha2⟩ := hT_dvd hjd
        exact ⟨a1 * a2, by rw [ha1, ha2]; ring⟩
      have hj2_term : j ^ 2 ∣ j * (s ^ 2) ^ (j - 1) :=
        (Nat.dvd_add_left hj2_dT).mp (hQ_eq ▸ hj2Q)
      have hj_s2 : j ∣ (s ^ 2) ^ (j - 1) := by
        obtain ⟨k, hk⟩ := hj2_term
        exact ⟨k, by
          apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < j)
          rw [hk]; ring⟩
      exact hjs_n (hj.dvd_of_dvd_pow (hj.dvd_of_dvd_pow hj_s2))
    obtain ⟨Q1, hQ1⟩ := hjQ
    have hjQ1_n : ¬ j ∣ Q1 := fun h => hj2Q_n (by
      obtain ⟨k, hk⟩ := h
      exact ⟨k, by rw [hQ1, hk]; ring⟩)
    obtain ⟨r1, hr1⟩ := hjr
    have hr1_pos : 0 < r1 := by
      by_contra h0; have : r1 = 0 := by omega
      rw [this, mul_zero] at hr1; omega
    have hmul1 : d0 * Q1 = j ^ (2 * j - 1) * r1 ^ (2 * j) := by
      apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < j)
      have h1a : j * (d0 * Q1) = d0 * Q := by rw [hQ1]; ring
      have h2a : j * (j ^ (2 * j - 1) * r1 ^ (2 * j)) = (j * r1) ^ (2 * j) := by
        rw [mul_pow, ← mul_assoc, ← pow_succ', show (2 * j - 1) + 1 = 2 * j by omega]
      rw [h1a, h2a, ← hr1, hmul0]
    have hjpow_cop : (j ^ (2 * j - 1)).Coprime Q1 :=
      (hj.coprime_iff_not_dvd.mpr hjQ1_n).pow_left _
    have hjpow_dvd : j ^ (2 * j - 1) ∣ d0 :=
      hjpow_cop.dvd_of_dvd_mul_right ⟨r1 ^ (2 * j), hmul1⟩
    obtain ⟨d1, hd1⟩ := hjpow_dvd
    have hmul2 : d1 * Q1 = r1 ^ (2 * j) := by
      apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < j ^ (2 * j - 1))
      have h1a : j ^ (2 * j - 1) * (d1 * Q1) = d0 * Q1 := by rw [hd1]; ring
      rw [h1a, hmul1]
    have hcop2 : d1.Coprime Q1 := by
      refine Nat.coprime_of_dvd fun q hq hqd1 hqQ1 => ?_
      have hqd : q ∣ d := by
        rw [hd0, hd1]
        exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hqd1 _) _
      have hqQ : q ∣ Q := dvd_trans hqQ1 ⟨j, by rw [hQ1, mul_comm]⟩
      have hqj : q = j := hgcd_dvd q hq hqd hqQ
      exact hjQ1_n (hqj ▸ hqQ1)
    obtain ⟨x, y, hx, hy⟩ := coprime_mul_eq_pow_both hcop2 hmul2
    have hxy_pow : (x * y) ^ (2 * j) = r1 ^ (2 * j) := by rw [mul_pow, ← hx, ← hy, hmul2]
    have hxy_eq : x * y = r1 := Nat.pow_left_injective (by omega : 2 * j ≠ 0) hxy_pow
    have hx_pos : 0 < x := by
      by_contra h0; have : x = 0 := by omega
      rw [this, zero_mul] at hxy_eq; omega
    have hy_pos : 0 < y := by
      by_contra h0; have : y = 0 := by omega
      rw [this, mul_zero] at hxy_eq; omega
    have hcop_xy : x.Coprime y := by
      refine Nat.coprime_of_dvd fun q hq hqx hqy => ?_
      exact hq.not_dvd_one (hcop2.gcd_eq_one ▸
        Nat.dvd_gcd (hx ▸ dvd_pow hqx (by omega)) (hy ▸ dvd_pow hqy (by omega)))
    have hy_odd : Odd y := by
      by_contra hne
      have h2y : 2 ∣ y := ⟨y / 2, by rw [Nat.odd_iff] at hne; omega⟩
      have h2Q : 2 ∣ Q := by
        rw [hQ1, hy]
        exact dvd_mul_of_dvd_right (dvd_pow h2y (by omega)) j
      obtain ⟨k, hk⟩ := hQ_odd; obtain ⟨m, hm⟩ := h2Q; omega
    have hjy_n : ¬ j ∣ y := fun hjy => hjQ1_n (hy ▸ dvd_pow hjy (by omega))
    have hy_pr : ∀ q : ℕ, q.Prime → q ∣ y → q % (2 * j) = 1 := fun q hq hqy => by
      have hqQ : q ∣ Q := by rw [hQ1, hy]; exact dvd_mul_of_dvd_right (dvd_pow hqy (by omega)) j
      have hqj : q ≠ j := fun h => hjy_n (h ▸ hqy)
      exact hQ_prime_mod q hq hqQ hqj
    have hy_mod : y % (2 * j) = 1 := mod_eq_one_of_prime_dvd_mod_eq_one (by omega) y hy_pos hy_pr
    have hy_gt1 : 1 < y := by
      by_contra hle
      have hy1 : y = 1 := by omega
      rw [hy1, one_pow] at hy
      rw [hy, mul_one] at hQ1
      omega
    have hy_lb : 2 * j + 1 ≤ y := lb_of_gt_one_mod (by omega) hy_gt1 hy_mod
    have hr0_eq : r₀ = j * x * y := by rw [hr1, ← hxy_eq]; ring
    have hr0_lb : 2 * j + 1 ≤ r₀ := by
      have h1a : 1 ≤ j * x := by nlinarith only [hj5, hx_pos]
      nlinarith only [hr0_eq, hy_lb, h1a]
    have hv_eq : v = s ^ 2 + 2 ^ (2 * j - 6) * j ^ (2 * j - 1) * x ^ (2 * j) := by
      have : d = 2 ^ (2 * j - 6) * j ^ (2 * j - 1) * x ^ (2 * j) := by
        rw [hd0, hd1, hx]; ring
      dsimp only [d] at this
      omega
    have hQ_ram : Q = j * y ^ (2 * j) := by rw [hQ1, hy]
    exact h1 j r₀ s v x y hj hjodd hj5 hr0 hs hv hx_pos hy_pos hs2_lt_v hv17 hr0_lb
      hsodd hvodd hv8 hs2_mod16 hv_pr h2pow_dvd h256_dvd h2rs hsv hrv hcop_xy hy_odd hjy_n hy_lb
      hy_pr hy_mod (Or.inr ⟨⟨r1, hr1⟩, hr0_eq, hv_eq, hQ_ram⟩) heq
  · have hjd_n : ¬ j ∣ d := fun hjd => by
      have hj_mul : j ∣ 2 ^ (2 * j - 6) * r₀ ^ (2 * j) := by
        rw [← hmul]; exact dvd_mul_of_dvd_left hjd Q
      rcases hj.dvd_mul.mp hj_mul with h2 | hrp
      · have : j ∣ 2 := hj.dvd_of_dvd_pow h2
        have : j ≤ 2 := Nat.le_of_dvd (by decide) this
        omega
      · exact hjr (hj.dvd_of_dvd_pow hrp)
    have hcop0 : d0.Coprime Q := by
      refine Nat.coprime_of_dvd fun q hq hqd0 hqQ => ?_
      have hqd : q ∣ d := dvd_trans hqd0 ⟨2 ^ (2 * j - 6), by rw [hd0, mul_comm]⟩
      have hqj : q = j := hgcd_dvd q hq hqd hqQ
      exact hjd_n (hqj ▸ hqd)
    obtain ⟨x, y, hx, hy⟩ := coprime_mul_eq_pow_both hcop0 hmul0
    have hxy_pow : (x * y) ^ (2 * j) = r₀ ^ (2 * j) := by rw [mul_pow, ← hx, ← hy, hmul0]
    have hxy_eq : x * y = r₀ := Nat.pow_left_injective (by omega : 2 * j ≠ 0) hxy_pow
    have hx_pos : 0 < x := by
      by_contra h0; have : x = 0 := by omega
      rw [this, zero_mul] at hxy_eq; omega
    have hy_pos : 0 < y := by
      by_contra h0; have : y = 0 := by omega
      rw [this, mul_zero] at hxy_eq; omega
    have hcop_xy : x.Coprime y := by
      refine Nat.coprime_of_dvd fun q hq hqx hqy => ?_
      exact hq.not_dvd_one (hcop0.gcd_eq_one ▸
        Nat.dvd_gcd (hx ▸ dvd_pow hqx (by omega)) (hy ▸ dvd_pow hqy (by omega)))
    have hy_odd : Odd y := by
      by_contra hne
      have h2y : 2 ∣ y := ⟨y / 2, by rw [Nat.odd_iff] at hne; omega⟩
      have h2Q : 2 ∣ Q := hy ▸ dvd_pow h2y (by omega)
      obtain ⟨k, hk⟩ := hQ_odd; obtain ⟨m, hm⟩ := h2Q; omega
    have hjy_n : ¬ j ∣ y := fun hjy => hjr (hxy_eq ▸ dvd_mul_of_dvd_right hjy x)
    have hy_pr : ∀ q : ℕ, q.Prime → q ∣ y → q % (2 * j) = 1 := fun q hq hqy => by
      have hqQ : q ∣ Q := hy ▸ dvd_pow hqy (by omega)
      have hqj : q ≠ j := fun h => hjy_n (h ▸ hqy)
      exact hQ_prime_mod q hq hqQ hqj
    have hy_mod : y % (2 * j) = 1 := mod_eq_one_of_prime_dvd_mod_eq_one (by omega) y hy_pos hy_pr
    have hy_gt1 : 1 < y := by
      by_contra hle
      have hy1 : y = 1 := by omega
      rw [hy1, one_pow] at hy
      omega
    have hy_lb : 2 * j + 1 ≤ y := lb_of_gt_one_mod (by omega) hy_gt1 hy_mod
    have hr0_lb : 2 * j + 1 ≤ r₀ := by nlinarith only [hxy_eq, hy_lb, hx_pos]
    have hv_eq : v = s ^ 2 + 2 ^ (2 * j - 6) * x ^ (2 * j) := by
      have : d = 2 ^ (2 * j - 6) * x ^ (2 * j) := by rw [hd0, hx]
      dsimp only [d] at this
      omega
    exact h1 j r₀ s v x y hj hjodd hj5 hr0 hs hv hx_pos hy_pos hs2_lt_v hv17 hr0_lb
      hsodd hvodd hv8 hs2_mod16 hv_pr h2pow_dvd h256_dvd h2rs hsv hrv hcop_xy hy_odd hjy_n hy_lb
      hy_pr hy_mod (Or.inl ⟨hjr, hxy_eq.symm, hv_eq, hy⟩) heq

private theorem odd_branch_descent (h2 : H2) (h3 : H3) {j r s v : ℕ}
    (hj : j.Prime) (hjodd : Odd j) (hj5 : 5 ≤ j)
    (hr : 0 < r) (hrs_lt : r < s) (hv : 0 < v)
    (hrodd : Odd r) (hsodd : Odd s) (hvodd : Odd v) (hv4 : v % 4 = 1)
    (hrs : r.Coprime s) (hrv : r.Coprime v) (hsv : s.Coprime v)
    (heq : (r ^ 2) ^ j + (s ^ 2) ^ j = 2 * v ^ j) : False := by
  have hr2_odd : Odd (r ^ 2) := hrodd.pow
  have hs2_odd : Odd (s ^ 2) := hsodd.pow
  have hsum_mod8 : (r ^ 2 + s ^ 2) % 8 = 2 := by
    have hr8 : r ^ 2 % 8 = 1 := by
      obtain ⟨k, hk⟩ := hrodd
      have h1a : r ^ 2 = 4 * (k * (k + 1)) + 1 := by rw [hk]; ring
      obtain ⟨m, hm⟩ := Nat.even_mul_succ_self k
      omega
    have hs8 : s ^ 2 % 8 = 1 := by
      obtain ⟨k, hk⟩ := hsodd
      have h1a : s ^ 2 = 4 * (k * (k + 1)) + 1 := by rw [hk]; ring
      obtain ⟨m, hm⟩ := Nat.even_mul_succ_self k
      omega
    omega
  set M : ℕ := (r ^ 2 + s ^ 2) / 2
  have hM_eq : r ^ 2 + s ^ 2 = 2 * M := by dsimp only [M]; omega
  have hM_odd : Odd M := Nat.odd_iff.mpr (by omega)
  have hM_ge5 : 5 ≤ M := by
    have hs3 : 3 ≤ s := by
      obtain ⟨k, hk⟩ := hsodd
      obtain ⟨m, hm⟩ := hrodd
      omega
    have : 10 ≤ r ^ 2 + s ^ 2 := by nlinarith only [hr, hs3]
    omega
  have hM_pr : ∀ q : ℕ, q.Prime → q ∣ M → q % 4 = 1 := fun q hq hqM => by
    have hqodd : Odd q := by
      by_contra hne
      have h2q : 2 ∣ q := ⟨q / 2, by rw [Nat.odd_iff] at hne; omega⟩
      have h2M : 2 ∣ M := dvd_trans h2q hqM
      obtain ⟨k, hk⟩ := hM_odd; obtain ⟨m, hm⟩ := h2M; omega
    exact prime_dvd_sq_add_sq_mod4 hrs hq hqodd (dvd_trans hqM ⟨2, by rw [hM_eq, mul_comm]⟩)
  set Phi : ℤ := ∑ k ∈ Finset.range j, (r ^ 2 : ℤ) ^ k * (-(s ^ 2 : ℤ)) ^ (j - 1 - k)
  have hPhi_mul : ((r ^ 2 : ℤ) + (s ^ 2 : ℤ)) * Phi = 2 * (v : ℤ) ^ j := by
    dsimp only [Phi]
    have h1a := alt_phi_mul_add (r ^ 2) (s ^ 2) hjodd
    simp only [Nat.cast_pow] at h1a
    have heqZ : ((r ^ 2 : ℤ)) ^ j + ((s ^ 2 : ℤ)) ^ j = 2 * (v : ℤ) ^ j := by exact_mod_cast heq
    rw [h1a, heqZ]
  have hMQ_Z : (M : ℤ) * Phi = (v : ℤ) ^ j := by
    have h2M : (r ^ 2 : ℤ) + (s ^ 2 : ℤ) = 2 * (M : ℤ) := by exact_mod_cast hM_eq
    rw [h2M] at hPhi_mul
    exact mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0) (by linear_combination hPhi_mul)
  have hPhi_pos : 0 < Phi := by
    have hvj_pos : (0 : ℤ) < (v : ℤ) ^ j := by positivity
    have hMZ : (5 : ℤ) ≤ (M : ℤ) := by exact_mod_cast hM_ge5
    nlinarith only [hMQ_Z, hMZ, hvj_pos]
  set Q : ℕ := Phi.toNat
  have hQZ : (Q : ℤ) = Phi := Int.toNat_of_nonneg hPhi_pos.le
  have hMQ : M * Q = v ^ j := by
    have hZ : ((M * Q : ℕ) : ℤ) = ((v ^ j : ℕ) : ℤ) := by
      push_cast; rw [hQZ]; exact hMQ_Z
    exact_mod_cast hZ
  have hQ_mul_sum : (r ^ 2 + s ^ 2) * Q = (r ^ 2) ^ j + (s ^ 2) ^ j := by
    rw [hM_eq, mul_assoc, hMQ, heq]
  have hQ_odd : Odd Q := by
    have h1a := alt_phi_odd_of_odd hr2_odd hs2_odd hjodd
    simp only [Nat.cast_pow] at h1a
    change Phi % 2 = 1 at h1a
    exact Nat.odd_iff.mpr (by omega)
  have hr2_lt_s2 : r ^ 2 < s ^ 2 := by nlinarith only [hr, hrs_lt]
  have hr2_pos : 0 < r ^ 2 := by positivity
  obtain ⟨T, hPhi_eq, hT_dvd, hPhi_iff⟩ := alt_phi_binom hr2_pos hj hjodd (by omega)
  simp only [Nat.cast_pow] at hPhi_eq hT_dvd hPhi_iff
  change Phi = (j : ℤ) * ((s : ℤ) ^ 2) ^ (j - 1) + ((r : ℤ) ^ 2 + (s : ℤ) ^ 2) * T at hPhi_eq
  change (j : ℤ) ∣ Phi ↔ (j : ℤ) ∣ (r : ℤ) ^ 2 + (s : ℤ) ^ 2 at hPhi_iff
  have hjQ_iff_M : j ∣ Q ↔ j ∣ M := by
    have h1a : (j : ℤ) ∣ (Q : ℤ) ↔ (j : ℤ) ∣ (r ^ 2 : ℤ) + (s ^ 2 : ℤ) := by
      rw [hQZ]; exact hPhi_iff
    rw [Int.ofNat_dvd] at h1a
    have h2a : (j : ℤ) ∣ (r ^ 2 : ℤ) + (s ^ 2 : ℤ) ↔ j ∣ 2 * M := by
      rw [show (r ^ 2 : ℤ) + (s ^ 2 : ℤ) = ((2 * M : ℕ) : ℤ) by exact_mod_cast hM_eq, Int.ofNat_dvd]
    rw [h2a] at h1a
    have h3a : j ∣ 2 * M ↔ j ∣ M := by
      constructor
      · intro h; exact (Nat.coprime_two_right.mpr hjodd).dvd_of_dvd_mul_left h
      · intro h; exact dvd_mul_of_dvd_right h 2
    exact h1a.trans h3a
  have hjv_mod4 : j ∣ v → j % 4 = 1 := fun hjv => by
    have hjMQ : j ∣ M * Q := hMQ ▸ dvd_pow hjv (by omega)
    have hjM : j ∣ M := by
      rcases hj.dvd_mul.mp hjMQ with h | h
      · exact h
      · exact hjQ_iff_M.mp h
    exact hM_pr j hj hjM
  have hj_mod4_kill : j % 4 = 3 → ¬ j ∣ v := fun h3 hjv => by
    have := hjv_mod4 hjv; omega
  have hgcd_dvd : ∀ q : ℕ, q.Prime → q ∣ M → q ∣ Q → q = j := by
    intro q hq hqM hqQ
    have hq_sum : (q : ℤ) ∣ (r ^ 2 : ℤ) + (s ^ 2 : ℤ) := by
      rw [show (r ^ 2 : ℤ) + (s ^ 2 : ℤ) = ((2 * M : ℕ) : ℤ) by exact_mod_cast hM_eq]
      exact Int.ofNat_dvd.mpr (dvd_mul_of_dvd_right hqM 2)
    have hq_Phi : (q : ℤ) ∣ Phi := by rw [← hQZ]; exact Int.ofNat_dvd.mpr hqQ
    have hq_term : (q : ℤ) ∣ (j : ℤ) * ((s ^ 2 : ℤ)) ^ (j - 1) := by
      have hsub : (j : ℤ) * ((s ^ 2 : ℤ)) ^ (j - 1) =
          Phi - ((r ^ 2 : ℤ) + (s ^ 2 : ℤ)) * T := by
        linear_combination -hPhi_eq
      rw [hsub]
      exact dvd_sub hq_Phi (dvd_mul_of_dvd_left hq_sum T)
    have hq_nat : q ∣ j * (s ^ 2) ^ (j - 1) := Int.ofNat_dvd.mp (by push_cast; exact hq_term)
    rcases hq.dvd_mul.mp hq_nat with hqj | hqs
    · exact ((hj.dvd_iff_eq hq.ne_one).mp hqj).symm
    · have hqs1 : q ∣ s := hq.dvd_of_dvd_pow (hq.dvd_of_dvd_pow hqs)
      have hqv : q ∣ v := hq.dvd_of_dvd_pow (hMQ ▸ dvd_mul_of_dvd_right hqQ M)
      exact absurd (hsv.gcd_eq_one ▸ Nat.dvd_gcd hqs1 hqv) hq.not_dvd_one
  have hQ_prime_mod : ∀ q : ℕ, q.Prime → q ∣ Q → q ≠ j → q % (4 * j) = 1 := by
    intro q hq hqQ hqj
    have hq2 : q ≠ 2 := fun h2 => by
      subst h2; obtain ⟨k, hk⟩ := hQ_odd; obtain ⟨m, hm⟩ := hqQ; omega
    have hqodd : Odd q := hq.odd_of_ne_two hq2
    have hqM_n : ¬ q ∣ M := fun hqM => hqj (hgcd_dvd q hq hqM hqQ)
    have hqsum_n : ¬ q ∣ r ^ 2 + s ^ 2 := fun h => by
      rw [hM_eq] at h
      exact hqM_n ((Nat.coprime_two_right.mpr hqodd).dvd_of_dvd_mul_left h)
    have hqv : q ∣ v := hq.dvd_of_dvd_pow (hMQ ▸ dvd_mul_of_dvd_right hqQ M)
    have hqr2_n : ¬ q ∣ r ^ 2 := fun h =>
      hq.not_dvd_one (hrv.gcd_eq_one ▸ Nat.dvd_gcd (hq.dvd_of_dvd_pow h) hqv)
    have hqs2_n : ¬ q ∣ s ^ 2 := fun h =>
      hq.not_dvd_one (hsv.gcd_eq_one ▸ Nat.dvd_gcd (hq.dvd_of_dvd_pow h) hqv)
    have hq_pow : q ∣ (r ^ 2) ^ j + (s ^ 2) ^ j :=
      hQ_mul_sum ▸ dvd_mul_of_dvd_right hqQ (r ^ 2 + s ^ 2)
    have h2j : q % (2 * j) = 1 :=
      prime_dvd_alt_phi_mod2p hj hjodd hq hq2 hqr2_n hqs2_n hqsum_n hq_pow
    have h4 : q % 4 = 1 := by
      have hsq : (r ^ j) ^ 2 + (s ^ j) ^ 2 = (r ^ 2) ^ j + (s ^ 2) ^ j := by
        rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm j 2]
      exact prime_dvd_sq_add_sq_mod4 ((hrs.pow_left j).pow_right j) hq hqodd (hsq ▸ hq_pow)
    exact mod_4j_of_mod2j_mod4 hjodd hj.two_le hq.two_le h2j h4
  by_cases hjv : j ∣ v
  · have hj4 : j % 4 = 1 := hjv_mod4 hjv
    have hjMQ : j ∣ M * Q := hMQ ▸ dvd_pow hjv (by omega)
    have hjM : j ∣ M := by
      rcases hj.dvd_mul.mp hjMQ with h | h
      · exact h
      · exact hjQ_iff_M.mp h
    have hjQ : j ∣ Q := hjQ_iff_M.mpr hjM
    have hjs_n : ¬ j ∣ s := fun hjs =>
      hj.not_dvd_one (hsv.gcd_eq_one ▸ Nat.dvd_gcd hjs hjv)
    have hj2Q_n : ¬ j ^ 2 ∣ Q := fun hj2Q => by
      have hj_sumZ : (j : ℤ) ∣ (r ^ 2 : ℤ) + (s ^ 2 : ℤ) := by
        rw [show (r ^ 2 : ℤ) + (s ^ 2 : ℤ) = ((2 * M : ℕ) : ℤ) by exact_mod_cast hM_eq]
        exact Int.ofNat_dvd.mpr (dvd_mul_of_dvd_right hjM 2)
      have hj2_dT : (j : ℤ) ^ 2 ∣ ((r ^ 2 : ℤ) + (s ^ 2 : ℤ)) * T := by
        have ⟨a1, ha1⟩ := hj_sumZ
        obtain ⟨a2, ha2⟩ := hT_dvd hj_sumZ
        exact ⟨a1 * a2, by rw [ha1, ha2]; ring⟩
      have hj2_QZ : (j : ℤ) ^ 2 ∣ Phi := by rw [← hQZ]; exact_mod_cast hj2Q
      have hj2_termZ : (j : ℤ) ^ 2 ∣ (j : ℤ) * ((s ^ 2 : ℤ)) ^ (j - 1) := by
        have hsub : (j : ℤ) * ((s ^ 2 : ℤ)) ^ (j - 1) =
            Phi - ((r ^ 2 : ℤ) + (s ^ 2 : ℤ)) * T := by
          linear_combination -hPhi_eq
        rw [hsub]
        exact dvd_sub hj2_QZ hj2_dT
      have hj2_term : j ^ 2 ∣ j * (s ^ 2) ^ (j - 1) := Int.ofNat_dvd.mp (by push_cast; exact hj2_termZ)
      have hj_s2 : j ∣ (s ^ 2) ^ (j - 1) := by
        obtain ⟨k, hk⟩ := hj2_term
        exact ⟨k, by
          apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < j)
          rw [hk]; ring⟩
      exact hjs_n (hj.dvd_of_dvd_pow (hj.dvd_of_dvd_pow hj_s2))
    obtain ⟨Q1, hQ1⟩ := hjQ
    have hjQ1_n : ¬ j ∣ Q1 := fun h => hj2Q_n (by
      obtain ⟨k, hk⟩ := h
      exact ⟨k, by rw [hQ1, hk]; ring⟩)
    obtain ⟨v1, hv1⟩ := hjv
    have hv1_pos : 0 < v1 := by
      by_contra h0; have : v1 = 0 := by omega
      rw [this, mul_zero] at hv1; omega
    have hmul1 : M * Q1 = j ^ (j - 1) * v1 ^ j := by
      apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < j)
      have h1a : j * (M * Q1) = M * Q := by rw [hQ1]; ring
      have h2a : j * (j ^ (j - 1) * v1 ^ j) = (j * v1) ^ j := by
        rw [mul_pow, ← mul_assoc, ← pow_succ', show (j - 1) + 1 = j by omega]
      rw [h1a, h2a, ← hv1, hMQ]
    have hjpow_cop : (j ^ (j - 1)).Coprime Q1 :=
      (hj.coprime_iff_not_dvd.mpr hjQ1_n).pow_left _
    have hjpow_dvd : j ^ (j - 1) ∣ M :=
      hjpow_cop.dvd_of_dvd_mul_right ⟨v1 ^ j, hmul1⟩
    obtain ⟨M1, hM1⟩ := hjpow_dvd
    have hmul2 : M1 * Q1 = v1 ^ j := by
      apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < j ^ (j - 1))
      have h1a : j ^ (j - 1) * (M1 * Q1) = M * Q1 := by rw [hM1]; ring
      rw [h1a, hmul1]
    have hcop2 : M1.Coprime Q1 := by
      refine Nat.coprime_of_dvd fun q hq hqM1 hqQ1 => ?_
      have hqM : q ∣ M := dvd_trans hqM1 ⟨j ^ (j - 1), by rw [hM1, mul_comm]⟩
      have hqQ : q ∣ Q := dvd_trans hqQ1 ⟨j, by rw [hQ1, mul_comm]⟩
      exact hjQ1_n ((hgcd_dvd q hq hqM hqQ) ▸ hqQ1)
    obtain ⟨x, y, hx, hy⟩ := coprime_mul_eq_pow_both hcop2 hmul2
    have hxy_pow : (x * y) ^ j = v1 ^ j := by rw [mul_pow, ← hx, ← hy, hmul2]
    have hxy_eq : x * y = v1 := Nat.pow_left_injective (by omega : j ≠ 0) hxy_pow
    have hx_pos : 0 < x := by
      by_contra h0; have : x = 0 := by omega
      rw [this, zero_mul] at hxy_eq; omega
    have hy_pos : 0 < y := by
      by_contra h0; have : y = 0 := by omega
      rw [this, mul_zero] at hxy_eq; omega
    have hcop_xy : x.Coprime y := by
      refine Nat.coprime_of_dvd fun q hq hqx hqy => ?_
      exact hq.not_dvd_one (hcop2.gcd_eq_one ▸
        Nat.dvd_gcd (hx ▸ dvd_pow hqx (by omega)) (hy ▸ dvd_pow hqy (by omega)))
    have hx_odd : Odd x := by
      by_contra hne
      have h2x : 2 ∣ x := ⟨x / 2, by rw [Nat.odd_iff] at hne; omega⟩
      have h2M : 2 ∣ M := by rw [hM1, hx]; exact dvd_mul_of_dvd_right (dvd_pow h2x (by omega)) _
      obtain ⟨k, hk⟩ := hM_odd; obtain ⟨m, hm⟩ := h2M; omega
    have hy_odd : Odd y := by
      by_contra hne
      have h2y : 2 ∣ y := ⟨y / 2, by rw [Nat.odd_iff] at hne; omega⟩
      have h2Q : 2 ∣ Q := by rw [hQ1, hy]; exact dvd_mul_of_dvd_right (dvd_pow h2y (by omega)) j
      obtain ⟨k, hk⟩ := hQ_odd; obtain ⟨m, hm⟩ := h2Q; omega
    have hjy_n : ¬ j ∣ y := fun hjy => hjQ1_n (hy ▸ dvd_pow hjy (by omega))
    have hx_pr : ∀ q : ℕ, q.Prime → q ∣ x → q % 4 = 1 := fun q hq hqx =>
      hM_pr q hq (by rw [hM1, hx]; exact dvd_mul_of_dvd_right (dvd_pow hqx (by omega)) _)
    have hx_mod4 : x % 4 = 1 := mod_eq_one_of_prime_dvd_mod_eq_one (by decide) x hx_pos hx_pr
    have hy_pr : ∀ q : ℕ, q.Prime → q ∣ y → q % (4 * j) = 1 := fun q hq hqy => by
      have hqQ : q ∣ Q := by rw [hQ1, hy]; exact dvd_mul_of_dvd_right (dvd_pow hqy (by omega)) j
      have hqj : q ≠ j := fun h => hjy_n (h ▸ hqy)
      exact hQ_prime_mod q hq hqQ hqj
    have hy_mod : y % (4 * j) = 1 := mod_eq_one_of_prime_dvd_mod_eq_one (by omega) y hy_pos hy_pr
    have hj3_sum : j ^ 3 ∣ r ^ 2 + s ^ 2 := by
      rw [hM_eq, hM1]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (pow_dvd_pow j (by omega : 3 ≤ j - 1)) M1) 2
    have hQ_gt_j : j < Q := q_gt_p_ram hr2_lt_s2 (by omega) hj3_sum hQ_mul_sum
    have hy_gt1 : 1 < y := by
      by_contra hle
      have hy1 : y = 1 := by omega
      rw [hy1, one_pow] at hy
      rw [hy, mul_one] at hQ1
      omega
    have hy_lb : 4 * j + 1 ≤ y := lb_of_gt_one_mod (by omega) hy_gt1 hy_mod
    have hv_eq : v = j * x * y := by rw [hv1, ← hxy_eq]; ring
    have hsum_eq : r ^ 2 + s ^ 2 = 2 * j ^ (j - 1) * x ^ j := by rw [hM_eq, hM1, hx]; ring
    have hPhi_ram :
        (∑ k ∈ Finset.range j, (r ^ 2 : ℤ) ^ k * (-(s ^ 2 : ℤ)) ^ (j - 1 - k)) =
          (j : ℤ) * (y : ℤ) ^ j := by
      change Phi = (j : ℤ) * (y : ℤ) ^ j
      rw [← hQZ]
      have : Q = j * y ^ j := by rw [hQ1, hy]
      exact_mod_cast this
    by_cases hj5eq : j = 5
    · subst hj5eq
      have hy41 : 41 ≤ y := by
        set q := y.minFac
        have hqp : q.Prime := Nat.minFac_prime (by omega)
        have hqy : q ∣ y := Nat.minFac_dvd y
        have hq41 : 41 ≤ q := prime_ge41_of_mod20 hqp (hy_pr q hqp hqy)
        have hqle : q ≤ y := Nat.le_of_dvd hy_pos hqy
        omega
      have hv205 : 205 ≤ v := by nlinarith only [hv_eq, hx_pos, hy41]
      have hsum1250 : r ^ 2 + s ^ 2 = 1250 * x ^ 5 := by
        simpa only [show 2 * 5 ^ (5 - 1) = 1250 by decide] using hsum_eq
      exact h2 r s v x y hr hrs_lt hv hx_pos hy_pos hv205 hrodd hsodd hvodd hv4 hrs hrv hsv
        hcop_xy hx_odd hy_odd hjy_n hx_pr hx_mod4 hy41 hy_pr hy_mod
        (Or.inr ⟨⟨v1, hv1⟩, hv_eq, hsum1250, hPhi_ram⟩) heq
    · have hj7 : 7 ≤ j := by
        obtain ⟨k, hk⟩ := hjodd
        omega
      exact h3 j r s v x y hj hjodd hj7 hr hrs_lt hv hx_pos hy_pos hrodd hsodd hvodd hv4
        hrs hrv hsv hcop_xy hx_odd hy_odd hjy_n hj_mod4_kill hx_pr hx_mod4 hy_lb hy_pr hy_mod
        (Or.inr ⟨hj4, ⟨v1, hv1⟩, hv_eq, hsum_eq, hPhi_ram⟩) heq
  · have hjM_n : ¬ j ∣ M := fun hjM => by
      have hjvpow : j ∣ v ^ j := hMQ ▸ dvd_mul_of_dvd_left hjM Q
      exact hjv (hj.dvd_of_dvd_pow hjvpow)
    have hcop0 : M.Coprime Q := by
      refine Nat.coprime_of_dvd fun q hq hqM hqQ => ?_
      exact hjM_n ((hgcd_dvd q hq hqM hqQ) ▸ hqM)
    obtain ⟨x, y, hx, hy⟩ := coprime_mul_eq_pow_both hcop0 hMQ
    have hxy_pow : (x * y) ^ j = v ^ j := by rw [mul_pow, ← hx, ← hy, hMQ]
    have hxy_eq : x * y = v := Nat.pow_left_injective (by omega : j ≠ 0) hxy_pow
    have hx_pos : 0 < x := by
      by_contra h0; have : x = 0 := by omega
      rw [this, zero_mul] at hxy_eq; omega
    have hy_pos : 0 < y := by
      by_contra h0; have : y = 0 := by omega
      rw [this, mul_zero] at hxy_eq; omega
    have hcop_xy : x.Coprime y := by
      refine Nat.coprime_of_dvd fun q hq hqx hqy => ?_
      exact hq.not_dvd_one (hcop0.gcd_eq_one ▸
        Nat.dvd_gcd (hx ▸ dvd_pow hqx (by omega)) (hy ▸ dvd_pow hqy (by omega)))
    have hx_odd : Odd x := by
      by_contra hne
      have h2x : 2 ∣ x := ⟨x / 2, by rw [Nat.odd_iff] at hne; omega⟩
      have h2M : 2 ∣ M := hx ▸ dvd_pow h2x (by omega)
      obtain ⟨k, hk⟩ := hM_odd; obtain ⟨m, hm⟩ := h2M; omega
    have hy_odd : Odd y := by
      by_contra hne
      have h2y : 2 ∣ y := ⟨y / 2, by rw [Nat.odd_iff] at hne; omega⟩
      have h2Q : 2 ∣ Q := hy ▸ dvd_pow h2y (by omega)
      obtain ⟨k, hk⟩ := hQ_odd; obtain ⟨m, hm⟩ := h2Q; omega
    have hjy_n : ¬ j ∣ y := fun hjy => hjv (hxy_eq ▸ dvd_mul_of_dvd_right hjy x)
    have hx_pr : ∀ q : ℕ, q.Prime → q ∣ x → q % 4 = 1 := fun q hq hqx =>
      hM_pr q hq (hx ▸ dvd_pow hqx (by omega))
    have hx_mod4 : x % 4 = 1 := mod_eq_one_of_prime_dvd_mod_eq_one (by decide) x hx_pos hx_pr
    have hx_gt1 : 1 < x := by
      by_contra hle
      have hx1 : x = 1 := by omega
      rw [hx1, one_pow] at hx
      omega
    have hx_ge5 : 5 ≤ x := lb_of_gt_one_mod (by decide) hx_gt1 hx_mod4
    have hy_pr : ∀ q : ℕ, q.Prime → q ∣ y → q % (4 * j) = 1 := fun q hq hqy => by
      have hqQ : q ∣ Q := hy ▸ dvd_pow hqy (by omega)
      have hqj : q ≠ j := fun h => hjy_n (h ▸ hqy)
      exact hQ_prime_mod q hq hqQ hqj
    have hy_mod : y % (4 * j) = 1 := mod_eq_one_of_prime_dvd_mod_eq_one (by omega) y hy_pos hy_pr
    have hQ_gt1 : 1 < Q := q_gt_one_unram hr2_pos hr2_lt_s2 (by omega) hQ_mul_sum
    have hy_gt1 : 1 < y := by
      by_contra hle
      have hy1 : y = 1 := by omega
      rw [hy1, one_pow] at hy
      omega
    have hy_lb : 4 * j + 1 ≤ y := lb_of_gt_one_mod (by omega) hy_gt1 hy_mod
    have hsum_eq : r ^ 2 + s ^ 2 = 2 * x ^ j := by rw [hM_eq, hx]
    have hPhi_unram :
        (∑ k ∈ Finset.range j, (r ^ 2 : ℤ) ^ k * (-(s ^ 2 : ℤ)) ^ (j - 1 - k)) = (y : ℤ) ^ j := by
      change Phi = (y : ℤ) ^ j
      rw [← hQZ]
      exact_mod_cast hy
    by_cases hj5eq : j = 5
    · subst hj5eq
      have hx13 : 13 ≤ x := by
        set q := x.minFac
        have hqp : q.Prime := Nat.minFac_prime (by omega)
        have hqx : q ∣ x := Nat.minFac_dvd x
        have hq4 : q % 4 = 1 := hx_pr q hqp hqx
        have hq5 : q ≠ 5 := fun h5 => hjv (hxy_eq ▸ dvd_mul_of_dvd_left (h5 ▸ hqx) y)
        have hq13 : 13 ≤ q := prime_ge13_of_mod4_ne5 hqp hq4 hq5
        have hqle : q ≤ x := Nat.le_of_dvd hx_pos hqx
        omega
      have hy41 : 41 ≤ y := by
        set q := y.minFac
        have hqp : q.Prime := Nat.minFac_prime (by omega)
        have hqy : q ∣ y := Nat.minFac_dvd y
        have hq41 : 41 ≤ q := prime_ge41_of_mod20 hqp (hy_pr q hqp hqy)
        have hqle : q ≤ y := Nat.le_of_dvd hy_pos hqy
        omega
      have hv533 : 533 ≤ v := by nlinarith only [hxy_eq, hx13, hy41]
      have hv205 : 205 ≤ v := by omega
      exact h2 r s v x y hr hrs_lt hv hx_pos hy_pos hv205 hrodd hsodd hvodd hv4 hrs hrv hsv
        hcop_xy hx_odd hy_odd hjy_n hx_pr hx_mod4 hy41 hy_pr hy_mod
        (Or.inl ⟨hjv, hx13, hv533, hxy_eq.symm, hsum_eq, hPhi_unram⟩) heq
    · have hj7 : 7 ≤ j := by
        obtain ⟨k, hk⟩ := hjodd
        omega
      exact h3 j r s v x y hj hjodd hj7 hr hrs_lt hv hx_pos hy_pos hrodd hsodd hvodd hv4
        hrs hrv hsv hcop_xy hx_odd hy_odd hjy_n hj_mod4_kill hx_pr hx_mod4 hy_lb hy_pr hy_mod
        (Or.inl ⟨hjv, hx_ge5, hxy_eq.symm, hsum_eq, hPhi_unram⟩) heq

end Helpers

theorem main : H1 → H2 → H3 →
    OMA.R_BealConjecture_beal_conjecture_R3_H1_R3_H3_R1.H1 := by
  intro h1 h2 h3 j hj hjodd hj5
  refine ⟨?_, ?_⟩
  · intro r₀ s v hr0 hs hv hsodd hvodd hv8 h2rs hsv hrv heq
    exact even_branch_descent h1 hj hjodd hj5 hr0 hs hv hsodd hvodd hv8 h2rs hsv hrv heq
  · intro r s v hr hrs_lt hv hrodd hsodd hvodd hv4 hrs hrv hsv heq
    exact odd_branch_descent h2 h3 hj hjodd hj5 hr hrs_lt hv hrodd hsodd hvodd hv4 hrs hrv hsv heq

end OMA.R_BealConjecture_beal_conjecture_R3_H1_R3_H3_R1_H1_R1
