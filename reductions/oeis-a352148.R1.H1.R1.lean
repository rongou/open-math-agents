-- Credit: @MBimrose
import OMAReductions.R_oeis_a352148_R1
import Mathlib

/-!
# Splitting `oeis-a352148.R1.H1` into its unshifted and shifted decimal cores

Reduction `oeis-a352148.R1` (OEIS A352148) leaves one open half, `H1`: no even decimal core
`h = 2u` with `10 ∤ h`, `h > 1095` and a shift `k` with `2 * 10^k ≤ h` carries a triangular
number whose nonzero digits all agree.

The triangular number of `m = (2u) * 10^k` is exactly

  `m * (m + 1) / 2 = 10^k * (u + 2u^2 * 10^k)`   (`even_form`),

and splitting `u = u % 10^k + 10^k * (u / 10^k)` at the prescribed power of ten is carry free
(`even_decomp`), so the decimal digit condition splits over the two blocks (`masks_split`, from
the merged `allowed_blocks`):

  every nonzero digit of `m * (m + 1) / 2` being `d`  implies
  every digit of the low block `u % 10^k` and every digit of the high block
  `u / 10^k + 2u^2` is `0` or `d`.

For `k ≥ 1` the last digit of the shift is `u % 10 ≠ 0`, so the common digit is forced to be
`u % 10` (`last_digit_eq`). This leaves exactly two decimal statements, and both are also
sufficient (`blocks_p` builds the digit condition back, using that multiplying a 0/1 mask by a
digit `d < 10` never carries), so the split below is exact:

  * `H1` (unshifted, `k = 0`): `u + 2u^2` is not a `d`-mask for a positive core;
  * `H2` (shifted, `k ≥ 1`): the low block `u % 10^k` and the high block `u / 10^k + 2u^2`
    are not both `d`-masks with the same digit, where that common digit is *not* an extra
    parameter: it is forced to be `u % 10` (`even_reduce`), so the shifted statement carries no
    existential at all.

Both directions `H1 → H2 → target` and `target → H1 ∧ H2` are proved here; the residual content
is purely decimal (no triangular numbers remain). Executed counts are in the swarm notes.

For the unshifted core the common digit is likewise not free: `k0_digit_eq` shows that when the
last digit of `u + 2u^2` is nonzero it equals `d`, and `k0_core_mod_ten` records the resulting
residue table, so `H1` may be read together with those two lemmas.

Provenance: an earlier team of this swarm working the same problem on another box left the first
draft of this decimal split; the path is not on lefttosolve main and no pull request covers it.
The draft is kept here, verified, and extended with the forced-digit form of `H2`, the unshifted
digit lemma `k0_digit_eq` and the residue table `k0_core_mod_ten`.
-/

namespace OMA.R_oeis_a352148_R1_H1_R1

open OMA.S_oeis_a352148
open A352148

/-- Unshifted even cores: once `2u > 1095` and `10 ∤ 2u`, the number `u + 2u^2` has two
different nonzero decimal digits.

Scope of what this file proves about the parent: `H1` (an OPEN step of the merged reduction
`oeis-a352148.R1` of the OEIS A352148 conjecture, whose catalog row is an open conjecture, not
a solved result) is split here into `H1` and `H2` below with everything except those two
residuals proved, and ONE genuine case of the unshifted branch is proved outright in-file:
digit masks with exactly one nonzero digit (`no_single_digit_triangular`, `a >= 4`, sharp at
`a = 1`). All masks with two or more nonzero digits, and the whole shifted branch, remain OPEN.
The residual hypotheses carry the derived guards (`h % 10 != 0` at `k = 0`, the forced common
digit `u % 10` at `k >= 1`), so they are strictly narrower than `H1`. -/
def H1 : Prop := ∀ u : ℕ, (2 * u) % 10 ≠ 0 → 1095 < 2 * u →
  ¬ ∃ d : ℕ, d ≠ 0 ∧ (∀ x ∈ Nat.digits 10 (u + 2 * u ^ 2), x = 0 ∨ x = d)

/-- Shifted even cores: for a positive shift `k` with `10^k ≤ u`, the low block `u % 10^k` and
the high block `u / 10^k + 2u^2` cannot both have all digits in `{0, u % 10}`. The common digit
is forced (`even_reduce`), so no digit is quantified here. -/
def H2 : Prop := ∀ u k : ℕ, 1 ≤ k → 10 ^ k ≤ u → 1095 < 2 * u * 10 ^ k → (2 * u) % 10 ≠ 0 →
  ¬ ((∀ x ∈ Nat.digits 10 (u % 10 ^ k), x = 0 ∨ x = u % 10) ∧
    (∀ x ∈ Nat.digits 10 (u / 10 ^ k + 2 * u ^ 2), x = 0 ∨ x = u % 10))

/-- Exact halving of the triangular number at the even core `2 * u`. -/
lemma even_form (u k : ℕ) :
    ((2 * u) * 10 ^ k) * ((2 * u) * 10 ^ k + 1) / 2 = 10 ^ k * (u + 2 * u ^ 2 * 10 ^ k) := by
  apply Nat.div_eq_of_eq_mul_left (by decide : 0 < 2)
  ring

/-- Carry-free decimal split of the shifted even triangular number at `10 ^ k`. -/
lemma even_decomp (u k : ℕ) :
    u + 2 * u ^ 2 * 10 ^ k = u % 10 ^ k + 10 ^ k * (u / 10 ^ k + 2 * u ^ 2) := by
  calc u + 2 * u ^ 2 * 10 ^ k
      = (u % 10 ^ k + 10 ^ k * (u / 10 ^ k)) + 2 * u ^ 2 * 10 ^ k := by
        rw [Nat.mod_add_div]
    _ = u % 10 ^ k + 10 ^ k * (u / 10 ^ k + 2 * u ^ 2) := by ring

/-- The digit condition splits over the two decimal blocks of `even_decomp`. -/
lemma masks_split {d u k : ℕ} (hd : ∀ x ∈ Nat.digits 10 (u + 2 * u ^ 2 * 10 ^ k), x = 0 ∨ x = d) :
    (∀ x ∈ Nat.digits 10 (u % 10 ^ k), x = 0 ∨ x = d) ∧
      (∀ x ∈ Nat.digits 10 (u / 10 ^ k + 2 * u ^ 2), x = 0 ∨ x = d) := by
  have hl : u % 10 ^ k < 10 ^ k := Nat.mod_lt _ (by positivity)
  rw [even_decomp, allowed_blocks k hl] at hd
  exact hd

/-- In a nonzero mask the permitted digit is the last decimal digit. -/
lemma last_digit_eq {d n : ℕ} (hd : ∀ x ∈ Nat.digits 10 n, x = 0 ∨ x = d) (h0 : n % 10 ≠ 0) :
    d = n % 10 := by
  rcases ((allowed_step d n).1 hd).1 with h | h
  · exact absurd h h0
  · omega

/-- For a positive exponent the permitted digit of an even core is the last digit of `u`. -/
lemma even_last_digit {d u k : ℕ} (hk : 1 ≤ k) (hu : u % 10 ≠ 0)
    (hd : ∀ x ∈ Nat.digits 10 (u + 2 * u ^ 2 * 10 ^ k), x = 0 ∨ x = d) : d = u % 10 := by
  have hB : (2 * u ^ 2 * 10 ^ k) % 10 = 0 := by
    apply Nat.mod_eq_zero_of_dvd
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [pow_succ]
    exact ⟨2 * u ^ 2 * 10 ^ j, by ring⟩
  have hmod : (u + 2 * u ^ 2 * 10 ^ k) % 10 = u % 10 := by
    rw [Nat.add_mod, hB, Nat.add_zero, Nat.mod_mod]
  have hlast := last_digit_eq hd (by rw [hmod]; exact hu)
  rwa [hmod] at hlast

/-- The whole digit condition of an even core at a positive shift, with the common digit
identified: both decimal blocks are `u % 10`-masks. -/
lemma even_reduce {u k : ℕ} (hk : 1 ≤ k) (hu : u % 10 ≠ 0)
    (hp : P ((2 * u) * 10 ^ k)) :
    (∀ x ∈ Nat.digits 10 (u % 10 ^ k), x = 0 ∨ x = u % 10) ∧
      (∀ x ∈ Nat.digits 10 (u / 10 ^ k + 2 * u ^ 2), x = 0 ∨ x = u % 10) := by
  obtain ⟨d, hd⟩ := hp
  rw [even_form u k, allowed_shift] at hd
  obtain ⟨hA, hY⟩ := masks_split hd
  have hdl : d = u % 10 := even_last_digit hk hu hd
  rw [hdl] at hA hY
  exact ⟨hA, hY⟩

/-- A number whose digits are all zero is zero. -/
lemma eq_zero_of_mask_zero {n : ℕ} (hd : ∀ x ∈ Nat.digits 10 n, x = 0 ∨ x = 0) : n = 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · exact hn
    obtain ⟨h1, h2⟩ := (allowed_step 0 n).1 hd
    have h1' : n % 10 = 0 := by rcases h1 with h | h <;> omega
    have h2' : n / 10 = 0 := ih (n / 10) (Nat.div_lt_self (by omega) (by decide)) h2
    have := Nat.mod_add_div n 10
    omega

/-- A nonzero mask has its digit below ten. -/
lemma lt_ten_of_mask {d n : ℕ} (hd : ∀ x ∈ Nat.digits 10 n, x = 0 ∨ x = d) (hn : n ≠ 0) :
    d < 10 := by
  by_contra hge
  have h0 : ∀ x ∈ Nat.digits 10 n, x = 0 ∨ x = 0 := by
    intro x hx
    have hxlt : x < 10 := Nat.digits_lt_base (by decide : 1 < 10) hx
    rcases hd x hx with h | h
    · exact Or.inl h
    · exact Or.inl (by omega)
  exact hn (eq_zero_of_mask_zero h0)

/-- Scaling a 0/1 mask by a single decimal digit replaces the digit: no carries occur
because the digit is at most nine. -/
lemma mask_scale {d m : ℕ} (hd10 : d < 10) (hm : ∀ x ∈ Nat.digits 10 m, x = 0 ∨ x = 1) :
    ∀ x ∈ Nat.digits 10 (d * m), x = 0 ∨ x = d := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm0 : m = 0
    · subst hm0
      rw [Nat.mul_zero]
      exact allowed_zero d
    obtain ⟨h1, h2⟩ := (allowed_step 1 m).1 hm
    have hq : m / 10 < m := Nat.div_lt_self (by omega) (by decide)
    have ih' := ih (m / 10) hq h2
    rcases h1 with h1 | h1
    · have heq : d * m = d * (m / 10) * 10 := by
        have h : m = 10 * (m / 10) := by omega
        conv_lhs => rw [h]
        ring
      rw [heq]
      have hshift := (allowed_shift d (d * (m / 10)) 1).2 ih'
      simpa [pow_one, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hshift
    · have heq : d * m = d + 10 * (d * (m / 10)) := by
        have h : m = 1 + 10 * (m / 10) := by omega
        conv_lhs => rw [h]
        ring
      rw [heq]
      exact (allowed_cons (d := d) hd10).2 ⟨Or.inr rfl, ih'⟩

/-- The two decimal blocks with a common nonzero digit build the digit condition of the shifted
triangular number: this is the converse of `masks_split`. -/
lemma blocks_p {u k d : ℕ} (hd : d ≠ 0) (hd10 : d < 10)
    (hA : ∀ x ∈ Nat.digits 10 (u % 10 ^ k), x = 0 ∨ x = d)
    (hY : ∀ x ∈ Nat.digits 10 (u / 10 ^ k + 2 * u ^ 2), x = 0 ∨ x = d) :
    P ((2 * u) * 10 ^ k) := by
  obtain ⟨a, ha, hma⟩ := mask_of_allowed hA
  obtain ⟨b, hb, hmb⟩ := mask_of_allowed hY
  have ha_lt : a < 10 ^ k := by
    have hlt : u % 10 ^ k < 10 ^ k := Nat.mod_lt _ (by positivity)
    have : a ≤ d * a := by
      nth_rewrite 1 [← one_mul a]
      exact Nat.mul_le_mul_right a (by omega : 1 ≤ d)
    omega
  have hblocks : ∀ x ∈ Nat.digits 10 (a + 10 ^ k * b), x = 0 ∨ x = 1 :=
    (allowed_blocks k ha_lt).2 ⟨hma, hmb⟩
  refine ⟨d, ?_⟩
  rw [even_form u k, allowed_shift]
  have he : u + 2 * u ^ 2 * 10 ^ k = d * (a + 10 ^ k * b) := by
    rw [even_decomp, ha, hb]
    ring
  rw [he]
  exact mask_scale hd10 hblocks

/-- Unshifted cores: when the last digit of `u + 2u^2` is nonzero the common digit is that
last digit, so no choice of `d` is left in the `k = 0` case either. -/
lemma k0_digit_eq {u d : ℕ} (hd : ∀ x ∈ Nat.digits 10 (u + 2 * u ^ 2), x = 0 ∨ x = d)
    (h0 : (u + 2 * u ^ 2) % 10 ≠ 0) : d = (u % 10 + 2 * (u % 10) ^ 2) % 10 := by
  have hlast : d = (u + 2 * u ^ 2) % 10 := last_digit_eq hd h0
  rw [hlast]
  set r := u % 10 with hr
  obtain ⟨q, hq⟩ : ∃ q, u = r + 10 * q := ⟨u / 10, by rw [hr]; exact (Nat.mod_add_div u 10).symm⟩
  have key : u + 2 * u ^ 2 = (r + 2 * r ^ 2) + 10 * (q + 4 * r * q + 20 * q ^ 2) := by
    rw [hq]; ring
  rw [key, Nat.add_mul_mod_self_left, hr]

/-- The last-digit residue table of the unshifted even core: the last digit of `u + 2u^2` is
determined by `u % 10`, and it is never `2`, `4`, `7` or `9`. -/
lemma k0_core_mod_ten (u : ℕ) : (u + 2 * u ^ 2) % 10 ∈ ({0, 1, 3, 5, 6, 8} : Set ℕ) := by
  have hclean : (u + 2 * u ^ 2) % 10 = (u % 10 + 2 * (u % 10) ^ 2) % 10 := by
    set r := u % 10 with hr
    obtain ⟨q, hq⟩ : ∃ q, u = r + 10 * q := ⟨u / 10, by rw [hr]; exact (Nat.mod_add_div u 10).symm⟩
    have key : u + 2 * u ^ 2 = (r + 2 * r ^ 2) + 10 * (q + 4 * r * q + 20 * q ^ 2) := by
      rw [hq]; ring
    rw [key, Nat.add_mul_mod_self_left, hr]
  rw [hclean]
  have hu : u % 10 < 10 := Nat.mod_lt _ (by decide)
  interval_cases u % 10 <;> decide

/-- The two decimal statements are enough: they give the whole of `oeis-a352148.R1.H1`. -/
theorem main : H1 → H2 → OMA.R_oeis_a352148_R1.H1 := by
  intro h1 h2 h k hh he hm hge hp
  obtain ⟨u, hu⟩ : ∃ u, h = 2 * u := ⟨h / 2, by omega⟩
  have hu0 : u % 10 ≠ 0 := by omega
  subst hu
  rcases Nat.eq_zero_or_pos k with hk0 | hk
  · subst hk0
    obtain ⟨d, hd⟩ := hp
    have hdT : ∀ x ∈ Nat.digits 10 (u + 2 * u ^ 2), x = 0 ∨ x = d := by
      rw [even_form u 0] at hd
      simpa using hd
    have hd0 : d ≠ 0 := by
      rintro rfl
      have := eq_zero_of_mask_zero (fun x hx => by
        rcases hdT x hx with h' | h' <;> exact Or.inl h')
      omega
    exact h1 u hh (by simpa using hm) ⟨d, hd0, hdT⟩
  · obtain ⟨hA, hY⟩ := even_reduce hk hu0 hp
    exact h2 u k hk (by omega) (by simpa using hm) hh ⟨hA, hY⟩

/-- The two decimal statements are implied by the target: the split loses nothing. -/
theorem necessary : OMA.R_oeis_a352148_R1.H1 → H1 ∧ H2 := by
  intro h1
  constructor
  · intro u hh hm
    rintro ⟨d, hd, hdT⟩
    have hYpos : 0 < u := by omega
    have hz : u % 10 ^ 0 = 0 := by
      rw [pow_zero]
      omega
    exact h1 (2 * u) 0 hh (by omega) (by simpa using hm) (by omega)
      (blocks_p hd (lt_ten_of_mask hdT (by positivity))
        (by rw [hz]; exact allowed_zero d) (by simpa using hdT))
  · intro u k hk hu hm hh
    rintro ⟨hA, hY⟩
    have hu0 : u % 10 ≠ 0 := by omega
    have hA' : ∀ x ∈ Nat.digits 10 (u % 10 ^ k), x = 0 ∨ x = u % 10 := hA
    have hY' : ∀ x ∈ Nat.digits 10 (u / 10 ^ k + 2 * u ^ 2), x = 0 ∨ x = u % 10 := hY
    have he2 : (2 * u) % 2 = 0 := by
      rw [Nat.mul_mod]
      norm_num
    have hYpos : u / 10 ^ k + 2 * u ^ 2 ≠ 0 := by
      obtain ⟨q, hq⟩ : ∃ q : ℕ, u / 10 ^ k = q := ⟨_, rfl⟩
      rw [hq]
      have hu1 : 0 < u := by omega
      have hpos2 : 0 < 2 * u ^ 2 := by positivity
      omega
    exact h1 (2 * u) k hh he2 hm (by omega)
      (blocks_p hu0 (by omega) hA' hY')

/-! ### A PROVED CASE: masks with exactly one nonzero digit

The sub-case proof below is from `drafts/w2_h1_sw-0i4.4.2/Lead2A352148H1.lean` (this swarm, this
run), written against this reduction's `H1`. It closes the `k = 0` branch for every digit mask with
exactly one nonzero digit: `u + 2u^2 != d * 10^a` for `1 ≤ d ≤ 9` and `a ≥ 4` (the bound is sharp:
`a = 1` gives `8 * 10 + 1 = 9^2`). So the residual `H1` of this file is only about masks with at
least two nonzero digits.
-/

namespace Lead2A352148

/-- For `a ≥ 4`, `5^a` dominates `9 * 2^(a+1) + 1`. -/
lemma five_pow_gt (a : ℕ) (ha : 4 ≤ a) : 9 * 2 ^ (a + 1) + 1 < 5 ^ a := by
  obtain ⟨n, rfl⟩ : ∃ n, a = 4 + n := ⟨a - 4, by omega⟩
  induction n with
  | zero => norm_num
  | succ n ih =>
    have hB : 5 ^ (4 + (n + 1)) = 5 * 5 ^ (4 + n) := by
      rw [show 4 + (n + 1) = 4 + n + 1 by ring, pow_succ, Nat.mul_comm]
    have hC : 2 ^ (4 + (n + 1) + 1) = 2 * 2 ^ (4 + n + 1) := by
      rw [show 4 + (n + 1) + 1 = 4 + n + 1 + 1 by ring, pow_succ, Nat.mul_comm]
    have ih' : 9 * 2 ^ (4 + n + 1) + 1 < 5 ^ (4 + n) := ih (by omega)
    rw [hB, hC]
    omega

theorem no_single_digit_triangular (u d a : ℕ) (hd : 1 ≤ d) (hd9 : d ≤ 9) (ha : 4 ≤ a)
    (h : u + 2 * u ^ 2 = d * 10 ^ a) : False := by
  -- `A = 2u` satisfies `A (A+1) = 2 d 10^a`
  set A := 2 * u with hAdef
  have hu : 0 < u := by
    rcases Nat.eq_zero_or_pos u with h0 | hpos
    · rw [h0] at h; simp at h; omega
    · exact hpos
  have hAeq : A * (A + 1) = 2 * d * 10 ^ a := by
    have e : (2 * u) * (2 * u + 1) = 2 * (u + 2 * u ^ 2) := by ring
    rw [hAdef, e, h, Nat.mul_assoc]
  have hpow : (10 : ℕ) ^ a = 2 ^ a * 5 ^ a := by
    rw [show (10 : ℕ) = 2 * 5 by norm_num, Nat.mul_pow]
  have hAp : A * (A + 1) = 2 ^ (a + 1) * d * 5 ^ a := by
    rw [hAeq, hpow, pow_succ]
    ring
  have hodd : Odd (A + 1) := by
    rw [hAdef]; exact ⟨u, by ring⟩
  have hA2 : 2 ^ (a + 1) ∣ A := by
    have hdvd : 2 ^ (a + 1) ∣ A * (A + 1) := hAp ▸ ⟨d * 5 ^ a, by ring⟩
    have hc : Nat.Coprime (2 ^ (a + 1)) (A + 1) := by
      rw [Nat.coprime_pow_left_iff (by omega)]
      exact hodd.coprime_two_left
    exact hc.dvd_of_dvd_mul_right hdvd
  obtain ⟨x, hx⟩ := hA2
  -- cancel the whole 2-part: `x * (A+1) = d * 5^a`
  have hxA : x * (A + 1) = d * 5 ^ a := by
    have h2 : 2 ^ (a + 1) * (x * (A + 1)) = 2 ^ (a + 1) * (d * 5 ^ a) := by
      calc 2 ^ (a + 1) * (x * (A + 1)) = (2 ^ (a + 1) * x) * (A + 1) := by ring
        _ = 2 ^ (a + 1) * d * 5 ^ a := by rw [← hx]; exact hAp
        _ = 2 ^ (a + 1) * (d * 5 ^ a) := by ring
    exact Nat.mul_left_cancel (by positivity) h2
  have hcopx : Nat.Coprime x (A + 1) := by
    have hA1 : A + 1 = 1 + 2 ^ (a + 1) * x := by rw [hx]; ring
    rw [hA1, Nat.coprime_add_mul_right_right]
    simp
  have h10 : 10 ^ 4 ≤ 10 ^ a := Nat.pow_le_pow_right (by norm_num) ha
  by_cases h5 : 5 ∣ A + 1
  · -- then `5 ∤ x`, so `5^a ∣ A + 1` and `x * m = d ≤ 9`
    have hg1 : x.gcd (A + 1) = 1 := hcopx
    have h5x_not : ¬ 5 ∣ x := by
      intro hdvd
      have hg : 5 ∣ x.gcd (A + 1) := Nat.dvd_gcd hdvd h5
      omega
    have h5x : Nat.Coprime 5 x := (by norm_num : Nat.Prime 5).coprime_iff_not_dvd.mpr h5x_not
    have hx5 : Nat.Coprime (5 ^ a) x :=
      (Nat.coprime_pow_left_iff (n := a) (by omega) 5 x).mpr h5x
    have hdvd5 : 5 ^ a ∣ (A + 1) * x := ⟨d, by rw [Nat.mul_comm (A + 1) x, hxA, Nat.mul_comm]⟩
    have hA51 : 5 ^ a ∣ A + 1 := hx5.dvd_of_dvd_mul_right hdvd5
    obtain ⟨m, hm⟩ := hA51
    have hxm : x * m = d := by
      have h2 : 5 ^ a * (x * m) = 5 ^ a * d := by
        calc 5 ^ a * (x * m) = x * (5 ^ a * m) := by ring
          _ = x * (A + 1) := by rw [← hm]
          _ = d * 5 ^ a := hxA
          _ = 5 ^ a * d := by ring
      exact Nat.mul_left_cancel (by positivity) h2
    have hmpos : 0 < m := by
      rcases Nat.eq_zero_or_pos m with h0 | hpos
      · rw [h0, Nat.mul_zero] at hm; omega
      · exact hpos
    have hxle : x ≤ 9 := by
      have h1 : x ≤ x * m := Nat.le_mul_of_pos_right _ hmpos
      omega
    have hA1eq : A + 1 = x * 2 ^ (a + 1) + 1 := by rw [hx]; ring
    have hxT : x * 2 ^ (a + 1) ≤ 9 * 2 ^ (a + 1) := Nat.mul_le_mul_right _ hxle
    have h1 : x * 2 ^ (a + 1) + 1 ≤ 9 * 2 ^ (a + 1) + 1 := by omega
    have h3 : x * 2 ^ (a + 1) + 1 < 5 ^ a := lt_of_le_of_lt h1 (five_pow_gt a ha)
    have h4 : 5 ^ a ≤ A + 1 := by rw [hm]; exact Nat.le_mul_of_pos_right _ hmpos
    omega
  · -- `5 ∤ A + 1`: then `5^a ∣ x`, so `2 * 10^a ∣ A` and `A + 1 ≤ d ≤ 9`
    have hcop5 : Nat.Coprime (5 ^ a) (A + 1) :=
      (Nat.coprime_pow_left_iff (n := a) (by omega) 5 (A + 1)).mpr
        ((by norm_num : Nat.Prime 5).coprime_iff_not_dvd.mpr h5)
    have hdvd5 : 5 ^ a ∣ x * (A + 1) := ⟨d, by rw [hxA, Nat.mul_comm]⟩
    have hx5a : 5 ^ a ∣ x := hcop5.dvd_of_dvd_mul_right hdvd5
    have hA20 : 2 * 10 ^ a ∣ A := by
      have hcop25 : Nat.Coprime (2 ^ (a + 1)) (5 ^ a) :=
        Nat.coprime_pow_primes (p := 2) (q := 5) (a + 1) a (by norm_num) (by norm_num) (by norm_num)
      have hA5a : 5 ^ a ∣ A := hx ▸ dvd_mul_of_dvd_right hx5a (2 ^ (a + 1))
      have hprod : 2 ^ (a + 1) * 5 ^ a ∣ A := hcop25.mul_dvd_of_dvd_of_dvd ⟨x, hx⟩ hA5a
      rwa [show 2 ^ (a + 1) * 5 ^ a = 2 * 10 ^ a by rw [hpow, pow_succ]; ring] at hprod
    obtain ⟨c, hc⟩ := hA20
    have hBpos : 0 < 2 * 10 ^ a := by positivity
    have hcpos : 0 < c := by
      rcases Nat.eq_zero_or_pos c with h0 | hpos
      · rw [h0, Nat.mul_zero] at hc
        rw [hc] at hAeq
        simp at hAeq
        omega
      · exact hpos
    have hkey : c * (A + 1) = d := by
      have h2 : (2 * 10 ^ a) * (c * (A + 1)) = (2 * 10 ^ a) * d := by
        calc (2 * 10 ^ a) * (c * (A + 1)) = ((2 * 10 ^ a) * c) * (A + 1) := by ring
          _ = 2 * d * 10 ^ a := by rw [← hc]; exact hAeq
          _ = (2 * 10 ^ a) * d := by ring
      exact Nat.mul_left_cancel hBpos h2
    have hAle : 2 * 10 ^ a ≤ A := by
      have h1 : (2 * 10 ^ a) * 1 ≤ (2 * 10 ^ a) * c := Nat.mul_le_mul_left _ hcpos
      rw [← hc] at h1
      simpa using h1
    have hle : A + 1 ≤ d := by
      have h1 : A + 1 ≤ c * (A + 1) := Nat.le_mul_of_pos_left _ hcpos
      omega
    have hbig : 2 * 10 ^ a + 1 ≤ A + 1 := by omega
    omega

/-- Reduction-language form: a triangular number at an even core whose decimal mask is the single
nonzero digit `d` at position `a ≥ 4` is impossible. -/
theorem no_single_digit_mask {u d a : ℕ} (hd : 1 ≤ d) (hd9 : d ≤ 9) (ha : 4 ≤ a) :
    u + 2 * u ^ 2 ≠ d * 10 ^ a := by
  intro h
  exact no_single_digit_triangular u d a hd hd9 ha h

/-- The sparse-square form of the same sub-case, exactly as lead 1's option (a) states it: the
one-nonzero-digit mask `M = 10^a > 1000` gives no perfect square `8 d M + 1` with root `1 mod 4`. -/
theorem no_one_digit_mask_square (d a : ℕ) (hd : 1 ≤ d) (hd9 : d ≤ 9) (ha : 4 ≤ a) :
    ¬ ∃ h : ℕ, 8 * d * 10 ^ a + 1 = (4 * h + 1) ^ 2 := by
  rintro ⟨h, hh⟩
  apply no_single_digit_triangular h d a hd hd9 ha
  have h8 : 8 * (d * 10 ^ a) = 8 * (h + 2 * h ^ 2) := by
    nlinarith [hh]
  exact (Nat.mul_left_cancel (by norm_num : 0 < 8) h8).symm

end Lead2A352148

end OMA.R_oeis_a352148_R1_H1_R1
