import OMAStatements.S_mo_393993

/-!
# Reduction of MO 393993 via 3-digit terminal blocks of `(5^k)!`

Source: https://mathoverflow.net/questions/393993
-- Credit: @bigdegenenergy

We decompose Dömötör Pálvölgyi's conjecture (`IsGreatest {n | ZerosAtEnd n} 40`) into:
* `H1`: an explicit 5-adic / modulo-1000 terminal-block theorem for factorials of powers of five,
  stating that for every `k ≥ 3`, the stripped factorial `(5^k)! / 10^{v₁₀((5^k)!)}` ends in `088`
  when `k ≡ 3 (mod 4)` and in `016` when `k ≡ 0 (mod 4)`.
* `H2`: the complementary open conjecture that `¬ ZerosAtEnd n` holds for all `n > 40` outside
  the infinite family `{5^k | k % 4 = 0 ∨ k % 4 = 3}`.

In this file we prove:
1. Exact `10`-adic valuation and stripped quotient of `40!`, certifying `ZerosAtEnd 40`.
2. Equality `v₁₀(n!) = v₅(n!)` for all `n` via Legendre's formula, and `2`-adic divisibility
   `2^d ∣ (n! / 10^{v₁₀(n!)})` whenever `4 * (d + 1) ≤ n`.
3. A lower bound `1000 ≤ n! / 10^{v₁₀(n!)}` for `n ≥ 44`, together with decimal digit extraction
   showing that any stripped factorial `≥ 1000` with residue `< 100` modulo `1000` has hundreds
   digit `0` and therefore fails `ZerosAtEnd`.
4. The deduction `H1 → H2 → IsGreatest {n | ZerosAtEnd n} 40`.
-/

namespace OMA.R_mo_393993_R2

/-- If `m = q * 10^v` with `q > 0` not divisible by `10`, then `v` is the exact `10`-adic
valuation of `m` and `q` is the stripped quotient `m / 10^{v₁₀(m)}`. -/
lemma padicValNat_ten_eq_and_div {m v q : ℕ} (hq0 : 0 < q) (hq10 : ¬ 10 ∣ q)
    (hm : m = q * 10 ^ v) :
    padicValNat 10 m = v ∧ m / 10 ^ padicValNat 10 m = q := by
  have hp : 0 < (10 : ℕ) ^ v := by positivity
  have hm0 : m ≠ 0 := by
    rw [hm]
    exact Nat.mul_ne_zero hq0.ne' hp.ne'
  have hv_le : v ≤ padicValNat 10 m :=
    (padicValNat_dvd_iff_le_of_ne_one (by decide : (10 : ℕ) ≠ 1) hm0).mp
      ⟨q, by rw [hm, mul_comm]⟩
  have hnot_dvd : ¬ 10 ^ (v + 1) ∣ m := by
    rintro ⟨w, hw⟩
    apply hq10
    refine ⟨w, ?_⟩
    apply Nat.eq_of_mul_eq_mul_right hp
    calc
      q * 10 ^ v = m := hm.symm
      _ = 10 ^ (v + 1) * w := hw
      _ = 10 * w * 10 ^ v := by rw [pow_succ]; ring
  have hv_lt : ¬ v + 1 ≤ padicValNat 10 m :=
    mt (padicValNat_dvd_iff_le_of_ne_one (p := 10) (n := v + 1) (by decide) hm0).mpr hnot_dvd
  have hv_eq : padicValNat 10 m = v := by omega
  exact ⟨hv_eq, by rw [hv_eq, hm, Nat.mul_div_cancel _ hp]⟩

/-- `40! = 815915283247897734345611269596115894272 * 10^9` has all zero digits at the end. -/
lemma zerosAtEnd_40 : OMA.S_mo_393993.ZerosAtEnd 40 := by
  have hfac : (40 : ℕ).factorial = 815915283247897734345611269596115894272 * 10 ^ 9 := by
    decide
  obtain ⟨_, hdiv⟩ :=
    padicValNat_ten_eq_and_div (by decide) (by decide) hfac
  unfold OMA.S_mo_393993.ZerosAtEnd
  rw [hdiv]
  decide

/-- By Legendre's formula, `v₅(n!) ≤ v₂(n!)` for every natural number `n`. -/
lemma padicValNat_five_le_two_factorial (n : ℕ) :
    padicValNat 5 n.factorial ≤ padicValNat 2 n.factorial := by
  haveI : Fact (Nat.Prime 2) := ⟨by decide⟩
  haveI : Fact (Nat.Prime 5) := ⟨by decide⟩
  let b := max (Nat.log 2 n) (Nat.log 5 n) + 1
  rw [padicValNat_factorial (b := b) (by omega), padicValNat_factorial (b := b) (by omega)]
  refine Finset.sum_le_sum fun i _ => ?_
  exact Nat.div_le_div_left (Nat.pow_le_pow_left (by decide) i) (by positivity)

/-- For every `n`, the trailing-zero count `v₁₀(n!)` equals `v₅(n!)`. -/
lemma padicValNat_ten_factorial_eq_five (n : ℕ) :
    padicValNat 10 n.factorial = padicValNat 5 n.factorial := by
  haveI : Fact (Nat.Prime 2) := ⟨by decide⟩
  haveI : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hm : n.factorial ≠ 0 := Nat.factorial_ne_zero n
  apply le_antisymm
  · have h5 : 5 ^ padicValNat 10 n.factorial ∣ n.factorial :=
      (pow_dvd_pow_of_dvd (by decide : 5 ∣ 10) _).trans pow_padicValNat_dvd
    exact (padicValNat_dvd_iff_le_of_ne_one (by decide : (5 : ℕ) ≠ 1) hm).mp h5
  · let v := padicValNat 5 n.factorial
    have hv2 : v ≤ padicValNat 2 n.factorial := padicValNat_five_le_two_factorial n
    have h2 : 2 ^ v ∣ n.factorial := (pow_dvd_pow 2 hv2).trans pow_padicValNat_dvd
    have h5 : 5 ^ v ∣ n.factorial := pow_padicValNat_dvd
    have h10 : 10 ^ v ∣ n.factorial := by
      rw [show (10 : ℕ) = 2 * 5 by decide, mul_pow]
      exact ((show Nat.Coprime 2 5 by decide).pow v v).mul_dvd_of_dvd_of_dvd h2 h5
    exact (padicValNat_dvd_iff_le_of_ne_one (by decide : (10 : ℕ) ≠ 1) hm).mp h10

/-- Whenever `4 * (d + 1) ≤ n`, `2^d` divides the stripped factorial `n! / 10^{v₁₀(n!)}`. -/
lemma pow_two_dvd_stripped_factorial {n d : ℕ} (hn : 4 * (d + 1) ≤ n) :
    2 ^ d ∣ n.factorial / 10 ^ padicValNat 10 n.factorial := by
  haveI : Fact (Nat.Prime 2) := ⟨by decide⟩
  haveI : Fact (Nat.Prime 5) := ⟨by decide⟩
  let v := padicValNat 10 n.factorial
  have hv5 : v = padicValNat 5 n.factorial := padicValNat_ten_factorial_eq_five n
  have h5_lt : 4 * padicValNat 5 n.factorial < n := by
    simpa using sub_one_mul_padicValNat_factorial_lt_of_ne_zero (p := 5) (by omega : n ≠ 0)
  have h2_ge : n / 2 ≤ padicValNat 2 n.factorial := by
    have hsplit : padicValNat 2 n.factorial = padicValNat 2 (n / 2).factorial + n / 2 := by
      nth_rw 1 [← Nat.div_add_mod n 2]
      rw [padicValNat_factorial_mul_add (p := 2) (n / 2) (Nat.mod_lt n (by decide)),
        padicValNat_factorial_mul]
    omega
  have h2_dvd : 2 ^ (v + d) ∣ n.factorial :=
    (padicValNat_dvd_iff_le_of_ne_one (by decide : (2 : ℕ) ≠ 1) (Nat.factorial_ne_zero n)).mpr
      (by omega)
  have hmul : n.factorial / 10 ^ v * 10 ^ v = n.factorial :=
    Nat.div_mul_cancel pow_padicValNat_dvd
  have hmul' : 2 ^ v * 2 ^ d ∣ 2 ^ v * (5 ^ v * (n.factorial / 10 ^ v)) := by
    rw [← pow_add]
    refine h2_dvd.trans ?_
    refine dvd_of_eq ?_
    calc
      n.factorial = n.factorial / 10 ^ v * 10 ^ v := hmul.symm
      _ = n.factorial / 10 ^ v * (2 * 5) ^ v := by rfl
      _ = 2 ^ v * (5 ^ v * (n.factorial / 10 ^ v)) := by rw [mul_pow]; ring
  have h5_mul : 2 ^ d ∣ 5 ^ v * (n.factorial / 10 ^ v) :=
    Nat.dvd_of_mul_dvd_mul_left (by positivity : 0 < 2 ^ v) hmul'
  exact (((show Nat.Coprime 2 5 by decide).pow_left d).pow_right v).dvd_of_dvd_mul_left h5_mul

/-- For `n ≥ 44`, the stripped factorial `n! / 10^{v₁₀(n!)}` is at least `1000`. -/
lemma stripped_factorial_ge_1000 {n : ℕ} (hn : 44 ≤ n) :
    1000 ≤ n.factorial / 10 ^ padicValNat 10 n.factorial := by
  have hdvd : 2 ^ 10 ∣ n.factorial / 10 ^ padicValNat 10 n.factorial :=
    pow_two_dvd_stripped_factorial (d := 10) (by omega)
  have hpos : 0 < n.factorial / 10 ^ padicValNat 10 n.factorial :=
    Nat.div_pos (Nat.le_of_dvd (Nat.factorial_pos n) pow_padicValNat_dvd) (by positivity)
  have h1024 : 2 ^ 10 ≤ n.factorial / 10 ^ padicValNat 10 n.factorial :=
    Nat.le_of_dvd hpos hdvd
  omega

/-- Any integer `x ≥ 1000` with `x % 1000 < 100` has hundreds digit `0` in base `10`. -/
lemma zero_mem_digits_of_hundreds_zero {x : ℕ} (hx : 1000 ≤ x) (hmod : x % 1000 < 100) :
    0 ∈ Nat.digits 10 x := by
  rw [Nat.digits_eq_cons_digits_div (by decide) (by omega : x ≠ 0)]
  apply List.mem_cons_of_mem
  rw [Nat.digits_eq_cons_digits_div (by decide) (by omega : x / 10 ≠ 0)]
  apply List.mem_cons_of_mem
  have hdiv : x / 10 / 10 = x / 100 := Nat.div_div_eq_div_mul x 10 10
  rw [hdiv, Nat.digits_eq_cons_digits_div (by decide) (by omega : x / 100 ≠ 0)]
  have hzero : x / 100 % 10 = 0 := by omega
  rw [hzero]
  exact List.mem_cons_self

/-- If `n ≥ 44` and the stripped factorial of `n` is `< 100` modulo `1000`, then `¬ ZerosAtEnd n`. -/
lemma not_zerosAtEnd_of_mod_1000_lt_100 {n : ℕ} (hn : 44 ≤ n)
    (hmod : (n.factorial / 10 ^ padicValNat 10 n.factorial) % 1000 < 100) :
    ¬ OMA.S_mo_393993.ZerosAtEnd n := by
  intro hz
  exact hz (zero_mem_digits_of_hundreds_zero (stripped_factorial_ge_1000 hn) hmod)

/-- Any power of five exceeding `40` has exponent `k ≥ 3`. -/
lemma three_le_of_lt_pow_five {k : ℕ} (hk : 40 < 5 ^ k) : 3 ≤ k := by
  by_contra! hlt
  interval_cases k <;> norm_num at hk

/-- Every power `5^k` with `k ≥ 3` is at least `44`. -/
lemma forty_four_le_pow_five {k : ℕ} (hk : 3 ≤ k) : 44 ≤ 5 ^ k :=
  (by decide : 44 ≤ 5 ^ 3).trans (Nat.pow_le_pow_right (by decide) hk)

/-- Special-case terminal-block theorem: for `k ≥ 3`, the stripped factorial of `5^k` is congruent
to `88` modulo `1000` when `k ≡ 3 (mod 4)` and to `16` modulo `1000` when `k ≡ 0 (mod 4)`. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k →
    ((k % 4 = 3 →
        ((5 ^ k).factorial / 10 ^ padicValNat 10 (5 ^ k).factorial) % 1000 = 88) ∧
     (k % 4 = 0 →
        ((5 ^ k).factorial / 10 ^ padicValNat 10 (5 ^ k).factorial) % 1000 = 16))

/-- Complementary open remainder: no `n > 40` outside `{5^k | k % 4 = 0 ∨ k % 4 = 3}` has all
decimal zeros of `n!` at the end. -/
def H2 : Prop :=
  ∀ n : ℕ, 40 < n → (∀ k : ℕ, (k % 4 = 0 ∨ k % 4 = 3) → n ≠ 5 ^ k) →
    ¬ OMA.S_mo_393993.ZerosAtEnd n

theorem main : H1 → H2 → type_of% @OMA.S_mo_393993.main := by
  intro h1 h2
  refine ⟨zerosAtEnd_40, ?_⟩
  intro n hn
  change OMA.S_mo_393993.ZerosAtEnd n at hn
  by_contra! hgt
  by_cases hpow : ∃ k : ℕ, (k % 4 = 0 ∨ k % 4 = 3) ∧ n = 5 ^ k
  · obtain ⟨k, hkmod, rfl⟩ := hpow
    have hk3 : 3 ≤ k := three_le_of_lt_pow_five hgt
    have hmod_lt : ((5 ^ k).factorial / 10 ^ padicValNat 10 (5 ^ k).factorial) % 1000 < 100 := by
      rcases hkmod with hk0 | hk3'
      · rw [(h1 k hk3).2 hk0]
        decide
      · rw [(h1 k hk3).1 hk3']
        decide
    exact not_zerosAtEnd_of_mod_1000_lt_100 (forty_four_le_pow_five hk3) hmod_lt hn
  · push_neg at hpow
    exact h2 n hgt hpow hn

end OMA.R_mo_393993_R2
