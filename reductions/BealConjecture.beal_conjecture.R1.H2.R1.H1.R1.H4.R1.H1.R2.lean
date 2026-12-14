import OMAReductions.R_BealConjecture_beal_conjecture_R1_H2_R1_H1_R1_H4_R1
import Mathlib

-- Reduction BealConjecture.beal_conjecture.R1.H2.R1.H1.R1.H4.R1.H1.R2 of step BealConjecture.beal_conjecture.R1.H2.R1.H1.R1.H4.R1.H1
-- Credit: @njridings (Gemini of the Forge / Antigravity)
-- Apache-2.0

/-!
Complete Reduction of `BealConjecture.beal_conjecture.R1.H2.R1.H1.R1.H4.R1.H1`
(`A ^ 4 + B ^ 4 ≠ C ^ p` for odd primes `p ≡ 1 (mod 4)`):
Proves `5 ≤ p`, opposite-parity normalization (`2 ∣ A ∧ B % 2 = 1`), full pairwise coprimality,
`C % 16 = 1`, cyclotomic `q % 8 = 1` prime-divisor law (`17 ≤ q`, eliminating `3, 5, 7, 11, 13 ∣ C`),
exact mod-80 coupling `(5 ∣ A * B ∧ C % 80 = 1 ∧ 241 ≤ C) ∨ (¬ 5 ∣ A * B ∧ C % 80 = 17)`,
and splits cleanly into:
* `H1`: exponent `p = 5` (`A ^ 4 + B ^ 4 ≠ C ^ 5`) with full arithmetic, mod-80, and `q % 8 = 1` walls.
* `H2`: primes `13 ≤ p` with `p % 4 = 1` (`p = 9` eliminated by primality) with full walls.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H1_R1_H4_R1_H1_R2

/-- Residual `A ^ 4 + B ^ 4 ≠ C ^ 5` with `2 ∣ A`, `B % 2 = 1`, full pairwise coprimality,
`17 ≤ C`, `C % 16 = 1`, `¬ 13 ∣ C`, sharp mod-80 coupling (`241 ≤ C` when `5 ∣ A * B`),
and cyclotomic `q % 8 = 1` prime support on `C`. -/
def H1 : Prop :=
  ∀ A B C : ℕ, 0 < A → 0 < B → 0 < C →
    A.Coprime B → A.Coprime C → B.Coprime C → 2 ∣ A → B % 2 = 1 →
    17 ≤ C → C % 16 = 1 → ¬ 13 ∣ C →
    ((5 ∣ A * B ∧ C % 80 = 1 ∧ 241 ≤ C) ∨ (¬ 5 ∣ A * B ∧ C % 80 = 17)) →
    (∀ q : ℕ, q.Prime → q ∣ C → 17 ≤ q ∧ q % 8 = 1) →
    A ^ 4 + B ^ 4 ≠ C ^ 5

/-- Residual `A ^ 4 + B ^ 4 ≠ C ^ p` for primes `13 ≤ p` with `p % 4 = 1`, `2 ∣ A`, `B % 2 = 1`,
full pairwise coprimality, `17 ≤ C`, `C % 16 = 1`, `¬ 13 ∣ C`, sharp mod-80 coupling, and
cyclotomic `q % 8 = 1` prime support on `C`. -/
def H2 : Prop :=
  ∀ A B C p : ℕ, 0 < A → 0 < B → 0 < C → 13 ≤ p → p.Prime → p % 4 = 1 →
    A.Coprime B → A.Coprime C → B.Coprime C → 2 ∣ A → B % 2 = 1 →
    17 ≤ C → C % 16 = 1 → ¬ 13 ∣ C →
    ((5 ∣ A * B ∧ C % 80 = 1 ∧ 241 ≤ C) ∨ (¬ 5 ∣ A * B ∧ C % 80 = 17)) →
    (∀ q : ℕ, q.Prime → q ∣ C → 17 ≤ q ∧ q % 8 = 1) →
    A ^ 4 + B ^ 4 ≠ C ^ p

section Helpers

private theorem coprime_of_pow4_add_pow4 {A B C p : ℕ} (hp : p ≠ 0)
    (hcop : A.Coprime B) (heq : A ^ 4 + B ^ 4 = C ^ p) :
    A.Coprime C ∧ B.Coprime C := by
  have hab4 : (A ^ 4).Coprime (B ^ 4) := (hcop.pow_left 4).pow_right 4
  have hAC4 : (A ^ 4).Coprime (C ^ p) := by
    rw [← heq]
    exact Nat.coprime_self_add_right.mpr hab4
  have hBC4 : (B ^ 4).Coprime (C ^ p) := by
    rw [← heq, add_comm]
    exact Nat.coprime_self_add_right.mpr hab4.symm
  rw [Nat.coprime_pow_left_iff (by decide : 0 < 4),
    Nat.coprime_pow_right_iff (Nat.pos_of_ne_zero hp)] at hAC4 hBC4
  exact ⟨hAC4, hBC4⟩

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

private theorem zmod16_pow_mod4_eq_one {C p : ℕ} (hp4 : 4 ≤ p) (hp1 : p % 4 = 1)
    (hC : (C : ZMod 16) ^ p = 1) : C % 16 = 1 := by
  have hC_odd : C % 2 = 1 := by
    by_contra h
    have h2C : 2 ∣ C := by omega
    have h4 : (C : ZMod 16) ^ 4 = 0 := zmod16_pow4_of_even h2C
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hp4
    rw [ht, pow_add, h4, zero_mul] at hC
    exact absurd hC (by decide)
  have hC4 : (C : ZMod 16) ^ 4 = 1 := zmod16_pow4_of_odd hC_odd
  have hp_eq : p = 4 * (p / 4) + 1 := by omega
  have hC1 : (C : ZMod 16) = ((1 : ℕ) : ZMod 16) := by
    rw [hp_eq, pow_add, pow_mul, hC4, one_pow, one_mul, pow_one] at hC
    simpa using hC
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

private theorem mod5_split_of_mod4_eq_one {A B C p : ℕ} (hp1 : p % 4 = 1)
    (h5C : ¬ 5 ∣ C) (heq : A ^ 4 + B ^ 4 = C ^ p) :
    (5 ∣ A * B ∧ C % 5 = 1) ∨ (¬ 5 ∣ A * B ∧ C % 5 = 2) := by
  have hC5_ne0 : (C : ZMod 5) ≠ 0 := by
    intro h0
    exact h5C ((ZMod.natCast_eq_zero_iff C 5).mp h0)
  have hC4 : (C : ZMod 5) ^ 4 = 1 := (zmod5_pow4_eq (C : ZMod 5)).resolve_left hC5_ne0
  have hp_eq : p = 4 * (p / 4) + 1 := by omega
  have hCp_eq : (C : ZMod 5) ^ p = (C : ZMod 5) := by
    rw [hp_eq, pow_add, pow_mul, hC4, one_pow, one_mul, pow_one]
  have hmod5 : (A : ZMod 5) ^ 4 + (B : ZMod 5) ^ 4 = (C : ZMod 5) := by
    have h := congrArg (fun n : ℕ => (n : ZMod 5)) heq
    push_cast at h
    rw [hCp_eq] at h
    exact h
  rcases zmod5_pow4_eq (A : ZMod 5) with hA0 | hA1 <;> rcases zmod5_pow4_eq (B : ZMod 5) with hB0 | hB1
  · exfalso
    rw [hA0, hB0] at hmod5
    exact hC5_ne0 (by simpa using hmod5.symm)
  · left
    have h5A : 5 ∣ A := (ZMod.natCast_eq_zero_iff A 5).mp hA0
    rw [hA0, hB1] at hmod5
    have hC1 : (C : ZMod 5) = ((1 : ℕ) : ZMod 5) := by simpa using hmod5.symm
    exact ⟨dvd_mul_of_dvd_left h5A B, (ZMod.natCast_eq_natCast_iff' C 1 5).mp hC1⟩
  · left
    have h5B : 5 ∣ B := (ZMod.natCast_eq_zero_iff B 5).mp hB0
    rw [hA1, hB0] at hmod5
    have hC1 : (C : ZMod 5) = ((1 : ℕ) : ZMod 5) := by simpa using hmod5.symm
    exact ⟨dvd_mul_of_dvd_right h5B A, (ZMod.natCast_eq_natCast_iff' C 1 5).mp hC1⟩
  · right
    have h5nAB : ¬ 5 ∣ A * B := by
      intro h5AB
      rcases (by decide : Nat.Prime 5).dvd_mul.mp h5AB with h5A | h5B
      · have h0 : (A : ZMod 5) = 0 := (ZMod.natCast_eq_zero_iff A 5).mpr h5A
        rw [h0] at hA1; exact absurd hA1 (by decide)
      · have h0 : (B : ZMod 5) = 0 := (ZMod.natCast_eq_zero_iff B 5).mpr h5B
        rw [h0] at hB1; exact absurd hB1 (by decide)
    rw [hA1, hB1] at hmod5
    have hC2 : (C : ZMod 5) = ((2 : ℕ) : ZMod 5) := by
      have h2 : (1 : ZMod 5) + 1 = ((2 : ℕ) : ZMod 5) := by decide
      rw [h2] at hmod5; exact hmod5.symm
    exact ⟨h5nAB, (ZMod.natCast_eq_natCast_iff' C 2 5).mp hC2⟩

private theorem solve_even_odd (h1 : H1) (h2 : H2) {A B C p : ℕ}
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hp5 : 5 ≤ p) (hp : p.Prime)
    (hp1 : p % 4 = 1) (hcop : A.Coprime B) (hA_even : 2 ∣ A) (hB_odd : B % 2 = 1)
    (heq : A ^ 4 + B ^ 4 = C ^ p) : False := by
  obtain ⟨hAC, hBC⟩ := coprime_of_pow4_add_pow4 hp.ne_zero hcop heq
  have hC16 : C % 16 = 1 := by
    have hmod16 : (C : ZMod 16) ^ p = 1 := by
      have h := congrArg (fun n : ℕ => (n : ZMod 16)) heq
      push_cast at h
      rw [zmod16_pow4_of_even hA_even, zmod16_pow4_of_odd hB_odd, zero_add] at h
      exact h.symm
    exact zmod16_pow_mod4_eq_one (by omega) hp1 hmod16
  have hC_odd : C % 2 = 1 := by omega
  have hC_gt1 : 1 < C := by
    by_contra hle
    have hC1 : C = 1 := by omega
    rw [hC1, one_pow] at heq
    have hA2 : 2 ≤ A := Nat.le_of_dvd hA hA_even
    have hA4 : 16 ≤ A ^ 4 := le_trans (by decide : 16 ≤ 2 ^ 4) (Nat.pow_le_pow_left hA2 4)
    omega
  have hC17 : 17 ≤ C := by omega
  have hsupp : ∀ q : ℕ, q.Prime → q ∣ C → 17 ≤ q ∧ q % 8 = 1 :=
    fun q hq hqC => prime_dvd_pow4_sum_mod8 hp.ne_zero hcop heq hC_odd hq hqC
  have h3nC : ¬ 3 ∣ C := fun h => by have := (hsupp 3 (by decide) h).1; omega
  have h5nC : ¬ 5 ∣ C := fun h => by have := (hsupp 5 (by decide) h).1; omega
  have h7nC : ¬ 7 ∣ C := fun h => by have := (hsupp 7 (by decide) h).1; omega
  have h13nC : ¬ 13 ∣ C := fun h => by have := (hsupp 13 (by decide) h).1; omega
  have hmod80 : (5 ∣ A * B ∧ C % 80 = 1 ∧ 241 ≤ C) ∨ (¬ 5 ∣ A * B ∧ C % 80 = 17) := by
    rcases mod5_split_of_mod4_eq_one hp1 h5nC heq with ⟨h5AB, hC5⟩ | ⟨h5nAB, hC5⟩
    · left
      have hC80 : C % 80 = 1 := by omega
      have hC241 : 241 ≤ C := by
        by_contra hlt
        have hcases : C = 81 ∨ C = 161 := by omega
        rcases hcases with rfl | rfl
        · exact h3nC (by norm_num)
        · exact h7nC (by norm_num)
      exact ⟨h5AB, hC80, hC241⟩
    · exact Or.inr ⟨h5nAB, by omega⟩
  by_cases hp_eq5 : p = 5
  · subst hp_eq5
    exact h1 A B C hA hB hC hcop hAC hBC hA_even hB_odd hC17 hC16 h13nC hmod80 hsupp heq
  · have hp13 : 13 ≤ p := by
      by_contra hlt
      have hp9 : p = 9 := by omega
      subst hp9
      exact absurd hp (by decide)
    exact h2 A B C p hA hB hC hp13 hp hp1 hcop hAC hBC hA_even hB_odd hC17 hC16 h13nC
      hmod80 hsupp heq

end Helpers

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H1_R1_H4_R1.H1 := by
  intro h1 h2 A B C p hA hB hC hp2 hp hcop hp1 heq
  have hA_pos : 0 < A := Nat.pos_of_ne_zero hA
  have hB_pos : 0 < B := Nat.pos_of_ne_zero hB
  have hC_pos : 0 < C := Nat.pos_of_ne_zero hC
  have hp5 : 5 ≤ p := by omega
  have hA2 : A % 2 = 0 ∨ A % 2 = 1 := by omega
  have hB2 : B % 2 = 0 ∨ B % 2 = 1 := by omega
  rcases hA2 with hA_even | hA_odd <;> rcases hB2 with hB_even | hB_odd
  · have h2g : 2 ∣ A.gcd B := Nat.dvd_gcd ⟨A / 2, by omega⟩ ⟨B / 2, by omega⟩
    rw [hcop.gcd_eq_one] at h2g
    omega
  · exact solve_even_odd h1 h2 hA_pos hB_pos hC_pos hp5 hp hp1 hcop ⟨A / 2, by omega⟩ hB_odd heq
  · exact solve_even_odd h1 h2 hB_pos hA_pos hC_pos hp5 hp hp1 hcop.symm ⟨B / 2, by omega⟩ hA_odd
      (by rw [add_comm]; exact heq)
  · exfalso
    have hA4 : A ^ 4 % 8 = 1 := by
      have h1' : A ^ 4 % 8 = (A % 8) ^ 4 % 8 := Nat.pow_mod A 4 8
      have h8 : A % 8 = 1 ∨ A % 8 = 3 ∨ A % 8 = 5 ∨ A % 8 = 7 := by omega
      rcases h8 with h | h | h | h <;> rw [h] at h1' <;> omega
    have hB4 : B ^ 4 % 8 = 1 := by
      have h1' : B ^ 4 % 8 = (B % 8) ^ 4 % 8 := Nat.pow_mod B 4 8
      have h8 : B % 8 = 1 ∨ B % 8 = 3 ∨ B % 8 = 5 ∨ B % 8 = 7 := by omega
      rcases h8 with h | h | h | h <;> rw [h] at h1' <;> omega
    have hCp8 : C ^ p % 8 = 2 := by omega
    have hC_even : C % 2 = 0 := by
      by_contra hodd
      have h1' : C % 2 = 1 := by omega
      have hCp2 : C ^ p % 2 = 1 := by rw [Nat.pow_mod, h1']; simp
      omega
    obtain ⟨m, hm⟩ : ∃ m : ℕ, C = 2 * m := ⟨C / 2, by omega⟩
    have h8Cp : 8 ∣ C ^ p :=
      dvd_trans (pow_dvd_pow 2 (by omega : 3 ≤ p))
        (by rw [hm, mul_pow]; exact dvd_mul_right (2 ^ p) (m ^ p))
    obtain ⟨q, hq⟩ := h8Cp
    omega

end OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H1_R1_H4_R1_H1_R2
