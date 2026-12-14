import OMAReductions.R_oeis_a347928_R1_H4_R1_H2_R1_H2_R1

-- Reduction oeis-a347928.R1.H4.R1.H2.R1.H2.R1.H3.R1 of step oeis-a347928.R1.H4.R1.H2.R1.H2.R1.H3
-- Credit: @MBimrose (statement of the step: @MK-Henry)
--
-- The step is the "degenerate p-adic residual" case of the A347928 content conjecture for index 2 * m + 1:
-- with K = v2(m) + 1 and n = 2 * m + 1, either q = 5 with 5 ∤ K and n ≢ 2, 4 (mod 5), or q = 3 with
-- 3 ∣ K and n ≡ 2 (mod 3).  This reduction separates the two primes and, for q = 5, removes
-- everything the merged leading-coefficient identity already settles:
--
--   H1  the q = 5 half, restricted to the residual class 5 ∣ catalan (n - 1);
--   H2  the q = 3 half.
--
-- Proved here (sorry-free):
--   four_dvd_of_five             5 ∣ 2^K - 1 → 4 ∣ K                (2^K mod 5 has period 4)
--   five_dvd_content_iff_map_zero 5 ∣ content (P n) ↔ (P n) = 0 in (ZMod 5)[X]
--   five_dvd_content_imp_catalan  5 ∣ content (P n) → 5 ∣ catalan (n - 1)
--                                 (the content divides every coefficient, and [X^n] P n = catalan (n-1))
--   five_slice                     H1 → the *whole* q = 5 half, so the q = 5 slice is EQUIVALENT to
--                                 its residual class 5 ∣ catalan (2 * m).
--
-- What is still open after this reduction: H1 (q = 5 with 5 ∣ catalan (2m); for m ≤ 500 that is
-- 16 of the 21 admissible m, so it is the bulk of the slice, not a small remainder) and H2 (q = 3).
-- The q = 7 analogue of H1 was done by a third Taylor coefficient of P n at X = -2, in (ZMod 7)[X]/(X^3);
-- the q = 5 analogue needs the 4-periodic refinement 2^j mod 5 ∈ {1,2,4,3} in (ZMod 5)[X]/(X^5).

namespace OMA.R_oeis_a347928_R1_H4_R1_H2_R1_H2_R1_H3_R1

open Polynomial OMA.S_oeis_a347928 OMA.R_oeis_a347928_R1

/-- `16 ^ t ≡ 1` mod 5. -/
lemma sixteen_pow_mod (t : ℕ) : 16 ^ t % 5 = 1 := by
  induction t with
  | zero => norm_num
  | succ t ih =>
    simp only [pow_succ, Nat.mul_mod, ih, Nat.one_mul]

/-- `2 ^ K mod 5` is periodic with period 4 (since `2 ^ 4 = 16 ≡ 1` mod 5). -/
lemma two_pow_mod_five (K : ℕ) : 2 ^ K % 5 = 2 ^ (K % 4) % 5 := by
  conv_lhs => rw [← Nat.mod_add_div K 4]
  rw [pow_add, pow_mul, show 2 ^ 4 = 16 by norm_num, Nat.mul_mod, sixteen_pow_mod,
    Nat.mul_one, Nat.mod_mod]

/-- `5 ∣ 2 ^ K - 1` forces `4 ∣ K`: the order of `2` in `(ℤ/5)ˣ` is 4. -/
lemma four_dvd_of_five (K : ℕ) (h : 5 ∣ 2 ^ K - 1) : 4 ∣ K := by
  have hge : 1 ≤ 2 ^ K := Nat.one_le_two_pow
  have h0 : (2 ^ K - 1) % 5 = 0 := Nat.mod_eq_zero_of_dvd h
  have h1 : 2 ^ K % 5 = 1 := by
    conv_lhs => rw [← Nat.sub_add_cancel hge]
    rw [Nat.add_mod, h0]
  rw [two_pow_mod_five] at h1
  have hk0 : K % 4 = 0 := by
    have hlt : K % 4 < 4 := Nat.mod_lt _ (by norm_num)
    have hcases : K % 4 = 0 ∨ K % 4 = 1 ∨ K % 4 = 2 ∨ K % 4 = 3 := by omega
    rcases hcases with h | h | h | h
    · exact h
    · rw [h] at h1; norm_num at h1
    · rw [h] at h1; norm_num at h1
    · rw [h] at h1; norm_num at h1
  exact Nat.dvd_of_mod_eq_zero hk0

/-- The q = 5 half, narrowed to the class where the leading coefficient already vanishes mod 5. -/
def H1 : Prop :=
  ∀ m : ℕ, 1 ≤ m → 4 ∣ padicValNat 2 m + 1 → ¬ 5 ∣ padicValNat 2 m + 1 →
    (2 * m + 1) % 5 ≠ 2 → (2 * m + 1) % 5 ≠ 4 → (5 : ℤ) ∣ (catalan (2 * m) : ℤ) →
    ¬ (5 : ℤ) ∣ (P (2 * m + 1)).content

/-- The q = 3 half. -/
def H2 : Prop :=
  ∀ m : ℕ, 1 ≤ m → 3 ∣ padicValNat 2 m + 1 → ¬ 18 ∣ padicValNat 2 m + 1 →
    (2 * m + 1) % 3 = 2 → ¬ (3 : ℤ) ∣ (P (2 * m + 1)).content

/-- `5` divides the content of `P n` iff `P n` vanishes identically modulo `5`. -/
lemma five_dvd_content_iff_map_zero (n : ℕ) :
    (5 : ℤ) ∣ (P n).content ↔ (P n).map (Int.castRingHom (ZMod 5)) = 0 := by
  rw [dvd_content_iff_C_dvd, C_dvd_iff_dvd_coeff]
  constructor
  · intro h
    ext k
    rw [coeff_map, coeff_zero]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (h k)
  · intro h k
    have hc := congrArg (fun s : (ZMod 5)[X] => s.coeff k) h
    rw [coeff_map, coeff_zero] at hc
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hc

/-- The content divides the leading coefficient `[X^n] P n = catalan (n - 1)`, so a `5` in the content
puts a `5` in that Catalan number. -/
lemma five_dvd_content_imp_catalan (n : ℕ) (hn : 1 ≤ n) (h : (5 : ℤ) ∣ (P n).content) :
    (5 : ℤ) ∣ (catalan (n - 1) : ℤ) := by
  rw [← coeff_P_self n hn]
  exact dvd_trans h (content_dvd_coeff (p := P n) n)

/-- The full q = 5 half follows from `H1`: outside its residual class the leading coefficient settles it. -/
lemma five_slice (h : H1) :
    ∀ m : ℕ, 1 ≤ m → 4 ∣ padicValNat 2 m + 1 → ¬ 5 ∣ padicValNat 2 m + 1 →
      (2 * m + 1) % 5 ≠ 2 → (2 * m + 1) % 5 ≠ 4 → ¬ (5 : ℤ) ∣ (P (2 * m + 1)).content := by
  intro m hm h4 h5 h2 h4r
  by_cases hc : (5 : ℤ) ∣ (catalan (2 * m) : ℤ)
  · exact h m hm h4 h5 h2 h4r hc
  · exact fun hcont => hc (five_dvd_content_imp_catalan (2 * m + 1) (by omega) hcont)

/-- The step: the q = 5 half and the q = 3 half give the residual case for index `2 * m + 1`. -/
theorem main : H1 → H2 → OMA.R_oeis_a347928_R1_H4_R1_H2_R1_H2_R1.H3 := by
  intro h1 h2 m q hm hdiv hcase
  rcases hcase with ⟨rfl, hK5, hn2, hn4⟩ | ⟨rfl, hK3, h18, hn3⟩
  · exact five_slice h1 m hm (four_dvd_of_five _ hdiv) hK5 hn2 hn4
  · exact h2 m hm hK3 h18 hn3

end OMA.R_oeis_a347928_R1_H4_R1_H2_R1_H2_R1_H3_R1
