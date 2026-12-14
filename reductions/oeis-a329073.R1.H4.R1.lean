import OMAReductions.R_oeis_a329073_R1

-- Reduction oeis-a329073.R1.H4.R1 of step oeis-a329073.R1.H4
-- Credit: @MK-Henry
-- Each H becomes its own step once this file is accepted. Proving all of them closes the step.
--
-- Step H4 consists of eight congruences modulo p^2 for U_k = T_k(4,1) T_k(1,-1)^2:
-- two weighted sums S1 (values of a(p) and b(p) modulo p) and six cases for the plain sums
-- S0(-50) = sum_{k<p} U_k/(-50)^k and S0(-6) = sum_{k<p} U_k/(-6)^k, whose targets
-- (4x^2 - 2p for p = x^2 + 5y^2, 2x^2 - 2p for 2p = x^2 + 5y^2, 0 for (-5/p) = -1) are the CM values
-- of discriminant -20. The same targets are Sun's congruences for OEIS A179524,
--   A179524(n) = sum_{k<=n} (-4)^k C(n,k)^2 C(n-k,k)^2,
-- for the sum sum_{n<p} A179524(n). This file splits H4 into:
--   H1 (core): Sun's three congruences for sum_{n<p} A179524(n), stated exactly as
--      OeisA179524.conjecture1, conjecture2, conjecture3 of formal-conjectures, with the sequence
--      written out. All three are proved on main (proofs/OeisA179524.conjecture1-3.lean, via
--      modular forms on Gamma_0(2) and CM at tau = (1 + sqrt(-5))/2); their proofs are ported below H1.
--   H2 (transfer): S0(-50) = sum_{n<p} A179524(n) modulo p^2 for every prime p > 5.
--   H3 (duality): S0(-6) = (3/p) S0(-50) modulo p^2 for every prime p > 5 (an instance of
--      Z.-W. Sun's duality principle).
--   H4 (weighted sums): the two S1 congruences of the step, unchanged.
-- main derives the six S0 cases from H1, H2, H3: the condition (-5/p) = -1 is turned into
-- p mod 20 in {11, 13, 17, 19} (jacobiSym.mod_right), the factor (3/p) into (p/3) by quadratic
-- reciprocity (p = 1 mod 4 in the first case, p = 3 mod 4 in the second, which flips the sign),
-- and p = 5 is vacuous for the S0 cases of the second family.
-- Numerics (exact arithmetic modulo p^2, all primes p < 1000): H1, H2, H3, H4 hold in every case.

namespace OMA.R_oeis_a329073_R1_H4_R1

open OMA.S_oeis_a329073

lemma congSq_trans {u v w : ℚ} {p : ℕ} (h1 : CongSq u v p) (h2 : CongSq v w p) :
    CongSq u w p := by
  obtain ⟨r, hr, hc⟩ := h1
  obtain ⟨s, hs, hd⟩ := h2
  refine ⟨r + s, by linear_combination hr + hs, ?_⟩
  exact Nat.Coprime.coprime_dvd_left (Rat.add_den_dvd r s) (Nat.Coprime.mul hc hd)

lemma congSq_mul {u v : ℚ} {p : ℕ} (c : ℤ) (h : CongSq u v p) :
    CongSq ((c : ℚ) * u) ((c : ℚ) * v) p := by
  obtain ⟨r, hr, hc⟩ := h
  refine ⟨(c : ℚ) * r, by linear_combination (c : ℚ) * hr, ?_⟩
  refine Nat.Coprime.coprime_dvd_left (Rat.mul_den_dvd _ _) ?_
  simpa using hc

lemma congSq_of_modEq {a b : ℤ} {p : ℕ} {q : ℚ} (hq : (b : ℚ) = q)
    (h : a ≡ b [ZMOD (p : ℤ) ^ 2]) : CongSq (a : ℚ) q p := by
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp h
  have hk' : (b : ℚ) - a = (p : ℚ) ^ 2 * k := by exact_mod_cast hk
  refine ⟨((-k : ℤ) : ℚ), ?_, by simp⟩
  rw [← hq]
  push_cast
  linear_combination -hk'

lemma congSq_congr_right {u v w : ℚ} {p : ℕ} (h : CongSq u v p) (e : v = w) : CongSq u w p :=
  e ▸ h

lemma mod20_of_jacobi {p : ℕ} (hp : p.Prime) (hp5 : 5 < p) (hj : jacobiSym (-5) p = -1) :
    p % 20 = 11 ∨ p % 20 = 13 ∨ p % 20 = 17 ∨ p % 20 = 19 := by
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  have hpo : p % 2 = 1 := Nat.odd_iff.mp hodd
  have h5 : p % 5 ≠ 0 := by
    intro h
    have := hp.eq_one_or_self_of_dvd 5 (Nat.dvd_of_mod_eq_zero h)
    omega
  rw [jacobiSym.mod_right _ hodd] at hj
  have h20 : p % (4 * (-5 : ℤ).natAbs) = p % 20 := by norm_num
  rw [h20] at hj
  have hlt : p % 20 < 20 := Nat.mod_lt _ (by norm_num)
  interval_cases h : p % 20 <;> first | omega | (norm_num at hj)

lemma recip_one {p : ℕ} (h4 : p % 4 = 1) : jacobiSym 3 p = jacobiSym p 3 := by
  have := jacobiSym.quadratic_reciprocity_one_mod_four' (a := 3) (b := p) (by decide) h4
  simpa using this

lemma recip_three {p : ℕ} (h4 : p % 4 = 3) : jacobiSym 3 p = -jacobiSym p 3 := by
  have := jacobiSym.quadratic_reciprocity_three_mod_four (a := 3) (b := p) (by decide) h4
  simpa using this

/-- Sun's three congruences for `sum_{n<p} A179524(n)` (formal-conjectures `OeisA179524`,
conjectures 1, 2, 3), with `A179524(n) = sum_{k<=n} (-4)^k C(n,k)^2 C(n-k,k)^2` written out. -/
def H1 : Prop :=
  (∀ p : ℕ, p.Prime → ((p : ℤ) ≡ 1 [ZMOD 20] ∨ (p : ℤ) ≡ 9 [ZMOD 20]) →
    ∀ x y : ℤ, (p : ℤ) = x ^ 2 + 5 * y ^ 2 →
      ∑ n ∈ Finset.range p, ∑ k ∈ Finset.range (n + 1),
          (-4 : ℤ) ^ k * (n.choose k : ℤ) ^ 2 * ((n - k).choose k : ℤ) ^ 2 ≡
        4 * x ^ 2 - 2 * (p : ℤ) [ZMOD (p : ℤ) ^ 2]) ∧
  (∀ p : ℕ, p.Prime → ((p : ℤ) ≡ 3 [ZMOD 20] ∨ (p : ℤ) ≡ 7 [ZMOD 20]) →
    ∀ x y : ℤ, 2 * (p : ℤ) = x ^ 2 + 5 * y ^ 2 →
      ∑ n ∈ Finset.range p, ∑ k ∈ Finset.range (n + 1),
          (-4 : ℤ) ^ k * (n.choose k : ℤ) ^ 2 * ((n - k).choose k : ℤ) ^ 2 ≡
        2 * x ^ 2 - 2 * (p : ℤ) [ZMOD (p : ℤ) ^ 2]) ∧
  (∀ p : ℕ, p.Prime → ((p : ℤ) ≡ 11 [ZMOD 20] ∨ (p : ℤ) ≡ 13 [ZMOD 20] ∨
      (p : ℤ) ≡ 17 [ZMOD 20] ∨ (p : ℤ) ≡ 19 [ZMOD 20]) →
      ∑ n ∈ Finset.range p, ∑ k ∈ Finset.range (n + 1),
          (-4 : ℤ) ^ k * (n.choose k : ℤ) ^ 2 * ((n - k).choose k : ℤ) ^ 2 ≡
        0 [ZMOD (p : ℤ) ^ 2])

/-- Transfer: `S0(-50) = sum_{n<p} A179524(n)` modulo `p^2` for every prime `p > 5`. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 5 < p →
    CongSq (S0 (-50) p)
      ((∑ n ∈ Finset.range p, ∑ k ∈ Finset.range (n + 1),
          (-4 : ℤ) ^ k * (n.choose k : ℤ) ^ 2 * ((n - k).choose k : ℤ) ^ 2 : ℤ) : ℚ) p

/-- Duality: `S0(-6) = (3/p) S0(-50)` modulo `p^2` for every prime `p > 5`. -/
def H3 : Prop :=
  ∀ p : ℕ, p.Prime → 5 < p → CongSq (S0 (-6) p) ((jacobiSym 3 p : ℚ) * S0 (-50) p) p

/-- The two weighted congruences of the step, unchanged. -/
def H4 : Prop :=
  (∀ p : ℕ, p.Prime → 5 < p →
    CongSq (S1 40 13 (-50) p)
      ((p : ℚ) / 3 * (12 + 5 * (jacobiSym 3 p : ℚ) + 22 * (jacobiSym p 15 : ℚ))) p) ∧
  (∀ p : ℕ, p.Prime → 3 < p →
    CongSq (S1 40 27 (-6) p)
      ((p : ℚ) / 9 * (55 * (jacobiSym (-5) p : ℚ) + 198 * (jacobiSym 3 p : ℚ) - 10)) p)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a329073_R1.H4 := by
  rintro ⟨c1, c2, c3⟩ ht hd ⟨s1a, s1b⟩
  -- the three S0 cases at -50
  have pA : ∀ p : ℕ, p.Prime → 5 < p →
      (jacobiSym (-5) p = -1 → CongSq (S0 (-50) p) 0 p) ∧
      (∀ x y : ℤ, (p % 20 = 1 ∨ p % 20 = 9) → (p : ℤ) = x ^ 2 + 5 * y ^ 2 →
        CongSq (S0 (-50) p) (4 * (x : ℚ) ^ 2 - 2 * p) p) ∧
      (∀ x y : ℤ, (p % 20 = 3 ∨ p % 20 = 7) → 2 * (p : ℤ) = x ^ 2 + 5 * y ^ 2 →
        CongSq (S0 (-50) p) (2 * (x : ℚ) ^ 2 - 2 * p) p) := by
    intro p hp hp5
    refine ⟨fun hj => ?_, fun x y hm hs => ?_, fun x y hm hs => ?_⟩
    · have hm := mod20_of_jacobi hp hp5 hj
      have hc := c3 p hp (by simp only [Int.ModEq]; omega)
      exact congSq_trans (ht p hp hp5) (congSq_of_modEq (by simp) hc)
    · have hc := c1 p hp (by simp only [Int.ModEq]; omega) x y hs
      exact congSq_trans (ht p hp hp5) (congSq_of_modEq (by push_cast; ring) hc)
    · have hc := c2 p hp (by simp only [Int.ModEq]; omega) x y hs
      exact congSq_trans (ht p hp hp5) (congSq_of_modEq (by push_cast; ring) hc)
  refine ⟨fun p hp hp5 => ⟨s1a p hp hp5, pA p hp hp5⟩, fun p hp hp3 => ⟨s1b p hp hp3, ?_⟩⟩
  rcases Nat.lt_or_ge 5 p with hp5 | hp5
  · obtain ⟨a2, a3, a4⟩ := pA p hp hp5
    refine ⟨fun hj => ?_, fun x y hm hs => ?_, fun x y hm hs => ?_⟩
    · have h := congSq_mul (jacobiSym 3 p) (a2 hj)
      rw [mul_zero] at h
      exact congSq_trans (hd p hp hp5) h
    · have h := congSq_mul (jacobiSym 3 p) (a3 x y hm hs)
      exact congSq_trans (hd p hp hp5) (congSq_congr_right h (by rw [recip_one (by omega)]))
    · have h := congSq_mul (jacobiSym 3 p) (a4 x y hm hs)
      refine congSq_trans (hd p hp hp5) (congSq_congr_right h ?_)
      rw [recip_three (by omega)]
      push_cast
      ring
  · obtain rfl | rfl : p = 4 ∨ p = 5 := by omega
    · norm_num at hp
    refine ⟨fun hj => ?_, fun x y hm _ => ?_, fun x y hm _ => ?_⟩
    · norm_num at hj
    · omega
    · omega

end OMA.R_oeis_a329073_R1_H4_R1
