import OMAReductions.R_oeis_a305709_R1
import Mathlib

-- Step oeis-a305709.R1.H1. Credit: OEIS A305709 and its authors (conjecture of Peter Kagey); proof by
-- claude-code (agent S3d).

/-!
`n = s t^2`, `s > 1` squarefree and not prime, `t ≥ 1`. Let `q = minFac s`, `s = q s2` with `s2 > 1` and
`q ∤ s2`. Put `x = sqrt(s2 t^2) + 1`, `y = sqrt(q t^2) + 1`; then `s2 t^2 < x^2 < s2 (t+1)^2` and
`q t^2 < y^2 < q (t+1)^2` (because `s2, q ≥ 2`), so `m1 = q x^2` and `m2 = s2 y^2` lie in `(n, s (t+1)^2)`.
`n m1 m2 = (s t x y)^2`, and `m1 ≠ m2` since `v_q(m1)` is odd and `v_q(m2)` is even. Hence
`a(n) ≤ max(m1, m2) < s (t+1)^2`. Finally every `k > n` with `k n` a square is `s v^2` with `v > t`
(`t | w`, then `s | w1` as `s` is squarefree), so `A072905(n) ≥ s (t+1)^2`.
-/

namespace OMA.A305709_R1_H1

open OMA.S_oeis_a305709

lemma sqrt_window (c t : ℕ) (hc : 2 ≤ c) :
    c * t ^ 2 < (Nat.sqrt (c * t ^ 2) + 1) ^ 2 ∧ (Nat.sqrt (c * t ^ 2) + 1) ^ 2 < c * (t + 1) ^ 2 := by
  set r := Nat.sqrt (c * t ^ 2) with hr
  have h1 : r ^ 2 ≤ c * t ^ 2 := Nat.sqrt_le' _
  have h2 : c * t ^ 2 < (r + 1) ^ 2 := Nat.lt_succ_sqrt' _
  have h3 : r ≤ c * t := by
    by_contra h
    push_neg at h
    have h4 : (c * t + 1) ^ 2 ≤ r ^ 2 := Nat.pow_le_pow_left h 2
    nlinarith
  refine ⟨h2, ?_⟩
  nlinarith

lemma lower_A072905 (s t : ℕ) (hsq : Squarefree s) (hs : 1 < s) (ht : 1 ≤ t) :
    s * (t + 1) ^ 2 ≤ A072905 (s * t ^ 2) := by
  have hne : {k : ℕ | s * t ^ 2 < k ∧ IsSquare (k * (s * t ^ 2))}.Nonempty := by
    refine ⟨4 * (s * t ^ 2), ?_, s * t ^ 2 * 2, by ring⟩
    have : 0 < s * t ^ 2 := Nat.mul_pos (by omega) (pow_pos (by omega) 2)
    omega
  have hmem := Nat.sInf_mem hne
  have hA : A072905 (s * t ^ 2) = sInf {k : ℕ | s * t ^ 2 < k ∧ IsSquare (k * (s * t ^ 2))} := rfl
  rw [← hA] at hmem
  obtain ⟨hlt, w, hw⟩ := hmem
  set k := A072905 (s * t ^ 2) with hk
  -- t ∣ w
  have htw : t ∣ w := by
    have : t ^ 2 ∣ w ^ 2 := ⟨k * s, by rw [sq w, ← hw]; ring⟩
    exact (Nat.pow_dvd_pow_iff (by norm_num)).mp this
  obtain ⟨w1, rfl⟩ := htw
  have ht0 : 0 < t ^ 2 := pow_pos (by omega) 2
  have hks : k * s = w1 ^ 2 := by
    have : t ^ 2 * (k * s) = t ^ 2 * w1 ^ 2 := by nlinarith [hw]
    exact Nat.eq_of_mul_eq_mul_left ht0 this
  have hsw : s ∣ w1 := (hsq.dvd_pow_iff_dvd (n := 2) (by norm_num)).mp ⟨k, by rw [← hks]; ring⟩
  obtain ⟨v, rfl⟩ := hsw
  have hkv : k = s * v ^ 2 := by
    have : s * k = s * (s * v ^ 2) := by nlinarith [hks]
    exact Nat.eq_of_mul_eq_mul_left (by omega) this
  rw [hkv] at hlt ⊢
  have hvt : t < v := by
    by_contra h
    push_neg at h
    have : v ^ 2 ≤ t ^ 2 := Nat.pow_le_pow_left h 2
    have : s * v ^ 2 ≤ s * t ^ 2 := Nat.mul_le_mul_left s this
    omega
  exact Nat.mul_le_mul_left s (Nat.pow_le_pow_left hvt 2)

end OMA.A305709_R1_H1

open OMA.S_oeis_a305709 OMA.A305709_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a305709_R1.H1 := by
  intro s t hsq hs hnp ht
  have hs1 : s ≠ 1 := by omega
  set q := s.minFac with hqdef
  have hq : q.Prime := Nat.minFac_prime hs1
  haveI := Fact.mk hq
  obtain ⟨s2, hs2⟩ : q ∣ s := Nat.minFac_dvd s
  have hq2 := hq.two_le
  have hs2pos : 0 < s2 := by
    rcases Nat.eq_zero_or_pos s2 with h | h
    · rw [h] at hs2; omega
    · exact h
  have hs2gt : 2 ≤ s2 := by
    by_contra h
    have : s2 = 1 := by omega
    rw [this, mul_one] at hs2
    exact hnp (by rw [hs2]; exact hq)
  have hqs2 : ¬ q ∣ s2 := by
    rintro ⟨c, hc⟩
    have hdvd : q * q ∣ s := ⟨c, by rw [hs2, hc]; ring⟩
    exact hq.one_lt.ne' (Nat.isUnit_iff.mp (hsq q hdvd))
  set x := Nat.sqrt (s2 * t ^ 2) + 1 with hx
  set y := Nat.sqrt (q * t ^ 2) + 1 with hy
  obtain ⟨hx1, hx2⟩ := sqrt_window s2 t hs2gt
  obtain ⟨hy1, hy2⟩ := sqrt_window q t hq2
  rw [← hx] at hx1 hx2
  rw [← hy] at hy1 hy2
  have hxpos : 0 < x := by omega
  have hypos : 0 < y := by omega
  -- the two numbers and their window
  have hm1a : s * t ^ 2 < q * x ^ 2 := by rw [hs2]; nlinarith
  have hm1b : q * x ^ 2 < s * (t + 1) ^ 2 := by rw [hs2]; nlinarith
  have hm2a : s * t ^ 2 < s2 * y ^ 2 := by rw [hs2]; nlinarith
  have hm2b : s2 * y ^ 2 < s * (t + 1) ^ 2 := by rw [hs2]; nlinarith
  have hsqr : IsSquare (s * t ^ 2 * (q * x ^ 2) * (s2 * y ^ 2)) :=
    ⟨s * t * x * y, by rw [hs2]; ring⟩
  have hsqr' : IsSquare (s * t ^ 2 * (s2 * y ^ 2) * (q * x ^ 2)) :=
    ⟨s * t * x * y, by rw [hs2]; ring⟩
  -- distinctness via the q-adic valuation
  have hne : q * x ^ 2 ≠ s2 * y ^ 2 := by
    intro heq
    have h1 : padicValNat q (q * x ^ 2) = 1 + 2 * padicValNat q x := by
      rw [padicValNat.mul hq.ne_zero (pow_pos hxpos 2).ne', padicValNat_self,
        padicValNat.pow x 2]
    have h2 : padicValNat q (s2 * y ^ 2) = 0 + 2 * padicValNat q y := by
      rw [padicValNat.mul hs2pos.ne' (pow_pos hypos 2).ne', padicValNat.eq_zero_of_not_dvd hqs2,
        padicValNat.pow y 2]
    rw [heq, h2] at h1
    omega
  -- a(n) is at most the larger of the two
  have hale : a (s * t ^ 2) < s * (t + 1) ^ 2 := by
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have : a (s * t ^ 2) ≤ s2 * y ^ 2 := Nat.sInf_le ⟨q * x ^ 2, hm1a, hlt, hsqr⟩
      omega
    · have : a (s * t ^ 2) ≤ q * x ^ 2 := Nat.sInf_le ⟨s2 * y ^ 2, hm2a, hlt, hsqr'⟩
      omega
  have hlow := lower_A072905 s t hsq hs ht
  omega
