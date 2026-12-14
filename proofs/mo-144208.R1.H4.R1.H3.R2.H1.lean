import OMAReductions.R_mo_144208_R1_H4_R1_H3_R2

-- SPDX-License-Identifier: Apache-2.0
-- Credit: @Zamirk, assisted by OpenAI Codex (GPT-6).
-- @vikrant1998 formulated this step and announced a local proof in PR #169230.
-- This is an independent proof building on @wispiANt's congruences and
-- estimates in PR #110466 and @futurum-dev's reduction.
-- https://github.com/lefttosolve2/open-math-agents/pull/169230
-- https://github.com/lefttosolve2/open-math-agents/pull/110466

/-!
# Size bounds for the fourth powers in MathOverflow 144208

The lower bound on the sum is supplied by the caller. Comparing the summands
first saves one power of the factor `a + 1` in the resulting estimate.
-/

namespace PowerBounds

/-- Power sums with the same index set as the original statement. -/
def S (a n : ℕ) : ℕ := ∑ k ∈ Finset.Icc 1 n, k ^ a

variable {a c n : ℕ}

lemma compare_sums (hac : a ≤ c) : S c n ≤ n ^ (c - a) * S a n := by
  unfold S
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk => ?_
  calc k ^ c = k ^ (c - a) * k ^ a := by rw [← pow_add, Nat.sub_add_cancel hac]
    _ ≤ n ^ (c - a) * k ^ a :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Finset.mem_Icc.mp hk).2 _)

/-- Cancel one copy of `S a n` before using its lower bound. -/
theorem four_bound (hn : 2 ≤ n) (hac : a ≤ c) (hc : c ≤ 4 * a + 3)
    (lower : n ^ (a + 1) ≤ (a + 1) * S a n) (eq : S a n ^ 4 = S c n) :
    n ^ (4 * a + 3 - c) ≤ (a + 1) ^ 3 := by
  have hn' : 0 < n := by omega
  have hs : 0 < S a n :=
    Nat.pos_of_mul_pos_left (lt_of_lt_of_le (pow_pos hn' _) lower)
  have hcub : S a n ^ 3 ≤ n ^ (c - a) := by
    apply Nat.le_of_mul_le_mul_right _ hs
    rw [← pow_succ, eq]
    exact compare_sums hac
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hn' (c - a))
  calc
    n ^ (4 * a + 3 - c) * n ^ (c - a) = (n ^ (a + 1)) ^ 3 := by
      rw [← pow_add, ← pow_mul, show 4 * a + 3 - c + (c - a) = (a + 1) * 3 by omega]
    _ ≤ ((a + 1) * S a n) ^ 3 := Nat.pow_le_pow_left lower 3
    _ = (a + 1) ^ 3 * S a n ^ 3 := mul_pow _ _ _
    _ ≤ (a + 1) ^ 3 * n ^ (c - a) := Nat.mul_le_mul_left _ hcub

/-- The factor on the right of `four_bound` grows at most doubly per step
starting at four. The earlier cases include equality at three. -/
lemma cube_bound (ha : 1 ≤ a) : (a + 1) ^ 3 ≤ 2 ^ (a + 3) := by
  rcases (show a = 1 ∨ a = 2 ∨ a = 3 ∨ 4 ≤ a by omega) with rfl | rfl | rfl | h4
  · decide
  · decide
  · decide
  clear ha
  induction a, h4 using Nat.le_induction with
  | base => decide
  | succ a h ih =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    calc
      (4 + k + 1 + 1) ^ 3 ≤ (4 + k + 1) ^ 3 * 2 := by
        nlinarith [Nat.zero_le (k ^ 3)]
      _ ≤ 2 ^ (4 + k + 3) * 2 := Nat.mul_le_mul_right _ ih
      _ = 2 ^ (4 + k + 1 + 3) := (pow_succ 2 (4 + k + 3)).symm

/-- Exclude the even exponent once `n` exceeds the exponential threshold. -/
theorem four_even (ha : 1 ≤ a) (hn : 2 ≤ n) (h : 2 ^ (a + 3) + 2 ≤ n)
    (lower : n ^ (a + 1) ≤ (a + 1) * S a n) : S a n ^ 4 ≠ S (4 * a + 2) n := by
  intro eq
  have bound := four_bound hn (by omega) (by omega) lower eq
  rw [show 4 * a + 3 - (4 * a + 2) = 1 by omega, pow_one] at bound
  exact (not_le_of_gt (show 2 ^ (a + 3) < n by omega)) (bound.trans (cube_bound ha))

/-- Exclude the odd exponent at the smaller threshold coming from `n + 3`. -/
theorem four_odd (ha : 1 ≤ a) (hn : 2 ≤ n) (h : 2 ^ (a + 2) - 3 ≤ n)
    (lower : n ^ (a + 1) ≤ (a + 1) * S a n) : S a n ^ 4 ≠ S (4 * a + 1) n := by
  intro eq
  have bound := four_bound hn (by omega) (by omega) lower eq
  rw [show 4 * a + 3 - (4 * a + 1) = 2 by omega] at bound
  have sq := bound.trans (cube_bound ha)
  rw [pow_succ 2 (a + 2)] at sq
  have large : 8 ≤ 2 ^ (a + 2) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 3 ≤ a + 2)
  have hn5 : 5 ≤ n := by omega
  have hpos : 2 ^ (a + 2) ≤ n + 3 := by omega
  nlinarith

end PowerBounds

/-!
For n congruent to two modulo eight write n = 2^(i+3) m + 2.
In the even case S_c(n) differs from 1 by exactly i+2 powers of 2.
In the odd case it differs by exactly i+3, in the range we need.
Raising S_a(n) to the fourth power adds two powers of 2.
-/

namespace PowerFour
open Finset PowerBounds OMA.R_mo_144208_R1_H4_R1

private lemma square_lift {r : ℕ} {x : ℤ} (hr : 0 < r)
    (hx : (2 : ℤ)^r ∣ x - 1) : (2 : ℤ)^(r+1) ∣ x^2-1 := by
  have he : (2 : ℤ) ∣ x-1 := (dvd_pow_self _ hr.ne').trans hx
  have ht : (2 : ℤ) ∣ x+1 := by omega
  rw [pow_succ, show x^2-1 = (x-1)*(x+1) by ring]
  exact mul_dvd_mul hx ht

private lemma prefix_two {a i n m r : ℕ} (ht : n = 2^(i+3)*m+2) (ha : 0 < a)
    (hra : r ≤ a) (hri : r ≤ i+2) : (2 : ℤ)^r ∣ (S a n : ℤ) - 1 := by
  let t := 2^(i+3)*m
  have he : (2 : ℤ)^r ∣ (t : ℤ) := by
    unfold t
    push_cast
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
  have h₁ := (pow_dvd_pow (2 : ℤ) hri).trans (F1 i a m ha)
  have h₂ : (2 : ℤ)^r ∣ ((t+1 : ℕ) : ℤ)^a - 1 := by
    simpa [add_comm] using he.trans (shift_dvd (t : ℤ) 1 a)
  have h₃ : (2 : ℤ)^r ∣ (n : ℤ)^a := by
    have hn : (2 : ℤ) ∣ n := by
      rw [ht, pow_add, pow_succ]
      push_cast
      exact ⟨2^i * 4 * (m : ℤ) + 1, by ring⟩
    exact (pow_dvd_pow _ hra).trans (pow_dvd_pow_of_dvd hn a)
  unfold S
  rw [icc_eq_P a n ha, P_succ a n]
  change n = t+2 at ht
  rw [ht, P_succ a (t+1)]
  rw [ht] at h₃
  exact dvd_of_eq _ _ _ (dvd_add (dvd_add h₁ h₂) h₃) (by unfold t; ring)

/-- A multiple of four gains at least two powers of two. -/
private lemma lift_two {a b i n m r : ℕ} (ht : n = 2^(i+3)*m+2)
    (hb : 4 ∣ b) (hr : 0 < r) (hra : r ≤ a) (hri : r ≤ i+2) :
    (2 : ℤ)^(r+2) ∣ (S a n : ℤ)^b - 1 := by
  have h := square_lift (by omega) (square_lift hr (prefix_two ht (by omega) hra hri))
  obtain ⟨k, rfl⟩ := hb
  rw [pow_mul]
  rw [← pow_mul] at h
  simpa using h.trans (sub_dvd_pow_sub_pow _ _ k)

private lemma two_even {a b c n i m : ℕ} (ht : n = 2^(i+3)*m+2)
    (hm : Odd m) (hb : 4 ∣ b) (ha : i+1 ≤ a) (hc : i+3 ≤ c) (he : Even c)
    (eq : (S a n : ℤ)^b = (S c n : ℤ)) : False := by
  let t := 2^(i+3)*m
  have htZ : (2 : ℤ)^(i+3) ∣ (t : ℤ) := by
    unfold t
    push_cast
    exact dvd_mul_right _ _
  have h₁ := YE (i+1) c m he (by omega)
  have h₂ : (2 : ℤ)^(i+3) ∣ ((t+1 : ℕ) : ℤ)^c - 1 := by
    simpa [add_comm] using htZ.trans (shift_dvd (t : ℤ) 1 c)
  have h₃ : (2 : ℤ)^(i+3) ∣ (n : ℤ)^c := by
    have h2 := (dvd_pow_self (2 : ℤ) (by omega : i+3 ≠ 0)).trans htZ
    change n = t+2 at ht
    exact (pow_dvd_pow _ hc).trans (pow_dvd_pow_of_dvd (by omega : (2 : ℤ) ∣ n) c)
  have hleft := lift_two ht hb (by omega : 0 < i+1) ha (by omega)
  rw [eq] at hleft
  refine not_dvd_of (i+2) _ (m : ℤ) (by exact_mod_cast hm) ?_ hleft
  unfold S
  rw [icc_eq_P c n (by omega), P_succ c n]
  change n = t+2 at ht
  rw [ht, P_succ c (t+1)]
  rw [ht] at h₃
  exact dvd_of_eq _ _ _ (dvd_add (dvd_add h₁ h₂) h₃) (by unfold t; ring)

private lemma two_odd {a b c n i m : ℕ} (ht : n = 2^(i+3)*m+2)
    (hm : Odd m) (hb : 4 ∣ b) (ha : i+2 ≤ a) (hc : i+4 ≤ c) (ho : Odd c)
    (eq : (S a n : ℤ)^b = (S c n : ℤ)) : False := by
  let t := 2^(i+3)*m
  have htZ : (t : ℤ) = 2^(i+3)*(m : ℤ) := by unfold t; push_cast; rfl
  change n = t+2 at ht
  have h2 : (2 : ℤ) ∣ t := by
    rw [htZ]
    exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
  have hn : (2 : ℤ) ∣ n := by omega
  have hleft := lift_two ht hb (by omega : 0 < i+2) ha le_rfl
  rw [eq] at hleft
  refine not_dvd_of (i+3) _ (m : ℤ) (by exact_mod_cast hm) ?_ hleft
  have hsq : (2 : ℤ)^(i+4) ∣ ((t : ℤ)+1)^2 - 1 := by
    rw [show ((t : ℤ)+1)^2 - 1 = t*((t : ℤ)+2) by ring, pow_succ]
    exact mul_dvd_mul (by rw [htZ]; exact dvd_mul_right _ _) (by omega)
  have hunit : (2 : ℤ)^(i+4) ∣ ((t+1 : ℕ) : ℤ)^c - (1 + (m : ℤ)*2^(i+3)) := by
    obtain ⟨d,hd⟩ := ho
    have hu := dvd_mul_of_dvd_right (hsq.trans (sub_dvd_pow_sub_pow _ _ d)) ((t : ℤ)+1)
    rw [hd, pow_succ _ (2*d), pow_mul]
    exact dvd_of_eq _ _ _ hu (by push_cast; rw [one_pow, htZ]; ring)
  have hend := (pow_dvd_pow (2 : ℤ) hc).trans (pow_dvd_pow_of_dvd hn c)
  have hsum := F3 i c m ho (by omega)
  unfold S
  rw [icc_eq_P c n (by omega), P_succ c n, ht, P_succ c (t+1)]
  rw [ht] at hend
  exact dvd_of_eq _ _ _ (dvd_add (dvd_add hsum hunit) hend) (by unfold t; ring)

/-- Necessary size conditions for any positive multiple of four. -/
theorem two_threshold (a b c n : ℕ) (_ha : 0 < a) (hb : 0 < b) (h4 : 4 ∣ b)
    (hn : 5 ≤ n) (hr : n % 8 = 2) (hc : a*b < c) (eq : S a n ^ b = S c n) :
    (Even c → 2^(a+3)+2 ≤ n) ∧ (Odd c → 2^(a+2)+2 ≤ n) := by
  obtain ⟨i,m,hm,ht⟩ := decomp8 (n-1) (by omega) (by omega)
  replace ht : n = 2^(i+3)*m+2 := by omega
  have eqZ : (S a n : ℤ)^b = (S c n : ℤ) := by exact_mod_cast eq
  have hb4 := Nat.le_of_dvd hb h4
  have hc4 : a*4 < c := lt_of_le_of_lt (Nat.mul_le_mul_left _ hb4) hc
  have big (e : ℕ) (he : e ≤ i+3) : 2^e+2 ≤ n := by
    have h := (Nat.pow_le_pow_right (by decide : 0 < 2) he).trans (Nat.le_mul_of_pos_right _ hm.pos)
    omega
  constructor
  · intro he
    by_cases h : i+1 ≤ a
    · exact (two_even ht hm h4 h (by omega) he eqZ).elim
    exact big _ (by omega)
  · intro ho
    by_cases h : i+2 ≤ a
    · exact (two_odd ht hm h4 h (by omega) ho eqZ).elim
    exact big _ (by omega)

theorem two (a c n : ℕ) (ha : 0 < a) (hn : 5 ≤ n) (hr : n % 8 = 2)
    (hc : a*4 < c) (hgap : c+2 ≤ a*4+4) :
    (∑ k ∈ Icc 1 n, k ^ a)^4 ≠ ∑ k ∈ Icc 1 n, k ^ c := by
  intro eq
  have h := two_threshold a 4 c n ha (by decide) (dvd_refl _) hn hr hc eq
  rcases (show c = 4*a+2 ∨ c = 4*a+1 by omega) with rfl | rfl
  · exact four_even ha (by omega) (h.1 ⟨2*a+1, by omega⟩) (S_lower a n) eq
  have := h.2 ⟨2*a, by omega⟩
  exact four_odd ha (by omega) (by omega) (S_lower a n) eq

end PowerFour

/-! The case n ≡ 6 (mod 8). Reflect the final term about zero and apply
the congruence argument at the negative multiple −(n+2) of eight. -/

namespace PowerFour
open Finset OMA.R_mo_144208_R1_H4_R1

private def X (a n : ℕ) : ℤ :=
  (-1 : ℤ)^(a+1) * ∑ k ∈ range (n+2), (k : ℤ)^a

private theorem flip (a n : ℕ) (ha : 0 < a) :
    X a n + (-((n : ℤ)+2)+1)^a = (-1 : ℤ)^(a+1) * ((∑ k ∈ Icc 1 n, k^a : ℕ) : ℤ) := by
  unfold X
  rw [icc_eq_P a n ha, P_succ a (n+1),
      show -((n : ℤ)+2)+1 = (-1 : ℤ)*((n+1 : ℕ) : ℤ) by push_cast; ring,
      mul_pow, pow_succ (-1 : ℤ) a]
  ring

private theorem complete {i m n a e : ℕ} (ht : n+2 = 2^(i+3)*m)
    (he : e ≤ i+2 ∨ (e ≤ i+4 ∧ Odd a ∧ 3 ≤ a)) : (2 : ℤ)^e ∣ X a n := by
  unfold X
  apply dvd_mul_of_dvd_right
  rw [ht]
  have hge : e ≤ 2*(i+2)+1 := by rcases he with h|⟨h,_,_⟩ <;> omega
  have hb := (pow_dvd_pow (2 : ℤ) hge).trans (block (i+2) a m)
  have hl : (2 : ℤ)^e ∣ ∑ k ∈ range (2^(i+3)), (k : ℤ)^a := by
    rcases he with h|⟨h,ho,h3⟩
    · exact (pow_dvd_pow 2 h).trans (E_dvd (i+2) a)
    · have hq := (pow_dvd_pow (2 : ℤ) hge).trans (Od (i+2) a ho h3)
      have hd : (2 : ℤ)^e ∣ (a : ℤ)*2^(2*(i+2)) :=
        dvd_mul_of_dvd_right (pow_dvd_pow 2 (by omega)) _
      simpa using dvd_add hq hd
  simpa using dvd_add hb (dvd_mul_of_dvd_right hl (m : ℤ))

theorem six_even (a b c n : ℕ) (ha : 0 < a) (hb : 0 < b) (he : Even b)
    (hgood : 4 ∣ b ∨ (Odd a ∧ 3 ≤ a)) (hc : a*b < c) (hn : n % 8 = 6) :
    (∑ k ∈ Icc 1 n, k ^ a)^b ≠ ∑ k ∈ Icc 1 n, k ^ c := by
  intro heq
  have hZ := congrArg (fun x : ℕ => (x : ℤ)) heq
  simp only [Nat.cast_pow] at hZ
  have hc0 : 0 < c := by omega
  rcases Nat.even_or_odd c with hce | hco
  · -- Modulo four the two sides would be 1 and −1.
    have h₁ : (4 : ℤ) ∣ ((∑ k ∈ Icc 1 n, k ^ a : ℕ) : ℤ) - (-1)^(a+1) := by
      simpa [pow_succ] using S_mod4 a n ha hn
    have h₂ := h₁.trans (sub_dvd_pow_sub_pow _ _ b)
    rw [hZ, ← pow_mul, (he.mul_left (a+1)).neg_one_pow] at h₂
    have h₃ := S_mod4 c n hc0 hn
    rw [hce.neg_one_pow] at h₃
    omega
  obtain ⟨i,m,hm,h⟩ := decomp8 (n+3) (by omega) (by omega)
  have ht : n+2 = 2^(i+3)*m := by omega
  have hmz : Odd (m : ℤ) := by exact_mod_cast hm
  have hN : -((n : ℤ)+2) = 2^(i+3)* -(m : ℤ) := by
    rw [mul_neg]
    congr 1
    exact_mod_cast ht
  have hb2 : 2 ≤ b := by obtain ⟨d,hd⟩ := he; omega
  have hc3 : 3 ≤ c := by nlinarith
  refine alg_gen i a b c (-(m : ℤ)) (-((n : ℤ)+2)) (X a n) (X c n) hmz.neg hN
    (he.mul_left a) hc ?_ (Or.inr ⟨hco, complete ht (.inr ⟨le_rfl,hco,hc3⟩)⟩) ?_
  · rcases hgood with h4 | ⟨hao,ha3⟩
    · rw [add_comm (X a n)]
      exact stepA i b _ _ h4 (complete ht (.inl le_rfl))
    · apply Dvd.dvd.trans _ (sub_dvd_pow_sub_pow _ _ b)
      rw [add_sub_cancel_right]
      exact complete ht (.inr ⟨le_rfl,hao,ha3⟩)
  · rw [flip a n ha, flip c n hc0, mul_pow, ← pow_mul, (he.mul_left (a+1)).neg_one_pow,
        hZ, pow_succ (-1 : ℤ) c, hco.neg_one_pow]
    ring

theorem six (a b c n : ℕ) (ha : 0 < a) (hb : 0 < b) (h4 : 4 ∣ b)
    (hc : a*b < c) (hn : n % 8 = 6) :
    (∑ k ∈ Icc 1 n, k ^ a)^b ≠ ∑ k ∈ Icc 1 n, k ^ c := by
  have he : Even b := by obtain ⟨d,hd⟩ := h4; exact ⟨2*d, by omega⟩
  exact six_even a b c n ha hb he (.inl h4) hc hn

end PowerFour

theorem OMA.solution : OMA.R_mo_144208_R1_H4_R1_H3_R2.H1 := by
  intro a c n ha hn hr hc gap
  rcases (show n % 8 = 2 ∨ n % 8 = 6 by omega) with h2 | h6
  · exact PowerFour.two a c n ha hn h2 hc gap
  · exact PowerFour.six a 4 c n ha (by decide) (dvd_refl _) hc h6
