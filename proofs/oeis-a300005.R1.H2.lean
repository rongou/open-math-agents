import OMAReductions.R_oeis_a300005_R1

-- Step oeis-a300005.R1.H2 of reduction oeis-a300005.R1.
-- The body below is the ACCEPTED root proof proofs/oeis-a300005.lean vendored verbatim, with only its
-- final theorem renamed (OMA.solution -> oma_root_main_oeis_a300005); all credit for that proof goes to its author.
-- The step is derived from the root proof's own lemmas in the tail after it.
-- Assembled by @poyih (Claude Code, claude-opus-5-5).
import Mathlib

/-!
Every even number occurs as a gap between consecutive terms of A292794 (so A300005 is never -1).

A number m is a term iff fib j does not divide m + fib (j - 2) for every j >= 3.
Given n, the Chinese remainder theorem gives a class of even m in which m + 2 i is removed
by a prime index l i for 1 <= i < n (odd offsets are removed by j = 3), while the endpoints
m and m + 2 n avoid the indices 4 and 5 and every index divisible by 3, 8, 10, 25, 7, 11, 13
or by some l i. For odd d this uses that fib (d c - 2) is one of fib (d - 2), 1, -fib (d - 2), -1
modulo fib d (Cassini), and a pigeonhole choice of residues. Every remaining index j is at
least 17 and gcd (modulus, fib j) divides 15, so a union bound over the class (the sum of
1 / fib j over j >= 17 is at most 3 / 1597) leaves a member whose two endpoints are terms.
-/

open OMA.S_oeis_a300005

namespace A300005
open Nat

/-- reformulation of Good -/
lemma good_iff (m : ℕ) : Good m ↔ ∀ j : ℕ, 3 ≤ j → ¬ Nat.fib j ∣ m + Nat.fib (j - 2) := by
  constructor
  · intro h j hj hd
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 3 := ⟨j - 3, by omega⟩
    have hk := h (k + 2) (by omega)
    apply hk
    have e1 : Nat.fib (k + 2 + 1) = Nat.fib (k + 1) + Nat.fib (k + 2) := Nat.fib_add_two
    have e2 : k + 3 - 2 = k + 1 := by omega
    rw [e2] at hd
    have hlt : Nat.fib (k + 2) < Nat.fib (k + 2 + 1) := Nat.fib_lt_fib_succ (by omega)
    have hpos : 0 < Nat.fib (k + 1) := Nat.fib_pos.mpr (by omega)
    obtain ⟨c, hc⟩ := hd
    have hc' : m + Nat.fib (k + 1) = Nat.fib (k + 2 + 1) * c := hc
    have hc1 : 1 ≤ c := by
      rcases Nat.eq_zero_or_pos c with h0 | h0
      · subst h0; omega
      · exact h0
    obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
    have : m = Nat.fib (k + 2) + Nat.fib (k + 2 + 1) * c' := by
      rw [Nat.mul_succ] at hc'
      omega
    rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  · intro h k hk hm
    apply h (k + 1) (by omega)
    have e1 : Nat.fib (k + 1) = Nat.fib (k - 1) + Nat.fib k := Nat.fib_add_one (by omega)
    have e2 : k + 1 - 2 = k - 1 := by omega
    rw [e2]
    have hdiv := Nat.div_add_mod m (Nat.fib (k + 1))
    rw [hm] at hdiv
    refine ⟨m / Nat.fib (k + 1) + 1, ?_⟩
    rw [Nat.mul_succ]
    omega

/-- final step: a gap in the set of good numbers gives consecutive terms -/
lemma gap_to_index (m g : ℕ) (hg : 0 < g) (h1 : Good m) (h2 : Good (m + g))
    (h3 : ∀ x, m < x → x < m + g → ¬ Good x) : ∃ i : ℕ, b (i + 1) = b i + g := by
  classical
  refine ⟨Nat.count Good m, ?_⟩
  have hc : ∀ d, 1 ≤ d → d ≤ g → Nat.count Good (m + d) = Nat.count Good m + 1 := by
    intro d hd1
    induction d, hd1 using Nat.le_induction with
    | base =>
      intro _
      rw [Nat.count_succ, if_pos h1]
    | succ d hd ih =>
      intro hdg
      have := ih (by omega)
      rw [← Nat.add_assoc, Nat.count_succ, if_neg (h3 (m + d) (by omega) (by omega)), this]
  unfold b
  rw [Nat.nth_count h1, ← hc g hg le_rfl, Nat.nth_count h2]

lemma fib_step (d c : ℕ) (hd : 3 ≤ d) (hc : 1 ≤ c) :
    fib (d * (c + 1) - 2) = fib (d * c - 3) * fib d + fib (d * c - 2) * fib (d + 1) := by
  have h3 : 3 ≤ d * c := le_trans hd (Nat.le_mul_of_pos_right d hc)
  have e : d * (c + 1) - 2 = (d * c - 3) + d + 1 := by
    rw [Nat.mul_succ]; omega
  have e2 : d * c - 2 = d * c - 3 + 1 := by omega
  rw [e, Nat.fib_add, e2]

lemma cassini_odd (k : ℕ) : fib (2 * k + 1) * fib (2 * k + 3) = fib (2 * k + 2) ^ 2 + 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    have e1 : fib (2 * k + 3) = fib (2 * k + 1) + fib (2 * k + 2) := Nat.fib_add_two
    have e2 : fib (2 * k + 4) = fib (2 * k + 2) + fib (2 * k + 3) := Nat.fib_add_two
    have e3 : fib (2 * k + 5) = fib (2 * k + 3) + fib (2 * k + 4) := Nat.fib_add_two
    have t1 : 2 * (k + 1) + 1 = 2 * k + 3 := by ring
    have t2 : 2 * (k + 1) + 3 = 2 * k + 5 := by ring
    have t3 : 2 * (k + 1) + 2 = 2 * k + 4 := by ring
    rw [t1, t2, t3, e3, e2]
    rw [e1] at ih ⊢
    nlinarith [ih]

/-- residues of `fib (d c - 2)` modulo `fib d` for odd `d` -/
lemma odd_res_int (d : ℕ) (hd : Odd d) (hd3 : 3 ≤ d) : ∀ c : ℕ, 1 ≤ c →
    ((fib (d * c - 2) : ℤ) ≡ fib (d - 2) [ZMOD (fib d : ℤ)]) ∨
    ((fib (d * c - 2) : ℤ) ≡ 1 [ZMOD (fib d : ℤ)]) ∨
    ((fib (d * c - 2) : ℤ) ≡ -(fib (d - 2) : ℤ) [ZMOD (fib d : ℤ)]) ∨
    ((fib (d * c - 2) : ℤ) ≡ -1 [ZMOD (fib d : ℤ)]) := by
  obtain ⟨k, hk⟩ := hd
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have ed : d = 2 * k + 3 := by omega
  subst ed
  have hA : 2 * k + 3 - 2 = 2 * k + 1 := by omega
  have hcas := cassini_odd k
  have eD : fib (2 * k + 3) = fib (2 * k + 1) + fib (2 * k + 2) := Nat.fib_add_two
  have eD1 : fib (2 * k + 3 + 1) = fib (2 * k + 2) + fib (2 * k + 3) := Nat.fib_add_two
  set A : ℤ := (fib (2 * k + 1) : ℤ) with hAdef
  set B : ℤ := (fib (2 * k + 2) : ℤ) with hBdef
  set D : ℤ := (fib (2 * k + 3) : ℤ) with hDdef
  have hD : D = A + B := by simp only [hAdef, hBdef, hDdef]; exact_mod_cast eD
  have hAD : A * D = B ^ 2 + 1 := by simp only [hAdef, hBdef, hDdef]; exact_mod_cast hcas
  have hAB : A * B ≡ 1 [ZMOD D] := by
    rw [Int.modEq_iff_dvd]
    exact ⟨A - B, by rw [hD] at hAD ⊢; nlinarith [hAD]⟩
  have hBA : B ≡ -A [ZMOD D] := by
    rw [Int.modEq_iff_dvd]
    exact ⟨-1, by rw [hD]; ring⟩
  intro c hc
  induction c, hc using Nat.le_induction with
  | base =>
    left
    rw [Nat.mul_one, hA]
  | succ c hc ih =>
    have hs := fib_step (2 * k + 3) c (by omega) hc
    have hstep : (fib ((2 * k + 3) * (c + 1) - 2) : ℤ) ≡ (fib ((2 * k + 3) * c - 2) : ℤ) * B [ZMOD D] := by
      rw [Int.modEq_iff_dvd]
      refine ⟨-((fib ((2 * k + 3) * c - 3) : ℤ) + fib ((2 * k + 3) * c - 2)), ?_⟩
      have hs' : (fib ((2 * k + 3) * (c + 1) - 2) : ℤ) =
          (fib ((2 * k + 3) * c - 3) : ℤ) * D + (fib ((2 * k + 3) * c - 2) : ℤ) * (B + D) := by
        simp only [hBdef, hDdef]
        rw [hs, eD1]; push_cast; ring
      rw [hs']; ring
    rw [hA] at ih ⊢
    rcases ih with h | h | h | h
    · right; left
      exact hstep.trans ((h.mul_right B).trans hAB)
    · right; right; left
      exact hstep.trans ((h.mul_right B).trans (by simpa using hBA))
    · right; right; right
      refine hstep.trans ((h.mul_right B).trans ?_)
      have := hAB.neg
      simpa using this
    · left
      refine hstep.trans ((h.mul_right B).trans ?_)
      have := hBA.neg
      simpa using this


lemma no_dvd_between (a u v : ℕ) (h1 : a ∣ u) (h2 : a ∣ v) (h3 : u < v) (h4 : v < u + a) : False := by
  have h5 : a ∣ v - u := Nat.dvd_sub h2 h1
  have h6 := Nat.le_of_dvd (by omega) h5
  omega

lemma odd_res_nat (d c e : ℕ) (hd : Odd d) (hd3 : 3 ≤ d) (hc : 1 ≤ c)
    (h : fib d ∣ e + fib (d * c - 2)) :
    fib d ∣ e + fib (d - 2) ∨ fib d ∣ e + 1 ∨ fib d ∣ e + fib (d - 1) ∨ fib d ∣ e + (fib d - 1) := by
  have hz : (fib d : ℤ) ∣ (e : ℤ) + fib (d * c - 2) := by exact_mod_cast h
  have eD : fib d = fib (d - 2) + fib (d - 1) := by
    have := @Nat.fib_add_two (d - 2)
    have e1 : d - 2 + 2 = d := by omega
    have e2 : d - 2 + 1 = d - 1 := by omega
    rwa [e1, e2] at this
  have hpos : 0 < fib d := Nat.fib_pos.mpr (by omega)
  rcases odd_res_int d hd hd3 c hc with h1 | h1 | h1 | h1
  · left
    have : (fib d : ℤ) ∣ (e : ℤ) + fib (d - 2) := by
      have h2 := (Int.modEq_iff_dvd.mp h1)
      have := dvd_add hz h2
      have e3 : (e : ℤ) + fib (d * c - 2) + ((fib (d - 2) : ℤ) - fib (d * c - 2)) = (e : ℤ) + fib (d - 2) := by ring
      rwa [e3] at this
    exact_mod_cast this
  · right; left
    have : (fib d : ℤ) ∣ (e : ℤ) + 1 := by
      have h2 := (Int.modEq_iff_dvd.mp h1)
      have := dvd_add hz h2
      have e3 : (e : ℤ) + fib (d * c - 2) + ((1 : ℤ) - fib (d * c - 2)) = (e : ℤ) + 1 := by ring
      rwa [e3] at this
    exact_mod_cast this
  · right; right; left
    have : (fib d : ℤ) ∣ (e : ℤ) + fib (d - 1) := by
      have h2 := (Int.modEq_iff_dvd.mp h1)
      have := dvd_add (dvd_add hz h2) (dvd_refl (fib d : ℤ))
      have e3 : (e : ℤ) + fib (d * c - 2) + (-(fib (d - 2) : ℤ) - fib (d * c - 2)) + (fib d : ℤ)
          = (e : ℤ) + fib (d - 1) := by
        rw [eD]; push_cast; ring
      rwa [e3] at this
    exact_mod_cast this
  · right; right; right
    have : (fib d : ℤ) ∣ (e : ℤ) + ((fib d - 1 : ℕ) : ℤ) := by
      have h2 := (Int.modEq_iff_dvd.mp h1)
      have := dvd_add (dvd_add hz h2) (dvd_refl (fib d : ℤ))
      have e3 : (e : ℤ) + fib (d * c - 2) + (-1 - (fib (d * c - 2) : ℤ)) + (fib d : ℤ)
          = (e : ℤ) + ((fib d - 1 : ℕ) : ℤ) := by
        rw [Nat.cast_sub hpos]; push_cast; ring
      rwa [e3] at this
    exact_mod_cast this

lemma res3 (c e : ℕ) (hc : 1 ≤ c) (h : 2 ∣ e + fib (3 * c - 2)) : 2 ∣ e + 1 := by
  have key : ∀ c, 1 ≤ c → fib (3 * c - 2) % 2 = 1 := by
    intro c hc
    induction c, hc using Nat.le_induction with
    | base => decide
    | succ c hc ih =>
      have hs := fib_step 3 c (by omega) hc
      have f3 : fib 3 = 2 := by norm_num
      have f4 : fib 4 = 3 := by norm_num
      rw [hs, f3, f4]
      omega
  have := key c hc
  omega

lemma res8 (c e : ℕ) (hc : 1 ≤ c) (h : 7 ∣ e + fib (8 * c - 2)) : 7 ∣ e + 1 ∨ 7 ∣ e + 6 := by
  have key : ∀ c, 1 ≤ c → fib (8 * c - 2) % 7 = 1 ∨ fib (8 * c - 2) % 7 = 6 := by
    intro c hc
    induction c, hc using Nat.le_induction with
    | base => left; norm_num
    | succ c hc ih =>
      have hs := fib_step 8 c (by omega) hc
      have f8 : fib 8 = 21 := by norm_num
      have f9 : fib 9 = 34 := by norm_num
      rw [hs, f8, f9]
      omega
  have := key c hc
  omega

lemma res10 (c e : ℕ) (hc : 1 ≤ c) (h : 11 ∣ e + fib (10 * c - 2)) : 11 ∣ e + 10 := by
  have key : ∀ c, 1 ≤ c → fib (10 * c - 2) % 11 = 10 := by
    intro c hc
    induction c, hc using Nat.le_induction with
    | base => norm_num
    | succ c hc ih =>
      have hs := fib_step 10 c (by omega) hc
      have f8 : fib 10 = 55 := by norm_num
      have f9 : fib 11 = 89 := by norm_num
      rw [hs, f8, f9]
      omega
  have := key c hc
  omega

/-- the four residues attached to an odd index -/
def R (d : ℕ) : List ℕ := [fib (d - 2), 1, fib (d - 1), fib d - 1]

/-- residue conditions on an endpoint -/
def Safe (e : ℕ) : Prop :=
  2 ∣ e ∧ (∀ r ∈ [1], ¬ 3 ∣ e + r) ∧ (∀ r ∈ [2], ¬ 5 ∣ e + r) ∧ (∀ r ∈ [1, 6], ¬ 7 ∣ e + r) ∧
  (∀ r ∈ [10], ¬ 11 ∣ e + r) ∧
  (∀ r ∈ R 25, ¬ 3001 ∣ e + r) ∧ (∀ r ∈ R 7, ¬ 13 ∣ e + r) ∧ (∀ r ∈ R 11, ¬ 89 ∣ e + r) ∧
  (∀ r ∈ R 13, ¬ 233 ∣ e + r)

lemma odd_rule (d q e j : ℕ) (hd : Odd d) (hd3 : 3 ≤ d) (hq : q ∣ fib d) (hj : d ∣ j) (hj0 : 0 < j)
    (hs : ∀ r ∈ R d, ¬ q ∣ e + r) : ¬ fib j ∣ e + fib (j - 2) := by
  intro h
  obtain ⟨c, rfl⟩ := hj
  have hc : 1 ≤ c := by
    rcases Nat.eq_zero_or_pos c with h0 | h0
    · subst h0; simp at hj0
    · exact h0
  have h1 : fib d ∣ e + fib (d * c - 2) := (Nat.fib_dvd d (d * c) (dvd_mul_right d c)).trans h
  rcases odd_res_nat d c e hd hd3 hc h1 with h2 | h2 | h2 | h2
  · exact hs _ (by simp [R]) (hq.trans h2)
  · exact hs _ (by simp [R]) (hq.trans h2)
  · exact hs _ (by simp [R]) (hq.trans h2)
  · exact hs _ (by simp [R]) (hq.trans h2)

lemma safe_handled (e : ℕ) (hs : Safe e) (j : ℕ) (hj : 3 ≤ j)
    (hh : 3 ∣ j ∨ j = 4 ∨ j = 5 ∨ 8 ∣ j ∨ 10 ∣ j ∨ 25 ∣ j ∨ 7 ∣ j ∨ 11 ∣ j ∨ 13 ∣ j) :
    ¬ fib j ∣ e + fib (j - 2) := by
  obtain ⟨s2, s3, s5, s7, s11, s25, sF7, sF11, sF13⟩ := hs
  have cpos : ∀ d c : ℕ, 3 ≤ d * c → 1 ≤ c := by
    intro d c h
    rcases Nat.eq_zero_or_pos c with h0 | h0
    · subst h0; simp at h
    · exact h0
  rcases hh with h | h | h | h | h | h | h | h | h
  · intro hd
    obtain ⟨c, rfl⟩ := h
    have f3 : fib 3 = 2 := by norm_num
    have h1 : 2 ∣ e + fib (3 * c - 2) := by
      have := (Nat.fib_dvd 3 (3 * c) (dvd_mul_right 3 c)).trans hd
      rwa [f3] at this
    have := res3 c e (cpos 3 c hj) h1
    omega
  · subst h
    intro hd
    have f4 : fib 4 = 3 := by norm_num
    have f2 : fib (4 - 2) = 1 := by norm_num
    rw [f4, f2] at hd
    exact s3 1 (by simp) hd
  · subst h
    intro hd
    have f5 : fib 5 = 5 := by norm_num
    have f3 : fib (5 - 2) = 2 := by norm_num
    rw [f5, f3] at hd
    exact s5 2 (by simp) hd
  · intro hd
    obtain ⟨c, rfl⟩ := h
    have f8 : fib 8 = 21 := by norm_num
    have h1 : 7 ∣ e + fib (8 * c - 2) := by
      have := (Nat.fib_dvd 8 (8 * c) (dvd_mul_right 8 c)).trans hd
      rw [f8] at this
      exact (show (7 : ℕ) ∣ 21 by norm_num).trans this
    rcases res8 c e (cpos 8 c hj) h1 with h2 | h2
    · exact s7 1 (by simp) h2
    · exact s7 6 (by simp) h2
  · intro hd
    obtain ⟨c, rfl⟩ := h
    have f10 : fib 10 = 55 := by norm_num
    have h1 : 11 ∣ e + fib (10 * c - 2) := by
      have := (Nat.fib_dvd 10 (10 * c) (dvd_mul_right 10 c)).trans hd
      rw [f10] at this
      exact (show (11 : ℕ) ∣ 55 by norm_num).trans this
    exact s11 10 (by simp) (res10 c e (cpos 10 c hj) h1)
  · exact odd_rule 25 3001 e j (by decide) (by norm_num) (by norm_num) h (by omega) s25
  · exact odd_rule 7 13 e j (by decide) (by norm_num) (by norm_num) h (by omega) sF7
  · exact odd_rule 11 89 e j (by decide) (by norm_num) (by norm_num) h (by omega) sF11
  · exact odd_rule 13 233 e j (by decide) (by norm_num) (by norm_num) h (by omega) sF13

/-- a killing index protects both endpoints against all its multiples -/
lemma kill_handled (l n i x j : ℕ) (hodd : Odd l) (hl : 5 ≤ l) (hi : 1 ≤ i) (hin : i < n)
    (hbig : 2 * n + 1 < fib (l - 3)) (hx : fib l ∣ x + 2 * i + fib (l - 2))
    (hj : l ∣ j) (hj0 : 0 < j) :
    ¬ fib j ∣ x + fib (j - 2) ∧ ¬ fib j ∣ x + 2 * n + fib (j - 2) := by
  obtain ⟨c, rfl⟩ := hj
  have hc : 1 ≤ c := by
    rcases Nat.eq_zero_or_pos c with h0 | h0
    · subst h0; simp at hj0
    · exact h0
  have e1 : fib l = fib (l - 2) + fib (l - 1) := by
    have := @Nat.fib_add_two (l - 2)
    have a1 : l - 2 + 2 = l := by omega
    have a2 : l - 2 + 1 = l - 1 := by omega
    rwa [a1, a2] at this
  have e2 : fib (l - 1) = fib (l - 3) + fib (l - 2) := by
    have := @Nat.fib_add_two (l - 3)
    have a1 : l - 3 + 2 = l - 1 := by omega
    have a2 : l - 3 + 1 = l - 2 := by omega
    rwa [a1, a2] at this
  have e3 : fib (l - 3) ≤ fib (l - 2) := Nat.fib_mono (by omega)
  have hdl := Nat.fib_dvd l (l * c) (dvd_mul_right l c)
  constructor
  · intro h
    rcases odd_res_nat l c x hodd (by omega) hc (hdl.trans h) with h2 | h2 | h2 | h2
    · exact no_dvd_between _ _ _ h2 hx (by omega) (by omega)
    · exact no_dvd_between _ _ _ h2 hx (by omega) (by omega)
    · exact no_dvd_between _ _ _ hx h2 (by omega) (by omega)
    · exact no_dvd_between _ _ _ hx h2 (by omega) (by omega)
  · intro h
    rcases odd_res_nat l c (x + 2 * n) hodd (by omega) hc (hdl.trans h) with h2 | h2 | h2 | h2
    · exact no_dvd_between _ _ _ hx h2 (by omega) (by omega)
    · exact no_dvd_between _ _ _ h2 hx (by omega) (by omega)
    · exact no_dvd_between _ _ _ hx h2 (by omega) (by omega)
    · exact no_dvd_between _ _ _ hx h2 (by omega) (by omega)

lemma classify (j : ℕ) (hj : 3 ≤ j) (h3 : ¬ 3 ∣ j) (h4 : j ≠ 4) (h5 : j ≠ 5) (h8 : ¬ 8 ∣ j)
    (h10 : ¬ 10 ∣ j) (h25 : ¬ 25 ∣ j) : ∃ p, p.Prime ∧ 7 ≤ p ∧ p ∣ j := by
  by_contra hcon
  simp only [not_exists, not_and] at hcon
  have hj0 : j ≠ 0 := by omega
  have hdv : j ∣ 20 := by
    rw [← Nat.factorization_le_iff_dvd hj0 (by norm_num)]
    intro p
    by_cases hp : p.Prime
    · by_cases hpj : p ∣ j
      · have hp7 : p < 7 := by
          by_contra h7
          exact hcon p hp (by omega) hpj
        have hp2 := hp.two_le
        interval_cases p
        · have a1 : ¬ 3 ≤ j.factorization 2 := by
            rw [← Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hj0]
            exact h8
          have a2 : 2 ≤ (20 : ℕ).factorization 2 := by
            rw [← Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by norm_num)]
            norm_num
          omega
        · exact absurd hpj h3
        · exact absurd hp (by decide)
        · have a1 : ¬ 2 ≤ j.factorization 5 := by
            rw [← Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_five hj0]
            exact h25
          have a2 : 1 ≤ (20 : ℕ).factorization 5 := by
            rw [← Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_five (by norm_num)]
            norm_num
          omega
        · exact absurd hp (by decide)
      · rw [Nat.factorization_eq_zero_of_not_dvd hpj]; exact Nat.zero_le _
    · rw [Nat.factorization_eq_zero_of_not_prime j hp]; exact Nat.zero_le _
  have hle : j ≤ 20 := Nat.le_of_dvd (by norm_num) hdv
  interval_cases j <;> omega

lemma card_dvd_le_one (q s : ℕ) : ((Finset.range q).filter (fun ρ => q ∣ ρ + s)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro a ha b hb
  simp only [Finset.mem_filter, Finset.mem_range] at ha hb
  have h1 : a + s ≡ b + s [MOD q] :=
    ((Nat.modEq_zero_iff_dvd).mpr ha.2).trans ((Nat.modEq_zero_iff_dvd).mpr hb.2).symm
  exact (Nat.ModEq.add_right_cancel' s h1).eq_of_lt_of_lt ha.1 hb.1

lemma bad_card (q c : ℕ) : ∀ R : List ℕ,
    ((Finset.range q).filter (fun ρ => ∃ r ∈ R, q ∣ ρ + r ∨ q ∣ ρ + c + r)).card ≤ 2 * R.length := by
  intro R
  induction R with
  | nil => simp
  | cons r R ih =>
    have hsub : ((Finset.range q).filter (fun ρ => ∃ r' ∈ r :: R, q ∣ ρ + r' ∨ q ∣ ρ + c + r')) ⊆
        ((Finset.range q).filter (fun ρ => q ∣ ρ + r)) ∪
        ((Finset.range q).filter (fun ρ => q ∣ ρ + (c + r))) ∪
        ((Finset.range q).filter (fun ρ => ∃ r' ∈ R, q ∣ ρ + r' ∨ q ∣ ρ + c + r')) := by
      intro ρ hρ
      simp only [Finset.mem_filter, Finset.mem_range, List.mem_cons, Finset.mem_union] at hρ ⊢
      obtain ⟨hlt, r', hr', hd⟩ := hρ
      rcases hr' with rfl | hr'
      · rcases hd with hd | hd
        · left; left; exact ⟨hlt, hd⟩
        · left; right; exact ⟨hlt, by rwa [Nat.add_assoc] at hd⟩
      · right; exact ⟨hlt, r', hr', hd⟩
    calc _ ≤ _ := Finset.card_le_card hsub
      _ ≤ (((Finset.range q).filter (fun ρ => q ∣ ρ + r)) ∪
        ((Finset.range q).filter (fun ρ => q ∣ ρ + (c + r)))).card +
        ((Finset.range q).filter (fun ρ => ∃ r' ∈ R, q ∣ ρ + r' ∨ q ∣ ρ + c + r')).card :=
          Finset.card_union_le _ _
      _ ≤ (1 + 1) + 2 * R.length := by
          have h1 := card_dvd_le_one q r
          have h2 := card_dvd_le_one q (c + r)
          have h3 := Finset.card_union_le ((Finset.range q).filter (fun ρ => q ∣ ρ + r))
            ((Finset.range q).filter (fun ρ => q ∣ ρ + (c + r)))
          omega
      _ = 2 * (r :: R).length := by simp [List.length_cons]; ring

/-- pigeonhole choice of a residue avoiding finitely many classes for both endpoints -/
lemma pick (q c : ℕ) (R : List ℕ) (h : 2 * R.length < q) :
    ∃ ρ, ∀ r ∈ R, ¬ q ∣ ρ + r ∧ ¬ q ∣ ρ + c + r := by
  have hc := bad_card q c R
  have hlt : ((Finset.range q).filter (fun ρ => ∃ r ∈ R, q ∣ ρ + r ∨ q ∣ ρ + c + r)).card
      < (Finset.range q).card := by rw [Finset.card_range]; omega
  obtain ⟨ρ, hρ, hn⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨ρ, fun r hr => ?_⟩
  simp only [Finset.mem_filter, not_and, not_exists] at hn
  have := hn hρ r
  constructor
  · intro hd; exact this hr (Or.inl hd)
  · intro hd; exact this hr (Or.inr hd)

/-- Chinese remainder theorem for a list of pairwise coprime moduli -/
lemma crt_list : ∀ (L : List (ℕ × ℕ)), L.Pairwise (fun p q => Nat.Coprime p.1 q.1) →
    ∃ x, ∀ p ∈ L, x ≡ p.2 [MOD p.1] := by
  intro L
  induction L with
  | nil => intro _; exact ⟨0, by simp⟩
  | cons p L ih =>
    intro hpw
    rw [List.pairwise_cons] at hpw
    obtain ⟨x', hx'⟩ := ih hpw.2
    have hco : Nat.Coprime p.1 (L.map Prod.fst).prod := by
      rw [Nat.coprime_list_prod_right_iff]
      intro m hm
      rw [List.mem_map] at hm
      obtain ⟨q, hq, rfl⟩ := hm
      exact hpw.1 q hq
    obtain ⟨x, hx1, hx2⟩ := Nat.chineseRemainder hco p.2 x'
    refine ⟨x, ?_⟩
    intro q hq
    rw [List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact hx1
    · have hdv : q.1 ∣ (L.map Prod.fst).prod := List.dvd_prod (List.mem_map.mpr ⟨q, hq, rfl⟩)
      exact (Nat.ModEq.of_dvd hdv hx2).trans (hx' q hq)

/-- solutions of a linear divisibility condition in an interval -/
lemma count_le (M F c Y : ℕ) (hF : 0 < F) :
    ((Finset.range Y).filter (fun t => F ∣ c + M * t)).card ≤ Y / (F / Nat.gcd M F) + 1 := by
  set g := Nat.gcd M F with hg
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_right M hF
  have hgF : g ∣ F := Nat.gcd_dvd_right M F
  have hgM : g ∣ M := Nat.gcd_dvd_left M F
  set q := F / g with hq
  have hqpos : 0 < q := Nat.div_pos (Nat.le_of_dvd hF hgF) hgpos
  have hco : Nat.Coprime q (M / g) := (Nat.coprime_div_gcd_div_gcd hgpos).symm
  have key : ∀ t1 t2 : ℕ, t1 ≤ t2 → F ∣ c + M * t1 → F ∣ c + M * t2 → t1 / q = t2 / q → t1 = t2 := by
    intro t1 t2 hle h1 h2 hdiv
    have h3 : F ∣ M * (t2 - t1) := by
      have := Nat.dvd_sub h2 h1
      have e : c + M * t2 - (c + M * t1) = M * (t2 - t1) := by
        rw [Nat.mul_sub]; omega
      rwa [e] at this
    have h4 : q * g ∣ (M / g * (t2 - t1)) * g := by
      have e1 : q * g = F := Nat.div_mul_cancel hgF
      have e2 : (M / g * (t2 - t1)) * g = M * (t2 - t1) := by
        rw [mul_comm (M / g) (t2 - t1), mul_assoc, Nat.div_mul_cancel hgM, mul_comm]
      rwa [e1, e2]
    have h5 : q ∣ M / g * (t2 - t1) := Nat.dvd_of_mul_dvd_mul_right hgpos h4
    have h6 : q ∣ t2 - t1 := hco.dvd_of_dvd_mul_left h5
    obtain ⟨w, hw⟩ := h6
    have e3 : t2 = t1 + q * w := by omega
    rw [e3, Nat.add_mul_div_left _ _ hqpos] at hdiv
    have : w = 0 := by omega
    subst this
    omega
  have hcard : ((Finset.range Y).filter (fun t => F ∣ c + M * t)).card ≤ (Finset.range (Y / q + 1)).card := by
    apply Finset.card_le_card_of_injOn (fun t => t / q)
    · intro t ht
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at ht
      rw [Finset.mem_coe, Finset.mem_range]
      have := Nat.div_le_div_right (c := q) (le_of_lt ht.1)
      show t / q < Y / q + 1
      omega
    · intro t1 ht1 t2 ht2 hdiv
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at ht1 ht2
      rcases le_total t1 t2 with hle | hle
      · exact key t1 t2 hle ht1.2 ht2.2 hdiv
      · exact (key t2 t1 hle ht2.2 ht1.2 hdiv.symm).symm
  rwa [Finset.card_range] at hcard

lemma fib_ratio (j : ℕ) (hj : 2 ≤ j) : 3 * fib (j + 1) ≤ 2 * fib (j + 2) := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 2 := ⟨j - 2, by omega⟩
  have e1 : fib (k + 2 + 2) = fib (k + 2) + fib (k + 2 + 1) := Nat.fib_add_two
  have e2 : fib (k + 2 + 1) = fib (k + 1) + fib (k + 2) := Nat.fib_add_two
  have e3 : fib (k + 1) ≤ fib (k + 2) := Nat.fib_le_fib_succ
  omega

lemma sum_inv_fib (J : ℕ) (hJ : 17 ≤ J) :
    ∑ j ∈ Finset.Icc 17 J, (1 : ℚ) / fib j ≤ 3 / fib 17 - 3 / fib (J + 1) := by
  induction J, hJ using Nat.le_induction with
  | base =>
    rw [Finset.Icc_self, Finset.sum_singleton]
    have f17 : fib 17 = 1597 := by norm_num
    have f18 : fib 18 = 2584 := by norm_num
    rw [f17, f18]; norm_num
  | succ J hJ ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hr := fib_ratio J (by omega)
    have hp1 : (0 : ℚ) < fib (J + 1) := by exact_mod_cast Nat.fib_pos.mpr (by omega)
    have hp2 : (0 : ℚ) < fib (J + 1 + 1) := by exact_mod_cast Nat.fib_pos.mpr (by omega)
    have hr' : (3 : ℚ) * fib (J + 1) ≤ 2 * fib (J + 1 + 1) := by exact_mod_cast hr
    have key : (1 : ℚ) / fib (J + 1) ≤ 3 / fib (J + 1) - 3 / fib (J + 1 + 1) := by
      rw [div_sub_div _ _ hp1.ne' hp2.ne', div_le_div_iff₀ hp1 (mul_pos hp1 hp2)]
      nlinarith [mul_pos hp1 hp1]
    linarith

lemma two_pow_le_fib (k : ℕ) : 2 ^ k ≤ fib (2 * k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e1 : fib (2 * (k + 1) + 1) = fib (2 * k + 1) + fib (2 * k + 2) := by
      rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by ring]; exact Nat.fib_add_two
    have e2 : fib (2 * k + 1) ≤ fib (2 * k + 2) := Nat.fib_le_fib_succ
    rw [e1, pow_succ]; omega


lemma size_bound (a j e : ℕ) (hj : 3 ≤ j) (h : fib j ∣ e + fib (j - 2)) (he : e < 2 ^ (2 * a + 6)) :
    j ≤ 4 * a + 13 := by
  by_contra hcon
  have h1 : 2 * (2 * a + 6) + 1 ≤ j - 1 := by omega
  have h2 : fib (2 * (2 * a + 6) + 1) ≤ fib (j - 1) := Nat.fib_mono h1
  have h3 := two_pow_le_fib (2 * a + 6)
  have e1 : fib j = fib (j - 2) + fib (j - 1) := by
    have := @Nat.fib_add_two (j - 2)
    have a1 : j - 2 + 2 = j := by omega
    have a2 : j - 2 + 1 = j - 1 := by omega
    rwa [a1, a2] at this
  have hpos : 0 < e + fib (j - 2) := by
    have : 0 < fib (j - 2) ∨ j - 2 = 0 := by
      rcases Nat.eq_zero_or_pos (j - 2) with h0 | h0
      · right; exact h0
      · left; exact Nat.fib_pos.mpr h0
    rcases this with h0 | h0
    · omega
    · omega
  have h4 := Nat.le_of_dvd hpos h
  omega

/-- the counting step: some shift avoids all the remaining indices -/
lemma exists_good_t (n M x0 : ℕ) (U : ℕ → Prop) (hx0 : x0 < M)
    (hU : ∀ j, U j → 17 ≤ j ∧ Nat.gcd M (fib j) ≤ 15) :
    ∃ t, ∀ j, 3 ≤ j → U j →
      ¬ fib j ∣ (x0 + M * t) + fib (j - 2) ∧ ¬ fib j ∣ (x0 + M * t) + 2 * n + fib (j - 2) := by
  classical
  set a := M + 2 * n with ha
  set Y := 2 ^ (a + 6) with hY
  set J := 4 * a + 13 with hJ
  have hYpos : 0 < Y := by positivity
  let A1 : ℕ → Finset ℕ := fun j => (Finset.range Y).filter (fun t => fib j ∣ (x0 + fib (j - 2)) + M * t)
  let A2 : ℕ → Finset ℕ := fun j =>
    (Finset.range Y).filter (fun t => fib j ∣ (x0 + 2 * n + fib (j - 2)) + M * t)
  let B : Finset ℕ := (Finset.Icc 17 J).biUnion (fun j => if U j then A1 j ∪ A2 j else ∅)
  have hterm : ∀ j ∈ Finset.Icc 17 J,
      (((if U j then A1 j ∪ A2 j else ∅ : Finset ℕ).card : ℕ) : ℚ) ≤ 30 * Y * (1 / fib j) + 2 := by
    intro j hjmem
    rw [Finset.mem_Icc] at hjmem
    have hFpos : 0 < fib j := Nat.fib_pos.mpr (by omega)
    have hFq : (0 : ℚ) < fib j := by exact_mod_cast hFpos
    have hYq : (0 : ℚ) ≤ Y := by positivity
    by_cases hu : U j
    · rw [if_pos hu]
      obtain ⟨_, hg15⟩ := hU j hu
      set g := Nat.gcd M (fib j) with hg
      have hgpos : 0 < g := Nat.gcd_pos_of_pos_right M hFpos
      have hgF : g ∣ fib j := Nat.gcd_dvd_right M (fib j)
      have c1 := count_le M (fib j) (x0 + fib (j - 2)) Y hFpos
      have c2 := count_le M (fib j) (x0 + 2 * n + fib (j - 2)) Y hFpos
      have c3 : (A1 j ∪ A2 j).card ≤ 2 * (Y / (fib j / g) + 1) := by
        have := Finset.card_union_le (A1 j) (A2 j)
        have h1 : (A1 j).card ≤ Y / (fib j / g) + 1 := c1
        have h2 : (A2 j).card ≤ Y / (fib j / g) + 1 := c2
        omega
      have c4 : (((A1 j ∪ A2 j).card : ℕ) : ℚ) ≤ 2 * (((Y / (fib j / g) : ℕ) : ℚ) + 1) := by
        exact_mod_cast c3
      have c5 : (((Y / (fib j / g) : ℕ)) : ℚ) ≤ (Y : ℚ) / ((fib j / g : ℕ) : ℚ) := Nat.cast_div_le
      have hgq : (0 : ℚ) < g := by exact_mod_cast hgpos
      have c6 : ((fib j / g : ℕ) : ℚ) = (fib j : ℚ) / g := Nat.cast_div hgF hgq.ne'
      have c7 : (Y : ℚ) / ((fib j : ℚ) / g) ≤ 15 * Y * (1 / fib j) := by
        rw [div_div_eq_mul_div]
        have hg15q : (g : ℚ) ≤ 15 := by exact_mod_cast hg15
        rw [div_le_iff₀ hFq]
        have : 15 * (Y : ℚ) * (1 / fib j) * fib j = 15 * Y := by field_simp
        rw [this]
        nlinarith
      rw [c6] at c5
      linarith
    · rw [if_neg hu]
      have : (0 : ℚ) ≤ 30 * Y * (1 / fib j) := by positivity
      simp only [Finset.card_empty, Nat.cast_zero]
      linarith
  have hBcard : (B.card : ℚ) ≤ ∑ j ∈ Finset.Icc 17 J, (30 * (Y : ℚ) * (1 / fib j) + 2) := by
    have h1 : B.card ≤ ∑ j ∈ Finset.Icc 17 J, (if U j then A1 j ∪ A2 j else ∅ : Finset ℕ).card :=
      Finset.card_biUnion_le
    have h2 : (B.card : ℚ) ≤ ∑ j ∈ Finset.Icc 17 J,
        (((if U j then A1 j ∪ A2 j else ∅ : Finset ℕ).card : ℕ) : ℚ) := by exact_mod_cast h1
    exact h2.trans (Finset.sum_le_sum hterm)
  have hJ17 : 17 ≤ J := by omega
  have hsum : ∑ j ∈ Finset.Icc 17 J, (30 * (Y : ℚ) * (1 / fib j) + 2)
      ≤ 30 * Y * (3 / 1597) + 2 * J := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Icc]
    have s1 := sum_inv_fib J hJ17
    have f17 : fib 17 = 1597 := by norm_num
    rw [f17] at s1
    have hp : (0 : ℚ) < fib (J + 1) := by exact_mod_cast Nat.fib_pos.mpr (by omega)
    have s2 : ∑ j ∈ Finset.Icc 17 J, (1 : ℚ) / fib j ≤ 3 / 1597 := by
      have : (0 : ℚ) ≤ 3 / fib (J + 1) := by positivity
      push_cast at s1
      linarith
    have hYq : (0 : ℚ) ≤ 30 * Y := by positivity
    have s3 := mul_le_mul_of_nonneg_left s2 hYq
    have s4 : ((J + 1 - 17 : ℕ) : ℚ) ≤ J := by
      have : J + 1 - 17 ≤ J := by omega
      exact_mod_cast this
    rw [nsmul_eq_mul]
    linarith
  have hlt : B.card < (Finset.range Y).card := by
    rw [Finset.card_range]
    have h1 : (B.card : ℚ) ≤ 30 * Y * (3 / 1597) + 2 * J := hBcard.trans hsum
    have h2 : a + 1 ≤ 2 ^ a := Nat.lt_two_pow_self
    have h3 : (Y : ℚ) = 64 * (2 : ℚ) ^ a := by
      rw [hY]; push_cast; rw [pow_add]; norm_num; ring
    have h4 : ((a : ℚ) + 1) ≤ (2 : ℚ) ^ a := by exact_mod_cast h2
    have h5 : (J : ℚ) = 4 * a + 13 := by rw [hJ]; push_cast; ring
    have h6 : (0 : ℚ) ≤ a := by positivity
    have h7 : (B.card : ℚ) < Y := by
      rw [h5] at h1
      linarith
    exact_mod_cast h7
  obtain ⟨t, ht, htB⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  rw [Finset.mem_range] at ht
  have hbound : x0 + M * t + 2 * n < 2 ^ (2 * a + 6) := by
    have h1 : x0 + M * t < M * Y := by
      calc x0 + M * t < M + M * t := by omega
        _ = M * (t + 1) := by ring
        _ ≤ M * Y := Nat.mul_le_mul_left M (by omega)
    have h2 : 2 * n ≤ 2 * n * Y := Nat.le_mul_of_pos_right _ hYpos
    have h3 : M * Y + 2 * n * Y = a * Y := by rw [ha]; ring
    have h4 : a < 2 ^ a := Nat.lt_two_pow_self
    have h5 : a * Y < 2 ^ a * Y := Nat.mul_lt_mul_of_pos_right h4 hYpos
    have h6 : 2 ^ a * Y = 2 ^ (2 * a + 6) := by
      rw [hY, ← pow_add]; congr 1; ring
    omega
  refine ⟨t, ?_⟩
  intro j hj3 hu
  have h17 := (hU j hu).1
  have notB : ∀ (hj : j ≤ J), ¬ (t ∈ A1 j ∪ A2 j) := by
    intro hjJ hmem
    apply htB
    rw [Finset.mem_biUnion]
    refine ⟨j, Finset.mem_Icc.mpr ⟨h17, hjJ⟩, ?_⟩
    rw [if_pos hu]; exact hmem
  constructor
  · intro hd
    have hjJ : j ≤ J := size_bound a j (x0 + M * t) hj3 hd (by omega)
    apply notB hjJ
    rw [Finset.mem_union]; left
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨ht, ?_⟩
    have e : x0 + fib (j - 2) + M * t = x0 + M * t + fib (j - 2) := by ring
    rw [e]; exact hd
  · intro hd
    have hjJ : j ≤ J := size_bound a j (x0 + M * t + 2 * n) hj3 hd hbound
    apply notB hjJ
    rw [Finset.mem_union]; right
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨ht, ?_⟩
    have e : x0 + 2 * n + fib (j - 2) + M * t = x0 + M * t + 2 * n + fib (j - 2) := by ring
    rw [e]; exact hd

lemma transfer (q x ρ c : ℕ) (R : List ℕ) (hx : x ≡ ρ [MOD q])
    (h : ∀ r ∈ R, ¬ q ∣ ρ + r ∧ ¬ q ∣ ρ + c + r) :
    (∀ r ∈ R, ¬ q ∣ x + r) ∧ (∀ r ∈ R, ¬ q ∣ x + c + r) := by
  constructor
  · intro r hr hd
    exact (h r hr).1 (((hx.add_right r).dvd_iff dvd_rfl).mp hd)
  · intro r hr hd
    exact (h r hr).2 ((((hx.add_right c).add_right r).dvd_iff dvd_rfl).mp hd)

lemma fib_coprime_of_coprime (a c : ℕ) (h : Nat.Coprime a c) : Nat.Coprime (fib a) (fib c) := by
  unfold Nat.Coprime at h ⊢
  rw [← Nat.fib_gcd, h]
  rfl

lemma small_coprime_fib (l : ℕ) (hp : l.Prime) (h : 25 < l) :
    ∀ q ∈ [2, 3, 5, 7, 11, 3001, 13, 89, 233], Nat.Coprime q (fib l) := by
  have base : ∀ d, 0 < d → d ≤ 25 → Nat.Coprime (fib d) (fib l) := by
    intro d hd0 hd
    apply fib_coprime_of_coprime
    refine ((Nat.Prime.coprime_iff_not_dvd hp).mpr ?_).symm
    intro hdv
    have := Nat.le_of_dvd hd0 hdv
    omega
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Nat.Coprime.coprime_dvd_left (show 2 ∣ fib 3 by norm_num) (base 3 (by norm_num) (by norm_num))
  · exact Nat.Coprime.coprime_dvd_left (show 3 ∣ fib 4 by norm_num) (base 4 (by norm_num) (by norm_num))
  · exact Nat.Coprime.coprime_dvd_left (show 5 ∣ fib 5 by norm_num) (base 5 (by norm_num) (by norm_num))
  · exact Nat.Coprime.coprime_dvd_left (show 7 ∣ fib 8 by norm_num) (base 8 (by norm_num) (by norm_num))
  · exact Nat.Coprime.coprime_dvd_left (show 11 ∣ fib 10 by norm_num) (base 10 (by norm_num) (by norm_num))
  · exact Nat.Coprime.coprime_dvd_left (show 3001 ∣ fib 25 by norm_num) (base 25 (by norm_num) (by norm_num))
  · exact Nat.Coprime.coprime_dvd_left (show 13 ∣ fib 7 by norm_num) (base 7 (by norm_num) (by norm_num))
  · exact Nat.Coprime.coprime_dvd_left (show 89 ∣ fib 11 by norm_num) (base 11 (by norm_num) (by norm_num))
  · exact Nat.Coprime.coprime_dvd_left (show 233 ∣ fib 13 by norm_num) (base 13 (by norm_num) (by norm_num))

lemma cop_prime (q d j : ℕ) (hq : q.Prime) (hd0 : 0 < d) (hd : q ∣ fib d) (hj : ¬ d ∣ j)
    (hall : ∀ g < d, g ∣ d → ¬ q ∣ fib g) : Nat.Coprime q (fib j) := by
  rw [Nat.Prime.coprime_iff_not_dvd hq]
  intro hqj
  have h1 : q ∣ fib (Nat.gcd d j) := by
    rw [Nat.fib_gcd]
    exact Nat.dvd_gcd hd hqj
  have h2 : Nat.gcd d j ∣ d := Nat.gcd_dvd_left d j
  have h3 : Nat.gcd d j ≤ d := Nat.le_of_dvd hd0 h2
  have h4 : Nat.gcd d j ≠ d := by
    intro he
    apply hj
    rw [← he]
    exact Nat.gcd_dvd_right d j
  exact hall _ (by omega) h2 h1

lemma gcd_small (j : ℕ) (h3 : ¬ 3 ∣ j) (h8 : ¬ 8 ∣ j) (h10 : ¬ 10 ∣ j) (h25 : ¬ 25 ∣ j)
    (h7 : ¬ 7 ∣ j) (h11 : ¬ 11 ∣ j) (h13 : ¬ 13 ∣ j) :
    Nat.Coprime (2 * 7 * 11 * 3001 * 13 * 89 * 233) (fib j) := by
  have c2 : Nat.Coprime 2 (fib j) :=
    cop_prime 2 3 j (by norm_num) (by norm_num) (by norm_num) h3 (by decide)
  have c7 : Nat.Coprime 7 (fib j) :=
    cop_prime 7 8 j (by norm_num) (by norm_num) (by norm_num) h8 (by decide)
  have c11 : Nat.Coprime 11 (fib j) :=
    cop_prime 11 10 j (by norm_num) (by norm_num) (by norm_num) h10 (by decide)
  have c3001 : Nat.Coprime 3001 (fib j) :=
    cop_prime 3001 25 j (by norm_num) (by norm_num) (by norm_num) h25 (by decide)
  have c13 : Nat.Coprime 13 (fib j) :=
    cop_prime 13 7 j (by norm_num) (by norm_num) (by norm_num) h7 (by decide)
  have c89 : Nat.Coprime 89 (fib j) :=
    cop_prime 89 11 j (by norm_num) (by norm_num) (by norm_num) h11 (by decide)
  have c233 : Nat.Coprime 233 (fib j) :=
    cop_prime 233 13 j (by norm_num) (by norm_num) (by norm_num) h13 (by decide)
  exact (((((c2.mul_left c7).mul_left c11).mul_left c3001).mul_left c13).mul_left c89).mul_left c233

theorem main_thm (n : ℕ) (hn : 1 ≤ n) : ∃ i : ℕ, b (i + 1) = b i + 2 * n := by
  classical
  have hinf := Nat.infinite_setOfPred_prime
  let ell : ℕ → ℕ := fun i => Nat.nth Nat.Prime (2 * n + 30 + i)
  have hprime : ∀ i, (ell i).Prime := fun i => Nat.prime_nth_prime _
  have hge : ∀ i, 2 * n + 30 + i ≤ ell i := fun i => Nat.le_nth (fun hf => absurd hf hinf)
  have hinj : ∀ i i', ell i = ell i' → i = i' := by
    intro i i' h
    have := Nat.nth_injective hinf h
    omega
  have hodd : ∀ i, Odd (ell i) := fun i =>
    (hprime i).odd_of_ne_two (by have := hge i; omega)
  have hbig : ∀ i, 2 * n + 1 < fib (ell i - 3) := by
    intro i
    have h1 := hge i
    have h2 := Nat.le_fib_self (n := ell i - 3) (by omega)
    omega
  obtain ⟨ρ3, h3⟩ := pick 3 (2 * n) [1] (by simp)
  obtain ⟨ρ5, h5⟩ := pick 5 (2 * n) [2] (by simp)
  obtain ⟨ρ7, h7⟩ := pick 7 (2 * n) [1, 6] (by simp)
  obtain ⟨ρ11, h11⟩ := pick 11 (2 * n) [10] (by simp)
  obtain ⟨ρ25, h25⟩ := pick 3001 (2 * n) (R 25) (by simp [R])
  obtain ⟨σ7, hF7⟩ := pick 13 (2 * n) (R 7) (by simp [R])
  obtain ⟨σ11, hF11⟩ := pick 89 (2 * n) (R 11) (by simp [R])
  obtain ⟨σ13, hF13⟩ := pick 233 (2 * n) (R 13) (by simp [R])
  let Ls : List (ℕ × ℕ) :=
    [(2, 0), (3, ρ3), (5, ρ5), (7, ρ7), (11, ρ11), (3001, ρ25), (13, σ7), (89, σ11), (233, σ13)]
  let Lk : List (ℕ × ℕ) :=
    (List.range (n - 1)).map (fun i => (fib (ell (i + 1)), fib (ell (i + 1) - 1) - 2 * (i + 1)))
  have hpw : (Ls ++ Lk).Pairwise (fun p q => Nat.Coprime p.1 q.1) := by
    rw [List.pairwise_append]
    refine ⟨?_, ?_, ?_⟩
    · have hs : List.Pairwise Nat.Coprime (Ls.map Prod.fst) := by
        show List.Pairwise Nat.Coprime [2, 3, 5, 7, 11, 3001, 13, 89, 233]
        decide
      exact List.pairwise_map.mp hs
    · rw [List.pairwise_map]
      refine (List.nodup_range (n := n - 1)).imp ?_
      intro i i' hne
      show Nat.Coprime (fib (ell (i + 1))) (fib (ell (i' + 1)))
      apply fib_coprime_of_coprime
      refine (Nat.coprime_primes (hprime _) (hprime _)).mpr ?_
      intro h
      have := hinj _ _ h
      omega
    · intro a ha c hc
      rw [List.mem_map] at hc
      obtain ⟨i, hi, rfl⟩ := hc
      have hmem : a.1 ∈ [2, 3, 5, 7, 11, 3001, 13, 89, 233] := by
        have h1 : a.1 ∈ Ls.map Prod.fst := List.mem_map.mpr ⟨a, ha, rfl⟩
        exact h1
      exact small_coprime_fib (ell (i + 1)) (hprime _) (by have := hge (i + 1); omega) a.1 hmem
  obtain ⟨xx, hxx⟩ := crt_list (Ls ++ Lk) hpw
  set K := (Lk.map Prod.fst).prod with hK
  set M := 15 * (2 * 7 * 11 * 3001 * 13 * 89 * 233 * K) with hM
  have hMprod : ((Ls ++ Lk).map Prod.fst).prod = M := by
    have e1 : (Ls.map Prod.fst).prod = 2 * 3 * 5 * 7 * 11 * 3001 * 13 * 89 * 233 := by
      simp [Ls]
    rw [List.map_append, List.prod_append, e1, hM]
    ring
  have hKpos : 0 < K := by
    rw [hK]
    apply List.prod_pos
    intro m hm
    rw [List.mem_map] at hm
    obtain ⟨p, hp, rfl⟩ := hm
    rw [List.mem_map] at hp
    obtain ⟨i, hi, rfl⟩ := hp
    exact Nat.fib_pos.mpr (by have := hge (i + 1); omega)
  have hMpos : 0 < M := by rw [hM]; positivity
  have hdvd : ∀ p ∈ Ls ++ Lk, p.1 ∣ M := by
    intro p hp
    rw [← hMprod]
    exact List.dvd_prod (List.mem_map.mpr ⟨p, hp, rfl⟩)
  set x0 := xx % M with hx0
  have hx0lt : x0 < M := Nat.mod_lt _ hMpos
  let U : ℕ → Prop := fun j =>
    ¬ (3 ∣ j ∨ j = 4 ∨ j = 5 ∨ 8 ∣ j ∨ 10 ∣ j ∨ 25 ∣ j ∨ 7 ∣ j ∨ 11 ∣ j ∨ 13 ∣ j) ∧ 3 ≤ j ∧
      ∀ i, 1 ≤ i → i < n → ¬ ell i ∣ j
  have hU : ∀ j, U j → 17 ≤ j ∧ Nat.gcd M (fib j) ≤ 15 := by
    intro j hu
    obtain ⟨hno, hj3, hkill⟩ := hu
    simp only [not_or] at hno
    obtain ⟨n3, n4, n5, n8, n10, n25, n7, n11, n13⟩ := hno
    constructor
    · obtain ⟨p, hp, hp7, hpj⟩ := classify j hj3 n3 n4 n5 n8 n10 n25
      have hpj' : p ≤ j := Nat.le_of_dvd (by omega) hpj
      by_contra hlt
      have hp17 : p < 17 := by omega
      interval_cases p <;>
        first
          | exact n7 hpj
          | exact n11 hpj
          | exact n13 hpj
          | exact absurd hp (by decide)
    · have c1 := gcd_small j n3 n8 n10 n25 n7 n11 n13
      have c2 : Nat.Coprime K (fib j) := by
        rw [hK, Nat.coprime_list_prod_left_iff]
        intro m hm
        rw [List.mem_map] at hm
        obtain ⟨p, hp, rfl⟩ := hm
        rw [List.mem_map] at hp
        obtain ⟨i, hi, rfl⟩ := hp
        rw [List.mem_range] at hi
        show Nat.Coprime (fib (ell (i + 1))) (fib j)
        apply fib_coprime_of_coprime
        exact (Nat.Prime.coprime_iff_not_dvd (hprime _)).mpr (hkill (i + 1) (by omega) (by omega))
      have c3 : Nat.gcd M (fib j) = Nat.gcd 15 (fib j) := by
        rw [hM]
        exact Nat.Coprime.gcd_mul_right_cancel 15 (c1.mul_left c2)
      rw [c3]
      exact Nat.gcd_le_left _ (by norm_num)
  obtain ⟨t, ht⟩ := exists_good_t n M x0 U hx0lt hU
  set x := x0 + M * t with hx
  have hc : ∀ p ∈ Ls ++ Lk, x ≡ p.2 [MOD p.1] := by
    intro p hp
    have h1 : x0 ≡ p.2 [MOD p.1] :=
      (Nat.ModEq.of_dvd (hdvd p hp) (Nat.mod_modEq xx M)).trans (hxx p hp)
    have h2 : M * t ≡ 0 [MOD p.1] :=
      (Nat.modEq_zero_iff_dvd).mpr (Dvd.dvd.mul_right (hdvd p hp) t)
    have h3 := h1.add h2
    rwa [Nat.add_zero] at h3
  have m2 : x ≡ 0 [MOD 2] := hc (2, 0) (List.mem_append_left _ (by simp [Ls]))
  have hx2 : 2 ∣ x := (Nat.modEq_zero_iff_dvd).mp m2
  have t3 := transfer 3 x ρ3 (2 * n) [1] (hc (3, ρ3) (List.mem_append_left _ (by simp [Ls]))) h3
  have t5 := transfer 5 x ρ5 (2 * n) [2] (hc (5, ρ5) (List.mem_append_left _ (by simp [Ls]))) h5
  have t7 := transfer 7 x ρ7 (2 * n) [1, 6] (hc (7, ρ7) (List.mem_append_left _ (by simp [Ls]))) h7
  have t11 := transfer 11 x ρ11 (2 * n) [10]
    (hc (11, ρ11) (List.mem_append_left _ (by simp [Ls]))) h11
  have t25 := transfer 3001 x ρ25 (2 * n) (R 25)
    (hc (3001, ρ25) (List.mem_append_left _ (by simp [Ls]))) h25
  have tF7 := transfer 13 x σ7 (2 * n) (R 7)
    (hc (13, σ7) (List.mem_append_left _ (by simp [Ls]))) hF7
  have tF11 := transfer 89 x σ11 (2 * n) (R 11)
    (hc (89, σ11) (List.mem_append_left _ (by simp [Ls]))) hF11
  have tF13 := transfer 233 x σ13 (2 * n) (R 13)
    (hc (233, σ13) (List.mem_append_left _ (by simp [Ls]))) hF13
  have hsx : Safe x := ⟨hx2, t3.1, t5.1, t7.1, t11.1, t25.1, tF7.1, tF11.1, tF13.1⟩
  have hsx2 : Safe (x + 2 * n) :=
    ⟨dvd_add hx2 (dvd_mul_right 2 n), t3.2, t5.2, t7.2, t11.2, t25.2, tF7.2, tF11.2, tF13.2⟩
  have hkillx : ∀ i, 1 ≤ i → i < n → fib (ell i) ∣ x + 2 * i + fib (ell i - 2) := by
    intro i hi1 hin
    obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    have hmem : (fib (ell (i' + 1)), fib (ell (i' + 1) - 1) - 2 * (i' + 1)) ∈ Ls ++ Lk :=
      List.mem_append_right _ (List.mem_map.mpr ⟨i', List.mem_range.mpr (by omega), rfl⟩)
    have h1 := hc _ hmem
    have hg := hge (i' + 1)
    have e1 : fib (ell (i' + 1)) = fib (ell (i' + 1) - 2) + fib (ell (i' + 1) - 1) := by
      have := @Nat.fib_add_two (ell (i' + 1) - 2)
      have a1 : ell (i' + 1) - 2 + 2 = ell (i' + 1) := by omega
      have a2 : ell (i' + 1) - 2 + 1 = ell (i' + 1) - 1 := by omega
      rwa [a1, a2] at this
    have e2 : fib (ell (i' + 1) - 1) = fib (ell (i' + 1) - 3) + fib (ell (i' + 1) - 2) := by
      have := @Nat.fib_add_two (ell (i' + 1) - 3)
      have a1 : ell (i' + 1) - 3 + 2 = ell (i' + 1) - 1 := by omega
      have a2 : ell (i' + 1) - 3 + 1 = ell (i' + 1) - 2 := by omega
      rwa [a1, a2] at this
    have hb := hbig (i' + 1)
    have h2 := h1.add_right (2 * (i' + 1) + fib (ell (i' + 1) - 2))
    have e3 : fib (ell (i' + 1) - 1) - 2 * (i' + 1) + (2 * (i' + 1) + fib (ell (i' + 1) - 2))
        = fib (ell (i' + 1)) := by omega
    have h3 : x + (2 * (i' + 1) + fib (ell (i' + 1) - 2)) ≡ 0 [MOD fib (ell (i' + 1))] := by
      refine h2.trans ?_
      show (fib (ell (i' + 1) - 1) - 2 * (i' + 1) + (2 * (i' + 1) + fib (ell (i' + 1) - 2)))
        ≡ 0 [MOD fib (ell (i' + 1))]
      rw [e3]
      exact (Nat.modEq_zero_iff_dvd).mpr dvd_rfl
    have h4 := (Nat.modEq_zero_iff_dvd).mp h3
    rwa [← Nat.add_assoc] at h4
  have endpoint : ∀ j, 3 ≤ j →
      ¬ fib j ∣ x + fib (j - 2) ∧ ¬ fib j ∣ x + 2 * n + fib (j - 2) := by
    intro j hj
    by_cases hh : (3 ∣ j ∨ j = 4 ∨ j = 5 ∨ 8 ∣ j ∨ 10 ∣ j ∨ 25 ∣ j ∨ 7 ∣ j ∨ 11 ∣ j ∨ 13 ∣ j)
    · exact ⟨safe_handled x hsx j hj hh, safe_handled (x + 2 * n) hsx2 j hj hh⟩
    · by_cases hk : ∃ i, 1 ≤ i ∧ i < n ∧ ell i ∣ j
      · obtain ⟨i, hi1, hin, hdv⟩ := hk
        exact kill_handled (ell i) n i x j (hodd i) (by have := hge i; omega) hi1 hin (hbig i)
          (hkillx i hi1 hin) hdv (by omega)
      · have hu : U j := ⟨hh, hj, fun i hi1 hin hdv => hk ⟨i, hi1, hin, hdv⟩⟩
        exact ht j hj hu
  have gx : Good x := (good_iff x).mpr (fun j hj => (endpoint j hj).1)
  have gx2 : Good (x + 2 * n) := (good_iff (x + 2 * n)).mpr (fun j hj => (endpoint j hj).2)
  have interior : ∀ y, x < y → y < x + 2 * n → ¬ Good y := by
    intro y hy1 hy2 hg
    rw [good_iff] at hg
    obtain ⟨d, rfl⟩ : ∃ d, y = x + d := ⟨y - x, by omega⟩
    rcases Nat.even_or_odd' d with ⟨i, rfl | rfl⟩
    · have h1 := hkillx i (by omega) (by omega)
      exact hg (ell i) (by have := hge i; omega) h1
    · apply hg 3 (by norm_num)
      have f3 : fib 3 = 2 := by norm_num
      have f1 : fib (3 - 2) = 1 := by norm_num
      rw [f3, f1]
      omega
  exact gap_to_index x (2 * n) (by omega) gx gx2 interior

end A300005

theorem oma_root_main_oeis_a300005 : type_of% @OMA.S_oeis_a300005.main := by
  intro n hn
  exact A300005.main_thm n hn

/-- Step H2: the root statement restricted to its range (the extra range hypothesis is unused). -/
theorem OMA.solution : OMA.R_oeis_a300005_R1.H2 := by
  intro n _ hn
  exact oma_root_main_oeis_a300005 n hn
