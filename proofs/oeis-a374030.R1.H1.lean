import OMAReductions.R_oeis_a374030_R1
import Mathlib

namespace OMA.A374030H1

open OMA.S_oeis_a374030

def nd (k : ℕ) : ℕ → ℕ → Bool
  | _, 0 => false
  | d, f + 1 => if k < d * d then true else (decide (k % d ≠ 0) && nd k (d + 1) f)

theorem nd_spec (k : ℕ) : ∀ f d, nd k d f = true →
    ∀ e, d ≤ e → e * e ≤ k → k % e ≠ 0 := by
  intro f
  induction f with
  | zero => intro d h; simp [nd] at h
  | succ f ih =>
    intro d h e hde hek
    rw [nd] at h
    by_cases hc : k < d * d
    · exfalso
      have : d * d ≤ e * e := Nat.mul_le_mul hde hde
      omega
    · rw [if_neg hc, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases Nat.lt_or_ge d e with hlt | hge
      · exact ih (d + 1) h.2 e hlt hek
      · have hd : e = d := by omega
        rw [hd]
        exact h.1

theorem prime_of_check (k : ℕ) (h2 : 2 ≤ k) (h : nd k 2 150 = true) : k.Prime := by
  by_contra hp
  have hm := Nat.minFac_prime (show k ≠ 1 by omega)
  have hsq := Nat.minFac_sq_le_self (show 0 < k by omega) hp
  have hsq' : k.minFac * k.minFac ≤ k := by rw [← pow_two]; exact hsq
  exact nd_spec k 150 2 h k.minFac hm.two_le hsq' (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd k))

def gsel : List ℕ → ℕ → List ℕ
  | [], _ => []
  | d :: t, m => if d ≤ m then d :: gsel t (m - d) else gsel t m

theorem pp_of_check (q : ℕ) (L : List ℕ) (B : List (ℕ × ℕ)) (hq : 0 < q)
    (h1 : ∀ m, m < q + 1 → ((gsel L m).Nodup ∧ (∀ d ∈ gsel L m, d ∣ q) ∧ (gsel L m).sum = m))
    (h2 : ∀ p, p < q + 1 → p ∣ q → p ^ 2 ∣ q → 2 ≤ p →
      ((List.range p).any (fun d => decide (2 ≤ d) && decide (d ∣ p)) ||
        B.any (fun pm => pm.1 == p)) = true)
    (h3 : ∀ pm ∈ B, pm.2 ≤ q / pm.1 ∧ ∀ s ∈ (q / pm.1).divisors.powerset, ∑ d ∈ s, d ≠ pm.2) :
    IsPrimPractical q := by
  refine ⟨⟨hq, ?_⟩, ?_⟩
  · intro m hm
    rw [Finset.mem_range] at hm
    obtain ⟨hnd, hdv, hsum⟩ := h1 m hm
    refine ⟨(gsel L m).toFinset, ?_, ?_⟩
    · rw [Finset.mem_powerset]
      intro d hd
      rw [List.mem_toFinset] at hd
      exact Nat.mem_divisors.mpr ⟨hdv d hd, by omega⟩
    · rw [List.sum_toFinset _ hnd]
      simpa using hsum
  · intro p hp hp2 hprac
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hple : p ≤ q := Nat.le_of_dvd hq hpd
    have hc := h2 p (by omega) hpd hp2 hpp.two_le
    rw [Bool.or_eq_true, List.any_eq_true, List.any_eq_true] at hc
    rcases hc with ⟨d, hd, hdd⟩ | ⟨pm, hpm, hpe⟩
    · rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hdd
      rw [List.mem_range] at hd
      rcases hpp.eq_one_or_self_of_dvd d hdd.2 with h | h <;> omega
    · rw [beq_iff_eq] at hpe
      obtain ⟨_, hall⟩ := hprac
      obtain ⟨hle2, hne⟩ := h3 pm hpm
      rw [hpe] at hle2 hne
      have hm2 : pm.2 ∈ Finset.range (q / p + 1) := by
        rw [Finset.mem_range]
        omega
      obtain ⟨s, hs, hsum⟩ := hall pm.2 hm2
      exact hne s hs hsum

theorem pp0 : IsPrimPractical 1 :=
  pp_of_check 1 [1] ([] : List (ℕ × ℕ)) (by norm_num) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

theorem pp1 : IsPrimPractical 2 :=
  pp_of_check 2 [2, 1] ([] : List (ℕ × ℕ)) (by norm_num) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

theorem pp2 : IsPrimPractical 6 :=
  pp_of_check 6 [6, 3, 2, 1] ([] : List (ℕ × ℕ)) (by norm_num) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

theorem pp3 : IsPrimPractical 20 :=
  pp_of_check 20 [20, 10, 5, 4, 2, 1] ([(2, 4)] : List (ℕ × ℕ)) (by norm_num) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

theorem pp4 : IsPrimPractical 28 :=
  pp_of_check 28 [28, 14, 7, 4, 2, 1] ([(2, 4)] : List (ℕ × ℕ)) (by norm_num) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

theorem pp5 : IsPrimPractical 30 :=
  pp_of_check 30 [30, 15, 10, 6, 5, 3, 2, 1] ([] : List (ℕ × ℕ)) (by norm_num) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

theorem pp6 : IsPrimPractical 42 :=
  pp_of_check 42 [42, 21, 14, 7, 6, 3, 2, 1] ([] : List (ℕ × ℕ)) (by norm_num) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

theorem pp7 : IsPrimPractical 66 :=
  pp_of_check 66 [66, 33, 22, 11, 6, 3, 2, 1] ([] : List (ℕ × ℕ)) (by norm_num) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

theorem pp8 : IsPrimPractical 78 :=
  pp_of_check 78 [78, 39, 26, 13, 6, 3, 2, 1] ([] : List (ℕ × ℕ)) (by norm_num) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

theorem pp9 : IsPrimPractical 88 :=
  pp_of_check 88 [88, 44, 22, 11, 8, 4, 2, 1] ([(2, 8)] : List (ℕ × ℕ)) (by norm_num) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

theorem pp10 : IsPrimPractical 104 :=
  pp_of_check 104 [104, 52, 26, 13, 8, 4, 2, 1] ([(2, 8)] : List (ℕ × ℕ)) (by norm_num) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

theorem pp11 : IsPrimPractical 140 :=
  pp_of_check 140 [140, 70, 35, 28, 20, 14, 10, 7, 5, 4, 2, 1] ([(2, 4)] : List (ℕ × ℕ)) (by norm_num) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

theorem pp12 : IsPrimPractical 204 :=
  pp_of_check 204 [204, 102, 68, 51, 34, 17, 12, 6, 4, 3, 2, 1] ([(2, 13)] : List (ℕ × ℕ)) (by norm_num) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

theorem pp13 : IsPrimPractical 210 :=
  pp_of_check 210 [210, 105, 70, 42, 35, 30, 21, 15, 14, 10, 7, 6, 5, 3, 2, 1] ([] : List (ℕ × ℕ)) (by norm_num) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

theorem pp14 : IsPrimPractical 220 :=
  pp_of_check 220 [220, 110, 55, 44, 22, 20, 11, 10, 5, 4, 2, 1] ([(2, 4)] : List (ℕ × ℕ)) (by norm_num) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

theorem pp15 : IsPrimPractical 228 :=
  pp_of_check 228 [228, 114, 76, 57, 38, 19, 12, 6, 4, 3, 2, 1] ([(2, 13)] : List (ℕ × ℕ)) (by norm_num) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

theorem pp16 : IsPrimPractical 260 :=
  pp_of_check 260 [260, 130, 65, 52, 26, 20, 13, 10, 5, 4, 2, 1] ([(2, 4)] : List (ℕ × ℕ)) (by norm_num) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

theorem pp17 : IsPrimPractical 272 :=
  pp_of_check 272 [272, 136, 68, 34, 17, 16, 8, 4, 2, 1] ([(2, 16)] : List (ℕ × ℕ)) (by norm_num) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

theorem pp18 : IsPrimPractical 276 :=
  pp_of_check 276 [276, 138, 92, 69, 46, 23, 12, 6, 4, 3, 2, 1] ([(2, 13)] : List (ℕ × ℕ)) (by norm_num) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

theorem pp19 : IsPrimPractical 304 :=
  pp_of_check 304 [304, 152, 76, 38, 19, 16, 8, 4, 2, 1] ([(2, 16)] : List (ℕ × ℕ)) (by norm_num) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

theorem pp20 : IsPrimPractical 306 :=
  pp_of_check 306 [306, 153, 102, 51, 34, 18, 17, 9, 6, 3, 2, 1] ([(3, 13)] : List (ℕ × ℕ)) (by norm_num) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

theorem pp21 : IsPrimPractical 308 :=
  pp_of_check 308 [308, 154, 77, 44, 28, 22, 14, 11, 7, 4, 2, 1] ([(2, 4)] : List (ℕ × ℕ)) (by norm_num) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

theorem pp22 : IsPrimPractical 330 :=
  pp_of_check 330 [330, 165, 110, 66, 55, 33, 30, 22, 15, 11, 10, 6, 5, 3, 2, 1] ([] : List (ℕ × ℕ)) (by norm_num) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

theorem pp23 : IsPrimPractical 340 :=
  pp_of_check 340 [340, 170, 85, 68, 34, 20, 17, 10, 5, 4, 2, 1] ([(2, 4)] : List (ℕ × ℕ)) (by norm_num) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

theorem pp24 : IsPrimPractical 342 :=
  pp_of_check 342 [342, 171, 114, 57, 38, 19, 18, 9, 6, 3, 2, 1] ([(3, 13)] : List (ℕ × ℕ)) (by norm_num) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

theorem pp25 : IsPrimPractical 364 :=
  pp_of_check 364 [364, 182, 91, 52, 28, 26, 14, 13, 7, 4, 2, 1] ([(2, 4)] : List (ℕ × ℕ)) (by norm_num) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

theorem pp26 : IsPrimPractical 368 :=
  pp_of_check 368 [368, 184, 92, 46, 23, 16, 8, 4, 2, 1] ([(2, 16)] : List (ℕ × ℕ)) (by norm_num) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

theorem pp27 : IsPrimPractical 380 :=
  pp_of_check 380 [380, 190, 95, 76, 38, 20, 19, 10, 5, 4, 2, 1] ([(2, 4)] : List (ℕ × ℕ)) (by norm_num) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

theorem pp28 : IsPrimPractical 460 :=
  pp_of_check 460 [460, 230, 115, 92, 46, 23, 20, 10, 5, 4, 2, 1] ([(2, 4)] : List (ℕ × ℕ)) (by norm_num) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

theorem pp29 : IsPrimPractical 476 :=
  pp_of_check 476 [476, 238, 119, 68, 34, 28, 17, 14, 7, 4, 2, 1] ([(2, 4)] : List (ℕ × ℕ)) (by norm_num) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

theorem pp30 : IsPrimPractical 496 :=
  pp_of_check 496 [496, 248, 124, 62, 31, 16, 8, 4, 2, 1] ([(2, 16)] : List (ℕ × ℕ)) (by norm_num) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

def Q : List ℕ := [1, 2, 6, 20, 28, 30, 42, 66, 78, 88, 104, 140, 204, 210, 220, 228, 260, 272, 276, 304, 306, 308, 330, 340, 342, 364, 368, 380, 460, 476, 496]

theorem Q_pp : ∀ q ∈ Q, IsPrimPractical q := by
  intro q hq
  simp only [Q, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [pp0, pp1, pp2, pp3, pp4, pp5, pp6, pp7, pp8, pp9, pp10, pp11, pp12, pp13, pp14, pp15, pp16, pp17, pp18, pp19, pp20, pp21, pp22, pp23, pp24, pp25, pp26, pp27, pp28, pp29, pp30]

def good (n : ℕ) : Bool :=
  Q.any (fun q => decide (q < 2 * n - 1) && decide (2 ≤ 2 * n - 1 - q) && nd (2 * n - 1 - q) 2 150)

def allGood (lo : ℕ) : ℕ → Bool
  | 0 => true
  | c + 1 => good (lo + c) && allGood lo c

theorem allGood_spec (lo : ℕ) : ∀ c, allGood lo c = true → ∀ n, lo ≤ n → n < lo + c → good n = true := by
  intro c
  induction c with
  | zero => intro _ n h1 h2; omega
  | succ c ih =>
    intro h n h1 h2
    rw [allGood, Bool.and_eq_true] at h
    rcases Nat.lt_or_ge n (lo + c) with hlt | hge
    · exact ih h.2 n h1 hlt
    · have hn : n = lo + c := by omega
      subst hn
      exact h.1

theorem chunk0 : allGood 2 1000 = true := by decide +kernel
theorem chunk1 : allGood 1002 1000 = true := by decide +kernel
theorem chunk2 : allGood 2002 1000 = true := by decide +kernel
theorem chunk3 : allGood 3002 1000 = true := by decide +kernel
theorem chunk4 : allGood 4002 1000 = true := by decide +kernel
theorem chunk5 : allGood 5002 1000 = true := by decide +kernel
theorem chunk6 : allGood 6002 1000 = true := by decide +kernel
theorem chunk7 : allGood 7002 1000 = true := by decide +kernel
theorem chunk8 : allGood 8002 1000 = true := by decide +kernel
theorem chunk9 : allGood 9002 1000 = true := by decide +kernel

theorem good_all (n : ℕ) (h1 : 2 ≤ n) (h2 : n ≤ 10000) : good n = true := by
  by_cases c0 : n < 1002
  · exact allGood_spec 2 1000 chunk0 n (by omega) (by omega)
  by_cases c1 : n < 2002
  · exact allGood_spec 1002 1000 chunk1 n (by omega) (by omega)
  by_cases c2 : n < 3002
  · exact allGood_spec 2002 1000 chunk2 n (by omega) (by omega)
  by_cases c3 : n < 4002
  · exact allGood_spec 3002 1000 chunk3 n (by omega) (by omega)
  by_cases c4 : n < 5002
  · exact allGood_spec 4002 1000 chunk4 n (by omega) (by omega)
  by_cases c5 : n < 6002
  · exact allGood_spec 5002 1000 chunk5 n (by omega) (by omega)
  by_cases c6 : n < 7002
  · exact allGood_spec 6002 1000 chunk6 n (by omega) (by omega)
  by_cases c7 : n < 8002
  · exact allGood_spec 7002 1000 chunk7 n (by omega) (by omega)
  by_cases c8 : n < 9002
  · exact allGood_spec 8002 1000 chunk8 n (by omega) (by omega)
  exact allGood_spec 9002 1000 chunk9 n (by omega) (by omega)

end OMA.A374030H1

theorem OMA.solution : OMA.R_oeis_a374030_R1.H1 := by
  unfold OMA.R_oeis_a374030_R1.H1
  intro n hn2 hn
  have hg := OMA.A374030H1.good_all n hn2 hn
  unfold OMA.A374030H1.good at hg
  rw [List.any_eq_true] at hg
  obtain ⟨q, hqQ, hq⟩ := hg
  rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hq
  obtain ⟨⟨hlt, h2⟩, hnd⟩ := hq
  have hp := OMA.A374030H1.prime_of_check _ h2 hnd
  unfold OMA.S_oeis_a374030.a
  apply Finset.card_pos.mpr
  exact ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, OMA.A374030H1.Q_pp q hqQ, hp⟩⟩

