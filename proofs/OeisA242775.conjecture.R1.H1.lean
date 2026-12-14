import OMAReductions.R_OeisA242775_conjecture_R1

/-- `a n > 0` from the index of the prime `q` (a kernel prime count) and a prime concatenation. -/
theorem OMA.A242775.key (n q k : ℕ) (hq : q.Prime := by norm_num)
    (h : Nat.count Nat.Prime q = n - 1 := by decide +kernel)
    (hp : (OeisA242775.concatThrees k q).Prime := by norm_num [OeisA242775.concatThrees])
    (hk : 0 < k := by decide) (hn : n ≠ 0 := by decide) : 0 < OeisA242775.a n := by
  unfold OeisA242775.a
  rw [if_neg hn, ← h, Nat.nth_count hq]
  exact (Nat.sInf_mem
    (⟨k, hk, hp⟩ : {k | 0 < k ∧ (OeisA242775.concatThrees k q).Prime}.Nonempty)).1

open OMA.A242775

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_OeisA242775_conjecture_R1.H1 := by
  intro n _ _
  interval_cases n
  exacts [key 4 7 1,
    key 5 11 1,
    key 6 13 1,
    key 7 17 1,
    key 8 19 2,
    key 9 23 2,
    key 10 29 2,
    key 11 31 1,
    key 12 37 1,
    key 13 41 4,
    key 14 43 2,
    key 15 47 1,
    key 16 53 1,
    key 17 59 1,
    key 18 61 2,
    key 19 67 1,
    key 20 71 2,
    key 21 73 1,
    key 22 79 1,
    key 23 83 1,
    key 24 89 1,
    key 25 97 1,
    key 26 101 3,
    key 27 103 3,
    key 28 107 2,
    key 29 109 1,
    key 30 113 2]

