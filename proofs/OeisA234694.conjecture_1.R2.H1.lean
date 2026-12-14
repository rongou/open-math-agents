import OMAReductions.R_OeisA234694_conjecture_1_R2

namespace OMA.A234694c1

/-- Trial division by all `d < B`; correct for `n < B * B`. -/
def isPB (B n : ℕ) : Bool :=
  decide (2 ≤ n) &&
    (List.range B).all (fun d => decide (d < 2) || decide (n < d * d) || decide (n % d ≠ 0))

lemma isPB_iff {B n : ℕ} (hn : n < B * B) : isPB B n = true ↔ n.Prime := by
  rw [Nat.prime_def_le_sqrt]
  simp only [isPB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true]
  constructor
  · rintro ⟨h2, h⟩
    refine ⟨h2, fun m hm hms => ?_⟩
    have hmm : m * m ≤ n := Nat.le_sqrt.mp hms
    have hmB : m < B := by
      by_contra hc
      have : B * B ≤ m * m := Nat.mul_le_mul (by omega) (by omega)
      omega
    rcases h m hmB with (h | h) | h
    · omega
    · omega
    · exact fun hd => h (Nat.mod_eq_zero_of_dvd hd)
  · rintro ⟨h2, h⟩
    refine ⟨h2, fun d _ => ?_⟩
    by_cases hd : d < 2
    · exact Or.inl (Or.inl hd)
    by_cases hdd : n < d * d
    · exact Or.inl (Or.inr hdd)
    · exact Or.inr (fun h0 => h d (by omega) (Nat.le_sqrt.mpr (by omega))
        (Nat.dvd_of_mod_eq_zero h0))

/-- If `q 0` holds and `q j` fails for `0 < j < k`, the count over `k ≥ 1` is one. -/
lemma count_one (q : ℕ → Prop) [DecidablePred q] (k : ℕ) (hk : 0 < k) (h0 : q 0)
    (h : ∀ j, 0 < j → j < k → ¬ q j) : Nat.count q k = 1 := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [Nat.count_succ]
    rcases Nat.eq_zero_or_pos k with hk0 | hkpos
    · subst hk0
      simp [h0]
    · rw [ih hkpos (fun j hj hjk => h j hj (by omega)), if_neg (h k hkpos (by omega))]

/-- Consecutive primes have consecutive indices. -/
lemma nth_succ_of_gap {i a b : ℕ} (ha : Nat.nth Nat.Prime i = a) (hab : a < b) (hb : b.Prime)
    (hgap : ∀ m, a < m → m < b → ¬ m.Prime) : Nat.nth Nat.Prime (i + 1) = b := by
  have hap : a.Prime := ha ▸ Nat.prime_nth_prime i
  have hca : Nat.count Nat.Prime a = i := by
    rw [← ha]
    exact Nat.count_nth_of_infinite Nat.infinite_setOf_prime i
  have hcb : Nat.count Nat.Prime b = i + 1 := by
    have he : a + (b - a) = b := by omega
    rw [← he, Nat.count_add, hca,
      count_one (fun j => Nat.Prime (a + j)) (b - a) (by omega) (by simpa using hap)
        (fun j hj hjk => hgap (a + j) (by omega) (by omega))]
  have := Nat.nth_count hb
  rwa [hcb] at this

def L : List ℕ := [
    2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
    73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173,
    179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281,
    283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409,
    419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541,
    547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659,
    661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809,
    811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941,
    947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031]

def at' (i : ℕ) : ℕ := L.getD i 0

def step (i : ℕ) : Bool :=
  decide (at' i < at' (i + 1)) && isPB 34 (at' (i + 1)) &&
    (List.range (at' (i + 1) - at' i - 1)).all (fun j => !isPB 34 (at' i + 1 + j))

lemma steps_ok : ∀ i < 172, step i = true := by decide +kernel

lemma at_lt (i : ℕ) (hi : i < 173) : at' i < 34 * 34 := by
  revert i
  decide +kernel

lemma nth_at (i : ℕ) (hi : i < 173) : Nat.nth Nat.Prime i = at' i := by
  induction i with
  | zero => exact Nat.nth_prime_zero_eq_two
  | succ i ih =>
    have hs := steps_ok i (by omega)
    simp only [step, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
      Bool.not_eq_true'] at hs
    obtain ⟨⟨h1, h2⟩, h3⟩ := hs
    have hlt := at_lt (i + 1) hi
    refine nth_succ_of_gap (ih (by omega)) h1 ((isPB_iff hlt).mp h2) (fun m hm hmb hmp => ?_)
    have h4 := h3 (m - at' i - 1) (by omega)
    have h5 : at' i + 1 + (m - at' i - 1) = m := by omega
    rw [h5] at h4
    have h6 : isPB 34 m = true := (isPB_iff (by omega)).mpr hmp
    rw [h6] at h4
    exact Bool.noConfusion h4

def W : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 8, 10, 6, 10, 12, 14, 12, 6, 2, 16, 18, 20, 12, 18, 20, 4, 18, 24, 26, 28, 24, 24, 26, 28, 30, 30, 32, 34, 36, 38, 38, 40, 30, 20, 6, 34, 38, 10, 26, 42, 44, 42, 16, 48, 50, 26, 48, 54, 56, 58]

def chk (n : ℕ) : Bool :=
  let k := W.getD n 0
  let p := k + at' (n - k - 1)
  decide (0 < k) && decide (k < n) && decide (n - k - 1 < 173) && decide (p - 1 < 173) &&
    decide (p < 34 * 34) && decide (at' (p - 1) - p + 1 < 34 * 34) &&
    isPB 34 p && isPB 34 (at' (p - 1) - p + 1)

lemma chk_ok : ∀ n < 61, 9 < n → chk n = true := by decide +kernel

end OMA.A234694c1

open OMA.A234694c1 in
theorem OMA.solution : OMA.R_OeisA234694_conjecture_1_R2.H1 := by
  intro n h9 h60
  have hc := chk_ok n (by omega) h9
  simp only [chk, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨hk0, hkn⟩, hi1⟩, hi2⟩, hb1⟩, hb2⟩, hp⟩, hq⟩ := hc
  have hp' := (isPB_iff hb1).mp hp
  have hq' := (isPB_iff hb2).mp hq
  rw [← nth_at _ hi2] at hq'
  rw [← nth_at _ hi1] at hp' hq'
  unfold OeisA234694.a
  apply Finset.sum_pos' (fun _ _ => Nat.zero_le _)
  refine ⟨W.getD n 0, Finset.mem_Ico.mpr ⟨hk0, hkn⟩, ?_⟩
  simp only [hp', hq', and_self, if_true]
  exact Nat.one_pos
