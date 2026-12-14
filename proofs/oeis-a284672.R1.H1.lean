import OMAReductions.R_oeis_a284672_R1
import Mathlib

namespace A284672Pan

/-! Digit scans for `7 ^ k`: `low f n` lists the last (at most `f`) decimal digits of `n`;
`scanB` collects them into a bit mask and stops once all ten digits were seen. -/

def low : Nat → Nat → List Nat
  | 0, _ => []
  | f + 1, n => if n = 0 then [] else n % 10 :: low f (n / 10)

def allD (l : List Nat) : Bool := (List.range 10).all (fun d => decide (d ∈ l))

theorem allD_iff (l : List Nat) : allD l = true ↔ ∀ d, d < 10 → d ∈ l := by
  simp only [allD, List.all_eq_true, List.mem_range, decide_eq_true_eq]

def scanB : Nat → Nat → Nat → Bool
  | 0, _, mask => mask == 1023
  | f + 1, n, mask => mask == 1023 || ((n != 0) && scanB f (n / 10) (mask ||| 2 ^ (n % 10)))

theorem full : ∀ d, d < 10 → Nat.testBit 1023 d = true := by decide

theorem scanB_sound : ∀ (f n mask : Nat), scanB f n mask = true →
    ∀ d, d < 10 → mask.testBit d = true ∨ d ∈ low f n := by
  intro f
  induction f with
  | zero =>
    intro n mask h d hd
    simp only [scanB, beq_iff_eq] at h
    subst h
    exact Or.inl (full d hd)
  | succ f ih =>
    intro n mask h d hd
    simp only [scanB, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    rcases h with h | ⟨hn, hs⟩
    · subst h
      exact Or.inl (full d hd)
    · simp only [low, hn, if_false]
      rcases ih (n / 10) _ hs d hd with h1 | h1
      · rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow] at h1
        rcases h1 with h1 | h1
        · exact Or.inl h1
        · exact Or.inr (List.mem_cons.mpr (Or.inl (of_decide_eq_true h1).symm))
      · exact Or.inr (List.mem_cons.mpr (Or.inr h1))


theorem pB_62 : ∀ k, k < 500 → scanB 150 (7 ^ (k + 62)) 0 = true := by
  decide +kernel

theorem pB_562 : ∀ k, k < 500 → scanB 150 (7 ^ (k + 562)) 0 = true := by
  decide +kernel

theorem pB_1062 : ∀ k, k < 500 → scanB 150 (7 ^ (k + 1062)) 0 = true := by
  decide +kernel

theorem pB_1562 : ∀ k, k < 500 → scanB 150 (7 ^ (k + 1562)) 0 = true := by
  decide +kernel

theorem pB_2062 : ∀ k, k < 500 → scanB 150 (7 ^ (k + 2062)) 0 = true := by
  decide +kernel

theorem pB_2562 : ∀ k, k < 500 → scanB 150 (7 ^ (k + 2562)) 0 = true := by
  decide +kernel

theorem pB_3062 : ∀ k, k < 500 → scanB 150 (7 ^ (k + 3062)) 0 = true := by
  decide +kernel

theorem pB_3562 : ∀ k, k < 500 → scanB 150 (7 ^ (k + 3562)) 0 = true := by
  decide +kernel

theorem pB_4062 : ∀ k, k < 500 → scanB 150 (7 ^ (k + 4062)) 0 = true := by
  decide +kernel

theorem pB_4562 : ∀ k, k < 500 → scanB 150 (7 ^ (k + 4562)) 0 = true := by
  decide +kernel

theorem pB_5062 : ∀ k, k < 500 → scanB 150 (7 ^ (k + 5062)) 0 = true := by
  decide +kernel

theorem pB_5562 : ∀ k, k < 500 → scanB 150 (7 ^ (k + 5562)) 0 = true := by
  decide +kernel

theorem pB_6062 : ∀ k, k < 500 → scanB 150 (7 ^ (k + 6062)) 0 = true := by
  decide +kernel

theorem pB_6562 : ∀ k, k < 500 → scanB 150 (7 ^ (k + 6562)) 0 = true := by
  decide +kernel

theorem pB_7062 : ∀ k, k < 500 → scanB 150 (7 ^ (k + 7062)) 0 = true := by
  decide +kernel

theorem pB_7562 : ∀ k, k < 500 → scanB 150 (7 ^ (k + 7562)) 0 = true := by
  decide +kernel

theorem pB_8062 : ∀ k, k < 500 → scanB 150 (7 ^ (k + 8062)) 0 = true := by
  decide +kernel

theorem pB_8562 : ∀ k, k < 500 → scanB 150 (7 ^ (k + 8562)) 0 = true := by
  decide +kernel

theorem pB_9062 : ∀ k, k < 500 → scanB 150 (7 ^ (k + 9062)) 0 = true := by
  decide +kernel

theorem pB_9562 : ∀ k, k < 439 → scanB 150 (7 ^ (k + 9562)) 0 = true := by
  decide +kernel

theorem cover : ∀ k, 62 ≤ k → k ≤ 10000 → scanB 150 (7 ^ k) 0 = true := by
  intro k h1 h2
  by_cases hc62 : k < 562
  · have h := pB_62 (k - 62) (by omega)
    rw [show k - 62 + 62 = k by omega] at h
    exact h
  by_cases hc562 : k < 1062
  · have h := pB_562 (k - 562) (by omega)
    rw [show k - 562 + 562 = k by omega] at h
    exact h
  by_cases hc1062 : k < 1562
  · have h := pB_1062 (k - 1062) (by omega)
    rw [show k - 1062 + 1062 = k by omega] at h
    exact h
  by_cases hc1562 : k < 2062
  · have h := pB_1562 (k - 1562) (by omega)
    rw [show k - 1562 + 1562 = k by omega] at h
    exact h
  by_cases hc2062 : k < 2562
  · have h := pB_2062 (k - 2062) (by omega)
    rw [show k - 2062 + 2062 = k by omega] at h
    exact h
  by_cases hc2562 : k < 3062
  · have h := pB_2562 (k - 2562) (by omega)
    rw [show k - 2562 + 2562 = k by omega] at h
    exact h
  by_cases hc3062 : k < 3562
  · have h := pB_3062 (k - 3062) (by omega)
    rw [show k - 3062 + 3062 = k by omega] at h
    exact h
  by_cases hc3562 : k < 4062
  · have h := pB_3562 (k - 3562) (by omega)
    rw [show k - 3562 + 3562 = k by omega] at h
    exact h
  by_cases hc4062 : k < 4562
  · have h := pB_4062 (k - 4062) (by omega)
    rw [show k - 4062 + 4062 = k by omega] at h
    exact h
  by_cases hc4562 : k < 5062
  · have h := pB_4562 (k - 4562) (by omega)
    rw [show k - 4562 + 4562 = k by omega] at h
    exact h
  by_cases hc5062 : k < 5562
  · have h := pB_5062 (k - 5062) (by omega)
    rw [show k - 5062 + 5062 = k by omega] at h
    exact h
  by_cases hc5562 : k < 6062
  · have h := pB_5562 (k - 5562) (by omega)
    rw [show k - 5562 + 5562 = k by omega] at h
    exact h
  by_cases hc6062 : k < 6562
  · have h := pB_6062 (k - 6062) (by omega)
    rw [show k - 6062 + 6062 = k by omega] at h
    exact h
  by_cases hc6562 : k < 7062
  · have h := pB_6562 (k - 6562) (by omega)
    rw [show k - 6562 + 6562 = k by omega] at h
    exact h
  by_cases hc7062 : k < 7562
  · have h := pB_7062 (k - 7062) (by omega)
    rw [show k - 7062 + 7062 = k by omega] at h
    exact h
  by_cases hc7562 : k < 8062
  · have h := pB_7562 (k - 7562) (by omega)
    rw [show k - 7562 + 7562 = k by omega] at h
    exact h
  by_cases hc8062 : k < 8562
  · have h := pB_8062 (k - 8062) (by omega)
    rw [show k - 8062 + 8062 = k by omega] at h
    exact h
  by_cases hc8562 : k < 9062
  · have h := pB_8562 (k - 8562) (by omega)
    rw [show k - 8562 + 8562 = k by omega] at h
    exact h
  by_cases hc9062 : k < 9562
  · have h := pB_9062 (k - 9062) (by omega)
    rw [show k - 9062 + 9062 = k by omega] at h
    exact h
  have h := pB_9562 (k - 9562) (by omega)
  rw [show k - 9562 + 9562 = k by omega] at h
  exact h

theorem partA : ∀ k, k < 62 → (7 ^ k < 10 ^ 60 ∧ (allD (low 60 (7 ^ k)) = true ↔
    k ∈ [18, 27, 34, 36, 37, 38, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56,
        57, 58, 59, 60])) := by
  decide +kernel

theorem low_sub : ∀ (f n d : ℕ), d ∈ low f n → d ∈ Nat.digits 10 n
  | 0, n, d, h => by simp [low] at h
  | f + 1, n, d, h => by
    by_cases hn : n = 0
    · simp [low, hn] at h
    · simp only [low, hn, if_false] at h
      rw [Nat.digits_def' (by norm_num) (Nat.pos_of_ne_zero hn)]
      rcases List.mem_cons.mp h with h1 | h1
      · exact List.mem_cons.mpr (Or.inl h1)
      · exact List.mem_cons.mpr (Or.inr (low_sub f (n / 10) d h1))

theorem low_eq : ∀ (f n : ℕ), n < 10 ^ f → low f n = Nat.digits 10 n
  | 0, n, h => by
    rw [pow_zero] at h
    have hn : n = 0 := by omega
    subst hn
    simp [low]
  | f + 1, n, h => by
    by_cases hn : n = 0
    · subst hn
      simp [low]
    · simp only [low, hn, if_false]
      rw [Nat.digits_def' (by norm_num) (Nat.pos_of_ne_zero hn), low_eq f (n / 10) ?_]
      rw [pow_succ] at h
      omega

theorem pan_of_scan (k : ℕ) (h : scanB 150 (7 ^ k) 0 = true) :
    OMA.S_oeis_a284672.Pan k := by
  intro d hd
  rcases scanB_sound 150 _ 0 h d hd with h1 | h1
  · simp at h1
  · exact low_sub 150 _ d h1

theorem partA' (k : ℕ) (hk : k < 62) : (OMA.S_oeis_a284672.Pan k ↔
    k ∈ [18, 27, 34, 36, 37, 38, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56,
        57, 58, 59, 60]) := by
  obtain ⟨hlt, hiff⟩ := partA k hk
  rw [← hiff, allD_iff, low_eq 60 _ hlt]
  try exact Iff.rfl

end A284672Pan

theorem OMA.solution : OMA.R_oeis_a284672_R1.H1 := by
  unfold OMA.R_oeis_a284672_R1.H1
  exact ⟨fun k hk => A284672Pan.partA' k hk,
    fun k hk1 hk2 => A284672Pan.pan_of_scan k (A284672Pan.cover k hk1 hk2)⟩
