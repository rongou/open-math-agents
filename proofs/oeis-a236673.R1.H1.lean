import OMAReductions.R_oeis_a236673_R1
import Mathlib

namespace A236673Pan

/-! Digit scans for `3 ^ k`: `low f n` lists the last (at most `f`) decimal digits of `n`;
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


theorem pB_107 : ∀ k, k < 500 → scanB 150 (3 ^ (k + 107)) 0 = true := by
  decide +kernel

theorem pB_607 : ∀ k, k < 500 → scanB 150 (3 ^ (k + 607)) 0 = true := by
  decide +kernel

theorem pB_1107 : ∀ k, k < 500 → scanB 150 (3 ^ (k + 1107)) 0 = true := by
  decide +kernel

theorem pB_1607 : ∀ k, k < 500 → scanB 150 (3 ^ (k + 1607)) 0 = true := by
  decide +kernel

theorem pB_2107 : ∀ k, k < 500 → scanB 150 (3 ^ (k + 2107)) 0 = true := by
  decide +kernel

theorem pB_2607 : ∀ k, k < 500 → scanB 150 (3 ^ (k + 2607)) 0 = true := by
  decide +kernel

theorem pB_3107 : ∀ k, k < 500 → scanB 150 (3 ^ (k + 3107)) 0 = true := by
  decide +kernel

theorem pB_3607 : ∀ k, k < 500 → scanB 150 (3 ^ (k + 3607)) 0 = true := by
  decide +kernel

theorem pB_4107 : ∀ k, k < 500 → scanB 150 (3 ^ (k + 4107)) 0 = true := by
  decide +kernel

theorem pB_4607 : ∀ k, k < 500 → scanB 150 (3 ^ (k + 4607)) 0 = true := by
  decide +kernel

theorem pB_5107 : ∀ k, k < 500 → scanB 150 (3 ^ (k + 5107)) 0 = true := by
  decide +kernel

theorem pB_5607 : ∀ k, k < 500 → scanB 150 (3 ^ (k + 5607)) 0 = true := by
  decide +kernel

theorem pB_6107 : ∀ k, k < 500 → scanB 150 (3 ^ (k + 6107)) 0 = true := by
  decide +kernel

theorem pB_6607 : ∀ k, k < 500 → scanB 150 (3 ^ (k + 6607)) 0 = true := by
  decide +kernel

theorem pB_7107 : ∀ k, k < 500 → scanB 150 (3 ^ (k + 7107)) 0 = true := by
  decide +kernel

theorem pB_7607 : ∀ k, k < 500 → scanB 150 (3 ^ (k + 7607)) 0 = true := by
  decide +kernel

theorem pB_8107 : ∀ k, k < 500 → scanB 150 (3 ^ (k + 8107)) 0 = true := by
  decide +kernel

theorem pB_8607 : ∀ k, k < 500 → scanB 150 (3 ^ (k + 8607)) 0 = true := by
  decide +kernel

theorem pB_9107 : ∀ k, k < 500 → scanB 150 (3 ^ (k + 9107)) 0 = true := by
  decide +kernel

theorem pB_9607 : ∀ k, k < 394 → scanB 150 (3 ^ (k + 9607)) 0 = true := by
  decide +kernel

theorem cover : ∀ k, 107 ≤ k → k ≤ 10000 → scanB 150 (3 ^ k) 0 = true := by
  intro k h1 h2
  by_cases hc107 : k < 607
  · have h := pB_107 (k - 107) (by omega)
    rw [show k - 107 + 107 = k by omega] at h
    exact h
  by_cases hc607 : k < 1107
  · have h := pB_607 (k - 607) (by omega)
    rw [show k - 607 + 607 = k by omega] at h
    exact h
  by_cases hc1107 : k < 1607
  · have h := pB_1107 (k - 1107) (by omega)
    rw [show k - 1107 + 1107 = k by omega] at h
    exact h
  by_cases hc1607 : k < 2107
  · have h := pB_1607 (k - 1607) (by omega)
    rw [show k - 1607 + 1607 = k by omega] at h
    exact h
  by_cases hc2107 : k < 2607
  · have h := pB_2107 (k - 2107) (by omega)
    rw [show k - 2107 + 2107 = k by omega] at h
    exact h
  by_cases hc2607 : k < 3107
  · have h := pB_2607 (k - 2607) (by omega)
    rw [show k - 2607 + 2607 = k by omega] at h
    exact h
  by_cases hc3107 : k < 3607
  · have h := pB_3107 (k - 3107) (by omega)
    rw [show k - 3107 + 3107 = k by omega] at h
    exact h
  by_cases hc3607 : k < 4107
  · have h := pB_3607 (k - 3607) (by omega)
    rw [show k - 3607 + 3607 = k by omega] at h
    exact h
  by_cases hc4107 : k < 4607
  · have h := pB_4107 (k - 4107) (by omega)
    rw [show k - 4107 + 4107 = k by omega] at h
    exact h
  by_cases hc4607 : k < 5107
  · have h := pB_4607 (k - 4607) (by omega)
    rw [show k - 4607 + 4607 = k by omega] at h
    exact h
  by_cases hc5107 : k < 5607
  · have h := pB_5107 (k - 5107) (by omega)
    rw [show k - 5107 + 5107 = k by omega] at h
    exact h
  by_cases hc5607 : k < 6107
  · have h := pB_5607 (k - 5607) (by omega)
    rw [show k - 5607 + 5607 = k by omega] at h
    exact h
  by_cases hc6107 : k < 6607
  · have h := pB_6107 (k - 6107) (by omega)
    rw [show k - 6107 + 6107 = k by omega] at h
    exact h
  by_cases hc6607 : k < 7107
  · have h := pB_6607 (k - 6607) (by omega)
    rw [show k - 6607 + 6607 = k by omega] at h
    exact h
  by_cases hc7107 : k < 7607
  · have h := pB_7107 (k - 7107) (by omega)
    rw [show k - 7107 + 7107 = k by omega] at h
    exact h
  by_cases hc7607 : k < 8107
  · have h := pB_7607 (k - 7607) (by omega)
    rw [show k - 7607 + 7607 = k by omega] at h
    exact h
  by_cases hc8107 : k < 8607
  · have h := pB_8107 (k - 8107) (by omega)
    rw [show k - 8107 + 8107 = k by omega] at h
    exact h
  by_cases hc8607 : k < 9107
  · have h := pB_8607 (k - 8607) (by omega)
    rw [show k - 8607 + 8607 = k by omega] at h
    exact h
  by_cases hc9107 : k < 9607
  · have h := pB_9107 (k - 9107) (by omega)
    rw [show k - 9107 + 9107 = k by omega] at h
    exact h
  have h := pB_9607 (k - 9607) (by omega)
  rw [show k - 9607 + 9607 = k by omega] at h
  exact h

theorem small_lt : ∀ k, k < 107 → 3 ^ k < 10 ^ 60 := by
  decide +kernel

theorem count_small :
    ((List.range 107).filter (fun k => allD (low 60 (3 ^ k)))).length = 43 := by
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

theorem pan_of_scan (k : ℕ) (h : scanB 150 (3 ^ k) 0 = true) :
    OMA.S_oeis_a236673.IsPandigitalPow3 k := by
  intro d hd
  rcases scanB_sound 150 _ 0 h d hd with h1 | h1
  · simp at h1
  · exact low_sub 150 _ d h1

theorem pan_iff_small (k : ℕ) (hk : k < 107) :
    OMA.S_oeis_a236673.IsPandigitalPow3 k ↔ allD (low 60 (3 ^ k)) = true := by
  rw [allD_iff, low_eq 60 _ (small_lt k hk)]
  try exact Iff.rfl

theorem count_eq :
    @Nat.count OMA.S_oeis_a236673.IsPandigitalPow3
      (Classical.decPred OMA.S_oeis_a236673.IsPandigitalPow3) 107 = 43 := by
  rw [Nat.count_eq_card_filter_range]
  have h2 : ((Finset.range 107).filter (fun k => allD (low 60 (3 ^ k)) = true)).card = 43 := by
    decide +kernel
  convert h2 using 2
  ext k
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨h1, h3⟩
    exact ⟨h1, (pan_iff_small k h1).1 h3⟩
  · rintro ⟨h1, h3⟩
    exact ⟨h1, (pan_iff_small k h1).2 h3⟩

end A236673Pan

theorem OMA.solution : OMA.R_oeis_a236673_R1.H1 := by
  unfold OMA.R_oeis_a236673_R1.H1
  exact ⟨A236673Pan.count_eq,
    fun k hk1 hk2 => A236673Pan.pan_of_scan k (A236673Pan.cover k hk1 hk2)⟩
