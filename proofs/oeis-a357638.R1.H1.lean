import OMAReductions.R_oeis_a357638_R1
import Mathlib.Tactic

-- Step oeis-a357638.R1.H1: hypothesis H1 of reduction oeis-a357638.R1
-- Credit: @sdphadke
-- H1 := (∀ (j n : ℕ), (n<j ∨ 3*j<n) → T n j=0)

open Finset OMA.S_oeis_a357638

namespace OMA.A357638H1

lemma rowLen_antitone {n : ℕ} (p : n.Partition) : Antitone (rowLen p) := by
  intro i k hik
  unfold rowLen
  rw [Multiset.countP_eq_card_filter, Multiset.countP_eq_card_filter]
  apply Multiset.card_le_card
  apply Multiset.monotone_filter_right
  intro x hx
  exact lt_of_le_of_lt hik hx

lemma sum_countP (n : ℕ) (s : Multiset ℕ) (hs : ∀ a ∈ s, a ≤ n) :
    ∑ i ∈ range n, s.countP (i < ·) = s.sum := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    have ha : a ≤ n := hs a (by simp)
    have hs' : ∀ b ∈ s, b ≤ n := fun b hb => hs b (Multiset.mem_cons_of_mem hb)
    have hif : ∑ i ∈ range n, (if i < a then 1 else 0) = a := by
      rw [Finset.sum_boole]
      have : (range n).filter (· < a) = range a := by
        ext x
        simp only [mem_filter, mem_range]
        constructor
        · rintro ⟨-, h⟩; exact h
        · intro h; exact ⟨lt_of_lt_of_le h ha, h⟩
      rw [this, Finset.card_range, Nat.cast_id]
    calc ∑ i ∈ range n, (a ::ₘ s).countP (i < ·)
        = ∑ i ∈ range n, (s.countP (i < ·) + (if i < a then 1 else 0)) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Multiset.countP_cons]
      _ = s.sum + a := by rw [Finset.sum_add_distrib, ih hs', hif]
      _ = (a ::ₘ s).sum := by rw [Multiset.sum_cons, add_comm]

lemma sum_rowLen {n : ℕ} (p : n.Partition) :
    ∑ i ∈ range n, (rowLen p i : ℤ) = n := by
  have h : ∑ i ∈ range n, rowLen p i = n := by
    unfold rowLen
    rw [sum_countP n p.parts]
    · exact p.parts_sum
    · intro a ha
      exact Nat.Partition.le_of_mem_parts ha
  exact_mod_cast h

/-- The coefficient sequence `4, -2, -2, 4, 4, -2, -2, 4, ...` (that is,
`3 * sign + 1` for the skew signs `+, -, -, +`) has nonnegative partial
sums against any antitone sequence. -/
lemma block_nonneg (a : ℕ → ℕ) (ha : Antitone a) (m : ℕ) :
    0 ≤ ∑ i ∈ range m, (if positive i then (4 : ℤ) else -2) * (a i : ℤ) := by
  -- values of `positive` on residues
  have hpos : ∀ k : ℕ, positive (4 * k) = true ∧ positive (4 * k + 1) = false ∧
      positive (4 * k + 2) = false ∧ positive (4 * k + 3) = true := by
    intro k
    unfold positive
    have e0 : (4 * k) % 4 = 0 := by omega
    have e1 : (4 * k + 1) % 4 = 1 := by omega
    have e2 : (4 * k + 2) % 4 = 2 := by omega
    have e3 : (4 * k + 3) % 4 = 3 := by omega
    simp [e0, e1, e2, e3]
  set S : ℕ → ℤ := fun m => ∑ i ∈ range m, (if positive i then (4 : ℤ) else -2) * (a i : ℤ)
    with hS
  have hstep : ∀ m : ℕ, S (m + 1) = S m +
      (if positive m then (4 : ℤ) else -2) * (a m : ℤ) := by
    intro m
    rw [hS]
    simp only []
    rw [Finset.sum_range_succ]
  have hcast : ∀ {x y : ℕ}, x ≤ y → (a y : ℤ) ≤ (a x : ℤ) := by
    intro x y hxy
    exact_mod_cast ha hxy
  have key : ∀ k : ℕ, 0 ≤ S (4 * k) ∧ 0 ≤ S (4 * k + 1) ∧
      0 ≤ S (4 * k + 2) ∧ 0 ≤ S (4 * k + 3) := by
    intro k
    induction k with
    | zero =>
      have h0 : S 0 = 0 := by simp [hS]
      have h1 : S 1 = 4 * (a 0 : ℤ) := by
        have := hstep 0
        rw [h0] at this
        simpa [positive] using this
      have h2 : S 2 = 4 * (a 0 : ℤ) - 2 * (a 1 : ℤ) := by
        have := hstep 1
        rw [h1] at this
        have hp : positive 1 = false := by decide
        rw [hp] at this
        simp at this
        linarith [this]
      have h3 : S 3 = 4 * (a 0 : ℤ) - 2 * (a 1 : ℤ) - 2 * (a 2 : ℤ) := by
        have := hstep 2
        rw [h2] at this
        have hp : positive 2 = false := by decide
        rw [hp] at this
        simp at this
        linarith [this]
      refine ⟨?_, ?_, ?_, ?_⟩
      · show 0 ≤ S 0; rw [h0]
      · show 0 ≤ S 1; rw [h1]; positivity
      · show 0 ≤ S 2; rw [h2]
        have := hcast (show 0 ≤ 1 by omega)
        linarith
      · show 0 ≤ S 3; rw [h3]
        have h01 := hcast (show 0 ≤ 1 by omega)
        have h02 := hcast (show 0 ≤ 2 by omega)
        linarith
    | succ k ih =>
      obtain ⟨ih0, ih1, ih2, ih3⟩ := ih
      -- abbreviations for the four new indices
      have e4 : 4 * (k + 1) = 4 * k + 3 + 1 := by ring
      have e5 : 4 * (k + 1) + 1 = 4 * k + 3 + 1 + 1 := by ring
      have e6 : 4 * (k + 1) + 2 = 4 * k + 3 + 1 + 1 + 1 := by ring
      have e7 : 4 * (k + 1) + 3 = 4 * k + 3 + 1 + 1 + 1 + 1 := by ring
      have hp3 := (hpos k).2.2.2
      have hp4 := (hpos (k + 1)).1
      have hp5 := (hpos (k + 1)).2.1
      have hp6 := (hpos (k + 1)).2.2.1
      -- S (4k+4), S (4k+5), S (4k+6), S (4k+7) in terms of S (4k+3)
      have s4 : S (4 * (k + 1)) = S (4 * k + 3) + 4 * (a (4 * k + 3) : ℤ) := by
        rw [e4, hstep, hp3]
        simp
      have s5 : S (4 * (k + 1) + 1) = S (4 * (k + 1)) + 4 * (a (4 * (k + 1)) : ℤ) := by
        have h := hstep (4 * (k + 1))
        rw [hp4] at h
        simp at h
        linarith [h]
      have s6 : S (4 * (k + 1) + 2) =
          S (4 * (k + 1) + 1) - 2 * (a (4 * (k + 1) + 1) : ℤ) := by
        have h := hstep (4 * (k + 1) + 1)
        rw [hp5] at h
        simp at h
        linarith [h]
      have s7 : S (4 * (k + 1) + 3) =
          S (4 * (k + 1) + 2) - 2 * (a (4 * (k + 1) + 2) : ℤ) := by
        have h := hstep (4 * (k + 1) + 2)
        rw [hp6] at h
        simp at h
        linarith [h]
      have g1 : (a (4 * (k + 1) + 1) : ℤ) ≤ (a (4 * (k + 1)) : ℤ) :=
        hcast (by omega)
      have g2 : (a (4 * (k + 1) + 2) : ℤ) ≤ (a (4 * (k + 1)) : ℤ) :=
        hcast (by omega)
      have ha0 : (0 : ℤ) ≤ (a (4 * k + 3) : ℤ) := by positivity
      have ha1 : (0 : ℤ) ≤ (a (4 * (k + 1)) : ℤ) := by positivity
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [s4]; linarith
      · rw [s5, s4]; linarith
      · rw [s6, s5, s4]; linarith
      · rw [s7, s6, s5, s4]; linarith
  obtain ⟨k, r, hr, hm⟩ : ∃ k r, r < 4 ∧ m = 4 * k + r :=
    ⟨m / 4, m % 4, Nat.mod_lt _ (by norm_num), by omega⟩
  obtain ⟨h0, h1, h2, h3⟩ := key k
  interval_cases r
  · rw [hm]; show 0 ≤ S (4 * k + 0); simpa using h0
  · rw [hm]; show 0 ≤ S (4 * k + 1); exact h1
  · rw [hm]; show 0 ≤ S (4 * k + 2); exact h2
  · rw [hm]; show 0 ≤ S (4 * k + 3); exact h3

lemma skew_le {n : ℕ} (p : n.Partition) : skew p ≤ n := by
  have h : (n : ℤ) - skew p =
      ∑ i ∈ range n, (if positive i then (0 : ℤ) else 2) * (rowLen p i : ℤ) := by
    rw [← sum_rowLen p]
    unfold skew
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> ring
  have hnonneg : 0 ≤ ∑ i ∈ range n, (if positive i then (0 : ℤ) else 2) * (rowLen p i : ℤ) := by
    apply Finset.sum_nonneg
    intro i _
    by_cases hi : positive i <;> simp [hi]
  linarith

lemma neg_le_skew {n : ℕ} (p : n.Partition) : 0 ≤ 3 * skew p + n := by
  have h : 3 * skew p + (n : ℤ) =
      ∑ i ∈ range n, (if positive i then (4 : ℤ) else -2) * (rowLen p i : ℤ) := by
    rw [← sum_rowLen p]
    unfold skew
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : positive i <;> simp [hi] <;> ring
  rw [h]
  exact block_nonneg (rowLen p) (rowLen_antitone p) n

theorem h1_proof : ∀ (j n : ℕ), (n < j ∨ 3 * j < n) → T n j = 0 := by
  intro j n hj
  unfold T
  rw [Nat.card_eq_zero]
  left
  constructor
  rintro ⟨p, hp⟩
  have hle := skew_le p
  have hge := neg_le_skew p
  rcases hj with hj | hj <;> omega

end OMA.A357638H1

theorem OMA.solution : OMA.R_oeis_a357638_R1.H1 :=
  OMA.A357638H1.h1_proof
