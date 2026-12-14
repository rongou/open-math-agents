import OMAStatements.S_oeis_a304363

/- Jon E. Schoenfield's A304363, first formal proof in PR #59552.
Induct backwards from any visit to 1. A step toward the starting value
from a live state above 1 must still be above 1 at the next time. -/

open OMA.S_oeis_a304363 Function

private lemma advance (k t : ℕ) : trajectory k (t+1) = stoppedStep (trajectory k t) :=
  iterate_succ_apply' _ _ _

private lemma stopped_hit {m k : ℕ} (h : (collatzStep^[m]) k = 1) :
    (stoppedStep^[m]) k = 1 := by
  induction m generalizing k with
  | zero => exact h
  | succ m ih =>
    by_cases hk : k = 1
    · subst k
      exact iterate_fixed (f := stoppedStep) rfl _
    · rw [iterate_succ_apply] at h ⊢
      simpa only [stoppedStep, if_neg hk] using ih h

private lemma no_return {k m : ℕ} (hk : 1 < k) (hit : (stoppedStep^[m]) k = 1) :
    ∀ t, 0 < t → trajectory k t ≠ k := by
  rintro (_ | t) ht h
  · omega
  · have hp : IsPeriodicPt stoppedStep (t+1) k := h
    have he := (hp.mul_const m).eq
    rw [Nat.succ_mul, iterate_add_apply, hit, iterate_fixed (f := stoppedStep) (x := 1) rfl] at he
    omega

private lemma direction {k x : ℕ} (hk : 2 < k) (hx : 1 < x) (diff : x ≠ k) :
    let y := stoppedStep x
    (((x < k ∧ x < y) ∨ (k < x ∧ y < x)) ∧ 1 < y) ∨
      ((Odd x ∧ k < x ∧ x < y) ∨ (Even x ∧ x < k ∧ y < x)) := by
  dsimp only
  rw [stoppedStep, if_neg (by omega), collatzStep]
  rcases Nat.even_or_odd x with he | ho
  · rw [if_pos he]
    obtain ⟨d, hd⟩ := he
    by_cases h : k < x
    · exact Or.inl ⟨Or.inr ⟨h, by omega⟩, by omega⟩
    · exact Or.inr (Or.inr ⟨⟨d, hd⟩, by omega, by omega⟩)
  · rw [if_neg (Nat.not_even_iff_odd.mpr ho)]
    by_cases h : x < k
    · exact Or.inl ⟨Or.inl ⟨h, by omega⟩, by omega⟩
    · exact Or.inr (Or.inl ⟨ho, by omega, by omega⟩)

private lemma first_away {k : ℕ} (hk : 2 < k)
    (nr : ∀ s, 0 < s → trajectory k s ≠ k)
    (m s : ℕ) (hs : 0 < s) (alive : 1 < trajectory k s)
    (hit : trajectory k (s+m) = 1) :
    ∃ t, s ≤ t ∧ t < s+m ∧
      (∀ j, s ≤ j → j < t → directedToward k j) ∧ directedAway k t := by
  induction m generalizing s with
  | zero => simp at hit; omega
  | succ m ih =>
    have hd : (directedToward k s ∧ 1 < trajectory k (s+1)) ∨ directedAway k s := by
      simpa only [directedToward, directedAway, advance] using direction hk alive (nr s hs)
    rcases hd with ⟨h, next⟩ | ha
    · obtain ⟨t, ht, hm, hj, ha⟩ := ih (s+1) (by omega) next (by simpa only [Nat.succ_add, Nat.add_succ] using hit)
      exact ⟨t, by omega, by omega, fun j hj₀ hj₁ => by
        rcases eq_or_lt_of_le hj₀ with rfl | hlt
        · exact h
        · exact hj j hlt hj₁, ha⟩
    · exact ⟨s, le_rfl, by omega, by omega, ha⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a304363.main := by
  intro hc
  have hit (k : ℕ) (hk : 0 < k) : ∃ m, (stoppedStep^[m]) k = 1 := by
    obtain ⟨m, hm⟩ := hc k hk
    exact ⟨m, stopped_hit hm⟩
  have nr (k : ℕ) (hk : 1 < k) := no_return hk (hit k (by omega)).choose_spec
  refine ⟨nr, ?_, ?_, by decide⟩
  · intro k he hk
    obtain ⟨m, hm⟩ := hit k (by omega)
    have h₁ : 1 < trajectory k 1 := by
      change 1 < stoppedStep k
      simp [stoppedStep, collatzStep, he, show k ≠ 1 by omega]
      obtain ⟨d, hd⟩ := he
      omega
    have hlast : trajectory k (1+m) = 1 := by
      rw [Nat.add_comm, advance]
      change stoppedStep ((stoppedStep^[m]) k) = 1
      rw [hm]; rfl
    obtain ⟨t, ht, _, hj, ha⟩ := first_away hk (nr k (by omega)) m 1 (by decide) h₁ hlast
    exact ⟨t, ht, hj, ha⟩
  · constructor
    · exact ⟨by decide, by decide, by omega⟩
    · intro j hj
      obtain ⟨hp, ⟨d, hd⟩, _⟩ := hj
      omega
