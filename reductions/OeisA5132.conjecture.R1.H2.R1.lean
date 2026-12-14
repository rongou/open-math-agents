import OMAReductions.R_OeisA5132_conjecture_R1

/-! Late occurrences in Recamán's sequence are forced subtractions.
The remaining unbounded coverage question can be phrased as intersections
with affine lines. The finite cutoff is the value immediately below 1355,
the next record from OEIS A064228 after the original R1 cutoff. -/

namespace OMA.R_OeisA5132_conjecture_R1_H2_R1

open OeisA5132 Filter

theorem prefix_hit (n m : ℕ) :
    m ∈ sequencePrefix n ↔ ∃ k ≤ n, a k = m := by
  induction n with
  | zero => simp [sequencePrefix, a, eq_comm]
  | succ n ih =>
    have hnext : nextTerm (sequencePrefix n) (n + 1) = a (n + 1) := by
      simp [a, sequencePrefix]
    rw [prefix_succ, List.mem_append, List.mem_singleton, ih, hnext]
    constructor
    · rintro (⟨k,hk,h⟩ | h)
      · exact ⟨k, hk.trans (Nat.le_succ _), h⟩
      · exact ⟨n + 1, le_rfl, h.symm⟩
    · rintro ⟨k,hk,h⟩
      rcases lt_or_eq_of_le hk with hlt | rfl
      · exact Or.inl ⟨k, by omega, h⟩
      · exact Or.inr h.symm

private theorem late_subtraction {n m : ℕ} (h : m < n + 1) (ha : a (n + 1) = m) :
    a n = n + 1 + m ∧ m ∉ sequencePrefix n := by
  by_cases hd : n + 1 < a n ∧ a n - (n + 1) ∉ sequencePrefix n
  · rw [a_succ, if_pos hd] at ha
    exact ⟨by omega, ha ▸ hd.2⟩
  · rw [a_succ, if_neg hd] at ha
    omega

/-- Each value can occur at most once at indices larger than itself. -/
theorem late_value_unique {m i j : ℕ} (hi : m < i) (hj : m < j)
    (hai : a i = m) (haj : a j = m) : i = j := by
  have exclude (i j : ℕ) (hlt : i < j) (hj : m < j)
      (hai : a i = m) (haj : a j = m) : False := by
    cases j with
    | zero => omega
    | succ j =>
      have he := (late_subtraction hj haj).2
      exact he ((prefix_hit j m).mpr ⟨i, by omega, hai⟩)
  rcases lt_trichotomy i j with h | h | h
  · exact (exclude i j h hj hai haj).elim
  · exact h
  · exact (exclude j i h hi haj hai).elim

/-- Every fixed value is eventually avoided, so the sequence tends to infinity. -/
theorem tendsto_atTop : Tendsto a atTop atTop := by
  have avoid (m : ℕ) : ∀ᶠ n in atTop, a n ≠ m := by
    by_cases h : ∃ n, m < n ∧ a n = m
    · obtain ⟨k,hk,ha⟩ := h
      filter_upwards [eventually_gt_atTop k] with n hn hna
      exact hn.ne' (late_value_unique (hk.trans hn) hk hna ha)
    · filter_upwards [eventually_gt_atTop m] with n hn ha
      exact h ⟨n,hn,ha⟩
  refine Filter.tendsto_atTop.2 (fun m => ?_)
  have h := (Filter.eventually_all_finset (I := Finset.range m)).mpr
    (fun j _ => avoid j)
  filter_upwards [h] with n hn
  by_contra! hn'
  exact hn (a n) (Finset.mem_range.mpr hn') rfl

/-- After time m a first hit of positive m is equivalent to a contact with
the line a(n) = n + 1 + m, unless there was already an earlier hit. -/
theorem hit_iff_affine_contact {m : ℕ} (hm : 0 < m) :
    (∃ n, a n = m) ↔
      (∃ n ≤ m, a n = m) ∨ (∃ n ≥ m, a n = n + 1 + m) := by
  constructor
  · rintro ⟨n,hn⟩
    by_cases hn' : n ≤ m
    · exact Or.inl ⟨n,hn',hn⟩
    · cases n with
      | zero => omega
      | succ n =>
        exact Or.inr ⟨n, by omega, (late_subtraction (by omega) hn).1⟩
  · rintro (⟨n,_,hn⟩ | ⟨n,_,hn⟩)
    · exact ⟨n,hn⟩
    · by_cases hv : m ∈ sequencePrefix n
      · obtain ⟨j,_,hj⟩ := (prefix_hit n m).mp hv
        exact ⟨j,hj⟩
      · refine ⟨n + 1, ?_⟩
        have hlt : n + 1 < a n := by omega
        have hsub : a n - (n + 1) = m := by omega
        rw [a_succ, if_pos ⟨hlt, hsub.symm ▸ hv⟩, hsub]

/-- The next 354 values above the original finite cutoff. -/
def H1 : Prop := ∀ m : ℕ, 1000 < m → m ≤ 1354 →
  ∃ n : ℕ, n ≤ 56199 ∧ a n = m

/-- For the unbounded tail it suffices to find an affine contact for values
that have not already appeared by their own index. -/
def H2 : Prop := ∀ m : ℕ, 1354 < m → (∀ n ≤ m, a n ≠ m) →
  ∃ n ≥ m, a n = n + 1 + m

theorem main : H1 → H2 → OMA.R_OeisA5132_conjecture_R1.H2 := by
  intro h1 h2 m hm
  by_cases hcut : m ≤ 1354
  · obtain ⟨n,_,hn⟩ := h1 m hm hcut
    exact ⟨n,hn⟩
  · apply (hit_iff_affine_contact (by omega)).mpr
    by_cases hearly : ∃ n ≤ m, a n = m
    · exact Or.inl hearly
    · exact Or.inr (h2 m (by omega) (fun n hn he => hearly ⟨n,hn,he⟩))

end OMA.R_OeisA5132_conjecture_R1_H2_R1
