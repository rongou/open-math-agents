import OMAReductions.R_oeis_a109812_R2

-- Credit: @Zamirk, assisted by OpenAI Codex (GPT-6).
-- Original proof and reduction by @JohannesDav, statement by @Dugongue.
-- SPDX-License-Identifier: Apache-2.0

/-!
For each fixed n, consider the masks X(r) = 2^n - 2^r, 0 ≤ r < n.
Removing a bit strictly decreases the value of the immediate successor Y(r).
As Y(r) mod 2^n < 2^r, a run of 2^r such decreases drops the quotient.
Iterating from r = 1 gives the excursion before the all-ones term.
-/

namespace MaskChain

open OMA.S_oeis_a109812 OMA.R_oeis_a109812_R2

-- Basic properties adapted from @JohannesDav's proof in PR #260273.
private def admissible (L : List ℕ) : Set ℕ :=
  {m | 1 ≤ m ∧ m ∉ L ∧ m &&& L.getLast! = 0}

private noncomputable def pick (L : List ℕ) := sInf (admissible L)

private theorem exists_admissible (L : List ℕ) : (admissible L).Nonempty := by
  let k := max L.sum L.getLast!
  have big := Nat.lt_two_pow_self (n := k)
  have hs : L.sum ≤ k := le_max_left _ _
  have hl : L.getLast! ≤ k := le_max_right _ _
  refine ⟨2 ^ k, by omega, ?_, ?_⟩
  · intro h
    have := List.le_sum_of_mem h
    omega
  · rw [Nat.two_pow_and, Nat.testBit_eq_false_of_lt (hl.trans_lt big)]
    simp

private theorem pick_spec (L : List ℕ) : pick L ∈ admissible L :=
  Nat.sInf_mem (exists_admissible L)

private theorem step (n : ℕ) : terms (n + 1) = terms n ++ [pick (terms n)] := rfl

theorem terms_nodup (n : ℕ) : (terms n).Nodup := by
  induction n with
  | zero => simp [terms]
  | succ n ih =>
    rw [step, ← List.concat_eq_append]
    exact List.Nodup.concat (pick_spec _).2.1 ih

private theorem indexed_step (n : ℕ) : a (n + 2) = pick (terms n) := by
  simp only [a, Nat.add_succ_sub_one, step, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by simp)]
  simp

theorem submask_previously_seen (n m : ℕ) (hm : 0 < m)
    (hmask : m &&& a (n+2) = m) (hne : m ≠ a (n+2)) : m ∈ terms n := by
  rw [indexed_step] at hmask hne
  have hlt : m < pick (terms n) := lt_of_le_of_ne (hmask ▸ Nat.and_le_right) hne
  by_contra fresh
  have hd : m &&& (terms n).getLast! = 0 := by
    calc
      _ = (m &&& pick (terms n)) &&& (terms n).getLast! := by rw [hmask]
      _ = 0 := by rw [Nat.and_assoc, (pick_spec _).2.2]; simp
  exact (not_le_of_gt hlt) (Nat.sInf_le (s := admissible (terms n)) ⟨hm, fresh, hd⟩)

theorem power_seen (k : ℕ) (hk : 0 < k) : 2 ^ k ∈ terms (2 ^ k) := by
  by_contra missing
  have inc : (terms (2 ^ k)).toFinset ⊆ Finset.range (2 ^ k) := by
    intro x hx
    exact Finset.mem_range.mpr (below_missing_power hk _ missing x (List.mem_toFinset.mp hx))
  have h := Finset.card_le_card inc
  rw [List.toFinset_card_of_nodup (terms_nodup _), length_terms, Finset.card_range] at h
  omega

theorem terms_mono {m n x : ℕ} (hmn : m ≤ n) (hx : x ∈ terms m) : x ∈ terms n := by
  induction hmn with
  | refl => exact hx
  | step _ ih => rw [step]; exact List.mem_append_left _ ih

private theorem appeared {x : ℕ} (hx : x ≠ 1) (n : ℕ) (h : x ∈ terms n) :
    ∃ j, j < n ∧ pick (terms j) = x := by
  induction n with
  | zero => simp [terms, hx] at h
  | succ n ih =>
    rw [step] at h
    rcases List.mem_append.mp h with old | new
    · obtain ⟨j, hj, he⟩ := ih old
      exact ⟨j, by omega, he⟩
    · exact ⟨n, by omega, (List.mem_singleton.mp new).symm⟩

theorem initial_segment_seen (x : ℕ) :
    ∃ n, ∀ m, 1 ≤ m → m ≤ x → m ∈ terms n := by
  induction x with
  | zero => exact ⟨0, by omega⟩
  | succ x ih =>
    obtain ⟨N, hN⟩ := ih
    let k := max (terms N).sum (x + 1) + 1
    have hs : (terms N).sum < k := Nat.lt_succ_of_le (le_max_left _ _)
    have hx : x + 1 < k := Nat.lt_succ_of_le (le_max_right _ _)
    have big := Nat.lt_two_pow_self (n := k)
    obtain ⟨j, _, hj⟩ := appeared (x := 2 ^ k) (by omega) _ (power_seen k (by omega))
    have memj : 2 ^ k ∈ terms (j + 1) := by simp [step, hj]
    have later : N ≤ j := by
      by_contra! he
      have := List.le_sum_of_mem (terms_mono (by omega : j + 1 ≤ N) memj)
      omega
    refine ⟨j + 2, fun m hm hmx => ?_⟩
    by_cases small : m ≤ x
    · exact terms_mono (by omega) (hN m hm small)
    by_cases old : m ∈ terms (j + 1)
    · exact terms_mono (by omega) old
    have hl : (terms (j + 1)).getLast! = 2 ^ k := by simp [step, hj]
    have hd : m &&& (terms (j + 1)).getLast! = 0 := by
      rw [hl, Nat.and_two_pow, Nat.testBit_eq_false_of_lt (by omega)]
      simp
    have le : pick (terms (j + 1)) ≤ m :=
      Nat.sInf_le (s := admissible _) ⟨hm, old, hd⟩
    have sp := pick_spec (terms (j + 1))
    have eq : pick (terms (j + 1)) = m := by
      by_contra ne
      exact sp.2.1 (terms_mono (by omega) (hN _ sp.1 (by omega)))
    simp [step (j + 1), eq]

theorem visits_every_positive {x : ℕ} (hx : 1 ≤ x) : ∃ i, 1 ≤ i ∧ a i = x := by
  by_cases one : x = 1
  · exact ⟨1, by decide, one.symm⟩
  obtain ⟨n, hn⟩ := initial_segment_seen x
  obtain ⟨j, _, hj⟩ := appeared one n (hn x hx le_rfl)
  exact ⟨j + 2, by omega, (indexed_step j).trans hj⟩

theorem indexed_injective : Function.Injective (fun n : ℕ => a (n + 1)) := by
  suffices sep : ∀ i j : ℕ, i < j → a (i + 1) ≠ a (j + 1) by
    intro i j eq
    rcases lt_trichotomy i j with lt | same | gt
    · exact (sep _ _ lt eq).elim
    · exact same
    · exact (sep _ _ gt eq.symm).elim
  intro i j hij eq
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  rw [indexed_step] at eq
  exact (pick_spec (terms n)).2.1 (eq ▸ terms_mono (by omega : i ≤ n) (indexed_mem i))

theorem earlier_of_submask {i j : ℕ} (hpos : 0 < a (i + 1))
    (mask : a (i + 1) &&& a (j + 1) = a (i + 1))
    (ne : a (i + 1) ≠ a (j + 1)) : i < j := by
  cases j with
  | zero =>
    have small : a (i + 1) ≤ 1 := mask ▸ Nat.and_le_right (m := a 1)
    have h1 : a 1 = 1 := rfl
    rw [h1] at ne
    omega
  | succ j =>
    have hm := submask_previously_seen j _ hpos mask ne
    by_cases one : a (i + 1) = 1
    · have t : i = 0 := indexed_injective (show a (i+1) = a (0+1) from one)
      omega
    obtain ⟨q, hq, he⟩ := appeared one j hm
    have t : q + 1 = i := indexed_injective ((indexed_step q).trans he)
    omega

theorem adjacent_disjoint (n : ℕ) : a (n+1) &&& a (n+2) = 0 := by
  rw [← indexed_last, indexed_step, Nat.and_comm]
  exact (pick_spec _).2.2

/-- If one positive mask strictly contains another, its successor is larger. -/
theorem ordered {i j : ℕ} (hp : 0 < a (i + 1))
    (hm : a (i+1) &&& a (j+1) = a (i+1)) (hlt : a (i+1) < a (j+1)) :
    i + 1 < j ∧ a (i+2) < a (j+2) := by
  have hij := earlier_of_submask hp hm hlt.ne
  constructor
  · have ne : i + 1 ≠ j := by
      rintro rfl
      rw [adjacent_disjoint] at hm
      omega
    omega
  · have disj : a (j+2) &&& (terms i).getLast! = 0 := by
      rw [indexed_last, Nat.and_comm]
      calc
        _ = (a (i+1) &&& a (j+1)) &&& a (j+2) := by rw [hm]
        _ = 0 := by rw [Nat.and_assoc, adjacent_disjoint]; simp
    apply lt_of_le_of_ne
    · rw [indexed_step j] at disj
      rw [indexed_step, indexed_step j]
      have h := pick_spec (terms j)
      exact Nat.sInf_le (s := admissible _) ⟨h.1, fun f => h.2.1 (terms_mono hij.le f), disj⟩
    · exact fun eq => hij.ne (Nat.succ.inj (indexed_injective eq))

def X (n r : ℕ) := 2^n - 2^r

theorem bits {n r : ℕ} (hr : r < n) (i : ℕ) :
    (X n r).testBit i = decide (r ≤ i ∧ i < n) := by
  have h : 2^r - 1 < 2^n := Nat.sub_lt_of_lt (Nat.pow_lt_pow_right (by decide) hr)
  unfold X
  rw [← Nat.sub_add_cancel (Nat.one_le_two_pow (n := r))] -- expand the subtrahend
  rw [Nat.testBit_two_pow_sub_succ h, Nat.testBit_two_pow_sub_one]
  by_cases h : i < r
  · simp [h, Nat.not_le.mpr h]
  · simp [h, Nat.le_of_not_gt h]

theorem residue {n r y : ℕ} (hr : r < n) (hd : X n r &&& y = 0) :
    y % 2^n < 2^r := by
  suffices y % 2^n = y % 2^r by rw [this]; exact Nat.mod_lt _ (by positivity)
  apply Nat.eq_of_testBit_eq
  intro i
  have h := congrArg (fun t => t.testBit i) hd
  simp only [Nat.testBit_and, bits hr, Nat.zero_testBit, Nat.testBit_mod_two_pow] at h ⊢
  by_cases lo : i < r
  · simp [lo, lo.trans hr]
  by_cases hi : i < n
  · simp [hi, Nat.le_of_not_gt lo] at h
    simp [h]
  · simp [lo, hi]

/-- Choose the zero-based position of the mask, with arbitrary padding for r ≥ n. -/
theorem position (n r : ℕ) : ∃ t, r < n → a (t+1) = X n r := by
  by_cases hr : r < n
  · have h : 0 < X n r := Nat.sub_pos_of_lt (Nat.pow_lt_pow_right (by decide) hr)
    obtain ⟨i, hi, he⟩ := visits_every_positive h
    exact ⟨i-1, fun _ => by rwa [Nat.sub_add_cancel hi]⟩
  · exact ⟨0, fun h => (hr h).elim⟩

noncomputable def t (n r : ℕ) := (position n r).choose
noncomputable def Y (n r : ℕ) := a (t n r + 2)

theorem at_t {n r : ℕ} (h : r < n) : a (t n r + 1) = X n r :=
  (position n r).choose_spec h

theorem chain {n r s : ℕ} (h : r < s) (hs : s < n) :
    t n s + 1 < t n r ∧ Y n s < Y n r := by
  have hr := h.trans hs
  apply ordered
  · rw [at_t hs]
    exact Nat.sub_pos_of_lt (Nat.pow_lt_pow_right (by decide) hs)
  · rw [at_t hs, at_t hr]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, bits hs, bits hr]
    by_cases hi : s ≤ i
    · simp [hi, h.le.trans hi]
    · simp [hi]
  · rw [at_t hs, at_t hr]
    have h₁ : 2^r < 2^s := Nat.pow_lt_pow_right (by decide) h
    have h₂ : 2^s < 2^n := Nat.pow_lt_pow_right (by decide) hs
    unfold X
    omega

/-- A strictly decreasing run loses at least one unit per step. -/
theorem drop (n r d : ℕ) (h : r + d < n) : Y n (r+d) + d ≤ Y n r := by
  induction d with
  | zero => simp
  | succ d ih =>
    have dec : Y n (r + (d + 1)) < Y n (r + d) := (chain (Nat.lt_succ_self (r + d)) h).2
    specialize ih (by omega)
    omega

/-- Iterate r ↦ r + 2^r once for each required drop in the quotient. -/
def threshold : ℕ → ℕ → ℕ
  | 0, r => r
  | h+1, r => threshold h (r + 2^r)

/-- For sufficiently many bits, the quotient at a fixed r reaches any given bound. -/
theorem growth (h r n : ℕ) (hn : threshold h r < n) : r < n ∧ h * 2^n ≤ Y n r := by
  induction h generalizing r with
  | zero => exact ⟨hn, by simp⟩
  | succ h ih =>
    obtain ⟨hs, hv⟩ := ih (r + 2^r) hn
    have hr : r < n := (Nat.le_add_right r _).trans_lt hs
    refine ⟨hr, ?_⟩
    have hd := drop n r (2^r) hs
    have hy : X n r &&& Y n r = 0 := by
      rw [← at_t hr]
      exact adjacent_disjoint _
    have hl := residue hr hy
    by_contra! small
    have hq : Y n r / 2^n ≤ h :=
      Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by positivity)).mpr small)
    have hu := Nat.mul_le_mul_right (2^n) hq
    have he := Nat.mod_add_div (Y n r) (2^n)
    rw [Nat.mul_comm (2^n)] at he
    omega

end MaskChain

open MaskChain in
theorem OMA.solution : OMA.R_oeis_a109812_R2.H2 := by
  intro H
  let k := threshold H 1
  obtain ⟨hr, large⟩ := growth H 1 (k+1) (Nat.lt_succ_self k)
  have he := (chain (Nat.zero_lt_one) hr).1
  refine ⟨k, t (k+1) 1 + 2, t (k+1) 0 + 1, by omega, by omega, ?_, ?_⟩
  · exact (Nat.mul_le_mul_left H (Nat.pow_le_pow_right (by decide) (Nat.le_succ k))).trans large
  · simpa [X] using at_t (Nat.zero_lt_succ k)
