import OMAReductions.R_oeis_a339106_R1
import Mathlib
import Mathlib.Order.Interval.Finset.Nat

-- T(n, k) counts sigma(v) once for each copy of v = n - k + 1 in two triangles:
-- A340061 repeats v exactly p(n - v) times, and the A176206 columns equal to v
-- are one block of the cumulative partition counts, also of length p(n - v).
-- Credit: @Deldor14

open OMA.S_oeis_a339106

lemma sum_const_list (l : List ℕ) (v : ℕ) (h : ∀ x ∈ l, x = v) :
    (l.map sigma).sum = l.length * sigma v := by
  induction l with
  | nil => simp
  | cons x t ih =>
    have hx : x = v := h x (by simp)
    have ht : ∀ y ∈ t, y = v := fun y hy => h y (by simp [hy])
    simp [hx, ih ht, List.map_cons, List.sum_cons, List.length_cons]
    rw [Nat.succ_mul]
    exact Nat.add_comm _ _

lemma sumDiv_eq_count (row : List ℕ) (v : ℕ) :
    sumDivisorsOfValue row v = row.count v * sigma v := by
  unfold sumDivisorsOfValue
  have hcount : (row.filter (· == v)).length = row.count v := by
    simp [List.count_eq_length_filter]
  rw [← hcount]
  apply sum_const_list
  intro x hx
  have := (List.mem_filter.mp hx).2
  simpa using this

lemma count_340 (n v : ℕ) (hv : 1 ≤ v) (hvn : v ≤ n) :
    (a340061Row n).count v = p (n - v) := by
  unfold a340061Row
  rw [List.count_flatMap]
  simp [Function.comp_def, List.count_replicate]
  have hnodup : (List.range' 1 n).Nodup := List.nodup_range'
  rw [← List.sum_toFinset (fun m => if m = v then p (n - m) else 0) hnodup]
  have hfin : (List.range' 1 n).toFinset = Finset.Icc 1 n := by
    ext m
    simp only [List.mem_toFinset, List.mem_range', Finset.mem_Icc]
    constructor
    · rintro ⟨i, hi, rfl⟩
      omega
    · rintro ⟨h1, h2⟩
      refine ⟨m - 1, by omega, by omega⟩
  rw [hfin]
  rw [Finset.sum_eq_single v]
  · simp [hvn]
  · intro m hm hne
    simp [hne]
  · intro hnot
    exact (hnot (Finset.mem_Icc.mpr ⟨hv, hvn⟩)).elim

lemma a000070_succ (t : ℕ) : a000070 (t + 1) = a000070 t + p (t + 1) := by
  simp [a000070, Finset.sum_range_succ]

lemma a000070_mono {a b : ℕ} (h : a ≤ b) : a000070 a ≤ a000070 b := by
  unfold a000070
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.add_le_add_right h 1)) ?_
  intro i _ _
  exact Nat.zero_le _

lemma p_zero : p 0 = 1 := by
  rw [p, Fintype.card_eq_one_iff]
  refine ⟨⟨0, by simp, by simp⟩, ?_⟩
  intro P
  apply Nat.Partition.ext
  apply Multiset.eq_zero_of_forall_notMem
  intro i hi
  have hpos := P.parts_pos hi
  have hle := Nat.Partition.le_of_mem_parts hi
  omega

lemma a000070_zero : a000070 0 = 1 := by
  simp [a000070, p_zero]

lemma a000070_pred (t : ℕ) (ht : 0 < t) : a000070 t = a000070 (t - 1) + p t := by
  cases t with
  | zero => omega
  | succ t =>
    simpa [Nat.add_comm, Nat.succ_eq_add_one] using a000070_succ t

lemma bin_card (t : ℕ) :
    (Finset.Ioc (if t = 0 then 0 else a000070 (t - 1)) (a000070 t)).card = p t := by
  by_cases ht : t = 0
  · subst ht
    simp [a000070_zero, p_zero, Nat.card_Ioc]
  · rw [if_neg ht]
    have hstep := a000070_pred t (by omega)
    rw [Nat.card_Ioc, hstep, Nat.add_sub_cancel_left]

noncomputable def entry (n c : ℕ) : ℕ :=
  ((Finset.Icc 1 n).filter (fun r => c ≤ a000070 (r - 1))).card

lemma count_map_eq (l : List ℕ) (f : ℕ → ℕ) (v : ℕ) :
    (l.map f).count v = (l.filter (fun c => f c == v)).length := by
  induction l with
  | nil => simp
  | cons c t ih =>
    by_cases h : f c = v
    · simp [List.count_cons, ih, h]
    · simp [List.count_cons, ih, h]

lemma entry_of_start (n c : ℕ) (hn : 1 ≤ n) (hrow : c ≤ a000070 (n - 1)) :
    entry n c = n - Nat.find (⟨n - 1, hrow⟩ : ∃ m, c ≤ a000070 m) := by
  classical
  let m0 := Nat.find (⟨n - 1, hrow⟩ : ∃ m, c ≤ a000070 m)
  have hm0 : c ≤ a000070 m0 := Nat.find_spec (⟨n - 1, hrow⟩ : ∃ m, c ≤ a000070 m)
  have hmin : ∀ m, m < m0 → ¬ c ≤ a000070 m := by
    intro m hm
    exact Nat.find_min (⟨n - 1, hrow⟩ : ∃ m, c ≤ a000070 m) hm
  have hm0n : m0 ≤ n - 1 := Nat.find_min' (⟨n - 1, hrow⟩ : ∃ m, c ≤ a000070 m) hrow
  have hset : (Finset.Icc 1 n).filter (fun r => c ≤ a000070 (r - 1)) =
      Finset.Icc (m0 + 1) n := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hr1, hrn⟩, hc⟩
      have hge : m0 ≤ r - 1 := by
        by_contra hlt
        exact hmin (r - 1) (by omega) hc
      omega
    · rintro ⟨hrl, hrn⟩
      refine ⟨⟨by omega, hrn⟩, ?_⟩
      have hle : m0 ≤ r - 1 := by omega
      exact hm0.trans (a000070_mono hle)
  unfold entry
  rw [hset, Nat.card_Icc]
  omega

lemma count_176 (n v : ℕ) (hn : 1 ≤ n) (hv : 1 ≤ v) (hvn : v ≤ n) :
    (a176206Row n).count v = p (n - v) := by
  classical
  unfold a176206Row
  change ((List.range' 1 (a000070 (n - 1))).map (entry n)).count v = p (n - v)
  rw [count_map_eq]
  let t := n - v
  have ht : t ≤ n - 1 := by dsimp [t]; omega
  have hrow : a000070 t ≤ a000070 (n - 1) := a000070_mono ht
  have hfilter : (List.range' 1 (a000070 (n - 1))).filter
      (fun c => entry n c == v) =
      (List.range' 1 (a000070 (n - 1))).filter
        (fun c => (t = 0 ∨ a000070 (t - 1) < c) ∧ c ≤ a000070 t) := by
    apply List.filter_congr
    intro c hc
    have hc' : 1 ≤ c ∧ c ≤ a000070 (n - 1) := by
      rw [List.mem_range'] at hc
      rcases hc with ⟨i, hi, rfl⟩
      omega
    have hentry := entry_of_start n c hn hc'.2
    let m0 := Nat.find (⟨n - 1, hc'.2⟩ : ∃ m, c ≤ a000070 m)
    have hiff : entry n c = v ↔ m0 = t := by
      rw [hentry]
      dsimp [m0, t]
      omega
    have hbin : m0 = t ↔ (t = 0 ∨ a000070 (t - 1) < c) ∧ c ≤ a000070 t := by
      constructor
      · intro hm
        refine ⟨?_, ?_⟩
        · by_cases h0 : t = 0
          · exact Or.inl h0
          · right
            have hlt : ¬ c ≤ a000070 (t - 1) := by
              have hltm : t - 1 < m0 := by
                rw [hm]
                omega
              exact Nat.find_min (⟨n - 1, hc'.2⟩ : ∃ m, c ≤ a000070 m) hltm
            omega
        · rw [← hm]
          exact Nat.find_spec (⟨n - 1, hc'.2⟩ : ∃ m, c ≤ a000070 m)
      · rintro ⟨hprev, hle⟩
        apply le_antisymm
        · by_contra hgt
          have hbad : ¬ c ≤ a000070 t := Nat.find_min (⟨n - 1, hc'.2⟩ : ∃ m, c ≤ a000070 m) (by omega)
          exact hbad hle
        · by_contra hlt
          rcases hprev with h0 | hprev
          · have hm0 : m0 = 0 := by omega
            exact hlt (by omega)
          · have : c ≤ a000070 (t - 1) := by
              have hm : m0 ≤ t - 1 := by omega
              exact (Nat.find_spec (⟨n - 1, hc'.2⟩ : ∃ m, c ≤ a000070 m)).trans
                (a000070_mono hm)
            omega
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
    exact hiff.trans hbin
  rw [hfilter]
  have hrows : (List.range' 1 (a000070 (n - 1))).toFinset = Finset.Icc 1 (a000070 (n - 1)) := by
    ext c
    simp only [List.mem_toFinset, List.mem_range', Finset.mem_Icc]
    constructor
    · rintro ⟨i, hi, rfl⟩
      omega
    · rintro ⟨h1, h2⟩
      refine ⟨c - 1, by omega, by omega⟩
  have hnodup : ((List.range' 1 (a000070 (n - 1))).filter
      (fun c => decide ((t = 0 ∨ a000070 (t - 1) < c) ∧ c ≤ a000070 t))).Nodup :=
    (List.nodup_range').filter _
  have hcard : ((List.range' 1 (a000070 (n - 1))).filter
      (fun c => decide ((t = 0 ∨ a000070 (t - 1) < c) ∧ c ≤ a000070 t))).length =
      (Finset.Ioc (if t = 0 then 0 else a000070 (t - 1)) (a000070 t)).card := by
    rw [← List.toFinset_card_of_nodup hnodup]
    congr 1
    ext c
    rw [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, Finset.mem_Ioc]
    constructor
    · rintro ⟨hcrow, hbin, hle⟩
      have hcI : c ∈ Finset.Icc 1 (a000070 (n - 1)) := by
        rw [← hrows, List.mem_toFinset]
        exact hcrow
      refine ⟨?_, hle⟩
      by_cases h0 : t = 0
      · simp only [h0]
        exact (Finset.mem_Icc.mp hcI).1
      · simp only [h0]
        exact hbin.resolve_left h0
    · rintro ⟨hlt, hle⟩
      have hcI : 1 ≤ c ∧ c ≤ a000070 (n - 1) := by
        by_cases h0 : t = 0
        · simp [h0] at hlt
          exact ⟨by omega, hle.trans hrow⟩
        · simp [h0] at hlt
          exact ⟨by omega, hle.trans hrow⟩
      refine ⟨?_, ?_, hle⟩
      · rw [← List.mem_toFinset, hrows, Finset.mem_Icc]
        exact hcI
      · by_cases h0 : t = 0
        · exact Or.inl h0
        · exact Or.inr (by simp [h0] at hlt; exact hlt)
  rw [hcard]
  simpa [t] using bin_card t

theorem OMA.solution : OMA.R_oeis_a339106_R1.H1 := by
  intro n k hn hk hkn
  let v := n - k + 1
  have hv : 1 ≤ v := by omega
  have hvn : v ≤ n := by omega
  have hshift : n - v = k - 1 := by omega
  have h176 := count_176 n v hn hv hvn
  have h340 := count_340 n v hv hvn
  constructor
  · rw [sumDiv_eq_count (a176206Row n) v, h176, hshift]
    simp [T, v, Nat.mul_comm]
  · rw [sumDiv_eq_count (a340061Row n) v, h340, hshift]
    simp [T, v, Nat.mul_comm]
