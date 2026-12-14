import OMAStatements.S_oeis_a121255
import Mathlib

namespace LabA
open OMA.S_oeis_a121255

lemma count_shift (l : List (Pair × ℕ)) (k : ℕ) (t : Pair) (c : ℕ) :
    (l.map fun v => (v.1, k + v.2)).count (t, c) = if k ≤ c then l.count (t, c - k) else 0 := by
  induction l with
  | nil => simp
  | cons v l ih =>
    simp only [List.map_cons, List.count_cons, ih]
    by_cases h : k ≤ c
    · simp only [h, if_true]
      congr 1
      by_cases h2 : v = (t, c - k)
      · subst h2
        simp
        omega
      · have : ¬ ((v.1, k + v.2) = (t, c)) := by
          intro h3
          apply h2
          rcases v with ⟨a, b⟩
          simp only [Prod.mk.injEq] at h3 ⊢
          obtain ⟨h4, h5⟩ := h3
          exact ⟨h4, by omega⟩
        simp [h2, this]
    · have : ¬ ((v.1, k + v.2) = (t, c)) := by
        intro h3
        simp only [Prod.mk.injEq] at h3
        omega
      simp [h, this]

def cnt (n : ℕ) (t s : Pair) (c : ℕ) : ℤ := (((walks n s).count (t, c) : ℕ) : ℤ)

def T (f : Pair → ℕ → ℤ) (s : Pair) (c : ℕ) : ℤ :=
  ((unitSteps s).map fun u => if u.2 ≤ c then f u.1 (c - u.2) else 0).sum

lemma cnt_zero (t s : Pair) (c : ℕ) : cnt 0 t s c = if s = t ∧ c = 0 then 1 else 0 := by
  unfold cnt
  show (((List.count (t, c) [(s, 0)] : ℕ)) : ℤ) = _
  rw [List.count_singleton]
  by_cases h : s = t ∧ c = 0
  · obtain ⟨rfl, rfl⟩ := h
    simp
  · have : ¬ ((s, 0) = (t, c)) := by
      intro h2
      simp only [Prod.mk.injEq] at h2
      exact h ⟨h2.1, h2.2.symm⟩
    simp [h, this]

lemma cnt_succ_aux (n : ℕ) (t : Pair) (c : ℕ) (L : List (Pair × ℕ)) :
    (((L.flatMap fun u => (walks n u.1).map fun v => (v.1, u.2 + v.2)).count (t, c) : ℕ) : ℤ)
      = (L.map fun u => if u.2 ≤ c then cnt n t u.1 (c - u.2) else 0).sum := by
  induction L with
  | nil => simp
  | cons u L ih =>
    rw [List.flatMap_cons, List.count_append, Nat.cast_add, ih, List.map_cons, List.sum_cons,
      count_shift]
    congr 1
    unfold cnt
    split_ifs <;> simp

lemma cnt_succ (n : ℕ) (t s : Pair) (c : ℕ) : cnt (n + 1) t s c = T (cnt n t) s c := by
  unfold T
  rw [← cnt_succ_aux]
  rfl

def V4 : List Pair := [0, 3, 12, 15]

lemma steps_closed : ∀ s ∈ V4, ∀ u ∈ unitSteps s, u.1 ∈ V4 := by decide +kernel

def Vanish (f : Pair → ℕ → ℤ) : Prop := ∀ s ∈ V4, ∀ c, c < 11 → f s c = 0

def Agree (f g : Pair → ℕ → ℤ) : Prop := ∀ s ∈ V4, ∀ c, c < 11 → f s c = g s c

lemma T_congr {f g : Pair → ℕ → ℤ} (h : Agree f g) : Agree (T f) (T g) := by
  intro s hs c hc
  unfold T
  congr 1
  apply List.map_congr_left
  intro u hu
  split_ifs with hk
  · exact h u.1 (steps_closed s hs u hu) (c - u.2) (by omega)
  · rfl

lemma T_vanish {f : Pair → ℕ → ℤ} (h : Vanish f) : Vanish (T f) := by
  intro s hs c hc
  unfold T
  apply List.sum_eq_zero
  intro x hx
  rw [List.mem_map] at hx
  obtain ⟨u, hu, rfl⟩ := hx
  split_ifs with hk
  · exact h u.1 (steps_closed s hs u hu) (c - u.2) (by omega)
  · rfl

lemma T_comb (f1 f2 f3 f4 f5 : Pair → ℕ → ℤ) (s : Pair) (c : ℕ) :
    T (fun s c => f1 s c - 6 * f2 s c + 11 * f3 s c - 6 * f4 s c + f5 s c) s c
      = T f1 s c - 6 * T f2 s c + 11 * T f3 s c - 6 * T f4 s c + T f5 s c := by
  unfold T
  induction unitSteps s with
  | nil => simp
  | cons u L ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    split_ifs <;> ring

def look (H : List (List ℤ)) (s : Pair) (c : ℕ) : ℤ := (H.getD s.val []).getD c 0

def tb (Hs : List (List (List ℤ))) (i : ℕ) : List (List ℤ) := Hs.getD i []

def Cert (t : Pair) (Hs : List (List (List ℤ))) : Prop :=
  (∀ s ∈ V4, ∀ c ∈ List.range 11, (if s = t ∧ c = 0 then (1 : ℤ) else 0) = look (tb Hs 0) s c) ∧
  (∀ i ∈ List.range 6, ∀ s ∈ V4, ∀ c ∈ List.range 11,
    T (look (tb Hs i)) s c = look (tb Hs (i + 1)) s c) ∧
  (∀ s ∈ V4, ∀ c ∈ List.range 11,
    look (tb Hs 6) s c - 6 * look (tb Hs 5) s c + 11 * look (tb Hs 4) s c
      - 6 * look (tb Hs 3) s c + look (tb Hs 2) s c = 0)

def tabs0 : List (List (List ℤ)) :=
  [[[1,0,0,0,0,0,0,0,0,0,0],[],[],[0,0,0,0,0,0,0,0,0,0,0],[],[],[],[],[],[],[],[],[0,0,0,0,0,0,0,0,0,0,0],[],[],[0,0,0,0,0,0,0,0,0,0,0]],
   [[2,0,0,0,0,0,2,0,0,0,0],[],[],[0,1,0,0,0,1,0,0,0,0,0],[],[],[],[],[],[],[],[],[0,1,0,0,0,1,0,0,0,0,0],[],[],[1,0,0,0,0,0,0,0,0,0,0]],
   [[5,0,0,0,0,0,10,0,0,0,4],[],[],[0,3,0,0,0,2,0,4,0,1,0],[],[],[],[],[],[],[],[],[0,3,0,0,0,2,0,4,0,1,0],[],[],[3,0,0,0,0,0,4,0,0,0,2]],
   [[13,0,0,0,0,0,40,0,0,0,20],[],[],[0,8,0,0,0,5,0,20,0,3,0],[],[],[],[],[],[],[],[],[0,8,0,0,0,5,0,20,0,3,0],[],[],[8,0,0,0,0,0,20,0,0,0,10]],
   [[34,0,0,0,0,0,142,0,0,0,76],[],[],[0,21,0,0,0,13,0,76,0,8,0],[],[],[],[],[],[],[],[],[0,21,0,0,0,13,0,76,0,8,0],[],[],[21,0,0,0,0,0,76,0,0,0,40]],
   [[89,0,0,0,0,0,470,0,0,0,260],[],[],[0,55,0,0,0,34,0,260,0,21,0],[],[],[],[],[],[],[],[],[0,55,0,0,0,34,0,260,0,21,0],[],[],[55,0,0,0,0,0,260,0,0,0,142]],
   [[233,0,0,0,0,0,1488,0,0,0,840],[],[],[0,144,0,0,0,89,0,840,0,55,0],[],[],[],[],[],[],[],[],[0,144,0,0,0,89,0,840,0,55,0],[],[],[144,0,0,0,0,0,840,0,0,0,470]]]

def tabs3 : List (List (List ℤ)) :=
  [[[0,0,0,0,0,0,0,0,0,0,0],[],[],[1,0,0,0,0,0,0,0,0,0,0],[],[],[],[],[],[],[],[],[0,0,0,0,0,0,0,0,0,0,0],[],[],[0,0,0,0,0,0,0,0,0,0,0]],
   [[0,0,0,0,0,1,0,0,0,1,0],[],[],[0,0,0,0,0,0,1,0,1,0,0],[],[],[],[],[],[],[],[],[0,0,0,0,0,0,1,0,0,0,0],[],[],[0,0,0,0,0,1,0,0,0,0,0]],
   [[0,0,0,0,0,3,0,0,0,2,0],[],[],[0,0,0,0,0,0,2,0,0,0,2],[],[],[],[],[],[],[],[],[0,0,0,0,0,0,2,0,0,0,2],[],[],[0,0,0,0,0,2,0,0,0,1,0]],
   [[0,0,0,0,0,8,0,0,0,5,0],[],[],[0,0,0,0,0,0,5,0,0,0,6],[],[],[],[],[],[],[],[],[0,0,0,0,0,0,5,0,0,0,6],[],[],[0,0,0,0,0,5,0,0,0,3,0]],
   [[0,0,0,0,0,21,0,0,0,13,0],[],[],[0,0,0,0,0,0,13,0,0,0,16],[],[],[],[],[],[],[],[],[0,0,0,0,0,0,13,0,0,0,16],[],[],[0,0,0,0,0,13,0,0,0,8,0]],
   [[0,0,0,0,0,55,0,0,0,34,0],[],[],[0,0,0,0,0,0,34,0,0,0,42],[],[],[],[],[],[],[],[],[0,0,0,0,0,0,34,0,0,0,42],[],[],[0,0,0,0,0,34,0,0,0,21,0]],
   [[0,0,0,0,0,144,0,0,0,89,0],[],[],[0,0,0,0,0,0,89,0,0,0,110],[],[],[],[],[],[],[],[],[0,0,0,0,0,0,89,0,0,0,110],[],[],[0,0,0,0,0,89,0,0,0,55,0]]]

def tabs12 : List (List (List ℤ)) :=
  [[[0,0,0,0,0,0,0,0,0,0,0],[],[],[0,0,0,0,0,0,0,0,0,0,0],[],[],[],[],[],[],[],[],[1,0,0,0,0,0,0,0,0,0,0],[],[],[0,0,0,0,0,0,0,0,0,0,0]],
   [[0,0,0,0,0,1,0,0,0,1,0],[],[],[0,0,0,0,0,0,1,0,0,0,0],[],[],[],[],[],[],[],[],[0,0,0,0,0,0,1,0,1,0,0],[],[],[0,0,0,0,0,1,0,0,0,0,0]],
   [[0,0,0,0,0,3,0,0,0,2,0],[],[],[0,0,0,0,0,0,2,0,0,0,2],[],[],[],[],[],[],[],[],[0,0,0,0,0,0,2,0,0,0,2],[],[],[0,0,0,0,0,2,0,0,0,1,0]],
   [[0,0,0,0,0,8,0,0,0,5,0],[],[],[0,0,0,0,0,0,5,0,0,0,6],[],[],[],[],[],[],[],[],[0,0,0,0,0,0,5,0,0,0,6],[],[],[0,0,0,0,0,5,0,0,0,3,0]],
   [[0,0,0,0,0,21,0,0,0,13,0],[],[],[0,0,0,0,0,0,13,0,0,0,16],[],[],[],[],[],[],[],[],[0,0,0,0,0,0,13,0,0,0,16],[],[],[0,0,0,0,0,13,0,0,0,8,0]],
   [[0,0,0,0,0,55,0,0,0,34,0],[],[],[0,0,0,0,0,0,34,0,0,0,42],[],[],[],[],[],[],[],[],[0,0,0,0,0,0,34,0,0,0,42],[],[],[0,0,0,0,0,34,0,0,0,21,0]],
   [[0,0,0,0,0,144,0,0,0,89,0],[],[],[0,0,0,0,0,0,89,0,0,0,110],[],[],[],[],[],[],[],[],[0,0,0,0,0,0,89,0,0,0,110],[],[],[0,0,0,0,0,89,0,0,0,55,0]]]

def tabs15 : List (List (List ℤ)) :=
  [[[0,0,0,0,0,0,0,0,0,0,0],[],[],[0,0,0,0,0,0,0,0,0,0,0],[],[],[],[],[],[],[],[],[0,0,0,0,0,0,0,0,0,0,0],[],[],[1,0,0,0,0,0,0,0,0,0,0]],
   [[1,0,0,0,0,0,0,0,0,0,0],[],[],[0,1,0,0,0,0,0,0,0,0,0],[],[],[],[],[],[],[],[],[0,1,0,0,0,0,0,0,0,0,0],[],[],[1,0,0,0,0,0,0,0,0,0,0]],
   [[3,0,0,0,0,0,4,0,0,0,2],[],[],[0,2,0,0,0,1,0,2,0,1,0],[],[],[],[],[],[],[],[],[0,2,0,0,0,1,0,2,0,1,0],[],[],[2,0,0,0,0,0,2,0,0,0,0]],
   [[8,0,0,0,0,0,20,0,0,0,10],[],[],[0,5,0,0,0,3,0,10,0,2,0],[],[],[],[],[],[],[],[],[0,5,0,0,0,3,0,10,0,2,0],[],[],[5,0,0,0,0,0,10,0,0,0,4]],
   [[21,0,0,0,0,0,76,0,0,0,40],[],[],[0,13,0,0,0,8,0,40,0,5,0],[],[],[],[],[],[],[],[],[0,13,0,0,0,8,0,40,0,5,0],[],[],[13,0,0,0,0,0,40,0,0,0,20]],
   [[55,0,0,0,0,0,260,0,0,0,142],[],[],[0,34,0,0,0,21,0,142,0,13,0],[],[],[],[],[],[],[],[],[0,34,0,0,0,21,0,142,0,13,0],[],[],[34,0,0,0,0,0,142,0,0,0,76]],
   [[144,0,0,0,0,0,840,0,0,0,470],[],[],[0,89,0,0,0,55,0,470,0,34,0],[],[],[],[],[],[],[],[],[0,89,0,0,0,55,0,470,0,34,0],[],[],[89,0,0,0,0,0,470,0,0,0,260]]]


lemma cert0 : Cert 0 tabs0 := by
  unfold Cert
  decide +kernel

lemma cert3 : Cert 3 tabs3 := by
  unfold Cert
  decide +kernel

lemma cert12 : Cert 12 tabs12 := by
  unfold Cert
  decide +kernel

lemma cert15 : Cert 15 tabs15 := by
  unfold Cert
  decide +kernel

lemma agree_tables (t : Pair) (Hs : List (List (List ℤ))) (h : Cert t Hs) :
    ∀ i, i ≤ 6 → Agree (cnt i t) (look (tb Hs i)) := by
  intro i
  induction i with
  | zero =>
    intro _ s hs c hc
    rw [cnt_zero]
    exact h.1 s hs c (List.mem_range.mpr hc)
  | succ i ih =>
    intro hi s hs c hc
    have h1 := T_congr (ih (by omega)) s hs c hc
    rw [cnt_succ, h1]
    exact h.2.1 i (List.mem_range.mpr (by omega)) s hs c (List.mem_range.mpr hc)

def Y (n : ℕ) (t : Pair) : Pair → ℕ → ℤ := fun s c =>
  cnt (n + 6) t s c - 6 * cnt (n + 5) t s c + 11 * cnt (n + 4) t s c
    - 6 * cnt (n + 3) t s c + cnt (n + 2) t s c

lemma Y_succ (n : ℕ) (t s : Pair) (c : ℕ) : Y (n + 1) t s c = T (Y n t) s c := by
  unfold Y
  rw [T_comb]
  show cnt (n + 6 + 1) t s c - 6 * cnt (n + 5 + 1) t s c + 11 * cnt (n + 4 + 1) t s c
    - 6 * cnt (n + 3 + 1) t s c + cnt (n + 2 + 1) t s c = _
  simp only [cnt_succ]

lemma Y_zero (t : Pair) (Hs : List (List (List ℤ))) (h : Cert t Hs) : Vanish (Y 0 t) := by
  intro s hs c hc
  have a := agree_tables t Hs h
  show cnt 6 t s c - 6 * cnt 5 t s c + 11 * cnt 4 t s c - 6 * cnt 3 t s c + cnt 2 t s c = 0
  rw [a 6 (by omega) s hs c hc, a 5 (by omega) s hs c hc, a 4 (by omega) s hs c hc,
    a 3 (by omega) s hs c hc, a 2 (by omega) s hs c hc]
  exact h.2.2 s hs c (List.mem_range.mpr hc)

lemma Y_vanish (t : Pair) (Hs : List (List (List ℤ))) (h : Cert t Hs) : ∀ n, Vanish (Y n t) := by
  intro n
  induction n with
  | zero => exact Y_zero t Hs h
  | succ n ih =>
    intro s hs c hc
    rw [Y_succ]
    exact T_vanish ih s hs c hc

def phi (s : Pair) : ℕ := if s = 7 ∨ s = 11 ∨ s = 13 ∨ s = 14 then 1 else 0

lemma dead_step : ∀ s : Pair, s ∉ V4 → ∀ u ∈ unitSteps s,
    u.1 ∉ V4 ∧ (u.2 + phi s) % 4 = phi u.1 % 4 := by decide +kernel

lemma dead_walks : ∀ n : ℕ, ∀ s : Pair, s ∉ V4 → ∀ p ∈ walks n s,
    p.1 ∉ V4 ∧ (p.2 + phi s) % 4 = phi p.1 % 4 := by
  intro n
  induction n with
  | zero =>
    intro s hs p hp
    simp only [walks, List.mem_singleton] at hp
    subst hp
    exact ⟨hs, by simp⟩
  | succ n ih =>
    intro s hs p hp
    simp only [walks, List.mem_flatMap, List.mem_map] at hp
    obtain ⟨u, hu, v, hv, rfl⟩ := hp
    obtain ⟨h1, h2⟩ := dead_step s hs u hu
    obtain ⟨h3, h4⟩ := ih u.1 h1 v hv
    refine ⟨h3, ?_⟩
    show (u.2 + v.2 + phi s) % 4 = phi v.1 % 4
    omega

lemma dead_cnt (n : ℕ) (s : Pair) (hs : s ∉ V4) : cnt n s s 10 = 0 := by
  unfold cnt
  rw [List.count_eq_zero_of_not_mem]
  · rfl
  · intro hmem
    have h := (dead_walks n s hs _ hmem).2
    have h2 : phi s ≤ 1 := by
      unfold phi
      split_ifs <;> omega
    simp only at h
    omega

lemma circuits_eq (n : ℕ) :
    circuits n 10 = cnt n 0 0 10 + cnt n 3 3 10 + cnt n 12 12 10 + cnt n 15 15 10 := by
  have h : ∑ s ∈ ({0, 3, 12, 15} : Finset Pair), cnt n s s 10 = ∑ s : Pair, cnt n s s 10 :=
    Finset.sum_subset (Finset.subset_univ _) (fun x _ hx => dead_cnt n x (by
      intro hx2
      apply hx
      simp only [V4, List.mem_cons, List.not_mem_nil, or_false] at hx2
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact hx2))
  show ∑ s : Pair, cnt n s s 10 = _
  rw [← h, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

lemma circ_rec (n : ℕ) :
    circuits (n + 6) 10 - 6 * circuits (n + 5) 10 + 11 * circuits (n + 4) 10
      - 6 * circuits (n + 3) 10 + circuits (n + 2) 10 = 0 := by
  have h0 : Y n 0 0 10 = 0 := Y_vanish 0 tabs0 cert0 n 0 (by decide) 10 (by omega)
  have h3 : Y n 3 3 10 = 0 := Y_vanish 3 tabs3 cert3 n 3 (by decide) 10 (by omega)
  have h12 : Y n 12 12 10 = 0 := Y_vanish 12 tabs12 cert12 n 12 (by decide) 10 (by omega)
  have h15 : Y n 15 15 10 = 0 := Y_vanish 15 tabs15 cert15 n 15 (by decide) 10 (by omega)
  unfold Y at h0 h3 h12 h15
  simp only [circuits_eq]
  linarith

lemma circ_init (i : ℕ) (hi : i ≤ 6) :
    circuits i 10 = look (tb tabs0 i) 0 10 + look (tb tabs3 i) 3 10 + look (tb tabs12 i) 12 10
      + look (tb tabs15 i) 15 10 := by
  rw [circuits_eq, agree_tables 0 tabs0 cert0 i hi 0 (by decide) 10 (by omega),
    agree_tables 3 tabs3 cert3 i hi 3 (by decide) 10 (by omega),
    agree_tables 12 tabs12 cert12 i hi 12 (by decide) 10 (by omega),
    agree_tables 15 tabs15 cert15 i hi 15 (by decide) 10 (by omega)]

lemma formula_succ (k : ℕ) : formula 0 (k + 1) = 4 * ((k : ℤ) + 1) * (Nat.fib (2 * k) : ℤ) := rfl

lemma formula_diff (n : ℕ) : difference (formula 0) n = 0 := by
  cases n with
  | zero => decide +kernel
  | succ m =>
    show formula 0 (m + 4 + 1) - 6 * formula 0 (m + 3 + 1) + 11 * formula 0 (m + 2 + 1)
      - 6 * formula 0 (m + 1 + 1) + formula 0 (m + 1) = 0
    rw [formula_succ, formula_succ, formula_succ, formula_succ, formula_succ]
    have e2 : (Nat.fib (2 * m + 2) : ℤ) = Nat.fib (2 * m) + Nat.fib (2 * m + 1) := by
      rw [Nat.fib_add_two]; push_cast; ring
    have e3 : (Nat.fib (2 * m + 3) : ℤ) = Nat.fib (2 * m + 1) + Nat.fib (2 * m + 2) := by
      rw [Nat.fib_add_two]; push_cast; ring
    have e4 : (Nat.fib (2 * m + 4) : ℤ) = Nat.fib (2 * m + 2) + Nat.fib (2 * m + 3) := by
      rw [Nat.fib_add_two]; push_cast; ring
    have e5 : (Nat.fib (2 * m + 5) : ℤ) = Nat.fib (2 * m + 3) + Nat.fib (2 * m + 4) := by
      rw [Nat.fib_add_two]; push_cast; ring
    have e6 : (Nat.fib (2 * m + 6) : ℤ) = Nat.fib (2 * m + 4) + Nat.fib (2 * m + 5) := by
      rw [Nat.fib_add_two]; push_cast; ring
    have e7 : (Nat.fib (2 * m + 7) : ℤ) = Nat.fib (2 * m + 5) + Nat.fib (2 * m + 6) := by
      rw [Nat.fib_add_two]; push_cast; ring
    have e8 : (Nat.fib (2 * m + 8) : ℤ) = Nat.fib (2 * m + 6) + Nat.fib (2 * m + 7) := by
      rw [Nat.fib_add_two]; push_cast; ring
    have f2 : (Nat.fib (2 * (m + 1)) : ℤ) = Nat.fib (2 * m) + Nat.fib (2 * m + 1) := by
      rw [show 2 * (m + 1) = 2 * m + 2 by ring]; linarith
    have f4 : (Nat.fib (2 * (m + 2)) : ℤ) = 2 * Nat.fib (2 * m) + 3 * Nat.fib (2 * m + 1) := by
      rw [show 2 * (m + 2) = 2 * m + 4 by ring]; linarith
    have f6 : (Nat.fib (2 * (m + 3)) : ℤ) = 5 * Nat.fib (2 * m) + 8 * Nat.fib (2 * m + 1) := by
      rw [show 2 * (m + 3) = 2 * m + 6 by ring]; linarith
    have f8 : (Nat.fib (2 * (m + 4)) : ℤ) = 13 * Nat.fib (2 * m) + 21 * Nat.fib (2 * m + 1) := by
      rw [show 2 * (m + 4) = 2 * m + 8 by ring]; linarith
    rw [f2, f4, f6, f8]
    push_cast
    ring

lemma key (n : ℕ) : circuits n 10 = formula 0 n ∧ circuits (n + 1) 10 = formula 0 (n + 1) ∧
    circuits (n + 2) 10 = formula 0 (n + 2) ∧ circuits (n + 3) 10 = formula 0 (n + 3) ∧
    circuits (n + 4) 10 = formula 0 (n + 4) ∧ circuits (n + 5) 10 = formula 0 (n + 5) := by
  induction n with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [circ_init 0 (by omega)]; decide +kernel
    · rw [circ_init 1 (by omega)]; decide +kernel
    · rw [circ_init 2 (by omega)]; decide +kernel
    · rw [circ_init 3 (by omega)]; decide +kernel
    · rw [circ_init 4 (by omega)]; decide +kernel
    · rw [circ_init 5 (by omega)]; decide +kernel
  | succ n ih =>
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := ih
    refine ⟨h1, h2, h3, h4, h5, ?_⟩
    have r := circ_rec n
    have d : formula 0 (n + 6) - 6 * formula 0 (n + 5) + 11 * formula 0 (n + 4)
        - 6 * formula 0 (n + 3) + formula 0 (n + 2) = 0 := formula_diff (n + 2)
    show circuits (n + 6) 10 = formula 0 (n + 6)
    linarith

lemma part3 : (fun n => circuits n 10) = formula 0 := by
  funext n
  exact (key n).1

lemma part1 (n : ℕ) : difference (fun m => circuits m 10) n = 0 := by
  rw [part3]
  exact formula_diff n

lemma part2 : series 10 * (1 - 3 * PowerSeries.X + PowerSeries.X ^ 2) ^ 2
    = 4 * PowerSeries.X ^ 2 * (2 - 3 * PowerSeries.X) := by
  have hs : series 10 = PowerSeries.mk (formula 0) := by
    unfold series
    rw [part3]
  rw [hs]
  have h6 : (6 : PowerSeries ℤ) = PowerSeries.C (6 : ℤ) := by simp
  have h11 : (11 : PowerSeries ℤ) = PowerSeries.C (11 : ℤ) := by simp
  have h8 : (8 : PowerSeries ℤ) = PowerSeries.C (8 : ℤ) := by simp
  have h12 : (12 : PowerSeries ℤ) = PowerSeries.C (12 : ℤ) := by simp
  have hL : PowerSeries.mk (formula 0) * (1 - 3 * PowerSeries.X + PowerSeries.X ^ 2) ^ 2
      = PowerSeries.mk (formula 0)
        - PowerSeries.C (6 : ℤ) * (PowerSeries.mk (formula 0) * PowerSeries.X ^ 1)
        + PowerSeries.C (11 : ℤ) * (PowerSeries.mk (formula 0) * PowerSeries.X ^ 2)
        - PowerSeries.C (6 : ℤ) * (PowerSeries.mk (formula 0) * PowerSeries.X ^ 3)
        + PowerSeries.mk (formula 0) * PowerSeries.X ^ 4 := by
    rw [← h6, ← h11]
    ring
  have hR : (4 : PowerSeries ℤ) * PowerSeries.X ^ 2 * (2 - 3 * PowerSeries.X)
      = PowerSeries.C (8 : ℤ) * PowerSeries.X ^ 2
        - PowerSeries.C (12 : ℤ) * PowerSeries.X ^ 3 := by
    rw [← h8, ← h12]
    ring
  rw [hL, hR]
  have v0 : formula 0 0 = 0 := by decide +kernel
  have v1 : formula 0 1 = 0 := by decide +kernel
  have v2 : formula 0 2 = 8 := by decide +kernel
  have v3 : formula 0 3 = 36 := by decide +kernel
  ext n
  simp only [map_sub, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_X_pow',
    PowerSeries.coeff_mk, PowerSeries.coeff_C]
  by_cases h4 : 4 ≤ n
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
    have d : formula 0 (k + 4) - 6 * formula 0 (k + 3) + 11 * formula 0 (k + 2)
        - 6 * formula 0 (k + 1) + formula 0 k = 0 := formula_diff k
    have s1 : k + 4 - 1 = k + 3 := by omega
    have s2 : k + 4 - 2 = k + 2 := by omega
    have s3 : k + 4 - 3 = k + 1 := by omega
    have s4 : k + 4 - 4 = k := by omega
    have c1 : 1 ≤ k + 4 := by omega
    have c2 : 2 ≤ k + 4 := by omega
    have c3 : 3 ≤ k + 4 := by omega
    have c4 : 4 ≤ k + 4 := by omega
    have z2 : ¬ (k + 2 = 0) := by omega
    have z1 : ¬ (k + 1 = 0) := by omega
    simp only [s1, s2, s3, s4, if_pos c1, if_pos c2, if_pos c3, if_pos c4, if_neg z2, if_neg z1]
    linarith
  · have h5 : n < 4 := by omega
    interval_cases n
    · simp [v0]
    · simp [v0, v1]
    · simp [v0, v1, v2]
    · simp [v0, v1, v2, v3]

open PowerSeries

theorem result :
    (∀ n : ℕ,difference (fun m => circuits m 10) n=0) ∧
    (series 10*(1-3*X+X^2)^2=4*X^2*(2-3*X)) ∧
    ((fun n => circuits n 10)=formula 0) :=
  ⟨part1, part2, part3⟩

end LabA

theorem OMA.solution : type_of% @OMA.S_oeis_a121255.main := LabA.result
