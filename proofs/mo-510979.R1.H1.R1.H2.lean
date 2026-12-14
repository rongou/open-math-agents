import OMAReductions.R_mo_510979_R1_H1_R1
import Mathlib
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/afb7897b8033db7f88871363c06af9f849a23ff1/proofs/mo-510979.lean (author @deetilya)
-- The parent proof below is copied (its own header credits the proof author and the statement author); only its final
-- theorem is replaced: the step follows from `SwapSchedules.all_witnesses`.
/-
SPDX-License-Identifier: Apache-2.0
Formal statement by Orion (upstream commit 967aaad5b1ae230dd41ab8cf7c5de361e2d2efae).
Proof from @holoiii (PR #162734, commit 8ac92a126a3d778041332b47e82ce9cc03d71eaf).
Source: https://github.com/lefttosolve2/open-math-agents/blob/8ac92a126a3d778041332b47e82ce9cc03d71eaf/proofs/mo-510979.lean
Changes: added source attribution and normalized line endings.
-/


/-!
# Every odd collection of at least five boxes is completed in exactly n choose 2 trades

Source: JetfiRex, https://mathoverflow.net/questions/510979 .
The counting lower bound is from the question. The prefix truncates the cyclic sweep of
Alexander H, https://math.stackexchange.com/a/5143528 . The moving-frame description also
appears in @davidNbreslauer's Left to Solve board note 752888. The problem's statement
was formalized by @OriRune. The cases 5, 7, 9 were known to the proposer, and 11, 13
were previously checked by @davidNbreslauer.

For n = 2m+1 ≥ 21, the first (m−3)n circle trades leave each token missing at most
seven consecutive boxes next to its current box. Twelve matchings cover exactly these
short intervals. Their signed jumps come from two finite tables: use the 21- or the
23-box base and repeat four columns. Every seven-step neighborhood of an arbitrarily
long table occurs in a bounded table, as checked by `center_window`. This proves
coverage for all lengths of the repeated strip. The finite cases use first-visit
times checked directly against the source's `tokenAt`.
-/

namespace SwapSchedules
open OMA.S_mo_510979

/-- Each trade records the two arrivals, with repetitions retained for counting. -/
private def arrivals {n : ℕ} (state : Fin n → Fin n) :
    List (Fin n × Fin n) → List (Fin n × Fin n)
  | [] => []
  | p :: ps => (p.1, state p.2) :: (p.2, state p.1) ::
      arrivals (fun j => state (Equiv.swap p.1 p.2 j)) ps

private theorem arrivals_length {n : ℕ} (xs : List (Fin n × Fin n)) (state : Fin n → Fin n) :
    (arrivals state xs).length = 2*xs.length := by
  induction xs generalizing state with
  | nil => rfl
  | cons p ps ih => simp [arrivals, ih]; omega

private theorem recorded {n : ℕ} (xs : List (Fin n × Fin n)) (t : ℕ)
    (state : Fin n → Fin n) (i : Fin n) :
    let final := ((xs.take t).foldl (fun st p j => st (Equiv.swap p.1 p.2 j)) state) i
    final = state i ∨ (i, final) ∈ arrivals state xs := by
  induction xs generalizing t state with
  | nil => exact Or.inl (by simp)
  | cons p ps ih =>
    cases t with
    | zero => exact Or.inl rfl
    | succ t =>
      obtain eq | mem := ih t (fun j => state (Equiv.swap p.1 p.2 j))
      · by_cases ha : i = p.1
        · subst i
          right
          simp only [List.take_succ_cons, List.foldl_cons, arrivals, List.mem_cons]
          exact Or.inl (Prod.ext rfl (eq.trans (by simp)))
        · by_cases hb : i = p.2
          · subst i
            right
            simp only [List.take_succ_cons, List.foldl_cons, arrivals, List.mem_cons]
            exact Or.inr (Or.inl (Prod.ext rfl (eq.trans (by simp))))
          · exact Or.inl (eq.trans (by simp [Equiv.swap_apply_of_ne_of_ne ha hb]))
      · right
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mem)

/-- JetfiRex's counting bound: the initial n holdings and the two arrivals per trade
must include all n² box/token pairs. -/
theorem lower {n : ℕ} {xs : List (Fin n × Fin n)} (h : Complete xs) :
    n.choose 2 ≤ xs.length := by
  let ledger := List.ofFn (fun i : Fin n => (i,i)) ++ arrivals id xs
  have all_mem (p : Fin n × Fin n) : p ∈ ledger := by
    obtain ⟨t,ht⟩ := h.2 p.1 p.2
    have hr := recorded xs t.val id p.1
    change tokenAt xs t.val p.1 = p.1 ∨ (p.1, tokenAt xs t.val p.1) ∈ arrivals id xs at hr
    rw [ht] at hr
    obtain e | seen := hr
    · apply List.mem_append_left
      exact List.mem_ofFn.mpr ⟨p.1, Prod.ext rfl e.symm⟩
    · exact List.mem_append_right _ seen
  have count : n*n ≤ ledger.length := by
    calc
      n*n = (Finset.univ : Finset (Fin n × Fin n)).card := by simp
      _ ≤ ledger.toFinset.card := Finset.card_le_card fun p _ => List.mem_toFinset.mpr (all_mem p)
      _ ≤ ledger.length := List.toFinset_card_le _
  simp only [ledger, List.length_append, List.length_ofFn, arrivals_length] at count
  rw [Nat.choose_two_right, Nat.mul_sub, Nat.mul_one]
  omega

theorem least_of_witness {n : ℕ}
    (w : ∃ xs : List (Fin n × Fin n), xs.length = n.choose 2 ∧ Complete xs) :
    IsLeast {t : ℕ | ∃ xs : List (Fin n × Fin n), xs.length = t ∧ Complete xs} (n.choose 2) := by
  refine ⟨w, ?_⟩
  rintro t ⟨xs, rfl, h⟩
  exact lower h
end SwapSchedules

namespace SwapBridge
open OMA.S_mo_510979

def layerTrades {n : ℕ} (f : Fin n → Fin n) : List (Fin n × Fin n) :=
  ((List.finRange n).filter (fun i => i < f i)).map (fun i => (i, f i))

def traj {n : ℕ} (fs : List (Fin n → Fin n)) (t : ℕ) (x : Fin n) : Fin n :=
  (fs.take t).foldl (fun i f => f i) x

private def step {n : ℕ} (s : Fin n → Fin n) (p : Fin n × Fin n) : Fin n → Fin n :=
  fun j => s (Equiv.swap p.1 p.2 j)

private theorem evalPart {n : ℕ} (f : Fin n → Fin n) (inv : Function.Involutive f)
    (xs : List (Fin n)) (nd : xs.Nodup) (lt : ∀ a ∈ xs, a < f a)
    (s : Fin n → Fin n) (j : Fin n) :
    ((xs.map (fun i => (i, f i))).foldl step s) j =
      if j ∈ xs ∨ f j ∈ xs then s (f j) else s j := by
  induction xs generalizing s with
  | nil => simp
  | cons a xs ih =>
    have ha := lt a (by simp)
    have hn := List.nodup_cons.mp nd
    have ht : ∀ i ∈ xs, i < f i := fun i hi => lt i (by simp [hi])
    have hfa : f a ∉ xs := by
      intro h
      have h' := ht (f a) h
      rw [inv a] at h'
      exact (not_lt_of_ge ha.le) h'
    simp only [List.map_cons, List.foldl_cons]
    rw [ih hn.2 ht]
    by_cases ja : j = a
    · subst j; simp [hn.1, hfa, step]
    by_cases fj : f j = a
    · have jf : j = f a := by rw [← fj, inv]
      simp [jf, hn.1, hfa, step, inv a]
    have jne : j ≠ f a := fun h => fj (h ▸ inv a)
    have fne : f j ≠ f a := fun h => ja (inv.injective h)
    simp [List.mem_cons, ja, fj, step, Equiv.swap_apply_of_ne_of_ne ja jne,
      Equiv.swap_apply_of_ne_of_ne fj fne]

theorem layer_eval {n : ℕ} (f : Fin n → Fin n) (inv : Function.Involutive f)
    (s : Fin n → Fin n) (j : Fin n) :
    ((layerTrades f).foldl step s) j = s (f j) := by
  unfold layerTrades
  rw [evalPart f inv _ ((List.nodup_finRange n).filter _) (fun a ha =>
    of_decide_eq_true (List.mem_filter.mp ha).2)]
  by_cases eq : f j = j
  · simp [eq]
  · have h : j < f j ∨ f j < j := lt_or_gt_of_ne (Ne.symm eq)
    have m : j ∈ (List.finRange n).filter (fun i => i < f i) ∨
        f j ∈ (List.finRange n).filter (fun i => i < f i) := by
      simpa [List.mem_filter, List.mem_finRange, inv j] using h
    exact if_pos m

private theorem layer_distinct {n : ℕ} (f : Fin n → Fin n) :
    ∀ p ∈ layerTrades f, p.1 ≠ p.2 := by
  intro p hp
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
  exact ne_of_lt (of_decide_eq_true (List.mem_filter.mp hi).2)

theorem layers_complete {n : ℕ} (pre : List (Fin n × Fin n))
    (fs : List (Fin n → Fin n)) (hinv : ∀ f ∈ fs, Function.Involutive f)
    (hpre : ∀ p ∈ pre, p.1 ≠ p.2)
    (cover : ∀ i j : Fin n,
      (∃ t ≤ pre.length, tokenAt pre t i = j) ∨
      ∃ x t, t ≤ fs.length ∧ tokenAt pre pre.length x = j ∧ traj fs t x = i) :
    Complete (pre ++ fs.flatMap layerTrades) := by
  constructor
  · intro p hp
    rcases List.mem_append.mp hp with h | h
    · exact hpre _ h
    obtain ⟨f,_,hf⟩ := List.mem_flatMap.mp h
    exact layer_distinct _ _ hf
  · intro i j
    rcases cover i j with ⟨t,ht,h⟩ | ⟨x,t,ht,hx,hi⟩
    · refine ⟨⟨t, by simp; omega⟩, ?_⟩
      simpa [tokenAt,List.take_append_of_le_length ht] using h
    · let rows := fs.take t
      let past := pre ++ rows.flatMap layerTrades
      have all : pre ++ fs.flatMap layerTrades = past ++ (fs.drop t).flatMap layerTrades := by
        dsimp [past,rows]
        rw [List.append_assoc,←List.flatMap_append,List.take_append_drop]
      refine ⟨⟨past.length, by rw [all]; simp only [List.length_append]; omega⟩, ?_⟩
      have run (rs : List (Fin n → Fin n)) (iv : ∀ f ∈ rs, Function.Involutive f)
          (s : Fin n → Fin n) (y : Fin n) :
          ((rs.flatMap layerTrades).foldl step s) (rs.foldl (fun a f => f a) y) = s y := by
        induction rs generalizing s y with
        | nil => rfl
        | cons f rs ih =>
          simp only [List.flatMap_cons,List.foldl_append,List.foldl_cons]
          rw [ih (fun a ha => iv a (by simp [ha])),layer_eval f (iv f (by simp)),iv f (by simp) y]
      have iv : ∀ f ∈ rows, Function.Involutive f :=
        fun f hf => hinv f (List.mem_of_mem_take hf)
      unfold tokenAt
      change (((pre ++ fs.flatMap layerTrades).take past.length).foldl step id) i = j
      rw [all,List.take_left]
      dsimp [past]
      rw [List.foldl_append,←hi]
      exact (run rows iv _ x).trans (by unfold tokenAt at hx; rw [List.take_length] at hx; exact hx)

end SwapBridge

namespace SwapBridge
open Finset

theorem twice_layer_length {n : ℕ} (f : Fin n → Fin n) (iv : Function.Involutive f) :
    2 * (layerTrades f).length = ∑ i, if f i ≠ i then 1 else 0 := by
  let e : Fin n ≃ Fin n := ⟨f, f, iv, iv⟩
  have cnt : (layerTrades f).length = ∑ i, if i < f i then 1 else 0 := by
    unfold layerTrades
    rw [List.length_map, ←List.countP_eq_length_filter]
    have h := (List.nodup_finRange n).card_eq_countP (P := fun i => i < f i)
    rw [List.toFinset_finRange] at h
    simpa [Finset.sum_boole] using h.symm
  have flip : (∑ i, if i < f i then 1 else 0 : ℕ) = ∑ i, if f i < i then 1 else 0 := by
    apply Fintype.sum_equiv e
    intro i
    change (if i < f i then 1 else 0) = if f (f i) < f i then 1 else 0
    rw [iv i]
  rw [two_mul,cnt]
  conv_lhs => rhs; rw [flip]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rcases lt_trichotomy i (f i) with h | h | h
  · simp [h, h.ne', not_lt_of_ge h.le]
  · simp [h.symm]
  · simp [h, h.ne, not_lt_of_ge h.le]

theorem twice_layers_length {n m : ℕ} (js : Fin m → Fin n → Fin n)
    (iv : ∀ u, Function.Involutive (js u)) :
    2 * ((List.ofFn js).flatMap layerTrades).length =
      ∑ u, ∑ i, if js u i ≠ i then 1 else 0 := by
  simp only [List.length_flatMap, List.map_ofFn]
  rw [Fin.sum_ofFn, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun u _ => twice_layer_length _ (iv u))
end SwapBridge

open OMA.S_mo_510979
namespace SwapSchedules

private def w5 : List (Fin 5 × Fin 5) :=
  [(0,1),(2,0),(3,0),(4,3),(3,2),(2,1),(1,0),(4,1),(4,2),(4,3)]

private def first5 : Fin 5 → Fin 5 → Fin (10 + 1) :=
  ![![0,1,2,3,7],
    ![1,0,8,7,6],
    ![6,2,0,9,5],
    ![10,5,3,0,4],
    ![9,10,4,8,0]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem visits5 : ∀ i j : Fin 5, tokenAt w5 (first5 i j).val i = j := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem sharp5 : ∃ w : List (Fin 5 × Fin 5), w.length = (5 : ℕ).choose 2 ∧ Complete w := by
  refine ⟨w5, by decide +kernel, by decide +kernel, ?_⟩
  intro i j
  exact ⟨⟨(first5 i j).val, (first5 i j).isLt⟩, visits5 i j⟩

end SwapSchedules


open OMA.S_mo_510979
namespace SwapSchedules

private def w7 : List (Fin 7 × Fin 7) :=
  [(2,0),(6,1),(5,2),(6,5),(1,0),(1,4),(1,3),(0,2),(0,1),(6,3),
    (5,4),(6,0),(3,4),(1,4),(6,4),(3,2),(2,0),(5,3),(6,3),(5,4),
    (5,2)]

private def first7 : Fin 7 → Fin 7 → Fin (21 + 1) :=
  ![![0,17,1,9,12,8,5],
    ![14,0,5,7,6,9,2],
    ![1,16,0,21,17,3,8],
    ![10,13,18,0,7,19,16],
    ![13,11,6,15,0,14,20],
    ![3,4,11,20,21,0,18],
    ![4,2,19,12,10,15,0]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem visits7 : ∀ i j : Fin 7, tokenAt w7 (first7 i j).val i = j := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem sharp7 : ∃ w : List (Fin 7 × Fin 7), w.length = (7 : ℕ).choose 2 ∧ Complete w := by
  refine ⟨w7, by decide +kernel, by decide +kernel, ?_⟩
  intro i j
  exact ⟨⟨(first7 i j).val, (first7 i j).isLt⟩, visits7 i j⟩

end SwapSchedules


open OMA.S_mo_510979
namespace SwapSchedules

private def w9 : List (Fin 9 × Fin 9) :=
  [(4,3),(4,2),(6,3),(8,4),(5,6),(3,0),(4,1),(2,0),(5,2),(8,0),
    (6,3),(7,6),(4,6),(0,1),(5,8),(7,2),(4,3),(0,6),(5,1),(7,8),
    (4,2),(0,3),(5,6),(7,1),(1,4),(0,2),(8,1),(5,3),(1,0),(7,6),
    (7,3),(5,2),(7,2),(8,5),(8,1),(8,7)]

private def first9 : Fin 9 → Fin 9 → Fin (36 + 1) :=
  ![![0,18,10,8,29,26,6,22,14],
    ![25,0,14,19,27,29,24,35,7],
    ![16,32,0,2,9,21,8,26,33],
    ![6,22,31,0,1,11,3,17,28],
    ![21,7,2,1,0,17,25,13,4],
    ![34,28,19,15,5,0,9,32,23],
    ![11,13,23,30,3,5,0,12,18],
    ![12,33,30,24,16,36,20,0,31],
    ![27,36,4,10,20,35,15,34,0]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem visits9 : ∀ i j : Fin 9, tokenAt w9 (first9 i j).val i = j := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem sharp9 : ∃ w : List (Fin 9 × Fin 9), w.length = (9 : ℕ).choose 2 ∧ Complete w := by
  refine ⟨w9, by decide +kernel, by decide +kernel, ?_⟩
  intro i j
  exact ⟨⟨(first9 i j).val, (first9 i j).isLt⟩, visits9 i j⟩

end SwapSchedules


open OMA.S_mo_510979
namespace SwapSchedules

private def w11 : List (Fin 11 × Fin 11) :=
  [(6,2),(7,6),(2,5),(2,4),(7,1),(10,2),(5,10),(8,2),(9,7),(6,5),
    (3,4),(5,9),(9,1),(9,0),(0,5),(10,1),(8,6),(3,6),(9,4),(2,9),
    (8,1),(7,4),(10,0),(5,4),(7,2),(9,6),(3,1),(8,0),(10,4),(5,2),
    (7,6),(9,1),(3,0),(8,4),(7,1),(9,0),(3,4),(5,6),(2,8),(2,3),
    (8,10),(6,10),(3,6),(1,3),(3,10),(0,7),(7,4),(9,7),(10,0),(5,0),
    (1,0),(8,3),(8,1),(10,8),(5,4)]

private def first11 : Fin 11 → Fin 11 → Fin (55 + 1) :=
  ![![0,15,14,50,33,46,28,23,49,51,36],
    ![53,0,5,51,21,32,16,13,35,44,27],
    ![25,39,0,20,4,3,1,40,8,30,6],
    ![45,40,52,0,27,11,33,37,44,43,18],
    ![19,29,24,11,0,4,37,34,55,22,47],
    ![30,12,15,38,7,0,3,10,50,24,55],
    ![38,43,1,31,10,18,0,2,26,42,17],
    ![22,5,2,25,48,35,47,0,31,9,46],
    ![52,34,41,53,17,54,21,28,0,39,8],
    ![14,9,13,19,36,26,48,12,20,0,32],
    ![42,23,29,54,6,49,7,16,45,41,0]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem visits11 : ∀ i j : Fin 11, tokenAt w11 (first11 i j).val i = j := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem sharp11 : ∃ w : List (Fin 11 × Fin 11), w.length = (11 : ℕ).choose 2 ∧ Complete w := by
  refine ⟨w11, by decide +kernel, by decide +kernel, ?_⟩
  intro i j
  exact ⟨⟨(first11 i j).val, (first11 i j).isLt⟩, visits11 i j⟩

end SwapSchedules


open OMA.S_mo_510979
namespace SwapSchedules

private def w13 : List (Fin 13 × Fin 13) :=
  [(9,1),(3,0),(12,4),(0,4),(7,2),(6,8),(11,2),(11,12),(7,3),(5,0),
    (10,0),(11,8),(12,3),(6,9),(2,9),(10,4),(1,2),(12,11),(0,6),(6,4),
    (2,0),(5,7),(12,9),(3,8),(5,11),(10,7),(12,1),(3,9),(5,8),(10,11),
    (6,7),(2,4),(12,0),(3,1),(5,9),(10,8),(6,11),(2,7),(12,4),(3,0),
    (5,1),(10,9),(6,8),(2,11),(12,7),(3,4),(5,0),(10,1),(6,9),(2,8),
    (12,11),(3,7),(5,4),(10,0),(6,1),(2,9),(12,8),(3,11),(4,10),(3,8),
    (6,0),(5,7),(11,5),(10,7),(4,2),(8,5),(1,4),(12,1),(9,1),(5,9),
    (1,3),(7,6),(2,7),(4,0),(9,1),(11,10),(10,8),(8,6)]

private def first13 : Fin 13 → Fin 13 → Fin (78 + 1) :=
  ![![0,19,74,2,54,10,47,61,33,21,11,40,4],
    ![67,0,55,68,41,71,34,48,17,1,75,27,69],
    ![56,21,0,44,73,38,65,5,15,17,32,7,50],
    ![2,52,9,0,24,60,28,13,40,46,58,34,71],
    ![65,32,67,4,0,16,59,74,46,39,20,53,3],
    ![22,63,25,70,35,0,41,29,53,62,66,47,10],
    ![43,14,49,31,61,20,0,55,6,78,19,72,37],
    ![9,45,5,26,72,31,73,0,62,52,38,64,22],
    ![36,66,29,50,12,57,6,24,0,77,60,78,43],
    ![49,1,42,69,28,75,23,35,14,0,70,15,56],
    ![30,77,36,16,48,11,54,42,64,76,0,59,26],
    ![25,58,18,37,8,44,12,7,76,63,51,0,30],
    ![68,39,13,57,3,51,18,8,27,33,45,23,0]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem visits13 : ∀ i j : Fin 13, tokenAt w13 (first13 i j).val i = j := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem sharp13 : ∃ w : List (Fin 13 × Fin 13), w.length = (13 : ℕ).choose 2 ∧ Complete w := by
  refine ⟨w13, by decide +kernel, by decide +kernel, ?_⟩
  intro i j
  exact ⟨⟨(first13 i j).val, (first13 i j).isLt⟩, visits13 i j⟩

end SwapSchedules


open OMA.S_mo_510979
namespace SwapSchedules

private def w15 : List (Fin 15 × Fin 15) :=
  [(12,5),(11,6),(13,9),(10,2),(1,2),(11,5),(6,3),(13,4),(9,10),(9,7),
    (5,8),(3,0),(14,0),(0,6),(14,4),(1,7),(2,10),(13,9),(9,10),(3,11),
    (7,12),(12,8),(5,11),(3,6),(0,14),(4,13),(2,7),(1,12),(8,5),(11,3),
    (6,0),(14,4),(13,9),(10,2),(7,1),(12,8),(5,11),(3,6),(0,14),(4,13),
    (9,10),(2,7),(1,12),(8,5),(11,3),(6,0),(14,4),(13,9),(10,2),(7,1),
    (12,8),(5,11),(3,6),(0,14),(4,13),(9,10),(2,7),(1,12),(8,5),(11,3),
    (6,0),(14,4),(13,9),(10,2),(7,1),(12,8),(5,11),(3,6),(0,14),(4,13),
    (9,10),(2,7),(1,12),(8,5),(11,3),(6,0),(14,4),(13,9),(10,2),(7,1),
    (12,8),(5,11),(3,6),(9,10),(1,12),(0,14),(4,13),(4,6),(3,11),(12,5),
    (5,8),(10,1),(8,11),(2,1),(8,1),(0,3),(4,14),(7,2),(10,2),(9,13),
    (12,7),(8,7),(13,4),(14,0),(14,6)]

private def first15 : Fin 15 → Fin 15 → Fin (105 + 1) :=
  ![![0,54,76,14,96,69,86,39,46,25,61,12,31,104,13],
    ![43,0,16,80,50,95,28,85,92,73,5,65,94,35,58],
    ![57,5,0,64,34,27,42,99,94,98,4,49,79,17,72],
    ![12,68,60,0,89,83,96,53,30,38,45,7,20,75,24],
    ![87,40,97,32,0,55,70,26,62,8,77,15,47,88,103],
    ![23,82,44,90,74,0,6,67,11,52,29,91,1,59,37],
    ![88,61,68,7,105,76,0,46,38,31,53,2,24,83,14],
    ![50,101,10,72,42,21,35,0,98,80,16,57,102,27,65],
    ![29,102,36,91,66,93,11,74,0,59,22,81,95,51,44],
    ![71,19,9,48,18,41,56,10,78,0,100,33,63,3,84],
    ![64,17,4,56,19,34,49,92,84,99,0,41,71,9,79],
    ![20,75,52,93,82,89,2,60,23,45,37,0,6,67,30],
    ![36,90,28,85,58,1,22,81,101,66,21,73,0,43,51],
    ![78,33,103,40,8,48,63,18,70,3,87,26,55,0,100],
    ![105,47,86,25,104,62,77,32,54,15,69,13,39,97,0]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem visits15 : ∀ i j : Fin 15, tokenAt w15 (first15 i j).val i = j := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem sharp15 : ∃ w : List (Fin 15 × Fin 15), w.length = (15 : ℕ).choose 2 ∧ Complete w := by
  refine ⟨w15, by decide +kernel, by decide +kernel, ?_⟩
  intro i j
  exact ⟨⟨(first15 i j).val, (first15 i j).isLt⟩, visits15 i j⟩

end SwapSchedules


open OMA.S_mo_510979
namespace SwapSchedules

private def w17 : List (Fin 17 × Fin 17) :=
  [(9,6),(10,6),(16,10),(12,7),(7,16),(13,7),(8,3),(15,3),(3,14),(6,1),
    (10,6),(15,5),(16,10),(2,1),(4,1),(10,1),(4,11),(9,16),(14,8),(12,3),
    (8,11),(14,15),(5,11),(15,0),(4,5),(12,7),(12,0),(3,5),(4,2),(9,7),
    (13,12),(0,14),(15,3),(5,8),(11,4),(2,1),(10,16),(6,9),(7,13),(12,0),
    (14,15),(3,5),(8,11),(4,2),(1,10),(16,6),(9,7),(13,12),(0,14),(15,3),
    (5,8),(11,4),(2,1),(10,16),(6,9),(7,13),(12,0),(14,15),(3,5),(8,11),
    (4,2),(1,10),(16,6),(9,7),(13,12),(0,14),(15,3),(5,8),(11,4),(2,1),
    (10,16),(6,9),(7,13),(12,0),(14,15),(3,5),(8,11),(4,2),(1,10),(16,6),
    (9,7),(13,12),(0,14),(15,3),(5,8),(11,4),(2,1),(10,16),(6,9),(7,13),
    (12,0),(14,15),(3,5),(8,11),(4,2),(1,10),(16,6),(9,7),(13,12),(0,14),
    (15,3),(5,8),(11,4),(10,16),(6,9),(14,15),(13,7),(0,13),(1,2),(4,2),
    (6,16),(6,13),(15,5),(10,1),(13,9),(5,3),(8,4),(13,14),(0,14),(11,5),
    (11,8),(0,15),(13,0),(11,3),(12,0),(8,1),(16,10),(2,1),(4,2),(11,2),
    (9,7),(8,2),(16,9),(12,7),(9,6),(14,12)]

private def first17 : Fin 17 → Fin 17 → Fin (136 + 1) :=
  ![![0,57,66,24,91,32,123,119,108,40,83,49,100,27,122,125,74],
    ![87,0,14,79,15,96,45,70,53,128,10,114,16,109,62,36,126],
    ![78,129,0,87,130,109,53,61,44,110,14,132,36,95,70,29,128],
    ![33,84,42,0,116,124,93,20,7,67,59,28,76,50,9,8,101],
    ![69,117,15,95,0,110,61,52,35,103,29,17,44,86,78,25,129],
    ![42,93,34,120,113,0,85,28,12,76,51,25,68,59,102,23,116],
    ![111,10,105,55,46,72,0,97,80,1,2,89,112,135,38,63,11],
    ![131,30,90,39,64,56,134,0,98,5,107,73,4,6,26,81,47],
    ![51,102,21,7,132,117,77,34,0,85,43,126,60,68,94,19,121],
    ![115,18,98,47,55,64,1,105,89,0,131,81,135,133,30,72,38],
    ![96,11,127,71,16,88,37,79,62,2,0,104,13,114,54,45,3],
    ![60,130,17,103,124,121,69,43,23,94,35,0,52,77,86,21,120],
    ![134,48,74,27,82,40,125,4,136,31,91,57,0,26,20,99,65],
    ![112,39,82,31,73,48,118,115,107,6,99,65,108,0,123,90,56],
    ![136,66,58,19,100,22,106,118,119,49,75,41,92,32,0,9,83],
    ![24,75,50,22,106,12,101,122,8,58,67,33,84,41,113,0,92],
    ![104,13,111,63,37,80,18,88,71,3,133,97,5,127,46,54,0]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem visits17 : ∀ i j : Fin 17, tokenAt w17 (first17 i j).val i = j := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem sharp17 : ∃ w : List (Fin 17 × Fin 17), w.length = (17 : ℕ).choose 2 ∧ Complete w := by
  refine ⟨w17, by decide +kernel, by decide +kernel, ?_⟩
  intro i j
  exact ⟨⟨(first17 i j).val, (first17 i j).isLt⟩, visits17 i j⟩

end SwapSchedules


open OMA.S_mo_510979
namespace SwapSchedules

private def w19 : List (Fin 19 × Fin 19) :=
  [(7,5),(12,8),(12,1),(8,4),(2,0),(5,4),(15,11),(16,15),(12,8),(8,3),
    (11,7),(18,14),(17,0),(16,9),(9,6),(17,13),(10,13),(1,7),(0,18),(18,2),
    (9,15),(6,14),(17,0),(11,16),(5,1),(7,11),(16,15),(9,6),(14,18),(2,13),
    (10,3),(8,4),(12,5),(1,7),(11,16),(15,9),(6,14),(18,0),(17,2),(13,10),
    (3,8),(4,12),(5,1),(7,11),(16,15),(9,6),(14,18),(0,17),(2,13),(10,3),
    (8,4),(12,5),(1,7),(11,16),(15,9),(6,14),(18,0),(17,2),(13,10),(3,8),
    (4,12),(5,1),(7,11),(16,15),(9,6),(14,18),(0,17),(2,13),(10,3),(8,4),
    (12,5),(1,7),(11,16),(15,9),(6,14),(18,0),(17,2),(13,10),(3,8),(4,12),
    (5,1),(7,11),(16,15),(9,6),(14,18),(0,17),(2,13),(10,3),(8,4),(12,5),
    (1,7),(11,16),(15,9),(6,14),(18,0),(17,2),(13,10),(3,8),(4,12),(5,1),
    (7,11),(16,15),(9,6),(14,18),(0,17),(2,13),(10,3),(8,4),(12,5),(1,7),
    (11,16),(15,9),(6,14),(18,0),(17,2),(13,10),(3,8),(4,12),(5,1),(7,11),
    (16,15),(9,6),(14,18),(0,17),(2,13),(10,3),(8,4),(12,5),(1,7),(11,16),
    (15,9),(6,14),(18,0),(17,2),(13,10),(3,8),(4,12),(14,18),(0,17),(10,3),
    (4,8),(16,15),(11,7),(5,1),(12,5),(2,13),(10,13),(18,0),(2,17),(17,0),
    (13,17),(12,4),(15,14),(6,9),(3,4),(3,8),(11,16),(7,5),(16,9),(7,1),
    (14,6),(9,6),(18,14),(15,6),(11,1),(5,4),(12,1),(3,2),(10,3),(13,10),
    (10,2)]

private def first19 : Fin 19 → Fin 19 → Fin (171 + 1) :=
  ![![0,67,5,148,133,76,139,86,95,124,48,38,114,23,19,105,57,13,150],
    ![91,0,81,62,43,167,53,165,3,34,129,144,25,110,119,18,160,100,72],
    ![5,49,0,171,149,96,125,68,115,106,30,58,134,168,39,87,77,20,146],
    ![136,10,31,0,168,126,98,41,140,79,155,88,169,156,69,60,107,50,117],
    ![118,166,51,32,0,141,80,6,155,61,152,108,4,137,89,42,127,70,99],
    ![100,158,71,52,33,0,62,1,166,43,144,128,6,119,109,25,145,90,81],
    ![37,94,154,122,103,46,0,113,65,164,75,15,84,56,162,132,28,161,22],
    ![82,143,91,72,53,1,44,0,18,26,120,160,34,101,129,11,158,110,63],
    ![127,9,41,10,4,136,89,32,0,70,156,98,2,141,79,51,117,60,108],
    ![46,103,131,112,93,36,15,122,55,0,84,14,74,65,159,154,21,162,28],
    ![140,31,17,170,169,116,107,50,135,88,0,78,147,171,59,69,97,40,126],
    ![73,130,101,82,63,11,35,157,26,24,111,0,44,92,143,7,165,120,54],
    ![109,3,61,42,9,152,71,167,2,52,145,118,0,128,99,33,137,80,90],
    ![147,40,16,151,170,106,116,59,125,97,17,68,146,0,49,78,87,30,135],
    ![29,85,161,132,113,56,163,104,75,138,66,22,94,47,0,123,37,153,12],
    ![55,112,121,102,83,27,21,131,45,153,93,7,64,74,164,0,8,142,36],
    ![64,121,111,92,73,24,27,142,35,14,102,8,54,83,157,159,0,130,45],
    ![151,58,13,150,139,86,134,77,105,115,39,48,124,16,23,96,67,0,149],
    ![20,76,163,138,123,66,148,95,85,133,57,29,104,38,12,114,47,19,0]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem visits19 : ∀ i j : Fin 19, tokenAt w19 (first19 i j).val i = j := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem sharp19 : ∃ w : List (Fin 19 × Fin 19), w.length = (19 : ℕ).choose 2 ∧ Complete w := by
  refine ⟨w19, by decide +kernel, by decide +kernel, ?_⟩
  intro i j
  exact ⟨⟨(first19 i j).val, (first19 i j).isLt⟩, visits19 i j⟩

end SwapSchedules

namespace SwapBridge
open OMA.S_mo_510979

theorem small_witness {n : ℕ} (odd : Odd n) (lo : 5 ≤ n) (hi : n < 21) :
    ∃ xs : List (Fin n × Fin n), xs.length = n.choose 2 ∧ Complete xs := by
  obtain ⟨k,hk⟩ := odd
  have h : n=5 ∨ n=7 ∨ n=9 ∨ n=11 ∨ n=13 ∨ n=15 ∨ n=17 ∨ n=19 := by omega
  clear hk
  rcases h with h|h|h|h|h|h|h|h <;> subst n
  · exact SwapSchedules.sharp5
  · exact SwapSchedules.sharp7
  · exact SwapSchedules.sharp9
  · exact SwapSchedules.sharp11
  · exact SwapSchedules.sharp13
  · exact SwapSchedules.sharp15
  · exact SwapSchedules.sharp17
  · exact SwapSchedules.sharp19
end SwapBridge

namespace SweepPump
/-- Index into the original signed matching table after inserting a four-column strip. -/
def col (r x : ℤ) : ℤ :=
  if x < 5 then x else if x < 5+4*r then 5+(x-5)%4 else x-4*r

/-- Signed jumps of the twelve suffix rounds, encoded at the 21- and 23-box seeds. -/
def data (B t : ℕ) (j : ℤ) : ℤ :=
  let row : List ℤ := match B, t with
    | 21, 0 => [3,0,0,-3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
    | 21, 1 => [1,-1,3,0,3,-3,3,-3,3,-3,3,-3,3,-3,3,-3,3,-3,0,-3,0]
    | 21, 2 => [-3,1,-1,0,2,2,-2,-2,2,2,-2,-2,2,2,-2,-2,0,0,3,0,0]
    | 21, 3 => [1,-1,-3,0,0,1,-1,0,0,1,-1,0,0,1,-1,0,2,2,-2,-2,3]
    | 21, 4 => [0,0,1,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,1,-1,0,0]
    | 21, 5 => [0,0,0,2,0,-2,0,2,0,-2,0,2,0,-2,0,2,0,-2,0,1,-1]
    | 21, 6 => [0,1,-1,0,1,-1,0,0,1,-1,0,0,1,-1,0,0,1,-1,2,0,-2]
    | 21, 7 => [-1,3,1,-1,-3,0,2,0,-2,0,2,0,-2,0,2,0,-2,0,0,0,1]
    | 21, 8 => [1,-1,0,0,2,0,-2,0,2,0,-2,0,2,0,-2,0,2,0,-2,0,0]
    | 21, 9 => [0,0,0,-4,0,0,1,-1,0,0,1,-1,0,0,1,-1,0,0,1,-1,4]
    | 21, 10 => [0,0,0,0,0,2,0,-2,0,2,0,-2,0,2,0,-2,0,2,0,-2,0]
    | 21, 11 => [0,0,0,1,-1,0,0,1,-1,0,0,1,-1,0,0,1,-1,0,0,1,-1]
    | 23, 0 => [3,0,3,-3,3,-3,3,-3,3,-3,3,-3,3,-3,3,-3,3,-3,3,-3,0,-3,0]
    | 23, 1 => [1,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,-2,2,0,-2,0]
    | 23, 2 => [0,1,-1,0,0,2,0,-2,0,2,0,-2,0,2,0,-2,0,1,-1,0,1,-1,0]
    | 23, 3 => [-2,0,-3,0,2,0,-2,0,2,0,-2,0,2,0,-2,0,0,0,0,0,0,2,3]
    | 23, 4 => [1,-1,1,-1,0,1,-1,0,0,1,-1,0,0,1,-1,0,0,0,3,0,2,-3,-2]
    | 23, 5 => [0,1,-1,2,0,-2,0,2,0,-2,0,2,0,-2,0,2,0,-2,0,0,1,-1,0]
    | 23, 6 => [0,0,1,-1,1,-1,0,0,1,-1,0,0,1,-1,0,0,1,-1,4,1,-1,0,-4]
    | 23, 7 => [0,3,0,0,-3,0,2,0,-2,0,2,0,-2,0,2,0,-2,0,0,0,2,0,-2]
    | 23, 8 => [-1,0,0,0,2,0,-2,0,2,0,-2,0,2,0,-2,0,0,0,0,0,0,0,1]
    | 23, 9 => [1,-1,0,0,0,0,1,-1,0,0,1,-1,0,0,1,-1,3,0,0,-3,0,0,0]
    | 23, 10 => [0,0,0,-4,0,2,0,-2,0,2,0,-2,0,2,0,-2,0,2,0,-2,0,0,4]
    | 23, 11 => [0,0,0,1,-1,0,0,1,-1,0,0,1,-1,0,0,1,-1,1,-1,1,-1,0,0]
    | _, _ => []
  row[j.toNat]?.getD 0

end SweepPump

namespace SweepPump

/-- On a radius-seven window a single crossing of the circular boundary suffices. -/
def wrap (N x : ℤ) : ℤ := if x < 0 then x+N else if N ≤ x then x-N else x

def demand (N a : ℤ) : ℤ :=
  if a % 2 = 0 then (if a < N-7 then 7 else 6)
  else -(if a < 6 then 6 else 5)

/-- Map the center of any large window to an identical window with six strip copies. -/
def center (r a : ℤ) : ℤ :=
  if a < 12 then a else if 5+4*r-7 ≤ a then a-4*(r-6) else 12+(a-12)%4

theorem center_range {B r a : ℤ} (hB : 21 ≤ B) (_hr : 6 ≤ r)
    (ha : 0 ≤ a) (hN : a < B+4*r) : 0 ≤ center r a ∧ center r a < B+24 := by
  unfold center
  split_ifs <;> omega

theorem center_demand {B r a : ℤ} (hB : 21 ≤ B) (hr : 6 ≤ r)
    (ha : 0 ≤ a) (hN : a < B+4*r) :
    demand (B+4*r) a = demand (B+24) (center r a) := by
  unfold demand center
  split_ifs <;> omega

theorem center_window {B r a d : ℤ} (hB : 21 ≤ B) (hr : 6 ≤ r)
    (ha : 0 ≤ a) (hN : a < B+4*r) (hd : -7 ≤ d) (hu : d ≤ 7) :
    col r (wrap (B+4*r) (a+d)) = col 6 (wrap (B+24) (center r a+d)) := by
  by_cases left : a < 12
  · rw [center, if_pos left]
    by_cases neg : a+d < 0
    · simp only [wrap,if_pos neg]
      have hz : 5+4*r ≤ a+d+(B+4*r) := by omega
      have hy : 5+4*(6:ℤ) ≤ a+d+(B+24) := by omega
      simp only [col, if_neg (show ¬ a+d+(B+4*r)<5 by omega),
        if_neg (not_lt.mpr hz), if_neg (show ¬ a+d+(B+24)<5 by omega),
        if_neg (not_lt.mpr hy)]
      omega
    · simp only [wrap,if_neg neg,if_neg (show ¬B+4*r≤a+d by omega),
        if_neg (show ¬B+24≤a+d by omega)]
      unfold col
      split_ifs <;> omega
  · rw [center,if_neg left]
    by_cases right : 5+4*r-7 ≤ a
    · rw [if_pos right]
      by_cases high : B+4*r ≤ a+d
      · have high' : B+24 ≤ a-4*(r-6)+d := by omega
        simp only [wrap,if_neg (show ¬a+d<0 by omega),
          if_neg (show ¬a-4*(r-6)+d<0 by omega),if_pos high,if_pos high']
        have eq : a-4*(r-6)+d-(B+24) = a+d-(B+4*r) := by omega
        rw [eq]
        unfold col
        split_ifs <;> omega
      · simp only [wrap,if_neg (show ¬a+d<0 by omega),
          if_neg (show ¬a-4*(r-6)+d<0 by omega),if_neg high,
          if_neg (show ¬B+24≤a-4*(r-6)+d by omega)]
        unfold col
        split_ifs <;> omega
    · rw [if_neg right]
      simp only [wrap,if_neg (show ¬a+d<0 by omega),
        if_neg (show ¬12+(a-12)%4+d<0 by omega),
        if_neg (show ¬B+4*r≤a+d by omega),
        if_neg (show ¬B+24≤12+(a-12)%4+d by omega)]
      unfold col
      split_ifs <;> omega

def lookup (B : ℕ) (r a : ℤ) (t : ℕ) (s : ℤ) : ℤ :=
  data B t (col r (wrap (B+4*r) (a+s)))

def off (D : ℕ → ℤ → ℤ) : ℕ → ℤ
  | 0 => 0
  | t+1 => off D t + D t (off D t)

/-- A local certificate checks the involution at the center, the entire trajectory,
and the exact visits required at the end of the circle sweep. -/
def Good (D : ℕ → ℤ → ℤ) (d : ℤ) : Prop :=
  (∀ t : Fin 12, -7 ≤ D t 0 ∧ D t 0 ≤ 7 ∧ D t (D t 0) = -(D t 0)) ∧
  (∀ u : Fin 13, -7 ≤ off D u ∧ off D u ≤ 7) ∧
  (∀ k : Fin 8, k.val ≤ d.natAbs → ∃ u : Fin 13,
      off D u = if 0 ≤ d then (k.val:ℤ) else -(k.val:ℤ))

instance (D : ℕ → ℤ → ℤ) (d : ℤ) : Decidable (Good D d) := by
  unfold Good
  infer_instance

theorem good_congr {F G : ℕ → ℤ → ℤ} {d : ℤ} (h : Good F d)
    (eqv : ∀ t a, -7 ≤ a → a ≤ 7 → F t a = G t a) : Good G d := by
  obtain ⟨hy,hr,hv⟩ := h
  have ho (u : ℕ) (hu : u < 13) : off F u = off G u := by
    induction u with
    | zero => rfl
    | succ t ih =>
      have ht : t < 13 := by omega
      have bd := hr ⟨t,ht⟩
      change -7 ≤ off F t ∧ off F t ≤ 7 at bd
      simp only [off]
      rw [← ih ht, eqv _ _ bd.1 bd.2]
  refine ⟨?_,?_,?_⟩
  · intro t
    have z := eqv t 0 (by omega) (by omega)
    have ht := hy t
    rw [←z,←eqv t _ ht.1 ht.2.1]
    exact ht
  · intro u
    rw [← ho u u.isLt]
    exact hr u
  · intro k hk
    obtain ⟨u,h⟩ := hv k hk
    exact ⟨u, (ho u u.isLt).symm.trans h⟩

end SweepPump

namespace SweepPump

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem seed_21_0 (a : Fin 21) :
    Good (lookup 21 0 a.val) (demand 21 a.val) := by
  revert a
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem seed_21_1 (a : Fin 25) :
    Good (lookup 21 1 a.val) (demand 25 a.val) := by
  revert a
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem seed_21_2 (a : Fin 29) :
    Good (lookup 21 2 a.val) (demand 29 a.val) := by
  revert a
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem seed_21_3 (a : Fin 33) :
    Good (lookup 21 3 a.val) (demand 33 a.val) := by
  revert a
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem seed_21_4 (a : Fin 37) :
    Good (lookup 21 4 a.val) (demand 37 a.val) := by
  revert a
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem seed_21_5 (a : Fin 41) :
    Good (lookup 21 5 a.val) (demand 41 a.val) := by
  revert a
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem seed_21_6 (a : Fin 45) :
    Good (lookup 21 6 a.val) (demand 45 a.val) := by
  revert a
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem seed_23_0 (a : Fin 23) :
    Good (lookup 23 0 a.val) (demand 23 a.val) := by
  revert a
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem seed_23_1 (a : Fin 27) :
    Good (lookup 23 1 a.val) (demand 27 a.val) := by
  revert a
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem seed_23_2 (a : Fin 31) :
    Good (lookup 23 2 a.val) (demand 31 a.val) := by
  revert a
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem seed_23_3 (a : Fin 35) :
    Good (lookup 23 3 a.val) (demand 35 a.val) := by
  revert a
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem seed_23_4 (a : Fin 39) :
    Good (lookup 23 4 a.val) (demand 39 a.val) := by
  revert a
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem seed_23_5 (a : Fin 43) :
    Good (lookup 23 5 a.val) (demand 43 a.val) := by
  revert a
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem seed_23_6 (a : Fin 47) :
    Good (lookup 23 6 a.val) (demand 47 a.val) := by
  revert a
  decide +kernel

private theorem small_good (B r : ℕ) (hB : B = 21 ∨ B = 23) (hr : r ≤ 6)
    (a : Fin (B+4*r)) :
    Good (lookup B r a.val) (demand ((B:ℤ)+4*r) a.val) := by
  rcases hB with rfl|rfl <;> interval_cases r <;> first
    | exact seed_21_0 a
    | exact seed_21_1 a
    | exact seed_21_2 a
    | exact seed_21_3 a
    | exact seed_21_4 a
    | exact seed_21_5 a
    | exact seed_21_6 a
    | exact seed_23_0 a
    | exact seed_23_1 a
    | exact seed_23_2 a
    | exact seed_23_3 a
    | exact seed_23_4 a
    | exact seed_23_5 a
    | exact seed_23_6 a

theorem all_good (B r : ℕ) (hB : B = 21 ∨ B = 23) (a : Fin (B+4*r)) :
    Good (lookup B r a.val) (demand ((B:ℤ)+4*r) a.val) := by
  by_cases small : r ≤ 6
  · exact small_good B r hB small a
  have b : (21:ℤ) ≤ B := by rcases hB with rfl|rfl <;> norm_num
  have big : (6:ℤ) ≤ r := by omega
  have lo : (0:ℤ) ≤ a.val := by positivity
  have hi : (a.val:ℤ) < B+4*(r:ℤ) := by exact_mod_cast a.isLt
  have ctr := center_range b big lo hi
  let y : Fin (B+4*6) := ⟨(center r a.val).toNat, by omega⟩
  have yc : (y.val:ℤ) = center r a.val := Int.toNat_of_nonneg ctr.1
  have old := small_good B 6 hB (by omega) y
  change Good (lookup B 6 (y.val:ℤ)) (demand ((B:ℤ)+24) (y.val:ℤ)) at old
  rw [yc, ← center_demand b big lo hi] at old
  apply good_congr old
  intro t d hd hu
  exact congrArg (data B t) (center_window b big lo hi hd hu).symm

end SweepPump

namespace SweepPump
open Finset

theorem col_count_base (w : ℤ → ℕ) (B : ℕ) :
    (∑ i ∈ range B, w (col 0 i)) = ∑ i ∈ range B, w i := by
  apply sum_congr rfl
  intro i hi
  congr 1
  unfold col
  split_ifs <;> omega

theorem col_count_succ (w : ℤ → ℕ) {B : ℕ} (hB : 5 ≤ B) (r : ℕ) :
    (∑ i ∈ range (B + 4*(r+1)), w (col (r+1 : ℕ) i)) =
    (∑ i ∈ range 4, w (5+i)) + ∑ i ∈ range (B+4*r), w (col r i) := by
  have small (s : ℕ) {i : ℕ} (hi : i < 5) : col s i = i := by
    unfold col
    have : (i:ℤ)<5 := by omega
    simp [this]
  have older (i : ℕ) : col (r+1 : ℕ) (5+4+i : ℕ) = col r (5+i : ℕ) := by
    unfold col
    push_cast
    split_ifs <;> omega
  have added {i : ℕ} (hi : i < 4) : col (r+1 : ℕ) (5+i : ℕ) = 5+i := by
    unfold col
    push_cast
    split_ifs <;> omega
  let l := B + 4*r - 5
  have z : B + 4*r = 5+l := by dsimp [l]; omega
  have s : B + 4*(r+1) = 5+(4+l) := by dsimp [l]; omega
  rw [s,z, sum_range_add, sum_range_add, sum_range_add]
  have first : (∑ i ∈ range 5, w (col (r+1 : ℕ) i)) = ∑ i ∈ range 5, w (col r i) := by
    apply sum_congr rfl
    intro i hi
    rw [small _ (mem_range.mp hi), small _ (mem_range.mp hi)]
  have midd : (∑ i ∈ range 4, w (col (r+1 : ℕ) (5+i : ℕ))) = ∑ i ∈ range 4, w (5+i) := by
    apply sum_congr rfl
    intro i hi
    rw [added (mem_range.mp hi)]
  have last : (∑ i ∈ range l, w (col (r+1 : ℕ) (5+(4+i) : ℕ))) = ∑ i ∈ range l, w (col r (5+i : ℕ)) := by
    apply sum_congr rfl
    intro i hi
    rw [← Nat.add_assoc, older]
  rw [first,midd,last]
  omega

theorem col_count_all (w : ℤ → ℕ) {B : ℕ} (hB : 5 ≤ B) (r : ℕ) :
    (∑ i ∈ range (B+4*r), w (col r i)) =
    (∑ i ∈ range B, w i) + r * ∑ i ∈ range 4, w (5+i) := by
  induction r with
  | zero => simp [col_count_base]
  | succ r ih =>
    rw [col_count_succ w hB r, ih, Nat.succ_mul]
    omega

/-- Every inserted four-column period contributes twenty-four nonzero layer entries. -/
theorem pump_nonzero_count {B : ℕ} (hb : B=21 ∨ B=23) (r : ℕ) :
    (∑ t : Fin 12, ∑ x : Fin (B+4*r), if data B t.val (col r x.val) ≠ 0 then 1 else 0) =
      6*(B+4*r) := by
  classical
  let w : ℤ → ℕ := fun j => ∑ t ∈ range 12, if data B t j ≠ 0 then 1 else 0
  have base : (∑ i ∈ range B, w i) = 6*B := by
    rcases hb with rfl | rfl <;> decide +kernel
  have strip : (∑ i ∈ range 4, w (5+i)) = 24 := by
    rcases hb with rfl | rfl <;> decide +kernel
  rw [sum_comm]
  have turn (j : ℤ) : (∑ t : Fin 12, if data B t.val j ≠ 0 then 1 else 0) = w j :=
    Fin.sum_univ_eq_sum_range (fun t : ℕ => if data B t j ≠ 0 then 1 else 0) 12
  simp_rw [turn]
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => w (col r i)) (B+4*r)]
  change (∑ i ∈ range (B+4*r), w (col r i)) = _
  rw [col_count_all w (by omega),base,strip]
  omega

end SweepPump

namespace SweepPump

def shift {n : ℕ} (x : Fin n) (d : ℤ) : Fin n :=
  ⟨(((x.val : ℤ) + d) % n).toNat, by
    have hn : (0 : ℤ) < n := by have := x.isLt; omega
    have h := Int.emod_lt_of_pos ((x.val : ℤ)+d) hn
    omega⟩

@[simp] theorem shift_value {n : ℕ} (x : Fin n) (d : ℤ) :
    ((shift x d).val : ℤ) = ((x.val : ℤ) + d) % n := by
  have hn : (0 : ℤ) < n := by have := x.isLt; omega
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ hn.ne')

@[simp] theorem shift_zero {n : ℕ} (x : Fin n) : shift x 0 = x := by
  apply Fin.ext
  apply Int.ofNat_inj.mp
  rw [shift_value, add_zero]
  exact Int.emod_eq_of_lt (by omega) (by exact_mod_cast x.isLt)

theorem shift_shift {n : ℕ} (x : Fin n) (a b : ℤ) :
    shift (shift x a) b = shift x (a+b) := by
  apply Fin.ext
  apply Int.ofNat_inj.mp
  simp only [shift_value]
  rw [Int.emod_add_emod,add_assoc]

private theorem wrap_mod {N z : ℤ} (_hN : 0 < N) (lo : -N ≤ z) (hi : z < 2*N) :
    wrap N z = z % N := by
  unfold wrap
  split_ifs with h h'
  · rw [← Int.add_emod_right z N, Int.emod_eq_of_lt (by omega) (by omega)]
  · rw [← Int.sub_emod_right z N, Int.emod_eq_of_lt (by omega) (by omega)]
  · exact (Int.emod_eq_of_lt (by omega) (by omega)).symm

def jumps (B r : ℕ) (t : Fin 12) (x : Fin (B+4*r)) : Fin (B+4*r) :=
  shift x (data B t (col r x.val))

private theorem lookup_shift {B r : ℕ} (hn : 21 ≤ B+4*r) (x : Fin (B+4*r))
    (t : ℕ) {d : ℤ} (lo : -7 ≤ d) (hi : d ≤ 7) :
    data B t (col r (shift x d).val) = lookup B r x.val t d := by
  have xx : (x.val:ℤ) < (B:ℤ)+4*r := by exact_mod_cast x.isLt
  have nn : (21:ℤ) ≤ (B:ℤ)+4*r := by exact_mod_cast hn
  unfold lookup
  rw [wrap_mod (N := (B:ℤ)+4*r) (z := (x.val:ℤ)+d) (by omega) (by omega) (by omega), shift_value]
  push_cast
  rfl

private theorem lookup_zero {B r : ℕ} (hn : 21 ≤ B+4*r) (x : Fin (B+4*r)) (t : ℕ) :
    lookup B r x.val t 0 = data B t (col r x.val) := by
  simpa using (lookup_shift hn x t (d:=0) (by decide) (by decide)).symm

theorem jumps_inv {B r : ℕ} (hn : 21 ≤ B+4*r)
    (good : ∀ x : Fin (B+4*r), Good (lookup B r x.val) (demand (B+4*(r:ℤ)) x.val))
    (t : Fin 12) : Function.Involutive (jumps B r t) := by
  intro x
  have h := (good x).1 t
  rw [lookup_zero hn] at h
  unfold jumps
  rw [lookup_shift hn x t h.1 h.2.1,h.2.2,shift_shift,add_neg_cancel,shift_zero]

theorem traj_at {B r : ℕ} (hn : 21 ≤ B+4*r)
    (good : ∀ x : Fin (B+4*r), Good (lookup B r x.val) (demand (B+4*(r:ℤ)) x.val))
    (x : Fin (B+4*r)) {u : ℕ} (hu : u ≤ 12) :
    SwapBridge.traj (List.ofFn (jumps B r)) u x = shift x (off (lookup B r x.val) u) := by
  induction u with
  | zero => simp [SwapBridge.traj,off]
  | succ u ih =>
    have hlt : u < 12 := by omega
    have h := (good x).2.1 ⟨u,by omega⟩
    change -7 ≤ off (lookup B r x.val) u ∧ off (lookup B r x.val) u ≤ 7 at h
    have take := List.take_concat_get' (l := List.ofFn (jumps B r)) u (by simpa using hlt)
    unfold SwapBridge.traj
    rw [← take,List.foldl_append]
    simp only [List.foldl_cons,List.foldl_nil,List.getElem_ofFn]
    change jumps B r ⟨u,hlt⟩ (SwapBridge.traj (List.ofFn (jumps B r)) u x) = _
    rw [ih (by omega)]
    unfold jumps
    rw [lookup_shift hn x u h.1 h.2,shift_shift]
    rfl

theorem trajectory_hits {B r : ℕ} (hn : 21 ≤ B+4*r)
    (good : ∀ x : Fin (B+4*r), Good (lookup B r x.val) (demand (B+4*(r:ℤ)) x.val))
    (x : Fin (B+4*r)) (k : Fin 8) (hk : k.val ≤ (demand (B+4*(r:ℤ)) x.val).natAbs) :
    ∃ u ≤ (List.ofFn (jumps B r)).length,
      SwapBridge.traj (List.ofFn (jumps B r)) u x =
        shift x (if 0 ≤ demand (B+4*(r:ℤ)) x.val then (k.val:ℤ) else -(k.val:ℤ)) := by
  obtain ⟨u,hu⟩ := (good x).2.2 k hk
  exact ⟨u,by simp; omega, (traj_at hn good x (by omega : u.val ≤ 12)).trans (congrArg _ hu)⟩

open scoped Fin.CommRing

theorem shift_nat {n : ℕ} [NeZero n] (x : Fin n) (k : ℕ) :
    shift x (k : ℤ) = x + (k : Fin n) := by
  apply Fin.ext
  change (((x.val:ℤ) + (k:ℤ)) % (n:ℤ)).toNat = (x.val + k % n) % n
  rw [← Int.natCast_add, ← Int.natCast_mod, Int.toNat_natCast, Nat.add_mod_mod]

theorem shift_neg_nat {n : ℕ} [NeZero n] (x : Fin n) (k : ℕ) :
    shift x (-(k : ℤ)) = x - (k : Fin n) := by
  apply eq_sub_of_add_eq
  rw [←shift_nat,shift_shift,neg_add_cancel,shift_zero]

theorem jumps_ne_iff {B r : ℕ} (hn : 21 ≤ B+4*r)
    (good : ∀ x : Fin (B+4*r), Good (lookup B r x.val) (demand (B+4*(r:ℤ)) x.val))
    (t : Fin 12) (x : Fin (B+4*r)) :
    jumps B r t x ≠ x ↔ data B t (col r x.val) ≠ 0 := by
  apply not_congr
  have h := (good x).1 t
  rw [lookup_zero hn] at h
  let d := data B t (col r x.val)
  have lo : -7 ≤ d := h.1
  have hi : d ≤ 7 := h.2.1
  have nn : (21:ℤ) ≤ ((B+4*r:ℕ):ℤ) := by exact_mod_cast hn
  have xx : (x.val:ℤ) < ((B+4*r:ℕ):ℤ) := by exact_mod_cast x.isLt
  constructor
  · intro eq
    have q := congrArg (fun z : Fin (B+4*r) => (z.val:ℤ)) eq
    change ((shift x d).val : ℤ) = x.val at q
    rw [shift_value,←wrap_mod (by omega) (by omega) (by omega)] at q
    unfold wrap at q
    change d = 0
    split_ifs at q <;> omega
  · intro eq
    simp [jumps,eq]

end SweepPump

/-! Alexander H's adjacent sweep on the odd cycle, with the moving frame from
@davidNbreslauer (team note #752888). The time parameter counts trades already
performed, so the next trade swaps residues 2t and 2t+1. -/
namespace SweepPrefix
open OMA.S_mo_510979
open scoped Fin.CommRing

abbrev Box (m : ℕ) := Fin (2*m+1)

def left (m t : ℕ) : Box m := 2*(t : Box m)
def edge (m t : ℕ) : Box m × Box m := (left m t,left m t+1)
def trades (m T : ℕ) := (List.range T).map (edge m)
def state (m t : ℕ) : Box m → Box m :=
  (trades m t).foldl (fun s p j => s (Equiv.swap p.1 p.2 j)) id

theorem tokenAt_eq {m T t : ℕ} (ht : t ≤ T) (x : Box m) :
    tokenAt (trades m T) t x = state m t x := by
  unfold tokenAt state trades
  rw [← List.map_take, List.take_range, Nat.min_eq_left ht]

private theorem advance (m t : ℕ) (x : Box m) :
    state m (t+1) x = state m t (Equiv.swap (left m t) (left m t+1) x) := by
  simp [state,trades,edge,List.range_succ,List.foldl_append]

private theorem characteristic (m : ℕ) : (2:Box m)*(m:Box m)+1 = 0 := by
  have h : ((2*m+1 : ℕ) : Box m)=0 := Fin.natCast_eq_zero.mpr (dvd_refl _)
  simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat] using h

private theorem away {m : ℕ} (a : Box m) {u : ℕ} (lo : 2 ≤ u) (hi : u < 2*m+1) :
    Equiv.swap a (a+1) (a + (u:Box m)) = a + (u:Box m) := by
  have inj (v : ℕ) (hv : v < 2*m+1) (h : (u:Box m) = (v:Box m)) : u=v := by
    simpa only [Fin.val_natCast,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hv] using congrArg Fin.val h
  apply Equiv.swap_apply_of_ne_of_ne
  · intro he
    have eq : (u:Box m) = (0:Box m) := add_left_cancel (a:=a) (by simpa using he)
    have hh := inj 0 (by omega) (by simpa using eq)
    omega
  · intro he
    have eq : (u:Box m)=(1:Box m) := add_left_cancel he
    have hh := inj 1 (by omega) (by simpa using eq)
    omega

/-- At time t an initially even token 2i occupies phase 2r relative to 2t.
Its phase counts down through m,m−1,…,0. The quotient q is the number of moves. -/
theorem even_frame (m t : ℕ) {i q r : ℕ} (hi : i ≤ m) (hr : r ≤ m)
    (period : t+r=i+q*(m+1)) :
    state m t (left m t+2*(r:Box m))=2*(i:Box m) := by
  induction t generalizing q r with
  | zero =>
    cases q with
    | zero =>
      have ri : r=i := by simpa using period
      subst r
      simp [state,trades,left]
    | succ q =>
      rw [Nat.succ_mul] at period
      omega
  | succ t ih =>
    rw [advance]
    by_cases high : r=m
    · subst r
      cases q with
      | zero => simp at period; omega
      | succ q =>
        rw [Nat.succ_mul] at period
        have prev := ih (q:=q) (r:=0) (by omega) (by omega)
        have eq : left m (t+1)+2*(m:Box m)=left m t+1 := by
          unfold left
          push_cast
          linear_combination characteristic m
        simpa only [eq,Equiv.swap_apply_right,Nat.cast_zero,mul_zero,add_zero] using prev
    · have prev := ih (q:=q) (r:=r+1) (by omega) (by omega)
      have eq : left m (t+1)+2*(r:Box m)=left m t+((2*(r+1):ℕ):Box m) := by
        unfold left
        push_cast
        ring
      rw [eq,away _ (by omega) (by omega)]
      simpa only [Nat.cast_mul,Nat.cast_ofNat] using prev

/-- Odd tokens have period m and phase 2r+1 in the same moving frame. -/
theorem odd_frame (m t : ℕ) {j q r : ℕ} (hj : j < m) (hr : r < m)
    (period : t+r=j+q*m) :
    state m t (left m t+(2*(r:Box m)+1))=2*(j:Box m)+1 := by
  induction t generalizing q r with
  | zero =>
    cases q with
    | zero =>
      have rj : r=j := by simpa using period
      subst r
      simp [state,trades,left]
    | succ q =>
      rw [Nat.succ_mul] at period
      omega
  | succ t ih =>
    rw [advance]
    by_cases high : r+1=m
    · cases q with
      | zero => simp at period; omega
      | succ q =>
        rw [Nat.succ_mul] at period
        have prev := ih (q:=q) (r:=0) (by omega) (by omega)
        have hm : (r:Box m)+1=(m:Box m) := by simpa only [Nat.cast_add,Nat.cast_one] using congrArg (fun k : ℕ => (k:Box m)) high
        have eq : left m (t+1)+(2*(r:Box m)+1)=left m t := by
          unfold left
          push_cast
          linear_combination characteristic m + 2*hm
        simpa only [eq,Equiv.swap_apply_left,Nat.cast_zero,mul_zero,zero_add] using prev
    · have prev := ih (q:=q) (r:=r+1) (by omega) (by omega)
      have eq : left m (t+1)+(2*(r:Box m)+1)=left m t+((2*(r+1)+1:ℕ):Box m) := by
        unfold left
        push_cast
        ring
      rw [eq,away _ (by omega) (by omega)]
      simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat] using prev

/-- Even tokens move clockwise q positions, and odd tokens move counterclockwise
q positions. The natural-number phase relation avoids selecting a representative
for cyclic subtraction. -/
theorem even_at {m i q r t T : ℕ} (ht : t ≤ T) (hi : i ≤ m) (hr : r ≤ m)
    (period : t+r=i+q*(m+1)) :
    tokenAt (trades m T) t (2*(i:Box m)+(q:Box m)) = 2*(i:Box m) := by
  rw [tokenAt_eq ht]
  have pp := congrArg (fun a : ℕ => (a:Box m)) period
  push_cast at pp
  have eq : left m t+2*(r:Box m) = 2*(i:Box m)+(q:Box m) := by
    unfold left
    linear_combination 2*pp + (q:Box m)*characteristic m
  rw [← eq]
  exact even_frame m t hi hr period

theorem odd_at {m j q r t T : ℕ} (ht : t ≤ T) (hj : j < m) (hr : r < m)
    (period : t+r=j+q*m) :
    tokenAt (trades m T) t (2*(j:Box m)+1-(q:Box m)) = 2*(j:Box m)+1 := by
  rw [tokenAt_eq ht]
  have pp := congrArg (fun a : ℕ => (a:Box m)) period
  push_cast at pp
  have eq : left m t+(2*(r:Box m)+1) = 2*(j:Box m)+1-(q:Box m) := by
    unfold left
    linear_combination 2*pp + (q:Box m)*characteristic m
  rw [← eq]
  exact odd_frame m t hj hr period

end SweepPrefix

namespace SweepPrefix
open OMA.S_mo_510979
open scoped Fin.CommRing

def cut (m : ℕ) := (m-3)*(2*m+1)
def evenMoves (m r : ℕ) := if r < m-3 then 2*m-7 else 2*m-6
def oddMoves (m r : ℕ) := if r < 3 then 2*m-6 else 2*m-5

private theorem left_cut (m : ℕ) : left m (cut m)=0 := by
  unfold cut left
  push_cast
  rw [characteristic m]
  ring

private theorem earlier {T r i Q P : ℕ} (hr : r < P) (hi : i < P)
    (full : T+r=i+Q*P) (q : ℕ) (hq : q ≤ Q) :
    ∃ t ≤ T, ∃ s < P, t+s=i+q*P := by
  cases q with
  | zero => exact ⟨0,Nat.zero_le _,i,hi,by simp⟩
  | succ q =>
    have mul := Nat.mul_le_mul_right P hq
    rw [Nat.succ_mul] at mul
    refine ⟨i+q*P+1,by omega,P-1,by omega,?_⟩
    rw [Nat.succ_mul]
    omega

private theorem even_terminal {m r : ℕ} (hm : 4 ≤ m) (hr : r ≤ m) :
    ∃ i ≤ m, cut m + r = i + evenMoves m r * (m+1) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' hm
  have a : k+4-3=k+1 := by omega
  have b : 2*(k+4)-7=2*k+1 := by omega
  have c : 2*(k+4)-6=2*k+2 := by omega
  by_cases low : r < k+4-3
  · refine ⟨r+4,by omega,?_⟩
    rw [evenMoves,if_pos low]
    simp only [cut,a,b]
    ring
  · obtain ⟨i,he⟩ : ∃ i, r=i+(k+1) := Nat.exists_eq_add_of_le' (by omega)
    refine ⟨i,by omega,?_⟩
    rw [evenMoves,if_neg low]
    simp only [cut,a,c,he]
    ring

private theorem odd_terminal {m r : ℕ} (hm : 4 ≤ m) (hr : r < m) :
    ∃ j < m, cut m + r = j + oddMoves m r * m := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' hm
  have a : k+4-3=k+1 := by omega
  have b : 2*(k+4)-6=2*k+2 := by omega
  have c : 2*(k+4)-5=2*k+3 := by omega
  by_cases low : r < 3
  · refine ⟨r+(k+1),by omega,?_⟩
    simp only [cut,oddMoves,if_pos low,a,b]
    ring
  · obtain ⟨j,he⟩ : ∃ j, r=j+3 := Nat.exists_eq_add_of_le' (by omega)
    refine ⟨j,by omega,?_⟩
    rw [oddMoves,if_neg low]
    simp only [cut,a,c,he]
    ring

theorem state_injective (m t : ℕ) : Function.Injective (state m t) := by
  induction t with
  | zero => exact Function.injective_id
  | succ t ih =>
    intro a b h
    simp only [advance] at h
    exact (Equiv.swap (left m t) (left m t + 1)).injective (ih h)

/-- Relative to its terminal box 2r, an even token has visited every
counterclockwise displacement from 0 through evenMoves. -/
theorem even_back {m r s : ℕ} (hm : 4 ≤ m) (hr : r ≤ m) (hs : s ≤ evenMoves m r) :
    ∃ t ≤ cut m, tokenAt (trades m (cut m)) t (2*(r:Box m)-(s:Box m)) =
      state m (cut m) (2*(r:Box m)) := by
  let Q := evenMoves m r
  obtain ⟨i,hi,hf⟩ := even_terminal hm hr
  have frame : state m (cut m) (2*(r:Box m)) = 2*(i:Box m) := by
    simpa only [left_cut,zero_add] using even_frame m (cut m) hi hr hf
  have full : state m (cut m) (2*(i:Box m)+(Q:Box m)) = 2*(i:Box m) := by
    simpa only [tokenAt_eq le_rfl] using even_at le_rfl hi hr hf
  have coord := state_injective m (cut m) (full.trans frame.symm)
  obtain ⟨t,ht,u,hu,phase⟩ := earlier (Nat.lt_succ_of_le hr) (Nat.lt_succ_of_le hi) hf
    (Q-s) (Nat.sub_le ..)
  have split : Q-s+s=Q := Nat.sub_add_cancel hs
  have eqc := congrArg (fun v : ℕ => (v:Box m)) split
  push_cast only [Nat.cast_add] at eqc
  have e : 2*(r:Box m)-(s:Box m)=2*(i:Box m)+((Q-s:ℕ):Box m) := by
    linear_combination -coord - eqc
  refine ⟨t,ht,?_⟩
  rw [frame,e]
  exact even_at ht hi (by omega) phase

/-- Relative to its terminal box 2r+1, an odd token has visited every
clockwise displacement from 0 through oddMoves. -/
theorem odd_forward {m r s : ℕ} (hm : 4 ≤ m) (hr : r < m) (hs : s ≤ oddMoves m r) :
    ∃ t ≤ cut m, tokenAt (trades m (cut m)) t (2*(r:Box m)+1+(s:Box m)) =
      state m (cut m) (2*(r:Box m)+1) := by
  let Q := oddMoves m r
  obtain ⟨j,hj,hf⟩ := odd_terminal hm hr
  have frame : state m (cut m) (2*(r:Box m)+1) = 2*(j:Box m)+1 := by
    simpa only [left_cut,zero_add] using odd_frame m (cut m) hj hr hf
  have full : state m (cut m) (2*(j:Box m)+1-(Q:Box m)) = 2*(j:Box m)+1 := by
    simpa only [tokenAt_eq le_rfl] using odd_at le_rfl hj hr hf
  have coord := state_injective m (cut m) (full.trans frame.symm)
  obtain ⟨t,ht,u,hu,phase⟩ := earlier hr hj hf (Q-s) (Nat.sub_le ..)
  have split : Q-s+s=Q := Nat.sub_add_cancel hs
  have eqc := congrArg (fun v : ℕ => (v:Box m)) split
  push_cast only [Nat.cast_add] at eqc
  have e : 2*(r:Box m)+1+(s:Box m)=2*(j:Box m)+1-((Q-s:ℕ):Box m) := by
    linear_combination -coord + eqc
  refine ⟨t,ht,?_⟩
  rw [frame,e]
  exact odd_at ht hj hu phase

end SweepPrefix

namespace SweepPrefix
open OMA.S_mo_510979 SweepPump
open scoped Fin.CommRing

private theorem offsets {m : ℕ} (a b : Box m) : ∃ s k : ℕ,
    s < 2*m+1 ∧ s+k=2*m+1 ∧ b=a-(s:Box m) ∧ b=a+(k:Box m) := by
  let s := (a-b).val
  let k := (2*m+1)-s
  have hs : s < 2*m+1 := (a-b).isLt
  have hc : (s:Box m)=a-b := Fin.cast_val_eq_self _
  have hk : s+k=2*m+1 := by dsimp [k]; omega
  have hz : (s:Box m)+(k:Box m) = 0 := by
    rw [← Nat.cast_add, hk, Fin.natCast_self]
  refine ⟨s,k,hs,hk,?_,?_⟩
  · linear_combination hc
  · linear_combination hc - hz

theorem terminal_cover {m : ℕ} (hm : 4 ≤ m) (a b : Box m) :
    (∃ t ≤ cut m, tokenAt (trades m (cut m)) t b = state m (cut m) a) ∨
    ∃ k : Fin 8, k.val ≤ (demand ((2*m+1:ℕ):ℤ) a.val).natAbs ∧
      b = if 0 ≤ demand ((2*m+1:ℕ):ℤ) a.val then a + (k.val : Box m) else a - (k.val : Box m) := by
  let r := a.val/2
  have aval := a.isLt
  by_cases even : a.val % 2=0
  · have hr : r ≤ m := by dsimp [r]; omega
    have av : a.val = 2*r := by dsimp [r]; omega
    have fd : a = 2*(r:Box m) := by
      calc
        a = (a.val:Box m) := (Fin.cast_val_eq_self _).symm
        _ = ((2*r:ℕ):Box m) := congrArg (fun j:ℕ => (j:Box m)) av
        _ = _ := by push_cast; rfl
    have dem : demand ((2*m+1:ℕ):ℤ) a.val = (if r < m-3 then 7 else 6) := by
      unfold demand
      split_ifs <;> omega
    obtain ⟨s,k,hs,hk,bp,bq⟩ := offsets a b
    by_cases within : s ≤ evenMoves m r
    · left
      have tmp := even_back hm hr within
      rw [← fd,← bp] at tmp
      exact tmp
    · have bound : k ≤ (if r < m-3 then 7 else 6) := by
        unfold evenMoves at within
        split_ifs at * <;> omega
      have kk : k < 8 := by split_ifs at bound <;> omega
      right
      refine ⟨⟨k,kk⟩,?_,?_⟩
      · rw [dem]
        split_ifs at * <;> exact bound
      · rw [dem]
        split_ifs <;> first | exact bq | omega
  · have hr : r < m := by dsimp [r]; omega
    have av : a.val = 2*r+1 := by dsimp [r]; omega
    have fd : a = 2*(r:Box m)+1 := by
      calc
        a = (a.val:Box m) := (Fin.cast_val_eq_self _).symm
        _ = ((2*r+1:ℕ):Box m) := congrArg (fun j:ℕ => (j:Box m)) av
        _ = _ := by push_cast; rfl
    have dem : demand ((2*m+1:ℕ):ℤ) a.val = -(if r < 3 then 6 else 5) := by
      unfold demand
      split_ifs <;> omega
    obtain ⟨s,k,hs,hk,ap,aq⟩ := offsets b a
    have bp : b=a+(s:Box m) := by linear_combination -ap
    have bq : b=a-(k:Box m) := by linear_combination -aq
    by_cases within : s ≤ oddMoves m r
    · left
      have tmp := odd_forward hm hr within
      rw [← fd,← bp] at tmp
      exact tmp
    · have bound : k ≤ (if r < 3 then 6 else 5) := by
        unfold oddMoves at within
        split_ifs at * <;> omega
      have kk : k < 8 := by split_ifs at bound <;> omega
      right
      refine ⟨⟨k,kk⟩,?_,?_⟩
      · rw [dem]
        split_ifs at * <;> exact bound
      · rw [dem]
        split_ifs <;> first | exact bq | omega

theorem cover_cases_nat {m : ℕ} (hm : 4 ≤ m) (i j : Box m) :
    let pre := trades m (cut m)
    (∃ t ≤ cut m, tokenAt pre t i=j) ∨
    ∃ (a : Box m) (k : Fin 8), tokenAt pre pre.length a=j ∧
      k.val ≤ (demand ((2*m+1:ℕ):ℤ) a.val).natAbs ∧
      i = if 0 ≤ demand ((2*m+1:ℕ):ℤ) a.val then a+(k.val:Box m) else a-(k.val:Box m) := by
  intro pre
  obtain ⟨a,ha⟩ := (Finite.surjective_of_injective (state_injective m (cut m))) j
  have plen : pre.length = cut m := by simp [pre,trades]
  rcases terminal_cover hm a i with yes | ⟨k,hk,moved⟩
  · left; simpa only [ha] using yes
  · right
    exact ⟨a,k,by rw [plen]; exact (tokenAt_eq le_rfl _).trans ha,hk,moved⟩

end SweepPrefix

namespace SweepPrefix
open scoped Fin.CommRing

theorem length_trades (m T : ℕ) : (trades m T).length=T := by simp [trades]

theorem trades_distinct {m T : ℕ} (hm : 0 < m) :
    ∀ p ∈ trades m T, p.1 ≠ p.2 := by
  intro p hp
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp hp
  change left m t ≠ left m t+1
  intro he
  have eq : (0:Box m)=(1:Box m) := add_left_cancel (a:=left m t) (by simpa using he)
  have zero : ((0:ℕ):Box m).val = 0 := Fin.val_cast_of_lt (by omega)
  have one : ((1:ℕ):Box m).val = 1 := Fin.val_cast_of_lt (by omega)
  have bad := congrArg Fin.val eq
  change ((0:ℕ):Box m).val=((1:ℕ):Box m).val at bad
  omega

end SweepPrefix

namespace SweepPrefix
open OMA.S_mo_510979 SweepPump

/-- Every requested box/token incidence is either already in the sweep prefix,
or is one of the signed demands of width at most seven from the cut. -/
theorem cover_cases {m : ℕ} (hm : 4 ≤ m) (i j : Box m) :
    let pre := trades m (cut m)
    (∃ t ≤ cut m, tokenAt pre t i=j) ∨
    ∃ (a : Box m) (k : Fin 8), tokenAt pre pre.length a=j ∧
      k.val ≤ (demand ((2*m+1:ℕ):ℤ) a.val).natAbs ∧
      i = shift a (if 0 ≤ demand ((2*m+1:ℕ):ℤ) a.val then (k.val:ℤ) else -(k.val:ℤ)) := by
  intro pre
  rcases cover_cases_nat hm i j with seen | ⟨a,k,ht,hk,pos⟩
  · exact Or.inl seen
  · right
    refine ⟨a,k,ht,hk,?_⟩
    split_ifs at pos ⊢ with h
    · simpa only [shift_nat] using pos
    · simpa only [shift_neg_nat] using pos

end SweepPrefix

open OMA.S_mo_510979

namespace SwapSchedules

private theorem glue {n m : ℕ} (hm : 4 ≤ m) (hn : n = 2*m+1)
    (J : Fin 12 → Fin n → Fin n) (inv : ∀ u, Function.Involutive (J u))
    (moves : 2*((List.ofFn J).flatMap SwapBridge.layerTrades).length = 6*n)
    (windows : ∀ (x : Fin n) (k : Fin 8),
      k.val ≤ (SweepPump.demand n x.val).natAbs →
      ∃ u ≤ (List.ofFn J).length, SwapBridge.traj (List.ofFn J) u x =
        SweepPump.shift x (if 0 ≤ SweepPump.demand n x.val then (k.val:ℤ) else -(k.val:ℤ))) :
    ∃ w : List (Fin n × Fin n), w.length = n.choose 2 ∧ Complete w := by
  subst n
  let pre := SweepPrefix.trades m (SweepPrefix.cut m)
  let fs := List.ofFn J
  have plen : pre.length = SweepPrefix.cut m := by simp [pre, SweepPrefix.trades]
  refine ⟨pre ++ fs.flatMap SwapBridge.layerTrades, ?_, ?_⟩
  · rw [List.length_append, plen, SweepPrefix.cut, Nat.choose_two_right]
    have sl : (fs.flatMap SwapBridge.layerTrades).length = 3*(2*m+1) := by dsimp [fs]; omega
    rw [sl, ← Nat.add_mul, show m-3+3=m by omega, show 2*m+1-1=2*m by omega]
    rw [show (2*m+1)*(2*m) = (m*(2*m+1))*2 by ring]
    simp
  · apply SwapBridge.layers_complete
    · intro f hf
      obtain ⟨t,rfl⟩ := List.mem_ofFn.mp hf
      exact inv t
    · exact SweepPrefix.trades_distinct (by omega)
    · intro i j
      obtain yes | ⟨x,k,hx,hk,eq⟩ := SweepPrefix.cover_cases hm i j
      · exact Or.inl (by simpa only [plen] using yes)
      · obtain ⟨u,hu,h⟩ := windows x k hk
        exact Or.inr ⟨x,u,hu,hx,h.trans eq.symm⟩

private theorem large (B r : ℕ) (hB : B = 21 ∨ B = 23) :
    ∃ w : List (Fin (B+4*r) × Fin (B+4*r)), w.length = (B+4*r).choose 2 ∧ Complete w := by
  have size : 21 ≤ B+4*r := by omega
  have good := SweepPump.all_good B r hB
  let J := SweepPump.jumps B r
  have inv := SweepPump.jumps_inv size good
  apply glue (m:=(B+4*r)/2) (by omega) (by omega) J inv
  · rw [SwapBridge.twice_layers_length J inv]
    simpa only [J, SweepPump.jumps_ne_iff size good] using SweepPump.pump_nonzero_count hB r
  · intro x k hk
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using
      SweepPump.trajectory_hits size good x k (by simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using hk)

theorem all_witnesses (n : ℕ) (ho : Odd n) (hn : 5 ≤ n) :
    ∃ w : List (Fin n × Fin n), w.length = n.choose 2 ∧ Complete w := by
  by_cases small : n < 21
  · exact SwapBridge.small_witness ho hn small
  · obtain ⟨m,hm⟩ := ho
    by_cases branch : n%4=1
    · have eq : n = 21+4*((n-21)/4) := by omega
      rw [eq]
      exact large 21 ((n-21)/4) (Or.inl rfl)
    · have eq : n = 23+4*((n-23)/4) := by omega
      rw [eq]
      exact large 23 ((n-23)/4) (Or.inr rfl)

end SwapSchedules

theorem OMA.solution : OMA.R_mo_510979_R1_H1_R1.H2 := by
  intro p hp ho
  have h2 := hp.two_le
  have hodd3 : Odd (3 * p) := Odd.mul ⟨1, rfl⟩ ho
  obtain ⟨k, hk⟩ := ho
  exact SwapSchedules.all_witnesses (3 * p) hodd3 (by omega)
