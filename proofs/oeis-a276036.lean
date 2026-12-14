/-
SPDX-License-Identifier: Apache-2.0
Formal statement by Sudharsan Rajendiran (upstream commit ad77dc321c32659968049340462bad6b1967fee3).
Proof from @bufoproover (PR #201393, commit 5506b5607e98fd48f5206d10fb100523f7261e74).
Source: https://github.com/lefttosolve2/open-math-agents/blob/5506b5607e98fd48f5206d10fb100523f7261e74/proofs/oeis-a276036.lean
Changes: added source attribution and normalized line endings.
-/

import OMAStatements.S_oeis_a276036

open OMA.S_oeis_a276036 Finset

namespace OMA.A276036Proof

lemma q0 (r : ℕ) : moves (r+1) = moves r ++ List.replicate (r/2+1) (dir r) := by
  simp [moves, List.range_succ, List.flatMap_append]

lemma q1 {r s : ℕ} (h : r ≤ s) : ∃ l, moves s = moves r ++ l := by
  induction s, h using Nat.le_induction with
  | base => exact ⟨[], by simp⟩
  | succ s _ ih =>
    obtain ⟨l, hl⟩ := ih
    rw [q0, hl, List.append_assoc]
    exact ⟨_, rfl⟩

lemma q2 (r : ℕ) : r ≤ (moves r).length := by
  induction r with
  | zero => simp
  | succ r ih => rw [q0]; simp only [List.length_append, List.length_replicate]; omega

lemma q3 {n r : ℕ} (h : n ≤ (moves r).length) : pos n = ((moves r).take n).sum := by
  unfold pos
  by_cases hr : r ≤ 2*n+2
  · obtain ⟨l, hl⟩ := q1 hr
    rw [hl, List.take_append_of_le_length h]
  · obtain ⟨l, hl⟩ := q1 (show 2*n+2 ≤ r by omega)
    rw [hl, List.take_append_of_le_length (show n ≤ (moves (2*n+2)).length from (by omega : n ≤ 2*n+2).trans (q2 _))]

lemma q4 (k : ℕ) :
    moves (4*k+5) = moves (4*k+1) ++ List.replicate (2*k+1) (0,1) ++
      List.replicate (2*k+2) (-1,0) ++ List.replicate (2*k+2) (0,-1) ++
      List.replicate (2*k+3) (1,0) := by
  have d1 : dir (4*k+1) = (0,1) := by unfold dir; split_ifs <;> first | rfl | omega
  have d2 : dir (4*k+2) = (-1,0) := by unfold dir; split_ifs <;> first | rfl | omega
  have d3 : dir (4*k+3) = (0,-1) := by unfold dir; split_ifs <;> first | rfl | omega
  have d4 : dir (4*k+4) = (1,0) := by unfold dir; split_ifs <;> first | rfl | omega
  rw [show 4*k+5 = (4*k+4)+1 by omega, q0, q0, q0, q0, d1, d2, d3, d4]
  simp only [show (4*k+1)/2 = 2*k by omega, show (4*k+2)/2 = 2*k+1 by omega,
    show (4*k+3)/2 = 2*k+1 by omega, show (4*k+4)/2 = 2*k+2 by omega]

lemma q5 (k : ℕ) :
    (moves (4*k+1)).length = (2*k+1)^2 ∧ (moves (4*k+1)).sum = ((k:ℤ)+1,-(k:ℤ)) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 4*(k+1)+1 = 4*k+5 by omega, q4]
    constructor
    · simp only [List.length_append, List.length_replicate, ih.1]
      ring
    · simp only [List.sum_append, List.sum_replicate, ih.2]
      apply Prod.ext <;> simp <;> omega

set_option maxHeartbeats 1000000 in
lemma q6 (k n : ℕ) (h₁ : (2*k+1)^2 ≤ n) (h₂ : n ≤ (2*(k+1)+1)^2) :
    pos n =
      (let R : ℤ := (k:ℤ)+1
       let t : ℤ := ((n - (2*k+1)^2 : ℕ) : ℤ)
       if t < 2*R then (R, 1-R+t) else if t < 4*R then (3*R-1-t,R)
       else if t < 6*R then (-R,5*R-1-t) else (t-7*R+1,-R)) := by
  have hlen := (q5 (k+1)).1
  rw [show 4*(k+1)+1 = 4*k+5 by omega] at hlen
  have hd : (2*(k+1)+1)^2 = (2*k+1)^2 + 8*(k+1) := by ring
  have ht : n - (2*k+1)^2 ≤ 8*(k+1) := by omega
  rw [q3 (h₂.trans_eq hlen.symm), q4]
  simp only [List.append_assoc, List.take_append, List.length_replicate, List.take_replicate,
    (q5 k).1, List.sum_append, List.sum_replicate]
  rw [List.take_of_length_le ((q5 k).1.trans_le h₁), (q5 k).2]
  generalize n - (2*k+1)^2 = t at ht ⊢
  split_ifs <;> apply Prod.ext <;>
    simp only [Prod.smul_mk, Prod.fst_add, Prod.snd_add,
      nsmul_eq_mul, mul_zero, mul_one, mul_neg, add_zero, zero_add] <;>
    simp only [min_def] <;> split_ifs <;> omega

def q7 (n : ℕ) : ℕ := (Nat.sqrt n + 1) / 2

def q8 (r : ℕ) : ℕ := (2*r-1)^2

lemma q9 {a b : ℕ} (h : a ≤ b) : a^2 ≤ b^2 := by gcongr

lemma q10 {n : ℕ} (hn : n ≠ 0) :
    0 < q7 n ∧ q8 (q7 n) ≤ n ∧ n < (2 * q7 n + 1)^2 := by
  have hp : 0 < Nat.sqrt n := Nat.sqrt_pos.mpr (Nat.pos_of_ne_zero hn)
  have h₁ : 2 * q7 n - 1 ≤ Nat.sqrt n := by unfold q7; omega
  have h₂ : Nat.sqrt n + 1 ≤ 2 * q7 n + 1 := by unfold q7; omega
  exact ⟨by unfold q7; omega, (q9 h₁).trans (Nat.sqrt_le' n),
    (Nat.lt_succ_sqrt' n).trans_le (q9 h₂)⟩

lemma q11 {n r : ℕ} (hr : 0 < r) (h₁ : q8 r ≤ n)
    (h₂ : n < (2 * r + 1)^2) : q7 n = r := by
  have h₁' := Nat.le_sqrt'.mpr h₁
  have h₂' := Nat.sqrt_lt'.mpr h₂
  unfold q7
  omega

lemma q12 {i j : ℕ} (h : i ≤ j) : q7 i ≤ q7 j := by
  have := Nat.sqrt_le_sqrt h
  unfold q7
  omega

lemma q13 {r : ℕ} (hr : 0 < r) : (2*r+1)^2 = q8 r + 8*r := by
  unfold q8
  have hsc : ((2*r-1 : ℕ) : ℤ) = 2*(r : ℤ)-1 := by omega
  zify
  rw [hsc]
  ring

def q14 (r : ℕ) (south : Bool) : ℕ :=
  if r = 0 then 0 else q8 r + (if south then 7 * r - 1 else 3 * r - 1)

lemma q15 (r : ℕ) (s : Bool) : q7 (q14 r s) = r := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp [q14, q7]
  · have he := q13 (Nat.pos_of_ne_zero hr)
    cases s <;> simp [q14, hr] <;> apply q11 (Nat.pos_of_ne_zero hr) <;> omega

lemma q16 (n : ℕ) (hn : n ≠ 0) : pos n =
    (let R : ℤ := (q7 n : ℤ)
     let t : ℤ := ((n - q8 (q7 n) : ℕ) : ℤ)
     if t < 2*R then (R, 1-R+t) else if t < 4*R then (3*R-1-t,R)
     else if t < 6*R then (-R,5*R-1-t) else (t-7*R+1,-R)) := by
  obtain ⟨hp,h₁,h₂⟩ := q10 hn
  obtain ⟨k,hk⟩ : ∃ k, q7 n = k+1 := ⟨q7 n - 1, by omega⟩
  rw [hk] at h₁ h₂ ⊢
  simp only [q8, show 2*(k+1)-1 = 2*k+1 by omega, Nat.cast_add, Nat.cast_one] at h₁ ⊢
  exact q6 k n h₁ h₂.le

lemma q17 (r : ℕ) (s : Bool) :
    pos (q14 r s) = (0, if s then -(r : ℤ) else (r : ℤ)) := by
  rcases eq_or_ne r 0 with rfl | hr
  · cases s <;> rfl
  · have hi : q14 r s ≠ 0 := by cases s <;> simp [q14, hr] <;> omega
    rw [q16 _ hi, q15]
    cases s <;> simp [q14, hr] <;> split_ifs <;> apply Prod.ext <;> dsimp <;> omega

def q18 (y : ℤ) : ℕ := q14 y.natAbs (decide (y < 0))

lemma q19 (y : ℤ) : pos (q18 y) = (0,y) := by
  rw [q18, q17, Int.natCast_natAbs]
  by_cases hy : y < 0
  · simp [hy, abs_of_neg hy]
  · simp [hy, abs_of_nonneg (by omega : 0 ≤ y)]

lemma q20 (y : ℤ) : q7 (q18 y) = y.natAbs := q15 ..

lemma q21 (n : ℕ) : |(pos n).1| ≤ (q7 n : ℤ) ∧ |(pos n).2| ≤ (q7 n : ℤ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [pos, q7]
  · obtain ⟨hp, h₁,h₂⟩ := q10 hn
    rw [q13 hp] at h₂
    have ht : n - q8 (q7 n) < 8 * q7 n := by omega
    rw [q16 _ hn]
    dsimp only
    split_ifs <;> dsimp only <;> rw [abs_le, abs_le] <;> omega

lemma q22 {i : ℕ} {y : ℤ} (hi : i < q18 y) :
    |(pos i).1| ≤ |y| ∧ |(pos i).2| ≤ |y| := by
  have hb := q21 i
  have hr := q12 hi.le
  rw [q20] at hr
  have hc : (q7 i : ℤ) ≤ |y| := by rw [← Int.natCast_natAbs]; exact_mod_cast hr
  exact ⟨hb.1.trans hc, hb.2.trans hc⟩

lemma q23 {i : ℕ} {y : ℤ} (hi : i < q18 y) (hy : y ≠ 0)
    (he : (pos i).2 = y) :
    (0 < (pos i).1 ∧ 0 < y) ∨ ((pos i).1 < 0 ∧ y < 0) := by
  have hi₀ : i ≠ 0 := by
    rintro rfl
    simp [pos] at he
    exact hy he.symm
  obtain ⟨hp,h₁,h₂⟩ := q10 hi₀
  have hr := q12 hi.le
  rw [q20] at hr
  have hs := (q21 i).2
  rw [he, ← Int.natCast_natAbs] at hs
  have hra : q7 i = y.natAbs := by omega
  have hr' : (q7 i : ℤ) = |y| := by rw [hra, Int.natCast_natAbs]
  rw [q13 hp] at h₂
  have ht : i - q8 (q7 i) < 8 * q7 i := by omega
  rw [q16 _ hi₀] at he ⊢
  dsimp only at he ⊢
  by_cases h : y < 0
  · simp [q18, q14, h, ← hra, Nat.ne_of_gt hp] at hi
    rw [abs_of_neg h] at hr'
    split_ifs at he ⊢ <;> dsimp only at he ⊢ <;> omega
  · simp [q18, q14, h, ← hra, Nat.ne_of_gt hp] at hi
    rw [abs_of_nonneg (by omega : 0 ≤ y)] at hr'
    split_ifs at he ⊢ <;> dsimp only at he ⊢ <;> omega

lemma q24 (n : ℕ) : (tab n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [tab, ih]

lemma q25 {j n : ℕ} (h : j < n) : (tab n).getD j 0 = a j := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ h) with rfl | hj
    · rfl
    · rw [tab, List.getD_append _ _ _ _ (by rwa [q24]), ih hj]

def q26 (n : ℕ) : Set ℕ := {m | 0 < m ∧ ∀ j < n, SameLine (pos j) (pos n) → a j ≠ m}

lemma q27 (n : ℕ) : a n = sInf (q26 n) := by
  unfold a
  rw [tab]
  simp only [List.getD, List.getElem?_append, q24, lt_irrefl, if_false, Nat.sub_self,
    List.getElem?_cons_zero, Option.getD_some]
  congr 1
  ext m
  exact and_congr_right (fun _ => forall_congr' (fun j => forall_congr' (fun hj => by rw [← List.getD, q25 hj])))

lemma q28 (n : ℕ) : (q26 n).Nonempty := by
  let s := (Finset.range n).image a
  refine ⟨s.sup id + 1, by omega, ?_⟩
  intro j hj _ he
  have hmem : a j ∈ s := mem_image_of_mem a (mem_range.mpr hj)
  have hh : a j ≤ s.sup id := le_sup (f := id) hmem
  omega

lemma q29 {i j : ℕ} (hij : i < j) (h : SameLine (pos i) (pos j)) : a i ≠ a j := by
  rw [q27 j]
  exact (Nat.sInf_mem (q28 j)).2 i hij h

lemma q30 {i j : ℕ} (e : a i = a j) (h : SameLine (pos i) (pos j)) : i = j := by
  rcases lt_trichotomy i j with hij | hij | hij
  · exact (q29 hij h e).elim
  · exact hij
  · exact (q29 hij (by simpa only [SameLine, eq_comm] using h) e.symm).elim

lemma q31 {j m : ℕ} (hm : 0 < m) (h : m < a j) :
    ∃ i < j, SameLine (pos i) (pos j) ∧ a i = m := by
  rw [q27] at h
  have hn := Nat.notMem_of_lt_sInf h
  simpa [q26, hm] using hn

lemma q32 : Function.Injective (fun y : ℤ => a (q18 y)) := by
  intro y z h
  have he : q18 y = q18 z := q30 h (by simp [SameLine, q19])
  have h' := congrArg (fun n => (pos n).2) he
  simpa only [q19, Prod.snd] using h'

lemma q33 (m : ℕ) : ∃ b : ℕ, ∀ y : ℤ, (b:ℤ) < |y| → m < a (q18 y) := by
  classical
  let L := fun y : ℤ => a (q18 y)
  let s := (Finset.range (m+1)).preimage L q32.injOn
  refine ⟨s.sup Int.natAbs, fun y hy => ?_⟩
  by_contra hn
  change ¬ m < L y at hn
  have hy' : y ∈ s := Finset.mem_preimage.mpr (Finset.mem_range.mpr (by omega))
  have hh : y.natAbs ≤ s.sup Int.natAbs := Finset.le_sup hy'
  rw [← Int.natCast_natAbs] at hy
  omega

-- Columns, rows, and diagonals are separate resources for a fixed label.
def q34 (r c x : ℤ) : ℤ := max 0 (r - |x-c|)
def q35 (N y : ℤ) : ℤ := 8 * q34 (40*N) 0 y
def q36 (N x : ℤ) : ℤ := 18 * q34 (20*N) 0 x + 8 * q34 (5*N) (20*N) x + 8 * q34 (5*N) (-20*N) x
def q37 (N y : ℤ) : ℤ := 6 * q34 (20*N) 0 y
def q38 (N d : ℤ) : ℤ := 10 * q34 (16*N) 0 d
def q39 (N y : ℤ) : ℤ := if y = 0 then 640*N else 0

lemma q40 (r c x : ℤ) : 0 ≤ q34 r c x := le_max_left ..
lemma q41 (N y : ℤ) : 0 ≤ q35 N y := mul_nonneg (by decide) (q40 ..)
lemma q42 (N x : ℤ) : 0 ≤ q36 N x := by
  unfold q36
  have h₁ := q40 (20*N) 0 x
  have h₂ := q40 (5*N) (20*N) x
  have h₃ := q40 (5*N) (-20*N) x
  omega
lemma q43 (N y : ℤ) : 0 ≤ q37 N y := mul_nonneg (by decide) (q40 ..)
lemma q44 (N d : ℤ) : 0 ≤ q38 N d := mul_nonneg (by decide) (q40 ..)

lemma q45 (N y : ℤ) : q35 N y = max 0 (320*N-8*|y|) := by
  simp only [q35, q34, sub_zero, max_def]
  split_ifs <;> omega

lemma q46 {N : ℤ} (hN : 0 ≤ N) (y : ℤ) : q35 N y ≤ 320*N := by
  rw [q45]
  have := abs_nonneg y
  exact max_le (by omega) (by omega)

lemma q47 {N : ℤ} (hN : 0 ≤ N) (x : ℤ) :
    q36 N x = 9 * max 0 (40*N - 2*abs x) + max 0 (40*N - 4 * abs (40*N - 2 * abs x)) := by
  by_cases hx : 0 ≤ x
  · have hfar : 5*N - abs (x - (-20*N)) ≤ 0 := by rw [abs_of_nonneg (by omega)]; omega
    simp only [q36, q34, sub_zero, max_eq_left hfar, abs_of_nonneg hx, mul_zero, add_zero]
    by_cases h : x ≤ 20*N
    · rw [abs_of_nonpos (by omega : x - 20*N ≤ 0), abs_of_nonneg (by omega : 0 ≤ 40*N - 2*x)]
      simp only [max_def]; split_ifs <;> omega
    · rw [abs_of_nonneg (by omega : 0 ≤ x - 20*N), abs_of_nonpos (by omega : 40*N - 2*x ≤ 0)]
      simp only [max_def]; split_ifs <;> omega
  · have hfar : 5*N - abs (x - 20*N) ≤ 0 := by rw [abs_of_nonpos (by omega)]; omega
    simp only [q36, q34, sub_zero, max_eq_left hfar, abs_of_nonpos (by omega : x ≤ 0), mul_zero]
    by_cases h : -20*N ≤ x
    · rw [abs_of_nonneg (by omega : 0 ≤ x - (-20*N)), abs_of_nonneg (by omega : 0 ≤ 40*N - 2*(-x))]
      simp only [max_def]; split_ifs <;> omega
    · rw [abs_of_nonpos (by omega : x - (-20*N) ≤ 0), abs_of_nonpos (by omega : 40*N - 2*(-x) ≤ 0)]
      simp only [max_def]; split_ifs <;> omega

lemma q48 (N y : ℤ) : q37 N y = 3 * max 0 (40*N-2*|y|) := by
  simp only [q37, q34, sub_zero, max_def]; split_ifs <;> omega

lemma q49 (N d : ℤ) : q38 N d = max 0 (160*N-10*|d|) := by
  simp only [q38, q34, sub_zero, max_def]; split_ifs <;> omega

lemma q50 {N x z a : ℤ} (hN : 0 ≤ N) (ha : |a| = |x|+|z|) :
    q35 N a ≤ q36 N x + q37 N z := by
  rw [q45, q47 hN, q48, ha]
  have hu := abs_nonneg x
  have hv := abs_nonneg z
  generalize |x| = u at *
  generalize |z| = v at *
  by_cases h : 0 ≤ 40*N-2*u
  · rw [abs_of_nonneg h, max_eq_right h]
    simp only [max_def]; split_ifs <;> omega
  · rw [abs_of_nonpos (by omega : 40*N-2*u ≤ 0), max_eq_left (by omega : 40*N-2*u ≤ 0)]
    simp only [max_def]; split_ifs <;> omega

lemma q51 {N x z a : ℤ} (hN : 0 ≤ N) (huv : |x| ≤ |z|)
    (hd : |x-z| = |z| - |x|) (ha : |a| = |x|+|z|) :
    q35 N z + q35 N a ≤ q36 N x + q37 N z + q38 N (x-z) := by
  rw [q45, q45, q47 hN, q48, q49, hd, ha]
  have hun := abs_nonneg x
  generalize |x| = u at *
  generalize |z| = v at *
  by_cases h : 0 ≤ 40*N-2*u
  · rw [abs_of_nonneg h, max_eq_right h]
    simp only [max_def]; split_ifs <;> omega
  · rw [abs_of_nonpos (by omega : 40*N-2*u ≤ 0), max_eq_left (by omega : 40*N-2*u ≤ 0)]
    simp only [max_def]; split_ifs <;> omega

def q52 (x z : ℤ) : ℤ := if 0 < z then |x|+|z| else -(|x|+|z|)

lemma q53 (x z : ℤ) : |q52 x z| = |x|+|z| := by
  unfold q52
  have h := add_nonneg (abs_nonneg x) (abs_nonneg z)
  split_ifs <;> simp only [abs_neg, abs_of_nonneg h]

lemma q54 {x z y : ℤ} (hz : z ≠ 0) (hx' : |x| ≤ |y|) (hz' : |z| ≤ |y|)
    (h : y = z-x ∨ y = z+x) : y = q52 x z := by
  simp only [q52, abs_eq_max_neg, max_def] at *
  split_ifs at * <;> omega

lemma q55 {x z : ℤ} (h : (0<x ∧ 0<z) ∨ (x<0 ∧ z<0)) (h' : |x| ≤ |z|) :
    |x-z| = |z| - |x| := by
  simp only [abs_eq_max_neg, max_def] at *
  split_ifs at * <;> omega

lemma q56 (N a b : ℤ) :
    (∑ y ∈ ({a,b} : Finset ℤ), q35 N y) ≤ q35 N a + q35 N b := by
  by_cases h : a = b
  · subst b
    simp [q41]
  · simp [Finset.sum_insert (by simpa using h : a ∉ ({b} : Finset ℤ))]

lemma q57 {N x z : ℤ} (hN : 0 ≤ N) (s : Finset ℤ)
    (h : ∀ y ∈ s, y ≠ 0 ∧ (|x| ≤ |y| ∧ |z| ≤ |y|) ∧
      (z = y → (0<x ∧ 0<z) ∨ (x<0 ∧ z<0)) ∧ (y = z ∨ y = z-x ∨ y = z+x)) :
    (∑ y ∈ s, q35 N y) ≤ q36 N x + q37 N z + q38 N (x-z) + q39 N z := by
  have sub {t : Finset ℤ} (hs : s ⊆ t) : (∑ y ∈ s, q35 N y) ≤ ∑ y ∈ t, q35 N y :=
    sum_le_sum_of_subset_of_nonneg hs (fun y _ _ => q41 N y)
  have hn₁ := q42 N x
  have hn₂ := q43 N z
  have hn₃ := q44 N (x-z)
  by_cases hz : z = 0
  · have hs : s ⊆ ({-x,x} : Finset ℤ) := by
      intro y hy
      have hh := h y hy
      simp only [mem_insert, mem_singleton]
      omega
    have hh := (sub hs).trans (q56 N (-x) x)
    rw [q39, if_pos hz]
    have h₁ := q46 hN (-x)
    have h₂ := q46 hN x
    omega
  · let a := q52 x z
    have ha : |a| = |x|+|z| := q53 x z
    have hc : ∀ y ∈ s, y = z ∨ y = a := by
      intro y hy
      obtain ⟨_, ⟨hx',hz'⟩, _, he⟩ := h y hy
      rcases he with he | he
      · exact Or.inl he
      · exact Or.inr (q54 hz hx' hz' he)
    rw [q39, if_neg hz, add_zero]
    by_cases hr : z ∈ s
    · have hs : s ⊆ ({z,a} : Finset ℤ) := by
        intro y hy
        simpa using hc y hy
      have hh := h z hr
      exact ((sub hs).trans (q56 N z a)).trans
        (q51 hN hh.2.1.1 (q55 (hh.2.2.1 rfl) hh.2.1.1) ha)
    · have hs : s ⊆ ({a} : Finset ℤ) := by
        intro y hy
        rcases hc y hy with rfl | he
        · exact (hr hy).elim
        · simpa using he
      have hh := sub hs
      rw [sum_singleton] at hh
      have hd := q50 hN ha
      omega

lemma q58 (n : ℕ) (c : ℤ) :
    (∑ j ∈ Icc (c-(n:ℤ)) (c+(n:ℤ)), q34 n c j) = (n:ℤ)^2 := by
  induction n with
  | zero => simp [q34]
  | succ n ih =>
    push_cast
    let s := Icc (c-(n:ℤ)) (c+(n:ℤ))
    let a := c-((n:ℤ)+1)
    let b := c+((n:ℤ)+1)
    change (∑ j ∈ Icc a b, q34 ((n:ℤ)+1) c j) = _
    have he : Icc a b = insert a (insert b s) := by
      ext j
      simp only [a, b, s, mem_Icc, mem_insert]
      omega
    have hab : a ≠ b := by dsimp [a,b]; omega
    have ha : a ∉ s := by simp [a,s]; omega
    have hb : b ∉ s := by simp [b,s]
    have hta : q34 ((n:ℤ)+1) c a = 0 := by
      unfold q34 a
      rw [abs_of_nonpos (by omega)]
      omega
    have htb : q34 ((n:ℤ)+1) c b = 0 := by
      unfold q34 b
      rw [abs_of_nonneg (by omega)]
      omega
    rw [he, sum_insert (by simpa using And.intro hab ha), sum_insert hb, hta, htb, zero_add, zero_add]
    have hstep : ∀ j ∈ s, q34 ((n:ℤ)+1) c j = q34 n c j + 1 := by
      intro j hj
      have hj' : |j-c| ≤ (n:ℤ) := by
        have := mem_Icc.mp hj
        apply abs_le.mpr
        exact ⟨by omega, by omega⟩
      unfold q34
      rw [max_eq_right (by omega : 0 ≤ (n:ℤ)+1-|j-c|), max_eq_right (by omega : 0 ≤ (n:ℤ)-|j-c|)]
      omega
    rw [sum_congr rfl hstep, sum_add_distrib, ih, sum_const, nsmul_eq_mul, mul_one]
    change (n:ℤ)^2 + ((Icc (c-(n:ℤ)) (c+(n:ℤ))).card : ℤ) = _
    rw [Int.card_Icc_of_le _ _ (by omega)]
    ring

lemma q59 {r : ℤ} (hr : 0 ≤ r) (c : ℤ) :
    (∑ j ∈ Icc (c-r) (c+r), q34 r c j) = r^2 := by
  obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le hr
  exact q58 n c

lemma q60 {r : ℤ} (hr : 0 ≤ r) (c : ℤ) (s : Finset ℤ) :
    (∑ j ∈ s, q34 r c j) ≤ r^2 := by
  let t := Icc (c-r) (c+r)
  rw [← q59 hr c]
  calc
    _ = ∑ j ∈ s ∩ t, q34 r c j := by
      symm
      apply sum_subset inter_subset_left
      intro j hj hn
      have hn' : j ∉ t := fun hm => hn (mem_inter.mpr ⟨hj,hm⟩)
      have hn'' : ¬ |j-c| ≤ r := by
        rw [abs_le]
        simp only [t, mem_Icc] at hn'
        omega
      exact max_eq_left (by omega)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg inter_subset_right (fun j _ _ => q40 r c j)

lemma q61 {N : ℤ} (hN : 0 ≤ N) (s₁ s₂ s₃ : Finset ℤ) :
    (∑ x ∈ s₁, q36 N x) + (∑ z ∈ s₂, q37 N z) + (∑ d ∈ s₃, q38 N d) + (∑ z ∈ s₂, q39 N z)
      ≤ 12560*N^2 + 640*N := by
  have h₁ := q60 (by omega : 0 ≤ 20*N) 0 s₁
  have h₂ := q60 (by omega : 0 ≤ 5*N) (20*N) s₁
  have h₃ := q60 (by omega : 0 ≤ 5*N) (-20*N) s₁
  have h₄ := q60 (by omega : 0 ≤ 20*N) 0 s₂
  have h₅ := q60 (by omega : 0 ≤ 16*N) 0 s₃
  have h₆ : (∑ z ∈ s₂, q39 N z) ≤ 640*N := by
    unfold q39
    rw [Finset.sum_ite_eq']
    split_ifs <;> omega
  simp only [q36, q37, q38, sum_add_distrib, ← Finset.mul_sum]
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆]

lemma q62 {N b : ℤ} (hN : 0 ≤ N) (hb : 0 ≤ b) :
    12800*N^2 - (2*b+1)*(320*N) ≤
      ∑ y ∈ (Icc (-40*N) (40*N) \ Icc (-b) b), q35 N y := by
  let s := Icc (-40*N) (40*N)
  let t := Icc (-b) b
  have hs : (∑ y ∈ s, q35 N y) = 12800*N^2 := by
    have hh := q59 (by omega : 0 ≤ 40*N) 0
    simp only [zero_sub, zero_add] at hh
    simp only [q35, ← Finset.mul_sum, s, neg_mul, hh]
    ring
  have hst : (∑ y ∈ s \ t, q35 N y) + (∑ y ∈ s ∩ t, q35 N y) = ∑ y ∈ s, q35 N y := by
    have hd : s \ t = s \ (s ∩ t) := by ext y; simp
    rw [hd, sum_sdiff inter_subset_left]
  have ht : (∑ y ∈ s ∩ t, q35 N y) ≤ (2*b+1)*(320*N) := by
    calc
      _ ≤ ∑ y ∈ t, q35 N y := sum_le_sum_of_subset_of_nonneg inter_subset_right (fun y _ _ => q41 N y)
      _ ≤ ∑ _y ∈ t, 320*N := sum_le_sum (fun y _ => q46 hN y)
      _ = _ := by
        rw [sum_const, nsmul_eq_mul]
        dsimp [t]
        rw [Int.card_Icc_of_le _ _ (by omega)]
        ring
  change _ ≤ ∑ y ∈ s \ t, q35 N y
  linarith only [ht, hst, hs]

lemma q63 (m : ℕ) (hm : 0 < m) : ∃ i : ℕ, (pos i).1 = 0 ∧ a i = m := by
  classical
  by_contra hn
  obtain ⟨b,hb⟩ := q33 m
  let N : ℤ := 5*((b:ℤ)+1)
  have hN : 0 ≤ N := by dsimp [N]; omega
  let t := Icc (-40*N) (40*N) \ Icc (-(b:ℤ)) (b:ℤ)
  have ht : ∀ y ∈ t, (b:ℤ) < |y| := by
    intro y hy
    have hh := (mem_sdiff.mp hy).2
    rw [mem_Icc] at hh
    by_contra h
    exact hh (abs_le.mp (le_of_not_gt h))
  have hex : ∀ y : ℤ, ∃ i : ℕ, y ∈ t →
      i < q18 y ∧ SameLine (pos i) (pos (q18 y)) ∧ a i = m := by
    intro y
    by_cases hy : y ∈ t
    · obtain ⟨i,hi,hS,hL⟩ := q31 hm (hb y (ht y hy))
      exact ⟨i, fun _ => ⟨hi,hS,hL⟩⟩
    · exact ⟨0, fun h => (hy h).elim⟩
  choose f hf using hex
  let q := t.image f
  let X := fun i : ℕ => (pos i).1
  let Y := fun i : ℕ => (pos i).2
  let D := fun i => X i - Y i
  have hq : ∀ i ∈ q, a i = m := by
    intro i hi
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hi
    exact (hf y hy).2.2
  have hx0 : ∀ i ∈ q, X i ≠ 0 := fun i hi h => hn ⟨i,h,hq i hi⟩
  have hX : Set.InjOn X ↑q := fun _ hi _ hj h => q30 ((hq _ hi).trans (hq _ hj).symm) (Or.inl h)
  have hY : Set.InjOn Y ↑q := fun _ hi _ hj h => q30 ((hq _ hi).trans (hq _ hj).symm) (Or.inr (Or.inl h))
  have hD : Set.InjOn D ↑q := fun _ hi _ hj h => q30 ((hq _ hi).trans (hq _ hj).symm) (Or.inr (Or.inr (Or.inl h)))
  have hc : (∑ y ∈ t, q35 N y) ≤ ∑ i ∈ q, (q36 N (X i) + q37 N (Y i) + q38 N (D i) + q39 N (Y i)) := by
    rw [← sum_fiberwise_of_maps_to (t := q) (fun y hy => mem_image_of_mem f hy) (q35 N)]
    apply sum_le_sum
    intro i hi
    apply q57 hN
    intro y hy
    obtain ⟨hy,he⟩ := mem_filter.mp hy
    have hy₀ : y ≠ 0 := by
      intro hh
      have hh' := ht y hy
      rw [hh, abs_zero] at hh'
      omega
    obtain ⟨hI,hS,_⟩ := hf y hy
    rw [he, q19] at hS
    rw [he] at hI
    refine ⟨hy₀, q22 hI, ?_, ?_⟩
    · intro h
      have hh := q23 hI hy₀ h
      rwa [← h] at hh
    · have hh := hx0 i hi
      unfold SameLine at hS
      dsimp [X,Y] at hh ⊢
      omega
  have hbudget := q61 hN (q.image X) (q.image Y) (q.image D)
  rw [sum_image hX, sum_image hY, sum_image hD, sum_image hY] at hbudget
  simp only [sum_add_distrib] at hc
  have hlower := q62 hN (b := (b:ℤ)) (by omega)
  change 12800*N^2 - (2*(b:ℤ)+1)*(320*N) ≤ ∑ y ∈ t, q35 N y at hlower
  have hgap : 12560*N^2 + 640*N < 12800*N^2 - (2*(b:ℤ)+1)*(320*N) := by
    dsimp [N]
    nlinarith [sq_nonneg (b:ℤ), show (0:ℤ) ≤ b by omega]
  exact (not_lt_of_ge (hlower.trans (hc.trans hbudget))) hgap

end OMA.A276036Proof

open OMA.A276036Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a276036.main := by
  intro m hm
  obtain ⟨i,hi,he⟩ := q63 m hm
  exact ⟨i, ⟨hi,he⟩, fun j hj => q30 (hj.2.trans he.symm) (Or.inl (hj.1.trans hi.symm))⟩
