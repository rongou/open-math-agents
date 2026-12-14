import OMAStatements.S_mo_463359

/-!
# The subset sums of the maximal Fibonacci tree

Developed for @jarik1999 with OpenAI Codex, 1 December 2026.
Formal statement by @CydeWeys (Left to Solve PR 103909). An earlier proof
by @CydeWeys was posted in PR 104019 on 29 November 2026.

The binary words after a fixed prefix either begin with a left edge or continue
along the right spine. A complete level below the left child contributes an
interval of consecutive indices. The remaining indices recur at the right child.
-/

open OMA.S_mo_463359

namespace FibonacciSubsets

private def block (q d : ℕ) := List.range' (q * 2 ^ d) (2 ^ d)

private def row (q : ℕ) : ℕ → List ℕ
  | 0 => []
  | 1 => [q]
  | m + 2 => row (2 * q + 1) m ++ block (2 * q) m

private def top (q d : ℕ) := 2 ^ d * (q + 1)

private theorem top_succ (q d : ℕ) : top q (d + 1) = top (2*q+1) d := by
  simp only [top, pow_succ]
  ring

private theorem top_root (d : ℕ) : top 1 d = 2 ^ (d+1) := by
  simp [top, pow_succ]

private def oddForm (q n : ℕ) : List ℕ :=
  [top q n - 1] ++ (List.range' 1 n).flatMap fun i =>
    List.range' (top q (n+i) - 4^i) (4^i/2)

private def evenForm (q n : ℕ) : List ℕ :=
  [top q (n+1) - 2] ++ (List.range' 1 n).flatMap fun i =>
    List.range' (top q (n+1+i) - 2*4^i) (4^i)

private theorem four_pow (i : ℕ) : 4^i = 2^(2*i) := by
  rw [pow_mul]
  rfl

private theorem odd_last (q n : ℕ) :
    List.range' (top q (n+1+(1+n)) - 4^(1+n)) (4^(1+n)/2) =
      block (2*q) (2*n+1) := by
  have he : n+1+(1+n) = (2*n+1)+1 := by omega
  have hi : 2*(1+n) = (2*n+1)+1 := by omega
  rw [four_pow, he, hi]
  simp only [top, block, pow_succ]
  congr 1
  · ring_nf
    omega
  · omega

private theorem even_last (q n : ℕ) :
    List.range' (top q (n+1+1+(1+n)) - 2*4^(1+n)) (4^(1+n)) =
      block (2*q) (2*(n+1)) := by
  have he : n+1+1+(1+n) = 2*(n+1)+1 := by omega
  have hi : 2*(1+n) = 2*(n+1) := by omega
  rw [four_pow, he, hi]
  simp only [block, top, pow_succ]
  congr 1
  ring_nf
  omega

private theorem oddForm_succ (q n : ℕ) :
    oddForm q (n+1) = oddForm (2*q+1) n ++ block (2*q) (2*n+1) := by
  simp only [oddForm, List.range'_1_concat (s := 1) (n := n), List.flatMap_append,
    List.flatMap_singleton, List.append_assoc, odd_last]
  simp only [Nat.succ_add, top_succ]

private theorem evenForm_succ (q n : ℕ) :
    evenForm q (n+1) = evenForm (2*q+1) n ++ block (2*q) (2*(n+1)) := by
  simp only [evenForm, List.range'_1_concat (s := 1) (n := n), List.flatMap_append,
    List.flatMap_singleton, List.append_assoc, even_last]
  simp only [Nat.succ_add, top_succ]

private theorem row_odd (q n : ℕ) : row q (2*n+1) = oddForm q n := by
  induction n generalizing q with
  | zero => simp [row, oddForm, top]
  | succ n ih =>
    rw [show 2*(n+1)+1 = (2*n+1)+2 by omega, row, ih, oddForm_succ]

private theorem row_even (q n : ℕ) : row q (2*(n+1)) = evenForm q n := by
  induction n generalizing q with
  | zero =>
    simp [row, block, evenForm, top, Nat.mul_add]
  | succ n ih =>
    rw [show 2*(n+1+1) = 2*(n+1)+2 by omega, row, ih, evenForm_succ]

private theorem numbered (s h : ℕ) :
    ((List.range' 1 h).map fun j => s+j-1) = List.range' s h := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp only [List.getElem_map, List.getElem_range', Nat.one_mul]
    omega

private theorem indices_pos (m : ℕ) (hm : 0 < m) : indices m = row 1 m := by
  by_cases odd : m % 2 = 1
  · let n := m / 2
    have he : m = 2*n+1 := by dsimp [n]; omega
    rw [indices, if_pos odd, he, row_odd]
    simp only [oddForm, top_root, numbered]
    have hn : (2*n+1)/2 = n := by omega
    rw [hn]
  · let n := m / 2 - 1
    have he : m = 2*(n+1) := by dsimp [n]; omega
    rw [indices, if_neg odd, he, row_even]
    simp only [evenForm, top_root, numbered]
    have hn : 2*(n+1)/2 = n+1 := by omega
    rw [hn]
    simp

private def total (l : List ℕ) := (l.map b).sum

private theorem total_append (l r : List ℕ) : total (l ++ r) = total l + total r := by
  simp [total]

private theorem sum_one (f : ℕ → ℕ) (n : ℕ) :
    ((List.range' 1 n).map f).sum = ∑ i ∈ Finset.Icc 1 n, f i := by
  rw [← List.toFinset_range'_1_1, List.sum_toFinset f List.nodup_range']

private theorem total_blocks (l : List ℕ) (f : ℕ → List ℕ) :
    total (l.flatMap f) = (l.map fun i => total (f i)).sum := by
  induction l with
  | nil => rfl
  | cons i l ih => simp [List.flatMap_cons, total_append, ih]

private theorem c_indices (m : ℕ) : c m = total (indices m) := by
  unfold c indices
  split <;> simp only [total_append, total_blocks] <;>
    simp [total, List.map_map, Function.comp_def, sum_one]

/- A prefix acts on the two input registers by an affine function. The third
   coordinate keeps track of its constant term. -/
private structure Triple where
  x : ℚ
  y : ℚ
  z : ℚ

private theorem triple_eq {u v : Triple} (hx : u.x = v.x) (hy : u.y = v.y)
    (hz : u.z = v.z) : u = v := by
  cases u
  cases v
  congr

private def dot (p v : Triple) := p.x*v.x + p.y*v.y + p.z*v.z
private def plus (u v : Triple) : Triple := ⟨u.x+v.x, u.y+v.y, u.z+v.z⟩
private def left (v : Triple) : Triple := ⟨v.y+v.z, v.x+v.y, v.z⟩
private def right (v : Triple) : Triple := ⟨v.x+v.y, v.x+2*v.y+v.z, v.z⟩
private def leftCoeff (p : Triple) : Triple := ⟨p.y, p.x+p.y, p.x+p.z⟩
private def rightCoeff (p : Triple) : Triple := ⟨p.x+p.y, p.x+2*p.y, p.y+p.z⟩

private theorem dot_plus (p u v : Triple) : dot p (plus u v) = dot p u + dot p v := by
  simp only [dot, plus]
  ring

private theorem dot_left (p v : Triple) : dot (leftCoeff p) v = dot p (left v) := by
  simp only [dot, leftCoeff, left]
  ring

private theorem dot_right (p v : Triple) : dot (rightCoeff p) v = dot p (right v) := by
  simp only [dot, rightCoeff, right]
  ring

private def Represents (q : ℕ) (p : Triple) : Prop :=
  ∀ x y : ℕ, ((bLoop q (x,y)).2 : ℚ) = p.x*x + p.y*y + p.z

private theorem loop_left (q : ℕ) (hq : 0 < q) (s : ℕ × ℕ) :
    bLoop (2*q) s = bLoop q (bStep false s) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
  rw [show 2*(k+1) = (2*k+1)+1 by omega, bLoop]
  simp [show (2*k+1+1)/2 = k+1 by omega, show (2*k+1+1)%2 = 0 by omega]

private theorem loop_right (q : ℕ) (s : ℕ × ℕ) :
    bLoop (2*q+1) s = bLoop q (bStep true s) := by
  rw [bLoop]
  simp [show (2*q+1)/2 = q by omega, show (2*q+1)%2 = 1 by omega]

private theorem rep_left {q p} (hq : 0 < q) (hr : Represents q p) :
    Represents (2*q) (leftCoeff p) := by
  intro x y
  rw [loop_left q hq]
  change ((bLoop q (y+1,x+y)).2 : ℚ) = _
  rw [hr]
  push_cast
  simp only [leftCoeff]
  ring

private theorem rep_right {q p} (hr : Represents q p) : Represents (2*q+1) (rightCoeff p) := by
  intro x y
  rw [loop_right]
  change ((bLoop q (x+y,(y+1)+(x+y))).2 : ℚ) = _
  rw [hr]
  push_cast
  simp only [rightCoeff]
  ring

private theorem rep_root : Represents 1 ⟨1,2,1⟩ := by
  intro x y
  change ((bLoop (2*0+1) (x,y)).2 : ℚ) = _
  rw [loop_right, bLoop]
  change ((y+1+(x+y) : ℕ) : ℚ) = _
  push_cast
  ring

private theorem label {q p} (hr : Represents q p) : (b q : ℚ) = p.z := by
  simpa [b] using hr 0 0

private theorem block_split (q d : ℕ) : block q (d+1) = block (2*q) d ++ block (2*q+1) d := by
  have h₁ : q*2^(d+1) = 2*q*2^d := by rw [pow_succ]; ring
  have h₂ : 2^(d+1) = 2^d + 2^d := by rw [pow_succ]; omega
  have h₃ : 2*q*2^d+2^d = (2*q+1)*2^d := by ring
  unfold block
  rw [h₁, h₂, ← h₃, List.range'_append_1]

/- Closed forms for the three register totals. Only polynomial identities are
   needed to check their initial values and recurrences. -/
private def levelPoly (x y t : ℚ) : Triple :=
  ⟨(3*x^3-3*x^2*y+6*x*y^2+y^3-t)/5,
   (-x^3+6*x^2*y+3*x*y^2+3*y^3-3*t)/5, t⟩

private def rowPoly (x y t e : ℚ) : Triple :=
  ⟨(12*x^3-27*x^2*y+24*x*y^2-6*y^3+t+5*e)/15,
   (-2*x^3+7*x^2*y-4*x*y^2+y^3-t)/5, (t-e)/3⟩

private def levelVec (n : ℕ) := levelPoly (Nat.fib n) (Nat.fib (n+1)) (2^n)
private def rowVec (n : ℕ) := rowPoly (Nat.fib n) (Nat.fib (n+1)) (2^n) ((-1)^n)

private theorem level_step (n : ℕ) :
    levelVec (n+1) = plus (left (levelVec n)) (right (levelVec n)) := by
  apply triple_eq <;>
    simp only [levelVec, levelPoly, plus, left, right, Nat.fib_add_two, Nat.cast_add, pow_succ] <;> ring

private theorem row_step (n : ℕ) :
    rowVec (n+2) = plus (right (rowVec n)) (left (levelVec n)) := by
  apply triple_eq <;>
    simp only [rowVec, levelVec, rowPoly, levelPoly, plus, left, right,
      show n+2+1 = (n+1)+2 by omega, Nat.fib_add_two, Nat.cast_add, pow_succ] <;> ring

private theorem sum_block (d q : ℕ) (p : Triple) (hq : 0 < q) (hr : Represents q p) :
    (total (block q d) : ℚ) = dot p (levelVec d) := by
  induction d generalizing q p with
  | zero =>
    have hb : block q 0 = [q] := by simp [block]
    rw [hb]
    simpa [total, dot, levelVec, levelPoly] using label hr
  | succ d ih =>
    rw [block_split, total_append, Nat.cast_add, ih _ _ (by omega) (rep_left hq hr),
      ih _ _ (by omega) (rep_right hr), level_step, dot_plus, dot_left, dot_right]

private theorem sum_row (m q : ℕ) (p : Triple) (hq : 0 < q) (hr : Represents q p) :
    (total (row q m) : ℚ) = dot p (rowVec m) := by
  induction m using Nat.twoStepInduction generalizing q p with
  | zero => norm_num [row, total, dot, rowVec, rowPoly]
  | one => norm_num [row, total, dot, rowVec, rowPoly, label hr]
  | more m ih _ =>
    rw [row, total_append, Nat.cast_add, ih _ _ (by omega) (rep_right hr),
      sum_block _ _ _ (by omega) (rep_left hq hr), row_step, dot_plus, dot_right, dot_left]

private theorem cubic_sum (m : ℕ) : c m = a m := by
  by_cases hm : m = 0
  · subst m
    norm_num [c, a, b, bLoop]
  rw [c_indices, indices_pos m (by omega)]
  have h := sum_row m 1 _ (by decide) rep_root
  have hc : dot ⟨1,2,1⟩ (rowVec m) = (a m : ℚ) := by
    simp only [dot, rowVec, rowPoly, a, Nat.cast_mul, Nat.cast_pow]
    ring
  exact_mod_cast h.trans hc

/- Disjointness of the subtrees and uniqueness of the depth of a node. -/
private theorem in_block {q d k : ℕ} :
    k ∈ block q d ↔ q * 2^d ≤ k ∧ k < (q+1)*2^d := by
  simp [block, List.mem_range'_1, Nat.add_mul]

private theorem separated_levels {q k i j : ℕ} (hq : 0 < q) (hij : i < j)
    (hi : k ∈ block q i) (hj : k ∈ block q j) : False := by
  have h₁ : (q+1)*2^i ≤ q*2^(i+1) := calc
    (q+1)*2^i ≤ (q*2)*2^i := Nat.mul_le_mul_right _ (by omega)
    _ = q*2^(i+1) := by rw [pow_succ]; ring
  have h₂ : q*2^(i+1) ≤ q*2^j :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
  exact (not_lt_of_ge (h₁.trans (h₂.trans (in_block.mp hj).1))) (in_block.mp hi).2

private theorem depth_unique {q k i j : ℕ} (hq : 0 < q)
    (hi : k ∈ block q i) (hj : k ∈ block q j) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · exact (separated_levels hq h hi hj).elim
  · exact h
  · exact (separated_levels hq h hj hi).elim

private def Below (q k : ℕ) : Prop := ∃ d, k ∈ block q d

private theorem parent_left {q k d : ℕ} (h : k ∈ block (2*q) d) : k ∈ block q (d+1) := by
  rw [block_split, List.mem_append]
  exact Or.inl h

private theorem parent_right {q k d : ℕ} (h : k ∈ block (2*q+1) d) : k ∈ block q (d+1) := by
  rw [block_split, List.mem_append]
  exact Or.inr h

private theorem row_below {q k m : ℕ} (h : k ∈ row q m) : Below q k := by
  induction m using Nat.twoStepInduction generalizing q with
  | zero => simp [row] at h
  | one =>
    have he : k = q := by simpa [row] using h
    exact ⟨0, by simp [block, he]⟩
  | more m ih _ =>
    rw [row, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨d, hd⟩ := ih h
      exact ⟨d+1, parent_right hd⟩
    · exact ⟨m+1, parent_left h⟩

private theorem below_le {q k : ℕ} (h : Below q k) : q ≤ k := by
  obtain ⟨d, hd⟩ := h
  calc q = q*1 := by simp
       _ ≤ q*2^d := Nat.mul_le_mul_left _ Nat.one_le_two_pow
       _ ≤ k := (in_block.mp hd).1

private theorem different_branches {q k m d : ℕ} (hq : 0 < q)
    (hr : k ∈ row (2*q+1) m) (hl : k ∈ block (2*q) d) : False := by
  obtain ⟨e, he⟩ := row_below hr
  have h := depth_unique hq (parent_right he) (parent_left hl)
  have hed : e = d := by omega
  subst e
  exact (not_lt_of_ge (in_block.mp he).1) (in_block.mp hl).2

private theorem root_row {q n : ℕ} (hq : 0 < q) (h : q ∈ row q n) : n = 1 := by
  cases n with
  | zero => simp [row] at h
  | succ n =>
    cases n with
    | zero => rfl
    | succ n =>
      rw [row, List.mem_append] at h
      rcases h with h | h
      · have := below_le (row_below h)
        omega
      · have := below_le (show Below (2*q) q from ⟨_, h⟩)
        omega

private theorem unique_row {m n q k : ℕ} (hq : 0 < q)
    (hm : k ∈ row q m) (hn : k ∈ row q n) : m = n := by
  induction m using Nat.twoStepInduction generalizing q n with
  | zero => simp [row] at hm
  | one =>
    have he : k = q := by simpa [row] using hm
    subst k
    exact (root_row hq hn).symm
  | more m ih _ =>
    cases n with
    | zero => simp [row] at hn
    | succ n =>
      cases n with
      | zero =>
        have he : k = q := by simpa [row] using hn
        subst k
        exact root_row hq hm
      | succ n =>
        rw [row, List.mem_append] at hm hn
        rcases hm with hm | hm <;> rcases hn with hn | hn
        · have h := ih (q := 2*q+1) (by omega) hm hn
          omega
        · exact (different_branches hq hm hn).elim
        · exact (different_branches hq hn hm).elim
        · have h := depth_unique (by omega : 0 < 2*q) hm hn
          omega

private theorem row_nodup (q m : ℕ) (hq : 0 < q) : (row q m).Nodup := by
  induction m using Nat.twoStepInduction generalizing q with
  | zero => simp [row]
  | one => simp [row]
  | more m ih _ =>
    rw [row]
    apply List.Nodup.append (ih _ (by omega)) List.nodup_range'
    exact List.disjoint_left.mpr fun _ hr hl => different_branches hq hr hl

private theorem indices_nodup (m : ℕ) : (indices m).Nodup := by
  cases m with
  | zero => simp [indices]
  | succ m =>
    rw [indices_pos _ (by omega)]
    exact row_nodup _ _ (by decide)

private theorem zero_absent {m : ℕ} (hm : 0 < m) : 0 ∉ indices m := by
  rw [indices_pos m hm]
  intro h
  exact (by decide : ¬1 ≤ 0) (below_le (row_below h))

private theorem distinct_indices {m n : ℕ} (hne : m ≠ n) : (indices m).Disjoint (indices n) := by
  apply List.disjoint_left.mpr
  intro k hm hn
  by_cases hm0 : m = 0
  · subst m
    have hk : k = 0 := by simpa [indices] using hm
    exact zero_absent (by omega : 0 < n) (hk ▸ hn)
  by_cases hn0 : n = 0
  · subst n
    have hk : k = 0 := by simpa [indices] using hn
    exact zero_absent (by omega : 0 < m) (hk ▸ hm)
  rw [indices_pos m (by omega)] at hm
  rw [indices_pos n (by omega)] at hn
  exact hne (unique_row (by decide) hm hn)

private theorem all_nodup (M : ℕ) : ((List.range M).flatMap indices).Nodup := by
  apply List.nodup_flatMap.mpr
  exact ⟨fun m _ => indices_nodup m,
    (List.nodup_range (n := M)).imp fun h => distinct_indices h⟩

private theorem block_covered {q d k : ℕ} (hk : k ∈ block q d) : ∃ m, k ∈ row q m := by
  induction d generalizing q with
  | zero =>
    have he : k = q := by simpa [block] using hk
    exact ⟨1, by simp [row, he]⟩
  | succ d ih =>
    rw [block_split, List.mem_append] at hk
    rcases hk with hl | hr
    · exact ⟨d+2, by rw [row, List.mem_append]; exact Or.inr hl⟩
    · obtain ⟨m, hm⟩ := ih hr
      exact ⟨m+2, by rw [row, List.mem_append]; exact Or.inl hm⟩

/-- Each positive index occurs in exactly one of the original summation lists. -/
theorem unique_positive_index {k : ℕ} (hk : 0 < k) : ∃! m, k ∈ indices m := by
  have hlevel : k ∈ block 1 (Nat.log 2 k) := by
    apply in_block.mpr
    constructor
    · simpa using Nat.pow_log_le_self 2 hk.ne'
    · simpa [pow_succ, Nat.mul_comm] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) k
  obtain ⟨m, hm⟩ := block_covered hlevel
  have hp : 0 < m := by
    cases m with
    | zero => simp [row] at hm
    | succ => omega
  have hi : k ∈ indices m := by rwa [indices_pos m hp]
  refine ⟨m, hi, fun n hn => ?_⟩
  by_contra h
  exact List.disjoint_left.mp (distinct_indices h) hn hi

end FibonacciSubsets

theorem OMA.solution : type_of% @OMA.S_mo_463359.main :=
  ⟨FibonacciSubsets.cubic_sum, FibonacciSubsets.all_nodup⟩
