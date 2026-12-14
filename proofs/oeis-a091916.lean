import OMAStatements.S_oeis_a091916
import Mathlib

-- A091916. First solution: @eliayousf. Two largest products: @green87945.
-- Maximum formula: R. Knott (OEIS, 2020); recurrence: R. Stephan (2004).
namespace OddProducts
open Multiset OMA.S_oeis_a091916

-- Past b, each increment of three prepends another part 3.
def extend (b : ℕ) (f : ℕ → Multiset ℕ) (n : ℕ) :=
  let q := (n-b)/3
  replicate q 3 + f (n-3*q)

lemma shift (b f n) (h : b ≤ n) : extend b f (n+3) = 3 ::ₘ extend b f n := by
  unfold extend
  rw [show (n+3-b)/3 = (n-b)/3+1 by omega]
  dsimp only
  rw [show n+3-3*((n-b)/3+1) = n-3*((n-b)/3) by omega, replicate_succ, cons_add]

-- First and second places. A zero marks the missing second place for n < 3.
def B := extend 3 fun
  | 3 => {3}
  | 4 => {3,1}
  | 5 => {5}
  | n => replicate n 1

def R := extend 8 fun
  | 3 => {1,1,1}
  | 4 => {1,1,1,1}
  | 5 => {3,1,1}
  | 6 => {5,1}
  | 7 => {7}
  | 8 => {3,3,1,1}
  | 9 => {3,5,1}
  | 10 => {5,5}
  | n => 0 ::ₘ replicate n 1

lemma top (n) (h : 3 ≤ n) : B (n+3) = 3 ::ₘ B n := shift _ _ _ h
lemma second (n) (h : 8 ≤ n) : R (n+3) = 3 ::ₘ R n := shift _ _ _ h

lemma valid (n) : (B n).sum = n ∧ Odd (B n).prod ∧ (R n).prod < (B n).prod ∧
    (3 ≤ n → (R n).sum = n ∧ Odd (R n).prod) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h : n < 11
    · interval_cases n <;> decide +kernel
    obtain ⟨m,rfl⟩ : ∃ m, n = m+3 := ⟨n-3, by omega⟩
    obtain ⟨s,o,l,r⟩ := ih m (by omega)
    obtain ⟨t,p⟩ := r (by omega)
    simp [top m (by omega), second m (by omega), s, t, o, p, l,
      show Odd 3 by decide, Nat.add_comm]

-- When adjoining an odd part, either even the best falls below second,
-- or the two leaders land in the indicated positions (or drop out).
def ranking (n k : ℕ) : Prop :=
  k * (B n).prod < (R (n+k)).prod ∨
  k ≤ 7 ∧ (k ::ₘ B n = R (n+k) ∨ k ::ₘ B n = B (n+k)) ∧
    (k * (R n).prod < (R (n+k)).prod ∨ k ::ₘ R n = R (n+k))

lemma small (n k : ℕ) (hn : n < 11) (hk : k < 15) (h : Odd k) : ranking n k := by
  have table : ∀ i : Fin 11, ∀ j : Fin 7, ranking i (2*j.val+1) := by
    unfold ranking
    decide +kernel
  obtain ⟨j, rfl⟩ := h
  exact table ⟨n, hn⟩ ⟨j, by omega⟩

-- Raising n by three scales both products by three. For large parts,
-- lowering k by six costs less than the factor nine gained by two threes.
lemma rank (k n : ℕ) (h : Odd k) : ranking n k := by
  induction k using Nat.strong_induction_on generalizing n with
  | _ k ih =>
    by_cases hk : k < 15
    · induction n using Nat.strong_induction_on with
      | _ n ih' =>
        by_cases hn : n < 11
        · exact small n k hn hk h
        obtain ⟨m, rfl⟩ : ∃ m, n = m+3 := ⟨n-3, by omega⟩
        unfold ranking
        rw [Nat.add_right_comm m 3 k, top m (by omega), second m (by omega),
          top (m+k) (by omega), second (m+k) (by omega)]
        simpa [ranking, mul_left_comm k 3, cons_swap k 3] using ih' m (by omega)
    · have ho : Odd (k-6) := by obtain ⟨i, hi⟩ := h; exact ⟨i-3, by omega⟩
      rcases ih (k-6) (by omega) n ho with lt | ⟨bad, _⟩
      · left
        rw [show n+k = (n+(k-6)+3)+3 by omega, second _ (by omega),
          second _ (by omega), prod_cons, prod_cons]
        have := Nat.mul_le_mul_right (B n).prod (show k ≤ 9*(k-6) by omega)
        rw [mul_assoc] at this
        omega
      · omega

-- Every other partition lies strictly below R. This proves uniqueness
-- of both leaders, with order of the parts ignored.
lemma leaders (s : Multiset ℕ) (h : Odd s.prod) :
    s.prod < (R s.sum).prod ∨ s = R s.sum ∨ s = B s.sum := by
  induction s using Multiset.induction_on with
  | empty => right; right; decide +kernel
  | @cons k s ih =>
    rw [prod_cons, Nat.odd_mul] at h
    rw [prod_cons, sum_cons, add_comm k]
    have l := (valid s.sum).2.2.1
    have le : s.prod ≤ (B s.sum).prod := by
      rcases ih h.2 with t | t | t
      · omega
      · exact ((congrArg prod t).le).trans l.le
      · exact (congrArg prod t).le
    rcases rank k s.sum h.1 with lt | ⟨_, b, r⟩
    · exact .inl ((Nat.mul_le_mul_left k le).trans_lt lt)
    rcases ih h.2 with t | t | t
    · left
      apply (Nat.mul_lt_mul_of_pos_left t h.1.pos).trans_le
      rcases r with r | r
      · exact r.le
      · simpa using (congrArg prod r).le
    · rcases r with r | r
      · exact .inl (by rwa [congrArg prod t])
      · exact .inr (.inl ((congrArg (cons k) t).trans r))
    · right
      rwa [← t] at b

-- Exact relative size of the runner-up from eight onwards.
-- The three ratios are 5/9, 25/27 and 3/5 respectively.
lemma gap (n : ℕ) : 27 * (R n).prod ≤ 25 * (B n).prod ∧
    (8 ≤ n → 135 * (R n).prod =
      (if n%3 = 0 then 75 else if n%3 = 1 then 125 else 81) * (B n).prod) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h : n < 11
    · interval_cases n <;> decide +kernel
    obtain ⟨m,rfl⟩ : ∃ m, n = m+3 := ⟨n-3, by omega⟩
    obtain ⟨u,v⟩ := ih m (by omega)
    specialize v (by omega)
    rw [top m (by omega), second m (by omega), prod_cons, prod_cons,
      show (m+3)%3 = m%3 by omega]
    split_ifs at * <;> omega

lemma maximum (n : ℕ) : a n = (B n).prod := by
  obtain ⟨s, o, l, _⟩ := valid n
  unfold a
  apply le_antisymm
  · refine Finset.sup_le fun p hp => ?_
    have t := leaders p.parts (Finset.mem_filter.mp hp).2
    rw [p.parts_sum] at t
    rcases t with t | t | t
    · omega
    · rw [t]; exact l.le
    · rw [t]
  · let p : Nat.Partition n := ⟨B n, fun hx => by
        by_contra! hh
        have := o.pos
        have hz := prod_eq_zero (show 0 ∈ B n by simpa [Nat.eq_zero_of_le_zero hh] using hx)
        omega, s⟩
    exact Finset.le_sup (f := fun q : Nat.Partition n => q.parts.prod)
      (b := p) (by simp [p, o])

end OddProducts

open OddProducts in
theorem OMA.solution : type_of% @OMA.S_oeis_a091916.main := by
  intro n h
  rw [maximum, maximum, top n (by omega), Multiset.prod_cons]
