import OMAStatements.S_mo_63324
import Mathlib

-- Problem: mo-63324
-- Upstream: https://mathoverflow.net/questions/63324
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_63324
open OMA.S_mo_63324

lemma tri_twice (a : Nat) : 2 * tri a = a * (a + 1) := by
  obtain ⟨k, hk⟩ := Nat.even_mul_succ_self a
  unfold tri
  rw [hk]
  omega

lemma tri_succ (a : Nat) : tri (a + 1) = tri a + (a + 1) := by
  have h := tri_twice a
  have h' := tri_twice (a + 1)
  nlinarith

lemma le_tri (a : Nat) : a ≤ tri a := by
  induction a with
  | zero => simp [tri]
  | succ a ih => rw [tri_succ]; omega

lemma tri_sub_add (a b : Nat) (h : b ≤ a) :
    tri (a-b) + tri b ≤ tri a := by
  have h₁ := tri_twice a
  have h₂ := tri_twice b
  have h₃ := tri_twice (a-b)
  have ha : a = (a-b) + b := by omega
  have hp : 0 ≤ (a-b)*b := Nat.zero_le _
  -- Expand the square using the decomposition of a.
  have he := congrArg (fun x : Nat => x * (x + 1)) ha
  nlinarith

lemma tri_small (a : Nat) (h : a ≤ 1) : tri a = a := by
  interval_cases a <;> decide

lemma sum_congr (f g : Nat → Nat) (m : Nat)
    (h : ∀ k, k < m → f k = g k) : natSum f m = natSum g m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [natSum]
    rw [ih (fun k hk => h k (by omega)), h m (by omega)]

lemma sum_shift (f : Nat → Nat) (m : Nat) :
    natSum f (m+1) = f 0 + natSum (fun k => f (k+1)) m := by
  induction m with
  | zero => simp [natSum]
  | succ m ih => simp only [natSum] at *; omega

lemma sum_zero (f : Nat → Nat) (m : Nat) (h : ∀ k, k < m → f k = 0) :
    natSum f m = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [natSum, ih (fun k hk => h k (by omega)), h m (by omega), Nat.add_zero]

lemma get_out (T : List Nat) (j : Nat) (h : T.length ≤ j) : hsGet T j = 0 :=
  List.getD_eq_default T 0 h

lemma get_cons_zero (x : Nat) (T : List Nat) : hsGet (x::T) 0 = x := rfl

lemma get_cons_succ (x : Nat) (T : List Nat) (j : Nat) :
    hsGet (x::T) (j+1) = hsGet T j := rfl

lemma prefix_le (T : List Nat) (m : Nat) :
    natSum (hsGet T) m ≤ hsColength T := by
  induction m generalizing T with
  | zero => simp [natSum]
  | succ m ih =>
    cases T with
    | nil =>
      rw [sum_zero _ _ (fun k _ => get_out [] k (by simp))]
      exact Nat.zero_le _
    | cons x T =>
      rw [sum_shift, get_cons_zero]
      change x + natSum (hsGet T) m ≤ x + hsColength T
      exact Nat.add_le_add_left (ih T) x

lemma prefix_eq_tri (T : List Nat) (d : Nat)
    (h : ∀ j, j < d → hsGet T j = j+1) :
    natSum (hsGet T) d = tri d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [natSum, tri_succ, h d (by omega), ih (fun j hj => h j (by omega))]

lemma colength_ge_tri (T : List Nat) (d : Nat) (h : ValidHS T d) :
    tri d ≤ hsColength T := by
  rw [← prefix_eq_tri T d h.2.1]
  exact prefix_le T d

lemma order_le_length (T : List Nat) (d : Nat) (h : ValidHS T d) : d ≤ T.length := by
  by_contra hn
  have he := h.2.1 T.length (by omega)
  rw [get_out T T.length le_rfl] at he
  omega

lemma before_order (T : List Nat) (d : Nat) (h : ValidHS T d) :
    hsGet T (d-1) = d := by
  rw [h.2.1 _ (by have := h.1; omega)]
  have := h.1
  omega

lemma monotone_from (T : List Nat) (d : Nat) (h : ValidHS T d) (k : Nat) :
    hsGet T (d+k) ≤ hsGet T (d+k-1) := by
  cases k with
  | zero =>
    simp only [Nat.add_zero]
    rw [before_order T d h]
    exact h.2.2.1
  | succ k =>
    rw [show d + (k+1) - 1 = d+k by omega]
    exact h.2.2.2.1 (d+k) (Nat.le_add_right d k)

lemma sum_bounds (t : Nat → Nat) (h : ∀ k, t (k+1) ≤ t k) (m : Nat) :
    t 0 ≤ natSum (fun k => tri (t k - t (k+1))) m + t m ∧
    natSum (fun k => tri (t k - t (k+1))) m + tri (t m) ≤ tri (t 0) := by
  induction m with
  | zero => simp [natSum]
  | succ m ih =>
    simp only [natSum]
    have hm := h m
    have hlow := le_tri (t m - t (m+1))
    have hhigh := tri_sub_add (t m) (t (m+1)) hm
    omega

lemma sum_exact (t : Nat → Nat) (h : ∀ k, t (k+1) ≤ t k)
    (h' : ∀ k, t k - t (k+1) ≤ 1) (m : Nat) :
    natSum (fun k => tri (t k - t (k+1))) m + t m = t 0 := by
  induction m with
  | zero => simp [natSum]
  | succ m ih =>
    simp only [natSum, tri_small _ (h' m)]
    have hm := h m
    omega

lemma defect_bounds (T : List Nat) (d : Nat) (h : ValidHS T d) :
    d ≤ hsDefect T d ∧ hsDefect T d ≤ tri d := by
  let t := fun k => hsGet T (d+k-1)
  have hm : ∀ k, t (k+1) ≤ t k := by
    intro k
    dsimp [t]
    exact monotone_from T d h k
  have hsum := sum_bounds t hm (T.length + 1 - d)
  have hstart : t 0 = d := before_order T d h
  have hend : t (T.length + 1 - d) = 0 := by
    dsimp [t]
    exact get_out T _ (by have := order_le_length T d h; omega)
  have he : hsDefect T d = natSum (fun k => tri (t k - t (k+1))) (T.length+1-d) := by
    unfold hsDefect
    apply sum_congr
    intro k _
    dsimp [hsJump, t]
  rw [hstart, hend] at hsum
  rw [he]
  simpa [tri] using hsum

lemma defect_eq_of_small (T : List Nat) (d : Nat) (h : ValidHS T d)
    (hj : ∀ k, hsJump T (d+k) ≤ 1) : hsDefect T d = d := by
  let t := fun k => hsGet T (d+k-1)
  have hm : ∀ k, t (k+1) ≤ t k := by
    intro k
    dsimp [t]
    exact monotone_from T d h k
  have hj' : ∀ k, t k - t (k+1) ≤ 1 := by
    intro k
    dsimp [t]
    exact hj k
  have hsum := sum_exact t hm hj' (T.length + 1 - d)
  have hstart : t 0 = d := before_order T d h
  have hend : t (T.length + 1 - d) = 0 := by
    dsimp [t]
    exact get_out T _ (by have := order_le_length T d h; omega)
  have he : hsDefect T d = natSum (fun k => tri (t k - t (k+1))) (T.length+1-d) := by
    unfold hsDefect
    apply sum_congr
    intro k _
    dsimp [hsJump, t]
  rw [hstart, hend, Nat.add_zero] at hsum
  exact he.trans hsum

lemma universal (T : List Nat) (d : Nat) (h : ValidHS T d) :
    d ≤ hsDefect T d ∧ hsDefect T d ≤ hsColength T ∧
    hsDim T d ≤ hsColength T - 1 ∧
    (hsDim T d = hsColength T - 1 ↔ d = 1) := by
  obtain ⟨hl, hu⟩ := defect_bounds T d h
  have hc := colength_ge_tri T d h
  have hd := h.1
  unfold hsDim
  refine ⟨hl, hu.trans hc, by omega, ?_⟩
  constructor
  · omega
  · rintro rfl
    have ht : tri 1 = 1 := rfl
    omega

lemma small_order (T : List Nat) (d : Nat) (h : ValidHS T d)
    (hc : hsColength T ≤ 2) : d = 1 := by
  have hb := colength_ge_tri T d h
  have hd := h.1
  by_contra hn
  obtain ⟨k, rfl⟩ : ∃ k, d = k+2 := ⟨d-2, by omega⟩
  rw [show k+2 = (k+1)+1 by omega, tri_succ, tri_succ] at hb
  omega


lemma colength_zero_nil (T : List Nat) (h : ∀ x ∈ T, 0 < x)
    (hc : hsColength T = 0) : T = [] := by
  cases T with
  | nil => rfl
  | cons x xs =>
    have hp := h x (by simp)
    simp only [hsColength] at hc
    omega

lemma three_unique (T : List Nat) (d : Nat) (h : ValidHS T d)
    (hd : 2 ≤ d) (hc : hsColength T = 3) : T = [1,2] ∧ d = 2 := by
  have hb := colength_ge_tri T d h
  have hd' : d = 2 := by
    obtain ⟨k, rfl⟩ : ∃ k, d = k+2 := ⟨d-2, by omega⟩
    rw [show k+2 = (k+1)+1 by omega, tri_succ, tri_succ] at hb
    omega
  subst d
  have h0 := h.2.1 0 (by decide)
  have h1 := h.2.1 1 (by decide)
  have hm := order_le_length T 2 h
  cases T with
  | nil => simp at hm
  | cons a T =>
    cases T with
    | nil => simp at hm
    | cons b T =>
      change a = 1 at h0
      change b = 2 at h1
      subst a
      subst b
      simp only [hsColength] at hc
      have ht : T = [] := colength_zero_nil T (fun x hx => h.2.2.2.2 x (by simp [hx])) (by omega)
      simp [ht]

lemma rep_get (k j : Nat) : hsGet (List.replicate k 1) j = if j < k then 1 else 0 := by
  by_cases hj : j < k
  · rw [if_pos hj]
    exact List.getD_replicate 1 hj
  · rw [if_neg hj]
    apply get_out
    simpa using Nat.le_of_not_gt hj

lemma seq_get (k j : Nat) :
    hsGet (1 :: 2 :: List.replicate k 1) (j+2) = if j < k then 1 else 0 := by
  exact rep_get k j

lemma seq_valid (k : Nat) : ValidHS (1 :: 2 :: List.replicate k 1) 2 := by
  refine ⟨by decide, ?_, ?_, ?_, ?_⟩
  · intro j hj
    interval_cases j <;> rfl
  · rw [show (2 : Nat) = 0+2 by rfl, seq_get]
    split <;> decide
  · intro j hj
    obtain ⟨i, rfl⟩ : ∃ i, j = i+2 := ⟨j-2, by omega⟩
    rw [show i+2+1 = (i+1)+2 by omega, seq_get, seq_get]
    split <;> split <;> omega
  · intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | rfl | hx
    · decide
    · decide
    · have hx' := List.eq_of_mem_replicate hx
      omega

lemma rep_colength (k : Nat) : hsColength (List.replicate k 1) = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, hsColength, ih, Nat.add_comm]

lemma seq_colength (k : Nat) : hsColength (1 :: 2 :: List.replicate k 1) = k+3 := by
  simp only [hsColength, rep_colength]
  omega

lemma seq_jumps (k : Nat) (hk : 1 ≤ k) (j : Nat) :
    hsJump (1 :: 2 :: List.replicate k 1) (2+j) ≤ 1 := by
  cases j with
  | zero =>
    change 2 - hsGet (1 :: 2 :: List.replicate k 1) (0+2) ≤ 1
    rw [seq_get, if_pos (by omega)]
  | succ j =>
    unfold hsJump
    rw [show 2+(j+1)-1 = j+2 by omega, show 2+(j+1) = (j+1)+2 by omega, seq_get, seq_get]
    split <;> split <;> omega

lemma seq_defect (k : Nat) (hk : 1 ≤ k) :
    hsDefect (1 :: 2 :: List.replicate k 1) 2 = 2 :=
  defect_eq_of_small _ _ (seq_valid k) (seq_jumps k hk)

lemma staircase_count (n j : Nat) (hn : 4 ≤ n) :
    staircaseDegCount n j = hsGet (brianconSeq n) j := by
  cases j with
  | zero =>
    have h : 0 < n-1 := by omega
    simp [staircaseDegCount, natSum, h, brianconSeq, hsGet]
  | succ j =>
    cases j with
    | zero =>
      have h : 1 < n-1 := by omega
      simp [staircaseDegCount, natSum, h, brianconSeq, hsGet]
    | succ i =>
      let j := i+2
      have hj : 2 ≤ j := by dsimp [j]; omega
      change staircaseDegCount n j = hsGet (brianconSeq n) j
      unfold staircaseDegCount
      rw [natSum, sum_zero _ j]
      · simp only [Nat.sub_self, true_and, Nat.zero_add]
        simp only [Nat.zero_ne_one, and_false, or_false]
        change (if j < n-1 then 1 else 0) = hsGet (1 :: 2 :: List.replicate (n-3) 1) (i+2)
        rw [seq_get]
        have he : j < n-1 ↔ i < n-3 := by dsimp [j]; omega
        simp only [he]
      · intro a ha
        apply if_neg
        omega

end OMA.Aux_mo_63324

open OMA.S_mo_63324 OMA.Aux_mo_63324 in
theorem OMA.solution : type_of% @OMA.S_mo_63324.main := by
  refine ⟨universal, small_order, ?_, ?_, ?_⟩
  · refine ⟨seq_valid 0, rfl, rfl, rfl, ?_⟩
    intro T d h hd hc
    obtain ⟨rfl, rfl⟩ := three_unique T d h hd hc
    exact ⟨rfl, rfl, rfl, rfl⟩
  · intro n hn
    have hv : ValidHS (brianconSeq n) 2 := seq_valid (n-3)
    have hc : hsColength (brianconSeq n) = n := by
      unfold brianconSeq
      rw [seq_colength]
      omega
    have hd : hsDefect (brianconSeq n) 2 = 2 := seq_defect (n-3) (by omega)
    refine ⟨hv, hc, ?_, ?_, ?_⟩
    · unfold hsDim
      rw [hc, hd]
    · unfold hsCodim hsDim
      rw [hc, hd]
      omega
    · intro T d h hd' hc'
      have hb := (defect_bounds T d h).1
      unfold hsCodim hsDim
      rw [hc']
      omega
  · intro n hn
    refine ⟨?_, ?_, fun j => staircase_count n j hn⟩
    · intro a a' b b' ha hb h
      unfold InStaircase at *
      simp only at *
      rcases h with ⟨h1,h2⟩ | ⟨h1,h2⟩
      · left
        exact ⟨by omega, by omega⟩
      · by_cases h0 : b' = 0
        · left
          exact ⟨h0, by omega⟩
        · right
          exact ⟨by omega, by omega⟩
    · intro a b
      unfold InStaircase
      simp only
      omega
