import OMAStatements.S_oeis_a101900
import Mathlib

namespace OMA.Aux101900
open OMA.S_oeis_a101900
open Finset


/-- active positions of a bit word -/
def A (x : List Bool) : Finset ℕ := (range x.length).filter (fun s => x.getD s false = true)

/-- the move at slot s -/
def mv (x : List Bool) (s : ℕ) : List Bool := List.replicate s true ++ false :: x.drop s

def P : List Bool → ℕ → ℕ
  | _, 0 => 1
  | x, m+1 => ∑ s ∈ A x, P (mv x s) m

def ones (L : ℕ) : List Bool := List.replicate L true

/-- r moves and j resets (reset = all ones of same length) from w -/
def B : List Bool → ℕ → ℕ → ℕ
  | w, 0, r => P w r
  | w, j+1, 0 => B (ones w.length) j 0
  | w, j+1, r+1 => B (ones w.length) j (r+1) + ∑ s ∈ A w, B (mv w s) (j+1) r
termination_by _ j r => j + r

theorem P_zero (x : List Bool) : P x 0 = 1 := rfl
theorem P_succ (x : List Bool) (m : ℕ) : P x (m+1) = ∑ s ∈ A x, P (mv x s) m := rfl


theorem B_zero (w : List Bool) (r : ℕ) : B w 0 r = P w r := by rw [B]
theorem B_succ_zero (w : List Bool) (j : ℕ) : B w (j+1) 0 = B (ones w.length) j 0 := by rw [B]
theorem B_succ_succ (w : List Bool) (j r : ℕ) :
    B w (j+1) (r+1) = B (ones w.length) j (r+1) + ∑ s ∈ A w, B (mv w s) (j+1) r := by rw [B]

theorem mem_A (x : List Bool) (s : ℕ) : s ∈ A x ↔ s < x.length ∧ x.getD s false = true := by
  simp [A]

theorem length_mv (x : List Bool) (s : ℕ) (h : s < x.length) : (mv x s).length = x.length + 1 := by
  simp [mv]; omega

theorem length_ones (L : ℕ) : (ones L).length = L := by simp [ones]

theorem sum_A_append (w v : List Bool) (f : ℕ → ℕ) :
    ∑ s ∈ A (w ++ v), f s = ∑ s ∈ A w, f s + ∑ s ∈ A v, f (w.length + s) := by
  simp only [A, Finset.sum_filter, List.length_append, Finset.sum_range_add]
  congr 1
  · apply Finset.sum_congr rfl; intro s hs
    rw [Finset.mem_range] at hs
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hs]
  · apply Finset.sum_congr rfl; intro s _
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right _ _)]

theorem mv_append_left (w v : List Bool) (s : ℕ) (h : s < w.length) :
    mv (w ++ v) s = mv w s ++ v := by
  simp [mv, List.drop_append_of_le_length (Nat.le_of_lt h)]

theorem mv_append_right (w v : List Bool) (s : ℕ) :
    mv (w ++ v) (w.length + s) = ones w.length ++ mv v s := by
  simp only [mv, ones, List.replicate_add, List.drop_length_add_append, List.append_assoc, List.cons_append]

theorem B_zero_right (w : List Bool) (j : ℕ) : B w j 0 = 1 := by
  induction j generalizing w with
  | zero => rw [B_zero]; rfl
  | succ j ih => rw [B_succ_zero, ih]

theorem B_succ_right (w : List Bool) (j r : ℕ) :
    B w j (r+1) = (if j = 0 then 0 else B (ones w.length) (j-1) (r+1))
      + ∑ s ∈ A w, B (mv w s) j r := by
  cases j with
  | zero => simp [B_zero, P_succ]
  | succ j => simp [B_succ_succ]

theorem decomp (m : ℕ) (w v : List Bool) :
    P (w ++ v) m = ∑ j ∈ range (m+1), P v j * B w j (m-j) := by
  induction m generalizing w v with
  | zero => simp [P_zero, B_zero_right]
  | succ m ih =>
    rw [P_succ, sum_A_append]
    have h1 : ∑ s ∈ A w, P (mv (w ++ v) s) m
        = ∑ s ∈ A w, ∑ j ∈ range (m+1), P v j * B (mv w s) j (m-j) := by
      apply Finset.sum_congr rfl; intro s hs
      rw [mv_append_left w v s ((mem_A _ _).1 hs).1, ih]
    have h2 : ∑ s ∈ A v, P (mv (w ++ v) (w.length + s)) m
        = ∑ j ∈ range (m+1), P v (j+1) * B (ones w.length) j (m-j) := by
      simp_rw [mv_append_right, ih]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro j _
      rw [P_succ, Finset.sum_mul]
    have h3 : ∑ j ∈ range (m+1+1), P v j * B w j (m+1-j)
        = ∑ j ∈ range (m+1), P v j * (if j = 0 then 0 else B (ones w.length) (j-1) (m-j+1))
          + ∑ s ∈ A w, ∑ j ∈ range (m+1), P v j * B (mv w s) j (m-j) + P v (m+1) := by
      rw [Finset.sum_range_succ, Nat.sub_self, B_zero_right, mul_one]
      congr 1
      rw [Finset.sum_comm (s := A w), ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro j hj
      have : m + 1 - j = (m - j) + 1 := by have := Finset.mem_range.1 hj; omega
      rw [this, B_succ_right, mul_add, Finset.mul_sum]
    have h4 : ∑ j ∈ range (m+1), P v j * (if j = 0 then 0 else B (ones w.length) (j-1) (m-j+1))
        + P v (m+1) = ∑ j ∈ range (m+1), P v (j+1) * B (ones w.length) j (m-j) := by
      rw [Finset.sum_range_succ', Finset.sum_range_succ (fun j => P v (j+1) * B (ones w.length) j (m-j)),
        Nat.sub_self, B_zero_right]
      simp only [↓reduceIte, mul_zero, add_zero, mul_one, Nat.add_one_ne_zero, Nat.add_sub_cancel]
      congr 1
      apply Finset.sum_congr rfl; intro i hi
      have := Finset.mem_range.1 hi
      have e : m - (i+1) + 1 = m - i := by omega
      simp [e]
    rw [h1, h2, h3, add_comm (∑ s ∈ A w, _), add_assoc, add_comm (∑ s ∈ A w, _), ← add_assoc, h4]

theorem lr_aux (j : ℕ)
    (H : ∀ L r, B (ones L) j (r+1) = ∑ i ∈ range (r+1),
        (if j = 0 then 0 else B (ones L) (j-1) (i+1)) * P (ones (L + (i+1))) (r - i)
        + P (ones L) (r+1)) :
    ∀ r w, B w (j+1) r = ∑ i ∈ range (r+1), B w j i * P (ones (w.length + i)) (r - i) := by
  intro r
  induction r with
  | zero => intro w; simp [B_zero_right, P_zero]
  | succ r ih =>
    intro w
    rw [B_succ_succ, H, Finset.sum_range_succ' (fun i => B w j i * P (ones (w.length + i)) (r + 1 - i)),
      add_zero, B_zero_right, one_mul]
    have h1 : ∑ s ∈ A w, B (mv w s) (j+1) r
        = ∑ i ∈ range (r+1), (∑ s ∈ A w, B (mv w s) j i) * P (ones (w.length + (i+1))) (r - i) := by
      have : ∀ s ∈ A w, B (mv w s) (j+1) r
          = ∑ i ∈ range (r+1), B (mv w s) j i * P (ones (w.length + (i+1))) (r - i) := by
        intro s hs
        rw [ih, length_mv w s ((mem_A _ _).1 hs).1]
        apply Finset.sum_congr rfl; intro i _
        rw [show w.length + 1 + i = w.length + (i+1) by omega]
      rw [Finset.sum_congr rfl this, Finset.sum_comm]
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.sum_mul]
    rw [h1]
    have h2 : ∑ i ∈ range (r+1), B w j (i+1) * P (ones (w.length + (i+1))) (r + 1 - (i+1))
        = ∑ i ∈ range (r+1), (if j = 0 then 0 else B (ones w.length) (j-1) (i+1))
            * P (ones (w.length + (i+1))) (r - i)
          + ∑ i ∈ range (r+1), (∑ s ∈ A w, B (mv w s) j i) * P (ones (w.length + (i+1))) (r - i) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _
      rw [B_succ_right, add_mul, show r + 1 - (i+1) = r - i by omega]
    rw [h2, Nat.sub_zero]
    omega

theorem last_reset (j r : ℕ) (w : List Bool) :
    B w (j+1) r = ∑ i ∈ range (r+1), B w j i * P (ones (w.length + i)) (r - i) := by
  induction j generalizing r w with
  | zero =>
    apply lr_aux 0 _ r w
    intro L r
    simp [B_zero]
  | succ j ih =>
    apply lr_aux (j+1) _ r w
    intro L r
    rw [ih, Finset.sum_range_succ', length_ones, B_zero_right, one_mul, add_zero]
    simp only [Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel]
    congr 1
    apply Finset.sum_congr rfl; intro i _
    rw [show r + 1 - (i+1) = r - i by omega]

theorem ones_succ (k : ℕ) : ones (k+1) = [true] ++ ones k := by
  simp [ones, List.replicate_succ]

theorem B_one (r j : ℕ) : B [true] j r = P (ones (j+1)) r := by
  induction r using Nat.strong_induction_on generalizing j with
  | _ r ihr =>
    induction j with
    | zero => rw [B_zero]; rfl
    | succ j ihj =>
      rw [last_reset, ones_succ, decomp]
      apply Finset.sum_congr rfl; intro i hi
      have hi' := Finset.mem_range.1 hi
      have e1 : B [true] j i = P (ones (j+1)) i := by
        rcases Nat.lt_or_ge i r with h | h
        · exact ihr i h j
        · have : i = r := by omega
          subst this; exact ihj
      have e2 : B [true] i (r - i) = P (ones (i+1)) (r - i) := by
        rcases Nat.eq_zero_or_pos i with h | h
        · subst h; rw [B_zero]; rfl
        · exact ihr (r - i) (by omega) i
      rw [e1, e2]
      simp [Nat.add_comm]

theorem identA (k m : ℕ) :
    P (ones (k+1)) m = ∑ j ∈ range (m+1), P (ones k) j * P (ones (j+1)) (m-j) := by
  rw [ones_succ, decomp]
  apply Finset.sum_congr rfl; intro j _
  rw [B_one]

theorem A_true_cons (w : List Bool) : A (true :: w) = insert 0 (A (false :: w)) := by
  ext s; cases s <;> simp [A]

theorem zero_not_mem_A_false (w : List Bool) : 0 ∉ A (false :: w) := by
  simp [A]

theorem mv_cons_eq (b c : Bool) (w : List Bool) (s : ℕ) (hs : s ≠ 0) :
    mv (b :: w) s = mv (c :: w) s := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs
  simp [mv]

theorem P_true_succ (w : List Bool) (m : ℕ) :
    P (true :: w) (m+1) = P (false :: true :: w) m + P (false :: w) (m+1) := by
  rw [P_succ, P_succ, A_true_cons, sum_insert (zero_not_mem_A_false w)]
  congr 1
  apply sum_congr rfl
  intro s hs
  rw [mv_cons_eq true false w s (by rintro rfl; exact zero_not_mem_A_false w hs)]

theorem P_false_succ (m : ℕ) : P [false] (m+1) = 0 := by
  rw [P_succ]
  have : A [false] = ∅ := by decide
  rw [this, sum_empty]

theorem ones_succ_cons (k : ℕ) : ones (k+1) = true :: ones k := by
  simp [ones, List.replicate_succ]

theorem f_formula (m : ℕ) : ∀ k : ℕ,
    (P (false :: ones k) m : ℤ) =
      ∑ i ∈ range (m+1), (-1:ℤ)^i * (P (ones (k+1+i)) (m-i) : ℤ) := by
  induction m with
  | zero => intro k; simp [P_zero]
  | succ m ih =>
    intro k
    have h1 := P_true_succ (ones k) m
    rw [← ones_succ_cons] at h1
    have h2 : (P (false :: ones k) (m+1) : ℤ) =
        (P (ones (k+1)) (m+1) : ℤ) - (P (false :: ones (k+1)) m : ℤ) := by
      rw [h1]; push_cast; ring
    rw [h2, ih (k+1), sum_range_succ' _ (m+1)]
    simp only [pow_zero, one_mul, Nat.add_zero, Nat.sub_zero]
    have : ∀ i ∈ range (m+1), (-1:ℤ)^(i+1) * (P (ones (k+1+(i+1))) (m+1-(i+1)) : ℤ)
        = -((-1:ℤ)^i * (P (ones (k+1+1+i)) (m-i) : ℤ)) := by
      intro i _
      have e1 : k+1+(i+1) = k+1+1+i := by omega
      have e2 : m+1-(i+1) = m-i := by omega
      rw [e1, e2, pow_succ]; ring
    rw [sum_congr rfl this, sum_neg_distrib]
    ring

theorem identB (n : ℕ) (hn : 1 ≤ n) :
    (P [true] n : ℤ) = ∑ k ∈ range n, (-1:ℤ)^k * (P (ones (k+2)) (n-(k+1)) : ℤ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n-1, by omega⟩
  have h := P_true_succ [] m
  rw [P_false_succ, add_zero] at h
  rw [h]
  have h3 := f_formula m 1
  have e : (false :: ones 1) = [false, true] := rfl
  rw [e] at h3
  rw [h3]
  apply sum_congr rfl
  intro i hi
  have e1 : 1+1+i = i+2 := by omega
  have e2 : m - i = m + 1 - (i+1) := by omega
  rw [e1, e2]

theorem hanna_unfold (n k : ℕ) : hanna n k =
    if _hn : n = 0 then (if k = 0 then 1 else 0)
    else if _hk : k = 0 then -(∑ j : Fin n, hanna n (j.val+1))
    else if _hkn : k ≤ n then
      ∑ j : Fin (n-k+1), hanna (n-k) j.val * hanna (j.val + (k-1)) (k-1)
    else 0 := by
  rw [hanna]

theorem hanna_eq (n k : ℕ) (hk : k ≤ n) :
    hanna n k = (-1:ℤ)^(n-k) * (P (ones (k+1)) (n-k) : ℤ) := by
  induction n using Nat.strong_induction_on generalizing k with
  | _ n ih =>
  by_cases hn : n = 0
  · subst hn
    have : k = 0 := by omega
    subst this
    rw [hanna_unfold]; simp [P_zero]
  have hpos : ∀ k, 1 ≤ k → k ≤ n →
      hanna n k = (-1:ℤ)^(n-k) * (P (ones (k+1)) (n-k) : ℤ) := by
    intro k hk1 hkn
    rw [hanna_unfold, dif_neg hn, dif_neg (by omega), dif_pos hkn,
      Fin.sum_univ_eq_sum_range (fun j => hanna (n-k) j * hanna (j + (k-1)) (k-1)) (n-k+1),
      identA k (n-k), Nat.cast_sum, mul_sum]
    apply sum_congr rfl
    intro j hj
    rw [mem_range] at hj
    rw [ih (n-k) (by omega) j (by omega), ih (j + (k-1)) (by omega) (k-1) (by omega)]
    have e1 : j + (k-1) - (k-1) = j := by omega
    have e2 : k - 1 + 1 = k := by omega
    rw [e1, e2]
    have e3 : (-1:ℤ)^(n-k) = (-1)^(n-k-j) * (-1)^j := by
      rw [← pow_add]; congr 1; omega
    rw [e3]; push_cast; ring
  by_cases hk0 : k = 0
  · subst hk0
    rw [hanna_unfold, dif_neg hn, dif_pos rfl,
      Fin.sum_univ_eq_sum_range (fun j => hanna n (j+1)) n,
      show (0:ℕ)+1 = 1 from rfl, Nat.sub_zero,
      show ones 1 = [true] from rfl, identB n (by omega), mul_sum, ← sum_neg_distrib]
    apply sum_congr rfl
    intro j hj
    rw [mem_range] at hj
    rw [hpos (j+1) (by omega) (by omega)]
    obtain ⟨d, hd⟩ : ∃ d, n = d + (j+1) := ⟨n-(j+1), by omega⟩
    have e4 : n - (j+1) = d := by omega
    have e5 : j + 1 + 1 = j + 2 := rfl
    rw [e4, e5, hd, pow_add, pow_succ]
    have h : ((-1:ℤ)^j)*((-1)^j) = 1 := by rw [← mul_pow]; norm_num
    linear_combination ((-1:ℤ)^d * (P (ones (j+2)) d : ℤ)) * h
  · exact hpos k (by omega) hk



def ins (w : List ℕ) (t : ℕ) : List ℕ := w.map (fun x => if x < t then x else x + 1) ++ [t]

open Classical in
noncomputable def act (w : List ℕ) : List Bool :=
  (List.range (w.length + 1)).map (fun t => decide (avoids (ins w t)))

open Classical in
noncomputable def AV (n : ℕ) : Finset (List ℕ) :=
  ((List.range n).permutations.toFinset).filter (fun w => avoids w)


theorem avoiders_eq_card (n : ℕ) : avoiders n = (AV n).card := by
  classical
  unfold avoiders AV
  rw [← List.toFinset_card_of_nodup ((List.nodup_permutations _ List.nodup_range).filter _)]
  congr 1
  ext x
  simp [List.mem_toFinset]

theorem avoids_nil : avoids [] := by
  intro pre y tail h
  simp at h

theorem avoids_single (z : ℕ) : avoids [z] := by
  intro pre y tail h left a middle hp _
  have := congrArg List.length h
  subst hp
  simp at this
  omega

theorem AV_zero : AV 0 = {[]} := by
  ext l
  simp only [AV, Finset.mem_filter, List.mem_toFinset, List.range_zero, List.permutations_nil,
    List.mem_singleton, Finset.mem_singleton]
  constructor
  · exact fun h => h.1
  · rintro rfl; exact ⟨rfl, avoids_nil⟩

theorem act_nil : act [] = [true] := by
  simp [act, ins, avoids_single]

theorem avoids_of_append (v : List ℕ) (z : ℕ) (h : avoids (v ++ [z])) : avoids v := by
  intro pre y tail hv left a middle hp hya
  exact h pre y (tail ++ [z]) (by simp [hv]) left a middle hp hya

theorem avoids_of_map (f : ℕ → ℕ) (hf : ∀ x y, f x < f y ↔ x < y) (w : List ℕ)
    (h : avoids (w.map f)) : avoids w := by
  intro pre y tail hv left a middle hp hya
  have := h (pre.map f) (f y) (tail.map f) (by simp [hv]) (left.map f) (f a) (middle.map f)
    (by simp [hp]) ((hf y a).2 hya)
  rcases this with ⟨z, hz, h1, h2⟩ | ⟨z, hz, h1⟩
  · obtain ⟨z', hz', rfl⟩ := List.mem_map.1 hz
    exact Or.inl ⟨z', hz', (hf _ _).1 h1, (hf _ _).1 h2⟩
  · obtain ⟨z', hz', rfl⟩ := List.mem_map.1 hz
    exact Or.inr ⟨z', hz', (hf _ _).1 h1⟩

def shift (s x : ℕ) : ℕ := if x < s then x else x + 1

theorem shift_lt (s x y : ℕ) : shift s x < shift s y ↔ x < y := by
  unfold shift; split_ifs <;> omega

theorem shift_inj (s : ℕ) : Function.Injective (shift s) := by
  intro x y h
  unfold shift at h; split_ifs at h <;> omega

theorem ins_eq (w : List ℕ) (s : ℕ) : ins w s = w.map (shift s) ++ [s] := rfl

theorem avoids_of_ins (w : List ℕ) (s : ℕ) (h : avoids (ins w s)) : avoids w :=
  avoids_of_map (shift s) (shift_lt s) w (avoids_of_append _ _ (by rw [← ins_eq]; exact h))

theorem ins_perm (n s : ℕ) (w : List ℕ) (hw : w.Perm (List.range n)) (hs : s ≤ n) :
    (ins w s).Perm (List.range (n+1)) := by
  rw [ins_eq]
  have hnd : (w.map (shift s) ++ [s]).Nodup := by
    rw [List.nodup_append]
    refine ⟨(hw.nodup_iff.2 List.nodup_range).map (shift_inj s), by simp, ?_⟩
    intro a ha b hb
    simp at hb
    subst hb
    obtain ⟨x, _, rfl⟩ := List.mem_map.1 ha
    unfold shift; split_ifs <;> omega
  refine (List.perm_ext_iff_of_nodup hnd List.nodup_range).2 ?_
  intro x
  simp only [List.mem_append, List.mem_map, List.mem_singleton, List.mem_range, hw.mem_iff]
  constructor
  · rintro (⟨y, hy, rfl⟩ | rfl)
    · unfold shift; split_ifs <;> omega
    · omega
  · intro hx
    by_cases hxs : x = s
    · exact Or.inr hxs
    · left
      by_cases hlt : x < s
      · exact ⟨x, by omega, by simp [shift, hlt]⟩
      · exact ⟨x - 1, by omega, by unfold shift; split_ifs <;> omega⟩

theorem perm_ins (n : ℕ) (l : List ℕ) (hl : l.Perm (List.range (n+1))) :
    ∃ w s, w.Perm (List.range n) ∧ s ≤ n ∧ l = ins w s := by
  have hne : l ≠ [] := by
    intro h; subst h; have := hl.length_eq; simp at this
  set s := l.getLast hne with hsdef
  have hsplit : l = l.dropLast ++ [s] := (List.dropLast_append_getLast hne).symm
  have hndl : l.Nodup := hl.nodup_iff.2 List.nodup_range
  have hsmem : s ∈ l := List.getLast_mem hne
  have hsn : s ≤ n := by
    have := hl.mem_iff.1 hsmem; simp at this; omega
  have hnd2 : (l.dropLast ++ [s]).Nodup := hsplit ▸ hndl
  rw [List.nodup_append] at hnd2
  have hns : ∀ x ∈ l.dropLast, x ≠ s := by
    intro x hx hxs
    exact hnd2.2.2 x hx s (by simp) hxs
  have hmemd : ∀ x ∈ l.dropLast, x < n + 1 := by
    intro x hx
    have : x ∈ l := List.mem_of_mem_dropLast hx
    have := hl.mem_iff.1 this; simpa using this
  let u : ℕ → ℕ := fun x => if x < s then x else x - 1
  have hsu : ∀ x ∈ l.dropLast, shift s (u x) = x := by
    intro x hx
    have := hns x hx
    simp only [u, shift]; split_ifs <;> omega
  refine ⟨l.dropLast.map u, s, ?_, hsn, ?_⟩
  · have hnd : (l.dropLast.map u).Nodup := by
      refine List.Nodup.map_on ?_ hnd2.1
      intro x hx y hy hxy
      rw [← hsu x hx, ← hsu y hy, hxy]
    refine (List.perm_ext_iff_of_nodup hnd List.nodup_range).2 ?_
    intro y
    simp only [List.mem_map, List.mem_range]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have h1 := hmemd x hx
      have h2 := hns x hx
      simp only [u]; split_ifs <;> omega
    · intro hy
      refine ⟨shift s y, ?_, ?_⟩
      · have hm : shift s y ∈ l := hl.mem_iff.2 (by simp [shift]; split_ifs <;> omega)
        rw [hsplit] at hm
        rcases List.mem_append.1 hm with h | h
        · exact h
        · simp at h; exfalso; unfold shift at h; split_ifs at h <;> omega
      · simp only [u, shift]; split_ifs <;> omega
  · rw [ins_eq, List.map_map]
    conv_lhs => rw [hsplit]
    congr 1
    conv_lhs => rw [← List.map_id l.dropLast]
    apply List.map_congr_left
    intro x hx
    exact (hsu x hx).symm

theorem ins_inj (w w' : List ℕ) (s s' : ℕ) (h : ins w s = ins w' s') : w = w' ∧ s = s' := by
  rw [ins_eq, ins_eq] at h
  obtain ⟨h1, h2⟩ := List.append_inj' h rfl
  simp at h2
  subst h2
  exact ⟨(List.map_injective_iff.2 (shift_inj s)) h1, rfl⟩

theorem mem_AV (m : ℕ) (l : List ℕ) : l ∈ AV m ↔ l.Perm (List.range m) ∧ avoids l := by
  simp [AV]

theorem mem_A_act (n : ℕ) (w : List ℕ) (hw : w.length = n) (s : ℕ) :
    s ∈ A (act w) ↔ s ≤ n ∧ avoids (ins w s) := by
  simp only [A, act, Finset.mem_filter, Finset.mem_range, List.length_map, List.length_range, hw]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨by omega, ?_⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)] at h2
    simpa using h2
  · rintro ⟨h1, h2⟩
    refine ⟨by omega, ?_⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
    simpa using h2

theorem sum_AV_succ (n : ℕ) (f : List ℕ → ℕ) :
    ∑ l ∈ AV (n+1), f l = ∑ w ∈ AV n, ∑ s ∈ A (act w), f (ins w s) := by
  rw [← Finset.sum_sigma (AV n) (fun w => A (act w)) (fun p => f (ins p.1 p.2))]
  have himg : AV (n+1) = ((AV n).sigma (fun w => A (act w))).image (fun p => ins p.1 p.2) := by
    ext l
    simp only [Finset.mem_image, Finset.mem_sigma, mem_AV, Sigma.exists]
    constructor
    · rintro ⟨hl, hav⟩
      obtain ⟨w, s, hw, hs, rfl⟩ := perm_ins n l hl
      refine ⟨w, s, ⟨⟨hw, avoids_of_ins w s hav⟩, ?_⟩, rfl⟩
      exact (mem_A_act n w (by simpa using hw.length_eq) s).2 ⟨hs, hav⟩
    · rintro ⟨w, s, ⟨⟨hw, _⟩, hs⟩, rfl⟩
      have := (mem_A_act n w (by simpa using hw.length_eq) s).1 hs
      exact ⟨ins_perm n s w hw this.1, this.2⟩
  rw [himg, Finset.sum_image]
  rintro ⟨w, s⟩ _ ⟨w', s'⟩ _ h
  obtain ⟨rfl, rfl⟩ := ins_inj w w' s s' h
  rfl


def E (p : ℕ → Prop) (u : List ℕ) : Prop :=
  ∀ left a middle, u = left ++ a :: middle → p a →
    (∃ x ∈ left, p x ∧ x < a) ∨ (∃ x ∈ middle, a < x)

theorem avoids_iff_E (w : List ℕ) :
    avoids w ↔ ∀ pre y tail, w = pre ++ y :: tail → E (fun x => y < x) pre := Iff.rfl

theorem map_decomp {g : ℕ → ℕ} {w left middle : List ℕ} {a : ℕ}
    (h : w.map g = left ++ a :: middle) :
    ∃ l a0 m, w = l ++ a0 :: m ∧ left = l.map g ∧ a = g a0 ∧ middle = m.map g := by
  obtain ⟨l1, l2, rfl, h1, h2⟩ := List.map_eq_append_iff.mp h
  obtain ⟨a0, m, rfl, h3, h4⟩ := List.map_eq_cons_iff.mp h2
  exact ⟨l1, a0, m, rfl, h1.symm, h3.symm, h4.symm⟩

theorem E_map {g : ℕ → ℕ} (hg : StrictMono g) {p q : ℕ → Prop} (hpq : ∀ x, q (g x) ↔ p x)
    (w : List ℕ) : E q (w.map g) ↔ E p w := by
  constructor
  · intro h l a m hw hp
    have := h (l.map g) (g a) (m.map g) (by simp [hw]) ((hpq a).2 hp)
    rcases this with ⟨x, hx, hqx, hxa⟩ | ⟨x, hx, hax⟩
    · obtain ⟨x0, hx0, rfl⟩ := List.mem_map.mp hx
      exact Or.inl ⟨x0, hx0, (hpq x0).1 hqx, hg.lt_iff_lt.mp hxa⟩
    · obtain ⟨x0, hx0, rfl⟩ := List.mem_map.mp hx
      exact Or.inr ⟨x0, hx0, hg.lt_iff_lt.mp hax⟩
  · intro h left a middle hw hq
    obtain ⟨l, a0, m, rfl, rfl, rfl, rfl⟩ := map_decomp hw
    rcases h l a0 m rfl ((hpq a0).1 hq) with ⟨x, hx, hpx, hxa⟩ | ⟨x, hx, hax⟩
    · exact Or.inl ⟨g x, List.mem_map_of_mem hx, (hpq x).2 hpx, hg.lt_iff_lt.mpr hxa⟩
    · exact Or.inr ⟨g x, List.mem_map_of_mem hx, hg.lt_iff_lt.mpr hax⟩

theorem avoids_map {g : ℕ → ℕ} (hg : StrictMono g) (w : List ℕ) :
    avoids (w.map g) ↔ avoids w := by
  rw [avoids_iff_E, avoids_iff_E]
  constructor
  · intro h pre y tail hw
    have := h (pre.map g) (g y) (tail.map g) (by simp [hw])
    exact (E_map hg (p := fun x => y < x) (q := fun x => g y < x)
      (fun x => hg.lt_iff_lt) pre).1 this
  · intro h pre y tail hw
    obtain ⟨l, a0, m, rfl, rfl, rfl, rfl⟩ := map_decomp hw
    exact (E_map hg (p := fun x => a0 < x) (q := fun x => g a0 < x)
      (fun x => hg.lt_iff_lt) l).2 (h l a0 m rfl)

theorem snoc_decomp {v pre tail : List ℕ} {z y : ℕ} (h : v ++ [z] = pre ++ y :: tail) :
    (tail = [] ∧ pre = v ∧ y = z) ∨ (∃ L, tail = L ++ [z] ∧ v = pre ++ y :: L) := by
  rcases List.eq_nil_or_concat tail with rfl | ⟨L, b, rfl⟩
  · have := List.append_inj' h rfl
    simp at this
    exact Or.inl ⟨rfl, this.1.symm, this.2.symm⟩
  · have h' : v ++ [z] = (pre ++ y :: L) ++ [b] := by simpa using h
    have := List.append_inj' h' rfl
    simp at this
    exact Or.inr ⟨L, by simp [this.2], this.1⟩

theorem avoids_snoc (v : List ℕ) (z : ℕ) :
    avoids (v ++ [z]) ↔ avoids v ∧ E (fun x => z < x) v := by
  rw [avoids_iff_E, avoids_iff_E]
  constructor
  · intro h
    exact ⟨fun pre y tail hv => h pre y (tail ++ [z]) (by simp [hv]), h v z [] rfl⟩
  · rintro ⟨h1, h2⟩ pre y tail hw
    rcases snoc_decomp hw with ⟨rfl, rfl, rfl⟩ | ⟨L, rfl, hv⟩
    · exact h2
    · exact h1 pre y L hv

/-- shift map -/
def fs (s : ℕ) (x : ℕ) : ℕ := if x < s then x else x + 1

theorem fs_strictMono (s : ℕ) : StrictMono (fs s) := by
  intro x y hxy
  unfold fs
  split_ifs <;> omega

theorem E_snoc (p : ℕ → Prop) (u : List ℕ) (s : ℕ) :
    E p (u ++ [s]) ↔
      (∀ left a middle, u = left ++ a :: middle → p a →
        (∃ x ∈ left, p x ∧ x < a) ∨ (∃ x ∈ middle, a < x) ∨ a < s) ∧
      (p s → ∃ x ∈ u, p x ∧ x < s) := by
  constructor
  · intro h
    refine ⟨fun left a middle hu hp => ?_, fun hp => ?_⟩
    · rcases h left a (middle ++ [s]) (by simp [hu]) hp with h1 | ⟨x, hx, hax⟩
      · exact Or.inl h1
      · simp at hx
        rcases hx with hx | rfl
        · exact Or.inr (Or.inl ⟨x, hx, hax⟩)
        · exact Or.inr (Or.inr hax)
    · rcases h u s [] rfl hp with h1 | ⟨x, hx, _⟩
      · exact h1
      · simp at hx
  · rintro ⟨h1, h2⟩ left a middle hw hp
    rcases snoc_decomp hw with ⟨rfl, rfl, rfl⟩ | ⟨L, rfl, hv⟩
    · exact Or.inl (h2 hp)
    · rcases h1 left a L hv hp with h | ⟨x, hx, hax⟩ | h
      · exact Or.inl h
      · exact Or.inr ⟨x, by simp [hx], hax⟩
      · exact Or.inr ⟨s, by simp, h⟩


theorem ins_eq_fs (w : List ℕ) (t : ℕ) : ins w t = w.map (fs t) ++ [t] := rfl

theorem avoids_ins (w : List ℕ) (t : ℕ) :
    avoids (ins w t) ↔ avoids w ∧ E (fun x => t ≤ x) w := by
  rw [ins_eq_fs, avoids_snoc, avoids_map (fs_strictMono t),
    E_map (fs_strictMono t) (p := fun x => t ≤ x) (q := fun x => t < x)]
  intro x; unfold fs; split_ifs <;> omega

theorem fs_ne (s x : ℕ) : fs s x ≠ s := by unfold fs; split_ifs <;> omega

open Classical in
theorem key (n s t : ℕ) (w : List ℕ) (hw : w.Perm (List.range n)) (hs : s ≤ n)
    (hav : avoids (ins w s)) :
    avoids (ins (ins w s) t) ↔ (t < s ∨ (s < t ∧ avoids (ins w (t-1)))) := by
  have hw' : avoids w := ((avoids_ins w s).1 hav).1
  have hE : E (fun x => s < x) (w.map (fs s)) := by
    rw [ins_eq_fs, avoids_snoc] at hav; exact hav.2
  rw [avoids_ins, avoids_ins w (t-1)]
  simp only [hav, hw', true_and]
  rw [ins_eq_fs, E_snoc]
  rcases lt_trichotomy t s with hts | rfl | hts
  · simp only [hts, true_or, iff_true]
    refine ⟨fun left a middle hu hp => ?_, fun _ => ?_⟩
    · by_cases has : a < s
      · exact Or.inr (Or.inr has)
      · have hsa : s < a := by
          have : a ∈ w.map (fs s) := by rw [hu]; simp
          obtain ⟨b, _, rfl⟩ := List.mem_map.mp this
          have := fs_ne s b; omega
        rcases hE left a middle hu hsa with ⟨x, hx, h1, h2⟩ | h
        · exact Or.inl ⟨x, hx, by omega, h2⟩
        · exact Or.inr (Or.inl h)
    · refine ⟨s - 1, ?_, by omega, by omega⟩
      have : s - 1 ∈ w := hw.mem_iff.mpr (List.mem_range.mpr (by omega))
      have h2 : fs s (s-1) = s - 1 := by unfold fs; split_ifs <;> omega
      rw [← h2]; exact List.mem_map_of_mem this
  · simp only [lt_irrefl, false_or, false_and, iff_false, not_and]
    intro _ h
    obtain ⟨x, _, h1, h2⟩ := h le_rfl
    omega
  · have hn : ¬ t < s := by omega
    simp only [hn, hts, true_and, false_or]
    rw [← E_map (fs_strictMono s) (p := fun x => t - 1 ≤ x) (q := fun x => t ≤ x)]
    · constructor
      · rintro ⟨h1, _⟩ left a middle hu hp
        rcases h1 left a middle hu hp with h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · omega
      · intro h
        refine ⟨fun left a middle hu hp => ?_, fun hp => by omega⟩
        rcases h left a middle hu hp with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
    · intro x; unfold fs; split_ifs <;> omega

open Classical in
theorem act_getElem (v : List ℕ) (t : ℕ) (h : t < (act v).length) :
    (act v)[t] = decide (avoids (ins v t)) := by simp [act]

theorem act_length (v : List ℕ) : (act v).length = v.length + 1 := by simp [act]

theorem mv_getElem (x : List Bool) (s t : ℕ) (h : t < (mv x s).length) :
    (mv x s)[t] = if t < s then true else if t = s then false else x.getD (t-1) false := by
  simp only [mv, List.getElem_append, List.length_replicate, List.getElem_replicate]
  split_ifs with h1 h2
  · rfl
  · subst h2; simp only [Nat.sub_self, List.getElem_cons_zero]
  · obtain ⟨k, rfl⟩ : ∃ k, t = s + 1 + k := ⟨t - s - 1, by omega⟩
    have e1 : s + 1 + k - s = k + 1 := by omega
    have e2 : s + 1 + k - 1 = s + k := by omega
    simp only [e1, e2, List.getElem_cons_succ, List.getElem_drop]
    rw [List.getD_eq_getElem]

open Classical in
theorem act_ins (n s : ℕ) (w : List ℕ) (hw : w.Perm (List.range n)) (hs : s ≤ n)
    (hav : avoids (ins w s)) : act (ins w s) = mv (act w) s := by
  have hl : w.length = n := by simpa using hw.length_eq
  have hl2 : (ins w s).length = n + 1 := by simp [ins, hl]
  apply List.ext_getElem
  · simp [act_length, mv, hl2, hl]; omega
  · intro t h1 h2
    have hk := key n s t w hw hs hav
    rw [act_getElem, mv_getElem]
    rcases lt_trichotomy t s with hts | rfl | hts
    · simpa [hts] using hk.2 (Or.inl hts)
    · simpa using hk
    · have h3 : t - 1 < (act w).length := by
        have : t ≤ n + 1 := by simpa [act_length, hl2] using h1
        rw [act_length, hl]; omega
      rw [List.getD_eq_getElem _ _ h3, act_getElem]
      simp only [show ¬ t < s by omega, show t ≠ s by omega, if_false]
      simp only [hts, true_and, show ¬ t < s by omega, false_or] at hk
      simp [hk]

theorem count (m n : ℕ) : ∑ w ∈ AV n, P (act w) m = (AV (n+m)).card := by
  induction m generalizing n with
  | zero => simp [P_zero]
  | succ m ih =>
    have h1 : ∑ w ∈ AV n, P (act w) (m+1)
        = ∑ w ∈ AV n, ∑ s ∈ A (act w), P (act (ins w s)) m := by
      refine Finset.sum_congr rfl (fun w hw => ?_)
      rw [P_succ]
      refine Finset.sum_congr rfl (fun s hs => ?_)
      have hw' : w ∈ AV n := hw
      simp only [AV, Finset.mem_filter, List.mem_toFinset, List.mem_permutations] at hw'
      have hlen : (act w).length = n + 1 := by
        simp [act, hw'.1.length_eq]
      simp only [A, Finset.mem_filter, Finset.mem_range] at hs
      have hsn : s ≤ n := by omega
      have hav : avoids (ins w s) := by
        have := hs.2
        have hs2 : s < w.length + 1 := by rw [hw'.1.length_eq, List.length_range]; omega
        simp only [act, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hs2] at this
        simpa using this
      rw [act_ins n s w hw'.1 hsn hav]
    rw [h1, ← sum_AV_succ n (fun l => P (act l) m), ih (n+1)]
    congr 2
    omega

theorem avoiders_eq_P (n : ℕ) : avoiders n = P [true] n := by
  have := count n 0
  rw [Nat.zero_add, AV_zero, Finset.sum_singleton, act_nil] at this
  rw [avoiders_eq_card, this]
  

end OMA.Aux101900

theorem OMA.solution : type_of% @OMA.S_oeis_a101900.main := by
  intro n
  rw [OMA.Aux101900.avoiders_eq_P, OMA.Aux101900.hanna_eq n 0 (Nat.zero_le _)]
  simp [Int.natAbs_mul, Int.natAbs_pow]
  rfl
