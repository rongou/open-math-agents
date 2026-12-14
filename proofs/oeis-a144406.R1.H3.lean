import OMAReductions.R_oeis_a144406_R1
import Mathlib

open OMA.S_oeis_a144406

namespace OMA.P_a144406H3

theorem key : ∀ k n : ℕ, k ≤ n → boundedComps (n + 1) k = boundedComps n k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro n hk
    cases k with
    | zero => simp [boundedComps]
    | succ k =>
      rw [boundedComps, boundedComps]
      have hmin1 : min (n + 1) (k + 1) = k + 1 := by omega
      have hmin2 : min n (k + 1) = k + 1 := by omega
      rw [hmin1, hmin2]
      apply Finset.biUnion_congr rfl
      intro p hp
      rw [Finset.mem_Icc] at hp
      split_ifs with h
      · rw [ih (k + 1 - p) (by omega) n (by omega)]
      · rfl

theorem keyN (k : ℕ) : ∀ m : ℕ, k ≤ m → boundedComps m k = boundedComps k k := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => rfl
  | succ m hm ih => rw [key k m hm, ih]

theorem disj (m k : ℕ) : Set.PairwiseDisjoint (↑(Finset.Icc 1 (min m (k + 1))) : Set ℕ)
    (fun p => if _ : 1 ≤ p then (boundedComps m (k + 1 - p)).image (p :: ·) else ∅) := by
  intro p _ q _ hpq
  simp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro l hl hl'
  by_cases h1 : 1 ≤ p
  · by_cases h2 : 1 ≤ q
    · rw [dif_pos h1, Finset.mem_image] at hl
      rw [dif_pos h2, Finset.mem_image] at hl'
      obtain ⟨a, _, rfl⟩ := hl
      obtain ⟨b, _, hb⟩ := hl'
      exact hpq (List.cons_eq_cons.mp hb).1.symm
    · rw [dif_neg h2] at hl'; simp at hl'
  · rw [dif_neg h1] at hl; simp at hl

/-- Counts as integers. -/
def Cz (m k : ℕ) : ℤ := ((boundedComps m k).card : ℤ)

/-- Number of parts equal to one, summed over the compositions. -/
def Oz (m k : ℕ) : ℤ := ∑ l ∈ boundedComps m k, ((l.count 1 : ℕ) : ℤ)

theorem icc_range (M : ℕ) (f : ℕ → ℤ) :
    ∑ p ∈ Finset.Icc 1 M, f p = ∑ i ∈ Finset.range M, f (i + 1) := by
  induction M with
  | zero => simp
  | succ M ih => rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]

theorem card_rec (m k : ℕ) :
    Cz m (k + 1) = ∑ i ∈ Finset.range (min m (k + 1)), Cz m (k - i) := by
  unfold Cz
  rw [boundedComps, Finset.card_biUnion (disj m k)]
  push_cast
  rw [icc_range]
  apply Finset.sum_congr rfl
  intro i _
  rw [dif_pos (by omega), Finset.card_image_of_injective _ List.cons_injective]
  congr 3
  omega

theorem count_rec (m k : ℕ) :
    Oz m (k + 1) = ∑ i ∈ Finset.range (min m (k + 1)),
      ((if i = 0 then Cz m (k - i) else 0) + Oz m (k - i)) := by
  unfold Oz Cz
  rw [boundedComps, Finset.sum_biUnion (disj m k), icc_range]
  apply Finset.sum_congr rfl
  intro i _
  rw [dif_pos (by omega), Finset.sum_image (fun a _ b _ h => List.cons_injective h)]
  have hk : k + 1 - (i + 1) = k - i := by omega
  rw [hk]
  by_cases hi : i = 0
  · subst hi
    simp [Finset.sum_add_distrib, add_comm]
  · simp [hi]

theorem Oz_zero (m : ℕ) : Oz m 0 = 0 := by simp [Oz, boundedComps]

/-- The row difference at column `n + 1 + j`. -/
def D (n j : ℕ) : ℤ := Cz (n + 1) (n + 1 + j) - Cz n (n + 1 + j)

theorem D_rec (n j : ℕ) (hj : j ≤ n) :
    D n j = Cz j j + ∑ i ∈ Finset.range j, D n i := by
  have h1 := card_rec (n + 1) (n + j)
  have h2 := card_rec n (n + j)
  rw [show min (n + 1) (n + j + 1) = n + 1 by omega, Finset.sum_range_succ] at h1
  rw [show min n (n + j + 1) = n by omega] at h2
  rw [show D n j = Cz (n + 1) (n + 1 + j) - Cz n (n + 1 + j) from rfl]
  rw [show n + 1 + j = n + j + 1 by omega, h1, h2, show n + j - n = j by omega]
  have hc : Cz (n + 1) j = Cz j j := by unfold Cz; rw [keyN j (n + 1) (by omega)]
  rw [hc]
  have hsplit : ∑ i ∈ Finset.range n, Cz (n + 1) (n + j - i) - ∑ i ∈ Finset.range n, Cz n (n + j - i)
      = ∑ i ∈ Finset.range j, D n i := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_range_add_sum_Ico _ hj]
    have hz : ∑ i ∈ Finset.Ico j n, (Cz (n + 1) (n + j - i) - Cz n (n + j - i)) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      rw [Finset.mem_Ico] at hi
      unfold Cz
      rw [key (n + j - i) n (by omega)]
      ring
    rw [hz, add_zero, ← Finset.sum_range_reflect (D n) j]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    unfold D
    rw [show n + 1 + (j - 1 - i) = n + j - i by omega]
  linear_combination hsplit

/-- The ones-count at total `j + 1`. -/
def F (j : ℕ) : ℤ := Oz (j + 1) (j + 1)

theorem F_rec (j : ℕ) : F j = Cz j j + ∑ i ∈ Finset.range j, F i := by
  unfold F
  rw [count_rec, show min (j + 1) (j + 1) = j + 1 from min_self _, Finset.sum_add_distrib,
    Finset.sum_ite_eq' (Finset.range (j + 1)) 0 (fun i => Cz (j + 1) (j - i))]
  simp only [Finset.mem_range, Nat.succ_pos, if_true, Nat.sub_zero]
  have hc : Cz (j + 1) j = Cz j j := by unfold Cz; rw [keyN j (j + 1) (by omega)]
  rw [hc]
  congr 1
  rw [show (∑ x ∈ Finset.range (j + 1), Oz (j + 1) (j - x)) =
      ∑ x ∈ Finset.range (j + 1), Oz (j + 1) (j + 1 - 1 - x) from
      Finset.sum_congr rfl (fun x _ => by congr 1),
    Finset.sum_range_reflect (Oz (j + 1)) (j + 1)]
  rw [Finset.sum_range_succ', Oz_zero, add_zero]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  unfold Oz
  rw [keyN (i + 1) (j + 1) (by omega)]

theorem D_eq_F (n : ℕ) : ∀ j, j ≤ n → D n j = F j := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj
    rw [D_rec n j hj, F_rec j]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    exact ih i hi (by omega)

theorem a045623_eq (j : ℕ) : ((a045623 j : ℕ) : ℤ) = F j := by
  unfold a045623 F Oz
  push_cast
  rfl

end OMA.P_a144406H3

open OMA.P_a144406H3 in
theorem OMA.solution : OMA.R_oeis_a144406_R1.H3 := by
  intro j
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop j] with n hn
  have h := D_eq_F n j hn
  unfold D Cz at h
  unfold a144406Array
  rw [h, ← a045623_eq]
  simp
