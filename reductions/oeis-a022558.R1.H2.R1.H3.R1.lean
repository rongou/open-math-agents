import OMAReductions.R_oeis_a022558_R1_H2_R1

/-!
Reduction oeis-a022558.R1.H2.R1.H3.R1 of step oeis-a022558.R1.H2.R1.H3. Credit: @grigiq

C = permutations avoiding 2143 and 415263; h, u as in oeis-a022558.R1.H2.R1. Call a value below l a low.
In a permutation counted by u l m w (m ≥ 1) the lows sit in the gaps after the 1st, ..., m-th of the m
high values (a gap may hold several lows, the gap after the m-th high is the one just before the last
entry l). E k m w counts the permutations of the same shape with exactly k lows, no two lows adjacent,
no low first and no low just before the last entry.
* H1 (deflation): u l m w = Σ_k C(l, k) E k m w for m ≥ 1. A run of adjacent lows is an inflation of
  one low by an increasing run, and the lows just before the last entry l, together with l, are an
  inflation of l; 2143 and 415263 have no two entries adjacent in position and value, so avoidance
  and the first-w-increasing condition are unchanged; C(l, k) counts the ways to spread l lows over
  k chosen gaps and the final gap.
* H2 (the core): Σ_j h(j+1) E(k+2)(m-j) = Σ_j (h(j+2) - 2 h(j+1)) E(k+1)(m-j), i.e. in generating
  functions H E_(k+2) = (H_2 - 2H) E_(k+1) with H = Σ h(j+1) x^j, H_2 = Σ h(j+2) x^j. (For k+1 = 0
  it fails when w ≥ 2.) It even holds refined by the standardized prefix of the high word through the
  (k+1)-th gap, so it is a statement about the tail after the last low.
Both were checked by brute force for every case with total length at most 9 (H2 also through the
equivalent gap-set model with m ≤ 7). main is binomial algebra: with A k = Σ_j h(j+1) E k (m-j) and
B k = Σ_j (h(j+2) - h(j+1)) E k (m-j), H2 says A(k+1) + A(k+2) = B(k+1), and Pascal's rule gives H3.
-/

namespace OMA.R_oeis_a022558_R1_H2_R1_H3_R1

def H1 : Prop :=
  ∀ (u E : ℕ → ℕ → ℕ → ℤ),
    (∀ l m w : ℕ, u l m w = (Nat.card {p : Equiv.Perm (Fin (l + 1 + m)) //
        OMA.S_oeis_a022558.AvoidsPattern p ![2, 1, 4, 3] ∧
          OMA.S_oeis_a022558.AvoidsPattern p ![4, 1, 5, 2, 6, 3] ∧
          (∀ i : Fin (l + 1 + m), i.val = l + m → (p i).val = l) ∧
          (∀ i j : Fin (l + 1 + m), i < j → (p i).val < l → (p j).val < l → p i < p j) ∧
          (0 < l → ∀ i : Fin (l + 1 + m), i.val = 0 → (p i).val ≠ 0) ∧
          w ≤ l + 1 + m ∧ ∀ i j : Fin (l + 1 + m), i < j → j.val < w → p i < p j} : ℤ)) →
    (∀ k m w : ℕ, E k m w = (Nat.card {p : Equiv.Perm (Fin (k + 1 + m)) //
        OMA.S_oeis_a022558.AvoidsPattern p ![2, 1, 4, 3] ∧
          OMA.S_oeis_a022558.AvoidsPattern p ![4, 1, 5, 2, 6, 3] ∧
          (∀ i : Fin (k + 1 + m), i.val = k + m → (p i).val = k) ∧
          (∀ i j : Fin (k + 1 + m), i < j → (p i).val < k → (p j).val < k → p i < p j) ∧
          (∀ i j : Fin (k + 1 + m), j.val = i.val + 1 → (p i).val < k → k ≤ (p j).val) ∧
          (∀ i : Fin (k + 1 + m), i.val = 0 → k ≤ (p i).val) ∧
          (∀ i : Fin (k + 1 + m), i.val + 2 = k + 1 + m → k ≤ (p i).val) ∧
          w ≤ k + 1 + m ∧ ∀ i j : Fin (k + 1 + m), i < j → j.val < w → p i < p j} : ℤ)) →
    ∀ l m w : ℕ, 1 ≤ m →
      u l m w = ∑ k ∈ Finset.range (l + 1), ((l.choose k : ℕ) : ℤ) * E k m w

def H2 : Prop :=
  ∀ (h : ℕ → ℕ → ℤ) (E : ℕ → ℕ → ℕ → ℤ),
    (∀ n w : ℕ, h n w = (Nat.card {p : Equiv.Perm (Fin n) //
        OMA.S_oeis_a022558.AvoidsPattern p ![2, 1, 4, 3] ∧
          OMA.S_oeis_a022558.AvoidsPattern p ![4, 1, 5, 2, 6, 3] ∧
          w ≤ n ∧ ∀ i j : Fin (n), i < j → j.val < w → p i < p j} : ℤ)) →
    (∀ k m w : ℕ, E k m w = (Nat.card {p : Equiv.Perm (Fin (k + 1 + m)) //
        OMA.S_oeis_a022558.AvoidsPattern p ![2, 1, 4, 3] ∧
          OMA.S_oeis_a022558.AvoidsPattern p ![4, 1, 5, 2, 6, 3] ∧
          (∀ i : Fin (k + 1 + m), i.val = k + m → (p i).val = k) ∧
          (∀ i j : Fin (k + 1 + m), i < j → (p i).val < k → (p j).val < k → p i < p j) ∧
          (∀ i j : Fin (k + 1 + m), j.val = i.val + 1 → (p i).val < k → k ≤ (p j).val) ∧
          (∀ i : Fin (k + 1 + m), i.val = 0 → k ≤ (p i).val) ∧
          (∀ i : Fin (k + 1 + m), i.val + 2 = k + 1 + m → k ≤ (p i).val) ∧
          w ≤ k + 1 + m ∧ ∀ i j : Fin (k + 1 + m), i < j → j.val < w → p i < p j} : ℤ)) →
    ∀ k m w : ℕ,
      ∑ j ∈ Finset.range m, h (j + 1) 0 * E (k + 2) (m - j) w =
        ∑ j ∈ Finset.range m, (h (j + 2) 0 - 2 * h (j + 1) 0) * E (k + 1) (m - j) w

theorem alg_aux (f : ℕ → ℤ) (l : ℕ) :
    ∑ k ∈ Finset.range (l + 1), ((l.choose k : ℕ) : ℤ) * f k =
      f 0 + ∑ k ∈ Finset.range l, ((l.choose (k + 1) : ℕ) : ℤ) * f (k + 1) := by
  rw [Finset.sum_range_succ']
  simp [add_comm]

theorem alg (A B : ℕ → ℤ) (hAB : ∀ k, A (k + 1) + A (k + 2) = B (k + 1)) (l : ℕ) :
    ∑ k ∈ Finset.range (l + 2), (((l + 1).choose k : ℕ) : ℤ) * A k - (A 0 + A 1) =
      ∑ k ∈ Finset.range (l + 1), ((l.choose k : ℕ) : ℤ) * B k - B 0 := by
  have e1 := alg_aux A (l + 1)
  have e2 : ∑ k ∈ Finset.range (l + 1), (((l + 1).choose (k + 1) : ℕ) : ℤ) * A (k + 1) =
      ∑ k ∈ Finset.range (l + 1), ((l.choose k : ℕ) : ℤ) * A (k + 1) +
      ∑ k ∈ Finset.range (l + 1), ((l.choose (k + 1) : ℕ) : ℤ) * A (k + 1) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Nat.choose_succ_succ']
    push_cast; ring
  have e3 : ∑ k ∈ Finset.range (l + 1), ((l.choose (k + 1) : ℕ) : ℤ) * A (k + 1) =
      ∑ k ∈ Finset.range l, ((l.choose (k + 1) : ℕ) : ℤ) * A (k + 1) := by
    rw [Finset.sum_range_succ]
    simp
  have e4 := alg_aux (fun k => A (k + 1)) l
  have e5 := alg_aux B l
  have e6 : ∑ k ∈ Finset.range l, ((l.choose (k + 1) : ℕ) : ℤ) * A (k + 1 + 1) +
      ∑ k ∈ Finset.range l, ((l.choose (k + 1) : ℕ) : ℤ) * A (k + 1) =
      ∑ k ∈ Finset.range l, ((l.choose (k + 1) : ℕ) : ℤ) * B (k + 1) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [← hAB k]; ring
  rw [e1, e2, e3, e4, e5]
  linarith [e6]

theorem main : H1 → H2 → OMA.R_oeis_a022558_R1_H2_R1.H3 := by
  intro h1 h2 h u hh hu l m w
  obtain ⟨E, hE⟩ : ∃ E : ℕ → ℕ → ℕ → ℤ, (∀ k m w : ℕ, E k m w = (Nat.card {p : Equiv.Perm (Fin (k + 1 + m)) //
        OMA.S_oeis_a022558.AvoidsPattern p ![2, 1, 4, 3] ∧
          OMA.S_oeis_a022558.AvoidsPattern p ![4, 1, 5, 2, 6, 3] ∧
          (∀ i : Fin (k + 1 + m), i.val = k + m → (p i).val = k) ∧
          (∀ i j : Fin (k + 1 + m), i < j → (p i).val < k → (p j).val < k → p i < p j) ∧
          (∀ i j : Fin (k + 1 + m), j.val = i.val + 1 → (p i).val < k → k ≤ (p j).val) ∧
          (∀ i : Fin (k + 1 + m), i.val = 0 → k ≤ (p i).val) ∧
          (∀ i : Fin (k + 1 + m), i.val + 2 = k + 1 + m → k ≤ (p i).val) ∧
          w ≤ k + 1 + m ∧ ∀ i j : Fin (k + 1 + m), i < j → j.val < w → p i < p j} : ℤ)) := ⟨_, fun _ _ _ => rfl⟩
  have H1' := h1 u E hu hE
  have H2' := h2 h E hh hE
  have hu' : ∀ l' j : ℕ, j ∈ Finset.range m →
      u l' (m - j) w = ∑ k ∈ Finset.range (l' + 1), ((l'.choose k : ℕ) : ℤ) * E k (m - j) w := by
    intro l' j hj
    rw [Finset.mem_range] at hj
    exact H1' l' (m - j) w (by omega)
  set A : ℕ → ℤ := fun k => ∑ j ∈ Finset.range m, h (j + 1) 0 * E k (m - j) w with hA
  set B : ℕ → ℤ := fun k => ∑ j ∈ Finset.range m, (h (j + 2) 0 - h (j + 1) 0) * E k (m - j) w with hB
  have hAB : ∀ k, A (k + 1) + A (k + 2) = B (k + 1) := by
    intro k
    simp only [hA, hB]
    rw [H2' k m w, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    ring
  have hL : ∑ j ∈ Finset.range m, h (j + 1) 0 * (u (l + 1) (m - j) w - u 1 (m - j) w) =
      ∑ k ∈ Finset.range (l + 2), (((l + 1).choose k : ℕ) : ℤ) * A k - (A 0 + A 1) := by
    simp only [hA, Finset.mul_sum]
    rw [Finset.sum_comm, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    rw [hu' (l + 1) j hj, hu' 1 j hj, show ∑ k ∈ Finset.range (1 + 1), ((Nat.choose 1 k : ℕ) : ℤ) * E k (m - j) w
      = E 0 (m - j) w + E 1 (m - j) w by simp [Finset.sum_range_succ], mul_sub, Finset.mul_sum, mul_add]
    congr 1
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  have hR : ∑ j ∈ Finset.range m, (h (j + 2) 0 - h (j + 1) 0) * (u l (m - j) w - u 0 (m - j) w) =
      ∑ k ∈ Finset.range (l + 1), ((l.choose k : ℕ) : ℤ) * B k - B 0 := by
    simp only [hB, Finset.mul_sum]
    rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    rw [hu' l j hj, hu' 0 j hj, show ∑ k ∈ Finset.range (0 + 1), ((Nat.choose 0 k : ℕ) : ℤ) * E k (m - j) w
      = E 0 (m - j) w by simp, mul_sub, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  rw [hL, hR]
  exact alg A B hAB l

end OMA.R_oeis_a022558_R1_H2_R1_H3_R1
