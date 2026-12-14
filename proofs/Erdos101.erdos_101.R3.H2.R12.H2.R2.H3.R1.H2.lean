import OMAReductions.R_Erdos101_erdos_101_R3_H2_R12_H2_R2_H3_R1

-- Step Erdos101.erdos_101.R3.H2.R12.H2.R2.H3.R1.H2: hypothesis H2 of reduction Erdos101.erdos_101.R3.H2.R12.H2.R2.H3.R1
-- Credit: @MatEE404
-- H2 := sets B p (p in Y) inside S with total size at least eps|S|^2 have at least
-- delta|S|^4 ordered pairs of common elements over distinct p, r.
-- Proof: delta = eps^4/2, M = ceil(4/eps^4). With D(x) = number of p having x in B p, the sum of
-- D is the total size, so by Cauchy-Schwarz the sum of D^2 = sum over p, r of |B p n B r| is at
-- least eps^2 n^3; Cauchy-Schwarz over the |Y|^2 <= n^2 pairs gives sum of squares at least
-- eps^4 n^4. Removing the linear terms and the diagonal p = r costs at most 2n^3 <= eps^4 n^4 / 2.

open EuclideanGeometry

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R12_H2_R2_H3_R1.H2 := by
  classical
  intro ε hε
  refine ⟨ε ^ 4 / 2, by positivity, ⌈4 / ε ^ 4⌉₊, ?_⟩
  intro S Y Bf hM hYS hBS hsum
  have he4 : 0 < ε ^ 4 := by positivity
  have hnge : 4 / ε ^ 4 ≤ (S.card : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hM)
  have hn : 0 < (S.card : ℝ) := lt_of_lt_of_le (by positivity) hnge
  have hn4 : 4 ≤ ε ^ 4 * (S.card : ℝ) := by
    rw [div_le_iff₀ he4] at hnge
    linarith
  set n : ℝ := (S.card : ℝ) with hn_def
  let e : ℝ² → ℝ² → ℝ := fun p x => if x ∈ Bf p then 1 else 0
  let c : ℝ² → ℝ² → ℝ := fun p r => ((Bf p ∩ Bf r).card : ℝ)
  have hcardB : ∀ p ∈ Y, ((Bf p).card : ℝ) = ∑ x ∈ S, e p x := by
    intro p hp
    simp only [e]
    rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 (hBS p hp)]
  have hcardI : ∀ p ∈ Y, ∀ r ∈ Y, c p r = ∑ x ∈ S, e p x * e r x := by
    intro p hp r _
    have hx : ∀ x, e p x * e r x = if x ∈ Bf p ∩ Bf r then 1 else 0 := by
      intro x
      simp only [e, Finset.mem_inter]
      split_ifs <;> simp_all
    simp only [c]
    rw [Finset.sum_congr rfl (fun x _ => hx x), Finset.sum_boole, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.2 (Finset.inter_subset_left.trans (hBS p hp))]
  let D : ℝ² → ℝ := fun x => ∑ p ∈ Y, e p x
  have h1 : ∑ p ∈ Y, ((Bf p).card : ℝ) = ∑ x ∈ S, D x := by
    rw [Finset.sum_congr rfl hcardB, Finset.sum_comm]
  have h2 : ∑ p ∈ Y, ∑ r ∈ Y, c p r = ∑ x ∈ S, D x ^ 2 := by
    calc ∑ p ∈ Y, ∑ r ∈ Y, c p r = ∑ p ∈ Y, ∑ r ∈ Y, ∑ x ∈ S, e p x * e r x :=
          Finset.sum_congr rfl (fun p hp => Finset.sum_congr rfl (fun r hr => hcardI p hp r hr))
      _ = ∑ p ∈ Y, ∑ x ∈ S, ∑ r ∈ Y, e p x * e r x :=
          Finset.sum_congr rfl (fun p _ => Finset.sum_comm)
      _ = ∑ x ∈ S, ∑ p ∈ Y, ∑ r ∈ Y, e p x * e r x := Finset.sum_comm
      _ = ∑ x ∈ S, D x ^ 2 := by simp only [D, sq, Finset.sum_mul_sum]
  have hYn : (Y.card : ℝ) ≤ n := by rw [hn_def]; exact_mod_cast Finset.card_le_card hYS
  have hc0 : ∀ p r, 0 ≤ c p r := fun p r => Nat.cast_nonneg _
  have hcn : ∀ p ∈ Y, ∀ r, c p r ≤ n := by
    intro p hp r
    simp only [c]
    rw [hn_def]
    exact_mod_cast Finset.card_le_card (Finset.inter_subset_left.trans (hBS p hp))
  set Q1 := ∑ p ∈ Y, ∑ r ∈ Y, c p r with hQ1
  set Q2 := ∑ p ∈ Y, ∑ r ∈ Y, c p r ^ 2 with hQ2
  -- first Cauchy-Schwarz
  have hA : ε * n ^ 2 ≤ ∑ x ∈ S, D x := by rw [← h1]; exact hsum
  have cs1 := sq_sum_le_card_mul_sum_sq (s := S) (f := D)
  rw [← h2] at cs1
  have hA0 : 0 ≤ ε * n ^ 2 := by positivity
  have hQ1low : ε ^ 2 * n ^ 3 ≤ Q1 := by
    have h' : n * (ε ^ 2 * n ^ 3) ≤ n * Q1 := by
      have := pow_le_pow_left₀ hA0 hA 2
      nlinarith
    exact le_of_mul_le_mul_left h' hn
  -- second Cauchy-Schwarz over pairs
  have cs2 := sq_sum_le_card_mul_sum_sq (s := Y ×ˢ Y) (f := fun q => c q.1 q.2)
  rw [Finset.sum_product, Finset.sum_product, Finset.card_product] at cs2
  have hYY : ((Y.card * Y.card : ℕ) : ℝ) ≤ n ^ 2 := by
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) Y.card]
  have hQ20 : 0 ≤ Q2 := Finset.sum_nonneg (fun p _ => Finset.sum_nonneg (fun r _ => sq_nonneg _))
  have hQ2low : ε ^ 4 * n ^ 4 ≤ Q2 := by
    have hQ1sq : (ε ^ 2 * n ^ 3) ^ 2 ≤ Q1 ^ 2 := pow_le_pow_left₀ (by positivity) hQ1low 2
    have h3 : Q1 ^ 2 ≤ n ^ 2 * Q2 := cs2.trans (mul_le_mul_of_nonneg_right hYY hQ20)
    have h' : n ^ 2 * (ε ^ 4 * n ^ 4) ≤ n ^ 2 * Q2 := by nlinarith
    exact le_of_mul_le_mul_left h' (by positivity)
  -- upper bounds for the linear and diagonal terms
  have hQ1up : Q1 ≤ n ^ 3 := by
    calc Q1 ≤ ∑ p ∈ Y, ∑ r ∈ Y, n :=
          Finset.sum_le_sum (fun p hp => Finset.sum_le_sum (fun r _ => hcn p hp r))
      _ = (Y.card : ℝ) * ((Y.card : ℝ) * n) := by simp
      _ ≤ n * (n * n) := by
          have : (Y.card : ℝ) * n ≤ n * n := mul_le_mul_of_nonneg_right hYn hn.le
          nlinarith [Nat.cast_nonneg (α := ℝ) Y.card]
      _ = n ^ 3 := by ring
  have hdiag : ∑ p ∈ Y, (c p p ^ 2 - c p p) ≤ n ^ 3 := by
    calc ∑ p ∈ Y, (c p p ^ 2 - c p p) ≤ ∑ _p ∈ Y, n ^ 2 := by
          apply Finset.sum_le_sum
          intro p hp
          have := hcn p hp p
          have := hc0 p p
          nlinarith
      _ = (Y.card : ℝ) * n ^ 2 := by simp
      _ ≤ n * n ^ 2 := mul_le_mul_of_nonneg_right hYn (by positivity)
      _ = n ^ 3 := by ring
  -- the target sum
  have hterm : ∀ m : ℕ, (m : ℝ) ^ 2 - m ≤ ((m * (m - 1) : ℕ) : ℝ) := by
    intro m
    rcases m with _ | m
    · simp
    · push_cast [Nat.succ_sub_one]
      ring_nf
      exact le_refl _
  have hmain : Q2 - Q1 - ∑ p ∈ Y, (c p p ^ 2 - c p p) ≤
      ∑ p ∈ Y, ∑ r ∈ Y.erase p,
        ((((Bf p ∩ Bf r).card * ((Bf p ∩ Bf r).card - 1) : ℕ)) : ℝ) := by
    calc Q2 - Q1 - ∑ p ∈ Y, (c p p ^ 2 - c p p)
        = ∑ p ∈ Y, ((∑ r ∈ Y, (c p r ^ 2 - c p r)) - (c p p ^ 2 - c p p)) := by
          rw [hQ1, hQ2]
          simp only [Finset.sum_sub_distrib]
          try ring
      _ = ∑ p ∈ Y, ∑ r ∈ Y.erase p, (c p r ^ 2 - c p r) := by
          apply Finset.sum_congr rfl
          intro p hp
          rw [Finset.sum_erase_eq_sub hp]
      _ ≤ _ := Finset.sum_le_sum (fun p _ => Finset.sum_le_sum (fun r _ => hterm _))
  refine le_trans ?_ hmain
  nlinarith [hQ2low, hQ1up, hdiag, hn4, hn]
