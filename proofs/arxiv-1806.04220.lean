import OMAStatements.S_arxiv_1806_04220
open Finset

open OMA.S_arxiv_1806_04220 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1806_04220.main := by
  intro d n μ hμ hsum
  have hov : ∀ q p : LatticePath d n,
      (overlap q p : ℝ) = ∑ k : Fin n, (if pos q k = pos p k then (1 : ℝ) else 0) := by
    intro q p
    unfold overlap
    rw [natCast_card_filter]
  have hrho : rho μ = ∑ q', μ q' * ellAt μ q' := by
    unfold rho ellAt
    rw [sum_comm, sum_div]
    refine sum_congr rfl fun q' _ => ?_
    rw [← mul_div_assoc, mul_sum]
    congr 1
    exact sum_congr rfl fun q _ => by ring
  have hbdd : BddAbove (Set.range (ellAt μ)) := (Set.finite_range _).bddAbove
  have hne : Nonempty (LatticePath d n) := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at hsum
  have key : ∀ p, ellAt μ p ^ 2 ≤ rho μ := by
    intro p
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      simp [ellAt, rho]
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    set a : Fin n → ℝ := fun k => ∑ q, μ q * (if pos q k = pos p k then (1 : ℝ) else 0) with ha
    have h1 : ∑ q, μ q * (overlap q p : ℝ) = ∑ k, a k := by
      rw [ha, sum_comm]
      refine sum_congr rfl fun q _ => ?_
      rw [hov, mul_sum]
    have h2 : ∑ k, a k ^ 2 ≤ ∑ q, ∑ q', μ q * μ q' * (overlap q q' : ℝ) := by
      have : ∑ q, ∑ q', μ q * μ q' * (overlap q q' : ℝ) =
          ∑ k : Fin n, ∑ q, ∑ q', μ q * μ q' * (if pos q k = pos q' k then (1 : ℝ) else 0) := by
        simp_rw [hov, mul_sum]
        exact (sum_congr rfl fun q _ => sum_comm).trans sum_comm
      rw [this]
      refine sum_le_sum fun k _ => ?_
      rw [ha, sq, sum_mul_sum]
      refine sum_le_sum fun q _ => sum_le_sum fun q' _ => ?_
      have := mul_nonneg (hμ q) (hμ q')
      by_cases h1 : pos q k = pos p k
      · by_cases h2 : pos q' k = pos p k
        · rw [if_pos h1, if_pos h2, if_pos (h1.trans h2.symm)]
          exact le_of_eq (by ring)
        · rw [if_neg h2, mul_zero, mul_zero]
          split_ifs <;> simp [this]
      · rw [if_neg h1, mul_zero, zero_mul]
        split_ifs <;> simp [this]
    have h3 : (∑ k, a k) ^ 2 ≤ n * ∑ k, a k ^ 2 := by
      have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin n))) (f := a)
      simpa using this
    unfold ellAt rho
    rw [h1, div_pow, div_le_div_iff₀ (by positivity) hn']
    nlinarith [mul_le_mul_of_nonneg_left h2 hn'.le]
  constructor
  · obtain ⟨p, hp⟩ := Finite.exists_max (ellAt μ)
    have : ell μ = ellAt μ p :=
      le_antisymm (ciSup_le hp) (le_ciSup hbdd p)
    rw [this]
    exact key p
  · rw [hrho]
    calc ∑ q', μ q' * ellAt μ q' ≤ ∑ q', μ q' * ell μ :=
          sum_le_sum fun q' _ => mul_le_mul_of_nonneg_left (le_ciSup hbdd q') (hμ q')
      _ = ell μ := by rw [← sum_mul, hsum, one_mul]
