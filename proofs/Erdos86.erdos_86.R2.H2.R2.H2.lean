import OMAReductions.R_Erdos86_erdos_86_R2_H2_R2

/-!
Coordinate deletion removes at most one edge in each selected direction at
each vertex. This counting argument closes the cold-complement implication
in the reduction of @ryan-t-mitchell, using the ancestor flip and degree
identities proved by @sanchan. No structural theorem about square-free hypercube graphs is
needed for this implication.
-/

open Filter SimpleGraph Finset
open OMA.R_Erdos86_erdos_86_R2

namespace Erdos86HotCut

private def cold {n : ℕ} (H : SimpleGraph (Fin n → Bool)) (S : Finset (Fin n)) :
    SimpleGraph (Fin n → Bool) where
  Adj u v := H.Adj u v ∧ ∃ i : Fin n, i ∉ S ∧ v = Function.update u i (!u i)
  symm := by
    constructor
    rintro u v ⟨h, i, hi, rfl⟩
    exact ⟨h.symm, i, hi, (flip_invol u i).symm⟩
  loopless := by
    constructor
    intro u h
    exact H.irrefl h.1

private theorem deleted_edges {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    (hH : H ≤ hypercube n) (S : Finset (Fin n)) :
    2 * H.edgeSet.ncard ≤ 2 * (cold H S).edgeSet.ncard + S.card * 2 ^ n := by
  classical
  have hC : cold H S ≤ hypercube n := fun _ _ h => hH h.1
  have hpoint : ∀ i : Fin n, ∀ v : Fin n → Bool,
      (if H.Adj v (Function.update v i (!v i)) then (1 : ℕ) else 0) ≤
      (if (cold H S).Adj v (Function.update v i (!v i)) then 1 else 0) +
      (if i ∈ S then 1 else 0) := by
    intro i v
    by_cases hi : i ∈ S
    · simp [hi]
      split_ifs <;> omega
    · by_cases hv : H.Adj v (Function.update v i (!v i))
      · have hc : (cold H S).Adj v (Function.update v i (!v i)) := ⟨hv, i, hi, rfl⟩
        simp [hi, hv, hc]
      · simp [hi, hv]
  have hsum := Finset.sum_le_sum (fun i (_hi : i ∈ (univ : Finset (Fin n))) =>
    Finset.sum_le_sum (fun v (_hv : v ∈ (univ : Finset (Fin n → Bool))) => hpoint i v))
  simp only [Finset.sum_add_distrib] at hsum
  rw [sum_adj_dir_eq_sum_degree H hH, sum_adj_dir_eq_sum_degree (cold H S) hC] at hsum
  have hcard : (∑ i : Fin n, ∑ _v : Fin n → Bool, if i ∈ S then (1 : ℕ) else 0) =
      S.card * 2 ^ n := by
    simp [Fintype.card_pi, Fintype.card_fin, Finset.sum_ite_irrel]
  rwa [hcard] at hsum

private theorem impossible_cut {ε : ℝ} (hε : 0 < ε) {n : ℕ}
    (hn : 40000 / ε ^ 2 < (n : ℝ)) (H : SimpleGraph (Fin n → Bool))
    (hH : H ≤ hypercube n)
    (he : (1 / 2 + ε) * n * 2 ^ (n - 1 : ℕ) ≤ (H.edgeSet.ncard : ℝ))
    (S : Finset (Fin n)) (hS : (S.card : ℝ) ^ 2 ≤ 10000 * (n : ℝ))
    (hc : ((cold H S).edgeSet.ncard : ℝ) ≤
      (1 / 2 + ε / 2) * (n : ℝ) * 2 ^ (n - 1 : ℕ)) : False := by
  have hnpos : 0 < (n : ℝ) := lt_trans (div_pos (by norm_num) (sq_pos_of_pos hε)) hn
  have hnNat : 1 ≤ n := by exact_mod_cast (show 0 < n from by exact_mod_cast hnpos)
  have hpow : (2 : ℝ) ^ n = 2 * 2 ^ (n - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hnNat, pow_succ]
    ring
  have hdel : 2 * (H.edgeSet.ncard : ℝ) ≤
      2 * ((cold H S).edgeSet.ncard : ℝ) + (S.card : ℝ) * 2 ^ n := by
    exact_mod_cast deleted_edges H hH S
  rw [hpow] at hdel
  have hfac : 0 < (2 : ℝ) ^ (n - 1) := by positivity
  have hmul : (ε * n) * 2 ^ (n - 1 : ℕ) ≤
      (2 * S.card : ℝ) * 2 ^ (n - 1 : ℕ) := by nlinarith
  have hsmall : ε * n ≤ (2 * S.card : ℝ) := le_of_mul_le_mul_right hmul hfac
  have hsq : (ε * n) ^ 2 ≤ (2 * S.card : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hsmall 2
  have hlarge : 40000 < ε ^ 2 * n := by
    have := (div_lt_iff₀ (sq_pos_of_pos hε)).mp hn
    nlinarith
  have hlarge' := mul_lt_mul_of_pos_right hlarge hnpos
  nlinarith

theorem solution : OMA.R_Erdos86_erdos_86_R2_H2_R2.H2 := by
  classical
  intro ε hε _
  obtain ⟨N, hN⟩ := exists_nat_gt (40000 / ε ^ 2)
  filter_upwards [eventually_ge_atTop N] with n hn
  intro H hH _dbar _V he _hV _hfree hcut
  obtain ⟨S, hS, hrest⟩ := hcut
  have hlarge : 40000 / ε ^ 2 < (n : ℝ) := hN.trans_le (by exact_mod_cast hn)
  exact (impossible_cut hε hlarge H hH he S hS (hrest (cold H S) (by
    intro u v h
    exact h))).elim

end Erdos86HotCut

theorem OMA.solution : OMA.R_Erdos86_erdos_86_R2_H2_R2.H2 := Erdos86HotCut.solution
