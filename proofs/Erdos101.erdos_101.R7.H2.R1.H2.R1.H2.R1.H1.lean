import OMAReductions.R_Erdos101_erdos_101_R7_H2_R1_H2_R1_H2_R1

/-! Count wedges in a dense bipartite relation by their common right endpoint. -/

open scoped BigOperators

private lemma countFilter {α : Type*} (S : Finset α) (P : α → Prop) [DecidablePred P] :
    ((S.filter P).card : ℝ) = ∑ x ∈ S, if P x then 1 else 0 := by
  rw [← Finset.sum_filter]
  simp

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R7_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro ε hε
  let δ := ε ^ 2 / 4
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  refine ⟨δ, hδ, N, ?_⟩
  intro V W A B E hW hA hB dense
  let n : ℝ := W.card
  have hn : 1 / δ < n := hN.trans_le (by dsimp [n]; exact_mod_cast hW)
  have hn' : 0 < n := lt_trans (by positivity) hn
  have hsize := (div_lt_iff₀ hδ).mp hn
  have ha : (A.card : ℝ) ≤ n := by dsimp [n]; exact_mod_cast Finset.card_le_card hA
  have hb : (B.card : ℝ) ≤ n := by dsimp [n]; exact_mod_cast Finset.card_le_card hB
  let I := fun (p s : V) => if E p s then (1 : ℝ) else 0
  let d := fun s => ∑ p ∈ A, I p s
  let c := fun (pq : V × V) => ((B.filter (fun s => E pq.1 s ∧ E pq.2 s)).card : ℝ)
  let good := fun pq : V × V => pq.1 ≠ pq.2 ∧ δ * n ≤ c pq
  let G := (A ×ˢ A).filter good
  change δ * n ^ 2 ≤ (G.card : ℝ)
  have edges : ε * n ^ 2 ≤ ∑ s ∈ B, d s := by
    rw [countFilter, Finset.sum_product, Finset.sum_comm] at dense
    exact dense
  have wedges : ∑ pq ∈ A ×ˢ A, c pq = ∑ s ∈ B, (d s)^2 := by
    simp only [c, countFilter, Finset.sum_comm (s := A ×ˢ A) (t := B)]
    apply Finset.sum_congr rfl
    intro s hs
    rw [Finset.sum_product, pow_two]
    simp only [d, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    apply Finset.sum_congr rfl
    intro q hq
    by_cases h : E p s <;> by_cases k : E q s <;> simp [I, h, k]
  have tangent : ∑ s ∈ B, (2 * (ε*n) * d s - (ε*n)^2) ≤ ∑ s ∈ B, (d s)^2 := by
    apply Finset.sum_le_sum
    intro s hs
    nlinarith [sq_nonneg (d s - ε*n)]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at tangent
  simp only [Finset.sum_const, nsmul_eq_mul] at tangent
  have lower : ε^2 * n^3 ≤ ∑ pq ∈ A ×ˢ A, c pq := by
    rw [wedges]
    nlinarith [mul_le_mul_of_nonneg_left edges (show 0 ≤ 2*(ε*n) by positivity),
      mul_le_mul_of_nonneg_right hb (sq_nonneg (ε*n))]
  have upper : ∑ pq ∈ A ×ˢ A, c pq ≤ ∑ pq ∈ A ×ˢ A,
      ((if good pq then (1:ℝ) else 0) * n +
       (if pq.1 = pq.2 then (1:ℝ) else 0) * n + δ*n) := by
    apply Finset.sum_le_sum
    intro pq hpq
    have hc : c pq ≤ n := le_trans (by dsimp [c]; exact_mod_cast Finset.card_filter_le _ _) hb
    by_cases h : good pq <;> by_cases k : pq.1 = pq.2
    all_goals simp only [h, k, if_true, if_false, one_mul, zero_mul, zero_add, add_zero]
    all_goals first | linarith [mul_pos hδ hn'] | exact le_of_lt (lt_of_not_ge (fun hh => h ⟨k, hh⟩))
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← countFilter,
    Finset.sum_const, nsmul_eq_mul, Finset.card_product, Nat.cast_mul] at upper
  have diag : ((A ×ˢ A).filter (fun pq => pq.1 = pq.2)).card = A.card := by
    have eq : (A ×ˢ A).filter (fun pq => pq.1 = pq.2) = A.image (fun p => (p,p)) := by
      ext ⟨p,q⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image, Prod.mk.injEq]
      aesop
    rw [eq, Finset.card_image_of_injective]
    exact fun x y h => congrArg Prod.fst h
  rw [diag, ← countFilter (A ×ˢ A) good] at upper
  change _ ≤ (G.card : ℝ)*n + _ + _ at upper
  have hpair := mul_self_le_mul_self (by positivity : (0:ℝ) ≤ A.card) ha
  by_contra! small
  dsimp only [δ] at hsize small upper
  nlinarith [mul_lt_mul_of_pos_right small hn',
    mul_le_mul_of_nonneg_right ha hn'.le,
    mul_le_mul_of_nonneg_right hpair (show 0 ≤ ε^2/4*n by positivity),
    mul_lt_mul_of_pos_right hsize (show 0 < n^2 by positivity)]
