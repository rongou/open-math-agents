import OMAReductions.R_Erdos101_erdos_101_R37_H2_R3_H2_R1_H2_R2

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R37_H2_R3_H2_R1_H2_R2.H1 := by
  classical
  intro δ hδ
  obtain ⟨M, hM⟩ := exists_nat_gt (2 / δ)
  refine ⟨δ ^ 2 / 4, by positivity, M, ?_⟩
  intro n hn A B C _ hB hC T hT hd
  have hn' : (M : ℝ) ≤ n := by exact_mod_cast hn
  have hscale : 2 ≤ δ * n := by
    have := (div_lt_iff₀ hδ).mp (hM.trans_le hn')
    linarith
  let S := B ×ˢ C
  let F := fun y : (ℝ × ℝ) × (ℝ × ℝ) => A.filter fun a => (a,y) ∈ T
  have hsum : T.card = ∑ y ∈ S, (F y).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (t := S)
      (fun t ht => Finset.mem_product.mpr (hT t ht).2)]
    apply Finset.sum_congr rfl
    intro y _
    apply Finset.card_bij (fun t _ => t.1)
    · intro t ht
      obtain ⟨htT, rfl⟩ := Finset.mem_filter.mp ht
      exact Finset.mem_filter.mpr ⟨(hT t htT).1, htT⟩
    · intro t ht u hu he
      exact Prod.ext he ((Finset.mem_filter.mp ht).2.trans (Finset.mem_filter.mp hu).2.symm)
    · intro a ha
      exact ⟨(a,y), Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha).2,rfl⟩,rfl⟩
  let P := S.sigma fun y => (F y).offDiag
  let e : (_ : (ℝ × ℝ) × (ℝ × ℝ)) × ((ℝ × ℝ) × (ℝ × ℝ)) ↪
      ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) :=
    ⟨fun z => (z.2.1,z.2.2,z.1), by rintro ⟨y,a,b⟩ ⟨w,c,d⟩ h; simpa [and_comm, and_left_comm, and_assoc] using h⟩
  refine ⟨P.map e, ?_, ?_⟩
  · let k := δ * n / 2
    have hk : 0 ≤ k := by dsimp [k]; positivity
    have hpoint (y) : k * ((F y).card : ℝ) - k ^ 2 ≤ ((F y).offDiag.card : ℝ) := by
      rw [Finset.offDiag_card, Nat.cast_sub (Nat.le_mul_self _), Nat.cast_mul]
      dsimp [k]
      nlinarith [sq_nonneg (((F y).card : ℝ) - δ * n / 2),
        mul_nonneg (show 0 ≤ δ * n / 2 - 1 by linarith) (Nat.cast_nonneg (F y).card)]
    have hs := Finset.sum_le_sum (s := S) (fun y _ => hpoint y)
    rw [Finset.card_map, Finset.card_sigma, Nat.cast_sum]
    apply le_trans _ hs
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Nat.cast_sum, ← hsum]
    simp only [Finset.sum_const, nsmul_eq_mul]
    have hsize : (S.card : ℝ) ≤ (n : ℝ)^2 := by
      dsimp [S]
      rw [Finset.card_product, Nat.cast_mul, pow_two]
      exact mul_le_mul (by exact_mod_cast hB) (by exact_mod_cast hC) (by positivity) (by positivity)
    have hd' := mul_le_mul_of_nonneg_left hd hk
    have hs' := mul_le_mul_of_nonneg_right hsize (sq_nonneg k)
    dsimp [k] at *
    nlinarith only [hd', hs']
  · intro q hq
    obtain ⟨⟨y,a,b⟩, hz, rfl⟩ := Finset.mem_map.mp hq
    obtain ⟨ha,hb,hab⟩ := Finset.mem_offDiag.mp (Finset.mem_sigma.mp hz).2
    exact ⟨hab,(Finset.mem_filter.mp ha).2,(Finset.mem_filter.mp hb).2⟩
