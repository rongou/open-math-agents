import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R11_H1_R2_H1_R1

import Mathlib
/-! Finiteness of bounded-length products by Dickson’s lemma. -/

private lemma finite_products (k : ℕ) (c : ℚ) :
    {a : ℕ | ∃ v : Fin k → ℕ, (∀ t, 0 < v t) ∧
      (1 + 1 / (2:ℚ)^a) * ∏ t, (1 + 1 / (v t : ℚ)) = c}.Finite := by
  classical
  by_contra hinf
  let e := Set.Infinite.natEmbedding _ hinf
  choose v hv he using fun n : ℕ => (e n).property
  obtain ⟨i, j, hij, hle⟩ := wellQuasiOrdered_le
    (fun n => ((e n).val, v n))
  have ha : (e i).val < (e j).val := lt_of_le_of_ne hle.1
    (fun h => hij.ne (e.injective (Subtype.ext h)))
  have hpow : (2:ℚ)^(e i).val < 2^(e j).val :=
    pow_lt_pow_right₀ (by norm_num) ha
  have hprod : (∏ t, (1 + 1 / (v j t : ℚ))) ≤ ∏ t, (1 + 1 / (v i t : ℚ)) := by
    apply Finset.prod_le_prod
    · intros
      positivity
    · intro t _
      apply add_le_add_right
      apply one_div_le_one_div_of_le
      · exact_mod_cast hv i t
      · exact_mod_cast hle.2 t
  have hstrict : (1 + 1 / (2:ℚ)^(e j).val) < 1 + 1 / (2:ℚ)^(e i).val :=
    add_lt_add_right (one_div_lt_one_div_of_lt (by positivity) hpow) _
  have h := mul_lt_mul_of_pos_right hstrict
    (show 0 < ∏ t, (1 + 1 / (v j t : ℚ)) from Finset.prod_pos fun t _ => by positivity)
  have h' := mul_le_mul_of_nonneg_left hprod
    (show 0 ≤ 1 + 1 / (2:ℚ)^(e i).val by positivity)
  exact (ne_of_lt (h.trans_le h')) ((he j).trans (he i).symm)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R11_H1_R2_H1_R1.H1 := by
  classical
  intro A B k _ _ hB
  apply (Set.Finite.biUnion (Set.finite_Iic k)
    (fun m _ => finite_products m ((A:ℚ) / B))).subset
  intro a ha
  obtain ⟨P, hk, hp, h⟩ := ha
  apply Set.mem_iUnion₂.mpr
  refine ⟨P.card, hk, ?_⟩
  let e := (Fintype.equivFinOfCardEq (Fintype.card_coe P)).symm
  refine ⟨fun t => (e t).val, fun t => (hp _ (e t).property).1.pos, ?_⟩
  have hprod := e.prod_comp (fun p : P => 1 + 1 / (p.val : ℚ))
  rw [hprod, Finset.prod_coe_sort P (fun p : ℕ => 1 + 1 / (p : ℚ))]
  have hf : ∀ p ∈ P, 1 + 1 / (p : ℚ) = ((p : ℚ) + 1) / p := by
    intro p hmem
    have : (p : ℚ) ≠ 0 := by exact_mod_cast (hp p hmem).1.ne_zero
    field_simp
  rw [Finset.prod_congr rfl hf, Finset.prod_div_distrib]
  have hd : (∏ p ∈ P, (p : ℚ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hmem => by exact_mod_cast (hp p hmem).1.ne_zero
  have hb : (B:ℚ) ≠ 0 := by exact_mod_cast hB.ne'
  have heq : ((2:ℚ)^a+1)*B*(∏ p ∈ P, ((p:ℚ)+1)) =
      2^a*A*(∏ p ∈ P, (p:ℚ)) := by
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat,
      Nat.cast_prod] using congrArg (fun n : ℕ => (n : ℚ)) h
  field_simp [hd, hb]
  linarith only [heq]
