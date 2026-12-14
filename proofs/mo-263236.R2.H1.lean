import OMAReductions.R_mo_263236_R2

/-!
# Proof of H1 for MathOverflow 263236 (Reduction R2)

-- Credit: @bigdegenenergy

Proves `OMA.R_mo_263236_R2.H1`: for all `n, j : ℕ` with `1 ≤ n / 2 ^ j`,
`padicValRat 2 (H n (n / 2 ^ j)) = -((j * (n / 2 ^ j) + padicValNat 2 (n / 2 ^ j).factorial : ℕ) : ℤ)`.
-/

namespace OMA.P_mo_263236_R2_H1

private lemma padicValRat_prod_one_div (S : Finset ℕ) (hS : ∀ i ∈ S, i ≠ 0) :
    padicValRat 2 (∏ i ∈ S, (1 / (i : ℚ))) = - ∑ i ∈ S, (padicValNat 2 i : ℤ) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ha0 : a ≠ 0 := hS a (Finset.mem_insert_self a s)
    have hs0 : ∀ i ∈ s, i ≠ 0 := fun i hi => hS i (Finset.mem_insert_of_mem hi)
    have h1 : (1 / (a : ℚ)) ≠ 0 := one_div_ne_zero (Nat.cast_ne_zero.mpr ha0)
    have h2 : (∏ i ∈ s, (1 / (i : ℚ))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i hi => one_div_ne_zero (Nat.cast_ne_zero.mpr (hs0 i hi))
    rw [Finset.prod_insert ha, Finset.sum_insert ha, padicValRat.mul h1 h2,
      one_div, padicValRat.inv, ← padicValRat_of_nat, ih hs0]
    ring

private lemma padicValNat_prod (S : Finset ℕ) (hS : ∀ i ∈ S, i ≠ 0) :
    padicValNat 2 (∏ i ∈ S, i) = ∑ i ∈ S, padicValNat 2 i := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ha0 : a ≠ 0 := hS a (Finset.mem_insert_self a s)
    have hs0 : ∀ i ∈ s, i ≠ 0 := fun i hi => hS i (Finset.mem_insert_of_mem hi)
    have h2 : ∏ i ∈ s, i ≠ 0 := Finset.prod_ne_zero_iff.mpr hs0
    rw [Finset.prod_insert ha, Finset.sum_insert ha, padicValNat.mul ha0 h2, ih hs0]

private lemma le_padicValRat_sum_of_pos {α : Type*} [DecidableEq α] (T : Finset α)
    (f : α → ℚ) (c : ℤ) (hT : T.Nonempty) (hpos : ∀ x ∈ T, 0 < f x)
    (hle : ∀ x ∈ T, c ≤ padicValRat 2 (f x)) :
    c ≤ padicValRat 2 (∑ x ∈ T, f x) := by
  induction T using Finset.induction_on with
  | empty => simp at hT
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    by_cases hs : s.Nonempty
    · have hsum_pos : 0 < ∑ x ∈ s, f x :=
        Finset.sum_pos (fun x hx => hpos x (Finset.mem_insert_of_mem hx)) hs
      have ha_pos : 0 < f a := hpos a (Finset.mem_insert_self a s)
      have hadd_ne : f a + ∑ x ∈ s, f x ≠ 0 := ne_of_gt (add_pos ha_pos hsum_pos)
      have h1 : c ≤ padicValRat 2 (f a) := hle a (Finset.mem_insert_self a s)
      have h2 : c ≤ padicValRat 2 (∑ x ∈ s, f x) :=
        ih hs (fun x hx => hpos x (Finset.mem_insert_of_mem hx))
          (fun x hx => hle x (Finset.mem_insert_of_mem hx))
      exact le_trans (le_min h1 h2) (padicValRat.min_le_padicValRat_add hadd_ne)
    · rw [Finset.not_nonempty_iff_eq_empty] at hs
      subst hs
      simp only [Finset.sum_empty, add_zero]
      exact hle a (Finset.mem_insert_self a ∅)

end OMA.P_mo_263236_R2_H1

theorem OMA.solution : OMA.R_mo_263236_R2.H1 := by
  intro n j hk
  set k := n / 2 ^ j
  change padicValRat 2 (∑ S ∈ (Finset.Icc 1 n).powersetCard k, ∏ i ∈ S, (1 / (i : ℚ))) =
    -((j * k + padicValNat 2 k.factorial : ℕ) : ℤ)
  let f : Finset ℕ → ℚ := fun S => ∏ i ∈ S, (1 / (i : ℚ))
  let S0 : Finset ℕ := (Finset.Icc 1 k).image (fun m => m * 2 ^ j)
  have hS0_sub : S0 ⊆ Finset.Icc 1 n := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨m, hm, rfl⟩
    rw [Finset.mem_Icc] at hm ⊢
    refine ⟨Nat.mul_pos hm.1 (Nat.pow_pos (by decide : 0 < 2)), ?_⟩
    exact le_trans (Nat.mul_le_mul_right (2 ^ j) hm.2) (Nat.div_mul_le_self n (2 ^ j))
  have hS0_card : S0.card = k := by
    rw [Finset.card_image_of_injective _ (mul_left_injective₀ (by positivity)), Nat.card_Icc]
    omega
  have hS0_mem : S0 ∈ (Finset.Icc 1 n).powersetCard k :=
    Finset.mem_powersetCard.mpr ⟨hS0_sub, hS0_card⟩
  have hS0_ne : ∀ i ∈ S0, i ≠ 0 := fun i hi => by
    have := (Finset.mem_Icc.mp (hS0_sub hi)).1
    omega
  have hsum_S0 : ∑ i ∈ S0, padicValNat 2 i = j * k + padicValNat 2 k.factorial := by
    rw [Finset.sum_image (fun a _ b _ h => mul_right_cancel₀ (by positivity) h)]
    have hterm : ∀ m ∈ Finset.Icc 1 k, padicValNat 2 (m * 2 ^ j) = padicValNat 2 m + j := by
      intro m hm
      have hm0 : m ≠ 0 := by
        have := (Finset.mem_Icc.mp hm).1
        omega
      rw [mul_comm, padicValNat_base_pow_mul (by decide : 1 < 2) hm0 j]
    have hcard_k : (Finset.Icc 1 k).card = k := by rw [Nat.card_Icc]; omega
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, hcard_k,
      smul_eq_mul]
    have hfac : ∑ m ∈ Finset.Icc 1 k, padicValNat 2 m = padicValNat 2 k.factorial := by
      rw [← OMA.P_mo_263236_R2_H1.padicValNat_prod _ (fun m hm => by
        have := (Finset.mem_Icc.mp hm).1; omega),
        ← Finset.Ico_add_one_right_eq_Icc, Finset.prod_Ico_id_eq_factorial]
    rw [hfac, add_comm, mul_comm k j]
  have hfS0_val : padicValRat 2 (f S0) = -((j * k + padicValNat 2 k.factorial : ℕ) : ℤ) := by
    dsimp [f]
    rw [OMA.P_mo_263236_R2_H1.padicValRat_prod_one_div S0 hS0_ne, ← Nat.cast_sum, hsum_S0]
    push_cast
    ring
  let T := ((Finset.Icc 1 n).powersetCard k).erase S0
  have hsplit : ∑ S ∈ (Finset.Icc 1 n).powersetCard k, f S = f S0 + ∑ S ∈ T, f S := by
    exact (Finset.add_sum_erase _ f hS0_mem).symm
  change padicValRat 2 (∑ S ∈ (Finset.Icc 1 n).powersetCard k, f S) = _
  rw [hsplit]
  by_cases hT : T.Nonempty
  · have hf_pos : ∀ S ∈ (Finset.Icc 1 n).powersetCard k, 0 < f S := by
      intro S hS
      have hS_sub := (Finset.mem_powersetCard.mp hS).1
      exact Finset.prod_pos fun i hi =>
        one_div_pos.mpr (Nat.cast_pos.mpr (Finset.mem_Icc.mp (hS_sub hi)).1)
    have hfS0_pos : 0 < f S0 := hf_pos S0 hS0_mem
    have hsumT_pos : 0 < ∑ S ∈ T, f S :=
      Finset.sum_pos (fun S hS => hf_pos S (Finset.mem_of_mem_erase hS)) hT
    have hlt : ∀ S ∈ T, padicValRat 2 (f S0) + 1 ≤ padicValRat 2 (f S) := by
      intro S hS
      have hSne : S ≠ S0 := (Finset.mem_erase.mp hS).1
      have hS_mem : S ∈ (Finset.Icc 1 n).powersetCard k := (Finset.mem_erase.mp hS).2
      have hS_sub : S ⊆ Finset.Icc 1 n := (Finset.mem_powersetCard.mp hS_mem).1
      have hS_card : S.card = k := (Finset.mem_powersetCard.mp hS_mem).2
      have hS_ne : ∀ i ∈ S, i ≠ 0 := fun i hi => by
        have := (Finset.mem_Icc.mp (hS_sub hi)).1
        omega
      have hfS_val : padicValRat 2 (f S) = - ∑ i ∈ S, (padicValNat 2 i : ℤ) :=
        OMA.P_mo_263236_R2_H1.padicValRat_prod_one_div S hS_ne
      rw [hfS0_val, hfS_val, ← Nat.cast_sum]
      suffices hsum_lt : ∑ i ∈ S, padicValNat 2 i < ∑ i ∈ S0, padicValNat 2 i by
        rw [hsum_S0] at hsum_lt
        omega
      have hcard_eq : (S \ S0).card = (S0 \ S).card := by
        have h1 := Finset.card_sdiff_add_card_inter S S0
        have h2 := Finset.card_sdiff_add_card_inter S0 S
        rw [Finset.inter_comm] at h2
        omega
      have hne_S0S : (S0 \ S).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        rw [Finset.sdiff_eq_empty_iff_subset] at hemp
        exact hSne (Finset.eq_of_subset_of_card_le hemp (by omega)).symm
      have hne_SS0 : (S \ S0).Nonempty := by
        rw [← Finset.card_pos, hcard_eq, Finset.card_pos]
        exact hne_S0S
      have hy_lt : ∀ y ∈ S \ S0, padicValNat 2 y < j := by
        intro y hy
        rw [Finset.mem_sdiff] at hy
        have hy_icc := Finset.mem_Icc.mp (hS_sub hy.1)
        have hy0 : y ≠ 0 := by omega
        have hndvd : ¬ (2 ^ j ∣ y) := by
          rintro ⟨m, rfl⟩
          apply hy.2
          refine Finset.mem_image.mpr ⟨m, Finset.mem_Icc.mpr ⟨?_, ?_⟩, mul_comm m (2 ^ j)⟩
          · by_contra hm0
            have hm0' : m = 0 := by omega
            subst hm0'
            simp at hy_icc
          · exact (Nat.le_div_iff_mul_le (by positivity)).mpr (by rw [mul_comm]; exact hy_icc.2)
        have := (Nat.pow_dvd_iff_le_padicValNat (by decide : 2 ≠ 1) hy0).not.mp hndvd
        omega
      have hx_le : ∀ x ∈ S0 \ S, j ≤ padicValNat 2 x := by
        intro x hx
        rw [Finset.mem_sdiff] at hx
        have hx0 : x ≠ 0 := hS0_ne x hx.1
        rcases Finset.mem_image.mp hx.1 with ⟨m, _, rfl⟩
        exact (Nat.pow_dvd_iff_le_padicValNat (by decide : 2 ≠ 1) hx0).mp (dvd_mul_left (2 ^ j) m)
      have hdiff_lt : ∑ y ∈ S \ S0, padicValNat 2 y < ∑ x ∈ S0 \ S, padicValNat 2 x := by
        calc ∑ y ∈ S \ S0, padicValNat 2 y
            < ∑ _y ∈ S \ S0, j := Finset.sum_lt_sum (fun y hy => Nat.le_of_lt (hy_lt y hy))
              (let ⟨y, hy⟩ := hne_SS0; ⟨y, hy, hy_lt y hy⟩)
          _ = (S \ S0).card * j := by simp [Finset.sum_const, smul_eq_mul]
          _ = (S0 \ S).card * j := by rw [hcard_eq]
          _ = ∑ _x ∈ S0 \ S, j := by simp [Finset.sum_const, smul_eq_mul]
          _ ≤ ∑ x ∈ S0 \ S, padicValNat 2 x := Finset.sum_le_sum hx_le
      have hsp1 : ∑ i ∈ S, padicValNat 2 i =
          ∑ z ∈ S ∩ S0, padicValNat 2 z + ∑ y ∈ S \ S0, padicValNat 2 y :=
        (Finset.sum_inter_add_sum_sdiff S S0 (padicValNat 2)).symm
      have hsp2 : ∑ i ∈ S0, padicValNat 2 i =
          ∑ z ∈ S0 ∩ S, padicValNat 2 z + ∑ x ∈ S0 \ S, padicValNat 2 x :=
        (Finset.sum_inter_add_sum_sdiff S0 S (padicValNat 2)).symm
      rw [hsp1, hsp2, Finset.inter_comm S0 S]
      omega
    have hle_sumT : padicValRat 2 (f S0) + 1 ≤ padicValRat 2 (∑ S ∈ T, f S) :=
      OMA.P_mo_263236_R2_H1.le_padicValRat_sum_of_pos T f (padicValRat 2 (f S0) + 1) hT
        (fun S hS => hf_pos S (Finset.mem_of_mem_erase hS)) hlt
    rw [padicValRat.add_eq_of_lt (ne_of_gt (add_pos hfS0_pos hsumT_pos))
      (ne_of_gt hfS0_pos) (ne_of_gt hsumT_pos) (by omega), hfS0_val]
  · rw [Finset.not_nonempty_iff_eq_empty] at hT
    rw [hT, Finset.sum_empty, add_zero, hfS0_val]
