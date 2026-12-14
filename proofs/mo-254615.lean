import OMAStatements.S_mo_254615

open OMA.S_mo_254615

theorem OMA.solution : type_of% @OMA.S_mo_254615.main := by
  intro n hn
  have hpos :
      ((Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter fun p => p.1 * p.2 = n).card =
        n.divisors.card := by
    refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
      exact Nat.mem_divisors.2 ⟨⟨p.2, hp.2.symm⟩, hn.ne'⟩
    · intro p₁ hp₁ p₂ hp₂ hEq
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp₁ hp₂
      have h1 : p₁.1 = p₂.1 := hEq
      have hpos1 : 0 < p₁.1 := hp₁.1.1.1
      have h2 : p₁.2 = p₂.2 := Nat.eq_of_mul_eq_mul_left hpos1 (by rw [hp₁.2, ← hp₂.2, h1])
      exact Prod.ext h1 h2
    · intro d hd
      rcases Nat.mem_divisors.1 hd with ⟨⟨k, hk⟩, _⟩
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos ⟨k, hk⟩ hn
      have hk_pos : 0 < k := by
        by_contra h
        have hk0 : k = 0 := by omega
        rw [hk0, mul_zero] at hk
        omega
      have hd_le : d ≤ n := Nat.le_of_dvd hn ⟨k, hk⟩
      have hk_le : k ≤ n := Nat.le_of_dvd hn ⟨d, by rw [mul_comm]; exact hk⟩
      refine ⟨(d, k), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      exact ⟨⟨⟨hd_pos, hd_le⟩, ⟨hk_pos, hk_le⟩⟩, hk.symm⟩
  refine ⟨hpos, ?_⟩
  let S := (Finset.Icc (-(n : ℤ)) (n : ℤ) ×ˢ Finset.Icc (-(n : ℤ)) (n : ℤ)).filter
    fun p => p.1 * p.2 = (n : ℤ)
  have hbij : S.card = (n.divisors ×ˢ (Finset.univ : Finset Bool)).card := by
    refine Finset.card_bij
      (fun p _ => (p.1.natAbs, decide (0 < p.1))) ?_ ?_ ?_
    · intro p hp
      simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
      simp only [Finset.mem_product, Finset.mem_univ, and_true]
      refine Nat.mem_divisors.2 ⟨?_, hn.ne'⟩
      refine ⟨p.2.natAbs, ?_⟩
      have habs := congrArg Int.natAbs hp.2
      rw [Int.natAbs_mul, Int.natAbs_natCast] at habs
      exact habs.symm
    · intro p₁ hp₁ p₂ hp₂ hEq
      simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp₁ hp₂
      simp only [Prod.mk.injEq, decide_eq_decide] at hEq
      have hp1_ne : p₁.1 ≠ 0 := by
        intro h0
        rw [h0, zero_mul] at hp₁
        omega
      have hp2_ne : p₂.1 ≠ 0 := by
        intro h0
        rw [h0, zero_mul] at hp₂
        omega
      have h1 : p₁.1 = p₂.1 := by
        rcases lt_or_gt_of_ne hp1_ne with h1neg | h1pos
        · have h2neg : p₂.1 < 0 := by
            have : ¬ (0 < p₂.1) := by rw [← hEq.2]; omega
            omega
          have ha1 : (p₁.1.natAbs : ℤ) = -p₁.1 := Int.ofNat_natAbs_of_nonpos h1neg.le
          have ha2 : (p₂.1.natAbs : ℤ) = -p₂.1 := Int.ofNat_natAbs_of_nonpos h2neg.le
          have hcast : (p₁.1.natAbs : ℤ) = (p₂.1.natAbs : ℤ) := congrArg Nat.cast hEq.1
          omega
        · have h2pos : 0 < p₂.1 := hEq.2.1 h1pos
          have ha1 : (p₁.1.natAbs : ℤ) = p₁.1 := Int.natAbs_of_nonneg h1pos.le
          have ha2 : (p₂.1.natAbs : ℤ) = p₂.1 := Int.natAbs_of_nonneg h2pos.le
          have hcast : (p₁.1.natAbs : ℤ) = (p₂.1.natAbs : ℤ) := congrArg Nat.cast hEq.1
          omega
      have h2 : p₁.2 = p₂.2 := mul_left_cancel₀ hp1_ne (by rw [hp₁.2, ← hp₂.2, h1])
      exact Prod.ext h1 h2
    · intro q hq
      simp only [Finset.mem_product, Finset.mem_univ, and_true] at hq
      rcases Nat.mem_divisors.1 hq with ⟨⟨k, hk⟩, _⟩
      have hd_pos : 0 < q.1 := Nat.pos_of_dvd_of_pos ⟨k, hk⟩ hn
      have hd_le : q.1 ≤ n := Nat.le_of_dvd hn ⟨k, hk⟩
      have hk_le : k ≤ n := Nat.le_of_dvd hn ⟨q.1, by rw [mul_comm]; exact hk⟩
      cases hb : q.2
      · refine ⟨(-(q.1 : ℤ), -(k : ℤ)), ?_, ?_⟩
        · simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
          refine ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, ?_⟩
          rw [neg_mul_neg]
          exact_mod_cast hk.symm
        · ext
          · simp
          · simp [hb]
      · refine ⟨((q.1 : ℤ), (k : ℤ)), ?_, ?_⟩
        · simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
          refine ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, ?_⟩
          exact_mod_cast hk.symm
        · ext
          · simp
          · simp [hb, hd_pos]
  rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_bool, mul_comm]
