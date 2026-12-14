import OMAReductions.R_Erdos142_erdos_142_variants_lower_R60_H2_R2_H2_R1_H2_R1

-- Step Erdos142.erdos_142.variants.lower.R60.H2.R2.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos142.erdos_142.variants.lower.R60.H2.R2.H2.R1.H2.R1
-- Credit: @YevhenDiachenko0 (retargeted copy; the proof itself is the merged main proof cited below)
-- H1 has the same text as hypothesis H1 of reduction Erdos142.erdos_142.variants.lower.R60.H2.R2.H2.R1.H2.R2, proved on main.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos142.erdos_142.variants.lower.R60.H2.R2.H2.R1.H2.R2.H1.lean

open Real

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R60_H2_R2_H2_R1_H2_R1.H1 := by
  intro N q A hN hA hqA
  have hqpos : 0 < q := by
    by_contra h; push_neg at h
    have : q = 0 := by omega
    subst this; simp at hqA; omega
  have hstep : ∀ U : Finset ℕ, U ⊆ Finset.Icc 1 N →
      ∃ t : ℕ, ((U.filter (fun x => ¬ ∃ y ∈ A, y + t = x + N)).card : ℝ) ≤
        (1 - 1 / (2 * (q : ℝ))) * (U.card : ℝ) := by
    intro U hU
    let hit (t : ℕ) : Finset ℕ := U.filter (fun x => ∃ y ∈ A, y + t = x + N)
    have hsum_ge : U.card * A.card ≤ ∑ t ∈ Finset.Icc 1 (2 * N), (hit t).card := by
      have hswap : ∑ t ∈ Finset.Icc 1 (2 * N), (hit t).card =
          ∑ x ∈ U, ((Finset.Icc 1 (2 * N)).filter (fun t => ∃ y ∈ A, y + t = x + N)).card := by
        simp only [hit, Finset.card_filter]
        exact Finset.sum_comm
      rw [hswap]
      calc U.card * A.card = ∑ _x ∈ U, A.card := by simp
        _ ≤ ∑ x ∈ U, ((Finset.Icc 1 (2 * N)).filter (fun t => ∃ y ∈ A, y + t = x + N)).card := by
          apply Finset.sum_le_sum
          intro x hx
          obtain ⟨hx1, hx2⟩ := Finset.mem_Icc.mp (hU hx)
          refine Finset.card_le_card_of_injOn (fun y => x + N - y) ?_ ?_
          · intro y hy
            dsimp only
            obtain ⟨hy1, hy2⟩ := Finset.mem_Icc.mp (hA (Finset.mem_coe.mp hy))
            exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
              ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, y, Finset.mem_coe.mp hy, by omega⟩)
          · intro y₁ hy₁ y₂ hy₂ heq
            dsimp only at heq
            obtain ⟨hy₁1, hy₁2⟩ := Finset.mem_Icc.mp (hA (Finset.mem_coe.mp hy₁))
            obtain ⟨hy₂1, hy₂2⟩ := Finset.mem_Icc.mp (hA (Finset.mem_coe.mp hy₂))
            omega
    have hne : (Finset.Icc 1 (2 * N)).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
    obtain ⟨t, ht, hmax⟩ := Finset.exists_max_image (Finset.Icc 1 (2 * N)) (fun t => (hit t).card) hne
    have hle_max : ∑ s ∈ Finset.Icc 1 (2 * N), (hit s).card ≤ (2 * N) * (hit t).card := by
      calc ∑ s ∈ Finset.Icc 1 (2 * N), (hit s).card
          ≤ ∑ _s ∈ Finset.Icc 1 (2 * N), (hit t).card := Finset.sum_le_sum (fun s hs => hmax s hs)
        _ = (2 * N) * (hit t).card := by simp [Nat.card_Icc]
    have hhit_nat : U.card ≤ 2 * q * (hit t).card := by
      have h1 : U.card * N ≤ 2 * N * q * (hit t).card := by
        calc U.card * N ≤ U.card * (q * A.card) := Nat.mul_le_mul_left _ hqA
          _ = q * (U.card * A.card) := by ring
          _ ≤ q * ((2 * N) * (hit t).card) := Nat.mul_le_mul_left _ (hsum_ge.trans hle_max)
          _ = 2 * N * q * (hit t).card := by ring
      exact Nat.le_of_mul_le_mul_right (by linarith : U.card * N ≤ (2 * q * (hit t).card) * N) hN
    have hpart : (U.filter (fun x => ¬ ∃ y ∈ A, y + t = x + N)).card + (hit t).card = U.card := by
      simpa [hit, add_comm] using Finset.card_filter_add_card_filter_not
        (s := U) (p := fun x => ∃ y ∈ A, y + t = x + N)
    refine ⟨t, ?_⟩
    have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqpos
    have hhitR : (U.card : ℝ) ≤ 2 * (q : ℝ) * ((hit t).card : ℝ) := by exact_mod_cast hhit_nat
    have hpartR : ((U.filter (fun x => ¬ ∃ y ∈ A, y + t = x + N)).card : ℝ) + ((hit t).card : ℝ) =
        (U.card : ℝ) := by exact_mod_cast hpart
    have hdiv : (U.card : ℝ) / (2 * (q : ℝ)) ≤ ((hit t).card : ℝ) :=
      (div_le_iff₀ (by positivity)).mpr (by linarith)
    calc ((U.filter (fun x => ¬ ∃ y ∈ A, y + t = x + N)).card : ℝ)
        = (U.card : ℝ) - ((hit t).card : ℝ) := by linarith
      _ ≤ (U.card : ℝ) - (U.card : ℝ) / (2 * (q : ℝ)) := by linarith
      _ = (1 - 1 / (2 * (q : ℝ))) * (U.card : ℝ) := by ring
  have hiter : ∀ m : ℕ, ∃ s : Fin m → ℕ,
      (((Finset.Icc 1 N).filter (fun x => ¬ ∃ j : Fin m, ∃ y ∈ A, y + s j = x + N)).card : ℝ) ≤
        (N : ℝ) * (1 - 1 / (2 * (q : ℝ))) ^ m := by
    intro m
    induction m with
    | zero =>
      refine ⟨Fin.elim0, ?_⟩
      simp [Nat.card_Icc]
    | succ m ih =>
      obtain ⟨s, hs⟩ := ih
      set U := (Finset.Icc 1 N).filter (fun x => ¬ ∃ j : Fin m, ∃ y ∈ A, y + s j = x + N)
      obtain ⟨t, ht⟩ := hstep U (Finset.filter_subset _ _)
      let s' : Fin (m + 1) → ℕ := fun j => if h : j.val < m then s ⟨j.val, h⟩ else t
      refine ⟨s', ?_⟩
      have hflt : (Finset.Icc 1 N).filter (fun x => ¬ ∃ j : Fin (m + 1), ∃ y ∈ A, y + s' j = x + N) =
          U.filter (fun x => ¬ ∃ y ∈ A, y + t = x + N) := by
        ext x
        simp only [U, Finset.mem_filter]
        constructor
        · rintro ⟨hx, hnot⟩
          refine ⟨⟨hx, ?_⟩, ?_⟩
          · rintro ⟨j, y, hy, heq⟩
            refine hnot ⟨j.castSucc, y, hy, ?_⟩
            simpa [s', j.isLt] using heq
          · rintro ⟨y, hy, heq⟩
            refine hnot ⟨Fin.last m, y, hy, ?_⟩
            simpa [s'] using heq
        · rintro ⟨⟨hx, h1⟩, h2⟩
          refine ⟨hx, ?_⟩
          rintro ⟨j, y, hy, heq⟩
          by_cases hj : j.val < m
          · exact h1 ⟨⟨j.val, hj⟩, y, hy, by simpa [s', hj] using heq⟩
          · exact h2 ⟨y, hy, by simpa [s', hj] using heq⟩
      rw [hflt]
      have hbase_nonneg : 0 ≤ 1 - 1 / (2 * (q : ℝ)) := by
        have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqpos
        have : 1 / (2 * (q : ℝ)) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
        linarith
      calc ((U.filter (fun x => ¬ ∃ y ∈ A, y + t = x + N)).card : ℝ)
          ≤ (1 - 1 / (2 * (q : ℝ))) * (U.card : ℝ) := ht
        _ ≤ (1 - 1 / (2 * (q : ℝ))) * ((N : ℝ) * (1 - 1 / (2 * (q : ℝ))) ^ m) :=
            mul_le_mul_of_nonneg_left hs hbase_nonneg
        _ = (N : ℝ) * (1 - 1 / (2 * (q : ℝ))) ^ (m + 1) := by rw [pow_succ]; ring
  let m : ℕ := ⌊2 * (q : ℝ) * (1 + Real.log (N : ℝ))⌋₊ + 1
  have hlogN_nonneg : 0 ≤ Real.log (N : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hN)
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqpos
  have hm_le : (m : ℝ) ≤ 4 * (q : ℝ) * (1 + Real.log (N : ℝ)) := by
    have hfl : (⌊2 * (q : ℝ) * (1 + Real.log (N : ℝ))⌋₊ : ℝ) ≤ 2 * (q : ℝ) * (1 + Real.log (N : ℝ)) :=
      Nat.floor_le (by positivity)
    have h2 : (1 : ℝ) ≤ 2 * (q : ℝ) * (1 + Real.log (N : ℝ)) := by nlinarith
    push_cast [m]
    linarith
  have hm_gt : 2 * (q : ℝ) * (1 + Real.log (N : ℝ)) < (m : ℝ) := by
    push_cast [m]
    exact Nat.lt_floor_add_one (2 * (q : ℝ) * (1 + Real.log (N : ℝ)))
  obtain ⟨s, hs⟩ := hiter m
  refine ⟨m, hm_le, s, ?_⟩
  have hlt1 : (N : ℝ) * (1 - 1 / (2 * (q : ℝ))) ^ m < 1 := by
    have h1 : 1 - 1 / (2 * (q : ℝ)) ≤ Real.exp (-(1 / (2 * (q : ℝ)))) := by
      have := Real.add_one_le_exp (-(1 / (2 * (q : ℝ))))
      linarith
    have hbase_nonneg : 0 ≤ 1 - 1 / (2 * (q : ℝ)) := by
      have : 1 / (2 * (q : ℝ)) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
      linarith
    have h2 : (1 - 1 / (2 * (q : ℝ))) ^ m ≤ Real.exp (-(m : ℝ) / (2 * (q : ℝ))) := by
      calc (1 - 1 / (2 * (q : ℝ))) ^ m
          ≤ (Real.exp (-(1 / (2 * (q : ℝ))))) ^ m := pow_le_pow_left₀ hbase_nonneg h1 m
        _ = Real.exp ((m : ℝ) * (-(1 / (2 * (q : ℝ))))) := by rw [← Real.exp_nat_mul]
        _ = Real.exp (-(m : ℝ) / (2 * (q : ℝ))) := by congr 1; ring
    have h3 : -(m : ℝ) / (2 * (q : ℝ)) < -(Real.log (N : ℝ)) := by
      have hdiv : 1 + Real.log (N : ℝ) < (m : ℝ) / (2 * (q : ℝ)) :=
        (lt_div_iff₀ (by positivity)).mpr (by linarith)
      rw [neg_div]
      linarith
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    calc (N : ℝ) * (1 - 1 / (2 * (q : ℝ))) ^ m
        ≤ (N : ℝ) * Real.exp (-(m : ℝ) / (2 * (q : ℝ))) :=
          mul_le_mul_of_nonneg_left h2 hNpos.le
      _ < (N : ℝ) * Real.exp (-(Real.log (N : ℝ))) :=
          mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr h3) hNpos
      _ = (N : ℝ) * (N : ℝ)⁻¹ := by rw [Real.exp_neg, Real.exp_log hNpos]
      _ = 1 := mul_inv_cancel₀ hNpos.ne'
  have hcard_lt : (((Finset.Icc 1 N).filter (fun x => ¬ ∃ j : Fin m, ∃ y ∈ A, y + s j = x + N)).card : ℝ) < 1 :=
    lt_of_le_of_lt hs hlt1
  have hcard0 : ((Finset.Icc 1 N).filter (fun x => ¬ ∃ j : Fin m, ∃ y ∈ A, y + s j = x + N)).card = 0 := by
    have : ((Finset.Icc 1 N).filter (fun x => ¬ ∃ j : Fin m, ∃ y ∈ A, y + s j = x + N)).card < 1 := by
      exact_mod_cast hcard_lt
    omega
  intro x hx
  by_contra hnot
  have hmem : x ∈ (Finset.Icc 1 N).filter (fun x => ¬ ∃ j : Fin m, ∃ y ∈ A, y + s j = x + N) :=
    Finset.mem_filter.mpr ⟨hx, hnot⟩
  have hpos : 0 < ((Finset.Icc 1 N).filter (fun x => ¬ ∃ j : Fin m, ∃ y ∈ A, y + s j = x + N)).card :=
    Finset.card_pos.mpr ⟨x, hmem⟩
  omega
