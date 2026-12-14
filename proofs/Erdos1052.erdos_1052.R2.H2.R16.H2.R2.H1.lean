import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R16_H2_R2

private lemma fixedSize (k : ℕ) (mass : ℕ → ℚ) (hm : StrictMono mass) :
    {a : ℕ | ∃ P : Finset ℕ, P.card = k ∧ (∀ q ∈ P, 0 < q) ∧
      (∏ q ∈ P, ((q : ℚ)+1)/q) = mass a}.Finite := by
  classical
  by_contra hinf
  obtain ⟨a, ha, hw⟩ := Nat.exists_strictMono_subsequence (fun N => by
    obtain ⟨b, hb, hlt⟩ := Set.Infinite.exists_gt hinf N
    exact ⟨b, hlt, hb⟩)
  choose P hc hp he using hw
  let e (n : ℕ) := (Fintype.equivFinOfCardEq (by simpa using hc n :
    Fintype.card ↥(P n) = k)).symm
  let v (n : ℕ) (i : Fin k) : ℕ := (e n i).val
  have pos (n : ℕ) (i : Fin k) : 0 < (v n i : ℚ) := by
    exact_mod_cast hp n _ (e n i).property
  have eqn (n : ℕ) : (∏ i, ((v n i : ℚ)+1)/v n i) = mass (a n) := by
    calc
      _ = ∏ q : ↥(P n), ((q.val : ℚ)+1)/q.val :=
        (e n).prod_comp (fun q => ((q.val : ℚ)+1)/q.val)
      _ = _ := (Finset.prod_finset_coe _ _).trans (he n)
  obtain ⟨i, j, hij, hv⟩ := wellQuasiOrdered_le v
  apply (hm (ha hij)).not_ge
  rw [← eqn, ← eqn]
  apply Finset.prod_le_prod
  · intro x _
    exact div_nonneg (by linarith [pos j x]) (pos j x).le
  · intro x _
    apply (div_le_div_iff₀ (pos j x) (pos i x)).2
    have h : (v i x : ℚ) ≤ v j x := by exact_mod_cast hv x
    linarith only [h]

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R16_H2_R2.H1 := by
  intro K
  let mass (a : ℕ) := (2*243/((2:ℚ)^8))*((2:ℚ)^a/((2:ℚ)^a+1))
  have hm : StrictMono mass := by
    intro a b hab
    apply mul_lt_mul_of_pos_left _ (by norm_num)
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
    have h : (2:ℚ)^a < 2^b := pow_lt_pow_right₀ (by norm_num) hab
    linarith only [h]
  apply (Set.Finite.biUnion (Finset.range (K+1)).finite_toSet
    (fun k _ => fixedSize k mass hm)).subset
  rintro a ⟨P, hc, hp, he⟩
  exact Set.mem_iUnion₂.mpr ⟨P.card, Finset.mem_range.mpr (by omega), P, rfl, hp, he⟩
