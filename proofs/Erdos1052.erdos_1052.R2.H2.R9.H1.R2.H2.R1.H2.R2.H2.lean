import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R9_H1_R2_H2_R1_H2_R2

/-! Bounded exponents for products of a bounded number of reciprocal factors. -/
private lemma tuple_bound (k : ℕ) (r : ℚ) :
    ∃ M : ℕ, ∀ (a : ℕ) (f : Fin k → ℕ), (∀ i, 0 < f i) →
      (1 + 1 / (2 : ℚ)^a) * ∏ i, (1 + 1 / (f i : ℚ)) = r → a ≤ M := by
  classical
  by_contra! h
  choose a f hp he ha using h
  obtain ⟨g, hg⟩ := wellQuasiOrdered_le.exists_monotone_subseq f
  let j := a (g 0)
  have hlt : a (g 0) < a (g j) :=
    lt_of_le_of_lt (g.strictMono.id_le j) (ha (g j))
  have hpow : (2 : ℚ) ^ a (g 0) < 2 ^ a (g j) :=
    pow_lt_pow_right₀ (by norm_num) hlt
  have hprod : (∏ i, (1 + 1 / (f (g j) i : ℚ))) ≤
      ∏ i, (1 + 1 / (f (g 0) i : ℚ)) := by
    apply Finset.prod_le_prod
    · intros
      positivity
    · intro i _
      apply add_le_add_right
      apply one_div_le_one_div_of_le
      · exact_mod_cast hp (g 0) i
      · exact_mod_cast hg 0 j (Nat.zero_le _) i
  have hpos : 0 < ∏ i, (1 + 1 / (f (g j) i : ℚ)) :=
    Finset.prod_pos fun i _ => by positivity
  have hstrict := mul_lt_mul_of_pos_right
    (add_lt_add_right (one_div_lt_one_div_of_lt (by positivity) hpow) (1 : ℚ)) hpos
  have hle := mul_le_mul_of_nonneg_left hprod
    (show 0 ≤ 1 + 1 / (2 : ℚ)^a (g 0) by positivity)
  exact (lt_of_lt_of_le hstrict hle).ne ((he _).trans (he _).symm)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R9_H1_R2_H2_R1_H2_R2.H2 := by
  classical
  intro A C K hA hC
  choose M hM using fun k => tuple_bound k ((C : ℚ) / A)
  refine ⟨(Finset.range (K+1)).sup M, ?_⟩
  intro a S hs hp he
  let e := S.equivFin.symm
  apply le_trans _ (Finset.le_sup (f := M) (Finset.mem_range.mpr (Nat.lt_succ_of_le hs)))
  apply hM S.card a (fun i => (e i).val) (fun i => hp _ (e i).property)
  rw [e.prod_comp (fun p : S => 1 + 1 / (p.val : ℚ))]
  rw [Finset.prod_coe_sort (s := S) (f := fun p : ℕ => 1 + 1 / (p : ℚ))]
  have hn : ∀ p ∈ S, (p : ℚ) ≠ 0 := fun p h => by exact_mod_cast (hp p h).ne'
  have hfac : ∀ p ∈ S, 1 + 1 / (p : ℚ) = (1+p) / p := by
    intro p h
    field_simp [hn p h] <;> ring
  rw [Finset.prod_congr rfl hfac, Finset.prod_div_distrib]
  have he' : (1 + (2 : ℚ)^a) * A * (∏ p ∈ S, (1+(p : ℚ))) =
      2^a * C * ∏ p ∈ S, (p : ℚ) := by
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_prod, Nat.cast_one, Nat.cast_ofNat] using congrArg (fun n : ℕ => (n : ℚ)) he
  have hden := Finset.prod_ne_zero_iff.mpr hn
  field_simp [hden, (show (A : ℚ) ≠ 0 by exact_mod_cast hA.ne')]
  linarith only [he']

