import OMAReductions.R_Erdos142_erdos_142_variants_lower_R51_H2_R3_H2_R1

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R51_H2_R3_H2_R1.H1 := by
  intro N A hA
  let P := (A ×ˢ A).filter (fun p => p.1 < p.2 ∧ 2 * p.2 - p.1 ∈ A)
  let F := fun d : ℕ => A.filter (fun a => a + d ∈ A ∧ a + 2 * d ∈ A)
  let D := Finset.Icc 1 N
  have count : P.card ≤ (D.sigma F).card := by
    apply Finset.card_le_card_of_injOn (fun p : ℕ × ℕ => (⟨p.2 - p.1, p.1⟩ : Σ _ : ℕ, ℕ))
    · intro ⟨a,b⟩ hp
      obtain ⟨hab, hlt, hend⟩ := Finset.mem_filter.mp hp
      obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab
      change a < b at hlt
      change 2 * b - a ∈ A at hend
      have hmax := (Finset.mem_Icc.mp (hA hb)).2
      change b ≤ N at hmax
      apply Finset.mem_sigma.mpr
      refine ⟨Finset.mem_Icc.mpr ⟨by dsimp; omega, by dsimp; omega⟩, Finset.mem_filter.mpr ⟨ha, ?_⟩⟩
      change a + (b - a) ∈ A ∧ a + 2 * (b - a) ∈ A
      simpa only [show a + (b - a) = b by omega,
        show a + 2 * (b - a) = 2 * b - a by omega] using And.intro hb hend
    · intro ⟨a,b⟩ hp ⟨c,e⟩ hq heq
      have hlt : a < b := (Finset.mem_filter.mp hp).2.1
      have hlt' : c < e := (Finset.mem_filter.mp hq).2.1
      have hd : b - a = e - c := congrArg Sigma.fst heq
      have hs : a = c := congrArg (fun z : Σ _ : ℕ, ℕ => z.2) heq
      exact Prod.ext hs (by dsimp; omega)
  rw [Finset.card_sigma] at count
  have bound : (P.card : ℝ) ≤ ∑ d ∈ D, ((F d).card : ℝ) := by exact_mod_cast count
  change (P.card : ℝ) ^ 2 ≤ (N : ℝ) * ∑ d ∈ D, ((F d).card : ℝ) ^ 2
  apply (pow_le_pow_left₀ (by positivity) bound 2).trans
  simpa [D, Nat.card_Icc] using
    Finset.sum_mul_sq_le_sq_mul_sq D (fun _ => (1 : ℝ)) (fun d => ((F d).card : ℝ))
