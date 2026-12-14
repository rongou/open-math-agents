import OMAStatements.S_arxiv_2610_11760

-- Proof against a statement another account has sent (pull request 126751); not merged yet.
-- Prove EXACTLY this target, or write `theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2610_11760.main)`.

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_11760.main := by
  intro m hm A B MA MB δ hMA hMB hA hB hδ
  -- general term
  set T : Finset (Fin m) → ℝ := fun S => δ ^ S.card * (∏ j ∈ S, B j) * ∏ ℓ ∈ Sᶜ, A ℓ with hT
  have hexp : ∏ ℓ, (A ℓ + δ * B ℓ) = ∑ j ∈ Finset.range (m + 1),
      ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard j, T S := by
    have h1 : ∏ ℓ, (A ℓ + δ * B ℓ) = ∏ ℓ, (δ * B ℓ + A ℓ) := by
      congr 1; funext ℓ; ring
    rw [h1, Fintype.prod_add]
    have h2 := Finset.sum_powerset (Finset.univ : Finset (Fin m))
      (fun t => (∏ a ∈ t, δ * B a) * ∏ a ∈ tᶜ, A a)
    rw [Finset.powerset_univ, Finset.card_univ, Fintype.card_fin] at h2
    rw [h2]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun S _ => ?_
    simp only [hT, Finset.prod_mul_distrib, Finset.prod_const]
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
  set g : ℕ → ℝ := fun j => ∑ S ∈ (Finset.univ : Finset (Fin (m' + 2))).powersetCard j, T S
    with hg
  have hsplit : ∑ j ∈ Finset.range (m' + 2 + 1), g j =
      g 0 + g 1 + ∑ k ∈ Finset.Icc 2 (m' + 2), g k := by
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    have : ∑ k ∈ Finset.Icc 2 (m' + 2), g k = ∑ j ∈ Finset.range (m' + 1), g (j + 1 + 1) := by
      rw [show Finset.Icc 2 (m' + 2) = Finset.Ico 2 (m' + 2 + 1) by rfl,
        Finset.sum_Ico_eq_sum_range]
      refine Finset.sum_congr (by congr 1) fun j _ => ?_
      congr 1; omega
    rw [this]; ring
  have hg0 : g 0 = ∏ ℓ, A ℓ := by
    simp [hg, hT, Finset.powersetCard_zero]
  have hg1 : g 1 = δ * ∑ r, B r * ∏ ℓ ∈ Finset.univ.erase r, A ℓ := by
    simp only [hg, hT, Finset.powersetCard_one, Finset.sum_map, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp [Finset.compl_singleton]
    ring
  have hgk : ∑ k ∈ Finset.Icc 2 (m' + 2), g k = OMA.S_arxiv_2610_11760.remainder (m' + 2) A B δ := by
    unfold OMA.S_arxiv_2610_11760.remainder
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun S hS => ?_
    have hc : S.card = k := (Finset.mem_powersetCard.mp hS).2
    have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
    simp only [hT, hc]
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
    simp only [Nat.add_sub_cancel]
    ring
  refine ⟨by rw [hexp, hsplit, hg0, hg1, hgk], ?_⟩
  unfold OMA.S_arxiv_2610_11760.remainder
  rw [abs_mul, abs_of_nonneg (sq_nonneg δ)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg δ)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hcard : ((Finset.univ : Finset (Fin (m' + 2))).powersetCard k).card = (m' + 2).choose k := by
    simp
  have hterm : ∀ S ∈ (Finset.univ : Finset (Fin (m' + 2))).powersetCard k,
      |δ ^ (k - 2) * (∏ j ∈ S, B j) * ∏ ℓ ∈ Sᶜ, A ℓ| ≤ MB ^ k * MA ^ (m' + 2 - k) := by
    intro S hS
    have hc : S.card = k := (Finset.mem_powersetCard.mp hS).2
    have hcc : Sᶜ.card = m' + 2 - k := by rw [Finset.card_compl, Fintype.card_fin, hc]
    rw [abs_mul, abs_mul, Finset.abs_prod, Finset.abs_prod, abs_pow]
    have h1 : |δ| ^ (k - 2) ≤ 1 := pow_le_one₀ (abs_nonneg δ) hδ
    have h2 : ∏ j ∈ S, |B j| ≤ MB ^ k := by
      rw [← hc, ← Finset.prod_const]
      exact Finset.prod_le_prod (fun j _ => abs_nonneg _) (fun j _ => hB j)
    have h3 : ∏ ℓ ∈ Sᶜ, |A ℓ| ≤ MA ^ (m' + 2 - k) := by
      rw [← hcc, ← Finset.prod_const]
      exact Finset.prod_le_prod (fun j _ => abs_nonneg _) (fun j _ => hA j)
    have h2' : 0 ≤ ∏ j ∈ S, |B j| := Finset.prod_nonneg fun j _ => abs_nonneg _
    have h3' : 0 ≤ ∏ ℓ ∈ Sᶜ, |A ℓ| := Finset.prod_nonneg fun j _ => abs_nonneg _
    calc |δ| ^ (k - 2) * (∏ j ∈ S, |B j|) * ∏ ℓ ∈ Sᶜ, |A ℓ|
        ≤ 1 * MB ^ k * MA ^ (m' + 2 - k) := by
          apply mul_le_mul (mul_le_mul h1 h2 h2' zero_le_one) h3 h3' (by positivity)
      _ = MB ^ k * MA ^ (m' + 2 - k) := by ring
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, hcard, nsmul_eq_mul]
  ring_nf
  exact le_refl _
