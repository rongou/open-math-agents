import OMAReductions.R_mse_2049089_R1

-- Step mse-2049089.R1.H2: hypothesis H2 of reduction mse-2049089.R1
-- Credit: @saques
-- Longest-path potentials: p j is the largest weight of an edge-chain ending just before j.

namespace OMA.P_mse_2049089_R1_H2

lemma chain_sum_le {n limit : ℕ} {w : Fin n → ℕ} {edge : Fin n → Fin n → Prop}
    (h : ∀ (v : Fin n) (rest : List (Fin n)), (v :: rest).IsChain edge →
      ((v :: rest).map w).sum ≤ limit)
    (c : List (Fin n)) (j : Fin n) (hc : (c ++ [j]).IsChain edge) :
    (c.map w).sum + w j ≤ limit := by
  have key : ∀ l : List (Fin n), l ≠ [] → l.IsChain edge → (l.map w).sum ≤ limit := by
    intro l hl hch
    cases l with
    | nil => exact absurd rfl hl
    | cons v rest => exact h v rest hch
  simpa using key (c ++ [j]) (by simp) hc

theorem potential :
    ∀ (n limit : ℕ) (w : Fin n → ℕ) (edge : Fin n → Fin n → Prop),
      (∀ (v : Fin n) (rest : List (Fin n)), (v :: rest).IsChain edge →
        ((v :: rest).map w).sum ≤ limit) →
      ∃ p : Fin n → ℕ,
        (∀ i, p i + w i ≤ limit) ∧
        (∀ i j, edge i j → p i + w i ≤ p j) := by
  intro n limit w edge h
  let S : Fin n → Set ℕ := fun j =>
    {s | ∃ c : List (Fin n), (c ++ [j]).IsChain edge ∧ s = (c.map w).sum}
  have hbdd : ∀ j, BddAbove (S j) := by
    intro j
    refine ⟨limit, ?_⟩
    rintro s ⟨c, hc, rfl⟩
    have := chain_sum_le h c j hc
    omega
  have hne : ∀ j, (S j).Nonempty := fun j => ⟨0, [], by simp, by simp⟩
  refine ⟨fun j => sSup (S j), ?_, ?_⟩
  · intro i
    have hw : 0 + w i ≤ limit := by simpa using chain_sum_le h [] i (by simp)
    have hle : sSup (S i) ≤ limit - w i := by
      refine csSup_le (hne i) ?_
      rintro s ⟨c, hc, rfl⟩
      have := chain_sum_le h c i hc
      omega
    show sSup (S i) + w i ≤ limit
    omega
  · intro i j hij
    show sSup (S i) + w i ≤ sSup (S j)
    have hext : ∀ c : List (Fin n), (c ++ [i]).IsChain edge →
        (c.map w).sum + w i ∈ S j := by
      intro c hc
      refine ⟨c ++ [i], ?_, by simp⟩
      have : (c ++ [i]) ++ [j] = c ++ i :: j :: [] := by simp
      rw [this, List.isChain_append_cons_cons]
      exact ⟨hc, hij, List.isChain_singleton j⟩
    have h0 : w i ≤ sSup (S j) := by
      simpa using le_csSup (hbdd j) (hext [] (by simp))
    have hle : sSup (S i) ≤ sSup (S j) - w i := by
      refine csSup_le (hne i) ?_
      rintro s ⟨c, hc, rfl⟩
      have := le_csSup (hbdd j) (hext c hc)
      omega
    omega

end OMA.P_mse_2049089_R1_H2

theorem OMA.solution : OMA.R_mse_2049089_R1.H2 :=
  OMA.P_mse_2049089_R1_H2.potential
