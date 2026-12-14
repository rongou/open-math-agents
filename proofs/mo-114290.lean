import OMAStatements.S_mo_114290

open OMA.S_mo_114290

theorem OMA.solution : type_of% @OMA.S_mo_114290.main := by
  intro r hr
  refine ⟨{x : ℤ | x % (3 * (r : ℤ)) < 2 * (r : ℤ)}, ?_, ?_⟩
  · intro m
    have hd : (0 : ℤ) < 3 * (r : ℤ) := by omega
    have hmem : ∀ a : ℤ,
        a ∈ @Finset.filter ℤ (· ∈ ({x : ℤ | x % (3 * (r : ℤ)) < 2 * (r : ℤ)} : Set ℤ))
          (fun a => Classical.propDecidable _) (Finset.Ico m (m + 3 * (r : ℤ))) ↔
        a ∈ Finset.Ico m (m + 3 * (r : ℤ)) ∧ a % (3 * (r : ℤ)) < 2 * (r : ℤ) :=
      fun a => @Finset.mem_filter ℤ _ (fun a => Classical.propDecidable _) _ a
    trans (Finset.Ico (0 : ℤ) (2 * (r : ℤ))).card
    · refine Finset.card_bij (fun a _ => a % (3 * (r : ℤ))) ?_ ?_ ?_
      · intro a ha
        have ha' := (hmem a).mp ha
        rw [Finset.mem_Ico]
        exact ⟨Int.emod_nonneg a (by omega), ha'.2⟩
      · intro a₁ ha₁ a₂ ha₂ heq
        have ha₁' := Finset.mem_Ico.mp ((hmem a₁).mp ha₁).1
        have ha₂' := Finset.mem_Ico.mp ((hmem a₂).mp ha₂).1
        have h1 := Int.emod_add_mul_ediv a₁ (3 * (r : ℤ))
        have h2 := Int.emod_add_mul_ediv a₂ (3 * (r : ℤ))
        have hdiff : a₁ - a₂ = (3 * (r : ℤ)) * (a₁ / (3 * (r : ℤ)) - a₂ / (3 * (r : ℤ))) := by
          linarith
        have hq : a₁ / (3 * (r : ℤ)) - a₂ / (3 * (r : ℤ)) = 0 := by nlinarith
        nlinarith
      · intro b hb
        rw [Finset.mem_Ico] at hb
        refine ⟨m + (b - m) % (3 * (r : ℤ)), ?_, ?_⟩
        · refine (hmem _).mpr ⟨Finset.mem_Ico.mpr ⟨?_, ?_⟩, ?_⟩
          · have := Int.emod_nonneg (b - m) (by omega : (3 * (r : ℤ)) ≠ 0)
            omega
          · have := Int.emod_lt_of_pos (b - m) hd
            omega
          · have hmod : (m + (b - m) % (3 * (r : ℤ))) % (3 * (r : ℤ)) = b := by
              rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
              have hsimp : m + (b - m) = b := by ring
              rw [hsimp, Int.emod_eq_of_lt hb.1 (by omega)]
            rw [hmod]
            exact hb.2
        · rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
          have hsimp : m + (b - m) = b := by ring
          rw [hsimp, Int.emod_eq_of_lt hb.1 (by omega)]
    · rw [Int.card_Ico]
      omega
  · intro n ⟨h0, h1, h2⟩
    change n % (3 * (r : ℤ)) < 2 * (r : ℤ) at h0
    change (n + (r : ℤ)) % (3 * (r : ℤ)) < 2 * (r : ℤ) at h1
    change (n + 2 * (r : ℤ)) % (3 * (r : ℤ)) < 2 * (r : ℤ) at h2
    have hnn : 0 ≤ n % (3 * (r : ℤ)) := Int.emod_nonneg n (by omega)
    have hdiv := Int.emod_add_mul_ediv n (3 * (r : ℤ))
    by_cases hlt : n % (3 * (r : ℤ)) < (r : ℤ)
    · have h2eq : (n + 2 * (r : ℤ)) % (3 * (r : ℤ)) = n % (3 * (r : ℤ)) + 2 * (r : ℤ) := by
        have hrew : n + 2 * (r : ℤ) = (n % (3 * (r : ℤ)) + 2 * (r : ℤ)) + (3 * (r : ℤ)) * (n / (3 * (r : ℤ))) := by
          linarith
        rw [hrew, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
      omega
    · have h1eq : (n + (r : ℤ)) % (3 * (r : ℤ)) = n % (3 * (r : ℤ)) + (r : ℤ) := by
        have hrew : n + (r : ℤ) = (n % (3 * (r : ℤ)) + (r : ℤ)) + (3 * (r : ℤ)) * (n / (3 * (r : ℤ))) := by
          linarith
        rw [hrew, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
      omega
