import OMAStatements.S_mo_247897

open OMA.S_mo_247897

namespace OMA.P_mo_247897

def dd : Fin 5 → Fin 5 → ℕ :=
  ![![0, 9, 9, 5, 9], ![9, 0, 6, 9, 6], ![9, 6, 0, 9, 6], ![5, 9, 9, 0, 9], ![9, 6, 6, 9, 0]]

theorem part1 : ∀ (n : ℕ) (d D : Fin n → Fin n → ℝ) (K δ m : ℝ), (∀ i j, 0 ≤ D i j) →
    (∀ i j, D i j = D j i) → (∀ i j, d i j ≤ K * D i j) → 0 ≤ K → (∀ i j, i ≠ j → δ ≤ d i j) →
    (∃ e p, (∀ i : Fin n, i.val ≠ 0 → p i < i) ∧ cost d e p = m) →
    (∀ e p, (∀ i : Fin n, i.val ≠ 0 → p i < i) → m ≤ cost d e p) →
    ((n-1 : ℕ) : ℝ) * δ ≤ m ∧ m ≤ K * (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (· < i), D i j) := by
  intro n d D K δ m hD0 _ hdK hK hδ hex hmin
  obtain ⟨e, p, hp, hm⟩ := hex
  constructor
  · rw [← hm]
    unfold cost
    have key : ∀ i : Fin n, (if i.val = 0 then (0:ℝ) else δ) ≤
        (if i.val = 0 then 0 else d (e i) (e (p i))) := by
      intro i
      split_ifs with h
      · exact le_rfl
      · apply hδ
        intro heq
        have h1 := e.injective heq
        have h2 := hp i h
        rw [← h1] at h2
        exact lt_irrefl _ h2
    calc ((n-1 : ℕ) : ℝ) * δ = ∑ i : Fin n, (if i.val = 0 then (0:ℝ) else δ) := by
          cases n with
          | zero => simp
          | succ k =>
            rw [Fin.sum_univ_succ]
            simp [Fin.val_succ]
      _ ≤ _ := Finset.sum_le_sum (fun i _ => key i)
  · refine le_trans (hmin (Equiv.refl _) (fun i => ⟨0, i.pos⟩) ?_) ?_
    · intro i hi
      exact Fin.lt_def.mpr (Nat.pos_of_ne_zero hi)
    · unfold cost
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      simp only [Equiv.refl_apply]
      split_ifs with h
      · exact mul_nonneg hK (Finset.sum_nonneg (fun j _ => hD0 i j))
      · calc d i ⟨0, i.pos⟩ ≤ K * D i ⟨0, i.pos⟩ := hdK _ _
          _ ≤ _ := mul_le_mul_of_nonneg_left
              (Finset.single_le_sum (f := fun j => D i j) (fun j _ => hD0 i j)
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  (show (⟨0, i.pos⟩ : Fin n) < i from Fin.lt_def.mpr (Nat.pos_of_ne_zero h))⟩)) hK

theorem key : ∀ a b c x : Fin 5, distinct4 a b c x → ∃ p q, tree4 dd a b c x p q ≤ 21 := by
  decide

theorem mstS : mst4 dd {1, 2, 4, 0} 21 := ⟨⟨1, 2, 4, 0, 0, 0, by decide, rfl, by decide⟩, by decide⟩

theorem mstT : mst4 dd {0, 1, 2, 3} 20 := ⟨⟨0, 1, 2, 3, 1, 0, by decide, rfl, by decide⟩, by decide⟩

end OMA.P_mo_247897

theorem OMA.solution : type_of% @OMA.S_mo_247897.main := by
  refine ⟨OMA.P_mo_247897.part1, OMA.P_mo_247897.dd, by decide, by decide, {1, 2, 4, 0}, {0, 1, 2, 3},
    21, 20, OMA.P_mo_247897.mstS, OMA.P_mo_247897.mstT, by norm_num, ?_,
    1, 2, 4, 0, 0, 1, 2, 3, by decide, by decide, rfl, rfl, by decide, by decide⟩
  rintro u h ⟨⟨a, b, c, x, p, q, hd, hu, _⟩, hmin⟩
  obtain ⟨p', q', hle⟩ := OMA.P_mo_247897.key a b c x hd
  exact le_trans (hmin a b c x p' q' hd hu) hle
