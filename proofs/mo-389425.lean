import OMAStatements.S_mo_389425

open OMA.S_mo_389425

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_389425.main) := by
  intro h
  obtain ⟨n, f, g, hfg⟩ := h (fun p => if p.1 = p.2 then (1:ℝ) else 0)
  have hfg' : ∀ x y : ℕ, (if x = y then (1:ℝ) else 0) = ∑ k, f k x * g k y :=
    fun x y => hfg x y
  let v : Fin (n+1) → (Fin n → ℝ) := fun x k => f k (x:ℕ)
  have hv : ¬ LinearIndependent ℝ v := by
    intro hli
    have := hli.fintype_card_le_finrank
    simp at this
  obtain ⟨c, hc, i, hi⟩ := Fintype.not_linearIndependent_iff.mp hv
  apply hi
  have key : ∀ k : Fin n, ∑ x : Fin (n+1), c x * f k (x:ℕ) = 0 := by
    intro k
    have := congrFun hc k
    simpa [v, Finset.sum_apply] using this
  have h2 : ∑ x : Fin (n+1), c x * (if (x:ℕ) = (i:ℕ) then (1:ℝ) else 0) = c i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hb
      have : (b:ℕ) ≠ (i:ℕ) := fun e => hb (Fin.ext e)
      simp [this]
    · simp
  rw [← h2]
  calc ∑ x : Fin (n+1), c x * (if (x:ℕ) = (i:ℕ) then (1:ℝ) else 0)
      = ∑ x : Fin (n+1), c x * ∑ k, f k (x:ℕ) * g k (i:ℕ) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [hfg']
    _ = ∑ k, (∑ x : Fin (n+1), c x * f k (x:ℕ)) * g k (i:ℕ) := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun x _ => ?_
        ring
    _ = 0 := by simp [key]
