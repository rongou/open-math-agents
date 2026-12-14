import OMAReductions.R_Oppermann_oppermann_conjecture_ferreira_large_x_R1

open Nat in
theorem OMA.solution : OMA.R_Oppermann_oppermann_conjecture_ferreira_large_x_R1.H2 := by
  intro N hN x hx
  have hinf := infinite_setOfPred_prime
  have P (M) (hM : N.nth Nat.Prime ≤ M) (hs : M ≤ x ^ 2) : ∃ q, q.Prime ∧ M < q ∧ q < M + x := by
    have := (lt_nth_iff_count_lt (p := Nat.Prime) hinf).2 (by omega : nth Nat.Prime N < M + 1)
    obtain ⟨n, hn⟩ : ∃ n, count Nat.Prime (M + 1) = n + 1 := ⟨_, (succ_pred_eq_of_pos (by omega)).symm⟩
    have hp := (lt_nth_iff_count_lt (p := Nat.Prime) hinf).1 (by omega : n < count Nat.Prime (M + 1))
    have hq := (count_le_iff_le_nth (p := Nat.Prime) hinf).1 hn.le
    have := hN n (by omega)
    have : √(nth Nat.Prime n : ℝ) ≤ x := Real.sqrt_le_left (by positivity) |>.2 (by exact_mod_cast (by omega : _ ≤ M).trans hs)
    have : (nth Nat.Prime n : ℝ) ≤ M := by exact_mod_cast (by omega : _ ≤ M)
    exact ⟨nth Nat.Prime (n + 1), prime_nth_prime _, by omega, by exact_mod_cast (by linarith : (nth Nat.Prime (n + 1) : ℝ) < M + x)⟩
  obtain ⟨y, rfl⟩ : ∃ y, x = y + 1 := ⟨x - 1, by rcases x with _ | _ <;> simp at hx ⊢⟩
  simp only [Nat.add_sub_cancel] at hx ⊢
  obtain ⟨q, hq, h1, h2⟩ := P _ hx.le (by nlinarith)
  obtain ⟨r, hr, h3, h4⟩ := P _ (by nlinarith) le_rfl
  exact ⟨⟨q, Finset.mem_Ioo.2 ⟨h1, by nlinarith⟩, hq⟩, r, Finset.mem_Ioo.2 ⟨h3, by nlinarith⟩, hr⟩
