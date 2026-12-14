import OMAReductions.R_oeis_a261176_R1

-- Credit: @CheeseKirby
-- Each row-major layout below is a certificate for the corresponding upper bound.
open OMA.S_oeis_a261176

private theorem certifyLayout {n : ℕ} (f : Fin n × Fin n → ℕ)
    (h : (∀ p q, f p = f q → p = q) ∧
      (∀ p, 1 ≤ f p ∧ f p ≤ n ^ 2) ∧ cost n f ≤ data.getD (n - 1) 0) :
    ∃ g : Fin n × Fin n → ℕ, Function.Injective g ∧
      (∀ p, 1 ≤ g p ∧ g p ≤ n ^ 2) ∧ cost n g ≤ data.getD (n - 1) 0 :=
  ⟨f, fun {p q} hpq => h.1 p q hpq, h.2⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_oeis_a261176_R1.H1 := by
  intro n hn hmax
  interval_cases n
  · apply certifyLayout (fun p => [1].getD (p.1.val * 1 + p.2.val) 0)
    decide +kernel
  · apply certifyLayout (fun p => [2, 4, 1, 3].getD (p.1.val * 2 + p.2.val) 0)
    decide +kernel
  · apply certifyLayout (fun p => [9, 3, 1, 7, 6, 4, 5, 2, 8].getD (p.1.val * 3 + p.2.val) 0)
    decide +kernel
  · apply certifyLayout (fun p => [5, 10, 8, 16, 15, 6, 12, 4, 3, 9, 2, 14, 1, 11, 13, 7].getD (p.1.val * 4 + p.2.val) 0)
    decide +kernel
  · apply certifyLayout (fun p => [11, 23, 17, 1, 19, 22, 8, 4, 14, 7, 2, 16, 24, 6, 21, 10, 20, 12, 18, 9, 25, 5, 15, 3, 13].getD (p.1.val * 5 + p.2.val) 0)
    decide +kernel
  · apply certifyLayout (fun p => [1, 11, 22, 2, 26, 13, 19, 33, 6, 24, 16, 8, 9, 18, 36, 12, 32, 4, 3, 27, 30, 20, 28, 34, 23, 15, 10, 21, 14, 17, 31, 25, 5, 35, 7, 29].getD (p.1.val * 6 + p.2.val) 0)
    decide +kernel
