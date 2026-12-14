import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R3_H1_R1_H2_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R10.H1.R3.H1.R1.H2.R1.H2: downward induction on the range: after the primes above n the state is N times the primes of V above n and D times their successors, and the factorization test at n holds exactly when n is in V
-- Credit: @jacobtop-tcg

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R3_H1_R1_H2_R1.H2 := by
  intro N D B F V hN hD hV heq
  obtain ⟨step, hstep⟩ : ∃ step : ℕ × ℕ → ℕ → ℕ × ℕ, step = (fun (s : ℕ × ℕ) p => if p.Prime ∧ p ∉ F ∧ s.1.factorization p < s.2.factorization p then (s.1*p,s.2*(p+1)) else s) := ⟨_, rfl⟩
  show ((List.range (B+1)).reverse.foldl (fun (s : ℕ × ℕ) p => if p.Prime ∧ p ∉ F ∧ s.1.factorization p < s.2.factorization p then (s.1*p,s.2*(p+1)) else s) (N,D)).1 = ((List.range (B+1)).reverse.foldl (fun (s : ℕ × ℕ) p => if p.Prime ∧ p ∉ F ∧ s.1.factorization p < s.2.factorization p then (s.1*p,s.2*(p+1)) else s) (N,D)).2
  rw [← hstep]
  have key : ∀ n : ℕ, (List.range n).reverse.foldl step (N * ∏ q ∈ V.filter (fun q => n ≤ q), q, D * ∏ q ∈ V.filter (fun q => n ≤ q), (q + 1)) = (N * ∏ q ∈ V, q, D * ∏ q ∈ V, (q + 1)) := by
    intro n
    induction n with
    | zero =>
      have h0 : V.filter (fun q => 0 ≤ q) = V := Finset.filter_true_of_mem (fun q _ => Nat.zero_le q)
      rw [h0]
      simp
    | succ n ih =>
      rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append, List.foldl_cons]
      have hstepn : step (N * ∏ q ∈ V.filter (fun q => n + 1 ≤ q), q, D * ∏ q ∈ V.filter (fun q => n + 1 ≤ q), (q + 1)) n = (N * ∏ q ∈ V.filter (fun q => n ≤ q), q, D * ∏ q ∈ V.filter (fun q => n ≤ q), (q + 1)) := by
        obtain ⟨A1, hA1⟩ : ∃ A1, A1 = ∏ q ∈ V.filter (fun q => n + 1 ≤ q), q := ⟨_, rfl⟩
        obtain ⟨C1, hC1⟩ : ∃ C1, C1 = ∏ q ∈ V.filter (fun q => n + 1 ≤ q), (q + 1) := ⟨_, rfl⟩
        rw [← hA1, ← hC1]
        have hval : n.Prime → (D * C1).factorization n = (N * A1).factorization n + (if n ∈ V then 1 else 0) := by
          intro hnp
          obtain ⟨A2, hA2⟩ : ∃ A2, A2 = ∏ q ∈ V.filter (fun q => ¬ n + 1 ≤ q), q := ⟨_, rfl⟩
          obtain ⟨C2, hC2⟩ : ∃ C2, C2 = ∏ q ∈ V.filter (fun q => ¬ n + 1 ≤ q), (q + 1) := ⟨_, rfl⟩
          have hAA : A1 * A2 = ∏ q ∈ V, q := by
            rw [hA1, hA2]
            exact Finset.prod_filter_mul_prod_filter_not V (fun q => n + 1 ≤ q) (fun q => q)
          have hCC : C1 * C2 = ∏ q ∈ V, (q + 1) := by
            rw [hC1, hC2]
            exact Finset.prod_filter_mul_prod_filter_not V (fun q => n + 1 ≤ q) (fun q => q + 1)
          have hE : (D * C1) * C2 = (N * A1) * A2 := by
            rw [Nat.mul_assoc, hCC, Nat.mul_assoc, hAA]
            exact heq
          have hA10 : A1 ≠ 0 := by
            rw [hA1]
            exact Finset.prod_ne_zero_iff.2 (fun q hq => (hV q (Finset.mem_filter.1 hq).1).1.ne_zero)
          have hA20 : A2 ≠ 0 := by
            rw [hA2]
            exact Finset.prod_ne_zero_iff.2 (fun q hq => (hV q (Finset.mem_filter.1 hq).1).1.ne_zero)
          have hC10 : C1 ≠ 0 := by
            rw [hC1]
            exact Finset.prod_ne_zero_iff.2 (fun q _ => Nat.succ_ne_zero q)
          have hC20 : C2 ≠ 0 := by
            rw [hC2]
            exact Finset.prod_ne_zero_iff.2 (fun q _ => Nat.succ_ne_zero q)
          have hvC2 : C2.factorization n = 0 := by
            apply Nat.factorization_eq_zero_of_not_dvd
            intro hd
            rw [hC2] at hd
            obtain ⟨q, hq, hnq⟩ := (Prime.dvd_finsetProd_iff hnp.prime _).1 hd
            have hq' := Finset.mem_filter.1 hq
            obtain ⟨hqp, hq2, _, _⟩ := hV q hq'.1
            have hqodd : q % 2 = 1 := by
              rcases hqp.eq_two_or_odd with h | h <;> omega
            have hqle : q ≤ n := by
              have h0 := hq'.2
              omega
            obtain ⟨w, hw⟩ := hnq
            have hn2' := hnp.two_le
            rcases Nat.lt_or_ge w 2 with hw2 | hw2
            · have hw01 : w = 0 ∨ w = 1 := by omega
              rcases hw01 with h | h
              · rw [h] at hw
                omega
              · rw [h] at hw
                rcases hnp.eq_two_or_odd with h' | h'
                · have hq1 : q = 1 := by omega
                  rw [hq1] at hqp
                  exact Nat.not_prime_one hqp
                · omega
            · have h5 : n * 2 ≤ n * w := Nat.mul_le_mul_left n hw2
              omega
          have hvA2 : A2.factorization n = (if n ∈ V then 1 else 0) := by
            by_cases hnV : n ∈ V
            · rw [if_pos hnV]
              have hmem : n ∈ V.filter (fun q => ¬ n + 1 ≤ q) := Finset.mem_filter.2 ⟨hnV, by omega⟩
              have hsplit : n * ∏ q ∈ (V.filter (fun q => ¬ n + 1 ≤ q)).erase n, q = A2 := by
                rw [hA2]
                exact Finset.mul_prod_erase _ (fun q => q) hmem
              have hrest0 : ∏ q ∈ (V.filter (fun q => ¬ n + 1 ≤ q)).erase n, q ≠ 0 := Finset.prod_ne_zero_iff.2 (fun q hq => (hV q (Finset.mem_filter.1 (Finset.mem_erase.1 hq).2).1).1.ne_zero)
              have hrestv : (∏ q ∈ (V.filter (fun q => ¬ n + 1 ≤ q)).erase n, q).factorization n = 0 := by
                apply Nat.factorization_eq_zero_of_not_dvd
                intro hd
                obtain ⟨q, hq, hnq⟩ := (Prime.dvd_finsetProd_iff hnp.prime _).1 hd
                have hq' := Finset.mem_erase.1 hq
                have h0 := (Nat.prime_dvd_prime_iff_eq hnp (hV q (Finset.mem_filter.1 hq'.2).1).1).1 hnq
                exact hq'.1 h0.symm
              rw [← hsplit, Nat.factorization_mul hnp.ne_zero hrest0, Finsupp.add_apply, Nat.Prime.factorization_self hnp, hrestv]
            · rw [if_neg hnV]
              apply Nat.factorization_eq_zero_of_not_dvd
              intro hd
              rw [hA2] at hd
              obtain ⟨q, hq, hnq⟩ := (Prime.dvd_finsetProd_iff hnp.prime _).1 hd
              have hq' := Finset.mem_filter.1 hq
              have h0 := (Nat.prime_dvd_prime_iff_eq hnp (hV q hq'.1).1).1 hnq
              exact hnV (h0 ▸ hq'.1)
          have hNA0 : N * A1 ≠ 0 := Nat.mul_ne_zero (by omega) hA10
          have hDC0 : D * C1 ≠ 0 := Nat.mul_ne_zero (by omega) hC10
          have h1 : ((D * C1) * C2).factorization n = (D * C1).factorization n + C2.factorization n := by
            rw [Nat.factorization_mul hDC0 hC20, Finsupp.add_apply]
          have h2 : ((N * A1) * A2).factorization n = (N * A1).factorization n + A2.factorization n := by
            rw [Nat.factorization_mul hNA0 hA20, Finsupp.add_apply]
          rw [hE] at h1
          rw [h2, hvC2, hvA2, Nat.add_zero] at h1
          exact h1.symm
        simp only [hstep]
        by_cases hnV : n ∈ V
        · obtain ⟨hnp, hn2, hnF, hnB⟩ := hV n hnV
          have hfil : V.filter (fun q => n ≤ q) = insert n (V.filter (fun q => n + 1 ≤ q)) := by
            ext q
            simp only [Finset.mem_filter, Finset.mem_insert]
            constructor
            · rintro ⟨hq, hle⟩
              rcases Nat.eq_or_lt_of_le hle with h | h
              · left
                exact h.symm
              · right
                exact ⟨hq, h⟩
            · rintro (h | ⟨hq, hle⟩)
              · rw [h]
                exact ⟨hnV, le_refl n⟩
              · exact ⟨hq, by omega⟩
          have hnot : n ∉ V.filter (fun q => n + 1 ≤ q) := by
            intro h
            have h0 := (Finset.mem_filter.1 h).2
            omega
          have hlt : (N * A1).factorization n < (D * C1).factorization n := by
            have h := hval hnp
            rw [if_pos hnV] at h
            omega
          rw [if_pos ⟨hnp, hnF, hlt⟩, hfil, Finset.prod_insert hnot, Finset.prod_insert hnot, ← hA1, ← hC1]
          congr 1 <;> ring
        · have hfil : V.filter (fun q => n ≤ q) = V.filter (fun q => n + 1 ≤ q) := by
            apply Finset.filter_congr
            intro q hq
            constructor
            · intro hle
              rcases Nat.eq_or_lt_of_le hle with h | h
              · exact absurd (h ▸ hq) hnV
              · exact h
            · intro h
              omega
          have hnlt : ¬ (n.Prime ∧ n ∉ F ∧ (N * A1).factorization n < (D * C1).factorization n) := by
            rintro ⟨hnp, _, hlt⟩
            have h := hval hnp
            rw [if_neg hnV] at h
            omega
          rw [if_neg hnlt, hfil, ← hA1, ← hC1]
      rw [hstepn]
      exact ih
  have hempty : V.filter (fun q => B + 1 ≤ q) = ∅ := Finset.filter_false_of_mem (fun q hq => by
    have h0 := (hV q hq).2.2.2
    omega)
  have h0 := key (B + 1)
  rw [hempty, Finset.prod_empty, Finset.prod_empty, Nat.mul_one, Nat.mul_one] at h0
  rw [h0]
  exact heq.symm
