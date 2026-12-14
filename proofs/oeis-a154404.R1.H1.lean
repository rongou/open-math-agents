import OMAReductions.R_oeis_a154404_R1

-- Step oeis-a154404.R1.H1: hypothesis H1 of reduction oeis-a154404.R1
-- Credit: @MMace31
-- H1 := ∀ n : ℕ, n ≤ 200 → 4 < n → 0 < a n
-- For every 4 < n ≤ 200 some s ≤ 6, t ≤ 5 make n - F(s) - C(t) an odd prime (checked by the kernel
-- with a trial-division test); that triple lies in the filtered set, so its card is positive.

namespace OMA.A154404H1

open OMA.S_oeis_a154404

/-- Trial division up to `p`. -/
def primeB (p : ℕ) : Bool :=
  2 ≤ p && (List.range p).all (fun d => d < 2 || p % d != 0)

theorem primeB_spec {p : ℕ} (h : primeB p = true) : p.Prime := by
  simp only [primeB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  refine Nat.prime_def_lt.2 ⟨h.1, fun m hm hd => ?_⟩
  rcases h.2 m hm with h0 | h0
  · interval_cases m
    · rw [Nat.zero_dvd] at hd
      omega
    · rfl
  · exact absurd (Nat.mod_eq_zero_of_dvd hd) h0

/-- The Catalan numbers C(1), ..., C(5). -/
def Ct : ℕ → ℕ
  | 1 => 1
  | 2 => 2
  | 3 => 5
  | 4 => 14
  | 5 => 42
  | _ => 0

theorem catalan_Ct {t : ℕ} (h1 : 1 ≤ t) (h : t < 6) : catalan t = Ct t := by
  rw [catalan_eq_centralBinom_div]
  interval_cases t <;> decide

theorem witnesses : ∀ n, n < 201 → 4 < n → ∃ s, s < 7 ∧ ∃ t, t < 6 ∧ 2 ≤ s ∧ 1 ≤ t ∧
    Nat.fib s + Ct t < n ∧ primeB (n - Nat.fib s - Ct t) = true ∧
    (n - Nat.fib s - Ct t) % 2 = 1 := by
  decide +kernel

end OMA.A154404H1

theorem OMA.solution : OMA.R_oeis_a154404_R1.H1 := by
  intro n hn h4
  obtain ⟨s, hs, t, ht, hs2, ht1, hlt, hp, hodd⟩ := OMA.A154404H1.witnesses n (by omega) h4
  have hc := OMA.A154404H1.catalan_Ct ht1 ht
  unfold OMA.S_oeis_a154404.a
  apply Finset.card_pos.2
  refine ⟨(n - Nat.fib s - OMA.A154404H1.Ct t, s, t), ?_⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Icc]
  refine ⟨⟨by omega, ⟨hs2, by omega⟩, ht1, by omega⟩, OMA.A154404H1.primeB_spec hp,
    Nat.odd_iff.2 hodd, by rw [hc]; omega⟩
