import OMAReductions.R_Erdos367_erdos_367_parts_i_R2

/-!
# Reducing the power bound to three factors and windows with four large square divisors

On a window with at most three entries having a large square divisor, the bound at
precision 2r for those entries leaves enough room for the product of the remaining ones.
-/

namespace OMA.R_Erdos367_erdos_367_parts_i_R2_H2_R1

/-- The power bound for products of at most three entries in the window. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ r : ℕ, 1 ≤ r → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ s : Finset ℕ, s ⊆ Finset.Ico n (n + k) → s.card ≤ 3 →
      (∏ m ∈ s, Erdos367.B 2 m) ^ r ≤ n ^ (2 * r + 1)

/-- The full power bound when at least four window entries have large square divisors. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ r : ℕ, 1 ≤ r → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    (∃ s : Finset ℕ, s ⊆ Finset.Ico n (n + k) ∧ 4 ≤ s.card ∧
      ∀ m ∈ s, ∃ d : ℕ, d ^ 2 ∣ m ∧ n < d ^ (6 * k * r)) →
    (∏ m ∈ Finset.Ico n (n + k), Erdos367.B 2 m) ^ r ≤ n ^ (2 * r + 1)

/-- A square divisor whose root cubed bounds the square-full part. -/
private theorem square_divisor (n : ℕ) (hn : 0 < n) :
    ∃ d : ℕ, 0 < d ∧ d ^ 2 ∣ n ∧ Erdos367.B 2 n ≤ d ^ 3 := by
  have hprime (p : ℕ) (hp : p ∈ n.factorization.support) : p.Prime :=
    Nat.prime_of_mem_primeFactors hp
  refine ⟨∏ p ∈ n.factorization.support, p ^ (n.factorization p / 2), ?_, ?_, ?_⟩
  · exact Finset.prod_pos fun p hp ↦ pow_pos (hprime p hp).pos _
  · rw [← Finset.prod_pow]
    conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hn.ne']
    change (∏ p ∈ n.factorization.support, (p ^ (n.factorization p / 2)) ^ 2) ∣
      ∏ p ∈ n.factorization.support, p ^ n.factorization p
    apply Finset.prod_dvd_prod_of_dvd
    intro p _
    rw [← pow_mul]
    exact pow_dvd_pow p (by omega)
  · rw [Erdos367.B, Finset.prod_filter, ← Finset.prod_pow]
    apply Finset.prod_le_prod
    · exact fun _ _ ↦ Nat.zero_le _
    intro p hp
    have hp1 : 1 ≤ p := (hprime p hp).pos
    split_ifs with hexp
    · rw [← pow_mul]
      exact pow_le_pow_right₀ hp1 (by omega)
    · exact Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (pow_ne_zero _ (hprime p hp).ne_zero))

theorem main : H1 → H2 → OMA.R_Erdos367_erdos_367_parts_i_R2.H2 := by
  classical
  intro h₁ h₂ k hk r hr
  obtain ⟨N₁, hN₁⟩ := h₁ k hk (2 * r) (by omega)
  obtain ⟨N₂, hN₂⟩ := h₂ k hk r hr
  refine ⟨max (max N₁ N₂) 1, ?_⟩
  intro n hn
  obtain ⟨hN, hnpos⟩ := max_le_iff.mp hn
  obtain ⟨hn₁, hn₂⟩ := max_le_iff.mp hN
  let window := Finset.Ico n (n + k)
  let large (m : ℕ) := ∃ d : ℕ, d ^ 2 ∣ m ∧ n < d ^ (6 * k * r)
  let s := window.filter large
  have hs : s ⊆ window := Finset.filter_subset _ _
  by_cases hlarge : 4 ≤ s.card
  · exact hN₂ n hn₂ ⟨s, hs, hlarge, fun m hm ↦ (Finset.mem_filter.mp hm).2⟩
  have hsprod := hN₁ n hn₁ s hs (by omega)
  let t := window \ s
  have htcard : t.card ≤ k := by
    calc
      t.card ≤ window.card := Finset.card_le_card Finset.sdiff_subset
      _ = k := by simp [window]
  have hsmall (m : ℕ) (hm : m ∈ t) : Erdos367.B 2 m ^ (2 * r * k) ≤ n := by
    have hmwindow := (Finset.mem_sdiff.mp hm).1
    have hms := (Finset.mem_sdiff.mp hm).2
    obtain ⟨d, _, hdvd, hB⟩ := square_divisor m
      (lt_of_lt_of_le hnpos (Finset.mem_Ico.mp hmwindow).1)
    have hd : d ^ (6 * k * r) ≤ n := by
      by_contra! hd
      exact hms (Finset.mem_filter.mpr ⟨hmwindow, ⟨d, hdvd, hd⟩⟩)
    calc
      Erdos367.B 2 m ^ (2 * r * k) ≤ (d ^ 3) ^ (2 * r * k) :=
        pow_le_pow_left₀ (Nat.zero_le _) hB _
      _ = d ^ (6 * k * r) := by rw [← pow_mul]; congr 1; ring
      _ ≤ n := hd
  have htprod : (∏ m ∈ t, Erdos367.B 2 m) ^ (2 * r) ≤ n := by
    have hpow : ((∏ m ∈ t, Erdos367.B 2 m) ^ (2 * r)) ^ k ≤ n ^ k := by
      rw [← pow_mul, ← Finset.prod_pow]
      exact (Finset.prod_le_pow_card t _ n hsmall).trans
        (pow_le_pow_right₀ hnpos htcard)
    exact le_of_pow_le_pow_left₀ (by omega : k ≠ 0) (Nat.zero_le _) hpow
  have hsplit : (∏ m ∈ t, Erdos367.B 2 m) * (∏ m ∈ s, Erdos367.B 2 m) =
      ∏ m ∈ window, Erdos367.B 2 m := Finset.prod_sdiff hs
  have hpow : ((∏ m ∈ window, Erdos367.B 2 m) ^ r) ^ 2 ≤
      (n ^ (2 * r + 1)) ^ 2 := by
    rw [← pow_mul, ← pow_mul, mul_comm r 2, ← hsplit, mul_pow]
    calc
      (∏ m ∈ t, Erdos367.B 2 m) ^ (2 * r) * (∏ m ∈ s, Erdos367.B 2 m) ^ (2 * r)
          ≤ n * n ^ (2 * (2 * r) + 1) := Nat.mul_le_mul htprod hsprod
      _ = n ^ ((2 * r + 1) * 2) := by rw [← pow_succ']; congr 1; omega
  exact le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (Nat.zero_le _) hpow

end OMA.R_Erdos367_erdos_367_parts_i_R2_H2_R1
