import OMAReductions.R_RegularPrimes_not_isRegularPrime_37_R1

-- Original table certificate: @VinnyMo.
-- Generate the table from the R and verify its entries in the kernel.

def B : ℕ → List ℚ
  | 0 => []
  | n + 1 =>
    let row := B n
    row ++ [1 - ∑ k ∈ Finset.range n, n.choose k / (n - k + 1) * row[k]?.getD 0]

def E (n : ℕ) : ℚ := (B 33)[n]?.getD 0

theorem R : ∀ i : Fin 33, E i = 1 -
    ∑ k ∈ Finset.range i.val, i.val.choose k / (i.val - k + 1) * E k := by
  decide +kernel

theorem C (n : ℕ) (hn : n < 33) : bernoulli' n = E n := by
  induction n using Nat.strong_induction_on
  rename_i n ih
  rw [bernoulli'_def, R ⟨n, hn⟩]
  congr 1
  exact Finset.sum_congr rfl fun k hk => by
    rw [ih k (Finset.mem_range.mp hk) ((Finset.mem_range.mp hk).trans hn)]

theorem OMA.solution : OMA.R_RegularPrimes_not_isRegularPrime_37_R1.H1 := by
  change (37 : ℤ) ∣ (bernoulli' 32).num
  rw [C 32 (by decide)]
  decide +kernel

