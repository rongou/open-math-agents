import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R11_H2_R1_H1_R2

private theorem product_valuation (S : Finset ℕ) (hp : ∀ q ∈ S, q.Prime) (p : ℕ) :
    (∏ q ∈ S, q).factorization p = if p∈S then 1 else 0 := by
  rw [Nat.factorization_prod (fun q hq => (hp q hq).ne_zero), Finsupp.finsetSum_apply]
  rw [Finset.sum_congr rfl (fun q hq => by rw [(hp q hq).factorization, Finsupp.single_apply])]
  exact Finset.sum_ite_eq' S p _

/-- The number of shifts divisible by a given prime is limited by its supply in c and S. -/
private theorem demand_budget {c : ℕ} {S : Finset ℕ} {d : ℕ → ℕ} (hc : c ≠ 0)
    (hp : ∀ q ∈ S, q.Prime) (hd : ∀ q ∈ S, d q ≠ 0)
    (balance : (∏ q ∈ S, d q) ∣ c * ∏ q ∈ S, q) {p : ℕ} (prime : p.Prime) :
    (S.filter (fun q => p ∣ d q)).card ≤ c.factorization p + (if p∈S then 1 else 0) := by
  classical
  have hS := Finset.prod_ne_zero_iff.mpr (fun q hq => (hp q hq).ne_zero)
  have hD := Finset.prod_ne_zero_iff.mpr hd
  have val := (Nat.factorization_le_iff_dvd hD (mul_ne_zero hc hS)).mpr balance p
  rw [Nat.factorization_mul hc hS, Finsupp.add_apply,
    product_valuation S hp,
    Nat.factorization_prod hd, Finsupp.finsetSum_apply] at val
  apply le_trans _ val
  rw [Finset.card_filter]
  apply Finset.sum_le_sum
  intro q hq
  split_ifs with h
  · exact (prime.dvd_iff_one_le_factorization (hd q hq)).mp h
  · omega

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R11_H2_R1_H1_R2.H1 := by
  classical
  intro c a L S P hc _ hP hS balance
  have dvdBalance : (∏ q ∈ S, (1+q)) ∣ (2*(2^a*c)) * ∏ q ∈ S, q := by
    rw [← balance]
    exact dvd_mul_left _ _
  have cover : S.filter (fun q => ∃ r ∈ P, r ∣ 1+q) ⊆
      P.biUnion (fun r => S.filter (fun q => r ∣ 1+q)) := by
    intro q hq
    obtain ⟨hs, r, hr, hd⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_biUnion.mpr ⟨r, hr, Finset.mem_filter.mpr ⟨hs, hd⟩⟩
  apply (Finset.card_le_card cover).trans
  apply Finset.card_biUnion_le.trans
  apply Finset.sum_le_sum
  intro r hr
  obtain ⟨prime, oddPrime⟩ := hP r hr
  have h := demand_budget (d := fun q => 1+q) (by positivity) hS
    (fun q _ => by omega) dvdBalance prime
  have two : ¬ r ∣ 2 := fun hd =>
    oddPrime ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp hd)
  rw [Nat.factorization_mul (by decide) (by positivity), Finsupp.add_apply,
    Nat.factorization_mul (by positivity) hc.ne', Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd two,
    Nat.factorization_eq_zero_of_not_dvd (fun hd => two (prime.dvd_of_dvd_pow hd))] at h
  split_ifs at h <;> omega
