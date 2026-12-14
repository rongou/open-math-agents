import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R4_H2_R3

/-! Recursive prime weights for the expansion of odd primes. -/
private def primeWeight (r p : ℕ) : ℕ :=
  if p = 2 then (if r = 2 then 1 else 0)
  else (if p = r then 1 else 0) + ((if r = 2 then 1 else 0) +
    (((1+p)/2).primeFactorsList.map
      (fun q => if _h : q < p then primeWeight r q else 0)).sum)
termination_by p

private def weight (r n : ℕ) : ℕ :=
  (n.primeFactorsList.map (primeWeight r)).sum

private lemma weight_mul (r a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    weight r (a*b) = weight r a + weight r b := by
  simpa [weight] using ((Nat.perm_primeFactorsList_mul ha.ne' hb.ne').map
    (primeWeight r)).sum_eq

private lemma weight_two (r : ℕ) : weight r 2 = if r = 2 then 1 else 0 := by
  simp [weight, Nat.primeFactorsList_prime Nat.prime_two]
  rw [primeWeight]
  simp

private lemma weight_prime (r p : ℕ) (hp : p.Prime) (h : 3 ≤ p) :
    weight r p = (if p = r then 1 else 0) + weight r (1+p) := by
  have hodd := hp.eq_two_or_odd.resolve_left (by omega)
  have he : 1+p = 2*((1+p)/2) := by omega
  conv_rhs => rw [he, weight_mul _ _ _ (by decide) (by omega), weight_two]
  simp only [weight, Nat.primeFactorsList_prime hp, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Nat.add_zero]
  rw [primeWeight, if_neg (by omega)]
  congr 3
  apply List.map_congr_left
  intro q hq
  have := Nat.le_of_mem_primeFactorsList hq
  simp [show q < p by omega]

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H2_R3.H1 := by
  refine ⟨weight, by simp [weight], weight_mul, weight_two, weight_prime, ?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n ≤ 2
    · interval_cases n
      · exact Nat.zero_le _
      · exact Nat.one_le_iff_ne_zero.mpr (by positivity)
      · rw [weight_two]
        decide
    by_cases hp : n.Prime
    · have hodd := hp.eq_two_or_odd.resolve_left (by omega)
      have he : 1+n = 2*((1+n)/2) := by omega
      have hb := ih ((1+n)/2) (by omega)
      rw [weight_prime 2 n hp (by omega), if_neg (by omega), zero_add, he,
        weight_mul _ _ _ (by decide) (by omega), weight_two]
      simp [pow_add]
      omega
    · obtain ⟨a, ⟨b, rfl⟩, ha, halt⟩ := Nat.exists_dvd_of_not_prime2 (by omega) hp
      have hb : 0 < b := by by_contra! hz; simp_all
      have hblt : b < a*b := by nlinarith
      rw [weight_mul _ _ _ (by omega) hb, pow_add]
      exact Nat.mul_le_mul (ih a halt) (ih b hblt)
