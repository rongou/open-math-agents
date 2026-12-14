import OMAReductions.R_Erdos396_erdos_396_R6_H2_R3_H1_R1_H1_R2_H1_R1

-- Step Erdos396.erdos_396.R6.H2.R3.H1.R1.H1.R2.H1.R1.H3: hypothesis H3 of reduction Erdos396.erdos_396.R6.H2.R3.H1.R1.H1.R2.H1.R1
-- H3 := summing over rough divisors d (all prime factors p with T < p^(u+1)) counts each n < T at most 2^u times.
-- Proof: swap the sums; for fixed 0 < n < T the rough divisors of n inject (via their prime factor multisets)
-- into the sub-multisets of the multiset of rough prime factors of n, which has at most u elements:
-- otherwise n^(u+1) >= (product of u+1 rough primes)^(u+1) > T^(u+1).

open scoped Classical

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R6_H2_R3_H1_R1_H1_R2_H1_R1.H3 := by
  intro u T D S hD hS
  have key : ∀ n ∈ S, (D.filter (fun d => d ∣ n)).card ≤ 2 ^ u := by
    intro n hn
    obtain ⟨hn0, hnT⟩ := hS n hn
    set Ms : Multiset ℕ := Multiset.filter (fun p => T < p ^ (u + 1)) (n.primeFactorsList : Multiset ℕ)
      with hMs
    have hcardM : Multiset.card Ms ≤ u := by
      by_contra h
      push_neg at h
      have hle : Ms ≤ (n.primeFactorsList : Multiset ℕ) := Multiset.filter_le _ _
      have hprod_dvd : Ms.prod ∣ n := by
        have := Multiset.prod_dvd_prod_of_le hle
        rwa [Multiset.prod_coe, Nat.prod_primeFactorsList (by omega)] at this
      have hprod_le : Ms.prod ≤ n := Nat.le_of_dvd hn0 hprod_dvd
      have hpow : (T + 1) ^ (Multiset.card Ms) ≤ (Ms.map (fun p => p ^ (u + 1))).prod := by
        have := Multiset.pow_card_le_prod (s := Ms.map (fun p => p ^ (u + 1))) (a := T + 1) (by
          intro x hx
          obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.mp hx
          have := (Multiset.mem_filter.mp hp).2
          omega)
        rwa [Multiset.card_map] at this
      have hmp : (Ms.map (fun p => p ^ (u + 1))).prod = Ms.prod ^ (u + 1) := by
        simpa using (Multiset.prod_map_pow (m := Ms) (f := fun p => p) (n := u + 1))
      have h1 : (T + 1) ^ (u + 1) ≤ (T + 1) ^ (Multiset.card Ms) :=
        Nat.pow_le_pow_right (by omega) h
      have h2 : Ms.prod ^ (u + 1) ≤ n ^ (u + 1) := Nat.pow_le_pow_left hprod_le _
      have h3 : n ^ (u + 1) < (T + 1) ^ (u + 1) := Nat.pow_lt_pow_left (by omega) (by omega)
      omega
    calc (D.filter (fun d => d ∣ n)).card ≤ (Multiset.powerset Ms).toFinset.card := by
          refine Finset.card_le_card_of_injOn (fun d => (d.primeFactorsList : Multiset ℕ)) ?_ ?_
          · intro d hd
            simp only [Finset.mem_coe, Finset.mem_filter] at hd
            simp only [Finset.mem_coe, Multiset.mem_toFinset, Multiset.mem_powerset]
            rw [hMs, Multiset.le_filter]
            refine ⟨Multiset.coe_le.mpr (Nat.primeFactorsList_sublist_of_dvd hd.2 (by omega)).subperm, ?_⟩
            intro a ha
            have ha' : a ∈ d.primeFactorsList := Multiset.mem_coe.mp ha
            exact (hD d hd.1).2 a (Nat.prime_of_mem_primeFactorsList ha')
              (Nat.dvd_of_mem_primeFactorsList ha')
          · intro d₁ hd₁ d₂ hd₂ heq
            simp only [Finset.mem_coe, Finset.mem_filter] at hd₁ hd₂
            have hp : d₁.primeFactorsList.Perm d₂.primeFactorsList := Multiset.coe_eq_coe.mp heq
            have e1 := Nat.prod_primeFactorsList (hD d₁ hd₁.1).1.ne'
            have e2 := Nat.prod_primeFactorsList (hD d₂ hd₂.1).1.ne'
            rw [← e1, ← e2]
            exact hp.prod_eq
      _ ≤ Multiset.card (Multiset.powerset Ms) := Multiset.toFinset_card_le _
      _ = 2 ^ Multiset.card Ms := Multiset.card_powerset _
      _ ≤ 2 ^ u := Nat.pow_le_pow_right (by norm_num) hcardM
  have swap : ∑ d ∈ D, (S.filter fun n => d ∣ n).card = ∑ n ∈ S, (D.filter fun d => d ∣ n).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  rw [swap]
  calc ∑ n ∈ S, (D.filter fun d => d ∣ n).card ≤ ∑ n ∈ S, 2 ^ u := Finset.sum_le_sum key
    _ = 2 ^ u * S.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
