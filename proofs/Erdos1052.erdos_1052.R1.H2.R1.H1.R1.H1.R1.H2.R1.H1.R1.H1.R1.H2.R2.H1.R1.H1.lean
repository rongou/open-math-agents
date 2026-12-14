import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R2_H1_R1

namespace G

theorem L (p a : ℕ) (f : List (ℕ × ℕ))
    (h : ∀ x ∈ f, x.1.Prime := by intro x hx; fin_cases hx <;> first | assumption | norm_num)
    (e : p - 1 = (f.map fun x => x.1 ^ x.2).prod := by norm_num)
    (u : (a : ZMod p) ^ (p - 1) = 1 := by norm_num; reduce_mod_char)
    (v : ∀ x ∈ f, (a : ZMod p) ^ ((p - 1) / x.1) ≠ 1 := by
      intro x hx; fin_cases hx <;> norm_num <;> reduce_mod_char <;> decide) : p.Prime := by
  refine lucas_primality p a u fun q hq hd => ?_
  rw [e] at hd
  obtain ⟨y, hy, hqy⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hq (h x hx)).mp (hq.dvd_of_dvd_pow hqy)
  exact v x hx

theorem q : Nat.Prime 18791937710720575305760721588966789412396307 :=
  have := L 76097821 2 [(2, 2), (3, 1), (5, 1), (613, 1), (2069, 1)]
  have := L 2215559895519021440219 2 [(2, 1), (1129, 1), (95327, 1), (2216611, 1), (4643593, 1)]
  have := L 15693914088789197333748406063 3 [(2, 1), (3, 1), (983, 1), (1201, 1), (2215559895519021440219, 1)]
  have := L 62775656355156789334993624253 2 [(2, 2), (15693914088789197333748406063, 1)]
  L _ 3 [(2, 1), (3, 1), (7, 1), (229, 1), (409, 1), (76097821, 1), (62775656355156789334993624253, 1)]

end G

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one facts prime_dvd_prime_pow)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R2_H1_R1.H1 := by
  refine ⟨0, ?_⟩
  intro n h hiff he _ _ _ _ residue _ _ _ _ _ _ _ small
  exfalso
  have hn0 := h.2.ne'
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have pr := Nat.prime_of_mem_primeFactors hr
    have := pr.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun hpow =>
      hr3 ((hiff r).mp ⟨pr, hr2, (pr.pow_dvd_iff_le_factorization hn0).mpr hpow⟩)
    omega
  obtain ⟨hP, E⟩ := kernel_balance_one h (Nat.mem_primeFactors.mpr ⟨Nat.prime_three, Nat.dvd_of_factorization_pos (by omega), hn0⟩) (by decide) hs
  rw [he, Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ))
  obtain ⟨shift, root, unique, _⟩ := facts hP (prime_dvd_prime_pow (by norm_num) : ∀ r : ℕ, r.Prime → r ∣ 3 ^ 11 → r ∈ ({3} : Finset ℕ)) E
  have lift : 2 ^ 409 + 1 ∣ 2 ^ padicValNat 2 n + 1 := by
    rw [show padicValNat 2 n = 409 * (2 * (padicValNat 2 n / 818) + 1) by omega, pow_mul]
    simpa only [one_pow] using (odd_two_mul_add_one _).nat_add_dvd_pow_add_pow (2^409) 1
  have hq : 18791937710720575305760721588966789412396307 ∈ P := root _ G.q (by decide) (by decide) ((by decide +kernel : 18791937710720575305760721588966789412396307 ∣ 2 ^ 409 + 1).trans lift)
  have h29 : 29 ∈ P := shift 29 (by norm_num) (by decide) (by decide) _ hq (by decide)
  have h19 : 19 ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by decide, Nat.mem_primeFactors.mpr ⟨by norm_num, small 19 (by decide), hn0⟩⟩, by decide⟩
  exact absurd (unique 5 (by norm_num) (by decide) (by decide) 19 h19 29 h29 (by decide) (by decide)) (by decide)
