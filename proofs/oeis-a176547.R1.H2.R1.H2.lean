import OMAReductions.R_oeis_a176547_R1_H2_R1

-- Step oeis-a176547.R1.H2.R1.H2: prime exponents up to 1000.
-- Credit: @dreadloop

private lemma not_prime_of_proper_dvd {n d : ℕ} (hd : d ∣ n)
    (hd1 : 1 < d) (hdn : d < n) : ¬ n.Prime := by
  intro hn
  rcases hn.eq_one_or_self_of_dvd d hd with rfl | rfl
  · omega
  · exact lt_irrefl d hdn

set_option maxRecDepth 10000 in
theorem OMA.solution : OMA.R_oeis_a176547_R1_H2_R1.H2 := by
  intro p hp1000 hpPrime hpMod hpMersenne
  have hp : p = 1 ∨ p = 37 ∨ p = 73 ∨ p = 109 ∨ p = 145 ∨ p = 181 ∨
      p = 217 ∨ p = 253 ∨ p = 289 ∨ p = 325 ∨ p = 361 ∨ p = 397 ∨
      p = 433 ∨ p = 469 ∨ p = 505 ∨ p = 541 ∨ p = 577 ∨ p = 613 ∨
      p = 649 ∨ p = 685 ∨ p = 721 ∨ p = 757 ∨ p = 793 ∨ p = 829 ∨
      p = 865 ∨ p = 901 ∨ p = 937 ∨ p = 973 := by omega
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num at hpPrime
  · exfalso
    exact not_prime_of_proper_dvd (n := mersenne 37) (d := 223)
      (by decide) (by norm_num) (by decide) hpMersenne
  · exfalso
    exact not_prime_of_proper_dvd (n := mersenne 73) (d := 439)
      (by decide) (by norm_num) (by decide) hpMersenne
  · exfalso
    exact not_prime_of_proper_dvd (n := mersenne 109) (d := 745988807)
      (by decide) (by norm_num) (by decide) hpMersenne
  · norm_num at hpPrime
  · exfalso
    exact not_prime_of_proper_dvd (n := mersenne 181) (d := 43441)
      (by decide) (by norm_num) (by decide) hpMersenne
  · norm_num at hpPrime
  · norm_num at hpPrime
  · norm_num at hpPrime
  · norm_num at hpPrime
  · norm_num at hpPrime
  · exfalso
    exact not_prime_of_proper_dvd (n := mersenne 397) (d := 2383)
      (by decide) (by norm_num) (by decide) hpMersenne
  · exfalso
    exact not_prime_of_proper_dvd (n := mersenne 433) (d := 22086765417396827057)
      (by decide) (by norm_num) (by decide) hpMersenne
  · norm_num at hpPrime
  · norm_num at hpPrime
  · exfalso
    exact not_prime_of_proper_dvd (n := mersenne 541) (d := 4312790327)
      (by decide) (by norm_num) (by decide) hpMersenne
  · exfalso
    exact not_prime_of_proper_dvd (n := mersenne 577) (d := 3463)
      (by decide) (by norm_num) (by decide) hpMersenne
  · exfalso
    exact not_prime_of_proper_dvd (n := mersenne 613) (d := 44599476833089207)
      (by decide) (by norm_num) (by decide) hpMersenne
  · norm_num at hpPrime
  · norm_num at hpPrime
  · norm_num at hpPrime
  · exfalso
    exact not_prime_of_proper_dvd (n := mersenne 757) (d := 9815263)
      (by decide) (by norm_num) (by decide) hpMersenne
  · norm_num at hpPrime
  · exfalso
    exact not_prime_of_proper_dvd (n := mersenne 829) (d := 72953)
      (by decide) (by norm_num) (by decide) hpMersenne
  · norm_num at hpPrime
  · norm_num at hpPrime
  · exfalso
    exact not_prime_of_proper_dvd (n := mersenne 937) (d := 28111)
      (by decide) (by norm_num) (by decide) hpMersenne
  · norm_num at hpPrime
