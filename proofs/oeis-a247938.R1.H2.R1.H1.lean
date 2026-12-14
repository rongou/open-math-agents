import OMAReductions.R_oeis_a247938_R1_H2_R1

-- Adapted from proofs/oeis-a247938.lean (credit @sobrien032), Apache-2.0.
open ArithmeticFunction OMA.S_oeis_a247938

private theorem sigma_prime_value {q : ℕ} (hq : q.Prime) : sigma 1 q = q+1 := by
  simpa [Finset.sum_range_succ, add_comm] using sigma_one_apply_prime_pow (i := 1) hq

private theorem bound_of_prime {p : ℕ} (hm : (mersenne p).Prime) :
    (sigma 1 (2^p-1) : ℚ) / 2^p ≤ 135/128 := by
  have hs : sigma 1 (2^p-1) = 2^p :=
    (sigma_prime_value hm).trans (Nat.sub_add_cancel Nat.one_le_two_pow)
  rw [hs]
  norm_num

private theorem sigma_mul {a b x y : ℕ} (hc : Nat.Coprime a b)
    (ha : sigma 1 a = x) (hb : sigma 1 b = y) : sigma 1 (a*b) = x*y :=
  (isMultiplicative_sigma.map_mul_of_coprime hc).trans (congrArg₂ (· * ·) ha hb)

private theorem sigma_11 : sigma 1 (2^11-1) = 2160 := by
  calc
    sigma 1 (2^11-1) = sigma 1 (23*89) :=
      congrArg (sigma 1) (by decide : (2:ℕ)^11-1 = 23*89)
    _ = _ :=
      sigma_mul (by decide : Nat.Coprime 23 89)
        (sigma_prime_value (by norm_num : Nat.Prime 23))
        (sigma_prime_value (by norm_num : Nat.Prime 89))

private theorem sigma_23 : sigma 1 (2^23-1) = 8567136 := by
  calc
    sigma 1 (2^23-1) = sigma 1 (47*178481) :=
      congrArg (sigma 1) (by decide : (2:ℕ)^23-1 = 47*178481)
    _ = _ :=
      sigma_mul (by decide : Nat.Coprime 47 178481)
        (sigma_prime_value (by norm_num : Nat.Prime 47))
        (sigma_prime_value (by norm_num : Nat.Prime 178481))

private theorem sigma_29 : sigma 1 (2^29-1) = 539922240 := by
  calc
    sigma 1 (2^29-1) = sigma 1 (233*1103*2089) :=
      congrArg (sigma 1) (by decide : (2:ℕ)^29-1 = 233*1103*2089)
    _ = _ :=
      sigma_mul (by decide : Nat.Coprime (233*1103) 2089)
        (sigma_mul (by decide : Nat.Coprime 233 1103)
          (sigma_prime_value (by norm_num : Nat.Prime 233))
          (sigma_prime_value (by norm_num : Nat.Prime 1103)))
        (sigma_prime_value (by norm_num : Nat.Prime 2089))

private theorem classify :
    ∀ i : Fin 32, (i : ℕ).Prime →
      i.val=2 ∨ i.val=3 ∨ i.val=5 ∨ i.val=7 ∨ i.val=11 ∨ i.val=13 ∨
        i.val=17 ∨ i.val=19 ∨ i.val=23 ∨ i.val=29 ∨ i.val=31 := by decide

private theorem bound {p : ℕ} (hp : p.Prime) (hlt : p < 32) :
    (sigma 1 (2^p-1) : ℚ) / 2^p ≤ 135/128 := by
  rcases classify ⟨p, hlt⟩ hp with h | h | h | h | h | h | h | h | h | h | h
  · change p = 2 at h
    subst p
    exact bound_of_prime (p := 2) (by decide : Nat.Prime 3)
  · change p = 3 at h
    subst p
    exact bound_of_prime (lucas_lehmer_sufficiency 3 (by decide) (by norm_num))
  · change p = 5 at h
    subst p
    exact bound_of_prime (lucas_lehmer_sufficiency 5 (by decide) (by norm_num))
  · change p = 7 at h
    subst p
    exact bound_of_prime (lucas_lehmer_sufficiency 7 (by decide) (by norm_num))
  · change p = 11 at h
    subst p
    rw [sigma_11]
    norm_num
  · change p = 13 at h
    subst p
    exact bound_of_prime (lucas_lehmer_sufficiency 13 (by decide) (by norm_num))
  · change p = 17 at h
    subst p
    exact bound_of_prime (lucas_lehmer_sufficiency 17 (by decide) (by norm_num))
  · change p = 19 at h
    subst p
    exact bound_of_prime (lucas_lehmer_sufficiency 19 (by decide) (by norm_num))
  · change p = 23 at h
    subst p
    rw [sigma_23]
    norm_num
  · change p = 29 at h
    subst p
    rw [sigma_29]
    norm_num
  · change p = 31 at h
    subst p
    exact bound_of_prime (lucas_lehmer_sufficiency 31 (by decide) (by norm_num))

theorem OMA.solution : OMA.R_oeis_a247938_R1_H2_R1.H1 := by
  intro n _ hlt
  exact bound (Nat.prime_nth_prime (n-1)) hlt
