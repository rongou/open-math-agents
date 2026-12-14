import OMAStatements.S_oeis_a072989

open OMA.S_oeis_a072989 ArithmeticFunction

private theorem count_units {m : ℕ} (hm : 0 < m) (hd : carmichael m ∣ m) :
    sols m = m.totient := by
  have hiff (x : ℕ) : x ^ m ≡ 1 [MOD m] ↔ m.Coprime x := by
    constructor
    · intro h
      have hg := h.gcd_eq
      rw [Nat.gcd_one_left] at hg
      exact ((Nat.coprime_pow_left_iff hm x m).mp hg).symm
    · intro h
      let u := ZMod.unitOfCoprime x h.symm
      obtain ⟨j, hj⟩ := hd
      have hup : u ^ m = 1 := by
        calc
          u ^ m = u ^ (carmichael m * j) := congrArg (fun k : ℕ => u ^ k) hj
          _ = 1 := by rw [pow_mul, pow_carmichael, one_pow]
      have hu := congrArg (fun v : (ZMod m)ˣ => (v : ZMod m)) hup
      exact (ZMod.natCast_eq_natCast_iff _ _ _).mp
        (by simpa [u, Nat.cast_pow, Nat.cast_one] using hu)
  unfold sols
  have hfilter : ((Finset.Icc 1 m).filter fun x => x ^ m ≡ 1 [MOD m]) =
      (Finset.Ico 1 (1 + m)).filter (fun x => m.Coprime x) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico, hiff]
    omega
  rw [hfilter, Nat.filter_coprime_Ico_eq_totient]

private theorem family (k : ℕ) : InSeq (5 * 2 ^ (k + 3)) := by
  let D := 2 ^ (k + 3)
  let m := 5 * D
  have hm : 0 < m := by dsimp [m, D]; positivity
  have hcop : Nat.Coprime 5 D := Nat.Coprime.pow_right _ (by decide)
  have hd : carmichael m ∣ m := by
    change carmichael (5 * D) ∣ 5 * D
    rw [carmichael_mul hcop]
    have h5 : carmichael 5 ∣ D := (carmichael_dvd_totient 5).trans (by
      rw [Nat.totient_prime (by decide : Nat.Prime 5)]
      exact pow_dvd_pow 2 (show 2 ≤ k + 3 by omega))
    have hD : carmichael D ∣ D := by
      change carmichael (2 ^ (k + 3)) ∣ 2 ^ (k + 3)
      rw [carmichael_two_pow_of_ne_two (by omega : k + 3 ≠ 2)]
      exact pow_dvd_pow 2 (Nat.sub_le _ _)
    exact (Nat.lcm_dvd h5 hD).trans (dvd_mul_left _ _)
  have hphi : m.totient = 2 * D := by
    change (5 * D).totient = 2 * D
    rw [Nat.totient_mul hcop, Nat.totient_prime (by decide : Nat.Prime 5)]
    change (5 - 1) * (2 ^ (k + 2 + 1)).totient = 2 * 2 ^ (k + 3)
    rw [Nat.totient_prime_pow_succ Nat.prime_two, pow_succ 2 (k + 2)]
    norm_num <;> ring
  change InSeq m
  refine ⟨hm, ?_⟩
  rw [count_units hm hd, hphi]
  change 2 * D ≠ Nat.gcd (5 * D) (2 * D)
  rw [Nat.gcd_mul_right, show Nat.gcd 5 2 = 1 by decide, one_mul]
  have : 0 < D := by dsimp [D]; positivity
  omega

private theorem inSeq_infinite : (Set.ofPred InSeq).Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ => 5 * 2 ^ (k + 3)) ?_ family
  intro i j hij
  have h : 2 ^ (i + 3) = 2 ^ (j + 3) := by simpa using hij
  exact Nat.add_right_cancel (Nat.pow_right_injective (le_refl 2) h)

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a072989.main) := by
  intro h
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
    (h.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  let n := max N 2
  have hn : 2 ≤ n := le_max_right _ _
  have hmin : n - 1 ≤ a n := (Nat.nth_strictMono inSeq_infinite).le_apply
  have hge : (n : ℝ) ≤ 2 * (a n : ℝ) := by exact_mod_cast (by omega : n ≤ 2 * a n)
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlt := (div_lt_iff₀ hnpos).mp (hN n (le_max_left _ _))
  linarith
