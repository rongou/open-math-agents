import OMAReductions.R_oeis_a360659_R2
import Mathlib

-- Step oeis-a360659.R2.H3: hypothesis H3 of reduction oeis-a360659.R2 (proved)
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open OMA.S_oeis_a360659


namespace OMA.AuxStep

open OMA.S_oeis_a360659

def negOne : ℕ → ℤ := fun _ => -1

def flipPrime (p : ℕ) : ℕ → ℤ := fun q => if q = p then 1 else -1

lemma val_one (s : ℕ → ℤ) : val s 1 = 1 := by
  simp [val]

lemma val_prime (s : ℕ → ℤ) {p : ℕ} (hp : p.Prime) : val s p = s p := by
  simp [val, hp.primeFactors, hp.factorization_self]

lemma val_mul (s : ℕ → ℤ) {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) :
    val s (x * y) = val s x * val s y := by
  unfold val
  rw [Nat.primeFactors_mul hx hy]
  have hx_ext :
      (∏ p ∈ x.primeFactors, s p ^ (x.factorization p)) =
        ∏ p ∈ x.primeFactors ∪ y.primeFactors, s p ^ (x.factorization p) := by
    refine Finset.prod_subset Finset.subset_union_left fun p _ hp => ?_
    have hz : x.factorization p = 0 := by
      by_contra hne
      apply hp
      rw [← Nat.support_factorization]
      exact Finsupp.mem_support_iff.mpr hne
    simp [hz]
  have hy_ext :
      (∏ p ∈ y.primeFactors, s p ^ (y.factorization p)) =
        ∏ p ∈ x.primeFactors ∪ y.primeFactors, s p ^ (y.factorization p) := by
    refine Finset.prod_subset Finset.subset_union_right fun p _ hp => ?_
    have hz : y.factorization p = 0 := by
      by_contra hne
      apply hp
      rw [← Nat.support_factorization]
      exact Finsupp.mem_support_iff.mpr hne
    simp [hz]
  rw [hx_ext, hy_ext, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [Nat.factorization_mul hx hy, Finsupp.add_apply, pow_add]

def minDivGo (k d : ℕ) : ℕ → ℕ
  | 0 => k
  | fuel + 1 => if k % d = 0 then d else minDivGo k (d + 1) fuel

def minDiv (k : ℕ) : ℕ := minDivGo k 2 k

lemma minDivGo_eq_minFac {k : ℕ} (hk : 2 ≤ k) :
    ∀ fuel d : ℕ, 2 ≤ d → (∀ r : ℕ, 2 ≤ r → r < d → ¬ r ∣ k) → k ≤ d + fuel →
      minDivGo k d fuel = k.minFac
  | 0, d, hd2, hno, hkd => by
    unfold minDivGo
    have hprime : k.Prime := by
      rw [Nat.prime_def_lt]
      refine ⟨hk, fun m hmk hmd => ?_⟩
      by_contra hne1
      have hm0 : m ≠ 0 := by
        rintro rfl
        simp at hmd
        omega
      exact hno m (by omega) (by omega) hmd
    exact hprime.minFac_eq.symm
  | fuel + 1, d, hd2, hno, hkd => by
    unfold minDivGo
    by_cases hmod : k % d = 0
    · rw [if_pos hmod]
      have hdvd : d ∣ k := Nat.dvd_of_mod_eq_zero hmod
      have hle : k.minFac ≤ d := Nat.minFac_le_of_dvd hd2 hdvd
      have hmf2 : 2 ≤ k.minFac := (Nat.minFac_prime (by omega)).two_le
      have hge : d ≤ k.minFac := by
        by_contra! hlt
        exact hno k.minFac hmf2 hlt (Nat.minFac_dvd k)
      omega
    · rw [if_neg hmod]
      refine minDivGo_eq_minFac hk fuel (d + 1) (by omega) ?_ (by omega)
      intro r hr2 hrd
      by_cases req : r = d
      · subst req
        exact fun hd => hmod (Nat.mod_eq_zero_of_dvd hd)
      · exact hno r hr2 (by omega)

lemma minDiv_eq_minFac {k : ℕ} (hk : 2 ≤ k) : minDiv k = k.minFac :=
  minDivGo_eq_minFac hk k 2 (by decide) (fun _ hr2 hrlt => by omega) (by omega)

def cValAux (s : ℕ → ℤ) : ℕ → ℕ → ℤ
  | 0, _ => 1
  | fuel + 1, k =>
    if k ≤ 1 then 1
    else s (minDiv k) * cValAux s fuel (k / minDiv k)

def cVal (s : ℕ → ℤ) (k : ℕ) : ℤ := cValAux s k k

lemma cValAux_eq_val (s : ℕ → ℤ) :
    ∀ fuel k : ℕ, 1 ≤ k → k ≤ fuel → cValAux s fuel k = val s k
  | 0, k, hk1, hk0 => by omega
  | fuel + 1, k, hk1, hkf => by
    unfold cValAux
    by_cases hk_le : k ≤ 1
    · have hk_eq : k = 1 := by omega
      subst hk_eq
      simp [val_one]
    · rw [if_neg hk_le, minDiv_eq_minFac (by omega)]
      have hk2 : 2 ≤ k := by omega
      have hp : k.minFac.Prime := Nat.minFac_prime (by omega)
      have hdvd : k.minFac ∣ k := Nat.minFac_dvd k
      have hle : k.minFac ≤ k := Nat.minFac_le (by omega)
      have hq_pos : 1 ≤ k / k.minFac := Nat.div_pos hle hp.pos
      have hq_lt : k / k.minFac < k := Nat.div_lt_self (by omega) hp.one_lt
      rw [cValAux_eq_val s fuel (k / k.minFac) hq_pos (by omega),
        ← val_prime s hp, ← val_mul s hp.ne_zero (by omega), Nat.mul_div_cancel' hdvd]

lemma cVal_eq_val (s : ℕ → ℤ) {k : ℕ} (hk : 1 ≤ k) : cVal s k = val s k :=
  cValAux_eq_val s k k hk le_rfl

def cS (s : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n + 1 => cS s n + cVal s (n + 1)

lemma cS_eq_S (s : ℕ → ℤ) (n : ℕ) : cS s n = S s n := by
  induction n with
  | zero => simp [cS, S]
  | succ n ih =>
    unfold cS S
    rw [ih, S, Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1), cVal_eq_val s (by omega)]

lemma val_sq_eq_one {s : ℕ → ℤ} (hs : ∀ p : ℕ, p.Prime → s p = 1 ∨ s p = -1) (k : ℕ) :
    (val s k) ^ 2 = 1 := by
  unfold val
  rw [← Finset.prod_pow]
  refine Finset.prod_eq_one fun p hp => ?_
  have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
  rcases hs p hprime with h | h
  · simp [h]
  · rw [h, ← pow_mul, mul_comm _ 2, pow_mul]
    norm_num

lemma a_le_S {s : ℕ → ℤ} (hs : ∀ p : ℕ, p.Prime → s p = 1 ∨ s p = -1) (n : ℕ) :
    a n ≤ S s n := by
  unfold a
  apply csInf_le
  · refine ⟨-(n : ℤ), ?_⟩
    rintro v ⟨s', hs', rfl⟩
    have hterm : ∀ k ∈ Finset.Icc 1 n, (-1 : ℤ) ≤ val s' k := by
      intro k _
      have hsq := val_sq_eq_one hs' k
      nlinarith
    have hsum := Finset.sum_le_sum hterm
    simpa [S] using hsum
  · exact ⟨s, hs, rfl⟩

lemma flipPrime_signs (p : ℕ) : ∀ q : ℕ, q.Prime → flipPrime p q = 1 ∨ flipPrime p q = -1 := by
  intro q _
  unfold flipPrime
  split_ifs with h
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma val_flipPrime_of_not_dvd {p k : ℕ} (hndvd : ¬ p ∣ k) :
    val (flipPrime p) k = val negOne k := by
  unfold val
  refine Finset.prod_congr rfl fun q hq => ?_
  have hdvd : q ∣ k := Nat.dvd_of_mem_primeFactors hq
  have hne : q ≠ p := by
    rintro rfl
    exact hndvd hdvd
  simp [flipPrime, negOne, hne]

lemma filter_dvd_Icc (p n : ℕ) (hp : 0 < p) :
    (Finset.Icc 1 n).filter (fun k => p ∣ k) = (Finset.Icc 1 (n / p)).image (fun j => p * j) := by
  ext k
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
  constructor
  · rintro ⟨⟨hk1, hkn⟩, j, rfl⟩
    refine ⟨j, ⟨?_, ?_⟩, rfl⟩
    · by_contra! hj0
      have hj_eq : j = 0 := by omega
      simp [hj_eq] at hk1
    · exact (Nat.le_div_iff_mul_le hp).mpr (by linarith)
  · rintro ⟨j, ⟨hj1, hjn⟩, rfl⟩
    refine ⟨⟨?_, ?_⟩, dvd_mul_right p j⟩
    · nlinarith
    · have hle := (Nat.le_div_iff_mul_le hp).mp hjn
      linarith

lemma flipPrime_diff {p n : ℕ} (hp : p.Prime) (hqp : n / p < p) :
    S (flipPrime p) n - S negOne n = 2 * S negOne (n / p) := by
  classical
  have hsplit1 :=
    (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 n) (fun k => p ∣ k) (val (flipPrime p))).symm
  have hsplit2 :=
    (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 n) (fun k => p ∣ k) (val negOne)).symm
  have hnot :
      (∑ k ∈ (Finset.Icc 1 n).filter (fun k => ¬ p ∣ k), val (flipPrime p) k) =
        ∑ k ∈ (Finset.Icc 1 n).filter (fun k => ¬ p ∣ k), val negOne k := by
    refine Finset.sum_congr rfl fun k hk => ?_
    exact val_flipPrime_of_not_dvd (Finset.mem_filter.mp hk).2
  have hinj : Set.InjOn (fun j : ℕ => p * j) (Finset.Icc 1 (n / p) : Set ℕ) := by
    intro x _ y _ hxy
    exact mul_left_cancel₀ hp.ne_zero hxy
  have hdvd1 :
      (∑ k ∈ (Finset.Icc 1 n).filter (fun k => p ∣ k), val (flipPrime p) k) =
        S negOne (n / p) := by
    rw [filter_dvd_Icc p n hp.pos, Finset.sum_image hinj]
    unfold S
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj_mem := Finset.mem_Icc.mp hj
    have hndvd : ¬ p ∣ j := by
      intro hd
      have hle := Nat.le_of_dvd (by omega) hd
      omega
    rw [val_mul (flipPrime p) hp.ne_zero (by omega), val_prime (flipPrime p) hp]
    simp [flipPrime, val_flipPrime_of_not_dvd hndvd]
  have hdvd2 :
      (∑ k ∈ (Finset.Icc 1 n).filter (fun k => p ∣ k), val negOne k) =
        - S negOne (n / p) := by
    rw [filter_dvd_Icc p n hp.pos, Finset.sum_image hinj]
    unfold S
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj_mem := Finset.mem_Icc.mp hj
    rw [val_mul negOne hp.ne_zero (by omega), val_prime negOne hp]
    simp [negOne]
  change (∑ k ∈ Finset.Icc 1 n, val (flipPrime p) k) -
      (∑ k ∈ Finset.Icc 1 n, val negOne k) = 2 * S negOne (n / p)
  rw [hsplit1, hsplit2, hnot, hdvd1, hdvd2]
  ring

lemma liouville_neg_ranges :
    ∀ q : Fin 94,
      (q.1 = 3 ∨ q.1 = 5 ∨ (7 ≤ q.1 ∧ q.1 ≤ 9) ∨ (11 ≤ q.1 ∧ q.1 ≤ 15) ∨
        (17 ≤ q.1 ∧ q.1 ≤ 25) ∨ (41 ≤ q.1 ∧ q.1 ≤ 93)) →
      cS negOne q.1 < 0 := by
  decide

lemma s2_lt_28_32 :
    ∀ m : Fin 5, cS (flipPrime 2) (28 + m.1) < cS negOne (28 + m.1) := by
  decide

lemma lt_of_good_prime {n p : ℕ} (hp : p.Prime) (hqp : n / p < p) (hq93 : n / p ≤ 93)
    (hgood : n / p = 3 ∨ n / p = 5 ∨ (7 ≤ n / p ∧ n / p ≤ 9) ∨ (11 ≤ n / p ∧ n / p ≤ 15) ∨
      (17 ≤ n / p ∧ n / p ≤ 25) ∨ (41 ≤ n / p ∧ n / p ≤ 93)) :
    a n < S negOne n := by
  have hneg_c : cS negOne (n / p) < 0 :=
    liouville_neg_ranges ⟨n / p, by omega⟩ hgood
  rw [cS_eq_S] at hneg_c
  have hdiff := flipPrime_diff hp hqp
  have hle : a n ≤ S (flipPrime p) n := a_le_S (flipPrime_signs p) n
  linarith

lemma main_lt (n : ℕ) (hn20 : 20 < n) : a n < S negOne n := by
  by_cases hn27 : n ≤ 27
  · exact lt_of_good_prime (p := 7) (by decide) (by omega) (by omega) (Or.inl (by omega))
  by_cases hn32 : n ≤ 32
  · have hlt_c := s2_lt_28_32 ⟨n - 28, by omega⟩
    rw [show 28 + (n - 28) = n by omega, cS_eq_S, cS_eq_S] at hlt_c
    exact lt_of_le_of_lt (a_le_S (flipPrime_signs 2) n) hlt_c
  by_cases hn43 : n ≤ 43
  · exact lt_of_good_prime (p := 11) (by decide) (by omega) (by omega) (Or.inl (by omega))
  by_cases hn51 : n ≤ 51
  · exact lt_of_good_prime (p := 13) (by decide) (by omega) (by omega) (Or.inl (by omega))
  by_cases hn67 : n ≤ 67
  · exact lt_of_good_prime (p := 17) (by decide) (by omega) (by omega) (Or.inl (by omega))
  by_cases hn77 : n ≤ 77
  · exact lt_of_good_prime (p := 13) (by decide) (by omega) (by omega) (Or.inr (Or.inl (by omega)))
  by_cases hn109 : n ≤ 109
  · exact lt_of_good_prime (p := 11) (by decide) (by omega) (by omega)
      (Or.inr (Or.inr (Or.inl (by omega))))
  by_cases hn129 : n ≤ 129
  · exact lt_of_good_prime (p := 13) (by decide) (by omega) (by omega)
      (Or.inr (Or.inr (Or.inl (by omega))))
  by_cases hn171 : n ≤ 171
  · exact lt_of_good_prime (p := 43) (by decide) (by omega) (by omega) (Or.inl (by omega))
  by_cases hn229 : n ≤ 229
  · exact lt_of_good_prime (p := 23) (by decide) (by omega) (by omega)
      (Or.inr (Or.inr (Or.inl (by omega))))
  by_cases hn309 : n ≤ 309
  · exact lt_of_good_prime (p := 31) (by decide) (by omega) (by omega)
      (Or.inr (Or.inr (Or.inl (by omega))))
  by_cases hn429 : n ≤ 429
  · exact lt_of_good_prime (p := 43) (by decide) (by omega) (by omega)
      (Or.inr (Or.inr (Or.inl (by omega))))
  by_cases hn609 : n ≤ 609
  · exact lt_of_good_prime (p := 61) (by decide) (by omega) (by omega)
      (Or.inr (Or.inr (Or.inl (by omega))))
  by_cases hn847 : n ≤ 847
  · exact lt_of_good_prime (p := 53) (by decide) (by omega) (by omega)
      (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))
  by_cases hn1221 : n ≤ 1221
  · exact lt_of_good_prime (p := 47) (by decide) (by omega) (by omega)
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))
  by_cases hn1845 : n ≤ 1845
  · exact lt_of_good_prime (p := 71) (by decide) (by omega) (by omega)
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))
  by_cases hn2781 : n ≤ 2781
  · exact lt_of_good_prime (p := 107) (by decide) (by omega) (by omega)
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))
  by_cases hn4488 : n ≤ 4488
  · exact lt_of_good_prime (p := 67) (by decide) (by omega) (by omega)
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega))))))
  by_cases hn8835 : n ≤ 8835
  · exact lt_of_good_prime (p := 97) (by decide) (by omega) (by omega)
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega))))))
  · have hm94 : 94 ≤ n / 94 := by omega
    obtain ⟨p, hp, hmp, hp2m⟩ := Nat.exists_prime_lt_and_le_two_mul (n / 94) (by omega)
    have hdiv_mod := Nat.div_add_mod n 94
    have hmod_lt := Nat.mod_lt n (by decide : 0 < 94)
    have h47p : 47 * p ≤ n := by omega
    have hn_lt_94p : n < 94 * p := by
      have hp_ge : n / 94 + 1 ≤ p := by omega
      have hmul : 94 * (n / 94 + 1) ≤ 94 * p := Nat.mul_le_mul_left 94 hp_ge
      omega
    have hq_ge : 47 ≤ n / p := (Nat.le_div_iff_mul_le hp.pos).mpr (by linarith)
    have hq_lt : n / p < 94 := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by linarith)
    exact lt_of_good_prime hp (by omega) (by omega)
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega))))))

end OMA.AuxStep

theorem OMA.solution : OMA.R_oeis_a360659_R2.H3 := by
  unfold OMA.R_oeis_a360659_R2.H3
  intro n hn
  exact OMA.AuxStep.main_lt n hn
