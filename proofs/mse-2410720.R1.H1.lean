import OMAReductions.R_mse_2410720_R1

namespace MSE2410720H1

def tdiv (n : ℕ) : ℕ → ℕ → Bool
  | _, 0 => false
  | d, fuel + 1 => if n < d * d then true else if n % d = 0 then false else tdiv n (d + 2) fuel

theorem tdiv_sound (n : ℕ) : ∀ fuel d, tdiv n d fuel = true →
    ∀ k, d ≤ k → k % 2 = d % 2 → k * k ≤ n → ¬ k ∣ n := by
  intro fuel
  induction fuel with
  | zero =>
    intro d h
    simp [tdiv] at h
  | succ fuel ih =>
    intro d h k hdk hpar hkk hkn
    simp only [tdiv] at h
    by_cases h1 : n < d * d
    · have : d * d ≤ k * k := Nat.mul_le_mul hdk hdk
      omega
    · rw [if_neg h1] at h
      by_cases h2 : n % d = 0
      · rw [if_pos h2] at h
        exact Bool.false_ne_true h
      · rw [if_neg h2] at h
        rcases Nat.lt_or_ge k (d + 2) with hk | hk
        · have hk' : k = d := by omega
          subst hk'
          exact h2 (Nat.mod_eq_zero_of_dvd hkn)
        · exact ih (d + 2) h k hk (by omega) hkk hkn

def primeB (n : ℕ) : Bool := decide (3 ≤ n) && n % 2 == 1 && tdiv n 3 n

theorem primeB_sound (n : ℕ) (h : primeB n = true) : n.Prime := by
  simp only [primeB, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨h3, hodd⟩, ht⟩ := h
  by_contra hp
  have hsq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hp
  have hmp : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hdvd : n.minFac ∣ n := Nat.minFac_dvd n
  have hodd' : n.minFac % 2 = 1 := by
    rcases hmp.eq_two_or_odd with h2 | h2
    · rw [h2] at hdvd
      exact absurd (Nat.mod_eq_zero_of_dvd hdvd) (by omega)
    · exact h2
  have h3' : 3 ≤ n.minFac := by
    have := hmp.two_le
    omega
  exact tdiv_sound n n 3 ht n.minFac h3' (by omega) (by nlinarith [hsq]) hdvd

theorem prime_of_gcd (F n : ℕ) (hF : ∀ k, 0 < k → k ≤ 2003 → k ∣ F) (h1 : 2004 ≤ n)
    (h2 : n < 4016016) (hg : Nat.gcd n F = 1) : n.Prime := by
  by_contra hp
  have hsq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hp
  rw [pow_two] at hsq
  have hle : n.minFac ≤ 2003 := by
    by_contra h
    have h' : 2004 * 2004 ≤ n.minFac * n.minFac := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hd : n.minFac ∣ Nat.gcd n F := Nat.dvd_gcd (Nat.minFac_dvd n) (hF _ (Nat.minFac_pos n) hle)
  rw [hg, Nat.dvd_one, Nat.minFac_eq_one_iff] at hd
  omega

def testB (F n : ℕ) : Bool :=
  if n < 2004 then primeB n else decide (n < 4016016) && Nat.gcd n F == 1

theorem testB_sound (F n : ℕ) (hF : ∀ k, 0 < k → k ≤ 2003 → k ∣ F) (h : testB F n = true) :
    n.Prime := by
  unfold testB at h
  by_cases hn : n < 2004
  · rw [if_pos hn] at h
    exact primeB_sound n h
  · rw [if_neg hn] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    exact prime_of_gcd F n hF (by omega) h.1 h.2

def findE (F m : ℕ) : ℕ → ℕ → Bool
  | _, 0 => false
  | e, fuel + 1 => testB F (m ^ 2 + e ^ 2) || findE F m (e + 1) fuel

theorem findE_sound (F m : ℕ) (hF : ∀ k, 0 < k → k ≤ 2003 → k ∣ F) : ∀ fuel e,
    findE F m e fuel = true → ∃ e', e ≤ e' ∧ e' < e + fuel ∧ (m ^ 2 + e' ^ 2).Prime := by
  intro fuel
  induction fuel with
  | zero =>
    intro e h
    simp [findE] at h
  | succ fuel ih =>
    intro e h
    simp only [findE, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨e, le_refl _, by omega, testB_sound F _ hF h⟩
    · obtain ⟨e', h1, h2, h3⟩ := ih (e + 1) h
      exact ⟨e', by omega, by omega, h3⟩

def checkRange (F : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => findE F (k + 2) 1 (k + 1) && checkRange F k

theorem checkRange_sound (F : ℕ) : ∀ K, checkRange F K = true →
    ∀ k, k < K → findE F (k + 2) 1 (k + 1) = true := by
  intro K
  induction K with
  | zero =>
    intro _ k hk
    omega
  | succ K ih =>
    intro h k hk
    simp only [checkRange, Bool.and_eq_true] at h
    rcases Nat.lt_or_ge k K with hk' | hk'
    · exact ih h.2 k hk'
    · have hkK : k = K := by omega
      subst hkK
      exact h.1

theorem check : checkRange (Nat.factorial 2003) 1999 = true := by decide +kernel

end MSE2410720H1

theorem OMA.solution : OMA.R_mse_2410720_R1.H1 := by
  intro m hm2 hm
  have hf := MSE2410720H1.checkRange_sound _ 1999 MSE2410720H1.check (m - 2) (by omega)
  rw [show m - 2 + 2 = m by omega, show m - 2 + 1 = m - 1 by omega] at hf
  obtain ⟨e, he1, he2, hp⟩ := MSE2410720H1.findE_sound _ m
    (fun k hk hk' => Nat.dvd_factorial hk hk') (m - 1) 1 hf
  exact ⟨e, by omega, by omega, hp⟩
