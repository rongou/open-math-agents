import OMAReductions.R_Erdos396_erdos_396_R11_H2_R2

namespace OMA.R_Erdos396_erdos_396_R11_H2_R2_H1_R1

-- Each integer in the run is tested against its own binomial coefficient.
def H1 : Prop :=
  ∀ L : ℕ, ∃ a : ℕ, L < a ∧
    ∀ m ∈ Set.Icc a (a + L), m ∣ m.centralBinom

-- In moving from m to m+i, the denominator of the binomial ratio
-- contains only the squares of m+1 through m+i, all units at p.
def H2 : Prop :=
  ∀ m i p : ℕ, p.Prime → p ∣ m → i < p →
    m.centralBinom.factorization p ≤ (m + i).centralBinom.factorization p

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R11_H2_R2.H1 := by
  intro runs transport k
  let d := (k + 1).factorial ^ ((k + 1) ^ 2)
  have hd : 0 < d := pow_pos (Nat.factorial_pos _) _
  obtain ⟨a, ha, hrun⟩ := runs (k + d)
  let r := (a + k + 1) % d
  have hr : r < d := Nat.mod_lt _ hd
  let n := a + k + d - r
  have hn : k + 1 < n := by dsimp [n]; omega
  have hmod : d ∣ n + 1 := by
    refine ⟨(a + k + 1) / d + 1, ?_⟩
    have he := Nat.mod_add_div (a + k + 1) d
    dsimp [n, r]
    rw [Nat.mul_add, Nat.mul_one]
    omega
  refine ⟨n, hn, hmod, ?_⟩
  intro i hi
  let m := n - i
  have hm : m ∈ Set.Icc a (a + (k + d)) := by
    change a ≤ a + k + d - r - i ∧ a + k + d - r - i ≤ _
    omega
  have hpos : m ≠ 0 := by dsimp [m]; omega
  apply (Nat.factorization_le_iff_dvd hpos (Nat.centralBinom_ne_zero n)).mp
  intro p
  by_cases hp : p.Prime
  · by_cases hsmall : p ≤ k + 1
    · have he : p ^ (k + 1) ∣ n + 1 :=
        (pow_dvd_pow p (by nlinarith : k + 1 ≤ (k + 1) ^ 2)).trans
          ((pow_dvd_pow_of_dvd ((Nat.Prime.dvd_factorial hp).mpr hsmall) _).trans hmod)
      have hlow := OMA.R_Erdos396_erdos_396_R11.val_le_of_pow_dvd_succ hp he i hi (by omega)
      have hhigh := (hp.pow_dvd_iff_le_factorization (Nat.centralBinom_ne_zero n)).mp
        (he.trans (Nat.succ_dvd_centralBinom n))
      exact hlow.trans ((Nat.le_succ k).trans hhigh)
    · by_cases hdvd : p ∣ m
      · have h := transport m i p hp hdvd (by omega)
        have he : m + i = n := by dsimp [m]; omega
        rw [he] at h
        exact ((Nat.factorization_le_iff_dvd hpos (Nat.centralBinom_ne_zero m)).mpr
          (hrun m hm) p).trans h
      · change m.factorization p ≤ _
        simp [Nat.factorization_eq_zero_of_not_dvd hdvd]
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

end OMA.R_Erdos396_erdos_396_R11_H2_R2_H1_R1
