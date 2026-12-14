import OMAReductions.R_oeis_a070251_R1

/-!
Step H2 of `reductions/oeis-a070251.R1.lean` (reduction by @eltociear).

Write `S n` for the numbers `k ≤ n` sharing a factor with `n` without dividing it, so `a n = ∏ S n`.
* `n` even, `n ≥ 10`: `n - 2` and `n - 4` lie in `(n/2, n)`, are even, so both are in `S n` and
  `4 ∣ a n`.
* `n` odd composite, `n ≥ 10`, `p = minFac n`: `n = p * m` with `m ≥ 5`, so `n - p` and `n - 2p`
  lie in `(n/2, n)`, are multiples of `p`, and `p^2 ∣ a n`.
* `n` prime: `S n` is empty and `a n = 1`.
* `n ≤ 9`: direct computation (`a 6 = 4`, `a 8 = a 9 = 6`, all other values are `1`).
-/

namespace OMA.R_oeis_a070251_R1.ProofH2

open OMA.S_oeis_a070251

lemma not_dvd_of_half {k n : ℕ} (h1 : n < 2 * k) (h2 : k < n) : ¬ k ∣ n := by
  rintro ⟨t, ht⟩
  rcases t with _ | _ | t
  · omega
  · omega
  · nlinarith

lemma mem_S {k n : ℕ} (h1 : 1 ≤ k) (h2 : k ≤ n) (h3 : 1 < Nat.gcd k n) (h4 : ¬ k ∣ n) :
    k ∈ (Finset.Icc 1 n).filter (fun k => 1 < Nat.gcd k n ∧ ¬ k ∣ n) := by
  simp only [Finset.mem_filter, Finset.mem_Icc]
  exact ⟨⟨h1, h2⟩, h3, h4⟩

lemma gcd_gt {k n p : ℕ} (hn : 0 < n) (hp : 2 ≤ p) (hk : p ∣ k) (hpn : p ∣ n) :
    1 < Nat.gcd k n := by
  have := Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hn) (Nat.dvd_gcd hk hpn)
  omega

lemma pair_dvd {n k₁ k₂ : ℕ}
    (h₁ : k₁ ∈ (Finset.Icc 1 n).filter (fun k => 1 < Nat.gcd k n ∧ ¬ k ∣ n))
    (h₂ : k₂ ∈ (Finset.Icc 1 n).filter (fun k => 1 < Nat.gcd k n ∧ ¬ k ∣ n))
    (hne : k₂ ≠ k₁) : k₁ * k₂ ∣ a n := by
  unfold a
  rw [← Finset.mul_prod_erase _ _ h₁]
  exact mul_dvd_mul_left k₁ (Finset.dvd_prod_of_mem _ (Finset.mem_erase.2 ⟨hne, h₂⟩))

lemma not_sq {n p k₁ k₂ : ℕ} (hsq : Squarefree (a n)) (hp : 2 ≤ p) (hk₁ : p ∣ k₁) (hk₂ : p ∣ k₂)
    (hd : k₁ * k₂ ∣ a n) : False := by
  have hu := hsq p (dvd_trans (mul_dvd_mul hk₁ hk₂) hd)
  rw [Nat.isUnit_iff] at hu
  omega

theorem solution : H2 := by
  intro n h1 hsq
  by_contra hne
  rcases lt_or_ge n 10 with hlt | hge
  · interval_cases n
    · exact absurd h1 (by decide)
    · exact absurd h1 (by decide)
    · exact absurd h1 (by decide)
    · exact absurd h1 (by decide)
    · exact absurd h1 (by decide)
    · exact absurd h1 (by decide)
    · rw [show a 6 = 4 by decide] at hsq
      have hu := hsq 2 (by norm_num)
      rw [Nat.isUnit_iff] at hu
      omega
    · exact absurd h1 (by decide)
    · exact hne (by decide)
    · exact hne (by decide)
  · have hn : 0 < n := by omega
    rcases Nat.even_or_odd n with he | ho
    · -- two even non-divisors `n - 2` and `n - 4`
      have h2n : 2 ∣ n := even_iff_two_dvd.mp he
      have hk₁ : 2 ∣ n - 2 := Nat.dvd_sub h2n (dvd_refl 2)
      have hk₂ : 2 ∣ n - 4 := Nat.dvd_sub h2n (by norm_num)
      have m₁ := mem_S (k := n - 2) (by omega) (by omega) (gcd_gt hn le_rfl hk₁ h2n)
        (not_dvd_of_half (by omega) (by omega))
      have m₂ := mem_S (k := n - 4) (by omega) (by omega) (gcd_gt hn le_rfl hk₂ h2n)
        (not_dvd_of_half (by omega) (by omega))
      exact not_sq hsq le_rfl hk₁ hk₂ (pair_dvd m₁ m₂ (by omega))
    · by_cases hpr : n.Prime
      · -- prime `n`: the product is empty
        have : a n = 1 := by
          unfold a
          apply Finset.prod_eq_one
          intro k hk
          simp only [Finset.mem_filter, Finset.mem_Icc] at hk
          obtain ⟨⟨hk1, hkn⟩, hg, hnd⟩ := hk
          exfalso
          rcases hpr.eq_one_or_self_of_dvd _ (Nat.gcd_dvd_right k n) with h | h
          · omega
          · have hnk : n ∣ k := h ▸ Nat.gcd_dvd_left k n
            have : k = n := le_antisymm hkn (Nat.le_of_dvd (by omega) hnk)
            exact hnd (this ▸ dvd_refl k)
        omega
      · -- odd composite `n`: `n - p` and `n - 2p` with `p = minFac n`
        set p := n.minFac with hpdef
        have hpp : p.Prime := Nat.minFac_prime (by omega)
        have hp2 : 2 ≤ p := hpp.two_le
        have hpn : p ∣ n := Nat.minFac_dvd n
        have hsq' : p ^ 2 ≤ n := Nat.minFac_sq_le_self hn hpr
        obtain ⟨m, hm⟩ := hpn
        have hp3 : p ≠ 2 := by
          intro h
          rw [h] at hm
          obtain ⟨r, hr⟩ := ho
          omega
        have hmp : p ≤ m := by
          rw [hm] at hsq'
          nlinarith
        have hm5 : 5 ≤ m := by
          have hmodd : m % 2 = 1 := by
            obtain ⟨r, hr⟩ := ho
            rcases Nat.even_or_odd m with ⟨s, hs⟩ | ⟨s, hs⟩
            · subst hs
              have : n = 2 * (p * s) := by rw [hm]; ring
              omega
            · omega
          by_contra h
          have hm3 : m = 3 := by omega
          have : p = 3 := by omega
          rw [this, hm3] at hm
          omega
        have hn5 : 5 * p ≤ n := by rw [hm]; nlinarith
        have hpn : p ∣ n := ⟨m, hm⟩
        have hk₁ : p ∣ n - p := Nat.dvd_sub hpn (dvd_refl p)
        have hk₂ : p ∣ n - 2 * p := Nat.dvd_sub hpn (dvd_mul_left p 2)
        have m₁ := mem_S (k := n - p) (by omega) (by omega) (gcd_gt hn hp2 hk₁ hpn)
          (not_dvd_of_half (by omega) (by omega))
        have m₂ := mem_S (k := n - 2 * p) (by omega) (by omega) (gcd_gt hn hp2 hk₂ hpn)
          (not_dvd_of_half (by omega) (by omega))
        exact not_sq hsq hp2 hk₁ hk₂ (pair_dvd m₁ m₂ (by omega))

end OMA.R_oeis_a070251_R1.ProofH2

theorem OMA.solution : OMA.R_oeis_a070251_R1.H2 := OMA.R_oeis_a070251_R1.ProofH2.solution
