import OMAReductions.R_oeis_a376337_R1_H2_R2_H1_R1

open scoped BigOperators

namespace OMA.R_oeis_a376337_R1_H2_R2_H1_R1_H1_R1

private theorem splitPower (p : ℕ) (hp : p.Prime) (n : ℕ) (hn : 0 < n) :
    ∃ a m : ℕ, n = p ^ a * m ∧ 0 < m ∧ ¬ p ∣ m := by
  suffices h : ∀ b t : ℕ, t < b → 0 < t →
      ∃ a m : ℕ, t = p ^ a * m ∧ 0 < m ∧ ¬ p ∣ m by
    exact h (n + 1) n (by omega) hn
  intro b
  induction b with
  | zero =>
      intro t ht
      omega
  | succ b ih =>
      intro t ht ht0
      by_cases hd : p ∣ t
      · obtain ⟨k, hk⟩ := hd
        have hk0 : 0 < k := by
          by_contra h
          have hkz : k = 0 := by omega
          simp [hkz] at hk
          omega
        have hle : 2 * k ≤ t := by
          rw [hk]
          exact Nat.mul_le_mul_right k hp.two_le
        obtain ⟨a, m, he, hm, hnd⟩ := ih k (by omega) hk0
        refine ⟨a + 1, m, ?_, hm, hnd⟩
        rw [hk, he, pow_succ]
        ac_rfl
      · exact ⟨0, t, by simp, ht0, hd⟩

private theorem totientPower (p a : ℕ) (hp : p.Prime) (ha : 0 < a) :
    (p ^ a).totient = p ^ (a - 1) * (p - 1) := by
  exact Nat.totient_prime_pow hp ha

private theorem totientSplit (p a m : ℕ) (hp : p.Prime) (ha : 0 < a)
    (hm : ¬ p ∣ m) :
    (p ^ a * m).totient = (p ^ (a - 1) * (p - 1)) * m.totient := by
  have hc : p.Coprime m := hp.coprime_iff_not_dvd.mpr hm
  have hcp : (p ^ a).Coprime m := Nat.Coprime.pow_left a hc
  rw [Nat.totient_mul hcp, totientPower p a hp ha]

private theorem oddSplit (n : ℕ) (hn : 1 < n) (ho : ¬ 2 ∣ n) :
    ∃ p a m : ℕ, p.Prime ∧ 0 < a ∧ 0 < m ∧ (¬ 2 ∣ m) ∧
      2 ∣ p - 1 ∧ n = p ^ a * m ∧
      n.totient = (p ^ (a - 1) * (p - 1)) * m.totient := by
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega : n ≠ 1)
  have hpd : p ∣ n := Nat.minFac_dvd n
  obtain ⟨a, m, he, hm, hnd⟩ := splitPower p hp n (by omega)
  have ha : 0 < a := by
    by_contra h
    have hz : a = 0 := by omega
    have hnm : n = m := by simpa [hz] using he
    exact hnd (hnm ▸ hpd)
  have hpo : ¬ 2 ∣ p := fun h => ho (dvd_trans h hpd)
  have hmo : ¬ 2 ∣ m := by
    intro h
    apply ho
    rw [he]
    exact dvd_mul_of_dvd_right h _
  have hp2 : 2 ≤ p := hp.two_le
  refine ⟨p, a, m, hp, ha, hm, hmo, by omega, he, ?_⟩
  rw [he, totientSplit p a m hp ha hnd]

private theorem twoDvdTotientOdd {n : ℕ} (hn : 1 < n) (ho : ¬ 2 ∣ n) :
    2 ∣ n.totient := by
  obtain ⟨p, a, m, _, _, _, _, hp, _, ht⟩ := oddSplit n hn ho
  rw [ht]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hp _) _

private theorem fourDvdMul {x y : ℕ} (hx : 2 ∣ x) (hy : 2 ∣ y) :
    4 ∣ x * y := by
  obtain ⟨u, rfl⟩ := hx
  obtain ⟨v, rfl⟩ := hy
  exact ⟨u * v, by ring⟩

def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p % 4 = 3 → Squarefree (2 * p + 1) →
    p + 1 ≠ 2 * ∏ factor ∈ (2 * p + 1).primeFactors, (factor - 1)

def H2 : Prop :=
  ∀ p a : ℕ, p.Prime → p % 4 = 3 → 2 ≤ a → Squarefree (2 * p ^ a + 1) →
    p ^ (a - 1) * (p - 1) + 2 ≠
      2 * ∏ factor ∈ (2 * p ^ a + 1).primeFactors, (factor - 1)

theorem main : H1 → H2 → OMA.R_oeis_a376337_R1_H2_R2_H1_R1.H1 := by
  intro h₁ h₂ n hEven hnPos hnPrime hsf heq
  exfalso
  have hnEven : 2 ∣ n := by
    obtain ⟨j, hj⟩ := hEven
    exact ⟨j, by omega⟩
  have hnNeTwo : n ≠ 2 := by
    intro h
    exact hnPrime (by rw [h]; exact Nat.prime_two)
  have hn4 : 4 ≤ n := by omega

  let q := (n + 1).minFac
  have hq : q.Prime := Nat.minFac_prime (by omega : n + 1 ≠ 1)
  have hqd : q ∣ n + 1 := Nat.minFac_dvd (n + 1)
  have hqo : ¬ 2 ∣ q := by
    intro h
    have hd := dvd_trans h hqd
    omega
  have hq2 : 2 ≤ q := hq.two_le
  have hqEven : 2 ∣ q - 1 := by omega
  have hqMem : q ∈ (n + 1).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hq, hqd, by omega⟩
  have hqProd : q - 1 ∣ (∏ f ∈ (n + 1).primeFactors, (f - 1)) :=
    Finset.dvd_prod_of_mem (fun f : ℕ => f - 1) hqMem
  have hfour : 4 ∣ n.totient + 2 := by
    obtain ⟨z, hz⟩ := dvd_trans hqEven hqProd
    rw [heq, hz]
    exact ⟨z, by omega⟩
  have hmod : n.totient % 4 = 2 := by omega

  obtain ⟨v, m, hn, hm, hmo⟩ := splitPower 2 Nat.prime_two n (by omega)
  have hv : 0 < v := by
    by_contra h
    have hz : v = 0 := by omega
    have hnm : n = m := by simpa [hz] using hn
    exact hmo (hnm ▸ hnEven)
  have ht : n.totient = 2 ^ (v - 1) * m.totient := by
    rw [hn, totientSplit 2 v m Nat.prime_two hv hmo]
    simp

  by_cases hm1 : m = 1
  · have hv2 : 2 ≤ v := by
      by_contra h
      have hv1 : v = 1 := by omega
      have hn2 : n = 2 := by simpa [hv1, hm1] using hn
      exact hnNeTwo hn2
    by_cases hvEq : v = 2
    · have hnEq : n = 4 := by simpa [hvEq, hm1] using hn
      have hφ4 : (4 : ℕ).totient = 2 :=
        totientPower 2 2 Nat.prime_two (by decide)
      rw [hnEq, hφ4] at heq
      have hfive : 5 ∈ (5 : ℕ).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨by decide, dvd_rfl, by decide⟩
      have hprod : 4 ∣ (∏ f ∈ (5 : ℕ).primeFactors, (f - 1)) :=
        Finset.dvd_prod_of_mem (fun f : ℕ => f - 1) hfive
      change 4 = 2 * ∏ f ∈ (5 : ℕ).primeFactors, (f - 1) at heq
      omega
    · have hpow : 4 ∣ 2 ^ (v - 1) := by
        refine ⟨2 ^ (v - 3), ?_⟩
        rw [show v - 1 = 2 + (v - 3) by omega, pow_add]
        rfl
      have hd : 4 ∣ n.totient := by
        rw [ht]
        exact dvd_mul_of_dvd_left hpow _
      omega
  · have hmGt : 1 < m := by omega
    have hv1 : v = 1 := by
      by_contra h
      have hpow : 2 ∣ 2 ^ (v - 1) := by
        refine ⟨2 ^ (v - 2), ?_⟩
        rw [show v - 1 = (v - 2) + 1 by omega, pow_succ]
        exact Nat.mul_comm _ _
      have hd : 4 ∣ n.totient := by
        rw [ht]
        exact fourDvdMul hpow (twoDvdTotientOdd hmGt hmo)
      omega
    have hnm : n = 2 * m := by simpa [hv1] using hn
    have hnt : n.totient = m.totient := by simpa [hv1] using ht
    obtain ⟨p, a, k, hp, ha, hk, hko, hpEven, hmk, hmt⟩ := oddSplit m hmGt hmo
    have hk1 : k = 1 := by
      by_contra h
      have hd : 4 ∣ n.totient := by
        rw [hnt, hmt]
        exact fourDvdMul (dvd_mul_of_dvd_right hpEven _)
          (twoDvdTotientOdd (by omega) hko)
      omega
    have hnp : n = 2 * p ^ a := by rw [hnm, hmk, hk1, mul_one]
    have htp : n.totient = p ^ (a - 1) * (p - 1) := by
      simp [hnt, hmt, hk1]
    have hp4 : p % 4 = 3 := by
      by_contra h
      have hp2 : 2 ≤ p := hp.two_le
      have hpd : 4 ∣ p - 1 := by omega
      have hd : 4 ∣ n.totient := by
        rw [htp]
        exact dvd_mul_of_dvd_right hpd _
      omega
    rw [hnp] at hsf
    rw [htp, hnp] at heq
    by_cases ha1 : a = 1
    · subst a
      simp only [pow_one, Nat.sub_self, pow_zero, one_mul] at heq hsf
      have hp2 : 2 ≤ p := hp.two_le
      rw [show p - 1 + 2 = p + 1 by omega] at heq
      exact h₁ p hp hp4 hsf heq
    · exact h₂ p a hp hp4 (by omega) hsf heq

end OMA.R_oeis_a376337_R1_H2_R2_H1_R1_H1_R1
