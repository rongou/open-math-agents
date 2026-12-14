import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R1_H2_R3
import Mathlib

/-! Unitary perfect numbers are even, and the seed odd part is divisible by `2 ^ a + 1`. -/

namespace UP1052

/-- Unitary divisors of `n`. -/
def U (n : ℕ) : Finset ℕ := n.divisors.filter (fun d => d.Coprime (n / d))

/-- Sum of unitary divisors of `n`. -/
def S (n : ℕ) : ℕ := ∑ d ∈ U n, d

theorem mem_U {n d : ℕ} : d ∈ U n ↔ n ≠ 0 ∧ ∃ k, n = d * k ∧ d.Coprime k := by
  unfold U
  rw [Finset.mem_filter, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨hd, hn⟩, hc⟩
    exact ⟨hn, n / d, (Nat.mul_div_cancel' hd).symm, hc⟩
  · rintro ⟨hn, k, rfl, hc⟩
    have hd : d ≠ 0 := by rintro rfl; simp at hn
    refine ⟨⟨Dvd.intro k rfl, hn⟩, ?_⟩
    rwa [Nat.mul_div_cancel_left k (Nat.pos_of_ne_zero hd)]

theorem U_split {p e m : ℕ} (hp : p.Prime) (hm : m ≠ 0) (hpm : ¬ p ∣ m) :
    U (p ^ e * m) = U m ∪ (U m).image (fun d => p ^ e * d) := by
  have hpe : p ^ e ≠ 0 := pow_ne_zero _ hp.ne_zero
  ext d
  rw [Finset.mem_union, Finset.mem_image, mem_U]
  constructor
  · rintro ⟨hn, k, hk, hc⟩
    by_cases hpd : p ∣ d
    · right
      have hpk : ¬ p ∣ k := fun h => hp.one_lt.ne' (Nat.eq_one_of_dvd_coprimes hc hpd h)
      have hcop : (p ^ e).Coprime k :=
        Nat.Coprime.pow_left e ((Nat.Prime.coprime_iff_not_dvd hp).2 hpk)
      have hdvd : p ^ e ∣ d := hcop.dvd_of_dvd_mul_right (Dvd.intro m hk)
      obtain ⟨d', rfl⟩ := hdvd
      refine ⟨d', mem_U.2 ⟨hm, k, ?_, ?_⟩, rfl⟩
      · have h1 : p ^ e * m = p ^ e * (d' * k) := by rw [hk, mul_assoc]
        exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hpe) h1
      · exact Nat.Coprime.coprime_mul_left hc
    · left
      have hcop : d.Coprime (p ^ e) :=
        Nat.Coprime.pow_right e ((Nat.Prime.coprime_iff_not_dvd hp).2 hpd).symm
      have hdm : d ∣ m := hcop.dvd_of_dvd_mul_left (Dvd.intro k hk.symm)
      obtain ⟨k', rfl⟩ := hdm
      refine mem_U.2 ⟨hm, k', rfl, ?_⟩
      have hd0 : d ≠ 0 := by rintro rfl; simp at hm
      have h1 : d * k = d * (p ^ e * k') := by rw [← hk]; ring
      have hk' : k = p ^ e * k' := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hd0) h1
      rw [hk'] at hc
      exact Nat.Coprime.coprime_mul_left_right hc
  · rintro (h | ⟨d', h, rfl⟩)
    · obtain ⟨_, k, rfl, hc⟩ := mem_U.1 h
      refine ⟨mul_ne_zero hpe hm, p ^ e * k, by ring, ?_⟩
      have hpd : ¬ p ∣ d := fun h => hpm (Dvd.dvd.mul_right h k)
      exact Nat.Coprime.mul_right
        (Nat.Coprime.pow_right e ((Nat.Prime.coprime_iff_not_dvd hp).2 hpd).symm) hc
    · obtain ⟨_, k, rfl, hc⟩ := mem_U.1 h
      refine ⟨mul_ne_zero hpe hm, k, by ring, ?_⟩
      have hpk : ¬ p ∣ k := fun h => hpm (Dvd.dvd.mul_left h d')
      exact Nat.Coprime.mul_left
        (Nat.Coprime.pow_left e ((Nat.Prime.coprime_iff_not_dvd hp).2 hpk)) hc

theorem S_split {p e m : ℕ} (hp : p.Prime) (he : 1 ≤ e) (hm : m ≠ 0) (hpm : ¬ p ∣ m) :
    S (p ^ e * m) = (1 + p ^ e) * S m := by
  have hpe : p ^ e ≠ 0 := pow_ne_zero _ hp.ne_zero
  have hinj : Set.InjOn (fun d => p ^ e * d) (U m : Set ℕ) := by
    intro a _ b _ h
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hpe) h
  have hdisj : Disjoint (U m) ((U m).image (fun d => p ^ e * d)) := by
    rw [Finset.disjoint_left]
    intro d hd hd'
    obtain ⟨d', _, rfl⟩ := Finset.mem_image.1 hd'
    obtain ⟨_, k, rfl, _⟩ := mem_U.1 hd
    exact hpm (Dvd.dvd.mul_right (Dvd.dvd.mul_right (dvd_pow_self p (by omega)) d') k)
  unfold S
  rw [U_split hp hm hpm, Finset.sum_union hdisj, Finset.sum_image hinj, ← Finset.mul_sum]
  ring

theorem S_one : S 1 = 1 := by
  rw [S, U, Nat.divisors_one, Finset.filter_singleton]
  simp

theorem S_of_perfect {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) : S n = 2 * n := by
  obtain ⟨hs, hn⟩ := h
  have hmem : n ∈ U n := mem_U.2 ⟨hn.ne', 1, (mul_one n).symm, Nat.coprime_one_right n⟩
  have heq : Erdos1052.properUnitaryDivisors n = (U n).erase n := by
    ext d
    simp only [Erdos1052.properUnitaryDivisors, U, Finset.mem_filter, Finset.mem_Ico,
      Finset.mem_erase, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨_, h2⟩, h3, h4⟩
      exact ⟨h2.ne, ⟨h3, hn.ne'⟩, h4⟩
    · rintro ⟨h1, ⟨h3, _⟩, h4⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos h3 hn, lt_of_le_of_ne (Nat.le_of_dvd hn h3) h1⟩, h3, h4⟩
  unfold S
  rw [← Finset.sum_erase_add _ _ hmem, ← heq, hs]
  ring

theorem exists_split {m : ℕ} (hm : 1 < m) :
    ∃ p e m', p.Prime ∧ 1 ≤ e ∧ m' ≠ 0 ∧ ¬ p ∣ m' ∧ m = p ^ e * m' := by
  have hm0 : m ≠ 0 := by omega
  obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
  exact ⟨p, m.factorization p, m / p ^ m.factorization p, hp,
    (hp.dvd_iff_one_le_factorization hm0).1 hpm, (Nat.ordCompl_pos p hm0).ne',
    Nat.not_dvd_ordCompl hp hm0, (Nat.ordProj_mul_ordCompl_eq_self m p).symm⟩

theorem S_even {m : ℕ} (hm : 1 < m) (hodd : ¬ 2 ∣ m) : 2 ∣ S m := by
  obtain ⟨p, e, m', hp, he, hm', hpm', rfl⟩ := exists_split hm
  rw [S_split hp he hm' hpm']
  have hp2 : ¬ 2 ∣ p ^ e := fun h => hodd (Dvd.dvd.mul_right h m')
  have h2 : 2 ∣ 1 + p ^ e := by omega
  exact Dvd.dvd.mul_right h2 _

theorem main_statement : ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    1 ≤ n.factorization 2 ∧ 2 ^ n.factorization 2 + 1 ∣ n / 2 ^ n.factorization 2 := by
  intro n hn
  have hS := S_of_perfect hn
  have hn0 : n ≠ 0 := hn.2.ne'
  have hn1 : n ≠ 1 := by
    rintro rfl
    rw [S_one] at hS
    omega
  have ha : 1 ≤ n.factorization 2 := by
    by_contra hcon
    have hodd : ¬ 2 ∣ n :=
      fun h => hcon ((Nat.prime_two.dvd_iff_one_le_factorization hn0).1 h)
    obtain ⟨p, e, m', hp, he, hm', hpm', rfl⟩ := exists_split (by omega : 1 < n)
    rw [S_split hp he hm' hpm'] at hS
    have hp2 : ¬ 2 ∣ p ^ e := fun h => hodd (Dvd.dvd.mul_right h m')
    have hm2 : ¬ 2 ∣ m' := fun h => hodd (Dvd.dvd.mul_left h _)
    by_cases h1 : m' = 1
    · subst h1
      rw [S_one] at hS
      have h3 : 1 < p ^ e := Nat.one_lt_pow (by omega) hp.one_lt
      omega
    · obtain ⟨t, ht⟩ := S_even (by omega : 1 < m') hm2
      obtain ⟨s, hs⟩ : 2 ∣ 1 + p ^ e := by omega
      rw [ht, hs] at hS
      exact hodd ⟨s * t, by nlinarith⟩
  refine ⟨ha, ?_⟩
  have hm0 : n / 2 ^ n.factorization 2 ≠ 0 := (Nat.ordCompl_pos 2 hn0).ne'
  have hm2 : ¬ 2 ∣ n / 2 ^ n.factorization 2 := Nat.not_dvd_ordCompl Nat.prime_two hn0
  have hsplit : 2 ^ n.factorization 2 * (n / 2 ^ n.factorization 2) = n :=
    Nat.ordProj_mul_ordCompl_eq_self n 2
  have hS' : S (2 ^ n.factorization 2 * (n / 2 ^ n.factorization 2)) = 2 * n := by
    rw [hsplit]
    exact hS
  rw [S_split Nat.prime_two ha hm0 hm2] at hS'
  have hd1 : 2 ^ n.factorization 2 + 1 ∣
      2 ^ (n.factorization 2 + 1) * (n / 2 ^ n.factorization 2) := by
    refine ⟨S (n / 2 ^ n.factorization 2), ?_⟩
    rw [show 2 ^ (n.factorization 2 + 1) * (n / 2 ^ n.factorization 2)
      = 2 * (2 ^ n.factorization 2 * (n / 2 ^ n.factorization 2)) by ring, hsplit, ← hS']
    ring
  have hodd : Odd (2 ^ n.factorization 2 + 1) :=
    Even.add_one ((Nat.even_pow).2 ⟨even_two, by omega⟩)
  have hc : (2 ^ n.factorization 2 + 1).Coprime (2 ^ (n.factorization 2 + 1)) :=
    Nat.Coprime.pow_right _ (Nat.coprime_two_right.2 hodd)
  exact hc.dvd_of_dvd_mul_left hd1

end UP1052

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R1_H2_R3.H3 := UP1052.main_statement
