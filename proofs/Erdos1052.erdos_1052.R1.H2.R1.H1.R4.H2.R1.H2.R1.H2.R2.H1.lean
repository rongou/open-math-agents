import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R4_H2_R1_H2_R1_H2_R2
import Mathlib

open scoped BigOperators

private theorem two_factorization : (2 : ℕ).factorization 2 = 1 := by
  first
  | exact Nat.prime_two.factorization_self
  | simpa [Nat.factorization_prime Nat.prime_two]
  | simpa [Nat.Prime.factorization Nat.prime_two]

private theorem mem_primeFactors_of_factorization_ne_zero {n p : ℕ}
    (h : n.factorization p ≠ 0) : p ∈ n.primeFactors := by
  have hs : p ∈ n.factorization.support := Finsupp.mem_support_iff.mpr h
  first
  | exact hs
  | simpa only [Nat.support_factorization] using hs

private theorem two_factorization_eq_zero {n : ℕ} (h : ¬ 2 ∣ n) :
    n.factorization 2 = 0 := by
  by_contra hn
  exact h ((Nat.mem_primeFactors.mp
    (mem_primeFactors_of_factorization_ne_zero hn)).2.1)

private theorem le_two_factorization_of_pow_dvd {m k : ℕ}
    (hm : m ≠ 0) (hd : 2 ^ k ∣ m) : k ≤ m.factorization 2 := by
  obtain ⟨t, ht⟩ := hd
  have ht0 : t ≠ 0 := by
    intro hz
    apply hm
    rw [ht, hz, mul_zero]
  have hpow : (2 : ℕ) ^ k ≠ 0 := pow_ne_zero _ (by decide)
  have hfk : ((2 : ℕ) ^ k).factorization 2 = k := by
    simp [Nat.factorization_pow, Finsupp.smul_apply, nsmul_eq_mul, two_factorization]
  rw [ht, Nat.factorization_mul hpow ht0]
  change k ≤ ((2 : ℕ) ^ k).factorization 2 + t.factorization 2
  rw [hfk]
  omega

private theorem factorization_prod_at_two (s : Finset ℕ) (f : ℕ → ℕ)
    (hf : ∀ p ∈ s, 0 < f p) :
    (∏ p ∈ s, f p).factorization 2 = ∑ p ∈ s, (f p).factorization 2 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    have hs : ∀ q ∈ s, 0 < f q := fun q hq =>
      hf q (Finset.mem_insert_of_mem hq)
    have hfp : f p ≠ 0 := ne_of_gt (hf p (by simp))
    have hprod : (∏ q ∈ s, f q) ≠ 0 :=
      ne_of_gt (Finset.prod_pos hs)
    rw [Finset.prod_insert hp, Finset.sum_insert hp,
      Nat.factorization_mul hfp hprod]
    change (f p).factorization 2 + (∏ q ∈ s, f q).factorization 2 =
      (f p).factorization 2 + ∑ q ∈ s, (f q).factorization 2
    rw [ih hs]

private theorem pow_mod_eq_one {b m : ℕ} (hm : 1 < m) (hb : b % m = 1)
    (k : ℕ) : b ^ k % m = 1 := by
  have h1 : 1 % m = 1 := Nat.mod_eq_of_lt hm
  induction k with
  | zero => simpa only [pow_zero] using h1
  | succ k ih => rw [pow_succ, Nat.mul_mod, ih, hb, one_mul, h1]

private theorem two_dvd_one_add_prime_pow {p : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (k : ℕ) : 2 ∣ 1 + p ^ k := by
  have hn : ¬ 2 ∣ p := by
    intro hd
    have h := (Nat.dvd_prime hp).mp hd
    omega
  have hz : p % 2 ≠ 0 := fun h => hn (Nat.dvd_of_mod_eq_zero h)
  have hlt : p % 2 < 2 := Nat.mod_lt _ (by decide)
  have hm : p % 2 = 1 := by omega
  have hk := pow_mod_eq_one (by decide : 1 < 2) hm k
  apply Nat.dvd_of_mod_eq_zero
  rw [Nat.add_mod, hk] <;> norm_num

private theorem four_dvd_one_add_odd_pow {p k : ℕ}
    (hp : p % 4 = 3) (hk : Odd k) : 4 ∣ 1 + p ^ k := by
  obtain ⟨j, hj⟩ := hk
  have hkj : k = 2 * j + 1 := by omega
  have hs : p ^ 2 % 4 = 1 := by
    rw [pow_succ, pow_one, Nat.mul_mod, hp] <;> norm_num
  have ht := pow_mod_eq_one (by decide : 1 < 4) hs j
  have hu : p ^ k % 4 = 3 := by
    rw [hkj, pow_succ, pow_mul, Nat.mul_mod, ht, hp] <;> norm_num
  apply Nat.dvd_of_mod_eq_zero
  rw [Nat.add_mod, hu] <;> norm_num

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R4_H2_R1_H2_R1_H2_R2.H1 := by
  classical
  intro n hn ha
  have hn0 : n ≠ 0 := ne_of_gt hn.2
  have hpad : n.factorization 2 = padicValNat 2 n := by
    first
    | exact Nat.factorization_def n Nat.prime_two
    | exact Nat.factorization_def Nat.prime_two
  have ha0 : n.factorization 2 ≠ 0 := by omega
  have hmem : 2 ∈ n.primeFactors :=
    mem_primeFactors_of_factorization_ne_zero ha0
  let s := n.primeFactors.erase 2
  let f : ℕ → ℕ := fun p => 1 + p ^ n.factorization p
  have hf (p : ℕ) : 0 < f p := by
    dsimp [f]
    omega
  have hnotmem : 2 ∉ s := by simp [s]
  have hins : insert 2 s = n.primeFactors := Finset.insert_erase hmem
  have hprod : f 2 * (∏ p ∈ s, f p) = 2 * n := by
    have h := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
    change (∏ p ∈ n.primeFactors, f p) = 2 * n at h
    rw [← hins, Finset.prod_insert hnotmem] at h
    exact h
  have hpow_dvd : 2 ∣ (2 : ℕ) ^ n.factorization 2 := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero ha0
    rw [hk, pow_succ]
    exact ⟨2 ^ k, Nat.mul_comm _ _⟩
  have hf2 : (f 2).factorization 2 = 0 := by
    apply two_factorization_eq_zero
    intro hd
    have hz := Nat.mod_eq_zero_of_dvd hd
    change (1 + (2 : ℕ) ^ n.factorization 2) % 2 = 0 at hz
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hpow_dvd] at hz
    norm_num at hz
  have hprod0 : (∏ p ∈ s, f p) ≠ 0 :=
    ne_of_gt (Finset.prod_pos (fun p _ => hf p))
  have hsum : (∑ p ∈ s, (f p).factorization 2) = n.factorization 2 + 1 := by
    have h := congrArg (fun m : ℕ => m.factorization 2) hprod
    change (f 2 * (∏ p ∈ s, f p)).factorization 2 = (2 * n).factorization 2 at h
    rw [Nat.factorization_mul (ne_of_gt (hf 2)) hprod0,
      Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hn0] at h
    simp only [Finsupp.add_apply, hf2, two_factorization, zero_add] at h
    rw [factorization_prod_at_two s f (fun p _ => hf p)] at h
    omega
  refine ⟨hpad, hsum, ?_⟩
  let P : ℕ → Prop := fun p => p % 4 = 3 ∧ Odd (n.factorization p)
  change s.card + (s.filter P).card ≤ n.factorization 2 + 1
  have hpoint (p : ℕ) (hp : p ∈ s) :
      1 + (if P p then 1 else 0) ≤ (f p).factorization 2 := by
    have hp' : p ≠ 2 ∧ p ∈ n.primeFactors := Finset.mem_erase.mp hp
    have hprime : p.Prime := (Nat.mem_primeFactors.mp hp'.2).1
    by_cases hP : P p
    · have hd : (2 : ℕ) ^ 2 ∣ f p := by
        change 4 ∣ 1 + p ^ n.factorization p
        exact four_dvd_one_add_odd_pow hP.1 hP.2
      simpa [hP] using le_two_factorization_of_pow_dvd (ne_of_gt (hf p)) hd
    · have hd : (2 : ℕ) ^ 1 ∣ f p := by
        change 2 ∣ 1 + p ^ n.factorization p
        exact two_dvd_one_add_prime_pow hprime hp'.1 _
      simpa [hP] using le_two_factorization_of_pow_dvd (ne_of_gt (hf p)) hd
  have hindicator : (∑ p ∈ s, (if P p then 1 else 0 : ℕ)) = (s.filter P).card := by
    calc
      _ = ∑ p ∈ s.filter P, (1 : ℕ) := by rw [Finset.sum_filter]
      _ = _ := by simp
  have hcount :
      (∑ p ∈ s, (1 + if P p then 1 else 0 : ℕ)) = s.card + (s.filter P).card := by
    rw [Finset.sum_add_distrib, hindicator] <;> simp
  rw [← hcount, ← hsum]
  exact Finset.sum_le_sum hpoint
