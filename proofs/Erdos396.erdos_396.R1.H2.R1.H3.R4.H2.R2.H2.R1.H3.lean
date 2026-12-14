import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R4_H2_R2_H2_R1

-- Step Erdos396.erdos_396.R1.H2.R1.H3.R4.H2.R2.H2.R1.H3: hypothesis H3 of reduction Erdos396.erdos_396.R1.H2.R1.H3.R4.H2.R2.H2.R1
-- H3 := the local divisibility forces at least a carries when adding n + n in base p.
-- Proof: write n = p^a m + i with i < p. If p^a <= 2i then a = 1 and the units digit i gives a carry at j = 1.
-- Otherwise (2m)! = C(2m,m) m!^2 turns the hypothesis into p^a | p^e C(2m,m), e = 2i/p, so
-- a <= e + #carries(m + m) (Kummer, Nat.factorization_choose'); each carry of m at r is a carry of n at a + r,
-- and e = 1 means 2i >= p, a carry of n at j = 1.

open Finset

namespace OMA.ST0E396d

lemma mod_shift (n i p a m r : ℕ) (hp : 0 < p) (hip : i < p) (ha : 1 ≤ a) (hn : n = p ^ a * m + i) :
    n % p ^ (r + a) = p ^ a * (m % p ^ r) + i := by
  have hpr : 0 < p ^ r := pow_pos hp r
  have hpa : p ≤ p ^ a := Nat.le_self_pow (by omega) p
  have e1 : p ^ (r + a) = p ^ a * p ^ r := by rw [pow_add, mul_comm]
  have e2 : n = (p ^ a * (m % p ^ r) + i) + (p ^ a * p ^ r) * (m / p ^ r) := by
    have := Nat.div_add_mod m (p ^ r)
    rw [hn]
    calc p ^ a * m + i = p ^ a * (p ^ r * (m / p ^ r) + m % p ^ r) + i := by rw [this]
      _ = _ := by ring
  rw [e1, e2, Nat.add_mul_mod_self_left]
  apply Nat.mod_eq_of_lt
  have h1 : m % p ^ r + 1 ≤ p ^ r := Nat.mod_lt m hpr
  have h2 : p ^ a * (m % p ^ r + 1) ≤ p ^ a * p ^ r := Nat.mul_le_mul_left _ h1
  have h3 : p ^ a * (m % p ^ r + 1) = p ^ a * (m % p ^ r) + p ^ a := by ring
  omega

lemma carries_shift (n i p a m e : ℕ) (hp : p.Prime) (hip : i < p) (ha : 1 ≤ a)
    (hn : n = p ^ a * m + i) (he1 : e ≤ 1) (he : e = 1 → p ≤ 2 * i) :
    e + ((Ico 1 (Nat.log p (m + m) + 1)).filter (fun r => p ^ r ≤ m % p ^ r + m % p ^ r)).card ≤
      ((Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card := by
  set R := (Ico 1 (Nat.log p (m + m) + 1)).filter (fun r => p ^ r ≤ m % p ^ r + m % p ^ r) with hR
  set J := (Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j)) with hJ
  have hp0 : 0 < p := hp.pos
  have hsub : R.image (fun r => r + a) ⊆ J := by
    intro j hj
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hj
    have hr' := Finset.mem_filter.mp hr
    have hr1 := (Finset.mem_Ico.mp hr'.1).1
    have hmod := mod_shift n i p a m r hp0 hip ha hn
    have hkey : p ^ (r + a) ≤ 2 * (n % p ^ (r + a)) := by
      rw [hmod]
      have e1 : p ^ (r + a) = p ^ a * p ^ r := by rw [pow_add, mul_comm]
      rw [e1]
      calc p ^ a * p ^ r ≤ p ^ a * (m % p ^ r + m % p ^ r) := Nat.mul_le_mul_left _ hr'.2
        _ = 2 * (p ^ a * (m % p ^ r)) := by ring
        _ ≤ 2 * (p ^ a * (m % p ^ r) + i) := by omega
    have hle2n : p ^ (r + a) ≤ 2 * n := by
      have := Nat.mod_le n (p ^ (r + a))
      omega
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, ?_⟩, hkey⟩
    exact Nat.le_log_of_pow_le hp.one_lt hle2n
  have hinj : (R.image (fun r => r + a)).card = R.card :=
    Finset.card_image_of_injective _ (fun x y h => by simpa using h)
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp he1 with h0 | h1
  · rw [h0, zero_add, ← hinj]
    exact Finset.card_le_card hsub
  · have h2i := he h1
    have hnp : n % p = i := by
      have e3 : p ^ a = p * p ^ (a - 1) := by
        rw [← pow_succ']; congr 1; omega
      rw [hn, e3, mul_assoc, Nat.mul_add_mod]
      exact Nat.mod_eq_of_lt hip
    have hone : 1 ∈ J := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_refl 1, ?_⟩, ?_⟩
      · apply Nat.le_log_of_pow_le hp.one_lt
        have : i ≤ n := by rw [hn]; omega
        rw [pow_one]; omega
      · rw [pow_one, hnp]; exact h2i
    have hnot : 1 ∉ R.image (fun r => r + a) := by
      intro hm
      obtain ⟨r, hr, hr1⟩ := Finset.mem_image.mp hm
      have := (Finset.mem_Ico.mp (Finset.mem_filter.mp hr).1).1
      omega
    have hsub2 : insert 1 (R.image (fun r => r + a)) ⊆ J := Finset.insert_subset hone hsub
    have := Finset.card_le_card hsub2
    rw [Finset.card_insert_of_notMem hnot, hinj] at this
    omega

end OMA.ST0E396d

open OMA.ST0E396d in
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R4_H2_R2_H2_R1.H3 := by
  intro n i p hin hip hp hdvd a q m hdiv
  have hni : 0 < n - i := by omega
  have ha1 : 1 ≤ a := hp.factorization_pos_of_dvd hni.ne' hdvd
  have hqm : q * m = n - i := Nat.ordProj_mul_ordCompl_eq_self (n - i) p
  have hq : q = p ^ a := rfl
  have hn : n = p ^ a * m + i := by rw [← hq]; omega
  have hpa : p ≤ p ^ a := Nat.le_self_pow (by omega) p
  have hp2 := hp.two_le
  by_cases hε : q ≤ 2 * i
  · -- then a = 1 and the units digit carries
    have ha : a = 1 := by
      by_contra hne
      have h2 : p ^ 2 ≤ p ^ a := Nat.pow_le_pow_right hp.pos (by omega)
      have : p * p ≤ 2 * i := by nlinarith
      nlinarith
    have := carries_shift n i p a m 1 hp hip ha1 hn le_rfl (fun _ => by omega)
    rw [ha]
    exact le_trans (Nat.le_add_right 1 _) this
  · push_neg at hε
    have hε0 : 2 * i / q = 0 := Nat.div_eq_of_lt hε
    rw [hε0, add_zero, show 2 * m = m + m from two_mul m] at hdiv
    have hfact := Nat.add_choose_mul_factorial_mul_factorial m m
    have hpos : 0 < m.factorial ^ 2 := pow_pos (Nat.factorial_pos m) 2
    have hdiv2 : p ^ a ∣ p ^ (2 * i / p) * (m + m).choose m := by
      have e : p ^ (2 * i / p) * (m + m).factorial
          = (p ^ (2 * i / p) * (m + m).choose m) * m.factorial ^ 2 := by
        rw [← hfact]; ring
      rw [e] at hdiv
      exact Nat.dvd_of_mul_dvd_mul_right hpos hdiv
    have hC : 0 < (m + m).choose m := Nat.choose_pos (Nat.le_add_left m m)
    have hne : p ^ (2 * i / p) * (m + m).choose m ≠ 0 := by positivity
    have hle := (hp.pow_dvd_iff_le_factorization hne).mp hdiv2
    rw [Nat.factorization_mul (by positivity) hC.ne', Nat.factorization_pow] at hle
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, hp.factorization_self,
      mul_one] at hle
    rw [Nat.factorization_choose' hp (Nat.lt_succ_self _)] at hle
    have he1 : 2 * i / p ≤ 1 := by
      apply Nat.le_of_lt_succ
      rw [Nat.div_lt_iff_lt_mul hp.pos]
      omega
    have he : 2 * i / p = 1 → p ≤ 2 * i := by
      intro h
      by_contra hlt
      push_neg at hlt
      rw [Nat.div_eq_of_lt hlt] at h
      omega
    have := carries_shift n i p a m (2 * i / p) hp hip ha1 hn he1 he
    exact le_trans hle this
