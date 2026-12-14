import OMAReductions.R_mo_80550_R1_H1_R1
import Mathlib

open Finset

namespace OMA.Mo80550

private def q0 (w z : ℕ) : ℕ := ∏ j ∈ range w, (z + j + 1)

private theorem q1 (w z : ℕ) :
    q0 w z = w.factorial * (z + w).choose w := by
  rw [← Nat.ascFactorial_eq_factorial_mul_choose, Nat.ascFactorial_eq_prod_range]
  simp only [q0, Nat.add_right_comm z]

private theorem q2 (w z : ℕ) : 0 < q0 w z := by
  exact Finset.prod_pos (fun _ _ => by omega)

private theorem q3 {w : ℕ} (hw : 100 < w) : w ^ 2 ≤ 2 ^ (w / 2) := by
  have hgrow (n : ℕ) (hn : 50 ≤ n) : (2 * n + 1) ^ 2 ≤ 2 ^ n := by
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ n hn ih =>
      rw [pow_succ 2 n]
      refine le_trans ?_ (Nat.mul_le_mul_right 2 ih)
      nlinarith [Nat.mul_le_mul_left n (show 2 ≤ n by omega)]
  exact (Nat.pow_le_pow_left (show w ≤ 2 * (w / 2) + 1 by omega) 2).trans
    (hgrow (w / 2) (by omega))

private theorem q4 (a b w p : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) :
    (a * b ^ w).factorization p = a.factorization p + w * b.factorization p := by
  rw [Nat.factorization_mul ha (pow_ne_zero _ hb), Nat.factorization_pow,
    Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]

/-- A prime at least as large as the width divides at most one factor. -/
private theorem q5 {w s r p : ℕ} (hp : w ≤ p) (hr : r < w)
    (hd : p ∣ s + r + 1) : (q0 w s).factorization p = (s + r + 1).factorization p := by
  unfold q0
  rw [Nat.factorization_prod (fun j _ => show s + j + 1 ≠ 0 by omega),
    Finsupp.finsetSum_apply]
  apply Finset.sum_eq_single r
  · intro j hj hjr
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hdj
    have hmod := (Nat.modEq_zero_iff_dvd.mpr hdj).trans
      (Nat.modEq_zero_iff_dvd.mpr hd).symm
    have hmod' : j ≡ r [MOD p] :=
      (hmod.add_right_cancel' 1).add_left_cancel' s
    have hjp := (mem_range.mp hj).trans_le hp
    exact hjr (by simpa [Nat.ModEq, Nat.mod_eq_of_lt hjp, Nat.mod_eq_of_lt (hr.trans_le hp)]
      using hmod')
  · exact fun h => (h (mem_range.mpr hr)).elim

/-- Sending a prime to half its predecessor is injective, including at the prime two. -/
private theorem q6 {w k : ℕ}
    (h : ∀ p ∈ k.primeFactors, p < w) : k.primeFactors.card ≤ w / 2 := by
  rw [← card_range (w / 2)]
  apply Finset.card_le_card_of_injOn (fun p : ℕ => (p - 1) / 2)
  · intro p hp
    have hpw := h p hp
    have hp₂ := (Nat.prime_of_mem_primeFactors hp).two_le
    change (p - 1) / 2 ∈ range (w / 2)
    exact mem_range.mpr (by omega)
  · have shape (p : ℕ) (hp : p ∈ k.primeFactors) : p = 2 ∨ p % 2 = 1 := by
      by_cases htwo : p = 2
      · exact Or.inl htwo
      · obtain ⟨a, ha⟩ := (Nat.prime_of_mem_primeFactors hp).odd_of_ne_two htwo
        exact Or.inr (by omega)
    intro p hp q hq he
    have hp' := (Nat.prime_of_mem_primeFactors hp).two_le
    have hq' := (Nat.prime_of_mem_primeFactors hq).two_le
    have hs := shape p hp
    have hs' := shape q hq
    dsimp only at he
    omega

/-- The bound on the left endpoint suffices to rule out equality. -/
private theorem q7 (w i r t s : ℕ) (hw : 100 < w) (hwidth : i + 1 + r = w)
    (hir : i < r) (ht : (r - i) * t + w < (i + 1) ^ 2) :
    q0 w t * (s + r + 1) ^ w ≠ q0 w s * (t + i + 1) ^ w := by
  intro heq
  let x := t + i + 1
  let y := s + r + 1
  have hx : 0 < x := by dsimp [x]; omega
  have hy : 0 < y := by dsimp [y]; omega
  have hsmall : t + w < 2 ^ (w / 2) := by
    have hmul := Nat.mul_le_mul_right t (show 1 ≤ r - i by omega)
    rw [one_mul] at hmul
    exact (show t + w < (i + 1) ^ 2 by omega).trans_le
      ((Nat.pow_le_pow_left (show i + 1 ≤ w by omega) 2).trans (q3 hw))
  have hsmall_prime (p : ℕ) (hp : p.Prime) : t + w < p ^ (w / 2) :=
    hsmall.trans_le (Nat.pow_le_pow_left hp.two_le _)
  have hchoose (z : ℕ) : 0 < (z + w).choose w := Nat.choose_pos (by omega)
  change q0 w t * y ^ w = q0 w s * x ^ w at heq
  have hbinom : (t + w).choose w * y ^ w = (s + w).choose w * x ^ w := by
    apply Nat.mul_left_cancel (Nat.factorial_pos w)
    simpa only [q1, Nat.mul_assoc] using heq
  -- The left binomial coefficient cannot supply a full width of any prime.
  have hdiv : x ∣ y := by
    apply (Nat.factorization_le_iff_dvd hx.ne' hy.ne').mp
    intro p
    by_cases hp : p.Prime
    · have hval := congrArg (fun n : ℕ => n.factorization p) hbinom
      simp only [q4 _ _ _ _ (hchoose t).ne' hy.ne',
        q4 _ _ _ _ (hchoose s).ne' hx.ne'] at hval
      by_contra! h
      have hmul := Nat.mul_le_mul_left w (show y.factorization p + 1 ≤ x.factorization p by omega)
      rw [Nat.mul_add, Nat.mul_one] at hmul
      have hv : w ≤ ((t + w).choose w).factorization p := by omega
      have hv' : w / 2 ≤ ((t + w).choose w).factorization p := by omega
      have hpow : p ^ (w / 2) ≤ t + w :=
        (Nat.pow_le_pow_right hp.pos hv').trans
          (Nat.pow_factorization_choose_le (by omega))
      exact (not_le_of_gt (hsmall_prime p hp)) hpow
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  obtain ⟨k, hyk⟩ := hdiv
  have hk : 0 < k := by
    by_contra! h
    simp [show k = 0 by omega] at hyk
  have hprod : q0 w s = q0 w t * k ^ w := by
    apply Nat.mul_right_cancel (Nat.pow_pos hx : 0 < x ^ w)
    simpa only [hyk, mul_pow, Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc] using heq.symm
  have hbinom_quotient : (s + w).choose w = (t + w).choose w * k ^ w := by
    apply Nat.mul_left_cancel (Nat.factorial_pos w)
    simpa only [q1, Nat.mul_assoc] using hprod
  -- A large prime of k would contribute more through k^w than through the single factor y.
  have hprimes (p : ℕ) (hp : p ∈ k.primeFactors) : p < w := by
    by_contra! hpw
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hpk := Nat.dvd_of_mem_primeFactors hp
    have hpy : p ∣ y := hyk ▸ Nat.dvd_mul_left_of_dvd hpk x
    have hval := congrArg (fun n : ℕ => n.factorization p) hprod
    simp only [q5 hpw (show r < w by omega) hpy,
      q4 _ _ _ _ (q2 w t).ne' hk.ne'] at hval
    change y.factorization p = _ at hval
    rw [hyk, Nat.factorization_mul hx.ne' hk.ne', Finsupp.add_apply] at hval
    have hkp := hprime.factorization_pos_of_dvd hk.ne' hpk
    have hm := Nat.mul_le_mul_right (k.factorization p) (show w / 2 + 1 ≤ w by omega)
    rw [Nat.add_mul, one_mul] at hm
    have hm' := Nat.mul_le_mul_left (w / 2) (show 1 ≤ k.factorization p from hkp)
    rw [Nat.mul_one] at hm'
    have hv : w / 2 ≤ x.factorization p := by omega
    have hpow := (Nat.pow_le_pow_right hprime.pos hv).trans
      (Nat.le_of_dvd hx (Nat.ordProj_dvd x p))
    have hxt : x ≤ t + w := by dsimp [x]; omega
    exact (not_le_of_gt (hsmall_prime p hprime)) (hpow.trans hxt)
  have hkone : k ≠ 1 := by
    intro h
    have hst : s < t := by
      simp only [h, mul_one, x, y] at hyk
      omega
    have hlt : q0 w s < q0 w t :=
      Finset.prod_lt_prod_of_nonempty (fun _ _ => by omega) (fun _ _ => by omega)
        ⟨0, mem_range.mpr (by omega)⟩
    exact hlt.ne (by simpa [h] using hprod)
  -- Take the largest prime-power factor of the quotient.
  obtain ⟨p, hp, hpmax⟩ := Finset.exists_max_image k.primeFactors
    (fun p => p ^ k.factorization p) (Nat.nonempty_primeFactors.mpr (by omega))
  let q := p ^ k.factorization p
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hq : 2 ≤ q := calc
    2 ≤ p := hprime.two_le
    _ = p ^ 1 := (pow_one p).symm
    _ ≤ q := Nat.pow_le_pow_right hprime.pos
      (hprime.factorization_pos_of_dvd hk.ne' (Nat.dvd_of_mem_primeFactors hp))
  have hk_le : k ≤ q ^ (w / 2) := calc
    k = ∏ a ∈ k.primeFactors, a ^ k.factorization a :=
      Nat.prod_primeFactors_pow_factorization hk.ne'
    _ ≤ ∏ _a ∈ k.primeFactors, q := Finset.prod_le_prod (fun _ _ => Nat.zero_le _) hpmax
    _ = q ^ k.primeFactors.card := by simp
    _ ≤ q ^ (w / 2) := Nat.pow_le_pow_right (by omega) (q6 hprimes)
  have hqpow : q ^ w ≤ s + w := by
    have hval := congrArg (fun n : ℕ => n.factorization p) hbinom_quotient
    rw [q4 _ _ _ _ (hchoose t).ne' hk.ne'] at hval
    change (p ^ k.factorization p) ^ w ≤ s + w
    rw [← pow_mul, Nat.mul_comm (k.factorization p) w]
    have hv : w * k.factorization p ≤ ((s + w).choose w).factorization p := by omega
    exact (Nat.pow_le_pow_right hprime.pos hv).trans
      (Nat.pow_factorization_choose_le (by omega))
  have hsw : s + w = x * k + i := by
    change s + r + 1 = x * k at hyk
    omega
  have hxt : x + i ≤ t + w := by dsimp [x]; omega
  have hqhalf : x + i < q ^ (w / 2) :=
    (hxt.trans_lt hsmall).trans_le (Nat.pow_le_pow_left hq _)
  have hbad : s + w < q ^ w := calc
    s + w = x * k + i := hsw
    _ ≤ (x + i) * k := by
      rw [Nat.add_mul x i k]
      exact Nat.add_le_add_left (by simpa using Nat.mul_le_mul_left i hk) _
    _ < q ^ (w / 2) * k := Nat.mul_lt_mul_of_pos_right hqhalf hk
    _ ≤ q ^ (w / 2) * q ^ (w / 2) := Nat.mul_le_mul_left _ hk_le
    _ ≤ q ^ w := by rw [← pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega)
  exact (not_lt_of_ge hqpow) hbad

end OMA.Mo80550

theorem OMA.solution : OMA.R_mo_80550_R1_H1_R1.H2 := by
  unfold OMA.R_mo_80550_R1_H1_R1.H2
  intro w hw i r t s hwidth _ hir
  dsimp only
  intro _ ht _
  exact OMA.Mo80550.q7 w i r t s hw hwidth hir ht
