import OMAReductions.R_OeisA69004_conjecture2_variants_without_upper_bound_R1

/-!
Proof of the sieve-count identity for OEIS A69004: primality of `n^2 + s^2` for
coprime opposite-parity inputs is detected exactly by the small-prime sieve.
-/

open Finset

theorem key_iff_69004 (n s : ℕ) (hs : s ∈ Finset.Ico 1 n) :
    (n ^ 2 + s ^ 2).Prime ↔
      n % 2 ≠ s % 2 ∧ n.Coprime s ∧
        ∀ p ∈ Finset.range ((n ^ 2 + s ^ 2).sqrt + 1), p.Prime → p % 4 = 1 →
          ¬p ∣ n ^ 2 + s ^ 2 := by
  rw [Finset.mem_Ico] at hs
  obtain ⟨hs1, hsn⟩ := hs
  have hn2 : 2 ≤ n := by omega
  have e : ∀ x : ℕ, (x ^ 2) % 2 = x % 2 := fun x => by
    rw [Nat.pow_mod]
    rcases (by omega : x % 2 = 0 ∨ x % 2 = 1) with h | h <;> rw [h]
  have hq5 : 5 ≤ n ^ 2 + s ^ 2 := by
    have h1 : 4 ≤ n ^ 2 := by
      rw [pow_two]
      calc 4 = 2 * 2 := rfl
      _ ≤ n * n := Nat.mul_le_mul hn2 hn2
    have h2 : 1 ≤ s ^ 2 := by
      rw [pow_two]
      calc 1 = 1 * 1 := rfl
      _ ≤ s * s := Nat.mul_le_mul hs1 hs1
    omega
  set q := n ^ 2 + s ^ 2 with hq
  have hnq : n < q := by
    rw [hq]
    have h3 : n ≤ n ^ 2 := by
      rw [pow_two]
      calc n = n * 1 := (mul_one n).symm
      _ ≤ n * n := Nat.mul_le_mul_left n (by omega)
    have h2 : 1 ≤ s ^ 2 := by
      rw [pow_two]
      calc 1 = 1 * 1 := rfl
      _ ≤ s * s := Nat.mul_le_mul hs1 hs1
    omega
  constructor
  · intro hp
    refine ⟨?_, ?_, ?_⟩
    · by_contra! hpar
      have hm : q % 2 = 0 := by
        rw [hq, Nat.add_mod, e n, e s, hpar]
        omega
      rcases hp.eq_two_or_odd with h | h <;> omega
    · have hdvd : n.gcd s ∣ q := by
        rw [hq]
        exact Nat.dvd_add
          (dvd_trans (Nat.gcd_dvd_left n s) (dvd_pow_self n (by norm_num)))
          (dvd_trans (Nat.gcd_dvd_right n s) (dvd_pow_self s (by norm_num)))
      rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | h1
      · exact h1
      · exfalso
        have hle : n.gcd s ≤ n :=
          Nat.le_of_dvd (by omega : 0 < n) (Nat.gcd_dvd_left n s)
        omega
    · intro p hpmem hpp _ hdvd
      rw [Finset.mem_range] at hpmem
      rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | h1
      · exact hpp.ne_one h1
      · exfalso
        have hlt := Nat.sqrt_lt_self (by omega : 1 < q)
        omega
  · intro ⟨hpar, hcop, hsieve⟩
    by_contra hnot
    set r := q.minFac with hr
    have hrp : r.Prime := Nat.minFac_prime (by omega)
    have hrdvd : r ∣ q := Nat.minFac_dvd q
    have hrneq : r ≠ q := by
      intro h
      apply hnot
      rw [← h]
      exact hrp
    have hrlt : r < q :=
      lt_of_le_of_ne (Nat.le_of_dvd (by omega : 0 < q) hrdvd) hrneq
    obtain ⟨m, hm⟩ := hrdvd
    have hrdvd : r ∣ q := ⟨m, hm⟩
    have hm2 : 2 ≤ m := by
      rcases (by omega : m = 0 ∨ m = 1 ∨ 2 ≤ m) with h | h | h
      · rw [h, mul_zero] at hm
        omega
      · exfalso
        apply hnot
        rw [hm, h, mul_one]
        exact hrp
      · exact h
    have hmp : m.minFac.Prime := Nat.minFac_prime (by omega)
    have hrge : r ≤ m.minFac :=
      Nat.minFac_le_of_dvd hmp.two_le
        (dvd_trans (Nat.minFac_dvd m) ⟨r, by rw [mul_comm]; exact hm⟩)
    have hpsqrt : r ≤ q.sqrt := by
      apply Nat.le_sqrt.mpr
      have h1 := Nat.mul_le_mul_left r hrge
      have h2 := Nat.mul_le_mul_left r
        (Nat.le_of_dvd (by omega : 0 < m) (Nat.minFac_dvd m))
      omega
    have hpmem : r ∈ Finset.range (q.sqrt + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le hpsqrt)
    have hqodd : q % 2 = 1 := by
      rw [hq, Nat.add_mod, e n, e s]
      rcases (by omega : n % 2 = 0 ∨ n % 2 = 1) with hn0 | hn0 <;>
        rcases (by omega : s % 2 = 0 ∨ s % 2 = 1) with hs0 | hs0 <;> omega
    have hrodd : r % 2 = 1 := by
      rcases (by omega : r % 2 = 0 ∨ r % 2 = 1) with h0 | h1
      · exfalso
        have h2q : 2 ∣ q := dvd_trans (Nat.dvd_of_mod_eq_zero h0) hrdvd
        rw [Nat.dvd_iff_mod_eq_zero] at h2q
        omega
      · exact h1
    haveI : Fact r.Prime := ⟨hrp⟩
    have hsum : (n : ZMod r) ^ 2 + (s : ZMod r) ^ 2 = 0 := by
      rw [← Nat.cast_pow, ← Nat.cast_pow, ← Nat.cast_add, ← hq,
        ZMod.natCast_eq_zero_iff]
      exact hrdvd
    have hndvd : ¬ r ∣ n := by
      intro hdn
      have hn0 : (n : ZMod r) = 0 := by
        rw [ZMod.natCast_eq_zero_iff]
        exact hdn
      have hs0 : (s : ZMod r) = 0 := by
        have h2 : (s : ZMod r) ^ 2 = 0 := by
          rw [hn0] at hsum
          simpa using hsum
        exact (pow_eq_zero_iff (show (2 : ℕ) ≠ 0 by norm_num)).mp h2
      have hds : r ∣ s := by
        rw [← ZMod.natCast_eq_zero_iff]
        exact hs0
      have hdg : r ∣ n.gcd s := Nat.dvd_gcd hdn hds
      have hg1 : n.gcd s = 1 := hcop
      rw [hg1] at hdg
      exact hrp.ne_one (Nat.dvd_one.mp hdg)
    have hnmod : (n : ZMod r) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact hndvd
    have hxy : (s : ZMod r) ^ 2 = -(n : ZMod r) ^ 2 := by
      linear_combination hsum
    have hp4ne3 : r % 4 ≠ 3 :=
      ZMod.mod_four_ne_three_of_sq_eq_neg_sq' hnmod hxy
    have hp4 : r % 4 = 1 := by omega
    exact (hsieve r hpmem hrp hp4) hrdvd

theorem OMA.solution : OMA.R_OeisA69004_conjecture2_variants_without_upper_bound_R1.H2 := by
  intro n
  unfold OeisA69004.a
  rw [← Finset.card_filter]
  congr 1
  ext s
  simp only [Finset.mem_filter]
  exact and_congr_right (fun hs => key_iff_69004 n s hs)
