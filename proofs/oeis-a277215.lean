import OMAStatements.S_oeis_a277215

open OMA.S_oeis_a277215 Function

namespace OMA277215

abbrev tr (a k : ℕ) := (collatz^[k]) a

@[local simp] lemma az (a : ℕ) : tr a 0 = a := by rfl

lemma anext (a k : ℕ) : tr a (k + 1) = collatz (tr a k) := by
  exact Function.iterate_succ_apply' _ _ _

lemma ashift (a k l : ℕ) : tr a (k + l) = tr (tr a l) k := by
  exact Function.iterate_add_apply _ _ _ _

lemma adouble (x : ℕ) : collatz (2*x) = x := by
  have h : 2*x ≠ 1 := by omega
  simp [collatz, h]

lemma aodd {x : ℕ} (hx : 1 < x) (h : x % 2 = 1) : collatz x = 3*x+1 := by
  simp [collatz, show x ≠ 1 by omega, h]

lemma apair (n q : ℕ) (hq : 1 < q) :
    start (n+1) q % 4 = 2 ∧ 1 < tr (start (n+1) q) 1 ∧
    tr (start (n+1) q) 2 = start n (3*q) ∧
    ∀ k < 2, tr (start (n+1) q) k ≤ start n (3*q) := by
  have hr : 1 < q * 2^n := by
    have h : 0 < (2 : ℕ)^n := by positivity
    exact hq.trans_le (by simpa using Nat.mul_le_mul_left q h)
  have h0 : start (n+1) q = 2*(2*(q*2^n)-1) := by
    unfold start
    rw [pow_succ, ← mul_assoc, mul_comm (q*2^n) 2]
  have h1 : tr (start (n+1) q) 1 = 2*(q*2^n)-1 := by
    rw [show (1 : ℕ) = 0+1 by rfl, anext, az, h0, adouble]
  have hright : start n (3*q) = 2*(3*(q*2^n)-1) := by
    simp [start, mul_assoc]
  have hgt : 1 < tr (start (n+1) q) 1 := by rw [h1]; omega
  have ho : tr (start (n+1) q) 1 % 2 = 1 := by rw [h1]; omega
  refine ⟨by rw [h0]; omega, hgt, ?_, ?_⟩
  · rw [show (2 : ℕ) = 1+1 by rfl, anext, aodd hgt ho, h1, hright]
    omega
  · intro k hk
    have h : k = 0 ∨ k = 1 := by omega
    rcases h with rfl | rfl
    · rw [az, h0, hright]; omega
    · rw [h1, hright]; omega

lemma aprefix (n q : ℕ) (hq : 1 < q) :
    (∀ j < n, tr (start n q) (2*j) % 4 = 2 ∧ 1 < tr (start n q) (2*j+1)) ∧
    tr (start n q) (2*n) = endpoint n q ∧
    ∀ k ≤ 2*n, tr (start n q) k ≤ endpoint n q := by
  induction n generalizing q with
  | zero =>
      refine ⟨by intro j hj; omega, by simp [start, endpoint], ?_⟩
      intro k hk
      have : k = 0 := by omega
      subst k
      simp [start, endpoint]
  | succ n ih =>
      obtain ⟨h0, h1, h2, hb2⟩ := apair n q hq
      obtain ⟨hp, he, hb⟩ := ih (3*q) (by omega)
      have hshift (k : ℕ) : tr (start (n+1) q) (k+2) = tr (start n (3*q)) k := by
        rw [ashift, h2]
      have hend : endpoint (n+1) q = endpoint n (3*q) := by
        unfold endpoint
        rw [pow_succ, show q*(3^n*3) = 3*q*3^n by ring]
      have hv : 2*(n+1) = 2*n+2 := by omega
      refine ⟨?_, ?_, ?_⟩
      · intro j hj
        cases j with
        | zero =>
            simpa only [mul_zero, zero_add, az] using And.intro h0 h1
        | succ j =>
            rw [show 2*(j+1) = 2*j+2 by omega, show 2*j+2+1 = (2*j+1)+2 by omega,
              hshift, hshift]
            exact hp j (by omega)
      · rw [hv, hshift, he, hend]
      · intro k hk
        rw [hend]
        by_cases h : 2 ≤ k
        · rw [show k = (k-2)+2 by omega, hshift]
          exact hb _ (by omega)
        · exact (hb2 k (by omega)).trans (by simpa only [az] using hb 0 (Nat.zero_le _))

lemma apower (n : ℕ) : ∃ m q : ℕ, 0 < m ∧ 1 < q ∧ q % 3 ≠ 0 ∧
    2^m + 1 = q * 3^(n+1) := by
  induction n with
  | zero => exact ⟨5, 11, by decide, by decide, by decide, by decide⟩
  | succ n ih =>
      obtain ⟨m,q,hm,hq,hq3,he⟩ := ih
      have hd : (2^m + 1) % 3 = 0 := by
        rw [he, pow_succ, ← mul_assoc]
        omega
      let k := 2^m / 3
      have hx : 2^m = 3*k+2 := by dsimp [k]; omega
      let r := 3*k^2+3*k+1
      have hr : r % 3 = 1 := by dsimp [r]; omega
      have hr' : 0 < r := by dsimp [r]; positivity
      refine ⟨m*3, q*r, by omega, hq.trans_le ?_, ?_, ?_⟩
      · simpa using Nat.mul_le_mul_left q hr'
      · rw [Nat.mul_mod, hr, mul_one, Nat.mod_mod]
        exact hq3
      · calc
          2^(m*3)+1 = (2^m)^3+1 := by rw [pow_mul]
          _ = (2^m+1)*(3*r) := by rw [hx]; dsimp [r]; ring
          _ = (q*r)*3^(n+1+1) := by rw [he, pow_succ 3 (n+1)]; ring

lemma apowerAll (n : ℕ) : ∃ m q : ℕ, 0 < m ∧ 1 < q ∧ q % 3 ≠ 0 ∧
    2^m+1 = q*3^n := by
  cases n with
  | zero => exact ⟨2, 5, by decide, by decide, by decide, by decide⟩
  | succ n => exact apower n

lemma atail (m : ℕ) : tr (2^m) m = 1 ∧ ∀ k, tr (2^m) k ≤ 2^m := by
  induction m with
  | zero =>
      refine ⟨by decide, ?_⟩
      intro k
      simp only [pow_zero]
      have hfix : collatz 1 = 1 := by decide
      have ht : tr 1 k = 1 := by
        induction k with
        | zero => rfl
        | succ k ih => rw [anext, ih, hfix]
      rw [ht]
  | succ m ih =>
      have hp : (2 : ℕ)^(m+1) = 2*2^m := by rw [pow_succ, mul_comm]
      have hshift (k : ℕ) : tr (2^(m+1)) (k+1) = tr (2^m) k := by
        rw [ashift, show (1 : ℕ) = 0+1 by rfl, anext, az, hp, adouble]
      refine ⟨by rw [hshift, ih.1], ?_⟩
      intro k
      cases k with
      | zero => simp
      | succ k =>
          rw [hshift, hp]
          have := ih.2 k
          omega

lemma amod (n q : ℕ) (hq : 0 < q) (hq3 : q % 3 ≠ 0) : start n q % 3 ≠ 1 := by
  intro h
  have he : start n q + 2 = 2*(q*2^n) := by
    have : 0 < q*2^n := by positivity
    unfold start
    omega
  have hd : 3 ∣ 2*(q*2^n) := by rw [← he]; exact Nat.dvd_of_mod_eq_zero (by omega)
  have hnot : ¬ 3 ∣ (2 : ℕ) := by decide
  rcases Nat.prime_three.dvd_mul.mp hd with hd | hd
  · exact hnot hd
  rcases Nat.prime_three.dvd_mul.mp hd with hd | hd
  · exact hq3 (Nat.mod_eq_zero_of_dvd hd)
  · exact hnot (Nat.prime_three.dvd_of_dvd_pow hd)

end OMA277215

open OMA277215

theorem OMA.solution : type_of% @OMA.S_oeis_a277215.main := by
  intro n
  obtain ⟨m,q,hm,hq,hq3,he⟩ := apowerAll n
  obtain ⟨hp,hE,hb⟩ := aprefix n q hq
  have hE' : endpoint n q = 2^(m+1) := by
    rw [endpoint, ← he, Nat.add_sub_cancel, pow_succ, mul_comm]
  have hpow : (2 : ℕ)^m = 2*2^(m-1) := by
    conv_lhs => rw [show m = (m-1)+1 by omega]
    rw [pow_succ, mul_comm]
  have hodd : q % 2 = 1 := by
    have h3 : (3^n : ℕ)%2 = 1 := by rw [Nat.pow_mod]; simp
    have hmod := congrArg (fun x : ℕ => x % 2) he
    change (2^m+1)%2 = (q*3^n)%2 at hmod
    rw [Nat.mul_mod, h3, mul_one, Nat.mod_mod, hpow] at hmod
    omega
  have hfour : endpoint n q % 4 = 0 := by
    rw [hE', pow_succ, hpow]
    omega
  obtain ⟨hreach, htail⟩ := atail (m+1)
  refine ⟨q, hodd, hq3, amod n q (by omega) hq3, hp, hE, hfour, Or.inr ?_, ?_⟩
  · refine ⟨m+1+2*n, ?_⟩
    change tr (start n q) (m+1+2*n) = 1
    rw [ashift, hE, hE', hreach]
  · intro k
    change tr (start n q) k ≤ endpoint n q
    by_cases hk : k ≤ 2*n
    · exact hb k hk
    · rw [show k = (k-2*n)+2*n by omega, ashift, hE, hE']
      exact htail _