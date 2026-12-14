import OMAReductions.R_oeis_a376337_R1_H2_R2_H2_R1

-- Reduction oeis-a376337.R1.H2.R2.H2.R1.H2.R1 of step oeis-a376337.R1.H2.R2.H2.R1.H2
-- Credit: @k-karthik-pai
namespace OMA.R_oeis_a376337_R1_H2_R2_H2_R1_H2_R1

/- The twenty-prime comparison of PR 269113 applies to nonsquarefree
numbers too, after cancelling the common cofactor C = N / rad(N).
In fact C divides both N and φ(N). The equation then implies C ∣ 3p+1,
simultaneously restricting every prime multiplicity in N. -/

lemma ratio_bound (S T : Finset ℕ) (size : S.card ≤ T.card)
    (large : ∀ q ∈ S \ T, 73 ≤ q) (small : ∀ q ∈ T, 2 ≤ q ∧ q ≤ 73) :
    (∏ q ∈ S, (q : ℚ) / (↑(q-1 : ℕ) : ℚ)) ≤
      ∏ q ∈ T, (q : ℚ) / (↑(q-1 : ℕ) : ℚ) := by
  let f := fun q : ℕ => (q : ℚ) / (↑(q-1 : ℕ) : ℚ)
  have sz : (S \ T).card ≤ (T \ S).card := by
    have h := Finset.card_sdiff_add_card_inter S T
    have k := Finset.card_sdiff_add_card_inter T S
    rw [Finset.inter_comm T S] at k
    omega
  change S.prod f ≤ T.prod f
  rw [← Finset.prod_inter_mul_prod_sdiff S T f,
      ← Finset.prod_inter_mul_prod_sdiff T S f, Finset.inter_comm T S]
  apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg fun q _ => by dsimp [f]; positivity)
  calc
    _ ≤ ∏ _q ∈ S \ T, (73 / 72 : ℚ) := by
      refine Finset.prod_le_prod (fun q _ => by dsimp [f]; positivity) ?_
      intro q hq
      have h := large q hq
      have pos : (0 : ℚ) < ↑(q-1 : ℕ) := by exact_mod_cast (show 0 < q-1 by omega)
      apply (div_le_div_iff₀ pos (by norm_num : (0 : ℚ) < 72)).mpr
      exact_mod_cast (show q * 72 ≤ 73 * (q-1) by omega)
    _ ≤ ∏ _q ∈ T \ S, (73 / 72 : ℚ) := by
      simp only [Finset.prod_const]
      exact pow_le_pow_right₀ (by norm_num) sz
    _ ≤ _ := by
      refine Finset.prod_le_prod (fun _ _ => by norm_num) ?_
      intro q hq
      obtain ⟨lo, hi⟩ := small q (Finset.mem_sdiff.mp hq).1
      have pos : (0 : ℚ) < ↑(q-1 : ℕ) := by exact_mod_cast (show 0 < q-1 by omega)
      apply (div_le_div_iff₀ (by norm_num : (0 : ℚ) < 72) pos).mpr
      exact_mod_cast (show 73 * (q-1) ≤ q * 72 by omega)

lemma many (N : ℕ) (oddN : N % 2 = 1)
    (big : 4 * (∏ q ∈ N.primeFactors, (q-1)) < ∏ q ∈ N.primeFactors, q) : 21 ≤ N.primeFactors.card := by
  let T : Finset ℕ := {3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73}
  have tc : T.card = 20 := by decide +kernel
  have small : ∀ q ∈ T, 2 ≤ q ∧ q ≤ 73 := by decide +kernel
  have full : ∀ q < 73, Nat.Prime q → q ≠ 2 → q ∈ T := by decide +kernel
  have large : ∀ q ∈ N.primeFactors \ T, 73 ≤ q := by
    intro q hq
    obtain ⟨h, ht⟩ := Finset.mem_sdiff.mp hq
    obtain ⟨prime, dvd, _⟩ := Nat.mem_primeFactors.mp h
    by_contra! lt
    exact ht (full q lt prime (by rintro rfl; omega))
  have low : (∏ q ∈ T, q) < 4 * (∏ q ∈ T, (q-1)) := by decide +kernel
  by_contra! few
  have bound := ratio_bound N.primeFactors T (by omega) large small
  have cast_prod (U : Finset ℕ) : (∏ q ∈ U, (q : ℚ)) = (↑(∏ q ∈ U, q) : ℚ) := by
    rw [Nat.cast_prod]
  simp only [Finset.prod_div_distrib, ← Nat.cast_prod] at bound
  rw [cast_prod N.primeFactors, cast_prod T] at bound
  have pos : 0 < ∏ q ∈ N.primeFactors, (q-1) := by
    apply Finset.prod_pos
    intro q h
    have := (Nat.mem_primeFactors.mp h).1.two_le
    omega
  have posT : 0 < ∏ q ∈ T, (q-1) := by omega
  have hi : (4 : ℚ) < (↑(∏ q ∈ N.primeFactors, q) : ℚ) / ↑(∏ q ∈ N.primeFactors, (q-1)) := by
    apply (lt_div_iff₀ (by exact_mod_cast pos : (0 : ℚ) < ↑(∏ q ∈ N.primeFactors, (q-1)))).mpr
    exact_mod_cast big
  have lo : (↑(∏ q ∈ T, q) : ℚ) / ↑(∏ q ∈ T, (q-1)) < 4 := by
    apply (div_lt_iff₀ (by exact_mod_cast posT : (0 : ℚ) < ↑(∏ q ∈ T, (q-1)))).mpr
    exact_mod_cast low
  exact (lt_irrefl (4 : ℚ)) (lt_trans (lt_of_lt_of_le hi bound) lo)

lemma mod16_cases (p : ℕ) (h4 : p % 4 = 3) (b : ℕ)
    (h : 4194304 ∣ p^b * (p-1) + 2) :
    (p % 16 = 11 ∧ b % 2 = 1) ∨ (p % 16 = 15 ∧ b % 2 = 0) := by
  have per (k : ℕ) : p^(k+2) * (p-1) % 16 = p^k * (p-1) % 16 := by
    have base : p^2 * (p-1) % 16 = (p-1) % 16 := by
      rw [Nat.mul_mod, Nat.pow_mod]
      rcases (show p % 16 = 3 ∨ p % 16 = 7 ∨ p % 16 = 11 ∨ p % 16 = 15 by omega) with h|h|h|h
      all_goals rw [h]; norm_num <;> omega
    rw [pow_add, mul_assoc, Nat.mul_mod, base, ← Nat.mul_mod]
  have red (k : ℕ) : p^k * (p-1) % 16 = p^(k%2) * (p-1) % 16 := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      by_cases hk : k < 2
      · rw [Nat.mod_eq_of_lt hk]
      · have eq := per (k-2)
        rw [Nat.sub_add_cancel (by omega : 2 ≤ k), ih (k-2) (by omega),
          show (k-2)%2 = k%2 by omega] at eq
        exact eq
  have rem : p^(b%2) * (p-1) % 16 = 14 := by rw [← red]; omega
  rcases (show b%2 = 0 ∨ b%2 = 1 by omega) with hb|hb
  · rw [hb, pow_zero, one_mul] at rem
    omega
  · rw [hb, pow_one, Nat.mul_mod] at rem
    rcases (show p % 16 = 3 ∨ p % 16 = 7 ∨ p % 16 = 11 ∨ p % 16 = 15 by omega) with h|h|h|h
    all_goals rw [h] at rem; omega


lemma cofactor (N : ℕ) (pos : 0 < N) :
    let C := N / ∏ q ∈ N.primeFactors, q
    N = C * (∏ q ∈ N.primeFactors, q) ∧
    N.totient = C * (∏ q ∈ N.primeFactors, (q-1)) := by
  let R := ∏ q ∈ N.primeFactors, q
  let C := N / R
  have hn : N = C * R := (Nat.div_mul_cancel N.prod_primeFactors_dvd).symm
  have hr : 0 < R := Nat.pos_of_dvd_of_pos N.prod_primeFactors_dvd pos
  refine ⟨hn, ?_⟩
  apply Nat.eq_of_mul_eq_mul_right hr
  change N.totient * (∏ q ∈ N.primeFactors, q) = (C * _) * R
  rw [Nat.totient_mul_prod_primeFactors, mul_right_comm C, ← hn]

def H1 : Prop := ∀ p a r : ℕ, p.Prime → p % 16 = 11 → a % 2 = 0 → 3 ≤ a →
    r.Prime → r^2 ∣ 2*p^a+1 → r ∣ 3*p+1 → (r : ℤ) ∣ 3^a + 2*(-1)^a →
    let N := 2*p^a+1
    21 ≤ N.primeFactors.card → 4194304 ∣ p^(a-1)*(p-1)+2 →
    (N / ∏ q ∈ N.primeFactors, q) ∣ 3*p+1 →
    p^(a-1)*(p-1)+2 ≠ 2 * N.totient

def H2 : Prop := ∀ p a r : ℕ, p.Prime → p % 16 = 15 → a % 2 = 1 → 3 ≤ a →
    r.Prime → r^2 ∣ 2*p^a+1 → r ∣ 3*p+1 → (r : ℤ) ∣ 3^a + 2*(-1)^a →
    let N := 2*p^a+1
    21 ≤ N.primeFactors.card → 4194304 ∣ p^(a-1)*(p-1)+2 →
    (N / ∏ q ∈ N.primeFactors, q) ∣ 3*p+1 →
    p^(a-1)*(p-1)+2 ≠ 2 * N.totient

theorem main : H1 → H2 → OMA.R_oeis_a376337_R1_H2_R2_H2_R1.H2 := by
  intro h1 h2 p a r hp oddp ha hr hs hl hz eq
  let N := 2*p^a+1
  have oddN : N % 2 = 1 := by dsimp [N]; omega
  let C := N / ∏ q ∈ N.primeFactors, q
  have pos : 0 < N := by dsimp [N]; omega
  obtain ⟨hn, ht⟩ := cofactor N pos
  change N = C * _ at hn
  change N.totient = C * _ at ht
  have big : 4 * N.totient < N := by
    have hpow : p ^ a = p ^ (a-1) * p := by rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ a)]
    have ge : p ≤ p ^ (a-1) := by
      simpa using Nat.pow_le_pow_right hp.pos (by omega : 1 ≤ a-1)
    have h3 : 3 ≤ p := by have := hp.two_le; obtain ⟨k,hk⟩ := oddp; omega
    have key : p^(a-1)*(p-1) = p^a - p^(a-1) := by rw [Nat.mul_sub, mul_one, ← hpow]
    have le : p^(a-1) ≤ p^a := Nat.pow_le_pow_right hp.pos (by omega)
    dsimp [N]
    omega
  have card : 21 ≤ N.primeFactors.card := by
    apply many N oddN
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le C)
    rw [mul_left_comm C, ← ht, ← hn]
    exact big
  have common : C ∣ 3*p+1 := by
    have left : C ∣ 2*p*(2*N.totient) :=
      dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (show C ∣ N.totient from ⟨_, ht⟩) _) _
    have right : C ∣ N*(p-1) := dvd_mul_of_dvd_left (show C ∣ N from ⟨_, hn⟩) _
    have key : 2*p*(2*N.totient) = N*(p-1) + (3*p+1) := by
      dsimp [N]
      rw [← eq]
      have hpw : p ^ a = p ^ (a-1) * p := by rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ a)]
      have one := Nat.sub_add_cancel hp.pos
      rw [hpw]
      nlinarith only [one]
    rw [key] at left
    exact (Nat.dvd_add_right right).mp left
  have fac : 2 ^ N.primeFactors.card ∣ ∏ q ∈ N.primeFactors, (q-1) := by
    rw [← Finset.prod_const]
    apply Finset.prod_dvd_prod_of_dvd
    intro q hq
    obtain ⟨prime, dvd, _⟩ := Nat.mem_primeFactors.mp hq
    have ne : q ≠ 2 := by rintro rfl; omega
    have := prime.eq_two_or_odd
    omega
  have div : 4194304 ∣ p^(a-1)*(p-1)+2 := by
    rw [eq]
    change 4194304 ∣ 2*N.totient
    rw [ht]
    exact Nat.mul_dvd_mul_left 2 (dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow 2 card) fac) C)
  have h4 : p % 4 = 3 := by
    obtain ⟨k,hk⟩ := oddp
    by_contra h
    have hmul : 4 ∣ p^(a-1)*(p-1) := dvd_mul_of_dvd_right (by omega) _
    omega
  rcases mod16_cases p h4 (a-1) div with ⟨h,hb⟩ | ⟨h,hb⟩
  · exact h1 p a r hp h (by omega) ha hr hs hl hz card div common eq
  · exact h2 p a r hp h (by omega) ha hr hs hl hz card div common eq

end OMA.R_oeis_a376337_R1_H2_R2_H2_R1_H2_R1
