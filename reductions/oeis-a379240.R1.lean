import OMAStatements.S_oeis_a379240

/-!
Equal positive defects are the only case where injectivity of the triple
is at issue. Equality of the arithmetic-derivative gcd also forces the
reduced ratio to be squarefree on both sides and fixes the number of
base-2 carries.
-/

namespace OMA.R_oeis_a379240_R1

open OMA.S_oeis_a379240

private theorem summand_dvd {n p q k : ℕ} (hn : 0 < n) (hp : p.Prime)
    (hq : q ∈ n.primeFactors) (hk : k + q.factorization p ≤ n.factorization p) :
    p ^ k ∣ n.factorization q * (n / q) := by
  have hqdiv := Nat.dvd_of_mem_primeFactors hq
  have hqprime := Nat.prime_of_mem_primeFactors hq
  have hquot : n / q ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd hn hqdiv) hqprime.pos).ne'
  apply dvd_mul_of_dvd_right _ _
  apply (hp.pow_dvd_iff_le_factorization hquot).mpr
  rw [Nat.factorization_div hqdiv, Finsupp.coe_tsub, Pi.sub_apply]
  omega

private theorem derivative_low {n p : ℕ} (hn : 0 < n) (hp : p.Prime) :
    p ^ (n.factorization p - 1) ∣ OMA.S_oeis_a379240.deriv n := by
  by_cases he : n.factorization p = 0
  · simp [he]
  unfold OMA.S_oeis_a379240.deriv
  refine Finset.dvd_sum fun q hq => summand_dvd hn hp hq ?_
  have hqprime := Nat.prime_of_mem_primeFactors hq
  have hqbound : q.factorization p ≤ 1 := by
    rw [hqprime.factorization, Finsupp.single_apply]
    split <;> omega
  omega

private theorem derivative_high {n p : ℕ} (hn : 0 < n) (hp : p.Prime)
    (he : 0 < n.factorization p) :
    p ^ n.factorization p ∣ OMA.S_oeis_a379240.deriv n ↔ p ∣ n.factorization p := by
  have hpd := (hp.dvd_iff_one_le_factorization hn.ne').mpr he
  have hpm : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpd, hn.ne'⟩
  have hquot : n / p ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hn hpd) hp.pos).ne'
  have htail : p ^ n.factorization p ∣
      ∑ q ∈ n.primeFactors.erase p, n.factorization q * (n / q) := by
    refine Finset.dvd_sum fun q hq => summand_dvd hn hp (Finset.mem_erase.mp hq).2 ?_
    have hqprime := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hq).2
    have hqp := (Finset.mem_erase.mp hq).1
    have hqzero : q.factorization p = 0 := by
      rw [hqprime.factorization, Finsupp.single_apply, if_neg hqp]
    simp [hqzero]
  have hfac : (n / p).factorization p = n.factorization p - 1 := by
    rw [Nat.factorization_div hpd, Finsupp.coe_tsub, Pi.sub_apply, hp.factorization_self]
  unfold OMA.S_oeis_a379240.deriv
  rw [← Finset.sum_erase_add _ _ hpm, ← Nat.dvd_add_iff_right htail,
    hp.pow_dvd_iff_le_factorization (mul_ne_zero he.ne' hquot),
    Nat.factorization_mul he.ne' hquot, Finsupp.add_apply, hfac,
    hp.dvd_iff_one_le_factorization he.ne']
  omega

/-- The gcd loses one occurrence of p precisely when p fails to divide the
original exponent. -/
private theorem gcd_exponent {n p : ℕ} (hn : 0 < n) (hp : p.Prime) :
    (A085731 n).factorization p =
      n.factorization p - if p ∣ n.factorization p then 0 else 1 := by
  let g := A085731 n
  have hgd : g ∣ n := Nat.gcd_dvd_left _ _
  have hg : g ≠ 0 := by
    intro he
    rw [he, zero_dvd_iff] at hgd
    exact hn.ne' hgd
  have upper : g.factorization p ≤ n.factorization p :=
    (Nat.factorization_le_iff_dvd hg hn.ne').mpr hgd p
  have low : n.factorization p - 1 ≤ g.factorization p :=
    (hp.pow_dvd_iff_le_factorization hg).mp
      (Nat.dvd_gcd
        ((hp.pow_dvd_iff_le_factorization hn.ne').mpr (Nat.sub_le _ _))
        (derivative_low hn hp))
  change g.factorization p = n.factorization p - if p ∣ n.factorization p then 0 else 1
  by_cases he : 0 < n.factorization p
  · have at_exponent : n.factorization p ≤ g.factorization p ↔ p ∣ n.factorization p := by
      rw [← hp.pow_dvd_iff_le_factorization hg]
      constructor
      · intro h
        exact (derivative_high hn hp he).mp (h.trans (Nat.gcd_dvd_right _ _))
      · intro h
        exact Nat.dvd_gcd ((hp.pow_dvd_iff_le_factorization hn.ne').mpr le_rfl)
          ((derivative_high hn hp he).mpr h)
    by_cases hd : p ∣ n.factorization p
    · rw [if_pos hd, Nat.sub_zero]
      exact le_antisymm upper (at_exponent.mpr hd)
    · rw [if_neg hd]
      have hlt := Nat.lt_of_not_ge (mt at_exponent.mp hd)
      omega
  · omega

private theorem squarefree_part {n : ℕ} (hn : 0 < n) :
    Squarefree (n / A085731 n) := by
  have hd : A085731 n ∣ n := Nat.gcd_dvd_left _ _
  have hpos := Nat.pos_of_dvd_of_pos hd hn
  have hf : n / A085731 n ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hn hd) hpos).ne'
  apply Nat.squarefree_of_factorization_le_one hf
  intro p
  by_cases hp : p.Prime
  · rw [Nat.factorization_div hd, Finsupp.coe_tsub, Pi.sub_apply, gcd_exponent hn hp]
    split <;> omega
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

private theorem same_two_carries {i j : ℕ} (hi : 0 < i) (hj : 0 < j)
    (hg : A085731 i = A085731 j) :
    i.factorization 2 / 2 = j.factorization 2 / 2 := by
  have even_part {n : ℕ} (hn : 0 < n) :
      (A085731 n).factorization 2 = 2 * (n.factorization 2 / 2) := by
    rw [gcd_exponent hn Nat.prime_two]
    split <;> omega
  have h := congrArg (fun n : ℕ => n.factorization 2) hg
  rw [even_part hi, even_part hj] at h
  omega

/-- The primorial base round trip fixes exactly the numbers with no carry. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → (A376418 n = 0 ↔ InA048103 n)

/-- Exclude distinct positive-defect inputs with the same derivative, derivative
gcd, and defect after restricting their prime exponents. -/
def H2 : Prop :=
  ∀ i j : ℕ, 1 ≤ i → 1 ≤ j → i ≠ j → 0 < A376418 i → 0 < A376418 j →
    Squarefree (i / i.gcd j) → Squarefree (j / i.gcd j) →
    i.factorization 2 / 2 = j.factorization 2 / 2 →
    OMA.S_oeis_a379240.deriv i = OMA.S_oeis_a379240.deriv j →
    A085731 i = A085731 j → A376418 i ≠ A376418 j

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a379240.main := by
  intro zero_defect distinguish i j hi hj
  constructor
  · rintro (⟨hi', hj', hd, hg⟩ | ⟨_, _, rfl⟩)
    · exact ⟨hd, hg, ((zero_defect i hi).mpr hi').trans ((zero_defect j hj).mpr hj').symm⟩
    · exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨hd, hg, hdef⟩
    by_cases hz : A376418 i = 0
    · exact Or.inl ⟨(zero_defect i hi).mp hz, (zero_defect j hj).mp (hdef.symm.trans hz), hd, hg⟩
    · have hi' : 0 < A376418 i := Nat.pos_of_ne_zero hz
      have hj' : 0 < A376418 j := hdef ▸ hi'
      refine Or.inr ⟨fun h => hz ((zero_defect i hi).mpr h),
        fun h => hj'.ne' ((zero_defect j hj).mpr h), ?_⟩
      by_contra hne
      have di : A085731 i ∣ i := Nat.gcd_dvd_left _ _
      have dj : A085731 i ∣ j := hg.symm ▸ Nat.gcd_dvd_left j (OMA.S_oeis_a379240.deriv j)
      have dcommon := Nat.dvd_gcd di dj
      have si : Squarefree (i / i.gcd j) := (squarefree_part hi).squarefree_of_dvd
        (Nat.div_dvd_div_left (Nat.gcd_dvd_left i j) dcommon)
      have sj : Squarefree (j / i.gcd j) := (squarefree_part hj).squarefree_of_dvd
        (Nat.div_dvd_div_left (Nat.gcd_dvd_right i j) (hg ▸ dcommon))
      exact distinguish i j hi hj hne hi' hj' si sj (same_two_carries hi hj hg) hd hg hdef

end OMA.R_oeis_a379240_R1
