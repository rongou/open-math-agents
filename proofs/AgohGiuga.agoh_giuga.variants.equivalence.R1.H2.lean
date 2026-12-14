import OMAReductions.R_AgohGiuga_agoh_giuga_variants_equivalence_R1

-- Credit: @mrcoven94

/-!
# From Giuga's power sum to Agoh's congruence

Finite field power sums and the von Staudt-Clausen theorem give the same
conditions at every prime divisor of an odd integer.
-/

open Finset

private def GiugaChar (n : ℕ) : Prop :=
  Squarefree n ∧ ∀ q : ℕ, q.Prime → q ∣ n →
    q - 1 ∣ n - 1 ∧ ((n / q : ℕ) : ZMod q) = 1

private lemma dvd_squarefree_iff {n a : ℕ} (hs : Squarefree n) :
    n ∣ a ↔ ∀ q : ℕ, q.Prime → q ∣ n → q ∣ a := by
  refine ⟨fun h _ _ hq => hq.trans h, fun h => ?_⟩
  by_cases ha : a = 0
  · simp [ha]
  rw [← Nat.prod_primeFactors_of_squarefree hs, Nat.prod_primeFactors_dvd_iff ha]
  intro q hq
  obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp hq
  exact Nat.mem_primeFactors.mpr ⟨hp, h q hp hd, ha⟩

private lemma sum_Ioo_eq_range (n q m : ℕ) (hm : m ≠ 0) :
    ∑ i ∈ Ioo 0 n, (i : ZMod q) ^ m = ∑ i ∈ range n, (i : ZMod q) ^ m := by
  apply sum_subset (fun i hi => mem_range.mpr (mem_Ioo.mp hi).2)
  intro i hi hi'
  have : i = 0 := by simp only [mem_Ioo, mem_range] at *; omega
  simp [this, hm]

private lemma prime_power_sum (q m : ℕ) [Fact q.Prime] (hm : m ≠ 0) :
    ∑ i ∈ range q, (i : ZMod q) ^ m = if q - 1 ∣ m then -1 else 0 := by
  rw [← sum_Ioo_eq_range q q m hm]
  have hu := FiniteField.sum_pow_units (ZMod q) m
  rw [ZMod.card] at hu
  refine Eq.trans ?_ hu
  refine sum_bij' (fun i hi => Units.mk0 (i : ZMod q) ?_)
    (fun u _ => (u : ZMod q).val) (fun _ _ => mem_univ _) ?_ ?_ ?_ (fun _ _ => rfl)
  · exact mt (ZMod.natCast_eq_zero_iff i q).mp
      (Nat.not_dvd_of_pos_of_lt (mem_Ioo.mp hi).1 (mem_Ioo.mp hi).2)
  · exact fun u _ => mem_Ioo.mpr ⟨ZMod.val_pos.mpr u.ne_zero, ZMod.val_lt _⟩
  · exact fun i hi => ZMod.val_cast_of_lt (mem_Ioo.mp hi).2
  · exact fun u _ => Units.ext (ZMod.natCast_zmod_val _)

private lemma sum_blocks (q m b : ℕ) :
    ∑ i ∈ range (b * q), (i : ZMod q) ^ m =
      (b : ZMod q) * ∑ i ∈ range q, (i : ZMod q) ^ m := by
  induction b with
  | zero => simp
  | succ b ih => simp [sum_range_add, ih, add_mul]

private lemma giuga_at_prime {n q : ℕ} (hn : 2 ≤ n) (hp : q.Prime) (hd : q ∣ n) :
    q ∣ 1 + ∑ i ∈ Ioo 0 n, i ^ (n - 1) ↔
      q - 1 ∣ n - 1 ∧ ((n / q : ℕ) : ZMod q) = 1 := by
  let : Fact q.Prime := ⟨hp⟩
  have hm : n - 1 ≠ 0 := by omega
  have blocks := sum_blocks q (n - 1) (n / q)
  rw [Nat.div_mul_cancel hd, prime_power_sum q _ hm] at blocks
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_one, Nat.cast_sum]
  simp only [Nat.cast_pow, sum_Ioo_eq_range n q _ hm, blocks]
  by_cases h : q - 1 ∣ n - 1
  · simp [h, ← sub_eq_add_neg, sub_eq_zero]
    exact eq_comm
  · simp [h]

private lemma giuga_iff {n : ℕ} (hn : 2 ≤ n) :
    n ∣ 1 + ∑ i ∈ Ioo 0 n, i ^ (n - 1) ↔ GiugaChar n := by
  constructor
  · intro h
    have localCond := fun (q : ℕ) (hp : q.Prime) (hd : q ∣ n) =>
      (giuga_at_prime hn hp hd).mp (hd.trans h)
    refine ⟨Nat.squarefree_iff_prime_squarefree.mpr ?_, localCond⟩
    intro q hp hqq
    let : Fact q.Prime := ⟨hp⟩
    have hd : q ∣ n := dvd_of_mul_left_dvd hqq
    have hz := (ZMod.natCast_eq_zero_iff (n / q) q).mpr ((Nat.dvd_div_iff_mul_dvd hd).mpr hqq)
    exact zero_ne_one (hz.symm.trans (localCond q hp hd).2)
  · rintro ⟨hs, h⟩
    exact (dvd_squarefree_iff hs).mpr fun q hp hd => (giuga_at_prime hn hp hd).mpr (h q hp hd)

-- Clearing the distinct prime denominators leaves a nonzero residue at each prime.
private lemma reduced_correction {P : Finset ℕ} (hp : ∀ q ∈ P, Nat.Prime q)
    {B : ℚ} {z : ℤ} (hz : (z : ℚ) = B + ∑ q ∈ P, (1 : ℚ) / q) :
    B.den = ∏ q ∈ P, q ∧ Squarefree B.den ∧
      ∀ q ∈ P, (B.num : ZMod q) = -((B.den / q : ℕ) : ZMod q) := by
  let Q := ∏ q ∈ P, q
  let M : ℤ := Q * z - ∑ q ∈ P, ((Q / q : ℕ) : ℤ)
  have hd (q) (hq : q ∈ P) : q ∣ Q := dvd_prod_of_mem (fun i => i) hq
  have hs : Squarefree Q := by
    refine squarefree_prod_of_pairwise_isCoprime (fun p h₁ q h₂ hne => ?_)
      fun q hq => (hp q hq).squarefree
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hp p h₁) (hp q h₂)).mpr hne)
  have hmod (q) (hq : q ∈ P) : (M : ZMod q) = -((Q / q : ℕ) : ZMod q) := by
    simp only [M, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_sum,
      (ZMod.natCast_eq_zero_iff Q q).mpr (hd q hq), zero_mul, zero_sub]
    congr 1
    refine sum_eq_single_of_mem q hq fun r hr hne => ?_
    rw [ZMod.natCast_eq_zero_iff, Nat.dvd_div_iff_mul_dvd (hd r hr)]
    exact ((Nat.coprime_primes (hp r hr) (hp q hq)).mpr hne).mul_dvd_of_dvd_of_dvd
      (hd r hr) (hd q hq)
  have hc : M.natAbs.Coprime (Q : ℤ).natAbs := by
    rw [Int.natAbs_natCast]
    refine Nat.Coprime.prod_right fun q hq => Nat.Coprime.symm ?_
    rw [(hp q hq).coprime_iff_not_dvd, ← Int.natCast_dvd,
      ← ZMod.intCast_zmod_eq_zero_iff_dvd, hmod q hq, neg_eq_zero,
      ZMod.natCast_eq_zero_iff, Nat.dvd_div_iff_mul_dvd (hd q hq)]
    exact Nat.squarefree_iff_prime_squarefree.mp hs q (hp q hq)
  have hQ : 0 < (Q : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero hs.ne_zero
  have hB : B = (M : ℚ) / ((Q : ℤ) : ℚ) := by
    apply (eq_div_iff (by positivity)).mpr
    simp only [M, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_sum, hz, mul_add,
      mul_sum]
    have he : ∑ q ∈ P, (Q : ℚ) * (1 / q) = ∑ q ∈ P, ((Q / q : ℕ) : ℚ) := by
      refine sum_congr rfl fun q hq => ?_
      rw [Nat.cast_div_charZero (hd q hq), mul_one_div]
    rw [he, add_sub_cancel_right, mul_comm]
  have hden : B.den = Q := by
    rw [hB]
    exact Int.ofNat_injective (Rat.den_div_eq_of_coprime hQ hc)
  have hnum : B.num = M := by rw [hB, Rat.num_div_eq_of_coprime hQ hc]
  rw [hden, hnum]
  exact ⟨rfl, hs, hmod⟩

private lemma bernoulli_data {m : ℕ} (hm : 1 < m) (he : Even m) :
    let B := bernoulli' m
    Squarefree B.den ∧
      (∀ q : ℕ, q.Prime → (q ∣ B.den ↔ q - 1 ∣ m)) ∧
      ∀ q : ℕ, q.Prime → q ∣ B.den → (B.num : ZMod q) = -((B.den / q : ℕ) : ZMod q) := by
  obtain ⟨k, hk⟩ := even_iff_two_dvd.mp he
  dsimp only
  rw [← bernoulli_eq_bernoulli'_of_ne_one hm.ne', hk]
  let P := (range (2 * k + 2)).filter fun q => q.Prime ∧ q - 1 ∣ 2 * k
  have hp (q) (hq : q ∈ P) : Nat.Prime q := (mem_filter.mp hq).2.1
  obtain ⟨z, hz⟩ := Bernoulli.vonStaudt_clausen k
  obtain ⟨hden, hs, hnum⟩ := reduced_correction hp hz
  have hmem (q : ℕ) (hq : q.Prime) : q ∣ (bernoulli (2 * k)).den ↔ q ∈ P := by
    rw [← Nat.primeFactors_prod hp, ← hden, Nat.mem_primeFactors_of_ne_zero hs.ne_zero,
      and_iff_right hq]
  refine ⟨hs, ?_, fun q hq hd => hnum q ((hmem q hq).mp hd)⟩
  intro q hq
  rw [hmem q hq, mem_filter, mem_range, and_iff_right hq]
  exact and_iff_right_of_imp fun hd => by
    have := Nat.le_of_dvd (show 0 < 2 * k by omega) hd
    omega

private lemma agoh_odd_iff {n : ℕ} (hn : 2 < n) (he : Even (n - 1)) :
    (∃ k : ℤ, (n : ℤ) * (bernoulli' (n - 1)).num + ((bernoulli' (n - 1)).den : ℤ) =
      k * (n : ℤ) ^ 2) ↔ GiugaChar n := by
  let B := bernoulli' (n - 1)
  obtain ⟨hs, hpr, hnum⟩ := bernoulli_data (by omega) he
  have hden : n ∣ B.den ↔ Squarefree n ∧ ∀ q : ℕ, q.Prime → q ∣ n → q - 1 ∣ n - 1 := by
    refine ⟨fun hd => ⟨hs.squarefree_of_dvd hd, fun q hp hq =>
      (hpr q hp).mp (hq.trans hd)⟩, ?_⟩
    rintro ⟨hsn, h⟩
    exact (dvd_squarefree_iff hsn).mpr fun q hp hd => (hpr q hp).mpr (h q hp hd)
  have hcongr : (∃ k : ℤ, (n : ℤ) * B.num + B.den = k * (n : ℤ) ^ 2) ↔
      (n : ℤ) ^ 2 ∣ (n : ℤ) * B.num + B.den := by
    simp only [dvd_def, mul_comm _ ((n : ℤ) ^ 2)]
  rw [hcongr]
  by_cases hd : n ∣ B.den
  · obtain ⟨hsn, hdiv⟩ := hden.mp hd
    obtain ⟨D, hD⟩ := hd
    have hcop : n.Coprime D := Nat.coprime_of_squarefree_mul (hD ▸ hs)
    have hlocal (q : ℕ) (hp : q.Prime) (hq : q ∣ n) :
        q ∣ (B.num + (D : ℤ)).natAbs ↔ ((n / q : ℕ) : ZMod q) = 1 := by
      let : Fact q.Prime := ⟨hp⟩
      have hne : (D : ZMod q) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]
        exact hp.coprime_iff_not_dvd.mp (hcop.of_dvd_left hq)
      have hr : (B.num : ZMod q) = -((B.den / q : ℕ) : ZMod q) :=
        hnum q hp ((hpr q hp).mpr (hdiv q hp hq))
      rw [← Int.natCast_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_add,
        Int.cast_natCast, hr, hD, Nat.mul_div_right_comm hq D, Nat.cast_mul,
        neg_add_eq_zero, mul_eq_right₀ hne]
    rw [hD, Nat.cast_mul, ← mul_add, sq, mul_dvd_mul_iff_left (by omega : (n : ℤ) ≠ 0),
      Int.natCast_dvd, dvd_squarefree_iff hsn]
    exact ⟨fun h => ⟨hsn, fun q hp hq => ⟨hdiv q hp hq, (hlocal q hp hq).mp (h q hp hq)⟩⟩,
      fun h q hp hq => (hlocal q hp hq).mpr (h.2 q hp hq).2⟩
  · refine iff_of_false (fun h => hd ?_) (fun h => hd (hden.mpr
      ⟨h.1, fun q hp hq => (h.2 q hp hq).1⟩))
    exact Int.natCast_dvd_natCast.mp ((dvd_add_right (dvd_mul_right (n : ℤ) B.num)).mp
      ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans h))

private lemma giuga_even_false {n : ℕ} (hn : 2 < n) (he : Even n) (ho : Odd (n - 1)) :
    ¬n ∣ 1 + ∑ i ∈ Ioo 0 n, i ^ (n - 1) := by
  intro h
  have hm : n - 1 ≠ 0 := by omega
  by_cases h4 : 4 ∣ n
  · have h2 := (even_iff_two_dvd.mp he).trans h
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_one, Nat.cast_sum] at h2
    have hpow (x : ZMod 2) : x ^ (n - 1) = x := by
      rcases (show x = 0 ∨ x = 1 by revert x; decide) with rfl | rfl <;> simp [hm]
    simp only [Nat.cast_pow, sum_Ioo_eq_range n 2 _ hm] at h2
    simp only [hpow] at h2
    rw [← Nat.cast_sum (range n) (fun i => i), sum_range_id] at h2
    have hd : 2 ∣ n * (n - 1) / 2 :=
      (Nat.dvd_div_iff_mul_dvd (dvd_mul_of_dvd_left (even_iff_two_dvd.mp he) _)).mpr
        (dvd_mul_of_dvd_left h4 _)
    rw [(ZMod.natCast_eq_zero_iff _ 2).mpr hd, add_zero] at h2
    exact one_ne_zero h2
  · obtain ⟨m, rfl⟩ := even_iff_two_dvd.mp he
    have hsum : ∑ i ∈ Ioo 0 (2 * m), (i : ZMod m) ^ (2 * m - 1) = 0 := by
      refine sum_involution (fun i _ => 2 * m - i) ?_ ?_ ?_ ?_
      · intro i hi
        rw [Nat.cast_sub (mem_Ioo.mp hi).2.le, Nat.cast_mul, ZMod.natCast_self,
          mul_zero, zero_sub, ho.neg_pow, add_neg_cancel]
      · intro i hi hne hfix
        have : i = m := by omega
        exact hne (by simp [this, hm])
      · intro i hi
        simp only [mem_Ioo] at *
        omega
      · exact fun i hi => Nat.sub_sub_self (mem_Ioo.mp hi).2.le
    have hd := (dvd_mul_left m 2).trans h
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_one, Nat.cast_sum] at hd
    simp only [Nat.cast_pow, hsum, add_zero] at hd
    have : m ∣ 1 := (ZMod.natCast_eq_zero_iff 1 m).mp (by simpa using hd)
    have := Nat.dvd_one.mp this
    omega

private lemma agoh_iff_giuga (n : ℕ) (hn : 2 ≤ n) :
    (∃ k : ℤ, (n : ℤ) * (bernoulli' (n - 1)).num + ((bernoulli' (n - 1)).den : ℤ) =
      k * (n : ℤ) ^ 2) ↔ n ∣ 1 + ∑ i ∈ Finset.Ioo 0 n, i ^ (n - 1) := by
  rcases hn.eq_or_lt with rfl | hn'
  · refine iff_of_true ⟨1, ?_⟩ (by decide)
    rw [show 2 - 1 = (1 : ℕ) by decide, bernoulli'_one]
    decide +kernel
  rcases Nat.even_or_odd (n - 1) with he | ho
  · exact (agoh_odd_iff hn' he).trans (giuga_iff hn).symm
  have he : Even n := by
    rw [Nat.even_iff]
    rw [Nat.odd_iff] at ho
    omega
  refine iff_of_false ?_ (giuga_even_false hn' he ho)
  rw [bernoulli'_eq_zero_of_odd ho (by omega)]
  rintro ⟨k, hk⟩
  simp only [Rat.num_zero, Rat.den_zero, mul_zero, Nat.cast_one, zero_add] at hk
  have hd : (n : ℤ) ∣ 1 := hk.symm ▸ dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : 2 ≠ 0)) k
  have : n ∣ 1 := by exact_mod_cast hd
  exact (by omega : n ≠ 1) (Nat.dvd_one.mp this)

theorem OMA.solution : OMA.R_AgohGiuga_agoh_giuga_variants_equivalence_R1.H2 := by
  intro h n hn
  rw [h n hn, ← agoh_iff_giuga n hn]
