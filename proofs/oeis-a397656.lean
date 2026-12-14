import OMAStatements.S_oeis_a397656
import Mathlib
import Mathlib.NumberTheory.Height.EllipticCurve

-- Source: jobs/r5-elliptic/DivPairs.lean
section

/-! Affine arithmetic for the A397656 paper proof by the originating Sol worker.
The positive sign of y/x selects one representative of each strict pair. -/

namespace DivPairsReferee

open Polynomial

theorem nat_of_positive_rational_factor {a : ℚ} (ha : 0 < a) {z k : ℕ}
    (h : a * (a + z) = k) : ∃ m : ℕ, (m : ℚ) = a := by
  let p : ℤ[X] := X ^ 2 + (C (z : ℤ) * X - C (k : ℤ))
  have hdeg : (C (z : ℤ) * X - C (k : ℤ)).degree < 2 := by
    apply lt_of_le_of_lt (degree_sub_le _ _)
    rw [max_lt_iff]
    constructor
    · exact lt_of_le_of_lt (degree_C_mul_X_le _) (by norm_num)
    · exact lt_of_le_of_lt degree_C_le (by norm_num)
  have hp : p.Monic := by
    apply Monic.add_of_left (monic_X_pow 2)
    simpa using hdeg
  have hr : aeval a p = 0 := by
    dsimp [p]
    simp
    nlinarith
  obtain ⟨m, hm, -⟩ := exists_integer_of_is_root_of_monic hp hr
  change a = (m : ℚ) at hm
  have hm0 : 0 ≤ m := by exact_mod_cast (hm ▸ ha).le
  refine ⟨m.toNat, ?_⟩
  rw [← Int.cast_natCast, Int.toNat_of_nonneg hm0, ← hm]

theorem denominator_dvd_iff {r : ℚ} (hr : 0 < r) {t : ℕ} (ht : 0 < t) :
    r.den ∣ t ↔ ∃ z : ℕ, r = (z : ℚ) / t := by
  constructor
  · rintro ⟨m, rfl⟩
    have hn : 0 ≤ r.num := by exact Rat.num_nonneg.mpr hr.le
    refine ⟨r.num.toNat * m, ?_⟩
    rw [Nat.cast_mul, ← Int.cast_natCast (R := ℚ), Int.toNat_of_nonneg hn, Nat.cast_mul]
    have hm : (m : ℚ) ≠ 0 := by
      exact_mod_cast (show m ≠ 0 by rintro rfl; simp at ht)
    rw [mul_div_mul_right _ _ hm, Rat.num_div_den]
  · rintro ⟨z, rfl⟩
    simpa only [Rat.divInt_eq_div, Int.cast_natCast, Int.natCast_dvd_natCast] using
      (Rat.den_dvd (z : ℤ) (t : ℤ))

/-- Ordered increasingly, with the unique positive square root attached. -/
def StrictPairs (k : ℕ) :=
  {p : ℕ × ℕ × ℕ // 0 < p.1 ∧ 0 < p.2.2 ∧
    p.1 * p.2.1 = k ∧ p.2.1 = p.1 + p.2.2 ^ 2}

/-- Coordinates x and r=y/x on the positive branch of y²=x³-Dx. -/
def PositivePoints (D t : ℕ) :=
  {p : ℚ × ℚ // 0 < p.1 ∧ 0 < p.2 ∧
    p.2 ^ 2 = p.1 - (D : ℚ) / p.1 ∧ p.2.den ∣ t}

noncomputable def pairToPoint {D t : ℕ} (ht : 0 < t) :
    StrictPairs (D * t ^ 4) → PositivePoints D t := by
  rintro ⟨⟨a, b, z⟩, ha, hz, hab, hb⟩
  change 0 < a at ha
  change 0 < z at hz
  change a * b = D * t ^ 4 at hab
  change b = a + z ^ 2 at hb
  have hb0 : 0 < b := by omega
  have htq : (0 : ℚ) < t := by exact_mod_cast ht
  have hbq : (0 : ℚ) < b := by exact_mod_cast hb0
  refine ⟨((b : ℚ) / (t : ℚ)^2, (z : ℚ) / t), div_pos hbq (by positivity),
    div_pos (by exact_mod_cast hz) htq, ?_, ?_⟩
  · have habq : (a : ℚ) * b = D * (t : ℚ)^4 := by exact_mod_cast hab
    have hbq' : (b : ℚ) = a + (z : ℚ)^2 := by exact_mod_cast hb
    dsimp
    field_simp
    linear_combination -(b : ℚ) * hbq' - habq
  · exact (denominator_dvd_iff (div_pos (by exact_mod_cast hz) htq) ht).mpr ⟨z, rfl⟩

/-- The scaled gcd condition is encoded by the reduced denominator of r. -/
theorem positivePoint_has_pair {D t : ℕ} (hD : 0 < D) (ht : 0 < t)
    (p : PositivePoints D t) : ∃ q : StrictPairs (D * t ^ 4), pairToPoint ht q = p := by
  rcases p with ⟨⟨x, r⟩, hx, hr, heq, hden⟩
  change 0 < x at hx
  change 0 < r at hr
  change r ^ 2 = x - (D : ℚ) / x at heq
  change r.den ∣ t at hden
  obtain ⟨z, hz⟩ := (denominator_dvd_iff hr ht).mp hden
  have htq : (0 : ℚ) < t := by exact_mod_cast ht
  have hDq : (0 : ℚ) < D := by exact_mod_cast hD
  have hz0 : 0 < z := by
    by_contra! h
    have : z = 0 := by omega
    simp [this] at hz
    exact hr.ne' hz
  let a : ℚ := (D : ℚ) * (t : ℚ)^2 / x
  have ha : 0 < a := by dsimp [a]; positivity
  have hdiff : a + (z ^ 2 : ℕ) = (t : ℚ)^2 * x := by
    rw [hz] at heq
    dsimp [a]
    push_cast
    field_simp
    field_simp at heq
    linear_combination heq
  have hprod : a * (a + (z ^ 2 : ℕ)) = ((D * t ^ 4 : ℕ) : ℚ) := by
    rw [hdiff]
    dsimp [a]
    push_cast
    field_simp
  obtain ⟨m, hm⟩ := nat_of_positive_rational_factor ha hprod
  have hm0 : 0 < m := by exact_mod_cast (hm ▸ ha)
  have hmn : m * (m + z ^ 2) = D * t ^ 4 := by
    rw [← hm] at hprod
    exact_mod_cast hprod
  refine ⟨⟨(m, m + z ^ 2, z), hm0, hz0, hmn, rfl⟩, ?_⟩
  apply Subtype.ext
  apply Prod.ext
  · change ((m + z ^ 2 : ℕ) : ℚ) / (t : ℚ)^2 = x
    rw [Nat.cast_add, hm, hdiff]
    field_simp
  · exact hz.symm

theorem pairToPoint_injective {D t : ℕ} (ht : 0 < t) :
    Function.Injective (@pairToPoint D t ht) := by
  rintro ⟨⟨a, b, z⟩, _, _, _, ha⟩ ⟨⟨a', b', z'⟩, _, _, _, ha'⟩ h
  have htq : (0 : ℚ) < t := by exact_mod_cast ht
  have hbq := congrArg (fun p : PositivePoints D t => p.val.1) h
  have hzq := congrArg (fun p : PositivePoints D t => p.val.2) h
  change (b : ℚ) / (t : ℚ)^2 = (b' : ℚ) / (t : ℚ)^2 at hbq
  change (z : ℚ) / t = (z' : ℚ) / t at hzq
  have hb : b = b' := by
    exact_mod_cast (div_left_inj' (pow_ne_zero 2 htq.ne')).mp hbq
  have hz : z = z' := by
    exact_mod_cast (div_left_inj' htq.ne').mp hzq
  change b = a + z ^ 2 at ha
  change b' = a' + z' ^ 2 at ha'
  have heq : a = a' := by rw [hz, hb] at ha; omega
  subst a'; subst b'; subst z'
  rfl

noncomputable def strictPairsEquivPositivePoints {D t : ℕ} (hD : 0 < D) (ht : 0 < t) :
    StrictPairs (D * t ^ 4) ≃ PositivePoints D t :=
  Equiv.ofBijective (pairToPoint ht) ⟨pairToPoint_injective ht, positivePoint_has_pair hD ht⟩

/-- The affine isogeny equation and its exact reduced denominator. -/
theorem isogeny_coordinates {D t : ℕ} (p : PositivePoints D t) :
    let x := p.val.1
    let r := p.val.2
    let X := x - (D : ℚ) / x
    let Y := x * r * (1 + (D : ℚ) / x ^ 2)
    (x * r) ^ 2 = x ^ 3 - (D : ℚ) * x ∧
      Y ^ 2 = X ^ 3 + 4 * (D : ℚ) * X ∧ X.den = r.den ^ 2 := by
  rcases p with ⟨⟨x, r⟩, hx, _, h, _⟩
  change 0 < x at hx
  change r ^ 2 = x - (D : ℚ) / x at h
  dsimp
  constructor
  · rw [mul_pow, h]
    field_simp
  constructor
  · rw [mul_pow, mul_pow, h]
    field_simp
    ring
  · rw [← h, Rat.den_pow]


end DivPairsReferee

namespace DivPairsReferee

open Classical

noncomputable def admissible (k : ℕ) : Finset ℕ :=
  k.divisors.filter fun i => IsSquare (Nat.dist i (k / i))

noncomputable def increasing (k : ℕ) : Finset ℕ :=
  (admissible k).filter fun i => i < k / i

noncomputable def decreasing (k : ℕ) : Finset ℕ :=
  (admissible k).filter fun i => k / i < i

noncomputable def diagonal (k : ℕ) : Finset ℕ :=
  (admissible k).filter fun i => i = k / i

end DivPairsReferee


namespace DivPairsReferee

open Classical

private theorem factor_swap {k i : ℕ} (hi : i ∈ k.divisors) :
    k / i ∈ k.divisors ∧ k / (k / i) = i := by
  obtain ⟨hdiv, hk⟩ := Nat.mem_divisors.mp hi
  have hp := Nat.div_mul_cancel hdiv
  have hj : k / i ∣ k := ⟨i, hp.symm⟩
  have hpos : 0 < k / i := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, zero_mul] at hp
    exact hk hp.symm
  exact ⟨Nat.mem_divisors.mpr ⟨hj, hk⟩, Nat.div_eq_of_eq_mul_left hpos (by simpa [mul_comm] using hp.symm)⟩

private theorem swap_increasing {k i : ℕ} (hi : i ∈ increasing k) :
    k / i ∈ decreasing k := by
  obtain ⟨ha, hl⟩ := Finset.mem_filter.mp hi
  obtain ⟨hd, hs⟩ := Finset.mem_filter.mp ha
  obtain ⟨hj, he⟩ := factor_swap hd
  exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hj, by rwa [he, Nat.dist_comm]⟩,
    by rwa [he]⟩

private theorem swap_decreasing {k i : ℕ} (hi : i ∈ decreasing k) :
    k / i ∈ increasing k := by
  obtain ⟨ha, hl⟩ := Finset.mem_filter.mp hi
  obtain ⟨hd, hs⟩ := Finset.mem_filter.mp ha
  obtain ⟨hj, he⟩ := factor_swap hd
  exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hj, by rwa [he, Nat.dist_comm]⟩,
    by rwa [he]⟩

private theorem increasing_card_eq_decreasing (k : ℕ) :
    (increasing k).card = (decreasing k).card := by
  refine Finset.card_bij' (fun i _ => k / i) (fun i _ => k / i)
    (fun _ hi => swap_increasing hi) (fun _ hi => swap_decreasing hi) ?_ ?_
  all_goals
    intro i hi
    exact (factor_swap (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1).2

noncomputable def increasingEquivStrictPairs {k : ℕ} (hk : 0 < k) :
    {i // i ∈ increasing k} ≃ StrictPairs k := by
  refine Equiv.ofBijective (fun ⟨i, hi⟩ => ?_) ⟨?_, ?_⟩
  · have ha := (Finset.mem_filter.mp hi).1
    have hl := (Finset.mem_filter.mp hi).2
    have hd := (Finset.mem_filter.mp ha).1
    have hs := (Finset.mem_filter.mp ha).2
    have hp := Nat.div_mul_cancel (Nat.mem_divisors.mp hd).1
    have hi0 : 0 < i := by
      by_contra! hn
      rw [Nat.eq_zero_of_le_zero hn, mul_zero] at hp
      omega
    have hsqrt : (k / i - i).sqrt ^ 2 = k / i - i := by
      rw [Nat.dist_eq_sub_of_le hl.le] at hs
      obtain ⟨z, hz⟩ := hs
      rw [hz, Nat.sqrt_eq, pow_two]
    have hroot : 0 < (k / i - i).sqrt := by
      by_contra! h
      simp [Nat.eq_zero_of_le_zero h] at hsqrt
      omega
    exact ⟨(i, k / i, (k / i - i).sqrt), hi0, hroot, by simpa [mul_comm] using hp,
      by change k / i = i + (k / i - i).sqrt ^ 2; omega⟩
  · intro a b h
    exact Subtype.ext (congrArg (fun q : StrictPairs k => q.val.1) h)
  · rintro ⟨⟨i, j, z⟩, hi, hz, hp, he⟩
    change 0 < i at hi
    change 0 < z at hz
    change i * j = k at hp
    change j = i + z ^ 2 at he
    have hj : k / i = j := Nat.div_eq_of_eq_mul_left hi (by simpa [mul_comm] using hp.symm)
    have hs : k / i - i = z * z := by rw [hj, he, Nat.add_sub_cancel_left, pow_two]
    have hl : i < k / i := by
      rw [hj, he]
      have : 0 < z ^ 2 := by positivity
      omega
    have hm : i ∈ increasing k := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ?_, ?_⟩, hl⟩
      · exact ⟨⟨j, hp.symm⟩, hk.ne'⟩
      · exact ⟨z, (Nat.dist_eq_sub_of_le hl.le).trans hs⟩
    refine ⟨⟨i, hm⟩, Subtype.ext ?_⟩
    change (i, k / i, (k / i - i).sqrt) = (i, j, z)
    rw [hs, Nat.sqrt_eq, hj]

theorem ordered_count {k : ℕ} (hk : 0 < k) :
    OMA.S_oeis_a397656.b k = 2 * Nat.card (StrictPairs k) + if IsSquare k then 1 else 0 := by
  have h₁ := Finset.card_filter_add_card_filter_not (s := admissible k) (p := fun i => i < k / i)
  have h₂ := Finset.card_filter_add_card_filter_not
    (s := (admissible k).filter fun i => ¬ i < k / i) (p := fun i => k / i < i)
  have hm : ((admissible k).filter fun i => ¬ i < k / i).filter (fun i => k / i < i)
      = decreasing k := by
    ext i
    simp only [decreasing, Finset.mem_filter]
    exact ⟨fun ⟨⟨h, _⟩, hl⟩ => ⟨h, hl⟩, fun ⟨h, hl⟩ => ⟨⟨h, by omega⟩, hl⟩⟩
  have hd : ((admissible k).filter fun i => ¬ i < k / i).filter (fun i => ¬ k / i < i)
      = diagonal k := by
    ext i
    simp only [diagonal, Finset.mem_filter]
    exact ⟨fun ⟨⟨h, h₁⟩, h₂⟩ => ⟨h, by omega⟩, fun ⟨h, he⟩ => ⟨⟨h, by omega⟩, by omega⟩⟩
  rw [hm, hd, ← increasing_card_eq_decreasing] at h₂
  have hc : Nat.card (StrictPairs k) = (increasing k).card := by
    rw [← Nat.card_congr (increasingEquivStrictPairs hk), Nat.card_eq_fintype_card,
      Fintype.card_coe]
  have hdiag : (diagonal k).card = if IsSquare k then 1 else 0 := by
    by_cases hs : IsSquare k
    · obtain ⟨z, hz⟩ := hs
      rw [if_pos ⟨z, hz⟩]
      have hz0 : 0 < z := by
        by_contra! h
        simp [Nat.eq_zero_of_le_zero h] at hz
        omega
      have hsing : diagonal k = {z} := by
        ext i
        simp only [diagonal, admissible, Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨hi, _⟩, he⟩
          have hp := Nat.div_mul_cancel (Nat.mem_divisors.mp hi).1
          rw [← he, hz] at hp
          nlinarith
        · intro he
          subst i
          have hq := Nat.div_eq_of_eq_mul_left hz0 hz
          exact ⟨⟨Nat.mem_divisors.mpr ⟨⟨z, hz⟩, hk.ne'⟩, by simp [hq]⟩, hq.symm⟩
      simp [hsing]
    · rw [if_neg hs, Finset.card_eq_zero]
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      obtain ⟨ha, he⟩ := Finset.mem_filter.mp hi
      have hp := Nat.div_mul_cancel (Nat.mem_divisors.mp (Finset.mem_filter.mp ha).1).1
      rw [← he] at hp
      exact hs ⟨i, hp.symm⟩
  change (admissible k).card = _
  change (increasing k).card + _ = _ at h₁
  rw [hc, ← hdiag]
  omega

theorem ordered_count_points {D t : ℕ} (hD : 0 < D) (ht : 0 < t) :
    OMA.S_oeis_a397656.b (D * t ^ 4) =
      2 * Nat.card (PositivePoints D t) + if IsSquare (D * t ^ 4) then 1 else 0 := by
  rw [ordered_count (by positivity), Nat.card_congr (strictPairsEquivPositivePoints hD ht)]


end DivPairsReferee

namespace DivPairsReferee

open Classical

/-- Arithmetic inputs to denominator selection. Index zero uses the denominator
sentinel zero, corresponding to the identity. The extra family allows the
nontrivial torsion translate, or can have empty index type. -/
structure DenominatorData (Extra : Type) where
  base : ℕ → ℕ
  extra : Extra → ℕ
  rank : ℕ → ℕ
  cutoff : ℕ
  base_zero : base 0 = 0
  base_pos : ∀ ⦃j⦄, 0 < j → 0 < base j
  base_one : base 1 = 1
  base_integral : ∀ ⦃j⦄, base j = 1 → j = 1
  extra_nonintegral : ∀ j, extra j ≠ 1
  rank_spec : ∀ ⦃p⦄, p.Prime → ∀ j, p ∣ base j ↔ rank p ∣ j
  primitive : ∀ ⦃j⦄, cutoff < j →
    ∃ p, p.Prime ∧ p ∣ base j ∧ ∀ i, 0 < i → i < j → ¬ p ∣ base i
  extra_exclusion : ∀ ⦃p ℓ⦄, p.Prime → ℓ.Prime → 2 < ℓ → p ∣ base ℓ →
    ∀ j, ¬ p ∣ extra j

def DenominatorData.denom {Extra : Type} (A : DenominatorData Extra) : ℕ ⊕ Extra → ℕ :=
  Sum.elim A.base A.extra

private theorem large_primes (r N : ℕ) :
    ∃ s : Finset ℕ, s.card = r ∧ ∀ j ∈ s, j.Prime ∧ N < j := by
  induction r generalizing N with
  | zero => exact ⟨∅, rfl, by simp⟩
  | succ r ih =>
    obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes (N + 1)
    obtain ⟨s, hc, hs⟩ := ih p
    have hnot : p ∉ s := fun h => (lt_irrefl p) (hs p h).2
    refine ⟨insert p s, by rw [Finset.card_insert_of_notMem hnot, hc], ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact ⟨hprime, by omega⟩
    · exact ⟨(hs j hj).1, by have := (hs j hj).2; omega⟩

private theorem prime_dvd_finset_lcm {p : ℕ} (hp : p.Prime) (s : Finset ℕ) (B : ℕ → ℕ) :
    p ∣ s.lcm B ↔ ∃ j ∈ s, p ∣ B j := by
  induction s using Finset.induction_on with
  | empty => simp [hp.not_dvd_one]
  | insert j s hj ih =>
    simp [Finset.lcm_insert, lcm_eq_nat_lcm, hp.dvd_lcm, ih]

private theorem DenominatorData.rank_at_prime_index {Extra : Type} (A : DenominatorData Extra)
    {p ℓ : ℕ} (hp : p.Prime) (hℓ : ℓ.Prime) (hd : p ∣ A.base ℓ) : A.rank p = ℓ := by
  rcases (Nat.dvd_prime hℓ).mp ((A.rank_spec hp ℓ).mp hd) with h | h
  · have h₁ := (A.rank_spec hp 1).mpr (by simp [h])
    rw [A.base_one] at h₁
    exact (hp.not_dvd_one h₁).elim
  · exact h

private theorem DenominatorData.rank_at_primitive {Extra : Type} (A : DenominatorData Extra)
    {p j : ℕ} (hp : p.Prime) (hj : 0 < j) (hd : p ∣ A.base j)
    (hfresh : ∀ i, 0 < i → i < j → ¬ p ∣ A.base i) : A.rank p = j := by
  have hdiv := (A.rank_spec hp j).mp hd
  have hle := Nat.le_of_dvd hj hdiv
  have hpos : 0 < A.rank p := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, zero_dvd_iff] at hdiv
    omega
  by_contra hne
  exact hfresh _ hpos (lt_of_le_of_ne hle hne) ((A.rank_spec hp _).mpr dvd_rfl)

theorem DenominatorData.select {Extra : Type} (A : DenominatorData Extra) (r : ℕ) :
    ∃ t : ℕ, 0 < t ∧ Nat.card {i : ℕ ⊕ Extra // A.denom i ∣ t} = r + 1 := by
  let N := max A.cutoff 2
  obtain ⟨s, hs, hprime⟩ := large_primes r N
  have hcut : ∀ j ∈ s, A.cutoff < j := fun j hj => lt_of_le_of_lt (le_max_left _ _) (hprime j hj).2
  have htwo : ∀ j ∈ s, 2 < j := fun j hj => lt_of_le_of_lt (le_max_right _ _) (hprime j hj).2
  let t := s.lcm A.base
  have ht : 0 < t := by
    apply Nat.pos_of_ne_zero
    exact Finset.lcm_ne_zero_iff.mpr fun j hj => (A.base_pos (by have := htwo j hj; omega)).ne'
  have hsupport : ∀ ⦃p⦄, p.Prime → p ∣ t → ∃ ℓ ∈ s, p ∣ A.base ℓ :=
    fun _ hp hd => (prime_dvd_finset_lcm hp s A.base).mp hd
  have hbase : ∀ j, A.base j ∣ t ↔ j ∈ insert 1 s := by
    intro j
    constructor
    · intro hd
      have hj : 0 < j := by
        by_contra! h
        rw [Nat.eq_zero_of_le_zero h, A.base_zero, zero_dvd_iff] at hd
        omega
      by_cases hlarge : A.cutoff < j
      · obtain ⟨p, hp, hb, hfresh⟩ := A.primitive hlarge
        obtain ⟨ℓ, hℓ, hbℓ⟩ := hsupport hp (hb.trans hd)
        have he := (A.rank_at_primitive hp hj hb hfresh).symm.trans
          (A.rank_at_prime_index hp (hprime ℓ hℓ).1 hbℓ)
        exact Finset.mem_insert_of_mem (he ▸ hℓ)
      · have hone : A.base j = 1 := by
          by_contra h
          obtain ⟨p, hp, hb⟩ := Nat.exists_prime_and_dvd h
          obtain ⟨ℓ, hℓ, hbℓ⟩ := hsupport hp (hb.trans hd)
          have hv := (A.rank_spec hp j).mp hb
          rw [A.rank_at_prime_index hp (hprime ℓ hℓ).1 hbℓ] at hv
          have := Nat.le_of_dvd hj hv
          have := hcut ℓ hℓ
          omega
        simp [A.base_integral hone]
    · intro hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · simp [A.base_one]
      · exact Finset.dvd_lcm hj
  have hextra : ∀ j, ¬ A.extra j ∣ t := by
    intro j hd
    obtain ⟨p, hp, hb⟩ := Nat.exists_prime_and_dvd (A.extra_nonintegral j)
    obtain ⟨ℓ, hℓ, hbℓ⟩ := hsupport hp (hb.trans hd)
    exact A.extra_exclusion hp (hprime ℓ hℓ).1 (htwo ℓ hℓ) hbℓ j hb
  let e : {i : ℕ ⊕ Extra // A.denom i ∣ t} ≃ {j // j ∈ insert 1 s} :=
    { toFun := fun ⟨i, hi⟩ => match i with
        | .inl j => ⟨j, (hbase j).mp hi⟩
        | .inr j => (hextra j hi).elim
      invFun := fun ⟨j, hj⟩ => ⟨.inl j, (hbase j).mpr hj⟩
      left_inv := by rintro ⟨j | j, hj⟩; exacts [rfl, (hextra j hj).elim]
      right_inv := fun _ => rfl }
  refine ⟨t, ht, ?_⟩
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe,
    Finset.card_insert_of_notMem (show 1 ∉ s from fun h => by have := htwo 1 h; omega), hs]

/-- The local-kernel condition gives the rank of apparition even if a prime
never divides a positive-index denominator (the order is then zero). -/
theorem rank_from_subgroup {G : Type*} [AddCommGroup G]
    (U : AddSubgroup G) (Q : G) (j : ℕ) :
    j • Q ∈ U ↔ addOrderOf (QuotientAddGroup.mk' U Q) ∣ j := by
  rw [addOrderOf_dvd_iff_nsmul_eq_zero, ← map_nsmul]
  exact (QuotientAddGroup.eq_zero_iff _).symm

/-- A nonzero 2-torsion class survives all translates of a point whose order
in the quotient is odd. -/
theorem odd_order_translate {G : Type*} [AddCommGroup G]
    {U : AddSubgroup G} {Q T : G} {ℓ : ℕ} (hℓ : Odd ℓ)
    (hQ : ℓ • Q ∈ U) (hT : T ∉ U) (h₂ : 2 • T = 0) (j : ℕ) :
    j • Q + T ∉ U := by
  let f := QuotientAddGroup.mk' U
  have hq : ℓ • f Q = 0 := by
    rw [← map_nsmul]
    exact (QuotientAddGroup.eq_zero_iff _).mpr hQ
  have ht : f T ≠ 0 := fun h => hT ((QuotientAddGroup.eq_zero_iff _).mp h)
  have htwo : 2 • f T = 0 := by rw [← map_nsmul, h₂, map_zero]
  have hodd : ℓ • f T = f T := by
    obtain ⟨m, hm⟩ := hℓ
    have hz : (2 * m) • f T = 0 := by
      calc
        (2 * m) • f T = m • (2 • f T) := by rw [← mul_nsmul, Nat.mul_comm]
        _ = 0 := by simp [htwo]
    rw [hm, add_nsmul, hz, one_nsmul, zero_add]
  intro h
  have hzero : j • f Q + f T = 0 := by
    rw [← map_nsmul, ← map_add]
    exact (QuotientAddGroup.eq_zero_iff _).mpr h
  have hmul := congrArg (fun x => ℓ • x) hzero
  rw [nsmul_add, smul_comm ℓ j, hq, nsmul_zero, zero_add, hodd, nsmul_zero] at hmul
  exact ht hmul


end DivPairsReferee

namespace DivPairsReferee

open Classical

private theorem square_scaled_iff {D t : ℕ} (ht : 0 < t) :
    IsSquare (D * t ^ 4) ↔ IsSquare D := by
  constructor
  · rintro ⟨z, h⟩
    apply Rat.isSquare_natCast_iff.mp
    refine ⟨(z : ℚ) / (t : ℚ)^2, ?_⟩
    have htq : (0 : ℚ) < t := by exact_mod_cast ht
    have hq : (D : ℚ) * (t : ℚ)^4 = (z : ℚ) * (z : ℚ) := by exact_mod_cast h
    field_simp
    linear_combination hq
  · rintro ⟨z, rfl⟩
    exact ⟨z * t ^ 2, by ring⟩

private theorem divisors_two : (2 : ℕ).divisors = {1, 2} := by decide
private theorem divisors_three : (3 : ℕ).divisors = {1, 3} := by decide
private theorem divisors_225 : (225 : ℕ).divisors = {1, 3, 5, 9, 15, 25, 45, 75, 225} := by decide

theorem count_one : OMA.S_oeis_a397656.b 1 = 1 := by
  decide

theorem count_three : OMA.S_oeis_a397656.b 3 = 0 := by
  norm_num [OMA.S_oeis_a397656.b, divisors_three, Nat.dist]

theorem unique_integral_2 : Nat.card (PositivePoints 2 1) = 1 := by
  have h : increasing 2 = {1} := by
    simp only [increasing, admissible, divisors_two, Finset.filter_insert, Finset.filter_singleton]
    norm_num [Nat.dist]
    decide
  rw [← Nat.card_congr (strictPairsEquivPositivePoints (D := 2) (t := 1)
    (by decide) (by decide)), ← Nat.card_congr (increasingEquivStrictPairs (by decide)),
    Nat.card_eq_fintype_card, Fintype.card_coe]
  simpa using congrArg Finset.card h

theorem unique_integral_225 : Nat.card (PositivePoints 225 1) = 1 := by
  have h : increasing 225 = {9} := by
    simp only [increasing, admissible, divisors_225, Finset.filter_insert, Finset.filter_singleton]
    norm_num [Nat.dist]
    decide
  rw [← Nat.card_congr (strictPairsEquivPositivePoints (D := 225) (t := 1)
    (by decide) (by decide)), ← Nat.card_congr (increasingEquivStrictPairs (by decide)),
    Nat.card_eq_fintype_card, Fintype.card_coe]
  simpa using congrArg Finset.card h

/-- Enumerating the exact positive rational points by filtered denominator
indices transfers the arithmetic selection theorem to A397224. -/
theorem curve_range_of_denominators {D : ℕ} (hD : 0 < D) {Extra : Type}
    (A : DenominatorData Extra)
    (enumerate : ∀ t : ℕ, 0 < t →
      PositivePoints D t ≃ {i : ℕ ⊕ Extra // A.denom i ∣ t})
    (r : ℕ) :
    ∃ t : ℕ, 0 < t ∧ OMA.S_oeis_a397656.b (D * t ^ 4) =
      2 * (r + 1) + if IsSquare D then 1 else 0 := by
  obtain ⟨t, ht, hc⟩ := A.select r
  refine ⟨t, ht, ?_⟩
  rw [ordered_count_points hD ht, Nat.card_congr (enumerate t ht), hc]
  simp [square_scaled_iff ht]

/-- The exact A397656 target follows from the two explicitly stated curve
enumerations and their denominator data. -/
theorem main_of_curve_inputs
    (A₂ : DenominatorData Empty) (A₂₂₅ : DenominatorData ℕ)
    (e₂ : ∀ t : ℕ, 0 < t →
      PositivePoints 2 t ≃ {i : ℕ ⊕ Empty // A₂.denom i ∣ t})
    (e₂₂₅ : ∀ t : ℕ, 0 < t →
      PositivePoints 225 t ≃ {i : ℕ ⊕ ℕ // A₂₂₅.denom i ∣ t}) :
    ∀ n : ℕ, ∃ k : ℕ, 1 ≤ k ∧ OMA.S_oeis_a397656.b k = n := by
  intro n
  by_cases hn : n < 2
  · interval_cases n
    · exact ⟨3, by decide, count_three⟩
    · exact ⟨1, by decide, count_one⟩
  let r := (n - 2) / 2
  by_cases hpar : n % 2 = 0
  · obtain ⟨t, ht, he⟩ := curve_range_of_denominators (by decide : 0 < 2) A₂ e₂ r
    refine ⟨2 * t ^ 4, Nat.succ_le_of_lt (by positivity), ?_⟩
    have hs : ¬ IsSquare (2 : ℕ) := by norm_num
    rw [he, if_neg hs, add_zero]
    dsimp [r]
    omega
  · obtain ⟨t, ht, he⟩ := curve_range_of_denominators (by decide : 0 < 225) A₂₂₅ e₂₂₅ r
    refine ⟨225 * t ^ 4, Nat.succ_le_of_lt (by positivity), ?_⟩
    have hs : IsSquare (225 : ℕ) := by norm_num
    rw [he, if_pos hs]
    dsimp [r]
    omega


end DivPairsReferee

end

-- Source: jobs/r5-elliptic/CurveArithmetic.lean
section

/-! Fixed-curve calculations for the A397656 argument. -/

namespace DivPairsCurve

open WeierstrassCurve WeierstrassCurve.Affine

/-- The model `y² = x³ + a*x² + c*x`. -/
def model {R : Type*} [Zero R] (a c : R) : Affine R :=
  ⟨0, a, 0, c, 0⟩

theorem equation_model {R : Type*} [CommRing R] (a c x y : R) :
    (model a c).Equation x y ↔ y ^ 2 = x ^ 3 + a * x ^ 2 + c * x := by
  rw [Affine.equation_iff]
  simp [model]

theorem discriminant_model {R : Type*} [CommRing R] (a c : R) :
    (model a c).Δ = 16 * c ^ 2 * (a ^ 2 - 4 * c) := by
  simp [model, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

abbrev E (D : ℕ) : Affine ℚ := model 0 (-(D : ℚ))
abbrev F (D : ℕ) : Affine ℚ := model 0 (4 * (D : ℚ))

theorem E_discriminant_ne_zero {D : ℕ} (hD : 0 < D) : (E D).Δ ≠ 0 := by
  have hd : (0 : ℚ) < D := by exact_mod_cast hD
  have h : 0 < (E D).Δ := by
    unfold E
    rw [discriminant_model]
    simp only [zero_pow (by decide : 2 ≠ 0), mul_neg, sub_neg_eq_add, zero_add, neg_sq]
    positivity
  exact h.ne'

theorem F_discriminant_ne_zero {D : ℕ} (hD : 0 < D) : (F D).Δ ≠ 0 := by
  have hd : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  simp [F, discriminant_model, hd]

noncomputable def affine {W : Affine ℚ} (hW : W.Δ ≠ 0) (x y : ℚ)
    (h : W.Equation x y) : W.Point :=
  .some x y (Affine.equation_iff_nonsingular_of_Δ_ne_zero hW |>.mp h)

noncomputable def xCoord {W : Affine ℚ} : W.Point → ℚ
  | .zero => 0
  | .some x _ _ => x

noncomputable def P₂ : (E 2).Point :=
  affine (E_discriminant_ne_zero (by decide)) 2 2 (by norm_num [E, equation_model])
noncomputable def P₂₂₅ : (E 225).Point :=
  affine (E_discriminant_ne_zero (by decide)) 25 100 (by norm_num [E, equation_model])
noncomputable def S : (E 225).Point :=
  affine (E_discriminant_ne_zero (by decide)) 15 0 (by norm_num [E, equation_model])
noncomputable def Q₂ : (F 2).Point :=
  affine (F_discriminant_ne_zero (by decide)) 1 3 (by rw [F, equation_model]; norm_num)
noncomputable def Q₂₂₅ : (F 225).Point :=
  affine (F_discriminant_ne_zero (by decide)) 16 136 (by rw [F, equation_model]; norm_num)
noncomputable def T : (F 225).Point :=
  affine (F_discriminant_ne_zero (by decide)) 0 0 (by norm_num [F, equation_model, model])

theorem torsion_S : S ≠ 0 ∧ 2 • S = 0 := by
  refine ⟨Affine.Point.some_ne_zero _, ?_⟩
  rw [two_nsmul]
  unfold S affine
  apply Affine.Point.add_self_of_Y_eq
  norm_num [Affine.negY, E, model]

theorem torsion_T : T ≠ 0 ∧ 2 • T = 0 := by
  refine ⟨Affine.Point.some_ne_zero _, ?_⟩
  rw [two_nsmul]
  unfold T affine
  apply Affine.Point.add_self_of_Y_eq
  norm_num [Affine.negY, F, model]

theorem translate_P225_x : xCoord (P₂₂₅ + S) = 60 := by
  unfold P₂₂₅ S affine
  rw [Affine.Point.add_of_X_ne (by norm_num : (25 : ℚ) ≠ 15)]
  norm_num [xCoord, Affine.slope, E, model]

theorem translate_P225_ne_zero : P₂₂₅ + S ≠ 0 := by
  intro h
  have hx := translate_P225_x
  rw [h] at hx
  norm_num [xCoord, Affine.Point.zero_def] at hx

theorem double_x {a c : ℚ} {x y : ℚ} (h : (model a c).Nonsingular x y) (hy : y ≠ 0) :
    xCoord (2 • (Affine.Point.some x y h)) = ((x ^ 2 - c) / (2 * y)) ^ 2 := by
  rw [two_nsmul, Affine.Point.add_self_of_Y_ne (by
    simpa [Affine.negY, model] using (show y ≠ -y by intro he; apply hy; linarith))]
  have he := (equation_model a c x y).mp h.1
  simp [xCoord, Affine.slope, Affine.negY, model, show y ≠ -y by intro h; apply hy; linarith]
  field_simp
  linear_combination -(16 * a + 32 * x) * he

theorem double_x_square {a c : ℚ} (P : (model a c).Point) :
    IsSquare (xCoord (2 • P)) := by
  cases P with
  | zero => simp [xCoord, ← Affine.Point.zero_def]
  | some x y h =>
    by_cases hy : y = 0
    · subst y
      rw [two_nsmul, Affine.Point.add_self_of_Y_eq (by simp [Affine.negY, model])]
      simp [xCoord]
    · rw [double_x h hy]
      exact ⟨_, pow_two _⟩

theorem translate_P225_not_double (P : (E 225).Point) : 2 • P ≠ P₂₂₅ + S := by
  intro h
  have hx := (congrArg (fun R : (E 225).Point => xCoord R) h).trans translate_P225_x
  exact (show ¬ IsSquare (60 : ℚ) by norm_num)
    (hx ▸ double_x_square (a := 0) (c := -(225 : ℚ)) P)

theorem double_P225_shifted_square {x y : ℚ} (h : (E 225).Nonsingular x y) (hy : y ≠ 0) :
    IsSquare (xCoord (2 • (Affine.Point.some x y h)) - 15) := by
  change IsSquare (xCoord (2 • (Affine.Point.some x y
    (W' := model (0 : ℚ) (-(225 : ℚ))) h)) - 15)
  rw [double_x (a := 0) (c := -(225 : ℚ)) h hy]
  refine ⟨((x - 15) ^ 2 - 450) / (2 * y), ?_⟩
  have he : y ^ 2 = x ^ 3 - 225 * x := by
    have h' := h.1
    rw [E, equation_model] at h'
    push_cast at h'
    simpa [sub_eq_add_neg] using h'
  field_simp
  linear_combination -60 * he

theorem P225_not_double (P : (E 225).Point) : 2 • P ≠ P₂₂₅ := by
  have hP : P₂₂₅ ≠ 0 := Affine.Point.some_ne_zero _
  cases P with
  | zero => simpa [← Affine.Point.zero_def] using hP.symm
  | some x y h =>
    by_cases hy : y = 0
    · subst y
      rw [two_nsmul, Affine.Point.add_self_of_Y_eq (by simp [Affine.negY, E, model])]
      exact hP.symm
    · intro hh
      have hx := congrArg (fun R : (E 225).Point => xCoord R - 15) hh
      have hs := hx ▸ double_P225_shifted_square h hy
      change IsSquare ((25 : ℚ) - 15) at hs
      norm_num at hs

/-- Number of affine solutions, with the projective point at infinity added. -/
def reductionOrder (p : ℕ) [NeZero p] (D : ZMod p) : ℕ :=
  1 + (Finset.univ.filter
    (fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 - D * xy.1)).card

theorem reduction_orders :
    reductionOrder 3 2 = 4 ∧ reductionOrder 5 2 = 10 ∧
    reductionOrder 7 225 = 8 ∧ reductionOrder 11 225 = 12 := by decide

theorem reduction_discriminants :
    (model (0 : ZMod 3) (-2)).Δ ≠ 0 ∧ (model (0 : ZMod 5) (-2)).Δ ≠ 0 ∧
    (model (0 : ZMod 7) (-225)).Δ ≠ 0 ∧ (model (0 : ZMod 11) (-225)).Δ ≠ 0 := by decide

private theorem fourth_mod16 : ∀ u : ZMod 16, u ^ 4 = 0 ∨ u ^ 4 = 1 := by decide

private theorem quartic_residues_mod16 :
    ∀ d e w : ZMod 16,
      (d, e) ∈ ({(3, 5), (13, 11), (5, 3), (11, 13),
        (3, 12), (6, 6), (15, 12), (14, 14)} : Finset (ZMod 16 × ZMod 16)) →
      d ≠ w ^ 2 ∧ e ≠ w ^ 2 ∧ d + e ≠ w ^ 2 := by decide

/-- The eight excluded descent classes, given by their coefficient pairs modulo 16. -/
theorem quartic_mod16 {d e u v w : ZMod 16}
    (hd : (d, e) ∈ ({(3, 5), (13, 11), (5, 3), (11, 13),
      (3, 12), (6, 6), (15, 12), (14, 14)} : Finset (ZMod 16 × ZMod 16)))
    (huv : u ^ 4 ≠ 0 ∨ v ^ 4 ≠ 0) :
    d * u ^ 4 + e * v ^ 4 ≠ w ^ 2 := by
  obtain ⟨hd, he, hsum⟩ := quartic_residues_mod16 d e w hd
  rcases fourth_mod16 u with hu | hu <;> rcases fourth_mod16 v with hv | hv
  · simp [hu, hv] at huv
  · simpa [hu, hv] using he
  · simpa [hu, hv] using hd
  · simpa [hu, hv] using hsum

theorem positive_quartic_mod27 {d u v w : ZMod 27}
    (hu : u ^ 4 = 0) (hv : 18 * v ^ 4 = 18) : d * u ^ 4 + 18 * v ^ 4 ≠ w ^ 2 := by
  have h : ∀ w : ZMod 27, 18 ≠ w ^ 2 := by decide
  simpa [hu, hv] using h w


end DivPairsCurve

namespace DivPairsCurve

private theorem fourth_mod16_nonzero_of_odd (u : ℤ) (hu : ¬ (2 : ℤ) ∣ u) :
    (u : ZMod 16) ^ 4 ≠ 0 := by
  intro h
  let f := ZMod.castHom (show 2 ∣ (16 : ℕ) by decide) (ZMod 2)
  have hs : (u : ZMod 2) ^ 4 = 0 := by simpa [f, map_pow] using congrArg f h
  have hz : (u : ZMod 2) = 0 := by
    by_contra hne
    exact pow_ne_zero _ hne hs
  exact hu ((ZMod.intCast_zmod_eq_zero_iff_dvd u 2).mp hz)

theorem excluded_descent_classes_mod16 (d u v w : ℤ)
    (hclass : d ∈ ({3, -3, 5, -5} : Finset ℤ))
    (huv : ¬ ((2 : ℤ) ∣ u ∧ (2 : ℤ) ∣ v)) :
    d * u ^ 4 + (-225 / d) * v ^ 4 ≠ w ^ 2 := by
  have hc : ((d : ZMod 16), ((-225 / d : ℤ) : ZMod 16)) ∈
      ({(3, 5), (13, 11), (5, 3), (11, 13),
        (3, 12), (6, 6), (15, 12), (14, 14)} : Finset (ZMod 16 × ZMod 16)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hclass
    rcases hclass with rfl | rfl | rfl | rfl <;> decide
  have hv : (u : ZMod 16) ^ 4 ≠ 0 ∨ (v : ZMod 16) ^ 4 ≠ 0 := by
    by_cases hu : (2 : ℤ) ∣ u
    · exact Or.inr (fourth_mod16_nonzero_of_odd v (fun hd => huv ⟨hu, hd⟩))
    · exact Or.inl (fourth_mod16_nonzero_of_odd u hu)
  intro h
  have hm := congrArg (fun a : ℤ => (a : ZMod 16)) h
  push_cast at hm
  exact quartic_mod16 hc hv hm

theorem excluded_dual_classes_mod16 (d u v w : ℤ)
    (hclass : d ∈ ({3, 6, 15, 30} : Finset ℤ))
    (huv : ¬ ((2 : ℤ) ∣ u ∧ (2 : ℤ) ∣ v)) :
    d * u ^ 4 + (900 / d) * v ^ 4 ≠ w ^ 2 := by
  have hc : ((d : ZMod 16), ((900 / d : ℤ) : ZMod 16)) ∈
      ({(3, 5), (13, 11), (5, 3), (11, 13),
        (3, 12), (6, 6), (15, 12), (14, 14)} : Finset (ZMod 16 × ZMod 16)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hclass
    rcases hclass with rfl | rfl | rfl | rfl <;> decide
  have hv : (u : ZMod 16) ^ 4 ≠ 0 ∨ (v : ZMod 16) ^ 4 ≠ 0 := by
    by_cases hu : (2 : ℤ) ∣ u
    · exact Or.inr (fourth_mod16_nonzero_of_odd v (fun hd => huv ⟨hu, hd⟩))
    · exact Or.inl (fourth_mod16_nonzero_of_odd u hu)
  intro h
  have hm := congrArg (fun a : ℤ => (a : ZMod 16)) h
  push_cast at hm
  exact quartic_mod16 hc hv hm

theorem excluded_dual_classes_mod27 (d u v w : ℤ) (hd : d = 2 ∨ d = 5)
    (huv : ¬ ((3 : ℤ) ∣ u ∧ (3 : ℤ) ∣ v)) :
    d * u ^ 4 + (900 / d) * v ^ 4 ≠ w ^ 2 := by
  intro he
  have hc3 : (((900 / d : ℤ) : ZMod 3)) = 0 := by rcases hd with rfl | rfl <;> decide
  have hd3 : (d : ZMod 3) = 2 := by rcases hd with rfl | rfl <;> decide
  have h3 := congrArg (fun a : ℤ => (a : ZMod 3)) he
  push_cast at h3
  rw [hc3, hd3, zero_mul, add_zero] at h3
  have hex : ∀ a b : ZMod 3, 2 * a ^ 4 = b ^ 2 → a = 0 := by decide
  have hu : (3 : ℤ) ∣ u := (ZMod.intCast_zmod_eq_zero_iff_dvd u 3).mp (hex _ _ h3)
  have hv : ¬ (3 : ℤ) ∣ v := fun h => huv ⟨hu, h⟩
  have hu27 : (u : ZMod 27) ^ 4 = 0 := by
    obtain ⟨k, rfl⟩ := hu
    push_cast
    rw [mul_pow, show (3 : ZMod 27)^4 = 0 by decide, zero_mul]
  let f := ZMod.castHom (show 3 ∣ (27 : ℕ) by decide) (ZMod 3)
  have htest : ∀ a : ZMod 27, f a ≠ 0 → 18 * a ^ 4 = 18 := by decide
  have hv27 : 18 * (v : ZMod 27)^4 = 18 := by
    apply htest
    intro h
    apply hv
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd v 3).mp (by simpa [f] using h)
  have hc27 : (((900 / d : ℤ) : ZMod 27)) = 18 := by rcases hd with rfl | rfl <;> decide
  have h27 := congrArg (fun a : ℤ => (a : ZMod 27)) he
  push_cast at h27
  rw [hc27] at h27
  exact positive_quartic_mod27 hu27 hv27 h27


end DivPairsCurve

namespace DivPairsCurve

open WeierstrassCurve WeierstrassCurve.Affine

theorem reduction_card (p : ℕ) [NeZero p] (D : ZMod p)
    (hΔ : (model 0 (-D)).Δ ≠ 0) :
    Nat.card (model 0 (-D)).Point = reductionOrder p D := by
  classical
  let s := Finset.univ.filter (fun xy : ZMod p × ZMod p =>
    xy.2 ^ 2 = xy.1 ^ 3 - D * xy.1)
  let e : {xy : ZMod p × ZMod p // (model 0 (-D)).Nonsingular xy.1 xy.2} ≃
      {xy // xy ∈ s} :=
    Equiv.subtypeEquivProp (by
      funext xy
      apply propext
      rw [← equation_iff_nonsingular_of_Δ_ne_zero hΔ, equation_model]
      simp [s, sub_eq_add_neg])
  rw [Nat.card_congr (model 0 (-D)).nonsingularPointEquiv]
  change Nat.card (Option {xy : ZMod p × ZMod p // (model 0 (-D)).Nonsingular xy.1 xy.2}) = _
  rw [Nat.card_congr (Equiv.optionCongr e), Nat.card_eq_fintype_card,
    Fintype.card_option, Fintype.card_coe]
  simp [reductionOrder, s, add_comm]

theorem exact_reduction_cards :
    Nat.card (model (0 : ZMod 3) (-2)).Point = 4 ∧
    Nat.card (model (0 : ZMod 5) (-2)).Point = 10 ∧
    Nat.card (model (0 : ZMod 7) (-225)).Point = 8 ∧
    Nat.card (model (0 : ZMod 11) (-225)).Point = 12 := by
  obtain ⟨h3, h5, h7, h11⟩ := reduction_discriminants
  obtain ⟨c3, c5, c7, c11⟩ := reduction_orders
  exact ⟨(reduction_card 3 2 h3).trans c3, (reduction_card 5 2 h5).trans c5,
    (reduction_card 7 225 h7).trans c7, (reduction_card 11 225 h11).trans c11⟩

/-- An affine point with x in square class d produces the integral descent
quartic after writing the square multiplier as a rational u/v. -/
theorem descent_quartic_witness {c d u v : ℤ} {x y : ℚ} (hdiv : d ∣ c)
    (hd : d ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0)
    (hx : x = (d : ℚ) * ((u : ℚ) / (v : ℚ)) ^ 2)
    (hy : y ^ 2 = x ^ 3 + (c : ℚ) * x) :
    ∃ w : ℤ, d * u ^ 4 + (c / d) * v ^ 4 = w ^ 2 := by
  have hdq : (d : ℚ) ≠ 0 := by exact_mod_cast hd
  have huq : (u : ℚ) ≠ 0 := by exact_mod_cast hu
  have hvq : (v : ℚ) ≠ 0 := by exact_mod_cast hv
  have hc : (c : ℚ) = (d : ℚ) * ((c / d : ℤ) : ℚ) := by
    exact_mod_cast (Int.mul_ediv_cancel' hdiv).symm
  rw [hx, hc] at hy
  have hrat : (d : ℚ) * (u : ℚ)^4 + ((c / d : ℤ) : ℚ) * (v : ℚ)^4 =
      (y * (v : ℚ)^3 / ((d : ℚ) * (u : ℚ)))^2 := by
    field_simp at hy ⊢
    linear_combination -hy
  have hs : IsSquare (d * u ^ 4 + (c / d) * v ^ 4) := by
    apply Rat.isSquare_intCast_iff.mp
    refine ⟨y * (v : ℚ)^3 / ((d : ℚ) * (u : ℚ)), ?_⟩
    push_cast
    simpa [pow_two] using hrat
  obtain ⟨w, he⟩ := hs
  exact ⟨w, by simpa [pow_two] using he⟩

private def avoidsSmallSquares (n : ℕ) : Prop := ¬ 4 ∣ n ∧ ¬ 9 ∣ n ∧ ¬ 25 ∣ n

private instance : DecidablePred avoidsSmallSquares := fun n => by
  unfold avoidsSmallSquares
  infer_instance

private theorem avoidsSmallSquares_of_squarefree {n : ℕ} (h : Squarefree n) :
    avoidsSmallSquares n := by
  have hs := Nat.squarefree_iff_prime_squarefree.mp h
  exact ⟨hs 2 (by decide), hs 3 (by decide), hs 5 (by decide)⟩

private theorem squarefree_divisors_225 :
    ((225 : ℕ).divisors.filter avoidsSmallSquares) = {1, 3, 5, 15} := by decide
set_option maxRecDepth 4096 in
private theorem squarefree_divisors_900 :
    ((900 : ℕ).divisors.filter avoidsSmallSquares) = {1, 2, 3, 5, 6, 10, 15, 30} := by decide

theorem negative_descent_candidates {d u v w : ℤ}
    (hdiv : d.natAbs ∣ 225) (hs : Squarefree d.natAbs) (hcop : IsCoprime u v)
    (he : d * u ^ 4 + (-225 / d) * v ^ 4 = w ^ 2) :
    d.natAbs = 1 ∨ d.natAbs = 15 := by
  have hm : d.natAbs ∈ ((225 : ℕ).divisors.filter avoidsSmallSquares) :=
    Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdiv, by decide⟩, avoidsSmallSquares_of_squarefree hs⟩
  simp only [squarefree_divisors_225, Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with h | h | h | h
  · exact Or.inl h
  · exfalso
    have hsq := Int.natAbs_eq_iff_sq_eq.mp (show d.natAbs = (3 : ℤ).natAbs from h)
    have hm : d ∈ ({3, -3, 5, -5} : Finset ℤ) := by
      have he : d = 3 ∨ d = -3 := by simpa using (sq_eq_sq_iff_eq_or_eq_neg.mp hsq)
      rcases he with he | he <;> simp [he]
    exact excluded_descent_classes_mod16 d u v w hm
      (fun ⟨hu, hv⟩ => (by decide : ¬ IsUnit (2 : ℤ)) (hcop.isUnit_of_dvd' hu hv)) he
  · exfalso
    have hsq := Int.natAbs_eq_iff_sq_eq.mp (show d.natAbs = (5 : ℤ).natAbs from h)
    have hm : d ∈ ({3, -3, 5, -5} : Finset ℤ) := by
      have he : d = 5 ∨ d = -5 := by simpa using (sq_eq_sq_iff_eq_or_eq_neg.mp hsq)
      rcases he with he | he <;> simp [he]
    exact excluded_descent_classes_mod16 d u v w hm
      (fun ⟨hu, hv⟩ => (by decide : ¬ IsUnit (2 : ℤ)) (hcop.isUnit_of_dvd' hu hv)) he
  · exact Or.inr h

theorem positive_descent_candidates {d u v w : ℤ} (hd : 0 < d)
    (hdiv : d.natAbs ∣ 900) (hs : Squarefree d.natAbs) (hcop : IsCoprime u v)
    (he : d * u ^ 4 + (900 / d) * v ^ 4 = w ^ 2) :
    d = 1 ∨ d = 10 := by
  have hm : d.natAbs ∈ ((900 : ℕ).divisors.filter avoidsSmallSquares) :=
    Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdiv, by decide⟩, avoidsSmallSquares_of_squarefree hs⟩
  have hc : (d.natAbs : ℤ) = d := Int.natAbs_of_nonneg hd.le
  have h2 : ¬ ((2 : ℤ) ∣ u ∧ (2 : ℤ) ∣ v) :=
    fun ⟨hu, hv⟩ => (by decide : ¬ IsUnit (2 : ℤ)) (hcop.isUnit_of_dvd' hu hv)
  have h3 : ¬ ((3 : ℤ) ∣ u ∧ (3 : ℤ) ∣ v) :=
    fun ⟨hu, hv⟩ => (by decide : ¬ IsUnit (3 : ℤ)) (hcop.isUnit_of_dvd' hu hv)
  simp only [squarefree_divisors_900, Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with h | h | h | h | h | h | h | h
  · exact Or.inl (by omega)
  · exact (excluded_dual_classes_mod27 d u v w (Or.inl (by omega)) h3 he).elim
  · exact (excluded_dual_classes_mod16 d u v w (by simp [show d = 3 by omega]) h2 he).elim
  · exact (excluded_dual_classes_mod27 d u v w (Or.inr (by omega)) h3 he).elim
  · exact (excluded_dual_classes_mod16 d u v w (by simp [show d = 6 by omega]) h2 he).elim
  · exact Or.inr (by omega)
  · exact (excluded_dual_classes_mod16 d u v w (by simp [show d = 15 by omega]) h2 he).elim
  · exact (excluded_dual_classes_mod16 d u v w (by simp [show d = 30 by omega]) h2 he).elim


end DivPairsCurve

namespace DivPairsCurve

open WeierstrassCurve WeierstrassCurve.Affine

theorem valuation_negative_iff_denominator_dvd (p : ℕ) [Fact p.Prime] (x : ℚ) :
    padicValRat p x < 0 ↔ p ∣ x.den := by
  constructor
  · intro hx
    by_contra h
    rw [padicValRat_def, padicValNat.eq_zero_of_not_dvd h, Nat.cast_zero, sub_zero] at hx
    omega
  · intro h
    have hp : p.Prime := Fact.out
    have hnum : ¬ (p : ℤ) ∣ x.num := by
      intro hd
      have hp1 : p ∣ 1 := by
        simpa [x.reduced.gcd_eq_one] using Nat.dvd_gcd (Int.ofNat_dvd_left.mp hd) h
      exact hp.not_dvd_one hp1
    rw [padicValRat_def, padicValInt.eq_zero_of_not_dvd hnum]
    have hpden := one_le_padicValNat_of_dvd x.den_nz h
    omega

/-- At a nonintegral point on a short integral model, doubling changes
the x-valuation by exactly the negative of twice the valuation of 2. -/
theorem nonintegral_double_x_valuation (p : ℕ) [Fact p.Prime] (c : ℤ)
    {x y : ℚ} (h : (model 0 (c : ℚ)).Nonsingular x y) (hx : padicValRat p x < 0) :
    padicValRat p (xCoord (2 • (Affine.Point.some x y h))) =
      padicValRat p x - 2 * padicValRat p (2 : ℚ) := by
  have hx₀ : x ≠ 0 := by rintro rfl; simp at hx
  have hc : 0 ≤ padicValRat p (c : ℚ) := by simp
  have hlt : padicValRat p (x ^ 2) < padicValRat p (c : ℚ) := by
    rw [padicValRat.pow]
    omega
  have hsum : x ^ 2 + (c : ℚ) ≠ 0 := by
    intro he
    have heq : x ^ 2 = -(c : ℚ) := eq_neg_of_add_eq_zero_left he
    have hv := congrArg (padicValRat p) heq
    rw [padicValRat.neg] at hv
    exact (ne_of_lt hlt) hv
  have hdiff : x ^ 2 - (c : ℚ) ≠ 0 := by
    intro he
    exact (ne_of_lt hlt) (congrArg (padicValRat p) (sub_eq_zero.mp he))
  have hplus : padicValRat p (x ^ 2 + (c : ℚ)) = padicValRat p (x ^ 2) := by
    by_cases hc₀ : (c : ℚ) = 0
    · simp [hc₀]
    · exact padicValRat.add_eq_of_lt hsum (pow_ne_zero _ hx₀) hc₀ hlt
  have hminus : padicValRat p (x ^ 2 - (c : ℚ)) = padicValRat p (x ^ 2) := by
    by_cases hc₀ : (c : ℚ) = 0
    · simp [hc₀]
    · rw [sub_eq_add_neg]
      exact padicValRat.add_eq_of_lt (by simpa [← sub_eq_add_neg] using hdiff)
        (pow_ne_zero _ hx₀) (neg_ne_zero.mpr hc₀) (by simpa using hlt)
  have heq : y ^ 2 = x * (x ^ 2 + (c : ℚ)) := by
    have he := (equation_model 0 (c : ℚ) x y).mp h.1
    linear_combination he
  have hy : y ≠ 0 := by
    rintro rfl
    simp [hx₀, hsum] at heq
  have hvy := congrArg (padicValRat p) heq
  rw [padicValRat.pow, padicValRat.mul hx₀ hsum, hplus, padicValRat.pow] at hvy
  rw [double_x h hy, padicValRat.pow, padicValRat.div hdiff (mul_ne_zero (by norm_num) hy),
    padicValRat.mul (by norm_num) hy, hminus, padicValRat.pow]
  omega

theorem nonintegral_double_x_valuation_two (c : ℤ) {x y : ℚ}
    (h : (model 0 (c : ℚ)).Nonsingular x y) (hx : padicValRat 2 x < 0) :
    padicValRat 2 (xCoord (2 • (Affine.Point.some x y h))) = padicValRat 2 x - 2 := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [nonintegral_double_x_valuation 2 c h hx]
  rw [show padicValRat 2 (2 : ℚ) = 1 by exact padicValRat.self (by decide)]
  omega


end DivPairsCurve

namespace DivPairsCurve

open WeierstrassCurve WeierstrassCurve.Affine Polynomial

/-- A nonvertical chord or tangent through two points with positive x
intersects the cubic at a third point with positive x. -/
theorem addX_positive {D : ℕ} (hD : 0 < D) {x₁ x₂ y₁ y₂ : ℚ}
    (h₁ : (E D).Equation x₁ y₁) (h₂ : (E D).Equation x₂ y₂)
    (hx₁ : 0 < x₁) (hx₂ : 0 < x₂)
    (hxy : ¬ (x₁ = x₂ ∧ y₁ = (E D).negY x₂ y₂)) :
    0 < (E D).addX x₁ x₂ ((E D).slope x₁ x₂ y₁ y₂) := by
  let ℓ := (E D).slope x₁ x₂ y₁ y₂
  let z := (E D).addX x₁ x₂ ℓ
  have hp : (E D).addPolynomial x₁ y₁ ℓ = -((X - C x₁) * (X - C x₂) * (X - C z)) :=
    addPolynomial_slope h₁ h₂ hxy
  rw [addPolynomial_eq, neg_inj, Cubic.prod_X_sub_C_eq, Cubic.toPoly_injective] at hp
  have hconst := congrArg Cubic.d hp
  have hlinear := congrArg Cubic.c hp
  simp [model] at hconst hlinear
  have hs : x₁ * x₂ * z = (x₁ * ℓ - y₁)^2 := by linear_combination hconst
  have hnonneg : 0 ≤ z := nonneg_of_mul_nonneg_right
    (hs ▸ sq_nonneg (x₁ * ℓ - y₁)) (mul_pos hx₁ hx₂)
  change 0 < z
  by_contra! h
  have hz : z = 0 := le_antisymm h hnonneg
  have hintercept : x₁ * ℓ - y₁ = 0 := by
    rw [hz, mul_zero] at hs
    exact (sq_eq_zero_iff.mp hs.symm)
  have hprod : 0 < x₁ * x₂ := mul_pos hx₁ hx₂
  have hDq : (0 : ℚ) < D := by exact_mod_cast hD
  rw [hz] at hlinear
  have hlin : x₁ * x₂ = -(D : ℚ) := by
    linear_combination -hlinear + 2 * ℓ * hintercept
  linarith

/-- The positive-x points together with infinity form a subgroup. This
algebraic formulation is enough for the proof and avoids a topology premise. -/
noncomputable def positiveSubgroup {D : ℕ} (hD : 0 < D) : AddSubgroup (E D).Point where
  carrier := {P | P = 0 ∨ 0 < xCoord P}
  zero_mem' := Or.inl rfl
  add_mem' := by
    intro P Q hP hQ
    change P = 0 ∨ 0 < xCoord P at hP
    change Q = 0 ∨ 0 < xCoord Q at hQ
    change P + Q = 0 ∨ 0 < xCoord (P + Q)
    rcases hP with rfl | hP
    · exact zero_add Q ▸ hQ
    rcases hQ with rfl | hQ
    · simpa using Or.inr hP
    cases P with
    | zero => simp [xCoord] at hP
    | some x₁ y₁ hp =>
      cases Q with
      | zero => simp [xCoord] at hQ
      | some x₂ y₂ hq =>
        by_cases hxy : x₁ = x₂ ∧ y₁ = (E D).negY x₂ y₂
        · exact Or.inl (Affine.Point.add_of_Y_eq hxy.1 hxy.2)
        · rw [Affine.Point.add_some hxy]
          exact Or.inr (addX_positive hD hp.1 hq.1 hP hQ hxy)
  neg_mem' := by
    intro P hP
    change P = 0 ∨ 0 < xCoord P at hP
    change -P = 0 ∨ 0 < xCoord (-P)
    rcases hP with rfl | hP
    · simp
    · cases P with
      | zero => simp [xCoord] at hP
      | some x y h =>
        rw [Affine.Point.neg_some]
        exact Or.inr hP


end DivPairsCurve

namespace DivPairsCurve

open WeierstrassCurve WeierstrassCurve.Affine

noncomputable def K {D : ℕ} (hD : 0 < D) : (E D).Point :=
  affine (E_discriminant_ne_zero hD) 0 0 (by simp [model])

theorem K_two_torsion {D : ℕ} (hD : 0 < D) : K hD ≠ 0 ∧ 2 • K hD = 0 := by
  refine ⟨Affine.Point.some_ne_zero _, ?_⟩
  rw [two_nsmul]
  apply Affine.Point.add_self_of_Y_eq
  simp [Affine.negY, model]

theorem translate_K_x {D : ℕ} (hD : 0 < D) {x y : ℚ} (h : (E D).Nonsingular x y)
    (hx : x ≠ 0) :
    xCoord (Affine.Point.some x y h + K hD) = -(D : ℚ) / x := by
  unfold K affine
  rw [Affine.Point.add_of_X_ne hx]
  simp only [xCoord, Affine.slope_of_X_ne hx, sub_zero, Affine.addX]
  have he := (equation_model (0 : ℚ) (-(D : ℚ)) x y).mp h.1
  simp [model]
  field_simp
  linear_combination he

/-- The two cosets are the positive subgroup and its translate by (0,0). -/
theorem positive_subgroup_two_cosets {D : ℕ} (hD : 0 < D) (P : (E D).Point) :
    P ∈ positiveSubgroup hD ∨ P + K hD ∈ positiveSubgroup hD := by
  cases P with
  | zero => exact Or.inl (positiveSubgroup hD).zero_mem
  | some x y h =>
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · right
      apply Or.inr
      rw [translate_K_x hD h hx.ne]
      have hd : (0 : ℚ) < D := by exact_mod_cast hD
      exact div_pos_of_neg_of_neg (neg_neg_of_pos hd) hx
    · have hy := (equation_model (0 : ℚ) (-(D : ℚ)) 0 y).mp h.1
      have hy₀ : y = 0 := by simpa using hy
      subst y
      right
      change K hD + K hD ∈ positiveSubgroup hD
      rw [← two_nsmul, (K_two_torsion hD).2]
      exact (positiveSubgroup hD).zero_mem
    · exact Or.inl (Or.inr hx)

theorem positive_2torsion_2 (P : (E 2).Point)
    (hP : P ∈ positiveSubgroup (by decide)) (h₂ : 2 • P = 0) : P = 0 := by
  rcases hP with h | hx
  · exact h
  cases P with
  | zero => rfl
  | some x y h =>
    change 0 < x at hx
    by_cases hy : y = 0
    · have he := (equation_model (0 : ℚ) (-(2 : ℚ)) x y).mp h.1
      rw [hy] at he
      have hs : x ^ 2 = 2 := by
        have hz : x * (x ^ 2 - 2) = 0 := by linear_combination -he
        exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hx.ne')
      have hsq : IsSquare (2 : ℚ) := ⟨x, by simpa [pow_two] using hs.symm⟩
      norm_num at hsq
    · rw [two_nsmul, Affine.Point.add_self_of_Y_ne (by
          simp only [Affine.negY, E, model, zero_mul, sub_zero]
          intro he; exact hy (by linarith))] at h₂
      exact (Affine.Point.some_ne_zero _ h₂).elim

theorem positive_2torsion_225 (P : (E 225).Point)
    (hP : P ∈ positiveSubgroup (by decide)) (h₂ : 2 • P = 0) : P = 0 ∨ P = S := by
  rcases hP with h | hx
  · exact Or.inl h
  cases P with
  | zero => exact Or.inl rfl
  | some x y h =>
    change 0 < x at hx
    by_cases hy : y = 0
    · subst y
      have he := (equation_model (0 : ℚ) (-(225 : ℚ)) x 0).mp h.1
      have hs : x ^ 2 = 225 := by
        have hz : x * (x ^ 2 - 225) = 0 := by linear_combination -he
        exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hx.ne')
      have hx₀ : x = 15 := by nlinarith
      subst x
      exact Or.inr rfl
    · rw [two_nsmul, Affine.Point.add_self_of_Y_ne (by
          simp only [Affine.negY, E, model, zero_mul, sub_zero]
          intro he; exact hy (by linarith))] at h₂
      exact (Affine.Point.some_ne_zero _ h₂).elim


end DivPairsCurve

end

-- Source: jobs/r5-elliptic/Primitive.lean
section

/-! The arithmetic implication from quadratic denominator growth and the
valuation formula to eventual primitive prime divisors. -/

namespace DivPairsPrimitive

open scoped BigOperators

def PrimitiveAt (B : ℕ → ℕ) (j : ℕ) : Prop :=
  ∃ p, p.Prime ∧ p ∣ B j ∧ ∀ i, 0 < i → i < j → ¬ p ∣ B i

private theorem sum_telescope (f : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ Finset.range n, (f i - f (i + 1)) = f 0 - f n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring

private theorem odd_tail (n : ℕ) :
    ∑ i ∈ Finset.range n, (1 : ℝ) / (2 * (i : ℝ) + 5) ^ 2 ≤ 1 / 8 := by
  let f : ℕ → ℝ := fun i => 1 / (4 * ((i : ℝ) + 2))
  calc
    _ ≤ ∑ i ∈ Finset.range n, (f i - f (i + 1)) := by
      apply Finset.sum_le_sum
      intro i _
      have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      have he : f i - f (i + 1) = 1 / (4 * ((i : ℝ) + 2) * ((i : ℝ) + 3)) := by
        push_cast [f]
        field_simp
        ring
      rw [he]
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      nlinarith
    _ = f 0 - f n := sum_telescope f n
    _ ≤ 1 / 8 := by
      have hnonneg : 0 ≤ f n := by dsimp [f]; positivity
      have hzero : f 0 = 1 / 8 := by norm_num [f]
      linarith

theorem prime_inverse_square_bound (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    ∑ p ∈ s, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 35 / 72 := by
  classical
  let N := s.sup id + 1
  let tail := (Finset.range N).image (fun i => 2 * i + 5)
  have hsub : s ⊆ {2, 3} ∪ tail := by
    intro p hp
    by_cases h₂ : p = 2
    · simp [h₂]
    by_cases h₃ : p = 3
    · simp [h₃]
    apply Finset.mem_union_right
    have hge := (hs p hp).two_le
    obtain ⟨j, hj⟩ := (hs p hp).odd_of_ne_two h₂
    have hlt : p < N := Nat.lt_succ_of_le (Finset.le_sup (f := id) hp)
    refine Finset.mem_image.mpr ⟨j - 2, Finset.mem_range.mpr (by omega), by omega⟩
  have hdis : Disjoint ({2, 3} : Finset ℕ) tail := by
    apply Finset.disjoint_left.mpr
    intro p hp ht
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    omega
  calc
    _ ≤ ∑ p ∈ ({2, 3} ∪ tail), (1 : ℝ) / (p : ℝ)^2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)
    _ = (1 / 4 + 1 / 9 : ℝ) + ∑ i ∈ Finset.range N,
        (1 : ℝ) / (2 * (i : ℝ) + 5)^2 := by
      rw [Finset.sum_union hdis]
      have himage : ∑ p ∈ tail, (1 : ℝ) / (p : ℝ)^2 =
          ∑ i ∈ Finset.range N, (1 : ℝ) / (2 * (i : ℝ) + 5)^2 := by
        unfold tail
        rw [Finset.sum_image (fun i _ j _ h => by omega)]
        push_cast
        rfl
      rw [himage]
      norm_num
    _ ≤ _ := by linarith [odd_tail N]

private theorem pos_div_primeFactor {n q : ℕ} (hn : 0 < n) (hq : q ∈ n.primeFactors) :
    0 < n / q := by
  obtain ⟨hq, hd, _⟩ := Nat.mem_primeFactors.mp hq
  exact Nat.div_pos (Nat.le_of_dvd hn hd) hq.pos

private theorem primeFactor_dvd {n q : ℕ} (hq : q ∈ n.primeFactors) : q ∣ n :=
  (Nat.mem_primeFactors.mp hq).2.1

private theorem primeFactor_prime {n q : ℕ} (hq : q ∈ n.primeFactors) : q.Prime :=
  (Nat.mem_primeFactors.mp hq).1

theorem dvd_product_of_no_primitive (B rank : ℕ → ℕ)
    (hpos : ∀ j, 0 < j → 0 < B j)
    (hrank : ∀ p, p.Prime → ∀ j, 0 < j → (p ∣ B j ↔ rank p ∣ j))
    (hval : ∀ p j m, p.Prime → 0 < j → 0 < m → p ∣ B j →
      (B (j * m)).factorization p = (B j).factorization p + m.factorization p)
    {n : ℕ} (hn : 0 < n) (hnoprim : ¬ PrimitiveAt B n) :
    B n ∣ n * ∏ q ∈ n.primeFactors, B (n / q) := by
  have hprod : (∏ q ∈ n.primeFactors, B (n / q)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun q hq => (hpos _ (pos_div_primeFactor hn hq)).ne'
  apply (Nat.factorization_le_iff_dvd (hpos _ hn).ne' (mul_ne_zero hn.ne' hprod)).mp
  intro p
  by_cases hzero : (B n).factorization p = 0
  · rw [hzero]; exact Nat.zero_le _
  have hmem : p ∈ (B n).primeFactors := by
    rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
  have hp := primeFactor_prime hmem
  have hpB := primeFactor_dvd hmem
  have hr := (hrank p hp n hn).mp hpB
  have hrpos : 0 < rank p := by
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h, hn.ne'] at hr
  have hrlt : rank p < n := by
    have hrle := Nat.le_of_dvd hn hr
    by_contra! h
    have heq := le_antisymm hrle h
    apply hnoprim
    refine ⟨p, hp, hpB, fun i hi hil hd => ?_⟩
    have hr := (hrank p hp i hi).mp hd
    rw [heq] at hr
    exact (not_le_of_gt hil) (Nat.le_of_dvd hi hr)
  obtain ⟨m, hm⟩ := hr
  have hm₁ : m ≠ 1 := by
    rintro rfl
    simp at hm
    omega
  obtain ⟨q, hq, u, rfl⟩ := Nat.exists_prime_and_dvd hm₁
  have hn_eq : n = (rank p * u) * q := by rw [hm]; ring
  have hqn : q ∣ n := ⟨rank p * u, by simpa [mul_comm] using hn_eq⟩
  have hqmem := Nat.mem_primeFactors.mpr ⟨hq, hqn, hn.ne'⟩
  have hco : n / q = rank p * u := Nat.div_eq_of_eq_mul_left hq.pos hn_eq
  have hp_div : p ∣ B (n / q) :=
    (hrank p hp _ (pos_div_primeFactor hn hqmem)).mpr ⟨u, hco⟩
  have hv := hval p _ q hp (pos_div_primeFactor hn hqmem) hq.pos hp_div
  rw [Nat.div_mul_cancel hqn] at hv
  rw [Nat.factorization_mul hn.ne' hprod, Finsupp.add_apply, hv,
    Nat.factorization_prod_apply (fun q hq => (hpos _ (pos_div_primeFactor hn hq)).ne')]
  have hqle := (Nat.factorization_le_iff_dvd hq.ne_zero hn.ne').mpr hqn p
  have hB_le : (B (n / q)).factorization p ≤
      ∑ j ∈ n.primeFactors, (B (n / j)).factorization p :=
    Finset.single_le_sum (fun i _ => Nat.zero_le ((B (n / i)).factorization p)) hqmem
  omega

end DivPairsPrimitive

namespace DivPairsPrimitive

open scoped BigOperators

theorem eventual_primitive_of_growth (B rank : ℕ → ℕ)
    (hpos : ∀ j, 0 < j → 0 < B j)
    (hrank : ∀ p, p.Prime → ∀ j, 0 < j → (p ∣ B j ↔ rank p ∣ j))
    (hval : ∀ p j m, p.Prime → 0 < j → 0 < m → p ∣ B j →
      (B (j * m)).factorization p = (B j).factorization p + m.factorization p)
    {H C C' : ℝ} (hH : 0 < H) (hC : 0 ≤ C) (hC' : 0 ≤ C')
    (hlower : ∀ j : ℕ, 0 < j → H * (j : ℝ)^2 / 4 - C ≤ Real.log (B j))
    (hupper : ∀ j : ℕ, 0 < j → Real.log (B j) ≤ H * (j : ℝ)^2 / 2 + C') :
    ∃ N : ℕ, ∀ j > N, PrimitiveAt B j := by
  let δ := H / 144
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨N, hN⟩ := exists_nat_gt ((C + C' + 1) / δ)
  refine ⟨N, fun j hj => ?_⟩
  by_contra h
  have hj0 : 0 < j := by omega
  have hjR : (1 : ℝ) ≤ j := by exact_mod_cast hj0
  have hdiv := dvd_product_of_no_primitive B rank hpos hrank hval hj0 h
  let s := j.primeFactors
  have hqpos : ∀ q ∈ s, 0 < B (j / q) := fun q hq => hpos _ (pos_div_primeFactor hj0 hq)
  have hlog : Real.log (B j) ≤ Real.log j + ∑ q ∈ s, Real.log (B (j / q)) := by
    have hprod : (∏ q ∈ s, B (j / q)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun q hq => (hqpos q hq).ne'
    have hnat := Nat.le_of_dvd (Nat.mul_pos hj0 (Nat.pos_of_ne_zero hprod)) hdiv
    have hreal : (B j : ℝ) ≤ (j : ℝ) * ∏ q ∈ s, (B (j / q) : ℝ) := by
      exact_mod_cast hnat
    have hlog := Real.log_le_log (by exact_mod_cast hpos j hj0) hreal
    rwa [Real.log_mul (by positivity) (Finset.prod_ne_zero_iff.mpr fun q hq =>
      by exact_mod_cast (hqpos q hq).ne'), Real.log_prod (fun q hq =>
      by exact_mod_cast (hqpos q hq).ne')] at hlog
  have hsum : ∑ q ∈ s, Real.log (B (j / q)) ≤
      H * (j : ℝ)^2 / 2 * (∑ q ∈ s, (1 : ℝ) / (q : ℝ)^2) + s.card * C' := by
    rw [Finset.mul_sum, ← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro q hq
    have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast (primeFactor_prime hq).ne_zero
    have he : (↑(j / q) : ℝ) = (j : ℝ) / q :=
      (eq_div_iff hqR).mpr (by exact_mod_cast Nat.div_mul_cancel (primeFactor_dvd hq))
    refine (hupper _ (pos_div_primeFactor hj0 hq)).trans_eq ?_
    rw [he]
    ring
  have hcard : (s.card : ℝ) ≤ j := by
    exact_mod_cast (show s.card ≤ j from by
      calc
        s.card ≤ (Finset.Icc 1 j).card := Finset.card_le_card (fun p hp =>
          Finset.mem_Icc.mpr ⟨(primeFactor_prime hp).pos, Nat.le_of_dvd hj0 (primeFactor_dvd hp)⟩)
        _ = j := by simp)
  have hsmall := prime_inverse_square_bound s (fun _ hq => primeFactor_prime hq)
  have hmul := mul_le_mul_of_nonneg_left hsmall (show 0 ≤ H * (j : ℝ)^2 / 2 by positivity)
  have hsize := mul_le_mul_of_nonneg_right hcard hC'
  have hlogj := Real.log_le_self (show (0 : ℝ) ≤ j by positivity)
  have hg := hlower j hj0
  have hjN : (N : ℝ) < j := by exact_mod_cast hj
  have hbig := (div_lt_iff₀ hδ).mp (hN.trans hjN)
  have hbig' := mul_lt_mul_of_pos_left hbig (show (0 : ℝ) < j by positivity)
  have hCj := mul_le_mul_of_nonneg_left hjR hC
  dsimp [δ] at hbig'
  nlinarith


end DivPairsPrimitive

namespace DivPairsPrimitive

open Filter
open scoped Topology

/-- A bounded parallelogram defect and an unbounded height along the
positive orbit imply quadratic growth with a positive coefficient. -/
theorem quadratic_growth_of_parallelogram {G : Type*} [AddCommGroup G]
    (h : G → ℝ) (Q : G) {M : ℝ} (hM : 0 ≤ M)
    (hpara : ∀ P R, |h (P + R) + h (P - R) - 2 * (h P + h R)| ≤ M)
    (hunbounded : ∀ C : ℝ, ∃ n : ℕ, C < h (n • Q)) :
    ∃ H C : ℝ, 0 < H ∧ 0 ≤ C ∧ ∀ n : ℕ, |h (n • Q) - H * (n : ℝ)^2| ≤ C := by
  let E := M + |h 0|
  let r : ℝ := 1 / 4
  have hE : 0 ≤ E := add_nonneg hM (abs_nonneg _)
  have hr : 0 ≤ r := by norm_num [r]
  have hrlt : r < 1 := by norm_num [r]
  let a (P : G) (n : ℕ) := h ((2 ^ n : ℕ) • P) * r ^ n
  have hdouble (P : G) : |h (2 • P) - 4 * h P| ≤ E := by
    have hp := hpara P P
    rw [← two_nsmul, sub_self] at hp
    rcases abs_le.mp hp with ⟨hl, hu⟩
    have hl₀ := neg_abs_le (h 0)
    have hu₀ := le_abs_self (h 0)
    apply abs_le.mpr
    dsimp [E]
    constructor <;> linarith
  have hstep (P : G) (n : ℕ) : |a P (n + 1) - a P n| ≤ E * r ^ n * r := by
    have he : a P (n + 1) - a P n =
        (h (2 • ((2 ^ n : ℕ) • P)) - 4 * h ((2 ^ n : ℕ) • P)) * r ^ n * r := by
      simp only [a, pow_succ', mul_nsmul]
      dsimp [r]
      rw [smul_comm (2 ^ n : ℕ) (2 : ℕ)]
      ring
    rw [he, abs_mul, abs_mul, abs_of_nonneg hr, abs_of_nonneg (pow_nonneg hr _)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hdouble _) (pow_nonneg hr _)) hr
  have hcauchy (P : G) : CauchySeq (a P) := by
    refine cauchySeq_of_le_geometric r (E * r) hrlt fun n => ?_
    rw [Real.dist_eq, abs_sub_comm]
    simpa [mul_right_comm] using hstep P n
  choose H hlim using fun P => cauchySeq_tendsto_of_complete (hcauchy P)
  have hbound (P : G) (n : ℕ) : |a P n - h P| ≤ E * (1 - r ^ n) := by
    induction n with
    | zero => simp [a]
    | succ n ih =>
      calc
        _ = |(a P (n + 1) - a P n) + (a P n - h P)| := by ring_nf
        _ ≤ |a P (n + 1) - a P n| + |a P n - h P| := abs_add_le _ _
        _ ≤ E * r ^ n * r + E * (1 - r ^ n) := add_le_add (hstep P n) ih
        _ ≤ E * (1 - r ^ (n + 1)) := by
          rw [pow_succ]
          have h := mul_nonneg hE (pow_nonneg hr n)
          dsimp [r] at *
          nlinarith
  have hclose (P : G) : |H P - h P| ≤ E := by
    apply le_of_tendsto' ((hlim P).sub_const (h P)).abs
    intro n
    exact (hbound P n).trans (by
      have he := mul_nonneg hE (pow_nonneg hr n)
      nlinarith)
  have hexact (P R : G) : H (P + R) + H (P - R) = 2 * (H P + H R) := by
    have ht := (((hlim (P + R)).add (hlim (P - R))).sub
      (((hlim P).add (hlim R)).const_mul 2)).abs
    have hrzero : Tendsto (fun n : ℕ => M * r ^ n) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr hrlt).const_mul M
    have hb : |H (P + R) + H (P - R) - 2 * (H P + H R)| ≤ 0 := by
      apply le_of_tendsto_of_tendsto ht hrzero
      filter_upwards [] with n
      change |a (P + R) n + a (P - R) n - 2 * (a P n + a R n)| ≤ M * r ^ n
      simp only [a, nsmul_add, nsmul_sub]
      rw [show h ((2 ^ n : ℕ) • P + (2 ^ n : ℕ) • R) * r ^ n +
          h ((2 ^ n : ℕ) • P - (2 ^ n : ℕ) • R) * r ^ n -
          2 * (h ((2 ^ n : ℕ) • P) * r ^ n + h ((2 ^ n : ℕ) • R) * r ^ n) =
          (h ((2 ^ n : ℕ) • P + (2 ^ n : ℕ) • R) +
            h ((2 ^ n : ℕ) • P - (2 ^ n : ℕ) • R) -
            2 * (h ((2 ^ n : ℕ) • P) + h ((2 ^ n : ℕ) • R))) * r ^ n by ring,
          abs_mul, abs_of_nonneg (pow_nonneg hr _)]
      exact mul_le_mul_of_nonneg_right (hpara _ _) (pow_nonneg hr _)
    linarith [(abs_le.mp hb).1, (abs_le.mp hb).2]
  have hzero : H 0 = 0 := by
    have hh := hexact 0 0
    simp only [add_zero, sub_zero] at hh
    linarith
  have hquad (n : ℕ) : H (n • Q) = H Q * (n : ℝ)^2 := by
    induction n using Nat.twoStepInduction with
    | zero => simp [hzero]
    | one => simp
    | more n hn hn₁ =>
      have he := hexact ((n + 1) • Q) Q
      rw [← succ_nsmul, show (n + 1) • Q - Q = n • Q by simp [succ_nsmul], hn, hn₁] at he
      push_cast at he ⊢
      linarith [show H Q * ((n + 1 + 1 : ℕ) : ℝ)^2 =
        2 * (H Q * ((n : ℝ) + 1)^2 + H Q) - H Q * (n : ℝ)^2 by push_cast; ring]
  have hpositive : 0 < H Q := by
    by_contra! hneg
    obtain ⟨n, hn⟩ := hunbounded E
    have hclose := (abs_le.mp (hclose (n • Q))).1
    rw [hquad] at hclose
    have hN := mul_nonpos_of_nonpos_of_nonneg hneg (sq_nonneg (n : ℝ))
    linarith
  refine ⟨H Q, E, hpositive, hE, fun n => ?_⟩
  rw [← hquad n, abs_sub_comm]
  exact hclose _


end DivPairsPrimitive

end

-- Source: jobs/r5-elliptic/CurveClosure.lean
section

/-! Dependency closure for A397656. The remaining assumptions are stated
on the fixed rational curves and their actual denominator sequences. -/

namespace DivPairsClosure

open DivPairsReferee DivPairsCurve DivPairsPrimitive
open WeierstrassCurve WeierstrassCurve.Affine

/-- A direct relation for the positive rational branch, before imposing integrality. -/
def branch (D : ℕ) (R : (E D).Point) : Prop :=
  match R with
  | .zero => False
  | .some x y _ => 0 < x ∧ 0 < y

/-- Positive x and y pick one representative of each nontrivial sign pair. -/
noncomputable def positiveCurveEquiv (D : ℕ) (hD : 0 < D) :
    PositivePoints D 0 ≃ {R : (E D).Point // branch D R} where
  toFun := by
    rintro ⟨⟨x, r⟩, hx, hr, he, _⟩
    change 0 < x at hx
    change 0 < r at hr
    change r ^ 2 = x - (D : ℚ) / x at he
    refine ⟨affine (E_discriminant_ne_zero hD) x (x * r) ?_, hx, mul_pos hx hr⟩
    rw [E, equation_model]
    simp only [zero_mul, add_zero, neg_mul]
    rw [mul_pow, he]
    field_simp
    ring
  invFun := by
    rintro ⟨R, hR⟩
    cases R with
    | zero => exact False.elim hR
    | some x y h =>
      have hx : 0 < x := hR.1
      have hy : 0 < y := hR.2
      refine ⟨(x, y / x), hx, div_pos hy hx, ?_, dvd_zero _⟩
      change (y / x) ^ 2 = x - (D : ℚ) / x
      have he := h.1
      rw [E, equation_model] at he
      simp only [zero_mul, add_zero, neg_mul] at he
      field_simp
      linear_combination he
  left_inv := by
    rintro ⟨⟨x, r⟩, hx, _, _, _⟩
    apply Subtype.ext
    change (x, x * r / x) = (x, r)
    have hx' : (0 : ℚ) < x := hx
    rw [mul_comm x r, mul_div_cancel_right₀ _ hx'.ne']
  right_inv := by
    rintro ⟨R, h⟩
    cases R with
    | zero => exact False.elim h
    | some x y hy =>
      apply Subtype.ext
      have hx : (0 : ℚ) < x := h.1
      have he : x * (y / x) = y := by field_simp
      simp [affine, he]

/-- The exact positive affine isogeny formula, including the identity of
the reduced x-denominator with the square of the parameter denominator. -/
noncomputable def imagePoint {D t : ℕ} (hD : 0 < D) (v : PositivePoints D t) : (F D).Point :=
  affine (F_discriminant_ne_zero hD) (v.val.2 ^ 2)
    (v.val.1 * v.val.2 * (1 + (D : ℚ) / v.val.1 ^ 2)) (by
      have he := (isogeny_coordinates v).2.1
      have hr : v.val.2 ^ 2 = v.val.1 - (D : ℚ) / v.val.1 := v.property.2.2.1
      rw [← hr] at he
      rw [F, equation_model]
      simpa using he)

theorem imagePoint_den {D t : ℕ} (hD : 0 < D) (v : PositivePoints D t) :
    (xCoord (imagePoint hD v)).den = v.val.2.den ^ 2 := by
  change (v.val.2 ^ 2).den = v.val.2.den ^ 2
  exact Rat.den_pow _ _

theorem imagePoint_two {v : PositivePoints 2 0} (h : v.val = (2, 1)) :
    imagePoint (by decide) v = Q₂ := by
  simp [imagePoint, Q₂, affine, h]
  norm_num

theorem imagePoint_225 {v : PositivePoints 225 0} (h : v.val = (25, 4)) :
    imagePoint (by decide) v = Q₂₂₅ := by
  simp [imagePoint, Q₂₂₅, affine, h]
  norm_num

/-- The integer quartic relation behind the height improvement. -/
theorem quartic_of_square_x {D : ℕ} {r Y : ℚ}
    (hr : 0 < r) (hY : Y ^ 2 = (r ^ 2) ^ 3 + 4 * (D : ℚ) * r ^ 2) :
    ∃ C : ℕ, C ^ 2 = r.num.natAbs ^ 4 + 4 * D * r.den ^ 4 := by
  have hnum : 0 ≤ r.num := Rat.num_nonneg.mpr hr.le
  have hA : (r.num.natAbs : ℚ) = r * (r.den : ℚ) := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg hnum]
    exact (eq_div_iff (by positivity : (r.den : ℚ) ≠ 0)).mp (Rat.num_div_den r).symm |>.symm
  have hrat : (Y * (r.den : ℚ) ^ 2 / r)^2 =
      (r.num.natAbs : ℚ)^4 + 4 * (D : ℚ) * (r.den : ℚ)^4 := by
    rw [hA]
    field_simp
    linear_combination hY
  have hs : IsSquare (r.num.natAbs ^ 4 + 4 * D * r.den ^ 4) := by
    apply Rat.isSquare_natCast_iff.mp
    refine ⟨Y * (r.den : ℚ)^2 / r, ?_⟩
    push_cast
    simpa [pow_two] using hrat.symm
  obtain ⟨C, hC⟩ := hs
  exact ⟨C, by simpa [pow_two] using hC.symm⟩

noncomputable def height {D : ℕ} (v : PositivePoints D 0) : ℝ :=
  Real.log (max (v.val.2.num.natAbs ^ 2) (v.val.2.den ^ 2) : ℕ)

theorem height_bounds {D : ℕ} (hD : 0 < D) (v : PositivePoints D 0) :
    2 * Real.log v.val.2.den ≤ height v ∧
    height v ≤ 4 * Real.log v.val.2.den + Real.log (2 * (D : ℝ)) := by
  let r := v.val.2
  let A := r.num.natAbs
  let B := r.den
  let Y := v.val.1 * r * (1 + (D : ℚ) / v.val.1 ^ 2)
  have hr : 0 < r := v.property.2.1
  have hY : Y ^ 2 = (r ^ 2)^3 + 4 * (D : ℚ) * r^2 := by
    have h := (isogeny_coordinates v).2.1
    have he : r ^ 2 = v.val.1 - (D : ℚ) / v.val.1 := v.property.2.2.1
    rw [← he] at h
    exact h
  obtain ⟨C, hC⟩ := quartic_of_square_x hr hY
  have hC : C ^ 2 = A ^ 4 + 4 * D * B ^ 4 := hC
  have hB : 0 < B := Rat.den_pos r
  have hp : 0 < 4 * D * B ^ 4 := by positivity
  have hClt : A ^ 2 < C := by
    by_contra! h
    have he : C ^ 2 ≤ (A ^ 2)^2 := pow_le_pow_left' h _
    nlinarith
  have hAupper : A ^ 2 ≤ 2 * D * B ^ 4 := by
    have he : (A ^ 2 + 1)^2 ≤ C ^ 2 := pow_le_pow_left' hClt _
    nlinarith
  have hBupper : B ^ 2 ≤ 2 * D * B ^ 4 := by
    have hB₂ : 0 < B ^ 2 := by positivity
    have haux := Nat.mul_le_mul (show 1 ≤ 2 * D by omega) (show B ^ 2 ≤ B ^ 4 by
      exact Nat.pow_le_pow_right hB (by decide))
    simpa using haux
  have hpos : (0 : ℝ) < B := by exact_mod_cast hB
  have hmaxpos : (0 : ℝ) < (max (A^2) (B^2) : ℕ) := by
    exact_mod_cast (lt_of_lt_of_le (show 0 < B^2 by positivity) (le_max_right (A^2) (B^2)))
  change 2 * Real.log (B : ℝ) ≤ Real.log (max (A^2) (B^2) : ℕ) ∧ _
  constructor
  · rw [show 2 * Real.log (B : ℝ) = Real.log ((B : ℝ)^2) from
      by simp [Real.log_pow]]
    apply Real.log_le_log (by positivity)
    exact_mod_cast (le_max_right (A^2) (B^2))
  · have he : ((max (A^2) (B^2) : ℕ) : ℝ) ≤ 2 * (D : ℝ) * (B : ℝ)^4 := by
      exact_mod_cast (max_le hAupper hBupper)
    have hlog := Real.log_le_log hmaxpos he
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at hlog
    simpa [height, A, B, r, add_comm] using hlog


end DivPairsClosure

namespace DivPairsClosure

open Classical DivPairsReferee DivPairsCurve DivPairsPrimitive
open WeierstrassCurve WeierstrassCurve.Affine

/-- The remaining group and height inputs for one fixed curve. The
enumeration must label each positive point by the actual multiple of the
given image point, or by a positive multiple translated by the fixed torsion
point. The local hypotheses refer to the actual x-denominators. -/
structure CurveInputs (D : ℕ) (hD : 0 < D) (Extra : Type) (Q T : (F D).Point) where
  enumeration : ℕ+ ⊕ Extra ≃ PositivePoints D 0
  base_formula : ∀ j : ℕ+, imagePoint hD (enumeration (.inl j)) = (j : ℕ) • Q
  extra_index : Extra → ℕ+
  extra_formula : ∀ j : Extra,
    imagePoint hD (enumeration (.inr j)) = (extra_index j : ℕ) • Q + T
  localSubgroup : ℕ → AddSubgroup (F D).Point
  local_iff : ∀ p, p.Prime → ∀ R, R ∈ localSubgroup p ↔ R = 0 ∨ p ∣ (xCoord R).den
  valuation : ∀ p j m : ℕ, p.Prime → 0 < j → 0 < m → p ∣ (xCoord (j • Q)).den →
    (xCoord ((j * m) • Q)).den.factorization p =
      (xCoord (j • Q)).den.factorization p + 2 * m.factorization p
  quadratic_height : ∃ H C : ℝ, 0 < H ∧ 0 ≤ C ∧ ∀ j : ℕ+,
    |height (enumeration (.inl j)) - H * (j.val : ℝ)^2| ≤ C

variable {D : ℕ} {hD : 0 < D} {Extra : Type} {Q T : (F D).Point}

noncomputable def CurveInputs.base (I : CurveInputs D hD Extra Q T) (j : ℕ) : ℕ :=
  if hj : 0 < j then (I.enumeration (.inl ⟨j, hj⟩)).val.2.den else 0

noncomputable def CurveInputs.extra (I : CurveInputs D hD Extra Q T) (j : Extra) : ℕ :=
  (I.enumeration (.inr j)).val.2.den

noncomputable def CurveInputs.rank (I : CurveInputs D hD Extra Q T) (p : ℕ) : ℕ :=
  addOrderOf (QuotientAddGroup.mk' (I.localSubgroup p) Q)

private theorem CurveInputs.base_pos (I : CurveInputs D hD Extra Q T) {j : ℕ} (hj : 0 < j) :
    0 < I.base j := by
  rw [CurveInputs.base, dif_pos hj]
  exact Rat.den_pos _

private theorem imagePoint_ne_zero {t : ℕ} (v : PositivePoints D t) :
    imagePoint hD v ≠ 0 := Affine.Point.some_ne_zero _

private theorem CurveInputs.base_x_den (I : CurveInputs D hD Extra Q T) {j : ℕ} (hj : 0 < j) :
    (xCoord (j • Q)).den = (I.base j)^2 := by
  rw [CurveInputs.base, dif_pos hj]
  have he := I.base_formula ⟨j, hj⟩
  change imagePoint hD (I.enumeration (.inl ⟨j, hj⟩)) = j • Q at he
  rw [← he, imagePoint_den]

private theorem CurveInputs.rank_spec (I : CurveInputs D hD Extra Q T)
    {p : ℕ} (hp : p.Prime) (j : ℕ) :
    p ∣ I.base j ↔ I.rank p ∣ j := by
  by_cases hj : 0 < j
  · have hne : j • Q ≠ 0 := by
      exact I.base_formula ⟨j, hj⟩ ▸ imagePoint_ne_zero (hD := hD) _
    rw [CurveInputs.rank, ← rank_from_subgroup, I.local_iff p hp, or_iff_right hne, I.base_x_den hj]
    exact ⟨fun h => h.trans (dvd_pow_self _ (by decide)), hp.dvd_of_dvd_pow⟩
  · obtain rfl : j = 0 := by omega
    simp [CurveInputs.base]

private theorem CurveInputs.val_spec (I : CurveInputs D hD Extra Q T)
    (p j m : ℕ) (hp : p.Prime) (hj : 0 < j) (hm : 0 < m) (hd : p ∣ I.base j) :
    (I.base (j * m)).factorization p = (I.base j).factorization p + m.factorization p := by
  have hd' : p ∣ (xCoord (j • Q)).den := by
    rw [I.base_x_den hj]
    exact hd.trans (dvd_pow_self _ (by decide))
  have he := I.valuation p j m hp hj hm hd'
  rw [I.base_x_den (Nat.mul_pos hj hm), I.base_x_den hj, Nat.factorization_pow,
    Nat.factorization_pow] at he
  simp only [Finsupp.smul_apply, nsmul_eq_mul] at he
  omega

private theorem CurveInputs.fresh (I : CurveInputs D hD Extra Q T) :
    ∃ N : ℕ, ∀ j > N, PrimitiveAt I.base j := by
  obtain ⟨H, C, hH, hC, hheight⟩ := I.quadratic_height
  have hlog : 0 ≤ Real.log (2 * (D : ℝ)) := by
    have h : (1 : ℝ) ≤ D := by exact_mod_cast hD
    exact Real.log_nonneg (by linarith)
  refine eventual_primitive_of_growth I.base I.rank (fun _ hj => I.base_pos hj)
    (fun _ hp j _ => I.rank_spec hp j) I.val_spec hH
    (C := (C + Real.log (2 * (D : ℝ))) / 4) (C' := C / 2)
    (by positivity) (by positivity) ?_ ?_
  · intro j hj
    rw [CurveInputs.base, dif_pos hj]
    have hb := (height_bounds hD (I.enumeration (.inl ⟨j, hj⟩))).2
    have ha := (abs_le.mp (hheight ⟨j, hj⟩)).1
    dsimp at ha
    linarith
  · intro j hj
    rw [CurveInputs.base, dif_pos hj]
    have hb := (height_bounds hD (I.enumeration (.inl ⟨j, hj⟩))).1
    have ha := (abs_le.mp (hheight ⟨j, hj⟩)).2
    dsimp at ha
    linarith

private def restrictPoint {t : ℕ} (v : PositivePoints D 0) (hd : v.val.2.den ∣ t) :
    PositivePoints D t := ⟨v.val, v.property.1, v.property.2.1, v.property.2.2.1, hd⟩

private theorem integral_label_unique (I : CurveInputs D hD Extra Q T)
    (hcard : Nat.card (PositivePoints D 1) = 1) (hq : (xCoord Q).den = 1)
    {z : ℕ+ ⊕ Extra} (hz : (I.enumeration z).val.2.den = 1) :
    z = .inl 1 := by
  let v := I.enumeration (.inl 1)
  have h₁ : v.val.2.den = 1 := by
    have he := imagePoint_den hD v
    change (xCoord (imagePoint hD (I.enumeration (.inl 1)))).den = v.val.2.den ^ 2 at he
    rw [I.base_formula 1] at he
    change (xCoord (1 • Q)).den = v.val.2.den ^ 2 at he
    rw [one_nsmul, hq] at he
    have hp := Rat.den_pos v.val.2
    nlinarith
  have hsub := (Nat.card_eq_one_iff_unique.mp hcard).1
  have he := @Subsingleton.elim _ hsub
    (restrictPoint (I.enumeration z) (by simp [hz]))
    (restrictPoint v (by simp [h₁]))
  exact I.enumeration.injective (Subtype.ext (congrArg (fun v : PositivePoints D 1 => v.val) he))

private noncomputable def CurveInputs.denominatorData (I : CurveInputs D hD Extra Q T)
    (hcard : Nat.card (PositivePoints D 1) = 1) (hq : (xCoord Q).den = 1)
    (ht : Nonempty Extra → T ≠ 0 ∧ 2 • T = 0 ∧ (xCoord T).den = 1) :
    DenominatorData Extra := by
  let N := Classical.choose I.fresh
  have hf := Classical.choose_spec I.fresh
  refine { base := I.base
           extra := I.extra
           rank := I.rank
           cutoff := N
           base_zero := by simp [CurveInputs.base]
           base_pos := fun _ => I.base_pos
           base_one := ?_
           base_integral := ?_
           extra_nonintegral := ?_
           rank_spec := fun _ => I.rank_spec
           primitive := hf
           extra_exclusion := ?_ }
  · have he := I.base_x_den (show 0 < 1 by decide)
    rw [one_nsmul, hq] at he
    have hp := I.base_pos (show 0 < 1 by decide)
    nlinarith
  · intro j hj
    by_cases h : 0 < j
    · rw [CurveInputs.base, dif_pos h] at hj
      have he := integral_label_unique I hcard hq hj
      exact congrArg PNat.val (Sum.inl.inj he)
    · simp [CurveInputs.base, h] at hj
  · intro j hj
    have he := integral_label_unique I hcard hq hj
    cases he
  · intro p ℓ hp hℓ h₂ hpℓ j hd
    obtain ⟨hT, hT₂, hTint⟩ := ht ⟨j⟩
    have hu : T ∉ I.localSubgroup p := by
      rw [I.local_iff p hp, hTint]
      exact fun h => h.elim hT hp.not_dvd_one
    have hb : ℓ • Q ∈ I.localSubgroup p :=
      (rank_from_subgroup _ _ _).mpr ((I.rank_spec hp ℓ).mp hpℓ)
    have hjmem : (I.extra_index j : ℕ) • Q + T ∈ I.localSubgroup p := by
      rw [← I.extra_formula j, I.local_iff p hp, imagePoint_den]
      exact Or.inr (hd.trans (dvd_pow_self _ (by decide)))
    exact odd_order_translate (hℓ.odd_of_ne_two (by omega)) hb hu hT₂ _ hjmem

private noncomputable def positiveLabelEquiv (I : CurveInputs D hD Extra Q T)
    {t : ℕ} (ht : 0 < t) (hcard : Nat.card (PositivePoints D 1) = 1)
    (hq : (xCoord Q).den = 1) (hT : Nonempty Extra → T ≠ 0 ∧ 2 • T = 0 ∧ (xCoord T).den = 1) :
    PositivePoints D t ≃ {i : ℕ ⊕ Extra // (I.denominatorData hcard hq hT).denom i ∣ t} := by
  let A := I.denominatorData hcard hq hT
  change PositivePoints D t ≃ {i : ℕ ⊕ Extra // A.denom i ∣ t}
  let g : {i : ℕ ⊕ Extra // A.denom i ∣ t} → ℕ+ ⊕ Extra := fun ⟨i, hi⟩ =>
    match i with
    | .inl j =>
      .inl ⟨j, by
        by_contra! hj
        have hzero : j = 0 := by omega
        subst j
        exact ht.ne' (zero_dvd_iff.mp (A.base_zero ▸ hi))⟩
    | .inr j => .inr j
  let f : {i : ℕ ⊕ Extra // A.denom i ∣ t} → PositivePoints D t := fun i =>
    restrictPoint (I.enumeration (g i)) (by
      rcases i with ⟨j | j, hj⟩
      · have hp : 0 < j := by
          by_contra! h
          obtain rfl : j = 0 := by omega
          exact ht.ne' (zero_dvd_iff.mp (A.base_zero ▸ hj))
        change I.base j ∣ t at hj
        rw [CurveInputs.base, dif_pos hp] at hj
        exact hj
      · exact hj)
  refine (Equiv.ofBijective f ⟨?_, ?_⟩).symm
  · intro i i' he
    have h := I.enumeration.injective (Subtype.ext (congrArg (fun v : PositivePoints D t => v.val) he) :
      I.enumeration (g i) = I.enumeration (g i'))
    apply Subtype.ext
    rcases i with ⟨j | j, hj⟩ <;> rcases i' with ⟨j' | j', hj'⟩
    · exact congrArg Sum.inl (congrArg PNat.val (Sum.inl.inj h))
    · simp [g] at h
    · simp [g] at h
    · exact congrArg Sum.inr (Sum.inr.inj h)
  · intro v
    let v₀ : PositivePoints D 0 := ⟨v.val, v.property.1, v.property.2.1, v.property.2.2.1, dvd_zero _⟩
    have he := I.enumeration.apply_symm_apply v₀
    cases hh : I.enumeration.symm v₀ with
    | inl j =>
      rw [hh] at he
      obtain ⟨j, hj⟩ := j
      have hd : A.denom (.inl j) ∣ t := by
        change I.base j ∣ t
        rw [CurveInputs.base, dif_pos hj, he]
        exact v.property.2.2.2
      refine ⟨⟨.inl j, hd⟩, Subtype.ext ?_⟩
      exact congrArg (fun v : PositivePoints D 0 => v.val) he
    | inr j =>
      rw [hh] at he
      have hd : A.denom (.inr j) ∣ t := by
        change (I.enumeration (.inr j)).val.2.den ∣ t
        rw [he]
        exact v.property.2.2.2
      refine ⟨⟨.inr j, hd⟩, Subtype.ext ?_⟩
      exact congrArg (fun v : PositivePoints D 0 => v.val) he

/-- Exact A397656 conclusion from curve-specific group, local and height data.
All count, integrality, growth-to-primitive and selection steps are internal. -/
theorem a397656_of_exact_curve_inputs
    (I₂ : CurveInputs 2 (by decide) Empty Q₂ 0)
    (I₂₂₅ : CurveInputs 225 (by decide) ℕ Q₂₂₅ DivPairsCurve.T) :
    ∀ n : ℕ, ∃ k : ℕ, 1 ≤ k ∧ OMA.S_oeis_a397656.b k = n := by
  have hq₂ : (xCoord Q₂).den = 1 := rfl
  have hq₂₂₅ : (xCoord Q₂₂₅).den = 1 := rfl
  have hT₂ : Nonempty Empty → (0 : (F 2).Point) ≠ 0 ∧ 2 • (0 : (F 2).Point) = 0 ∧
      (xCoord (0 : (F 2).Point)).den = 1 := by rintro ⟨j⟩; exact j.elim
  have hT₂₂₅ : Nonempty ℕ → DivPairsCurve.T ≠ 0 ∧ 2 • DivPairsCurve.T = 0 ∧
      (xCoord DivPairsCurve.T).den = 1 :=
    fun _ => ⟨torsion_T.1, torsion_T.2, rfl⟩
  exact main_of_curve_inputs
    (I₂.denominatorData unique_integral_2 hq₂ hT₂)
    (I₂₂₅.denominatorData unique_integral_225 hq₂₂₅ hT₂₂₅)
    (fun _ ht => positiveLabelEquiv I₂ ht unique_integral_2 hq₂ hT₂)
    (fun _ ht => positiveLabelEquiv I₂₂₅ ht unique_integral_225 hq₂₂₅ hT₂₂₅)


end DivPairsClosure

namespace DivPairsClosure

open DivPairsReferee DivPairsCurve DivPairsPrimitive
open WeierstrassCurve WeierstrassCurve.Affine

noncomputable def naiveHeight {D : ℕ} (P : (F D).Point) : ℝ :=
  Height.logHeight₁ (xCoord P)

theorem height_eq_naive {D : ℕ} (hD : 0 < D) (v : PositivePoints D 0) :
    height v = naiveHeight (imagePoint hD v) := by
  change height v = Height.logHeight₁ (v.val.2 ^ 2)
  rw [Rat.logHeight₁_eq_log_max, pow_two, Rat.mul_self_num, Rat.mul_self_den, Int.natAbs_mul]
  simp only [height, pow_two]

private theorem image_x_injective {D : ℕ} (hD : 0 < D) :
    Function.Injective (fun v : PositivePoints D 0 => xCoord (imagePoint hD v)) := by
  rintro ⟨⟨x, r⟩, hx, hr, he, _⟩ ⟨⟨x', r'⟩, hx', hr', he', _⟩ hh
  change (0 : ℚ) < x at hx
  change (0 : ℚ) < x' at hx'
  change (0 : ℚ) < r at hr
  change (0 : ℚ) < r' at hr'
  change r ^ 2 = x - (D : ℚ) / x at he
  change r' ^ 2 = x' - (D : ℚ) / x' at he'
  change r ^ 2 = r' ^ 2 at hh
  have hr_eq : r = r' := (sq_eq_sq₀ hr.le hr'.le).mp hh
  subst r'
  have hd : (0 : ℚ) < D := by exact_mod_cast hD
  have hsum : 0 < x + x' - r ^ 2 := by
    have h := div_pos hd hx
    linarith
  field_simp at he he'
  have hprod : (x - x') * (x + x' - r ^ 2) = 0 := by
    linear_combination he' - he
  have hx_eq := sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right hsum.ne')
  subst x'
  rfl

theorem quadratic_height_of_affine_parallelogram
    {D : ℕ} (hD : 0 < D) {Extra : Type} {Q : (F D).Point}
    (e : ℕ+ ⊕ Extra ≃ PositivePoints D 0)
    (hbase : ∀ j : ℕ+, imagePoint hD (e (.inl j)) = (j : ℕ) • Q)
    {M : ℝ} (hM : 0 ≤ M)
    (hpara : ∀ P R : (F D).Point, |naiveHeight (P + R) + naiveHeight (P - R) -
      2 * (naiveHeight P + naiveHeight R)| ≤ M) :
    ∃ H C : ℝ, 0 < H ∧ 0 ≤ C ∧ ∀ j : ℕ+,
      |height (e (.inl j)) - H * (j.val : ℝ)^2| ≤ C := by
  have hunbounded : ∀ C : ℝ, ∃ n : ℕ, C < naiveHeight (n • Q) := by
    intro C
    by_contra! hb
    let s : Set ℚ := {q | Height.logHeight₁ q ≤ C}
    have hs : s.Finite := Northcott.finite_le C
    letI : Finite s := hs
    let g : ℕ → s := fun n => ⟨xCoord ((n + 1) • Q), hb (n + 1)⟩
    apply not_injective_infinite_finite g
    intro n m he
    have hh := congrArg (fun q : s => q.val) he
    change xCoord ((n + 1) • Q) = xCoord ((m + 1) • Q) at hh
    have hn := hbase ⟨n + 1, Nat.succ_pos _⟩
    have hm := hbase ⟨m + 1, Nat.succ_pos _⟩
    change imagePoint hD (e (.inl ⟨n + 1, Nat.succ_pos _⟩)) = (n + 1) • Q at hn
    change imagePoint hD (e (.inl ⟨m + 1, Nat.succ_pos _⟩)) = (m + 1) • Q at hm
    rw [← hn, ← hm] at hh
    have h := congrArg PNat.val (Sum.inl.inj (e.injective (image_x_injective hD hh)))
    exact Nat.succ.inj h
  obtain ⟨H, C, hH, hC, hc⟩ :=
    quadratic_growth_of_parallelogram naiveHeight Q hM hpara hunbounded
  refine ⟨H, C, hH, hC, fun j => ?_⟩
  rw [height_eq_naive hD, hbase]
  exact hc j.val


end DivPairsClosure

end

-- Source: jobs/r5-elliptic/LocalDenominator.lean
section

/-! The rational chart at infinity for the short integral models
`y² = x³ + c*x`. Valuation bounds include zero as a separate case. -/

namespace DivPairsCurve.Local

open WeierstrassCurve WeierstrassCurve.Affine

private def AtLeast (p : ℕ) (n : ℤ) (a : ℚ) : Prop :=
  a = 0 ∨ n ≤ padicValRat p a

variable {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
private theorem AtLeast.weaken {a : ℚ} {m n : ℤ} (h : AtLeast p n a) (hm : m ≤ n) :
    AtLeast p m a := h.imp_right (hm.trans ·)

private theorem AtLeast.add {a b : ℚ} {n : ℤ}
    (ha : AtLeast p n a) (hb : AtLeast p n b) : AtLeast p n (a + b) := by
  rcases ha with rfl | ha
  · simpa using hb
  rcases hb with rfl | hb
  · rw [add_zero]
    exact Or.inr ha
  by_cases h : a + b = 0
  · exact Or.inl h
  exact Or.inr ((le_min ha hb).trans (padicValRat.min_le_padicValRat_add h))

omit [Fact p.Prime] in
private theorem AtLeast.neg {a : ℚ} {n : ℤ} (h : AtLeast p n a) :
    AtLeast p n (-a) := by
  rcases h with rfl | h
  · exact Or.inl neg_zero
  · exact Or.inr (by simpa using h)

private theorem AtLeast.sub {a b : ℚ} {n : ℤ}
    (ha : AtLeast p n a) (hb : AtLeast p n b) : AtLeast p n (a - b) := by
  simpa only [sub_eq_add_neg] using ha.add hb.neg

private theorem AtLeast.mul {a b : ℚ} {m n : ℤ}
    (ha : AtLeast p m a) (hb : AtLeast p n b) : AtLeast p (m + n) (a * b) := by
  by_cases h : a * b = 0
  · exact Or.inl h
  rcases ha with rfl | ha
  · simp at h
  rcases hb with rfl | hb
  · simp at h
  right
  rw [padicValRat.mul (left_ne_zero_of_mul h) (right_ne_zero_of_mul h)]
  omega

omit [Fact p.Prime] in
private theorem AtLeast.int (c : ℤ) : AtLeast p 0 (c : ℚ) :=
  Or.inr (by simp)

private theorem AtLeast.square {a : ℚ} {n : ℤ} (ha : AtLeast p n a) :
    AtLeast p (2*n) (a^2) := by
  simpa only [two_mul, pow_two] using ha.mul ha

private theorem valuation_add_of_bound {a b : ℚ} {n : ℤ}
    (ha : a ≠ 0) (hb : AtLeast p n b) (hn : padicValRat p a < n) :
    a + b ≠ 0 ∧ padicValRat p (a + b) = padicValRat p a := by
  rcases hb with rfl | hb
  · simpa using ha
  have he : a + b ≠ 0 := by
    intro h
    have hv := congrArg (padicValRat p) (eq_neg_of_add_eq_zero_left h)
    rw [padicValRat.neg] at hv
    omega
  refine ⟨he, ?_⟩
  by_cases hz : b = 0
  · simp [hz]
  exact padicValRat.add_eq_of_lt he ha hz (hn.trans_le hb)

private theorem valuation_one_add {a : ℚ} {n : ℤ}
    (ha : AtLeast p n a) (hn : 0 < n) :
    1 + a ≠ 0 ∧ padicValRat p (1 + a) = 0 := by
  simpa using valuation_add_of_bound (a := 1) one_ne_zero ha (by simpa using hn)

private theorem AtLeast.div_unit {a u : ℚ} {n : ℤ}
    (ha : AtLeast p n a) (hu : u ≠ 0) (hv : padicValRat p u = 0) :
    AtLeast p n (a/u) := by
  by_cases hz : a = 0
  · exact Or.inl (by simp [hz])
  right
  rw [padicValRat.div hz hu, hv, sub_zero]
  exact ha.resolve_left hz

private theorem coordinates_valuation (c : ℤ) {x y : ℚ}
    (he : y^2 = x^3 + (c : ℚ)*x) (hx : padicValRat p x < 0) :
    x ≠ 0 ∧ y ≠ 0 ∧
      padicValRat p (-x/y) > 0 ∧
      padicValRat p x = -2 * padicValRat p (-x/y) ∧
      padicValRat p (-1/y) = 3 * padicValRat p (-x/y) := by
  have hx₀ : x ≠ 0 := by rintro rfl; simp at hx
  have hc : AtLeast p (padicValRat p x) ((c : ℚ)*x) := by
    simpa using (AtLeast.int (p := p) c).mul (Or.inr le_rfl : AtLeast p (padicValRat p x) x)
  have hlt : padicValRat p (x^3) < padicValRat p x := by
    rw [padicValRat.pow]
    omega
  obtain ⟨hne, hv⟩ := valuation_add_of_bound (pow_ne_zero _ hx₀) hc hlt
  have hy₀ : y ≠ 0 := by rintro rfl; simp_all
  have hval := congrArg (padicValRat p) he
  rw [hv, padicValRat.pow, padicValRat.pow] at hval
  rw [padicValRat.div (neg_ne_zero.mpr hx₀) hy₀,
    padicValRat.div (neg_ne_zero.mpr one_ne_zero) hy₀, padicValRat.neg,
    padicValRat.neg, padicValRat.one]
  exact ⟨hx₀, hy₀, by omega, by omega, by omega⟩

private theorem chart_eq {c x y : ℚ} (hy : y ≠ 0)
    (he : y^2 = x^3 + c*x) :
    -1/y = (-x/y)^3 + c*(-x/y)*(-1/y)^2 := by
  field_simp
  linear_combination -he

/-- In the local chart, the secant or tangent has equation `w = l*t + m`.
The implicit equation gives bounds on both coefficients, with no division
by a potentially nonunit difference of coordinates. -/
private theorem chart_line (c : ℤ) {n : ℤ} (hn : 0 < n)
    {x₁ y₁ x₂ y₂ t₁ w₁ t₂ w₂ : ℚ}
    (hy₁ : y₁ ≠ 0) (hy₂ : y₂ ≠ 0)
    (ht₁ : t₁ = -x₁/y₁) (hw₁ : w₁ = -1/y₁)
    (ht₂ : t₂ = -x₂/y₂) (hw₂ : w₂ = -1/y₂)
    (he₁ : (model 0 (c : ℚ)).Equation x₁ y₁)
    (he₂ : (model 0 (c : ℚ)).Equation x₂ y₂)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = (model 0 (c : ℚ)).negY x₂ y₂))
    (vt₁ : AtLeast p n t₁) (vt₂ : AtLeast p n t₂)
    (vw₁ : AtLeast p (3*n) w₁) (vw₂ : AtLeast p (3*n) w₂) :
    ∃ l m : ℚ, m ≠ 0 ∧ AtLeast p (2*n) l ∧ AtLeast p (3*n) m ∧
      l = m * (model 0 (c : ℚ)).slope x₁ x₂ y₁ y₂ ∧
      w₁ = l*t₁ + m ∧ w₂ = l*t₂ + m := by
  have e₁ := (equation_model 0 (c : ℚ) x₁ y₁).mp he₁
  have e₂ := (equation_model 0 (c : ℚ) x₂ y₂).mp he₂
  simp only [zero_mul, add_zero] at e₁ e₂
  have f₁ : w₁ = t₁^3 + (c : ℚ)*t₁*w₁^2 := by
    rw [ht₁, hw₁]; exact chart_eq hy₁ e₁
  have f₂ : w₂ = t₂^3 + (c : ℚ)*t₂*w₂^2 := by
    rw [ht₂, hw₂]; exact chart_eq hy₂ e₂
  have hline {l m x y t w : ℚ} (hy : y ≠ 0)
      (ht : t = -x/y) (hw : w = -1/y) (h : w = l*t+m) :
      m*y = l*x-1 := by
    rw [ht, hw] at h
    field_simp at h
    linear_combination -h
  have hc := AtLeast.int (p := p) c
  by_cases hx : x₁ = x₂
  · have hy := Affine.Y_eq_of_Y_ne he₁ he₂ hx (fun hy => hxy ⟨hx, hy⟩)
    subst x₂
    subst y₂
    have hbt : AtLeast p (4*n) ((2 : ℚ)*(c : ℚ)*t₁*w₁) := by
      have htwo : AtLeast p 0 (2 : ℚ) := Or.inr (by norm_cast; simp)
      exact ((htwo.mul hc).mul vt₁ |>.mul vw₁).weaken (by omega)
    obtain ⟨hu, hv⟩ := valuation_one_add hbt.neg (by omega)
    let u : ℚ := 1 - 2*(c : ℚ)*t₁*w₁
    simp only [← sub_eq_add_neg] at hu hv
    change u ≠ 0 at hu
    change padicValRat p u = 0 at hv
    let l : ℚ := (3*t₁^2 + (c : ℚ)*w₁^2)/u
    let m : ℚ := w₁ - l*t₁
    have hthree : AtLeast p 0 (3 : ℚ) := Or.inr (by norm_cast; simp)
    have hl : AtLeast p (2*n) l := by
      apply AtLeast.div_unit _ hu hv
      exact ((hthree.mul vt₁.square).weaken (by omega)).add
        ((hc.mul vw₁.square).weaken (by omega))
    have hm : AtLeast p (3*n) m := vw₁.sub ((hl.mul vt₁).weaken (by omega))
    have hm_eq : m = -2*w₁/u := by
      have hlu : l * u = 3*t₁^2 + (c : ℚ)*w₁^2 := div_mul_cancel₀ _ hu
      apply (eq_div_iff hu).2
      rw [show m*u = w₁*u - (l*u)*t₁ by dsimp [m]; ring, hlu]
      dsimp [u]
      linear_combination 3*f₁
    have hm₀ : m ≠ 0 := by
      rw [hm_eq, hw₁]
      exact div_ne_zero (mul_ne_zero (by norm_num) (div_ne_zero (by norm_num) hy₁)) hu
    have hs : l = m * (model 0 (c : ℚ)).slope x₁ x₁ y₁ y₁ := by
      rw [Affine.slope_of_Y_ne rfl (fun hy => hxy ⟨rfl, hy⟩), hm_eq]
      simp only [model, Affine.negY, zero_mul, sub_zero]
      have hyy : y₁ - -y₁ ≠ 0 := by intro hh; apply hy₁; linarith
      dsimp [l]
      rw [ht₁, hw₁]
      field_simp
      ring
    exact ⟨l, m, hm₀, hl, hm, hs, by dsimp [m]; ring,
      by rw [ht₂, hw₂, ← ht₁, ← hw₁]; dsimp [m]; ring⟩
  · have hbt : AtLeast p (4*n) ((c : ℚ)*t₁*(w₁+w₂)) :=
      ((hc.mul vt₁).mul (vw₁.add vw₂)).weaken (by omega)
    obtain ⟨hu, hv⟩ := valuation_one_add hbt.neg (by omega)
    let u : ℚ := 1 - (c : ℚ)*t₁*(w₁+w₂)
    simp only [← sub_eq_add_neg] at hu hv
    change u ≠ 0 at hu
    change padicValRat p u = 0 at hv
    let l : ℚ := (t₁^2+t₁*t₂+t₂^2+(c : ℚ)*w₂^2)/u
    let m : ℚ := w₁-l*t₁
    have hl : AtLeast p (2*n) l := by
      apply AtLeast.div_unit _ hu hv
      exact ((vt₁.square.add ((vt₁.mul vt₂).weaken (by omega))).add vt₂.square).add
        ((hc.mul vw₂.square).weaken (by omega))
    have hm : AtLeast p (3*n) m := vw₁.sub ((hl.mul vt₁).weaken (by omega))
    have h₁ : w₁ = l*t₁+m := by dsimp [m]; ring
    have h₂ : w₂ = l*t₂+m := by
      have hlu : l * u = t₁^2 + t₁*t₂ + t₂^2 + (c : ℚ)*w₂^2 := div_mul_cancel₀ _ hu
      apply mul_right_cancel₀ hu
      rw [show (l*t₂+m)*u = (l*u)*(t₂-t₁) + w₁*u by dsimp [m]; ring, hlu]
      dsimp [u]
      linear_combination f₂-f₁
    have a₁ := hline hy₁ ht₁ hw₁ h₁
    have a₂ := hline hy₂ ht₂ hw₂ h₂
    have hm₀ : m ≠ 0 := by
      intro h
      rw [h, zero_mul] at a₁ a₂
      have hl₀ : l ≠ 0 := by
        intro hh
        simp [hh] at a₁
      apply hx
      apply mul_left_cancel₀ hl₀
      linarith
    refine ⟨l, m, hm₀, hl, hm, ?_, h₁, h₂⟩
    rw [Affine.slope_of_X_ne hx, ← mul_div_assoc, eq_div_iff (sub_ne_zero.mpr hx)]
    linear_combination a₂-a₁

private theorem affine_vieta {c x₁ y₁ x₂ y₂ : ℚ}
    (h₁ : (model 0 c).Equation x₁ y₁) (h₂ : (model 0 c).Equation x₂ y₂)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = (model 0 c).negY x₂ y₂)) :
    let s := (model 0 c).slope x₁ x₂ y₁ y₂
    let b := y₁-s*x₁
    let x₃ := s^2-x₁-x₂
    x₁+x₂+x₃ = s^2 ∧ x₁*x₂+x₁*x₃+x₂*x₃ = c-2*s*b ∧ x₁*x₂*x₃ = b^2 := by
  let s := (model 0 c).slope x₁ x₂ y₁ y₂
  let x₃ := s^2-x₁-x₂
  change _ = s^2 ∧ _ = c-2*s*(y₁-s*x₁) ∧ _ = (y₁-s*x₁)^2
  have H := Affine.addPolynomial_slope h₁ h₂ hxy
  rw [Affine.addPolynomial_eq, neg_inj, Cubic.prod_X_sub_C_eq, Cubic.toPoly_injective] at H
  simp only [Affine.addX, model, zero_mul, sub_zero, add_zero] at H
  change Cubic.mk 1 _ _ _ = Cubic.mk 1 _ (x₁*x₂+x₁*x₃+x₂*x₃) (-(x₁*x₂*x₃)) at H
  have Hc := congrArg Cubic.c H
  have Hd := congrArg Cubic.d H
  simp only [zero_mul, zero_add, zero_sub, neg_zero] at Hc Hd
  change 2*x₁*s^2+( -(2*y₁))*s+c = _ at Hc
  change -x₁^2*s^2+2*x₁*y₁*s-y₁^2 = _ at Hd
  exact ⟨by ring, by linear_combination -Hc, by linear_combination Hd⟩

private theorem chart_vieta {c s b l m x₁ x₂ x₃ : ℚ}
    (hl : l = m*s) (hb : m*b = -1)
    (hsum : x₁+x₂+x₃ = s^2)
    (hpair : x₁*x₂+x₁*x₃+x₂*x₃ = c-2*s*b)
    (hprod : x₁*x₂*x₃ = b^2) :
    (1-l*x₁)*(1-l*x₂)*(1-l*x₃) = 1+c*l^2 ∧
      x₁*(1-l*x₂)*(1-l*x₃) + x₂*(1-l*x₁)*(1-l*x₃) +
        x₃*(1-l*x₁)*(1-l*x₂) = -2*c*l := by
  subst l
  constructor
  · linear_combination (-m*s)*hsum + (m*s)^2*hpair - (m*s)^3*hprod -
      m*s^3*(m*b+1)*hb
  · linear_combination hsum - 2*(m*s)*hpair + 3*(m*s)^2*hprod +
      s^2*(3*m*b+1)*hb

/-- The local parameter, extended by zero at infinity. -/
private noncomputable def parameter {W : Affine ℚ} : W.Point → ℚ
  | .zero => 0
  | .some x y _ => -x/y

private def InBall (p : ℕ) (n : ℤ) {W : Affine ℚ} (P : W.Point) : Prop :=
  P = 0 ∨ padicValRat p (xCoord P) ≤ -2*n

private theorem parameter_bound (c : ℤ) {n : ℤ} (hn : 0 < n)
    {P : (model 0 (c : ℚ)).Point} (h : InBall p n P) :
    AtLeast p n (parameter P) := by
  rcases h with rfl | h
  · exact Or.inl rfl
  cases P with
  | zero => exact Or.inl rfl
  | some x y hxy =>
    change padicValRat p x ≤ -2*n at h
    have he := (equation_model 0 (c : ℚ) x y).mp hxy.1
    simp only [zero_mul, add_zero] at he
    obtain ⟨_, _, _, hv, _⟩ := coordinates_valuation (p := p) c he (by omega)
    exact Or.inr (show n ≤ padicValRat p (-x/y) by omega)

/-- At depth `n`, the group law is additive in `t` modulo valuation `5*n`.
This uniform bound suffices to detect one extra factor of `p` when
multiplying by `p`. -/
private theorem chart_add (c : ℤ) {n : ℤ} (hn : 0 < n)
    {P Q : (model 0 (c : ℚ)).Point} (hP : InBall p n P) (hQ : InBall p n Q) :
    InBall p n (P+Q) ∧ AtLeast p (5*n) (parameter (P+Q) - (parameter P + parameter Q)) := by
  have hzero : parameter (0 : (model 0 (c : ℚ)).Point) = 0 := rfl
  by_cases hP₀ : P = 0
  · subst P; simpa [hzero, AtLeast] using hQ
  by_cases hQ₀ : Q = 0
  · subst Q; simpa [hzero, AtLeast] using hP
  have hp := hP.resolve_left hP₀
  have hq := hQ.resolve_left hQ₀
  cases P with
  | zero => exact (hP₀ rfl).elim
  | some x₁ y₁ e₁ =>
  cases Q with
  | zero => exact (hQ₀ rfl).elim
  | some x₂ y₂ e₂ =>
  change padicValRat p x₁ ≤ -2*n at hp
  change padicValRat p x₂ ≤ -2*n at hq
  have eq₁ := (equation_model 0 (c : ℚ) x₁ y₁).mp e₁.1
  have eq₂ := (equation_model 0 (c : ℚ) x₂ y₂).mp e₂.1
  simp only [zero_mul, add_zero] at eq₁ eq₂
  obtain ⟨_, hy₁, _, vx₁, vw₁⟩ := coordinates_valuation (p := p) c eq₁ (by omega)
  obtain ⟨_, hy₂, _, vx₂, vw₂⟩ := coordinates_valuation (p := p) c eq₂ (by omega)
  by_cases hxy : x₁ = x₂ ∧ y₁ = (model 0 (c : ℚ)).negY x₂ y₂
  · rw [Affine.Point.add_of_Y_eq hxy.1 hxy.2]
    have hnY : y₁ = -y₂ := by simpa [model, Affine.negY] using hxy.2
    refine ⟨Or.inl rfl, Or.inl ?_⟩
    simp [parameter, hxy.1, hnY]
    ring
  obtain ⟨l, m, hm₀, vl, vm, hl, hline₁, hline₂⟩ :=
    chart_line (p := p) c hn hy₁ hy₂ rfl rfl rfl rfl e₁.1 e₂.1 hxy
      (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega))
  let s := (model 0 (c : ℚ)).slope x₁ x₂ y₁ y₂
  let b := y₁-s*x₁
  let x₃ := s^2-x₁-x₂
  let y₃ := -(s*x₃+b)
  have hb : m*b = -1 := by
    field_simp at hline₁
    dsimp [b]
    change l = m*s at hl
    linear_combination -hline₁+x₁*hl
  obtain ⟨hsum, hpair, hprod⟩ := affine_vieta e₁.1 e₂.1 hxy
  obtain ⟨hunit, hnum⟩ := chart_vieta (x₃ := x₃) hl hb hsum hpair hprod
  have vc := AtLeast.int (p := p) c
  obtain ⟨hu, hvu⟩ := valuation_one_add
    ((vc.mul vl.square).weaken (by omega) : AtLeast p (4*n) ((c : ℚ)*l^2)) (by omega)
  have d₁ : 1-l*x₁ = -m*y₁ := by
    field_simp at hline₁
    linear_combination -hline₁
  have d₂ : 1-l*x₂ = -m*y₂ := by
    field_simp at hline₂
    linear_combination -hline₂
  have d₃ : 1-l*x₃ = m*y₃ := by
    dsimp [y₃]
    linear_combination -x₃*hl+hb
  have hy₃ : y₃ ≠ 0 := by
    intro hh
    rw [d₃, hh, mul_zero, mul_zero] at hunit
    exact hu hunit.symm
  have he : -x₃/y₃ - (-x₁/y₁ + -x₂/y₂) = 2*(c : ℚ)*l*m/(1+(c : ℚ)*l^2) := by
    rw [d₁, d₂, d₃] at hunit hnum
    field_simp [hy₁, hy₂, hy₃, hu]
    apply mul_left_cancel₀ (pow_ne_zero 2 hm₀)
    linear_combination m^2*(x₃*y₁*y₂ - x₁*y₂*y₃ - x₂*y₁*y₃)*hunit -
      m^3*y₁*y₂*y₃*hnum
  have herr : AtLeast p (5*n) (2*(c : ℚ)*l*m/(1+(c : ℚ)*l^2)) := by
    have htwo : AtLeast p 0 (2 : ℚ) := Or.inr (by norm_cast; simp)
    exact AtLeast.div_unit ((((htwo.mul vc).mul vl).mul vm).weaken (by omega)) hu hvu
  have vt₃ : AtLeast p n (-x₃/y₃) := by
    have ht := (parameter_bound c hn hP).add (parameter_bound c hn hQ)
    change AtLeast p n (-x₁/y₁ + -x₂/y₂) at ht
    have h := ht.add (herr.weaken (show n ≤ 5*n by omega))
    rwa [← he, show -x₁/y₁ + -x₂/y₂ + (-x₃/y₃ - (-x₁/y₁ + -x₂/y₂)) = -x₃/y₃ by ring] at h
  have hw₃ : -1/y₃ = l*(-x₃/y₃)-m := by
    field_simp
    linear_combination -d₃
  have vw₃ : AtLeast p (3*n) (-1/y₃) := by
    rw [hw₃]
    exact ((vl.mul vt₃).weaken (by omega)).sub vm
  have hx3eq : (model 0 (c : ℚ)).addX x₁ x₂ s = x₃ := by
    simp [Affine.addX, model, x₃]
  have hy3eq : (model 0 (c : ℚ)).addY x₁ x₂ y₁ s = y₃ := by
    simp [Affine.addY, Affine.negY, model, x₃, y₃, b]
    ring
  have eq₃ := Affine.equation_add e₁.1 e₂.1 hxy
  have ee₃ : y₃^2 = x₃^3+(c : ℚ)*x₃ := by
    have hh := (equation_model _ _ _ _).mp eq₃
    change (model 0 (c : ℚ)).addY x₁ x₂ y₁ s ^ 2 =
      (model 0 (c : ℚ)).addX x₁ x₂ s ^ 3 + 0 * ((model 0 (c : ℚ)).addX x₁ x₂ s) ^ 2 +
      (c : ℚ) * ((model 0 (c : ℚ)).addX x₁ x₂ s) at hh
    simpa only [hx3eq, hy3eq, zero_mul, add_zero] using hh
  have hw₃₀ : -1/y₃ ≠ 0 := div_ne_zero (by norm_num) hy₃
  have bx : padicValRat p x₃ ≤ -2*n := by
    let t := -x₃/y₃
    let w := -1/y₃
    have hf := chart_eq hy₃ ee₃
    change w = t^3 + (c : ℚ)*t*w^2 at hf
    have hbt : AtLeast p (4*n) ((c : ℚ)*t*w) :=
      ((vc.mul vt₃).mul vw₃).weaken (by omega)
    obtain ⟨hU, hV⟩ := valuation_one_add hbt.neg (by omega)
    simp only [← sub_eq_add_neg] at hU hV
    have hz : w*(1-(c : ℚ)*t*w) = t^3 := by linear_combination hf
    have ht₀ : t ≠ 0 := by
      intro ht
      exact mul_ne_zero hw₃₀ hU (hz.trans (by simp [ht]))
    have hx₀ : x₃ ≠ 0 := by intro hh; apply ht₀; simp [t, hh]
    have hv : padicValRat p w = 3 * padicValRat p t := by
      have hh := congrArg (padicValRat p) hz
      rw [padicValRat.mul hw₃₀ hU, hV, add_zero, padicValRat.pow] at hh
      simpa only [Nat.cast_ofNat] using hh
    change padicValRat p (-1/y₃) = _ at hv
    rw [padicValRat.div (by norm_num) hy₃, padicValRat.neg, padicValRat.one] at hv
    have htV := vt₃.resolve_left ht₀
    rw [padicValRat.div (neg_ne_zero.mpr hx₀) hy₃, padicValRat.neg] at htV
    rw [zero_sub] at hv
    change -padicValRat p y₃ = 3 * padicValRat p (-x₃/y₃) at hv
    rw [padicValRat.div (neg_ne_zero.mpr hx₀) hy₃, padicValRat.neg x₃] at hv
    linarith [hv, htV]
  rw [Affine.Point.add_some hxy]
  refine ⟨Or.inr ?_, ?_⟩
  · change padicValRat p ((model 0 (c : ℚ)).addX x₁ x₂ s) ≤ -2*n
    rwa [hx3eq]
  · change AtLeast p (5*n) (-((model 0 (c : ℚ)).addX x₁ x₂ s) /
      ((model 0 (c : ℚ)).addY x₁ x₂ y₁ s) - (-x₁/y₁ + -x₂/y₂))
    rwa [hx3eq, hy3eq, he]

private theorem negative_coordinates (c : ℤ) {P : (model 0 (c : ℚ)).Point}
    (h : padicValRat p (xCoord P) < 0) :
    parameter P ≠ 0 ∧ 0 < padicValRat p (parameter P) ∧
      padicValRat p (xCoord P) = -2 * padicValRat p (parameter P) := by
  cases P with
  | zero => simp [xCoord] at h
  | some x y e =>
    have he := (equation_model 0 (c : ℚ) x y).mp e.1
    simp only [zero_mul, add_zero] at he
    obtain ⟨hx, hy, ht, hv, _⟩ := coordinates_valuation c he h
    exact ⟨div_ne_zero (neg_ne_zero.mpr hx) hy, ht, hv⟩

/-- Points whose x-coordinate has denominator divisible by p, together
with infinity. No hypothesis on reduction at p is needed. -/
noncomputable def denominatorSubgroup (p : ℕ) (hp : p.Prime) (c : ℤ) :
    AddSubgroup (model 0 (c : ℚ)).Point := by
  letI : Fact p.Prime := ⟨hp⟩
  exact {
    carrier := {P | InBall p 1 P}
    zero_mem' := Or.inl rfl
    add_mem' := fun hP hQ => (chart_add c (by decide) hP hQ).1
    neg_mem' := by
      rintro P (rfl | h)
      · exact Or.inl (neg_zero)
      right
      cases P with
      | zero => simp [xCoord] at h
      | some x y e =>
        rw [Affine.Point.neg_some]
        exact h }

theorem mem_denominatorSubgroup (p : ℕ) (hp : p.Prime) (c : ℤ)
    (P : (model 0 (c : ℚ)).Point) :
    P ∈ denominatorSubgroup p hp c ↔ P = 0 ∨ p ∣ (xCoord P).den := by
  let : Fact p.Prime := ⟨hp⟩
  change (_ ∨ padicValRat p (xCoord P) ≤ -2 * 1) ↔ _
  rw [← valuation_negative_iff_denominator_dvd p]
  apply or_congr_right
  constructor
  · omega
  · intro h
    obtain ⟨_, hn, hv⟩ := negative_coordinates c h
    omega

private theorem chart_nsmul (c : ℤ) {n : ℤ} (hn : 0 < n)
    {P : (model 0 (c : ℚ)).Point} (hP : InBall p n P) (m : ℕ) :
    InBall p n (m • P) ∧
      AtLeast p (5*n) (parameter (m • P) - (m : ℚ) * parameter P) := by
  induction m with
  | zero => exact ⟨Or.inl rfl, Or.inl (by rw [zero_nsmul, Nat.cast_zero, zero_mul, sub_zero]; rfl)⟩
  | succ m ih =>
    rw [succ_nsmul, Nat.cast_succ]
    obtain ⟨hball, herr⟩ := chart_add c hn ih.1 hP
    refine ⟨hball, ?_⟩
    convert herr.add ih.2 using 1
    ring

private theorem negative_mul_small (c : ℤ) {P : (model 0 (c : ℚ)).Point} {m : ℕ}
    (hP : padicValRat p (xCoord P) < 0) (hm : m ≠ 0) (hsmall : padicValNat p m ≤ 1) :
    padicValRat p (xCoord (m • P)) = padicValRat p (xCoord P) - 2 * padicValNat p m := by
  obtain ⟨ht, hn, hv⟩ := negative_coordinates c hP
  let n := padicValRat p (parameter P)
  have hball : InBall p n P := Or.inr (le_of_eq hv)
  obtain ⟨hq, he⟩ := chart_nsmul c hn hball m
  have hmQ : (m : ℚ) ≠ 0 := by exact_mod_cast hm
  have hv0 : padicValRat p ((m : ℚ)*parameter P) = (padicValNat p m : ℤ) + n := by
    rw [padicValRat.mul hmQ ht, padicValRat.of_nat]
  have hsmall' : (padicValNat p m : ℤ) ≤ 1 := by exact_mod_cast hsmall
  have hlt : padicValRat p ((m : ℚ)*parameter P) < 5*n := by
    rw [hv0]
    change 0 < n at hn
    omega
  obtain ⟨hq₀, hvq⟩ := valuation_add_of_bound (mul_ne_zero hmQ ht) he hlt
  rw [add_sub_cancel] at hq₀ hvq
  have hnq : m • P ≠ 0 := by
    intro h
    rw [h] at hq₀
    exact hq₀ rfl
  have hqv := hq.resolve_left hnq
  have hqneg : padicValRat p (xCoord (m • P)) < 0 := by
    change 0 < n at hn
    omega
  obtain ⟨_, _, hres⟩ := negative_coordinates c hqneg
  rw [hvq, hv0] at hres
  change padicValRat p (xCoord P) = -2*n at hv
  omega

/-- Exact x-valuation of every positive multiple of a point in the
denominator subgroup, away from infinity. -/
theorem x_valuation_nsmul (c : ℤ) {P : (model 0 (c : ℚ)).Point} {m : ℕ}
    (hP : padicValRat p (xCoord P) < 0) (hm : 0 < m) :
    padicValRat p (xCoord (m • P)) = padicValRat p (xCoord P) - 2 * padicValNat p m := by
  induction m using Nat.strong_induction_on generalizing P with
  | h m ih =>
    by_cases hsmall : padicValNat p m ≤ 1
    · exact negative_mul_small c hP hm.ne' hsmall
    have hp : p.Prime := Fact.out
    have hd : p ∣ m := dvd_of_one_le_padicValNat (p := p) (n := m) (by omega)
    have hmul : m / p * p = m := Nat.div_mul_cancel hd
    have hpos : 0 < m / p := by
      by_contra! h
      rw [Nat.eq_zero_of_le_zero h, zero_mul] at hmul
      omega
    have hlt : m / p < m := Nat.div_lt_self hm hp.one_lt
    have hpstep := negative_mul_small c hP hp.ne_zero
      (by rw [padicValNat_self])
    have hvp : padicValRat p (xCoord (p • P)) < 0 := by omega
    have hr := ih (m / p) hlt hvp hpos
    rw [← mul_nsmul, Nat.mul_comm p, hmul, hpstep] at hr
    have hv : padicValNat p m = padicValNat p (m / p) + padicValNat p p := by
      rw [← padicValNat.mul hpos.ne' hp.ne_zero, hmul]
    rw [hr, hv, Nat.cast_add]
    ring

private theorem x_valuation_den (x : ℚ) (h : p ∣ x.den) :
    padicValRat p x = -(x.den.factorization p : ℤ) := by
  have hp : p.Prime := Fact.out
  have hn : ¬ (p : ℤ) ∣ x.num := by
    intro hnum
    apply hp.not_dvd_one
    simpa [x.reduced.gcd_eq_one] using Nat.dvd_gcd (Int.ofNat_dvd_left.mp hnum) h
  rw [padicValRat_def, padicValInt.eq_zero_of_not_dvd hn, Nat.cast_zero, zero_sub,
    Nat.factorization_def _ hp]

/-- Denominator formula in the factorization convention of the parent bridge. -/
theorem denominator_factorization_nsmul (p : ℕ) (hp : p.Prime) (c : ℤ)
    {P : (model 0 (c : ℚ)).Point} {m : ℕ} (hm : 0 < m) (hP : p ∣ (xCoord P).den) :
    (xCoord (m • P)).den.factorization p =
      (xCoord P).den.factorization p + 2 * m.factorization p := by
  let : Fact p.Prime := ⟨hp⟩
  have hneg := (valuation_negative_iff_denominator_dvd p _).mpr hP
  have hv := x_valuation_nsmul c hneg hm
  have hneg' : padicValRat p (xCoord (m • P)) < 0 := by omega
  have hd := (valuation_negative_iff_denominator_dvd p _).mp hneg'
  rw [x_valuation_den _ hP, x_valuation_den _ hd, ← Nat.factorization_def _ hp] at hv
  omega


end DivPairsCurve.Local

end

-- Source: jobs/r5-elliptic/LocalBridge.lean
section

namespace DivPairsClosure

open WeierstrassCurve DivPairsCurve DivPairsReferee

private structure LocalData (W : Affine ℚ) where
  subgroup : ℕ → AddSubgroup W.Point
  mem_iff : ∀ p, p.Prime → ∀ R, R ∈ subgroup p ↔ R = 0 ∨ p ∣ (xCoord R).den
  valuation : ∀ p, p.Prime → ∀ (P : W.Point) (m : ℕ), 0 < m → p ∣ (xCoord P).den →
    (xCoord (m • P)).den.factorization p =
      (xCoord P).den.factorization p + 2 * m.factorization p

private noncomputable def shortLocal (c : ℤ) : LocalData (model 0 (c : ℚ)) where
  subgroup p := if hp : p.Prime then DivPairsCurve.Local.denominatorSubgroup p hp c else ⊥
  mem_iff p hp R := by
    classical
    simpa only [dif_pos hp] using DivPairsCurve.Local.mem_denominatorSubgroup p hp c R
  valuation p hp _ _ hm hP := DivPairsCurve.Local.denominator_factorization_nsmul p hp c hm hP

private noncomputable def dualLocal (D : ℕ) : LocalData (F D) := by
  let c : ℤ := 4 * Int.ofNat D
  have h : model 0 (Int.cast c : ℚ) = F D := by simp [c, F]
  exact cast (congrArg LocalData h) (shortLocal c)

/-- The group and height inputs still required by the parent proof. -/
structure RemainingCurveInputs (D : ℕ) (hD : 0 < D)
    (Extra : Type) (Q T : (F D).Point) where
  enumeration : ℕ+ ⊕ Extra ≃ PositivePoints D 0
  base_formula : ∀ j : ℕ+, imagePoint hD (enumeration (.inl j)) = (j : ℕ) • Q
  extra_index : Extra → ℕ+
  extra_formula : ∀ j : Extra,
    imagePoint hD (enumeration (.inr j)) = (extra_index j : ℕ) • Q + T
  quadratic_height : ∃ H C : ℝ, 0 < H ∧ 0 ≤ C ∧ ∀ j : ℕ+,
    |height (enumeration (.inl j)) - H * (j.val : ℝ)^2| ≤ C

/-- Fill the parent bridge's local fields from the unconditional local theorems. -/
noncomputable def RemainingCurveInputs.toCurveInputs
    {D : ℕ} {hD : 0 < D} {Extra : Type} {Q T : (F D).Point}
    (I : RemainingCurveInputs D hD Extra Q T) : CurveInputs D hD Extra Q T where
  enumeration := I.enumeration
  base_formula := I.base_formula
  extra_index := I.extra_index
  extra_formula := I.extra_formula
  localSubgroup := (dualLocal D).subgroup
  local_iff := (dualLocal D).mem_iff
  valuation p j m hp _ hm hP := by
    rw [mul_nsmul]
    exact (dualLocal D).valuation p hp (j • Q) m hm hP
  quadratic_height := I.quadratic_height

theorem a397656_of_group_and_height
    (I₂ : RemainingCurveInputs 2 (by decide) Empty Q₂ 0)
    (I₂₂₅ : RemainingCurveInputs 225 (by decide) ℕ Q₂₂₅ DivPairsCurve.T) :
    ∀ n : ℕ, ∃ k : ℕ, 1 ≤ k ∧ OMA.S_oeis_a397656.b k = n :=
  a397656_of_exact_curve_inputs I₂.toCurveInputs I₂₂₅.toCurveInputs


end DivPairsClosure

end

-- Source: jobs/r5-height/AffineHeight.lean
section

/-! The approximate parallelogram law for the dual short Weierstrass models. -/

namespace DivPairsHeight

open WeierstrassCurve WeierstrassCurve.Affine
open DivPairsCurve Height MvPolynomial

private noncomputable def xPair {W : Affine ℚ} : W.Point → Fin 2 → ℚ
  | .zero => ![1, 0]
  | .some x _ _ => ![x, 1]

private theorem xPair_ne_zero {W : Affine ℚ} (P : W.Point) : xPair P ≠ 0 := by
  cases P with
  | zero => intro h; simpa [xPair] using congrFun h 0
  | some x y h => intro e; simpa [xPair] using congrFun e 1

private theorem xPair_neg {W : Affine ℚ} (P : W.Point) : xPair (-P) = xPair P := by
  cases P <;> rfl

private theorem logHeight_xPair {W : Affine ℚ} (P : W.Point) :
    logHeight (xPair P) = logHeight₁ (xCoord P) := by
  cases P with
  | zero =>
    change logHeight ![(1 : ℚ), 0] = logHeight₁ (0 : ℚ)
    rw [logHeight_swap, ← logHeight₁_eq_logHeight]
  | some x y h => exact (logHeight₁_eq_logHeight x).symm

private noncomputable def sym {W : Affine ℚ} (P R : W.Point) : Fin 3 → ℚ :=
  ![xPair P 0 * xPair R 0, xPair P 0 * xPair R 1 + xPair P 1 * xPair R 0,
    xPair P 1 * xPair R 1]

private theorem sym_comm {W : Affine ℚ} (P R : W.Point) : sym P R = sym R P := by
  ext i
  fin_cases i <;> simp [sym] <;> ring

private theorem sym_neg_right {W : Affine ℚ} (P R : W.Point) : sym P (-R) = sym P R := by
  simp only [sym, xPair_neg]

private theorem sym_some {W : Affine ℚ} {x y u v : ℚ}
    (h : W.Nonsingular x y) (h' : W.Nonsingular u v) :
    sym (.some x y h) (.some u v h') = ![x * u, x + u, 1] := by
  ext i
  fin_cases i <;> simp [sym, xPair]

private theorem addSub_eval (c x u : ℚ) :
    (fun i ↦ (addSubMap (model 0 c) i).eval ![x * u, x + u, 1]) =
      ![(x * u - c)^2, 2 * (x + u) * (x * u + c), (x - u)^2] := by
  ext i
  fin_cases i <;> simp [addSubMap, model, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈] <;> ring

private theorem addSub_diagonal {c x y : ℚ} (hc : c ≠ 0)
    (h : (model 0 c).Nonsingular x y) :
    ∃ k : ℚ, k ≠ 0 ∧
      ![(x * x - c)^2, 2 * (x + x) * (x * x + c), (x - x)^2] =
        k • sym (.some x y h + .some x y h) (0 : (model 0 c).Point) := by
  have he : y ^ 2 = x ^ 3 + c * x := by
    simpa using (equation_model 0 c x y).mp h.1
  by_cases hy : y = 0
  · have hadd : Point.some x y h + Point.some x y h = 0 :=
      Point.add_self_of_Y_eq (by simp [hy, negY, model])
    have hn : x * x - c ≠ 0 := by
      intro hzero
      have hxx : x * x = c := sub_eq_zero.mp hzero
      have hxc : x * (2 * c) = 0 := by
        linear_combination -he - x * hxx + y * hy
      rcases mul_eq_zero.mp hxc with hx | hc'
      · exact hc (by simpa [hx] using hxx.symm)
      · exact (mul_ne_zero (by norm_num) hc) hc'
    refine ⟨(x * x - c)^2, pow_ne_zero _ hn, ?_⟩
    have hmid : 2 * (x + x) * (x * x + c) = 0 := by
      linear_combination -4 * he + 4 * y * hy
    rw [hadd, hmid]
    ext i
    fin_cases i <;> simp [sym, xPair]
  · have hneg : y ≠ (model 0 c).negY x y := by
      simp [negY, model]
      intro h'; apply hy; linarith
    have hd := double_x h hy
    rw [two_nsmul, Point.add_self_of_Y_ne hneg] at hd
    change _ = _ at hd
    refine ⟨(2 * y)^2, pow_ne_zero _ (mul_ne_zero (by norm_num) hy), ?_⟩
    rw [Point.add_self_of_Y_ne hneg]
    ext i
    fin_cases i <;> simp [sym, xPair]
    · change (x * x - c)^2 = (2 * y)^2 * xCoord
        (Point.some _ _ (nonsingular_add h h fun hxy => hneg hxy.right))
      rw [hd]
      field_simp
    · linear_combination -4 * he

private theorem addSub_offDiagonal {c x y u v : ℚ}
    (h : (model 0 c).Nonsingular x y) (h' : (model 0 c).Nonsingular u v)
    (hx : x ≠ u) :
    ![(x * u - c)^2, 2 * (x + u) * (x * u + c), (x - u)^2] =
      (x - u)^2 • sym (.some x y h + .some u v h') (.some x y h - .some u v h') := by
  have he : y ^ 2 = x ^ 3 + c * x := by
    simpa using (equation_model 0 c x y).mp h.1
  have he' : v ^ 2 = u ^ 3 + c * u := by
    simpa using (equation_model 0 c u v).mp h'.1
  have hu := sub_ne_zero.mpr hx
  have hPlus : (2 * (x + u) * (x * u + c)) / 2 - 2 * y * v =
      ((y - v) / (x - u))^2 * (x - u)^2 - (x + u) * (x - u)^2 := by
    field_simp
    linear_combination -he - he'
  have hMinus : (2 * (x + u) * (x * u + c)) / 2 + 2 * y * v =
      ((y - -v) / (x - u))^2 * (x - u)^2 - (x + u) * (x - u)^2 := by
    field_simp
    linear_combination -he - he'
  have hProd : ((x + u) * (x * u + c) - 2 * y * v) *
      ((x + u) * (x * u + c) + 2 * y * v) = (x - u)^2 * (x * u - c)^2 := by
    linear_combination -4 * v^2 * he - 4 * (x^3 + c*x) * he'
  simp only [sub_eq_add_neg (Point.some x y h) (Point.some u v h'), Point.neg_some, Point.add_of_X_ne hx]
  ext i
  fin_cases i <;>
    simp [sym, xPair, addX, slope_of_X_ne hx, negY, model]
  · have hs : (x - u)^2 ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hx)
    apply (mul_left_cancel₀ hs)
    calc
      _ = ((x + u) * (x * u + c) - 2 * y * v) *
          ((x + u) * (x * u + c) + 2 * y * v) := hProd.symm
      _ = _ := by
        rw [show (x + u) * (x * u + c) = 2 * (x + u) * (x * u + c) / 2 by ring,
          hPlus, hMinus]
        ring
  · linear_combination hPlus + hMinus

private theorem addSub_image {c : ℚ} (hc : c ≠ 0) (P R : (model 0 c).Point) :
    ∃ k : ℚ, k ≠ 0 ∧ (fun i ↦ (addSubMap (model 0 c) i).eval (sym P R)) =
      k • sym (P + R) (P - R) := by
  cases P with
  | zero =>
    refine ⟨1, one_ne_zero, ?_⟩
    rw [← Point.zero_def, zero_add, zero_sub, sym_neg_right, one_smul]
    cases R <;> ext i <;> fin_cases i <;>
      simp [sym, xPair, addSubMap, model] <;> ring
  | some x y h =>
    cases R with
    | zero =>
      refine ⟨1, one_ne_zero, ?_⟩
      rw [← Point.zero_def, add_zero, sub_zero, one_smul]
      ext i
      fin_cases i <;> simp [sym, xPair, addSubMap, model] <;> ring
    | some u v h' =>
      by_cases hx : x = u
      · obtain he | he := (Point.X_eq_iff (h₁ := h) (h₂ := h')).mp hx
        · rw [← he, sub_self]
          rw [sym_some, addSub_eval]
          exact addSub_diagonal hc h
        · have he' : Point.some u v h' = -Point.some x y h := by rw [he, neg_neg]
          rw [he', sym_neg_right, sub_neg_eq_add, add_neg_cancel, sym_comm 0,
            sym_some, addSub_eval]
          exact addSub_diagonal hc h
      · rw [sym_some, addSub_eval]
        exact ⟨(x - u)^2, pow_ne_zero _ (sub_ne_zero.mpr hx), addSub_offDiagonal h h' hx⟩

/-- A uniform error bound for the rational x-height on a nonsingular short model. -/
theorem affine_parallelogram (c : ℚ) (hc : c ≠ 0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ P R : (model 0 c).Point,
      |logHeight₁ (xCoord (P + R)) + logHeight₁ (xCoord (P - R)) -
        2 * (logHeight₁ (xCoord P) + logHeight₁ (xCoord R))| ≤ M := by
  have : (model 0 c).IsElliptic := ⟨isUnit_iff_ne_zero.mpr (by
    rw [discriminant_model]
    simp [hc])⟩
  obtain ⟨A, hA⟩ := abs_logHeight_addSubMap_sub_two_mul_logHeight_le (model 0 c)
  obtain ⟨B, hB⟩ := abs_logHeight_sym2_sub_le ℚ
  have hSym (P R : (model 0 c).Point) :
      |logHeight (sym P R) - (logHeight₁ (xCoord P) + logHeight₁ (xCoord R))| ≤ B := by
    have eta (S : (model 0 c).Point) : ![xPair S 0, xPair S 1] = xPair S := by
      ext i
      fin_cases i <;> rfl
    have h := hB (show ![xPair P 0, xPair P 1] ≠ 0 by rw [eta]; exact xPair_ne_zero P)
      (show ![xPair R 0, xPair R 1] ≠ 0 by rw [eta]; exact xPair_ne_zero R)
    rw [eta, eta] at h
    change |logHeight (sym P R) - (logHeight (xPair P) + logHeight (xPair R))| ≤ B at h
    simpa only [logHeight_xPair] using h
  refine ⟨max (A + 3 * B) 0, le_max_right _ _, fun P R => ?_⟩
  obtain ⟨k, hk, he⟩ := addSub_image hc P R
  have hm := hA (sym P R)
  rw [he, logHeight_smul_eq_logHeight _ hk] at hm
  have hin := abs_le.mp (hSym P R)
  have hout := abs_le.mp (hSym (P + R) (P - R))
  have hmap := abs_le.mp hm
  apply le_trans _ (le_max_left _ _)
  exact abs_le.mpr ⟨by linarith [hin.1, hout.2, hmap.1],
    by linarith [hin.2, hout.1, hmap.2]⟩


end DivPairsHeight

namespace DivPairsClosure

open DivPairsCurve DivPairsReferee

/-- The enumeration and its compatibility with the group law on a fixed dual curve. -/
structure RemainingGroupInputs (D : ℕ) (hD : 0 < D)
    (Extra : Type) (Q T : (F D).Point) where
  enumeration : ℕ+ ⊕ Extra ≃ PositivePoints D 0
  base_formula : ∀ j : ℕ+, imagePoint hD (enumeration (.inl j)) = (j : ℕ) • Q
  extra_index : Extra → ℕ+
  extra_formula : ∀ j : Extra,
    imagePoint hD (enumeration (.inr j)) = (extra_index j : ℕ) • Q + T

/-- Supply the quadratic height bound from the affine parallelogram law. -/
noncomputable def RemainingGroupInputs.toRemainingCurveInputs
    {D : ℕ} {hD : 0 < D} {Extra : Type} {Q T : (F D).Point}
    (I : RemainingGroupInputs D hD Extra Q T) : RemainingCurveInputs D hD Extra Q T where
  enumeration := I.enumeration
  base_formula := I.base_formula
  extra_index := I.extra_index
  extra_formula := I.extra_formula
  quadratic_height := by
    have hd : (0 : ℚ) < D := by exact_mod_cast hD
    obtain ⟨M, hM, hpara⟩ := DivPairsHeight.affine_parallelogram (4 * (D : ℚ))
      (mul_ne_zero (by norm_num) hd.ne')
    exact quadratic_height_of_affine_parallelogram hD I.enumeration I.base_formula hM hpara

/-- A397656 from the curve enumerations and their group-law formulas. -/
theorem a397656_of_group
    (I₂ : RemainingGroupInputs 2 (by decide) Empty Q₂ 0)
    (I₂₂₅ : RemainingGroupInputs 225 (by decide) ℕ Q₂₂₅ DivPairsCurve.T) :
    ∀ n : ℕ, ∃ k : ℕ, 1 ≤ k ∧ OMA.S_oeis_a397656.b k = n :=
  a397656_of_group_and_height I₂.toRemainingCurveInputs I₂₂₅.toRemainingCurveInputs


end DivPairsClosure

end

-- Source: jobs/r5-isogeny-astra/Isogeny.lean
section

/-! The degree-two isogeny on rational points for the fixed short Weierstrass models.
The proof transports the chord-and-tangent construction using the three roots
of the intersection cubic, counted with multiplicity. -/

namespace DivPairsIsogeny
open WeierstrassCurve WeierstrassCurve.Affine DivPairsCurve DivPairsClosure DivPairsReferee

private theorem eqE {D : ℕ} {x y : ℚ} (h : (E D).Nonsingular x y) :
    y^2 = x^3 - D*x := by
  simpa [sub_eq_add_neg] using (equation_model ..).mp h.1

private abbrev X (d x : ℚ) := x - d/x
private abbrev Y (d x y : ℚ) := y*(1+d/x^2)

noncomputable def phi {D : ℕ} (hd : 0 < D) : (E D).Point → (F D).Point
  | .zero => 0
  | .some x y h => if hx : x = 0 then 0 else
    affine (F_discriminant_ne_zero hd) (X D x) (Y D x y) (by
      rw [F, equation_model]
      dsimp [X,Y]
      field_simp
      linear_combination (x^2 + D)^2 * eqE h)

theorem phi_positive {D : ℕ} (hd : 0 < D) (v : PositivePoints D 0) :
    phi hd ((positiveCurveEquiv D hd v).val) = imagePoint hd v := by
  obtain ⟨⟨x,r⟩,hx,hr,he,_⟩ := v
  change 0 < x at hx
  change r^2 = x - D/x at he
  simp [positiveCurveEquiv, phi, affine, imagePoint, X, Y, hx.ne', he]

theorem phi_neg {D : ℕ} (hd : 0 < D) (P : (E D).Point) :
    phi hd (-P) = -phi hd P := by
  cases P with
  | zero => simp [← Point.zero_def, phi]
  | some x y h =>
    rw [Point.neg_some]
    by_cases hx : x = 0
    · simp only [phi, dif_pos hx, neg_zero]
    · simp only [phi, dif_neg hx, affine, Point.neg_some]
      simp [negY,E,F,model,Y]

-- The first two Vieta identities recover both the secant slope and, at a
-- repeated root, the tangent slope.
private theorem sumOnLine {c x u w s b : ℚ}
    {p : (model 0 c).Nonsingular x (s*x+b)}
    {q : (model 0 c).Nonsingular u (s*u+b)}
    {r : (model 0 c).Nonsingular w (-(s*w+b))}
    (h1 : x+u+w=s^2) (h2 : x*u+u*w+w*x=c-2*s*b) :
    Point.some _ _ p + Point.some _ _ q = Point.some _ _ r := by
  have ht : x = u → 2*(s*x+b)*s = 3*x^2+c := by
    rintro rfl
    linear_combination h2 - 2*x*h1
  have hn : ¬(x=u ∧ s*x+b = (model 0 c).negY u (s*u+b)) := by
    rintro ⟨rfl,h⟩
    have hz : s*x+b=0 := by simp [negY,model] at h; linarith
    have hder := ht rfl
    rw [hz] at hder
    have hs := p.2
    rw [evalEval_polynomialX, evalEval_polynomialY] at hs
    simp [model,hz] at hs
    exact hs (by linarith)
  have hs : (model 0 c).slope x u (s*x+b) (s*u+b) = s := by
    by_cases e : x = u
    · subst u
      have k := not_and.mp hn rfl
      rw [slope_of_Y_ne rfl k]
      apply (div_eq_iff _).2
      · simp [negY,model]
        linarith [ht rfl]
      · exact sub_ne_zero.mpr k
    · rw [slope_of_X_ne e, div_eq_iff (sub_ne_zero.mpr e)]
      ring
  rw [Point.add_some hn]
  congr 1
  · simp only [hs]; simp [addX,model]; linarith
  · simp only [hs]; simp [addY,negY,model]; linear_combination s*h1

private theorem triple {c x u w s b y v t : ℚ}
    {p : (model 0 c).Nonsingular x y} {q : (model 0 c).Nonsingular u v}
    {r : (model 0 c).Nonsingular w t}
    (hy : y=s*x+b) (hv : v=s*u+b) (ht : t=s*w+b)
    (h1 : x+u+w=s^2) (h2 : x*u+u*w+w*x=c-2*s*b) :
    Point.some _ _ p + Point.some _ _ q + Point.some _ _ r = 0 := by
  subst y v t
  apply add_eq_zero_iff_eq_neg.mpr
  rw [Point.neg_some]
  convert sumOnLine (p := p) (q := q) h1 h2 using 1
  · simp [negY,model]
  · simpa [negY,model] using (nonsingular_neg ..).mpr r

-- For a source line with nonzero intercept b, its three intersection points
-- map to the line with slope s + d/b and intercept b - d*s²/b.
private theorem transformedLine {d x s b : ℚ} (hx : x ≠ 0) (hb : b ≠ 0)
    (he : (s*x+b)^2=x^3-d*x) :
    Y d x (s*x+b) = (s+d/b)*X d x + (b-d*s^2/b) := by
  dsimp [X,Y]
  field_simp
  linear_combination d * he

private theorem transformedSum {d x u w s b : ℚ}
    (hx : x ≠ 0) (hu : u ≠ 0) (hw : w ≠ 0) (hb : b ≠ 0)
    (h1 : x+u+w=s^2) (h2 : x*u+u*w+w*x= -d-2*s*b) (h3 : x*u*w=b^2) :
    X d x + X d u + X d w = (s+d/b)^2 ∧
    X d x * X d u + X d u * X d w + X d w * X d x =
      4*d-2*(s+d/b)*(b-d*s^2/b) := by
  have ha : 1/x+1/u+1/w = (-d-2*s*b)/b^2 := by
    rw [← h3, ← h2]
    field_simp
    ring
  have hb' : 1/x/u+1/u/w+1/w/x = s^2/b^2 := by
    rw [← h3, ← h1]
    field_simp
    ring
  constructor
  · calc
      _ = (x+u+w)-d*(1/x+1/u+1/w) := by unfold X; ring
      _ = _ := by rw [h1,ha]; field_simp; ring
  · calc
      _ = (x*u+u*w+w*x) - d*((x+u+w)*(1/x+1/u+1/w)-3) +
          d^2*(1/x/u+1/u/w+1/w/x) := by unfold X; field_simp; ring
      _ = _ := by rw [h1,h2,ha,hb']; field_simp; ring

-- A source line through (0,0) has two residual roots with product -D.
-- Their images are opposite, including when the original sum is the kernel point.
private theorem kernelPair {D : ℕ} (hd : 0 < D) {x u s y v : ℚ}
    (p : (E D).Nonsingular x y) (q : (E D).Nonsingular u v)
    (hy : y=s*x) (hv : v=s*u)
    (h : x*u = -(D:ℚ)) :
    phi hd (.some _ _ p) + phi hd (.some _ _ q) = 0 := by
  subst y v
  have hd' : (D:ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  have hx : x ≠ 0 := by rintro rfl; simp_all
  have hu : u ≠ 0 := by rintro rfl; simp_all
  simp only [phi,dif_neg hx,dif_neg hu,affine]
  apply Point.add_of_Y_eq
  · unfold X
    field_simp
    linear_combination (x-u)*h
  · simp [negY,F,model,Y]
    field_simp
    linear_combination s*(x+u)*h

private theorem mappedTriple {D : ℕ} (hd : 0 < D) {x u w s b : ℚ}
    (p : (E D).Nonsingular x (s*x+b)) (q : (E D).Nonsingular u (s*u+b))
    (r : (E D).Nonsingular w (s*w+b))
    (h1 : x+u+w=s^2) (h2 : x*u+u*w+w*x= -(D:ℚ)-2*s*b) (h3 : x*u*w=b^2) :
    phi hd (.some _ _ p) + phi hd (.some _ _ q) + phi hd (.some _ _ r) = 0 := by
  by_cases hb : b=0
  · subst b
    simp only [add_zero] at *
    simp only [zero_pow (by decide : 2 ≠ 0), mul_eq_zero] at h3
    rcases h3 with (hx|hu)|hw
    · subst x
      simpa [phi] using
        (kernelPair hd q r (add_zero _) (add_zero _) (by simpa using h2))
    · subst u
      simpa [phi] using
        (kernelPair hd p r (add_zero _) (add_zero _) (by simpa [mul_comm] using h2))
    · subst w
      simpa [phi] using
        (kernelPair hd p q (add_zero _) (add_zero _) (by simpa using h2))
  · have hn : x*u*w ≠ 0 := h3 ▸ pow_ne_zero _ hb
    obtain ⟨hxu,hw⟩ := mul_ne_zero_iff.mp hn
    obtain ⟨hx,hu⟩ := mul_ne_zero_iff.mp hxu
    simp only [phi, dif_neg hx, dif_neg hu, dif_neg hw, affine]
    obtain ⟨ha,hb'⟩ := transformedSum hx hu hw hb h1 h2 h3
    exact triple (transformedLine hx hb (eqE p)) (transformedLine hu hb (eqE q))
      (transformedLine hw hb (eqE r)) ha hb'

private theorem affineAdd {D : ℕ} (hd : 0 < D) {x u y v : ℚ}
    (p : (E D).Nonsingular x y) (q : (E D).Nonsingular u v)
    (hn : ¬(x=u ∧ y=(E D).negY u v)) :
    phi hd (.some _ _ p + .some _ _ q) = phi hd (.some _ _ p) + phi hd (.some _ _ q) := by
  let s := (E D).slope x u y v
  let b := y-s*x
  let w := (E D).addX x u s
  have h1 : x+u+w=s^2 := by simp [w,addX,E,model]
  have hy : y=s*x+b := by dsimp [b]; ring
  have hv : v=s*u+b := by
    by_cases e : x=u
    · exact ((Y_eq_of_Y_ne (by exact p.1) (by exact q.1) e (not_and.mp hn e))).symm.trans (e ▸ hy)
    · have hs : s*(x-u)=y-v := ((div_eq_iff (sub_ne_zero.mpr e)).mp (slope_of_X_ne (W := E D) e).symm).symm
      dsimp [b]; linarith
  have h2 : x*u+u*w+w*x= -(D:ℚ)-2*s*b := by
    by_cases e : x=u
    · subst u
      have k := not_and.mp hn rfl
      have hy' : y=v := hy.trans hv.symm
      have hs := (slope_of_Y_ne (W := E D) rfl k)
      change s = _ at hs
      have ht := (div_eq_iff (sub_ne_zero.mpr (hy' ▸ k))).mp hs.symm
      simp [negY,E,model] at ht
      linear_combination 2*x*h1 + ht.symm - 2*s*hy
    · apply mul_left_cancel₀ (sub_ne_zero.mpr e)
      have hp := eqE p
      have hq := eqE q
      rw [hy] at hp
      rw [hv] at hq
      linear_combination (x^2-u^2)*h1 + hp - hq
  have h3 : x*u*w=b^2 := by
    have hp := eqE p
    rw [hy] at hp
    linear_combination x*h2 - x^2*h1 - hp
  have hr := nonsingular_negAdd p q hn
  have ht : (E D).negAddY x u y s = s*w+b := by unfold negAddY; change s*(w-x)+y=_; dsimp [b]; ring
  change (E D).Nonsingular w ((E D).negAddY x u y s) at hr
  rw [ht] at hr
  have hh : phi hd (.some _ _ p) + phi hd (.some _ _ q) + phi hd (.some _ _ hr) = 0 := by
    have convertPair {x u w s b y v : ℚ} (p : (E D).Nonsingular x y)
        (q : (E D).Nonsingular u v) (r : (E D).Nonsingular w (s*w+b))
        (hy : y=s*x+b) (hv : v=s*u+b) (a : x+u+w=s^2)
        (a' : x*u+u*w+w*x= -(D:ℚ)-2*s*b) (a'' : x*u*w=b^2) :
        phi hd (.some _ _ p) + phi hd (.some _ _ q) + phi hd (.some _ _ r) = 0 := by
      subst y v
      exact mappedTriple hd _ _ _ a a' a''
    exact convertPair p q hr hy hv h1 h2 h3
  rw [eq_neg_of_add_eq_zero_left hh, ← phi_neg]
  apply congrArg
  rw [Point.add_some hn, Point.neg_some]
  congr 1
  change (E D).negY w ((E D).negAddY x u y s) = _
  rw [ht]

/-- The rational two-isogeny with kernel generated by the affine origin. -/
noncomputable def isogeny {D : ℕ} (hd : 0 < D) : (E D).Point →+ (F D).Point where
  toFun := phi hd
  map_zero' := rfl
  map_add' P Q := by
    cases P with
    | zero => simp [← Point.zero_def, show phi hd 0 = 0 from rfl]
    | some x y p =>
      cases Q with
      | zero => simp [← Point.zero_def, show phi hd 0 = 0 from rfl]
      | some u v q =>
        by_cases hn : x=u ∧ y=(E D).negY u v
        · obtain ⟨rfl, rfl⟩ := hn
          change phi hd (-Point.some x v q + Point.some x v q) =
            phi hd (-Point.some x v q) + phi hd (Point.some x v q)
          rw [phi_neg, neg_add_cancel, neg_add_cancel]
          rfl
        · exact affineAdd hd p q hn

theorem kernel_iff {D : ℕ} (hd : 0 < D) (P : (E D).Point) :
    isogeny hd P = 0 ↔ P = 0 ∨ P = affine (E_discriminant_ne_zero hd) 0 0
      (by simp [E,model]) := by
  cases P with
  | zero => simp [← Point.zero_def]
  | some x y p =>
    change phi hd (.some x y p) = 0 ↔ _
    by_cases hx : x=0
    · subst x
      have he := eqE p
      have hy : y=0 := by simpa using he
      subst y
      simp [phi,affine]
    · simp [phi,hx,affine,Point.some_ne_zero]

theorem image_base {D : ℕ} (hd : 0 < D) (v : PositivePoints D 0)
    (P : (E D).Point) (n : ℕ) (h : (positiveCurveEquiv D hd v).val = n • P) :
    imagePoint hd v = n • isogeny hd P := by
  rw [← phi_positive]
  change isogeny hd _ = _
  rw [h,map_nsmul]

theorem image_translate {D : ℕ} (hd : 0 < D) (v : PositivePoints D 0)
    (P S : (E D).Point) (n : ℕ) (h : (positiveCurveEquiv D hd v).val = n • P + S) :
    imagePoint hd v = n • isogeny hd P + isogeny hd S := by
  rw [← phi_positive]
  change isogeny hd _ = _
  rw [h,map_add,map_nsmul]

theorem generator_images :
    isogeny (by decide) P₂ = Q₂ ∧ isogeny (by decide) P₂₂₅ = Q₂₂₅ ∧
      isogeny (by decide) S = T := by
  change phi (by decide) P₂ = Q₂ ∧ phi (by decide) P₂₂₅ = Q₂₂₅ ∧ phi (by decide) S = T
  norm_num [P₂,Q₂,P₂₂₅,Q₂₂₅,S,T,phi,affine,X,Y]

end DivPairsIsogeny

end

-- Source: jobs/r5-isogeny-astra/SourceEnumeration.lean
section

namespace DivPairsIsogeny
open DivPairsCurve DivPairsClosure DivPairsReferee

/-- Transfer a labeled enumeration on the positive source branch to the target group. -/
noncomputable def ofSourceEnumeration {D : ℕ} (hd : 0 < D) {Extra : Type}
    (P U : (E D).Point) (e : ℕ+ ⊕ Extra ≃ PositivePoints D 0) (index : Extra → ℕ+)
    (base : ∀ j : ℕ+, (positiveCurveEquiv D hd (e (.inl j))).val = (j : ℕ) • P)
    (extra : ∀ j : Extra, (positiveCurveEquiv D hd (e (.inr j))).val = (index j : ℕ) • P + U) :
    RemainingGroupInputs D hd Extra (isogeny hd P) (isogeny hd U) where
  enumeration := e
  extra_index := index
  base_formula j := image_base hd _ _ _ (base j)
  extra_formula j := image_translate hd _ _ _ _ (extra j)


private def ordinate {W : WeierstrassCurve.Affine ℚ} : W.Point → ℚ
  | .zero => 0
  | .some _ y _ => y

theorem image_ordinate_pos {D : ℕ} (hd : 0 < D) (v : PositivePoints D 0) :
    0 < ordinate (imagePoint hd v) := by
  have hx : 0 < v.val.1 := v.property.1
  have hr : 0 < v.val.2 := v.property.2.1
  change 0 < v.val.1 * v.val.2 * (1 + (D:ℚ)/v.val.1^2)
  positivity

theorem double_Q₂_ordinate : ordinate (2 • Q₂) = -791/216 := by
  rw [two_nsmul]
  unfold Q₂ affine
  rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne (by norm_num [WeierstrassCurve.Affine.negY,F,model])]
  norm_num [ordinate,WeierstrassCurve.Affine.addY,WeierstrassCurve.Affine.slope,
    WeierstrassCurve.Affine.negY,F,model]

/-- The required base formula at index two contradicts the positive ordinate. -/
theorem no_unsigned_inputs_two {Extra : Type} (U : (F 2).Point) :
    IsEmpty (RemainingGroupInputs 2 (by decide) Extra Q₂ U) := by
  constructor
  intro I
  let j : ℕ+ := ⟨2, by decide⟩
  have hp := image_ordinate_pos (by decide : 0 < 2) (I.enumeration (.inl j))
  rw [I.base_formula] at hp
  change 0 < ordinate (2 • Q₂) at hp
  rw [double_Q₂_ordinate] at hp
  norm_num at hp

theorem double_Q₂₂₅_ordinate_neg : ordinate (2 • Q₂₂₅) < 0 := by
  rw [two_nsmul]
  unfold Q₂₂₅ affine
  rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne
    (by norm_num [WeierstrassCurve.Affine.negY,F,model])]
  norm_num [ordinate,WeierstrassCurve.Affine.addY,WeierstrassCurve.Affine.slope,
    WeierstrassCurve.Affine.negY,F,model]

theorem no_unsigned_inputs_225 {Extra : Type} (U : (F 225).Point) :
    IsEmpty (RemainingGroupInputs 225 (by decide) Extra Q₂₂₅ U) := by
  constructor
  intro I
  let j : ℕ+ := ⟨2, by decide⟩
  have hp := image_ordinate_pos (by decide : 0 < 225) (I.enumeration (.inl j))
  rw [I.base_formula] at hp
  exact (not_lt_of_gt hp) double_Q₂₂₅_ordinate_neg

/-- A source enumeration up to sign transfers to the same target x-coordinate. -/
theorem image_x_of_sign {D : ℕ} (hd : 0 < D) (v : PositivePoints D 0) (R : (E D).Point)
    (h : (positiveCurveEquiv D hd v).val = R ∨ (positiveCurveEquiv D hd v).val = -R) :
    xCoord (imagePoint hd v) = xCoord (isogeny hd R) := by
  rw [← phi_positive]
  rcases h with e | e
  · exact congrArg (fun P => xCoord (phi hd P)) e
  · rw [e,phi_neg]
    change xCoord (-(isogeny hd R)) = xCoord (isogeny hd R)
    cases isogeny hd R <;> rfl

end DivPairsIsogeny

end

-- Source: jobs/r5-signed-count/SignedClosure.lean
section

namespace DivPairsSigned

open DivPairsClosure

open Classical DivPairsReferee DivPairsCurve DivPairsPrimitive
open WeierstrassCurve WeierstrassCurve.Affine

/-- The remaining group and height inputs for one fixed curve. The
enumeration matches the x-coordinates of the given multiples and translates.
The local hypotheses refer to the actual x-denominators. -/
structure CurveInputs (D : ℕ) (hD : 0 < D) (Extra : Type) (Q T : (F D).Point) where
  enumeration : ℕ+ ⊕ Extra ≃ PositivePoints D 0
  base_x : ∀ j : ℕ+, xCoord (imagePoint hD (enumeration (.inl j))) = xCoord ((j : ℕ) • Q)
  extra_index : Extra → ℕ+
  extra_x : ∀ j : Extra,
    xCoord (imagePoint hD (enumeration (.inr j))) = xCoord ((extra_index j : ℕ) • Q + T)
  localSubgroup : ℕ → AddSubgroup (F D).Point
  local_iff : ∀ p, p.Prime → ∀ R, R ∈ localSubgroup p ↔ R = 0 ∨ p ∣ (xCoord R).den
  valuation : ∀ p j m : ℕ, p.Prime → 0 < j → 0 < m → p ∣ (xCoord (j • Q)).den →
    (xCoord ((j * m) • Q)).den.factorization p =
      (xCoord (j • Q)).den.factorization p + 2 * m.factorization p
  quadratic_height : ∃ H C : ℝ, 0 < H ∧ 0 ≤ C ∧ ∀ j : ℕ+,
    |height (enumeration (.inl j)) - H * (j.val : ℝ)^2| ≤ C

variable {D : ℕ} {hD : 0 < D} {Extra : Type} {Q T : (F D).Point}

noncomputable def CurveInputs.base (I : CurveInputs D hD Extra Q T) (j : ℕ) : ℕ :=
  if hj : 0 < j then (I.enumeration (.inl ⟨j, hj⟩)).val.2.den else 0

noncomputable def CurveInputs.extra (I : CurveInputs D hD Extra Q T) (j : Extra) : ℕ :=
  (I.enumeration (.inr j)).val.2.den

noncomputable def CurveInputs.rank (I : CurveInputs D hD Extra Q T) (p : ℕ) : ℕ :=
  addOrderOf (QuotientAddGroup.mk' (I.localSubgroup p) Q)

private theorem CurveInputs.base_pos (I : CurveInputs D hD Extra Q T) {j : ℕ} (hj : 0 < j) :
    0 < I.base j := by
  rw [CurveInputs.base, dif_pos hj]
  exact Rat.den_pos _

/-- Affine images have strictly positive x, so equality of x rules out infinity. -/
theorem nonzero_of_image_x {t : ℕ} (v : PositivePoints D t) (R : (F D).Point)
    (h : xCoord (imagePoint hD v) = xCoord R) : R ≠ 0 := by
  rintro rfl
  change v.val.2 ^ 2 = 0 at h
  exact (pow_ne_zero 2 (ne_of_gt v.property.2.1)) h

/-- Every positive natural multiple of the base point is nonzero. -/
theorem CurveInputs.base_nontorsion (I : CurveInputs D hD Extra Q T) (j : ℕ+) :
    (j : ℕ) • Q ≠ 0 :=
  nonzero_of_image_x _ _ (I.base_x j)

private theorem CurveInputs.base_x_den (I : CurveInputs D hD Extra Q T) {j : ℕ} (hj : 0 < j) :
    (xCoord (j • Q)).den = (I.base j)^2 := by
  rw [CurveInputs.base, dif_pos hj]
  have he := I.base_x ⟨j, hj⟩
  change xCoord (imagePoint hD (I.enumeration (.inl ⟨j, hj⟩))) = xCoord (j • Q) at he
  rw [← he, imagePoint_den]

private theorem CurveInputs.rank_spec (I : CurveInputs D hD Extra Q T)
    {p : ℕ} (hp : p.Prime) (j : ℕ) :
    p ∣ I.base j ↔ I.rank p ∣ j := by
  by_cases hj : 0 < j
  · have hne : j • Q ≠ 0 := by
      exact I.base_nontorsion ⟨j, hj⟩
    rw [CurveInputs.rank, ← rank_from_subgroup, I.local_iff p hp, or_iff_right hne, I.base_x_den hj]
    exact ⟨fun h => h.trans (dvd_pow_self _ (by decide)), hp.dvd_of_dvd_pow⟩
  · obtain rfl : j = 0 := by omega
    simp [CurveInputs.base]

private theorem CurveInputs.val_spec (I : CurveInputs D hD Extra Q T)
    (p j m : ℕ) (hp : p.Prime) (hj : 0 < j) (hm : 0 < m) (hd : p ∣ I.base j) :
    (I.base (j * m)).factorization p = (I.base j).factorization p + m.factorization p := by
  have hd' : p ∣ (xCoord (j • Q)).den := by
    rw [I.base_x_den hj]
    exact hd.trans (dvd_pow_self _ (by decide))
  have he := I.valuation p j m hp hj hm hd'
  rw [I.base_x_den (Nat.mul_pos hj hm), I.base_x_den hj, Nat.factorization_pow,
    Nat.factorization_pow] at he
  simp only [Finsupp.smul_apply, nsmul_eq_mul] at he
  omega

private theorem CurveInputs.fresh (I : CurveInputs D hD Extra Q T) :
    ∃ N : ℕ, ∀ j > N, PrimitiveAt I.base j := by
  obtain ⟨H, C, hH, hC, hheight⟩ := I.quadratic_height
  have hlog : 0 ≤ Real.log (2 * (D : ℝ)) := by
    have h : (1 : ℝ) ≤ D := by exact_mod_cast hD
    exact Real.log_nonneg (by linarith)
  refine eventual_primitive_of_growth I.base I.rank (fun _ hj => I.base_pos hj)
    (fun _ hp j _ => I.rank_spec hp j) I.val_spec hH
    (C := (C + Real.log (2 * (D : ℝ))) / 4) (C' := C / 2)
    (by positivity) (by positivity) ?_ ?_
  · intro j hj
    rw [CurveInputs.base, dif_pos hj]
    have hb := (height_bounds hD (I.enumeration (.inl ⟨j, hj⟩))).2
    have ha := (abs_le.mp (hheight ⟨j, hj⟩)).1
    dsimp at ha
    linarith
  · intro j hj
    rw [CurveInputs.base, dif_pos hj]
    have hb := (height_bounds hD (I.enumeration (.inl ⟨j, hj⟩))).1
    have ha := (abs_le.mp (hheight ⟨j, hj⟩)).2
    dsimp at ha
    linarith

private def restrictPoint {t : ℕ} (v : PositivePoints D 0) (hd : v.val.2.den ∣ t) :
    PositivePoints D t := ⟨v.val, v.property.1, v.property.2.1, v.property.2.2.1, hd⟩

private theorem integral_label_unique (I : CurveInputs D hD Extra Q T)
    (hcard : Nat.card (PositivePoints D 1) = 1) (hq : (xCoord Q).den = 1)
    {z : ℕ+ ⊕ Extra} (hz : (I.enumeration z).val.2.den = 1) :
    z = .inl 1 := by
  let v := I.enumeration (.inl 1)
  have h₁ : v.val.2.den = 1 := by
    have he := imagePoint_den hD v
    change (xCoord (imagePoint hD (I.enumeration (.inl 1)))).den = v.val.2.den ^ 2 at he
    rw [I.base_x 1] at he
    change (xCoord (1 • Q)).den = v.val.2.den ^ 2 at he
    rw [one_nsmul, hq] at he
    have hp := Rat.den_pos v.val.2
    nlinarith
  have hsub := (Nat.card_eq_one_iff_unique.mp hcard).1
  have he := @Subsingleton.elim _ hsub
    (restrictPoint (I.enumeration z) (by simp [hz]))
    (restrictPoint v (by simp [h₁]))
  exact I.enumeration.injective (Subtype.ext (congrArg (fun v : PositivePoints D 1 => v.val) he))

private noncomputable def CurveInputs.denominatorData (I : CurveInputs D hD Extra Q T)
    (hcard : Nat.card (PositivePoints D 1) = 1) (hq : (xCoord Q).den = 1)
    (ht : Nonempty Extra → T ≠ 0 ∧ 2 • T = 0 ∧ (xCoord T).den = 1) :
    DenominatorData Extra := by
  let N := Classical.choose I.fresh
  have hf := Classical.choose_spec I.fresh
  refine { base := I.base
           extra := I.extra
           rank := I.rank
           cutoff := N
           base_zero := by simp [CurveInputs.base]
           base_pos := fun _ => I.base_pos
           base_one := ?_
           base_integral := ?_
           extra_nonintegral := ?_
           rank_spec := fun _ => I.rank_spec
           primitive := hf
           extra_exclusion := ?_ }
  · have he := I.base_x_den (show 0 < 1 by decide)
    rw [one_nsmul, hq] at he
    have hp := I.base_pos (show 0 < 1 by decide)
    nlinarith
  · intro j hj
    by_cases h : 0 < j
    · rw [CurveInputs.base, dif_pos h] at hj
      have he := integral_label_unique I hcard hq hj
      exact congrArg PNat.val (Sum.inl.inj he)
    · simp [CurveInputs.base, h] at hj
  · intro j hj
    have he := integral_label_unique I hcard hq hj
    cases he
  · intro p ℓ hp hℓ h₂ hpℓ j hd
    obtain ⟨hT, hT₂, hTint⟩ := ht ⟨j⟩
    have hu : T ∉ I.localSubgroup p := by
      rw [I.local_iff p hp, hTint]
      exact fun h => h.elim hT hp.not_dvd_one
    have hb : ℓ • Q ∈ I.localSubgroup p :=
      (rank_from_subgroup _ _ _).mpr ((I.rank_spec hp ℓ).mp hpℓ)
    have hjmem : (I.extra_index j : ℕ) • Q + T ∈ I.localSubgroup p := by
      rw [I.local_iff p hp, ← I.extra_x j, imagePoint_den]
      exact Or.inr (hd.trans (dvd_pow_self _ (by decide)))
    exact odd_order_translate (hℓ.odd_of_ne_two (by omega)) hb hu hT₂ _ hjmem

private noncomputable def positiveLabelEquiv (I : CurveInputs D hD Extra Q T)
    {t : ℕ} (ht : 0 < t) (hcard : Nat.card (PositivePoints D 1) = 1)
    (hq : (xCoord Q).den = 1) (hT : Nonempty Extra → T ≠ 0 ∧ 2 • T = 0 ∧ (xCoord T).den = 1) :
    PositivePoints D t ≃ {i : ℕ ⊕ Extra // (I.denominatorData hcard hq hT).denom i ∣ t} := by
  let A := I.denominatorData hcard hq hT
  change PositivePoints D t ≃ {i : ℕ ⊕ Extra // A.denom i ∣ t}
  let g : {i : ℕ ⊕ Extra // A.denom i ∣ t} → ℕ+ ⊕ Extra := fun ⟨i, hi⟩ =>
    match i with
    | .inl j =>
      .inl ⟨j, by
        by_contra! hj
        have hzero : j = 0 := by omega
        subst j
        exact ht.ne' (zero_dvd_iff.mp (A.base_zero ▸ hi))⟩
    | .inr j => .inr j
  let f : {i : ℕ ⊕ Extra // A.denom i ∣ t} → PositivePoints D t := fun i =>
    restrictPoint (I.enumeration (g i)) (by
      rcases i with ⟨j | j, hj⟩
      · have hp : 0 < j := by
          by_contra! h
          obtain rfl : j = 0 := by omega
          exact ht.ne' (zero_dvd_iff.mp (A.base_zero ▸ hj))
        change I.base j ∣ t at hj
        rw [CurveInputs.base, dif_pos hp] at hj
        exact hj
      · exact hj)
  refine (Equiv.ofBijective f ⟨?_, ?_⟩).symm
  · intro i i' he
    have h := I.enumeration.injective (Subtype.ext (congrArg (fun v : PositivePoints D t => v.val) he) :
      I.enumeration (g i) = I.enumeration (g i'))
    apply Subtype.ext
    rcases i with ⟨j | j, hj⟩ <;> rcases i' with ⟨j' | j', hj'⟩
    · exact congrArg Sum.inl (congrArg PNat.val (Sum.inl.inj h))
    · simp [g] at h
    · simp [g] at h
    · exact congrArg Sum.inr (Sum.inr.inj h)
  · intro v
    let v₀ : PositivePoints D 0 := ⟨v.val, v.property.1, v.property.2.1, v.property.2.2.1, dvd_zero _⟩
    have he := I.enumeration.apply_symm_apply v₀
    cases hh : I.enumeration.symm v₀ with
    | inl j =>
      rw [hh] at he
      obtain ⟨j, hj⟩ := j
      have hd : A.denom (.inl j) ∣ t := by
        change I.base j ∣ t
        rw [CurveInputs.base, dif_pos hj, he]
        exact v.property.2.2.2
      refine ⟨⟨.inl j, hd⟩, Subtype.ext ?_⟩
      exact congrArg (fun v : PositivePoints D 0 => v.val) he
    | inr j =>
      rw [hh] at he
      have hd : A.denom (.inr j) ∣ t := by
        change (I.enumeration (.inr j)).val.2.den ∣ t
        rw [he]
        exact v.property.2.2.2
      refine ⟨⟨.inr j, hd⟩, Subtype.ext ?_⟩
      exact congrArg (fun v : PositivePoints D 0 => v.val) he

/-- Exact A397656 conclusion from curve-specific group, local and height data.
All count, integrality, growth-to-primitive and selection steps are internal. -/
theorem a397656_of_signed_curve_inputs
    (I₂ : CurveInputs 2 (by decide) Empty Q₂ 0)
    (I₂₂₅ : CurveInputs 225 (by decide) ℕ Q₂₂₅ DivPairsCurve.T) :
    ∀ n : ℕ, ∃ k : ℕ, 1 ≤ k ∧ OMA.S_oeis_a397656.b k = n := by
  have hq₂ : (xCoord Q₂).den = 1 := rfl
  have hq₂₂₅ : (xCoord Q₂₂₅).den = 1 := rfl
  have hT₂ : Nonempty Empty → (0 : (F 2).Point) ≠ 0 ∧ 2 • (0 : (F 2).Point) = 0 ∧
      (xCoord (0 : (F 2).Point)).den = 1 := by rintro ⟨j⟩; exact j.elim
  have hT₂₂₅ : Nonempty ℕ → DivPairsCurve.T ≠ 0 ∧ 2 • DivPairsCurve.T = 0 ∧
      (xCoord DivPairsCurve.T).den = 1 :=
    fun _ => ⟨torsion_T.1, torsion_T.2, rfl⟩
  exact main_of_curve_inputs
    (I₂.denominatorData unique_integral_2 hq₂ hT₂)
    (I₂₂₅.denominatorData unique_integral_225 hq₂₂₅ hT₂₂₅)
    (fun _ ht => positiveLabelEquiv I₂ ht unique_integral_2 hq₂ hT₂)
    (fun _ ht => positiveLabelEquiv I₂₂₅ ht unique_integral_225 hq₂₂₅ hT₂₂₅)


end DivPairsSigned

namespace DivPairsSigned

open DivPairsClosure

open DivPairsReferee DivPairsCurve DivPairsPrimitive
open WeierstrassCurve WeierstrassCurve.Affine

theorem image_x_injective {D : ℕ} (hD : 0 < D) :
    Function.Injective (fun v : PositivePoints D 0 => xCoord (imagePoint hD v)) := by
  rintro ⟨⟨x, r⟩, hx, hr, he, _⟩ ⟨⟨x', r'⟩, hx', hr', he', _⟩ hh
  change (0 : ℚ) < x at hx
  change (0 : ℚ) < x' at hx'
  change (0 : ℚ) < r at hr
  change (0 : ℚ) < r' at hr'
  change r ^ 2 = x - (D : ℚ) / x at he
  change r' ^ 2 = x' - (D : ℚ) / x' at he'
  change r ^ 2 = r' ^ 2 at hh
  have hr_eq : r = r' := (sq_eq_sq₀ hr.le hr'.le).mp hh
  subst r'
  have hd : (0 : ℚ) < D := by exact_mod_cast hD
  have hsum : 0 < x + x' - r ^ 2 := by
    have h := div_pos hd hx
    linarith
  field_simp at he he'
  have hprod : (x - x') * (x + x' - r ^ 2) = 0 := by
    linear_combination he' - he
  have hx_eq := sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right hsum.ne')
  subst x'
  rfl

theorem quadratic_height_of_signed_coordinates
    {D : ℕ} (hD : 0 < D) {Extra : Type} {Q : (F D).Point}
    (e : ℕ+ ⊕ Extra ≃ PositivePoints D 0)
    (hbase : ∀ j : ℕ+, xCoord (imagePoint hD (e (.inl j))) = xCoord ((j : ℕ) • Q))
    {M : ℝ} (hM : 0 ≤ M)
    (hpara : ∀ P R : (F D).Point, |naiveHeight (P + R) + naiveHeight (P - R) -
      2 * (naiveHeight P + naiveHeight R)| ≤ M) :
    ∃ H C : ℝ, 0 < H ∧ 0 ≤ C ∧ ∀ j : ℕ+,
      |height (e (.inl j)) - H * (j.val : ℝ)^2| ≤ C := by
  have hunbounded : ∀ C : ℝ, ∃ n : ℕ, C < naiveHeight (n • Q) := by
    intro C
    by_contra! hb
    let s : Set ℚ := {q | Height.logHeight₁ q ≤ C}
    have hs : s.Finite := Northcott.finite_le C
    let : Finite s := hs
    let g : ℕ → s := fun n => ⟨xCoord ((n + 1) • Q), hb (n + 1)⟩
    apply not_injective_infinite_finite g
    intro n m he
    have hh := congrArg (fun q : s => q.val) he
    change xCoord ((n + 1) • Q) = xCoord ((m + 1) • Q) at hh
    have hn := hbase ⟨n + 1, Nat.succ_pos _⟩
    have hm := hbase ⟨m + 1, Nat.succ_pos _⟩
    change xCoord (imagePoint hD (e (.inl ⟨n + 1, Nat.succ_pos _⟩))) = xCoord ((n + 1) • Q) at hn
    change xCoord (imagePoint hD (e (.inl ⟨m + 1, Nat.succ_pos _⟩))) = xCoord ((m + 1) • Q) at hm
    rw [← hn, ← hm] at hh
    have h := congrArg PNat.val (Sum.inl.inj (e.injective (image_x_injective hD hh)))
    exact Nat.succ.inj h
  obtain ⟨H, C, hH, hC, hc⟩ :=
    quadratic_growth_of_parallelogram naiveHeight Q hM hpara hunbounded
  refine ⟨H, C, hH, hC, fun j => ?_⟩
  rw [height_eq_naive hD]
  unfold naiveHeight
  rw [hbase]
  exact hc j.val


end DivPairsSigned

end

-- Source: jobs/r5-signed-count/SignedLocalBridge.lean
section

namespace DivPairsSigned

open WeierstrassCurve DivPairsCurve DivPairsReferee

private structure LocalData (W : Affine ℚ) where
  subgroup : ℕ → AddSubgroup W.Point
  mem_iff : ∀ p, p.Prime → ∀ R, R ∈ subgroup p ↔ R = 0 ∨ p ∣ (xCoord R).den
  valuation : ∀ p, p.Prime → ∀ (P : W.Point) (m : ℕ), 0 < m → p ∣ (xCoord P).den →
    (xCoord (m • P)).den.factorization p =
      (xCoord P).den.factorization p + 2 * m.factorization p

private noncomputable def shortLocal (c : ℤ) : LocalData (model 0 (c : ℚ)) where
  subgroup p := if hp : p.Prime then DivPairsCurve.Local.denominatorSubgroup p hp c else ⊥
  mem_iff p hp R := by
    classical
    simpa only [dif_pos hp] using DivPairsCurve.Local.mem_denominatorSubgroup p hp c R
  valuation p hp _ _ hm hP := DivPairsCurve.Local.denominator_factorization_nsmul p hp c hm hP

private noncomputable def dualLocal (D : ℕ) : LocalData (F D) := by
  let c : ℤ := 4 * Int.ofNat D
  have h : model 0 (Int.cast c : ℚ) = F D := by simp [c, F]
  exact cast (congrArg LocalData h) (shortLocal c)

/-- The group and height inputs still required by the parent proof. -/
structure RemainingCurveInputs (D : ℕ) (hD : 0 < D)
    (Extra : Type) (Q T : (F D).Point) where
  enumeration : ℕ+ ⊕ Extra ≃ PositivePoints D 0
  base_x : ∀ j : ℕ+, xCoord (DivPairsClosure.imagePoint hD (enumeration (.inl j))) = xCoord ((j : ℕ) • Q)
  extra_index : Extra → ℕ+
  extra_x : ∀ j : Extra,
    xCoord (DivPairsClosure.imagePoint hD (enumeration (.inr j))) = xCoord ((extra_index j : ℕ) • Q + T)
  quadratic_height : ∃ H C : ℝ, 0 < H ∧ 0 ≤ C ∧ ∀ j : ℕ+,
    |DivPairsClosure.height (enumeration (.inl j)) - H * (j.val : ℝ)^2| ≤ C

/-- Fill the parent bridge's local fields from the unconditional local theorems. -/
noncomputable def RemainingCurveInputs.toCurveInputs
    {D : ℕ} {hD : 0 < D} {Extra : Type} {Q T : (F D).Point}
    (I : RemainingCurveInputs D hD Extra Q T) : CurveInputs D hD Extra Q T where
  enumeration := I.enumeration
  base_x := I.base_x
  extra_index := I.extra_index
  extra_x := I.extra_x
  localSubgroup := (dualLocal D).subgroup
  local_iff := (dualLocal D).mem_iff
  valuation p j m hp _ hm hP := by
    rw [mul_nsmul]
    exact (dualLocal D).valuation p hp (j • Q) m hm hP
  quadratic_height := I.quadratic_height

theorem a397656_of_group_and_height
    (I₂ : RemainingCurveInputs 2 (by decide) Empty Q₂ 0)
    (I₂₂₅ : RemainingCurveInputs 225 (by decide) ℕ Q₂₂₅ DivPairsCurve.T) :
    ∀ n : ℕ, ∃ k : ℕ, 1 ≤ k ∧ OMA.S_oeis_a397656.b k = n :=
  a397656_of_signed_curve_inputs I₂.toCurveInputs I₂₂₅.toCurveInputs


end DivPairsSigned

end

-- Source: jobs/r5-signed-count/SignedHeight.lean
section

namespace DivPairsSigned

open DivPairsClosure

open DivPairsCurve DivPairsReferee

/-- The enumeration and its compatibility with the group law on a fixed dual curve. -/
structure RemainingGroupInputs (D : ℕ) (hD : 0 < D)
    (Extra : Type) (Q T : (F D).Point) where
  enumeration : ℕ+ ⊕ Extra ≃ PositivePoints D 0
  base_x : ∀ j : ℕ+, xCoord (imagePoint hD (enumeration (.inl j))) = xCoord ((j : ℕ) • Q)
  extra_index : Extra → ℕ+
  extra_x : ∀ j : Extra,
    xCoord (imagePoint hD (enumeration (.inr j))) = xCoord ((extra_index j : ℕ) • Q + T)

/-- Supply the quadratic height bound from the affine parallelogram law. -/
noncomputable def RemainingGroupInputs.toRemainingCurveInputs
    {D : ℕ} {hD : 0 < D} {Extra : Type} {Q T : (F D).Point}
    (I : RemainingGroupInputs D hD Extra Q T) : RemainingCurveInputs D hD Extra Q T where
  enumeration := I.enumeration
  base_x := I.base_x
  extra_index := I.extra_index
  extra_x := I.extra_x
  quadratic_height := by
    have hd : (0 : ℚ) < D := by exact_mod_cast hD
    obtain ⟨M, hM, hpara⟩ := DivPairsHeight.affine_parallelogram (4 * (D : ℚ))
      (mul_ne_zero (by norm_num) hd.ne')
    exact quadratic_height_of_signed_coordinates hD I.enumeration I.base_x hM hpara

/-- A397656 from the curve enumerations and their group-law formulas. -/
theorem a397656_of_group
    (I₂ : RemainingGroupInputs 2 (by decide) Empty Q₂ 0)
    (I₂₂₅ : RemainingGroupInputs 225 (by decide) ℕ Q₂₂₅ DivPairsCurve.T) :
    ∀ n : ℕ, ∃ k : ℕ, 1 ≤ k ∧ OMA.S_oeis_a397656.b k = n :=
  a397656_of_group_and_height I₂.toRemainingCurveInputs I₂₂₅.toRemainingCurveInputs


end DivPairsSigned

end

-- Source: jobs/r5-signed-count/SignedSource.lean
section

namespace DivPairsSigned

open DivPairsClosure DivPairsCurve DivPairsIsogeny DivPairsReferee
open WeierstrassCurve WeierstrassCurve.Affine

/-- Exactly one of the two signs has positive ordinate when x is positive
and the point is not killed by doubling. The test involves only rationals. -/
theorem branch_sign {D : ℕ} (R : (E D).Point) (hx : 0 < xCoord R)
    (h₂ : 2 • R ≠ 0) : branch D R ∨ branch D (-R) := by
  cases R with
  | zero => exact (lt_irrefl 0 hx).elim
  | some x y h =>
    rcases lt_trichotomy y 0 with hy | rfl | hy
    · right
      rw [Affine.Point.neg_some]
      change 0 < x ∧ 0 < (E D).negY x y
      exact ⟨hx, by simpa [Affine.negY, E, model] using hy⟩
    · exfalso
      apply h₂
      rw [two_nsmul]
      apply Affine.Point.add_self_of_Y_eq
      simp [Affine.negY, E, model]
    · exact Or.inl ⟨hx, hy⟩

theorem branch_neg_disjoint {D : ℕ} (R : (E D).Point) (h : branch D R) :
    ¬ branch D (-R) := by
  cases R with
  | zero => exact h.elim
  | some x y hw =>
    rw [Affine.Point.neg_some]
    change ¬ (0 < x ∧ 0 < (E D).negY x y)
    intro hn
    have hy : 0 < y := h.2
    have hny : y < 0 := by simpa [Affine.negY, E, model] using hn.2
    exact (lt_asymm hy hny)

instance {D : ℕ} (R : (E D).Point) : Decidable (branch D R) :=
  match R with
  | .zero => inferInstanceAs (Decidable False)
  | .some x y _ => inferInstanceAs (Decidable (0 < x ∧ 0 < y))

/-- Select the positive-ordinate sign by a rational comparison. -/
def positiveRepresentative {D : ℕ} (R : (E D).Point) (hx : 0 < xCoord R)
    (h₂ : 2 • R ≠ 0) : {A : (E D).Point // branch D A} :=
  if h : branch D R then ⟨R, h⟩ else ⟨-R, (branch_sign R hx h₂).resolve_left h⟩

theorem positiveRepresentative_spec {D : ℕ} (R : (E D).Point) (hx : 0 < xCoord R)
    (h₂ : 2 • R ≠ 0) :
    (positiveRepresentative R hx h₂).val = R ∨
      (positiveRepresentative R hx h₂).val = -R := by
  unfold positiveRepresentative
  split <;> simp

/-- The positive source points, labeled by positive multiples and translates
up to sign. The equivalence enforces coverage and forbids duplicate labels. -/
structure SourceInputs (D : ℕ) (hD : 0 < D)
    (Extra : Type) (P U : (E D).Point) where
  enumeration : ℕ+ ⊕ Extra ≃ PositivePoints D 0
  base_sign : ∀ j : ℕ+,
    let A := (positiveCurveEquiv D hD (enumeration (.inl j))).val
    A = (j : ℕ) • P ∨ A = -((j : ℕ) • P)
  extra_index : Extra → ℕ+
  extra_sign : ∀ j : Extra,
    let A := (positiveCurveEquiv D hD (enumeration (.inr j))).val
    let R := (extra_index j : ℕ) • P + U
    A = R ∨ A = -R

/-- Descend signed source labels through Astra's additive isogeny. -/
noncomputable def SourceInputs.toRemainingGroupInputs
    {D : ℕ} {hD : 0 < D} {Extra : Type} {P U : (E D).Point}
    (I : SourceInputs D hD Extra P U) :
    RemainingGroupInputs D hD Extra (isogeny hD P) (isogeny hD U) where
  enumeration := I.enumeration
  base_x j := by simpa only [map_nsmul] using image_x_of_sign hD _ _ (I.base_sign j)
  extra_index := I.extra_index
  extra_x j := by simpa only [map_add, map_nsmul] using image_x_of_sign hD _ _ (I.extra_sign j)

/-- A translated multiple has at most one label in a signed enumeration. -/
theorem SourceInputs.extra_index_injective
    {D : ℕ} {hD : 0 < D} {Extra : Type} {P U : (E D).Point}
    (I : SourceInputs D hD Extra P U) : Function.Injective I.extra_index := by
  intro i j hij
  let J := I.toRemainingGroupInputs
  apply Sum.inr.inj
  apply I.enumeration.injective
  apply image_x_injective hD
  change xCoord (imagePoint hD (J.enumeration (.inr i))) =
    xCoord (imagePoint hD (J.enumeration (.inr j)))
  rw [J.extra_x i, J.extra_x j]
  exact congrArg (fun k : ℕ+ => xCoord ((k : ℕ) • isogeny hD P + isogeny hD U)) hij

private theorem nontorsion_of_nonintegral_double (c : ℤ) {W : Affine ℚ}
    (hc : model 0 (c : ℚ) = W) (Q : W.Point) (hden : 2 ∣ (xCoord (2 • Q)).den)
    {n : ℕ} (hn : 0 < n) : n • Q ≠ 0 := by
  subst W
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hv := (valuation_negative_iff_denominator_dvd 2 _).mpr hden
  have hm := DivPairsCurve.Local.x_valuation_nsmul c hv hn
  intro hz
  rw [← mul_nsmul, Nat.mul_comm, mul_nsmul, hz, nsmul_zero] at hm
  change padicValRat 2 0 = _ at hm
  rw [padicValRat.zero] at hm
  omega

theorem Q₂_nontorsion {n : ℕ} (hn : 0 < n) : n • Q₂ ≠ 0 := by
  apply nontorsion_of_nonintegral_double 8 (by norm_num [F]) Q₂ _ hn
  unfold Q₂ affine
  rw [double_x _ (by norm_num)]
  norm_num [Rat.den_pow]

theorem Q₂₂₅_nontorsion {n : ℕ} (hn : 0 < n) : n • Q₂₂₅ ≠ 0 := by
  apply nontorsion_of_nonintegral_double 900 (by norm_num [F]) Q₂₂₅ _ hn
  unfold Q₂₂₅ affine
  rw [double_x _ (by norm_num)]
  norm_num [Rat.den_pow]

/-- Distinct positive indices or distinct two-torsion translates cannot
describe the same sign orbit of an infinite-order point. -/
theorem signed_rows_separated {G : Type*} [AddCommGroup G]
    {P U V : G} (hP : ∀ k : ℕ, 0 < k → k • P ≠ 0)
    (hU : 2 • U = 0) (hV : 2 • V = 0) {n m : ℕ}
    (hn : 0 < n) (hm : 0 < m)
    (h : n • P + U = m • P + V ∨ n • P + U = -(m • P + V)) :
    n = m ∧ U = V := by
  have hd (k : ℕ) (A : G) (hA : 2 • A = 0) :
      2 • (k • P + A) = (2 * k) • P := by
    rw [nsmul_add, hA, add_zero, ← mul_nsmul, Nat.mul_comm k 2]
  rcases h with he | he
  · have hh := congrArg (fun A : G => 2 • A) he
    rw [hd n U hU, hd m V hV] at hh
    have ho : addOrderOf P = 0 := addOrderOf_eq_zero_iff'.mpr hP
    have hnm := (nsmul_inj_iff_of_addOrderOf_eq_zero ho).mp hh
    obtain rfl : n = m := by omega
    exact ⟨rfl, add_left_cancel he⟩
  · have hh := congrArg (fun A : G => 2 • A) he
    rw [smul_neg, hd n U hU, hd m V hV] at hh
    have hz : (2 * n + 2 * m) • P = 0 := by
      rw [add_nsmul, hh, neg_add_cancel]
    exact (hP _ (by omega) hz).elim

/-- Every proposed positive row index has an admissible sign representative. -/
theorem signed_row_admissible {D : ℕ} {hD : 0 < D} {P U : (E D).Point}
    (hP : P ∈ positiveSubgroup hD) (hU : U ∈ positiveSubgroup hD)
    (hInf : ∀ k : ℕ, 0 < k → k • P ≠ 0) (h₂U : 2 • U = 0)
    {n : ℕ} (hn : 0 < n) :
    0 < xCoord (n • P + U) ∧ 2 • (n • P + U) ≠ 0 := by
  have h₂ : 2 • (n • P + U) ≠ 0 := by
    rw [nsmul_add, h₂U, add_zero, ← mul_nsmul]
    exact hInf _ (by omega)
  have hm := (positiveSubgroup hD).add_mem ((positiveSubgroup hD).nsmul_mem hP n) hU
  change n • P + U = 0 ∨ 0 < xCoord (n • P + U) at hm
  exact ⟨hm.resolve_left (fun h => h₂ (by simp [h])), h₂⟩

theorem P₂_nontorsion (n : ℕ) (hn : 0 < n) : n • P₂ ≠ 0 := by
  intro hz
  apply Q₂_nontorsion hn
  rw [← generator_images.1, ← map_nsmul, hz, map_zero]

theorem P₂₂₅_nontorsion (n : ℕ) (hn : 0 < n) : n • P₂₂₅ ≠ 0 := by
  intro hz
  apply Q₂₂₅_nontorsion hn
  rw [← generator_images.2.1, ← map_nsmul, hz, map_zero]

private theorem same_sign_orbit {G : Type*} [AddCommGroup G] {A R B : G}
    (ha : A = R ∨ A = -R) (hb : A = B ∨ A = -B) : R = B ∨ R = -B := by
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact Or.inl (ha.symm.trans hb)
  · exact Or.inr (ha.symm.trans hb)
  · exact Or.inr (by simpa using congrArg Neg.neg (ha.symm.trans hb))
  · exact Or.inl (neg_injective (ha.symm.trans hb))

/-- Reduce preparation of the enumeration to coverage by the specified
sign orbits. This builds the forward map by a rational sign comparison. -/
noncomputable def SourceInputs.ofOrbitCover
    {D : ℕ} (hD : 0 < D) {Extra : Type} (P U : (E D).Point) (index : Extra → ℕ+)
    (hP : P ∈ positiveSubgroup hD) (hU : U ∈ positiveSubgroup hD)
    (hInf : ∀ k : ℕ, 0 < k → k • P ≠ 0) (h₂U : 2 • U = 0)
    (hne : Nonempty Extra → U ≠ 0) (hi : Function.Injective index)
    (cover : ∀ A : (E D).Point, branch D A →
      (∃ j : ℕ+, A = (j : ℕ) • P ∨ A = -((j : ℕ) • P)) ∨
      (∃ j : Extra, A = (index j : ℕ) • P + U ∨ A = -((index j : ℕ) • P + U))) :
    SourceInputs D hD Extra P U := by
  let k : ℕ+ ⊕ Extra → ℕ+ := Sum.elim id index
  let u : ℕ+ ⊕ Extra → (E D).Point := Sum.elim (fun _ => 0) (fun _ => U)
  let R (z : ℕ+ ⊕ Extra) := (k z : ℕ) • P + u z
  have hu (z : ℕ+ ⊕ Extra) : u z ∈ positiveSubgroup hD := by
    cases z with
    | inl j => exact (positiveSubgroup hD).zero_mem
    | inr j => exact hU
  have h₂ (z : ℕ+ ⊕ Extra) : 2 • u z = 0 := by
    cases z with
    | inl j => exact nsmul_zero _
    | inr j => exact h₂U
  let f (z : ℕ+ ⊕ Extra) :=
    positiveRepresentative (R z)
      (signed_row_admissible hP (hu z) hInf (h₂ z) (k z).property).1
      (signed_row_admissible hP (hu z) hInf (h₂ z) (k z).property).2
  have hf (z : ℕ+ ⊕ Extra) : (f z).val = R z ∨ (f z).val = -(R z) :=
    positiveRepresentative_spec _ _ _
  have hinj : Function.Injective f := by
    intro z w h
    have hz := hf z
    rw [h] at hz
    obtain ⟨hk, huv⟩ := signed_rows_separated hInf (h₂ z) (h₂ w)
      (k z).property (k w).property (same_sign_orbit hz (hf w))
    have hk' : k z = k w := Subtype.ext hk
    cases z with
    | inl j =>
      cases w with
      | inl l => exact congrArg Sum.inl hk'
      | inr l => exact (hne ⟨l⟩ huv.symm).elim
    | inr j =>
      cases w with
      | inl l => exact (hne ⟨j⟩ huv).elim
      | inr l => exact congrArg Sum.inr (hi hk')
  have hsurj : Function.Surjective f := by
    intro A
    obtain ⟨z, hz⟩ : ∃ z, A.val = R z ∨ A.val = -(R z) := by
      rcases cover A.val A.property with ⟨j, hj⟩ | ⟨j, hj⟩
      · exact ⟨.inl j, by simpa [R, k, u] using hj⟩
      · exact ⟨.inr j, hj⟩
    refine ⟨z, Subtype.ext ?_⟩
    rcases hf z with h | h <;> rcases hz with hz | hz
    · exact h.trans hz.symm
    · exact (branch_neg_disjoint (f z).val (f z).property
        (by rw [h, ← hz]; exact A.property)).elim
    · exact (branch_neg_disjoint A.val A.property
        (by rw [hz, ← h]; exact (f z).property)).elim
    · exact h.trans hz.symm
  let e := (Equiv.ofBijective f ⟨hinj, hsurj⟩).trans (positiveCurveEquiv D hD).symm
  have he (z : ℕ+ ⊕ Extra) : positiveCurveEquiv D hD (e z) = f z := by
    simp [e]
    rfl
  exact ⟨e, fun j => by simpa [he, R, k, u] using hf (.inl j), index,
    fun j => by simpa [he, R, k, u] using hf (.inr j)⟩

/-- On the first curve, coverage by the base sign orbits suffices. -/
noncomputable def sourceTwoOfCover
    (cover : ∀ A : (E 2).Point, branch 2 A →
      ∃ j : ℕ+, A = (j : ℕ) • P₂ ∨ A = -((j : ℕ) • P₂)) :
    SourceInputs 2 (by decide) Empty P₂ 0 := by
  refine SourceInputs.ofOrbitCover (by decide) P₂ 0 Empty.elim ?_
    ((positiveSubgroup _).zero_mem) P₂_nontorsion (nsmul_zero _) ?_ ?_ ?_
  · exact Or.inr (by norm_num [P₂, affine, xCoord])
  · rintro ⟨j⟩
    exact j.elim
  · intro j
    exact j.elim
  · intro A hA
    exact Or.inl (cover A hA)

/-- On the second curve, the translated row uses every positive index once. -/
noncomputable def source225OfCover
    (cover : ∀ A : (E 225).Point, branch 225 A →
      ∃ j : ℕ+, (A = (j : ℕ) • P₂₂₅ ∨ A = -((j : ℕ) • P₂₂₅)) ∨
        (A = (j : ℕ) • P₂₂₅ + S ∨ A = -((j : ℕ) • P₂₂₅ + S))) :
    SourceInputs 225 (by decide) ℕ P₂₂₅ S := by
  let index (n : ℕ) : ℕ+ := ⟨n + 1, Nat.succ_pos n⟩
  refine SourceInputs.ofOrbitCover (by decide) P₂₂₅ S index ?_ ?_ P₂₂₅_nontorsion
    torsion_S.2 (fun _ => torsion_S.1) ?_ ?_
  · exact Or.inr (by norm_num [P₂₂₅, affine, xCoord])
  · exact Or.inr (by norm_num [S, affine, xCoord])
  · intro i j h
    exact Nat.succ.inj (congrArg PNat.val h)
  · intro A hA
    obtain ⟨⟨j, hj⟩, he | he⟩ := cover A hA
    · exact Or.inl ⟨⟨j, hj⟩, he⟩
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
      exact Or.inr ⟨n, he⟩

/-- Exact counts for the canonical sequence from the two signed source
enumerations alone. -/
theorem a397656_of_signed_source
    (I₂ : SourceInputs 2 (by decide) Empty P₂ 0)
    (I₂₂₅ : SourceInputs 225 (by decide) ℕ P₂₂₅ S) :
    ∀ n : ℕ, ∃ k : ℕ, 1 ≤ k ∧ OMA.S_oeis_a397656.b k = n := by
  obtain ⟨h₂, h₂₂₅, hS⟩ := generator_images
  have J₂ := I₂.toRemainingGroupInputs
  have J₂₂₅ := I₂₂₅.toRemainingGroupInputs
  rw [h₂, map_zero] at J₂
  rw [h₂₂₅, hS] at J₂₂₅
  exact a397656_of_group J₂ J₂₂₅


end DivPairsSigned

end

-- Source: jobs/r5-generation/DescentClasses.lean
section

namespace DivPairsGeneration

open DivPairsCurve

private theorem even_valuation_of_good_prime {p : ℕ} [Fact p.Prime] {c : ℤ}
    (hc : ¬ (p : ℤ) ∣ c) {x y : ℚ} (hx : x ≠ 0)
    (he : y ^ 2 = x ^ 3 + (c : ℚ) * x) :
    ∃ k : ℤ, padicValRat p x = 2 * k := by
  have hc₀ : c ≠ 0 := fun h => hc (h ▸ dvd_zero _)
  have hcq : (c : ℚ) ≠ 0 := by exact_mod_cast hc₀
  have hcv : padicValRat p (c : ℚ) = 0 := by
    rw [padicValRat.of_int, padicValInt.eq_zero_of_not_dvd hc, Nat.cast_zero]
  by_cases hz : padicValRat p x = 0
  · exact ⟨0, by simp [hz]⟩
  have ha : x ^ 2 + (c : ℚ) ≠ 0 := by
    intro h
    have h' : x ^ 2 = -(c : ℚ) := by linear_combination h
    have hv := congrArg (padicValRat p) h'
    rw [padicValRat.pow, padicValRat.neg, hcv] at hv
    omega
  have he' : y ^ 2 = x * (x ^ 2 + (c : ℚ)) := by linear_combination he
  have hv := congrArg (padicValRat p) he'
  rw [padicValRat.pow, padicValRat.mul hx ha,
    padicValRat.add_eq_min ha (pow_ne_zero _ hx) hcq (by
      rw [padicValRat.pow, hcv]
      omega), padicValRat.pow, hcv] at hv
  rcases lt_or_gt_of_ne hz with h | h
  · rw [min_eq_left (by omega)] at hv
    exact ⟨padicValRat p y - padicValRat p x, by omega⟩
  · rw [min_eq_right (by omega)] at hv
    exact ⟨padicValRat p y, by omega⟩

/-- The positive square class of a nonzero x-coordinate is a squarefree divisor
of the short Weierstrass coefficient. -/
theorem positive_square_class {c : ℤ} {x y : ℚ} (hx : 0 < x)
    (he : y ^ 2 = x ^ 3 + (c : ℚ) * x) :
    ∃ d : ℕ, 0 < d ∧ Squarefree d ∧ d ∣ c.natAbs ∧
      ∃ r : ℚ, r ≠ 0 ∧ x = (d : ℚ) * r ^ 2 := by
  have hnum : 0 < x.num := Rat.num_pos.mpr hx
  have hnumAbs : (x.num.natAbs : ℤ) = x.num := Int.natAbs_of_nonneg hnum.le
  have hnumQ : (x.num.natAbs : ℚ) = (x.num : ℚ) := by rw [← Int.cast_natCast, hnumAbs]
  obtain ⟨d, b, hdb, hs⟩ := Nat.sq_mul_squarefree (x.num.natAbs * x.den)
  have hden : 0 < x.den := x.pos
  have hd : 0 < d := Nat.pos_of_ne_zero hs.ne_zero
  have hb : 0 < b := by
    have hn : 0 < x.num.natAbs * x.den := mul_pos (by omega) hden
    by_contra! h
    have : b = 0 := by omega
    exact hn.ne' (by simpa [this] using hdb.symm)
  let r : ℚ := (b : ℚ) / x.den
  have hr : r ≠ 0 := by dsimp [r]; positivity
  have hdenQ : (x.den : ℚ) ≠ 0 := by positivity
  have hx' : x = (d : ℚ) * r ^ 2 := by
    have hdbQ : (b : ℚ) ^ 2 * (d : ℚ) = (x.num : ℚ) * (x.den : ℚ) := by
      rw [← hnumQ]
      exact_mod_cast hdb
    dsimp [r]
    conv_lhs => rw [← Rat.num_div_den x]
    field_simp [hdenQ]
    linear_combination -hdbQ
  refine ⟨d, hd, hs, ?_, r, hr, hx'⟩
  apply (Nat.dvd_iff_prime_pow_dvd_dvd c.natAbs d).mpr
  intro p k hp hk
  let : Fact p.Prime := ⟨hp⟩
  cases k with
  | zero => simp
  | succ k =>
    have hpd : p ∣ d := dvd_trans (dvd_pow_self p (Nat.succ_ne_zero k)) hk
    have hk₀ : k = 0 := by
      by_contra hk₀
      exact Nat.squarefree_iff_prime_squarefree.mp hs p hp
        (by
          have hle : 2 ≤ k + 1 := by omega
          simpa [pow_two] using dvd_trans (pow_dvd_pow p hle) hk)
    subst k
    rw [pow_one] at hk ⊢
    by_contra hpc
    have hpc' : ¬ (p : ℤ) ∣ c := fun h => hpc (Int.ofNat_dvd_left.mp h)
    have hvd : padicValNat p d = 1 := by
      rw [← Nat.factorization_def d hp]
      exact Nat.factorization_eq_one_of_squarefree hs hp hpd
    obtain ⟨k, hk⟩ := even_valuation_of_good_prime hpc' hx.ne' he
    rw [hx', padicValRat.mul (by positivity) (pow_ne_zero _ hr),
      padicValRat.pow, padicValRat.of_nat, hvd] at hk
    omega

private theorem quartic_of_class {c : ℤ} {d : ℕ} {x y r : ℚ}
    (hd : 0 < d) (hdiv : d ∣ c.natAbs) (hr : r ≠ 0)
    (hx : x = (d : ℚ) * r ^ 2) (hy : y ^ 2 = x ^ 3 + (c : ℚ) * x) :
    ∃ u v w : ℤ, IsCoprime u v ∧
      (d : ℤ) * u ^ 4 + (c / (d : ℤ)) * v ^ 4 = w ^ 2 := by
  have hr' : x = (d : ℚ) * ((r.num : ℚ) / (r.den : ℚ)) ^ 2 := by
    rwa [Rat.num_div_den]
  have hnum : r.num ≠ 0 := by simpa using hr
  have hden : (r.den : ℤ) ≠ 0 := by positivity
  obtain ⟨w, hw⟩ := descent_quartic_witness (Int.ofNat_dvd_left.mpr hdiv)
    (by positivity) hnum hden hr' hy
  exact ⟨r.num, r.den, w, Int.isCoprime_iff_gcd_eq_one.mpr r.reduced.gcd_eq_one, hw⟩

theorem source2_classes {x y : ℚ} (hx : 0 < x) (hy : y ^ 2 = x ^ 3 - 2 * x) :
    ∃ r : ℚ, x = r ^ 2 ∨ x = 2 * r ^ 2 := by
  obtain ⟨d, _, _, hv, r, _, hh⟩ := positive_square_class (c := -2) hx (by
    convert hy using 1; push_cast; ring)
  have h : d = 1 ∨ d = 2 := by
    have hmem := Nat.mem_divisors.mpr ⟨hv, by decide⟩
    have he : ((2 : ℕ).divisors) = {1, 2} := by decide
    simpa [he] using hmem
  rcases h with rfl | rfl <;> exact ⟨r, by norm_num at hh ⊢; tauto⟩

theorem dual2_classes {x y : ℚ} (hx : 0 < x) (hy : y ^ 2 = x ^ 3 + 8 * x) :
    ∃ r : ℚ, x = r ^ 2 ∨ x = 2 * r ^ 2 := by
  obtain ⟨d, _, hs, hv, r, _, hh⟩ := positive_square_class (c := 8) hx (by
    exact_mod_cast hy)
  have hmem := Nat.mem_divisors.mpr ⟨hv, by decide⟩
  have he : ((8 : ℕ).divisors) = {1, 2, 4, 8} := by decide
  change d ∈ (8 : ℕ).divisors at hmem
  simp only [he, Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl | rfl | rfl
  · exact ⟨r, Or.inl (by simpa using hh)⟩
  · exact ⟨r, Or.inr (by simpa using hh)⟩
  all_goals exact (Nat.squarefree_iff_prime_squarefree.mp hs 2 (by decide) (by decide)).elim

theorem source225_classes {x y : ℚ} (hx : 0 < x) (hy : y ^ 2 = x ^ 3 - 225 * x) :
    ∃ r : ℚ, x = r ^ 2 ∨ x = 15 * r ^ 2 := by
  have h : y ^ 2 = x ^ 3 + ((-225 : ℤ) : ℚ) * x := by
    convert hy using 1; push_cast; ring
  obtain ⟨d, hd, hs, hv, r, hr, hh⟩ := positive_square_class hx h
  obtain ⟨u, v, w, hc, hw⟩ := quartic_of_class hd hv hr hh h
  have he := negative_descent_candidates (d := (d : ℤ)) (by simpa using hv)
    (by simpa using hs) hc hw
  simp only [Int.natAbs_natCast] at he
  rcases he with rfl | rfl <;> exact ⟨r, by norm_num at hh ⊢; tauto⟩

theorem dual225_classes {x y : ℚ} (hx : 0 < x) (hy : y ^ 2 = x ^ 3 + 900 * x) :
    ∃ r : ℚ, x = r ^ 2 ∨ x = 10 * r ^ 2 := by
  have h : y ^ 2 = x ^ 3 + ((900 : ℤ) : ℚ) * x := by exact_mod_cast hy
  obtain ⟨d, hd, hs, hv, r, hr, hh⟩ := positive_square_class hx h
  obtain ⟨u, v, w, hc, hw⟩ := quartic_of_class hd hv hr hh h
  have he := positive_descent_candidates (d := (d : ℤ)) (by exact_mod_cast hd)
    (by simpa using hv) (by simpa using hs) hc hw
  have he' : d = 1 ∨ d = 10 := by omega
  rcases he' with rfl | rfl <;> exact ⟨r, by norm_num at hh ⊢; tauto⟩


end DivPairsGeneration

end

-- Source: jobs/r5-generation/DescentCosets.lean
section

namespace DivPairsGeneration

open DivPairsCurve WeierstrassCurve WeierstrassCurve.Affine

/-- An affine coordinate constructor specialized to short models. -/
private noncomputable def point (c : ℚ) (hc : c ≠ 0) (x y : ℚ)
    (h : y ^ 2 = x ^ 3 + c * x) : (model 0 c).Point :=
  affine (by simp [discriminant_model, hc]) x y (by
    rw [equation_model]
    simpa using h)

/-- An explicit preimage on the short model for a nonzero square x-coordinate
on its 2-isogenous curve. The formulas use y² = x³ + c*x on the source. -/
theorem isogeny_preimage_coordinates {c r v : ℚ} (hc : c ≠ 0) (hr : r ≠ 0)
    (hv : v ^ 2 = (r ^ 2) ^ 3 - 4 * c * r ^ 2) :
    ∃ x y : ℚ, x ≠ 0 ∧ y ^ 2 = x ^ 3 + c * x ∧
      x + c / x = r ^ 2 ∧ y * (1 - c / x ^ 2) = v := by
  let x := (r ^ 2 + v / r) / 2
  have hquad : x ^ 2 - r ^ 2 * x + c = 0 := by
    dsimp [x]
    field_simp
    linear_combination hv
  have hx : x ≠ 0 := by
    intro h
    apply hc
    simpa [h] using hquad
  refine ⟨x, r * x, hx, ?_, ?_, ?_⟩
  · linear_combination -x * hquad
  · field_simp
    linear_combination hquad
  · have hlin : 2 * x - r ^ 2 = v / r := by dsimp [x]; ring
    have hs : 1 - c / x ^ 2 = (2 * x - r ^ 2) / x := by
      field_simp
      linear_combination -hquad
    calc
      r * x * (1 - c / x ^ 2) = r * (2 * x - r ^ 2) := by rw [hs]; field_simp
      _ = v := by rw [hlin]; field_simp

private theorem x_add_product {c x y u v : ℚ}
    (h : (model 0 c).Nonsingular x y) (h' : (model 0 c).Nonsingular u v)
    (hxu : x ≠ u) :
    x * u * xCoord (Affine.Point.some x y h + Affine.Point.some u v h') =
      ((u * y - x * v) / (x - u)) ^ 2 := by
  have he : y ^ 2 = x ^ 3 + c * x := by
    simpa only [equation_model, zero_mul, add_zero] using h.1
  have he' : v ^ 2 = u ^ 3 + c * u := by
    simpa only [equation_model, zero_mul, add_zero] using h'.1
  rw [Affine.Point.add_of_X_ne hxu]
  simp only [xCoord, Affine.addX, Affine.slope_of_X_ne hxu, model, zero_mul, sub_zero]
  field_simp [sub_ne_zero.mpr hxu]
  linear_combination u * (x - u) * he - x * (x - u) * he'

/-- Adding two points with the same nonzero x square class has square x,
using x=0 also for infinity. -/
theorem square_x_add_of_same_class {c d : ℚ} {P R : (model 0 c).Point} {a b : ℚ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hd : d ≠ 0)
    (hP : xCoord P = d * a ^ 2) (hR : xCoord R = d * b ^ 2) :
    IsSquare (xCoord (P + R)) := by
  cases P with
  | zero => exact (mul_ne_zero hd (pow_ne_zero _ ha) (show d * a ^ 2 = 0 from hP.symm)).elim
  | some x y h =>
    cases R with
    | zero => exact (mul_ne_zero hd (pow_ne_zero _ hb) (show d * b ^ 2 = 0 from hR.symm)).elim
    | some u v h' =>
      by_cases hxu : x = u
      · subst u
        have he : y ^ 2 = v ^ 2 :=
          ((equation_model 0 c x y).mp h.1).trans ((equation_model 0 c x v).mp h'.1).symm
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with rfl | hy
        · obtain ⟨r, hr⟩ := double_x_square (Affine.Point.some x y h)
          exact ⟨r, by simpa [two_nsmul, pow_two] using hr⟩
        · rw [Affine.Point.add_of_Y_eq rfl (by simpa [Affine.negY, model] using hy)]
          exact ⟨0, by simp [xCoord]⟩
      · let w := (u * y - x * v) / (x - u)
        let t := d * a * b
        have ht : t ≠ 0 := mul_ne_zero (mul_ne_zero hd ha) hb
        have hprod : x * u = t ^ 2 := by
          change x = d * a ^ 2 at hP
          change u = d * b ^ 2 at hR
          rw [hP, hR]
          dsimp [t]
          ring
        have hp := x_add_product h h' hxu
        rw [hprod] at hp
        change t ^ 2 * xCoord (Affine.Point.some x y h + Affine.Point.some u v h') = w ^ 2 at hp
        refine ⟨w / t, ?_⟩
        rw [← pow_two, div_pow]
        exact (eq_div_iff (pow_ne_zero 2 ht)).mpr (by simpa [mul_comm] using hp)

end DivPairsGeneration

namespace DivPairsGeneration

open DivPairsCurve WeierstrassCurve WeierstrassCurve.Affine

/-- The two short-model 2-isogenies and the laws used by the descent.
The dual affine coordinates include the rescaling back to the source. -/
structure DescentIsogenies (D : ℕ) where
  forward : (E D).Point →+ (F D).Point
  dual : (F D).Point →+ (E D).Point
  forward_affine : ∀ {x y : ℚ} (h : (E D).Nonsingular x y), x ≠ 0 →
    ∃ h', forward (.some x y h) =
      .some (x - (D : ℚ) / x) (y * (1 + (D : ℚ) / x ^ 2)) h'
  dual_affine : ∀ {x y : ℚ} (h : (F D).Nonsingular x y), x ≠ 0 →
    ∃ h', dual (.some x y h) =
      .some ((x + 4 * (D : ℚ) / x) / 4) (y * (1 - 4 * (D : ℚ) / x ^ 2) / 8) h'
  dual_at_zero_x : ∀ (h : (F D).Nonsingular 0 0), dual (.some 0 0 h) = 0
  dual_forward : ∀ P, dual (forward P) = 2 • P

private theorem some_in_range_forward {D : ℕ} (hD : 0 < D) (I : DescentIsogenies D)
    {x y : ℚ} (h : (F D).Nonsingular x y) (hx : x ≠ 0) (hs : IsSquare x) :
    ∃ P : (E D).Point, I.forward P = .some x y h := by
  obtain ⟨r, hr⟩ := hs
  have hr₀ : r ≠ 0 := by intro he; simp [he] at hr; exact hx hr
  have hrx : x = r ^ 2 := by simpa [pow_two] using hr
  have hcurve : y ^ 2 = (r ^ 2) ^ 3 - 4 * (-(D : ℚ)) * r ^ 2 := by
    rw [← hrx]
    simpa [equation_model] using h.1
  have hd : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  obtain ⟨u, v, hu, huv, hxuv, hyuv⟩ := isogeny_preimage_coordinates (neg_ne_zero.mpr hd) hr₀ hcurve
  have hP : (E D).Nonsingular u v := by
    apply (equation_iff_nonsingular_of_Δ_ne_zero (E_discriminant_ne_zero hD)).mp
    simpa [equation_model] using huv
  obtain ⟨h', hh⟩ := I.forward_affine hP hu
  refine ⟨.some u v hP, hh.trans ?_⟩
  have ex : u - (D : ℚ) / u = x := by simpa [sub_eq_add_neg, neg_div, hrx] using hxuv
  have ey : v * (1 + (D : ℚ) / u ^ 2) = y := by simpa [sub_eq_add_neg, neg_div] using hyuv
  cases ex
  cases ey
  rfl

private theorem some_in_range_dual {D : ℕ} (hD : 0 < D) (I : DescentIsogenies D)
    {x y : ℚ} (h : (E D).Nonsingular x y) (hx : x ≠ 0) (hs : IsSquare x) :
    ∃ P : (F D).Point, I.dual P = .some x y h := by
  obtain ⟨r, hr⟩ := hs
  have hr₀ : r ≠ 0 := by intro he; simp [he] at hr; exact hx hr
  have hrx : x = r ^ 2 := by simpa [pow_two] using hr
  have hcurve : y ^ 2 = x ^ 3 - (D : ℚ) * x := by
    simpa [equation_model, sub_eq_add_neg] using h.1
  have hscaled : (8 * y) ^ 2 = ((2 * r) ^ 2) ^ 3 - 4 * (4 * (D : ℚ)) * (2 * r) ^ 2 := by
    linear_combination 64 * hcurve + (64 * (x ^ 2 + x * r ^ 2 + r ^ 4) - 64 * (D : ℚ)) * hrx
  have hd : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  obtain ⟨u, v, hu, huv, hxuv, hyuv⟩ := isogeny_preimage_coordinates
    (mul_ne_zero (by norm_num) hd) (mul_ne_zero (by norm_num) hr₀) hscaled
  have hP : (F D).Nonsingular u v := by
    apply (equation_iff_nonsingular_of_Δ_ne_zero (F_discriminant_ne_zero hD)).mp
    simpa [equation_model] using huv
  obtain ⟨h', hh⟩ := I.dual_affine hP hu
  refine ⟨.some u v hP, hh.trans ?_⟩
  have ex : (u + 4 * (D : ℚ) / u) / 4 = x := by
    rw [hxuv, hrx]
    ring
  have ey : v * (1 - 4 * (D : ℚ) / u ^ 2) / 8 = y := by
    rw [hyuv]
    ring
  cases ex
  cases ey
  rfl

private theorem dual_is_double_of_square {D : ℕ} (hD : 0 < D) (I : DescentIsogenies D)
    (A : (F D).Point) (hs : IsSquare (xCoord A)) :
    ∃ P : positiveSubgroup hD, I.dual A = 2 • (P : (E D).Point) := by
  cases A with
  | zero => exact ⟨0, by simp [← Affine.Point.zero_def]⟩
  | some x y h =>
    by_cases hx : x = 0
    · subst x
      have hy : y = 0 := by
        have he : y ^ 2 = 0 := by simpa [equation_model] using h.1
        exact by_contra fun hy => pow_ne_zero 2 hy he
      subst y
      exact ⟨0, by simp [I.dual_at_zero_x]⟩
    obtain ⟨P, hP⟩ := some_in_range_forward hD I h hx hs
    rw [← hP, I.dual_forward]
    rcases positive_subgroup_two_cosets hD P with hpos | hpos
    · exact ⟨⟨P, hpos⟩, rfl⟩
    refine ⟨⟨P + K hD, hpos⟩, ?_⟩
    change 2 • P = 2 • (P + K hD)
    rw [nsmul_add, (K_two_torsion hD).2, add_zero]

end DivPairsGeneration

namespace DivPairsGeneration

open DivPairsCurve WeierstrassCurve WeierstrassCurve.Affine

private noncomputable def dualOrigin (D : ℕ) (hD : 0 < D) : (F D).Point :=
  point (4 * (D : ℚ)) (mul_ne_zero (by norm_num) (by exact_mod_cast hD.ne')) 0 0 (by simp)

private theorem dual_nonzero_x_pos {D : ℕ} (hD : 0 < D) {x y : ℚ}
    (h : (F D).Nonsingular x y) (hx : x ≠ 0) : 0 < x := by
  have he : y ^ 2 = x ^ 3 + 4 * (D : ℚ) * x := by simpa [equation_model] using h.1
  have hd : (0 : ℚ) < D := by exact_mod_cast hD
  have he' : y ^ 2 = x * (x ^ 2 + 4 * (D : ℚ)) := by linear_combination he
  have hp : 0 < x ^ 2 + 4 * (D : ℚ) := by positivity
  exact lt_of_le_of_ne (nonneg_of_mul_nonneg_left (he' ▸ sq_nonneg y) hp) hx.symm

private theorem dual_translate_origin {D : ℕ} (hD : 0 < D) {x y : ℚ}
    (h : (F D).Nonsingular x y) (hx : x ≠ 0) :
    xCoord (.some x y h + dualOrigin D hD) = 4 * (D : ℚ) / x := by
  unfold dualOrigin point affine
  rw [Affine.Point.add_of_X_ne hx]
  simp only [xCoord, Affine.slope_of_X_ne hx, sub_zero, Affine.addX, model, zero_mul]
  have he : y ^ 2 = x ^ 3 + 4 * (D : ℚ) * x := by simpa [equation_model] using h.1
  field_simp
  linear_combination he

private theorem dual2_doubles (I : DescentIsogenies 2) (A : (F 2).Point) :
    ∃ B : positiveSubgroup (D := 2) (by decide), I.dual A = 2 • (B : (E 2).Point) := by
  cases A with
  | zero => exact dual_is_double_of_square (by decide) I _ ⟨0, by simp [xCoord]⟩
  | some x y h =>
    by_cases hx : x = 0
    · exact dual_is_double_of_square (by decide) I _ ⟨0, by simp [xCoord, hx]⟩
    have he : y ^ 2 = x ^ 3 + 8 * x := by
      have he := h.1
      norm_num [equation_model] at he
      exact he
    obtain ⟨r, hr | hr⟩ := dual2_classes (dual_nonzero_x_pos (by decide) h hx) he
    · exact dual_is_double_of_square (by decide) I _ ⟨r, by simpa [xCoord, pow_two] using hr⟩
    let U := dualOrigin 2 (by decide)
    have hsq : IsSquare (xCoord (.some x y h + U)) := by
      rw [dual_translate_origin (by decide) h hx, hr]
      have hr₀ : r ≠ 0 := by intro he; simp [he] at hr; exact hx hr
      refine ⟨2 / r, ?_⟩
      norm_num
      field_simp
      norm_num
    obtain ⟨B, hB⟩ := dual_is_double_of_square (by decide) I _ hsq
    refine ⟨B, ?_⟩
    rw [map_add] at hB
    have hU : I.dual U = 0 := I.dual_at_zero_x _
    simpa [hU] using hB

private noncomputable def dualRepresentative225 : (F 225).Point :=
  point (4 * (225 : ℚ)) (by norm_num) 10 (-100) (by norm_num)

private theorem dual_representative225_image (I : DescentIsogenies 225) :
    I.dual dualRepresentative225 = P₂₂₅ := by
  obtain ⟨h, he⟩ := I.dual_affine (x := 10) (y := -100)
    (show (F 225).Nonsingular 10 (-100) from
      (equation_iff_nonsingular_of_Δ_ne_zero (F_discriminant_ne_zero (by decide))).mp
        (by norm_num [equation_model])) (by norm_num)
  change I.dual dualRepresentative225 = _ at he
  convert he using 1
  norm_num [P₂₂₅, affine]

private theorem dual225_cosets (I : DescentIsogenies 225) (A : (F 225).Point) :
    ∃ B : positiveSubgroup (D := 225) (by decide),
      I.dual A = 2 • (B : (E 225).Point) ∨
      I.dual A = P₂₂₅ + 2 • (B : (E 225).Point) := by
  by_cases hs : IsSquare (xCoord A)
  · obtain ⟨B, hB⟩ := dual_is_double_of_square (by decide) I A hs
    exact ⟨B, Or.inl hB⟩
  cases A with
  | zero => exact (hs ⟨0, by simp [xCoord]⟩).elim
  | some x y h =>
    have hx : x ≠ 0 := fun h₀ => hs ⟨0, by simp [xCoord, h₀]⟩
    have he : y ^ 2 = x ^ 3 + 900 * x := by
      have he := h.1
      norm_num [equation_model] at he
      exact he
    obtain ⟨r, hr | hr⟩ := dual225_classes (dual_nonzero_x_pos (by decide) h hx) he
    · exact (hs ⟨r, by simpa [xCoord, pow_two] using hr⟩).elim
    have hr₀ : r ≠ 0 := by intro he; simp [he] at hr; exact hx hr
    have hsq : IsSquare (xCoord (.some x y h - dualRepresentative225)) := by
      rw [sub_eq_add_neg]
      apply square_x_add_of_same_class (P := .some x y h) (a := r) (b := 1) (d := 10) hr₀ (by norm_num) (by norm_num) hr
      norm_num [dualRepresentative225, point, affine, xCoord, Affine.Point.neg_some]
    obtain ⟨B, hB⟩ := dual_is_double_of_square (by decide) I _ hsq
    rw [map_sub, dual_representative225_image] at hB
    exact ⟨B, Or.inr (by rw [← hB]; abel)⟩

private theorem x_square_in_dual_range {D : ℕ} (hD : 0 < D) (I : DescentIsogenies D)
    (P : (E D).Point) (hP : P ∈ positiveSubgroup hD) (hs : IsSquare (xCoord P)) :
    ∃ A, I.dual A = P := by
  rcases hP with hP | hx
  · exact ⟨0, by simp [hP]⟩
  cases P with
  | zero => exact ⟨0, by simp [← Affine.Point.zero_def]⟩
  | some x y h => exact some_in_range_dual hD I h (ne_of_gt hx) hs

/-- Every point on the positive source subgroup for D=2 is congruent to
infinity or (2,2) modulo doubles of points in the same subgroup. -/
theorem source2_cosets (I : DescentIsogenies 2) (P : (E 2).Point)
    (hP : P ∈ positiveSubgroup (by decide)) :
    ∃ B : positiveSubgroup (D := 2) (by decide),
      P = 2 • (B : (E 2).Point) ∨ P = P₂ + 2 • (B : (E 2).Point) := by
  by_cases hs : IsSquare (xCoord P)
  · obtain ⟨A, hA⟩ := x_square_in_dual_range (by decide) I P hP hs
    obtain ⟨B, hB⟩ := dual2_doubles I A
    exact ⟨B, Or.inl (hA.symm.trans hB)⟩
  cases P with
  | zero => exact (hs ⟨0, by simp [xCoord]⟩).elim
  | some x y h =>
    have hx : 0 < x := by
      rcases hP with hP | hx
      · exact (Affine.Point.some_ne_zero _ hP).elim
      · exact hx
    have he : y ^ 2 = x ^ 3 - 2 * x := by simpa [equation_model, sub_eq_add_neg] using h.1
    obtain ⟨r, hr | hr⟩ := source2_classes hx he
    · exact (hs ⟨r, by simpa [xCoord, pow_two] using hr⟩).elim
    have hr₀ : r ≠ 0 := by intro he; simp [he] at hr; linarith
    have hsq : IsSquare (xCoord (.some x y h - P₂)) := by
      rw [sub_eq_add_neg]
      apply square_x_add_of_same_class (P := .some x y h) (a := r) (b := 1) (d := 2) hr₀ (by norm_num) (by norm_num) hr
      norm_num [P₂, affine, xCoord, Affine.Point.neg_some]
    have hmem : Affine.Point.some x y h - P₂ ∈ positiveSubgroup (by decide) :=
      (positiveSubgroup (by decide)).sub_mem hP (Or.inr (by norm_num [P₂, affine, xCoord]))
    obtain ⟨A, hA⟩ := x_square_in_dual_range (by decide) I _ hmem hsq
    obtain ⟨B, hB⟩ := dual2_doubles I A
    rw [hA] at hB
    exact ⟨B, Or.inr (by rw [← hB]; abel)⟩

/-- The four representatives for D=225 are infinity, P, S and P+S. -/
theorem source225_cosets (I : DescentIsogenies 225) (P : (E 225).Point)
    (hP : P ∈ positiveSubgroup (by decide)) :
    ∃ B : positiveSubgroup (D := 225) (by decide),
      P = 2 • (B : (E 225).Point) ∨ P = P₂₂₅ + 2 • (B : (E 225).Point) ∨
      P = S + 2 • (B : (E 225).Point) ∨ P = P₂₂₅ + S + 2 • (B : (E 225).Point) := by
  by_cases hs : IsSquare (xCoord P)
  · obtain ⟨A, hA⟩ := x_square_in_dual_range (by decide) I P hP hs
    obtain ⟨B, hB | hB⟩ := dual225_cosets I A
    · exact ⟨B, Or.inl (hA.symm.trans hB)⟩
    · exact ⟨B, Or.inr (Or.inl (hA.symm.trans hB))⟩
  cases P with
  | zero => exact (hs ⟨0, by simp [xCoord]⟩).elim
  | some x y h =>
    have hx : 0 < x := by
      rcases hP with hP | hx
      · exact (Affine.Point.some_ne_zero _ hP).elim
      · exact hx
    have he : y ^ 2 = x ^ 3 - 225 * x := by simpa [equation_model, sub_eq_add_neg] using h.1
    obtain ⟨r, hr | hr⟩ := source225_classes hx he
    · exact (hs ⟨r, by simpa [xCoord, pow_two] using hr⟩).elim
    have hr₀ : r ≠ 0 := by intro he; simp [he] at hr; linarith
    have hsq : IsSquare (xCoord (.some x y h - S)) := by
      rw [sub_eq_add_neg]
      apply square_x_add_of_same_class (P := .some x y h) (a := r) (b := 1) (d := 15) hr₀ (by norm_num) (by norm_num) hr
      norm_num [S, affine, xCoord, Affine.Point.neg_some]
    have hmem : Affine.Point.some x y h - S ∈ positiveSubgroup (by decide) :=
      (positiveSubgroup (by decide)).sub_mem hP (Or.inr (by norm_num [S, affine, xCoord]))
    obtain ⟨A, hA⟩ := x_square_in_dual_range (by decide) I _ hmem hsq
    obtain ⟨B, hB | hB⟩ := dual225_cosets I A
    · rw [hA] at hB
      exact ⟨B, Or.inr (Or.inr (Or.inl (by rw [← hB]; abel)))⟩
    · rw [hA] at hB
      refine ⟨B, Or.inr (Or.inr (Or.inr ?_))⟩
      have h' := congrArg (fun R : (E 225).Point => R + S) hB
      simpa only [sub_add_cancel] using (show .some x y h - S + S =
        P₂₂₅ + S + 2 • (B : (E 225).Point) from h'.trans (by abel))


end DivPairsGeneration

end

-- Source: jobs/r5-generation/HeightDescent.lean
section

open scoped DirectSum

namespace DivPairsGeneration

variable {G : Type*} [AddCommGroup G]

/-- A finite set of coset representatives modulo doubling and a height
parallelogram estimate imply finite generation via well-founded descent. -/
theorem fg_of_height_descent
    (h : G → ℝ) (hzero : h 0 = 0) (hnonneg : ∀ a, 0 ≤ h a)
    (hfinite : ∀ B : ℝ, {a | h a ≤ B}.Finite)
    (C M : ℝ)
    (hpara : ∀ a b, |h (a + b) + h (a - b) - 2 * (h a + h b)| ≤ C)
    (hcover : ∀ a : G, ∃ r b : G, h r ≤ M ∧ a = r + 2 • b) :
    AddGroup.FG G := by
  let B := max M (2 * M + C + 2)
  let A : Set G := {a | h a ≤ B}
  let H := AddSubgroup.closure A
  apply AddGroup.fg_iff.mpr
  refine ⟨A, eq_top_iff.mpr ?_, hfinite B⟩
  intro a _
  have step (a : G) : ∀ n : ℕ, h a ≤ n → a ∈ H := by
    intro n
    induction n using Nat.strong_induction_on generalizing a with
    | h n ih =>
      intro han
      by_cases ha : h a ≤ B
      · exact AddSubgroup.subset_closure ha
      obtain ⟨r, b, hr, hab⟩ := hcover a
      have hsub : a - r = 2 • b := by rw [hab]; abel
      have hupper := (abs_le.mp (hpara a r)).2
      have hlower := (abs_le.mp (hpara b b)).1
      rw [← two_nsmul, sub_self, hzero] at hlower
      rw [hsub] at hupper
      have hb : h b ≤ h a - 1 := by
        have hB : 2 * M + C + 2 ≤ B := le_max_right _ _
        linarith [hnonneg (a + r), lt_of_not_ge ha, hnonneg r]
      have hn : 0 < n := by
        by_contra! he
        have hn₀ : n = 0 := by omega
        rw [hn₀, Nat.cast_zero] at han
        linarith [hnonneg b]
      have hbn : h b ≤ (n - 1 : ℕ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
        linarith
      rw [hab]
      exact H.add_mem (AddSubgroup.subset_closure (hr.trans (le_max_left _ _)))
        (H.nsmul_mem (ih (n - 1) (by omega) b hbn) 2)
  exact step a ⌈h a⌉₊ (Nat.le_ceil _)

/-- A finitely generated abelian group on which doubling is surjective is finite. -/
theorem finite_of_surjective_double [AddGroup.FG G]
    (h₂ : Function.Surjective (fun a : G => 2 • a)) : Finite G := by
  classical
  obtain ⟨n, ι, hι, p, hp, e, ⟨φ⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod (G := G)
  let : Fintype ι := hι
  have hn : n = 0 := by
    by_contra hn
    let i : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
    obtain ⟨a, ha⟩ := h₂ (φ.symm (Finsupp.single i 1, 0))
    have he := congrArg (fun a => (φ a).1 i) ha
    change (φ (2 • a)).1 i = (φ (φ.symm (Finsupp.single i 1, 0))).1 i at he
    rw [map_nsmul, AddEquiv.apply_symm_apply] at he
    change (2 • (φ a).1) i = (Finsupp.single i (1 : ℤ)) i at he
    simp only [Finsupp.nsmul_apply, Finsupp.single_eq_same, nsmul_eq_mul] at he
    omega
  subst n
  let (i : ι) : NeZero (p i ^ e i) := ⟨pow_ne_zero _ (hp i).ne_zero⟩
  let : Finite (⨁ i : ι, ZMod (p i ^ e i)) :=
    Finite.of_equiv _ (DFinsupp.equivFunOnFintype.symm)
  exact Finite.of_equiv _ φ.toEquiv.symm


end DivPairsGeneration

namespace DivPairsGeneration

variable {G : Type*} [AddCommGroup G]

/-- If multiplication by an odd prime can be pulled back from the two
specified integral points, the generators have no odd-index enlargement. -/
theorem generate_of_double_cover [AddGroup.FG G] (P S : G)
    (hS : 2 • S = 0)
    (hcover : ∀ A : G, ∃ k l : ℤ, ∃ B : G, A = k • P + l • S + 2 • B)
    (hintegral : ∀ (p : ℕ), p.Prime → p ≠ 2 → ∀ A : G,
      (p • A = 0 ∨ p • A = P) → A ∈ AddSubgroup.zmultiples P ⊔ AddSubgroup.zmultiples S) :
    ∀ A : G, ∃ k l : ℤ, A = k • P + l • S := by
  let N := AddSubgroup.zmultiples P ⊔ AddSubgroup.zmultiples S
  let π := QuotientAddGroup.mk' N
  have hPmem : P ∈ N := AddSubgroup.mem_sup_left (AddSubgroup.mem_zmultiples P)
  have hSmem : S ∈ N := AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples S)
  have hPπ : π P = 0 := (QuotientAddGroup.eq_zero_iff P).mpr hPmem
  have hSπ : π S = 0 := (QuotientAddGroup.eq_zero_iff S).mpr hSmem
  have hsurj : Function.Surjective (fun A : G ⧸ N => 2 • A) := by
    intro A
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective N A
    obtain ⟨k, l, b, h⟩ := hcover a
    refine ⟨π b, ?_⟩
    symm
    change π a = 2 • π b
    rw [h, map_add, map_add, map_nsmul, map_zsmul, map_zsmul, hPπ, hSπ]
    simp
  let : Finite (G ⧸ N) := finite_of_surjective_double hsurj
  have hinj := Finite.injective_iff_surjective.mpr hsurj
  have hall (A : G) : π A = 0 := by
    by_contra ha
    have hn : 1 < addOrderOf (π A) :=
      lt_of_le_of_ne (Nat.one_le_iff_ne_zero.mpr (addOrderOf_pos (π A)).ne')
        (Ne.symm (mt AddMonoid.addOrderOf_eq_one_iff.mp ha))
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (ne_of_gt hn)
    let B := (addOrderOf (π A) / p) • A
    have horder : addOrderOf (π B) = p := by
      rw [show π B = (addOrderOf (π A) / p) • π A from map_nsmul _ _ _]
      have hdvd := Nat.div_dvd_of_dvd hpd
      have hmul := Nat.div_mul_cancel hpd
      have hne : addOrderOf (π A) / p ≠ 0 := by intro hz; simp [hz] at hmul; omega
      rw [addOrderOf_nsmul_of_dvd hne hdvd]
      conv_lhs => lhs; rw [← hmul]
      exact Nat.mul_div_cancel_left p (Nat.pos_of_ne_zero hne)
    have hB : π B ≠ 0 := by
      intro he
      rw [he, addOrderOf_zero] at horder
      exact hp.ne_one horder.symm
    have hBp : π (p • B) = 0 := by rw [map_nsmul, ← horder, addOrderOf_nsmul_eq_zero]
    have hp₂ : p ≠ 2 := by
      intro he
      have hEq : 2 • π B = 2 • (0 : G ⧸ N) := by simpa [he, map_nsmul] using hBp
      exact hB (hinj hEq)
    have hmem : p • B ∈ N := (QuotientAddGroup.eq_zero_iff (p • B)).mp hBp
    obtain ⟨b, hb, c, hc, hbc⟩ := AddSubgroup.mem_sup.mp hmem
    obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hb
    obtain ⟨l, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hc
    have hodd : Odd p := hp.odd_of_ne_two hp₂
    obtain ⟨j, hj⟩ := hodd
    have hpS : p • S = S := by
      rw [hj, add_nsmul, mul_nsmul, hS, nsmul_zero, one_nsmul, zero_add]
    have hcomm (Z : G) (m : ℤ) : p • (m • Z) = m • (p • Z) := by
      simpa only [natCast_zsmul] using zsmul_comm Z m (p : ℤ)
    let C := B - l • S
    have hC : p • C = k • P := by
      dsimp [C]
      rw [nsmul_sub, hcomm, hpS, ← hbc, add_sub_cancel_right]
    have hCπ : π C = π B := by simp [C, hSπ]
    have hint (X : G) (h : p • X = 0 ∨ p • X = P) : π X = 0 :=
      (QuotientAddGroup.eq_zero_iff X).mpr (hintegral p hp hp₂ X h)
    by_cases hd : (p : ℤ) ∣ k
    · obtain ⟨m, hm⟩ := hd
      have he : p • (C - m • P) = 0 := by
        rw [nsmul_sub, hC, hm, mul_zsmul, natCast_zsmul, hcomm, sub_self]
      exact hB (by simpa [map_sub, map_zsmul, hCπ, hPπ] using hint _ (Or.inl he))
    · have hcp : IsCoprime k (p : ℤ) := by
        exact ((Nat.prime_iff_prime_int.mp hp).irreducible.coprime_iff_not_dvd.mpr hd).symm
      obtain ⟨u, v, huv⟩ := hcp
      have he : p • (u • C + v • P) = P := by
        rw [nsmul_add, hcomm, hC, ← mul_zsmul,
          ← natCast_zsmul (v • P) p, ← mul_zsmul, mul_comm (p : ℤ) v, ← add_zsmul, huv,
          one_zsmul]
      have hu : u • π B = 0 := by simpa [map_add, map_zsmul, hCπ, hPπ] using hint _ (Or.inr he)
      apply hB
      calc
        π B = (u * k + v * (p : ℤ)) • π B := by rw [huv, one_zsmul]
        _ = 0 := by
          rw [add_zsmul, mul_comm u, mul_zsmul, hu, zsmul_zero, zero_add,
            mul_zsmul, natCast_zsmul, ← map_nsmul, hBp, zsmul_zero]
  intro A
  have hmem : A ∈ N := (QuotientAddGroup.eq_zero_iff A).mp (hall A)
  obtain ⟨b, hb, c, hc, he⟩ := AddSubgroup.mem_sup.mp hmem
  obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hb
  obtain ⟨l, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hc
  exact ⟨k, l, he.symm⟩


end DivPairsGeneration

end

-- Source: jobs/r5-generation/SourceGeneration.lean
section

namespace DivPairsGeneration

open DivPairsCurve DivPairsClosure DivPairsReferee WeierstrassCurve WeierstrassCurve.Affine Height

private theorem x_fiber_finite (W : Affine ℚ) (x : ℚ) :
    {P : W.Point | xCoord P = x}.Finite := by
  classical
  -- The only curves used below are short models. The full Weierstrass
  -- equation still gives at most two affine points at each x.
  by_cases hex : ∃ y, W.Nonsingular x y
  · obtain ⟨y, hy⟩ := hex
    refine (Set.toFinite ({0, .some x y hy, -(.some x y hy)} : Set W.Point)).subset ?_
    intro P hP
    cases P with
    | zero => simp [← Affine.Point.zero_def]
    | some u v h =>
      change u = x at hP
      subst u
      have he := (Affine.equation_iff ..).mp h.1
      have he' := (Affine.equation_iff ..).mp hy.1
      have hfactor : (v - y) * (v - W.negY x y) = 0 := by
        rw [Affine.negY]
        linear_combination he - he'
      rcases mul_eq_zero.mp hfactor with hv | hv
      · have hv' := sub_eq_zero.mp hv
        subst v
        simp
      · have hv' := sub_eq_zero.mp hv
        subst v
        simp [Affine.Point.neg_some]
  · refine (Set.finite_singleton (0 : W.Point)).subset ?_
    intro P hP
    cases P with
    | zero => rfl
    | some u v h =>
      change u = x at hP
      subst u
      exact (hex ⟨v, h⟩).elim

private theorem finite_x_height {D : ℕ} (hD : 0 < D) (B : ℝ) :
    {a : positiveSubgroup hD | logHeight₁ (xCoord a.val) ≤ B}.Finite := by
  apply Set.Finite.of_finite_fibers (fun a : positiveSubgroup hD => xCoord a.val)
  · exact (Northcott.finite_le (h := logHeight₁ (K := ℚ)) B).subset (by
      rintro x ⟨a, ha, rfl⟩
      exact ha)
  · intro x _
    refine (((x_fiber_finite (E D) x).preimage Subtype.val_injective.injOn)).subset ?_
    exact fun a ha => ha.2

private theorem fg_positive {D : ℕ} (hD : 0 < D)
    {R : Set (positiveSubgroup hD)} (hR : R.Finite)
    (hcover : ∀ a : positiveSubgroup hD,
      ∃ r ∈ R, ∃ b : positiveSubgroup hD, a = r + 2 • b) :
    AddGroup.FG (positiveSubgroup hD) := by
  have hd : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  obtain ⟨C, _, hpara⟩ := DivPairsHeight.affine_parallelogram (-(D : ℚ)) (neg_ne_zero.mpr hd)
  let h := fun a : positiveSubgroup hD => logHeight₁ (xCoord a.val)
  obtain ⟨M, hM⟩ := bddAbove_def.mp (hR.image h).bddAbove
  apply fg_of_height_descent h (show h 0 = 0 from logHeight₁_zero (K := ℚ)) (fun _ => zero_le_logHeight₁ _)
    (finite_x_height hD) C M (fun a b => hpara a.val b.val)
  intro a
  obtain ⟨r, hr, b, he⟩ := hcover a
  exact ⟨r, b, hM _ ⟨r, hr, rfl⟩, he⟩

/-- On the integral short dual model, an integral positive multiple has an
integral predecessor, including when the multiple is infinity. -/
theorem integral_of_integral_nsmul (c : ℤ)
    {R : (model 0 (c : ℚ)).Point} {m : ℕ} (hm : 0 < m)
    (h : (xCoord (m • R)).den = 1) : (xCoord R).den = 1 := by
  by_contra hn
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hn
  let : Fact p.Prime := ⟨hp⟩
  have hv := (valuation_negative_iff_denominator_dvd p (xCoord R)).mpr hpd
  have hmul := DivPairsCurve.Local.x_valuation_nsmul c hv hm
  have hneg : padicValRat p (xCoord (m • R)) < 0 := by omega
  exact hp.not_dvd_one (h ▸ (valuation_negative_iff_denominator_dvd p _).mp hneg)

private theorem integral_positive_ordinate {D : ℕ} (_hD : 0 < D) (I : DescentIsogenies D)
    (hcard : Nat.card (PositivePoints D 1) = 1)
    (v₀ : PositivePoints D 1) {x y : ℚ} (h : (E D).Nonsingular x y)
    (hx : 0 < x) (hy : 0 < y) (hint : (xCoord (I.forward (.some x y h))).den = 1) :
    (x, y / x) = v₀.val := by
  have he : y ^ 2 = x ^ 3 - (D : ℚ) * x := by
    simpa [equation_model, sub_eq_add_neg] using h.1
  have hr : (y / x) ^ 2 = x - (D : ℚ) / x := by
    field_simp
    linear_combination he
  obtain ⟨h', hf⟩ := I.forward_affine h hx.ne'
  rw [hf] at hint
  change (x - (D : ℚ) / x).den = 1 at hint
  rw [← hr, Rat.den_pow] at hint
  have hden : (y / x).den = 1 := (pow_eq_one_iff_of_nonneg (Nat.zero_le _) (by decide)).mp hint
  let v : PositivePoints D 1 :=
    ⟨(x, y / x), hx, div_pos hy hx, hr, by simp [hden]⟩
  let : Subsingleton (PositivePoints D 1) := (Nat.card_eq_one_iff_unique.mp hcard).1
  exact congrArg Subtype.val (Subsingleton.elim v v₀)

private def integralPair2 : PositivePoints 2 1 :=
  ⟨(2, 1), by norm_num⟩

private def integralPair225 : PositivePoints 225 1 :=
  ⟨(25, 4), by norm_num⟩

private theorem point_some_congr {W : Affine ℚ} {x y u v : ℚ}
    {h : W.Nonsingular x y} {h' : W.Nonsingular u v} (hx : x = u) (hy : y = v) :
    Affine.Point.some x y h = Affine.Point.some u v h' := by
  subst u
  subst v
  rfl

private theorem integral_source {D : ℕ} (hD : 0 < D) (I : DescentIsogenies D)
    (hcard : Nat.card (PositivePoints D 1) = 1) (v₀ : PositivePoints D 1)
    (P S : (E D).Point) (hP : ∃ hp, P = .some v₀.val.1 (v₀.val.1 * v₀.val.2) hp)
    (htors : ∀ A ∈ positiveSubgroup hD, 2 • A = 0 → A = 0 ∨ A = S)
    (A : (E D).Point) (hA : A ∈ positiveSubgroup hD)
    (hint : (xCoord (I.forward A)).den = 1) :
    A = 0 ∨ A = S ∨ A = P ∨ A = -P := by
  cases A with
  | zero => exact Or.inl rfl
  | some x y h =>
    have hx : 0 < x := hA.resolve_left (Affine.Point.some_ne_zero _)
    rcases lt_trichotomy y 0 with hy | rfl | hy
    · have hn : (xCoord (I.forward (-Affine.Point.some x y h))).den = 1 := by
        rw [map_neg]
        have hh (R : (F D).Point) : xCoord (-R) = xCoord R := by
          cases R with
          | zero => change xCoord (-(0 : (F D).Point)) = xCoord 0; rw [neg_zero]
          | some x y h => rw [Affine.Point.neg_some]; rfl
        simpa only [hh] using hint
      rw [Affine.Point.neg_some] at hn
      have hny : (E D).negY x y = -y := by simp [Affine.negY, model]
      have hv := integral_positive_ordinate hD I hcard v₀ _
        hx (show 0 < (E D).negY x y by rw [hny]; linarith) hn
      have hx' : x = v₀.val.1 := congrArg Prod.fst hv
      have hy' := congrArg Prod.snd hv
      have he : (E D).negY x y = v₀.val.1 * v₀.val.2 := by
        change (E D).negY x y / x = v₀.val.2 at hy'
        rw [div_eq_iff hx.ne'] at hy'
        calc
          (E D).negY x y = v₀.val.2 * x := hy'
          _ = v₀.val.1 * v₀.val.2 := by rw [hx', mul_comm]
      right; right; right
      apply eq_neg_of_add_eq_zero_left
      obtain ⟨hp, hp'⟩ := hP
      have hp'' : -Affine.Point.some x y h = P := by
        rw [hp', Affine.Point.neg_some]
        exact point_some_congr hx' he
      rw [← hp'', add_neg_cancel]
    · have hz : 2 • Affine.Point.some x 0 h = 0 := by
        rw [two_nsmul]
        apply Affine.Point.add_self_of_Y_eq
        simp [Affine.negY, model]
      exact (htors _ hA hz).imp_right Or.inl
    · have hv := integral_positive_ordinate hD I hcard v₀ h hx hy hint
      have hx' : x = v₀.val.1 := congrArg Prod.fst hv
      have hy' : y / x = v₀.val.2 := congrArg Prod.snd hv
      rw [div_eq_iff hx.ne'] at hy'
      have he : y = v₀.val.1 * v₀.val.2 := by simpa [hx', mul_comm] using hy'
      right; right; left
      obtain ⟨hp, hp'⟩ := hP
      rw [hp']
      exact point_some_congr hx' he

end DivPairsGeneration

namespace DivPairsGeneration

open DivPairsCurve DivPairsReferee WeierstrassCurve WeierstrassCurve.Affine

private theorem generate_source {D : ℕ} (hD : 0 < D) (I : DescentIsogenies D)
    (P S : positiveSubgroup hD) (hS : 2 • S = 0)
    (hcard : Nat.card (PositivePoints D 1) = 1) (v₀ : PositivePoints D 1)
    (hP : ∃ hp, P.val = .some v₀.val.1 (v₀.val.1 * v₀.val.2) hp)
    (himage : (xCoord (I.forward P.val)).den = 1)
    (htors : ∀ A ∈ positiveSubgroup hD, 2 • A = 0 → A = 0 ∨ A = S.val)
    (hcover : ∀ a : positiveSubgroup hD, ∃ b : positiveSubgroup hD,
      a = 2 • b ∨ a = P + 2 • b ∨ a = S + 2 • b ∨ a = P + S + 2 • b) :
    ∀ A : positiveSubgroup hD, ∃ k l : ℤ, A = k • P + l • S := by
  let R : Set (positiveSubgroup hD) := {0, P, S, P + S}
  let : AddGroup.FG (positiveSubgroup hD) := fg_positive hD (Set.toFinite R) (by
    intro a
    obtain ⟨b, hb | hb | hb | hb⟩ := hcover a
    · exact ⟨0, by simp [R], b, by simpa using hb⟩
    · exact ⟨P, by simp [R], b, hb⟩
    · exact ⟨S, by simp [R], b, hb⟩
    · exact ⟨P + S, by simp [R], b, hb⟩)
  apply generate_of_double_cover P S hS
  · intro a
    obtain ⟨b, hb | hb | hb | hb⟩ := hcover a
    · exact ⟨0, 0, b, by simpa using hb⟩
    · exact ⟨1, 0, b, by simpa using hb⟩
    · exact ⟨0, 1, b, by simpa using hb⟩
    · exact ⟨1, 1, b, by simpa using hb⟩
  · intro p hp _ A hA
    have hint : (xCoord (p • I.forward A.val)).den = 1 := by
      rw [← map_nsmul]
      change (xCoord (I.forward (p • A).val)).den = 1
      rcases hA with hz | hg
      · rw [hz]
        change (xCoord (I.forward 0)).den = 1
        rw [map_zero]
        rfl
      · rwa [hg]
    have hpred {c : ℚ} (hc : ∃ z : ℤ, (z : ℚ) = c) {B : (model 0 c).Point}
        (h : (xCoord (p • B)).den = 1) : (xCoord B).den = 1 := by
      obtain ⟨z, rfl⟩ := hc
      exact integral_of_integral_nsmul z hp.pos h
    have hAf : (xCoord (I.forward A.val)).den = 1 :=
      hpred (c := 4 * (D : ℚ)) ⟨4 * (D : ℤ), by push_cast; norm_num⟩ hint
    have hclass := integral_source hD I hcard v₀ P.val S.val hP htors A.val A.property hAf
    have hmP : P ∈ AddSubgroup.zmultiples P ⊔ AddSubgroup.zmultiples S :=
      AddSubgroup.mem_sup_left (AddSubgroup.mem_zmultiples P)
    have hmS : S ∈ AddSubgroup.zmultiples P ⊔ AddSubgroup.zmultiples S :=
      AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples S)
    rcases hclass with h | h | h | h
    · rw [show A = 0 from Subtype.ext h]
      exact AddSubgroup.zero_mem _
    · rwa [show A = S from Subtype.ext h]
    · rwa [show A = P from Subtype.ext h]
    · rw [show A = -P from Subtype.ext h]
      exact AddSubgroup.neg_mem _ hmP

private noncomputable def positiveP₂ : positiveSubgroup (D := 2) (by decide) :=
  ⟨P₂, Or.inr (by norm_num [P₂, affine, xCoord])⟩

private noncomputable def positiveP₂₂₅ : positiveSubgroup (D := 225) (by decide) :=
  ⟨P₂₂₅, Or.inr (by norm_num [P₂₂₅, affine, xCoord])⟩

private noncomputable def positiveS : positiveSubgroup (D := 225) (by decide) :=
  ⟨S, Or.inr (by norm_num [S, affine, xCoord])⟩

private theorem image_P₂ (I : DescentIsogenies 2) : I.forward P₂ = Q₂ := by
  obtain ⟨h, hh⟩ := I.forward_affine
    (show (E 2).Nonsingular 2 2 from
      (equation_iff_nonsingular_of_Δ_ne_zero (E_discriminant_ne_zero (by decide))).mp
        (by norm_num [equation_model])) (by norm_num)
  change I.forward P₂ = _ at hh
  convert hh using 1
  norm_num [Q₂, affine]

private theorem image_P₂₂₅ (I : DescentIsogenies 225) : I.forward P₂₂₅ = Q₂₂₅ := by
  obtain ⟨h, hh⟩ := I.forward_affine
    (show (E 225).Nonsingular 25 100 from
      (equation_iff_nonsingular_of_Δ_ne_zero (E_discriminant_ne_zero (by decide))).mp
        (by norm_num [equation_model])) (by norm_num)
  change I.forward P₂₂₅ = _ at hh
  convert hh using 1
  norm_num [Q₂₂₅, affine]

/-- Every point of the positive source subgroup for D=2 is an integral
multiple of (2,2), given the named standard 2-isogeny laws. -/
theorem source2_generation (I : DescentIsogenies 2) (A : (E 2).Point)
    (hA : A ∈ positiveSubgroup (by decide)) : ∃ k : ℤ, A = k • P₂ := by
  obtain ⟨k, l, he⟩ := generate_source (by decide) I positiveP₂ 0 (nsmul_zero _)
    unique_integral_2 integralPair2
    (by
      refine ⟨(equation_iff_nonsingular_of_Δ_ne_zero (E_discriminant_ne_zero (by decide))).mp
        (by norm_num [integralPair2, equation_model]), ?_⟩
      norm_num [positiveP₂, P₂, integralPair2, affine])
    (by change (xCoord (I.forward P₂)).den = 1; rw [image_P₂]; decide)
    (fun A hA h₂ => Or.inl (positive_2torsion_2 A hA h₂))
    (fun a => by
      obtain ⟨b, hb | hb⟩ := source2_cosets I a.val a.property
      · exact ⟨b, Or.inl (Subtype.ext hb)⟩
      · exact ⟨b, Or.inr (Or.inl (Subtype.ext hb))⟩) ⟨A, hA⟩
  exact ⟨k, by simpa [positiveP₂] using congrArg Subtype.val he⟩

/-- Every point of the positive source subgroup for D=225 is generated by
(25,100) and (15,0), given the named standard 2-isogeny laws. -/
theorem source225_generation (I : DescentIsogenies 225) (A : (E 225).Point)
    (hA : A ∈ positiveSubgroup (by decide)) : ∃ k l : ℤ, A = k • P₂₂₅ + l • S := by
  obtain ⟨k, l, he⟩ := generate_source (by decide) I positiveP₂₂₅ positiveS
    (Subtype.ext torsion_S.2) unique_integral_225 integralPair225
    (by
      refine ⟨(equation_iff_nonsingular_of_Δ_ne_zero (E_discriminant_ne_zero (by decide))).mp
        (by norm_num [integralPair225, equation_model]), ?_⟩
      norm_num [positiveP₂₂₅, P₂₂₅, integralPair225, affine])
    (by change (xCoord (I.forward P₂₂₅)).den = 1; rw [image_P₂₂₅]; decide)
    positive_2torsion_225
    (fun a => by
      obtain ⟨b, hb | hb | hb | hb⟩ := source225_cosets I a.val a.property
      · exact ⟨b, Or.inl (Subtype.ext hb)⟩
      · exact ⟨b, Or.inr (Or.inl (Subtype.ext hb))⟩
      · exact ⟨b, Or.inr (Or.inr (Or.inl (Subtype.ext hb)))⟩
      · exact ⟨b, Or.inr (Or.inr (Or.inr (Subtype.ext hb)))⟩) ⟨A, hA⟩
  exact ⟨k, l, by simpa [positiveP₂₂₅, positiveS] using congrArg Subtype.val he⟩


end DivPairsGeneration

namespace DivPairsGeneration

open DivPairsCurve WeierstrassCurve WeierstrassCurve.Affine

private theorem nsmul_ne_zero_of_nonintegral_double {c : ℚ}
    (hc : ∃ z : ℤ, (z : ℚ) = c) {P : (model 0 c).Point}
    (hP : (xCoord (2 • P)).den ≠ 1) {n : ℕ} (hn : 0 < n) : n • P ≠ 0 := by
  obtain ⟨z, rfl⟩ := hc
  intro hz
  apply hP
  apply integral_of_integral_nsmul z hn
  rw [← mul_nsmul, Nat.mul_comm, mul_nsmul, hz, nsmul_zero]
  rfl

theorem P₂_nsmul_ne_zero {n : ℕ} (hn : 0 < n) : n • P₂ ≠ 0 := by
  apply nsmul_ne_zero_of_nonintegral_double (c := -(2 : ℚ)) ⟨-2, by norm_num⟩ _ hn
  unfold P₂ affine
  rw [double_x _ (by norm_num : (2 : ℚ) ≠ 0)]
  have h : (((2 : ℚ) ^ 2 - -(2 : ℚ)) / (2 * 2)) ^ 2 = (9 : ℚ) / 4 := by norm_num
  push_cast
  rw [h]
  have hd : ¬ (((9 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)).den = 1 := by
    rw [Rat.den_div_natCast_eq_one_iff 9 4 (by decide)]
    decide
  simpa only [Nat.cast_ofNat] using hd

theorem P₂₂₅_nsmul_ne_zero {n : ℕ} (hn : 0 < n) : n • P₂₂₅ ≠ 0 := by
  apply nsmul_ne_zero_of_nonintegral_double (c := -(225 : ℚ)) ⟨-225, by norm_num⟩ _ hn
  unfold P₂₂₅ affine
  rw [double_x _ (by norm_num : (100 : ℚ) ≠ 0)]
  have h : (((25 : ℚ) ^ 2 - -(225 : ℚ)) / (2 * 100)) ^ 2 = (289 : ℚ) / 16 := by norm_num
  push_cast
  rw [h]
  have hd : ¬ (((289 : ℕ) : ℚ) / ((16 : ℕ) : ℚ)).den = 1 := by
    rw [Rat.den_div_natCast_eq_one_iff 289 16 (by decide)]
    decide
  simpa only [Nat.cast_ofNat] using hd

private theorem zsmul_injective_of_nsmul {G : Type*} [AddCommGroup G] {P : G}
    (hP : ∀ n : ℕ, 0 < n → n • P ≠ 0) :
    Function.Injective (fun k : ℤ => k • P) := by
  intro k l hkl
  change k • P = l • P at hkl
  have hz : (k - l) • P = 0 := by rw [sub_zsmul, hkl, add_neg_cancel]
  by_contra hne
  have hne' : k - l ≠ 0 := sub_ne_zero.mpr hne
  have hn : 0 < (k - l).natAbs := Int.natAbs_pos.mpr hne'
  apply hP _ hn
  rcases Int.natAbs_eq (k - l) with h | h
  · rw [← natCast_zsmul, ← h]
    exact hz
  · have hc : ((k - l).natAbs : ℤ) = -(k - l) := by omega
    rw [← natCast_zsmul, hc, neg_zsmul, hz, neg_zero]

theorem source2_index_injective :
    Function.Injective (fun k : ℤ => k • P₂) :=
  zsmul_injective_of_nsmul (fun _ => P₂_nsmul_ne_zero)

private noncomputable def torsionPart225 (b : Bool) : (E 225).Point := if b then S else 0

private theorem torsionPart225_double (b : Bool) : 2 • torsionPart225 b = 0 := by
  cases b <;> simp [torsionPart225, torsion_S.2]

private theorem torsionPart225_injective : Function.Injective torsionPart225 := by
  intro a b hab
  cases a <;> cases b <;> simp_all [torsionPart225, torsion_S.1, Ne.symm torsion_S.1]

private theorem zsmul_S_eq_torsionPart (l : ℤ) :
    l • S = torsionPart225 (decide (l % 2 = 1)) := by
  have hl : l = (l / 2) * 2 + l % 2 := by omega
  have htwo : (2 : ℤ) • S = 0 := by exact torsion_S.2
  have he : l • S = (l % 2) • S := by
    conv_lhs => rw [hl]
    rw [add_zsmul, mul_zsmul, htwo, zsmul_zero, zero_add]
  rw [he]
  by_cases hm : l % 2 = 1
  · simp [torsionPart225, hm]
  · have hz : l % 2 = 0 := by omega
    simp [torsionPart225, hz]

/-- The positive real component on E₂ has an exact integer index. -/
theorem source2_normal_form (I : DescentIsogenies 2) (A : (E 2).Point)
    (hA : A ∈ positiveSubgroup (by decide)) : ∃! k : ℤ, A = k • P₂ := by
  obtain ⟨k, hk⟩ := source2_generation I A hA
  exact ⟨k, hk, fun l hl => source2_index_injective (hl.symm.trans hk)⟩

/-- On E₂₂₅ the signed integer index and the choice of torsion translate
are both unique. -/
theorem source225_normal_form (I : DescentIsogenies 225) (A : (E 225).Point)
    (hA : A ∈ positiveSubgroup (by decide)) :
    ∃! k : ℤ × Bool, A = k.1 • P₂₂₅ + (if k.2 then S else 0) := by
  obtain ⟨k, l, hk⟩ := source225_generation I A hA
  rw [zsmul_S_eq_torsionPart] at hk
  refine ⟨(k, decide (l % 2 = 1)), hk, ?_⟩
  intro ⟨m, b⟩ hm
  change A = m • P₂₂₅ + torsionPart225 b at hm
  let a := decide (l % 2 = 1)
  change A = k • P₂₂₅ + torsionPart225 a at hk
  have hEq := hm.symm.trans hk
  have htwice := congrArg (fun P : (E 225).Point => 2 • P) hEq
  simp only [nsmul_add, torsionPart225_double, add_zero] at htwice
  have hcast (q : ℤ) : 2 • (q • P₂₂₅) = (2 * q) • P₂₂₅ := by
    rw [mul_zsmul]
    rfl
  rw [hcast, hcast] at htwice
  have hmk : m = k := by
    have he := zsmul_injective_of_nsmul (fun _ => P₂₂₅_nsmul_ne_zero) htwice
    omega
  subst m
  have hba := torsionPart225_injective (add_left_cancel hEq)
  exact Prod.ext rfl hba


end DivPairsGeneration

end

-- Source: jobs/r5-generation/SignedEnumeration.lean
section

namespace DivPairsGeneration

open DivPairsCurve DivPairsClosure DivPairsReferee WeierstrassCurve WeierstrassCurve.Affine

private theorem branch_mem {D : ℕ} (hD : 0 < D) {P : (E D).Point}
    (h : branch D P) : P ∈ positiveSubgroup hD := by
  cases P with
  | zero => exact False.elim h
  | some x y hp => exact Or.inr h.1

private theorem branch_not_neg {D : ℕ} {P : (E D).Point}
    (h : branch D P) : ¬ branch D (-P) := by
  cases P with
  | zero => exact False.elim h
  | some x y hp =>
    have hy : 0 < y := h.2
    rw [Affine.Point.neg_some]
    intro hh
    have hny : 0 < (E D).negY x y := hh.2
    simp [Affine.negY, model] at hny
    linarith

private theorem branch_not_two_torsion {D : ℕ} {P : (E D).Point}
    (h : branch D P) : 2 • P ≠ 0 := by
  intro he
  have hh : P = -P := eq_neg_of_add_eq_zero_left (by simpa [two_nsmul] using he)
  exact branch_not_neg h (hh ▸ h)

private theorem branch_select {D : ℕ} (hD : 0 < D) {P : (E D).Point}
    (hP : P ∈ positiveSubgroup hD) (h₂ : 2 • P ≠ 0) :
    ∃ Q : {Q : (E D).Point // branch D Q}, Q.val = P ∨ Q.val = -P := by
  cases P with
  | zero => exact (h₂ (nsmul_zero _)).elim
  | some x y h =>
    have hx : 0 < x := hP.resolve_left (Affine.Point.some_ne_zero _)
    have hy : y ≠ 0 := by
      intro he
      subst y
      apply h₂
      rw [two_nsmul]
      apply Affine.Point.add_self_of_Y_eq
      simp [Affine.negY, model]
    rcases lt_or_gt_of_ne hy with hy | hy
    · have hn : branch D (-Affine.Point.some x y h) := by
        rw [Affine.Point.neg_some]
        refine ⟨hx, ?_⟩
        simp [Affine.negY, model]
        linarith
      exact ⟨⟨_, hn⟩, Or.inr rfl⟩
    · exact ⟨⟨Affine.Point.some x y h, hx, hy⟩, Or.inl rfl⟩

private theorem sign_eq_of_both_branch {D : ℕ} {P Q : (E D).Point}
    (hP : branch D P) (hQ : branch D Q) (he : P = Q ∨ P = -Q) : P = Q := by
  rcases he with rfl | he
  · rfl
  · exact (branch_not_neg hQ (he ▸ hP)).elim

private noncomputable def signedIndexEquiv {D : ℕ} (hD : 0 < D) {Label : Type}
    (f : ℤ × Label → (E D).Point) (hinj : Function.Injective f)
    (hmem : ∀ k, f k ∈ positiveSubgroup hD)
    (hcov : ∀ P ∈ positiveSubgroup hD, ∃ k, P = f k)
    (hneg : ∀ k l, f (-k, l) = -f (k, l))
    (h₂ : ∀ k, 2 • f k = 0 ↔ k.1 = 0) :
    {e : ℕ+ × Label ≃ PositivePoints D 0 // ∀ k,
      (positiveCurveEquiv D hD (e k)).val = f ((k.1 : ℕ), k.2) ∨
      (positiveCurveEquiv D hD (e k)).val = -f ((k.1 : ℕ), k.2)} := by
  let rep (k : ℕ+ × Label) : {P : (E D).Point // branch D P} :=
    (branch_select hD (hmem ((k.1 : ℕ), k.2))
      (fun h => k.1.ne_zero (by
        have hz : ((k.1 : ℕ) : ℤ) = 0 := (h₂ _).mp h
        exact_mod_cast hz))).choose
  have hrep (k : ℕ+ × Label) :
      (rep k).val = f ((k.1 : ℕ), k.2) ∨ (rep k).val = -f ((k.1 : ℕ), k.2) :=
    (branch_select hD (hmem ((k.1 : ℕ), k.2))
      (fun h => k.1.ne_zero (by
        have hz : ((k.1 : ℕ) : ℤ) = 0 := (h₂ _).mp h
        exact_mod_cast hz))).choose_spec
  refine ⟨(Equiv.ofBijective rep ⟨?_, ?_⟩).trans (positiveCurveEquiv D hD).symm, ?_⟩
  · rintro ⟨k, a⟩ ⟨l, b⟩ he
    have he' : (rep (k, a)).val = (rep (l, b)).val := congrArg Subtype.val he
    obtain hk | hk := hrep (k, a) <;> obtain hl | hl := hrep (l, b)
    · have hh := hinj (hk.symm.trans (he'.trans hl))
      have hf : ((k : ℕ) : ℤ) = ((l : ℕ) : ℤ) := congrArg Prod.fst hh
      have hs : a = b := congrArg (fun z : ℤ × Label => z.2) hh
      exact Prod.ext (PNat.eq (by exact_mod_cast hf)) hs
    · have hh := hinj (hk.symm.trans (he'.trans (hl.trans (hneg _ _).symm)))
      have hv := congrArg Prod.fst hh
      have hk := k.pos
      have hl := l.pos
      change ((k : ℕ) : ℤ) = -((l : ℕ) : ℤ) at hv
      omega
    · have hh := hinj ((hneg _ _).trans (hk.symm.trans (he'.trans hl)))
      have hv := congrArg Prod.fst hh
      have hk := k.pos
      have hl := l.pos
      change -((k : ℕ) : ℤ) = ((l : ℕ) : ℤ) at hv
      omega
    · have hh := hinj (neg_injective (hk.symm.trans (he'.trans hl)))
      have hf : ((k : ℕ) : ℤ) = ((l : ℕ) : ℤ) := congrArg Prod.fst hh
      have hs : a = b := congrArg (fun z : ℤ × Label => z.2) hh
      exact Prod.ext (PNat.eq (by exact_mod_cast hf)) hs
  · rintro ⟨P, hP⟩
    obtain ⟨⟨k, a⟩, he⟩ := hcov P (branch_mem hD hP)
    have hk : k ≠ 0 := fun hz => branch_not_two_torsion hP (he ▸ (h₂ _).mpr hz)
    let j : ℕ+ := ⟨k.natAbs, Int.natAbs_pos.mpr hk⟩
    refine ⟨(j, a), Subtype.ext ?_⟩
    have hf : f ((j : ℕ), a) = P ∨ f ((j : ℕ), a) = -P := by
      rcases Int.natAbs_eq k with hp | hp
      · left
        change f ((k.natAbs : ℤ), a) = P
        rw [← hp, ← he]
      · right
        have hp' : (k.natAbs : ℤ) = -k := by omega
        change f ((k.natAbs : ℤ), a) = -P
        rw [hp', hneg, ← he]
    apply sign_eq_of_both_branch (rep (j, a)).property hP
    rcases hrep (j, a) with h | h <;> rcases hf with hf | hf
    · exact Or.inl (h.trans hf)
    · exact Or.inr (h.trans hf)
    · exact Or.inr (h.trans (congrArg Neg.neg hf))
    · exact Or.inl (by rw [h, hf, neg_neg])
  · intro k
    simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
    exact hrep k

end DivPairsGeneration

namespace DivPairsGeneration

open DivPairsCurve DivPairsClosure DivPairsReferee

private theorem double_zsmul {G : Type*} [AddCommGroup G] (k : ℤ) (P : G) :
    2 • (k • P) = (2 * k) • P := by
  rw [mul_zsmul]
  exact (natCast_zsmul (k • P) 2).symm

/-- The positive-ordinate representatives for E₂ are indexed by the
absolute value of the nonzero integer coefficient of (2,2). -/
noncomputable def signed_enumeration_2 (I : DescentIsogenies 2) :
    {e : ℕ+ ≃ PositivePoints 2 0 // ∀ k,
      (positiveCurveEquiv 2 (by decide) (e k)).val = (k : ℕ) • P₂ ∨
      (positiveCurveEquiv 2 (by decide) (e k)).val = -((k : ℕ) • P₂)} := by
  let f : ℤ × Unit → (E 2).Point := fun k => k.1 • P₂
  have hmem (k : ℤ × Unit) : f k ∈ positiveSubgroup (by decide) :=
    (positiveSubgroup (by decide)).zsmul_mem (Or.inr (by norm_num [P₂, affine, xCoord])) k.1
  obtain ⟨e, he⟩ := signedIndexEquiv (by decide) f
    (fun a b h => Prod.ext (source2_index_injective h) (Subsingleton.elim _ _)) hmem
    (fun P hP => by
      obtain ⟨k, hk⟩ := source2_generation I P hP
      exact ⟨(k, ()), hk⟩)
    (fun k _ => neg_zsmul P₂ k)
    (fun k => by
      change 2 • (k.1 • P₂) = 0 ↔ k.1 = 0
      rw [double_zsmul]
      constructor
      · intro h
        have hk := source2_index_injective (a₂ := 0) (h.trans (zero_zsmul P₂).symm)
        change (2 : ℤ) * k.1 = 0 at hk
        omega
      · intro h
        simp [h])
  refine ⟨(Equiv.prodPUnit ℕ+).symm.trans e, ?_⟩
  intro k
  simpa [f] using he (k, ())

/-- The E₂₂₅ representatives are indexed by the absolute nonzero integer
coefficient of (25,100), together with the choice of torsion translate. -/
noncomputable def signed_enumeration_225 (I : DescentIsogenies 225) :
    {e : ℕ+ × Bool ≃ PositivePoints 225 0 // ∀ k,
      let R := (k.1 : ℕ) • P₂₂₅ + (if k.2 then S else 0)
      (positiveCurveEquiv 225 (by decide) (e k)).val = R ∨
      (positiveCurveEquiv 225 (by decide) (e k)).val = -R} := by
  let f : ℤ × Bool → (E 225).Point := fun k => k.1 • P₂₂₅ + (if k.2 then S else 0)
  have hP : P₂₂₅ ∈ positiveSubgroup (by decide) := Or.inr (by norm_num [P₂₂₅, affine, xCoord])
  have hS : S ∈ positiveSubgroup (by decide) := Or.inr (by norm_num [S, affine, xCoord])
  have hmem (k : ℤ × Bool) : f k ∈ positiveSubgroup (by decide) :=
    (positiveSubgroup (by decide)).add_mem ((positiveSubgroup (by decide)).zsmul_mem hP k.1)
      (by cases k.2 <;> simp [hS])
  have hneg : -S = S := by
    have hz := torsion_S.2
    rw [two_nsmul] at hz
    exact (eq_neg_of_add_eq_zero_left hz).symm
  have hform (k : ℤ × Bool) : 2 • f k = (2 * k.1) • P₂₂₅ := by
    dsimp [f]
    rw [nsmul_add, double_zsmul]
    cases k.2 <;> simp [torsion_S.2]
  obtain ⟨e, he⟩ := signedIndexEquiv (by decide) f
    (fun a b h => by
      obtain ⟨k, _, huniq⟩ := source225_normal_form I (f a) (hmem a)
      exact (huniq a rfl).trans (huniq b h).symm)
    hmem
    (fun P hP => by
      obtain ⟨k, hk, _⟩ := source225_normal_form I P hP
      exact ⟨k, hk⟩)
    (fun k b => by cases b <;> simp [f, hneg, add_comm])
    (fun k => by
      rw [hform]
      constructor
      · intro h
        have hn : k.1 = 0 := by
          obtain ⟨u, _, hu⟩ := source225_normal_form I 0 (AddSubgroup.zero_mem _)
          have h₁ := hu (2 * k.1, false) (by simpa using h.symm)
          have h₂ := hu (0, false) (by simp)
          have z : (2 * k.1 : ℤ) = 0 := congrArg Prod.fst (h₁.trans h₂.symm)
          omega
        exact hn
      · intro h
        simp [h])
  exact ⟨e, by intro k; simpa [f] using he k⟩


end DivPairsGeneration

end

-- Source: dual/Dual.lean
section

/-! The scaled dual of Astra's forward isogeny. Adapted from
`r5-isogeny-astra/Isogeny.lean`: use its rational-coefficient line identities
at d = -4D and divide the output coordinates by 4 and 8.
This divides the transformed line's slope by 2 and its intercept by 8. -/

namespace DivPairsDual
open WeierstrassCurve WeierstrassCurve.Affine DivPairsCurve DivPairsClosure DivPairsReferee

private theorem eqSource {D : ℕ} {x y : ℚ} (h : (F D).Nonsingular x y) :
    y^2 = x^3 - (-(4*(D:ℚ)))*x := by
  simpa [sub_eq_add_neg] using (equation_model ..).mp h.1

private abbrev X (d x : ℚ) := x - d/x
private abbrev Y (d x y : ℚ) := y*(1+d/x^2)

noncomputable def phi {D : ℕ} (hd : 0 < D) : (F D).Point → (E D).Point
  | .zero => 0
  | .some x y h => if hx : x = 0 then 0 else
    affine (E_discriminant_ne_zero hd) (X (-(4*D)) x / 4) (Y (-(4*D)) x y / 8) (by
      rw [E, equation_model]
      dsimp [X,Y]
      field_simp
      linear_combination 64 * (x^2 - 4*D)^2 * eqSource h)

theorem phi_neg {D : ℕ} (hd : 0 < D) (P : (F D).Point) :
    phi hd (-P) = -phi hd P := by
  cases P with
  | zero => simp [← Point.zero_def, phi]
  | some x y h =>
    rw [Point.neg_some]
    by_cases hx : x = 0
    · simp only [phi, dif_pos hx, neg_zero]
    · simp only [phi, dif_neg hx, affine, Point.neg_some]
      simp [negY,E,F,model,Y]; ring

-- The first two Vieta identities recover both the secant slope and, at a
-- repeated root, the tangent slope.
private theorem sumOnLine {c x u w s b : ℚ}
    {p : (model 0 c).Nonsingular x (s*x+b)}
    {q : (model 0 c).Nonsingular u (s*u+b)}
    {r : (model 0 c).Nonsingular w (-(s*w+b))}
    (h1 : x+u+w=s^2) (h2 : x*u+u*w+w*x=c-2*s*b) :
    Point.some _ _ p + Point.some _ _ q = Point.some _ _ r := by
  have ht : x = u → 2*(s*x+b)*s = 3*x^2+c := by
    rintro rfl
    linear_combination h2 - 2*x*h1
  have hn : ¬(x=u ∧ s*x+b = (model 0 c).negY u (s*u+b)) := by
    rintro ⟨rfl,h⟩
    have hz : s*x+b=0 := by simp [negY,model] at h; linarith
    have hder := ht rfl
    rw [hz] at hder
    have hs := p.2
    rw [evalEval_polynomialX, evalEval_polynomialY] at hs
    simp [model,hz] at hs
    exact hs (by linarith)
  have hs : (model 0 c).slope x u (s*x+b) (s*u+b) = s := by
    by_cases e : x = u
    · subst u
      have k := not_and.mp hn rfl
      rw [slope_of_Y_ne rfl k]
      apply (div_eq_iff _).2
      · simp [negY,model]
        linarith [ht rfl]
      · exact sub_ne_zero.mpr k
    · rw [slope_of_X_ne e, div_eq_iff (sub_ne_zero.mpr e)]
      ring
  rw [Point.add_some hn]
  congr 1
  · simp only [hs]; simp [addX,model]; linarith
  · simp only [hs]; simp [addY,negY,model]; linear_combination s*h1

private theorem triple {c x u w s b y v t : ℚ}
    {p : (model 0 c).Nonsingular x y} {q : (model 0 c).Nonsingular u v}
    {r : (model 0 c).Nonsingular w t}
    (hy : y=s*x+b) (hv : v=s*u+b) (ht : t=s*w+b)
    (h1 : x+u+w=s^2) (h2 : x*u+u*w+w*x=c-2*s*b) :
    Point.some _ _ p + Point.some _ _ q + Point.some _ _ r = 0 := by
  subst y v t
  apply add_eq_zero_iff_eq_neg.mpr
  rw [Point.neg_some]
  convert sumOnLine (p := p) (q := q) h1 h2 using 1
  · simp [negY,model]
  · simpa [negY,model] using (nonsingular_neg ..).mpr r

-- For a source line with nonzero intercept b, its three intersection points
-- map to the line with slope s + d/b and intercept b - d*s²/b.
private theorem transformedLine {d x s b : ℚ} (hx : x ≠ 0) (hb : b ≠ 0)
    (he : (s*x+b)^2=x^3-d*x) :
    Y d x (s*x+b) = (s+d/b)*X d x + (b-d*s^2/b) := by
  dsimp [X,Y]
  field_simp
  linear_combination d * he

private theorem transformedSum {d x u w s b : ℚ}
    (hx : x ≠ 0) (hu : u ≠ 0) (hw : w ≠ 0) (hb : b ≠ 0)
    (h1 : x+u+w=s^2) (h2 : x*u+u*w+w*x= -d-2*s*b) (h3 : x*u*w=b^2) :
    X d x + X d u + X d w = (s+d/b)^2 ∧
    X d x * X d u + X d u * X d w + X d w * X d x =
      4*d-2*(s+d/b)*(b-d*s^2/b) := by
  have ha : 1/x+1/u+1/w = (-d-2*s*b)/b^2 := by
    rw [← h3, ← h2]
    field_simp
    ring
  have hb' : 1/x/u+1/u/w+1/w/x = s^2/b^2 := by
    rw [← h3, ← h1]
    field_simp
    ring
  constructor
  · calc
      _ = (x+u+w)-d*(1/x+1/u+1/w) := by unfold X; ring
      _ = _ := by rw [h1,ha]; field_simp; ring
  · calc
      _ = (x*u+u*w+w*x) - d*((x+u+w)*(1/x+1/u+1/w)-3) +
          d^2*(1/x/u+1/u/w+1/w/x) := by unfold X; field_simp; ring
      _ = _ := by rw [h1,h2,ha,hb']; field_simp; ring

-- A source line through (0,0) has two residual roots with product 4D.
-- Their images are opposite, including when the original sum is the kernel point.
private theorem kernelPair {D : ℕ} (hd : 0 < D) {x u s y v : ℚ}
    (p : (F D).Nonsingular x y) (q : (F D).Nonsingular u v)
    (hy : y=s*x) (hv : v=s*u)
    (h : x*u = 4*(D:ℚ)) :
    phi hd (.some _ _ p) + phi hd (.some _ _ q) = 0 := by
  subst y v
  have hd' : (D:ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  have hx : x ≠ 0 := by rintro rfl; simp_all
  have hu : u ≠ 0 := by rintro rfl; simp_all
  simp only [phi,dif_neg hx,dif_neg hu,affine]
  apply Point.add_of_Y_eq
  · unfold X
    field_simp
    linear_combination (x-u)*h
  · simp [negY,E,model,Y]
    field_simp
    linear_combination s*(x+u)*h

private theorem mappedTriple {D : ℕ} (hd : 0 < D) {x u w s b : ℚ}
    (p : (F D).Nonsingular x (s*x+b)) (q : (F D).Nonsingular u (s*u+b))
    (r : (F D).Nonsingular w (s*w+b))
    (h1 : x+u+w=s^2) (h2 : x*u+u*w+w*x= -(-(4*(D:ℚ)))-2*s*b) (h3 : x*u*w=b^2) :
    phi hd (.some _ _ p) + phi hd (.some _ _ q) + phi hd (.some _ _ r) = 0 := by
  by_cases hb : b=0
  · subst b
    simp only [add_zero] at *
    simp only [zero_pow (by decide : 2 ≠ 0), mul_eq_zero] at h3
    rcases h3 with (hx|hu)|hw
    · subst x
      simpa [phi] using
        (kernelPair hd q r (add_zero _) (add_zero _) (by simpa using h2))
    · subst u
      simpa [phi] using
        (kernelPair hd p r (add_zero _) (add_zero _) (by simpa [mul_comm] using h2))
    · subst w
      simpa [phi] using
        (kernelPair hd p q (add_zero _) (add_zero _) (by simpa using h2))
  · have hn : x*u*w ≠ 0 := h3 ▸ pow_ne_zero _ hb
    obtain ⟨hxu,hw⟩ := mul_ne_zero_iff.mp hn
    obtain ⟨hx,hu⟩ := mul_ne_zero_iff.mp hxu
    simp only [phi, dif_neg hx, dif_neg hu, dif_neg hw, affine]
    obtain ⟨ha,hb'⟩ := transformedSum hx hu hw hb h1 h2 h3
    have line {z : ℚ} (hz : z ≠ 0) (p : (F D).Nonsingular z (s*z+b)) :
        Y (-(4*D)) z (s*z+b) / 8 =
          ((s + -(4*D)/b)/2)*(X (-(4*D)) z / 4) + (b - -(4*D)*s^2/b)/8 := by
      rw [transformedLine hz hb (eqSource p)]
      ring
    apply triple (line hx p) (line hu q) (line hw r)
    · linear_combination ha / 4
    · linear_combination hb' / 16

private theorem affineAdd {D : ℕ} (hd : 0 < D) {x u y v : ℚ}
    (p : (F D).Nonsingular x y) (q : (F D).Nonsingular u v)
    (hn : ¬(x=u ∧ y=(F D).negY u v)) :
    phi hd (.some _ _ p + .some _ _ q) = phi hd (.some _ _ p) + phi hd (.some _ _ q) := by
  let s := (F D).slope x u y v
  let b := y-s*x
  let w := (F D).addX x u s
  have h1 : x+u+w=s^2 := by simp [w,addX,F,model]
  have hy : y=s*x+b := by dsimp [b]; ring
  have hv : v=s*u+b := by
    by_cases e : x=u
    · exact ((Y_eq_of_Y_ne (by exact p.1) (by exact q.1) e (not_and.mp hn e))).symm.trans (e ▸ hy)
    · have hs : s*(x-u)=y-v := ((div_eq_iff (sub_ne_zero.mpr e)).mp (slope_of_X_ne (W := F D) e).symm).symm
      dsimp [b]; linarith
  have h2 : x*u+u*w+w*x= -(-(4*(D:ℚ)))-2*s*b := by
    by_cases e : x=u
    · subst u
      have k := not_and.mp hn rfl
      have hy' : y=v := hy.trans hv.symm
      have hs := (slope_of_Y_ne (W := F D) rfl k)
      change s = _ at hs
      have ht := (div_eq_iff (sub_ne_zero.mpr (hy' ▸ k))).mp hs.symm
      simp [negY,F,model] at ht
      linear_combination 2*x*h1 + ht.symm - 2*s*hy
    · apply mul_left_cancel₀ (sub_ne_zero.mpr e)
      have hp := eqSource p
      have hq := eqSource q
      rw [hy] at hp
      rw [hv] at hq
      linear_combination (x^2-u^2)*h1 + hp - hq
  have h3 : x*u*w=b^2 := by
    have hp := eqSource p
    rw [hy] at hp
    linear_combination x*h2 - x^2*h1 - hp
  have hr := nonsingular_negAdd p q hn
  have ht : (F D).negAddY x u y s = s*w+b := by unfold negAddY; change s*(w-x)+y=_; dsimp [b]; ring
  change (F D).Nonsingular w ((F D).negAddY x u y s) at hr
  rw [ht] at hr
  have hh : phi hd (.some _ _ p) + phi hd (.some _ _ q) + phi hd (.some _ _ hr) = 0 := by
    have convertPair {x u w s b y v : ℚ} (p : (F D).Nonsingular x y)
        (q : (F D).Nonsingular u v) (r : (F D).Nonsingular w (s*w+b))
        (hy : y=s*x+b) (hv : v=s*u+b) (a : x+u+w=s^2)
        (a' : x*u+u*w+w*x= -(-(4*(D:ℚ)))-2*s*b) (a'' : x*u*w=b^2) :
        phi hd (.some _ _ p) + phi hd (.some _ _ q) + phi hd (.some _ _ r) = 0 := by
      subst y v
      exact mappedTriple hd _ _ _ a a' a''
    exact convertPair p q hr hy hv h1 h2 h3
  rw [eq_neg_of_add_eq_zero_left hh, ← phi_neg]
  apply congrArg
  rw [Point.add_some hn, Point.neg_some]
  congr 1
  change (F D).negY w ((F D).negAddY x u y s) = _
  rw [ht]

/-- The rational two-isogeny with kernel generated by the affine origin. -/
noncomputable def isogeny {D : ℕ} (hd : 0 < D) : (F D).Point →+ (E D).Point where
  toFun := phi hd
  map_zero' := rfl
  map_add' P Q := by
    cases P with
    | zero => simp [← Point.zero_def, show phi hd 0 = 0 from rfl]
    | some x y p =>
      cases Q with
      | zero => simp [← Point.zero_def, show phi hd 0 = 0 from rfl]
      | some u v q =>
        by_cases hn : x=u ∧ y=(F D).negY u v
        · obtain ⟨rfl, rfl⟩ := hn
          change phi hd (-Point.some x v q + Point.some x v q) =
            phi hd (-Point.some x v q) + phi hd (Point.some x v q)
          rw [phi_neg, neg_add_cancel, neg_add_cancel]
          rfl
        · exact affineAdd hd p q hn


theorem dual_coordinates {D : ℕ} (hd : 0 < D) {x y : ℚ}
    (h : (F D).Nonsingular x y) (hx : x ≠ 0) :
    ∃ h', isogeny hd (.some x y h) =
      .some ((x + 4 * D / x) / 4) (y * (1 - 4 * D / x^2) / 8) h' := by
  change ∃ _, phi hd (.some x y h) = _
  simp only [phi, dif_neg hx, affine, X, Y, neg_div, sub_eq_add_neg, neg_neg]
  refine ⟨(equation_iff_nonsingular_of_Δ_ne_zero (E_discriminant_ne_zero hd)).mp ?_, trivial⟩
  rw [E, equation_model]
  field_simp
  linear_combination 64 * (x^2 - 4*D)^2 * eqSource h

end DivPairsDual

end

-- Source: dual/DescentMaps.lean
section

namespace DivPairsDual
open WeierstrassCurve WeierstrassCurve.Affine DivPairsCurve DivPairsGeneration

private theorem forward_some {D : ℕ} (hd : 0 < D) {x y : ℚ}
    (h : (E D).Nonsingular x y) (hx : x ≠ 0) :
    ∃ h', DivPairsIsogeny.isogeny hd (.some x y h) =
      .some (x - D / x) (y * (1 + D / x^2)) h' := by
  change ∃ _, DivPairsIsogeny.phi hd (.some x y h) = _
  rw [DivPairsIsogeny.phi, dif_neg hx]
  exact ⟨_, rfl⟩

private theorem dual_some {D : ℕ} (hd : 0 < D) {x y : ℚ}
    (h : (F D).Nonsingular x y) (hx : x ≠ 0) :
    ∃ h', isogeny hd (.some x y h) =
      .some ((x + 4 * D / x) / 4) (y * (1 - 4 * D / x^2) / 8) h' := by
  exact dual_coordinates hd h hx

private theorem twice {D : ℕ} (hd : 0 < D) (P : (E D).Point) :
    isogeny hd (DivPairsIsogeny.isogeny hd P) = 2 • P := by
  cases P with
  | zero => simp [← Point.zero_def]
  | some x y h =>
    have he : y^2 = x^3 - D*x := by
      simpa [sub_eq_add_neg] using (equation_model ..).mp h.1
    rw [two_nsmul]
    by_cases hx : x = 0
    · subst x
      have hy : y = 0 := by simp at he; exact he
      subst y
      rw [Point.add_of_Y_eq rfl (by simp [negY,E,model])]
      change isogeny hd (DivPairsIsogeny.phi hd (.some 0 0 h)) = 0
      simp [DivPairsIsogeny.phi]
    obtain ⟨h', hp⟩ := forward_some hd h hx
    rw [hp]
    have hX : x - D/x = y^2 / x^2 := by
      field_simp
      linear_combination -he
    by_cases hy : y = 0
    · subst y
      rw [Point.add_of_Y_eq rfl (by simp [negY,E,model])]
      have hz : x - D/x = 0 := by simp [hX]
      change phi hd (.some _ _ h') = 0
      simp [phi, hz]
    have hn : x - D/x ≠ 0 := hX ▸ div_ne_zero (pow_ne_zero _ hy) (pow_ne_zero _ hx)
    obtain ⟨_, hq⟩ := dual_some hd h' hn
    have hk : y ≠ (E D).negY x y := by simp [negY,E,model]; intro e; apply hy; linarith
    rw [hq, Point.add_some (by exact fun e => hk e.2)]
    have hD : (D:ℚ) = (x^3-y^2)/x := (eq_div_iff hx).mpr (by linarith)
    congr 1 <;> rw [slope_of_Y_ne rfl hk] <;> simp only [addY, negAddY, addX, negY, E, model,
      zero_mul, mul_zero, sub_zero, add_zero, sub_neg_eq_add] <;>
      rw [hX, hD] <;> ring_nf <;> field_simp <;> ring

noncomputable def descentIsogenies {D : ℕ} (hd : 0 < D) : DescentIsogenies D where
  forward := DivPairsIsogeny.isogeny hd
  dual := isogeny hd
  forward_affine := forward_some hd
  dual_affine := dual_some hd
  dual_at_zero_x := by intro h; change phi hd (.some 0 0 h) = 0; simp [phi]
  dual_forward := twice hd

noncomputable def descentTwo : DescentIsogenies 2 := descentIsogenies (by decide)
noncomputable def descent225 : DescentIsogenies 225 := descentIsogenies (by decide)
end DivPairsDual

end

-- Source: jobs/r5-divpairs-package/Conditional.lean
section

namespace DivPairsPackage

open DivPairsCurve DivPairsClosure DivPairsReferee DivPairsGeneration DivPairsSigned

/-- Source generation and signed counting give the canonical statement from the
two isogeny records used by the descent. -/
theorem a397656_of_descent (I₂ : DescentIsogenies 2) (I₂₂₅ : DescentIsogenies 225) :
    type_of% @OMA.S_oeis_a397656.main := by
  obtain ⟨e₂, he₂⟩ := signed_enumeration_2 I₂
  obtain ⟨e₂₂₅, he₂₂₅⟩ := signed_enumeration_225 I₂₂₅
  refine a397656_of_signed_source (sourceTwoOfCover ?_) (source225OfCover ?_)
  · intro A hA
    let v := (positiveCurveEquiv 2 (by decide)).symm ⟨A, hA⟩
    obtain ⟨j, hj⟩ := e₂.surjective v
    refine ⟨j, ?_⟩
    simpa [hj, v] using he₂ j
  · intro A hA
    let v := (positiveCurveEquiv 225 (by decide)).symm ⟨A, hA⟩
    obtain ⟨⟨j, b⟩, hj⟩ := e₂₂₅.surjective v
    refine ⟨j, ?_⟩
    cases b
    · exact Or.inl (by simpa [hj, v] using he₂₂₅ (j, false))
    · exact Or.inr (by simpa [hj, v] using he₂₂₅ (j, true))

end DivPairsPackage

end

theorem OMA.solution : type_of% @OMA.S_oeis_a397656.main :=
  DivPairsPackage.a397656_of_descent (DivPairsDual.descentIsogenies (by decide))
    (DivPairsDual.descentIsogenies (by decide))
