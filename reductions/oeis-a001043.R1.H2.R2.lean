import OMAReductions.R_oeis_a001043_R1

-- Reduction oeis-a001043.R1.H2.R2 of step oeis-a001043.R1.H2
-- Credit: @pRizz

/-! Prefix divergence reduces the odd prime-block case to exact representations near zero. -/

namespace OMA.R_oeis_a001043_R1_H2_R2

open Finset OMA.S_oeis_a001043

private theorem tail_block_odd {m k : ℕ} (hm : Odd m) (hk : 0 < k) :
    Odd (primeBlockSum m k) := by
  unfold primeBlockSum
  rw [Finset.odd_sum_iff_odd_card_odd]
  have he : (range m).filter (fun i => Odd (Nat.nth Nat.Prime (k + i))) = range m := by
    apply filter_true_of_mem
    intro i _
    have hn := Nat.add_two_le_nth_prime (k + i)
    exact (Nat.prime_nth_prime (k + i)).odd_of_ne_two (by omega)
  simpa [he] using hm

private theorem block_strictMono {m : ℕ} (hm : 0 < m) : StrictMono (primeBlockSum m) := by
  let hmono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  intro a b hab
  unfold primeBlockSum
  apply sum_lt_sum
  · intro i _
    exact hmono.monotone (Nat.add_le_add_right hab.le i)
  · exact ⟨0, mem_range.mpr hm, hmono (Nat.add_lt_add_right hab 0)⟩

private theorem first_prime_lower (m k : ℕ) : m * Nat.nth Nat.Prime k ≤ primeBlockSum m k := by
  calc
    _ = ∑ _i ∈ range m, Nat.nth Nat.Prime k := by simp
    _ ≤ _ := sum_le_sum (fun i _ =>
      (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (Nat.le_add_right k i))

private theorem nth_prime_reciprocal_not_summable :
    ¬ Summable (fun n : ℕ => (1 : ℝ) / Nat.nth Nat.Prime n) := by
  let f : ℕ → Nat.Primes := fun n => ⟨Nat.nth Nat.Prime n, Nat.prime_nth_prime n⟩
  let e : ℕ ≃ Nat.Primes := Equiv.ofBijective f ⟨?_, ?_⟩
  · intro h
    apply Nat.Primes.not_summable_one_div
    exact e.summable_iff.mp h
  · intro a b hab
    exact Nat.nth_injective Nat.infinite_setOfPred_prime (congrArg Subtype.val hab)
  · intro p
    obtain ⟨n, hn⟩ := Nat.subset_range_nth p.property
    exact ⟨n, Subtype.ext hn⟩

private theorem block_pos {m : ℕ} (hm : 0 < m) (k : ℕ) :
    0 < primeBlockSum m k :=
  (Nat.mul_pos hm (Nat.prime_nth_prime k).pos).trans_le (first_prime_lower m k)

theorem block_tail_not_summable {m : ℕ} (hm : 0 < m) (K : ℕ) :
    ¬ Summable (fun n : ℕ => (1 : ℝ) / primeBlockSum m (n + K)) := by
  intro h
  apply nth_prime_reciprocal_not_summable
  apply (summable_nat_add_iff (K + (m - 1))).mp
  apply (h.mul_left (m : ℝ)).of_norm_bounded
  intro n
  have hmax : primeBlockSum m (n + K) ≤ m * Nat.nth Nat.Prime (n + (K + (m - 1))) := by
    calc
      _ ≤ ∑ _i ∈ range m, Nat.nth Nat.Prime (n + (K + (m - 1))) := by
        apply sum_le_sum
        intro i hi
        exact (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone
          (by have h := mem_range.mp hi; omega)
      _ = _ := by simp
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hp : (0 : ℝ) < (Nat.nth Nat.Prime (n + (K + (m - 1))) : ℝ) := by
    exact_mod_cast (Nat.prime_nth_prime _).pos
  have hb : (0 : ℝ) < primeBlockSum m (n + K) := by
    exact_mod_cast block_pos hm (n + K)
  rw [mul_one_div, div_le_div_iff₀ hp hb, one_mul]
  exact_mod_cast hmax

private theorem odd_of_dvd_of_odd {a b : ℕ} (h : a ∣ b) (hb : Odd b) : Odd a := by
  rw [← Nat.not_even_iff_odd]
  intro ha
  exact (Nat.not_even_iff_odd.mpr hb) (even_iff_two_dvd.mpr ((even_iff_two_dvd.mp ha).trans h))

private theorem prefix_den_odd {m K : ℕ} (hm : Odd m) (hK : 0 < K) (N : ℕ) :
    Odd ((∑ k ∈ range N, (1 : ℚ) / primeBlockSum m (k + K)) : ℚ).den := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ]
    apply odd_of_dvd_of_odd (Rat.add_den_dvd _ _)
    have hv : Odd (((1 : ℚ) / primeBlockSum m (N + K)) : ℚ).den := by
      rw [one_div, Rat.inv_natCast_den_of_pos (block_pos hm.pos _)]
      exact tail_block_odd hm (by omega)
    exact ih.mul hv

theorem expansion_from_small_targets {m : ℕ} (hm : Odd m) {ε : ℚ} (he : 0 < ε)
    (small : ∀ r : ℚ, 0 < r → r ≤ ε → Odd r.den → HasPrimeBlockExpansion m r)
    {q : ℚ} (hq : 0 < q) (hqden : Odd q.den) : HasPrimeBlockExpansion m q := by
  classical
  obtain ⟨K, hKbig⟩ := exists_nat_gt ε⁻¹
  have hK : 0 < K := by
    by_contra! hn
    have heinv : 0 < ε⁻¹ := inv_pos.mpr he
    have hk0 : K = 0 := by omega
    simp [hk0, not_lt_of_ge heinv.le] at hKbig
  let w : ℕ → ℚ := fun j => 1 / primeBlockSum m (j + K)
  have hw (j : ℕ) : 0 < w j := one_div_pos.mpr (by exact_mod_cast block_pos hm.pos (j + K))
  have hwanti : Antitone w := by
    intro a b hab
    apply one_div_le_one_div_of_le (by exact_mod_cast block_pos hm.pos (a + K))
    exact_mod_cast (block_strictMono hm.pos).monotone (Nat.add_le_add_right hab K)
  have hwsmall (j : ℕ) : w j ≤ ε := by
    change (1 : ℚ) / (primeBlockSum m (j + K) : ℚ) ≤ ε
    rw [one_div]
    apply (inv_le_iff_one_le_mul₀
      (show (0 : ℚ) < (primeBlockSum m (j + K) : ℚ) by exact_mod_cast block_pos hm.pos (j + K))).mpr
    rw [mul_comm, ← div_le_iff₀ he]
    rw [one_div]
    apply hKbig.le.trans
    exact_mod_cast (show K ≤ primeBlockSum m (j + K) from by
      have hbase := Nat.add_two_le_nth_prime (j + K)
      have hp := first_prime_lower m (j + K)
      have hm1 : 1 ≤ m := hm.pos
      exact le_trans (by omega : K ≤ Nat.nth Nat.Prime (j + K))
        (le_trans (by simpa using Nat.mul_le_mul_right (Nat.nth Nat.Prime (j + K)) hm1) hp))
  let s : ℕ → ℚ := fun n => ∑ j ∈ range n, w j
  have crossing : ∃ n, q < s n := by
    by_contra! hbounded
    apply block_tail_not_summable hm.pos K
    apply summable_of_sum_range_le (c := (q : ℝ)) (by intro; positivity)
    intro n
    have hbound : (∑ j ∈ range n, (1 : ℚ) / primeBlockSum m (j + K)) ≤ q := hbounded n
    have hreal : ((∑ j ∈ range n, (1 : ℚ) / primeBlockSum m (j + K) : ℚ) : ℝ) ≤ (q : ℝ) :=
      Rat.cast_mono hbound
    push_cast at hreal
    exact hreal
  let n := Nat.find crossing
  have hn : q < s n := Nat.find_spec crossing
  have hn0 : n ≠ 0 := by
    intro he0
    rw [he0] at hn
    simp [s, not_lt_of_ge hq.le] at hn
  let k := n - 1
  have hkn : k + 1 = n := Nat.sub_add_cancel (by omega)
  have hpre : s k ≤ q := by
    by_contra! bad
    have hmin := Nat.find_min' crossing bad
    change n ≤ k at hmin
    omega
  let r := q - s k
  have hr0 : 0 ≤ r := sub_nonneg.mpr hpre
  have hrl : r < w k := by
    rw [← hkn] at hn
    change q < ∑ j ∈ range (k + 1), w j at hn
    rw [sum_range_succ] at hn
    change q < s k + w k at hn
    exact sub_lt_iff_lt_add'.mpr hn
  let P := (range k).image (fun j => primeBlockSum m (j + K))
  have hP (a : ℕ) (ha : a ∈ P) : 0 < a ∧ ∃ j : ℕ, a = primeBlockSum m j := by
    obtain ⟨j, _, h⟩ := mem_image.mp ha
    exact ⟨h ▸ block_pos hm.pos (j + K), j + K, h.symm⟩
  have hPs : (∑ a ∈ P, (1 : ℚ) / a) = s k := by
    unfold P
    rw [sum_image]
    intro a _ b _ heq
    have heab := (block_strictMono hm.pos).injective heq
    omega
  by_cases hr : r = 0
  · exact ⟨P, hP, hPs.trans (sub_eq_zero.mp hr).symm⟩
  have hrpos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr)
  have hro : Odd r.den := by
    exact odd_of_dvd_of_odd (Rat.sub_den_dvd q (s k)) (hqden.mul (prefix_den_odd hm hK k))
  obtain ⟨R, hR, hRs⟩ := small r hrpos (hrl.le.trans (hwsmall k)) hro
  have dis : Disjoint P R := by
    apply disjoint_left.mpr
    intro a ha har
    obtain ⟨j, hj, rfl⟩ := mem_image.mp ha
    have hja : w k ≤ w j := hwanti (mem_range.mp hj).le
    have hval : w j ≤ r := by
      rw [← hRs]
      apply Finset.single_le_sum (f := fun t : ℕ => (1 : ℚ) / t)
      · intro t _
        positivity
      · exact har
    exact (not_lt_of_ge (hja.trans hval)) hrl
  refine ⟨P ∪ R, ?_, ?_⟩
  · intro n hn
    exact (mem_union.mp hn).elim (hP n) (hR n)
  · rw [sum_union dis, hPs, hRs]
    dsimp [r]
    ring

/-- The three-prime case restricted to rationals at most one. -/
def H1 : Prop :=
  ∀ q : ℚ, 0 < q → q ≤ 1 → Odd q.den → HasPrimeBlockExpansion 3 q

/-- The longer odd blocks, still restricted to rationals at most one. -/
def H2 : Prop :=
  ∀ m : ℕ, 3 < m → Odd m → ∀ q : ℚ, 0 < q → q ≤ 1 → Odd q.den →
    HasPrimeBlockExpansion m q

theorem main : H1 → H2 → OMA.R_oeis_a001043_R1.H2 := by
  intro h3 hlong m hm hodd c d hc hd hden
  have three_le : 3 ≤ m := by
    obtain ⟨k, hk⟩ := hodd
    omega
  have hsmall : ∀ q : ℚ, 0 < q → q ≤ 1 → Odd q.den → HasPrimeBlockExpansion m q := by
    obtain rfl | hl := eq_or_lt_of_le three_le
    · exact h3
    · exact hlong m hl hodd
  have odd_den : Odd (((c : ℚ) / d) : ℚ).den := by
    apply odd_of_dvd_of_odd _ hden
    have h := Rat.den_dvd (c : ℤ) (d : ℤ)
    exact Int.natCast_dvd_natCast.mp (by simpa [Rat.divInt_eq_div] using h)
  exact expansion_from_small_targets hodd zero_lt_one hsmall (by positivity) odd_den

end OMA.R_oeis_a001043_R1_H2_R2
