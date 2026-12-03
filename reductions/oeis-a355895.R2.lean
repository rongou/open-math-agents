import OMAStatements.S_oeis_a355895

-- Credit: @Air-crypto

/-!
# OEIS A355895: late primes do not win at a release of 2

When the next unused prime is x, every preceding term is less than x.
Charging composites to their least prime divisor bounds their number by
sqrt(x) times a logarithm, since every repeated prime has doubling gaps.
Chebyshev's bound produces enough early large primes for an eligible,
unused even term below x. The conjecture therefore reduces to a finite
prefix and a structured odd-composite obstruction at late dyadic releases.
-/

namespace TwoUpCounting
open Finset

/-- A set of positive indices with strictly more than doubling gaps has logarithmic size. -/
private theorem card_le_log_of_spacing (s : Finset ℕ) (n : ℕ)
    (hs : s ⊆ Icc 1 n) (hgap : ∀ i ∈ s, ∀ j ∈ s, i < j → 2 * i < j) :
    s.card ≤ Nat.log 2 n + 1 := by
  induction n using Nat.strong_induction_on generalizing s with
  | h n ih =>
    by_cases hn : 2 ≤ n
    · let small := s.filter fun i => i ≤ n / 2
      let large := s.filter fun i => ¬i ≤ n / 2
      have hsmall : small ⊆ Icc 1 (n / 2) := by
        intro i hi
        exact mem_Icc.mpr ⟨(mem_Icc.mp (hs (mem_filter.mp hi).1)).1, (mem_filter.mp hi).2⟩
      have hb := ih (n / 2) (by omega) small hsmall (fun i hi j hj hij =>
        hgap i (mem_filter.mp hi).1 j (mem_filter.mp hj).1 hij)
      have hl : large.card ≤ 1 := by
        rw [card_le_one]
        intro i hi j hj
        have hi' := mem_filter.mp hi
        have hj' := mem_filter.mp hj
        have hni := (mem_Icc.mp (hs hi'.1)).2
        have hnj := (mem_Icc.mp (hs hj'.1)).2
        rcases lt_trichotomy i j with hij | hij | hji
        · have := hgap i hi'.1 j hj'.1 hij
          omega
        · exact hij
        · have := hgap j hj'.1 i hi'.1 hji
          omega
      have hadd : small.card + large.card = s.card :=
        card_filter_add_card_filter_not (s := s) (fun i => i ≤ n / 2)
      rw [Nat.log_of_one_lt_of_le (by decide : 1 < 2) hn]
      omega
    · have ho : s.card ≤ 1 := by
        rw [card_le_one]
        intro i hi j hj
        have hi' := mem_Icc.mp (hs hi)
        have hj' := mem_Icc.mp (hs hj)
        omega
      omega

/-- Composite terms can each be charged to a prime not exceeding the square root of the bound. -/
private theorem card_composites_le (a : ℕ → ℕ) (n x : ℕ)
    (hbound : ∀ i ∈ Icc 1 n, a i ≤ x)
    (hgap : ∀ p : ℕ, p.Prime → ∀ i j : ℕ, 0 < i → i < j →
      p ∣ a i → p ∣ a j → 2 * i < j) :
    ((Icc 1 n).filter fun i => 1 < a i ∧ ¬(a i).Prime).card ≤
      x.sqrt * (Nat.log 2 n + 1) := by
  let C := (Icc 1 n).filter fun i => 1 < a i ∧ ¬(a i).Prime
  let f := fun i => (a i).minFac
  have hmaps : ∀ i ∈ C, f i ∈ Icc 1 x.sqrt := by
    intro i hi
    have hs := mem_filter.mp hi
    exact mem_Icc.mpr ⟨Nat.minFac_pos _, Nat.le_sqrt'.mpr
      ((Nat.minFac_sq_le_self (by omega) hs.2.2).trans (hbound i hs.1))⟩
  rw [show _ = C.card from rfl, card_eq_sum_card_fiberwise hmaps]
  calc
    (∑ p ∈ Icc 1 x.sqrt, (C.filter fun i => f i = p).card) ≤
        ∑ _p ∈ Icc 1 x.sqrt, (Nat.log 2 n + 1) := by
      refine sum_le_sum fun p _ => card_le_log_of_spacing _ n ?_ ?_
      · intro i hi
        exact (mem_filter.mp (mem_filter.mp hi).1).1
      · intro i hi j hj hij
        obtain ⟨hiC, hip⟩ := mem_filter.mp hi
        obtain ⟨hjC, hjp⟩ := mem_filter.mp hj
        have hia := (mem_filter.mp hiC).2.1
        have hpi : p.Prime := hip ▸ Nat.minFac_prime (by omega : a i ≠ 1)
        have hdi : p ∣ a i := hip ▸ Nat.minFac_dvd _
        have hdj : p ∣ a j := hjp ▸ Nat.minFac_dvd _
        exact hgap p hpi i j (mem_Icc.mp (mem_filter.mp hiC).1).1 hij hdi hdj
    _ = _ := by simp
/-- A sufficiently large pool of early primes supplies an unused eligible even term
below the next unused prime whenever 2 itself is free. -/
private theorem exists_even_competitor (a : ℕ → ℕ) (n x : ℕ)
    (hx : 4 ≤ x)
    (hpos : ∀ i ∈ Icc 1 (n - 1), 0 < a i)
    (hinj : Set.InjOn a (↑(Icc 1 (n - 1)) : Set ℕ))
    (hbound : ∀ i ∈ Icc 1 (n - 1), a i ≤ x)
    (hgap : ∀ p : ℕ, p.Prime → ∀ i j : ℕ, 0 < i → i < j →
      p ∣ a i → p ∣ a j → 2 * i < j)
    (hfree : ∀ i ∈ Icc 1 (n - 1), n ≤ 2 * i → ¬2 ∣ a i)
    (hcard : x.sqrt * (Nat.log 2 (n - 1) + 1) <
      (((Icc 1 ((n - 1) / 2)).image a).filter
        fun p => p.Prime ∧ x.sqrt < p ∧ 2 * p < x).card) :
    ∃ m : ℕ, 0 < m ∧ m < x ∧ Even m ∧ Squarefree m ∧
      (∀ i ∈ Icc 1 (n - 1), a i ≠ m) ∧
      (∀ i ∈ Icc 1 (n - 1), n ≤ 2 * i → m.Coprime (a i)) := by
  classical
  let C := (Icc 1 (n - 1)).filter fun i => 1 < a i ∧ ¬(a i).Prime
  let P := ((Icc 1 ((n - 1) / 2)).image a).filter
    fun p => p.Prime ∧ x.sqrt < p ∧ 2 * p < x
  let blocked (i : ℕ) := P.filter fun p => p ∣ a i
  have hblocked (i : ℕ) (hi : i ∈ C) : (blocked i).card ≤ 1 := by
    rw [card_le_one]
    intro q hq r hr
    by_contra hne
    obtain ⟨hqP, hqd⟩ := mem_filter.mp hq
    obtain ⟨hrP, hrd⟩ := mem_filter.mp hr
    obtain ⟨_, hqp, hql, _⟩ := mem_filter.mp hqP
    obtain ⟨_, hrp, hrl, _⟩ := mem_filter.mp hrP
    have hle := Nat.le_of_dvd (hpos _ (mem_filter.mp hi).1)
      (((Nat.coprime_primes hqp hrp).mpr hne).mul_dvd_of_dvd_of_dvd hqd hrd)
    have hqr : x.sqrt + 1 ≤ q := by omega
    have hrr : x.sqrt + 1 ≤ r := by omega
    have hh := Nat.mul_le_mul hqr hrr
    have hs : x < (x.sqrt + 1) * (x.sqrt + 1) := by
      simpa only [Nat.succ_eq_add_one] using Nat.lt_succ_sqrt x
    have hb := hbound _ (mem_filter.mp hi).1
    exact (not_lt_of_ge (hle.trans hb)) (hs.trans_le hh)
  have hsmall : (C.biUnion blocked).card ≤ C.card := by
    calc
      _ ≤ ∑ i ∈ C, (blocked i).card := card_biUnion_le
      _ ≤ ∑ _i ∈ C, 1 := sum_le_sum hblocked
      _ = _ := by simp
  have hnot : ¬ P ⊆ C.biUnion blocked := by
    intro h
    have hp := (card_le_card h).trans (hsmall.trans (card_composites_le a (n - 1) x hbound hgap))
    exact (Nat.not_lt_of_ge hp) hcard
  obtain ⟨q, hq, hqfree⟩ := not_subset.mp hnot
  obtain ⟨hqi, hqp, hql, hqu⟩ := mem_filter.mp hq
  obtain ⟨k, hk, hka⟩ := mem_image.mp hqi
  have hk0 := (mem_Icc.mp hk).1
  have hk1 := (mem_Icc.mp hk).2
  have hk' : k ∈ Icc 1 (n - 1) := mem_Icc.mpr ⟨hk0, by omega⟩
  have hq2 : 2 < q := lt_of_le_of_lt (Nat.le_sqrt.mpr (by omega : 2 * 2 ≤ x)) hql
  have hqc (i : ℕ) (hi : i ∈ C) : ¬q ∣ a i := by
    intro hd
    exact hqfree (mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨hq, hd⟩⟩)
  have hmul : ¬ (2 * q).Prime := by
    intro h
    have h2 := (h.dvd_iff_eq (by decide : 2 ≠ 1)).mp (dvd_mul_right 2 q)
    omega
  refine ⟨2 * q, by omega, hqu, ⟨q, by omega⟩,
    (Nat.squarefree_mul ((Nat.coprime_primes Nat.prime_two hqp).mpr (by omega))).mpr
      ⟨Nat.prime_two.squarefree, hqp.squarefree⟩, ?_, ?_⟩
  · intro i hi heq
    have hi' : i ∈ C := mem_filter.mpr ⟨hi, by rw [heq]; exact ⟨by omega, hmul⟩⟩
    exact hqc i hi' (heq ▸ dvd_mul_left q 2)
  · intro i hi hib
    apply Nat.Coprime.mul_left
    · exact Nat.prime_two.coprime_iff_not_dvd.mpr (hfree i hi hib)
    · apply hqp.coprime_iff_not_dvd.mpr
      intro hdi
      by_cases hai : (a i).Prime
      · have heq := (hai.dvd_iff_eq hqp.ne_one).mp hdi
        have he := hinj hi hk' (heq.trans hka.symm)
        omega
      · have ha : 1 < a i := lt_of_lt_of_le (by omega) (Nat.le_of_dvd (hpos i hi) hdi)
        exact hqc i (mem_filter.mpr ⟨hi, ha, hai⟩) hdi

/-- Numerical sufficient condition to rule out the next unused prime at a release of 2. -/
private theorem exists_even_competitor_from_prime_count (a : ℕ → ℕ) (n x : ℕ)
    (hx : 4 ≤ x) (hnx : n ≤ x)
    (hpos : ∀ i ∈ Icc 1 (n - 1), 0 < a i)
    (hinj : Set.InjOn a (↑(Icc 1 (n - 1)) : Set ℕ))
    (hbound : ∀ i ∈ Icc 1 (n - 1), a i ≤ x)
    (hgap : ∀ p : ℕ, p.Prime → ∀ i j : ℕ, 0 < i → i < j →
      p ∣ a i → p ∣ a j → 2 * i < j)
    (hsmall : ∀ i ∈ Icc 1 (n - 1), ∀ p : ℕ, p.Prime → p ≤ a i →
      ∃ j ∈ Icc 1 i, a j = p)
    (hfree : ∀ i ∈ Icc 1 (n - 1), n ≤ 2 * i → ¬2 ∣ a i)
    (hcard : x.sqrt + x.sqrt * (Nat.log 2 (n - 1) + 1) <
      Nat.primeCounting ((n - 1) / 2)) :
    ∃ m : ℕ, 0 < m ∧ m < x ∧ Even m ∧ Squarefree m ∧
      (∀ i ∈ Icc 1 (n - 1), a i ≠ m) ∧
      (∀ i ∈ Icc 1 (n - 1), n ≤ 2 * i → m.Coprime (a i)) := by
  apply exists_even_competitor a n x hx hpos hinj hbound hgap hfree
  let t := (n - 1) / 2
  let P := ((Icc 1 t).image a).filter fun p => p.Prime ∧ x.sqrt < p ∧ 2 * p < x
  have htmp : Icc 1 t ⊆ Icc 1 (n - 1) := by
    intro i hi
    obtain ⟨hi0, hi1⟩ := mem_Icc.mp hi
    exact mem_Icc.mpr ⟨hi0, by dsimp [t] at hi1; omega⟩
  have hearly (p : ℕ) (hp : p.Prime) (hpt : p ≤ t) : p ∈ (Icc 1 t).image a := by
    by_contra habs
    have hle : ∀ i ∈ Icc 1 t, a i < p := by
      intro i hi
      by_contra h
      obtain ⟨j, hj, hja⟩ := hsmall i (htmp hi) p hp (by omega)
      have hj' := mem_Icc.mp hj
      exact habs (mem_image.mpr ⟨j, mem_Icc.mpr ⟨hj'.1,
        hj'.2.trans (mem_Icc.mp hi).2⟩, hja⟩)
    have hc := card_le_card_of_injOn a
      (s := Icc 1 t) (t := Icc 1 (p - 1))
      (fun i hi => mem_Icc.mpr ⟨hpos i (htmp hi), by have := hle i hi; omega⟩)
      (fun _ hi _ hj heq => hinj (htmp hi) (htmp hj) heq)
    simp at hc
    have := hp.two_le
    omega
  let small := t.primesLE.filter fun p => p ≤ x.sqrt
  let large := t.primesLE.filter fun p => ¬p ≤ x.sqrt
  have hpart : small.card + large.card = Nat.primeCounting t := by
    rw [← Nat.primesLE_card_eq_primeCounting]
    exact card_filter_add_card_filter_not (fun p => p ≤ x.sqrt)
  have hsmallCard : small.card ≤ x.sqrt := by
    calc
      _ ≤ (Icc 1 x.sqrt).card := by
        apply card_le_card
        intro p hp
        have hh := mem_filter.mp hp
        exact mem_Icc.mpr ⟨(Nat.mem_primesLE.mp hh.1).2.one_le, hh.2⟩
      _ = _ := by simp
  have hlargeCard : large.card ≤ P.card := by
    apply card_le_card
    intro p hp
    have hh := mem_filter.mp hp
    have ha := Nat.mem_primesLE.mp hh.1
    have he := hearly p ha.2 ha.1
    have hp' := ha.1
    have hp0 := ha.2.pos
    exact mem_filter.mpr ⟨he, ha.2, by omega, by dsimp [t] at hp'; omega⟩
  change _ < P.card
  change _ < Nat.primeCounting t at hcard
  omega

end TwoUpCounting


open Filter
open scoped Topology Nat.Prime

namespace TwoUpCounting

private theorem prime_count_power_lower :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (7 / 8 : ℝ) ≤ (π n : ℝ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 := (isLittleO_log_rpow_atTop (by norm_num : 0 < (1 / 8 : ℝ))).bound
    (show 0 < Real.log 2 / 4 by positivity)
  have h2 := Real.isLittleO_log_id_atTop.bound (show 0 < Real.log 2 / 4 by positivity)
  have ht : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have ht2 : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ ht
  filter_upwards [ht.eventually h1, ht2.eventually h2, eventually_ge_atTop 2]
    with n h1n h2n hn
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 ≤ (n : ℝ) := by positivity
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have hlog' : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by linarith)
  rw [Real.norm_of_nonneg hlog.le, Real.norm_of_nonneg (Real.rpow_nonneg hn0 _)] at h1n
  simp only [id_eq] at h2n
  rw [Real.norm_of_nonneg hlog', Real.norm_of_nonneg (by positivity : 0 ≤ (n : ℝ) + 1)] at h2n
  have hm := mul_le_mul_of_nonneg_left h1n (Real.rpow_nonneg hn0 (7 / 8 : ℝ))
  rw [← mul_assoc, mul_comm ((n : ℝ) ^ (7 / 8 : ℝ)) (Real.log 2 / 4),
    mul_assoc, ← Real.rpow_add (by positivity : 0 < (n : ℝ))] at hm
  norm_num at hm
  have hCheb := Chebyshev.pi_ge n
  apply le_trans _ hCheb
  apply (le_div_iff₀ hlog).2
  nlinarith

private theorem log_count_technical :
    ∀ᶠ x : ℕ in atTop, (Nat.log 2 x : ℝ) + 2 ≤ (x : ℝ) ^ (1 / 8 : ℝ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 := (isLittleO_log_rpow_atTop (by norm_num : 0 < (1 / 8 : ℝ))).bound
    (show 0 < Real.log 2 / 2 by positivity)
  have hp := (tendsto_rpow_atTop (by norm_num : 0 < (1 / 8 : ℝ))).eventually_ge_atTop 4
  have ht : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually h1, ht.eventually hp, eventually_ge_atTop 2] with n h1n hpn hn
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  rw [Real.norm_of_nonneg hlog.le,
    Real.norm_of_nonneg (Real.rpow_nonneg (by positivity : 0 ≤ (n : ℝ)) _)] at h1n
  have hnlog := Real.natLog_le_logb n 2
  rw [Real.logb] at hnlog
  have htlog := (le_div_iff₀ hlog2).mp hnlog
  apply (le_of_mul_le_mul_right (a := Real.log 2) ?_ hlog2)
  nlinarith

/-- The numerical condition for the existence of an even competitor eventually follows
from the elementary Chebyshev lower bound for the prime counting function. -/
private theorem eventual_prime_count_condition :
    ∃ N : ℕ, ∀ n x : ℕ, N ≤ n → n ≤ x → π' x ≤ n - 1 →
      x.sqrt + x.sqrt * (Nat.log 2 (n - 1) + 1) < π ((n - 1) / 2) := by
  obtain ⟨A, hA⟩ := eventually_atTop.1 prime_count_power_lower
  obtain ⟨B, hB⟩ := eventually_atTop.1 log_count_technical
  have hpow := (tendsto_rpow_atTop (by norm_num : 0 < (1 / 8 : ℝ))).eventually_ge_atTop 16
  have ht : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  obtain ⟨R, hR⟩ := eventually_atTop.1 (ht.eventually hpow)
  refine ⟨4 * (A + B + R + 4), ?_⟩
  intro n x hn hnx hx
  have hx0 : 0 ≤ (x : ℝ) := by positivity
  have hx2 : (2 : ℝ) ≤ x := by exact_mod_cast (show 2 ≤ x by omega)
  have hx1 : (1 : ℝ) < x := by linarith
  let t := (n - 1) / 2
  have htA : A ≤ t := by dsimp [t]; omega
  have hπx := hA (x - 1) (by omega)
  rw [Nat.primeCounting_sub_one] at hπx
  have hπx' : ((x - 1 : ℕ) : ℝ) ^ (7 / 8 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) :=
    hπx.trans (by exact_mod_cast hx)
  have hcut : (x : ℝ) / 2 ≤ ((x - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ x)]
    push_cast
    linarith
  have hhalf : (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) ^ (7 / 8 : ℝ) := by
    nth_rw 1 [← Real.rpow_one (1 / 2 : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
  have hhalf' : (x : ℝ) ^ (7 / 8 : ℝ) * (1 / 2 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by
    calc
      _ ≤ (x : ℝ) ^ (7 / 8 : ℝ) * (1 / 2 : ℝ) ^ (7 / 8 : ℝ) :=
        mul_le_mul_of_nonneg_left hhalf (Real.rpow_nonneg hx0 _)
      _ = ((x : ℝ) / 2) ^ (7 / 8 : ℝ) := by
        rw [← Real.mul_rpow hx0 (show 0 ≤ (1 / 2 : ℝ) by norm_num)]
        congr 1
        ring
      _ ≤ _ := (Real.rpow_le_rpow (by positivity) hcut (by norm_num)).trans hπx'
  have hgrow : 16 ≤ (x : ℝ) ^ (1 / 8 : ℝ) := hR x (by omega)
  have hprod := mul_le_mul_of_nonneg_left hgrow (Real.rpow_nonneg hx0 (3 / 4 : ℝ))
  rw [← Real.rpow_add (by linarith : 0 < (x : ℝ))] at hprod
  norm_num at hprod
  have hfloor : ((n - 1 : ℕ) : ℝ) ≤ 2 * (t : ℝ) + 1 := by
    exact_mod_cast (show n - 1 ≤ 2 * t + 1 by dsimp [t]; omega)
  have htR : (x : ℝ) ^ (3 / 4 : ℝ) ≤ (t : ℝ) := by
    have hbase : (1 : ℝ) ≤ (x : ℝ) ^ (3 / 4 : ℝ) :=
      Real.one_le_rpow (by linarith) (by norm_num)
    linarith
  have hπt := hA t htA
  have hlo := (Real.rpow_le_rpow (Real.rpow_nonneg hx0 (3 / 4 : ℝ)) htR
    (by norm_num : 0 ≤ (7/8 : ℝ))).trans hπt
  rw [← Real.rpow_mul hx0] at hlo
  norm_num at hlo
  have hsqrt : (x.sqrt : ℝ) ≤ (x : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.le_sqrt_of_sq_le (by exact_mod_cast Nat.sqrt_le' x)
  have hl : (Nat.log 2 (n - 1) : ℝ) + 2 ≤ (x : ℝ) ^ (1 / 8 : ℝ) := by
    apply le_trans _ (hB x (by omega))
    gcongr
    omega
  have hmul := mul_le_mul hsqrt hl (by positivity : 0 ≤ (Nat.log 2 (n - 1) : ℝ) + 2)
    (Real.rpow_nonneg hx0 _)
  rw [← Real.rpow_add (by linarith : 0 < (x : ℝ))] at hmul
  norm_num at hmul
  have hlt : (x : ℝ) ^ (5 / 8 : ℝ) < (x : ℝ) ^ (21 / 32 : ℝ) :=
    Real.rpow_lt_rpow_of_exponent_lt hx1 (by norm_num)
  have hfinal := (hmul.trans_lt hlt).trans_le hlo
  exact_mod_cast (show (x.sqrt : ℝ) + x.sqrt * ((Nat.log 2 (n - 1) : ℝ) + 1) < (π t : ℝ) by
    nlinarith)

end TwoUpCounting
namespace TwoUpCounting
open OMA.S_oeis_a355895
open Finset

private theorem a_first : a 1 = 1 := by rfl

private theorem a_next (k : ℕ) : a (k + 2) = next (terms k) := by
  simp [a, terms]

private theorem terms_length (k : ℕ) : (terms k).length = k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [terms, ih]

private theorem mem_terms_take (k r m : ℕ) :
    m ∈ (terms k).take r ↔ ∃ i, 0 < i ∧ i ≤ k + 1 ∧ k + 1 < i + r ∧ a i = m := by
  induction k generalizing r with
  | zero =>
    cases r with
    | zero => simp [terms]; omega
    | succ r =>
      simp only [terms, List.take_succ_cons, List.take_nil, List.mem_singleton]
      constructor
      · intro hm
        exact ⟨1, by omega, by omega, by simpa [a_first] using hm.symm⟩
      · rintro ⟨i, hi, hik, _, heq⟩
        obtain rfl : i = 1 := by omega
        simpa [a_first] using heq.symm
  | succ k ih =>
    cases r with
    | zero => simp; omega
    | succ r =>
      simp only [terms, List.take_succ_cons, List.mem_cons, ih]
      constructor
      · rintro (h | ⟨i, hi, hik, hib, heq⟩)
        · exact ⟨k + 2, by omega, by omega, by omega, (a_next k).trans h.symm⟩
        · exact ⟨i, hi, by omega, by omega, heq⟩
      · rintro ⟨i, hi, hik, hib, heq⟩
        by_cases h : i = k + 2
        · left
          simpa [h, a_next] using heq.symm
        · right
          exact ⟨i, hi, by omega, by omega, heq⟩

private theorem mem_terms_all (k m : ℕ) :
    m ∈ terms k ↔ ∃ i, 0 < i ∧ i ≤ k + 1 ∧ a i = m := by
  rw [← List.take_length (l := terms k), terms_length, mem_terms_take]
  constructor
  · rintro ⟨i, hi, hik, _, hi'⟩
    exact ⟨i, hi, hik, hi'⟩
  · rintro ⟨i, hi, hik, hi'⟩
    exact ⟨i, hi, hik, by omega, hi'⟩

private def Admiss (n m : ℕ) : Prop :=
  0 < m ∧ Squarefree m ∧ (∀ i, 0 < i → i < n → a i ≠ m) ∧
    ∀ i, 0 < i → i < n → n ≤ 2*i → m.Coprime (a i)

private theorem a_least (n : ℕ) (hn : 0 < n) : IsLeast {m | Admiss n m} (a n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn1 : n = 1
    · subst n
      refine ⟨?_, fun m hm => hm.1⟩
      change Admiss 1 (a 1)
      simp [a_first, Admiss]
      intro i hi hi'
      omega
    · obtain ⟨k, rfl⟩ : ∃ k, n = k+2 := ⟨n-2, by omega⟩
      let S := {m : ℕ | 0 < m ∧ Squarefree m ∧ m ∉ terms k ∧
        ∀ t ∈ (terms k).take (((terms k).length + 1) / 2), Nat.Coprime m t}
      have hS : S = {m | Admiss (k+2) m} := by
        ext m
        change (_ ∧ _ ∧ _ ∧ _) ↔ Admiss _ _
        rw [Admiss]
        refine and_congr_right fun _ => and_congr_right fun _ => and_congr ?_ ?_
        · rw [mem_terms_all]
          push Not
          grind
        · rw [terms_length]
          constructor
          · intro ht i hi hik hib
            apply ht
            exact (mem_terms_take _ _ _).mpr ⟨i, hi, by omega, by omega, rfl⟩
          · intro ht t hmem
            obtain ⟨i, hi, hik, hib, heq⟩ := (mem_terms_take _ _ _).mp hmem
            exact heq ▸ ht i hi (by omega) (by omega)
      have hnon : S.Nonempty := by
        obtain ⟨p, hpgt, hp⟩ := Nat.exists_infinite_primes ((terms k).sum + 1)
        have hlt (m : ℕ) (hm : m ∈ terms k) : m < p :=
          lt_of_lt_of_le (lt_of_le_of_lt (List.le_sum_of_mem hm) (Nat.lt_succ_self _)) hpgt
        refine ⟨p, hp.pos, hp.squarefree, fun hm => (hlt p hm).false, ?_⟩
        intro m hm
        have hm' : m ∈ terms k := List.mem_of_mem_take hm
        obtain ⟨i, hi, hik, heq⟩ := (mem_terms_all _ _).mp hm'
        have hm0 : 0 < m := heq ▸ (ih i (by omega) hi).1.1
        exact hp.coprime_iff_not_dvd.mpr fun hd => (hlt m hm').not_ge (Nat.le_of_dvd hm0 hd)
      rw [a_next]
      change IsLeast _ (sInf S)
      rw [← hS]
      exact ⟨Nat.sInf_mem hnon, fun _ hm => Nat.sInf_le hm⟩

private theorem past_inj (n : ℕ) : Set.InjOn a (↑(Icc 1 n) : Set ℕ) := by
  intro i hi j hj he
  have hi' := mem_Icc.mp (mem_coe.mp hi)
  have hj' := mem_Icc.mp (mem_coe.mp hj)
  rcases lt_trichotomy i j with h | h | h
  · exact False.elim ((a_least j (by omega)).1.2.2.1 i (by omega) h he)
  · exact h
  · exact False.elim ((a_least i (by omega)).1.2.2.1 j (by omega) h he.symm)

private theorem occurrence_gap (p : ℕ) (hp : p.Prime) (i j : ℕ)
    (hi : 0 < i) (hij : i < j) (hpi : p ∣ a i) (hpj : p ∣ a j) : 2*i < j := by
  by_contra! hj
  have hco := (a_least j (by omega)).1.2.2.2 i hi hij hj
  exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp, hpj, hpi⟩) hco

private theorem prime_first (p : ℕ) (hp : p.Prime) (i : ℕ) (hi : 0 < i)
    (h : p ∣ a i) : ∃ j ∈ Icc 1 i, a j = p := by
  let good := {j : ℕ | 0 < j ∧ p ∣ a j}
  have hnon : good.Nonempty := ⟨i, hi, h⟩
  let j := sInf good
  obtain ⟨hj0, hjd⟩ : j ∈ good := Nat.sInf_mem hnon
  have hji : j ≤ i := Nat.sInf_le (show i ∈ good from ⟨hi, h⟩)
  have hbefore (k : ℕ) (hk : 0 < k) (hkj : k < j) : ¬p ∣ a k :=
    fun hd => hkj.not_ge (Nat.sInf_le (show k ∈ good from ⟨hk, hd⟩))
  have hcomp : Admiss j p := ⟨hp.pos, hp.squarefree,
    fun k hk hkj heq => hbefore k hk hkj (heq ▸ dvd_refl p),
    fun k hk hkj _ => hp.coprime_iff_not_dvd.mpr (hbefore k hk hkj)⟩
  have hle : a j ≤ p := (a_least j hj0).2 hcomp
  have hge : p ≤ a j := Nat.le_of_dvd (a_least j hj0).1.1 hjd
  exact ⟨j, mem_Icc.mpr ⟨hj0, hji⟩, le_antisymm hle hge⟩

private theorem small_prime_must_occur (i : ℕ) (hi : 0 < i) (p : ℕ) (hp : p.Prime)
    (hle : p ≤ a i) : ∃ j ∈ Icc 1 i, a j = p := by
  by_contra hno
  have hfree (j : ℕ) (hj0 : 0 < j) (hji : j ≤ i) : ¬p ∣ a j := by
    intro hd
    obtain ⟨k, hk, heq⟩ := prime_first p hp j hj0 hd
    exact hno ⟨k, mem_Icc.mpr ⟨(mem_Icc.mp hk).1, (mem_Icc.mp hk).2.trans hji⟩, heq⟩
  have hpAdm : Admiss i p := ⟨hp.pos, hp.squarefree,
    fun k hk hki heq => hfree k hk hki.le (heq ▸ dvd_refl p),
    fun k hk hki _ => hp.coprime_iff_not_dvd.mpr (hfree k hk hki.le)⟩
  have hle' : a i ≤ p := (a_least i hi).2 hpAdm
  exact hno ⟨i, mem_Icc.mpr ⟨hi, le_rfl⟩, le_antisymm hle' hle⟩

open scoped Nat.Prime

private def CutCondition (N : ℕ) : Prop :=
  ∀ n x : ℕ, N ≤ n → n ≤ x → π' x ≤ n - 1 →
    x.sqrt + x.sqrt * (Nat.log 2 (n - 1) + 1) < π ((n - 1) / 2)

private noncomputable def cut : ℕ := max 8 (Classical.choose eventual_prime_count_condition)

private theorem cut_spec : CutCondition cut := by
  intro n x hn hnx hπ
  exact Classical.choose_spec eventual_prime_count_condition n x
    ((le_max_right _ _).trans hn) hnx hπ

/-- At every sufficiently late release of 2 the greedy sequence cannot choose a prime. -/
private theorem late_no_prime (n : ℕ) (hn : cut ≤ n)
    (hfree : ∀ i, 0 < i → i < n → n ≤ 2*i → ¬2 ∣ a i) : ¬(a n).Prime := by
  have hn8 : 8 ≤ n := (le_max_left _ _).trans hn
  have hleast := a_least n (by omega)
  intro hp
  let x := a n
  have hinj := past_inj (n - 1)
  have hpos (i : ℕ) (hi : i ∈ Icc 1 (n - 1)) : 0 < a i :=
    (a_least i (mem_Icc.mp hi).1).1.1
  have hsmall (i : ℕ) (hi : i ∈ Icc 1 (n - 1)) (p : ℕ) (hp : p.Prime)
      (hle : p ≤ a i) : ∃ j ∈ Icc 1 i, a j = p :=
    small_prime_must_occur i (mem_Icc.mp hi).1 p hp hle
  have hbound (i : ℕ) (hi : i ∈ Icc 1 (n - 1)) : a i < x := by
    by_contra! h
    obtain ⟨j, hj, heq⟩ := hsmall i hi x hp h
    have hji := (mem_Icc.mp hj).2
    have hi' := (mem_Icc.mp hi).2
    exact hleast.1.2.2.1 j (mem_Icc.mp hj).1 (by omega) heq
  have hnx : n ≤ x := by
    have hh := card_le_card_of_injOn a
      (s := Icc 1 (n - 1)) (t := Icc 1 (x - 1))
      (fun i hi => mem_Icc.mpr ⟨hpos i hi, by have := hbound i hi; omega⟩)
      hinj
    simp at hh
    have := hp.pos
    omega
  have hπ : π' x ≤ n - 1 := by
    rw [← Nat.primesBelow_card_eq_primeCounting']
    refine (card_le_card (t := (Icc 1 (n-1)).image a) ?_).trans (card_image_le.trans ?_)
    · intro p hpP
      obtain ⟨hpx,hpp⟩ := Nat.mem_primesBelow.mp hpP
      obtain ⟨j, hj,hja⟩ := small_prime_must_occur n (by omega) p hpp hpx.le
      have hjp := mem_Icc.mp hj
      have hjn : j ≠ n := by
        rintro rfl
        exact hpx.ne hja.symm
      exact mem_image.mpr ⟨j, mem_Icc.mpr ⟨hjp.1, by omega⟩, hja⟩
    · simp
  obtain ⟨m,hm0,hmx,_,hms,hmun,hmc⟩ := exists_even_competitor_from_prime_count a n x
    (by omega) hnx hpos hinj (fun i hi => (hbound i hi).le) occurrence_gap hsmall
    (fun i hi hib => hfree i (mem_Icc.mp hi).1 (by have := (mem_Icc.mp hi).2; omega) hib)
    (cut_spec n x hn hnx hπ)
  have had : Admiss n m := ⟨hm0,hms,
    fun i hi hil => hmun i (mem_Icc.mpr ⟨hi,by omega⟩),
    fun i hi hil hib => hmc i (mem_Icc.mpr ⟨hi,by omega⟩) hib⟩
  exact hmx.not_ge (hleast.2 had)

private theorem past_even_pairs (n : ℕ) (hn : 0 < n)
    (hfree : ∀ i, 0 < i → i < n → n ≤ 2*i → ¬2 ∣ a i)
    (hodd : ¬Even (a n)) (hnp : ¬(a n).Prime) (p : ℕ) (hp : p.Prime)
    (hpd : p ∣ a n) : ∃ j, 0 < j ∧ j < n ∧ a j = 2*p := by
  have hleast := a_least n hn
  have hp2 : p ≠ 2 := fun he => hodd (even_iff_two_dvd.mpr (he ▸ hpd))
  by_contra hx
  push Not at hx
  have had : Admiss n (2*p) := ⟨Nat.mul_pos (by decide) hp.pos,
    (Nat.squarefree_mul ((Nat.coprime_primes Nat.prime_two hp).mpr hp2.symm)).mpr
      ⟨Nat.prime_two.squarefree,hp.squarefree⟩, hx,
    fun i hi hil hib => Nat.Coprime.mul_left
      (Nat.prime_two.coprime_iff_not_dvd.mpr (hfree i hi hil hib))
      ((hleast.1.2.2.2 i hi hil hib).coprime_dvd_left hpd)⟩
  obtain ⟨t,ht⟩ := hpd
  have ht0 : 0 < t := by
    by_contra! hh
    have he : t = 0 := by omega
    have hab := hleast.1.1
    change 0 < a n at hab
    simp [ht, he] at hab
  have htt : 1 < t := by
    by_contra! hh
    obtain rfl : t = 1 := by omega
    exact hnp (by simpa [ht] using hp)
  have hoddT : t ≠ 2 := by
    rintro rfl
    exact hodd ⟨p, by omega⟩
  have hlt : 2*p < a n := by
    rw [ht,mul_comm 2]
    exact Nat.mul_lt_mul_of_pos_left (by omega) hp.pos
  exact hlt.not_ge (hleast.2 had)

end TwoUpCounting

namespace OMA.R_oeis_a355895_R2

open OMA.S_oeis_a355895 TwoUpCounting

/-- The parity law on the finite prefix preceding the cutoff from the prime-count estimate. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n < cut →
    (Even (a n) ↔ n = 2 ∨ ∃ k : ℕ, 3 ≤ k ∧ n = 2 ^ k - 1)

/-- The late odd-composite obstruction at a dyadic release. Every prime factor of
a potential odd winner must already have occurred paired with 2. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → cut ≤ 2 ^ k - 1 →
    let n := 2 ^ k - 1
    (∀ i, 0 < i → i < n → n ≤ 2*i → ¬2 ∣ a i) →
    ¬(a n).Prime →
    (∀ p : ℕ, p.Prime → p ∣ a n → ∃ j, 0 < j ∧ j < n ∧ a j = 2*p) →
    Even (a n)

theorem necessary (h : type_of% @OMA.S_oeis_a355895.main) : H1 ∧ H2 := by
  constructor
  · intro n hn _
    exact h n hn
  · intro k hk _
    dsimp only
    intro _ _ _
    have hi := Nat.pow_le_pow_right (by decide : 0 < 2) hk
    exact (h (2^k-1) (by omega)).mpr (Or.inr ⟨k,hk,rfl⟩)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a355895.main := by
  intro h1 h2
  have hcut : 8 ≤ cut := le_max_left _ _
  have center (k : ℕ) (hk : 3 ≤ k) : Even (a (2^k-1)) := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      let n := 2^k-1
      have hn8 := Nat.pow_le_pow_right (by decide : 0 < 2) hk
      by_cases hn : n < cut
      · exact (h1 n (by dsimp [n]; omega) hn).mpr (Or.inr ⟨k, hk, rfl⟩)
      · have hk4 : 4 ≤ k := by
          by_contra! hh
          obtain rfl : k = 3 := by omega
          exact hn (by norm_num [n]; omega)
        let m := 2^(k-1)-1
        have hm8 := Nat.pow_le_pow_right (by decide : 0 < 2) (show 3 ≤ k-1 by omega)
        have hm0 : 0 < m := by dsimp [m]; omega
        have hpow : 2 ^ k = 2 ^ (k-1) * 2 := by
          rw [← pow_succ, show k-1+1 = k by omega]
        have hmEven := ih (k-1) (by omega) (by omega)
        have hfree : ∀ i, 0 < i → i < n → n ≤ 2*i → ¬2 ∣ a i := by
          intro i _ hin hni hdiv
          have hm_lt : m < i := by dsimp [m,n] at *; omega
          have hgap := occurrence_gap 2 Nat.prime_two m i hm0 hm_lt hmEven.two_dvd hdiv
          dsimp [m,n] at *
          omega
        have hp := late_no_prime n (by omega) hfree
        by_contra hnEv
        exact hnEv (h2 k hk (by omega) hfree hp
          (past_even_pairs n (by dsimp [n]; omega) hfree hnEv hp))
  intro n hn
  by_cases hb : n < cut
  · exact h1 n hn hb
  have hn8 : 8 ≤ n := by omega
  constructor
  · intro hEven
    right
    let k := Nat.log 2 (n+1)
    have hk : 3 ≤ k := Nat.le_log_of_pow_le (by decide) (by omega : 2^3 ≤ n+1)
    have hlow := Nat.pow_log_le_self 2 (by omega : n+1 ≠ 0)
    have hup := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n+1)
    change 2^k ≤ n+1 at hlow
    change n+1 < 2^(k+1) at hup
    rw [pow_succ] at hup
    have hm8 := Nat.pow_le_pow_right (by decide : 0 < 2) hk
    refine ⟨k, hk, ?_⟩
    by_contra hne
    have hm_lt : 2^k-1 < n := by omega
    have hgap := occurrence_gap 2 Nat.prime_two _ _ (by omega) hm_lt
      (center k hk).two_dvd hEven.two_dvd
    omega
  · rintro (h | ⟨k,hk,heq⟩)
    · omega
    · rw [heq]
      exact center k hk

end OMA.R_oeis_a355895_R2
