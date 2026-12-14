import OMAReductions.R_Erdos929_erdos_929_parts_ii_R2
import Mathlib.Data.Nat.Periodic
import Mathlib.NumberTheory.Primorial

/-!
# Inverting the primorial gap function for Erdős 929(ii)

The longest block covered by primes up to x has length one less than
the largest cyclic gap in the reduced residues modulo the primorial.
See Ford, Green, Konyagin, Maynard and Tao, "Long gaps between primes",
equation (1.3), https://arxiv.org/abs/1412.5029. Here the fixed-threshold
identity is proved for the upstream definition of S by positive density,
including k = 0. The period includes the first unit of the next cycle.

It suffices to control gaps on the cofinal grid x=t^d, k=t^(d+1).
Near the ends of a period the bound follows from Bertrand's postulate.
The missing near-linear estimate concerns only interior gaps on this grid.
-/

-- Credit: @William7743

namespace OMA.R_Erdos929_erdos_929_parts_ii_R2_H2_R1

open Erdos929 Filter

/-! A witness for Erdős 929 has positive density by periodicity. -/

open Filter
open scoped Topology


private theorem periodic_hasDensity (P : ℕ → Prop) [DecidablePred P] {d : ℕ}
    (hd : 0 < d) (hP : Function.Periodic P d) :
    {n : ℕ | P n}.HasDensity ((Nat.count P d : ℝ) / (d : ℝ)) := by
  have countMul (q : ℕ) : Nat.count P (d * q) = Nat.count P d * q := by
    induction q with
    | zero => simp
    | succ q ih =>
      have shift : Nat.count (fun n => P (n + d)) (d * q) = Nat.count P (d * q) := by
        apply le_antisymm
        · exact Nat.count_mono_left (fun n _ hn => (hP n).mp hn)
        · exact Nat.count_mono_left (fun n _ hn => (hP n).mpr hn)
      rw [Nat.mul_succ, Nat.count_add', shift, ih, Nat.mul_succ]
  have bounds (n : ℕ) :
      Nat.count P d * (n / d) ≤ Nat.count P n ∧
      Nat.count P n ≤ Nat.count P d * (n / d + 1) := by
    constructor
    · rw [← countMul]
      apply Nat.count_monotone
      exact Nat.mul_div_le n d
    · rw [← countMul]
      apply Nat.count_monotone
      have hm := Nat.mod_lt n hd
      have he := Nat.mod_add_div n d
      rw [Nat.mul_succ]
      omega
  have hcard (n : ℕ) :
      ({n : ℕ | P n} ∩ Set.Iio n).ncard = Nat.count P n := by
    have hfin : ({n : ℕ | P n} ∩ Set.Iio n).Finite :=
      (Set.finite_Iio n).subset Set.inter_subset_right
    rw [Set.ncard_eq_toFinset_card _ hfin, Nat.count_eq_card_filter_range]
    congr 1
    ext m
    simp [and_comm]
  simp only [Set.HasDensity, Set.partialDensity, Set.inter_univ, Set.univ_inter,
    Nat.ncard_Iio, hcard]
  have hzero := tendsto_const_div_atTop_nhds_zero_nat (Nat.count P d : ℝ)
  have hlo : Tendsto (fun n : ℕ => (Nat.count P d : ℝ) / d - (Nat.count P d : ℝ) / n)
      atTop (𝓝 ((Nat.count P d : ℝ) / d)) := by
    simpa only [sub_zero] using
      (tendsto_const_nhds (x := (Nat.count P d : ℝ) / d)).sub hzero
  have hhi : Tendsto (fun n : ℕ => (Nat.count P d : ℝ) / d + (Nat.count P d : ℝ) / n)
      atTop (𝓝 ((Nat.count P d : ℝ) / d)) := by
    simpa only [add_zero] using
      (tendsto_const_nhds (x := (Nat.count P d : ℝ) / d)).add hzero
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
  all_goals
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hnR : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
    have hmod : (n % d : ℕ) ≤ d := (Nat.mod_lt n hd).le
    have hnat := Nat.mod_add_div n d
    have hcast : ((n % d : ℕ) : ℝ) + (d : ℝ) * ((n / d : ℕ) : ℝ) = n := by
      exact_mod_cast hnat
    have hmodR : ((n % d : ℕ) : ℝ) ≤ d := by exact_mod_cast hmod
    have hc : 0 ≤ (Nat.count P d : ℝ) := by positivity
    have hm := mul_le_mul_of_nonneg_left hmodR hc
    have b := bounds n
    have blo : (Nat.count P d : ℝ) * ((n / d : ℕ) : ℝ) ≤ Nat.count P n := by
      exact_mod_cast b.1
    have bhi : (Nat.count P n : ℝ) ≤ (Nat.count P d : ℝ) * (((n / d : ℕ) : ℝ) + 1) := by
      exact_mod_cast b.2
    have he := congrArg (fun r : ℝ => (Nat.count P d : ℝ) * r) hcast
    first
    | have h := mul_le_mul_of_nonneg_right blo hdR.le
      field_simp [ne_of_gt hnR, ne_of_gt hdR]
      nlinarith only [he, hm, h]
    | have h := mul_le_mul_of_nonneg_right bhi hdR.le
      have hm0 : 0 ≤ (Nat.count P d : ℝ) * ((n % d : ℕ) : ℝ) := by positivity
      field_simp [ne_of_gt hnR, ne_of_gt hdR]
      nlinarith only [he, hm0, h]

private theorem positiveDensity_of_witness {k x n : ℕ}
    (hn : AllHaveSmallPrimeFactor x k n) :
    {m : ℕ | AllHaveSmallPrimeFactor x k m}.HasPosDensity := by
  classical
  let P := AllHaveSmallPrimeFactor x k
  let d := x.factorial
  have hd : 0 < d := Nat.factorial_pos x
  have hP : Function.Periodic P d := by
    intro m
    apply propext
    have key (i p : ℕ) (hp : p.Prime) (hpx : p ≤ x) :
        p ∣ m + d + i ↔ p ∣ m + i := by
      have hpd : p ∣ d := Nat.dvd_factorial hp.pos hpx
      rw [show m + d + i = d + (m + i) by ac_rfl]
      exact (Nat.dvd_add_iff_right hpd).symm
    constructor
    · intro h i hi
      obtain ⟨p, hp, hpx, hpdiv⟩ := h i hi
      exact ⟨p, hp, hpx, (key i p hp hpx).mp hpdiv⟩
    · intro h i hi
      obtain ⟨p, hp, hpx, hpdiv⟩ := h i hi
      exact ⟨p, hp, hpx, (key i p hp hpx).mpr hpdiv⟩
  have hcount : Nat.count P d ≠ 0 :=
    Nat.count_ne_iff_exists.mpr ⟨n % d, Nat.mod_lt _ hd, (hP.map_mod_nat n).mpr hn⟩
  exact ⟨_, div_pos (by exact_mod_cast Nat.pos_of_ne_zero hcount) (by exact_mod_cast hd),
    periodic_hasDensity P hd hP⟩

private theorem witness_at_S (k : ℕ) : ∃ n, AllHaveSmallPrimeFactor (S k) k n := by
  have hadmissible : AllHaveSmallPrimeFactor (k + 1) k 1 := by
    intro i hi
    rcases Finset.mem_Icc.mp hi with ⟨hi₁, hi₂⟩
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (n := 1 + i) (by omega)
    exact ⟨p, hp, (Nat.le_of_dvd (by omega) hpd).trans (by omega), hpd⟩
  have hne : {x : ℕ | {n : ℕ | AllHaveSmallPrimeFactor x k n}.HasPosDensity}.Nonempty :=
    ⟨k + 1, positiveDensity_of_witness hadmissible⟩
  have hS : {n : ℕ | AllHaveSmallPrimeFactor (S k) k n}.HasPosDensity := Nat.sInf_mem hne
  by_contra! h
  have hempty : {n : ℕ | AllHaveSmallPrimeFactor (S k) k n} = ∅ := by
    ext n
    simpa using h n
  obtain ⟨a, ha, hd⟩ := hS
  rw [hempty] at hd
  exact (ne_of_gt ha) (tendsto_nhds_unique hd (Set.HasDensity.empty Set.univ))

theorem S_le_iff_exists (k x : ℕ) :
    S k ≤ x ↔ ∃ n, AllHaveSmallPrimeFactor x k n := by
  constructor
  · intro hx
    obtain ⟨n, hn⟩ := witness_at_S k
    refine ⟨n, fun i hi => ?_⟩
    obtain ⟨p, hp, hpS, hd⟩ := hn i hi
    exact ⟨p, hp, hpS.trans hx, hd⟩
  · rintro ⟨n, hn⟩
    exact S_le (positiveDensity_of_witness hn)

private theorem not_coprime_primorial_iff (x m : ℕ) :
    ¬Nat.Coprime m (primorial x) ↔ ∃ p : ℕ, p.Prime ∧ p ≤ x ∧ p ∣ m := by
  rw [Nat.Prime.not_coprime_iff_dvd]
  constructor
  · rintro ⟨p, hp, hm, hx⟩
    exact ⟨p, hp, hp.dvd_primorial_iff.mp hx, hm⟩
  · rintro ⟨p, hp, hx, hm⟩
    exact ⟨p, hp, hm, hp.dvd_primorial_iff.mpr hx⟩

private theorem coprime_primorial_add_mod_iff (x n i : ℕ) :
    Nat.Coprime (n % (primorial x) + i) (primorial x) ↔
      Nat.Coprime (n + i) (primorial x) := by
  have hd : (primorial x) ∣ (primorial x) * (n / (primorial x)) :=
    ⟨n / (primorial x), rfl⟩
  have he : (n % (primorial x) + i) + (primorial x) * (n / (primorial x)) = n + i := by
    rw [Nat.add_right_comm, Nat.mod_add_div]
  rw [← he, Nat.add_coprime_iff_left hd]

/-- Every block has an offset coprime to the primorial if and only if every starting
residue modulo the primorial has such an offset. -/
theorem not_exists_allHaveSmallPrimeFactor_iff_primorial (x k : ℕ) :
    (¬∃ n, AllHaveSmallPrimeFactor x k n) ↔
      ∀ r < (primorial x), ∃ i ∈ Finset.Icc 1 k, Nat.Coprime (r + i) (primorial x) := by
  classical
  constructor
  · intro h r _
    by_contra hc
    apply h
    refine ⟨r, fun i hi => (not_coprime_primorial_iff x (r + i)).mp ?_⟩
    exact fun hcop => hc ⟨i, hi, hcop⟩
  · rintro h ⟨n, hn⟩
    obtain ⟨i, hi, hcop⟩ := h (n % (primorial x)) (Nat.mod_lt _ (primorial_pos x))
    exact (not_coprime_primorial_iff x (n + i)).mpr (hn i hi)
      ((coprime_primorial_add_mod_iff x n i).mp hcop)

theorem gapBound_iff_hits {P k : ℕ} (_hP : 0 < P) (hk : 0 < k) :
    (∀ a ∈ Finset.Icc 1 P, ∀ b ∈ Finset.Ioc a (P+1),
    a.Coprime P → b.Coprime P →
    (∀ j ∈ Finset.Ioo a b, ¬ j.Coprime P) → b-a ≤ k) ↔
      ∀ r < P, ∃ i ∈ Finset.Icc 1 k, (r+i).Coprime P := by
  classical
  constructor
  · intro h r hr
    by_cases hr0 : r = 0
    · subst r
      exact ⟨1, Finset.mem_Icc.mpr ⟨by decide, hk⟩, by simp⟩
    let A := (Finset.Icc 1 r).filter (fun a => a.Coprime P)
    have hA : A.Nonempty :=
      ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by decide, by omega⟩, by simp⟩⟩
    let a := A.max' hA
    obtain ⟨ha, hac⟩ := Finset.mem_filter.mp (A.max'_mem hA)
    obtain ⟨ha1, har⟩ := Finset.mem_Icc.mp ha
    let B := (Finset.Ioc r (P+1)).filter (fun b => b.Coprime P)
    have hB : B.Nonempty :=
      ⟨P+1, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, le_rfl⟩, by simp⟩⟩
    let b := B.min' hB
    obtain ⟨hb, hbc⟩ := Finset.mem_filter.mp (B.min'_mem hB)
    obtain ⟨hrb, hbP⟩ := Finset.mem_Ioc.mp hb
    have hgap : b - a ≤ k := by
      apply h a (Finset.mem_Icc.mpr ⟨ha1, by omega⟩) b (Finset.mem_Ioc.mpr ⟨by omega, hbP⟩) hac hbc
      intro j hj hc
      obtain ⟨haj,hjb⟩ := Finset.mem_Ioo.mp hj
      by_cases hjr : j ≤ r
      · have hja : j ≤ a := Finset.le_max' A j (Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨by omega,hjr⟩,hc⟩)
        omega
      · have hbj : b ≤ j := Finset.min'_le B j (Finset.mem_filter.mpr
            ⟨Finset.mem_Ioc.mpr ⟨by omega, by omega⟩,hc⟩)
        omega
    exact ⟨b-r, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by rwa [show r+(b-r)=b by omega]⟩
  · intro h a ha b hb _ _ hgap
    obtain ⟨_,haP⟩ := Finset.mem_Icc.mp ha
    obtain ⟨hab,hbP⟩ := Finset.mem_Ioc.mp hb
    by_cases he : a = P
    · omega
    obtain ⟨i, hi, hc⟩ := h a (by omega)
    obtain ⟨hi1,hik⟩ := Finset.mem_Icc.mp hi
    by_contra! hlt
    exact hgap (a+i) (Finset.mem_Ioo.mpr ⟨by omega, by omega⟩) hc

theorem wheelGap_le_iff {P k : ℕ} : (((Finset.Icc 1 P).filter (fun a => a.Coprime P)).sup fun a =>
    ((Finset.Ioc a (P + 1)).filter fun b =>
      b.Coprime P ∧ ∀ j ∈ Finset.Ioo a b, ¬ j.Coprime P).sup fun b => b - a) ≤ k ↔ (∀ a ∈ Finset.Icc 1 P, ∀ b ∈ Finset.Ioc a (P+1),
    a.Coprime P → b.Coprime P →
    (∀ j ∈ Finset.Ioo a b, ¬ j.Coprime P) → b-a ≤ k) := by
  simp only [Finset.sup_le_iff, Finset.mem_filter]
  constructor
  · intro h a ha b hb hac hbc hgap
    exact h a ⟨ha, hac⟩ b ⟨hb, hbc, hgap⟩
  · intro h a ha b hb
    exact h a ha.1 b hb.1 ha.2 hb.2.1 hb.2.2

theorem wheelGap_pos {P : ℕ} (hP : 0 < P) : 0 < (((Finset.Icc 1 P).filter (fun a => a.Coprime P)).sup fun a =>
    ((Finset.Ioc a (P + 1)).filter fun b =>
      b.Coprime P ∧ ∀ j ∈ Finset.Ioo a b, ¬ j.Coprime P).sup fun b => b - a) := by
  let A := (Finset.Icc 1 P).filter (fun a => a.Coprime P)
  have hA : A.Nonempty :=
    ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hP⟩, by simp⟩⟩
  let a := A.max' hA
  obtain ⟨ha, hac⟩ := Finset.mem_filter.mp (A.max'_mem hA)
  obtain ⟨ha1, haP⟩ := Finset.mem_Icc.mp ha
  by_contra! h
  have hgap := wheelGap_le_iff.mp h a ha (P + 1)
    (Finset.mem_Ioc.mpr ⟨by omega, le_rfl⟩) hac (by simp)
  have hempty : ∀ j ∈ Finset.Ioo a (P + 1), ¬ j.Coprime P := by
    intro j hj hjc
    obtain ⟨haj, hjP⟩ := Finset.mem_Ioo.mp hj
    have hja : j ≤ a := Finset.le_max' A j (Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hjc⟩)
    omega
  have hle := hgap hempty
  omega

open Filter

theorem jacob_grid_iff (S : ℕ → ℕ) (hS : Monotone S) :
    (∀ m : ℕ, 0 < m → ∀ᶠ k in atTop, k ^ (m - 1) ≤ S k ^ m) ↔
    (∀ d : ℕ, 0 < d → ∀ᶠ t in atTop, t ^ d < S (t ^ (d + 1))) := by
  constructor
  · intro h d hd
    have hgrid : Tendsto (fun t : ℕ => t ^ (d + 1)) atTop atTop := by
      refine tendsto_atTop.2 fun b => ?_
      filter_upwards [eventually_ge_atTop (max b 1)] with t ht
      calc
        b ≤ t := le_trans (le_max_left _ _) ht
        _ = t ^ 1 := (pow_one _).symm
        _ ≤ t ^ (d + 1) := pow_le_pow_right₀ (le_trans (le_max_right _ _) ht) (by omega)
    filter_upwards [hgrid.eventually (h (d + 2) (by omega)), eventually_ge_atTop (2 : ℕ)] with t ht ht₂
    change (t ^ (d + 1)) ^ (d + 2 - 1) ≤ S (t ^ (d + 1)) ^ (d + 2) at ht
    rw [show d + 2 - 1 = d + 1 by omega] at ht
    have hc : (t ^ d) ^ (d + 2) < (t ^ (d + 1)) ^ (d + 1) := by
      rw [← pow_mul, ← pow_mul]
      apply pow_lt_pow_right₀ (by omega)
      rw [show (d + 1) * (d + 1) = d * (d + 2) + 1 by ring]
      omega
    by_contra! hbad
    exact (lt_irrefl _) ((hc.trans_le ht).trans_le (Nat.pow_le_pow_left hbad _))
  · intro h m hm
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    have hroot : n + 1 + 1 ≠ 0 := by omega
    obtain ⟨N, hN⟩ := eventually_atTop.1 (h (n + 1) (by omega))
    let B := max N (max 1 (2 ^ ((n + 1 + 1) * n)))
    filter_upwards [eventually_ge_atTop (B ^ (n + 1 + 1))] with k hk
    let t := Nat.nthRoot (n + 1 + 1) k
    have hBt : B ≤ t := (Nat.le_nthRoot_iff hroot).2 hk
    have hNt : N ≤ t := (le_max_left _ _).trans hBt
    have ht₁ : 1 ≤ t := ((le_max_left 1 _).trans (le_max_right N _)).trans hBt
    have ht₂ : 2 ^ ((n + 1 + 1) * n) ≤ t :=
      ((le_max_right 1 _).trans (le_max_right N _)).trans hBt
    have htk : t ^ (n + 1 + 1) ≤ k := Nat.pow_nthRoot_le (.inl hroot)
    have hkt : k < (t + 1) ^ (n + 1 + 1) := Nat.lt_pow_nthRoot_add_one hroot k
    have hs : t ^ (n + 1) ≤ S k := (hN t hNt).le.trans (hS htk)
    rw [Nat.succ_sub_one]
    calc
      k ^ n ≤ ((t + 1) ^ (n + 1 + 1)) ^ n := Nat.pow_le_pow_left hkt.le _
      _ = (t + 1) ^ ((n + 1 + 1) * n) := by rw [pow_mul]
      _ ≤ (2 * t) ^ ((n + 1 + 1) * n) := Nat.pow_le_pow_left (by omega) _
      _ = 2 ^ ((n + 1 + 1) * n) * t ^ ((n + 1 + 1) * n) := mul_pow _ _ _
      _ ≤ t * t ^ ((n + 1 + 1) * n) := Nat.mul_le_mul_right _ ht₂
      _ = (t ^ (n + 1)) ^ (n + 1) := by
        rw [← pow_succ', ← pow_mul]
        congr 1
        ring
      _ ≤ S k ^ (n + 1) := Nat.pow_le_pow_left hs _

/-- Exact inversion of the largest cyclic gap, including an empty block (k=0).
An interval of k consecutive nonunits fits strictly between two consecutive units. -/
theorem threshold_iff (k x : ℕ) :
    S k ≤ x ↔ k < (((Finset.Icc 1 (primorial x)).filter (fun a => a.Coprime (primorial x))).sup fun a =>
    ((Finset.Ioc a ((primorial x) + 1)).filter fun b =>
      b.Coprime (primorial x) ∧ ∀ j ∈ Finset.Ioo a b, ¬ j.Coprime (primorial x)).sup fun b => b - a) := by
  by_cases hk : k = 0
  · subst k
    apply iff_of_true _ (wheelGap_pos (primorial_pos x))
    apply (S_le_iff_exists 0 x).2
    exact ⟨0, by simp [AllHaveSmallPrimeFactor]⟩
  have he : (¬ S k ≤ x) ↔ (((Finset.Icc 1 (primorial x)).filter (fun a => a.Coprime (primorial x))).sup fun a =>
    ((Finset.Ioc a ((primorial x) + 1)).filter fun b =>
      b.Coprime (primorial x) ∧ ∀ j ∈ Finset.Ioo a b, ¬ j.Coprime (primorial x)).sup fun b => b - a) ≤ k :=
    (not_congr (S_le_iff_exists k x)).trans
      ((not_exists_allHaveSmallPrimeFactor_iff_primorial x k).trans
        ((gapBound_iff_hits (primorial_pos x) (Nat.pos_of_ne_zero hk)).symm.trans
          wheelGap_le_iff.symm))
  simpa only [not_not, not_le, not_lt] using not_congr he

private theorem S_monotone : Monotone S := by
  intro j k hjk
  obtain ⟨n, hn⟩ := (S_le_iff_exists k (S k)).1 le_rfl
  exact (S_le_iff_exists j (S k)).2 ⟨n, fun i hi => hn i
    (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1, (Finset.mem_Icc.mp hi).2.trans hjk⟩)⟩

/-- Boundary gaps: in the first or last k positions of the period, a prime
from Bertrand's postulate, or its reflection, gives a unit. -/
def H1 : Prop :=
  ∀ x k a b : ℕ, 0 < x → 2*x ≤ k →
    a ∈ Finset.Icc 1 (primorial x) → b ∈ Finset.Ioc a (primorial x + 1) →
    (∀ j ∈ Finset.Ioo a b, ¬ j.Coprime (primorial x)) →
    (a ≤ k ∨ primorial x ≤ b+k) → b-a ≤ k

/-- Interior gaps on the cofinal power grid. For each d and t this is a
finite test on consecutive units in a single squarefree period. -/
def H2 : Prop :=
  ∀ d : ℕ, 0 < d → ∀ᶠ t : ℕ in atTop,
    let P := primorial (t^d)
    let k := t^(d+1)
    ∀ a ∈ Finset.Icc 1 P, ∀ b ∈ Finset.Ioc a (P+1),
      a.Coprime P → b.Coprime P → (∀ j ∈ Finset.Ioo a b, ¬ j.Coprime P) →
      k < a → b+k < P → b-a ≤ k

theorem main : H1 → H2 → OMA.R_Erdos929_erdos_929_parts_ii_R2.H2 := by
  intro edge inner
  apply (jacob_grid_iff S S_monotone).2
  intro d hd
  filter_upwards [inner d hd, eventually_ge_atTop (2 : ℕ)] with t ht ht2
  apply lt_of_not_ge
  rw [threshold_iff, not_lt]
  apply wheelGap_le_iff.mpr
  intro a ha b hb hac hbc empty
  by_cases boundary : a ≤ t^(d+1) ∨ primorial (t^d) ≤ b+t^(d+1)
  · have hx : 0 < t^d := pow_pos (by omega) _
    have hk : 2*t^d ≤ t^(d+1) := by
      rw [pow_succ, Nat.mul_comm 2]
      exact Nat.mul_le_mul_left _ ht2
    exact edge _ _ a b hx hk ha hb empty boundary
  · push Not at boundary
    exact ht a ha b hb hac hbc empty boundary.1 boundary.2

/-- Necessity of the interior estimate: the reduction loses no strength. -/
theorem interior_of_target (h : OMA.R_Erdos929_erdos_929_parts_ii_R2.H2) : H2 := by
  intro d hd
  filter_upwards [(jacob_grid_iff S S_monotone).1 h d hd] with t ht
  have hmax : (((Finset.Icc 1 (primorial (t^d))).filter (fun a => a.Coprime (primorial (t^d)))).sup fun a =>
    ((Finset.Ioc a ((primorial (t^d)) + 1)).filter fun b =>
      b.Coprime (primorial (t^d)) ∧ ∀ j ∈ Finset.Ioo a b, ¬ j.Coprime (primorial (t^d))).sup fun b => b - a) ≤ t^(d+1) :=
    le_of_not_gt (fun hh => (not_le_of_gt ht) ((threshold_iff _ _).2 hh))
  exact fun a ha b hb hac hbc empty _ _ =>
    wheelGap_le_iff.mp hmax a ha b hb hac hbc empty


end OMA.R_Erdos929_erdos_929_parts_ii_R2_H2_R1
