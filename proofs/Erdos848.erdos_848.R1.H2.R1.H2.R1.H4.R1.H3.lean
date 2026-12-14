import OMAReductions.R_Erdos848_erdos_848_R1_H2_R1_H2_R1_H4_R1
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
set_option maxHeartbeats 1000000 in
section
set_option maxRecDepth 100000 in
section
open Real

namespace M6Squarefree848
open Finset

theorem large_N {N : Nat} (hN : 2 ^ 2300 ≤ N) : 65550 ^ 2 ≤ N := by
  have hsmall : 65550 ^ 2 ≤ 2 ^ 34 := by decide +kernel
  have hpow : (2 : Nat) ^ 34 ≤ 2 ^ 2300 :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 34 ≤ 2300)
  exact hsmall.trans (hpow.trans hN)

theorem prime_count_bound {N : Nat} (hN : 2 ^ 2300 ≤ N) :
    (Nat.primeCounting N : ℝ) ≤ (N : ℝ) / 570 := by
  have hNs : 65550 ^ 2 ≤ N := large_N hN
  have hNr : (2 : ℝ) ^ 2300 ≤ (N : ℝ) := mod_cast hN
  have h0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hN1 : 1 < N := (by decide : 1 < 65550 ^ 2).trans_le hNs
  have h1 : (1 : ℝ) < N := mod_cast hN1
  have hlog : (2300 : ℝ) * log 2 ≤ log (N : ℝ) := by
    simpa only [log_pow, Nat.cast_ofNat] using
      Real.log_le_log (by positivity : (0 : ℝ) < 2 ^ 2300) hNr
  have hlogpos := log_pos h1
  have hls : log (sqrt (N : ℝ)) = log (N : ℝ) / 2 :=
    log_sqrt h0
  have hlspos : 0 < log (sqrt (N : ℝ)) := by rw [hls]; positivity
  have hl4 : log (4 : ℝ) = 2 * log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]
    norm_num
  have hfirst : log 4 * N / log (sqrt (N : ℝ)) ≤ (N : ℝ) / 575 := by
    apply (div_le_iff₀ hlspos).2
    rw [hl4, hls]
    have hm := mul_le_mul_of_nonneg_right hlog h0
    nlinarith only [hm]
  have hsq : (65550 : ℝ) ^ 2 ≤ N := mod_cast hNs
  have hroot : (65550 : ℝ) ≤ sqrt (N : ℝ) := by
    exact le_sqrt_of_sq_le hsq
  have hsmall : sqrt (N : ℝ) ≤ (N : ℝ) / 65550 := by
    have hm := mul_le_mul_of_nonneg_right hroot (sqrt_nonneg (N : ℝ))
    nlinarith only [hm, sq_sqrt h0]
  have hp := Chebyshev.pi_le_log4_mul_div h1
  simp only [Nat.floor_natCast] at hp
  linarith only [hp, hfirst, hsmall]

theorem one_class_bound {S : Finset Nat} {D N : Nat} (hD : 0 < D)
    (hS : ∀ a ∈ S, a ≤ N)
    (hsame : ∀ a ∈ S, ∀ b ∈ S, Nat.ModEq D a b) :
    (S.card : ℝ) ≤ (N : ℝ) / D + 1 := by
  have hinj : Set.InjOn (fun a : Nat => a / D) (S : Set Nat) := by
    intro a ha b hb hab
    change a / D = b / D at hab
    have hm : a % D = b % D := hsame a ha b hb
    calc
      a = a % D + D * (a / D) := (Nat.mod_add_div a D).symm
      _ = b % D + D * (b / D) := by rw [hm, hab]
      _ = b := Nat.mod_add_div b D
  have hc : S.card ≤ N / D + 1 := by
    calc
      S.card = (S.image fun a => a / D).card := (card_image_iff.mpr hinj).symm
      _ ≤ (range (N / D + 1)).card := by
        apply card_le_card
        intro x hx
        obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
        exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (hS a ha)))
      _ = _ := card_range _
  have hm : D * S.card ≤ N + D := by
    have hm := Nat.mul_le_mul_left D hc
    have hd := Nat.mul_div_le N D
    nlinarith
  have hmr : (D : ℝ) * S.card ≤ (N : ℝ) + D := mod_cast hm
  have hDr : (0 : ℝ) < D := mod_cast hD
  calc
    (S.card : ℝ) ≤ ((N : ℝ) + D) / D := (le_div_iff₀ hDr).2 (by nlinarith)
    _ = (N : ℝ) / D + 1 := by rw [add_div, div_self hDr.ne']

theorem linear_same {p b a c : Nat} (hp : p.Prime)
    (ha : p ^ 2 ∣ a * b + 1) (hc : p ^ 2 ∣ c * b + 1) :
    Nat.ModEq (p ^ 2) a c := by
  have hnot : ¬ p ∣ b := by
    intro hb
    have hab : p ∣ a * b := dvd_mul_of_dvd_right hb a
    have hpa : p ∣ a * b + 1 := (dvd_pow_self p (by decide : 2 ≠ 0)).trans ha
    have hone : p ∣ 1 := (Nat.dvd_add_iff_right hab).mpr hpa
    have := Nat.le_of_dvd (by decide : 0 < 1) hone
    have := hp.two_le
    omega
  have hcop : (p ^ 2).Coprime b := (hp.coprime_iff_not_dvd.mpr hnot).pow_left 2
  have he : Nat.ModEq (p ^ 2) (a * b + 1) (c * b + 1) := by
    change (a * b + 1) % (p ^ 2) = (c * b + 1) % (p ^ 2)
    rw [Nat.mod_eq_zero_of_dvd ha, Nat.mod_eq_zero_of_dvd hc]
  exact Nat.ModEq.cancel_right_of_coprime hcop (Nat.ModEq.add_right_cancel' 1 he)

theorem roots_sign {p a c : Nat} (hp : p.Prime) (hp2 : p ≠ 2)
    (ha : p ^ 2 ∣ a ^ 2 + 1) (hc : p ^ 2 ∣ c ^ 2 + 1) :
    Nat.ModEq (p ^ 2) a c ∨ Nat.ModEq (p ^ 2) (a + c) 0 := by
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have haz : (p : ℤ) ^ 2 ∣ (a : ℤ) ^ 2 + 1 := mod_cast ha
  have hcz : (p : ℤ) ^ 2 ∣ (c : ℤ) ^ 2 + 1 := mod_cast hc
  have hnc : ¬ (p : ℤ) ∣ (c : ℤ) := by
    intro hd
    have hd2 : (p : ℤ) ∣ (c : ℤ) ^ 2 := by
      simpa only [pow_two] using dvd_mul_of_dvd_left hd (c : ℤ)
    have hd1 : (p : ℤ) ∣ 1 := by
      have he : (c : ℤ) ^ 2 + 1 - (c : ℤ) ^ 2 = 1 := by ring
      rw [← he]
      exact dvd_sub ((dvd_pow_self (p : ℤ) (by decide : 2 ≠ 0)).trans hcz) hd2
    exact hpz.not_dvd_one hd1
  have hn2 : ¬ (p : ℤ) ∣ 2 := by
    intro hd
    have hdn : p ∣ 2 := mod_cast hd
    rcases (Nat.dvd_prime Nat.prime_two).mp hdn with h | h
    · exact hp.ne_one h
    · exact hp2 h
  have hprod : (p : ℤ) ^ 2 ∣ ((a : ℤ) - c) * ((a : ℤ) + c) := by
    have he : (a : ℤ) ^ 2 + 1 - ((c : ℤ) ^ 2 + 1) =
        ((a : ℤ) - c) * ((a : ℤ) + c) := by ring
    rw [← he]
    exact dvd_sub haz hcz
  by_cases hx : (p : ℤ) ∣ (a : ℤ) - c
  · have hny : ¬ (p : ℤ) ∣ (a : ℤ) + c := by
      intro hy
      have htwo : (p : ℤ) ∣ 2 * (c : ℤ) := by
        have he : (a : ℤ) + c - ((a : ℤ) - c) = 2 * (c : ℤ) := by ring
        rw [← he]
        exact dvd_sub hy hx
      exact (hpz.dvd_mul.mp htwo).elim hn2 hnc
    have hd := hpz.pow_dvd_of_dvd_mul_right 2 hny hprod
    apply Or.inl
    apply Nat.modEq_iff_dvd.mpr
    simpa only [Nat.cast_pow, neg_sub] using dvd_neg.mpr hd
  · have hd := hpz.pow_dvd_of_dvd_mul_left 2 hx hprod
    apply Or.inr
    apply Nat.modEq_zero_iff_dvd.mpr
    exact_mod_cast hd

theorem root_class_bound {p r N : Nat} (hp : p.Prime) (hp2 : p ≠ 2) :
    ((((Finset.Icc 1 N).filter fun a => a % 4 = r ∧ p ^ 2 ∣ a ^ 2 + 1).card : Nat) : ℝ)
      ≤ 2 * ((N : ℝ) / (4 * p ^ 2 : Nat) + 1) := by
  classical
  let S := (Finset.Icc 1 N).filter fun a => a % 4 = r ∧ p ^ 2 ∣ a ^ 2 + 1
  change (S.card : ℝ) ≤ _
  by_cases he : S = ∅
  · rw [he, card_empty, Nat.cast_zero]
    positivity
  obtain ⟨c, hc⟩ := nonempty_iff_ne_empty.mpr he
  let U := S.filter fun a => Nat.ModEq (p ^ 2) a c
  let V := S.filter fun a => Nat.ModEq (p ^ 2) (a + c) 0
  have hpc : p.Coprime 2 := hp.coprime_iff_not_dvd.mpr (by
    intro hd
    rcases (Nat.dvd_prime Nat.prime_two).mp hd with h | h
    · exact hp.ne_one h
    · exact hp2 h)
  have hcop : (4 : Nat).Coprime (p ^ 2) := by
    simpa using (hpc.symm.pow_left 2).pow_right 2
  have hsubset : S ⊆ U ∪ V := by
    intro a ha
    have h1 := (mem_filter.mp ha).2.2
    have h2 := (mem_filter.mp hc).2.2
    rcases roots_sign hp hp2 h1 h2 with h | h
    · exact mem_union_left V (mem_filter.mpr ⟨ha, h⟩)
    · exact mem_union_right U (mem_filter.mpr ⟨ha, h⟩)
  have hbound (W : Finset Nat) (hW : W ⊆ S)
      (hpair : ∀ a ∈ W, ∀ b ∈ W, Nat.ModEq (p ^ 2) a b) :
      (W.card : ℝ) ≤ (N : ℝ) / (4 * p ^ 2 : Nat) + 1 := by
    apply one_class_bound (Nat.mul_pos (by decide : 0 < 4) (pow_pos hp.pos 2))
    · intro a ha
      exact (mem_Icc.mp (mem_filter.mp (hW ha)).1).2
    · intro a ha b hb
      apply (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp
      constructor
      · change a % 4 = b % 4
        exact (mem_filter.mp (hW ha)).2.1.trans (mem_filter.mp (hW hb)).2.1.symm
      · exact hpair a ha b hb
  have hU := hbound U (filter_subset _ _) (by
    intro a ha b hb
    exact (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
  have hV := hbound V (filter_subset _ _) (by
    intro a ha b hb
    exact Nat.ModEq.add_right_cancel' c
      ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm))
  have hcard : S.card ≤ U.card + V.card :=
    (card_le_card hsubset).trans (card_union_le _ _)
  have hcardr : (S.card : ℝ) ≤ (U.card : ℝ) + V.card := mod_cast hcard
  linarith

def weights (P : Nat → Prop) [DecidablePred P] (K : Nat) : Nat :=
  ((range (K + 1)).filter P).sum (fun p => 1000000 / p ^ 2 + 1)

theorem round_reciprocal {p : Nat} (hp : 0 < p) :
    1 / (p : ℚ) ^ 2 ≤ ((1000000 / p ^ 2 + 1 : Nat) : ℚ) / 1000000 := by
  have hq : 0 < p ^ 2 := pow_pos hp 2
  have hm := Nat.mod_add_div 1000000 (p ^ 2)
  have hmod := Nat.mod_lt 1000000 hq
  have hn : 1000000 ≤ (1000000 / p ^ 2 + 1) * p ^ 2 := by nlinarith
  apply (div_le_div_iff₀ (by positivity : (0 : ℚ) < (p : ℚ) ^ 2)
    (by norm_num : (0 : ℚ) < 1000000)).2
  exact_mod_cast hn

theorem round_finite (P : Nat → Prop) [DecidablePred P] (K : Nat)
    (hp : ∀ p, P p → 0 < p) :
    (∑ p ∈ (range (K + 1)).filter P, 1 / (p : ℚ) ^ 2) ≤
      (weights P K : ℚ) / 1000000 := by
  calc
    _ ≤ ∑ p ∈ (range (K + 1)).filter P,
        ((1000000 / p ^ 2 + 1 : Nat) : ℚ) / 1000000 := by
      apply sum_le_sum
      intro p hp'
      exact round_reciprocal (hp p (mem_filter.mp hp').2)
    _ = (weights P K : ℚ) / 1000000 := by
      simp only [weights, Nat.cast_sum, div_eq_mul_inv, sum_mul]

def sieveB (p : Nat) : Prop :=
  2 ≤ p ∧ (p = 3 ∨ p = 7 ∨ (p % 2 ≠ 0 ∧ p % 3 ≠ 0 ∧ p % 5 ≠ 0 ∧ p % 7 ≠ 0))

def sieveV (p : Nat) : Prop :=
  2 ≤ p ∧ p % 4 = 1 ∧ p % 3 ≠ 0 ∧ p % 5 ≠ 0 ∧ p % 7 ≠ 0 ∧ p % 11 ≠ 0

instance (p : Nat) : Decidable (sieveB p) := inferInstanceAs (Decidable
  (2 ≤ p ∧ (p = 3 ∨ p = 7 ∨ (p % 2 ≠ 0 ∧ p % 3 ≠ 0 ∧ p % 5 ≠ 0 ∧ p % 7 ≠ 0))))

instance (p : Nat) : Decidable (sieveV p) := inferInstanceAs (Decidable
  (2 ≤ p ∧ p % 4 = 1 ∧ p % 3 ≠ 0 ∧ p % 5 ≠ 0 ∧ p % 7 ≠ 0 ∧ p % 11 ≠ 0))

theorem prime_mod_ne_zero {p q : Nat} (hp : p.Prime) (hq : 1 < q) (hne : p ≠ q) :
    p % q ≠ 0 := by
  intro h
  rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h) with h | h
  · omega
  · exact hne h.symm

theorem prime_sieveB {p : Nat} (hp : p.Prime) (hp2 : p ≠ 2) (hp5 : p ≠ 5) :
    sieveB p := by
  refine ⟨hp.two_le, ?_⟩
  by_cases h3 : p = 3
  · exact Or.inl h3
  by_cases h7 : p = 7
  · exact Or.inr (Or.inl h7)
  exact Or.inr (Or.inr ⟨prime_mod_ne_zero hp (by decide) hp2,
    prime_mod_ne_zero hp (by decide) h3, prime_mod_ne_zero hp (by decide) hp5,
    prime_mod_ne_zero hp (by decide) h7⟩)

theorem prime_sieveV {p : Nat} (hp : p.Prime) (hp4 : p % 4 = 1) (hp5 : p ≠ 5) :
    sieveV p := by
  refine ⟨hp.two_le, hp4, prime_mod_ne_zero hp (by decide) (by omega),
    prime_mod_ne_zero hp (by decide) hp5, prime_mod_ne_zero hp (by decide) (by omega),
    prime_mod_ne_zero hp (by decide) (by omega)⟩

theorem reciprocal_filter_mono (P Q : Nat → Prop) [DecidablePred P] [DecidablePred Q]
    (K : Nat) (h : ∀ p, P p → Q p) :
    (∑ p ∈ (range (K + 1)).filter P, 1 / (p : ℚ) ^ 2) ≤
      (∑ p ∈ (range (K + 1)).filter Q, 1 / (p : ℚ) ^ 2) := by
  apply sum_le_sum_of_subset_of_nonneg
  · intro p hp
    exact mem_filter.mpr ⟨(mem_filter.mp hp).1, h p (mem_filter.mp hp).2⟩
  · intro p _ _
    positivity

theorem weights_B : weights sieveB 256 + 3907 ≤ 166000 := by
  decide +kernel

theorem weights_V : weights sieveV 1024 + 977 ≤ 15000 := by
  decide +kernel

theorem combine_B {x : ℚ} {w : Nat} (hr : x ≤ (w : ℚ) / 1000000)
    (hw : w + 3907 ≤ 166000) : x + 1 / 256 ≤ 1 / 6 := by
  have hwq : (w : ℚ) + 3907 ≤ 166000 := mod_cast hw
  have ht : (1 : ℚ) / 256 ≤ 3907 / 1000000 := by norm_num
  linarith only [hr, hwq, ht]

theorem combine_V {x : ℚ} {w : Nat} (hr : x ≤ (w : ℚ) / 1000000)
    (hw : w + 977 ≤ 15000) : x + 1 / 1024 ≤ 1 / 66 := by
  have hwq : (w : ℚ) + 977 ≤ 15000 := mod_cast hw
  have ht : (1 : ℚ) / 1024 ≤ 977 / 1000000 := by norm_num
  linarith only [hr, hwq, ht]

theorem small_B :
    (∑ p ∈ (range (256 + 1)).filter (fun p => p.Prime ∧ p ≠ 2 ∧ p ≠ 5),
      1 / (p : ℚ) ^ 2) + 1 / 256 ≤ 1 / 6 := by
  have hs := reciprocal_filter_mono (fun p => p.Prime ∧ p ≠ 2 ∧ p ≠ 5) sieveB 256
    (fun _ h => prime_sieveB h.1 h.2.1 h.2.2)
  calc
    _ ≤ (∑ p ∈ (range (256 + 1)).filter sieveB, 1 / (p : ℚ) ^ 2) + 1 / 256 := by
      exact add_le_add hs (le_refl (1 / (256 : ℚ)))
    _ ≤ _ := combine_B (w := weights sieveB 256)
      (round_finite sieveB 256 (fun _ h => lt_of_lt_of_le (by decide) h.1)) weights_B

theorem small_V :
    (∑ p ∈ (range (1024 + 1)).filter (fun p => p.Prime ∧ p % 4 = 1 ∧ p ≠ 5),
      1 / (p : ℚ) ^ 2) + 1 / 1024 ≤ 1 / 66 := by
  have hs := reciprocal_filter_mono (fun p => p.Prime ∧ p % 4 = 1 ∧ p ≠ 5) sieveV 1024
    (fun _ h => prime_sieveV h.1 h.2.1 h.2.2)
  calc
    _ ≤ (∑ p ∈ (range (1024 + 1)).filter sieveV, 1 / (p : ℚ) ^ 2) + 1 / 1024 := by
      exact add_le_add hs (le_refl (1 / (1024 : ℚ)))
    _ ≤ _ := combine_V (w := weights sieveV 1024)
      (round_finite sieveV 1024 (fun _ h => lt_of_lt_of_le (by decide) h.1)) weights_V

theorem cast_reciprocal (S : Finset Nat) (K q : Nat)
    (h : (∑ p ∈ S, 1 / (p : ℚ) ^ 2) + (1 : ℚ) / K ≤ (1 : ℚ) / q) :
    (∑ p ∈ S, 1 / (p : ℝ) ^ 2) + (1 : ℝ) / K ≤ (1 : ℝ) / q := by
  have h' := (Rat.cast_le (K := ℝ)).mpr h
  push_cast at h'
  exact h'

theorem reciprocal_square_tail {K N : Nat} (hK : 0 < K) (hKN : K ≤ N) :
    (∑ n ∈ Finset.Ioc K N, 1 / (n : ℝ) ^ 2) ≤ 1 / (K : ℝ) - 1 / (N : ℝ) := by
  simpa only [one_div] using
    (sum_Ioc_inv_sq_le_sub (α := ℝ) (k := K) (n := N) (Nat.ne_of_gt hK) hKN)

theorem filtered_reciprocal_bound (P : Nat → Prop) [DecidablePred P]
    {K N : Nat} (hK : 0 < K) :
    (∑ n ∈ (range (N + 1)).filter P, 1 / (n : ℝ) ^ 2) ≤
      (∑ n ∈ (range (K + 1)).filter P, 1 / (n : ℝ) ^ 2) + 1 / (K : ℝ) := by
  have hsub : (range (N + 1)).filter P ⊆
      ((range (K + 1)).filter P) ∪ Finset.Ioc K N := by
    intro n hn
    have hnp := (mem_filter.mp hn).2
    have hnN := mem_range.mp (mem_filter.mp hn).1
    by_cases hnK : n ≤ K
    · exact mem_union_left _
        (mem_filter.mpr ⟨mem_range.mpr (by omega), hnp⟩)
    · exact mem_union_right _ (mem_Ioc.mpr ⟨by omega, by omega⟩)
  have hdis : Disjoint ((range (K + 1)).filter P) (Finset.Ioc K N) := by
    apply disjoint_left.mpr
    intro n hn hn'
    have h1 := mem_range.mp (mem_filter.mp hn).1
    have h2 := (mem_Ioc.mp hn').1
    omega
  have hsum := sum_le_sum_of_subset_of_nonneg hsub
    (fun n _ _ => by positivity : ∀ n ∈
      ((range (K + 1)).filter P) ∪ Finset.Ioc K N,
      n ∉ (range (N + 1)).filter P → 0 ≤ 1 / (n : ℝ) ^ 2)
  rw [sum_union hdis] at hsum
  have htail : (∑ n ∈ Finset.Ioc K N, 1 / (n : ℝ) ^ 2) ≤ 1 / (K : ℝ) := by
    by_cases hKN : K ≤ N
    · have ht := reciprocal_square_tail hK hKN
      have hpos : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
      linarith
    · have hempty : Finset.Ioc K N = ∅ := Finset.Ioc_eq_empty (by omega)
      rw [hempty, sum_empty]
      positivity
  linarith

theorem prime_reciprocal_B (N : Nat) :
    (∑ p ∈ (range (N + 1)).filter (fun p => p.Prime ∧ p ≠ 2 ∧ p ≠ 5),
      1 / (p : ℝ) ^ 2) ≤ 1 / 6 := by
  have hsmall :
      (∑ p ∈ (range (256 + 1)).filter (fun p => p.Prime ∧ p ≠ 2 ∧ p ≠ 5),
        1 / (p : ℝ) ^ 2) + 1 / 256 ≤ 1 / 6 := by
    exact cast_reciprocal _ 256 6 small_B
  exact (filtered_reciprocal_bound (fun p => p.Prime ∧ p ≠ 2 ∧ p ≠ 5)
    (N := N) (by decide : 0 < 256)).trans hsmall

theorem prime_reciprocal_V (N : Nat) :
    (∑ p ∈ (range (N + 1)).filter (fun p => p.Prime ∧ p % 4 = 1 ∧ p ≠ 5),
      1 / (p : ℝ) ^ 2) ≤ 1 / 66 := by
  have hsmall :
      (∑ p ∈ (range (1024 + 1)).filter (fun p => p.Prime ∧ p % 4 = 1 ∧ p ≠ 5),
        1 / (p : ℝ) ^ 2) + 1 / 1024 ≤ 1 / 66 := by
    exact cast_reciprocal _ 1024 66 small_V
  exact (filtered_reciprocal_bound (fun p => p.Prime ∧ p % 4 = 1 ∧ p ≠ 5)
    (N := N) (by decide : 0 < 1024)).trans hsmall

abbrev count (N : Nat) (P : Nat → Prop) [DecidablePred P] : Nat :=
  ((Finset.Icc 1 N).filter P).card

abbrev badCount (N : Nat) (P : Nat → Prop) [DecidablePred P] (b : Nat) : Nat :=
  count N (fun a => P a ∧ ¬ Squarefree (a * b + 1))

abbrev vCount (N : Nat) (P : Nat → Prop) [DecidablePred P] : Nat :=
  count N (fun a => P a ∧ ¬ Squarefree (a * a + 1))

abbrev star (a : Nat) : Prop := a % 25 ≠ 7 ∧ a % 25 ≠ 18

abbrev cell (s r a : Nat) : Prop := a % 25 = s ∧ a % 4 = r

theorem count_mono {N : Nat} {P Q : Nat → Prop} [DecidablePred P] [DecidablePred Q]
    (h : ∀ a, P a → Q a) : count N P ≤ count N Q := by
  apply card_le_card
  intro a ha
  exact mem_filter.mpr ⟨(mem_filter.mp ha).1, h a (mem_filter.mp ha).2⟩

theorem count_or_le (N : Nat) (P Q : Nat → Prop) [DecidablePred P] [DecidablePred Q] :
    count N (fun a => P a ∨ Q a) ≤ count N P + count N Q := by
  unfold count
  rw [filter_or]
  exact card_union_le _ _

theorem bad_mono {N b : Nat} {P Q : Nat → Prop} [DecidablePred P] [DecidablePred Q]
    (h : ∀ a, P a → Q a) : badCount N P b ≤ badCount N Q b :=
  count_mono (fun a ha => ⟨h a ha.1, ha.2⟩)

theorem bad_or_le (N b : Nat) (P Q : Nat → Prop) [DecidablePred P] [DecidablePred Q] :
    badCount N (fun a => P a ∨ Q a) b ≤ badCount N P b + badCount N Q b := by
  simpa only [badCount, or_and_right] using
    count_or_le N (fun a => P a ∧ ¬ Squarefree (a * b + 1))
      (fun a => Q a ∧ ¬ Squarefree (a * b + 1))

theorem nonsquarefree_prime {n : Nat} (hn : ¬ Squarefree n) :
    ∃ p : Nat, p.Prime ∧ p ^ 2 ∣ n := by
  rw [Nat.squarefree_iff_prime_squarefree] at hn
  push_neg at hn
  simpa only [pow_two] using hn

theorem prime_square_le {p a b N : Nat} (hN : 1 ≤ N) (ha : a ≤ N) (hb : b ≤ N)
    (hd : p ^ 2 ∣ a * b + 1) : p ≤ N := by
  have hle := Nat.le_of_dvd (by omega : 0 < a * b + 1) hd
  by_contra hn
  have hNP : N + 1 ≤ p := by omega
  have hs := Nat.pow_le_pow_left hNP 2
  have hab := Nat.mul_le_mul ha hb
  nlinarith

theorem filtered_prime_card_le (N : Nat) (P : Nat → Prop) [DecidablePred P]
    (hp : ∀ p, P p → p.Prime) :
    (((range (N + 1)).filter P).card : ℝ) ≤ Nat.primeCounting N := by
  have hsub : (range (N + 1)).filter P ⊆ Nat.primesLE N := by
    intro p hp'
    have hpm := mem_filter.mp hp'
    have hn := mem_range.mp hpm.1
    exact Nat.mem_primesLE.mpr ⟨by omega, hp p hpm.2⟩
  have hc := card_le_card hsub
  rw [Nat.primesLE_card_eq_primeCounting] at hc
  exact_mod_cast hc

theorem sum_ratio (S : Finset Nat) (N M : Nat) :
    (∑ p ∈ S, ((N : ℝ) / (M * p ^ 2 : Nat) + 1)) =
      ((N : ℝ) / M) * (∑ p ∈ S, 1 / (p : ℝ) ^ 2) + S.card := by
  simp only [Nat.cast_mul, Nat.cast_pow, div_mul_eq_div_div, div_eq_mul_inv, one_mul]
  rw [sum_add_distrib, ← mul_sum]
  simp
  rw [← sum_mul]
  ring

theorem bad_bound {N M b : Nat} (hN : 1 ≤ N) (hb : b ≤ N) (hM : 0 < M)
    (P : Nat → Prop) [DecidablePred P]
    (hsame : ∀ a, P a → ∀ c, P c → Nat.ModEq M a c)
    (hcop : ∀ p : Nat, p.Prime → p ≠ 2 → p ≠ 5 → M.Coprime (p ^ 2))
    (h4 : ∀ a, P a → ¬ 4 ∣ a * b + 1)
    (h25 : ∀ a, P a → ¬ 25 ∣ a * b + 1) :
    (badCount N P b : ℝ) ≤ (N : ℝ) / (6 * M) + Nat.primeCounting N := by
  classical
  let S := (range (N + 1)).filter (fun p => p.Prime ∧ p ≠ 2 ∧ p ≠ 5)
  let T (p : Nat) := (Finset.Icc 1 N).filter (fun a => P a ∧ p ^ 2 ∣ a * b + 1)
  have hsub : (Finset.Icc 1 N).filter (fun a => P a ∧ ¬ Squarefree (a * b + 1)) ⊆
      S.biUnion T := by
    intro a ha
    have ham := mem_filter.mp ha
    obtain ⟨p, hp, hd⟩ := nonsquarefree_prime ham.2.2
    have hpN := prime_square_le hN (mem_Icc.mp ham.1).2 hb hd
    have hp2 : p ≠ 2 := by intro he; subst p; exact h4 a ham.2.1 (by simpa using hd)
    have hp5 : p ≠ 5 := by intro he; subst p; exact h25 a ham.2.1 (by simpa using hd)
    apply mem_biUnion.mpr
    refine ⟨p, mem_filter.mpr ⟨mem_range.mpr (by omega), hp, hp2, hp5⟩, ?_⟩
    exact mem_filter.mpr ⟨ham.1, ham.2.1, hd⟩
  have hnat : badCount N P b ≤ ∑ p ∈ S, (T p).card :=
    (card_le_card hsub).trans card_biUnion_le
  have hreal : (badCount N P b : ℝ) ≤ ∑ p ∈ S, ((T p).card : ℝ) :=
    mod_cast hnat
  have hterm : ∀ p ∈ S, ((T p).card : ℝ) ≤ (N : ℝ) / (M * p ^ 2 : Nat) + 1 := by
    intro p hp'
    have hpm := (mem_filter.mp hp').2
    apply one_class_bound (Nat.mul_pos hM (pow_pos hpm.1.pos 2))
    · intro a ha
      exact (mem_Icc.mp (mem_filter.mp ha).1).2
    · intro a ha c hc
      have ham := (mem_filter.mp ha).2
      have hcm := (mem_filter.mp hc).2
      exact (Nat.modEq_and_modEq_iff_modEq_mul (hcop p hpm.1 hpm.2.1 hpm.2.2)).mp
        ⟨hsame a ham.1 c hcm.1, linear_same hpm.1 ham.2 hcm.2⟩
  have hc : (S.card : ℝ) ≤ Nat.primeCounting N :=
    filtered_prime_card_le N _ (fun _ h => h.1)
  have hs : (∑ p ∈ S, 1 / (p : ℝ) ^ 2) ≤ 1 / 6 := prime_reciprocal_B N
  calc
    (badCount N P b : ℝ) ≤ ∑ p ∈ S, ((T p).card : ℝ) := hreal
    _ ≤ ∑ p ∈ S, ((N : ℝ) / (M * p ^ 2 : Nat) + 1) := sum_le_sum hterm
    _ = ((N : ℝ) / M) * (∑ p ∈ S, 1 / (p : ℝ) ^ 2) + S.card := sum_ratio S N M
    _ ≤ ((N : ℝ) / M) * (1 / 6) + Nat.primeCounting N := by
      exact add_le_add (mul_le_mul_of_nonneg_left hs (by positivity)) hc
    _ = (N : ℝ) / (6 * M) + Nat.primeCounting N := by ring

theorem mod4_same {a b r : Nat} (ha : a % 4 = r) (hb : b % 4 = r)
    (hr : r = 1 ∨ r = 3) : ¬ 4 ∣ a * b + 1 := by
  intro hd
  have hz := Nat.mod_eq_zero_of_dvd hd
  rw [Nat.add_mod, Nat.mul_mod, ha, hb] at hz
  rcases hr with rfl | rfl <;> norm_num at hz

theorem mod4_even_left {a b : Nat} (ha : a % 2 = 0) : ¬ 4 ∣ a * b + 1 := by
  intro hd
  have hd2 : 2 ∣ a * b + 1 := dvd_trans (by decide : 2 ∣ 4) hd
  have hz := Nat.mod_eq_zero_of_dvd hd2
  simp [Nat.add_mod, Nat.mul_mod, ha] at hz

theorem mod4_even_right {a b : Nat} (hb : b % 2 = 0) : ¬ 4 ∣ a * b + 1 := by
  simpa [mul_comm] using (mod4_even_left (b := a) hb)

theorem mod25_square {a : Nat} (ha : star a) : ¬ 25 ∣ a * a + 1 := by
  have hfinite : ∀ r : Fin 25, (r.val * r.val + 1) % 25 = 0 → r.val = 7 ∨ r.val = 18 := by
    decide +kernel
  intro hd
  have hz := Nat.mod_eq_zero_of_dvd hd
  have hs : (a % 25) = 7 ∨ (a % 25) = 18 :=
    hfinite ⟨a % 25, Nat.mod_lt _ (by decide)⟩ (by simpa [Nat.add_mod, Nat.mul_mod] using hz)
  exact hs.elim ha.1 ha.2

theorem mod25_star {a b : Nat} (ha : a % 25 = 7 ∨ a % 25 = 18) (hb : star b) :
    ¬ 25 ∣ a * b + 1 := by
  have hfinite : ∀ r s : Fin 25, (r.val = 7 ∨ r.val = 18) →
      (r.val * s.val + 1) % 25 = 0 → s.val = 7 ∨ s.val = 18 := by decide +kernel
  intro hd
  have hz := Nat.mod_eq_zero_of_dvd hd
  have hs := hfinite ⟨a % 25, Nat.mod_lt _ (by decide)⟩
    ⟨b % 25, Nat.mod_lt _ (by decide)⟩ ha (by simpa [Nat.add_mod, Nat.mul_mod] using hz)
  exact hs.elim hb.1 hb.2

theorem mod25_opposite {a b : Nat}
    (h : (a % 25 = 7 ∧ b % 25 = 18) ∨ (a % 25 = 18 ∧ b % 25 = 7)) :
    ¬ 25 ∣ a * b + 1 := by
  intro hd
  have hz := Nat.mod_eq_zero_of_dvd hd
  rw [Nat.add_mod, Nat.mul_mod] at hz
  rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rw [ha, hb] at hz <;> norm_num at hz

theorem root_prime_mod4 {p a : Nat} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : p ^ 2 ∣ a ^ 2 + 1) : p % 4 = 1 := by
  letI : Fact p.Prime := ⟨hp⟩
  have hdp : p ∣ a ^ 2 + 1 := (dvd_pow_self p (by decide : 2 ≠ 0)).trans hd
  have hz : (a : ZMod p) ^ 2 + 1 = 0 := by
    have hz' : ((a ^ 2 + 1 : Nat) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdp
    simpa using hz'
  have hne := ZMod.mod_four_ne_three_of_sq_eq_neg_one (y := (a : ZMod p)) (by linear_combination hz)
  have hodd := hp.eq_two_or_odd.resolve_left hp2
  have hmod := Nat.mod_mod_of_dvd p (by decide : 2 ∣ 4)
  have hlt := Nat.mod_lt p (by decide : 0 < 4)
  omega

theorem v_bound {N r : Nat} (hN : 1 ≤ N) (hr : r = 1 ∨ r = 3) :
    (vCount N (fun a => star a ∧ a % 4 = r) : ℝ) ≤
      (N : ℝ) / 132 + 2 * Nat.primeCounting N := by
  classical
  let S := (range (N + 1)).filter (fun p => p.Prime ∧ p % 4 = 1 ∧ p ≠ 5)
  let T (p : Nat) := (Finset.Icc 1 N).filter (fun a => a % 4 = r ∧ p ^ 2 ∣ a ^ 2 + 1)
  have hsub : (Finset.Icc 1 N).filter
      (fun a => (star a ∧ a % 4 = r) ∧ ¬ Squarefree (a * a + 1)) ⊆ S.biUnion T := by
    intro a ha
    have ham := mem_filter.mp ha
    obtain ⟨p, hp, hd⟩ := nonsquarefree_prime ham.2.2
    have hdp : p ^ 2 ∣ a ^ 2 + 1 := by simpa [pow_two] using hd
    have haN := (mem_Icc.mp ham.1).2
    have hpN := prime_square_le hN haN haN hd
    have hp2 : p ≠ 2 := by
      intro he
      subst p
      exact mod4_same ham.2.1.2 ham.2.1.2 hr (by simpa using hd)
    have hp5 : p ≠ 5 := by
      intro he
      subst p
      exact mod25_square ham.2.1.1 (by simpa using hd)
    have hp4 := root_prime_mod4 hp hp2 hdp
    apply mem_biUnion.mpr
    refine ⟨p, mem_filter.mpr ⟨mem_range.mpr (by omega), hp, hp4, hp5⟩, ?_⟩
    exact mem_filter.mpr ⟨ham.1, ham.2.1.2, hdp⟩
  have hn : vCount N (fun a => star a ∧ a % 4 = r) ≤ ∑ p ∈ S, (T p).card :=
    (card_le_card hsub).trans card_biUnion_le
  have hreal : (vCount N (fun a => star a ∧ a % 4 = r) : ℝ) ≤
      ∑ p ∈ S, ((T p).card : ℝ) := mod_cast hn
  have hterm : ∀ p ∈ S, ((T p).card : ℝ) ≤
      2 * ((N : ℝ) / (4 * p ^ 2 : Nat) + 1) := by
    intro p hp'
    have hpm := (mem_filter.mp hp').2
    have hp2 : p ≠ 2 := by intro he; subst p; norm_num at hpm
    exact root_class_bound hpm.1 hp2
  have hc : (S.card : ℝ) ≤ Nat.primeCounting N :=
    filtered_prime_card_le N _ (fun _ h => h.1)
  have hs : (∑ p ∈ S, 1 / (p : ℝ) ^ 2) ≤ 1 / 66 := prime_reciprocal_V N
  calc
    (vCount N (fun a => star a ∧ a % 4 = r) : ℝ) ≤
        ∑ p ∈ S, ((T p).card : ℝ) := hreal
    _ ≤ ∑ p ∈ S, 2 * ((N : ℝ) / (4 * p ^ 2 : Nat) + 1) := sum_le_sum hterm
    _ = 2 * (((N : ℝ) / 4) * (∑ p ∈ S, 1 / (p : ℝ) ^ 2) + S.card) := by
      rw [← mul_sum, sum_ratio]
      norm_num
    _ ≤ 2 * (((N : ℝ) / 4) * (1 / 66) + Nat.primeCounting N) := by
      gcongr
    _ = (N : ℝ) / 132 + 2 * Nat.primeCounting N := by ring

theorem coprime25 {p : Nat} (hp : p.Prime) (hp5 : p ≠ 5) :
    (25 : Nat).Coprime (p ^ 2) := by
  have hpc : p.Coprime 5 := hp.coprime_iff_not_dvd.mpr (by
    intro hd
    rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp hd with h | h
    · exact hp.ne_one h
    · exact hp5 h)
  simpa using (hpc.symm.pow_left 2).pow_right 2

theorem coprime100 {p : Nat} (hp : p.Prime) (hp2 : p ≠ 2) (hp5 : p ≠ 5) :
    (100 : Nat).Coprime (p ^ 2) := by
  have hpc : p.Coprime 2 := hp.coprime_iff_not_dvd.mpr (by
    intro hd
    rcases (Nat.dvd_prime Nat.prime_two).mp hd with h | h
    · exact hp.ne_one h
    · exact hp2 h)
  have h2 : (4 : Nat).Coprime (p ^ 2) := by
    simpa using (hpc.symm.pow_left 2).pow_right 2
  simpa using h2.mul (coprime25 hp hp5)

theorem cell_same {s r a c : Nat} (ha : cell s r a) (hc : cell s r c) :
    Nat.ModEq 100 a c := by
  exact (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 25 4)).mp
    ⟨ha.1.trans hc.1.symm, ha.2.trans hc.2.symm⟩

theorem cell_count_bound (N s r : Nat) :
    (count N (cell s r) : ℝ) ≤ (N : ℝ) / 100 + 1 := by
  apply one_class_bound (by decide : 0 < 100)
  · intro a ha
    exact (mem_Icc.mp (mem_filter.mp ha).1).2
  · intro a ha c hc
    exact cell_same (mem_filter.mp ha).2 (mem_filter.mp hc).2

theorem cell_bad_bound {N b s c r : Nat} (hN : 1 ≤ N) (hb : b ≤ N)
    (hstar : star b) (hb4 : b % 4 = r) (hr : r = 1 ∨ r = 3)
    (hs : s = 7 ∨ s = 18) (hc : c = r ∨ c = 0 ∨ c = 2) :
    (badCount N (cell s c) b : ℝ) ≤ (N : ℝ) / 600 + Nat.primeCounting N := by
  have h4 : ∀ a, cell s c a → ¬ 4 ∣ a * b + 1 := by
    intro a ha
    rcases hc with h | h | h
    · exact mod4_same (ha.2.trans h) hb4 hr
    · apply mod4_even_left
      have hm := Nat.mod_mod_of_dvd a (by decide : 2 ∣ 4)
      have hac : a % 4 = 0 := ha.2.trans h
      omega
    · apply mod4_even_left
      have hm := Nat.mod_mod_of_dvd a (by decide : 2 ∣ 4)
      have hac : a % 4 = 2 := ha.2.trans h
      omega
  have h25 : ∀ a, cell s c a → ¬ 25 ∣ a * b + 1 := by
    intro a ha
    apply mod25_star _ hstar
    rcases hs with h | h
    · exact Or.inl (ha.1.trans h)
    · exact Or.inr (ha.1.trans h)
  have h := bad_bound hN hb (by decide : 0 < 100) (cell s c)
    (fun _ ha _ hc => cell_same ha hc) (fun _ hp hp2 hp5 => coprime100 hp hp2 hp5) h4 h25
  norm_num at h
  exact h

theorem mod25_bad_bound {N b s t : Nat} (hN : 1 ≤ N) (hb : b ≤ N)
    (hb2 : b % 2 = 0) (hb25 : b % 25 = t)
    (hst : (s = 7 ∧ t = 18) ∨ (s = 18 ∧ t = 7)) :
    (badCount N (fun a => a % 25 = s) b : ℝ) ≤
      (N : ℝ) / 150 + Nat.primeCounting N := by
  have h25 : ∀ a, a % 25 = s → ¬ 25 ∣ a * b + 1 := by
    intro a ha
    apply mod25_opposite
    rcases hst with ⟨hs, ht⟩ | ⟨hs, ht⟩
    · exact Or.inl ⟨ha.trans hs, hb25.trans ht⟩
    · exact Or.inr ⟨ha.trans hs, hb25.trans ht⟩
  have h := bad_bound hN hb (by decide : 0 < 25) (fun a => a % 25 = s)
    (fun _ ha _ hc => ha.trans hc.symm) (fun _ hp _ hp5 => coprime25 hp hp5)
    (fun _ _ => mod4_even_right hb2) h25
  norm_num at h
  exact h

theorem class7_lower (N : Nat) :
    (N : ℝ) / 25 - 1 ≤ (count N (fun a => a % 25 = 7) : ℝ) := by
  let S := (range (N / 25)).image (fun k => 25 * k + 7)
  have hsub : S ⊆ (Finset.Icc 1 N).filter (fun a => a % 25 = 7) := by
    intro a ha
    obtain ⟨k, hk, rfl⟩ := mem_image.mp ha
    have hk' := mem_range.mp hk
    have hmul := Nat.mul_le_mul_left 25 (Nat.succ_le_of_lt hk')
    have hdiv := Nat.mul_div_le N 25
    apply mem_filter.mpr
    refine ⟨mem_Icc.mpr ⟨by omega, by nlinarith⟩, ?_⟩
    omega
  have hinj : Function.Injective (fun k : Nat => 25 * k + 7) := by
    intro a b hab
    change 25 * a + 7 = 25 * b + 7 at hab
    omega
  have hc : N / 25 ≤ count N (fun a => a % 25 = 7) := by
    calc
      N / 25 = S.card := by simp only [S, card_image_of_injective _ hinj, card_range]
      _ ≤ _ := card_le_card hsub
  have hcr : ((N / 25 : Nat) : ℝ) ≤ (count N (fun a => a % 25 = 7) : ℝ) := mod_cast hc
  have he : ((N % 25 : Nat) : ℝ) + 25 * ((N / 25 : Nat) : ℝ) = N := by
    exact_mod_cast Nat.mod_add_div N 25
  have hm : ((N % 25 : Nat) : ℝ) < 25 := by
    exact_mod_cast Nat.mod_lt N (by decide : 0 < 25)
  linarith

theorem two_cells_count (N r : Nat) :
    (count N (fun a => (a % 25 = 7 ∨ a % 25 = 18) ∧ a % 4 = r) : ℝ) ≤
      (N : ℝ) / 50 + 2 := by
  have hm : count N (fun a => (a % 25 = 7 ∨ a % 25 = 18) ∧ a % 4 = r) ≤
      count N (fun a => cell 7 r a ∨ cell 18 r a) := by
    apply count_mono
    intro a ha
    exact ha.1.elim (fun h => Or.inl ⟨h, ha.2⟩) (fun h => Or.inr ⟨h, ha.2⟩)
  have hc := hm.trans (count_or_le N (cell 7 r) (cell 18 r))
  have hcr :
      (count N (fun a => (a % 25 = 7 ∨ a % 25 = 18) ∧ a % 4 = r) : ℝ) ≤
      (count N (cell 7 r) : ℝ) + count N (cell 18 r) := mod_cast hc
  linarith [cell_count_bound N 7 r, cell_count_bound N 18 r]

theorem two_cells_bad {N b r : Nat} (hN : 1 ≤ N) (hb : b ≤ N)
    (hstar : star b) (hb4 : b % 4 = r) (hr : r = 1 ∨ r = 3) :
    (badCount N (fun a => (a % 25 = 7 ∨ a % 25 = 18) ∧ a % 4 = r) b : ℝ) ≤
      (N : ℝ) / 300 + 2 * Nat.primeCounting N := by
  have hm : badCount N (fun a => (a % 25 = 7 ∨ a % 25 = 18) ∧ a % 4 = r) b ≤
      badCount N (fun a => cell 7 r a ∨ cell 18 r a) b := by
    apply bad_mono
    intro a ha
    exact ha.1.elim (fun h => Or.inl ⟨h, ha.2⟩) (fun h => Or.inr ⟨h, ha.2⟩)
  have hc := hm.trans (bad_or_le N b (cell 7 r) (cell 18 r))
  have hcr :
      (badCount N (fun a => (a % 25 = 7 ∨ a % 25 = 18) ∧ a % 4 = r) b : ℝ) ≤
      (badCount N (cell 7 r) b : ℝ) + badCount N (cell 18 r) b := mod_cast hc
  have h7 := cell_bad_bound hN hb hstar hb4 hr (s := 7) (c := r)
    (Or.inl rfl) (Or.inl rfl)
  have h18 := cell_bad_bound hN hb hstar hb4 hr (s := 18) (c := r)
    (Or.inr rfl) (Or.inl rfl)
  linarith

theorem three_cells_bad {N b s r : Nat} (hN : 1 ≤ N) (hb : b ≤ N)
    (hstar : star b) (hb4 : b % 4 = r) (hr : r = 1 ∨ r = 3) (hs : s = 7 ∨ s = 18) :
    (badCount N (fun a => a % 25 = s ∧ (a % 4 = r ∨ a % 2 = 0)) b : ℝ) ≤
      (N : ℝ) / 200 + 3 * Nat.primeCounting N := by
  have hm : badCount N (fun a => a % 25 = s ∧ (a % 4 = r ∨ a % 2 = 0)) b ≤
      badCount N (fun a => cell s r a ∨ cell s 0 a ∨ cell s 2 a) b := by
    apply bad_mono
    intro a ha
    rcases ha.2 with h | h
    · exact Or.inl ⟨ha.1, h⟩
    · have hmod := Nat.mod_mod_of_dvd a (by decide : 2 ∣ 4)
      have hlt := Nat.mod_lt a (by decide : 0 < 4)
      have h02 : a % 4 = 0 ∨ a % 4 = 2 := by omega
      exact Or.inr (h02.elim (fun h => Or.inl ⟨ha.1, h⟩) (fun h => Or.inr ⟨ha.1, h⟩))
  have h1 := bad_or_le N b (cell s r) (fun a => cell s 0 a ∨ cell s 2 a)
  have h2 := bad_or_le N b (cell s 0) (cell s 2)
  have hc : badCount N (fun a => a % 25 = s ∧ (a % 4 = r ∨ a % 2 = 0)) b ≤
      badCount N (cell s r) b + badCount N (cell s 0) b + badCount N (cell s 2) b := by omega
  have hcr :
      (badCount N (fun a => a % 25 = s ∧ (a % 4 = r ∨ a % 2 = 0)) b : ℝ) ≤
      (badCount N (cell s r) b : ℝ) + badCount N (cell s 0) b + badCount N (cell s 2) b :=
    mod_cast hc
  have hR := cell_bad_bound hN hb hstar hb4 hr hs (c := r) (Or.inl rfl)
  have h0 := cell_bad_bound hN hb hstar hb4 hr hs (c := 0) (Or.inr (Or.inl rfl))
  have h2 := cell_bad_bound hN hb hstar hb4 hr hs (c := 2) (Or.inr (Or.inr rfl))
  linarith

theorem first_bound {N b r : Nat} (hN : 2 ^ 2300 ≤ N) (hb : b ≤ N)
    (hstar : star b) (hb4 : b % 4 = r) (hr : r = 1 ∨ r = 3) :
    count N (fun a => (a % 25 = 7 ∨ a % 25 = 18) ∧ a % 4 = 4 - r) +
    badCount N (fun a => (a % 25 = 7 ∨ a % 25 = 18) ∧ a % 4 = r) b +
    vCount N (fun a => star a ∧ a % 4 = r) ≤ count N (fun a => a % 25 = 7) := by
  have hN1 : 1 ≤ N := (by decide : 1 ≤ 65550 ^ 2).trans (large_N hN)
  have hmin : (10000 : ℝ) ≤ N := by
    exact_mod_cast ((by decide : 10000 ≤ 65550 ^ 2).trans (large_N hN))
  have hc := two_cells_count N (4 - r)
  have hbad := two_cells_bad hN1 hb hstar hb4 hr
  have hv := v_bound hN1 hr
  have hlo := class7_lower N
  have hpi := prime_count_bound hN
  apply (Nat.cast_le (α := ℝ)).mp
  push_cast
  linarith only [hc, hbad, hv, hlo, hpi, hmin]

theorem mixed_bound {N b b' r s t : Nat} (hN : 2 ^ 2300 ≤ N) (hb : b ≤ N) (hb' : b' ≤ N)
    (hstar : star b) (hb4 : b % 4 = r) (hr : r = 1 ∨ r = 3)
    (hb'25 : b' % 25 = s) (hb'2 : b' % 2 = 0)
    (hst : (s = 7 ∧ t = 18) ∨ (s = 18 ∧ t = 7)) :
    count N (fun a => a % 25 = s ∧ a % 4 = 4 - r) +
    badCount N (fun a => a % 25 = s ∧ (a % 4 = r ∨ a % 2 = 0)) b +
    badCount N (fun a => a % 25 = t) b' +
    vCount N (fun a => star a ∧ a % 4 = r) ≤ count N (fun a => a % 25 = 7) := by
  have hN1 : 1 ≤ N := (by decide : 1 ≤ 65550 ^ 2).trans (large_N hN)
  have hmin : (10000 : ℝ) ≤ N := by
    exact_mod_cast ((by decide : 10000 ≤ 65550 ^ 2).trans (large_N hN))
  have hs : s = 7 ∨ s = 18 := hst.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
  have hts : (t = 7 ∧ s = 18) ∨ (t = 18 ∧ s = 7) :=
    hst.elim (fun h => Or.inr ⟨h.2, h.1⟩) (fun h => Or.inl ⟨h.2, h.1⟩)
  have hc := cell_count_bound N s (4 - r)
  have hbad := three_cells_bad hN1 hb hstar hb4 hr hs
  have hother := mod25_bad_bound hN1 hb' hb'2 hb'25 hts
  have hv := v_bound hN1 hr
  have hlo := class7_lower N
  have hpi := prime_count_bound hN
  apply (Nat.cast_le (α := ℝ)).mp
  push_cast
  linarith only [hc, hbad, hother, hv, hlo, hpi, hmin]

end M6Squarefree848

theorem OMA.solution : OMA.R_Erdos848_erdos_848_R1_H2_R1_H2_R1_H4_R1.H3 := by
  classical
  intro N hN
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro b r hb hstar hb4 hr
    exact M6Squarefree848.first_bound hN (Finset.mem_Icc.mp hb.1).2 hstar hb4 hr
  · intro b b' r hb hstar hb4 hr hb' hb'25 hb'2
    exact M6Squarefree848.mixed_bound hN (Finset.mem_Icc.mp hb.1).2
      (Finset.mem_Icc.mp hb'.1).2 hstar hb4 hr hb'25 hb'2 (Or.inl ⟨rfl, rfl⟩)
  · intro b b' r hb hstar hb4 hr hb' hb'25 hb'2
    exact M6Squarefree848.mixed_bound hN (Finset.mem_Icc.mp hb.1).2
      (Finset.mem_Icc.mp hb'.1).2 hstar hb4 hr hb'25 hb'2 (Or.inr ⟨rfl, rfl⟩)
