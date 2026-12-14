import OMAStatements.S_erdos_432
import Mathlib

/-!
# Erdős Problem 432: proof of the three recorded bounds

The mathematics follows the manuscript of S. Lee (https://github.com/lsngchl/Erdos432):
(1) each element of `A + B` is sent to its least prime factor; (2) a coprime grid is grown
one row and one column at a time, each new entry avoiding a residue class modulo every prime of
a controlling product; (3) blocks of rows are inserted, found by a lower-bound sieve at a fixed
power level, built here from Bonferroni inequalities applied block by block over dyadic ranges
of primes, and thinned by a greedy independent set.
-/

open Finset
open scoped Pointwise

namespace E432

/-! Erdős 432, part (1): a pairwise coprime set of integers `≥ 2` has at most `π(x)` elements
in `[1, x]` (each element is sent to its least prime factor, injectively). -/



theorem ncard_le_primeCounting_of_pairwise_coprime (E : Set ℕ) (h2 : ∀ n ∈ E, 2 ≤ n)
    (hE : E.Pairwise Nat.Coprime) (x : ℕ) :
    (E ∩ Set.Icc 1 x).ncard ≤ Nat.primeCounting x := by
  rw [← Nat.primesLE_card_eq_primeCounting, ← Set.ncard_coe_finset]
  apply Set.ncard_le_ncard_of_injOn Nat.minFac
  · intro n hn
    have h := h2 n hn.1
    simp only [Finset.mem_coe, Nat.mem_primesLE]
    exact ⟨(Nat.minFac_le (by omega)).trans hn.2.2, Nat.minFac_prime (by omega)⟩
  · intro m hm n hn hmn
    by_contra hne
    have hc := hE hm.1 hn.1 hne
    have hp := Nat.minFac_prime (show m ≠ 1 by have := h2 m hm.1; omega)
    have h1 : m.minFac ∣ Nat.gcd m n :=
      Nat.dvd_gcd (Nat.minFac_dvd m) (by rw [hmn]; exact Nat.minFac_dvd n)
    rw [hc.gcd_eq_one] at h1
    exact hp.one_lt.ne' (Nat.dvd_one.mp h1)

theorem two_le_of_mem_add {A B : Set ℕ} (hA : 0 ∉ A) (hB : 0 ∉ B) {n : ℕ} (hn : n ∈ A + B) :
    2 ≤ n := by
  obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_add.mp hn
  have : a ≠ 0 := fun h => hA (h ▸ ha)
  have : b ≠ 0 := fun h => hB (h ▸ hb)
  omega

theorem part1 (A B : Set ℕ) (hA : 0 ∉ A) (hB : 0 ∉ B) (h : (A + B).Pairwise Nat.Coprime)
    (x : ℕ) : ((A + B) ∩ Set.Icc 1 x).ncard ≤ Nat.primeCounting x :=
  ncard_le_primeCounting_of_pairwise_coprime _ (fun _ hn => two_le_of_mem_add hA hB hn) h x


/-! Sieve lower bound (Bonferroni + CRT count) for Erdős 432 (2). Depends on Sieve1 content. -/

open Finset




/-- Truncated inclusion–exclusion with odd depth is a lower bound for the indicator of `E = ∅`. -/
theorem bonferroni_odd {β : Type*} (E : Finset β) (J : ℕ) (hJ : Odd J) :
    (∑ D ∈ E.powerset, (if D.card ≤ J then (-1 : ℤ) ^ D.card else 0)) ≤
      if E.card = 0 then 1 else 0 := by
  rw [sum_powerset_apply_card (fun m => if m ≤ J then (-1 : ℤ) ^ m else 0)]
  rcases Nat.eq_zero_or_pos E.card with h0 | hpos
  · rw [h0]; simp
  · rw [if_neg (by omega)]
    obtain ⟨r, hr⟩ : ∃ r, E.card = r + 1 := ⟨E.card - 1, by omega⟩
    rw [hr]
    have key : (∑ m ∈ range (r + 1 + 1), (r + 1).choose m •
        (if m ≤ J then (-1 : ℤ) ^ m else 0)) =
        ∑ m ∈ range (J + 1), ((-1) ^ m * ((r + 1).choose m : ℤ)) := by
      have h1 : (∑ m ∈ range (r + 1 + 1), (r + 1).choose m •
          (if m ≤ J then (-1 : ℤ) ^ m else 0)) =
          ∑ m ∈ range (r + J + 2), (r + 1).choose m • (if m ≤ J then (-1 : ℤ) ^ m else 0) := by
        apply sum_subset
        · intro x hx; simp only [mem_range] at hx ⊢; omega
        · intro x _ hx
          simp only [mem_range, not_lt] at hx
          rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
      have h2 : (∑ m ∈ range (J + 1), ((-1) ^ m * ((r + 1).choose m : ℤ))) =
          ∑ m ∈ range (r + J + 2), (r + 1).choose m • (if m ≤ J then (-1 : ℤ) ^ m else 0) := by
        apply sum_subset_zero_on_sdiff
        · intro x hx; simp only [mem_range] at hx ⊢; omega
        · intro x hx
          simp only [mem_sdiff, mem_range, not_lt] at hx
          rw [if_neg (by omega)]; simp
        · intro x hx
          simp only [mem_range] at hx
          rw [if_pos (by omega), nsmul_eq_mul]; ring
      rw [h1, h2]
    rw [key, Int.alternating_sum_range_choose_eq_choose, hJ.neg_one_pow]
    simp

/-- The residues modulo `∏ D` that satisfy the conditions `r % p ∈ Ω p` for `p ∈ D`. -/
def resSet (D : Finset ℕ) (Ω : ℕ → Finset ℕ) : Finset ℕ :=
  (range (∏ p ∈ D, p)).filter (fun r => ∀ p ∈ D, r % p ∈ Ω p)

theorem card_resSet (D : Finset ℕ) (Ω : ℕ → Finset ℕ) (hD : ∀ p ∈ D, p.Prime)
    (hΩ : ∀ p ∈ D, Ω p ⊆ range p) : (resSet D Ω).card = ∏ p ∈ D, (Ω p).card := by
  induction D using Finset.induction_on with
  | empty =>
    simp [resSet]
  | @insert a D ha ih =>
    have hDp : ∀ p ∈ D, p.Prime := fun p hp => hD p (mem_insert_of_mem hp)
    have hΩ' : ∀ p ∈ D, Ω p ⊆ range p := fun p hp => hΩ p (mem_insert_of_mem hp)
    have hap : a.Prime := hD a (mem_insert_self a D)
    set q := ∏ p ∈ D, p with hq
    have hq0 : q ≠ 0 := by
      rw [hq]; exact prod_ne_zero_iff.mpr fun p hp => (hDp p hp).ne_zero
    have hcop : q.Coprime a := by
      rw [hq]
      apply Nat.Coprime.prod_left
      intro p hp
      rw [Nat.coprime_primes (hDp p hp) hap]
      rintro rfl; exact ha hp
    rw [prod_insert ha, ← ih hDp hΩ', mul_comm, ← card_product]
    have hprod : ∏ p ∈ insert a D, p = q * a := by rw [prod_insert ha, mul_comm]
    apply card_nbij' (fun r => (r % q, r % a))
      (fun x => (Nat.chineseRemainder hcop x.1 x.2 : ℕ))
    · intro r hr
      simp only [resSet, coe_filter, Set.mem_ofPred_eq, mem_range, hprod] at hr
      simp only [coe_product, Set.mem_prod, resSet, coe_filter, Set.mem_ofPred_eq, mem_range]
      refine ⟨⟨Nat.mod_lt _ (Nat.pos_of_ne_zero hq0), fun p hp => ?_⟩, ?_⟩
      · rw [Nat.mod_mod_of_dvd _ (dvd_prod_of_mem _ hp)]
        exact hr.2 p (mem_insert_of_mem hp)
      · exact hr.2 a (mem_insert_self a D)
    · intro x hx
      simp only [coe_product, Set.mem_prod, resSet, coe_filter, Set.mem_ofPred_eq, mem_range] at hx
      obtain ⟨⟨hx1, hx2⟩, hx3⟩ := hx
      have hcr := (Nat.chineseRemainder hcop x.1 x.2).2
      simp only [resSet, coe_filter, Set.mem_ofPred_eq, mem_range, hprod]
      refine ⟨Nat.chineseRemainder_lt_mul hcop _ _ hq0 hap.ne_zero, fun p hp => ?_⟩
      rcases mem_insert.mp hp with rfl | hp
      · have := hcr.2
        unfold Nat.ModEq at this
        rw [this, Nat.mod_eq_of_lt (mem_range.mp (hΩ p (mem_insert_self _ _) hx3))]
        exact hx3
      · have h1 := hcr.1
        unfold Nat.ModEq at h1
        have hpq : p ∣ q := hq ▸ dvd_prod_of_mem _ hp
        have h2 : (Nat.chineseRemainder hcop x.1 x.2 : ℕ) % p = x.1 % p := by
          rw [← Nat.mod_mod_of_dvd _ hpq, h1, Nat.mod_mod_of_dvd _ hpq]
        rw [h2]; exact hx2 p hp
    · intro r hr
      simp only [resSet, coe_filter, Set.mem_ofPred_eq, mem_range, hprod] at hr
      have hcr := (Nat.chineseRemainder hcop (r % q) (r % a)).2
      have hm : (Nat.chineseRemainder hcop (r % q) (r % a) : ℕ) ≡ r [MOD q * a] := by
        rw [← Nat.modEq_and_modEq_iff_modEq_mul hcop]
        exact ⟨hcr.1.trans (Nat.mod_modEq r q), hcr.2.trans (Nat.mod_modEq r a)⟩
      exact Nat.ModEq.eq_of_lt_of_lt hm
        (Nat.chineseRemainder_lt_mul hcop _ _ hq0 hap.ne_zero) hr.1
    · intro x hx
      simp only [coe_product, Set.mem_prod, resSet, coe_filter, Set.mem_ofPred_eq, mem_range] at hx
      obtain ⟨⟨hx1, hx2⟩, hx3⟩ := hx
      have hcr := (Nat.chineseRemainder hcop x.1 x.2).2
      have h3 : x.2 < a := mem_range.mp (hΩ a (mem_insert_self _ _) hx3)
      ext
      · have := hcr.1; unfold Nat.ModEq at this
        show (Nat.chineseRemainder hcop x.1 x.2 : ℕ) % q = x.1
        rw [this, Nat.mod_eq_of_lt (hq ▸ hx1)]
      · have := hcr.2; unfold Nat.ModEq at this
        show (Nat.chineseRemainder hcop x.1 x.2 : ℕ) % a = x.2
        rw [this, Nat.mod_eq_of_lt h3]

/-- Number of `m < L` in a residue class modulo `q`: between `L / q` and `L / q + 1`. -/
theorem card_class (L q r : ℕ) (hq : 0 < q) (hr : r < q) :
    L / q ≤ ((range L).filter (fun m => m % q = r)).card ∧
      ((range L).filter (fun m => m % q = r)).card ≤ L / q + 1 := by
  have h : ((range L).filter (fun m => m % q = r)).card = L.count (· ≡ r [MOD q]) := by
    rw [Nat.count_eq_card_filter_range]
    congr 1
    apply filter_congr
    intro m _
    unfold Nat.ModEq
    rw [Nat.mod_eq_of_lt hr]
  rw [h, Nat.count_modEq_card _ hq]
  constructor
  · exact Nat.le_add_right _ _
  · split_ifs <;> omega


/-- Bonferroni summed over `m < L`. -/
theorem sieve_bonferroni (P : Finset ℕ) (Ω : ℕ → Finset ℕ) (L J : ℕ) (hJ : Odd J) :
    (∑ D ∈ P.powerset, (if D.card ≤ J then (-1 : ℤ) ^ D.card else 0) *
        (((range L).filter (fun m => ∀ p ∈ D, m % p ∈ Ω p)).card : ℤ)) ≤
      (((range L).filter (fun m => ∀ p ∈ P, m % p ∉ Ω p)).card : ℤ) := by
  simp_rw [card_filter, Nat.cast_sum, mul_sum]
  rw [sum_comm]
  apply sum_le_sum
  intro m _
  have h1 : (∑ D ∈ P.powerset, (if D.card ≤ J then (-1 : ℤ) ^ D.card else 0) *
      (((if ∀ p ∈ D, m % p ∈ Ω p then 1 else 0 : ℕ)) : ℤ)) =
      ∑ D ∈ (P.filter (fun p => m % p ∈ Ω p)).powerset,
        (if D.card ≤ J then (-1 : ℤ) ^ D.card else 0) := by
    rw [← sum_filter_add_sum_filter_not P.powerset (fun D => ∀ p ∈ D, m % p ∈ Ω p)]
    rw [sum_eq_zero (s := filter (fun D => ¬ ∀ p ∈ D, m % p ∈ Ω p) P.powerset)
      (fun D hD => by rw [(mem_filter.mp hD).2 |> if_neg]; simp), add_zero]
    have : filter (fun D => ∀ p ∈ D, m % p ∈ Ω p) P.powerset =
        (P.filter (fun p => m % p ∈ Ω p)).powerset := by
      ext D
      simp only [mem_filter, mem_powerset, subset_iff]
      constructor
      · rintro ⟨h1, h2⟩ p hp; exact ⟨h1 hp, h2 p hp⟩
      · intro h; exact ⟨fun p hp => (h hp).1, fun p hp => (h hp).2⟩
    rw [this]
    apply sum_congr rfl
    intro D hD
    have : ∀ p ∈ D, m % p ∈ Ω p := fun p hp => (mem_filter.mp (mem_powerset.mp hD hp)).2
    rw [if_pos this]; simp
  rw [h1]
  refine (bonferroni_odd _ J hJ).trans ?_
  split_ifs with h2 h3 h3
  · simp
  · exfalso; apply h3; intro p hp hpΩ
    rw [card_eq_zero, filter_eq_empty_iff] at h2; exact h2 hp hpΩ
  · simp
  · simp

/-- CRT counting: the number of `m < L` with `m % p ∈ Ω p` for all `p ∈ D`. -/
theorem count_D_bounds (D : Finset ℕ) (hD : ∀ p ∈ D, p.Prime) (Ω : ℕ → Finset ℕ)
    (hΩ : ∀ p ∈ D, Ω p ⊆ range p) (L : ℕ) :
    |((((range L).filter (fun m => ∀ p ∈ D, m % p ∈ Ω p)).card : ℕ) : ℝ) -
        L * ∏ p ∈ D, (((Ω p).card : ℝ) / p)| ≤ ∏ p ∈ D, ((Ω p).card : ℝ) := by
  set q := ∏ p ∈ D, p with hq
  have hq0 : 0 < q := prod_pos fun p hp => (hD p hp).pos
  set N := (range L).filter (fun m => ∀ p ∈ D, m % p ∈ Ω p)
  have hmaps : ∀ m ∈ N, m % q ∈ resSet D Ω := by
    intro m hm
    simp only [N, mem_filter] at hm
    simp only [resSet, mem_filter, mem_range]
    refine ⟨Nat.mod_lt _ hq0, fun p hp => ?_⟩
    rw [Nat.mod_mod_of_dvd _ (hq ▸ dvd_prod_of_mem _ hp)]; exact hm.2 p hp
  have hN : N.card = ∑ r ∈ resSet D Ω, ((range L).filter (fun m => m % q = r)).card := by
    rw [card_eq_sum_card_fiberwise hmaps]
    apply sum_congr rfl
    intro r hr
    congr 1
    ext m
    simp only [N, mem_filter, mem_range]
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩
      refine ⟨⟨h1, fun p hp => ?_⟩, h3⟩
      simp only [resSet, mem_filter] at hr
      rw [← Nat.mod_mod_of_dvd _ (hq ▸ dvd_prod_of_mem _ hp), h3]; exact hr.2 p hp
  have hR := card_resSet D Ω hD hΩ
  have hlo : (resSet D Ω).card * (L / q) ≤ N.card := by
    rw [hN, ← smul_eq_mul, ← sum_const]
    apply sum_le_sum; intro r hr
    have : r < q := by simp only [resSet, mem_filter, mem_range] at hr; exact hr.1
    exact (card_class L q r hq0 this).1
  have hhi : N.card ≤ (resSet D Ω).card * (L / q + 1) := by
    rw [hN, ← smul_eq_mul, ← sum_const]
    apply sum_le_sum; intro r hr
    have : r < q := by simp only [resSet, mem_filter, mem_range] at hr; exact hr.1
    exact (card_class L q r hq0 this).2
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq0
  have hmain : (L : ℝ) * ∏ p ∈ D, (((Ω p).card : ℝ) / p) =
      ((resSet D Ω).card : ℝ) * ((L : ℝ) / q) := by
    rw [hR, prod_div_distrib, hq]; push_cast; ring
  have hR' : (∏ p ∈ D, ((Ω p).card : ℝ)) = ((resSet D Ω).card : ℝ) := by
    rw [hR]; push_cast; rfl
  rw [hmain, hR']
  have hfl1 : ((L / q : ℕ) : ℝ) ≤ (L : ℝ) / q := Nat.cast_div_le
  have hfl2 : (L : ℝ) / q - 1 ≤ ((L / q : ℕ) : ℝ) := by
    have := Nat.lt_div_mul_add hq0 (a := L)
    rw [sub_le_iff_le_add, div_le_iff₀ hqR]
    have : (L : ℝ) < ((L / q : ℕ) : ℝ) * q + q := by exact_mod_cast this
    nlinarith
  have hlo' : ((resSet D Ω).card : ℝ) * ((L / q : ℕ) : ℝ) ≤ (N.card : ℝ) := by exact_mod_cast hlo
  have hhi' : (N.card : ℝ) ≤ ((resSet D Ω).card : ℝ) * (((L / q : ℕ) : ℝ) + 1) := by
    exact_mod_cast hhi
  have hRnn : (0 : ℝ) ≤ (resSet D Ω).card := Nat.cast_nonneg _
  rw [abs_le]; constructor <;> nlinarith

/-- The sieve lower bound with main term and error term separated. -/
theorem sieve_lower (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (Ω : ℕ → Finset ℕ)
    (hΩ : ∀ p ∈ P, Ω p ⊆ range p) (L J : ℕ) (hJ : Odd J) :
    (L : ℝ) * (∑ D ∈ P.powerset, (if D.card ≤ J then (-1 : ℝ) ^ D.card else 0) *
        ∏ p ∈ D, (((Ω p).card : ℝ) / p)) -
      ∑ D ∈ P.powerset, (if D.card ≤ J then ∏ p ∈ D, ((Ω p).card : ℝ) else 0) ≤
      (((range L).filter (fun m => ∀ p ∈ P, m % p ∉ Ω p)).card : ℝ) := by
  have hB := sieve_bonferroni P Ω L J hJ
  have hB' : (∑ D ∈ P.powerset, (if D.card ≤ J then (-1 : ℝ) ^ D.card else 0) *
        (((range L).filter (fun m => ∀ p ∈ D, m % p ∈ Ω p)).card : ℝ)) ≤
      (((range L).filter (fun m => ∀ p ∈ P, m % p ∉ Ω p)).card : ℝ) := by
    have := (Int.cast_le (R := ℝ)).mpr hB
    push_cast at this
    convert this using 2 with D _
  refine le_trans ?_ hB'
  rw [mul_sum, ← sum_sub_distrib]
  apply sum_le_sum
  intro D hD
  have hDP := mem_powerset.mp hD
  have hc := count_D_bounds D (fun p hp => hP p (hDP hp)) Ω (fun p hp => hΩ p (hDP hp)) L
  rw [abs_le] at hc
  split_ifs with hJD
  · rcases neg_one_pow_eq_or ℝ D.card with h | h <;> rw [h] <;> nlinarith [hc.1, hc.2]
  · simp


/-! Rankin-type bounds for the main and error terms of the truncated sieve. -/

open Finset


theorem sum_powerset_prod (P : Finset ℕ) (f : ℕ → ℝ) :
    ∑ D ∈ P.powerset, ∏ p ∈ D, f p = ∏ p ∈ P, (1 + f p) := by
  have := prod_add f (fun _ => (1 : ℝ)) P
  simp only [prod_const_one, mul_one] at this
  rw [← this]; apply prod_congr rfl; intro p _; ring

theorem prod_one_add_le_exp (P : Finset ℕ) (f : ℕ → ℝ) (hf : ∀ p ∈ P, 0 ≤ f p) :
    ∏ p ∈ P, (1 + f p) ≤ Real.exp (∑ p ∈ P, f p) := by
  rw [Real.exp_sum]
  apply prod_le_prod
  · intro p hp; linarith [hf p hp]
  · intro p _; linarith [Real.add_one_le_exp (f p)]

/-- Main term: the truncated alternating sum is at least `V - t^{-J} ∏ (1 + t w)`. -/
theorem main_term_lower (P : Finset ℕ) (w : ℕ → ℝ) (hw : ∀ p ∈ P, 0 ≤ w p) (J : ℕ)
    (t : ℝ) (ht : 1 ≤ t) :
    (∏ p ∈ P, (1 - w p)) - (∏ p ∈ P, (1 + t * w p)) / t ^ J ≤
      ∑ D ∈ P.powerset, (if D.card ≤ J then (-1 : ℝ) ^ D.card else 0) * ∏ p ∈ D, w p := by
  have hV : (∏ p ∈ P, (1 - w p)) = ∑ D ∈ P.powerset, (-1 : ℝ) ^ D.card * ∏ p ∈ D, w p := by
    rw [show (∏ p ∈ P, (1 - w p)) = ∏ p ∈ P, (1 + (-w p)) by
      apply prod_congr rfl; intro p _; ring, ← sum_powerset_prod]
    apply sum_congr rfl; intro D _
    rw [prod_neg]
  have hT : (∏ p ∈ P, (1 + t * w p)) = ∑ D ∈ P.powerset, t ^ D.card * ∏ p ∈ D, w p := by
    rw [← sum_powerset_prod]
    apply sum_congr rfl; intro D _
    rw [prod_mul_distrib, prod_const]
  have htJ : 0 < t ^ J := by positivity
  rw [hV, hT, sum_div, ← sum_sub_distrib]
  apply sum_le_sum
  intro D hD
  have hwD : 0 ≤ ∏ p ∈ D, w p := prod_nonneg fun p hp => hw p (mem_powerset.mp hD hp)
  set X := ∏ p ∈ D, w p
  split_ifs with h
  · have : 0 ≤ (t ^ D.card * X) / t ^ J := by positivity
    linarith
  · push Not at h
    have h1 : t ^ J ≤ t ^ D.card := pow_le_pow_right₀ ht h.le
    have h2 : X ≤ (t ^ D.card * X) / t ^ J := by
      rw [le_div_iff₀ htJ]
      nlinarith
    rcases neg_one_pow_eq_or ℝ D.card with h3 | h3 <;> rw [h3] <;> nlinarith

/-- Error term: `∑_{|D| ≤ J} ∏ a ≤ s^J ∏ (1 + a / s)` for `s ≥ 1`. -/
theorem error_term_upper (P : Finset ℕ) (a : ℕ → ℝ) (ha : ∀ p ∈ P, 0 ≤ a p) (J : ℕ)
    (s : ℝ) (hs : 1 ≤ s) :
    ∑ D ∈ P.powerset, (if D.card ≤ J then ∏ p ∈ D, a p else 0) ≤
      s ^ J * ∏ p ∈ P, (1 + a p / s) := by
  rw [← sum_powerset_prod, mul_sum]
  apply sum_le_sum
  intro D hD
  have haD : 0 ≤ ∏ p ∈ D, a p := prod_nonneg fun p hp => ha p (mem_powerset.mp hD hp)
  have hs0 : 0 < s := by linarith
  have hdiv : ∏ p ∈ D, (a p / s) = (∏ p ∈ D, a p) / s ^ D.card := by
    rw [prod_div_distrib, prod_const]
  rw [hdiv]
  split_ifs with h
  · have h1 : s ^ D.card ≤ s ^ J := pow_le_pow_right₀ hs h
    have hsD : 0 < s ^ D.card := by positivity
    rw [mul_div_assoc', le_div_iff₀ hsD]
    nlinarith
  · positivity


/-! Elementary Chebyshev-type bounds from `primorial_le_four_pow`. -/

open Finset


/-- The product of the primes in a set of primes `≤ y` is at most `4 ^ y`. -/
theorem prod_primes_le (S : Finset ℕ) (y : ℕ) (hS : ∀ p ∈ S, p.Prime ∧ p ≤ y) :
    ∏ p ∈ S, p ≤ 4 ^ y := by
  refine le_trans ?_ (primorial_le_four_pow y)
  rw [primorial_eq_prod_primesLE]
  apply Nat.le_of_dvd (primorial_pos y)
  apply prod_dvd_prod_of_subset
  intro p hp
  simp only [mem_filter, mem_range]; exact ⟨by have := (hS p hp).2; omega, (hS p hp).1⟩

/-- Primes in a dyadic block `(2^k, 2^(k+1)]`. -/
def dyBlock (k : ℕ) : Finset ℕ := (Ioc (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime

theorem dyBlock_card (k : ℕ) : k * (dyBlock k).card ≤ 2 ^ (k + 2) := by
  have h1 : (2 ^ k) ^ (dyBlock k).card ≤ ∏ p ∈ dyBlock k, p := by
    apply pow_card_le_prod
    intro p hp; simp only [dyBlock, mem_filter, mem_Ioc] at hp; omega
  have h2 : ∏ p ∈ dyBlock k, p ≤ 4 ^ (2 ^ (k + 1)) := by
    apply prod_primes_le
    intro p hp; simp only [dyBlock, mem_filter, mem_Ioc] at hp; exact ⟨hp.2, hp.1.2⟩
  have h3 : 2 ^ (k * (dyBlock k).card) ≤ 2 ^ (2 ^ (k + 2)) := by
    calc 2 ^ (k * (dyBlock k).card) = (2 ^ k) ^ (dyBlock k).card := by rw [pow_mul]
      _ ≤ 4 ^ (2 ^ (k + 1)) := h1.trans h2
      _ = 2 ^ (2 ^ (k + 2)) := by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]; congr 1; ring
  exact (Nat.pow_le_pow_iff_right (by norm_num)).mp h3

theorem dyBlock_recip (k : ℕ) (hk : 1 ≤ k) :
    ∑ p ∈ dyBlock k, (1 : ℝ) / p ≤ 4 / k := by
  have hc := dyBlock_card k
  have hb : ∀ p ∈ dyBlock k, (1 : ℝ) / p ≤ 1 / 2 ^ k := by
    intro p hp
    simp only [dyBlock, mem_filter, mem_Ioc] at hp
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast hp.1.1.le
  refine (sum_le_sum hb).trans ?_
  rw [sum_const, nsmul_eq_mul]
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hc' : (k : ℝ) * (dyBlock k).card ≤ 2 ^ (k + 2) := by exact_mod_cast hc
  rw [mul_one_div, div_le_div_iff₀ (by positivity) hk', pow_succ, pow_succ] at *
  nlinarith

/-- Sum of `1/p` over primes in `(2^a, 2^(a+j)]`. -/
theorem recip_primes_range (a j : ℕ) (ha : 1 ≤ a) :
    ∑ p ∈ (Ioc (2 ^ a) (2 ^ (a + j))).filter Nat.Prime, (1 : ℝ) / p ≤
      ∑ i ∈ range j, (4 : ℝ) / (a + i) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hsplit : Ioc (2 ^ a) (2 ^ (a + (j + 1))) =
        Ioc (2 ^ a) (2 ^ (a + j)) ∪ Ioc (2 ^ (a + j)) (2 ^ (a + j + 1)) := by
      rw [Ioc_union_Ioc_eq_Ioc, show a + (j + 1) = a + j + 1 by ring]
      · apply Nat.pow_le_pow_right (by norm_num); omega
      · apply Nat.pow_le_pow_right (by norm_num); omega
    rw [hsplit, filter_union, sum_union, sum_range_succ]
    · have := dyBlock_recip (a + j) (by omega)
      simp only [dyBlock] at this
      push_cast at this
      linarith
    · apply disjoint_filter_filter
      rw [Finset.disjoint_left]
      intro x h1 h2; simp only [mem_Ioc] at h1 h2; omega

theorem recip_primes_16 (k : ℕ) (hk : 1 ≤ k) :
    ∑ p ∈ (Ioc (2 ^ k) (2 ^ (5 * k))).filter Nat.Prime, (1 : ℝ) / p ≤ 16 := by
  have h := recip_primes_range k (4 * k) hk
  rw [show k + 4 * k = 5 * k by ring] at h
  refine h.trans ?_
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have : ∀ i ∈ range (4 * k), (4 : ℝ) / (k + i) ≤ 4 / k := by
    intro i _
    apply div_le_div_of_nonneg_left (by norm_num) hk'
    have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    linarith
  refine (sum_le_sum this).trans ?_
  rw [sum_const, card_range, nsmul_eq_mul]
  push_cast
  field_simp
  norm_num


section RA

variable (n k0 : ℕ) (P : Finset ℕ) (Ω : ℕ → Finset ℕ)

/-- Contribution of the primes above `2^k0` to `∑ |Ω p| / p`. -/
theorem lam_big (hn : 1 ≤ n) (hk0 : 1 ≤ k0) (hP : ∀ p ∈ P, p.Prime) (hPc : P.card ≤ 2 ^ (5 * k0))
    (hΩn : ∀ p ∈ P, (Ω p).card ≤ n) :
    ∑ p ∈ P.filter (fun p => ¬ p ≤ 2 ^ k0), ((Ω p).card : ℝ) / p ≤ 17 * n := by
  set Q1 := P.filter (fun p => ¬ p ≤ 2 ^ k0)
  have hw : ∀ p ∈ Q1, ((Ω p).card : ℝ) / p ≤ n * (1 / p) := by
    intro p hp
    have hp' := (mem_filter.mp hp).1
    have : ((Ω p).card : ℝ) ≤ n := by exact_mod_cast hΩn p hp'
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right this (Nat.cast_nonneg _)
  refine (sum_le_sum hw).trans ?_
  rw [← mul_sum, ← sum_filter_add_sum_filter_not Q1 (fun p => p ≤ 2 ^ (5 * k0))]
  have h2 : ∑ p ∈ Q1.filter (fun p => p ≤ 2 ^ (5 * k0)), (1 : ℝ) / p ≤ 16 := by
    refine le_trans ?_ (recip_primes_16 k0 hk0)
    apply sum_le_sum_of_subset_of_nonneg
    · intro p hp
      simp only [Q1, mem_filter, mem_Ioc] at hp ⊢
      exact ⟨⟨by omega, hp.2⟩, hP p hp.1.1⟩
    · intro p _ _; positivity
  have h3 : ∑ p ∈ Q1.filter (fun p => ¬ p ≤ 2 ^ (5 * k0)), (1 : ℝ) / p ≤ 1 := by
    have hb : ∀ p ∈ Q1.filter (fun p => ¬ p ≤ 2 ^ (5 * k0)), (1 : ℝ) / p ≤ 1 / 2 ^ (5 * k0) := by
      intro p hp
      simp only [Q1, mem_filter] at hp
      apply one_div_le_one_div_of_le (by positivity)
      have : 2 ^ (5 * k0) < p := by omega
      exact_mod_cast this.le
    refine (sum_le_sum hb).trans ?_
    rw [sum_const, nsmul_eq_mul, mul_one_div, div_le_one (by positivity)]
    have : (Q1.filter (fun p => ¬ p ≤ 2 ^ (5 * k0))).card ≤ 2 ^ (5 * k0) :=
      le_trans (card_le_card (fun p hp => (mem_filter.mp (mem_filter.mp hp).1).1)) hPc
    exact_mod_cast this
  have hn' : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

theorem lam_small (hk0' : 2 ^ k0 ≤ 4 * n) (hP : ∀ p ∈ P, p.Prime)
    (hΩp : ∀ p ∈ P, (Ω p).card < p) :
    ∑ p ∈ P.filter (fun p => p ≤ 2 ^ k0), ((Ω p).card : ℝ) / p ≤ 4 * n := by
  have hw : ∀ p ∈ P.filter (fun p => p ≤ 2 ^ k0), ((Ω p).card : ℝ) / p ≤ 1 := by
    intro p hp
    have hp' := (mem_filter.mp hp).1
    rw [div_le_one (by exact_mod_cast (hP p hp').pos)]
    exact_mod_cast (hΩp p hp').le
  refine (sum_le_sum hw).trans ?_
  rw [sum_const, nsmul_eq_mul, mul_one]
  have : (P.filter (fun p => p ≤ 2 ^ k0)).card ≤ 2 ^ k0 := by
    calc (P.filter (fun p => p ≤ 2 ^ k0)).card ≤ (Ioc 0 (2 ^ k0)).card := by
          apply card_le_card; intro p hp
          simp only [mem_filter, mem_Ioc] at hp ⊢
          exact ⟨(hP p hp.1).pos, hp.2⟩
      _ = 2 ^ k0 := by simp
  have : ((P.filter (fun p => p ≤ 2 ^ k0)).card : ℝ) ≤ 4 * n := by exact_mod_cast this.trans hk0'
  exact this

theorem V_small (hk0' : 2 ^ k0 ≤ 4 * n) (hP : ∀ p ∈ P, p.Prime)
    (hΩp : ∀ p ∈ P, (Ω p).card < p) :
    Real.exp (-6 * n) ≤ ∏ p ∈ P.filter (fun p => p ≤ 2 ^ k0), (1 - ((Ω p).card : ℝ) / p) := by
  set P1 := P.filter (fun p => p ≤ 2 ^ k0)
  have h1 : ∀ p ∈ P1, (1 : ℝ) / p ≤ 1 - ((Ω p).card : ℝ) / p := by
    intro p hp
    have hp' := (mem_filter.mp hp).1
    have hpos : (0 : ℝ) < p := by exact_mod_cast (hP p hp').pos
    have : ((Ω p).card : ℝ) + 1 ≤ p := by exact_mod_cast hΩp p hp'
    rw [one_sub_div hpos.ne']
    apply div_le_div_of_nonneg_right _ hpos.le
    linarith
  refine le_trans ?_ (prod_le_prod (fun p hp => by
    have hp' := (mem_filter.mp hp).1
    have hpos : (0 : ℝ) < p := by exact_mod_cast (hP p hp').pos
    positivity) h1)
  rw [prod_div_distrib, prod_const_one]
  have hprod : ∏ p ∈ P1, p ≤ 4 ^ (4 * n) := by
    refine (prod_primes_le P1 (2 ^ k0) ?_).trans (Nat.pow_le_pow_right (by norm_num) hk0')
    intro p hp; simp only [P1, mem_filter] at hp; exact ⟨hP p hp.1, hp.2⟩
  have hprodpos : 0 < ∏ p ∈ P1, p := prod_pos fun p hp => (hP p (mem_filter.mp hp).1).pos
  have hR : ((∏ p ∈ P1, p : ℕ) : ℝ) ≤ (4 : ℝ) ^ (4 * n) := by exact_mod_cast hprod
  have h4 : (4 : ℝ) ^ (4 * n) ≤ Real.exp (6 * n) := by
    rw [pow_mul, show (6 : ℝ) * n = n * 6 by ring, Real.exp_nat_mul]
    apply pow_le_pow_left₀ (by norm_num)
    have := Real.exp_one_gt_d9
    have h6 : Real.exp 6 = Real.exp 1 ^ 6 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h6]
    have : (2.7 : ℝ) ^ 6 ≤ Real.exp 1 ^ 6 := pow_le_pow_left₀ (by norm_num) (by linarith) 6
    norm_num at this ⊢; linarith
  rw [show -6 * (n : ℝ) = -(6 * n) by ring, Real.exp_neg, ← one_div]; push_cast at hR ⊢
  apply one_div_le_one_div_of_le
    (prod_pos (fun p hp => by exact_mod_cast (hP p (mem_filter.mp hp).1).pos))
  linarith

theorem V_big (hn : 1 ≤ n) (hk0 : 2 * n < 2 ^ k0) (hP : ∀ p ∈ P, p.Prime)
    (hΩn : ∀ p ∈ P, (Ω p).card ≤ n) :
    Real.exp (-2 * ∑ p ∈ P.filter (fun p => ¬ p ≤ 2 ^ k0), ((Ω p).card : ℝ) / p) ≤
      ∏ p ∈ P.filter (fun p => ¬ p ≤ 2 ^ k0), (1 - ((Ω p).card : ℝ) / p) := by
  rw [mul_sum, Real.exp_sum]
  apply prod_le_prod (fun p _ => (Real.exp_pos _).le)
  intro p hp
  simp only [mem_filter] at hp
  have hpos : (0 : ℝ) < p := by exact_mod_cast (hP p hp.1).pos
  set u := ((Ω p).card : ℝ) / p
  have hu0 : 0 ≤ u := by positivity
  have hu : u ≤ 1 / 2 := by
    have h1 : ((Ω p).card : ℝ) ≤ n := by exact_mod_cast hΩn p hp.1
    have h2 : (2 * n : ℝ) < p := by
      have : 2 * n < p := by omega
      exact_mod_cast this
    rw [div_le_iff₀ hpos]; linarith
  have he := Real.add_one_le_exp (2 * u)
  have hpos2 : 0 < Real.exp (2 * u) := Real.exp_pos _
  rw [show -2 * u = -(2 * u) by ring, Real.exp_neg, inv_le_iff_one_le_mul₀ hpos2]
  nlinarith

end RA

/-- Residue avoidance: an interval of length `(1024 n^6)^(110 n)` contains at least two integers
avoiding at most `n` residue classes modulo each prime of `P`. -/
theorem residue_avoid (n : ℕ) (hn : 2 ≤ n) (k0 : ℕ) (hk0 : 2 * n < 2 ^ k0)
    (hk0' : 2 ^ k0 ≤ 4 * n) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (hPc : P.card ≤ 2 ^ (5 * k0))
    (Ω : ℕ → Finset ℕ) (hΩ : ∀ p ∈ P, Ω p ⊆ range p) (hΩn : ∀ p ∈ P, (Ω p).card ≤ n)
    (hΩp : ∀ p ∈ P, (Ω p).card < p) :
    2 ≤ ((range ((1024 * n ^ 6) ^ (110 * n))).filter (fun m => ∀ p ∈ P, m % p ∉ Ω p)).card := by
  have hk1 : 1 ≤ k0 := by
    rcases Nat.eq_zero_or_pos k0 with h | h
    · subst h; simp at hk0; omega
    · exact h
  set L := (1024 * n ^ 6) ^ (110 * n) with hL
  set J := 100 * n + 1 with hJ
  have hJodd : Odd J := ⟨50 * n, by omega⟩
  have hS := sieve_lower P hP Ω hΩ L J hJodd
  set w : ℕ → ℝ := fun p => ((Ω p).card : ℝ) / p with hw
  have hw0 : ∀ p ∈ P, 0 ≤ w p := fun p _ => by positivity
  have hM := main_term_lower P w hw0 J (Real.exp 1) (by
    have := Real.add_one_le_exp 1; linarith)
  set s : ℝ := n * 2 ^ (5 * k0) with hs
  have hs1 : 1 ≤ s := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have : (1 : ℝ) ≤ 2 ^ (5 * k0) := one_le_pow₀ (by norm_num)
    nlinarith
  have hE := error_term_upper P (fun p => ((Ω p).card : ℝ)) (fun p _ => Nat.cast_nonneg _) J s hs1
  -- bounds on the sum of densities
  have hlam : ∑ p ∈ P, w p ≤ 21 * n := by
    rw [← sum_filter_add_sum_filter_not P (fun p => p ≤ 2 ^ k0)]
    have := lam_small n k0 P Ω hk0' hP hΩp
    have := lam_big n k0 P Ω (by omega) hk1 hP hPc hΩn
    simp only [hw]; linarith
  have hV : Real.exp (-40 * n) ≤ ∏ p ∈ P, (1 - w p) := by
    rw [← prod_filter_mul_prod_filter_not P (fun p => p ≤ 2 ^ k0)]
    have h1 := V_small n k0 P Ω hk0' hP hΩp
    have h2 := V_big n k0 P Ω (by omega) hk0 hP hΩn
    have h3 := lam_big n k0 P Ω (by omega) hk1 hP hPc hΩn
    have h4 : Real.exp (-34 * n) ≤
        Real.exp (-2 * ∑ p ∈ P.filter (fun p => ¬ p ≤ 2 ^ k0), ((Ω p).card : ℝ) / p) := by
      apply Real.exp_le_exp.mpr; linarith
    have : Real.exp (-40 * n) = Real.exp (-6 * n) * Real.exp (-34 * n) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [this]
    simp only [hw]
    apply mul_le_mul h1 (h4.trans h2) (Real.exp_pos _).le
    exact le_trans (Real.exp_pos _).le h1
  -- the tail term
  have hT : (∏ p ∈ P, (1 + Real.exp 1 * w p)) / Real.exp 1 ^ J ≤ Real.exp (-42 * n - 1) := by
    have h1 := prod_one_add_le_exp P (fun p => Real.exp 1 * w p)
      (fun p hp => mul_nonneg (Real.exp_pos 1).le (hw0 p hp))
    rw [← mul_sum] at h1
    have he : Real.exp 1 ≤ 2.7182818286 := Real.exp_one_lt_d9.le
    have h2 : Real.exp 1 * ∑ p ∈ P, w p ≤ 58 * n := by
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have hl0 : 0 ≤ ∑ p ∈ P, w p := sum_nonneg hw0
      nlinarith
    rw [← Real.exp_nat_mul, div_le_iff₀ (Real.exp_pos _), ← Real.exp_add]
    refine h1.trans (Real.exp_le_exp.mpr ?_)
    simp only [hJ]; push_cast; linarith
  have hT2 : Real.exp (-42 * n - 1) ≤ Real.exp (-40 * n) / 2 := by
    have h1 : Real.exp (-40 * n) = Real.exp (-42 * n - 1) * Real.exp (2 * n + 1) := by
      rw [← Real.exp_add]; congr 1; ring
    have h2 := Real.add_one_le_exp (2 * n + 1)
    have h3 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have h4 := Real.exp_pos (-42 * n - 1)
    rw [h1]; nlinarith
  -- the error term
  have hE2 : ∑ D ∈ P.powerset, (if D.card ≤ J then ∏ p ∈ D, ((Ω p).card : ℝ) else 0) ≤
      s ^ J * Real.exp 1 := by
    refine hE.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    refine (prod_one_add_le_exp P _ (fun p _ => by positivity)).trans ?_
    apply Real.exp_le_exp.mpr
    rw [← sum_div, div_le_one (by linarith)]
    have : ∑ p ∈ P, ((Ω p).card : ℝ) ≤ P.card * n := by
      rw [← nsmul_eq_mul, ← sum_const]
      apply sum_le_sum; intro p hp; exact_mod_cast hΩn p hp
    have hPc' : (P.card : ℝ) ≤ 2 ^ (5 * k0) := by exact_mod_cast hPc
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  -- size comparison
  set σ : ℝ := 1024 * n ^ 6 with hσ
  have hsσ : s ≤ σ := by
    have h1 : (2 : ℝ) ^ (5 * k0) ≤ 1024 * n ^ 5 := by
      have : 2 ^ (5 * k0) ≤ 1024 * n ^ 5 := by
        calc 2 ^ (5 * k0) = (2 ^ k0) ^ 5 := by rw [mul_comm, pow_mul]
          _ ≤ (4 * n) ^ 5 := Nat.pow_le_pow_left hk0' 5
          _ = 1024 * n ^ 5 := by ring
      exact_mod_cast this
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    simp only [hs, hσ]; nlinarith
  have hσ11 : Real.exp 11 ≤ σ := by
    have h1 : Real.exp 11 = Real.exp 1 ^ 11 := by rw [← Real.exp_nat_mul]; norm_num
    have h2 : Real.exp 1 ^ 11 ≤ (2.7182818286 : ℝ) ^ 11 :=
      pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 11
    have h3 : (65536 : ℝ) ≤ σ := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      have : (64 : ℝ) ≤ n ^ 6 := by
        calc (64 : ℝ) = 2 ^ 6 := by norm_num
          _ ≤ (n : ℝ) ^ 6 := pow_le_pow_left₀ (by norm_num) this 6
      simp only [hσ]; linarith
    rw [h1]; norm_num at h2 ⊢; linarith
  have hσ1 : 1 ≤ σ := le_trans (by linarith [Real.add_one_le_exp 11]) hσ11
  have hLσ : (L : ℝ) = σ ^ (10 * n - 1) * σ ^ J := by
    rw [← pow_add, hL, hσ]; push_cast
    congr 1; omega
  have hbig : 2 * (Real.exp 1 + 2) * Real.exp (40 * n) ≤ σ ^ (10 * n - 1) := by
    have h1 : Real.exp 11 ^ (10 * n - 1) ≤ σ ^ (10 * n - 1) :=
      pow_le_pow_left₀ (Real.exp_pos _).le hσ11 _
    refine le_trans ?_ h1
    rw [← Real.exp_nat_mul]
    have he : Real.exp 1 ≤ 2.7182818286 := Real.exp_one_lt_d9.le
    have h2 : 2 * (Real.exp 1 + 2) ≤ Real.exp 3 := by
      have := Real.add_one_le_exp 3
      have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
      have h4 : (2.7 : ℝ) ^ 3 ≤ Real.exp 1 ^ 3 :=
        pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 3
      rw [h3]; norm_num at h4 ⊢; linarith
    calc 2 * (Real.exp 1 + 2) * Real.exp (40 * n) ≤ Real.exp 3 * Real.exp (40 * n) :=
          mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      _ = Real.exp (3 + 40 * n) := by rw [Real.exp_add]
      _ ≤ Real.exp (((10 * n - 1 : ℕ) : ℝ) * 11) := by
          apply Real.exp_le_exp.mpr
          have : ((10 * n - 1 : ℕ) : ℝ) = 10 * n - 1 := by
            rw [Nat.cast_sub (by omega)]; push_cast; ring
          rw [this]
          have : (2 : ℝ) ≤ n := by exact_mod_cast hn
          nlinarith
  have hsJ : s ^ J ≤ σ ^ J := pow_le_pow_left₀ (by linarith) hsσ J
  have hσJ : 1 ≤ σ ^ J := one_le_pow₀ hσ1
  -- conclusion
  have hfin : (2 : ℝ) ≤ ((range L).filter (fun m => ∀ p ∈ P, m % p ∉ Ω p)).card := by
    refine le_trans ?_ hS
    have hmain : Real.exp (-40 * n) / 2 ≤ ∑ D ∈ P.powerset,
        (if D.card ≤ J then (-1 : ℝ) ^ D.card else 0) * ∏ p ∈ D, w p := by
      linarith
    have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
    have h1 : (L : ℝ) * (Real.exp (-40 * n) / 2) ≤ (L : ℝ) * ∑ D ∈ P.powerset,
        (if D.card ≤ J then (-1 : ℝ) ^ D.card else 0) * ∏ p ∈ D, w p :=
      mul_le_mul_of_nonneg_left hmain hL0
    have h2 : (Real.exp 1 + 2) * σ ^ J ≤ (L : ℝ) * (Real.exp (-40 * n) / 2) := by
      rw [hLσ]
      have hx : Real.exp (40 * n) * Real.exp (-40 * n) = 1 := by
        rw [← Real.exp_add]; simp
      have hσJ0 : 0 ≤ σ ^ J := by linarith
      have hexp0 : 0 < Real.exp (-40 * n) := Real.exp_pos _
      have h3 := mul_le_mul_of_nonneg_right hbig (mul_nonneg hσJ0 hexp0.le)
      have key : 2 * (Real.exp 1 + 2) * Real.exp (40 * n) * (σ ^ J * Real.exp (-40 * n)) =
          2 * (Real.exp 1 + 2) * σ ^ J := by
        linear_combination (2 * (Real.exp 1 + 2) * σ ^ J) * hx
      rw [key] at h3
      have : σ ^ (10 * n - 1) * σ ^ J * (Real.exp (-40 * n) / 2) =
          (σ ^ (10 * n - 1) * (σ ^ J * Real.exp (-40 * n))) / 2 := by ring
      rw [this]; linarith
    have he : Real.exp 1 * s ^ J ≤ Real.exp 1 * σ ^ J :=
      mul_le_mul_of_nonneg_left hsJ (Real.exp_pos 1).le
    nlinarith
  exact_mod_cast hfin

/-! ## Grids -/

/-- A coprime grid: positive entries, and sums at distinct positions are coprime. -/
def IsGrid (G H : Finset ℕ) : Prop :=
  (∀ g ∈ G, 0 < g) ∧ (∀ h ∈ H, 0 < h) ∧
    ∀ g ∈ G, ∀ h ∈ H, ∀ g' ∈ G, ∀ h' ∈ H, (g, h) ≠ (g', h') → Nat.Coprime (g + h) (g' + h')

theorem IsGrid.swap {G H : Finset ℕ} (hg : IsGrid G H) : IsGrid H G := by
  refine ⟨hg.2.1, hg.1, fun h hh g hgG h' hh' g' hg' hne => ?_⟩
  rw [add_comm h g, add_comm h' g']
  exact hg.2.2 g hgG h hh g' hg' h' hh' (fun heq => hne (by
    simp only [Prod.mk.injEq] at heq ⊢; exact ⟨heq.2, heq.1⟩))

/-- Residues `r < p` with `p ∣ r + h` for some `h ∈ H`. -/
def omegaSet (H : Finset ℕ) (p : ℕ) : Finset ℕ := (range p).filter (fun r => ∃ h ∈ H, p ∣ r + h)

theorem res_eq_of_dvd {p r h : ℕ} (hp : 0 < p) (hr : r < p) (hd : p ∣ r + h) :
    r = (p - h % p) % p := by
  have h1 : p ∣ r + h % p := by
    rw [Nat.dvd_iff_mod_eq_zero] at hd ⊢; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; exact hd
  obtain ⟨k, hk⟩ := h1
  have hlt : h % p < p := Nat.mod_lt _ hp
  have hk2 : k < 2 := by
    by_contra hc; push Not at hc
    have : p * 2 ≤ p * k := Nat.mul_le_mul_left p hc
    omega
  interval_cases k
  · have hr0 : r = 0 := by omega
    have hh0 : h % p = 0 := by omega
    rw [hr0, hh0, Nat.sub_zero, Nat.mod_self]
  · rw [Nat.mod_eq_of_lt (by omega)]; omega

theorem omegaSet_card_le (H : Finset ℕ) (p : ℕ) (hp : 0 < p) : (omegaSet H p).card ≤ H.card := by
  refine le_trans (card_le_card (t := H.image (fun h => (p - h % p) % p)) ?_) card_image_le
  intro r hr
  simp only [omegaSet, mem_filter, mem_range] at hr
  obtain ⟨hr1, h, hh, hd⟩ := hr
  exact mem_image.mpr ⟨h, hh, (res_eq_of_dvd hp hr1 hd).symm⟩

theorem omegaSet_card_lt {G H : Finset ℕ} (hg : IsGrid G H) (hG : 2 ≤ G.card) {p : ℕ}
    (hp : p.Prime) : (omegaSet H p).card < p := by
  have hsub : omegaSet H p ⊆ range p := filter_subset _ _
  rcases (card_le_card hsub).lt_or_eq with h | h
  · simpa using h
  · exfalso
    rw [card_range] at h
    have heq : omegaSet H p = range p := eq_of_subset_of_card_le hsub (by rw [h, card_range])
    obtain ⟨g1, hg1, g2, hg2, hne⟩ := one_lt_card.mp (by omega : 1 < G.card)
    have hmem : ∀ g, ∃ h ∈ H, p ∣ g + h := by
      intro g
      have : g % p ∈ omegaSet H p := by rw [heq]; exact mem_range.mpr (Nat.mod_lt _ hp.pos)
      simp only [omegaSet, mem_filter] at this
      obtain ⟨h, hh, hd⟩ := this.2
      refine ⟨h, hh, ?_⟩
      rw [Nat.dvd_iff_mod_eq_zero] at hd ⊢; rw [Nat.add_mod] at hd ⊢; rwa [Nat.mod_mod] at hd
    obtain ⟨h1, hh1, hd1⟩ := hmem g1
    obtain ⟨h2, hh2, hd2⟩ := hmem g2
    have hc := hg.2.2 g1 hg1 h1 hh1 g2 hg2 h2 hh2 (fun heq => hne (Prod.mk.inj heq).1)
    have := Nat.dvd_gcd hd1 hd2
    rw [Nat.Coprime.gcd_eq_one hc] at this
    exact hp.one_lt.ne' (Nat.dvd_one.mp this)

/-- The product controlling the primes that must be avoided by a new row. -/
def gridQ (G H : Finset ℕ) : ℕ :=
  (∏ g ∈ G, ∏ h ∈ H, (g + h)) * ∏ h ∈ H, ∏ h' ∈ H, (if h < h' then h' - h else 1)

theorem gridQ_pos {G H : Finset ℕ} (hg : IsGrid G H) : 0 < gridQ G H := by
  unfold gridQ
  apply Nat.mul_pos
  · exact prod_pos fun g hgG => prod_pos fun h hh => by have := hg.1 g hgG; omega
  · exact prod_pos fun h _ => prod_pos fun h' _ => by split_ifs <;> omega

theorem extend_row {G H : Finset ℕ} (hg : IsGrid G H) (u : ℕ) (hu : 0 < u)
    (havoid : ∀ p ∈ (gridQ G H).primeFactors, u % p ∉ omegaSet H p) :
    IsGrid (insert u G) H := by
  have hQ := gridQ_pos hg
  -- a prime dividing `u + h` is not a factor of `gridQ`
  have key : ∀ q h, q.Prime → h ∈ H → q ∣ u + h → ¬ q ∣ gridQ G H := by
    intro q h hq hh hqd hqQ
    apply havoid q (Nat.mem_primeFactors.mpr ⟨hq, hqQ, hQ.ne'⟩)
    simp only [omegaSet, mem_filter, mem_range]
    refine ⟨Nat.mod_lt _ hq.pos, h, hh, ?_⟩
    rw [Nat.dvd_iff_mod_eq_zero] at hqd ⊢; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; exact hqd
  have hsum : ∀ g ∈ G, ∀ h ∈ H, g + h ∣ gridQ G H := by
    intro g hgG h hh
    unfold gridQ
    exact Dvd.dvd.mul_right ((dvd_prod_of_mem (fun h => g + h) hh).trans
      (dvd_prod_of_mem (fun g => ∏ h ∈ H, (g + h)) hgG)) _
  have hdiff : ∀ h ∈ H, ∀ h' ∈ H, h < h' → h' - h ∣ gridQ G H := by
    intro h hh h' hh' hlt
    unfold gridQ
    apply Dvd.dvd.mul_left
    have := (dvd_prod_of_mem (fun h' => if h < h' then h' - h else 1) hh').trans
      (dvd_prod_of_mem (fun h => ∏ h' ∈ H, if h < h' then h' - h else 1) hh)
    simpa [hlt] using this
  -- the new row against an old entry
  have new_old : ∀ h ∈ H, ∀ g ∈ G, ∀ h' ∈ H, Nat.Coprime (u + h) (g + h') := by
    intro h hh g hgG h' hh'
    apply Nat.coprime_of_dvd
    intro q hq hq1 hq2
    exact key q h hq hh hq1 (hq2.trans (hsum g hgG h' hh'))
  -- two entries of the new row
  have new_new : ∀ h ∈ H, ∀ h' ∈ H, h ≠ h' → Nat.Coprime (u + h) (u + h') := by
    intro h hh h' hh' hne
    apply Nat.coprime_of_dvd
    intro q hq hq1 hq2
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have : q ∣ h' - h := by
        have := Nat.dvd_sub hq2 hq1
        rwa [show u + h' - (u + h) = h' - h by omega] at this
      exact key q h hq hh hq1 (this.trans (hdiff h hh h' hh' hlt))
    · have : q ∣ h - h' := by
        have := Nat.dvd_sub hq1 hq2
        rwa [show u + h - (u + h') = h - h' by omega] at this
      exact key q h' hq hh' hq2 (this.trans (hdiff h' hh' h hh hlt))
  refine ⟨fun x hx => ?_, hg.2.1, fun x hx h hh y hy h' hh' hne => ?_⟩
  · rcases mem_insert.mp hx with rfl | hx
    · exact hu
    · exact hg.1 x hx
  · by_cases hxu : x = u <;> by_cases hyu : y = u
    · subst hxu hyu; exact new_new h hh h' hh' (fun heq => hne (by rw [heq]))
    · subst hxu
      exact new_old h hh y ((mem_insert.mp hy).resolve_left hyu) h' hh'
    · subst hyu
      exact (new_old h' hh' x ((mem_insert.mp hx).resolve_left hxu) h hh).symm
    · exact hg.2.2 x ((mem_insert.mp hx).resolve_left hxu) h hh y
        ((mem_insert.mp hy).resolve_left hyu) h' hh' hne

/-- The number of prime factors of `gridQ` is controlled by the size of the entries. -/
theorem gridQ_primeFactors_card {G H : Finset ℕ} (hg : IsGrid G H) (n s : ℕ)
    (hGc : G.card ≤ n) (hHc : H.card ≤ n) (hb : ∀ x ∈ G ∪ H, x ≤ 2 ^ s) :
    (gridQ G H).primeFactors.card ≤ 2 * n ^ 2 * (s + 1) := by
  have hQ := gridQ_pos hg
  have h1 : 2 ^ (gridQ G H).primeFactors.card ≤ gridQ G H := by
    calc 2 ^ (gridQ G H).primeFactors.card ≤ ∏ p ∈ (gridQ G H).primeFactors, p :=
          pow_card_le_prod _ _ _ fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
      _ ≤ gridQ G H := Nat.le_of_dvd hQ (Nat.prod_primeFactors_dvd _)
  have h2 : gridQ G H ≤ 2 ^ (2 * n ^ 2 * (s + 1)) := by
    unfold gridQ
    have hA : ∏ g ∈ G, ∏ h ∈ H, (g + h) ≤ ∏ g ∈ G, ∏ h ∈ H, 2 ^ (s + 1) := by
      apply prod_le_prod' ; intro g hgG; apply prod_le_prod'; intro h hh
      have := hb g (mem_union_left _ hgG); have := hb h (mem_union_right _ hh)
      rw [pow_succ]; omega
    have hB : ∏ h ∈ H, ∏ h' ∈ H, (if h < h' then h' - h else 1) ≤
        ∏ h ∈ H, ∏ h' ∈ H, 2 ^ (s + 1) := by
      apply prod_le_prod' ; intro h hh; apply prod_le_prod'; intro h' hh'
      have := hb h' (mem_union_right _ hh')
      have : 1 ≤ 2 ^ s := Nat.one_le_two_pow
      rw [pow_succ]; split_ifs <;> omega
    simp only [prod_const] at hA hB
    calc _ ≤ ((2 ^ (s + 1)) ^ H.card) ^ G.card * ((2 ^ (s + 1)) ^ H.card) ^ H.card :=
          Nat.mul_le_mul hA hB
      _ ≤ ((2 ^ (s + 1)) ^ n) ^ n * ((2 ^ (s + 1)) ^ n) ^ n := by
          apply Nat.mul_le_mul <;>
            exact (Nat.pow_le_pow_right (by positivity) (by assumption)).trans
              (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by norm_num) (by assumption)) _)
      _ = 2 ^ (2 * n ^ 2 * (s + 1)) := by rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring
  exact (Nat.pow_le_pow_iff_right (by norm_num)).mp (h1.trans h2)

/-! ## The construction for (2) -/

/-- Length of the search interval at level `n`. -/
def Lam (n : ℕ) : ℕ := (1024 * n ^ 6) ^ (110 * n)

theorem Lam_mono {m n : ℕ} (hm : 1 ≤ m) (h : m ≤ n) : Lam m ≤ Lam n := by
  unfold Lam
  have hn : 0 < 1024 * n ^ 6 := Nat.mul_pos (by norm_num) (pow_pos (by omega) 6)
  calc (1024 * m ^ 6) ^ (110 * m) ≤ (1024 * n ^ 6) ^ (110 * m) :=
        Nat.pow_le_pow_left (by gcongr) _
    _ ≤ (1024 * n ^ 6) ^ (110 * n) := Nat.pow_le_pow_right hn (by omega)

theorem Lam_le_two_pow (n : ℕ) : Lam n ≤ 2 ^ ((6 * n + 10) * (110 * n)) := by
  unfold Lam
  have h1 : n ^ 6 ≤ (2 ^ n) ^ 6 := Nat.pow_le_pow_left (Nat.lt_two_pow_self).le 6
  have h2 : 1024 * n ^ 6 ≤ 2 ^ (6 * n + 10) := by
    calc 1024 * n ^ 6 ≤ 2 ^ 10 * (2 ^ n) ^ 6 := by omega
      _ = 2 ^ (6 * n + 10) := by rw [← pow_mul, ← pow_add]; congr 1; ring
  calc (1024 * n ^ 6) ^ (110 * n) ≤ (2 ^ (6 * n + 10)) ^ (110 * n) := Nat.pow_le_pow_left h2 _
    _ = 2 ^ ((6 * n + 10) * (110 * n)) := (pow_mul _ _ _).symm

/-- One new row, of size below `Lam n`. -/
theorem step_row {G H : Finset ℕ} (n : ℕ) (hn : 64 ≤ n) (hg : IsGrid G H) (hG2 : 2 ≤ G.card)
    (hGc : G.card ≤ n) (hH2 : 2 ≤ H.card) (hHc : H.card ≤ n) (hb : ∀ x ∈ G ∪ H, x ≤ Lam n) :
    ∃ u, 0 < u ∧ u < Lam n ∧ u ∉ G ∧ IsGrid (insert u G) H := by
  set k0 := Nat.log 2 n + 2 with hk0
  have hn0 : n ≠ 0 := by omega
  have hlog1 : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 hn0
  have hlog2 : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have hk0a : 2 * n < 2 ^ k0 := by rw [hk0, pow_succ]; omega
  have hk0b : 2 ^ k0 ≤ 4 * n := by rw [hk0, pow_add]; omega
  set s := (6 * n + 10) * (110 * n)
  have hbs : ∀ x ∈ G ∪ H, x ≤ 2 ^ s := fun x hx => (hb x hx).trans (Lam_le_two_pow n)
  have hPc := gridQ_primeFactors_card hg n s hGc hHc hbs
  have hPc' : (gridQ G H).primeFactors.card ≤ 2 ^ (5 * k0) := by
    refine hPc.trans ?_
    have h1 : 32 * n ^ 5 ≤ 2 ^ (5 * k0) := by
      calc 32 * n ^ 5 = (2 * n) ^ 5 := by ring
        _ ≤ (2 ^ k0) ^ 5 := Nat.pow_le_pow_left hk0a.le 5
        _ = 2 ^ (5 * k0) := by rw [← pow_mul, mul_comm]
    refine le_trans ?_ h1
    have : 2 * n ^ 2 * (s + 1) = 1320 * n ^ 4 + 2200 * n ^ 3 + 2 * n ^ 2 := by ring
    rw [this]
    have h64 : 64 * n ^ 4 ≤ n ^ 5 := by
      rw [show n ^ 5 = n * n ^ 4 by ring]; exact Nat.mul_le_mul_right _ hn
    have h3 : 64 * n ^ 3 ≤ n ^ 4 := by
      rw [show n ^ 4 = n * n ^ 3 by ring]; exact Nat.mul_le_mul_right _ hn
    have h2 : 64 * n ^ 2 ≤ n ^ 3 := by
      rw [show n ^ 3 = n * n ^ 2 by ring]; exact Nat.mul_le_mul_right _ hn
    omega
  have hRA := residue_avoid n (by omega) k0 hk0a hk0b (gridQ G H).primeFactors
    (fun p hp => Nat.prime_of_mem_primeFactors hp) hPc' (omegaSet H)
    (fun p _ => filter_subset _ _)
    (fun p hp => (omegaSet_card_le H p (Nat.prime_of_mem_primeFactors hp).pos).trans hHc)
    (fun p hp => omegaSet_card_lt hg hG2 (Nat.prime_of_mem_primeFactors hp))
  set good := (range ((1024 * n ^ 6) ^ (110 * n))).filter
    (fun m => ∀ p ∈ (gridQ G H).primeFactors, m % p ∉ omegaSet H p)
  obtain ⟨a, ha, b, hb', hab⟩ := one_lt_card.mp (by omega : 1 < good.card)
  have hex : ∃ u ∈ good, u ≠ 0 := by
    by_cases ha0 : a = 0
    · exact ⟨b, hb', by omega⟩
    · exact ⟨a, ha, ha0⟩
  obtain ⟨u, hu, hu0⟩ := hex
  simp only [good, mem_filter, mem_range] at hu
  refine ⟨u, Nat.pos_of_ne_zero hu0, hu.1, ?_, extend_row hg u (Nat.pos_of_ne_zero hu0) hu.2⟩
  intro huG
  obtain ⟨h, hh⟩ := card_pos.mp (by omega : 0 < H.card)
  have h2 : 2 ≤ u + h := by have := hg.2.1 h hh; omega
  set q := (u + h).minFac
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have hqQ : q ∣ gridQ G H := by
    refine (Nat.minFac_dvd _).trans ?_
    unfold gridQ
    exact Dvd.dvd.mul_right ((dvd_prod_of_mem (fun h => u + h) hh).trans
      (dvd_prod_of_mem (fun g => ∏ h ∈ H, (g + h)) huG)) _
  apply hu.2 q (Nat.mem_primeFactors.mpr ⟨hq, hqQ, (gridQ_pos hg).ne'⟩)
  simp only [omegaSet, mem_filter, mem_range]
  refine ⟨Nat.mod_lt _ hq.pos, h, hh, ?_⟩
  have := Nat.minFac_dvd (u + h)
  rw [Nat.dvd_iff_mod_eq_zero] at this ⊢
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; exact this

/-- Invariant at stage `k`. -/
def Inv (k : ℕ) (G H : Finset ℕ) : Prop :=
  IsGrid G H ∧ G.card = k + 2 ∧ H.card = k + 2 ∧ ∀ x ∈ G ∪ H, x ≤ Lam (2 * k + 64)

theorem inv_step (k : ℕ) {G H : Finset ℕ} (h : Inv k G H) :
    ∃ G' H' : Finset ℕ, Inv (k + 1) G' H' ∧ G ⊆ G' ∧ H ⊆ H' := by
  obtain ⟨hg, hGc, hHc, hb⟩ := h
  obtain ⟨u, hu0, huL, huG, hg1⟩ := step_row (2 * k + 64) (by omega) hg (by omega) (by omega)
    (by omega) (by omega) hb
  set G1 := insert u G
  have hG1c : G1.card = k + 3 := by rw [card_insert_of_notMem huG, hGc]
  have hb1 : ∀ x ∈ H ∪ G1, x ≤ Lam (2 * k + 65) := by
    intro x hx
    have hm := Lam_mono (by omega) (show 2 * k + 64 ≤ 2 * k + 65 by omega)
    rcases mem_union.mp hx with hx | hx
    · exact (hb x (mem_union_right _ hx)).trans hm
    · rcases mem_insert.mp hx with rfl | hx
      · exact huL.le.trans hm
      · exact (hb x (mem_union_left _ hx)).trans hm
  obtain ⟨v, hv0, hvL, hvH, hg2⟩ := step_row (2 * k + 65) (by omega) hg1.swap (by omega)
    (by omega) (by omega) (by omega) hb1
  refine ⟨G1, insert v H, ⟨hg2.swap, hG1c, by rw [card_insert_of_notMem hvH, hHc], ?_⟩,
    subset_insert _ _, subset_insert _ _⟩
  intro x hx
  have hm := Lam_mono (by omega) (show 2 * k + 65 ≤ 2 * (k + 1) + 64 by omega)
  rcases mem_union.mp hx with hx | hx
  · exact (hb1 x (mem_union_right _ hx)).trans hm
  · rcases mem_insert.mp hx with rfl | hx
    · exact hvL.le.trans hm
    · exact (hb1 x (mem_union_left _ hx)).trans hm

theorem le_Lam (n : ℕ) (hn : 1 ≤ n) : 1024 * n ^ 6 ≤ Lam n := by
  unfold Lam; exact Nat.le_self_pow (by omega) _

theorem grid_zero : IsGrid {1, 7} {4, 6} := by
  refine ⟨by simp, by simp, ?_⟩
  intro g hg h hh g' hg' h' hh' hne
  simp only [mem_insert, mem_singleton] at hg hh hg' hh'
  rcases hg with rfl | rfl <;> rcases hh with rfl | rfl <;> rcases hg' with rfl | rfl <;>
    rcases hh' with rfl | rfl <;> first | exact absurd rfl hne | norm_num

theorem inv_zero : Inv 0 {1, 7} {4, 6} := by
  refine ⟨grid_zero, by simp, by simp, ?_⟩
  intro x hx
  have h7 : x ≤ 7 := by simp only [mem_union, mem_insert, mem_singleton] at hx; omega
  have := le_Lam 64 (by norm_num)
  simp only [mul_zero, zero_add]
  omega

open Classical in
/-- The stages of the construction. -/
noncomputable def stage : ℕ → Finset ℕ × Finset ℕ
  | 0 => ({1, 7}, {4, 6})
  | k + 1 =>
    if h : Inv k (stage k).1 (stage k).2 then
      ((inv_step k h).choose, (inv_step k h).choose_spec.choose)
    else stage k

theorem stage_inv (k : ℕ) : Inv k (stage k).1 (stage k).2 ∧
    (stage k).1 ⊆ (stage (k + 1)).1 ∧ (stage k).2 ⊆ (stage (k + 1)).2 := by
  induction k with
  | zero =>
    have h0 : Inv 0 (stage 0).1 (stage 0).2 := inv_zero
    refine ⟨h0, ?_⟩
    have := (inv_step 0 h0).choose_spec.choose_spec
    rw [show stage (0 + 1) = ((inv_step 0 h0).choose, (inv_step 0 h0).choose_spec.choose) by
      rw [stage, dif_pos h0]]
    exact ⟨this.2.1, this.2.2⟩
  | succ k ih =>
    have hk := ih.1
    have h1 : Inv (k + 1) (stage (k + 1)).1 (stage (k + 1)).2 := by
      have := (inv_step k hk).choose_spec.choose_spec
      rw [show stage (k + 1) = ((inv_step k hk).choose, (inv_step k hk).choose_spec.choose) by
        simp only [stage, dif_pos hk]]
      exact this.1
    refine ⟨h1, ?_⟩
    have := (inv_step (k + 1) h1).choose_spec.choose_spec
    rw [show stage (k + 1 + 1) = ((inv_step (k + 1) h1).choose,
        (inv_step (k + 1) h1).choose_spec.choose) by
      rw [stage, dif_pos h1]]
    exact ⟨this.2.1, this.2.2⟩

theorem stage_mono {j k : ℕ} (h : j ≤ k) :
    (stage j).1 ⊆ (stage k).1 ∧ (stage j).2 ⊆ (stage k).2 := by
  induction k with
  | zero => have : j = 0 := by omega
            subst this; exact ⟨subset_refl _, subset_refl _⟩
  | succ k ih =>
    rcases Nat.lt_or_ge j (k + 1) with hj | hj
    · have := ih (by omega)
      exact ⟨this.1.trans (stage_inv k).2.1, this.2.trans (stage_inv k).2.2⟩
    · have : j = k + 1 := by omega
      subst this; exact ⟨subset_refl _, subset_refl _⟩

/-- The limit sets. -/
def setA : Set ℕ := {x | ∃ k, x ∈ (stage k).1}
def setB : Set ℕ := {x | ∃ k, x ∈ (stage k).2}

theorem grid_sum_card {G H : Finset ℕ} (hg : IsGrid G H) :
    ((G ×ˢ H).image (fun p => p.1 + p.2)).card = G.card * H.card := by
  rw [card_image_of_injOn, card_product]
  intro p hp q hq hpq
  by_contra hne
  simp only [coe_product, Set.mem_prod, mem_coe] at hp hq
  have hc := hg.2.2 p.1 hp.1 p.2 hp.2 q.1 hq.1 q.2 hq.2 (fun h => hne (by
    ext <;> simp [Prod.mk.injEq] at h <;> simp [h]))
  simp only at hpq
  rw [hpq, Nat.coprime_self] at hc
  have := hg.1 q.1 hq.1; have := hg.2.1 q.2 hq.2; omega

theorem part2_sets :
    setA.Infinite ∧ setB.Infinite ∧ 0 ∉ setA ∧ 0 ∉ setB ∧ (setA + setB).Pairwise Nat.Coprime := by
  have hinf : ∀ (f : ℕ → Finset ℕ), (∀ k, (f k).card = k + 2) →
      {x | ∃ k, x ∈ f k}.Infinite := by
    intro f hf hfin
    obtain ⟨T, hT⟩ := hfin.exists_finset_coe
    have : ∀ k, f k ⊆ T := by
      intro k x hx
      have : x ∈ ({x | ∃ k, x ∈ f k} : Set ℕ) := ⟨k, hx⟩
      rw [← hT] at this; exact this
    have := card_le_card (this T.card)
    rw [hf] at this; omega
  refine ⟨hinf _ (fun k => (stage_inv k).1.2.1), hinf _ (fun k => (stage_inv k).1.2.2.1), ?_, ?_, ?_⟩
  · rintro ⟨k, hk⟩; have := (stage_inv k).1.1.1 0 hk; omega
  · rintro ⟨k, hk⟩; have := (stage_inv k).1.1.2.1 0 hk; omega
  · rintro x ⟨a, ⟨i, hi⟩, b, ⟨j, hj⟩, rfl⟩ y ⟨a', ⟨i', hi'⟩, b', ⟨j', hj'⟩, rfl⟩ hne
    set m := i + j + i' + j'
    have hg := (stage_inv m).1.1
    have hA := fun t (h : t ≤ m) => (stage_mono h).1
    have hB := fun t (h : t ≤ m) => (stage_mono h).2
    exact hg.2.2 a (hA i (by omega) hi) b (hB j (by omega) hj) a' (hA i' (by omega) hi')
      b' (hB j' (by omega) hj') (fun h => hne (by simp only [Prod.mk.injEq] at h; rw [h.1, h.2]))

theorem part2_count (k x : ℕ) (hx : 2 * Lam (2 * k + 64) ≤ x) :
    (k + 2) ^ 2 ≤ ((setA + setB) ∩ Set.Icc 1 x).ncard := by
  obtain ⟨hg, hGc, hHc, hb⟩ := (stage_inv k).1
  set G := (stage k).1
  set H := (stage k).2
  have hcard := grid_sum_card hg
  rw [hGc, hHc] at hcard
  rw [sq, ← hcard, ← Set.ncard_coe_finset]
  apply Set.ncard_le_ncard
  · intro y hy
    simp only [coe_image, coe_product, Set.mem_image, Set.mem_prod, mem_coe] at hy
    obtain ⟨⟨a, b⟩, ⟨ha, hb'⟩, rfl⟩ := hy
    refine ⟨Set.mem_add.mpr ⟨a, ⟨k, ha⟩, b, ⟨k, hb'⟩, rfl⟩, ?_, ?_⟩
    · have := hg.1 a ha; simp only; omega
    · have := hb a (mem_union_left _ ha); have := hb b (mem_union_right _ hb'); simp only; omega
  · exact (Set.finite_Icc 1 x).subset Set.inter_subset_right

/-! ## Asymptotics for (2) -/

theorem log_T_bound (k : ℕ) :
    Real.log ((2 * Lam (2 * (k + 1) + 64) : ℕ) : ℝ) ≤
      200000 * ((k : ℝ) + 2) * Real.log ((k : ℝ) + 2) := by
  set K : ℝ := (k : ℝ) + 2 with hK
  have hK2 : (2 : ℝ) ≤ K := by simp only [hK]; have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith
  have hl2 := Real.log_two_gt_d9
  have hl2' := Real.log_two_lt_d9
  have hlK : Real.log 2 ≤ Real.log K := Real.log_le_log (by norm_num) hK2
  have hpos : (0 : ℝ) < 2 * k + 66 := by have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith
  have hcast : ((2 * Lam (2 * (k + 1) + 64) : ℕ) : ℝ) =
      2 * (1024 * (2 * (k : ℝ) + 66) ^ 6) ^ (110 * (2 * k + 66)) := by
    unfold Lam; rw [show 2 * (k + 1) + 64 = 2 * k + 66 by ring]; push_cast; rfl
  have hp6 : (0 : ℝ) < (2 * k + 66) ^ 6 := pow_pos hpos 6
  have hb0 : (0 : ℝ) < 1024 * (2 * k + 66) ^ 6 := mul_pos (by norm_num) hp6
  rw [hcast, Real.log_mul (by norm_num) (pow_pos hb0 _).ne', Real.log_pow,
    Real.log_mul (by norm_num) hp6.ne', Real.log_pow]
  have e1 : ((110 * (2 * k + 66) : ℕ) : ℝ) = 110 * (2 * (k : ℝ) + 66) := by push_cast; ring
  have e2 : ((6 : ℕ) : ℝ) = 6 := by norm_num
  rw [e1, e2]
  have h1 : Real.log (2 * k + 66) ≤ 6 * Real.log 2 + Real.log K := by
    have : Real.log (2 * k + 66) ≤ Real.log (64 * K) := by
      apply Real.log_le_log hpos; simp only [hK]; linarith
    rw [Real.log_mul (by norm_num) (by linarith), show (64 : ℝ) = 2 ^ 6 by norm_num,
      Real.log_pow] at this
    push_cast at this; linarith
  have h2 : Real.log 1024 = 10 * Real.log 2 := by
    rw [show (1024 : ℝ) = 2 ^ 10 by norm_num, Real.log_pow]; push_cast; ring
  have h3 : Real.log 1024 + 6 * Real.log (2 * k + 66) ≤ 52 * Real.log K := by
    rw [h2]; linarith
  have h4 : (110 * (2 * (k : ℝ) + 66)) ≤ 3630 * K := by simp only [hK]; linarith
  have h5 : 0 ≤ Real.log 1024 + 6 * Real.log (2 * k + 66) := by
    rw [h2]; have := Real.log_nonneg (show (1 : ℝ) ≤ 2 * k + 66 by linarith); linarith
  have h6 : (0 : ℝ) ≤ 110 * (2 * (k : ℝ) + 66) := by linarith
  have h7 : 110 * (2 * (k : ℝ) + 66) * (Real.log 1024 + 6 * Real.log (2 * k + 66)) ≤
      3630 * K * (52 * Real.log K) := mul_le_mul h4 h3 h5 (by linarith)
  have hKl : 0 ≤ K * Real.log K := mul_nonneg (by linarith) (by linarith)
  nlinarith

theorem loglog_bound (y1 K : ℝ) (hK2 : 2 ≤ K) (hy1e : Real.exp 1 ≤ y1)
    (hy : y1 ≤ 200000 * K * Real.log K) : y1 / Real.log y1 ≤ 200000 * K := by
  have hl2 := Real.log_two_gt_d9
  have hlK : Real.log 2 ≤ Real.log K := Real.log_le_log (by norm_num) hK2
  have hy2e : Real.exp 1 ≤ 200000 * K * Real.log K := hy1e.trans hy
  have hanti := Real.log_div_self_antitoneOn (Set.mem_Ici.mpr hy1e) (Set.mem_Ici.mpr hy2e) hy
  simp only at hanti
  have he1 := Real.exp_one_lt_d9
  have hy1pos : 0 < y1 := lt_of_lt_of_le (Real.exp_pos 1) hy1e
  have hy2pos : 0 < 200000 * K * Real.log K := lt_of_lt_of_le (Real.exp_pos 1) hy2e
  have hly1 : 0 < Real.log y1 := Real.log_pos (by linarith [Real.add_one_le_exp 1])
  have hlKpos : 0 < Real.log K := by linarith
  have hly2 : Real.log K ≤ Real.log (200000 * K * Real.log K) := by
    apply Real.log_le_log (by linarith)
    have : 1 ≤ 200000 * Real.log K := by linarith
    nlinarith
  have h1 := (div_le_div_iff₀ hy2pos hy1pos).mp hanti
  have hq1 : y1 / Real.log y1 ≤ (200000 * K * Real.log K) / Real.log (200000 * K * Real.log K) := by
    rw [div_le_div_iff₀ hly1 (by linarith)]
    linarith [mul_comm y1 (Real.log (200000 * K * Real.log K)),
      mul_comm (200000 * K * Real.log K) (Real.log y1)]
  have hq2 : (200000 * K * Real.log K) / Real.log (200000 * K * Real.log K) ≤ 200000 * K := by
    rw [div_le_iff₀ (by linarith)]
    have : 0 ≤ 200000 * K := by linarith
    nlinarith
  exact hq1.trans hq2

theorem part2 : ∃ A B : Set ℕ,
    (A.Infinite ∧ B.Infinite ∧ 0 ∉ A ∧ 0 ∉ B ∧ (A + B).Pairwise Nat.Coprime) ∧
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℕ in Filter.atTop,
      c * (Real.log x / Real.log (Real.log x)) ^ 2 ≤ (((A + B) ∩ Set.Icc 1 x).ncard : ℝ) := by
  refine ⟨setA, setB, part2_sets, 1 / 200000 ^ 2, by norm_num, ?_⟩
  rw [Filter.eventually_atTop]
  refine ⟨2 * Lam 64, fun x hx => ?_⟩
  set T : ℕ → ℕ := fun k => 2 * Lam (2 * k + 64) with hT
  have hTk : ∀ j, j + 1 ≤ T (j + 1) := by
    intro j
    have := le_Lam (2 * (j + 1) + 64) (by omega)
    have : 2 * (j + 1) + 64 ≤ 1024 * (2 * (j + 1) + 64) ^ 6 := by
      have : 1 ≤ (2 * (j + 1) + 64) ^ 5 := Nat.one_le_pow _ _ (by omega)
      calc 2 * (j + 1) + 64 = (2 * (j + 1) + 64) * 1 := by ring
        _ ≤ (2 * (j + 1) + 64) * (2 * (j + 1) + 64) ^ 5 := Nat.mul_le_mul_left _ this
        _ ≤ 1024 * (2 * (j + 1) + 64) ^ 6 := by ring_nf; omega
    simp only [hT]; omega
  set k := Nat.findGreatest (fun k => T k ≤ x) x with hk
  have hk1 : T k ≤ x := Nat.findGreatest_spec (P := fun k => T k ≤ x) (Nat.zero_le x)
    (by simpa [hT] using hx)
  have hk2 : x < T (k + 1) := by
    by_cases hkx : k + 1 ≤ x
    · have := Nat.findGreatest_is_greatest (P := fun k => T k ≤ x) (Nat.lt_succ_self k) hkx
      simpa using this
    · have := hTk k; omega
  have hcount := part2_count k x hk1
  set K : ℝ := (k : ℝ) + 2 with hK
  have hK2 : (2 : ℝ) ≤ K := by simp only [hK]; have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith
  have hS : K ^ 2 ≤ (((setA + setB) ∩ Set.Icc 1 x).ncard : ℝ) := by
    simp only [hK]; exact_mod_cast hcount
  -- bounds on log x
  have hx16 : 16 ≤ x := by
    have := le_Lam 64 (by norm_num); omega
  have hxpos : (0 : ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  have hl2 := Real.log_two_gt_d9
  have he1 := Real.exp_one_lt_d9
  have hy1e : Real.exp 1 ≤ Real.log x := by
    have : Real.log 16 ≤ Real.log x := Real.log_le_log (by norm_num) (by exact_mod_cast hx16)
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow] at this
    push_cast at this; linarith
  have hy1y2 : Real.log x ≤ 200000 * K * Real.log K := by
    refine le_trans ?_ (log_T_bound k)
    apply Real.log_le_log hxpos
    exact_mod_cast hk2.le
  have hq := loglog_bound (Real.log x) K hK2 hy1e hy1y2
  have hq0 : 0 ≤ Real.log x / Real.log (Real.log x) := by
    have : 0 < Real.log (Real.log x) := Real.log_pos (by linarith [Real.add_one_le_exp 1])
    have : 0 < Real.log x := lt_of_lt_of_le (Real.exp_pos 1) hy1e
    positivity
  have hsq : (Real.log x / Real.log (Real.log x)) ^ 2 ≤ (200000 * K) ^ 2 :=
    pow_le_pow_left₀ hq0 hq 2
  calc 1 / 200000 ^ 2 * (Real.log x / Real.log (Real.log x)) ^ 2 ≤
        1 / 200000 ^ 2 * (200000 * K) ^ 2 := mul_le_mul_of_nonneg_left hsq (by norm_num)
    _ = K ^ 2 := by ring
    _ ≤ _ := hS

/-! ## Blockwise Brun sieve (for (3)) -/

theorem bonferroni_even {β : Type*} (E : Finset β) (J : ℕ) (hJ : Even J) :
    (if E.card = 0 then 1 else 0) ≤
      (∑ D ∈ E.powerset, (if D.card ≤ J then (-1 : ℤ) ^ D.card else 0)) := by
  rw [sum_powerset_apply_card (fun m => if m ≤ J then (-1 : ℤ) ^ m else 0)]
  rcases Nat.eq_zero_or_pos E.card with h0 | hpos
  · rw [h0]; simp
  · rw [if_neg (by omega)]
    obtain ⟨r, hr⟩ : ∃ r, E.card = r + 1 := ⟨E.card - 1, by omega⟩
    rw [hr]
    have key : (∑ m ∈ range (r + 1 + 1), (r + 1).choose m •
        (if m ≤ J then (-1 : ℤ) ^ m else 0)) =
        ∑ m ∈ range (J + 1), ((-1) ^ m * ((r + 1).choose m : ℤ)) := by
      have h1 : (∑ m ∈ range (r + 1 + 1), (r + 1).choose m •
          (if m ≤ J then (-1 : ℤ) ^ m else 0)) =
          ∑ m ∈ range (r + J + 2), (r + 1).choose m • (if m ≤ J then (-1 : ℤ) ^ m else 0) := by
        apply sum_subset
        · intro x hx; simp only [mem_range] at hx ⊢; omega
        · intro x _ hx
          simp only [mem_range, not_lt] at hx
          rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
      have h2 : (∑ m ∈ range (J + 1), ((-1) ^ m * ((r + 1).choose m : ℤ))) =
          ∑ m ∈ range (r + J + 2), (r + 1).choose m • (if m ≤ J then (-1 : ℤ) ^ m else 0) := by
        apply sum_subset_zero_on_sdiff
        · intro x hx; simp only [mem_range] at hx ⊢; omega
        · intro x hx
          simp only [mem_sdiff, mem_range, not_lt] at hx
          rw [if_neg (by omega)]; simp
        · intro x hx
          simp only [mem_range] at hx
          rw [if_pos (by omega), nsmul_eq_mul]; ring
      rw [h1, h2]
    rw [key, Int.alternating_sum_range_choose_eq_choose, hJ.neg_one_pow]
    simp

/-- Density `|Ω p| / p`. -/
noncomputable def wd (Ω : ℕ → Finset ℕ) (p : ℕ) : ℝ := ((Ω p).card : ℝ) / p

/-- Number of `m < L` in the `D`-classes that avoid the classes of every prime of `Q`. -/
def Ncnt (L : ℕ) (Q D : Finset ℕ) (Ω : ℕ → Finset ℕ) : ℕ :=
  ((range L).filter (fun m => (∀ p ∈ D, m % p ∈ Ω p) ∧ ∀ p ∈ Q, m % p ∉ Ω p)).card

/-- Two-sided sieve estimate for the sifting set `Q`, uniformly over progressions `D`. -/
def Claim (L : ℕ) (Q : Finset ℕ) (Ω : ℕ → Finset ℕ) (η R : ℝ) : Prop :=
  ∀ D : Finset ℕ, (∀ p ∈ D, p.Prime) → Disjoint D Q →
    |(Ncnt L Q D Ω : ℝ) - L * (∏ p ∈ D, wd Ω p) * ∏ p ∈ Q, (1 - wd Ω p)| ≤
      η * L * (∏ p ∈ D, wd Ω p) * (∏ p ∈ Q, (1 - wd Ω p)) + R * ∏ p ∈ D, ((Ω p).card : ℝ)

theorem claim_empty (L : ℕ) (Ω : ℕ → Finset ℕ) (hΩ : ∀ p, Ω p ⊆ range p) :
    Claim L ∅ Ω 0 1 := by
  intro D hD _
  have h := count_D_bounds D hD Ω (fun p _ => hΩ p) L
  have : Ncnt L ∅ D Ω = ((range L).filter (fun m => ∀ p ∈ D, m % p ∈ Ω p)).card := by
    unfold Ncnt; congr 1; apply filter_congr; intro m _; simp
  rw [this]
  simp only [prod_empty, mul_one, zero_mul, one_mul, zero_add]
  simpa [wd] using h

/-- Indicator sums over subsets of a block, at a fixed `m`. -/
theorem sum_powerset_ind (B : Finset ℕ) (Ω : ℕ → Finset ℕ) (m : ℕ) (c : Finset ℕ → ℤ) :
    (∑ T ∈ B.powerset, c T * (if ∀ p ∈ T, m % p ∈ Ω p then 1 else 0)) =
      ∑ T ∈ (B.filter (fun p => m % p ∈ Ω p)).powerset, c T := by
  rw [← sum_filter_add_sum_filter_not B.powerset (fun T => ∀ p ∈ T, m % p ∈ Ω p)]
  rw [sum_eq_zero (s := filter (fun T => ¬ ∀ p ∈ T, m % p ∈ Ω p) B.powerset)
    (fun T hT => by rw [(mem_filter.mp hT).2 |> if_neg]; simp), add_zero]
  have : filter (fun T => ∀ p ∈ T, m % p ∈ Ω p) B.powerset =
      (B.filter (fun p => m % p ∈ Ω p)).powerset := by
    ext T
    simp only [mem_filter, mem_powerset, subset_iff]
    constructor
    · rintro ⟨h1, h2⟩ p hp; exact ⟨h1 hp, h2 p hp⟩
    · intro h; exact ⟨fun p hp => (h hp).1, fun p hp => (h hp).2⟩
  rw [this]
  apply sum_congr rfl
  intro T hT
  have : ∀ p ∈ T, m % p ∈ Ω p := fun p hp => (mem_filter.mp (mem_powerset.mp hT hp)).2
  rw [if_pos this]; simp

theorem Ncnt_eq_sum (L : ℕ) (Q D : Finset ℕ) (Ω : ℕ → Finset ℕ) :
    (Ncnt L Q D Ω : ℤ) = ∑ m ∈ range L,
      (if (∀ p ∈ D, m % p ∈ Ω p) ∧ ∀ p ∈ Q, m % p ∉ Ω p then 1 else 0) := by
  unfold Ncnt; rw [card_filter]; push_cast; rfl

/-- Weighted Bonferroni identity: the truncated sum over subsets of the block `B`. -/
theorem bonf_sum (L : ℕ) (Q D B : Finset ℕ) (Ω : ℕ → Finset ℕ) (c : Finset ℕ → ℤ) :
    (∑ T ∈ B.powerset, c T * (Ncnt L Q (D ∪ T) Ω : ℤ)) =
      ∑ m ∈ range L, (if (∀ p ∈ D, m % p ∈ Ω p) ∧ ∀ p ∈ Q, m % p ∉ Ω p then
        ∑ T ∈ (B.filter (fun p => m % p ∈ Ω p)).powerset, c T else 0) := by
  simp_rw [Ncnt_eq_sum, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro m _
  split_ifs with hm
  · rw [← sum_powerset_ind B Ω m c]
    apply sum_congr rfl; intro T _
    congr 1
    by_cases hT : ∀ p ∈ T, m % p ∈ Ω p
    · rw [if_pos hT, if_pos]
      refine ⟨fun p hp => ?_, hm.2⟩
      rcases mem_union.mp hp with h | h
      · exact hm.1 p h
      · exact hT p h
    · rw [if_neg hT, if_neg]
      intro h; exact hT (fun p hp => h.1 p (mem_union_right _ hp))
  · apply sum_eq_zero; intro T _
    rw [if_neg]; · simp
    intro h; exact hm ⟨fun p hp => h.1 p (mem_union_left _ hp), h.2⟩

theorem Ncnt_union_eq (L : ℕ) (Q D B : Finset ℕ) (Ω : ℕ → Finset ℕ) :
    (Ncnt L (Q ∪ B) D Ω : ℤ) = ∑ m ∈ range L,
      (if (∀ p ∈ D, m % p ∈ Ω p) ∧ ∀ p ∈ Q, m % p ∉ Ω p then
        (if (B.filter (fun p => m % p ∈ Ω p)).card = 0 then 1 else 0) else 0) := by
  rw [Ncnt_eq_sum]
  apply sum_congr rfl
  intro m _
  have hB : (B.filter (fun p => m % p ∈ Ω p)).card = 0 ↔ ∀ p ∈ B, m % p ∉ Ω p := by
    rw [card_eq_zero, filter_eq_empty_iff]
  by_cases h1 : (∀ p ∈ D, m % p ∈ Ω p) ∧ ∀ p ∈ Q, m % p ∉ Ω p
  · rw [if_pos h1]
    by_cases h2 : ∀ p ∈ B, m % p ∉ Ω p
    · rw [if_pos (hB.mpr h2), if_pos]
      refine ⟨h1.1, fun p hp => ?_⟩
      rcases mem_union.mp hp with h | h
      · exact h1.2 p h
      · exact h2 p h
    · rw [if_neg (fun h => h2 (hB.mp h)), if_neg]
      intro h; exact h2 (fun p hp => h.2 p (mem_union_right _ hp))
  · rw [if_neg h1, if_neg]
    intro h; exact h1 ⟨h.1, fun p hp => h.2 p (mem_union_left _ hp)⟩

theorem bonf_lower (L : ℕ) (Q D B : Finset ℕ) (Ω : ℕ → Finset ℕ) (J : ℕ) (hJ : Odd J) :
    (∑ T ∈ B.powerset, (if T.card ≤ J then (-1 : ℤ) ^ T.card else 0) *
      (Ncnt L Q (D ∪ T) Ω : ℤ)) ≤ (Ncnt L (Q ∪ B) D Ω : ℤ) := by
  rw [bonf_sum, Ncnt_union_eq]
  apply sum_le_sum; intro m _
  by_cases h : (∀ p ∈ D, m % p ∈ Ω p) ∧ ∀ p ∈ Q, m % p ∉ Ω p
  · rw [if_pos h, if_pos h]; exact bonferroni_odd _ J hJ
  · rw [if_neg h, if_neg h]

theorem bonf_upper (L : ℕ) (Q D B : Finset ℕ) (Ω : ℕ → Finset ℕ) (J : ℕ) (hJ : Even J) :
    (Ncnt L (Q ∪ B) D Ω : ℤ) ≤ (∑ T ∈ B.powerset, (if T.card ≤ J then (-1 : ℤ) ^ T.card else 0) *
      (Ncnt L Q (D ∪ T) Ω : ℤ)) := by
  rw [bonf_sum, Ncnt_union_eq]
  apply sum_le_sum; intro m _
  by_cases h : (∀ p ∈ D, m % p ∈ Ω p) ∧ ∀ p ∈ Q, m % p ∉ Ω p
  · rw [if_pos h, if_pos h]; exact bonferroni_even _ J hJ
  · rw [if_neg h, if_neg h]

theorem key_sum (B : Finset ℕ) (a δ π : Finset ℕ → ℝ) (base η R PD : ℝ) (J : ℕ)
    (hη : 0 ≤ η) (hb : 0 ≤ base) (hR : 0 ≤ R) (hPD : 0 ≤ PD)
    (hδ : ∀ T ∈ B.powerset, 0 ≤ δ T) (hπ : ∀ T ∈ B.powerset, 0 ≤ π T)
    (ha : ∀ T ∈ B.powerset, |a T - base * δ T| ≤ η * base * δ T + R * PD * π T) :
    |(∑ T ∈ B.powerset, (if T.card ≤ J then (-1 : ℝ) ^ T.card else 0) * a T) -
        base * ∑ T ∈ B.powerset, (if T.card ≤ J then (-1 : ℝ) ^ T.card else 0) * δ T| ≤
      η * base * (∑ T ∈ B.powerset, (if T.card ≤ J then δ T else 0)) +
        R * PD * ∑ T ∈ B.powerset, (if T.card ≤ J then π T else 0) := by
  rw [mul_sum, ← sum_sub_distrib, mul_sum, mul_sum, ← sum_add_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun T hT => ?_)
  split_ifs with h
  · have : (-1 : ℝ) ^ T.card * a T - base * ((-1 : ℝ) ^ T.card * δ T) =
        (-1 : ℝ) ^ T.card * (a T - base * δ T) := by ring
    rw [this, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    have := ha T hT; linarith
  · simp

theorem claim_step (L : ℕ) (Q B : Finset ℕ) (Ω : ℕ → Finset ℕ) (η R : ℝ) (hη : 0 ≤ η)
    (hR : 0 ≤ R) (hC : Claim L Q Ω η R) (hQB : Disjoint Q B) (hBp : ∀ p ∈ B, p.Prime)
    (hw : ∀ p, 0 ≤ wd Ω p) (hw1 : ∀ p, wd Ω p ≤ 1) (J : ℕ) (hJ : Odd J) (τ S E η' R' : ℝ)
    (hτ1 : |(∑ T ∈ B.powerset, (if T.card ≤ J then (-1 : ℝ) ^ T.card else 0) *
        ∏ p ∈ T, wd Ω p) - ∏ p ∈ B, (1 - wd Ω p)| ≤ τ)
    (hτ2 : |(∑ T ∈ B.powerset, (if T.card ≤ J + 1 then (-1 : ℝ) ^ T.card else 0) *
        ∏ p ∈ T, wd Ω p) - ∏ p ∈ B, (1 - wd Ω p)| ≤ τ)
    (hS : ∑ T ∈ B.powerset, (if T.card ≤ J + 1 then ∏ p ∈ T, wd Ω p else 0) ≤ S)
    (hE : ∑ T ∈ B.powerset, (if T.card ≤ J + 1 then ∏ p ∈ T, ((Ω p).card : ℝ) else 0) ≤ E)
    (hη' : τ + η * S ≤ η' * ∏ p ∈ B, (1 - wd Ω p)) (hR' : R * E ≤ R') :
    Claim L (Q ∪ B) Ω η' R' := by
  intro D hD hDj
  have hDQ : Disjoint D Q := (disjoint_union_right.mp hDj).1
  have hDB : Disjoint D B := (disjoint_union_right.mp hDj).2
  set VQ := ∏ p ∈ Q, (1 - wd Ω p)
  set VB := ∏ p ∈ B, (1 - wd Ω p)
  set base := (L : ℝ) * (∏ p ∈ D, wd Ω p) * VQ with hbase
  set PD := ∏ p ∈ D, ((Ω p).card : ℝ)
  have hVQ : 0 ≤ VQ := prod_nonneg fun p _ => by linarith [hw1 p]
  have hb : 0 ≤ base := mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
    (prod_nonneg fun p _ => hw p)) hVQ
  have hPD : 0 ≤ PD := prod_nonneg fun p _ => Nat.cast_nonneg _
  set a : Finset ℕ → ℝ := fun T => (Ncnt L Q (D ∪ T) Ω : ℝ)
  set δ : Finset ℕ → ℝ := fun T => ∏ p ∈ T, wd Ω p
  set π : Finset ℕ → ℝ := fun T => ∏ p ∈ T, ((Ω p).card : ℝ)
  have hδ : ∀ T ∈ B.powerset, 0 ≤ δ T := fun T _ => prod_nonneg fun p _ => hw p
  have hπ : ∀ T ∈ B.powerset, 0 ≤ π T := fun T _ => prod_nonneg fun p _ => Nat.cast_nonneg _
  have ha : ∀ T ∈ B.powerset, |a T - base * δ T| ≤ η * base * δ T + R * PD * π T := by
    intro T hT
    have hTB := mem_powerset.mp hT
    have hDT : Disjoint D T := disjoint_of_subset_right hTB hDB
    have h := hC (D ∪ T) (fun p hp => by
      rcases mem_union.mp hp with h | h
      · exact hD p h
      · exact hBp p (hTB h))
      (disjoint_union_left.mpr ⟨hDQ, disjoint_of_subset_left hTB hQB.symm⟩)
    rw [prod_union hDT, prod_union hDT] at h
    have e1 : (L : ℝ) * ((∏ p ∈ D, wd Ω p) * ∏ p ∈ T, wd Ω p) * VQ = base * δ T := by
      simp only [hbase, δ]; ring
    have e2 : η * L * ((∏ p ∈ D, wd Ω p) * ∏ p ∈ T, wd Ω p) * VQ = η * base * δ T := by
      simp only [hbase, δ]; ring
    have e3 : R * ((∏ p ∈ D, ((Ω p).card : ℝ)) * ∏ p ∈ T, ((Ω p).card : ℝ)) = R * PD * π T := by
      simp only [π, PD]; ring
    rw [e1, e2, e3] at h
    exact h
  have k1 := key_sum B a δ π base η R PD J hη hb hR hPD hδ hπ ha
  have k2 := key_sum B a δ π base η R PD (J + 1) hη hb hR hPD hδ hπ ha
  -- monotonicity in the truncation level
  have hSJ : ∑ T ∈ B.powerset, (if T.card ≤ J then δ T else 0) ≤ S := by
    refine le_trans (sum_le_sum fun T hT => ?_) hS
    split_ifs with h1 h2 <;> first | exact le_refl _ | omega | exact hδ T hT
  have hEJ : ∑ T ∈ B.powerset, (if T.card ≤ J then π T else 0) ≤ E := by
    refine le_trans (sum_le_sum fun T hT => ?_) hE
    split_ifs with h1 h2 <;> first | exact le_refl _ | omega | exact hπ T hT
  have hlo := bonf_lower L Q D B Ω J hJ
  have hup := bonf_upper L Q D B Ω (J + 1) (hJ.add_one)
  have hlo' : (∑ T ∈ B.powerset, (if T.card ≤ J then (-1 : ℝ) ^ T.card else 0) * a T) ≤
      (Ncnt L (Q ∪ B) D Ω : ℝ) := by
    have := (Int.cast_le (R := ℝ)).mpr hlo; push_cast at this
    convert this using 2 with T _
  have hup' : (Ncnt L (Q ∪ B) D Ω : ℝ) ≤
      (∑ T ∈ B.powerset, (if T.card ≤ J + 1 then (-1 : ℝ) ^ T.card else 0) * a T) := by
    have := (Int.cast_le (R := ℝ)).mpr hup; push_cast at this
    convert this using 2 with T _
  rw [prod_union hQB]
  have hgoal : (L : ℝ) * (∏ p ∈ D, wd Ω p) * (VQ * VB) = base * VB := by simp only [hbase]; ring
  have hgoal2 : η' * L * (∏ p ∈ D, wd Ω p) * (VQ * VB) = base * (η' * VB) := by
    simp only [hbase]; ring
  rw [hgoal, hgoal2]
  rw [abs_le] at k1 k2 hτ1 hτ2 ⊢
  have hbS : base * (η * ∑ T ∈ B.powerset, (if T.card ≤ J then δ T else 0)) ≤ base * (η * S) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hSJ hη) hb
  have hbS2 : base * (η * ∑ T ∈ B.powerset, (if T.card ≤ J + 1 then δ T else 0)) ≤
      base * (η * S) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hS hη) hb
  have hRE : R * PD * ∑ T ∈ B.powerset, (if T.card ≤ J then π T else 0) ≤ R' * PD := by
    have := mul_le_mul_of_nonneg_left hEJ (mul_nonneg hR hPD)
    nlinarith
  have hRE2 : R * PD * ∑ T ∈ B.powerset, (if T.card ≤ J + 1 then π T else 0) ≤ R' * PD := by
    have := mul_le_mul_of_nonneg_left hE (mul_nonneg hR hPD)
    nlinarith
  have hτb1 := mul_le_mul_of_nonneg_left hτ1.1 hb
  have hτb2 := mul_le_mul_of_nonneg_left hτ2.2 hb
  have hη'b := mul_le_mul_of_nonneg_left hη' hb
  constructor <;> nlinarith

/-! ## Iterating the sieve over dyadic-exponent blocks -/

theorem alt_sum_full (B : Finset ℕ) (w : ℕ → ℝ) (J : ℕ) (hJ : B.card ≤ J) :
    (∑ T ∈ B.powerset, (if T.card ≤ J then (-1 : ℝ) ^ T.card else 0) * ∏ p ∈ T, w p) =
      ∏ p ∈ B, (1 - w p) := by
  rw [show (∏ p ∈ B, (1 - w p)) = ∏ p ∈ B, (1 + (-w p)) by
    apply prod_congr rfl; intro p _; ring, ← sum_powerset_prod]
  apply sum_congr rfl; intro T hT
  rw [if_pos ((card_le_card (mem_powerset.mp hT)).trans hJ), prod_neg]

theorem tail_abs (B : Finset ℕ) (w : ℕ → ℝ) (hw : ∀ p ∈ B, 0 ≤ w p) (J : ℕ) (t : ℝ)
    (ht : 1 ≤ t) :
    |(∑ T ∈ B.powerset, (if T.card ≤ J then (-1 : ℝ) ^ T.card else 0) * ∏ p ∈ T, w p) -
        ∏ p ∈ B, (1 - w p)| ≤ (∏ p ∈ B, (1 + t * w p)) / t ^ (J + 1) := by
  have hV : (∏ p ∈ B, (1 - w p)) = ∑ T ∈ B.powerset, (-1 : ℝ) ^ T.card * ∏ p ∈ T, w p := by
    rw [show (∏ p ∈ B, (1 - w p)) = ∏ p ∈ B, (1 + (-w p)) by
      apply prod_congr rfl; intro p _; ring, ← sum_powerset_prod]
    apply sum_congr rfl; intro D _
    rw [prod_neg]
  have hT : (∏ p ∈ B, (1 + t * w p)) = ∑ T ∈ B.powerset, t ^ T.card * ∏ p ∈ T, w p := by
    rw [← sum_powerset_prod]
    apply sum_congr rfl; intro D _
    rw [prod_mul_distrib, prod_const]
  have htJ : 0 < t ^ (J + 1) := by positivity
  rw [hV, hT, sum_div, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun T hT => ?_)
  have hwD : 0 ≤ ∏ p ∈ T, w p := prod_nonneg fun p hp => hw p (mem_powerset.mp hT hp)
  set X := ∏ p ∈ T, w p
  split_ifs with h
  · simp only [sub_self, abs_zero]; positivity
  · push Not at h
    have h1 : t ^ (J + 1) ≤ t ^ T.card := pow_le_pow_right₀ ht h
    have h2 : X ≤ (t ^ T.card * X) / t ^ (J + 1) := by
      rw [le_div_iff₀ htJ]; nlinarith
    rw [zero_mul, zero_sub, abs_neg, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg hwD]
    exact h2

theorem trunc_le_prod (B : Finset ℕ) (w : ℕ → ℝ) (hw : ∀ p ∈ B, 0 ≤ w p) (J : ℕ) :
    ∑ T ∈ B.powerset, (if T.card ≤ J then ∏ p ∈ T, w p else 0) ≤ ∏ p ∈ B, (1 + w p) := by
  rw [← sum_powerset_prod]
  apply sum_le_sum; intro T hT
  split_ifs
  · exact le_refl _
  · exact prod_nonneg fun p hp => hw p (mem_powerset.mp hT hp)

theorem one_sub_ge_exp (u : ℝ) (hu0 : 0 ≤ u) (hu : u ≤ 1 / 2) : Real.exp (-2 * u) ≤ 1 - u := by
  have he := Real.add_one_le_exp (2 * u)
  have hpos2 : 0 < Real.exp (2 * u) := Real.exp_pos _
  rw [show -2 * u = -(2 * u) by ring, Real.exp_neg, inv_le_iff_one_le_mul₀ hpos2]
  nlinarith

/-- One block of the iteration, with numerical parameters. -/
theorem block_step (L : ℕ) (Q B : Finset ℕ) (Ω : ℕ → Finset ℕ) (r : ℕ) (η R : ℝ) (hη : 0 ≤ η)
    (hR : 0 ≤ R) (hC : Claim L Q Ω η R) (hQB : Disjoint Q B) (hBp : ∀ p ∈ B, p.Prime)
    (hΩ : ∀ p, Ω p ⊆ range p) (hΩr : ∀ p, (Ω p).card ≤ r)
    (lam : ℝ) (hlam : ∑ p ∈ B, wd Ω p ≤ lam) (hhalf : ∀ p ∈ B, wd Ω p ≤ 1 / 2)
    (s : ℝ) (hs : 1 ≤ s) (hsB : (r : ℝ) * B.card ≤ s) (J : ℕ) (hJ : Odd J) :
    Claim L (Q ∪ B) Ω
      ((Real.exp (Real.exp 1 * lam) / Real.exp (J + 1) + η * Real.exp lam) * Real.exp (2 * lam))
      (R * (s ^ (J + 1) * Real.exp 1)) := by
  have hw : ∀ p, 0 ≤ wd Ω p := fun p => by unfold wd; positivity
  have hw1 : ∀ p, wd Ω p ≤ 1 := by
    intro p; unfold wd
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · simp
    · rw [div_le_one (by exact_mod_cast hp)]
      have := card_le_card (hΩ p); rw [card_range] at this; exact_mod_cast this
  have hlam0 : 0 ≤ lam := le_trans (sum_nonneg fun p _ => hw p) hlam
  have he1 : 1 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  set τ := Real.exp (Real.exp 1 * lam) / Real.exp (J + 1)
  have hprod : ∏ p ∈ B, (1 + Real.exp 1 * wd Ω p) ≤ Real.exp (Real.exp 1 * lam) := by
    refine (prod_one_add_le_exp B _ (fun p _ => mul_nonneg (by linarith) (hw p))).trans ?_
    rw [← mul_sum]; exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hlam (by linarith))
  have hpowJ : ∀ j : ℕ, Real.exp 1 ^ j = Real.exp j := fun j => by rw [← Real.exp_nat_mul]; ring_nf
  have hτ1 := tail_abs B (wd Ω) (fun p _ => hw p) J (Real.exp 1) he1
  have hτ2 := tail_abs B (wd Ω) (fun p _ => hw p) (J + 1) (Real.exp 1) he1
  rw [hpowJ] at hτ1 hτ2
  have hτ1' : |(∑ T ∈ B.powerset, (if T.card ≤ J then (-1 : ℝ) ^ T.card else 0) *
        ∏ p ∈ T, wd Ω p) - ∏ p ∈ B, (1 - wd Ω p)| ≤ τ := by
    refine hτ1.trans ?_
    push_cast
    exact div_le_div_of_nonneg_right hprod (Real.exp_pos _).le
  have hτ2' : |(∑ T ∈ B.powerset, (if T.card ≤ J + 1 then (-1 : ℝ) ^ T.card else 0) *
        ∏ p ∈ T, wd Ω p) - ∏ p ∈ B, (1 - wd Ω p)| ≤ τ := by
    refine hτ2.trans ?_
    push_cast
    calc (∏ p ∈ B, (1 + Real.exp 1 * wd Ω p)) / Real.exp ((J : ℝ) + 1 + 1)
        ≤ Real.exp (Real.exp 1 * lam) / Real.exp ((J : ℝ) + 1 + 1) :=
          div_le_div_of_nonneg_right hprod (Real.exp_pos _).le
      _ ≤ τ := by
          apply div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.exp_pos _)
          exact Real.exp_le_exp.mpr (by linarith)
  have hS : ∑ T ∈ B.powerset, (if T.card ≤ J + 1 then ∏ p ∈ T, wd Ω p else 0) ≤
      Real.exp lam := by
    refine (trunc_le_prod B _ (fun p _ => hw p) _).trans
      ((prod_one_add_le_exp B _ (fun p _ => hw p)).trans (Real.exp_le_exp.mpr hlam))
  have hE : ∑ T ∈ B.powerset, (if T.card ≤ J + 1 then ∏ p ∈ T, ((Ω p).card : ℝ) else 0) ≤
      s ^ (J + 1) * Real.exp 1 := by
    refine (error_term_upper B _ (fun p _ => Nat.cast_nonneg _) (J + 1) s hs).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine (prod_one_add_le_exp B _ (fun p _ => by positivity)).trans (Real.exp_le_exp.mpr ?_)
    rw [← sum_div, div_le_one (by linarith)]
    have : ∑ p ∈ B, ((Ω p).card : ℝ) ≤ B.card * r := by
      rw [← nsmul_eq_mul, ← sum_const]
      apply sum_le_sum; intro p _; exact_mod_cast hΩr p
    linarith
  have hVB : Real.exp (-2 * lam) ≤ ∏ p ∈ B, (1 - wd Ω p) := by
    have h1 : Real.exp (-2 * ∑ p ∈ B, wd Ω p) ≤ ∏ p ∈ B, (1 - wd Ω p) := by
      rw [mul_sum, Real.exp_sum]
      exact prod_le_prod (fun p _ => (Real.exp_pos _).le)
        (fun p hp => one_sub_ge_exp _ (hw p) (hhalf p hp))
    exact le_trans (Real.exp_le_exp.mpr (by linarith)) h1
  apply claim_step L Q B Ω η R hη hR hC hQB hBp hw hw1 J hJ τ (Real.exp lam)
    (s ^ (J + 1) * Real.exp 1) _ _ hτ1' hτ2' hS hE _ (le_refl _)
  have hτ0 : 0 ≤ τ := by positivity
  have hx : 0 ≤ τ + η * Real.exp lam := by positivity
  calc τ + η * Real.exp lam = (τ + η * Real.exp lam) * Real.exp (2 * lam) * Real.exp (-2 * lam) := by
        rw [mul_assoc, ← Real.exp_add]; simp
    _ ≤ (τ + η * Real.exp lam) * Real.exp (2 * lam) * ∏ p ∈ B, (1 - wd Ω p) :=
        mul_le_mul_of_nonneg_left hVB (by positivity)

/-! ## The blocks and the resulting lower-bound sieve -/

/-- Primes up to `2^(a 2^i)`. -/
def Qa (a i : ℕ) : Finset ℕ := (range (2 ^ (a * 2 ^ i) + 1)).filter Nat.Prime

/-- Primes in `(2^(a 2^i), 2^(a 2^(i+1))]`. -/
def Bk (a i : ℕ) : Finset ℕ := (Ioc (2 ^ (a * 2 ^ i)) (2 ^ (a * 2 ^ (i + 1)))).filter Nat.Prime

theorem Qa_succ (a i : ℕ) : Qa a (i + 1) = Qa a i ∪ Bk a i := by
  have hle : 2 ^ (a * 2 ^ i) ≤ 2 ^ (a * 2 ^ (i + 1)) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num)
      (by omega)))
  ext p
  simp only [Qa, Bk, mem_union, mem_filter, mem_range, mem_Ioc]
  constructor
  · rintro ⟨h1, h2⟩
    by_cases h : p ≤ 2 ^ (a * 2 ^ i)
    · left; exact ⟨by omega, h2⟩
    · right; exact ⟨⟨by omega, by omega⟩, h2⟩
  · rintro (⟨h1, h2⟩ | ⟨⟨h1, h3⟩, h2⟩)
    · exact ⟨by omega, h2⟩
    · exact ⟨by omega, h2⟩

theorem Qa_Bk_disjoint (a i : ℕ) : Disjoint (Qa a i) (Bk a i) := by
  rw [Finset.disjoint_left]
  intro p h1 h2
  simp only [Qa, Bk, mem_filter, mem_range, mem_Ioc] at h1 h2
  omega

/-- Truncation levels. -/
def Jb (r k i : ℕ) : ℕ := 2 * (10 * r + 6 * r * (k - i) + (k - i)) + 1

theorem Jb_odd (r k i : ℕ) : Odd (Jb r k i) := ⟨10 * r + 6 * r * (k - i) + (k - i), rfl⟩

noncomputable def etaS (r k : ℕ) : ℕ → ℝ
  | 0 => 0
  | i + 1 => (Real.exp (Real.exp 1 * (4 * r)) / Real.exp ((Jb r k (i + 1) : ℕ) + 1) +
      etaS r k i * Real.exp (4 * r)) * Real.exp (2 * (4 * r))

noncomputable def RS (r a k : ℕ) (R0 : ℝ) : ℕ → ℝ
  | 0 => R0
  | i + 1 => RS r a k R0 i * (((r : ℝ) * 2 ^ (a * 2 ^ (i + 1))) ^ (Jb r k (i + 1) + 1) * Real.exp 1)

theorem etaS_nonneg (r k i : ℕ) : 0 ≤ etaS r k i := by
  induction i with
  | zero => simp [etaS]
  | succ i ih => simp only [etaS]; positivity

theorem RS_pos (r a k : ℕ) (hr : 1 ≤ r) (R0 : ℝ) (hR0 : 0 < R0) (i : ℕ) : 0 < RS r a k R0 i := by
  induction i with
  | zero => simpa [RS] using hR0
  | succ i ih =>
    simp only [RS]
    have : (0 : ℝ) < r := by exact_mod_cast hr
    positivity

section Blocks

variable (r a : ℕ) (Ω : ℕ → Finset ℕ)

theorem Bk_recip (i : ℕ) (ha : 1 ≤ a) : ∑ p ∈ Bk a i, (1 : ℝ) / p ≤ 4 := by
  have hb : 1 ≤ a * 2 ^ i := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have h := recip_primes_range (a * 2 ^ i) (a * 2 ^ i) hb
  rw [show a * 2 ^ i + a * 2 ^ i = a * 2 ^ (i + 1) by ring] at h
  refine h.trans ?_
  have hb' : (0 : ℝ) < (a * 2 ^ i : ℕ) := by exact_mod_cast hb
  have : ∀ j ∈ range (a * 2 ^ i), (4 : ℝ) / ((a * 2 ^ i : ℕ) + j) ≤ 4 / (a * 2 ^ i : ℕ) := by
    intro j _
    apply div_le_div_of_nonneg_left (by norm_num) hb'
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    linarith
  refine (sum_le_sum this).trans ?_
  rw [sum_const, card_range, nsmul_eq_mul, mul_div_assoc', mul_comm, mul_div_assoc,
    div_self hb'.ne', mul_one]

theorem Bk_lam (i : ℕ) (ha : 1 ≤ a) (hΩr : ∀ p, (Ω p).card ≤ r) :
    ∑ p ∈ Bk a i, wd Ω p ≤ 4 * r := by
  have h1 : ∀ p ∈ Bk a i, wd Ω p ≤ r * ((1 : ℝ) / p) := by
    intro p _
    unfold wd; rw [mul_one_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hΩr p) (Nat.cast_nonneg _)
  refine (sum_le_sum h1).trans ?_
  rw [← mul_sum]
  have := Bk_recip a i ha
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  nlinarith

theorem Bk_half (i : ℕ) (ha2 : 2 * r ≤ 2 ^ a) (hΩr : ∀ p, (Ω p).card ≤ r) :
    ∀ p ∈ Bk a i, wd Ω p ≤ 1 / 2 := by
  intro p hp
  simp only [Bk, mem_filter, mem_Ioc] at hp
  have h1 : 2 ^ a ≤ 2 ^ (a * 2 ^ i) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_right _ (by positivity))
  have hp2 : 2 * r < p := by omega
  have hpos : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  unfold wd
  rw [div_le_iff₀ hpos]
  have : ((Ω p).card : ℝ) ≤ r := by exact_mod_cast hΩr p
  have : (2 * r : ℝ) < p := by exact_mod_cast hp2
  linarith

theorem Bk_card (i : ℕ) : (Bk a i).card ≤ 2 ^ (a * 2 ^ (i + 1)) := by
  refine (card_filter_le _ _).trans ?_
  simp

theorem claim_base (L : ℕ) (hΩ : ∀ p, Ω p ⊆ range p) :
    Claim L (Qa a 0) Ω 0 (∏ p ∈ Qa a 0, (1 + ((Ω p).card : ℝ))) := by
  have hw : ∀ p, 0 ≤ wd Ω p := fun p => by unfold wd; positivity
  have hw1 : ∀ p, wd Ω p ≤ 1 := by
    intro p; unfold wd
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · simp
    · rw [div_le_one (by exact_mod_cast hp)]
      have := card_le_card (hΩ p); rw [card_range] at this; exact_mod_cast this
  set B := Qa a 0
  set J := 2 * B.card + 1
  have hJ : Odd J := ⟨B.card, rfl⟩
  have h := claim_step L ∅ B Ω 0 1 (le_refl _) (by norm_num) (claim_empty L Ω hΩ)
    (disjoint_empty_left _) (fun p hp => (mem_filter.mp hp).2) hw hw1 J hJ 0
    (∏ p ∈ B, (1 + wd Ω p)) (∏ p ∈ B, (1 + ((Ω p).card : ℝ))) 0
    (∏ p ∈ B, (1 + ((Ω p).card : ℝ)))
    (by rw [alt_sum_full B _ J (by omega)]; simp)
    (by rw [alt_sum_full B _ (J + 1) (by omega)]; simp)
    (trunc_le_prod B _ (fun p _ => hw p) _)
    (trunc_le_prod B _ (fun p _ => Nat.cast_nonneg _) _)
    (by simp) (by simp)
  simpa using h

end Blocks

theorem claim_iter (r a k L : ℕ) (Ω : ℕ → Finset ℕ) (hr : 1 ≤ r) (ha : 1 ≤ a)
    (ha2 : 2 * r ≤ 2 ^ a) (hΩ : ∀ p, Ω p ⊆ range p) (hΩr : ∀ p, (Ω p).card ≤ r) (i : ℕ) :
    Claim L (Qa a i) Ω (etaS r k i) (RS r a k (∏ p ∈ Qa a 0, (1 + ((Ω p).card : ℝ))) i) := by
  have hR0 : 0 < ∏ p ∈ Qa a 0, (1 + ((Ω p).card : ℝ)) := prod_pos fun p _ => by positivity
  induction i with
  | zero => exact claim_base a Ω L hΩ
  | succ i ih =>
    rw [Qa_succ]
    have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
    have hs : (1 : ℝ) ≤ (r : ℝ) * 2 ^ (a * 2 ^ (i + 1)) := by
      have : (1 : ℝ) ≤ 2 ^ (a * 2 ^ (i + 1)) := one_le_pow₀ (by norm_num)
      nlinarith
    have hsB : (r : ℝ) * (Bk a i).card ≤ (r : ℝ) * 2 ^ (a * 2 ^ (i + 1)) := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      exact_mod_cast Bk_card a i
    have h := block_step L (Qa a i) (Bk a i) Ω r (etaS r k i) _ (etaS_nonneg r k i)
      (RS_pos r a k hr _ hR0 i).le ih (Qa_Bk_disjoint a i) (fun p hp => (mem_filter.mp hp).2)
      hΩ hΩr (4 * r) (Bk_lam r a Ω i ha hΩr) (Bk_half r a Ω i ha2 hΩr) _ hs hsB (Jb r k (i + 1))
      (Jb_odd r k (i + 1))
    simpa [etaS, RS] using h

/-! ## Numerical bounds for the iteration -/

theorem etaS_bound (r k : ℕ) (i : ℕ) (hi : i ≤ k) :
    etaS r k i ≤ 1 / 4 * Real.exp (-((12 * r + 1 : ℝ) * ((k - i : ℕ) : ℝ))) := by
  induction i with
  | zero => simp only [etaS]; positivity
  | succ i ih =>
    have ih' := ih (by omega)
    simp only [etaS]
    set j := k - (i + 1) with hj
    have hki : k - i = j + 1 := by omega
    rw [hki] at ih'
    have hJ : (Jb r k (i + 1) : ℝ) = 20 * r + 12 * r * j + 2 * j + 1 := by
      simp only [Jb, ← hj]; push_cast; ring
    rw [hJ]
    have he := Real.exp_one_lt_d9
    have he' := Real.exp_one_gt_d9
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    set c := (12 * r + 1 : ℝ) * j
    -- first term
    have t1 : Real.exp (Real.exp 1 * (4 * r)) / Real.exp (20 * r + 12 * r * j + 2 * j + 1 + 1) *
        Real.exp (2 * (4 * r)) ≤ Real.exp (-c) * Real.exp (-2) := by
      rw [div_mul_eq_mul_div, ← Real.exp_add, div_le_iff₀ (Real.exp_pos _), ← Real.exp_add,
        ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      simp only [c]
      nlinarith
    -- second term
    have t2 : etaS r k i * Real.exp (4 * r) * Real.exp (2 * (4 * r)) ≤
        1 / 4 * (Real.exp (-c) * Real.exp (-1)) := by
      have : etaS r k i * Real.exp (4 * r) * Real.exp (2 * (4 * r)) =
          etaS r k i * Real.exp (12 * r) := by
        rw [mul_assoc, ← Real.exp_add]; ring_nf
      rw [this]
      have h2 : 1 / 4 * Real.exp (-((12 * r + 1 : ℝ) * ((j + 1 : ℕ) : ℝ))) * Real.exp (12 * r) =
          1 / 4 * (Real.exp (-c) * Real.exp (-1)) := by
        rw [mul_assoc, ← Real.exp_add, ← Real.exp_add]; congr 2; simp only [c]; push_cast; ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_right ih' (Real.exp_pos _).le
    have e1 : Real.exp (-1) ≤ 0.37 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]; norm_num; linarith
    have e2 : Real.exp (-2) ≤ 0.14 := by
      have : Real.exp (-2) = Real.exp (-1) * Real.exp (-1) := by rw [← Real.exp_add]; norm_num
      rw [this]; nlinarith [Real.exp_pos (-1)]
    have hc : 0 < Real.exp (-c) := Real.exp_pos _
    rw [add_mul]
    calc _ ≤ Real.exp (-c) * Real.exp (-2) + 1 / 4 * (Real.exp (-c) * Real.exp (-1)) := by
          linarith
      _ ≤ 1 / 4 * Real.exp (-c) := by nlinarith
      _ = _ := by simp only [c]

theorem V_base (a : ℕ) (Ω : ℕ → Finset ℕ) (hΩp : ∀ p, p.Prime → (Ω p).card < p) :
    ((4 : ℝ) ^ (2 ^ a))⁻¹ ≤ ∏ p ∈ Qa a 0, (1 - wd Ω p) := by
  have hQ : ∀ p ∈ Qa a 0, p.Prime ∧ p ≤ 2 ^ a := by
    intro p hp; simp only [Qa, mem_filter, mem_range, pow_zero, mul_one] at hp
    exact ⟨hp.2, by omega⟩
  have h1 : ∀ p ∈ Qa a 0, (1 : ℝ) / p ≤ 1 - wd Ω p := by
    intro p hp
    have hpos : (0 : ℝ) < p := by exact_mod_cast (hQ p hp).1.pos
    have : ((Ω p).card : ℝ) + 1 ≤ p := by exact_mod_cast hΩp p (hQ p hp).1
    unfold wd
    rw [one_sub_div hpos.ne']
    apply div_le_div_of_nonneg_right _ hpos.le
    linarith
  refine le_trans ?_ (prod_le_prod (fun p hp => by
    have hpos : (0 : ℝ) < p := by exact_mod_cast (hQ p hp).1.pos
    positivity) h1)
  rw [prod_div_distrib, prod_const_one, ← one_div]
  have hprod := prod_primes_le (Qa a 0) (2 ^ a) hQ
  have hR : ((∏ p ∈ Qa a 0, p : ℕ) : ℝ) ≤ (4 : ℝ) ^ (2 ^ a) := by exact_mod_cast hprod
  push_cast at hR
  apply one_div_le_one_div_of_le
    (prod_pos (fun p hp => by exact_mod_cast (hQ p hp).1.pos)) hR

theorem V_iter (r a : ℕ) (Ω : ℕ → Finset ℕ) (ha : 1 ≤ a) (ha2 : 2 * r ≤ 2 ^ a)
    (hΩr : ∀ p, (Ω p).card ≤ r) (hΩp : ∀ p, p.Prime → (Ω p).card < p) (i : ℕ) :
    ((4 : ℝ) ^ (2 ^ a))⁻¹ * Real.exp (-8 * r * i) ≤ ∏ p ∈ Qa a i, (1 - wd Ω p) := by
  induction i with
  | zero => simpa using V_base a Ω hΩp
  | succ i ih =>
    rw [Qa_succ, prod_union (Qa_Bk_disjoint a i)]
    have hw : ∀ p, 0 ≤ wd Ω p := fun p => by unfold wd; positivity
    have hB : Real.exp (-8 * r) ≤ ∏ p ∈ Bk a i, (1 - wd Ω p) := by
      have h1 : Real.exp (-2 * ∑ p ∈ Bk a i, wd Ω p) ≤ ∏ p ∈ Bk a i, (1 - wd Ω p) := by
        rw [mul_sum, Real.exp_sum]
        exact prod_le_prod (fun p _ => (Real.exp_pos _).le)
          (fun p hp => one_sub_ge_exp _ (hw p) (Bk_half r a Ω i ha2 hΩr p hp))
      have := Bk_lam r a Ω i ha hΩr
      exact le_trans (Real.exp_le_exp.mpr (by linarith)) h1
    have e : Real.exp (-8 * r * ((i + 1 : ℕ) : ℝ)) = Real.exp (-8 * r * i) * Real.exp (-8 * r) := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    rw [e, ← mul_assoc]
    exact mul_le_mul ih hB (Real.exp_pos _).le (le_trans (by positivity) ih)

theorem geo_sum (k : ℕ) : (∑ j ∈ range (k + 1), 2 ^ j * (k - j + 2)) + k + 4 = 6 * 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ]
    have h1 : ∑ j ∈ range (k + 1), 2 ^ j * (k + 1 - j + 2) =
        ∑ j ∈ range (k + 1), 2 ^ j * (k - j + 2) + ∑ j ∈ range (k + 1), 2 ^ j := by
      rw [← sum_add_distrib]; apply sum_congr rfl; intro j hj
      simp only [mem_range] at hj
      rw [show k + 1 - j + 2 = (k - j + 2) + 1 by omega]; ring
    have h2 : ∑ j ∈ range (k + 1), 2 ^ j + 1 = 2 ^ (k + 1) := by
      clear ih h1
      induction k with
      | zero => simp
      | succ k ih2 => rw [sum_range_succ, pow_succ]; omega
    rw [h1, show k + 1 - (k + 1) + 2 = 2 by omega, pow_succ]
    omega

theorem RS_bound (r a k : ℕ) (hr : 1 ≤ r) (ha2 : 2 * r ≤ 2 ^ a) (R0 : ℝ) (hR0 : 0 < R0) :
    RS r a k R0 k ≤ R0 * Real.exp k * 2 ^ (12 * (12 * r + 2) * (a * 2 ^ k)) := by
  -- exponent bookkeeping
  have main : ∀ i ≤ k, RS r a k R0 i ≤
      R0 * Real.exp i * 2 ^ (2 * a * ∑ j ∈ Finset.Icc 1 i, 2 ^ j * (Jb r k j + 1)) := by
    intro i hi
    induction i with
    | zero => simp [RS]
    | succ i ih =>
      have ih' := ih (by omega)
      simp only [RS]
      rw [Finset.sum_Icc_succ_top (by omega), mul_add, pow_add (2 : ℝ)]
      have hbase : ((r : ℝ) * 2 ^ (a * 2 ^ (i + 1))) ≤ 2 ^ (2 * a * 2 ^ (i + 1)) := by
        have h1 : (r : ℝ) ≤ 2 ^ (a * 2 ^ (i + 1)) := by
          have : r ≤ 2 ^ a := by omega
          have h2 : 2 ^ a ≤ 2 ^ (a * 2 ^ (i + 1)) :=
            Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_right _ (by positivity))
          exact_mod_cast this.trans h2
        calc (r : ℝ) * 2 ^ (a * 2 ^ (i + 1)) ≤ 2 ^ (a * 2 ^ (i + 1)) * 2 ^ (a * 2 ^ (i + 1)) :=
              mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = 2 ^ (2 * a * 2 ^ (i + 1)) := by rw [← pow_add]; congr 1; ring
      have hfac : ((r : ℝ) * 2 ^ (a * 2 ^ (i + 1))) ^ (Jb r k (i + 1) + 1) ≤
          2 ^ (2 * a * (2 ^ (i + 1) * (Jb r k (i + 1) + 1))) := by
        calc ((r : ℝ) * 2 ^ (a * 2 ^ (i + 1))) ^ (Jb r k (i + 1) + 1)
            ≤ (2 ^ (2 * a * 2 ^ (i + 1))) ^ (Jb r k (i + 1) + 1) :=
              pow_le_pow_left₀ (by positivity) hbase _
          _ = _ := by rw [← pow_mul]; congr 1; ring
      have e : Real.exp ((i + 1 : ℕ) : ℝ) = Real.exp i * Real.exp 1 := by
        rw [← Real.exp_add]; push_cast; ring_nf
      rw [e]
      have hRS : 0 ≤ RS r a k R0 i := (RS_pos r a k hr R0 hR0 i).le
      calc RS r a k R0 i * (((r : ℝ) * 2 ^ (a * 2 ^ (i + 1))) ^ (Jb r k (i + 1) + 1) *
            Real.exp 1)
          ≤ (R0 * Real.exp i * 2 ^ (2 * a * ∑ j ∈ Finset.Icc 1 i, 2 ^ j * (Jb r k j + 1))) *
            (2 ^ (2 * a * (2 ^ (i + 1) * (Jb r k (i + 1) + 1))) * Real.exp 1) := by
            apply mul_le_mul ih' (mul_le_mul_of_nonneg_right hfac (Real.exp_pos 1).le)
              (by positivity) (by positivity)
        _ = _ := by ring
  refine (main k le_rfl).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply pow_le_pow_right₀ (by norm_num)
  -- the weighted sum of truncation levels
  have h1 : ∀ j ∈ Finset.Icc 1 k, 2 ^ j * (Jb r k j + 1) ≤ (12 * r + 2) * (2 ^ j * (k - j + 2)) := by
    intro j hj
    simp only [Finset.mem_Icc] at hj
    simp only [Jb]
    have : 2 * (10 * r + 6 * r * (k - j) + (k - j)) + 1 + 1 ≤ (12 * r + 2) * (k - j + 2) := by
      ring_nf; nlinarith
    calc 2 ^ j * (2 * (10 * r + 6 * r * (k - j) + (k - j)) + 1 + 1)
        ≤ 2 ^ j * ((12 * r + 2) * (k - j + 2)) := Nat.mul_le_mul_left _ this
      _ = _ := by ring
  have h2 : ∑ j ∈ Finset.Icc 1 k, 2 ^ j * (k - j + 2) ≤ 6 * 2 ^ k := by
    have := geo_sum k
    have hsub : ∑ j ∈ Finset.Icc 1 k, 2 ^ j * (k - j + 2) ≤
        ∑ j ∈ range (k + 1), 2 ^ j * (k - j + 2) := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro j hj; simp only [Finset.mem_Icc, mem_range] at hj ⊢; omega
      · intro _ _ _; positivity
    omega
  calc 2 * a * ∑ j ∈ Finset.Icc 1 k, 2 ^ j * (Jb r k j + 1)
      ≤ 2 * a * ((12 * r + 2) * ∑ j ∈ Finset.Icc 1 k, 2 ^ j * (k - j + 2)) := by
        apply Nat.mul_le_mul_left; rw [mul_sum]; exact sum_le_sum h1
    _ ≤ 2 * a * ((12 * r + 2) * (6 * 2 ^ k)) := by
        apply Nat.mul_le_mul_left; exact Nat.mul_le_mul_left _ h2
    _ = 12 * (12 * r + 2) * (a * 2 ^ k) := by ring

/-- The lower-bound sieve at level `2^(a 2^k)`. -/
theorem sieve_final (r a k L : ℕ) (Ω : ℕ → Finset ℕ) (hr : 1 ≤ r) (ha : 1 ≤ a)
    (ha2 : 2 * r ≤ 2 ^ a) (hΩ : ∀ p, Ω p ⊆ range p) (hΩr : ∀ p, (Ω p).card ≤ r)
    (hΩp : ∀ p, p.Prime → (Ω p).card < p) :
    3 / 4 * L * (((4 : ℝ) ^ (2 ^ a))⁻¹ * Real.exp (-8 * r * k)) -
        ((r : ℝ) + 1) ^ (2 ^ a + 1) * Real.exp k * 2 ^ (12 * (12 * r + 2) * (a * 2 ^ k)) ≤
      (((range L).filter (fun m => ∀ p ∈ Qa a k, m % p ∉ Ω p)).card : ℝ) := by
  set R0 := ∏ p ∈ Qa a 0, (1 + ((Ω p).card : ℝ))
  have hR0 : 0 < R0 := prod_pos fun p _ => by positivity
  have hR0b : R0 ≤ ((r : ℝ) + 1) ^ (2 ^ a + 1) := by
    calc R0 ≤ ∏ p ∈ Qa a 0, ((r : ℝ) + 1) := by
          apply prod_le_prod (fun p _ => by positivity)
          intro p _; have : ((Ω p).card : ℝ) ≤ r := by exact_mod_cast hΩr p
          linarith
      _ = ((r : ℝ) + 1) ^ (Qa a 0).card := prod_const _
      _ ≤ ((r : ℝ) + 1) ^ (2 ^ a + 1) := by
          apply pow_le_pow_right₀ (by have : (0 : ℝ) ≤ r := Nat.cast_nonneg r; linarith)
          refine (card_filter_le _ _).trans ?_
          simp
  have hC := claim_iter r a k L Ω hr ha ha2 hΩ hΩr k ∅ (by simp) (disjoint_empty_left _)
  have hN : Ncnt L (Qa a k) ∅ Ω = ((range L).filter (fun m => ∀ p ∈ Qa a k, m % p ∉ Ω p)).card := by
    unfold Ncnt; congr 1; apply filter_congr; intro m _; simp
  rw [hN] at hC
  simp only [prod_empty, mul_one] at hC
  have hη := etaS_bound r k k le_rfl
  simp only [Nat.sub_self, Nat.cast_zero, mul_zero, neg_zero, Real.exp_zero, mul_one] at hη
  have hV := V_iter r a Ω ha ha2 hΩr hΩp k
  have hRS := RS_bound r a k hr ha2 R0 hR0
  set V := ∏ p ∈ Qa a k, (1 - wd Ω p)
  have hV0 : 0 ≤ V := le_trans (by positivity) hV
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hLV : 0 ≤ (L : ℝ) * V := mul_nonneg hL0 hV0
  rw [abs_le] at hC
  have h1 : 3 / 4 * L * (((4 : ℝ) ^ (2 ^ a))⁻¹ * Real.exp (-8 * r * k)) ≤ 3 / 4 * (L * V) := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hV hL0)
      (by norm_num)
  have h2 : RS r a k R0 k ≤ ((r : ℝ) + 1) ^ (2 ^ a + 1) * Real.exp k *
      2 ^ (12 * (12 * r + 2) * (a * 2 ^ k)) := by
    refine hRS.trans ?_
    apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hR0b (Real.exp_pos _).le)
      (by positivity)
  have h3 : etaS r k k * L * V ≤ 1 / 4 * (L * V) := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hη hLV
  linarith [hC.1]

/-! ## (3): independent sets, conflict degrees and block insertion -/

/-- Greedy independent set in a graph of bounded degree. -/
theorem greedy_indep (adj : ℕ → ℕ → Prop) (hsymm : ∀ u v, adj u v → adj v u) (Δ : ℕ) :
    ∀ C : Finset ℕ, (∀ u ∈ C, ∃ S : Finset ℕ, S.card ≤ Δ ∧ ∀ v ∈ C, v ≠ u → adj u v → v ∈ S) →
      ∃ U ⊆ C, (∀ u ∈ U, ∀ v ∈ U, u ≠ v → ¬ adj u v) ∧ C.card ≤ (Δ + 1) * U.card := by
  classical
  intro C
  induction h : C.card using Nat.strong_induction_on generalizing C with
  | _ n ih =>
    intro hdeg
    rcases C.eq_empty_or_nonempty with hC | ⟨u, hu⟩
    · exact ⟨∅, empty_subset _, by simp, by simp [hC] at h; omega⟩
    · obtain ⟨S, hS, hSu⟩ := hdeg u hu
      set C' := (C.erase u).filter (fun v => v ∉ S)
      have hC'sub : C' ⊆ C := fun v hv => mem_of_mem_erase (mem_filter.mp hv).1
      have hcard : C.card ≤ C'.card + Δ + 1 := by
        have h1 : C.erase u ⊆ C' ∪ S := by
          intro v hv
          by_cases hvS : v ∈ S
          · exact mem_union_right _ hvS
          · exact mem_union_left _ (mem_filter.mpr ⟨hv, hvS⟩)
        have h2 := (card_le_card h1).trans (card_union_le _ _)
        have h3 := card_erase_add_one hu
        omega
      have hlt : C'.card < n := by
        have : C'.card < C.card := card_lt_card ⟨hC'sub, fun hsub => by
          have := hsub hu; simp [C'] at this⟩
        omega
      obtain ⟨U', hU'sub, hU'ind, hU'card⟩ := ih C'.card hlt C' rfl (fun v hv => by
        obtain ⟨S', hS', hS'v⟩ := hdeg v (hC'sub hv)
        exact ⟨S', hS', fun w hw hwv hadj => hS'v w (hC'sub hw) hwv hadj⟩)
      have huU' : u ∉ U' := fun hu' => by have := hU'sub hu'; simp [C'] at this
      refine ⟨insert u U', insert_subset hu (hU'sub.trans hC'sub), ?_, ?_⟩
      · intro x hx y hy hxy
        have notadj : ∀ v ∈ U', ¬ adj u v := by
          intro v hv hadj
          have hv' := hU'sub hv
          simp only [C', mem_filter, mem_erase] at hv'
          exact hv'.2 (hSu v hv'.1.2 hv'.1.1 hadj)
        by_cases hxu : x = u <;> by_cases hyu : y = u
        · exact absurd (hxu.trans hyu.symm) hxy
        · subst hxu; exact notadj y ((mem_insert.mp hy).resolve_left hyu)
        · subst hyu; exact fun h => notadj x ((mem_insert.mp hx).resolve_left hxu) (hsymm _ _ h)
        · exact hU'ind x ((mem_insert.mp hx).resolve_left hxu) y
            ((mem_insert.mp hy).resolve_left hyu) hxy
      · rw [card_insert_of_notMem huU']; nlinarith

/-- `m` avoids the residue classes `-h` modulo every prime of `P`. -/
theorem avoid_iff (H : Finset ℕ) (p m : ℕ) (hp : 0 < p) :
    m % p ∉ omegaSet H p ↔ ∀ h ∈ H, ¬ p ∣ m + h := by
  simp only [omegaSet, mem_filter, mem_range, not_and, not_exists]
  constructor
  · intro h1 h hh hd
    apply h1 (Nat.mod_lt _ hp) h hh
    rw [Nat.dvd_iff_mod_eq_zero] at hd ⊢; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; exact hd
  · intro h1 _ h hh hd
    apply h1 h hh
    rw [Nat.dvd_iff_mod_eq_zero] at hd ⊢; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod] at hd
    exact hd

/-- Number of prime factors of `n` when all of them exceed `Y`. -/
theorem card_primeFactors_le (n Y M : ℕ) (hn : 0 < n) (hY : ∀ q ∈ n.primeFactors, Y < q)
    (hM : n < (Y + 1) ^ (M + 1)) : n.primeFactors.card ≤ M := by
  have h1 : (Y + 1) ^ n.primeFactors.card ≤ n := by
    calc (Y + 1) ^ n.primeFactors.card ≤ ∏ q ∈ n.primeFactors, q :=
          pow_card_le_prod _ _ _ fun q hq => hY q hq
      _ ≤ n := Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)
  by_contra hc; push Not at hc
  have : (Y + 1) ^ (M + 1) ≤ (Y + 1) ^ n.primeFactors.card :=
    Nat.pow_le_pow_right (by omega) hc
  omega

theorem card_dvd_class (L q h : ℕ) (hq : 0 < q) :
    ((range L).filter (fun v => q ∣ v + h)).card ≤ L / q + 1 := by
  refine le_trans (card_le_card (t := (range L).filter (fun v => v % q = (q - h % q) % q)) ?_)
    (card_class L q _ hq (Nat.mod_lt _ hq)).2
  intro v hv
  simp only [mem_filter, mem_range] at hv ⊢
  refine ⟨hv.1, res_eq_of_dvd hq (Nat.mod_lt _ hq) ?_⟩
  have := hv.2
  rw [Nat.dvd_iff_mod_eq_zero] at this ⊢; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; exact this

/-- Conflict degree of a candidate. -/
theorem conflict_degree (H : Finset ℕ) (L Y M u : ℕ) (hY2 : 2 ≤ Y)
    (hu : ∀ q, q.Prime → q ≤ Y → ∀ h ∈ H, ¬ q ∣ u + h)
    (hsize : ∀ h ∈ H, u + h < (Y + 1) ^ (M + 1)) :
    ∃ S : Finset ℕ, S.card ≤ H.card * (M * (H.card * (L / (Y + 1) + 1))) ∧
      ∀ v ∈ range L, (∃ h ∈ H, ∃ h' ∈ H, ∃ q, q.Prime ∧ q ∣ u + h ∧ q ∣ v + h') → v ∈ S := by
  classical
  refine ⟨H.biUnion (fun h => (u + h).primeFactors.biUnion
    (fun q => H.biUnion (fun h' => (range L).filter (fun v => q ∣ v + h')))), ?_, ?_⟩
  · refine (card_biUnion_le).trans ?_
    rw [← smul_eq_mul, ← sum_const]
    apply sum_le_sum; intro h hh
    refine (card_biUnion_le).trans ?_
    have hpos : 0 < u + h := by
      rcases Nat.eq_zero_or_pos (u + h) with h0 | h0
      · exfalso
        exact hu 2 Nat.prime_two hY2 h hh (by rw [h0]; exact dvd_zero 2)
      · exact h0
    have hfac : (u + h).primeFactors.card ≤ M := by
      apply card_primeFactors_le _ Y M hpos _ (hsize h hh)
      intro q hq
      by_contra hc; push Not at hc
      exact hu q (Nat.prime_of_mem_primeFactors hq) hc h hh (Nat.dvd_of_mem_primeFactors hq)
    calc ∑ q ∈ (u + h).primeFactors, (H.biUnion fun h' =>
            (range L).filter (fun v => q ∣ v + h')).card
        ≤ ∑ q ∈ (u + h).primeFactors, H.card * (L / (Y + 1) + 1) := by
          apply sum_le_sum; intro q hq
          refine (card_biUnion_le).trans ?_
          rw [← smul_eq_mul, ← sum_const]
          apply sum_le_sum; intro h' _
          have hqY : Y + 1 ≤ q := by
            by_contra hc; push Not at hc
            exact hu q (Nat.prime_of_mem_primeFactors hq) (by omega) h hh
              (Nat.dvd_of_mem_primeFactors hq)
          refine (card_dvd_class L q h' (by omega)).trans ?_
          have := Nat.div_le_div_left hqY (by omega : 0 < Y + 1) (a := L)
          omega
      _ = (u + h).primeFactors.card * (H.card * (L / (Y + 1) + 1)) := by
          rw [sum_const, smul_eq_mul]
      _ ≤ M * (H.card * (L / (Y + 1) + 1)) := Nat.mul_le_mul_right _ hfac
  · rintro v hv ⟨h, hh, h', hh', q, hq, hq1, hq2⟩
    have hpos : u + h ≠ 0 := by
      intro h0
      exact hu 2 Nat.prime_two hY2 h hh (by rw [h0]; exact dvd_zero 2)
    simp only [mem_biUnion, mem_filter]
    exact ⟨h, hh, q, Nat.mem_primeFactors.mpr ⟨hq, hq1, hpos⟩, h', hh', hv, hq2⟩

/-! ## (3): inserting a large block of rows -/

theorem block_grid {G H U : Finset ℕ} (hg : IsGrid G H) (hU0 : ∀ u ∈ U, 0 < u)
    (hrow : ∀ u ∈ U, IsGrid (insert u G) H)
    (hind : ∀ u ∈ U, ∀ v ∈ U, u ≠ v →
      ¬ ∃ h ∈ H, ∃ h' ∈ H, ∃ q, q.Prime ∧ q ∣ u + h ∧ q ∣ v + h') :
    IsGrid (G ∪ U) H := by
  refine ⟨fun x hx => ?_, hg.2.1, fun x hx h hh y hy h' hh' hne => ?_⟩
  · rcases mem_union.mp hx with hx | hx
    · exact hg.1 x hx
    · exact hU0 x hx
  · rcases mem_union.mp hx with hxG | hxU <;> rcases mem_union.mp hy with hyG | hyU
    · exact hg.2.2 x hxG h hh y hyG h' hh' hne
    · exact ((hrow y hyU).2.2 y (mem_insert_self _ _) h' hh' x (mem_insert_of_mem hxG) h hh
        (fun e => hne (by simp only [Prod.mk.injEq] at e ⊢; exact ⟨e.1.symm, e.2.symm⟩))).symm
    · exact (hrow x hxU).2.2 x (mem_insert_self _ _) h hh y (mem_insert_of_mem hyG) h' hh' hne
    · by_cases hxy : x = y
      · subst hxy
        exact (hrow x hxU).2.2 x (mem_insert_self _ _) h hh x (mem_insert_self _ _) h' hh' hne
      · apply Nat.coprime_of_dvd
        intro q hq h1 h2
        exact hind x hxU y hyU hxy ⟨h, hh, h', hh', q, hq, h1, h2⟩

theorem delta_aux (r M q x : ℝ) (hr1 : 1 ≤ r) (hM1 : 1 ≤ M) (hq1 : 1 ≤ q) (hx : x ≤ q)
    (hx0 : 0 ≤ x) : r * (M * (r * (x + 1))) + 1 ≤ 3 * r ^ 2 * M * q := by
  have h0 : 0 ≤ r * M := by positivity
  have h1 : r * (M * (r * (x + 1))) ≤ r * (M * (r * (q + q))) := by
    have : r * (x + 1) ≤ r * (q + q) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have := mul_le_mul_of_nonneg_left this (by linarith : (0 : ℝ) ≤ M)
    exact mul_le_mul_of_nonneg_left this (by linarith)
  have h2 : (1 : ℝ) ≤ r ^ 2 * M * q := by
    have : (1 : ℝ) ≤ r ^ 2 := one_le_pow₀ hr1
    have : (1 : ℝ) ≤ r ^ 2 * M := by nlinarith
    nlinarith
  nlinarith

theorem size_aux (r M q y v c u u' g d : ℝ) (hr1 : 1 ≤ r) (hM1 : 1 ≤ M) (hq1 : 1 ≤ q) (hy : 0 < y)
    (hd : d ≤ 3 * r ^ 2 * M * q) (hC1 : q * y * v / 2 ≤ c) (hcu : c ≤ d * u) (hu0 : 0 ≤ u)
    (huu : u ≤ u' + g + 1) : y * v / (6 * r ^ 2 * M) - g - 1 ≤ u' := by
  have hpos : (0 : ℝ) < 6 * r ^ 2 * M := by positivity
  have h3 : d * u ≤ 3 * r ^ 2 * M * q * u := mul_le_mul_of_nonneg_right hd hu0
  have key : q * (y * v) ≤ q * (6 * r ^ 2 * M * u) := by nlinarith
  have key2 : y * v ≤ 6 * r ^ 2 * M * u := le_of_mul_le_mul_left key (by linarith)
  have : y * v / (6 * r ^ 2 * M) ≤ u := by rw [div_le_iff₀ hpos]; linarith
  linarith

/-- The sieve level, the volume factor and the exponent used for one block. -/
def Yk (r k : ℕ) : ℕ := 2 ^ ((r + 1) * 2 ^ (k + 1))

noncomputable def V0 (r k : ℕ) : ℝ := ((4 : ℝ) ^ (2 ^ (r + 1)))⁻¹ * Real.exp (-8 * r * (k + 1 : ℕ))

def Mr (r : ℕ) : ℕ := 144 * r + 25

theorem block_exists {G H : Finset ℕ} (hg : IsGrid G H) (hG2 : 2 ≤ G.card) (hH1 : 1 ≤ H.card)
    (k : ℕ) (hQ : gridQ G H ≤ Yk H.card k) (hHY : ∀ h ∈ H, h ≤ Yk H.card k)
    (hc : 4 * ((H.card : ℝ) + 1) ^ (2 ^ (H.card + 1) + 1) * Real.exp (k + 1 : ℕ) ≤
      (Yk H.card k : ℝ) * V0 H.card k) :
    ∃ U : Finset ℕ, IsGrid (G ∪ U) H ∧ (∀ u ∈ U, u < Yk H.card k ^ Mr H.card) ∧ Disjoint G U ∧
      (Yk H.card k : ℝ) * V0 H.card k / (6 * H.card ^ 2 * Mr H.card) - G.card - 1 ≤ U.card := by
  classical
  set r := H.card with hr
  set a := r + 1 with ha
  set Y := Yk r k with hY
  set M := Mr r with hM
  set L := Y ^ M with hL
  have hYdef : Y = 2 ^ (a * 2 ^ (k + 1)) := rfl
  clear_value L
  clear_value M Y
  have hY2 : 2 ≤ Y := by
    rw [hYdef]
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (a * 2 ^ (k + 1)) := Nat.pow_le_pow_right (by norm_num)
          (Nat.one_le_iff_ne_zero.mpr (by positivity))
  have hM1 : 1 ≤ M := by simp only [hM, Mr]; omega
  have ha2 : 2 * r ≤ 2 ^ a := by
    have := Nat.lt_two_pow_self (n := r); rw [ha, pow_succ]; omega
  have hΩ : ∀ p, omegaSet H p ⊆ range p := fun p => filter_subset _ _
  have hΩr : ∀ p, (omegaSet H p).card ≤ r := fun p => by
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · simp [omegaSet]
    · exact omegaSet_card_le H p hp
  have hΩp : ∀ p, p.Prime → (omegaSet H p).card < p := fun p hp => omegaSet_card_lt hg hG2 hp
  have hS := sieve_final r a (k + 1) L (omegaSet H) hH1 (by omega) ha2 hΩ hΩr hΩp
  set C := (range L).filter (fun m => ∀ p ∈ Qa a (k + 1), m % p ∉ omegaSet H p) with hC
  -- the candidates are numerous
  set y : ℝ := (Y : ℝ) with hy
  have hy1 : (2 : ℝ) ≤ y := by simp only [hy]; exact_mod_cast hY2
  set v := V0 r k with hv
  have hv0 : 0 < v := by simp only [hv, V0]; positivity
  have hC1 : (L : ℝ) * v / 2 ≤ C.card := by
    have e1 : (2 : ℝ) ^ (12 * (12 * r + 2) * (a * 2 ^ (k + 1))) = y ^ (144 * r + 24) := by
      simp only [hy, hYdef]; push_cast; rw [← pow_mul]; congr 1; ring
    have e2 : (L : ℝ) = y ^ (144 * r + 24) * y := by
      simp only [hL, hM, Mr, hy]; push_cast; rw [← pow_succ]
    rw [e1] at hS
    have hv' : ((4 : ℝ) ^ (2 ^ a))⁻¹ * Real.exp (-8 * r * (k + 1 : ℕ)) = v := by
      simp only [hv, V0, ha]
    rw [hv'] at hS
    have hP : 0 ≤ y ^ (144 * r + 24) := by positivity
    have hc' : 4 * ((r : ℝ) + 1) ^ (2 ^ a + 1) * Real.exp (k + 1 : ℕ) ≤ y * v := hc
    rw [e2]
    have := mul_le_mul_of_nonneg_left hc' hP
    nlinarith
  -- conflict degrees
  set Δ := r * (M * (r * (L / (Y + 1) + 1))) with hΔ
  clear_value Δ
  have hdeg : ∀ u ∈ C, ∃ S : Finset ℕ, S.card ≤ Δ ∧ ∀ w ∈ C, w ≠ u →
      (∃ h ∈ H, ∃ h' ∈ H, ∃ q, q.Prime ∧ q ∣ u + h ∧ q ∣ w + h') → w ∈ S := by
    intro u hu
    simp only [hC, mem_filter, mem_range] at hu
    have hu' : ∀ q, q.Prime → q ≤ Y → ∀ h ∈ H, ¬ q ∣ u + h := by
      intro q hq hqY h hh
      have hmem : q ∈ Qa a (k + 1) := by
        simp only [Qa, mem_filter, mem_range]; exact ⟨by rw [← hYdef]; omega, hq⟩
      have := hu.2 q hmem
      rw [avoid_iff H q u hq.pos] at this
      exact this h hh
    have hsize : ∀ h ∈ H, u + h < (Y + 1) ^ (M + 1) := by
      intro h hh
      have h1 : Y ^ M * (Y + 1) ≤ (Y + 1) ^ (M + 1) := by
        rw [pow_succ]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
      have h2 : 1 ≤ Y ^ M := Nat.one_le_pow _ _ (by omega)
      have h3 := hHY h hh
      have h4 : Y ≤ Y ^ M * Y := Nat.le_mul_of_pos_left _ (by omega)
      have : u < Y ^ M := by rw [← hL]; exact hu.1
      nlinarith
    obtain ⟨S, hS1, hS2⟩ := conflict_degree H L Y M u (by omega) hu' hsize
    exact ⟨S, by rw [hΔ]; exact hS1, fun w hw _ hadj => hS2 w (mem_filter.mp hw).1 hadj⟩
  obtain ⟨U, hUC, hUind, hUcard⟩ := greedy_indep
    (fun u w => ∃ h ∈ H, ∃ h' ∈ H, ∃ q, q.Prime ∧ q ∣ u + h ∧ q ∣ w + h')
    (fun u w ⟨h, hh, h', hh', q, hq, h1, h2⟩ => ⟨h', hh', h, hh, q, hq, h2, h1⟩) Δ C hdeg
  -- remove the old rows and zero
  set U' := U.filter (fun u => u ∉ G ∧ 0 < u) with hU'
  have hU'card : U.card ≤ U'.card + G.card + 1 := by
    have h1 : U ⊆ U' ∪ insert 0 G := by
      intro u hu
      by_cases h : u ∉ G ∧ 0 < u
      · exact mem_union_left _ (mem_filter.mpr ⟨hu, h⟩)
      · apply mem_union_right
        rw [not_and_or] at h
        rcases h with h | h
        · exact mem_insert_of_mem (not_not.mp h)
        · rw [show u = 0 by omega]; exact mem_insert_self _ _
    have := (card_le_card h1).trans (card_union_le _ _)
    have := card_insert_le 0 G
    omega
  refine ⟨U', block_grid hg (fun u hu => (mem_filter.mp hu).2.2) (fun u hu => ?_) ?_, ?_, ?_, ?_⟩
  · have hu := mem_filter.mp hu
    have huC := (mem_filter.mp (hUC hu.1)).2
    apply extend_row hg u hu.2.2
    intro p hp
    apply huC p
    simp only [Qa, mem_filter, mem_range]
    have := Nat.le_of_mem_primeFactors hp
    exact ⟨by rw [← hYdef]; omega, Nat.prime_of_mem_primeFactors hp⟩
  · intro u hu w hw huw
    exact hUind u (mem_filter.mp hu).1 w (mem_filter.mp hw).1 huw
  · intro u hu
    exact mem_range.mp (mem_filter.mp (hUC (mem_filter.mp hu).1)).1
  · rw [Finset.disjoint_left]
    intro u huG huU
    exact (mem_filter.mp huU).2.1 huG
  · -- the size of the block
    have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hH1
    have hM1' : (1 : ℝ) ≤ M := by exact_mod_cast hM1
    have hq1 : 1 ≤ (L : ℝ) / y := by
      have : (L : ℝ) = y ^ (M - 1) * y := by
        rw [hL, hy]; push_cast; rw [← pow_succ]; congr 1; omega
      rw [this, mul_div_assoc, div_self (by linarith), mul_one]
      exact one_le_pow₀ (by linarith)
    have hdiv : ((L / (Y + 1) : ℕ) : ℝ) ≤ (L : ℝ) / y := by
      refine (Nat.cast_div_le).trans ?_
      apply div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by linarith)
      rw [hy]; push_cast; linarith
    have hΔr : ((Δ + 1 : ℕ) : ℝ) ≤ 3 * r ^ 2 * M * ((L : ℝ) / y) := by
      rw [hΔ]; push_cast
      exact delta_aux _ _ _ _ hr1 hM1' hq1 hdiv (Nat.cast_nonneg _)
    have hUC' : (C.card : ℝ) ≤ ((Δ + 1 : ℕ) : ℝ) * U.card := by exact_mod_cast hUcard
    have hUU' : (U.card : ℝ) ≤ U'.card + G.card + 1 := by exact_mod_cast hU'card
    have hLq : (L : ℝ) = ((L : ℝ) / y) * y := by field_simp
    rw [hLq] at hC1
    have := size_aux r M ((L : ℝ) / y) y v C.card U.card U'.card G.card _ hr1 hM1' hq1
      (by linarith) hΔr hC1 hUC' (Nat.cast_nonneg _) hUU'
    rw [hy] at this
    push_cast
    exact this

/-! ## (3): growth, one stage, and the final construction -/

theorem sq_le_two_pow (k : ℕ) (hk : 4 ≤ k) : k ^ 2 ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have : (k + 1) ^ 2 ≤ 2 * k ^ 2 := by nlinarith
    rw [pow_succ 2 k]; omega

theorem lin_le_two_pow (D k : ℕ) (hk : D + 4 ≤ k) : D * (k + 1) ≤ 2 ^ k := by
  have := sq_le_two_pow k (by omega)
  nlinarith

theorem growth (C c : ℝ) (hc : 0 ≤ c) :
    ∀ᶠ k : ℕ in Filter.atTop, C * Real.exp (c * k) ≤ (2 : ℝ) ^ (2 ^ k) := by
  set C' := max C 1
  have hC' : 1 ≤ C' := le_max_right _ _
  have hlog : 0 ≤ Real.log C' := Real.log_nonneg hC'
  set D := ⌈2 * (Real.log C' + c)⌉₊
  rw [Filter.eventually_atTop]
  refine ⟨D + 4, fun k hk => ?_⟩
  have h1 := lin_le_two_pow D k hk
  have h1' : (D : ℝ) * (k + 1) ≤ (2 : ℝ) ^ k := by exact_mod_cast h1
  have hD : 2 * (Real.log C' + c) ≤ D := Nat.le_ceil _
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hl2 := Real.log_two_gt_d9
  have e : (2 : ℝ) ^ (2 ^ k) = Real.exp (((2 ^ k : ℕ) : ℝ) * Real.log 2) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  rw [e]
  push_cast
  calc C * Real.exp (c * k) ≤ C' * Real.exp (c * k) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
    _ = Real.exp (Real.log C' + c * k) := by rw [Real.exp_add, Real.exp_log (by linarith)]
    _ ≤ Real.exp (2 ^ k * Real.log 2) := by
      apply Real.exp_le_exp.mpr
      have h2 : 2 * (Real.log C' + c * k) ≤ D * (k + 1) := by nlinarith
      have h3 : (0 : ℝ) ≤ 2 ^ k := by positivity
      nlinarith

theorem two_pow_le_W (r k : ℕ) : 2 ^ (2 ^ k) ≤ 2 ^ ((r + 1) * 2 ^ k) :=
  Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_left _ (by omega))

theorem Yk_eq (r k : ℕ) : Yk r k = (2 ^ ((r + 1) * 2 ^ k)) ^ 2 := by
  unfold Yk; rw [← pow_mul]; congr 1; ring

/-- The sums of a grid in `[1, x]`. -/
def sumsLe (G H : Finset ℕ) (x : ℕ) : Finset ℕ :=
  ((G ×ˢ H).image (fun p => p.1 + p.2)).filter (fun s => 1 ≤ s ∧ s ≤ x)

theorem step3 (F : ℕ → ℝ) (hF1 : ∀ x, 1 ≤ F x)
    (hF : Filter.Tendsto (fun x : ℕ => Real.log (F x) / Real.log x) Filter.atTop (nhds 0))
    (G H : Finset ℕ) (hg : IsGrid G H) (hG2 : 2 ≤ G.card) (hH2 : 2 ≤ H.card) (N : ℕ) :
    ∃ G' H' : Finset ℕ, IsGrid G' H' ∧ G ⊆ G' ∧ H ⊆ H' ∧ G.card < G'.card ∧
      H.card < H'.card ∧ ∃ x, N ≤ x ∧ F x ≤ (sumsLe G' H' x).card := by
  classical
  set r := H.card with hr
  set M := Mr r with hM
  have hM1 : 1 ≤ M := by simp only [hM, Mr]; omega
  set ε : ℝ := 1 / (2 * ((M : ℝ) + 1)) with hε
  have hεpos : 0 < ε := by positivity
  obtain ⟨x0, hx0⟩ := Filter.eventually_atTop.mp (hF.eventually (gt_mem_nhds hεpos))
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
  set c0 : ℝ := (4 : ℝ) ^ (2 ^ (r + 1)) with hc0
  have hc0p : 0 < c0 := by positivity
  set K : ℝ := ((r : ℝ) + 1) ^ (2 ^ (r + 1) + 1) with hK
  have hKp : 0 < K := by positivity
  set B0 : ℕ := gridQ G H + H.sup id + x0 + N + G.card + 2 with hB0
  have ev1 := growth (4 * K * c0 * Real.exp (8 * r + 1)) (8 * r + 1) (by positivity)
  have ev2 := growth (12 * r ^ 2 * M * c0 * Real.exp (8 * r)) (8 * r) (by positivity)
  have ev3 := growth B0 0 le_rfl
  obtain ⟨k, hk1, hk2, hk3⟩ := (ev1.and (ev2.and ev3)).exists
  obtain ⟨W, hW⟩ : ∃ W : ℕ, W = 2 ^ ((r + 1) * 2 ^ k) := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℕ, Y = Yk r k := ⟨_, rfl⟩
  have hYW : Y = W ^ 2 := by rw [hY, hW]; exact Yk_eq r k
  have hTw' : (2 : ℝ) ^ (2 ^ k) ≤ (W : ℝ) := by rw [hW]; exact_mod_cast two_pow_le_W r k
  clear hW
  set w : ℝ := (W : ℝ) with hw
  have hTw : (2 : ℝ) ^ (2 ^ k) ≤ w := hTw'
  have hB0W : B0 ≤ W := by
    have : (B0 : ℝ) ≤ w := by simpa using hk3.trans hTw
    simp only [hw] at this; exact_mod_cast this
  have hW1 : 1 ≤ W := by omega
  have hWY : W ≤ Y := by rw [hYW]; nlinarith
  have hy : ((Y : ℕ) : ℝ) = w ^ 2 := by rw [hYW]; push_cast; rfl
  have hw2 : (2 : ℝ) ≤ w := by simp only [hw]; exact_mod_cast (show 2 ≤ W by omega)
  -- the exponential factors
  set u : ℝ := Real.exp (8 * r * ((k + 1 : ℕ) : ℝ)) with hu
  have hup : 0 < u := Real.exp_pos _
  have hV0 : V0 r k = (c0 * u)⁻¹ := by
    simp only [V0, hu, hc0, mul_inv]
    congr 1; rw [← Real.exp_neg]; ring_nf
  have E1 : Real.exp ((k + 1 : ℕ) : ℝ) * u = Real.exp (8 * r + 1) * Real.exp ((8 * r + 1) * k) := by
    simp only [hu]; rw [← Real.exp_add, ← Real.exp_add]; congr 1; push_cast; ring
  have E2 : u = Real.exp (8 * r) * Real.exp (8 * r * k) := by
    simp only [hu]; rw [← Real.exp_add]; congr 1; push_cast; ring
  have hc : 4 * ((r : ℝ) + 1) ^ (2 ^ (r + 1) + 1) * Real.exp (k + 1 : ℕ) ≤
      (Y : ℝ) * V0 r k := by
    rw [hV0, hy, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    have : w ≤ w ^ 2 := by nlinarith
    calc 4 * K * Real.exp ((k + 1 : ℕ) : ℝ) * (c0 * u)
        = 4 * K * c0 * (Real.exp ((k + 1 : ℕ) : ℝ) * u) := by ring
      _ = 4 * K * c0 * Real.exp (8 * r + 1) * Real.exp ((8 * r + 1) * k) := by rw [E1]; ring
      _ ≤ w ^ 2 := hk1.trans (hTw.trans this)
  have hwV : 2 * w ≤ w ^ 2 * V0 r k / (6 * r ^ 2 * M) := by
    rw [hV0, le_div_iff₀ (by positivity)]
    have h1 : 12 * r ^ 2 * M * (c0 * u) ≤ w := by
      rw [E2]
      calc 12 * (r : ℝ) ^ 2 * M * (c0 * (Real.exp (8 * r) * Real.exp (8 * r * k)))
          = 12 * r ^ 2 * M * c0 * Real.exp (8 * r) * Real.exp (8 * r * k) := by ring
        _ ≤ w := hk2.trans hTw
    have h2 : w ^ 2 * (c0 * u)⁻¹ * (c0 * u) = w ^ 2 := by field_simp
    have hcu : 0 < c0 * u := by positivity
    have hM1r : (1 : ℝ) ≤ M := by exact_mod_cast hM1
    have h3 : 0 < (r : ℝ) ^ 2 * M := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ w)]
  -- the block
  have hQ : gridQ G H ≤ Y := by omega
  have hHY : ∀ h ∈ H, h ≤ Y := by
    intro h hh
    have : h ≤ H.sup id := le_sup (f := id) hh
    omega
  obtain ⟨U, hgU, hUL, hGU, hUcard⟩ := block_exists hg hG2 (by omega) k (hY ▸ hQ)
    (hY ▸ hHY) (hY ▸ hc)
  rw [← hr, ← hY, ← hM] at hUL hUcard
  clear hY ev1 ev2 ev3 hk1 hk2 hk3 hc
  obtain ⟨h0, hh0⟩ := card_pos.mp (by omega : 0 < H.card)
  obtain ⟨L, hL⟩ : ∃ L : ℕ, L = Y ^ M := ⟨_, rfl⟩
  rw [← hL] at hUL
  set x := L + h0 with hx
  have hY2 : 2 ≤ Y := by omega
  have hLY : Y ≤ L := by
    rw [hL]; calc Y = Y ^ 1 := (pow_one _).symm
      _ ≤ Y ^ M := Nat.pow_le_pow_right (by omega) hM1
  have hxge : B0 ≤ x := by omega
  -- F x ≤ w
  have hFx : F x ≤ w := by
    have h1 := hx0 x (by omega)
    have hx2 : (2 : ℝ) ≤ x := by exact_mod_cast (show 2 ≤ x by omega)
    have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
    have h2 : Real.log (F x) < ε * Real.log x := by rwa [div_lt_iff₀ hlogx] at h1
    have hxle : x ≤ Y ^ (M + 1) := by
      have := hHY h0 hh0
      rw [pow_succ, ← hL]
      have : L * 2 ≤ L * Y := Nat.mul_le_mul_left _ hY2
      omega
    have h3 : Real.log x ≤ (M + 1) * (2 * Real.log w) := by
      have : (x : ℝ) ≤ (w ^ 2) ^ (M + 1) := by rw [← hy]; exact_mod_cast hxle
      calc Real.log x ≤ Real.log ((w ^ 2) ^ (M + 1)) := Real.log_le_log (by linarith) this
        _ = (M + 1) * (2 * Real.log w) := by
          rw [Real.log_pow, Real.log_pow]; push_cast; ring
    have h4 : Real.log (F x) ≤ Real.log w := by
      have : ε * Real.log x ≤ Real.log w := by
        rw [hε]
        have hM0 : (0 : ℝ) < 2 * ((M : ℝ) + 1) := by positivity
        rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hM0]; nlinarith
      linarith
    exact (Real.log_le_log_iff (lt_of_lt_of_le one_pos (hF1 x)) (lt_of_lt_of_le two_pos hw2)).mp h4
  have hUw : w ≤ U.card := by
    have : ((G.card : ℝ) + 1) ≤ w := by
      simp only [hw]; exact_mod_cast (show G.card + 1 ≤ W by omega)
    have h := hUcard
    rw [hy] at h
    linarith
  have hUne : 0 < U.card := by
    have : (0 : ℝ) < U.card := lt_of_lt_of_le (lt_of_lt_of_le two_pos hw2) hUw
    exact_mod_cast this
  -- the new column
  set G' := G ∪ U with hG'
  have hG'c : G'.card = G.card + U.card := card_union_of_disjoint hGU
  set n := 64 + G'.card + H.card + (G' ∪ H).sup id with hn
  have hLam : ∀ y ∈ H ∪ G', y ≤ Lam n := by
    intro y hy'
    have h1 : y ≤ (G' ∪ H).sup id := le_sup (f := id) (by
      rcases mem_union.mp hy' with h | h
      · exact mem_union_right _ h
      · exact mem_union_left _ h)
    have h2 := le_Lam n (by omega)
    have h3 : n ≤ 1024 * n ^ 6 := by
      have : 1 ≤ n ^ 5 := Nat.one_le_pow _ _ (by omega)
      calc n = n * 1 := (mul_one n).symm
        _ ≤ n * n ^ 5 := Nat.mul_le_mul_left _ this
        _ = n ^ 6 := by ring
        _ ≤ 1024 * n ^ 6 := by omega
    omega
  obtain ⟨v, _, _, hvH, hgv⟩ := step_row n (by omega) hgU.swap (by omega) (by omega)
    (by omega) (by omega) hLam
  refine ⟨G', insert v H, hgv.swap, subset_union_left, subset_insert _ _, by omega,
    by rw [card_insert_of_notMem hvH]; omega, x, by omega, ?_⟩
  -- counting the sums `u + h0`
  have hsub : U.image (fun u => u + h0) ⊆ sumsLe G' (insert v H) x := by
    intro s hs
    obtain ⟨u, huU, rfl⟩ := mem_image.mp hs
    simp only [sumsLe, mem_filter, mem_image, mem_product]
    have := hUL u huU
    have := hg.2.1 h0 hh0
    exact ⟨⟨(u, h0), ⟨mem_union_right _ huU, mem_insert_of_mem hh0⟩, rfl⟩, by omega, by omega⟩
  have hcard : U.card ≤ (sumsLe G' (insert v H) x).card := by
    have := card_le_card hsub
    rwa [card_image_of_injective _ (add_left_injective h0)] at this
  have : (U.card : ℝ) ≤ (sumsLe G' (insert v H) x).card := by exact_mod_cast hcard
  exact hFx.trans (hUw.trans this)

theorem part3 (F : ℕ → ℝ) (hF1 : ∀ x, 1 ≤ F x)
    (hF : Filter.Tendsto (fun x : ℕ => Real.log (F x) / Real.log x) Filter.atTop (nhds 0)) :
    ∃ A B : Set ℕ, (A.Infinite ∧ B.Infinite ∧ 0 ∉ A ∧ 0 ∉ B ∧ (A + B).Pairwise Nat.Coprime) ∧
      ∃ᶠ x : ℕ in Filter.atTop, F x ≤ (((A + B) ∩ Set.Icc 1 x).ncard : ℝ) := by
  classical
  let P : Finset ℕ × Finset ℕ → Prop := fun s => IsGrid s.1 s.2 ∧ 2 ≤ s.1.card ∧ 2 ≤ s.2.card
  have hstep : ∀ (N : ℕ) (s : Finset ℕ × Finset ℕ), ∃ t : Finset ℕ × Finset ℕ, P s →
      P t ∧ s.1 ⊆ t.1 ∧ s.2 ⊆ t.2 ∧ s.1.card < t.1.card ∧ s.2.card < t.2.card ∧
        ∃ x, N ≤ x ∧ F x ≤ (sumsLe t.1 t.2 x).card := by
    intro N s
    by_cases hs : P s
    · obtain ⟨G', H', h1, h2, h3, h4, h5, h6⟩ := step3 F hF1 hF s.1 s.2 hs.1 hs.2.1 hs.2.2 N
      exact ⟨(G', H'), fun _ => ⟨⟨h1, by dsimp only; omega, by dsimp only; omega⟩, h2, h3, h4, h5, h6⟩⟩
    · exact ⟨s, fun h => absurd h hs⟩
  choose f hf using hstep
  obtain ⟨seq, hseq0, hseqS⟩ : ∃ seq : ℕ → Finset ℕ × Finset ℕ,
      seq 0 = ({1, 7}, {4, 6}) ∧ ∀ N, seq (N + 1) = f N (seq N) :=
    ⟨fun n => Nat.rec (motive := fun _ => Finset ℕ × Finset ℕ) ({1, 7}, {4, 6})
      (fun N s => f N s) n, rfl, fun N => rfl⟩
  have hP : ∀ n, P (seq n) ∧ n + 2 ≤ (seq n).1.card ∧ n + 2 ≤ (seq n).2.card := by
    intro n
    induction n with
    | zero => rw [hseq0]; exact ⟨⟨grid_zero, by decide, by decide⟩, by decide, by decide⟩
    | succ n ih =>
      have := hf n (seq n) ih.1
      rw [hseqS]
      exact ⟨this.1, by omega, by omega⟩
  have hmono : ∀ j k, j ≤ k → (seq j).1 ⊆ (seq k).1 ∧ (seq j).2 ⊆ (seq k).2 := by
    intro j k hjk
    induction k, hjk using Nat.le_induction with
    | base => exact ⟨subset_refl _, subset_refl _⟩
    | succ k _ ih =>
      have := hf k (seq k) (hP k).1
      rw [hseqS]
      exact ⟨ih.1.trans this.2.1, ih.2.trans this.2.2.1⟩
  set A : Set ℕ := {x | ∃ n, x ∈ (seq n).1}
  set B : Set ℕ := {x | ∃ n, x ∈ (seq n).2}
  have hinf : ∀ (g : ℕ → Finset ℕ), (∀ n, n + 2 ≤ (g n).card) → {x | ∃ n, x ∈ g n}.Infinite := by
    intro g hg hfin
    obtain ⟨T, hT⟩ := hfin.exists_finset_coe
    have : ∀ n, g n ⊆ T := by
      intro n x hx
      have : x ∈ ({x | ∃ n, x ∈ g n} : Set ℕ) := ⟨n, hx⟩
      rw [← hT] at this; exact this
    have := card_le_card (this T.card)
    have := hg T.card; omega
  refine ⟨A, B, ⟨hinf _ (fun n => (hP n).2.1), hinf _ (fun n => (hP n).2.2), ?_, ?_, ?_⟩, ?_⟩
  · rintro ⟨n, hn⟩; have := (hP n).1.1.1 0 hn; omega
  · rintro ⟨n, hn⟩; have := (hP n).1.1.2.1 0 hn; omega
  · rintro x ⟨a, ⟨i, hi⟩, b, ⟨j, hj⟩, rfl⟩ y ⟨a', ⟨i', hi'⟩, b', ⟨j', hj'⟩, rfl⟩ hne
    set m := i + j + i' + j'
    have hg := (hP m).1.1
    exact hg.2.2 a ((hmono i m (by omega)).1 hi) b ((hmono j m (by omega)).2 hj)
      a' ((hmono i' m (by omega)).1 hi') b' ((hmono j' m (by omega)).2 hj')
      (fun h => hne (by simp only [Prod.mk.injEq] at h; rw [h.1, h.2]))
  · rw [Filter.frequently_atTop]
    intro N
    obtain ⟨x, hxN, hFx⟩ := (hf N (seq N) (hP N).1).2.2.2.2.2
    refine ⟨x, hxN, hFx.trans ?_⟩
    rw [← hseqS]
    have : (sumsLe (seq (N + 1)).1 (seq (N + 1)).2 x).card ≤ ((A + B) ∩ Set.Icc 1 x).ncard := by
      rw [← Set.ncard_coe_finset]
      apply Set.ncard_le_ncard
      · intro s hs
        simp only [sumsLe, coe_filter, mem_image, mem_product, Set.mem_ofPred_eq] at hs
        obtain ⟨⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩, h1, h2⟩ := hs
        exact ⟨Set.mem_add.mpr ⟨a, ⟨N + 1, ha⟩, b, ⟨N + 1, hb⟩, rfl⟩, h1, h2⟩
      · exact (Set.finite_Icc 1 x).subset Set.inter_subset_right
    exact_mod_cast this

end E432


/-- Erdős Problem 432, the three recorded bounds. -/
theorem OMA.solution : type_of% @OMA.S_erdos_432.main := by
  refine ⟨fun A B hAB x => E432.part1 A B hAB.2.2.1 hAB.2.2.2.1 hAB.2.2.2.2 x, ?_, ?_⟩
  · obtain ⟨A, B, h, c, hc, hev⟩ := E432.part2
    exact ⟨A, B, h, c, hc, hev⟩
  · intro F hF1 hF
    obtain ⟨A, B, h, hfr⟩ := E432.part3 F hF1 hF
    exact ⟨A, B, h, hfr⟩
