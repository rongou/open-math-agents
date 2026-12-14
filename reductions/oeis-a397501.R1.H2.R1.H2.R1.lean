import OMAReductions.R_oeis_a397501_R1_H2_R1
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

/-!
The parent reduction is by NicholasWierenga (PR #159238). A third
quarter block forces a partition into four quarters. The prime
predecessor case is proved here. To construct a third block in other
cases, it suffices to bisect the unmatched mirror coefficients.
Endpoint-preserving Lucas compression and three coupled digit
projections exclude additional rows from both hypotheses.
-/

open Finset Nat

namespace OMA.R_oeis_a397501_R1_H2_R1_H2_R1

/-! ## Endpoint-preserving Lucas compression -/

private abbrev row (n : ℕ) := range (n + 1)

private def weight (n : ℕ) (S : Finset ℕ) : ℕ := ∑ j ∈ S, n.choose j

private def InteriorPair (n : ℕ) : Prop :=
  ∃ A B : Finset ℕ, A ⊆ Ioo 0 n ∧ B ⊆ Ioo 0 n ∧ Disjoint A B ∧
    weight n A = 2 ^ (n - 2) ∧ weight n B = 2 ^ (n - 2)

/-- Compress a row divisible by a prime power to its nonzero base positions modulo p. -/
private theorem choose_modEq_compressed {p : ℕ} (hp : p.Prime) (b e i : ℕ) :
    (p^e*b).choose i ≡ (if p^e ∣ i then b.choose (i/p^e) else 0) [MOD p] := by
  let _ : Fact p.Prime := ⟨hp⟩
  induction e generalizing i with
  | zero => simp [Nat.ModEq]
  | succ e ih =>
    have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat
      (p := p) (n := p * (p^e*b)) (k := i)
    have hmod : (p * (p^e*b)) % p = 0 := Nat.mod_eq_zero_of_dvd (dvd_mul_right _ _)
    rw [hmod, Nat.mul_div_cancel_left _ hp.pos] at h
    rw [pow_succ', mul_assoc]
    by_cases hd : p ∣ i
    · have hd' : p * p^e ∣ i ↔ p^e ∣ i/p := (Nat.dvd_div_iff_mul_dvd hd).symm
      have hx : (p * (p^e*b)).choose i ≡ (p^e*b).choose (i/p) [MOD p] := by
        simpa only [Nat.mod_eq_zero_of_dvd hd, Nat.choose_zero_right, one_mul] using h
      apply hx.trans
      simpa only [Nat.div_div_eq_div_mul, ← hd'] using ih (i/p)
    · have hz : 0 < i % p := Nat.pos_of_ne_zero (fun h => hd (Nat.dvd_of_mod_eq_zero h))
      have hv : ¬ p * p^e ∣ i := fun h => hd (dvd_trans (dvd_mul_right _ _) h)
      rw [if_neg hv]
      simpa only [Nat.choose_eq_zero_of_lt hz, zero_mul] using h

private def compressed (p e b : ℕ) (A : Finset ℕ) : Finset ℕ :=
  (row b).filter (fun j => p^e*j ∈ A)

private theorem weight_compressed {p : ℕ} (hp : p.Prime) (e b : ℕ) {A : Finset ℕ}
    (hA : A ⊆ row (p^e*b)) : weight (p^e*b) A ≡ weight b (compressed p e b A) [MOD p] := by
  have hpos : 0 < p^e := pow_pos hp.pos _
  have heq : (A.filter (fun i => p^e ∣ i)) = (compressed p e b A).image (fun j => p^e*j) := by
    ext i
    simp only [mem_filter, mem_image, compressed, mem_range]
    constructor
    · rintro ⟨hi, k, rfl⟩
      have hle : p^e*k ≤ p^e*b := Nat.lt_succ_iff.mp (mem_range.mp (hA hi))
      exact ⟨k, ⟨Nat.lt_succ_iff.mpr (Nat.le_of_mul_le_mul_left hle hpos), hi⟩, rfl⟩
    · rintro ⟨k, ⟨hk, hka⟩, rfl⟩
      exact ⟨hka, dvd_mul_right _ _⟩
  unfold weight
  have hf := Nat.ModEq.sum (s := A) (fun i _ => choose_modEq_compressed hp b e i)
  rw [← Finset.sum_filter, heq, Finset.sum_image] at hf
  · simpa only [Nat.mul_div_cancel_left _ hpos] using hf
  · intro x _ y _ hxy
    exact Nat.eq_of_mul_eq_mul_left hpos hxy

private theorem quarter_power_modEq {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) (e k : ℕ) :
    (2:ℕ)^(p^e*(k+2)-2) ≡ 2^k [MOD p] := by
  let _ : Fact p.Prime := ⟨hp⟩
  apply (ZMod.natCast_eq_natCast_iff _ _ p).mp
  push_cast
  have hn : 2 ≤ p^e * (k+2) := by
    have hp_pos : 0 < p^e := pow_pos hp.pos _
    nlinarith
  have h2 : (2:ZMod p) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff 2 p).mp h
    exact (not_le_of_gt hp2) (Nat.le_of_dvd (by decide) hd)
  apply mul_right_cancel₀ (pow_ne_zero 2 h2)
  rw [← pow_add, ← pow_add, Nat.sub_add_cancel hn, pow_mul, ZMod.pow_card_pow]

private theorem interior_subset_row {n : ℕ} : Ioo 0 n ⊆ row n :=
  fun _ hi => mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_lt (mem_Ioo.mp hi).2))

private theorem compressed_interior {p e b : ℕ} {S : Finset ℕ} (hpow : 0 < p ^ e)
    (hS : S ⊆ Ioo 0 (p ^ e * b)) : compressed p e b S ⊆ Ioo 0 b :=
  fun j hj =>
    let h := mem_Ioo.mp (hS (mem_filter.mp hj).2)
    mem_Ioo.mpr ⟨Nat.pos_of_ne_zero (fun h0 => by simpa [h0] using h.1),
      (Nat.mul_lt_mul_left hpow).mp h.2⟩

/-- Compress an interior pair while retaining both endpoint exclusions. -/
private theorem cofactor_congruences {p b : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hb : 2 ≤ b)
    (e : ℕ) (h : InteriorPair (p ^ e * b)) :
    ∃ A B : Finset ℕ, A ⊆ Ioo 0 b ∧ B ⊆ Ioo 0 b ∧ Disjoint A B ∧
      weight b A ≡ 2 ^ (b - 2) [MOD p] ∧ weight b B ≡ 2 ^ (b - 2) [MOD p] := by
  obtain ⟨A, B, hA, hB, hdis, hwa, hwb⟩ := h
  have hpow := quarter_power_modEq hp hp2 e (b - 2)
  rw [Nat.sub_add_cancel hb] at hpow
  exact ⟨compressed p e b A, compressed p e b B, compressed_interior (pow_pos hp.pos _) hA,
    compressed_interior (pow_pos hp.pos _) hB,
    disjoint_left.mpr (fun j hj hk => disjoint_left.mp hdis (mem_filter.mp hj).2 (mem_filter.mp hk).2),
    (weight_compressed hp e b (hA.trans interior_subset_row)).symm.trans (hwa.symm ▸ hpow),
    (weight_compressed hp e b (hB.trans interior_subset_row)).symm.trans (hwb.symm ▸ hpow)⟩

/-! ## Joint projections onto two prime-power digit systems -/

private def foldedCount (n : ℕ) (S : Finset ℕ) (i : ℕ) : ℕ :=
  (if i ∈ S then 1 else 0) + (if n-i ∈ S then 1 else 0)

private theorem folded_count_add_le_two {n : ℕ} {A B : Finset ℕ} (hd : Disjoint A B) (i : ℕ) :
    foldedCount n A i + foldedCount n B i ≤ 2 := by
  have at_most_one (j : ℕ) : (if j ∈ A then 1 else 0) + (if j ∈ B then 1 else 0) ≤ 1 := by
    by_cases hA : j ∈ A
    · simp [hA, fun hB => disjoint_left.mp hd hA hB]
    · by_cases hB : j ∈ B <;> simp [hA, hB]
  have h := Nat.add_le_add (at_most_one i) (at_most_one (n-i))
  simpa only [foldedCount, add_add_add_comm] using h

private theorem folded_count_zero {n : ℕ} {S : Finset ℕ} (hS : S ⊆ Ioo 0 n) :
    foldedCount n S 0 = 0 := by
  have h0 : 0 ∉ S := fun h => (lt_irrefl 0) (mem_Ioo.mp (hS h)).1
  have hn : n ∉ S := fun h => (lt_irrefl n) (mem_Ioo.mp (hS h)).2
  simp [foldedCount, h0, hn]

private theorem weight_eq_folded {m : ℕ} {S : Finset ℕ} (hS : S ⊆ range (2*m+2)) :
    weight (2*m+1) S =
      ∑ i ∈ range (m+1), foldedCount (2*m+1) S i * (2*m+1).choose i := by
  let n := 2*m+1
  have hlo : S.filter (fun i => i ≤ m) = (range (m+1)).filter (fun i => i ∈ S) := by
    ext i
    simp only [mem_filter, mem_range]
    exact ⟨fun ⟨h, hm⟩ => ⟨Nat.lt_succ_of_le hm, h⟩,
      fun ⟨hm, h⟩ => ⟨h, Nat.le_of_lt_succ hm⟩⟩
  have hhi : S.filter (fun i => ¬i ≤ m) =
      ((range (m+1)).filter (fun i => n-i ∈ S)).image (fun i => n-i) := by
    ext i
    simp only [mem_filter, mem_image, mem_range]
    constructor
    · rintro ⟨hi, him⟩
      have hn : i ≤ n := by have := mem_range.mp (hS hi); dsimp [n]; omega
      have hrefl : n - (n-i) = i := by omega
      exact ⟨n-i, ⟨by dsimp [n] at *; omega, by rwa [hrefl]⟩, hrefl⟩
    · rintro ⟨j, ⟨hj, hmem⟩, rfl⟩
      exact ⟨hmem, by dsimp [n]; omega⟩
  have hfold : ∑ i ∈ (range (m+1)).filter (fun i => n-i ∈ S), n.choose (n-i) =
      ∑ i ∈ (range (m+1)).filter (fun i => n-i ∈ S), n.choose i := by
    exact sum_congr rfl (fun i hi => Nat.choose_symm (by
      have := mem_range.mp (mem_filter.mp hi).1
      dsimp [n]
      omega))
  have hinj : Set.InjOn (fun i => n-i) ((range (m+1)).filter (fun i => n-i ∈ S)) := by
    intro i hi j hj h
    have hi' := mem_range.mp (mem_filter.mp hi).1
    have hj' := mem_range.mp (mem_filter.mp hj).1
    change n-i = n-j at h
    dsimp [n] at *
    omega
  change (∑ j ∈ S, n.choose j) = _
  rw [← sum_filter_add_sum_filter_not S (fun i => i ≤ m), hlo, hhi,
    sum_image hinj, hfold, sum_filter, sum_filter, ← sum_add_distrib]
  exact sum_congr rfl (fun i _ => by simp [n, foldedCount, add_mul, ite_mul])

private theorem incompatible_counts {a b c d e a' b' c' d' e' : ℕ}
    (h2 : b+b' ≤ 2) (h3 : c+c' ≤ 2) (h4 : d+d' ≤ 2)
    (hP : 2*a+b = 2) (hP' : 2*a'+b' = 2)
    (hQ : 3*a+3*b+c+2*d+6*e = 8)
    (hQ' : 3*a'+3*b'+c'+2*d'+6*e' = 8) : False := by
  have hsum : 1 ≤ a + b := by omega
  have hsum' : 1 ≤ a' + b' := by omega
  have he : e = 0 := by omega
  have he' : e' = 0 := by omega
  omega

private theorem div_mod_digit (n : ℕ) {k p : ℕ} (hk : 0 < k) (hp : 0 < p) :
    n / k % p = (n % (k*p)) / k := by
  have hlt : (n % (k*p)) / k < p := (Nat.div_lt_iff_lt_mul hk).mpr
    (by simpa only [mul_comm p k] using Nat.mod_lt n (Nat.mul_pos hk hp))
  have heq : n / k = (n % (k*p)) / k + p * (n / (k*p)) := by
    nth_rw 1 [← Nat.mod_add_div n (k*p)]
    rw [mul_assoc, Nat.add_mul_div_left _ _ hk]
  rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

private theorem lower_digit_at_mod_pow {p : ℕ} (hp : 0 < p) {j a : ℕ} (hj : j < a) (n : ℕ) :
    (n % p ^ a) / p ^ j % p = n / p ^ j % p := by
  rw [div_mod_digit _ (pow_pos hp j) hp, div_mod_digit _ (pow_pos hp j) hp,
    ← pow_succ, Nat.mod_mod_of_dvd _ (pow_dvd_pow _ (Nat.succ_le_of_lt hj))]

/-- Split Lucas's congruence into a lower block of a digits and the upper part. -/
private theorem choose_modEq_split_pow {p : ℕ} (hp : p.Prime) (a n i : ℕ) :
    n.choose i ≡ (n % p ^ a).choose (i % p ^ a) *
      (n / p ^ a).choose (i / p ^ a) [MOD p] := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hhi : n.choose i ≡ (n / p ^ a).choose (i / p ^ a) *
      ∏ j ∈ range a, (n / p ^ j % p).choose (i / p ^ j % p) [MOD p] := by
    rw [← Int.natCast_modEq_iff]
    exact_mod_cast Choose.choose_modEq_choose_mul_prod_range_choose (p := p) (n := n) (k := i) a
  have hlo := Choose.choose_modEq_prod_range_choose_nat (p := p)
    (Nat.mod_lt n (pow_pos hp.pos a)) (Nat.mod_lt i (pow_pos hp.pos a))
  have hprod : (∏ j ∈ range a, (((n % p ^ a) / p ^ j) % p).choose (((i % p ^ a) / p ^ j) % p)) =
      ∏ j ∈ range a, (n / p ^ j % p).choose (i / p ^ j % p) :=
    prod_congr rfl (fun _ hj => by
      rw [lower_digit_at_mod_pow hp.pos (mem_range.mp hj),
        lower_digit_at_mod_pow hp.pos (mem_range.mp hj)])
  rw [hprod] at hlo
  rw [mul_comm]
  exact hhi.trans (hlo.symm.mul_left _)

private theorem choose_modEq_affine {p : ℕ} (hp : p.Prime) (a c r i : ℕ) (hr : r < p ^ a) :
    (p ^ a*c+r).choose i ≡ r.choose (i % p ^ a) * c.choose (i / p ^ a) [MOD p] := by
  have h := choose_modEq_split_pow hp a (p ^ a*c+r) i
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr, Nat.mul_add_div (pow_pos hp.pos _),
    Nat.div_eq_of_lt hr, Nat.add_zero] at h
  exact h

private theorem weight_modEq_folded {m p : ℕ} {A : Finset ℕ} (hA : A ⊆ Ioo 0 (2*m+1))
    (w : ℕ → ℕ) (h : ∀ i < m+1, (2*m+1).choose i ≡ w i [MOD p]) :
    weight (2*m+1) A ≡ ∑ i ∈ range (m+1), foldedCount (2*m+1) A i * w i [MOD p] := by
  rw [weight_eq_folded (fun i hi => mem_range.mpr (by
    have := (mem_Ioo.mp (hA hi)).2
    omega))]
  exact Nat.ModEq.sum (fun i hi => (h i (mem_range.mp hi)).mul_left _)

private theorem sum_choose_truncate {N k : ℕ} (h : k+1 ≤ N) (f : ℕ → ℕ) :
    ∑ i ∈ range N, f i * k.choose i = ∑ i ∈ range (k+1), f i * k.choose i := by
  symm
  apply sum_subset (range_mono h)
  intro i _ hn
  have hi : k < i := by simpa [mem_range] using hn
  rw [Nat.choose_eq_zero_of_lt hi, mul_zero]

private def coeffRight (Q i : ℕ) : ℕ :=
  if i < Q then (3 : ℕ).choose i else 2 * (3 : ℕ).choose (i-Q)

private theorem mod_left {p a Q i : ℕ} (hp : p.Prime) (hP : p^a = 2*Q+1)
    (hQ : 0 < Q) (hi : i < Q+2) :
    (2*Q+3).choose i ≡ (2:ℕ).choose i [MOD p] := by
  have h := choose_modEq_affine hp a 1 2 i (by omega : 2 < p ^ a)
  rw [mul_one, hP, Nat.mod_eq_of_lt (by omega : i < 2*Q+1),
    Nat.div_eq_of_lt (by omega : i < 2*Q+1), Nat.choose_zero_right, mul_one] at h
  exact h

private theorem mod_right {q b Q i : ℕ} (hq : q.Prime) (hQ : q^b = Q)
    (hbig : 3 < Q) (hi : i < Q+2) :
    (2*Q+3).choose i ≡ coeffRight Q i [MOD q] := by
  have h := choose_modEq_affine hq b 2 3 i (by omega : 3 < q ^ b)
  rw [hQ, mul_comm Q 2] at h
  by_cases hil : i < Q
  · simpa only [coeffRight, if_pos hil, Nat.mod_eq_of_lt hil,
      Nat.div_eq_of_lt hil, Nat.choose_zero_right, mul_one] using h
  · have hilt : i - Q < Q := by omega
    have hi' : Q * 1 + (i-Q) = i := by omega
    have hr : i % Q = i-Q := by
      nth_rw 1 [← hi']
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hilt]
    have hd : i / Q = 1 := by
      nth_rw 1 [← hi']
      rw [Nat.mul_add_div (by omega : 0<Q), Nat.div_eq_of_lt hilt, Nat.add_zero]
    simpa only [coeffRight, if_neg hil, hr, hd, Nat.choose_one_right, mul_comm 2] using h

private def leftMass (f : ℕ → ℕ) : ℕ := 2*f 1+f 2
private def rightMass (Q : ℕ) (f : ℕ → ℕ) : ℕ := 3*f 1+3*f 2+f 3+2*f Q+6*f (Q+1)

private theorem sum_mass_left {Q : ℕ} (hQ : 0 < Q) (f : ℕ → ℕ) (hf : f 0 = 0) :
    ∑ i ∈ range (Q+2), f i * (2 : ℕ).choose i = leftMass f := by
  rw [sum_choose_truncate (by omega : 2+1 ≤ Q+2)]
  norm_num [sum_range_succ, hf, leftMass, Nat.choose_succ_succ, mul_comm]

private theorem sum_mass_right {Q : ℕ} (hQ : 3 < Q) (f : ℕ → ℕ) (hf : f 0 = 0) :
    ∑ i ∈ range (Q+2), f i * coeffRight Q i = rightMass Q f := by
  rw [sum_range_add]
  have hlo : ∑ i ∈ range Q, f i * coeffRight Q i = ∑ i ∈ range 4, f i * (3:ℕ).choose i :=
    (sum_congr rfl (fun i hi => by simp [coeffRight, mem_range.mp hi])).trans
      (sum_choose_truncate (by omega : 3+1 ≤ Q) _)
  rw [hlo]
  norm_num [coeffRight, sum_range_succ, hf, rightMass, Nat.choose_succ_succ, mul_comm,
    Nat.add_sub_cancel_left, add_assoc]

private theorem same_target_of_small_total {p x y t : ℕ} (ht : t < p)
    (hx : x ≡ t [MOD p]) (hy : y ≡ t [MOD p]) (hs : x+y < 2*t+p) :
    x = t ∧ y = t := by
  have hrx : x % p = t := (show x % p = t % p from hx).trans (Nat.mod_eq_of_lt ht)
  have hry : y % p = t := (show y % p = t % p from hy).trans (Nat.mod_eq_of_lt ht)
  have hx' := Nat.mod_add_div x p
  have hy' := Nat.mod_add_div y p
  rw [hrx] at hx'
  rw [hry] at hy'
  have hd : x / p + y / p = 0 := by
    by_contra hn
    have hp := Nat.mul_le_mul_left p (show 1 ≤ x / p + y / p from Nat.pos_of_ne_zero hn)
    simp only [mul_one, mul_add] at hp
    omega
  have hx0 : x / p = 0 := Nat.eq_zero_of_add_eq_zero_right hd
  have hy0 : y / p = 0 := Nat.eq_zero_of_add_eq_zero_left hd
  exact ⟨by simpa [hx0] using hx'.symm, by simpa [hy0] using hy'.symm⟩

/-- The projection at p^a=n-2 forces two exact equations on the first mirror pairs. -/
private theorem first_two_counts {m p a : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hm : 2 ≤ m)
    (hP : p^a = 2*m-1) {A B : Finset ℕ} (hA : A ⊆ Ioo 0 (2*m+1))
    (hB : B ⊆ Ioo 0 (2*m+1)) (hAB : Disjoint A B)
    (hWA : weight (2*m+1) A = 2^(2*m+1-2))
    (hWB : weight (2*m+1) B = 2^(2*m+1-2)) :
    leftMass (foldedCount (2*m+1) A) = 2 ∧ leftMass (foldedCount (2*m+1) B) = 2 := by
  obtain ⟨Q, rfl⟩ : ∃ Q, m = Q+1 := ⟨m-1, (Nat.sub_add_cancel (by omega)).symm⟩
  let _ : Fact p.Prime := ⟨hp⟩
  have hpPow : p^a = 2*Q+1 := by omega
  have ht : ((2:ℕ)^(2*(Q+1)+1-2)) ≡ 2 [MOD p] := by
    rw [show 2*(Q+1)+1-2 = 2*Q+1 by omega, ← hpPow]
    exact (ZMod.natCast_eq_natCast_iff _ _ p).mp (by
      push_cast
      exact ZMod.pow_card_pow (2:ZMod p))
  have hmass {S : Finset ℕ} (hS : S ⊆ Ioo 0 (2*(Q+1)+1))
      (hWt : weight (2*(Q+1)+1) S = 2^(2*(Q+1)+1-2)) :
      leftMass (foldedCount (2*(Q+1)+1) S) ≡ 2 [MOD p] := by
    have h := weight_modEq_folded (m := Q+1) hS ((2:ℕ).choose)
      (fun _ hi => mod_left hp hpPow (by omega) hi)
    rw [sum_mass_left (by omega) _ (folded_count_zero hS), hWt] at h
    exact h.symm.trans ht
  have hc1 := folded_count_add_le_two (n := 2*(Q+1)+1) hAB 1
  have hc2 := folded_count_add_le_two (n := 2*(Q+1)+1) hAB 2
  exact same_target_of_small_total hp2 (hmass hA hWA) (hmass hB hWB) (by unfold leftMass; omega)

/-- The projections for p^a = 2*q^b+1 cannot be satisfied by the same two blocks. -/
private theorem no_interior_pair_two_prime_powers {p q a b : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hp2 : 2 < p) (hq14 : 14 < q)
    (hb : 0 < b) (hP : p^a = 2*q^b+1) :
    ¬ InteriorPair (2*q^b+3) := by
  let Q := q^b
  let n := 2*Q+3
  let t := (2:ℕ)^(2*Q+1)
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Fact q.Prime := ⟨hq⟩
  have hbig : 3 < Q := lt_of_lt_of_le (by omega) (Nat.le_pow hb)
  have hqTarget : t ≡ 8 [MOD q] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ q).mp
    dsimp only [t]
    push_cast
    rw [show 2*Q+1 = Q+Q+1 by omega, pow_add, pow_add,
      show (2:ZMod q)^Q = 2 from ZMod.pow_card_pow (2:ZMod q)]
    norm_num
  have hn₂ : n-2 = 2*Q+1 := by dsimp [n]; omega
  have hqMass {S : Finset ℕ} (hS : S ⊆ Ioo 0 n) (hWt : weight n S = 2^(n-2)) :
      rightMass Q (foldedCount n S) ≡ 8 [MOD q] := by
    have h := weight_modEq_folded (m := Q+1) hS (coeffRight Q)
      (fun _ hi => mod_right hq (rfl : q^b=Q) hbig hi)
    change weight n S ≡ ∑ i ∈ range (Q+2), foldedCount n S i * coeffRight Q i [MOD q] at h
    rw [sum_mass_right hbig _ (folded_count_zero hS), hWt, hn₂] at h
    exact h.symm.trans hqTarget
  rintro ⟨A, B, hA, hB, hDis, hWA, hWB⟩
  let f := foldedCount n A
  let g := foldedCount n B
  have hcounts (i : ℕ) : f i + g i ≤ 2 := folded_count_add_le_two hDis i
  have hqBound : rightMass Q f + rightMass Q g < 2*8+q := by
    have h1 := hcounts 1
    have h2 := hcounts 2
    have h3 := hcounts 3
    have h4 := hcounts Q
    have h5 := hcounts (Q+1)
    unfold rightMass
    omega
  obtain ⟨hP1, hP2⟩ := first_two_counts (m := Q+1) hp hp2 (by omega)
    (show p^a = 2*(Q+1)-1 by omega) hA hB hDis hWA hWB
  obtain ⟨hQ1, hQ2⟩ := same_target_of_small_total (show 8<q by omega)
    (hqMass hA hWA) (hqMass hB hWB) hqBound
  exact incompatible_counts (hcounts 2) (hcounts 3) (hcounts Q) hP1 hP2 hQ1 hQ2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in

/-! ## The parity constraint on a binary upper digit -/

private def digitProjection (Q K r i : ℕ) : ℕ :=
  r.choose (i % Q) * K.choose (i / Q)

private abbrev digitWeight (Q K : ℕ) : ℕ → ℕ := digitProjection Q K 1

private theorem digits_of_pair {Q j d : ℕ} (hQ : 0 < Q) (hd : d < Q) :
    (Q*j+d) % Q = d ∧ (Q*j+d) / Q = j := by
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hd, Nat.mul_add_div hQ, Nat.div_eq_of_lt hd, add_zero]
  exact ⟨rfl, rfl⟩

private theorem sum_digit_projection {Q K r : ℕ} (hQ : r < Q) :
    ∑ i ∈ range (Q*K+r+1), digitProjection Q K r i = 2 ^ (K+r) := by
  let S := (range (K+1)) ×ˢ (range (r+1))
  let g : ℕ × ℕ → ℕ := fun x => Q*x.1+x.2
  have hQ0 : 0 < Q := by omega
  have hd (x : ℕ × ℕ) (hx : x ∈ S) : x.2 < Q := by
    have h := mem_range.mp (mem_product.mp hx).2
    omega
  have hIJ {i : ℕ} (hi : i < Q*K+r+1) : i / Q < K+1 := by
    apply (Nat.div_lt_iff_lt_mul hQ0).mpr
    rw [Nat.add_mul, one_mul, mul_comm K Q]
    omega
  have heq : (range (Q*K+r+1)).filter (fun i => i % Q < r+1) = S.image g := by
    ext i
    constructor
    · intro hi
      obtain ⟨hi, him⟩ := mem_filter.mp hi
      exact mem_image.mpr ⟨(i/Q, i%Q), mem_product.mpr
        ⟨mem_range.mpr (hIJ (mem_range.mp hi)), mem_range.mpr him⟩,
        by simpa only [g, add_comm] using Nat.mod_add_div i Q⟩
    · intro hi
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hi
      obtain ⟨hxj, hxd⟩ := mem_product.mp hx
      have hxj' := Nat.le_of_lt_succ (mem_range.mp hxj)
      have hxd' := mem_range.mp hxd
      have hmul := Nat.mul_le_mul_left Q hxj'
      exact mem_filter.mpr ⟨mem_range.mpr (by dsimp [g]; omega),
        (digits_of_pair (j := x.1) hQ0 (hd x hx)).1.symm ▸ hxd'⟩
  have hinj : Set.InjOn g S := by
    intro x hx y hy hxy
    have hx' := digits_of_pair (j := x.1) hQ0 (hd x hx)
    have hy' := digits_of_pair (j := y.1) hQ0 (hd y hy)
    exact Prod.ext (hx'.2.symm.trans ((congrArg (· / Q) hxy).trans hy'.2))
      (hx'.1.symm.trans ((congrArg (· % Q) hxy).trans hy'.1))
  have hfilter : ∑ i ∈ (range (Q*K+r+1)).filter (fun i => i % Q < r+1), digitProjection Q K r i =
      ∑ i ∈ range (Q*K+r+1), digitProjection Q K r i := by
    apply sum_subset (filter_subset _ _)
    intro i hi hn
    have hh : r < i % Q := by
      by_contra! h
      exact hn (mem_filter.mpr ⟨hi, by omega⟩)
    simp [digitProjection, Nat.choose_eq_zero_of_lt hh]
  rw [← hfilter, heq, sum_image hinj]
  have hterm : ∑ x ∈ S, digitProjection Q K r (g x) =
      ∑ x ∈ S, K.choose x.1 * r.choose x.2 :=
    sum_congr rfl (fun x hx => by
      have h := digits_of_pair (j := x.1) hQ0 (hd x hx)
      simp [g, digitProjection, h.1, h.2, mul_comm])
  rw [hterm]
  unfold S
  simp only [sum_product, ← mul_sum, Nat.sum_range_choose, ← sum_mul, pow_add]

private theorem sum_digit_projection_interior {Q K r : ℕ} (hQ : r < Q) (hn : 0 < Q*K+r) :
    (∑ i ∈ Ioo 0 (Q*K+r), digitProjection Q K r i) + 2 = 2 ^ (K+r) := by
  let n := Q*K+r
  have hdis : Disjoint (Ioo 0 n) ({0,n} : Finset ℕ) := by
    rw [disjoint_left]
    intro i hi hj
    simp only [mem_Ioo] at hi
    simp only [mem_insert, mem_singleton] at hj
    omega
  have hu : Ioo 0 n ∪ ({0,n} : Finset ℕ) = range (n+1) := by
    ext i
    simp only [mem_union, mem_Ioo, mem_insert, mem_singleton, mem_range]
    omega
  have hn0 : n ≠ 0 := Nat.ne_of_gt hn
  have hlast : digitProjection Q K r n = 1 := by
    obtain ⟨hr,hd⟩ := digits_of_pair (show 0<Q by omega) hQ (j := K) (d := r)
    simp [n, digitProjection, hr, hd]
  have hzero : digitProjection Q K r 0 = 1 := by simp [digitProjection]
  have hend : ∑ i ∈ ({0,n} : Finset ℕ), digitProjection Q K r i = 2 := by
    simp [Ne.symm hn0, hlast, hzero]
  have hsplit := sum_union (f := digitProjection Q K r) hdis
  rw [hu, hend] at hsplit
  exact hsplit.symm.trans (sum_digit_projection hQ)

private theorem digit_weight_parity {Q k i : ℕ} (hQ : 1 < Q)
    (hi : i ∈ Ioo 0 (Q*2^(k+1)+1)) :
    digitWeight Q (2^(k+1)) i ≡
      (if i=1 then 1 else 0) + (if i=Q*2^(k+1) then 1 else 0) [MOD 2] := by
  let K : ℕ := 2^(k+1)
  change digitWeight Q K i ≡ (if i=1 then 1 else 0) + (if i=Q*K then 1 else 0) [MOD 2]
  have hK : 2 ≤ K := Nat.le_pow (Nat.succ_pos k)
  have hQK : 1 < Q*K := by
    have h := Nat.mul_le_mul (show 2≤Q by omega) (show 1≤K by omega)
    omega
  have hI : 0 < i ∧ i < Q*K+1 := mem_Ioo.mp hi
  by_cases h1 : i = 1
  · subst i
    simp [digitProjection, Nat.mod_eq_of_lt hQ, Nat.div_eq_of_lt hQ, Nat.ne_of_lt hQK, Nat.ModEq]
  by_cases hl : i = Q*K
  · have hp := digits_of_pair (j := K) (d := 0) (show 0<Q by omega) (by omega)
    simp only [add_zero] at hp
    simp [hl, digitProjection, hp.1, hp.2, ne_of_gt hQK, Nat.ModEq]
  have hr : (if i=1 then 1 else 0) + (if i=Q*K then 1 else 0) = 0 := by simp [h1,hl]
  rw [hr, Nat.modEq_zero_iff_dvd]
  by_cases hs : i%Q < 2
  · have heq := Nat.mod_add_div i Q
    have hnz : i/Q ≠ 0 := by
      intro h
      rw [h, mul_zero, add_zero] at heq
      omega
    have hneq : i/Q ≠ K := by
      intro h
      rw [h] at heq
      omega
    exact dvd_mul_of_dvd_right (Nat.prime_two.dvd_choose_pow hnz hneq) _
  · have hz : (1 : ℕ).choose (i % Q) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [digitProjection, hz]

private theorem sum_digit_weight_parity {Q k : ℕ} (hQ : 1 < Q) {A : Finset ℕ}
    (hA : A ⊆ Ioo 0 (Q*2^(k+1)+1)) :
    (∑ i ∈ A, digitWeight Q (2^(k+1)) i) ≡ foldedCount (Q*2^(k+1)+1) A 1 [MOD 2] := by
  have h := Nat.ModEq.sum (s := A) (fun _ hi => digit_weight_parity hQ (hA hi))
  simpa [foldedCount, sum_add_distrib, sum_ite_eq'] using h

/-- The projection with upper digit 2^(k+1) and low digit 1 forces the first
interior mirror count of each block to be even. -/
private theorem first_count_even_binary_upper_digit {q b k : ℕ}
    (hq : q.Prime) (hb : 0<b) (hqBig : 2^(2^(k+1))-2<q)
    {A B : Finset ℕ} (hA : A ⊆ Ioo 0 (q^b*2^(k+1)+1))
    (hB : B ⊆ Ioo 0 (q^b*2^(k+1)+1)) (hAB : Disjoint A B)
    (hWA : weight (q^b*2^(k+1)+1) A = 2^(q^b*2^(k+1)+1-2))
    (hWB : weight (q^b*2^(k+1)+1) B = 2^(q^b*2^(k+1)+1-2)) :
    2 ∣ foldedCount (q^b*2^(k+1)+1) A 1 ∧
      2 ∣ foldedCount (q^b*2^(k+1)+1) B 1 := by
  let Q := q^b
  let K : ℕ := 2^(k+1)
  let n := Q*K+1
  let t : ℕ := 2^(K-1)
  let _ : Fact q.Prime := ⟨hq⟩
  have hK : 2 ≤ K := Nat.le_pow (Nat.succ_pos k)
  have ht : 2 ≤ t := Nat.le_pow (show 0<K-1 by omega)
  have hHalf : (2:ℕ)^K = 2*t := by
    change (2:ℕ)^K = 2 * 2^(K-1)
    nth_rw 1 [← Nat.sub_add_cancel (show 1≤K by omega)]
    rw [pow_succ']
  have hq2 : 2 < q := by
    change (2:ℕ)^K-2<q at hqBig
    rw [hHalf] at hqBig
    omega
  have hQ : 1 < Q := lt_of_lt_of_le (by omega) (Nat.le_pow hb)
  have hQK : 0 < Q*K := Nat.mul_pos (by omega) (by omega)
  have hcard : (2:ZMod q)^Q = 2 := ZMod.pow_card_pow _
  have htMod : (2:ℕ)^(n-2) ≡ t [MOD q] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ q).mp
    have h2 : (2:ZMod q) ≠ 0 := fun h =>
      (not_le_of_gt hq2) (Nat.le_of_dvd (by decide)
        ((ZMod.natCast_eq_zero_iff 2 q).mp h))
    apply mul_right_cancel₀ h2
    dsimp only [t]
    push_cast
    rw [show n-2 = Q*K-1 by dsimp [n]; omega,
      ← pow_succ, ← pow_succ, Nat.sub_add_cancel hQK,
      Nat.sub_add_cancel (by omega : 1≤K), pow_mul, hcard]
  have hproj {A : Finset ℕ} (hA : weight n A = 2^(n-2)) :
      (∑ i ∈ A, digitWeight Q K i) ≡ t [MOD q] := by
    have h := Nat.ModEq.sum (s := A) (fun i _ =>
      choose_modEq_affine hq b K 1 i hQ)
    change weight n A ≡ ∑ i ∈ A, digitWeight Q K i [MOD q] at h
    rw [hA] at h
    exact h.symm.trans htMod
  have hmass := sum_le_sum_of_subset (f := digitWeight Q K) (union_subset hA hB)
  rw [sum_union hAB] at hmass
  change (∑ i ∈ A, digitWeight Q K i)+(∑ i ∈ B, digitWeight Q K i) ≤
    ∑ i ∈ Ioo 0 n, digitWeight Q K i at hmass
  have htotal := sum_digit_projection_interior (K := K) hQ (by omega : 0 < Q*K+1)
  rw [pow_succ, hHalf] at htotal
  have hs : (∑ i ∈ A, digitWeight Q K i) + ∑ i ∈ B, digitWeight Q K i < 2*t+q := by
    change (2:ℕ)^K-2<q at hqBig
    rw [hHalf] at hqBig
    change (∑ i ∈ Ioo 0 n, digitWeight Q K i) + 2 = 2*t*2 at htotal
    omega
  obtain ⟨ha,hb'⟩ := same_target_of_small_total (show t<q by
    change (2:ℕ)^K-2<q at hqBig
    rw [hHalf] at hqBig
    omega) (hproj hWA) (hproj hWB) hs
  have even_t : t ≡ 0 [MOD 2] := Nat.modEq_zero_iff_dvd.mpr (dvd_pow_self _ (by omega))
  have hmA := sum_digit_weight_parity (k := k) hQ hA
  have hmB := sum_digit_weight_parity (k := k) hQ hB
  change (∑ i ∈ A, digitWeight Q K i) ≡ foldedCount n A 1 [MOD 2] at hmA
  change (∑ i ∈ B, digitWeight Q K i) ≡ foldedCount n B 1 [MOD 2] at hmB
  rw [ha] at hmA
  rw [hb'] at hmB
  exact ⟨Nat.modEq_zero_iff_dvd.mp (hmA.symm.trans even_t),
    Nat.modEq_zero_iff_dvd.mp (hmB.symm.trans even_t)⟩

/-- The upper binary digit 2^(k+1) gives a parity constraint incompatible with the first
two mirror pairs whenever p^a=n-2 and the two projected weights at q agree as integers. -/
private theorem no_interior_pair_binary_upper_digit {p q a b k : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hp2 : 2 < p) (hb : 0 < b)
    (hqBig : 2 ^ (2^(k+1)) - 2 < q) (hpPow : p^a = q^b * 2^(k+1) - 1) :
    ¬ InteriorPair (q^b * 2^(k+1) + 1) := by
  let Q := q^b
  let K : ℕ := 2^(k+1)
  let n := Q*K+1
  let m := Q*2^k
  have hq2 : 2 < q := by
    have h2K : 2 ≤ K := Nat.le_pow (Nat.succ_pos k)
    have h4 : 2^2 ≤ (2:ℕ)^K := Nat.pow_le_pow_right (by decide) h2K
    change (2:ℕ)^K-2<q at hqBig
    omega
  have hQ : 1 < Q := lt_of_lt_of_le (by omega) (Nat.le_pow hb)
  have hm : 2 ≤ m := by
    have h := Nat.mul_le_mul (show 2≤Q by omega) (Nat.one_le_pow k 2 (by decide))
    simpa only [mul_one] using h
  have hQK : Q*K = 2*m := by simp [Q,K,m,pow_succ,mul_left_comm,mul_comm]
  have hn : n = 2*m+1 := congrArg (·+1) hQK
  have hpEq : p^a = 2*m-1 := by simpa only [hQK] using (show p^a=Q*K-1 from hpPow)
  change ¬ InteriorPair n
  rintro ⟨A,B,hA,hB,hAB,hWA,hWB⟩
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := first_count_even_binary_upper_digit hq hb hqBig hA hB hAB hWA hWB
  have hleft := first_two_counts hp hp2 hm hpEq (A := A) (B := B)
    (by simpa only [hn] using hA) (by simpa only [hn] using hB) hAB
    (by simpa only [hn] using hWA) (by simpa only [hn] using hWB)
  rw [← hn] at hleft
  have hcounts := folded_count_add_le_two (n := n) hAB 2
  unfold leftMass at hleft
  change foldedCount n A 1 = 2*u at hu
  change foldedCount n B 1 = 2*v at hv
  omega

/-! ## The mixed upper-digit case -/

private theorem projection_mod_upper_prime {P ell c i : ℕ}
    (hP : 2 < P) (hell : ell.Prime) (hi : i ∈ Ioo 0 (P*ell^c+2)) :
    digitProjection P (ell^c) 2 i ≡
      2*((if i=1 then 1 else 0)+(if i=P*ell^c+1 then 1 else 0)) +
        ((if i=2 then 1 else 0)+(if i=P*ell^c then 1 else 0)) [MOD ell] := by
  let C := ell^c
  change digitProjection P C 2 i ≡
    2*((if i=1 then 1 else 0)+(if i=P*C+1 then 1 else 0)) +
      ((if i=2 then 1 else 0)+(if i=P*C then 1 else 0)) [MOD ell]
  have hP0 : 0 < P := by omega
  have hC : 0 < C := pow_pos hell.pos _
  have hPC : P ≤ P*C := Nat.le_mul_of_pos_right _ hC
  have hI : 0 < i ∧ i < P*C+2 := mem_Ioo.mp hi
  have heq := Nat.mod_add_div i P
  have rem0 : P*C % P = 0 := Nat.mod_eq_zero_of_dvd (dvd_mul_right _ _)
  have div0 : P*C / P = C := Nat.mul_div_cancel_left _ hP0
  have rem1 : (P*C+1) % P = 1 := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : 1<P)]
  have div1 : (P*C+1) / P = C := by
    rw [Nat.mul_add_div hP0, Nat.div_eq_of_lt (by omega : 1<P), add_zero]
  by_cases h0 : i/P = 0
  · have hir : i%P = i := by simpa only [h0,mul_zero,add_zero] using heq
    have hil : i < P := by rw [← hir]; exact Nat.mod_lt _ hP0
    have hpc : i ≠ P*C := by omega
    have hpc' : i ≠ P*C+1 := by omega
    simp only [digitProjection, hir, h0, choose_zero_right, mul_one, if_neg hpc, if_neg hpc',
      add_zero]
    by_cases h1 : i=1
    · simp [h1, Nat.ModEq]
    by_cases h2 : i=2
    · simp [h2, Nat.ModEq]
    have hz : 2 < i := by omega
    simp [h1, h2, Nat.ModEq, Nat.choose_eq_zero_of_lt hz]
  by_cases htop : i/P = C
  · rw [htop] at heq
    have hcases : i = P*C ∨ i = P*C+1 := by omega
    rcases hcases with rfl | rfl
    · have hz1 : P*C ≠ 1 := by omega
      have hz2 : P*C ≠ 2 := by omega
      simp [digitProjection, rem0, div0, hz1, hz2, Nat.ModEq]
    · have hz2 : P*C+1 ≠ 2 := by omega
      simp [digitProjection, rem1, div1, hz2, hP0.ne', hC.ne', Nat.ModEq]
  have hi1 : i ≠ 1 := fun h => h0 (h.symm ▸ Nat.div_eq_of_lt (by omega : 1<P))
  have hi2 : i ≠ 2 := fun h => h0 (h.symm ▸ Nat.div_eq_of_lt hP)
  have hiC : i ≠ P*C := fun h => htop (h.symm ▸ div0)
  have hiC' : i ≠ P*C+1 := fun h => htop (h.symm ▸ div1)
  simp only [hi1, hi2, hiC, hiC', if_false, add_zero, mul_zero, Nat.modEq_zero_iff_dvd,
    digitProjection]
  exact dvd_mul_of_dvd_right (hell.dvd_choose_pow h0 htop) _

private theorem sum_projection_mod_upper_prime {P ell c : ℕ} (hP : 2<P)
    (hell : ell.Prime) {A : Finset ℕ} (hA : A ⊆ Ioo 0 (P*ell^c+2)) :
    (∑ i ∈ A, digitProjection P (ell^c) 2 i) ≡
      leftMass (foldedCount (P*ell^c+2) A) [MOD ell] := by
  have h := Nat.ModEq.sum (s := A) (fun _ hi => projection_mod_upper_prime hP hell (hA hi))
  have h1 : P*ell^c+2-1 = P*ell^c+1 := by omega
  have h2 : P*ell^c+2-2 = P*ell^c := by omega
  simpa only [leftMass, foldedCount, h1, h2, sum_add_distrib, ← mul_sum, sum_ite_eq'] using h

private theorem incompatible_even_counts {ell a₁ a₂ b₁ b₂ : ℕ}
    (hell : ell.Prime) (hell2 : 2 < ell) (h₁ : a₁+b₁ ≤ 2) (h₂ : a₂+b₂ ≤ 2)
    (ha : 2 ∣ a₁) (hb : 2 ∣ b₁)
    (ham : 2*a₁+a₂ ≡ 2 [MOD ell]) (hbm : 2*b₁+b₂ ≡ 2 [MOD ell]) : False := by
  have hcop : ell.gcd 2 = 1 :=
    hell.coprime_iff_not_dvd.mpr (fun h => (not_le_of_gt hell2) (Nat.le_of_dvd (by decide) h))
  have hzero {x y u v : ℕ} (hx : x = 0) (hy : 2 ∣ y)
      (hcap : x+y ≤ 2) (hcap' : u+v ≤ 2)
      (hm : 2*x+u ≡ 2 [MOD ell]) (hm' : 2*y+v ≡ 2 [MOD ell]) : False := by
    have hmod : u ≡ 2 [MOD ell] := by simpa only [hx, mul_zero, zero_add] using hm
    have hu := hmod.eq_of_lt_of_lt (by omega) hell2
    have hv : v = 0 := by omega
    have hmod' : 2*y ≡ 2*1 [MOD ell] := by simpa only [hv, add_zero, mul_one] using hm'
    have hy1 := (hmod'.cancel_left_of_coprime hcop).eq_of_lt_of_lt (by omega) (by omega)
    omega
  obtain ⟨u,hu⟩ := ha
  obtain ⟨v,hv⟩ := hb
  have hcases : a₁ = 0 ∨ b₁ = 0 := by omega
  rcases hcases with h | h
  · exact hzero h ⟨v,hv⟩ h₁ h₂ ham hbm
  · exact hzero h ⟨u,hu⟩ (by omega) (by omega) hbm ham

/-- Interact an offset-2 projection with a prime-power upper digit and the binary
upper digit of an offset-1 projection. The two primes need not divide the row. -/
private theorem no_interior_pair_mixed_digits {p q ell a b c k : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hell : ell.Prime) (hell2 : 2<ell)
    (ha : 0<a) (hb : 0<b)
    (hpBig : 2^(ell^c+1)-2<p) (hqBig : 2^(2^(k+1))-2<q)
    (hLink : p^a * ell^c + 2 = q^b * 2^(k+1) + 1) :
    ¬ InteriorPair (p^a * ell^c + 2) := by
  let P := p^a
  let C := ell^c
  let n := P*C+2
  let t : ℕ := 2^C
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Fact ell.Prime := ⟨hell⟩
  have hC : 0<C := pow_pos hell.pos _
  have ht : 2 ≤ t := Nat.le_pow hC
  have hthreshold : t*2-2 < p := by
    simpa only [pow_succ] using hpBig
  have hP : 2<P := lt_of_lt_of_le (by omega) (Nat.le_pow ha)
  have hEq : n = q^b * 2^(k+1) + 1 := hLink
  have hpTarget : (2:ℕ)^(n-2) ≡ t [MOD p] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ p).mp
    rw [show n-2=P*C by dsimp only [n]; omega]
    dsimp only [t]
    push_cast
    rw [pow_mul, show (2:ZMod p)^P=2 from ZMod.pow_card_pow _]
  have hproj {A : Finset ℕ} (ha : weight n A = 2^(n-2)) :
      (∑ i ∈ A, digitProjection P C 2 i) ≡ t [MOD p] := by
    have h := Nat.ModEq.sum (s := A) (fun i _ => choose_modEq_affine hp a C 2 i hP)
    change weight n A ≡ ∑ i ∈ A, digitProjection P C 2 i [MOD p] at h
    rw [ha] at h
    exact h.symm.trans hpTarget
  change ¬ InteriorPair n
  rintro ⟨A,B,hA,hB,hdis,hWA,hWB⟩
  obtain ⟨hEvenA,hEvenB⟩ := first_count_even_binary_upper_digit hq hb hqBig
    (A := A) (B := B) (by rwa [← hEq]) (by rwa [← hEq]) hdis
    (by rwa [← hEq]) (by rwa [← hEq])
  rw [← hEq] at hEvenA hEvenB
  have hmass := sum_le_sum_of_subset (f := digitProjection P C 2) (union_subset hA hB)
  rw [sum_union hdis] at hmass
  have htotal := sum_digit_projection_interior (K := C) hP (by omega : 0<P*C+2)
  have hPow : (2:ℕ)^(C+2) = 4*t := by dsimp only [t]; rw [pow_add]; norm_num; rw [mul_comm]
  rw [hPow] at htotal
  change (∑ i ∈ Ioo 0 n, digitProjection P C 2 i) + 2 = 4*t at htotal
  obtain ⟨ha,hb'⟩ := same_target_of_small_total (show t<p by omega) (hproj hWA) (hproj hWB)
    (by omega)
  have hModEll : t ≡ 2 [MOD ell] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ ell).mp
    dsimp only [t]
    push_cast
    exact ZMod.pow_card_pow (2:ZMod ell)
  have ham := sum_projection_mod_upper_prime (c := c) hP hell hA
  have hbm := sum_projection_mod_upper_prime (c := c) hP hell hB
  rw [ha] at ham
  rw [hb'] at hbm
  have hcap (i : ℕ) := folded_count_add_le_two (n := n) hdis i
  exact incompatible_even_counts hell hell2 (hcap 1) (hcap 2) hEvenA hEvenB
    (ham.symm.trans hModEll) (hbm.symm.trans hModEll)

set_option maxRecDepth 8192 in

/-- Rows excluded by one of the three joint digit projections. -/
private def ExcludedByJointProjections (n : ℕ) : Prop :=
  (∃ p q a b : ℕ, p.Prime ∧ q.Prime ∧ 2<p ∧ 14<q ∧ 0<b ∧
    p^a = 2*q^b+1 ∧ n = 2*q^b+3) ∨
  (∃ p q a b k : ℕ, p.Prime ∧ q.Prime ∧ 2<p ∧ 0<b ∧ 2^(2^(k+1))-2<q ∧
    p^a = q^b*2^(k+1)-1 ∧ n = q^b*2^(k+1)+1) ∨
  (∃ p q ell a b c k : ℕ, p.Prime ∧ q.Prime ∧ ell.Prime ∧ 2<ell ∧ 0<a ∧ 0<b ∧
    2^(ell^c+1)-2<p ∧ 2^(2^(k+1))-2<q ∧ n = p^a*ell^c+2 ∧ n = q^b*2^(k+1)+1)

private theorem no_interior_pair_of_joint_projections {n : ℕ} (h : ExcludedByJointProjections n) :
    ¬ InteriorPair n := by
  rcases h with ⟨p,q,a,b,hp,hq,hp2,hq14,hb,hf,rfl⟩ |
    ⟨p,q,a,b,k,hp,hq,hp2,hb,hqBig,hf,rfl⟩ |
    ⟨p,q,ell,a,b,c,k,hp,hq,hell,hell2,ha,hb,hpBig,hqBig,rfl,hEq⟩
  · exact no_interior_pair_two_prime_powers hp hq hp2 hq14 hb hf
  · exact no_interior_pair_binary_upper_digit hp hq hp2 hb hqBig hf
  · exact no_interior_pair_mixed_digits hp hq hell hell2 ha hb hpBig hqBig hEq

/-- Every prime-power factor must leave two disjoint interior modular quarters. -/
private def PassesInteriorCompression (n : ℕ) : Prop :=
  ∀ p e b : ℕ, p.Prime → 2 < p → 0 < e → 2 ≤ b → n = p^e*b →
    ∃ U V : Finset ℕ, U ⊆ Ioo 0 b ∧ V ⊆ Ioo 0 b ∧ Disjoint U V ∧
      (∑ i ∈ U, b.choose i) ≡ 2^(b-2) [MOD p] ∧
      (∑ i ∈ V, b.choose i) ≡ 2^(b-2) [MOD p]

private theorem passes_interior_compression {n : ℕ} (h : InteriorPair n) :
    PassesInteriorCompression n := by
  intro p e b hp hp2 _ hb hf
  exact cofactor_congruences hp hp2 hb e (hf ▸ h)

/-! ## Prime predecessors and unmatched mirror coefficients -/

private theorem prime_predecessor {k : ℕ} (hp : (2*k+1).Prime) :
    ∀ A B C : Finset ℕ,
      A ⊆ range (4*k+2) → B ⊆ range (4*k+2) → C ⊆ range (4*k+2) →
      Disjoint A B → Disjoint A C → Disjoint B C →
      (∑ j ∈ A, (4*k+1).choose j) = 2^(4*k-1) →
      (∑ j ∈ B, (4*k+1).choose j) = 2^(4*k-1) →
      (∑ j ∈ C, (4*k+1).choose j) = 2^(4*k-1) → False := by
  have sum_range_odd_even {M : Type} [AddCommMonoid M] (f : ℕ → M) (k : ℕ) :
      ∑ i ∈ range (2*k+1), f i = f 0 + ∑ j ∈ range k, (f (2*j+1) + f (2*j+2)) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show 2*(k+1)+1 = (2*k+1)+1+1 by omega, sum_range_succ, sum_range_succ, ih,
        sum_range_succ]
      simp only [add_assoc]

  have sign_odd {R : Type} [Ring R] (j : ℕ) : (-1 : R)^(2*j+1) = -1 := by
    rw [pow_succ, pow_mul]
    simp

  have sign_even {R : Type} [Ring R] (j : ℕ) : (-1 : R)^(2*j+2) = 1 := by
    rw [show 2*j+2=2*(j+1) by omega, pow_mul]
    simp

  have choose_sub_one_cast {p : ℕ} (hp : p.Prime) {i : ℕ} (hi : i < p) :
      ((p-1).choose i : ZMod p) = (-1)^i := by
    induction i with
    | zero => simp
    | succ i ih =>
      have hpos : 1 ≤ p := hp.one_lt.le
      have hsum : p.choose (i+1) = (p-1).choose i + (p-1).choose (i+1) := by
        nth_rw 1 [← Nat.sub_add_cancel hpos]
        rw [Nat.choose_succ_succ]
      have hdvd : p ∣ p.choose (i+1) := by
        simpa only [pow_one] using hp.dvd_choose_pow (n := 1) (k := i+1)
          (by omega) (by simpa only [pow_one] using (show i+1 ≠ p by omega))
      have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
      rw [hsum, Nat.cast_add, ih (by omega)] at hz
      rw [pow_succ, mul_neg_one, eq_neg_iff_add_eq_zero]
      simpa only [add_comm] using hz

  have choose_twice_sub_one_cast {p : ℕ} (hp : p.Prime) {i : ℕ} (hi : i < p) :
      ((2*p-1).choose i : ZMod p) = (-1)^i := by
    let _ : Fact p.Prime := ⟨hp⟩
    have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (n := 2*p-1) (k := i)
    have he : 2*p-1 = p*1+(p-1) := by omega
    have hr : p-1 < p := by have := hp.pos; omega
    rw [he, Nat.mul_add_mod, Nat.mod_eq_of_lt hr, Nat.mul_add_div hp.pos,
      Nat.div_eq_of_lt hr, add_zero, Nat.mod_eq_of_lt hi, Nat.div_eq_of_lt hi,
      Nat.choose_zero_right, mul_one] at h
    simp only [mul_one] at he h
    rw [← he] at h
    exact ((ZMod.natCast_eq_natCast_iff _ _ p).mpr h).trans (choose_sub_one_cast hp hi)

  let evenOccupancy (k : ℕ) (S : Finset ℕ) : ℕ :=
    foldedCount (4*k+1) S 0 + ∑ j ∈ range k, foldedCount (4*k+1) S (2*j+2)

  let oddOccupancy (k : ℕ) (S : Finset ℕ) : ℕ :=
    ∑ j ∈ range k, foldedCount (4*k+1) S (2*j+1)

  let parityImbalance (k : ℕ) (S : Finset ℕ) : ℤ :=
    (evenOccupancy k S : ℤ) - (oddOccupancy k S : ℤ)

  have quarter_cast {k : ℕ} (hp : (2*k+1).Prime) :
      (2 : ZMod (2*k+1))^(4*k-1) = ((k : ℕ) : ZMod (2*k+1))+1 := by
    let p := 2*k+1
    let _ : Fact p.Prime := ⟨hp⟩
    have hk : 0 < k := by have := hp.two_le; omega
    have hp2 : 2 < p := by dsimp [p]; omega
    have h2 : (2 : ZMod p) ≠ 0 := fun h =>
      (not_le_of_gt hp2) (Nat.le_of_dvd (by decide)
        ((ZMod.natCast_eq_zero_iff 2 p).mp h))
    change (2 : ZMod p)^(4*k-1) = (k : ZMod p)+1
    apply mul_right_cancel₀ h2
    have hpow : (2 : ZMod p)^(p-1) = 1 := ZMod.pow_card_sub_one_eq_one h2
    have hz : (2 : ZMod p)*(k : ZMod p)+1 = 0 := by
      simpa only [p, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] using ZMod.natCast_self p
    rw [← pow_succ, show 4*k-1+1 = (p-1)*2 by dsimp [p]; omega,
      pow_mul, hpow, one_pow]
    linear_combination -hz

  have imbalance_mod {k : ℕ} (hp : (2*k+1).Prime) {S : Finset ℕ}
      (hS : S ⊆ range (4*k+2)) (hw : weight (4*k+1) S = 2^(4*k-1)) :
      parityImbalance k S ≡ (k:ℤ)+1 [ZMOD ((2*k+1:ℕ):ℤ)] := by
    let p := 2*k+1
    have he : 2*p-1=4*k+1 := by dsimp [p]; omega
    have hf := weight_eq_folded (m := 2*k) (S := S) (by simpa only [show 2*(2*k)+2=4*k+2 by omega] using hS)
    have hg := congrArg (fun a : ℕ => (a : ZMod p)) hf
    push_cast at hg
    have hterm : ∀ i ∈ range (2*k+1), ((4*k+1).choose i : ZMod p) = (-1)^i := by
      intro i hi
      rw [← he]
      exact choose_twice_sub_one_cast hp (mem_range.mp hi)
    have hm : ((weight (4*k+1) S : ℕ) : ZMod p) = (parityImbalance k S : ZMod p) := by
      calc
        _ = ∑ i ∈ range (2*k+1), (foldedCount (4*k+1) S i : ZMod p)*((4*k+1).choose i : ZMod p) := by
          simpa only [show 2*(2*k)+1=4*k+1 by omega] using hg
        _ = ∑ i ∈ range (2*k+1), (foldedCount (4*k+1) S i : ZMod p)*(-1)^i :=
          sum_congr rfl (fun i hi => by rw [hterm i hi])
        _ = _ := by
          rw [sum_range_odd_even]
          unfold parityImbalance evenOccupancy oddOccupancy
          push_cast
          simp only [pow_zero, sign_odd, sign_even, mul_neg_one, mul_one, sum_add_distrib,
            sum_neg_distrib]
          ring
    rw [hw, Nat.cast_pow, Nat.cast_ofNat, quarter_cast hp] at hm
    apply (ZMod.intCast_eq_intCast_iff _ _ p).mp
    simpa only [Int.cast_add, Int.cast_natCast, Int.cast_one] using hm.symm

  have occupancy_caps {k : ℕ} {A B : Finset ℕ} (hAB : Disjoint A B) :
      evenOccupancy k A + evenOccupancy k B ≤ 2*k+2 ∧
        oddOccupancy k A + oddOccupancy k B ≤ 2*k := by
    constructor
    · unfold evenOccupancy
      rw [add_add_add_comm, ← sum_add_distrib]
      have hends := folded_count_add_le_two (n := 4*k+1) hAB 0
      have hrest : (∑ j ∈ range k, (foldedCount (4*k+1) A (2*j+2) +
          foldedCount (4*k+1) B (2*j+2))) ≤ 2*k :=
        (sum_le_sum fun j _ => folded_count_add_le_two hAB (2*j+2)).trans (by simp [mul_comm])
      omega
    · unfold oddOccupancy
      rw [← sum_add_distrib]
      exact (sum_le_sum fun j _ => folded_count_add_le_two hAB (2*j+1)).trans
        (by simp [mul_comm])

  have two_imbalances {k : ℕ} {s : ℤ} (hk : 0 < k) (hlo : -(2*k:ℤ) ≤ s)
      (hhi : s ≤ 2*k+2) (h : s ≡ (k:ℤ)+1 [ZMOD ((2*k+1:ℕ):ℤ)]) :
      s = (k:ℤ)+1 ∨ s = -(k:ℤ) := by
    obtain ⟨z,hz⟩ := Int.modEq_iff_add_fac.mp h
    push_cast at hz
    have hp : 0 < 2*(k:ℤ)+1 := by positivity
    have hz0 : 0 ≤ z := by
      by_contra! hn
      have hmul := mul_le_mul_of_nonneg_left (show z ≤ (-1:ℤ) by omega) hp.le
      simp only [mul_neg, mul_one] at hmul
      omega
    have hz1 : z ≤ 1 := by
      by_contra! hn
      have hmul := mul_le_mul_of_nonneg_left (show (2:ℤ) ≤ z by omega) hp.le
      rw [mul_two] at hmul
      omega
    have hz' : z=0 ∨ z=1 := by omega
    rcases hz' with rfl | rfl <;> simp at hz <;> omega

  have odd_weight_lt (k : ℕ) :
      ∑ j ∈ range k, (4*k+1).choose (2*j+1) < 2^(4*k-1) := by
    let n := 4*k+1
    have hc : 0 < (4*k).choose (2*k) := Nat.choose_pos (by omega)
    have htotal := Nat.sum_range_choose_halfway (2*k)
    have hAlt :
        (∑ i ∈ range (2*k+1), (-1:ℤ)^i*(n.choose i : ℤ)) = ((4*k).choose (2*k) : ℤ) := by
      simpa only [n, pow_mul, neg_one_sq, one_pow, one_mul] using
        (Int.alternating_sum_range_choose_eq_choose (n := 4*k) (m := 2*k))
    rw [sum_range_odd_even] at hAlt htotal
    simp only [n, pow_zero, one_mul, Nat.choose_zero_right, Nat.cast_one, sign_odd, sign_even,
      neg_one_mul, sum_add_distrib, sum_neg_distrib] at hAlt
    simp only [show 2*(2*k)+1=n by dsimp [n]; omega, choose_zero_right, sum_add_distrib] at htotal
    have htotalz := congrArg (fun a : ℕ => (a:ℤ)) htotal
    simp only [n, Nat.cast_add, Nat.cast_one, Nat.cast_sum, Nat.cast_pow, Nat.cast_ofNat] at htotalz
    by_cases hk : k=0
    · subst k
      decide
    have hpow : (4:ℤ)^(2*k) = 2*2^(4*k-1) := by
      rw [show (4:ℤ)=2^2 by norm_num, ← pow_mul, show 2*(2*k)=4*k-1+1 by omega,
        pow_add, pow_one, mul_comm]
    rw [hpow] at htotalz
    have hodd : (∑ j ∈ range k, (n.choose (2*j+1) : ℤ)) < (2:ℤ)^(4*k-1) := by
      dsimp only [n]
      omega
    exact_mod_cast hodd

  have weight_split {k : ℕ} {S : Finset ℕ} (hS : S ⊆ range (4*k+2)) :
      weight (4*k+1) S =
        foldedCount (4*k+1) S 0 +
          ((∑ j ∈ range k, foldedCount (4*k+1) S (2*j+1) * (4*k+1).choose (2*j+1)) +
            ∑ j ∈ range k, foldedCount (4*k+1) S (2*j+2) * (4*k+1).choose (2*j+2)) := by
    have hf := weight_eq_folded (m := 2*k) (S := S)
      (by simpa only [show 2*(2*k)+2=4*k+2 by omega] using hS)
    rw [show 2*(2*k)+1=4*k+1 by omega, sum_range_odd_even] at hf
    simpa only [Nat.choose_zero_right, mul_one, sum_add_distrib] using hf

  have even_zero_pointwise {k : ℕ} {S : Finset ℕ} (h : evenOccupancy k S = 0)
      {j : ℕ} (hj : j ∈ range k) : foldedCount (4*k+1) S (2*j+2) = 0 := by
    have ht := single_le_sum (f := fun i => foldedCount (4*k+1) S (2*i+2)) (fun _ _ => Nat.zero_le _) hj
    unfold evenOccupancy at h
    omega

  have cannot_both_be_negative {k : ℕ} {A B : Finset ℕ}
      (hA : A ⊆ range (4*k+2)) (hB : B ⊆ range (4*k+2)) (hd : Disjoint A B)
      (hwA : weight (4*k+1) A = 2^(4*k-1)) (hwB : weight (4*k+1) B = 2^(4*k-1))
      (hnegA : parityImbalance k A = -(k:ℤ)) (hnegB : parityImbalance k B = -(k:ℤ)) : False := by
    have hcap := (occupancy_caps (k := k) hd).2
    unfold parityImbalance at hnegA hnegB
    have hE₁ : evenOccupancy k A = 0 := by omega
    have hE₂ : evenOccupancy k B = 0 := by omega
    have hover := sum_le_sum (s := range k) (fun j _ =>
      Nat.mul_le_mul_right ((4*k+1).choose (2*j+1))
        (folded_count_add_le_two (n := 4*k+1) hd (2*j+1)))
    simp only [add_mul, sum_add_distrib, ← mul_sum] at hover
    have heven {S : Finset ℕ} (h : evenOccupancy k S = 0) :
        (∑ j ∈ range k, foldedCount (4*k+1) S (2*j+2) * (4*k+1).choose (2*j+2)) = 0 :=
      sum_eq_zero (fun j hj => by rw [even_zero_pointwise h hj, zero_mul])
    have hA0 : foldedCount (4*k+1) A 0 = 0 := by unfold evenOccupancy at hE₁; omega
    have hB0 : foldedCount (4*k+1) B 0 = 0 := by unfold evenOccupancy at hE₂; omega
    rw [weight_split hA, heven hE₁, add_zero, hA0, zero_add] at hwA
    rw [weight_split hB, heven hE₂, add_zero, hB0, zero_add] at hwB
    have hlt := odd_weight_lt k
    omega

  have cannot_both_be_positive {k : ℕ} (hk : 0 < k) {A B : Finset ℕ}
      (hA : A ⊆ range (4*k+2)) (hB : B ⊆ range (4*k+2)) (hd : Disjoint A B)
      (hwA : weight (4*k+1) A = 2^(4*k-1)) (hwB : weight (4*k+1) B = 2^(4*k-1))
      (hposA : parityImbalance k A = (k:ℤ)+1) (hposB : parityImbalance k B = (k:ℤ)+1) : False := by
    have hcap := (occupancy_caps (k := k) hd).1
    unfold parityImbalance at hposA hposB
    have hO₁ : oddOccupancy k A = 0 := by omega
    have hO₂ : oddOccupancy k B = 0 := by omega
    have hE : evenOccupancy k A + evenOccupancy k B = 2*k+2 := by omega
    let f := fun j => foldedCount (4*k+1) A (2*j+2) + foldedCount (4*k+1) B (2*j+2)
    have hf (j : ℕ) : f j ≤ 2 := folded_count_add_le_two hd (2*j+2)
    have hrest : (∑ j ∈ range k, f j) ≤ 2*k :=
      (sum_le_sum fun j _ => hf j).trans (by simp [mul_comm])
    have h0cap := folded_count_add_le_two (n := 4*k+1) hd 0
    unfold evenOccupancy at hE
    rw [add_add_add_comm, ← sum_add_distrib] at hE
    change foldedCount (4*k+1) A 0 + foldedCount (4*k+1) B 0 + (∑ j ∈ range k, f j) = 2*k+2 at hE
    have h0 : foldedCount (4*k+1) A 0 + foldedCount (4*k+1) B 0 = 2 := by omega
    have hsat : ∀ j ∈ range k, f j = 2 := by
      apply (sum_eq_sum_iff_of_le (fun j _ => hf j)).mp
      rw [show (∑ j ∈ range k, f j) = 2*k by omega]
      simp [mul_comm]
    have hodd {S : Finset ℕ} (h : oddOccupancy k S = 0) :
        (∑ j ∈ range k, foldedCount (4*k+1) S (2*j+1) * (4*k+1).choose (2*j+1)) = 0 := by
      apply sum_eq_zero
      intro j hj
      have hle := single_le_sum (f := fun i => foldedCount (4*k+1) S (2*i+1)) (fun _ _ => Nat.zero_le _) hj
      unfold oddOccupancy at h
      rw [show foldedCount (4*k+1) S (2*j+1) = 0 by omega, zero_mul]
    rw [weight_split hA, hodd hO₁, zero_add] at hwA
    rw [weight_split hB, hodd hO₂, zero_add] at hwB
    have hw := congrArg₂ (· + ·) hwA hwB
    rw [add_add_add_comm, h0, ← sum_add_distrib] at hw
    have hsum :
        (∑ j ∈ range k, (f j)*((4*k+1).choose (2*j+2))) =
          2*(∑ j ∈ range k, (4*k+1).choose (2*j+2)) := by
      rw [mul_sum]
      exact sum_congr rfl (fun j hj => by rw [hsat j hj])
    simp only [f, add_mul, sum_add_distrib] at hsum
    rw [sum_add_distrib, hsum] at hw
    have htotal := Nat.sum_range_choose_halfway (2*k)
    rw [show 2*(2*k)+1=4*k+1 by omega, sum_range_odd_even, sum_add_distrib, Nat.choose_zero_right] at htotal
    have hpow : (4:ℕ)^(2*k) = 2*2^(4*k-1) := calc
      _ = (2^2)^(2*k) := by norm_num only [Nat.reducePow]
      _ = _ := by rw [← pow_mul, show 2*(2*k)=4*k-1+1 by omega, pow_add, pow_one, mul_comm]
    rw [hpow] at htotal
    have hlt := odd_weight_lt k
    omega

  /- The two blocks in row 2p-1 have opposite parity imbalances. -/
  have opposite_parity_imbalances {k : ℕ} (hp : (2*k+1).Prime) {A B : Finset ℕ}
      (hA : A ⊆ range (4*k+2)) (hB : B ⊆ range (4*k+2)) (hd : Disjoint A B)
      (hwA : weight (4*k+1) A = 2^(4*k-1)) (hwB : weight (4*k+1) B = 2^(4*k-1)) :
      (parityImbalance k A = (k:ℤ)+1 ∧ parityImbalance k B = -(k:ℤ)) ∨
      (parityImbalance k A = -(k:ℤ) ∧ parityImbalance k B = (k:ℤ)+1) := by
    obtain ⟨he,ho⟩ := occupancy_caps (k := k) hd
    have hk : 0 < k := by have := hp.two_le; omega
    have hbound {S : Finset ℕ} (heS : evenOccupancy k S ≤ 2*k+2)
        (hoS : oddOccupancy k S ≤ 2*k) :
        -(2*k:ℤ) ≤ parityImbalance k S ∧ parityImbalance k S ≤ 2*k+2 := by
      unfold parityImbalance
      omega
    have ha := hbound (S := A) (by omega) (by omega)
    have hb := hbound (S := B) (by omega) (by omega)
    rcases two_imbalances hk ha.1 ha.2 (imbalance_mod hp hA hwA) with hap | han <;>
      rcases two_imbalances hk hb.1 hb.2 (imbalance_mod hp hB hwB) with hbp | hbn
    · exact False.elim (cannot_both_be_positive hk hA hB hd hwA hwB hap hbp)
    · exact Or.inl ⟨hap,hbn⟩
    · exact Or.inr ⟨han,hbp⟩
    · exact False.elim (cannot_both_be_negative hA hB hd hwA hwB han hbn)

  /- A row of index 2p-1, for odd prime p, cannot contain three disjoint
  quarter-weight blocks. In particular it cannot be partitioned into four quarters. -/
  have no_three_disjoint_quarters {k : ℕ} (hp : (2*k+1).Prime) {A B C : Finset ℕ}
      (hA : A ⊆ range (4*k+2)) (hB : B ⊆ range (4*k+2)) (hC : C ⊆ range (4*k+2))
      (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
      (hwA : weight (4*k+1) A = 2^(4*k-1)) (hwB : weight (4*k+1) B = 2^(4*k-1))
      (hwC : weight (4*k+1) C = 2^(4*k-1)) : False := by
    have h₁ := opposite_parity_imbalances hp hA hB hAB hwA hwB
    have h₂ := opposite_parity_imbalances hp hA hC hAC hwA hwC
    have h₃ := opposite_parity_imbalances hp hB hC hBC hwB hwC
    omega

  exact fun A B C => no_three_disjoint_quarters (A := A) (B := B) (C := C) hp

private theorem refine_unmatched {m : ℕ} (hm : 0 < m) {A B D : Finset ℕ}
    (hA : A ⊆ range (2*m+2)) (hB : B ⊆ range (2*m+2)) (hd : Disjoint A B)
    (hwA : (∑ i ∈ A, (2*m+1).choose i) = 2^(2*m-1))
    (hwB : (∑ i ∈ B, (2*m+1).choose i) = 2^(2*m-1))
    (hD : D ⊆ (range (m+1)).filter (fun i =>
      (i ∈ A∪B ∧ 2*m+1-i ∉ A∪B) ∨ (i ∉ A∪B ∧ 2*m+1-i ∈ A∪B)))
    (hhalf : 2*(∑ i ∈ D, (2*m+1).choose i) =
      ∑ i ∈ (range (m+1)).filter (fun i =>
        (i ∈ A∪B ∧ 2*m+1-i ∉ A∪B) ∨ (i ∉ A∪B ∧ 2*m+1-i ∈ A∪B)), (2*m+1).choose i) :
    ∃ C : Finset ℕ, C ⊆ range (2*m+2) ∧ Disjoint A C ∧ Disjoint B C ∧
      (∑ i ∈ C, (2*m+1).choose i) = 2^(2*m-1) := by
  let unmatched (m : ℕ) (S : Finset ℕ) : Finset ℕ :=
    (range (m+1)).filter (fun i =>
      (i ∈ S ∧ 2*m+1-i ∉ S) ∨ (i ∉ S ∧ 2*m+1-i ∈ S))

  have foldedCount_union {n : ℕ} {A B : Finset ℕ} (hd : Disjoint A B) (i : ℕ) :
      foldedCount n A i + foldedCount n B i = foldedCount n (A∪B) i := by
    have h (j : ℕ) :
        (if j ∈ A then 1 else 0) + (if j ∈ B then 1 else 0) = (if j ∈ A∪B then 1 else 0) := by
      by_cases ha : j ∈ A
      · simp [ha, fun hb => disjoint_left.mp hd ha hb]
      · by_cases hb : j ∈ B <;> simp [ha,hb]
    unfold foldedCount
    rw [add_add_add_comm, h, h]

  /- A bisection of the unmatched coefficients suffices to extract a third quarter. -/
  have third_quarter_of_bisected_unmatched {m : ℕ} (hm : 0 < m)
      {A B D : Finset ℕ} (hA : A ⊆ range (2*m+2)) (hB : B ⊆ range (2*m+2))
      (hAB : Disjoint A B) (hwA : weight (2*m+1) A = 2^(2*m-1))
      (hwB : weight (2*m+1) B = 2^(2*m-1))
      (hD : D ⊆ unmatched m (A∪B))
      (hhalf : 2 * weight (2*m+1) D = weight (2*m+1) (unmatched m (A∪B))) :
      ∃ C : Finset ℕ, C ⊆ range (2*m+2) ∧ Disjoint A C ∧ Disjoint B C ∧
        weight (2*m+1) C = 2^(2*m-1) := by
    let n := 2*m+1
    let U := A∪B
    let S := unmatched m U
    change D ⊆ S at hD
    change 2 * weight n D = weight n S at hhalf
    let E := (range (m+1)).filter (fun i => i∉U ∧ n-i∉U)
    let g (i : ℕ) := if i∈U then n-i else i
    let C := E ∪ D.image g
    have hS : S ⊆ range (m+1) := filter_subset _ _
    have hDl := hD.trans hS
    have hgbound {i : ℕ} (hi : i ∈ D) : g i ≤ n := by
      have hi' := mem_range.mp (hDl hi)
      by_cases h : i ∈ U <;> simp only [g, h, if_true, if_false] <;> dsimp [n] <;> omega
    have hgfree {i : ℕ} (hi : i ∈ D) : g i ∉ U := by
      rcases (mem_filter.mp (hD hi)).2 with ⟨h,h'⟩ | ⟨h,h'⟩
      · simpa only [g, if_pos h] using h'
      · simpa only [g, if_neg h] using h
    have hC : C ⊆ range (2*m+2) := by
      intro i hi
      rcases mem_union.mp hi with hi | hi
      · exact mem_range.mpr (by have := mem_range.mp (mem_filter.mp hi).1; omega)
      · obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
        exact mem_range.mpr (by have := hgbound hj; dsimp [n] at *; omega)
    have hCU : Disjoint U C := by
      rw [disjoint_left]
      intro i hi hci
      rcases mem_union.mp hci with he | he
      · exact (mem_filter.mp he).2.1 hi
      · obtain ⟨j,hj,rfl⟩ := mem_image.mp he
        exact hgfree hj hi
    have hAC : Disjoint A C := hCU.mono_left subset_union_left
    have hBC : Disjoint B C := hCU.mono_left subset_union_right
    have hmem_left {i : ℕ} (hi : i ∈ range (m+1)) :
        i ∈ C ↔ (i∉U ∧ n-i∉U) ∨ (i∈D ∧ i∉U) := by
      have hil := mem_range.mp hi
      constructor
      · intro h
        rcases mem_union.mp h with h | h
        · exact Or.inl (mem_filter.mp h).2
        · obtain ⟨j,hj,hji⟩ := mem_image.mp h
          have hjl := mem_range.mp (hDl hj)
          by_cases hju : j∈U
          · simp only [g, if_pos hju] at hji
            dsimp [n] at hji
            omega
          · simp only [g, if_neg hju] at hji
            exact Or.inr (hji ▸ ⟨hj,hju⟩)
      · rintro (h | ⟨hd,hu⟩)
        · exact mem_union_left _ (mem_filter.mpr ⟨hi,h⟩)
        · exact mem_union_right _ (mem_image.mpr ⟨i,hd,by simp only [g, if_neg hu]⟩)
    have hmem_right {i : ℕ} (hi : i ∈ range (m+1)) :
        n-i ∈ C ↔ i ∈ D ∧ i ∈ U := by
      have hil := mem_range.mp hi
      constructor
      · intro h
        rcases mem_union.mp h with h | h
        · have := mem_range.mp (mem_filter.mp h).1
          dsimp [n] at this
          omega
        · obtain ⟨j,hj,hji⟩ := mem_image.mp h
          have hjl := mem_range.mp (hDl hj)
          by_cases hju : j∈U
          · simp only [g, if_pos hju] at hji
            have heq : j=i := by dsimp [n] at hji; omega
            exact heq ▸ ⟨hj,hju⟩
          · simp only [g, if_neg hju] at hji
            dsimp [n] at hji
            omega
      · rintro ⟨hd,hu⟩
        exact mem_union_right _ (mem_image.mpr ⟨i,hd,by simp only [g, if_pos hu]⟩)
    have hpoint {i : ℕ} (hi : i ∈ range (m+1)) :
        (foldedCount n A i + foldedCount n B i + 2*foldedCount n C i) +
          (if i ∈ S then 1 else 0) = 2 + 2*(if i ∈ D then 1 else 0) := by
      have hs : (i ∈ S) ↔ (i∈U ∧ n-i∉U) ∨ (i∉U ∧ n-i∈U) := by
        simp only [S, unmatched, mem_filter, hi, true_and, n]
      rw [foldedCount_union hAB]
      change foldedCount n U i + 2*foldedCount n C i + (if i ∈ S then 1 else 0) =
        2 + 2*(if i ∈ D then 1 else 0)
      by_cases hleft : i∈U <;> by_cases hright : n-i∈U
      · have hnS : i∉S := by simp [hs, hleft, hright]
        have hnD : i∉D := fun h => hnS (hD h)
        simp [foldedCount, hmem_left hi, hmem_right hi, hleft, hright, hnS, hnD]
      · have hS' : i∈S := hs.mpr (Or.inl ⟨hleft,hright⟩)
        by_cases hd : i∈D <;>
          simp [foldedCount, hmem_left hi, hmem_right hi, hleft, hright, hS', hd]
      · have hS' : i∈S := hs.mpr (Or.inr ⟨hleft,hright⟩)
        by_cases hd : i∈D <;>
          simp [foldedCount, hmem_left hi, hmem_right hi, hleft, hright, hS', hd]
      · have hnS : i∉S := by simp [hs, hleft, hright]
        have hnD : i∉D := fun h => hnS (hD h)
        simp [foldedCount, hmem_left hi, hmem_right hi, hleft, hright, hnS, hnD]
    have hfold {V : Finset ℕ} (hV : V ⊆ range (2*m+2)) :
        weight n V = ∑ i ∈ range (m+1), foldedCount n V i * n.choose i := weight_eq_folded hV
    have hsubset_weight {V : Finset ℕ} (hV : V ⊆ range (m+1)) :
        weight n V = ∑ i ∈ range (m+1), (if i ∈ V then 1 else 0) * n.choose i := by
      have hf : (range (m+1)).filter (· ∈ V) = V := by
        ext i
        exact ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨hV h,h⟩⟩
      simp only [weight, ite_mul, one_mul, zero_mul, ← sum_filter, hf]
    have htotal : (∑ i ∈ range (m+1), n.choose i) = 2*(2^(2*m-1)) := by
      rw [Nat.sum_range_choose_halfway m]
      calc
        _ = (2^2)^m := by norm_num only [Nat.reducePow]
        _ = _ := by
          rw [← pow_mul]
          nth_rw 1 [show 2*m=2*m-1+1 by omega]
          rw [pow_add, pow_one, mul_comm]
    have hmass : weight n A + weight n B + 2*weight n C + weight n S =
        4*2^(2*m-1) + 2*weight n D := calc
      _ = ∑ i ∈ range (m+1),
            (foldedCount n A i + foldedCount n B i + 2*foldedCount n C i +
              (if i∈S then 1 else 0)) * n.choose i := by
          simp only [hfold hA, hfold hB, hfold hC, hsubset_weight hS, add_mul, mul_assoc,
            sum_add_distrib, ← mul_sum]
      _ = ∑ i ∈ range (m+1), (2 + 2*(if i∈D then 1 else 0))*n.choose i :=
        sum_congr rfl (fun _ hi => by rw [hpoint hi])
      _ = _ := by
        simp only [hsubset_weight hDl, add_mul, mul_assoc, sum_add_distrib, ← mul_sum, htotal]
        omega
    change weight n A = 2^(2*m-1) at hwA
    change weight n B = 2^(2*m-1) at hwB
    refine ⟨C,hC,hAC,hBC,?_⟩
    change weight n C = 2^(2*m-1)
    omega

  exact third_quarter_of_bisected_unmatched hm hA hB hd hwA hwB hD hhalf

/-- Three disjoint quarters leave a fourth equal block. Exclude this
case after the prime predecessor and interior modular exclusions. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → Odd n → ¬ IsPrimePow n →
    (∀ p e b : ℕ, p.Prime → 0 < e → 2 ≤ b → n = p^e*b →
      p ≤ 2^(b-1) ∧ ∃ U V : Finset ℕ,
      U ⊆ range (b+1) ∧ V ⊆ range (b+1) ∧ Disjoint U V ∧
      (∑ i ∈ U, b.choose i) ≡ 2^(b-2) [MOD p] ∧
      (∑ i ∈ V, b.choose i) ≡ 2^(b-2) [MOD p]) →
    (∀ p e b : ℕ, p.Prime → 2 < p → 0 < e → 2 ≤ b → n = p^e*b →
      ∃ U V : Finset ℕ, U ⊆ Ioo 0 b ∧ V ⊆ Ioo 0 b ∧ Disjoint U V ∧
        (∑ i ∈ U, b.choose i) ≡ 2^(b-2) [MOD p] ∧
        (∑ i ∈ V, b.choose i) ≡ 2^(b-2) [MOD p]) →
    (¬ ((∃ p q a b : ℕ, p.Prime ∧ q.Prime ∧ 2 < p ∧ 14 < q ∧ 0 < b ∧
        p^a = 2*q^b+1 ∧ n = 2*q^b+3) ∨
      (∃ p q a b k : ℕ, p.Prime ∧ q.Prime ∧ 2 < p ∧ 0 < b ∧ 2^(2^(k+1))-2 < q ∧
        p^a = q^b*2^(k+1)-1 ∧ n = q^b*2^(k+1)+1) ∨
      (∃ p q ell a b c k : ℕ, p.Prime ∧ q.Prime ∧ ell.Prime ∧ 2 < ell ∧ 0 < a ∧ 0 < b ∧
        2^(ell^c+1)-2 < p ∧ 2^(2^(k+1))-2 < q ∧ n = p^a*ell^c+2 ∧ n = q^b*2^(k+1)+1))) →
    (¬ ∃ k : ℕ, (2*k+1).Prime ∧ n = 4*k+1) →
    ∀ A B C : Finset ℕ,
      A ⊆ range (n+1) → B ⊆ range (n+1) → C ⊆ range (n+1) →
      Disjoint A B → Disjoint A C → Disjoint B C →
      (∑ i ∈ A, n.choose i) = 2^(n-2) →
      (∑ i ∈ B, n.choose i) = 2^(n-2) →
      (∑ i ∈ C, n.choose i) = 2^(n-2) → False

/-- Refine the complementary half by bisecting the coefficients of just
those mirror pairs met once by the union of the two given blocks.
The row must pass the interior modular exclusions. -/
def H2 : Prop :=
  ∀ m : ℕ, 0 < m →
    let n := 2*m+1
    ¬ IsPrimePow n →
    (∀ p e b : ℕ, p.Prime → 0 < e → 2 ≤ b → n = p^e*b →
      p ≤ 2^(b-1) ∧ ∃ U V : Finset ℕ,
      U ⊆ range (b+1) ∧ V ⊆ range (b+1) ∧ Disjoint U V ∧
      (∑ i ∈ U, b.choose i) ≡ 2^(b-2) [MOD p] ∧
      (∑ i ∈ V, b.choose i) ≡ 2^(b-2) [MOD p]) →
    (∀ p e b : ℕ, p.Prime → 2 < p → 0 < e → 2 ≤ b → n = p^e*b →
      ∃ U V : Finset ℕ, U ⊆ Ioo 0 b ∧ V ⊆ Ioo 0 b ∧ Disjoint U V ∧
        (∑ i ∈ U, b.choose i) ≡ 2^(b-2) [MOD p] ∧
        (∑ i ∈ V, b.choose i) ≡ 2^(b-2) [MOD p]) →
    (¬ ((∃ p q a b : ℕ, p.Prime ∧ q.Prime ∧ 2 < p ∧ 14 < q ∧ 0 < b ∧
        p^a = 2*q^b+1 ∧ n = 2*q^b+3) ∨
      (∃ p q a b k : ℕ, p.Prime ∧ q.Prime ∧ 2 < p ∧ 0 < b ∧ 2^(2^(k+1))-2 < q ∧
        p^a = q^b*2^(k+1)-1 ∧ n = q^b*2^(k+1)+1) ∨
      (∃ p q ell a b c k : ℕ, p.Prime ∧ q.Prime ∧ ell.Prime ∧ 2 < ell ∧ 0 < a ∧ 0 < b ∧
        2^(ell^c+1)-2 < p ∧ 2^(2^(k+1))-2 < q ∧ n = p^a*ell^c+2 ∧ n = q^b*2^(k+1)+1))) →
    ∀ A B : Finset ℕ, A ⊆ Ioo 0 n → B ⊆ Ioo 0 n → Disjoint A B →
      (∑ i ∈ A, n.choose i) = 2^(n-2) →
      (∑ i ∈ B, n.choose i) = 2^(n-2) →
      let S := (range (m+1)).filter (fun i =>
        (i ∈ A∪B ∧ n-i ∉ A∪B) ∨ (i ∉ A∪B ∧ n-i ∈ A∪B))
      S.Nonempty → ∃ D : Finset ℕ, D ⊆ S ∧ (2*∑ i ∈ D, n.choose i) = ∑ i ∈ S, n.choose i

theorem main : H1 → H2 → OMA.R_oeis_a397501_R1_H2_R1.H2 := by
  intro h1 h2
  change ∀ n : ℕ,
    (2 ≤ n ∧ Odd n ∧ ¬ IsPrimePow n ∧
      (∀ p e b : ℕ, p.Prime → 0 < e → 2 ≤ b → n = p^e*b →
        p ≤ 2^(b-1) ∧ ∃ U V : Finset ℕ,
        U ⊆ range (b+1) ∧ V ⊆ range (b+1) ∧ Disjoint U V ∧
        (∑ i ∈ U, b.choose i) ≡ 2^(b-2) [MOD p] ∧
        (∑ i ∈ V, b.choose i) ≡ 2^(b-2) [MOD p])) →
    ∀ A B : Finset ℕ,
      (A ⊆ range (n+1) ∧ B ⊆ range (n+1) ∧ Disjoint A B ∧
        (∑ i ∈ A, n.choose i) = 2^(n-2) ∧ (∑ i ∈ B, n.choose i) = 2^(n-2)) →
      0 ∉ A∪B → n ∉ A∪B → False
  intro n ⟨hn, ho, hprime, hmod⟩ A B ⟨hAr,hBr,hd,hwA,hwB⟩ h0 hn'
  obtain ⟨m,hm'⟩ := ho
  have he : n=2*m+1 := by omega
  subst n
  have hm : 0 < m := by omega
  have heT : 2*m+1-2 = 2*m-1 := by omega
  have hinterior {S : Finset ℕ} (hrange : S ⊆ range (2*m+2))
      (hzero : 0 ∉ S) (hlast : 2*m+1 ∉ S) : S ⊆ Ioo 0 (2*m+1) := by
    intro i hi
    have hh := mem_range.mp (hrange hi)
    have hne₀ : i ≠ 0 := fun e => hzero (e ▸ hi)
    have hne₁ : i ≠ 2*m+1 := fun e => hlast (e ▸ hi)
    exact mem_Ioo.mpr ⟨by omega, by omega⟩
  have hAi := hinterior hAr (fun h => h0 (mem_union_left _ h)) (fun h => hn' (mem_union_left _ h))
  have hBi := hinterior hBr (fun h => h0 (mem_union_right _ h)) (fun h => hn' (mem_union_right _ h))
  let n := 2*m+1
  have hpair : InteriorPair n := ⟨A, B, hAi, hBi, hd, hwA, hwB⟩
  have hcompress := passes_interior_compression hpair
  have hjoint : ¬ ExcludedByJointProjections n :=
    fun h => no_interior_pair_of_joint_projections h hpair
  let S := (range (m+1)).filter (fun i =>
    (i ∈ A∪B ∧ n-i ∉ A∪B) ∨ (i ∉ A∪B ∧ n-i ∈ A∪B))
  have hbi : ∃ D : Finset ℕ, D ⊆ S ∧
      2*(∑ i ∈ D, n.choose i) = ∑ i ∈ S, n.choose i := by
    by_cases heS : S.Nonempty
    · exact h2 m hm hprime hmod hcompress hjoint A B hAi hBi hd hwA hwB heS
    · have heS' := not_nonempty_iff_eq_empty.mp heS
      exact ⟨∅, empty_subset _, by simp [heS']⟩
  obtain ⟨D,hD,hhalf⟩ := hbi
  obtain ⟨C,hC,hAC,hBC,hwC⟩ := refine_unmatched hm hAr hBr hd
    (by simpa only [heT] using hwA) (by simpa only [heT] using hwB) hD hhalf
  by_cases hshape : ∃ k : ℕ, (2*k+1).Prime ∧ 2*m+1 = 4*k+1
  · obtain ⟨k,hp,hk⟩ := hshape
    have hh : 2*m=4*k := by omega
    rw [heT, hh] at hwA hwB
    rw [hh] at hAr hBr hC hwC
    exact prime_predecessor hp A B C hAr hBr hC hd hAC hBC hwA hwB hwC
  · exact h1 (2*m+1) hn ⟨m, by omega⟩ hprime hmod hcompress hjoint hshape A B C hAr hBr hC hd hAC hBC hwA hwB
      (by simpa only [heT] using hwC)

end OMA.R_oeis_a397501_R1_H2_R1_H2_R1
