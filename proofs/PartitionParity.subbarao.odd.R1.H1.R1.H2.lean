import OMAReductions.R_PartitionParity_subbarao_odd_R1_H1_R1
import Mathlib
-- Reused by lts-wiki: OMA.R_PartitionParity_subbarao_odd_R1_H1_R1.H2 states the same proposition as OMA.R_PartitionParity_ahlgren_even_R1_H2_R1.H1,
-- solved in proofs/PartitionParity.ahlgren.even.R1.H2.R1.H1.lean (LTS 2d9f69a). Not compiled here: LTS CI decides.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2d9f69a67222507b32e65b62e6254a561932944e/proofs/PartitionParity.ahlgren.even.R1.H2.R1.H1.lean (via LTS Wiki)

-- adapted from proofs/PartitionParity.subbarao.even.R1.H1.R1.H3.lean by @PhantasticUniverse

namespace OMA.P_PartitionParity_ahlgren_even_R1_H2_R1_H3

open Finset Polynomial
open scoped Classical

private abbrev P2 := Polynomial (ZMod 2)

private lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> rfl

private lemma p2_add_self (f : P2) : f + f = 0 := by
  ext n
  simp [zmod2_add_self]

private lemma p2_sub_eq_add (f g : P2) : f - g = f + g := by
  have h : f - g + g = f + g + g := by
    rw [sub_add_cancel, add_assoc, p2_add_self, add_zero]
  exact add_right_cancel h

private noncomputable def qFac (n : ℕ) (q : P2) : P2 :=
  ∏ k ∈ Icc 1 n, (1 + q ^ k)

private lemma qFac_zero (q : P2) : qFac 0 q = 1 := by
  simp [qFac]

private lemma qFac_succ (n : ℕ) (q : P2) : qFac (n + 1) q = qFac n q * (1 + q ^ (n + 1)) := by
  unfold qFac
  have h : Icc 1 (n + 1) = insert (n + 1) (Icc 1 n) := by
    ext x; simp only [mem_Icc, mem_insert]; omega
  rw [h, prod_insert (by simp), mul_comm]

private noncomputable def qBinom : ℕ → ℕ → P2 → P2
  | _, 0, _ => 1
  | 0, _ + 1, _ => 0
  | n + 1, k + 1, q => qBinom n (k + 1) q + q ^ (n - k) * qBinom n k q

private lemma qBinom_zero (n : ℕ) (q : P2) : qBinom n 0 q = 1 := by
  cases n <;> rfl

private lemma qBinom_eq_zero_of_lt : ∀ {n k : ℕ} {q : P2}, n < k → qBinom n k q = 0
  | 0, _ + 1, _, _ => rfl
  | _ + 1, 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, k + 1, q, h => by
    simp only [qBinom, qBinom_eq_zero_of_lt (show n < k + 1 by omega),
      qBinom_eq_zero_of_lt (show n < k by omega), mul_zero, add_zero]

private lemma qBinom_self : ∀ (n : ℕ) (q : P2), qBinom n n q = 1
  | 0, _ => rfl
  | n + 1, q => by
    simp only [qBinom, qBinom_eq_zero_of_lt (Nat.lt_succ_self n), Nat.sub_self, pow_zero,
      one_mul, zero_add, qBinom_self n q]

private lemma qBinom_mul_qFac : ∀ (n k : ℕ) (q : P2), k ≤ n →
    qBinom n k q * qFac k q * qFac (n - k) q = qFac n q
  | n, 0, q, _ => by simp [qBinom_zero, qFac_zero]
  | 0, k + 1, _, hk => by omega
  | n + 1, k + 1, q, hk => by
    by_cases hkn : k = n
    · subst hkn
      simp [qBinom_self, qFac_zero]
    · have hklt : k < n := by omega
      have h1 := qBinom_mul_qFac n (k + 1) q (by omega)
      have h2 := qBinom_mul_qFac n k q (by omega)
      have hsub1 : n + 1 - (k + 1) = (n - (k + 1)) + 1 := by omega
      have hsub2 : n - k = (n - (k + 1)) + 1 := by omega
      have hfac_nk : qFac (n + 1 - (k + 1)) q = qFac (n - (k + 1)) q * (1 + q ^ (n - k)) := by
        rw [hsub1, qFac_succ, ← hsub2]
      have hfac_nk' : qFac (n - k) q = qFac (n + 1 - (k + 1)) q := by
        congr 1; omega
      simp only [qBinom]
      have hA : qBinom n (k + 1) q * qFac (k + 1) q * qFac (n + 1 - (k + 1)) q =
          qFac n q * (1 + q ^ (n - k)) := by
        rw [hfac_nk, ← mul_assoc, h1]
      have hB : q ^ (n - k) * qBinom n k q * qFac (k + 1) q * qFac (n + 1 - (k + 1)) q =
          q ^ (n - k) * qFac n q * (1 + q ^ (k + 1)) := by
        rw [← hfac_nk', qFac_succ]
        calc q ^ (n - k) * qBinom n k q * (qFac k q * (1 + q ^ (k + 1))) * qFac (n - k) q
            = q ^ (n - k) * (qBinom n k q * qFac k q * qFac (n - k) q) * (1 + q ^ (k + 1)) := by ring
          _ = q ^ (n - k) * qFac n q * (1 + q ^ (k + 1)) := by rw [h2]
      have hC : (1 + q ^ (n - k)) + q ^ (n - k) * (1 + q ^ (k + 1)) = 1 + q ^ (n + 1) := by
        have hexp : q ^ (n - k) * q ^ (k + 1) = q ^ (n + 1) := by
          rw [← pow_add]; congr 1; omega
        calc (1 + q ^ (n - k)) + q ^ (n - k) * (1 + q ^ (k + 1))
            = 1 + (q ^ (n - k) + q ^ (n - k)) + q ^ (n - k) * q ^ (k + 1) := by ring
          _ = 1 + 0 + q ^ (n + 1) := by rw [p2_add_self, hexp]
          _ = 1 + q ^ (n + 1) := by ring
      calc (qBinom n (k + 1) q + q ^ (n - k) * qBinom n k q) * qFac (k + 1) q *
              qFac (n + 1 - (k + 1)) q
          = qBinom n (k + 1) q * qFac (k + 1) q * qFac (n + 1 - (k + 1)) q +
            q ^ (n - k) * qBinom n k q * qFac (k + 1) q * qFac (n + 1 - (k + 1)) q := by ring
        _ = qFac n q * (1 + q ^ (n - k)) + q ^ (n - k) * qFac n q * (1 + q ^ (k + 1)) := by
            rw [hA, hB]
        _ = qFac n q * ((1 + q ^ (n - k)) + q ^ (n - k) * (1 + q ^ (k + 1))) := by ring
        _ = qFac n q * (1 + q ^ (n + 1)) := by rw [hC]
        _ = qFac (n + 1) q := (qFac_succ n q).symm

private lemma qBinom_thm (n : ℕ) (q a b : P2) :
    ∏ k ∈ range n, (a + b * q ^ k) =
      ∑ r ∈ range (n + 1), q ^ (r * (r - 1) / 2) * qBinom n r q * a ^ (n - r) * b ^ r := by
  induction n with
  | zero => simp [qBinom_zero]
  | succ n ih =>
    rw [prod_range_succ, ih, mul_add, sum_mul, sum_mul]
    -- Split RHS range (n + 2) into r = 0, 1 <= r <= n, r = n + 1
    have hL1 : ∑ r ∈ range (n + 1),
        q ^ (r * (r - 1) / 2) * qBinom n r q * a ^ (n - r) * b ^ r * a =
        a ^ (n + 1) + ∑ r ∈ range n,
          q ^ ((r + 1) * r / 2) * qBinom n (r + 1) q * a ^ (n - r) * b ^ (r + 1) := by
      rw [sum_range_succ']
      simp only [Nat.zero_mul, Nat.zero_div, pow_zero, qBinom_zero, one_mul, Nat.sub_zero,
        mul_one, ← pow_succ, add_comm]
      congr 1
      refine sum_congr rfl (fun r hr => ?_)
      have hrn : r < n := mem_range.mp hr
      have hsub : n - r = (n - (r + 1)) + 1 := by omega
      simp only [Nat.add_sub_cancel]
      rw [hsub, pow_succ]
      ring
    have hL2 : ∑ r ∈ range (n + 1),
        q ^ (r * (r - 1) / 2) * qBinom n r q * a ^ (n - r) * b ^ r * (b * q ^ n) =
        (∑ r ∈ range n,
          q ^ ((r + 1) * r / 2) * (q ^ (n - r) * qBinom n r q) * a ^ (n - r) * b ^ (r + 1)) +
        q ^ ((n + 1) * n / 2) * b ^ (n + 1) := by
      rw [sum_range_succ]
      congr 1
      · refine sum_congr rfl (fun r hr => ?_)
        have hrn : r < n := mem_range.mp hr
        have hexp : r * (r - 1) / 2 + n = (r + 1) * r / 2 + (n - r) := by
          have h1 : 2 ∣ r * (r - 1) := by
            rcases Nat.even_or_odd r with ⟨t, rfl⟩ | ⟨t, rfl⟩
            · exact ⟨t * (2 * t - 1), by ring⟩
            · exact ⟨(2 * t + 1) * t, by simp; ring⟩
          have h2 : 2 ∣ (r + 1) * r := by
            rcases Nat.even_or_odd r with ⟨t, rfl⟩ | ⟨t, rfl⟩
            · exact ⟨(2 * t + 1) * t, by ring⟩
            · exact ⟨(t + 1) * (2 * t + 1), by ring⟩
          have h3 : r * (r - 1) + 2 * n = (r + 1) * r + 2 * (n - r) := by
            have hle : r ≤ n := by omega
            cases r with
            | zero => simp
            | succ r => simp only [Nat.add_sub_cancel]; zify [hle]; ring
          omega
        calc q ^ (r * (r - 1) / 2) * qBinom n r q * a ^ (n - r) * b ^ r * (b * q ^ n)
            = (q ^ (r * (r - 1) / 2) * q ^ n) * qBinom n r q * a ^ (n - r) * (b ^ r * b) := by ring
          _ = q ^ (r * (r - 1) / 2 + n) * qBinom n r q * a ^ (n - r) * b ^ (r + 1) := by
              rw [← pow_add, ← pow_succ]
          _ = q ^ ((r + 1) * r / 2 + (n - r)) * qBinom n r q * a ^ (n - r) * b ^ (r + 1) := by
              rw [hexp]
          _ = q ^ ((r + 1) * r / 2) * (q ^ (n - r) * qBinom n r q) * a ^ (n - r) * b ^ (r + 1) := by
              rw [pow_add]; ring
      · have hexp : n * (n - 1) / 2 + n = (n + 1) * n / 2 := by
          have h1 : 2 ∣ n * (n - 1) := by
            rcases Nat.even_or_odd n with ⟨t, rfl⟩ | ⟨t, rfl⟩
            · exact ⟨t * (2 * t - 1), by ring⟩
            · exact ⟨(2 * t + 1) * t, by simp; ring⟩
          have h2 : 2 ∣ (n + 1) * n := by
            rcases Nat.even_or_odd n with ⟨t, rfl⟩ | ⟨t, rfl⟩
            · exact ⟨(2 * t + 1) * t, by ring⟩
            · exact ⟨(t + 1) * (2 * t + 1), by ring⟩
          have h3 : n * (n - 1) + 2 * n = (n + 1) * n := by
            cases n with
            | zero => omega
            | succ n => simp; nlinarith
          omega
        simp only [qBinom_self, Nat.sub_self, pow_zero, mul_one]
        calc q ^ (n * (n - 1) / 2) * b ^ n * (b * q ^ n)
            = (q ^ (n * (n - 1) / 2) * q ^ n) * (b ^ n * b) := by ring
          _ = q ^ (n * (n - 1) / 2 + n) * b ^ (n + 1) := by rw [← pow_add, ← pow_succ]
          _ = q ^ ((n + 1) * n / 2) * b ^ (n + 1) := by rw [hexp]
    rw [hL1, hL2]
    -- Compare with RHS
    rw [sum_range_succ, sum_range_succ']
    simp only [Nat.zero_mul, Nat.zero_div, pow_zero, qBinom_zero, one_mul, Nat.sub_zero,
      mul_one, qBinom_self, Nat.sub_self, Nat.add_sub_cancel]
    have hmid :
        (∑ r ∈ range n,
          q ^ ((r + 1) * r / 2) * qBinom n (r + 1) q * a ^ (n - r) * b ^ (r + 1)) +
        (∑ r ∈ range n,
          q ^ ((r + 1) * r / 2) * (q ^ (n - r) * qBinom n r q) * a ^ (n - r) * b ^ (r + 1)) =
        ∑ r ∈ range n,
          q ^ ((r + 1) * r / 2) * qBinom (n + 1) (r + 1) q * a ^ (n + 1 - (r + 1)) * b ^ (r + 1) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl (fun r _ => ?_)
      simp only [qBinom, Nat.add_sub_add_right]
      ring
    rw [← add_assoc, add_assoc (a ^ (n + 1)), hmid]
    abel

private lemma qBinom_deriv (n : ℕ) (q a : P2) :
    ∑ j ∈ range n, q ^ j * (∏ k ∈ (range n).erase j, (a + q ^ k)) =
      ∑ r ∈ range (n + 1), C (r : ZMod 2) * q ^ (r * (r - 1) / 2) * qBinom n r q * a ^ (n - r) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    have hlast : q ^ n * (∏ k ∈ (range (n + 1)).erase n, (a + q ^ k)) =
        q ^ n * (∏ k ∈ range n, (a + q ^ k)) := by
      congr 2
      ext k; simp only [mem_erase, mem_range]; omega
    have hrest : ∑ j ∈ range n, q ^ j * (∏ k ∈ (range (n + 1)).erase j, (a + q ^ k)) =
        (a + q ^ n) * (∑ j ∈ range n, q ^ j * (∏ k ∈ (range n).erase j, (a + q ^ k))) := by
      rw [mul_sum]
      refine sum_congr rfl (fun j hj => ?_)
      have hjn : j < n := mem_range.mp hj
      have her : (range (n + 1)).erase j = insert n ((range n).erase j) := by
        ext k; simp only [mem_erase, mem_range, mem_insert]; omega
      rw [her, prod_insert (by simp)]
      ring
    have hthm := qBinom_thm n q a 1
    simp only [one_mul, one_pow, mul_one] at hthm
    rw [hlast, hrest, ih, hthm]
    -- Expand (a + q^n) * sum_ih + q^n * sum_thm and match RHS
    have h1 : (a + q ^ n) *
        (∑ r ∈ range (n + 1), C (r : ZMod 2) * q ^ (r * (r - 1) / 2) * qBinom n r q * a ^ (n - r)) +
        q ^ n * (∑ r ∈ range (n + 1), q ^ (r * (r - 1) / 2) * qBinom n r q * a ^ (n - r)) =
        (∑ r ∈ range (n + 1), C (r : ZMod 2) * q ^ (r * (r - 1) / 2) * qBinom n r q * a ^ (n - r) * a) +
        (∑ r ∈ range (n + 1), C ((r + 1 : ℕ) : ZMod 2) * q ^ (r * (r - 1) / 2) * qBinom n r q * a ^ (n - r) * q ^ n) := by
      rw [add_mul, mul_sum, mul_sum, mul_sum, add_assoc, ← sum_add_distrib]
      refine congrArg₂ (· + ·) ?_ ?_
      · refine sum_congr rfl (fun r _ => by rw [mul_comm])
      · refine sum_congr rfl (fun r _ => ?_)
        rw [Nat.cast_add, Nat.cast_one, map_add, map_one, add_mul, add_mul, add_mul, add_mul, one_mul]
        rw [mul_comm (q ^ n), mul_comm (q ^ n)]
    rw [h1]
    -- Split first sum at r = 0 (which is 0), second sum at r = n
    have hA : ∑ r ∈ range (n + 1), C (r : ZMod 2) * q ^ (r * (r - 1) / 2) * qBinom n r q * a ^ (n - r) * a =
        ∑ r ∈ range n, C ((r + 1 : ℕ) : ZMod 2) * q ^ ((r + 1) * r / 2) * qBinom n (r + 1) q * a ^ (n - r) := by
      rw [sum_range_succ']
      simp only [Nat.cast_zero, map_zero, zero_mul, add_zero]
      refine sum_congr rfl (fun r hr => ?_)
      have hrn : r < n := mem_range.mp hr
      have hsub : n - r = (n - (r + 1)) + 1 := by omega
      simp only [Nat.add_sub_cancel]
      rw [hsub, pow_succ]
      ring
    have hB : ∑ r ∈ range (n + 1), C ((r + 1 : ℕ) : ZMod 2) * q ^ (r * (r - 1) / 2) * qBinom n r q * a ^ (n - r) * q ^ n =
        (∑ r ∈ range n, C ((r + 1 : ℕ) : ZMod 2) * q ^ ((r + 1) * r / 2) * (q ^ (n - r) * qBinom n r q) * a ^ (n - r)) +
        C ((n + 1 : ℕ) : ZMod 2) * q ^ ((n + 1) * n / 2) := by
      rw [sum_range_succ]
      congr 1
      · refine sum_congr rfl (fun r hr => ?_)
        have hrn : r < n := mem_range.mp hr
        have hexp : r * (r - 1) / 2 + n = (r + 1) * r / 2 + (n - r) := by
          have h1 : 2 ∣ r * (r - 1) := by
            rcases Nat.even_or_odd r with ⟨t, rfl⟩ | ⟨t, rfl⟩
            · exact ⟨t * (2 * t - 1), by ring⟩
            · exact ⟨(2 * t + 1) * t, by simp; ring⟩
          have h2 : 2 ∣ (r + 1) * r := by
            rcases Nat.even_or_odd r with ⟨t, rfl⟩ | ⟨t, rfl⟩
            · exact ⟨(2 * t + 1) * t, by ring⟩
            · exact ⟨(t + 1) * (2 * t + 1), by ring⟩
          have h3 : r * (r - 1) + 2 * n = (r + 1) * r + 2 * (n - r) := by
            have hle : r ≤ n := by omega
            cases r with
            | zero => simp
            | succ r => simp only [Nat.add_sub_cancel]; zify [hle]; ring
          omega
        calc C ((r + 1 : ℕ) : ZMod 2) * q ^ (r * (r - 1) / 2) * qBinom n r q * a ^ (n - r) * q ^ n
            = C ((r + 1 : ℕ) : ZMod 2) * (q ^ (r * (r - 1) / 2) * q ^ n) * qBinom n r q * a ^ (n - r) := by ring
          _ = C ((r + 1 : ℕ) : ZMod 2) * q ^ (r * (r - 1) / 2 + n) * qBinom n r q * a ^ (n - r) := by
              rw [← pow_add]
          _ = C ((r + 1 : ℕ) : ZMod 2) * q ^ ((r + 1) * r / 2 + (n - r)) * qBinom n r q * a ^ (n - r) := by
              rw [hexp]
          _ = C ((r + 1 : ℕ) : ZMod 2) * q ^ ((r + 1) * r / 2) * (q ^ (n - r) * qBinom n r q) * a ^ (n - r) := by
              rw [pow_add]; ring
      · have hexp : n * (n - 1) / 2 + n = (n + 1) * n / 2 := by
          have h1 : 2 ∣ n * (n - 1) := by
            rcases Nat.even_or_odd n with ⟨t, rfl⟩ | ⟨t, rfl⟩
            · exact ⟨t * (2 * t - 1), by ring⟩
            · exact ⟨(2 * t + 1) * t, by simp; ring⟩
          have h2 : 2 ∣ (n + 1) * n := by
            rcases Nat.even_or_odd n with ⟨t, rfl⟩ | ⟨t, rfl⟩
            · exact ⟨(2 * t + 1) * t, by ring⟩
            · exact ⟨(t + 1) * (2 * t + 1), by ring⟩
          have h3 : n * (n - 1) + 2 * n = (n + 1) * n := by
            cases n with
            | zero => omega
            | succ n => simp; nlinarith
          omega
        simp only [qBinom_self, Nat.sub_self, pow_zero, mul_one]
        calc C ((n + 1 : ℕ) : ZMod 2) * q ^ (n * (n - 1) / 2) * q ^ n
            = C ((n + 1 : ℕ) : ZMod 2) * (q ^ (n * (n - 1) / 2) * q ^ n) := by ring
          _ = C ((n + 1 : ℕ) : ZMod 2) * q ^ (n * (n - 1) / 2 + n) := by rw [← pow_add]
          _ = C ((n + 1 : ℕ) : ZMod 2) * q ^ ((n + 1) * n / 2) := by rw [hexp]
    rw [hA, hB, sum_range_succ, sum_range_succ']
    simp only [Nat.cast_zero, map_zero, zero_mul, add_zero, qBinom_self, Nat.sub_self, pow_zero,
      mul_one, Nat.add_sub_cancel]
    rw [← add_assoc]
    congr 1
    rw [← sum_add_distrib]
    refine sum_congr rfl (fun r _ => ?_)
    simp only [qBinom, Nat.add_sub_add_right]
    ring

-- Congruence modulo X^M for Polynomial (ZMod 2)
private def ModEqX (M : ℕ) (f g : P2) : Prop :=
  ∀ i < M, f.coeff i = g.coeff i

private lemma modEqX_refl (M : ℕ) (f : P2) : ModEqX M f f := fun _ _ => rfl

private lemma modEqX_symm {M : ℕ} {f g : P2} (h : ModEqX M f g) : ModEqX M g f :=
  fun i hi => (h i hi).symm

private lemma modEqX_trans {M : ℕ} {f g h : P2} (h1 : ModEqX M f g) (h2 : ModEqX M g h) :
    ModEqX M f h := fun i hi => (h1 i hi).trans (h2 i hi)

private lemma modEqX_add {M : ℕ} {f1 f2 g1 g2 : P2}
    (h1 : ModEqX M f1 g1) (h2 : ModEqX M f2 g2) : ModEqX M (f1 + f2) (g1 + g2) := by
  intro i hi
  simp [coeff_add, h1 i hi, h2 i hi]

private lemma modEqX_mul {M : ℕ} {f1 f2 g1 g2 : P2}
    (h1 : ModEqX M f1 g1) (h2 : ModEqX M f2 g2) : ModEqX M (f1 * f2) (g1 * g2) := by
  intro i hi
  rw [coeff_mul, coeff_mul]
  refine sum_congr rfl (fun x hx => ?_)
  have hsum : x.1 + x.2 = i := by simpa [Finset.mem_antidiagonal] using hx
  rw [h1 x.1 (by omega), h2 x.2 (by omega)]

private lemma modEqX_sum {ι : Type*} {s : Finset ι} {M : ℕ} {f g : ι → P2}
    (h : ∀ x ∈ s, ModEqX M (f x) (g x)) : ModEqX M (∑ x ∈ s, f x) (∑ x ∈ s, g x) := by
  intro i hi
  rw [finset_sum_coeff, finset_sum_coeff]
  exact sum_congr rfl (fun x hx => h x hx i hi)

private lemma modEqX_cancel_unit {M : ℕ} {c f g : P2}
    (hc : c.coeff 0 = 1) (h : ModEqX M (c * f) (c * g)) : ModEqX M f g := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    have hcoeff := h i hi
    rw [coeff_mul, coeff_mul] at hcoeff
    have hmem : (0, i) ∈ antidiagonal i := mem_antidiagonal.mpr (zero_add i)
    rw [← add_sum_erase _ _ hmem, ← add_sum_erase _ _ hmem] at hcoeff
    have hrest :
        ∑ x ∈ (antidiagonal i).erase (0, i), c.coeff x.1 * f.coeff x.2 =
        ∑ x ∈ (antidiagonal i).erase (0, i), c.coeff x.1 * g.coeff x.2 := by
      refine sum_congr rfl (fun x hx => ?_)
      have hne : x ≠ (0, i) := (mem_erase.mp hx).1
      have hsum : x.1 + x.2 = i := mem_antidiagonal.mp (mem_erase.mp hx).2
      have hlt : x.2 < i := by
        by_contra hge
        have hx2 : x.2 = i := by omega
        have hx1 : x.1 = 0 := by omega
        exact hne (Prod.ext hx1 hx2)
      rw [ih x.2 hlt (by omega)]
    rw [hrest, hc, one_mul, one_mul] at hcoeff
    exact add_right_cancel hcoeff

private lemma modEqX_X_pow_mul_zero {M d : ℕ} (f : P2) (hd : M ≤ d) :
    ModEqX M (X ^ d * f) 0 := by
  intro i hi
  rw [coeff_zero, coeff_X_pow_mul', if_neg (by omega)]

private lemma qFac_coeff_zero (n s : ℕ) (hs : 1 ≤ s) :
    (qFac n (X ^ s)).coeff 0 = 1 := by
  induction n with
  | zero => simp [qFac_zero]
  | succ n ih =>
    rw [qFac_succ, mul_coeff_zero, ih, coeff_add, coeff_one_zero, ← pow_mul, coeff_X_pow]
    have : s * (n + 1) ≠ 0 := by positivity
    simp [this.symm]

private lemma qFac_ne_zero (n s : ℕ) (hs : 1 ≤ s) : qFac n (X ^ s) ≠ 0 := by
  intro h
  have := qFac_coeff_zero n s hs
  rw [h, coeff_zero] at this
  exact zero_ne_one this

private lemma qBinom_symm_X {n k s : ℕ} (hs : 1 ≤ s) (hk : k ≤ n) :
    qBinom n (n - k) (X ^ s) = qBinom n k (X ^ s) := by
  have h1 := qBinom_mul_qFac n k (X ^ s) hk
  have h2 := qBinom_mul_qFac n (n - k) (X ^ s) (Nat.sub_le n k)
  rw [Nat.sub_sub_self hk] at h2
  have heq : qBinom n (n - k) (X ^ s) * (qFac k (X ^ s) * qFac (n - k) (X ^ s)) =
      qBinom n k (X ^ s) * (qFac k (X ^ s) * qFac (n - k) (X ^ s)) := by
    calc qBinom n (n - k) (X ^ s) * (qFac k (X ^ s) * qFac (n - k) (X ^ s))
        = qBinom n (n - k) (X ^ s) * qFac (n - k) (X ^ s) * qFac k (X ^ s) := by ring
      _ = qFac n (X ^ s) := h2
      _ = qBinom n k (X ^ s) * qFac k (X ^ s) * qFac (n - k) (X ^ s) := h1.symm
      _ = qBinom n k (X ^ s) * (qFac k (X ^ s) * qFac (n - k) (X ^ s)) := by ring
  exact mul_right_cancel₀ (mul_ne_zero (qFac_ne_zero k s hs) (qFac_ne_zero (n - k) s hs)) heq

private lemma qFac_modEq {M s a b : ℕ} (hs : 1 ≤ s) (hab : a ≤ b) (hM : M ≤ s * (a + 1)) :
    ModEqX M (qFac b (X ^ s)) (qFac a (X ^ s)) := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha; exact modEqX_refl M _
  | succ b ih =>
    by_cases h : a = b + 1
    · subst h; exact modEqX_refl M _
    · have hab' : a ≤ b := by omega
      rw [qFac_succ]
      have hfac : ModEqX M (1 + (X ^ s : P2) ^ (b + 1)) 1 := by
        intro i hi
        rw [coeff_add, ← pow_mul, coeff_X_pow]
        have hlt : i < s * (b + 1) := by nlinarith
        rw [if_neg (by omega), add_zero]
      have hmul := modEqX_mul (ih hab') hfac
      simpa [mul_one] using hmul

private lemma qBinom_mul_qFac_modEq {M s n k N : ℕ} (hs : 1 ≤ s) (hk : k ≤ n)
    (h1 : M ≤ s * (k + 1)) (h2 : M ≤ s * (n - k + 1)) (h3 : M ≤ s * (N + 1)) :
    ModEqX M (qBinom n k (X ^ s) * qFac N (X ^ s)) 1 := by
  have hfac := qBinom_mul_qFac n k (X ^ s) hk
  have hN : ModEqX M (qFac (n - k) (X ^ s)) (qFac N (X ^ s)) := by
    rcases le_total (n - k) N with hle | hle
    · exact modEqX_symm (qFac_modEq hs hle h2)
    · exact qFac_modEq hs hle h3
  have hn : ModEqX M (qFac n (X ^ s)) (qFac k (X ^ s)) := qFac_modEq hs hk h1
  exact modEqX_cancel_unit (qFac_coeff_zero k s hs) (by
    have hA : qFac k (X ^ s) * (qBinom n k (X ^ s) * qFac (n - k) (X ^ s)) = qFac n (X ^ s) := by
      calc qFac k (X ^ s) * (qBinom n k (X ^ s) * qFac (n - k) (X ^ s))
          = qBinom n k (X ^ s) * qFac k (X ^ s) * qFac (n - k) (X ^ s) := by ring
        _ = qFac n (X ^ s) := hfac
    have hB : ModEqX M (qFac k (X ^ s) * (qBinom n k (X ^ s) * qFac N (X ^ s))) (qFac n (X ^ s)) := by
      rw [← hA]
      exact modEqX_mul (modEqX_refl M _) (modEqX_mul (modEqX_refl M _) (modEqX_symm hN))
    simpa [mul_one] using modEqX_trans hB hn)

-- Specialization 1: Euler's pentagonal number theorem mod X^M
private lemma euler_pentagonal_cancel (N : ℕ) (hN1 : 1 ≤ N) :
    let S := (9 * N ^ 2 - 5 * N) / 2
    qFac (3 * N) X = ∑ r ∈ range (2 * N + 1),
      (X : P2) ^ (3 * (r * (r - 1) / 2) + (3 * N - 1) * (2 * N - r) - S) *
        (qBinom (2 * N) r (X ^ 3) * qFac N (X ^ 3)) := by
  intro S
  have h2S : 2 * S = 9 * N ^ 2 - 5 * N := by
    have hsub : 5 * N ≤ 9 * N ^ 2 := by nlinarith
    have hdiv : 2 ∣ 9 * N ^ 2 - 5 * N := by
      rcases Nat.even_or_odd N with ⟨t, ht⟩ | ⟨t, ht⟩
      · refine ⟨18 * t ^ 2 - 5 * t, ?_⟩
        have h1 : 5 * t ≤ 18 * t ^ 2 := by nlinarith
        zify [hsub, h1]; rw [ht]; push_cast; ring
      · refine ⟨18 * t ^ 2 + 13 * t + 2, ?_⟩
        zify [hsub]; rw [ht]; push_cast; ring
    exact Nat.mul_div_cancel' hdiv
  have hthm := qBinom_thm (2 * N) (X ^ 3) (X ^ (3 * N - 1)) 1
  simp only [one_mul, one_pow, mul_one] at hthm
  -- Factor LHS of hthm into X^S * prod_{j=1}^N (1 + X^(3j-1))(1 + X^(3j-2))
  have hLHS : ∏ k ∈ range (2 * N), ((X : P2) ^ (3 * N - 1) + ((X : P2) ^ 3) ^ k) =
      (X : P2) ^ S * (∏ j ∈ Icc 1 N, ((1 + (X : P2) ^ (3 * j - 1)) * (1 + (X : P2) ^ (3 * j - 2)))) := by
    have hsplit : range (2 * N) = range N ∪ (Ico N (2 * N)) := by
      ext k; simp only [mem_range, mem_union, mem_Ico]; omega
    rw [hsplit, prod_union (by rw [disjoint_left]; intro k hk1 hk2; rw [mem_range] at hk1; rw [mem_Ico] at hk2; omega)]
    have hP1 : ∏ k ∈ range N, ((X : P2) ^ (3 * N - 1) + ((X : P2) ^ 3) ^ k) =
        (X : P2) ^ (3 * N * (N - 1) / 2) * ∏ j ∈ Icc 1 N, (1 + (X : P2) ^ (3 * j - 1)) := by
      have h1 : ∏ k ∈ range N, ((X : P2) ^ (3 * N - 1) + ((X : P2) ^ 3) ^ k) =
          ∏ j ∈ Icc 1 N, ((X : P2) ^ (3 * (N - j)) * (1 + (X : P2) ^ (3 * j - 1))) := by
        refine Finset.prod_nbij (fun k => N - k) ?_ ?_ ?_ ?_
        · intro k hk; rw [mem_range] at hk; rw [mem_Icc]; omega
        · intro k1 hk1 k2 hk2 heq
          simp only [mem_coe, mem_range] at hk1 hk2; dsimp only at heq; omega
        · intro j hj; simp only [mem_coe, mem_Icc] at hj
          exact ⟨N - j, by simp only [mem_coe, mem_range]; omega, by dsimp only; omega⟩
        · intro k hk
          rw [mem_range] at hk
          rw [mul_add, mul_one, ← pow_add, ← pow_mul]
          have he1 : 3 * (N - (N - k)) = 3 * k := by omega
          have he2 : 3 * (N - (N - k)) + (3 * (N - k) - 1) = 3 * N - 1 := by omega
          rw [he2, he1, add_comm]
      rw [h1, prod_mul_distrib, prod_pow_eq_pow_sum]
      congr 2
      have hsum : ∑ j ∈ Icc 1 N, 3 * (N - j) = 3 * N * (N - 1) / 2 := by
        have hbij : ∑ j ∈ Icc 1 N, (N - j) = ∑ k ∈ range N, k := by
          refine Finset.sum_nbij (fun j => N - j) ?_ ?_ ?_ ?_
          · intro j hj; rw [mem_Icc] at hj; rw [mem_range]; omega
          · intro j1 hj1 j2 hj2 heq; simp only [mem_coe, mem_Icc] at hj1 hj2; dsimp only at heq; omega
          · intro k hk; simp only [mem_coe, mem_range] at hk
            exact ⟨N - k, by simp only [mem_coe, mem_Icc]; omega, by dsimp only; omega⟩
          · intro _ _; rfl
        rw [← mul_sum, hbij, sum_range_id]
        have h2 : 2 ∣ N * (N - 1) := by
          rcases Nat.even_or_odd N with ⟨t, rfl⟩ | ⟨t, rfl⟩
          · exact ⟨t * (2 * t - 1), by ring⟩
          · exact ⟨(2 * t + 1) * t, by simp; ring⟩
        have h3 : 3 * (N * (N - 1) / 2) = 3 * (N * (N - 1)) / 2 := by
          rw [Nat.mul_div_assoc 3 h2]
        rw [h3, mul_assoc]
      exact hsum
    have hP2 : ∏ k ∈ Ico N (2 * N), ((X : P2) ^ (3 * N - 1) + ((X : P2) ^ 3) ^ k) =
        (X : P2) ^ (N * (3 * N - 1)) * ∏ j ∈ Icc 1 N, (1 + (X : P2) ^ (3 * j - 2)) := by
      have h1 : ∏ k ∈ Ico N (2 * N), ((X : P2) ^ (3 * N - 1) + ((X : P2) ^ 3) ^ k) =
          ∏ j ∈ Icc 1 N, ((X : P2) ^ (3 * N - 1) * (1 + (X : P2) ^ (3 * j - 2))) := by
        refine Finset.prod_nbij (fun k => k - N + 1) ?_ ?_ ?_ ?_
        · intro k hk; rw [mem_Ico] at hk; rw [mem_Icc]; omega
        · intro k1 hk1 k2 hk2 heq; simp only [mem_coe, mem_Ico] at hk1 hk2; dsimp only at heq; omega
        · intro j hj; simp only [mem_coe, mem_Icc] at hj
          exact ⟨N + j - 1, by simp only [mem_coe, mem_Ico]; omega, by dsimp only; omega⟩
        · intro k hk
          rw [mem_Ico] at hk
          rw [mul_add, mul_one, ← pow_add, ← pow_mul]
          congr 2
          omega
      rw [h1, prod_mul_distrib, prod_const, Nat.card_Icc, Nat.add_sub_cancel, ← pow_mul,
        show (3 * N - 1) * N = N * (3 * N - 1) by ring]
    rw [hP1, hP2, prod_mul_distrib]
    have hS : 3 * N * (N - 1) / 2 + N * (3 * N - 1) = S := by
      have h2 : 2 ∣ 3 * N * (N - 1) := by
        rcases Nat.even_or_odd N with ⟨t, rfl⟩ | ⟨t, rfl⟩
        · exact ⟨3 * t * (2 * t - 1), by ring⟩
        · exact ⟨3 * (2 * t + 1) * t, by simp; ring⟩
      have h3 : 3 * N * (N - 1) + 2 * (N * (3 * N - 1)) = 9 * N ^ 2 - 5 * N := by
        have hN1 : 1 ≤ N := by omega
        zify [hN1, show 1 ≤ 3 * N by omega, show 5 * N ≤ 9 * N ^ 2 by nlinarith]
        ring
      omega
    calc (X : P2) ^ (3 * N * (N - 1) / 2) * (∏ j ∈ Icc 1 N, (1 + (X : P2) ^ (3 * j - 1))) *
          ((X : P2) ^ (N * (3 * N - 1)) * (∏ j ∈ Icc 1 N, (1 + (X : P2) ^ (3 * j - 2))))
        = ((X : P2) ^ (3 * N * (N - 1) / 2) * (X : P2) ^ (N * (3 * N - 1))) *
          ((∏ j ∈ Icc 1 N, (1 + (X : P2) ^ (3 * j - 1))) *
           (∏ j ∈ Icc 1 N, (1 + (X : P2) ^ (3 * j - 2)))) := by ring
      _ = (X : P2) ^ S * _ := by rw [← pow_add, hS]
  have hprod3N : (∏ j ∈ Icc 1 N, ((1 + (X : P2) ^ (3 * j - 1)) * (1 + (X : P2) ^ (3 * j - 2)))) *
      qFac N (X ^ 3) = qFac (3 * N) X := by
    unfold qFac
    rw [← prod_mul_distrib]
    have h3 : ∀ n : ℕ, ∏ j ∈ Icc 1 n,
        ((1 + (X : P2) ^ (3 * j - 1)) * (1 + (X : P2) ^ (3 * j - 2)) * (1 + ((X : P2) ^ 3) ^ j)) =
        ∏ m ∈ Icc 1 (3 * n), (1 + (X : P2) ^ m) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have hI1 : Icc 1 (n + 1) = insert (n + 1) (Icc 1 n) := by
          ext x; simp only [mem_Icc, mem_insert]; omega
        rw [hI1, prod_insert (by simp), ih]
        have hI2 : Icc 1 (3 * (n + 1)) =
            insert (3 * n + 3) (insert (3 * n + 2) (insert (3 * n + 1) (Icc 1 (3 * n)))) := by
          ext x; simp only [mem_Icc, mem_insert]; omega
        rw [hI2, prod_insert (by simp), prod_insert (by simp),
          prod_insert (by simp)]
        rw [← pow_mul, show 3 * (n + 1) - 1 = 3 * n + 2 by omega,
          show 3 * (n + 1) - 2 = 3 * n + 1 by omega,
          show 3 * (n + 1) = 3 * n + 3 by omega]
        ring
    exact h3 N
  -- Multiply hthm by qFac N (X^3) and cancel X^S
  have hmul : (X : P2) ^ S * qFac (3 * N) X =
      (X : P2) ^ S * ∑ r ∈ range (2 * N + 1),
        (X : P2) ^ (3 * (r * (r - 1) / 2) + (3 * N - 1) * (2 * N - r) - S) *
          (qBinom (2 * N) r (X ^ 3) * qFac N (X ^ 3)) := by
    have hL : (X : P2) ^ S * qFac (3 * N) X =
        (∏ k ∈ range (2 * N), ((X : P2) ^ (3 * N - 1) + ((X : P2) ^ 3) ^ k)) * qFac N (X ^ 3) := by
      rw [hLHS, mul_assoc, hprod3N]
    rw [hL, hthm, sum_mul, mul_sum]
    refine sum_congr rfl (fun r hr => ?_)
    have hrle : r ≤ 2 * N := by have := mem_range.mp hr; omega
    have hge : S ≤ 3 * (r * (r - 1) / 2) + (3 * N - 1) * (2 * N - r) := by
      have h2r : 2 ∣ r * (r - 1) := by
        rcases Nat.even_or_odd r with ⟨t, rfl⟩ | ⟨t, rfl⟩
        · exact ⟨t * (2 * t - 1), by ring⟩
        · exact ⟨(2 * t + 1) * t, by simp; ring⟩
      have h2eq : 2 * (3 * (r * (r - 1) / 2) + (3 * N - 1) * (2 * N - r)) =
          3 * (r * (r - 1)) + 2 * ((3 * N - 1) * (2 * N - r)) := by
        have := Nat.mul_div_cancel' h2r; omega
      have hge2 : 2 * S ≤ 2 * (3 * (r * (r - 1) / 2) + (3 * N - 1) * (2 * N - r)) := by
        rw [h2S, h2eq]
        have hN1 : 1 ≤ N := by omega
        have hsub : 5 * N ≤ 9 * N ^ 2 := by nlinarith
        zify [hN1, hsub, hrle, show 1 ≤ 3 * N by omega]
        have hk : (r : ℤ) = N + ((r : ℤ) - N) := by ring
        have hsq : 0 ≤ 3 * ((r : ℤ) - N) ^ 2 - ((r : ℤ) - N) := by
          have h1 : (r : ℤ) - N ≤ 0 ∨ 1 ≤ (r : ℤ) - N := by omega
          rcases h1 with h1 | h1 <;> nlinarith
        cases r with
        | zero => simp; nlinarith
        | succ r =>
          simp only [Nat.add_sub_cancel]
          push_cast at hsq ⊢
          nlinarith
      omega
    rw [← pow_mul, ← pow_mul]
    calc (X : P2) ^ (3 * (r * (r - 1) / 2)) * qBinom (2 * N) r (X ^ 3) *
          (X : P2) ^ ((3 * N - 1) * (2 * N - r)) * qFac N (X ^ 3)
        = ((X : P2) ^ (3 * (r * (r - 1) / 2)) * (X : P2) ^ ((3 * N - 1) * (2 * N - r))) *
          (qBinom (2 * N) r (X ^ 3) * qFac N (X ^ 3)) := by ring
      _ = (X : P2) ^ (3 * (r * (r - 1) / 2) + (3 * N - 1) * (2 * N - r)) *
          (qBinom (2 * N) r (X ^ 3) * qFac N (X ^ 3)) := by rw [← pow_add]
      _ = (X : P2) ^ (S + (3 * (r * (r - 1) / 2) + (3 * N - 1) * (2 * N - r) - S)) *
          (qBinom (2 * N) r (X ^ 3) * qFac N (X ^ 3)) := by
            rw [Nat.add_sub_of_le hge]
      _ = (X : P2) ^ S *
          ((X : P2) ^ (3 * (r * (r - 1) / 2) + (3 * N - 1) * (2 * N - r) - S) *
            (qBinom (2 * N) r (X ^ 3) * qFac N (X ^ 3))) := by rw [pow_add]; ring
  exact mul_left_cancel₀ (pow_ne_zero S X_ne_zero) hmul

private lemma euler_pentagonal_exp (N r : ℕ) (hN1 : 1 ≤ N) (hr : r ≤ 2 * N) :
    3 * (r * (r - 1) / 2) + (3 * N - 1) * (2 * N - r) - (9 * N ^ 2 - 5 * N) / 2 =
      (((r : ℤ) - N) * (3 * ((r : ℤ) - N) - 1) / 2).toNat := by
  let S := (9 * N ^ 2 - 5 * N) / 2
  have hsub : 5 * N ≤ 9 * N ^ 2 := by nlinarith
  have h2S : 2 * S = 9 * N ^ 2 - 5 * N := by
    have hdiv : 2 ∣ 9 * N ^ 2 - 5 * N := by
      rcases Nat.even_or_odd N with ⟨t, ht⟩ | ⟨t, ht⟩
      · refine ⟨18 * t ^ 2 - 5 * t, ?_⟩
        have h1 : 5 * t ≤ 18 * t ^ 2 := by nlinarith
        zify [hsub, h1]; rw [ht]; push_cast; ring
      · refine ⟨18 * t ^ 2 + 13 * t + 2, ?_⟩
        zify [hsub]; rw [ht]; push_cast; ring
    exact Nat.mul_div_cancel' hdiv
  have h2r : 2 ∣ r * (r - 1) := by
    rcases Nat.even_or_odd r with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · exact ⟨t * (2 * t - 1), by ring⟩
    · exact ⟨(2 * t + 1) * t, by simp; ring⟩
  let k : ℤ := (r : ℤ) - N
  have hk_nonneg : 0 ≤ k * (3 * k - 1) := by
    have : k ≤ 0 ∨ 1 ≤ k := by omega
    rcases this with h | h <;> nlinarith
  have h2eq : 2 * (3 * (r * (r - 1) / 2) + (3 * N - 1) * (2 * N - r)) =
      3 * (r * (r - 1)) + 2 * ((3 * N - 1) * (2 * N - r)) := by
    have := Nat.mul_div_cancel' h2r; omega
  have h2sZ : (2 : ℤ) * (S : ℤ) = 9 * (N : ℤ) ^ 2 - 5 * (N : ℤ) := by
    have h := h2S
    zify [hsub] at h
    exact h
  have h2eZ : (2 : ℤ) * ((3 * (r * (r - 1) / 2) + (3 * N - 1) * (2 * N - r) : ℕ) : ℤ) =
      3 * ((r * (r - 1) : ℕ) : ℤ) + 2 * (((3 * N - 1) * (2 * N - r) : ℕ) : ℤ) := by
    exact_mod_cast h2eq
  have h1 : (2 : ℤ) * ((3 * (r * (r - 1) / 2) + (3 * N - 1) * (2 * N - r) : ℕ) : ℤ) -
      (2 : ℤ) * (S : ℤ) = k * (3 * k - 1) := by
    rw [h2eZ, h2sZ]
    zify [hr, show 1 ≤ 3 * N by omega]
    cases r with
    | zero => dsimp [k]; ring
    | succ r => simp only [Nat.add_sub_cancel]; dsimp [k]; push_cast; ring
  have hge : S ≤ 3 * (r * (r - 1) / 2) + (3 * N - 1) * (2 * N - r) := by
    have hgeZ : (S : ℤ) ≤ ((3 * (r * (r - 1) / 2) + (3 * N - 1) * (2 * N - r) : ℕ) : ℤ) := by
      linarith
    exact Int.ofNat_le.mp hgeZ
  have h2lhs : (2 : ℤ) * ((3 * (r * (r - 1) / 2) + (3 * N - 1) * (2 * N - r) - S : ℕ) : ℤ) =
      k * (3 * k - 1) := by
    rw [Nat.cast_sub hge]
    linarith
  have hdivZ : k * (3 * k - 1) / 2 =
      ((3 * (r * (r - 1) / 2) + (3 * N - 1) * (2 * N - r) - S : ℕ) : ℤ) := by
    rw [← h2lhs, Int.mul_ediv_cancel_left _ (by norm_num)]
  rw [hdivZ, Int.toNat_natCast]

private lemma euler_pentagonal_modEq (M N : ℕ) (hN : N = 2 * M + 2) :
    ModEqX M (qFac N X)
      (∑ k ∈ Icc (-(M : ℤ)) M, (X : P2) ^ (k * (3 * k - 1) / 2).toNat) := by
  let S := (9 * N ^ 2 - 5 * N) / 2
  have hcancel : qFac (3 * N) X = ∑ r ∈ range (2 * N + 1),
      (X : P2) ^ (3 * (r * (r - 1) / 2) + (3 * N - 1) * (2 * N - r) - S) *
        (qBinom (2 * N) r (X ^ 3) * qFac N (X ^ 3)) :=
    euler_pentagonal_cancel N (by omega)
  have hexp_eq : ∀ r ≤ 2 * N,
      3 * (r * (r - 1) / 2) + (3 * N - 1) * (2 * N - r) - S =
        (((r : ℤ) - N) * (3 * ((r : ℤ) - N) - 1) / 2).toNat :=
    fun r hr => euler_pentagonal_exp N r (by omega) hr
  -- Reduce hcancel modulo X^M: split range (2*N+1) into Icc (N - M) (N + M) and outside
  have hmid_sub : Icc (N - M) (N + M) ⊆ range (2 * N + 1) := by
    intro r hr; rw [mem_Icc] at hr; rw [mem_range]; omega
  have hsplit_sum :
      ∑ r ∈ range (2 * N + 1),
        (X : P2) ^ (3 * (r * (r - 1) / 2) + (3 * N - 1) * (2 * N - r) - S) *
          (qBinom (2 * N) r (X ^ 3) * qFac N (X ^ 3)) =
      (∑ r ∈ Icc (N - M) (N + M),
        (X : P2) ^ (3 * (r * (r - 1) / 2) + (3 * N - 1) * (2 * N - r) - S) *
          (qBinom (2 * N) r (X ^ 3) * qFac N (X ^ 3))) +
      (∑ r ∈ (range (2 * N + 1)) \ Icc (N - M) (N + M),
        (X : P2) ^ (3 * (r * (r - 1) / 2) + (3 * N - 1) * (2 * N - r) - S) *
          (qBinom (2 * N) r (X ^ 3) * qFac N (X ^ 3))) := by
    rw [← sum_sdiff hmid_sub, add_comm]
  have hout : ModEqX M
      (∑ r ∈ (range (2 * N + 1)) \ Icc (N - M) (N + M),
        (X : P2) ^ (3 * (r * (r - 1) / 2) + (3 * N - 1) * (2 * N - r) - S) *
          (qBinom (2 * N) r (X ^ 3) * qFac N (X ^ 3))) 0 := by
    rw [show (0 : P2) = ∑ _r ∈ (range (2 * N + 1)) \ Icc (N - M) (N + M), (0 : P2) by rw [sum_const_zero]]
    refine modEqX_sum (fun r hr => ?_)
    rw [mem_sdiff, mem_range, mem_Icc] at hr
    have hrle : r ≤ 2 * N := by omega
    rw [hexp_eq r hrle]
    refine modEqX_X_pow_mul_zero _ ?_
    let k : ℤ := (r : ℤ) - N
    have hk_big : M + 1 ≤ k ∨ k ≤ -(M + 1 : ℤ) := by dsimp [k]; omega
    have hgeM : 2 * (M : ℤ) ≤ k * (3 * k - 1) := by
      rcases hk_big with h | h <;> nlinarith
    have hdiv : (M : ℤ) ≤ k * (3 * k - 1) / 2 := Int.le_ediv_of_mul_le (by norm_num) (by linarith)
    exact Int.ofNat_le.mp (hdiv.trans (Int.self_le_toNat _))
  have hin : ModEqX M
      (∑ r ∈ Icc (N - M) (N + M),
        (X : P2) ^ (3 * (r * (r - 1) / 2) + (3 * N - 1) * (2 * N - r) - S) *
          (qBinom (2 * N) r (X ^ 3) * qFac N (X ^ 3)))
      (∑ r ∈ Icc (N - M) (N + M),
        (X : P2) ^ ((((r : ℤ) - N) * (3 * ((r : ℤ) - N) - 1) / 2).toNat)) := by
    refine modEqX_sum (fun r hr => ?_)
    rw [mem_Icc] at hr
    rw [hexp_eq r (by omega)]
    have hqb := qBinom_mul_qFac_modEq (M := M) (s := 3) (n := 2 * N) (k := r) (N := N)
      (by omega) (by omega) (by omega) (by omega) (by omega)
    simpa [mul_one] using modEqX_mul (modEqX_refl M _) hqb
  have hbij :
      ∑ r ∈ Icc (N - M) (N + M),
        (X : P2) ^ ((((r : ℤ) - N) * (3 * ((r : ℤ) - N) - 1) / 2).toNat) =
      ∑ k ∈ Icc (-(M : ℤ)) M, (X : P2) ^ (k * (3 * k - 1) / 2).toNat := by
    refine Finset.sum_nbij (fun r => (r : ℤ) - N) ?_ ?_ ?_ ?_
    · intro r hr; rw [mem_Icc] at hr; rw [mem_Icc]; omega
    · intro r1 hr1 r2 hr2 heq; dsimp only at heq; omega
    · intro k hk; simp only [mem_coe, mem_Icc] at hk
      exact ⟨(k + N).toNat, by simp only [mem_coe, mem_Icc]; omega, by dsimp only; omega⟩
    · intro _ _; rfl
  have h3N : ModEqX M (qFac (3 * N) X) (qFac N X) := by
    have h := qFac_modEq (M := M) (s := 1) (a := N) (b := 3 * N) (by omega) (by omega) (by omega)
    simpa only [pow_one] using h
  have hmain : ModEqX M (qFac (3 * N) X)
      (∑ k ∈ Icc (-(M : ℤ)) M, (X : P2) ^ (k * (3 * k - 1) / 2).toNat) := by
    rw [hcancel, hsplit_sum, ← hbij]
    simpa [add_zero] using modEqX_add hin hout
  exact modEqX_trans (modEqX_symm h3N) hmain

-- Specialization 2: Jacobi's cube identity mod X^M
private lemma jacobi_cube_modEq (M N : ℕ) (hN : N = 2 * M + 2) :
    ModEqX M ((qFac N X) ^ 3)
      (∑ j ∈ range (M + 1), (X : P2) ^ (j * (j + 1) / 2)) := by
  let S := N + N * (N - 1) / 2 + N ^ 2
  have h2S : 2 * S = 3 * N ^ 2 + N := by
    have h2 : 2 ∣ N * (N - 1) := by
      rcases Nat.even_or_odd N with ⟨t, ht⟩ | ⟨t, ht⟩
      · exact ⟨t * (2 * t - 1), by rw [ht]; ring⟩
      · exact ⟨(2 * t + 1) * t, by rw [ht]; simp; ring⟩
    have hmul := Nat.mul_div_cancel' h2
    have hN1 : 1 ≤ N := by omega
    have hsq : N * (N - 1) + N = N ^ 2 := by zify [hN1]; ring
    dsimp [S]
    omega
  have hderiv := qBinom_deriv (2 * N + 1) X (X ^ N)
  -- LHS of hderiv collapses to the single term j = N because X^N + X^N = 0
  have hLHS : ∑ j ∈ range (2 * N + 1),
      (X : P2) ^ j * (∏ k ∈ (range (2 * N + 1)).erase j, ((X : P2) ^ N + (X : P2) ^ k)) =
      (X : P2) ^ S * (qFac N X) ^ 2 := by
    have hNmem : N ∈ range (2 * N + 1) := mem_range.mpr (by omega)
    rw [← add_sum_erase _ _ hNmem]
    have hzero : ∑ j ∈ (range (2 * N + 1)).erase N,
        (X : P2) ^ j * (∏ k ∈ (range (2 * N + 1)).erase j, ((X : P2) ^ N + (X : P2) ^ k)) = 0 := by
      refine sum_eq_zero (fun j hj => ?_)
      have hne : j ≠ N := (mem_erase.mp hj).1
      have hN_in : N ∈ (range (2 * N + 1)).erase j := mem_erase.mpr ⟨hne.symm, hNmem⟩
      rw [prod_eq_zero hN_in (p2_add_self _), mul_zero]
    rw [hzero, add_zero]
    have her : (range (2 * N + 1)).erase N = range N ∪ Ico (N + 1) (2 * N + 1) := by
      ext k; simp only [mem_erase, mem_range, mem_union, mem_Ico]; omega
    rw [her, prod_union (by rw [disjoint_left]; intro k hk1 hk2; rw [mem_range] at hk1; rw [mem_Ico] at hk2; omega)]
    have hP1 : ∏ k ∈ range N, ((X : P2) ^ N + (X : P2) ^ k) =
        (X : P2) ^ (N * (N - 1) / 2) * qFac N X := by
      unfold qFac
      have h1 : ∏ k ∈ range N, ((X : P2) ^ N + (X : P2) ^ k) =
          ∏ j ∈ Icc 1 N, ((X : P2) ^ (N - j) * (1 + (X : P2) ^ j)) := by
        refine Finset.prod_nbij (fun k => N - k) ?_ ?_ ?_ ?_
        · intro k hk; rw [mem_range] at hk; rw [mem_Icc]; omega
        · intro k1 hk1 k2 hk2 heq; simp only [mem_coe, mem_range] at hk1 hk2; dsimp only at heq; omega
        · intro j hj; simp only [mem_coe, mem_Icc] at hj
          exact ⟨N - j, by simp only [mem_coe, mem_range]; omega, by dsimp only; omega⟩
        · intro k hk
          rw [mem_range] at hk
          rw [mul_add, mul_one, ← pow_add, show N - (N - k) = k by omega,
            show k + (N - k) = N by omega, add_comm]
      rw [h1, prod_mul_distrib, prod_pow_eq_pow_sum]
      congr 2
      have hbij : ∑ j ∈ Icc 1 N, (N - j) = ∑ k ∈ range N, k := by
        refine Finset.sum_nbij (fun j => N - j) ?_ ?_ ?_ ?_
        · intro j hj; rw [mem_Icc] at hj; rw [mem_range]; omega
        · intro j1 hj1 j2 hj2 heq; simp only [mem_coe, mem_Icc] at hj1 hj2; dsimp only at heq; omega
        · intro k hk; simp only [mem_coe, mem_range] at hk
          exact ⟨N - k, by simp only [mem_coe, mem_Icc]; omega, by dsimp only; omega⟩
        · intro _ _; rfl
      rw [hbij, sum_range_id]
    have hP2 : ∏ k ∈ Ico (N + 1) (2 * N + 1), ((X : P2) ^ N + (X : P2) ^ k) =
        (X : P2) ^ (N ^ 2) * qFac N X := by
      unfold qFac
      have h1 : ∏ k ∈ Ico (N + 1) (2 * N + 1), ((X : P2) ^ N + (X : P2) ^ k) =
          ∏ j ∈ Icc 1 N, ((X : P2) ^ N * (1 + (X : P2) ^ j)) := by
        refine Finset.prod_nbij (fun k => k - N) ?_ ?_ ?_ ?_
        · intro k hk; rw [mem_Ico] at hk; rw [mem_Icc]; omega
        · intro k1 hk1 k2 hk2 heq; simp only [mem_coe, mem_Ico] at hk1 hk2; dsimp only at heq; omega
        · intro j hj; simp only [mem_coe, mem_Icc] at hj
          exact ⟨N + j, by simp only [mem_coe, mem_Ico]; omega, by dsimp only; omega⟩
        · intro k hk
          rw [mem_Ico] at hk
          rw [mul_add, mul_one, ← pow_add, show N + (k - N) = k by omega]
      rw [h1, prod_mul_distrib, prod_const, Nat.card_Icc, Nat.add_sub_cancel, ← pow_mul, ← sq]
    rw [hP1, hP2]
    calc (X : P2) ^ N * ((X : P2) ^ (N * (N - 1) / 2) * qFac N X * ((X : P2) ^ (N ^ 2) * qFac N X))
        = ((X : P2) ^ N * (X : P2) ^ (N * (N - 1) / 2) * (X : P2) ^ (N ^ 2)) * (qFac N X) ^ 2 := by ring
      _ = (X : P2) ^ S * (qFac N X) ^ 2 := by rw [← pow_add, ← pow_add]
  -- Pair r = N - j and r = N + 1 + j on RHS of hderiv
  have hRHS :
      ∑ r ∈ range (2 * N + 2),
        C (r : ZMod 2) * (X : P2) ^ (r * (r - 1) / 2) * qBinom (2 * N + 1) r X *
          ((X : P2) ^ N) ^ (2 * N + 1 - r) =
      (X : P2) ^ S * ∑ j ∈ range (N + 1),
        (X : P2) ^ (j * (j + 1) / 2) * qBinom (2 * N + 1) (N - j) X := by
    have hsplit : range (2 * N + 2) = range (N + 1) ∪ Ico (N + 1) (2 * N + 2) := by
      ext r; simp only [mem_range, mem_union, mem_Ico]; omega
    rw [hsplit, sum_union (by rw [disjoint_left]; intro r hr1 hr2; rw [mem_range] at hr1; rw [mem_Ico] at hr2; omega)]
    have h1 : ∑ r ∈ range (N + 1),
        C (r : ZMod 2) * (X : P2) ^ (r * (r - 1) / 2) * qBinom (2 * N + 1) r X *
          ((X : P2) ^ N) ^ (2 * N + 1 - r) =
        ∑ j ∈ range (N + 1),
          C ((N - j : ℕ) : ZMod 2) * (X : P2) ^ (S + j * (j + 1) / 2) *
            qBinom (2 * N + 1) (N - j) X := by
      refine Finset.sum_nbij (fun r => N - r) ?_ ?_ ?_ ?_
      · intro r hr; rw [mem_range] at hr; rw [mem_range]; omega
      · intro r1 hr1 r2 hr2 heq; simp only [mem_coe, mem_range] at hr1 hr2; dsimp only at heq; omega
      · intro j hj; simp only [mem_coe, mem_range] at hj
        exact ⟨N - j, by simp only [mem_coe, mem_range]; omega, by dsimp only; omega⟩
      · intro r hr
        rw [mem_range] at hr
        have hrr : N - (N - r) = r := by omega
        rw [hrr, ← pow_mul]
        have hexp : r * (r - 1) / 2 + N * (2 * N + 1 - r) = S + (N - r) * (N - r + 1) / 2 := by
          have h2a : 2 ∣ r * (r - 1) := by
            rcases Nat.even_or_odd r with ⟨t, rfl⟩ | ⟨t, rfl⟩
            · exact ⟨t * (2 * t - 1), by ring⟩
            · exact ⟨(2 * t + 1) * t, by simp; ring⟩
          have h2b : 2 ∣ (N - r) * (N - r + 1) := by
            rcases Nat.even_or_odd (N - r) with ⟨t, ht⟩ | ⟨t, ht⟩
            · exact ⟨t * (2 * t + 1), by rw [ht]; ring⟩
            · exact ⟨(2 * t + 1) * (t + 1), by rw [ht]; ring⟩
          have ha := Nat.mul_div_cancel' h2a
          have hb := Nat.mul_div_cancel' h2b
          have h2eq : 2 * (r * (r - 1) / 2 + N * (2 * N + 1 - r)) =
              2 * (S + (N - r) * (N - r + 1) / 2) := by
            have hle : r ≤ N := by omega
            have hle2 : r ≤ 2 * N + 1 := by omega
            zify [hle, hle2] at ha hb h2S ⊢
            cases r with
            | zero => simp at ha hb ⊢; nlinarith
            | succ r =>
              simp only [Nat.add_sub_cancel] at ha ⊢
              push_cast at ha hb h2S ⊢
              nlinarith
          omega
        calc C (r : ZMod 2) * (X : P2) ^ (r * (r - 1) / 2) * qBinom (2 * N + 1) r X *
              (X : P2) ^ (N * (2 * N + 1 - r))
            = C (r : ZMod 2) * ((X : P2) ^ (r * (r - 1) / 2) * (X : P2) ^ (N * (2 * N + 1 - r))) *
              qBinom (2 * N + 1) r X := by ring
          _ = C (r : ZMod 2) * (X : P2) ^ (r * (r - 1) / 2 + N * (2 * N + 1 - r)) *
              qBinom (2 * N + 1) r X := by rw [← pow_add]
          _ = C (r : ZMod 2) * (X : P2) ^ (S + (N - r) * (N - r + 1) / 2) *
              qBinom (2 * N + 1) r X := by rw [hexp]
    have h2 : ∑ r ∈ Ico (N + 1) (2 * N + 2),
        C (r : ZMod 2) * (X : P2) ^ (r * (r - 1) / 2) * qBinom (2 * N + 1) r X *
          ((X : P2) ^ N) ^ (2 * N + 1 - r) =
        ∑ j ∈ range (N + 1),
          C ((N + 1 + j : ℕ) : ZMod 2) * (X : P2) ^ (S + j * (j + 1) / 2) *
            qBinom (2 * N + 1) (N - j) X := by
      refine Finset.sum_nbij (fun r => r - (N + 1)) ?_ ?_ ?_ ?_
      · intro r hr; rw [mem_Ico] at hr; rw [mem_range]; omega
      · intro r1 hr1 r2 hr2 heq; simp only [mem_coe, mem_Ico] at hr1 hr2; dsimp only at heq; omega
      · intro j hj; simp only [mem_coe, mem_range] at hj
        exact ⟨N + 1 + j, by simp only [mem_coe, mem_Ico]; omega, by dsimp only; omega⟩
      · intro r hr
        rw [mem_Ico] at hr
        have hr_eq : N + 1 + (r - (N + 1)) = r := by omega
        have hsym : qBinom (2 * N + 1) r X = qBinom (2 * N + 1) (N - (r - (N + 1))) X := by
          have h := qBinom_symm_X (n := 2 * N + 1) (k := r) (s := 1) (by omega) (by omega)
          simp only [pow_one] at h
          rw [← h]
          congr 1; omega
        rw [hr_eq, hsym, ← pow_mul]
        have hexp : r * (r - 1) / 2 + N * (2 * N + 1 - r) =
            S + (r - (N + 1)) * (r - (N + 1) + 1) / 2 := by
          have h2a : 2 ∣ r * (r - 1) := by
            rcases Nat.even_or_odd r with ⟨t, rfl⟩ | ⟨t, rfl⟩
            · exact ⟨t * (2 * t - 1), by ring⟩
            · exact ⟨(2 * t + 1) * t, by simp; ring⟩
          have h2b : 2 ∣ (r - (N + 1)) * (r - (N + 1) + 1) := by
            rcases Nat.even_or_odd (r - (N + 1)) with ⟨t, ht⟩ | ⟨t, ht⟩
            · exact ⟨t * (2 * t + 1), by rw [ht]; ring⟩
            · exact ⟨(2 * t + 1) * (t + 1), by rw [ht]; ring⟩
          have ha := Nat.mul_div_cancel' h2a
          have hb := Nat.mul_div_cancel' h2b
          have h2eq : 2 * (r * (r - 1) / 2 + N * (2 * N + 1 - r)) =
              2 * (S + (r - (N + 1)) * (r - (N + 1) + 1) / 2) := by
            have hge1 : N + 1 ≤ r := by omega
            have hle2 : r ≤ 2 * N + 1 := by omega
            zify [hge1, hle2, show 1 ≤ r by omega] at ha hb h2S ⊢
            nlinarith
          omega
        calc C (r : ZMod 2) * (X : P2) ^ (r * (r - 1) / 2) *
              qBinom (2 * N + 1) (N - (r - (N + 1))) X * (X : P2) ^ (N * (2 * N + 1 - r))
            = C (r : ZMod 2) * ((X : P2) ^ (r * (r - 1) / 2) * (X : P2) ^ (N * (2 * N + 1 - r))) *
              qBinom (2 * N + 1) (N - (r - (N + 1))) X := by ring
          _ = C (r : ZMod 2) * (X : P2) ^ (r * (r - 1) / 2 + N * (2 * N + 1 - r)) *
              qBinom (2 * N + 1) (N - (r - (N + 1))) X := by rw [← pow_add]
          _ = C (r : ZMod 2) * (X : P2) ^ (S + (r - (N + 1)) * (r - (N + 1) + 1) / 2) *
              qBinom (2 * N + 1) (N - (r - (N + 1))) X := by rw [hexp]
    rw [h1, h2, ← sum_add_distrib, mul_sum]
    refine sum_congr rfl (fun j hj => ?_)
    have hjN : j ≤ N := by have := mem_range.mp hj; omega
    have hcoeff1 : ((N - j : ℕ) : ZMod 2) + ((N + 1 + j : ℕ) : ZMod 2) = 1 := by
      rw [← Nat.cast_add, show (N - j) + (N + 1 + j) = 2 * N + 1 by omega]
      push_cast
      rw [show (2 : ZMod 2) = 0 from rfl, zero_mul, zero_add]
    calc C ((N - j : ℕ) : ZMod 2) * (X : P2) ^ (S + j * (j + 1) / 2) * qBinom (2 * N + 1) (N - j) X +
          C ((N + 1 + j : ℕ) : ZMod 2) * (X : P2) ^ (S + j * (j + 1) / 2) * qBinom (2 * N + 1) (N - j) X
        = C (((N - j : ℕ) : ZMod 2) + ((N + 1 + j : ℕ) : ZMod 2)) *
            (X : P2) ^ (S + j * (j + 1) / 2) * qBinom (2 * N + 1) (N - j) X := by
            rw [map_add]; ring
      _ = (X : P2) ^ S * ((X : P2) ^ (j * (j + 1) / 2) * qBinom (2 * N + 1) (N - j) X) := by
            rw [hcoeff1, map_one, one_mul, pow_add]; ring
  rw [hLHS, hRHS] at hderiv
  have hcancel : (qFac N X) ^ 2 =
      ∑ j ∈ range (N + 1), (X : P2) ^ (j * (j + 1) / 2) * qBinom (2 * N + 1) (N - j) X :=
    mul_left_cancel₀ (pow_ne_zero S X_ne_zero) hderiv
  have hcube : (qFac N X) ^ 3 =
      ∑ j ∈ range (N + 1),
        (X : P2) ^ (j * (j + 1) / 2) * (qBinom (2 * N + 1) (N - j) X * qFac N X) := by
    rw [pow_succ, hcancel, sum_mul]
    refine sum_congr rfl (fun j _ => by ring)
  rw [hcube]
  have hsub : range (M + 1) ⊆ range (N + 1) := by
    intro j hj; rw [mem_range] at hj ⊢; omega
  rw [← sum_sdiff hsub, add_comm]
  have hin : ModEqX M
      (∑ j ∈ range (M + 1),
        (X : P2) ^ (j * (j + 1) / 2) * (qBinom (2 * N + 1) (N - j) X * qFac N X))
      (∑ j ∈ range (M + 1), (X : P2) ^ (j * (j + 1) / 2)) := by
    refine modEqX_sum (fun j hj => ?_)
    have hjM : j ≤ M := by have := mem_range.mp hj; omega
    have hqb := qBinom_mul_qFac_modEq (M := M) (s := 1) (n := 2 * N + 1) (k := N - j) (N := N)
      (by omega) (by omega) (by omega) (by omega) (by omega)
    simp only [pow_one] at hqb
    simpa [mul_one] using modEqX_mul (modEqX_refl M _) hqb
  have hout : ModEqX M
      (∑ j ∈ (range (N + 1)) \ range (M + 1),
        (X : P2) ^ (j * (j + 1) / 2) * (qBinom (2 * N + 1) (N - j) X * qFac N X)) 0 := by
    rw [show (0 : P2) = ∑ _j ∈ (range (N + 1)) \ range (M + 1), (0 : P2) by simp]
    refine modEqX_sum (fun j hj => ?_)
    rw [mem_sdiff, mem_range, mem_range] at hj
    refine modEqX_X_pow_mul_zero _ ?_
    have hjM : M + 1 ≤ j := by omega
    have h2 : 2 * M ≤ j * (j + 1) := by nlinarith
    omega
  simpa [add_zero] using modEqX_add hin hout

private lemma pent_poly_coeff (M m : ℕ) (hm : m < M) :
    (∑ k ∈ Icc (-(M : ℤ)) M, (X : P2) ^ (k * (3 * k - 1) / 2).toNat).coeff m =
      if ∃ k : ℤ, 2 * (m : ℤ) = k * (3 * k - 1) then 1 else 0 := by
  rw [finset_sum_coeff]
  have hterm : ∀ k ∈ Icc (-(M : ℤ)) M,
      ((X : P2) ^ (k * (3 * k - 1) / 2).toNat).coeff m =
        if 2 * (m : ℤ) = k * (3 * k - 1) then 1 else 0 := by
    intro k _
    rw [coeff_X_pow]
    have hk_nonneg : 0 ≤ k * (3 * k - 1) := by
      have : k ≤ 0 ∨ 1 ≤ k := by omega
      rcases this with h | h <;> nlinarith
    have h2k : (2 : ℤ) ∣ k * (3 * k - 1) := by
      rcases Int.even_or_odd k with ⟨t, ht⟩ | ⟨t, ht⟩
      · exact ⟨t * (3 * (t + t) - 1), by rw [ht]; ring⟩
      · exact ⟨(2 * t + 1) * (3 * t + 1), by rw [ht]; ring⟩
    have hiff : m = (k * (3 * k - 1) / 2).toNat ↔ 2 * (m : ℤ) = k * (3 * k - 1) := by omega
    simp [hiff]
  rw [sum_congr rfl hterm]
  by_cases hex : ∃ k : ℤ, 2 * (m : ℤ) = k * (3 * k - 1)
  · rw [if_pos hex]
    obtain ⟨k0, hk0⟩ := hex
    have hk0_mem : k0 ∈ Icc (-(M : ℤ)) M := by
      rw [mem_Icc]
      constructor <;> by_contra hlt <;> nlinarith
    have huniq : ∀ k ∈ Icc (-(M : ℤ)) M, 2 * (m : ℤ) = k * (3 * k - 1) → k = k0 := by
      intro k _ hk
      have hfac : (k - k0) * (3 * k + 3 * k0 - 1) = 0 := by nlinarith
      rcases mul_eq_zero.mp hfac with h1 | h2
      · omega
      · omega
    rw [← add_sum_erase _ _ hk0_mem, if_pos hk0]
    have hrest : ∑ k ∈ (Icc (-(M : ℤ)) M).erase k0,
        (if 2 * (m : ℤ) = k * (3 * k - 1) then (1 : ZMod 2) else 0) = 0 := by
      refine sum_eq_zero (fun k hk => ?_)
      rw [if_neg (fun h => (mem_erase.mp hk).1 (huniq k (mem_erase.mp hk).2 h))]
    rw [hrest, add_zero]
  · rw [if_neg hex]
    refine sum_eq_zero (fun k _ => if_neg (fun h => hex ⟨k, h⟩))

private lemma tri_poly_coeff (M m : ℕ) (hm : m < M) :
    (∑ j ∈ range (M + 1), (X : P2) ^ (j * (j + 1) / 2)).coeff m =
      if ∃ j : ℕ, 2 * m = j * (j + 1) then 1 else 0 := by
  rw [finset_sum_coeff]
  have hterm : ∀ j ∈ range (M + 1),
      ((X : P2) ^ (j * (j + 1) / 2)).coeff m =
        if 2 * m = j * (j + 1) then 1 else 0 := by
    intro j _
    rw [coeff_X_pow]
    have h2j : 2 ∣ j * (j + 1) := by
      rcases Nat.even_or_odd j with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · exact ⟨t * (2 * t + 1), by ring⟩
      · exact ⟨(2 * t + 1) * (t + 1), by ring⟩
    have hiff : m = j * (j + 1) / 2 ↔ 2 * m = j * (j + 1) := by omega
    simp [hiff]
  rw [sum_congr rfl hterm]
  by_cases hex : ∃ j : ℕ, 2 * m = j * (j + 1)
  · rw [if_pos hex]
    obtain ⟨j0, hj0⟩ := hex
    have hj0_mem : j0 ∈ range (M + 1) := by
      rw [mem_range]
      by_contra hlt; nlinarith
    have huniq : ∀ j ∈ range (M + 1), 2 * m = j * (j + 1) → j = j0 := by
      intro j _ hj
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h <;> nlinarith
    rw [← add_sum_erase _ _ hj0_mem, if_pos hj0]
    have hrest : ∑ j ∈ (range (M + 1)).erase j0,
        (if 2 * m = j * (j + 1) then (1 : ZMod 2) else 0) = 0 := by
      refine sum_eq_zero (fun j hj => ?_)
      rw [if_neg (fun h => (mem_erase.mp hj).1 (huniq j (mem_erase.mp hj).2 h))]
    rw [hrest, add_zero]
  · rw [if_neg hex]
    refine sum_eq_zero (fun j _ => if_neg (fun h => hex ⟨j, h⟩))

private lemma powerSeries_coeff_pow_eq_poly (f : PowerSeries (ZMod 2)) (p : P2) (M : ℕ)
    (h : ∀ i < M, PowerSeries.coeff i f = p.coeff i) :
    ∀ k : ℕ, ∀ i < M, PowerSeries.coeff i (f ^ k) = (p ^ k).coeff i := by
  intro k
  induction k with
  | zero =>
    intro i _
    simp [PowerSeries.coeff_one, coeff_one]
  | succ k ih =>
    intro i hi
    rw [pow_succ, pow_succ, PowerSeries.coeff_mul, coeff_mul]
    refine sum_congr rfl (fun x hx => ?_)
    have hsum := mem_antidiagonal.mp hx
    rw [ih x.1 (by omega), h x.2 (by omega)]

private lemma main_proof : OMA.R_PartitionParity_subbarao_odd_R1_H1_R1.H2 := by
  classical
  dsimp only [OMA.R_PartitionParity_subbarao_odd_R1_H1_R1.H2]
  intro m
  let pent : PowerSeries (ZMod 2) := PowerSeries.mk fun n =>
    if ∃ k : ℤ, 2 * (n : ℤ) = k * (3 * k - 1) then 1 else 0
  let M := m + 1
  let N := 2 * M + 2
  let P_pent : P2 := ∑ k ∈ Icc (-(M : ℤ)) M, (X : P2) ^ (k * (3 * k - 1) / 2).toNat
  let P_tri : P2 := ∑ j ∈ range (M + 1), (X : P2) ^ (j * (j + 1) / 2)
  have h1 : ∀ i < M, PowerSeries.coeff i pent = P_pent.coeff i := by
    intro i hi
    simp only [pent, PowerSeries.coeff_mk]
    exact (pent_poly_coeff M i hi).symm
  have h2 : PowerSeries.coeff m (pent ^ 3) = (P_pent ^ 3).coeff m :=
    powerSeries_coeff_pow_eq_poly pent P_pent M h1 3 m (Nat.lt_succ_self m)
  have heuler : ModEqX M (qFac N X) P_pent := euler_pentagonal_modEq M N rfl
  have hjacobi : ModEqX M ((qFac N X) ^ 3) P_tri := jacobi_cube_modEq M N rfl
  have hcube_eq : ModEqX M (P_pent ^ 3) ((qFac N X) ^ 3) := by
    have hsq := modEqX_mul (modEqX_symm heuler) (modEqX_symm heuler)
    simpa [pow_succ, pow_two] using modEqX_mul hsq (modEqX_symm heuler)
  have hfinal := modEqX_trans hcube_eq hjacobi m (Nat.lt_succ_self m)
  rw [h2, hfinal, tri_poly_coeff M m (Nat.lt_succ_self m)]

end OMA.P_PartitionParity_ahlgren_even_R1_H2_R1_H3

theorem OMA.solution : OMA.R_PartitionParity_subbarao_odd_R1_H1_R1.H2 :=
  OMA.P_PartitionParity_ahlgren_even_R1_H2_R1_H3.main_proof
