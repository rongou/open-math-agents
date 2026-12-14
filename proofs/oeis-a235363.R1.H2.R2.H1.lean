import OMAReductions.R_oeis_a235363_R1_H2_R2
import Mathlib

/-! Giuga's first lemma. For a prime `p ∣ m = 2 n + 1`, the numbers `1, ..., m - 1` run `m / p` times
through all residues mod `p`, so `1 + Σ k ^ (2 n) ≡ 1 + (m / p) Σ_{x ∈ (ZMod p)ˣ} x ^ (2 n) (mod p)`.
If `p - 1 ∤ 2 n` the unit power sum vanishes, so the sum is `1` mod `p` and `m` cannot divide it. -/

namespace OMA.Helpers.A235363R2H1

open Finset

theorem sum_zmod_eq_units (p e : ℕ) [Fact p.Prime] (he : 0 < e) :
    ∑ x : ZMod p, x ^ e = ∑ x : (ZMod p)ˣ, ((x : ZMod p) ^ e) := by
  classical
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : ZMod p)), zero_pow he.ne', add_zero]
  refine Finset.sum_bij' (fun x hx => Units.mk0 x (Finset.ne_of_mem_erase hx))
    (fun u _ => (u : ZMod p)) (by simp) (by simp) (by simp) (by simp) (by simp)

theorem range_sum (p e : ℕ) [Fact p.Prime] :
    ∑ j ∈ range p, ((j : ZMod p)) ^ e = ∑ x : ZMod p, x ^ e := by
  refine Finset.sum_nbij' (fun j => (j : ZMod p)) (fun x => x.val) (by simp)
    (fun x _ => Finset.mem_range.mpr (ZMod.val_lt x))
    (fun a ha => ZMod.val_natCast_of_lt (Finset.mem_range.mp ha))
    (fun x _ => ZMod.natCast_zmod_val x) (fun _ _ => rfl)

theorem range_mul_sum (p e : ℕ) [Fact p.Prime] : ∀ q : ℕ,
    ∑ k ∈ range (p * q), ((k : ZMod p)) ^ e = q * ∑ j ∈ range p, ((j : ZMod p)) ^ e := by
  intro q
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih]
    have : ∀ x, (((p * q + x : ℕ) : ZMod p)) = (x : ZMod p) := by
      intro x; push_cast; rw [ZMod.natCast_self]; ring
    simp only [this]
    push_cast; ring

theorem S_cast (n p : ℕ) [Fact p.Prime] (hn : 1 ≤ n) (hp : p ∣ 2 * n + 1) :
    (((1 + ∑ k ∈ Icc 1 (2 * n), k ^ (2 * n) : ℕ)) : ZMod p) =
      1 + (((2 * n + 1) / p : ℕ) : ZMod p) * ∑ x : (ZMod p)ˣ, ((x : ZMod p) ^ (2 * n)) := by
  push_cast
  congr 1
  have h1 : ∑ k ∈ Icc 1 (2 * n), ((k : ZMod p)) ^ (2 * n) =
      ∑ k ∈ range (2 * n + 1), ((k : ZMod p)) ^ (2 * n) := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
    simp only [Nat.cast_zero, zero_pow (by omega : 2 * n ≠ 0), zero_add]
    rfl
  obtain ⟨q, hq⟩ := hp
  rw [h1, hq, range_mul_sum, range_sum, sum_zmod_eq_units p _ (by omega),
    Nat.mul_div_cancel_left _ (Fact.out : p.Prime).pos]

end OMA.Helpers.A235363R2H1

open OMA.Helpers.A235363R2H1 in
theorem OMA.solution : OMA.R_oeis_a235363_R1_H2_R2.H1 := by
  intro n hn _ _ h hS
  push_neg at h
  obtain ⟨p, hp, hpm, hnd⟩ := h
  have := Fact.mk hp
  have hdvd : p ∣ 1 + ∑ k ∈ Finset.Icc 1 (2 * n), k ^ (2 * n) :=
    hpm.trans (Nat.dvd_of_mod_eq_zero hS)
  rw [← ZMod.natCast_eq_zero_iff, S_cast n p hn hpm, FiniteField.sum_pow_units, ZMod.card,
    if_neg hnd, mul_zero, add_zero] at hdvd
  exact one_ne_zero hdvd

