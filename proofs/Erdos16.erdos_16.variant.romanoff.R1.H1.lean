import OMAReductions.R_Erdos16_erdos_16_variant_romanoff_R1
import Mathlib

-- Step H1 of reduction Erdos16.erdos_16.variant.romanoff.R1 (Romanoff).
-- Proof: Chebyshev bounds, the prime-pair upper sieve bound and the order-of-2 sum (Romanoff 1934).


/-!
Mertens' theorems.

Elementary proofs, over the reals, of the three theorems of Mertens (1874):

* `OMALib.Mertens.abs_sum_log_div_sub_log_le` (first theorem):
  `|∑_{p ≤ x} log p / p - log x| ≤ mertens1Const + log 2` for `x ≥ 1`;
* `OMALib.Mertens.abs_sum_inv_sub_log_log_le` (second theorem):
  `|∑_{p ≤ x} 1 / p - log log x| ≤ mertens2Const` for `x ≥ 2`;
* `OMALib.Mertens.prod_one_sub_inv_bounds` (third theorem, product form):
  `exp (-c) / log z ≤ ∏_{p ≤ z} (1 - 1 / p) ≤ exp mertens2Const / log z` for `z ≥ 2`;

with existential forms `mertens1`, `mertens2`, `mertens3`. Sums over primes `p ≤ x` are written
`∑ p ∈ Nat.primesLE ⌊x⌋₊`, as in `Mathlib.NumberTheory.Chebyshev`.

The first theorem follows from Legendre's formula for `log N!`, the bounds
`N log N - N ≤ log N! ≤ N log N` and Chebyshev's bound `θ(N) ≤ N log 4`. The second follows
from the first by discrete partial summation, run as an induction on `N`. The third follows from
the second and `-t / (1 - t) ≤ log (1 - t) ≤ -t`.
-/

open scoped Classical

namespace OMALib.Mertens

open Real Finset


































end OMALib.Mertens


open scoped Classical
open Finset

namespace OMALib.Sieve

variable {ι : Type*} [DecidableEq ι]





section Abstract

variable {Q : Finset ι} {g : ι → ℝ} {D : Finset (Finset ι)}











end Abstract

/-! ## Counting residue conditions -/








/-! ## Selberg's sieve for residue conditions -/

/-- The number `ω(p)` of residues `r ∈ [0, p)` that are removed by the local condition `C p`. -/
noncomputable def omega (C : ℕ → ℕ → Prop) (p : ℕ) : ℕ := ((range p).filter (C p)).card










/-! ## Prime pairs `p, p + d` -/















/-! ## Brun–Titchmarsh -/



/-! ## A lower bound for `G` (Rankin's trick) -/












end OMALib.Sieve


/-!
Unconditional prime-pair bound: `Sieve.lean` combined with `Mertens.lean`.

This file is meant to be appended after the contents of `Mertens.lean` (namespace
`OMALib.Mertens`) and `Sieve.lean` (namespace `OMALib.Sieve`); it uses
`OMALib.Mertens.sum_log_div_le_nat` and `OMALib.Mertens.prod_one_sub_inv_bounds` to discharge
the Mertens-type hypothesis `OMALib.Sieve.PairGLowerBound`.
-/

open scoped Classical
open Finset

namespace OMALib.Sieve



end OMALib.Sieve


open scoped Classical
open Finset

namespace RomA
























end RomA


open scoped Classical
open Finset

namespace RomB
open RomA

noncomputable def P (y : ℕ) : Finset ℕ := Nat.primesLE y














end RomB


open scoped Classical
open Finset


namespace RomC
open RomA RomB

theorem pi_lower : ∃ y0 : ℕ, ∀ y : ℕ, y0 ≤ y → (y : ℝ) / 3 ≤ (P y).card * Real.log y := by
  obtain ⟨a, ha⟩ := Filter.eventually_atTop.mp
    (Real.isLittleO_log_id_atTop.bound (show (0 : ℝ) < 1 / 4 by norm_num))
  refine ⟨max ⌈a⌉₊ 3, fun y hy => ?_⟩
  have hy3 : (3 : ℝ) ≤ y := by exact_mod_cast (le_max_right _ _).trans hy
  have hya : a ≤ (y : ℝ) + 1 := by
    have : (⌈a⌉₊ : ℝ) ≤ y := by exact_mod_cast (le_max_left _ _).trans hy
    linarith [Nat.le_ceil a]
  have h1 := ha _ hya
  simp only [Real.norm_eq_abs, id] at h1
  have h1' : Real.log ((y : ℝ) + 1) ≤ 1 / 4 * ((y : ℝ) + 1) := by
    have := le_abs_self (Real.log ((y : ℝ) + 1))
    rw [abs_of_pos (by linarith : (0 : ℝ) < y + 1)] at h1
    linarith
  have h2 := Chebyshev.psi_le_primeCounting_mul_log y
  have h3 := Chebyshev.psi_ge y
  have h4 := Real.log_two_gt_d9
  rw [P, Nat.primesLE_card_eq_primeCounting]
  nlinarith

theorem K_bound (y : ℕ) (hy : 4 ≤ y) :
    Real.log y ≤ 2 * Real.log 2 * (Nat.log 2 y : ℝ) ∧ 2 ≤ Nat.log 2 y := by
  have hK2 : 2 ≤ Nat.log 2 y := Nat.le_log_of_pow_le (by norm_num) (by omega)
  refine ⟨?_, hK2⟩
  have hlt : (y : ℝ) < 2 ^ (Nat.log 2 y + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) y
  have hl := Real.log_lt_log (by positivity) hlt
  rw [Real.log_pow] at hl
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hK2' : (2 : ℝ) ≤ Nat.log 2 y := by exact_mod_cast hK2
  push_cast at hl
  nlinarith

end RomC


open scoped Classical
open Finset



namespace RomD
open RomA RomB RomC

theorem H1_proof : OMA.R_Erdos16_erdos_16_variant_romanoff_R1.H1 := by
  obtain ⟨y0, hy0⟩ := pi_lower
  refine ⟨1 / 48, by norm_num, 2 * y0 + 8, fun x hx => ?_⟩
  set y := x / 2 with hy
  have hyy0 : y0 ≤ y := by omega
  have hy4 : 4 ≤ y := by omega
  obtain ⟨hK, hK2⟩ := K_bound y hy4
  have hπ := hy0 y hyy0
  set K := Nat.log 2 y with hKdef
  set T := ((P y).erase 2) ×ˢ Ioc 0 K
  set g : ℕ × ℕ → ℕ := fun a => a.1 + 2 ^ a.2
  have hmaps : ∀ a ∈ T, g a ∈ range (x + 1) := by
    intro a ha
    simp only [T, mem_product, mem_erase, P, Nat.mem_primesLE, mem_Ioc] at ha
    have : 2 ^ a.2 ≤ y := (Nat.pow_le_pow_right two_pos ha.2.2).trans
      (Nat.pow_log_le_self 2 (by omega))
    simp only [g, mem_range]
    omega
  have hcardT : T.card = ∑ n ∈ range (x + 1), (T.filter (fun a => g a = n)).card :=
    (Finset.card_eq_sum_card_fiberwise hmaps)
  have hfib : ∀ n ∈ range (x + 1), (T.filter (fun a => g a = n)).card ≤
      ((range n).filter (fun k => 1 ≤ k ∧ 2 ^ k < n ∧ (n - 2 ^ k).Prime ∧ n - 2 ^ k ≠ 2)).card := by
    intro n _
    apply card_le_card_of_injOn (fun a => a.2)
    · intro a ha
      simp only [coe_filter, Set.mem_ofPred_eq, T, mem_product, mem_erase, P, Nat.mem_primesLE,
        mem_Ioc, g] at ha
      obtain ⟨⟨⟨hp2, hpy, hpr⟩, hk0, hkK⟩, hgn⟩ := ha
      have hlt : a.2 < 2 ^ a.2 := Nat.lt_two_pow_self
      have h2 := hpr.two_le
      simp only [coe_filter, Set.mem_ofPred_eq, mem_range]
      have he : n - 2 ^ a.2 = a.1 := by omega
      refine ⟨by omega, hk0, by omega, ?_, ?_⟩
      · rw [he]; exact hpr
      · rw [he]; exact hp2
    · intro a ha b hb hab
      simp only [coe_filter, Set.mem_ofPred_eq, g] at ha hb
      simp only at hab
      have : a.1 = b.1 := by
        have h1 := ha.2; have h2 := hb.2; rw [hab] at h1; omega
      exact Prod.ext this hab
  have hsum : (T.card : ℝ) ≤ ∑ n ∈ Finset.range (x + 1),
      (((Finset.range n).filter (fun k => 1 ≤ k ∧ 2 ^ k < n ∧ (n - 2 ^ k).Prime ∧
        n - 2 ^ k ≠ 2)).card : ℝ) := by
    rw [hcardT]; push_cast
    exact sum_le_sum fun n hn => by exact_mod_cast hfib n hn
  refine le_trans ?_ hsum
  -- lower bound on |T|
  have h23 : ({2, 3} : Finset ℕ) ⊆ P y := by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    simp only [P, Nat.mem_primesLE]
    rcases hp with rfl | rfl
    · exact ⟨by omega, Nat.prime_two⟩
    · exact ⟨by omega, Nat.prime_three⟩
  have hP2 : 2 ≤ (P y).card := by
    have := card_le_card h23; simpa using this
  have hTc : T.card = ((P y).card - 1) * K := by
    rw [card_product, card_erase_of_mem (h23 (mem_insert_self 2 _)), Nat.card_Ioc, Nat.sub_zero]
  have hPR : (2 : ℝ) ≤ (P y).card := by exact_mod_cast hP2
  have hTR : (T.card : ℝ) = ((P y).card - 1) * K := by
    rw [hTc]; push_cast [Nat.cast_sub (by omega : 1 ≤ (P y).card)]; ring
  rw [hTR]
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have hK0 : (0 : ℝ) ≤ K := by positivity
  have hP0 : (0 : ℝ) ≤ (P y).card := by positivity
  have h1 : (y : ℝ) / 3 ≤ (P y).card * (2 * Real.log 2 * K) :=
    hπ.trans (mul_le_mul_of_nonneg_left hK hP0)
  have h2 : (y : ℝ) / 6 ≤ (P y).card * K := by nlinarith
  have hyx : (x : ℝ) ≤ 4 * y := by
    have : x ≤ 4 * y := by omega
    exact_mod_cast this
  nlinarith

end RomD

theorem OMA.solution : OMA.R_Erdos16_erdos_16_variant_romanoff_R1.H1 := RomD.H1_proof
