import OMAStatements.S_mo_202423
import Mathlib

open OMA.S_mo_202423 Polynomial

/-!
The proposed bound fails for `f = (X ^ 2 + 1) ^ 3` and `C = 3`.

`f` has no rational root. For a prime `p ≡ 1 (mod 4)` and `q = p ^ 3`: an integer `z` is a root of `f`
modulo `q` iff `p ∣ z ^ 2 + 1`. Such a `z` exists with `0 ≤ z < p` (`-1` is a square modulo `p`), and none
has `|z| ≤ 1` (as `p ≥ 5` does not divide `1` or `2`). So the least root size `r` satisfies `2 ≤ r ≤ p`, and
`log q / log r = 3 log p / log r ≥ 3`. There are infinitely many such primes, hence infinitely many such `q`.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_202423.main) := by
  refine fun h => (Set.infinite_of_injOn_mapsTo (f := fun p : ℕ => p ^ 3)
    (Nat.pow_left_injective (by norm_num)).injOn ?_
    (Nat.infinite_setOfPred_prime_modEq_one (k := 4) (by norm_num)))
    (h ((X ^ 2 + 1) ^ 3) (fun x => by simp only [eval₂_pow, eval₂_add, eval₂_X, eval₂_one]; positivity) 3 (by norm_num))
  rintro p ⟨hp, hp4⟩
  have hp41 : p % 4 = 1 := hp4
  have hp2 := hp.two_le
  have := Fact.mk hp
  obtain ⟨y, hy⟩ : IsSquare (-1 : ZMod p) := ZMod.exists_sq_eq_neg_one_iff.2 (by omega)
  have hroot : ∀ z : ℤ, ((p ^ 3 : ℕ) : ℤ) ∣ ((X ^ 2 + 1) ^ 3 : ℤ[X]).eval z ↔ (p : ℤ) ∣ z ^ 2 + 1 :=
    fun z => by
      simp only [eval_pow, eval_add, eval_X, eval_one, Nat.cast_pow]
      exact ⟨fun hd => (Nat.prime_iff_prime_int.1 hp).dvd_of_dvd_pow
        ((dvd_pow_self _ (by norm_num)).trans hd), fun hd => pow_dvd_pow_of_dvd hd 3⟩
  let K : Set ℕ := {k | ∃ z : ℤ, z.natAbs = k ∧ ((p ^ 3 : ℕ) : ℤ) ∣ ((X ^ 2 + 1) ^ 3 : ℤ[X]).eval z}
  have hmem : y.val ∈ K := by
    refine ⟨y.val, Int.natAbs_natCast _, (hroot _).2 ?_⟩
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_zmod_val, sq, ← hy]
    ring
  have hr2 : 2 ≤ sInf K := by
    obtain ⟨z, hk, hz⟩ := Nat.sInf_mem ⟨_, hmem⟩
    by_contra hlt
    rcases (by omega : z = 0 ∨ z = 1 ∨ z = -1) with rfl | rfl | rfl <;>
    · have h1 := Int.le_of_dvd (by norm_num) ((hroot _).1 hz)
      norm_num at h1
      omega
  have hrp : sInf K ≤ p := (Nat.sInf_le hmem).trans (ZMod.val_lt y).le
  refine ⟨⟨p, 3, hp, by norm_num, rfl⟩, sInf K, by omega,
    ⟨Nat.sInf_mem ⟨_, hmem⟩, fun _ => Nat.sInf_le⟩, ?_⟩
  show (3 : ℝ) ≤ Real.log ((p ^ 3 : ℕ) : ℝ) / Real.log ((sInf K : ℕ) : ℝ)
  rw [le_div_iff₀ (Real.log_pos (by exact_mod_cast hr2)), Nat.cast_pow, Real.log_pow]
  push_cast
  linarith [Real.log_le_log (Nat.cast_pos.2 (by omega))
    (by exact_mod_cast hrp : ((sInf K : ℕ) : ℝ) ≤ p)]
