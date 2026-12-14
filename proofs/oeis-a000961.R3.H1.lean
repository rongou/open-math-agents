import OMAReductions.R_oeis_a000961_R3
import Mathlib

-- Step oeis-a000961.R3.H1: hypothesis H1 of reduction oeis-a000961.R3
-- Credit: @MatEE404
-- H1 := ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ Odd p) →   let d := ∏ p ∈ S, p   let v := -(∑ p ∈ S, ∏ q ∈ S.erase p, (q : ℤ))   let t := (S.filter fun p => p % 4 = 3).card   jacobiSym v d = (-1 : ℤ) ^ (t+1).choose 2

namespace OMA.S3Jacobi

open Finset

theorem key (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ Odd p) :
    ((∏ p ∈ S, p) % 4 = if (S.filter fun p => p % 4 = 3).card % 2 = 0 then 1 else 3) ∧
    jacobiSym (-(∑ p ∈ S, ∏ q ∈ S.erase p, (q : ℤ))) (∏ p ∈ S, p) =
      (-1 : ℤ) ^ ((S.filter fun p => p % 4 = 3).card + 1).choose 2 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert r S hr ih =>
    have hS' : ∀ p ∈ S, p.Prime ∧ Odd p := fun p hp => hS p (mem_insert_of_mem hp)
    obtain ⟨hmod, hJ⟩ := ih hS'
    obtain ⟨hrp, hro⟩ := hS r (mem_insert_self r S)
    set d := ∏ p ∈ S, p with hd
    set t := (S.filter fun p => p % 4 = 3).card with ht
    set v : ℤ := -(∑ p ∈ S, ∏ q ∈ S.erase p, (q : ℤ)) with hv
    -- basic facts
    have hdodd : Odd d := by
      rw [Nat.odd_iff]
      split_ifs at hmod <;> omega
    have hd0 : d ≠ 0 := by
      rintro h; rw [h] at hdodd; exact (Nat.not_odd_zero) hdodd
    have hcop : Nat.Coprime r d := by
      rw [hd]
      apply Nat.Coprime.prod_right
      intro q hq
      have hqp := (hS' q hq).1
      rw [Nat.coprime_primes hrp hqp]
      rintro rfl; exact hr hq
    have hprod : ∏ p ∈ insert r S, p = r * d := by rw [prod_insert hr]
    have hsum : -(∑ p ∈ insert r S, ∏ q ∈ (insert r S).erase p, (q : ℤ)) =
        (r : ℤ) * v - (d : ℤ) := by
      rw [sum_insert hr, erase_insert hr]
      have : ∀ p ∈ S, ∏ q ∈ (insert r S).erase p, (q : ℤ) = (r : ℤ) * ∏ q ∈ S.erase p, (q : ℤ) := by
        intro p hp
        have hne : r ≠ p := fun h => hr (h ▸ hp)
        rw [erase_insert_of_ne hne, prod_insert (fun h => hr (mem_of_mem_erase h))]
      rw [sum_congr rfl this, ← mul_sum, hv, hd]
      push_cast
      ring
    have hfilt : ((insert r S).filter fun p => p % 4 = 3).card =
        if r % 4 = 3 then t + 1 else t := by
      rw [filter_insert]
      split_ifs with h
      · rw [card_insert_of_notMem (fun hm => hr (mem_filter.mp hm).1)]
      · rfl
    rw [hprod, hsum, hfilt]
    -- Jacobi symbol manipulations
    have : NeZero r := ⟨hrp.ne_zero⟩
    have : NeZero d := ⟨hd0⟩
    have hgcd : Int.gcd (d : ℤ) r = 1 := by
      rw [Int.gcd_natCast_natCast]; exact hcop.symm
    have hsq : jacobiSym (d : ℤ) r * jacobiSym (d : ℤ) r = 1 := by
      have := jacobiSym.sq_one hgcd; rw [sq] at this; exact this
    have e1 : jacobiSym ((r : ℤ) * v - d) (r * d) =
        jacobiSym ((r : ℤ) * v - d) r * jacobiSym ((r : ℤ) * v - d) d :=
      jacobiSym.mul_right _ r d
    have e2 : jacobiSym ((r : ℤ) * v - d) d = jacobiSym (r : ℤ) d * jacobiSym v d := by
      rw [← jacobiSym.mul_left]
      apply jacobiSym.mod_left'
      have : (r : ℤ) * v - d = (r : ℤ) * v + (-1) * (d : ℤ) := by ring
      rw [this, Int.add_mul_emod_self_right]
    have e3 : jacobiSym ((r : ℤ) * v - d) r = jacobiSym (-1) r * jacobiSym (d : ℤ) r := by
      rw [← jacobiSym.mul_left]
      apply jacobiSym.mod_left'
      have : (r : ℤ) * v - d = (-1) * (d : ℤ) + v * (r : ℤ) := by ring
      rw [this, Int.add_mul_emod_self_right]
    rw [e1, e2, e3, jacobiSym.at_neg_one hro, hJ]
    have hc : ((t + 1) + 1).choose 2 = (t + 1) + (t + 1).choose 2 := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right]
    have hrmod : r % 4 = 1 ∨ r % 4 = 3 := by
      rcases Nat.odd_iff.mp hro with h; omega
    rcases hrmod with h1 | h3
    · have hrd : jacobiSym (r : ℤ) d = jacobiSym (d : ℤ) r :=
        jacobiSym.quadratic_reciprocity_one_mod_four h1 hdodd
      rw [hrd, ZMod.χ₄_nat_one_mod_four h1, if_neg (show ¬ (r % 4 = 3) by omega)]
      refine ⟨?_, ?_⟩
      · rw [Nat.mul_mod, h1, one_mul, Nat.mod_mod]; exact hmod
      · calc (1 : ℤ) * jacobiSym (d : ℤ) r * (jacobiSym (d : ℤ) r * (-1) ^ (t + 1).choose 2)
            = (jacobiSym (d : ℤ) r * jacobiSym (d : ℤ) r) * (-1) ^ (t + 1).choose 2 := by ring
          _ = _ := by linear_combination ((-1 : ℤ) ^ (t + 1).choose 2) * hsq
    · rw [ZMod.χ₄_nat_three_mod_four h3, if_pos h3, hc, pow_add]
      rcases Nat.even_or_odd t with he | ho
      · have hdm : d % 4 = 1 := by
          rw [hmod, if_pos (Nat.even_iff.mp he)]
        have hrd : jacobiSym (r : ℤ) d = jacobiSym (d : ℤ) r :=
          jacobiSym.quadratic_reciprocity_one_mod_four' hro hdm
        have hto : Odd (t + 1) := he.add_one
        rw [hrd, hto.neg_one_pow]
        refine ⟨?_, ?_⟩
        · rw [if_neg (show ¬ ((t + 1) % 2 = 0) by rcases hto with ⟨k, hk⟩; omega)]
          rw [Nat.mul_mod, h3, hdm]
        · calc (-1 : ℤ) * jacobiSym (d : ℤ) r * (jacobiSym (d : ℤ) r * (-1) ^ (t + 1).choose 2)
            = -((jacobiSym (d : ℤ) r * jacobiSym (d : ℤ) r) * (-1) ^ (t + 1).choose 2) := by ring
          _ = _ := by linear_combination (-(-1 : ℤ) ^ (t + 1).choose 2) * hsq
      · have hdm : d % 4 = 3 := by
          rw [hmod, if_neg (show ¬ (t % 2 = 0) by rcases ho with ⟨k, hk⟩; omega)]
        have hrd : jacobiSym (r : ℤ) d = -jacobiSym (d : ℤ) r :=
          jacobiSym.quadratic_reciprocity_three_mod_four h3 hdm
        have hte : Even (t + 1) := ho.add_one
        rw [hrd, hte.neg_one_pow]
        refine ⟨?_, ?_⟩
        · rw [if_pos (show (t + 1) % 2 = 0 by rcases hte with ⟨k, hk⟩; omega)]
          rw [Nat.mul_mod, h3, hdm]
        · calc (-1 : ℤ) * jacobiSym (d : ℤ) r * (-jacobiSym (d : ℤ) r * (-1) ^ (t + 1).choose 2)
            = (jacobiSym (d : ℤ) r * jacobiSym (d : ℤ) r) * (-1) ^ (t + 1).choose 2 := by ring
          _ = _ := by linear_combination ((-1 : ℤ) ^ (t + 1).choose 2) * hsq

end OMA.S3Jacobi

theorem OMA.solution : OMA.R_oeis_a000961_R3.H1 := by
  intro S hS
  exact (OMA.S3Jacobi.key S hS).2

