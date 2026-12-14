import OMAReductions.R_OeisA303656_conjecture_R2

import Mathlib

/-! The sifted residual condition on a bounded range and its odd-part form on the tail. -/


namespace A303656

open Nat

/-- The odd part is 1 modulo 4 exactly when the number of odd inert valuations is even. -/
theorem oddObstructions_even_iff {r : ℕ} (hr : 0 < r) :
    Even (r.primeFactors.filter fun p => p % 4 = 3 ∧ ¬ Even (padicValNat p r)).card ↔
      (ordCompl[2] r) % 4 = 1 := by
  let m : ℕ := ordCompl[2] r
  let bad (p : ℕ) : Prop := p % 4 = 3 ∧ ¬ Even (padicValNat p r)
  have hm : m ≠ 0 := (Nat.ordCompl_pos 2 hr.ne').ne'
  have hfac : m.primeFactors = r.primeFactors.erase 2 := by
    change m.factorization.support = r.primeFactors.erase 2
    dsimp only [m]
    rw [Nat.factorization_ordCompl, Finsupp.support_erase, Nat.support_factorization]
  have hprod : (m : ZMod 4) = ∏ p ∈ r.primeFactors.erase 2, (p : ZMod 4) ^ padicValNat p r := by
    calc
      _ = ((∏ p ∈ m.primeFactors, p ^ m.factorization p : ℕ) : ZMod 4) :=
        congrArg (fun n : ℕ => (n : ZMod 4)) (Nat.prod_primeFactors_pow_factorization hm)
      _ = ∏ p ∈ m.primeFactors, (p : ZMod 4) ^ m.factorization p := by
        simp only [Nat.cast_prod, Nat.cast_pow]
      _ = _ := by
        rw [hfac]
        refine Finset.prod_congr rfl fun p hp => ?_
        obtain ⟨hpne, hpFactor⟩ := Finset.mem_erase.mp hp
        have hval : m.factorization p = padicValNat p r := by
          dsimp only [m]
          rw [Nat.factorization_ordCompl, Finsupp.erase_ne hpne,
            Nat.factorization_def r (Nat.prime_of_mem_primeFactors hpFactor)]
        rw [hval]
  have hfilter : (r.primeFactors.erase 2).filter bad = r.primeFactors.filter bad := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨⟨_, hp⟩, hb⟩
      exact ⟨hp, hb⟩
    · rintro ⟨hp, hb⟩
      have hmod : p % 4 = 3 := hb.1
      exact ⟨⟨by omega, hp⟩, hb⟩
  have hsign : (m : ZMod 4) = (-1 : ZMod 4) ^ (r.primeFactors.filter bad).card := by
    calc
      _ = ∏ p ∈ r.primeFactors.erase 2, (p : ZMod 4) ^ padicValNat p r := hprod
      _ = ∏ p ∈ r.primeFactors.erase 2, if bad p then (-1 : ZMod 4) else 1 := by
        refine Finset.prod_congr rfl fun p hp => ?_
        obtain ⟨hpne, hpFactor⟩ := Finset.mem_erase.mp hp
        have hprime := Nat.prime_of_mem_primeFactors hpFactor
        have hodd := hprime.mod_two_eq_one_iff_ne_two.mpr hpne
        by_cases h3 : p % 4 = 3
        · have hcast : (p : ZMod 4) = -1 := calc
            _ = ((3 : ℕ) : ZMod 4) := (ZMod.natCast_eq_natCast_iff' p 3 4).2 (by simpa using h3)
            _ = -1 := by decide
          rw [hcast, neg_one_pow_eq_ite]
          by_cases heven : Even (padicValNat p r) <;> simp [bad, h3, heven]
        · have h1 : p % 4 = 1 := by omega
          have hcast : (p : ZMod 4) = 1 := by
            simpa using (ZMod.natCast_eq_natCast_iff' p 1 4).2 (by simpa using h1)
          simp [bad, h3, hcast]
      _ = ∏ _p ∈ (r.primeFactors.erase 2).filter bad, (-1 : ZMod 4) :=
        (Finset.prod_filter bad fun _ => (-1 : ZMod 4)).symm
      _ = _ := by rw [hfilter, Finset.prod_const]
  change Even (r.primeFactors.filter bad).card ↔ m % 4 = 1
  calc
    _ ↔ (-1 : ZMod 4) ^ (r.primeFactors.filter bad).card = 1 :=
      (neg_one_pow_eq_one_iff_even (by decide : (-1 : ZMod 4) ≠ 1)).symm
    _ ↔ (m : ZMod 4) = 1 := by rw [hsign]
    _ ↔ _ := by simpa using ZMod.natCast_eq_natCast_iff' m 1 4

end A303656

/-
For the bounded part of the sifted residual condition, the two-square witness
certificate suffices. Above the bound, the odd part modulo four controls the
parity of the bad primes, so the remaining trial only needs primes with p^3 ≤ r.
-/

namespace OMA.R_OeisA303656_conjecture_R2_H2_R1

open scoped Classical

/-- The exact sifted condition for the bounded range. -/
def H1 : Prop := ∀ n : ℕ, 500 < n → n ≤ 10000 →
  let P := (Finset.range (Nat.log 3 n + 1)).product (Finset.range (Nat.log 5 n + 1))
  (P.filter fun cd =>
    let s := (3 : ℕ) ^ cd.1 + 5 ^ cd.2
    let r := n - s
    let B := r.primeFactors.filter fun p => p % 4 = 3 ∧ ¬Even (padicValNat p r)
    s < n ∧ (B.filter fun p => p ^ 3 ≤ r) = ∅ ∧ Even B.card).Nonempty

/-- Above the bounded range, find a residual by its odd part and its small-prime valuations. -/
def H2 : Prop := ∀ n : ℕ, 10000 < n →
  ∃ c d : ℕ, c ≤ Nat.log 3 n ∧ d ≤ Nat.log 5 n ∧
    let s := (3 : ℕ) ^ c + 5 ^ d
    let r := n - s
    s < n ∧ (ordCompl[2] r) % 4 = 1 ∧
      ∀ p : ℕ, p.Prime → p % 4 = 3 → p ^ 3 ≤ r → Even (padicValNat p r)

theorem main : H1 → H2 → OMA.R_OeisA303656_conjecture_R2.H2 := by
  intro hfinite htail n hn
  by_cases hnBound : n ≤ 10000
  · exact hfinite n hn hnBound
  obtain ⟨c, d, hc, hd, hs, hmod, hsmall⟩ := htail n (lt_of_not_ge hnBound)
  let s := (3 : ℕ) ^ c + 5 ^ d
  let r := n - s
  let B := r.primeFactors.filter fun p => p % 4 = 3 ∧ ¬Even (padicValNat p r)
  have hres : 0 < r := Nat.sub_pos_of_lt hs
  have hclear : (B.filter fun p => p ^ 3 ≤ r) = ∅ := by
    apply Finset.filter_eq_empty_iff.mpr
    intro p hp hle
    obtain ⟨hprime, hresidue, hodd⟩ := Finset.mem_filter.mp hp
    exact hodd (hsmall p (Nat.prime_of_mem_primeFactors hprime) hresidue hle)
  have hparity : Even B.card :=
    (A303656.oddObstructions_even_iff hres).mpr hmod
  refine ⟨(c, d), Finset.mem_filter.mpr ⟨?_, hs, hclear, hparity⟩⟩
  exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩

end OMA.R_OeisA303656_conjecture_R2_H2_R1
