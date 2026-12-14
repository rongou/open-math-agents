import OMAStatements.S_mo_245539
import Mathlib

open scoped BigOperators
open OMA.S_mo_245539

theorem OMA.solution : type_of% @OMA.S_mo_245539.main := by
  intro P Q l f g w _ _ hb hp _ _ hfg hg hw
  constructor
  · apply Finset.sum_le_sum
    intro d hd
    have hm := hb.mapsTo hd
    by_cases he : l d = 1
    · have hem : d.primeFactors = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro q hq
        have h := (hp d hd).mapsTo hq
        simpa [he] using h
      simp [hem]
    have hneg := hw (l d) hm
    have hsum : (∑ n ∈ (l d).divisors, ArithmeticFunction.moebius n) = 0 := by
      rw [← ArithmeticFunction.coe_zeta_mul_apply, ArithmeticFunction.coe_zeta_mul_moebius, ArithmeticFunction.one_apply, if_neg he] 
    have hz : divisorWeight w (l d) ≤ 0 := by
      rw [← Int.cast_sum, hsum, Int.cast_zero] at hneg
      exact hneg
    have hpos (q) (hq : q ∈ d.primeFactors) : 0 < g (l q) - 1 := by
      have ha : l q ∈ (l d).primeFactors := (hp d hd).mapsTo hq
      exact sub_pos.mpr (hg _ (Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp ha).1, dvd_trans (Nat.mem_primeFactors.mp ha).2.1 (Nat.mem_divisors.mp hm).1, (Nat.mem_divisors.mp hm).2⟩))
    have hle := Finset.prod_le_prod (fun q hq => (hpos q hq).le) (fun q hq => sub_le_sub_right (hfg q (Nat.mem_divisors.mpr ⟨dvd_trans (Nat.mem_primeFactors.mp hq).2.1 (Nat.mem_divisors.mp hd).1, (Nat.mem_divisors.mp hd).2⟩)) 1)
    simp only [div_eq_mul_inv]
    exact mul_le_mul_of_nonpos_left (inv_anti₀ (Finset.prod_pos hpos) hle) hz
  · apply Finset.sum_nbij' l (Function.invFunOn l (↑Q.divisors : Set ℕ))
    · exact hb.mapsTo
    · intro n hn
      exact Function.invFunOn_mem (hb.surjOn hn)
    · intro d hd
      exact hb.injOn.leftInvOn_invFunOn hd
    · intro n hn
      exact Function.invFunOn_eq (hb.surjOn hn)
    · intro d hd
      congr 1
      exact Finset.prod_nbij l (hp d hd).mapsTo (hp d hd).injOn (hp d hd).surjOn (fun _ _ => rfl)
