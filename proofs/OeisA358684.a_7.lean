import FormalConjectures.OEIS.«358684»
import Mathlib.Tactic.ReduceModChar

/- Based on the Pocklington proof by @RhizomeSlopGenerator.
   @science-prince: split off three more order certificates so the largest
   trial-prime leaf is only 23 bits; prove the least-factor calculation
   symbolically before substituting k = 7 and the two large factors. -/

open Nat

private theorem P {p : ℕ} (q d : ℕ) (hq : q.Prime)
    (h : 1 < p ∧ p < q^2 ∧ d.gcd p = 1 := by decide +kernel)
    (v : ((d : ZMod p) + 1)^q = 1 := by reduce_mod_char) :
    p.Prime := by
  obtain ⟨hp, hqq, hg⟩ := h
  by_contra H
  let r := p.minFac
  have hr : r.Prime := minFac_prime hp.ne'
  have u : r ∣ p := minFac_dvd p
  have : Fact r.Prime := ⟨hr⟩
  have : Fact q.Prime := ⟨hq⟩
  have m : ((d : ZMod r) + 1)^q = 1 := by
    simpa only [map_pow, map_add, map_natCast, map_one] using
      congrArg (ZMod.castHom u (ZMod r)) v
  have e : (d : ZMod r) + 1 ≠ 1 := fun b =>
    hr.not_dvd_one (hg ▸ Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff d r).mp (by simpa using b)) u)
  have o := orderOf_eq_prime m e ▸
    ZMod.orderOf_dvd_card_sub_one fun z => by rw [z, zero_pow hq.ne_zero] at m; exact zero_ne_one m
  have t := hr.two_le
  exact hqq.not_ge ((Nat.pow_le_pow_left ((Nat.le_of_dvd (by omega) o).trans (sub_le r 1)) 2).trans
    (minFac_sq_le_self (by omega) H))

private theorem F (k x y : ℕ) (a : x.Prime) (b : y.Prime)
    (h : x ≤ y ∧ x*y ≠ 1 ∧ fermatNumber k = x*y ∧ 2^k - log2 x = 73 := by decide +kernel) :
    OeisA358684.a k = 73 := by
  obtain ⟨l, z, e, w⟩ := h
  have r := minFac_prime z
  have f : (x*y).minFac = x := by
    rcases r.dvd_mul.1 (minFac_dvd _) with u|u
    · exact (prime_dvd_prime_iff_eq r a).1 u
    exact (minFac_le_of_dvd a.two_le (dvd_mul_right ..)).antisymm
      (l.trans ((prime_dvd_prime_iff_eq r b).1 u).ge)
  simpa only [OeisA358684.a, e, f] using w

theorem OMA.solution : type_of% @OeisA358684.a_7 :=
  F 7 59649589127497217 5704689200685129054721
    (P 116503103764643 55 (P 18533742247 2235 (P 1896229 478
      (P 52673 26 (P 823 101 (by norm_num))))))
    (P 733803839347 2500924644267550558591 (P 55515497 1146
      (P 6939437 6 (by norm_num))))
