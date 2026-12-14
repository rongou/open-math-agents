import FormalConjectures.Wikipedia.LegendreConjecture

/-! # A rough-number sieve for the first half of a square interval

The lower and upper estimates are separate analytic inputs; neither is proved
here. The cube cutoff makes the composite survivors exactly semiprimes.
The threshold n / log₂ n is about (log 2) n / log n. The usual local-density
heuristic predicts coefficients (1 + log 2)/2 for all survivors and (log 2)/2
for semiprimes, so the threshold falls strictly between their predictions.
-/

namespace OMA.R_LegendreConjecture_legendre_conjecture_ferreira_large_n_R3
open Finset Filter

private theorem rough_cofactor {m : ℕ} (hm : 2 ≤ m) (hrough : m < m.minFac^3)
    (hcomp : ¬ m.Prime) : (m / m.minFac).Prime := by
  let p := m.minFac
  let q := m / p
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hq : p ≤ q := Nat.minFac_le_div (by omega) hcomp
  have he : q * p = m := Nat.div_mul_cancel (Nat.minFac_dvd m)
  have hd : q ∣ m := ⟨p, he.symm⟩
  change q.Prime
  by_contra hn
  have hq2 : 2 ≤ q := hp.two_le.trans hq
  have hf : p ≤ q.minFac := Nat.minFac_le_of_dvd
    (Nat.minFac_prime (by omega : q ≠ 1)).two_le ((Nat.minFac_dvd q).trans hd)
  have hsq : p^2 ≤ q := (Nat.pow_le_pow_left hf 2).trans
    (Nat.minFac_sq_le_self (by omega) hn)
  have hcube : p^3 ≤ m := calc
    p^3 = p^2 * p := by ring
    _ ≤ q * p := Nat.mul_le_mul_right p hsq
    _ = m := he
  exact (Nat.not_lt_of_ge hcube) hrough

/-- A lower sieve bound on the first half of a square interval. Numbers left by
this sieve can be primes or products of two large primes. -/
def H1 : Prop := ∀ᶠ n : ℕ in atTop,
  n / Nat.log 2 n < ((Ioc (n^2) (n^2+n)).filter
    (fun m => n^2+n < m.minFac^3)).card

/-- An upper bilinear count on rough semiprimes in the same half interval.
For a prime m the complementary factor is 1, so it is not counted here. -/
def H2 : Prop := ∀ᶠ n : ℕ in atTop,
  ((Ioc (n^2) (n^2+n)).filter (fun m => n^2+n < m.minFac^3 ∧
    (m / m.minFac).Prime)).card ≤ n / Nat.log 2 n

theorem main : H1 → H2 → type_of% @LegendreConjecture.legendre_conjecture.ferreira_large_n := by
  intro h₁ h₂
  filter_upwards [h₁, h₂, eventually_ge_atTop (2 : ℕ)] with n hlo hhi hn
  by_contra! hempty
  have hsub : ((Ioc (n^2) (n^2+n)).filter (fun m => n^2+n < m.minFac^3)) ⊆
      ((Ioc (n^2) (n^2+n)).filter (fun m => n^2+n < m.minFac^3 ∧ (m / m.minFac).Prime)) := by
    intro m hm
    obtain ⟨hmem, hrough⟩ := mem_filter.mp hm
    obtain ⟨hl, hu⟩ := mem_Ioc.mp hmem
    exact mem_filter.mpr ⟨hmem, hrough, rough_cofactor (by nlinarith) (hu.trans_lt hrough)
      (hempty m ⟨hl, by nlinarith⟩)⟩
  exact (not_lt_of_ge ((card_le_card hsub).trans hhi)) hlo

end OMA.R_LegendreConjecture_legendre_conjecture_ferreira_large_n_R3
