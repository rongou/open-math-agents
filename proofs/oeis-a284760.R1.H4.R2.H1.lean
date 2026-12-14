import OMAReductions.R_oeis_a284760_R1_H4_R2
import Mathlib

/-!
Write `S k = ∑_{0<i<p} i^k` and `n = p - 2 = N + 3` (odd). Reflecting `i ↦ p - i` and expanding
`(p - i)^n` binomially up to `p^4` gives, for odd `N + 3`,
`p⁴ ∣ 2 S(N+3) - (N+3) p S(N+2) + C(N+3,2) p² S(N+1) - C(N+3,3) p³ S(N)`.
Since `p - 1 ∤ p - 5`, `p ∣ S(p-5)` (power sums over `ZMod p`). The same identity for the odd
exponent `p - 4`, read modulo `p²`, gives `p² ∣ 2 S(p-4)`, so `p² ∣ S(p-4)`. Hence the two
correction terms are divisible by `p⁴`, which leaves the claim.
-/


open Finset

namespace Q25A284760H1

/-- Power sums `∑_{0 < i < p} i ^ k`. -/
def S (p k : ℕ) : ℤ := ∑ i ∈ Ico 1 p, (i : ℤ) ^ k

theorem S_dvd {p k : ℕ} (hp : p.Prime) (hk1 : 1 ≤ k) (hk : k < p - 1) : (p : ℤ) ∣ S p k := by
  have := Fact.mk hp
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, S]
  push_cast
  have h0 : ∑ i ∈ Ico 1 p, ((i : ℕ) : ZMod p) ^ k = ∑ i ∈ range p, ((i : ℕ) : ZMod p) ^ k := by
    rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot hp.pos]
    simp [zero_pow (show k ≠ 0 by omega)]
  rw [h0, ← Fin.sum_univ_eq_sum_range (fun i => ((i : ℕ) : ZMod p) ^ k)]
  have hinj : Function.Injective (fun i : Fin p => ((i : ℕ) : ZMod p)) := by
    intro a b hab
    simp only at hab
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] at hab
    exact Fin.ext hab
  have hbij : Function.Bijective (fun i : Fin p => ((i : ℕ) : ZMod p)) :=
    (Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, by simp⟩
  rw [Fintype.sum_bijective _ hbij (fun i => ((i : ℕ) : ZMod p) ^ k) (fun x => x ^ k) (fun _ => rfl)]
  apply FiniteField.sum_pow_lt_card_sub_one
  rw [ZMod.card]; exact hk

/-- Binomial expansion of `(p - i) ^ (N + 3)` up to `p ^ 4`. -/
theorem expand (p i : ℤ) (N : ℕ) :
    p ^ 4 ∣ (p - i) ^ (N + 3) - ((-i) ^ (N + 3) + p * (-i) ^ (N + 2) * ((N + 3 : ℕ) : ℤ) +
      p ^ 2 * (-i) ^ (N + 1) * ((N + 3).choose 2 : ℕ) + p ^ 3 * (-i) ^ N * ((N + 3).choose 3 : ℕ)) := by
  rw [sub_eq_add_neg p i, add_pow, show N + 3 + 1 = N + 1 + 1 + 1 + 1 by omega,
    sum_range_succ', sum_range_succ', sum_range_succ', sum_range_succ']
  have hR : p ^ 4 ∣ ∑ m ∈ range N, p ^ (m + 1 + 1 + 1 + 1) * (-i) ^ (N + 3 - (m + 1 + 1 + 1 + 1)) *
      ((N + 3).choose (m + 1 + 1 + 1 + 1) : ℤ) := by
    apply dvd_sum
    intro m _
    exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (pow_dvd_pow p (by omega)) _) _
  obtain ⟨c, hc⟩ := hR
  refine ⟨c, ?_⟩
  rw [← hc]
  simp only [Nat.choose_zero_right, Nat.choose_one_right, pow_zero, zero_add, pow_one,
    show N + 3 - (0 + 1 + 1 + 1) = N by omega, show N + 3 - (0 + 1 + 1) = N + 1 by omega,
    show N + 3 - (0 + 1) = N + 2 by omega, show N + 3 - 0 = N + 3 by omega,
    show 0 + 1 + 1 + 1 = 3 by rfl, show 0 + 1 + 1 = 2 by rfl]
  push_cast
  ring

/-- Reflection `i ↦ p - i` combined with the expansion, for odd exponents `N + 3`. -/
theorem refl (p N : ℕ) (hN : Even N) :
    (p : ℤ) ^ 4 ∣ 2 * S p (N + 3) - ((N + 3 : ℕ) : ℤ) * p * S p (N + 2) +
      ((N + 3).choose 2 : ℕ) * (p : ℤ) ^ 2 * S p (N + 1) -
      ((N + 3).choose 3 : ℕ) * (p : ℤ) ^ 3 * S p N := by
  have hr : ∑ i ∈ Ico 1 p, ((p : ℤ) - i) ^ (N + 3) = S p (N + 3) := by
    have := sum_Ico_reflect (fun j => (j : ℤ) ^ (N + 3)) 1 (m := p) (n := p) (by omega)
    rw [show p + 1 - p = 1 by omega, show p + 1 - 1 = p by omega] at this
    rw [S, ← this]
    apply sum_congr rfl
    intro i hi
    rw [mem_Ico] at hi
    rw [Nat.cast_sub (by omega)]
  have hd := dvd_sum (fun i (_ : i ∈ Ico 1 p) => expand (p : ℤ) (i : ℤ) N)
  have ho3 : Odd (N + 3) := by rcases hN with ⟨r, hr⟩; exact ⟨r + 1, by omega⟩
  have he2 : Even (N + 2) := by rcases hN with ⟨r, hr⟩; exact ⟨r + 1, by omega⟩
  have ho1 : Odd (N + 1) := by rcases hN with ⟨r, hr⟩; exact ⟨r, by omega⟩
  simp only [Odd.neg_pow ho3, Even.neg_pow he2, Odd.neg_pow ho1, Even.neg_pow hN,
    sum_sub_distrib, sum_add_distrib, sum_neg_distrib, ← sum_mul, ← mul_sum, hr] at hd
  have e : ∀ k, ∑ i ∈ Ico 1 p, (i : ℤ) ^ k = S p k := fun _ => rfl
  simp only [e] at hd
  obtain ⟨c, hc⟩ := hd
  exact ⟨c, by linear_combination hc⟩

theorem main (p : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p) :
    (p : ℤ) ^ 4 ∣
      2 * (∑ i ∈ Finset.Ico 1 p, (i : ℤ) ^ (p - 2)) -
        ((p : ℤ) - 2) * (p : ℤ) * (∑ i ∈ Finset.Ico 1 p, (i : ℤ) ^ (p - 3)) := by
  have hodd : Odd p := hp.eq_two_or_odd'.resolve_left (by omega)
  obtain ⟨N, hN⟩ : ∃ N, N = p - 5 := ⟨_, rfl⟩
  have hNe : Even N := by rcases hodd with ⟨r, hr⟩; exact ⟨r - 2, by omega⟩
  obtain ⟨M, hM⟩ : ∃ M, M = p - 7 := ⟨_, rfl⟩
  have hMe : Even M := by rcases hodd with ⟨r, hr⟩; exact ⟨r - 3, by omega⟩
  have h1 := refl p N hNe
  have h2 := refl p M hMe
  rw [show M + 3 = N + 1 by omega, show M + 2 = N by omega] at h2
  have hSN : (p : ℤ) ∣ S p N := S_dvd hp (by omega) (by omega)
  -- p² ∣ S (N + 1)
  have hS1 : (p : ℤ) ^ 2 ∣ S p (N + 1) := by
    have a : (p : ℤ) ^ 2 ∣ 2 * S p (N + 1) := by
      have t1 : (p : ℤ) ^ 2 ∣ ((N + 1 : ℕ) : ℤ) * p * S p N := by
        obtain ⟨c, hc⟩ := hSN; exact ⟨(N + 1 : ℕ) * c, by rw [hc]; ring⟩
      have t2 : (p : ℤ) ^ 2 ∣ ((N + 1).choose 2 : ℕ) * (p : ℤ) ^ 2 * S p (M + 1) :=
        ⟨((N + 1).choose 2 : ℕ) * S p (M + 1), by ring⟩
      have t3 : (p : ℤ) ^ 2 ∣ ((N + 1).choose 3 : ℕ) * (p : ℤ) ^ 3 * S p M :=
        ⟨((N + 1).choose 3 : ℕ) * p * S p M, by ring⟩
      have t4 : (p : ℤ) ^ 2 ∣ (p : ℤ) ^ 4 := pow_dvd_pow _ (by omega)
      have := (t4.trans h2)
      obtain ⟨c, hc⟩ := (dvd_add (dvd_sub (dvd_add this t3) t2) t1)
      exact ⟨c, by linear_combination hc⟩
    have hc : IsCoprime ((p : ℤ) ^ 2) 2 := by
      apply IsCoprime.pow_left
      rw [Int.isCoprime_iff_gcd_eq_one]
      have : Nat.Coprime p 2 := (Nat.coprime_primes hp Nat.prime_two).2 (by omega)
      exact_mod_cast this
    exact hc.dvd_of_dvd_mul_left a
  have t2 : (p : ℤ) ^ 4 ∣ ((N + 3).choose 2 : ℕ) * (p : ℤ) ^ 2 * S p (N + 1) := by
    obtain ⟨c, hc⟩ := hS1; exact ⟨((N + 3).choose 2 : ℕ) * c, by rw [hc]; ring⟩
  have t3 : (p : ℤ) ^ 4 ∣ ((N + 3).choose 3 : ℕ) * (p : ℤ) ^ 3 * S p N := by
    obtain ⟨c, hc⟩ := hSN; exact ⟨((N + 3).choose 3 : ℕ) * c, by rw [hc]; ring⟩
  have := dvd_sub (dvd_add h1 t3) t2
  rw [show p - 2 = N + 3 by omega, show p - 3 = N + 2 by omega]
  have hp2 : (p : ℤ) - 2 = ((N + 3 : ℕ) : ℤ) := by push_cast; omega
  rw [hp2]
  change (p : ℤ) ^ 4 ∣ 2 * S p (N + 3) - ((N + 3 : ℕ) : ℤ) * p * S p (N + 2)
  obtain ⟨c, hc⟩ := this
  exact ⟨c, by linear_combination hc⟩

end Q25A284760H1

theorem OMA.solution : OMA.R_oeis_a284760_R1_H4_R2.H1 := Q25A284760H1.main
