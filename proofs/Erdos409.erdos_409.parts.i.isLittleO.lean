import FormalConjectures.ErdosProblems.«409»

open Nat Function Real
/-!
Erdős 409 (`isLittleO`): the prime-hitting time `c n` of `n ↦ φ(n) + 1` satisfies
`c n ^ 2 ≤ 16 * n` (via `φ(p * q) + q ≤ p * q` for prime `p = n.minFac`), hence `c n = o(n)`.
-/

namespace Erdos409Sqrt

lemma totient_add_quot_le (p q : ℕ) (hp : p.Prime) : (p * q).totient + q ≤ p * q := by
  induction q using Nat.strong_induction_on with | _ q ih =>
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · simp
    by_cases hd : p ∣ q
    · obtain ⟨r, rfl⟩ := hd
      rw [totient_mul_of_prime_of_dvd hp (dvd_mul_right p r), ← mul_add]
      exact mul_le_mul_left p (ih r (by nlinarith [hp.two_le]))
    · rw [totient_mul_of_prime_of_not_dvd hp hd]
      have := mul_le_mul_left (p - 1) (totient_le q)
      have := hp.pos; nlinarith [show (p - 1 + 1) * q = p * q by rw [Nat.sub_add_cancel this]]

lemma exists_iter_prime (n : ℕ) (hn : 0 < n) :
    ∃ i, i * i ≤ 16 * n ∧ ((fun x => x.totient + 1)^[i] n).Prime := by
  induction n using Nat.strong_induction_on with | _ n ih =>
    by_cases hp : n.Prime
    · exact ⟨0, by omega, by simpa using hp⟩
    by_cases h1 : n = 1
    · subst h1; exact ⟨1, by decide, by decide⟩
    have hpp := minFac_prime h1
    obtain ⟨k, hk⟩ : n.minFac ∣ n := minFac_dvd n
    have hsq := minFac_sq_le_self hn hp
    have hb : n.totient + k ≤ n := by rw [hk]; exact totient_add_quot_le n.minFac k hpp
    have hp2 := hpp.two_le
    have hpk : n.minFac ≤ k := by nlinarith
    have hnk : n ≤ k * k := by nlinarith
    by_cases hk3 : k < 3
    · have : n = 4 := by nlinarith
      subst this; exact ⟨1, by decide, by decide⟩
    · obtain ⟨j, hj, hjp⟩ := ih (n.totient + 1) (by omega) (by omega)
      refine ⟨j + 1, ?_, by rwa [iterate_succ_apply]⟩
      have : j ≤ 4 * k := by nlinarith
      nlinarith

end Erdos409Sqrt

def OMA.answer : ℕ → ℝ := Nat.cast

theorem OMA.solution : Erdos409.erdos_409.parts.i.isLittleO.answer = OMA.answer →
    type_of% @Erdos409.erdos_409.parts.i.isLittleO := by
  intro hans c h; rw [hans, Asymptotics.isLittleO_iff]
  intro ε hε
  filter_upwards [Filter.eventually_ge_atTop (⌈16 / ε ^ 2⌉₊ + 1)] with n hn
  obtain ⟨i, hi, hip⟩ := Erdos409Sqrt.exists_iter_prime n (by omega)
  have hle := (h n (by omega)).2 hip
  have hsq : (c n : ℝ) ^ 2 ≤ 16 * n := by
    exact_mod_cast (by rw [sq]; exact (Nat.mul_le_mul hle hle).trans hi)
  have h16 : 16 ≤ n * ε ^ 2 := (div_le_iff₀ (sq_pos_of_pos hε)).1 <|
    (le_ceil (16 / ε ^ 2)).trans (by exact_mod_cast (by omega))
  simp only [OMA.answer, norm_eq_abs, abs_of_nonneg (cast_nonneg (α := ℝ) _)]
  nlinarith [mul_pos hε (show (0 : ℝ) < n by exact_mod_cast (show 0 < n by omega))]
