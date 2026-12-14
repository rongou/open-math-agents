import OMAReductions.R_OeisA56777_comesFromPrimeQuadruple_of_a_R2_H1_R1

/-! Bounds for the divisor sum and totient of the two neighbors in the four-divisible case. -/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace OMA.PrimePowerNeighbor

lemma sigma_add_totient (v : ℕ) (hv : v ≠ 0) :
    2 * v ≤ σ 1 v + v.totient := by
  have h := Nat.sum_totient v
  rw [← Nat.cons_self_properDivisors hv, Finset.sum_cons] at h
  have hle : (∑ d ∈ v.properDivisors, d.totient) ≤ ∑ d ∈ v.properDivisors, d :=
    Finset.sum_le_sum fun d _ => d.totient_le
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  omega

lemma sigma_geom (q e : ℕ) (hp : (q + 1).Prime) :
    σ 1 ((q + 1) ^ e) * q + 1 = (q + 1) ^ (e + 1) := by
  rw [sigma_one_apply_prime_pow hp]
  exact geom_sum_mul_add q (e + 1)

lemma eight_multiple_bound (m : ℕ) (hm : 0 < m) (h8 : 8 ∣ m) :
    15 * m ≤ 4 * σ 1 m + 15 * m.totient := by
  let f := m.factorization 2
  let v := m / 2 ^ f
  have hfac : 2 ^ f * v = m := Nat.mul_div_cancel' (Nat.ordProj_dvd m 2)
  have hc : (2 ^ f).Coprime v := (Nat.coprime_ordCompl Nat.prime_two hm.ne').pow_left f
  have hv : v ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hfac
    omega
  have hf : 3 ≤ f := (Nat.prime_two.pow_dvd_iff_le_factorization hm.ne').mp h8
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hf
  rw [hk] at hfac hc
  have hφ : (2 ^ (k + 3) : ℕ).totient = 4 * 2 ^ k := by
    calc
      _ = 2 ^ (k + 2) * (2 - 1) := Nat.totient_prime_pow_succ Nat.prime_two (k + 2)
      _ = _ := by rw [pow_add]; ring
  have hσ : 15 * 2 ^ k ≤ σ 1 (2 ^ (k + 3)) := by
    have h := sigma_geom 1 (k + 3) Nat.prime_two
    change σ 1 (2 ^ (k + 3)) * 1 + 1 = 2 ^ ((k + 3) + 1) at h
    rw [show 2 ^ ((k + 3) + 1) = 2 ^ k * 16 by rw [Nat.add_assoc k 3 1, pow_add]; rfl] at h
    have : 0 < (2 : ℕ) ^ k := by positivity
    omega
  have hmul := Nat.mul_le_mul_right (σ 1 v) hσ
  rw [← hfac, Nat.totient_mul hc, isMultiplicative_sigma.map_mul_of_coprime hc, hφ]
  calc
    15 * (2 ^ (k + 3) * v) = 60 * (2 ^ k * (2 * v)) := by rw [pow_add]; ring
    _ ≤ 60 * (2 ^ k * (σ 1 v + v.totient)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (sigma_add_totient v hv))
    _ ≤ _ := by linarith only [hmul]

lemma candidate_bound {p e : ℕ} (hp : p = 7 ∨ p = 11) (he : 5 ≤ e) :
    4 * (σ 1 (4 * p ^ e) + 12) + 15 * (4 * p ^ e).totient < 15 * (4 * p ^ e) := by
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := Nat.exists_eq_add_of_le' (by omega)
  have hprime : p.Prime := by rcases hp with rfl | rfl <;> decide
  have hc : Nat.Coprime 4 (p ^ (k + 1)) :=
    (show Nat.Coprime 4 p by rcases hp with rfl | rfl <;> decide).pow_right _
  have hgeom : σ 1 (p ^ (k + 1)) * (p - 1) + 1 = p ^ ((k + 1) + 1) := by
    cases p with
    | zero => simp at hprime
    | succ q => exact sigma_geom q (k + 1) hprime
  have hpow : p ^ 1 ≤ p ^ k := Nat.pow_le_pow_right hprime.pos (by omega)
  rw [pow_one] at hpow
  rw [Nat.totient_mul hc, isMultiplicative_sigma.map_mul_of_coprime hc,
    show Nat.totient 4 = 2 by decide, show σ 1 4 = 7 by decide,
    Nat.totient_prime_pow_succ hprime]
  rcases hp with rfl | rfl <;> simp only [pow_succ, Nat.reduceSub] at hgeom ⊢ <;> omega

end OMA.PrimePowerNeighbor

theorem OMA.solution : OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R2_H1_R1.H1 := by
  intro n e hA _ he hshape
  obtain ⟨_, hn, hφ, hσ⟩ := hA
  have exclude_pair {l m p : ℕ} (hp : p = 7 ∨ p = 11) (hl : l = 4 * p ^ e)
      (hm : 0 < m) (hgap : m = l + 12 ∨ l = m + 12)
      (hbal : l.totient + m = m.totient + l) (hs : σ 1 m ≤ σ 1 l + 12) : False := by
    have hodd : Odd (p ^ e) :=
      (show Odd p by rcases hp with rfl | rfl <;> decide).pow
    obtain ⟨u, hu⟩ := hodd
    have h8 : 8 ∣ m := by rcases hgap with h | h <;> omega
    have hlow := PrimePowerNeighbor.eight_multiple_bound m hm h8
    have hhigh := PrimePowerNeighbor.candidate_bound hp he
    rw [← hl] at hhigh
    omega
  rcases hshape with h | h | h
  · exact exclude_pair (m := n + 12) (Or.inl rfl) h (by omega) (Or.inl rfl) (by omega) (by omega)
  · exact exclude_pair (m := n) (Or.inl rfl) h (by omega) (Or.inr rfl) (by omega) (by omega)
  · exact exclude_pair (m := n + 12) (Or.inr rfl) h (by omega) (Or.inl rfl) (by omega) (by omega)
