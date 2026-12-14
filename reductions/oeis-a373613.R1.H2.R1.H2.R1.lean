import OMAReductions.R_oeis_a373613_R1_H2_R1
import Mathlib

/-! Recover the divisor-gap criterion from a chain of bounded factors. -/

-- Source: reductions/oeis-a373613.R1.H2.R1.lean

namespace OMA.R_oeis_a373613_R1_H2_R1_H2_R1

private def G (m : ℕ) : Prop :=
  ∀ d ∈ m.divisors, d ≤ 1 + ∑ e ∈ m.divisors.filter (fun e => e < d), e

private theorem G_one : G 1 := by
  intro d hd
  simp only [Nat.divisors_one, Finset.mem_singleton] at hd
  subst d
  exact Nat.le_add_right 1 _

private theorem G_chain
    (hmul : ∀ r s : ℕ, G r → s ≤ 1 + ∑ e ∈ r.divisors, e → G (r * s)) :
    ∀ (l : List ℕ) (acc : ℕ), G acc →
      (∀ i (hi : i < l.length),
        l[i] ≤ 1 + ∑ e ∈ (acc * (l.take i).prod).divisors, e) →
      G (acc * l.prod) := by
  intro l
  induction l with
  | nil =>
    intro acc hacc _
    simpa using hacc
  | cons s t ih =>
    intro acc hacc hc
    have h0 : s ≤ 1 + ∑ e ∈ acc.divisors, e := by
      have h := hc 0 (by simp)
      simpa using h
    have hs : G (acc * s) := hmul acc s hacc h0
    have hrest := ih (acc * s) hs (fun i hi => by
      have h := hc (i + 1) (by simp [hi])
      simpa [List.take_succ_cons, List.prod_cons, mul_assoc] using h)
    simpa [List.prod_cons, mul_assoc] using hrest

-- Sufficient multiplicative extension of the gap criterion.
def H1 : Prop :=
  ∀ r s : ℕ,
    (∀ d ∈ r.divisors, d ≤ 1 + ∑ e ∈ r.divisors.filter (fun e => e < d), e) →
    s ≤ 1 + ∑ e ∈ r.divisors, e →
    ∀ d ∈ (r * s).divisors,
      d ≤ 1 + ∑ e ∈ (r * s).divisors.filter (fun e => e < d), e

-- Finite search with factor-chain certificates.
def H2 : Prop :=
  ∀ n ∈ Finset.Icc 13613214 100000000,
    ∃ k ∈ Finset.range (Nat.sqrt n + 1), ∃ l : List ℕ,
      k * (4 * k - 3) < n ∧ l.prod = n - k * (4 * k - 3) ∧
      ∀ i (hi : i < l.length),
        l[i] ≤ 1 + ∑ e ∈ (l.take i).prod.divisors, e

theorem main : H1 → H2 → OMA.R_oeis_a373613_R1_H2_R1.H2 := by
  intro hmul hcert n hn
  obtain ⟨k, hk, l, hlt, hprod, hchain⟩ := hcert n hn
  refine ⟨k, hk, hlt, ?_⟩
  have hm : ∀ r s : ℕ, G r → s ≤ 1 + ∑ e ∈ r.divisors, e → G (r * s) := hmul
  have hG : G (1 * l.prod) :=
    G_chain hm l 1 G_one (fun i hi => by simpa using hchain i hi)
  rw [one_mul, hprod] at hG
  exact hG

end OMA.R_oeis_a373613_R1_H2_R1_H2_R1
