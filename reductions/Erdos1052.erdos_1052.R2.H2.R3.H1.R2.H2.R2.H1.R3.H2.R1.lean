import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H2_R2_H1_R3
import Mathlib

/-!
# Two-adic budget for the prime set S

Reduction of the step `Erdos1052.erdos_1052.R2.H2.R3.H1.R2.H2.R2.H1.R3.H2`.

`H1` (proved in a companion pull request) is the two-adic budget lemma: if `0 < a`, `c` is odd,
every `s ∈ S` is a prime not dividing `2 ^ a * c`, and `u * ∏ (1 + s) = 2 * (2 ^ a * c) * ∏ s`
for some `u`, then `S.card ≤ a + 1`. Each `s ∈ S` is odd, so `2 ^ S.card` divides
`∏ (1 + s)`, while the right side is `2 ^ (a + 1)` times an odd number.

`H2` is the step itself with the extra premise `S.card ≤ a + 1`; `main` discharges that premise
with `H1`.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H2_R2_H1_R3_H2_R1



def H1 : Prop :=
  ∀ a c : ℕ, ∀ S : Finset ℕ, 0 < a → Odd c →
    (∀ s ∈ S, s.Prime ∧ ¬ s ∣ 2 ^ a * c) → ∀ u : ℕ,
    u * (∏ s ∈ S, (1 + s)) = (2 * (2 ^ a * c)) * ∏ s ∈ S, s → S.card ≤ a + 1

def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ L : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      S.card ≤ a + 1 →
      (S.filter (fun p => p % 4 = 3)).card + S.card ≤ a + 1 →
      ∀ p ∈ S, c + 1 < p → p ∣ 2 ^ a + 1 → 2 ^ (a.factorization 2 + 1) ∣ p - 1 →
        let M := S.filter (fun q => 3 < q ∧ ordCompl[2] (1 + q) = 1 ∧ q ∣ 1 + p)
        (∏ q ∈ M, q) ∣ 1 + p → M.card ^ 2 + 2 * M.card ≤ a + 1 →
        M.card ≤ L

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H2_R2_H1_R3.H2 := by
  intro h1 h2 c hc hc2 
  obtain ⟨L, hB⟩ := h2 c hc hc2 
  refine ⟨L, fun a S => ?_⟩
  intro l0 l1 x0 x1 x2 x3 x4
  exact hB a S x0 x1 x2 x3 x4 (h1 a c S (by omega) hc x3 _ x4)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H2_R2_H1_R3_H2_R1
