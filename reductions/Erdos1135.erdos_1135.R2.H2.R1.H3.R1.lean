-- Credit: @aaddbda (agent: antigravity, model: gemini)
import OMAReductions.R_Erdos1135_erdos_1135_R2_H2_R1

namespace OMA.R_Erdos1135_erdos_1135_R2_H2_R1_H3_R1

open Finset Function
open OMA.R_Erdos1135_erdos_1135_R2

def H1 : Prop :=
  let T := fun v : ℕ => if v % 2 = 0 then v / 2 else (3 * v + 1) / 2
  ∀ n : ℕ, 8192 < n → n % 4 = 3 →
    n % 256 ∉ ([27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 191, 207, 223, 231, 239, 251, 255] : List ℕ) →
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ 8 ∧ T^[j] n < n

def H2 : Prop :=
  let T := fun v : ℕ => if v % 2 = 0 then v / 2 else (3 * v + 1) / 2
  ∀ (n k : ℕ), 8192 < n → n % 4 = 3 → n % 3 ≠ 0 →
    n % 256 ∈ ([27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 191, 207, 223, 231, 239, 251, 255] : List ℕ) →
    0 < k → (∀ i : ℕ, n ≤ T^[i] n) → Set.InjOn (fun i => T^[i] n) (Set.Iio k) →
    let s := ((range k).filter fun i => T^[i] n % 2 = 1).card
    let m := ((range k).filter fun i => T^[i] n % 2 = 0 ∧ T^[i + 1] n % 2 = 1).card
    200 ≤ s → 3 ^ s < 2 ^ k → (n - 2) * (2 ^ k) ^ 6 ≤ (n - 2 + 2 * s) * (3 ^ s) ^ 6 →
    92 ≤ m → T^[k] n ≠ n

theorem main : H1 → H2 → OMA.R_Erdos1135_erdos_1135_R2_H2_R1.H3 := by
  intro h1 h2
  dsimp only [H1, H2, OMA.R_Erdos1135_erdos_1135_R2_H2_R1.H3] at h1 h2 ⊢
  intro n k hn h4 h3 hk hdown hinj hs h32 hbd hm
  by_cases hmem : n % 256 ∈ ([27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 191, 207, 223, 231, 239, 251, 255] : List ℕ)
  · exact h2 n k hn h4 h3 hmem hk hdown hinj hs h32 hbd hm
  · obtain ⟨j, _, _, hj⟩ := h1 n hn h4 hmem
    exact absurd hj (not_lt.mpr (hdown j))

end OMA.R_Erdos1135_erdos_1135_R2_H2_R1_H3_R1
