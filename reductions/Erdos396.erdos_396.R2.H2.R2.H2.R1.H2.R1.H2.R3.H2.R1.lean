import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R1_H2_R3
import Mathlib

-- Source: reductions/Erdos396.erdos_396.R2.H2.R2.H2.R1.H2.R1.H2.R3.lean

namespace OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R1_H2_R3_H2_R1

open Finset

/-- Uniformly in the depth `N ≥ 3`, a fixed positive fraction of the windows passing the
square-root test have a high cofactor digit at every prime `p > B` with `p ^ 2 ≤ x < p ^ N`. -/
def H1 : Prop := by
  classical
  exact ∀ k D : ℕ, 0 < D → ∃ C : ℕ, 0 < C ∧ ∀ N : ℕ, 3 ≤ N → ∃ B₀ : ℕ,
    ∀ B : ℕ, B₀ ≤ B → 2 * k + 2 ≤ B →
    ∀ M : ℕ, k + 1 < M → (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T →
      let G := (range T).filter fun t => ∀ i ≤ k, ∀ p : ℕ,
        p.Prime → B < p → p ∣ M * (t + 1) - 1 - i →
        p ^ 2 ≤ 2 * (M * (t + 1) - 1 - i)
      T ≤ D * G.card → ∃ S ⊆ G, G.card ≤ C * S.card ∧
        ∀ t ∈ S, ∀ i ≤ k, ∀ p : ℕ, p.Prime → B < p →
          let x := M * (t + 1) - 1 - i
          p ∣ x → p ^ 2 ≤ x → x < p ^ N → ∃ a : ℕ, p ≤ 2 * (x / p ^ (a + 1) % p)

/-- For any `E > 0` some depth `N ≥ 3` makes the windows failing the high-digit test at a
deep prime divisor (`p ^ N ≤ x`) at most a `1 / E` fraction of the square-root family. -/
def H2 : Prop := by
  classical
  exact ∀ k D : ℕ, 0 < D → ∀ E : ℕ, 0 < E → ∃ N B₀ : ℕ, 3 ≤ N ∧
    ∀ B : ℕ, B₀ ≤ B → 2 * k + 2 ≤ B →
    ∀ M : ℕ, k + 1 < M → (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T →
      let G := (range T).filter fun t => ∀ i ≤ k, ∀ p : ℕ,
        p.Prime → B < p → p ∣ M * (t + 1) - 1 - i →
        p ^ 2 ≤ 2 * (M * (t + 1) - 1 - i)
      T ≤ D * G.card → ∃ L ⊆ G, E * L.card ≤ G.card ∧
        ∀ t ∈ G, t ∉ L → ∀ i ≤ k, ∀ p : ℕ, p.Prime → B < p →
          let x := M * (t + 1) - 1 - i
          p ∣ x → p ^ N ≤ x → ∃ a : ℕ, p ≤ 2 * (x / p ^ (a + 1) % p)

private lemma first_digit_of_sq {p x : ℕ} (hp : 0 < p) (hdvd : p ∣ x)
    (hlt : x < p ^ 2) (hle : p ^ 2 ≤ 2 * x) :
    p ≤ 2 * (x / p ^ (0 + 1) % p) := by
  obtain ⟨q, rfl⟩ := hdvd
  have hq : p * q / p ^ (0 + 1) = q := by
    rw [Nat.zero_add, pow_one, Nat.mul_div_cancel_left q hp]
  rw [hq]
  have hqp : q < p := by
    by_contra h
    have h : p ≤ q := le_of_not_gt h
    have h1 := Nat.mul_le_mul_left p h
    rw [pow_two] at hlt
    omega
  rw [Nat.mod_eq_of_lt hqp]
  have h' : p * p ≤ p * (2 * q) := by
    calc p * p = p ^ 2 := (pow_two p).symm
      _ ≤ 2 * (p * q) := hle
      _ = p * (2 * q) := by ring
  exact Nat.le_of_mul_le_mul_left h' hp

private lemma card_bound {α : Type*} [DecidableEq α] (G S L : Finset α) (C : ℕ)
    (hS : G.card ≤ C * S.card) (hL : 2 * C * L.card ≤ G.card) :
    G.card ≤ 2 * C * (S \ L).card := by
  have h1 : S.card ≤ (S \ L).card + L.card := by
    calc S.card ≤ (S \ L ∪ L).card := by
          refine Finset.card_le_card fun u hu => ?_
          by_cases h : u ∈ L
          · exact Finset.mem_union_right _ h
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨hu, h⟩)
      _ ≤ (S \ L).card + L.card := Finset.card_union_le _ _
  have h2 : C * S.card ≤ C * ((S \ L).card + L.card) := Nat.mul_le_mul (le_refl C) h1
  linarith only [hS, hL, h2]

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R1_H2_R3.H2 := by
  classical
  intro hH1 hH2 k D hD
  obtain ⟨C, hC, hC1⟩ := hH1 k D hD
  obtain ⟨N, B₂, hN, hB₂⟩ := hH2 k D hD (2 * C) (by omega)
  obtain ⟨B₁, hB₁⟩ := hC1 N hN
  refine ⟨2 * C, max B₁ B₂, by omega, ?_⟩
  intro B hB hkB M hM hMs
  obtain ⟨T₁, hT₁⟩ := hB₁ B (max_le_iff.1 hB).1 hkB M hM hMs
  obtain ⟨T₂, hT₂⟩ := hB₂ B (max_le_iff.1 hB).2 hkB M hM hMs
  refine ⟨max T₁ T₂, ?_⟩
  intro T hT
  have h1 := hT₁ T (max_le_iff.1 hT).1
  have h2 := hT₂ T (max_le_iff.1 hT).2
  intro G hTG
  obtain ⟨S, hSG, hSc, hSd⟩ := h1 hTG
  obtain ⟨L, _hLG, hLc, hLd⟩ := h2 hTG
  refine ⟨S \ L, fun u hu => hSG (Finset.mem_sdiff.1 hu).1,
    card_bound _ S L C hSc hLc, ?_⟩
  intro t ht i hi p hp hBp x hdvd hsq
  obtain ⟨htS, htL⟩ := Finset.mem_sdiff.1 ht
  rcases lt_or_ge x (p ^ 2) with hlt | hge
  · exact ⟨0, first_digit_of_sq hp.pos hdvd hlt hsq⟩
  · rcases lt_or_ge x (p ^ N) with hN' | hN'
    · exact hSd t htS i hi p hp hBp hdvd hge hN'
    · exact hLd t (hSG htS) htL i hi p hp hBp hdvd hN'

end OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R1_H2_R3_H2_R1
