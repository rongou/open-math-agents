import OMAReductions.R_Erdos940_erdos_940_variants_three_powerful_R2_H3_R1_H2_R1
import Mathlib

namespace Erdos940BridgeH1

theorem full_sq_cube (a b : ℕ) : Nat.Full 2 (a ^ 2 * b ^ 3) := by
  intro p hp
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hpd : p ∣ a ^ 2 * b ^ 3 := Nat.dvd_of_mem_primeFactors hp
  rcases (Nat.Prime.dvd_mul hpp).mp hpd with h | h
  · have ha : p ∣ a := hpp.dvd_of_dvd_pow h
    exact Dvd.dvd.mul_right (pow_dvd_pow_of_dvd ha 2) _
  · have hb : p ∣ b := hpp.dvd_of_dvd_pow h
    have h3 : p ^ 2 ∣ b ^ 3 :=
      (pow_dvd_pow p (by norm_num : 2 ≤ 3)).trans (pow_dvd_pow_of_dvd hb 3)
    exact Dvd.dvd.mul_left h3 _

theorem witness (x y z : ℕ) (a₁ b₁ a₂ b₂ a₃ b₃ : ℕ)
    (hx : x = a₁ ^ 2 * b₁ ^ 3) (hy : y = a₂ ^ 2 * b₂ ^ 3) (hz : z = a₃ ^ 2 * b₃ ^ 3) :
    ∃ S : Multiset ℕ, Multiset.card S ≤ 3 ∧ (∀ t ∈ S, Nat.Full 2 t) ∧ x + y + z = S.sum := by
  refine ⟨x ::ₘ y ::ₘ {z}, ?_, ?_, ?_⟩
  · simp
  · intro t ht
    simp only [Multiset.mem_cons, Multiset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · rw [hx]; exact full_sq_cube _ _
    · rw [hy]; exact full_sq_cube _ _
    · rw [hz]; exact full_sq_cube _ _
  · simp only [Multiset.sum_cons, Multiset.sum_singleton]
    ring

end Erdos940BridgeH1

theorem OMA.solution : OMA.R_Erdos940_erdos_940_variants_three_powerful_R2_H3_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos940_erdos_940_variants_three_powerful_R2_H3_R1_H2_R1.H1
  intro h2
  dsimp only
  intro s p hs hp hs8 hp8 hnR
  have hnot : ∀ a₁ b₁ a₂ b₂ a₃ b₃ : ℕ,
      a₁ ^ 2 * b₁ ^ 3 + a₂ ^ 2 * b₂ ^ 3 + a₃ ^ 2 * b₃ ^ 3 ≠ s * p ^ 2 := by
    intro a₁ b₁ a₂ b₂ a₃ b₃ heq
    apply hnR
    obtain ⟨S, hS1, hS2, hS3⟩ := Erdos940BridgeH1.witness _ _ _ a₁ b₁ a₂ b₂ a₃ b₃ rfl rfl rfl
    exact ⟨S, hS1, hS2, by rw [← heq, hS3]⟩
  obtain ⟨e, a₁, b₁, a₂, b₂, a₃, b₃, heq⟩ := h2 s p hs hp hs8 hp8 hnot
  obtain ⟨S, hS1, hS2, hS3⟩ := Erdos940BridgeH1.witness _ _ _ a₁ b₁ a₂ b₂ a₃ b₃ rfl rfl rfl
  exact ⟨e, S, hS1, hS2, by rw [← heq, hS3]⟩
