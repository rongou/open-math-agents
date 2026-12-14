import OMAReductions.R_oeis_a336344_R1_H2_R2_H2_R1
import Mathlib

/-! Affine continued-fraction witnesses for the eight residue classes modulo 256. -/

-- Credit: @josephabickel for the continued-fraction certificate method in the parent reduction.

open OMA.S_oeis_a336344
open OMA.R_oeis_a336344_R1 (terminal prepend)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private lemma family34 (t : ℕ) :
    1 ≤ (128 * t + 269) ∧ (128 * t + 269) ≤ (256 * t + 546) ∧ Nat.gcd (256 * t + 546) (128 * t + 269) = 1 ∧
    cfLen ((256 * t + 546) ^ 2) ((128 * t + 269) ^ 2) = 2 * cfLen (256 * t + 546) (128 * t + 269) := by
  have small₀ := terminal 2 (by decide)
  have small₁ := prepend 1 (by omega) small₀
  have small₂ := prepend 1 (by omega) small₁
  have small₃ := prepend 1 (by omega) small₂
  have small₄ := prepend (16 * t + 33) (by omega) small₃
  have small₅ := prepend 2 (by omega) small₄
  have square₀ := terminal 6 (by decide)
  have square₁ := prepend 1 (by omega) square₀
  have square₂ := prepend 2 (by omega) square₁
  have square₃ := prepend 1 (by omega) square₂
  have square₄ := prepend 4 (by omega) square₃
  have square₅ := prepend (1 * t + 1) (by omega) square₄
  have square₆ := prepend 1 (by omega) square₅
  have square₇ := prepend 9 (by omega) square₆
  have square₈ := prepend 1 (by omega) square₇
  have square₉ := prepend 2 (by omega) square₈
  have square₁₀ := prepend (4 * t + 8) (by omega) square₉
  have square₁₁ := prepend 4 (by omega) square₁₀
  have hsmall : cfLen (256 * t + 546) (128 * t + 269) = 6 := by
    have h := small₅.2.2.2
    ring_nf at h ⊢
    exact h
  have hsquare : cfLen ((256 * t + 546) ^ 2) ((128 * t + 269) ^ 2) = 12 := by
    have h := square₁₁.2.2.2
    ring_nf at h ⊢
    exact h
  refine ⟨by omega, by omega, ?_, by rw [hsmall, hsquare]⟩
  have h := small₅.2.2.1
  ring_nf at h ⊢
  exact h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private lemma family114 (t : ℕ) :
    1 ≤ (128 * t + 181) ∧ (128 * t + 181) ≤ (256 * t + 370) ∧ Nat.gcd (256 * t + 370) (128 * t + 181) = 1 ∧
    cfLen ((256 * t + 370) ^ 2) ((128 * t + 181) ^ 2) = 2 * cfLen (256 * t + 370) (128 * t + 181) := by
  have small₀ := terminal 2 (by decide)
  have small₁ := prepend 1 (by omega) small₀
  have small₂ := prepend 1 (by omega) small₁
  have small₃ := prepend 1 (by omega) small₂
  have small₄ := prepend (16 * t + 22) (by omega) small₃
  have small₅ := prepend 2 (by omega) small₄
  have square₀ := terminal 11 (by decide)
  have square₁ := prepend 1 (by omega) square₀
  have square₂ := prepend 1 (by omega) square₁
  have square₃ := prepend 1 (by omega) square₂
  have square₄ := prepend 3 (by omega) square₃
  have square₅ := prepend (1 * t + 1) (by omega) square₄
  have square₆ := prepend 6 (by omega) square₅
  have square₇ := prepend 2 (by omega) square₆
  have square₈ := prepend 1 (by omega) square₇
  have square₉ := prepend 1 (by omega) square₈
  have square₁₀ := prepend (4 * t + 5) (by omega) square₉
  have square₁₁ := prepend 4 (by omega) square₁₀
  have hsmall : cfLen (256 * t + 370) (128 * t + 181) = 6 := by
    have h := small₅.2.2.2
    ring_nf at h ⊢
    exact h
  have hsquare : cfLen ((256 * t + 370) ^ 2) ((128 * t + 181) ^ 2) = 12 := by
    have h := square₁₁.2.2.2
    ring_nf at h ⊢
    exact h
  refine ⟨by omega, by omega, ?_, by rw [hsmall, hsquare]⟩
  have h := small₅.2.2.1
  ring_nf at h ⊢
  exact h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private lemma family130 (t : ℕ) :
    1 ≤ (128 * t + 189) ∧ (128 * t + 189) ≤ (256 * t + 386) ∧ Nat.gcd (256 * t + 386) (128 * t + 189) = 1 ∧
    cfLen ((256 * t + 386) ^ 2) ((128 * t + 189) ^ 2) = 2 * cfLen (256 * t + 386) (128 * t + 189) := by
  have small₀ := terminal 2 (by decide)
  have small₁ := prepend 1 (by omega) small₀
  have small₂ := prepend 1 (by omega) small₁
  have small₃ := prepend 1 (by omega) small₂
  have small₄ := prepend (16 * t + 23) (by omega) small₃
  have small₅ := prepend 2 (by omega) small₄
  have square₀ := terminal 3 (by decide)
  have square₁ := prepend 1 (by omega) square₀
  have square₂ := prepend 1 (by omega) square₁
  have square₃ := prepend 1 (by omega) square₂
  have square₄ := prepend 11 (by omega) square₃
  have square₅ := prepend (1 * t + 1) (by omega) square₄
  have square₆ := prepend 2 (by omega) square₅
  have square₇ := prepend 2 (by omega) square₆
  have square₈ := prepend 5 (by omega) square₇
  have square₉ := prepend 1 (by omega) square₈
  have square₁₀ := prepend (4 * t + 5) (by omega) square₉
  have square₁₁ := prepend 4 (by omega) square₁₀
  have hsmall : cfLen (256 * t + 386) (128 * t + 189) = 6 := by
    have h := small₅.2.2.2
    ring_nf at h ⊢
    exact h
  have hsquare : cfLen ((256 * t + 386) ^ 2) ((128 * t + 189) ^ 2) = 12 := by
    have h := square₁₁.2.2.2
    ring_nf at h ⊢
    exact h
  refine ⟨by omega, by omega, ?_, by rw [hsmall, hsquare]⟩
  have h := small₅.2.2.1
  ring_nf at h ⊢
  exact h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private lemma family146 (t : ℕ) :
    1 ≤ (128 * t + 325) ∧ (128 * t + 325) ≤ (256 * t + 658) ∧ Nat.gcd (256 * t + 658) (128 * t + 325) = 1 ∧
    cfLen ((256 * t + 658) ^ 2) ((128 * t + 325) ^ 2) = 2 * cfLen (256 * t + 658) (128 * t + 325) := by
  have small₀ := terminal 2 (by decide)
  have small₁ := prepend 1 (by omega) small₀
  have small₂ := prepend 1 (by omega) small₁
  have small₃ := prepend 1 (by omega) small₂
  have small₄ := prepend (16 * t + 40) (by omega) small₃
  have small₅ := prepend 2 (by omega) small₄
  have square₀ := terminal 2 (by decide)
  have square₁ := prepend 5 (by omega) square₀
  have square₂ := prepend 1 (by omega) square₁
  have square₃ := prepend 8 (by omega) square₂
  have square₄ := prepend 1 (by omega) square₃
  have square₅ := prepend (1 * t + 1) (by omega) square₄
  have square₆ := prepend 1 (by omega) square₅
  have square₇ := prepend 1 (by omega) square₆
  have square₈ := prepend 1 (by omega) square₇
  have square₉ := prepend 10 (by omega) square₈
  have square₁₀ := prepend (4 * t + 10) (by omega) square₉
  have square₁₁ := prepend 4 (by omega) square₁₀
  have hsmall : cfLen (256 * t + 658) (128 * t + 325) = 6 := by
    have h := small₅.2.2.2
    ring_nf at h ⊢
    exact h
  have hsquare : cfLen ((256 * t + 658) ^ 2) ((128 * t + 325) ^ 2) = 12 := by
    have h := square₁₁.2.2.2
    ring_nf at h ⊢
    exact h
  refine ⟨by omega, by omega, ?_, by rw [hsmall, hsquare]⟩
  have h := small₅.2.2.1
  ring_nf at h ⊢
  exact h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private lemma family210 (t : ℕ) :
    1 ≤ (128 * t + 229) ∧ (128 * t + 229) ≤ (256 * t + 466) ∧ Nat.gcd (256 * t + 466) (128 * t + 229) = 1 ∧
    cfLen ((256 * t + 466) ^ 2) ((128 * t + 229) ^ 2) = 2 * cfLen (256 * t + 466) (128 * t + 229) := by
  have small₀ := terminal 2 (by decide)
  have small₁ := prepend 1 (by omega) small₀
  have small₂ := prepend 1 (by omega) small₁
  have small₃ := prepend 1 (by omega) small₂
  have small₄ := prepend (16 * t + 28) (by omega) small₃
  have small₅ := prepend 2 (by omega) small₄
  have square₀ := terminal 4 (by decide)
  have square₁ := prepend 1 (by omega) square₀
  have square₂ := prepend 2 (by omega) square₁
  have square₃ := prepend 1 (by omega) square₂
  have square₄ := prepend 6 (by omega) square₃
  have square₅ := prepend (1 * t + 1) (by omega) square₄
  have square₆ := prepend 1 (by omega) square₅
  have square₇ := prepend 1 (by omega) square₆
  have square₈ := prepend 1 (by omega) square₇
  have square₉ := prepend 10 (by omega) square₈
  have square₁₀ := prepend (4 * t + 7) (by omega) square₉
  have square₁₁ := prepend 4 (by omega) square₁₀
  have hsmall : cfLen (256 * t + 466) (128 * t + 229) = 6 := by
    have h := small₅.2.2.2
    ring_nf at h ⊢
    exact h
  have hsquare : cfLen ((256 * t + 466) ^ 2) ((128 * t + 229) ^ 2) = 12 := by
    have h := square₁₁.2.2.2
    ring_nf at h ⊢
    exact h
  refine ⟨by omega, by omega, ?_, by rw [hsmall, hsquare]⟩
  have h := small₅.2.2.1
  ring_nf at h ⊢
  exact h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private lemma family226 (t : ℕ) :
    1 ≤ (128 * t + 245) ∧ (128 * t + 245) ≤ (256 * t + 482) ∧ Nat.gcd (256 * t + 482) (128 * t + 245) = 1 ∧
    cfLen ((256 * t + 482) ^ 2) ((128 * t + 245) ^ 2) = 2 * cfLen (256 * t + 482) (128 * t + 245) := by
  have small₀ := terminal 2 (by decide)
  have small₁ := prepend 1 (by omega) small₀
  have small₂ := prepend 1 (by omega) small₁
  have small₃ := prepend 1 (by omega) small₂
  have small₄ := prepend (16 * t + 29) (by omega) small₃
  have small₅ := prepend 1 (by omega) small₄
  have small₆ := prepend 1 (by omega) small₅
  have square₀ := terminal 7 (by decide)
  have square₁ := prepend 1 (by omega) square₀
  have square₂ := prepend 1 (by omega) square₁
  have square₃ := prepend 8 (by omega) square₂
  have square₄ := prepend (1 * t + 1) (by omega) square₃
  have square₅ := prepend 1 (by omega) square₄
  have square₆ := prepend 3 (by omega) square₅
  have square₇ := prepend 1 (by omega) square₆
  have square₈ := prepend 1 (by omega) square₇
  have square₉ := prepend 2 (by omega) square₈
  have square₁₀ := prepend 1 (by omega) square₉
  have square₁₁ := prepend (4 * t + 6) (by omega) square₁₀
  have square₁₂ := prepend 1 (by omega) square₁₁
  have square₁₃ := prepend 3 (by omega) square₁₂
  have hsmall : cfLen (256 * t + 482) (128 * t + 245) = 7 := by
    have h := small₆.2.2.2
    ring_nf at h ⊢
    exact h
  have hsquare : cfLen ((256 * t + 482) ^ 2) ((128 * t + 245) ^ 2) = 14 := by
    have h := square₁₃.2.2.2
    ring_nf at h ⊢
    exact h
  refine ⟨by omega, by omega, ?_, by rw [hsmall, hsquare]⟩
  have h := small₆.2.2.1
  ring_nf at h ⊢
  exact h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private lemma family62 (t : ℕ) :
    1 ≤ (128 * t + 291) ∧ (128 * t + 291) ≤ (256 * t + 574) ∧ Nat.gcd (256 * t + 574) (128 * t + 291) = 1 ∧
    cfLen ((256 * t + 574) ^ 2) ((128 * t + 291) ^ 2) = 2 * cfLen (256 * t + 574) (128 * t + 291) := by
  have small₀ := terminal 2 (by decide)
  have small₁ := prepend 1 (by omega) small₀
  have small₂ := prepend 2 (by omega) small₁
  have small₃ := prepend (16 * t + 35) (by omega) small₂
  have small₄ := prepend 1 (by omega) small₃
  have small₅ := prepend 1 (by omega) small₄
  have square₀ := terminal 42 (by decide)
  have square₁ := prepend 1 (by omega) square₀
  have square₂ := prepend 1 (by omega) square₁
  have square₃ := prepend 1 (by omega) square₂
  have square₄ := prepend (1 * t + 1) (by omega) square₃
  have square₅ := prepend 1 (by omega) square₄
  have square₆ := prepend 1 (by omega) square₅
  have square₇ := prepend 2 (by omega) square₆
  have square₈ := prepend 6 (by omega) square₇
  have square₉ := prepend (4 * t + 8) (by omega) square₈
  have square₁₀ := prepend 1 (by omega) square₉
  have square₁₁ := prepend 3 (by omega) square₁₀
  have hsmall : cfLen (256 * t + 574) (128 * t + 291) = 6 := by
    have h := small₅.2.2.2
    ring_nf at h ⊢
    exact h
  have hsquare : cfLen ((256 * t + 574) ^ 2) ((128 * t + 291) ^ 2) = 12 := by
    have h := square₁₁.2.2.2
    ring_nf at h ⊢
    exact h
  refine ⟨by omega, by omega, ?_, by rw [hsmall, hsquare]⟩
  have h := small₅.2.2.1
  ring_nf at h ⊢
  exact h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private lemma family190 (t : ℕ) :
    1 ≤ (128 * t + 219) ∧ (128 * t + 219) ≤ (256 * t + 446) ∧ Nat.gcd (256 * t + 446) (128 * t + 219) = 1 ∧
    cfLen ((256 * t + 446) ^ 2) ((128 * t + 219) ^ 2) = 2 * cfLen (256 * t + 446) (128 * t + 219) := by
  have small₀ := terminal 2 (by decide)
  have small₁ := prepend 1 (by omega) small₀
  have small₂ := prepend 2 (by omega) small₁
  have small₃ := prepend (16 * t + 27) (by omega) small₂
  have small₄ := prepend 2 (by omega) small₃
  have square₀ := terminal 128 (by decide)
  have square₁ := prepend (1 * t + 1) (by omega) square₀
  have square₂ := prepend 1 (by omega) square₁
  have square₃ := prepend 2 (by omega) square₂
  have square₄ := prepend 1 (by omega) square₃
  have square₅ := prepend 1 (by omega) square₄
  have square₆ := prepend 3 (by omega) square₅
  have square₇ := prepend 1 (by omega) square₆
  have square₈ := prepend (4 * t + 6) (by omega) square₇
  have square₉ := prepend 4 (by omega) square₈
  have hsmall : cfLen (256 * t + 446) (128 * t + 219) = 5 := by
    have h := small₄.2.2.2
    ring_nf at h ⊢
    exact h
  have hsquare : cfLen ((256 * t + 446) ^ 2) ((128 * t + 219) ^ 2) = 10 := by
    have h := square₉.2.2.2
    ring_nf at h ⊢
    exact h
  refine ⟨by omega, by omega, ?_, by rw [hsmall, hsquare]⟩
  have h := small₄.2.2.1
  ring_nf at h ⊢
  exact h

theorem OMA.solution : OMA.R_oeis_a336344_R1_H2_R2_H2_R1.H1 := by
  intro n hn ⟨w, hw, hmod⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change n % 256 = 34 at hmod
    by_cases ht : 2 ≤ n / 256
    · have he : n = 256 * (n / 256 - 2) + 546 := by omega
      generalize n / 256 - 2 = t at he
      rw [he]
      exact ⟨128 * t + 269, family34 t⟩
    · have he : n = 290 := by omega
      subst n
      exact ⟨39, by decide, by decide, by decide, by norm_num [cfLen]⟩
  · change n % 256 = 114 at hmod
    by_cases ht : 1 ≤ n / 256
    · have he : n = 256 * (n / 256 - 1) + 370 := by omega
      generalize n / 256 - 1 = t at he
      rw [he]
      exact ⟨128 * t + 181, family114 t⟩
    · have he : n = 114 := by omega
      subst n
      exact ⟨37, by decide, by decide, by decide, by norm_num [cfLen]⟩
  · change n % 256 = 130 at hmod
    by_cases ht : 1 ≤ n / 256
    · have he : n = 256 * (n / 256 - 1) + 386 := by omega
      generalize n / 256 - 1 = t at he
      rw [he]
      exact ⟨128 * t + 189, family130 t⟩
    · have he : n = 130 := by omega
      subst n
      exact ⟨3, by decide, by decide, by decide, by norm_num [cfLen]⟩
  · change n % 256 = 146 at hmod
    by_cases ht : 2 ≤ n / 256
    · have he : n = 256 * (n / 256 - 2) + 658 := by omega
      generalize n / 256 - 2 = t at he
      rw [he]
      exact ⟨128 * t + 325, family146 t⟩
    · have he : n = 146 ∨ n = 402 := by omega
      rcases he with rfl | rfl
      · exact ⟨23, by decide, by decide, by decide, by norm_num [cfLen]⟩
      · exact ⟨23, by decide, by decide, by decide, by norm_num [cfLen]⟩
  · change n % 256 = 210 at hmod
    by_cases ht : 1 ≤ n / 256
    · have he : n = 256 * (n / 256 - 1) + 466 := by omega
      generalize n / 256 - 1 = t at he
      rw [he]
      exact ⟨128 * t + 229, family210 t⟩
    · have he : n = 210 := by omega
      subst n
      exact ⟨13, by decide, by decide, by decide, by norm_num [cfLen]⟩
  · change n % 256 = 226 at hmod
    by_cases ht : 1 ≤ n / 256
    · have he : n = 256 * (n / 256 - 1) + 482 := by omega
      generalize n / 256 - 1 = t at he
      rw [he]
      exact ⟨128 * t + 245, family226 t⟩
    · have he : n = 226 := by omega
      subst n
      exact ⟨29, by decide, by decide, by decide, by norm_num [cfLen]⟩
  · change n % 256 = 62 at hmod
    by_cases ht : 2 ≤ n / 256
    · have he : n = 256 * (n / 256 - 2) + 574 := by omega
      generalize n / 256 - 2 = t at he
      rw [he]
      exact ⟨128 * t + 291, family62 t⟩
    · have he : n = 318 := by omega
      subst n
      exact ⟨35, by decide, by decide, by decide, by norm_num [cfLen]⟩
  · change n % 256 = 190 at hmod
    by_cases ht : 1 ≤ n / 256
    · have he : n = 256 * (n / 256 - 1) + 446 := by omega
      generalize n / 256 - 1 = t at he
      rw [he]
      exact ⟨128 * t + 219, family190 t⟩
    · have he : n = 190 := by omega
      subst n
      exact ⟨17, by decide, by decide, by decide, by norm_num [cfLen]⟩
