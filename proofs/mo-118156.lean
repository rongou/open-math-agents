import OMAStatements.S_mo_118156
import Mathlib

namespace OMA.MO118156

open OMA.S_mo_118156

open OMA.S_mo_118156

theorem par (x y z : ℤ) (h : x ^ 2 - x * y + y ^ 2 = 2 * z) : Even x ∧ Even y := by
  have hev : Even (x ^ 2 - x * y + y ^ 2) := ⟨z, by rw [h]; ring⟩
  have e2 : (2 : ℕ) ≠ 0 := by norm_num
  simp only [Int.even_add, Int.even_sub, Int.even_mul, Int.even_pow] at hev
  tauto

theorem zf (c d : ℤ) (h : c ^ 2 - c * d + d ^ 2 = 0) : c = 0 ∧ d = 0 := by
  have hd2 : d ^ 2 ≤ 0 := by nlinarith [sq_nonneg (2 * c - d)]
  have hd : d = 0 := (pow_eq_zero_iff two_ne_zero).mp (le_antisymm hd2 (sq_nonneg d))
  subst hd
  have hc : c ^ 2 = 0 := by linarith
  exact ⟨(pow_eq_zero_iff two_ne_zero).mp hc, rfl⟩

theorem desc : ∀ n : ℕ, ∀ a b c d : ℤ, a.natAbs + b.natAbs ≤ n →
    a ^ 2 - a * b + b ^ 2 = 2 * (c ^ 2 - c * d + d ^ 2) → a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  intro n
  induction n with
  | zero =>
    intro a b c d hn h
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst ha
    subst hb
    have hc := zf c d (by linarith)
    exact ⟨rfl, rfl, hc.1, hc.2⟩
  | succ n ih =>
    intro a b c d hn h
    obtain ⟨⟨a', ha⟩, ⟨b', hb⟩⟩ := par a b _ h
    subst ha
    subst hb
    have h' : c ^ 2 - c * d + d ^ 2 = 2 * (a' ^ 2 - a' * b' + b' ^ 2) := by linarith
    obtain ⟨⟨c', hc⟩, ⟨d', hd⟩⟩ := par c d _ h'
    subst hc
    subst hd
    have h'' : a' ^ 2 - a' * b' + b' ^ 2 = 2 * (c' ^ 2 - c' * d' + d' ^ 2) := by linarith
    by_cases hz : a' = 0 ∧ b' = 0
    · obtain ⟨rfl, rfl⟩ := hz
      obtain ⟨rfl, rfl⟩ := zf c' d' (by linarith)
      simp
    · have hm : a'.natAbs + b'.natAbs ≤ n := by omega
      obtain ⟨rfl, rfl, rfl, rfl⟩ := ih a' b' c' d' hm h''
      simp

theorem main' : 
    ∀ a b c d : ℤ,
      a ^ 2 - a * b + b ^ 2 = 2 * (c ^ 2 - c * d + d ^ 2) →
      a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0
    := by
  intro a b c d h
  exact desc (a.natAbs + b.natAbs) a b c d le_rfl h

end OMA.MO118156

theorem OMA.solution : type_of% @OMA.S_mo_118156.main := by
  exact OMA.MO118156.main'
