import OMAStatements.S_arxiv_2609_09917
import Mathlib

open Finset

namespace OMAaux

/-- Trinomial revision: C(m+k, k) * C(N, m+k) = C(N, m) * C(N-m, k), with m = 2b+1, N = 2a+2b+4. -/
lemma factor (a b k : ℕ) :
    (2 * (b + 1) + k - 1).choose k * (2 * a + 2 * (b + 1) + 2).choose (2 * (b + 1) + k - 1)
      = (2 * a + 2 * (b + 1) + 2).choose (2 * b + 1) * (2 * a + 3).choose k := by
  have h1 : 2 * (b + 1) + k - 1 = (2 * b + 1) + k := by omega
  rw [h1]
  have h2 := Nat.choose_mul (n := 2 * a + 2 * (b + 1) + 2) (k := 2 * b + 1 + k) (s := 2 * b + 1)
    (by omega)
  have h3 : 2 * a + 2 * (b + 1) + 2 - (2 * b + 1) = 2 * a + 3 := by omega
  have h4 : 2 * b + 1 + k - (2 * b + 1) = k := by omega
  rw [h3, h4] at h2
  have h5 : (2 * b + 1 + k).choose k = (2 * b + 1 + k).choose (2 * b + 1) :=
    (Nat.choose_symm_add).symm
  rw [← h2, h5]
  ring

lemma choose_two (n : ℕ) : ((n + 1).choose 2 : ℤ) * 2 = ((n : ℤ) + 1) * n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : (n + 1 + 1).choose 2 = (n + 1).choose 1 + (n + 1).choose 2 :=
      Nat.choose_succ_succ' (n + 1) 1
    rw [h, Nat.choose_one_right]
    push_cast
    linear_combination ih

/-- Closed form of the partial alternating sum (two summations by parts). -/
lemma partial_sum (j : ℕ) : ∀ d n : ℕ, n = j + d →
    (∑ k ∈ range (j + 1), (-1 : ℤ) ^ k * ((n + 3).choose k : ℤ) * ((n + 2 - k).choose 2 : ℤ))
      = (-1) ^ j * (((n + 2).choose j : ℤ) * ((d + 1).choose 2 : ℤ)
          + ((n + 1).choose j : ℤ) * d + (n.choose j : ℤ)) := by
  induction j with
  | zero =>
    intro d n hn
    have hd : d = n := by omega
    subst hd
    have h : (d + 2).choose 2 = (d + 1).choose 1 + (d + 1).choose 2 :=
      Nat.choose_succ_succ' (d + 1) 1
    simp [h]
    ring
  | succ j ih =>
    intro d n hn
    rw [Finset.sum_range_succ, ih (d + 1) n (by omega)]
    have e : n + 2 - (j + 1) = d + 2 := by omega
    rw [e]
    have p1 : (n + 3).choose (j + 1) = (n + 2).choose j + (n + 2).choose (j + 1) :=
      Nat.choose_succ_succ' (n + 2) j
    have p2 : (n + 2).choose (j + 1) = (n + 1).choose j + (n + 1).choose (j + 1) :=
      Nat.choose_succ_succ' (n + 1) j
    have p3 : (n + 1).choose (j + 1) = n.choose j + n.choose (j + 1) :=
      Nat.choose_succ_succ' n j
    have p4 : (d + 1 + 1).choose 2 = (d + 1).choose 1 + (d + 1).choose 2 :=
      Nat.choose_succ_succ' (d + 1) 1
    have e2 : d + 2 = d + 1 + 1 := rfl
    rw [e2, p1, p2, p3, p4, Nat.choose_one_right]
    push_cast
    ring

end OMAaux

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_09917.main := by
  intro a b ha hb
  obtain ⟨b, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
  have hL : (∑ k ∈ range 3,
      ((2 * (b + 1) + k - 1).choose k : ℤ) * ((2 * a + (2 - k)).choose (2 - k) : ℤ) *
        (-1) ^ k * ((2 * a + 2 * (b + 1) + 2).choose (2 * (b + 1) + k - 1) : ℤ))
      = ((2 * a + 2 * (b + 1) + 2).choose (2 * b + 1) : ℤ) := by
    have key : ∀ k ∈ range 3,
        ((2 * (b + 1) + k - 1).choose k : ℤ) * ((2 * a + (2 - k)).choose (2 - k) : ℤ) *
          (-1) ^ k * ((2 * a + 2 * (b + 1) + 2).choose (2 * (b + 1) + k - 1) : ℤ)
        = ((2 * a + 2 * (b + 1) + 2).choose (2 * b + 1) : ℤ) *
          ((-1) ^ k * ((2 * a + 3).choose k : ℤ) * ((2 * a + (2 - k)).choose (2 - k) : ℤ)) := by
      intro k _
      have hz : ((2 * (b + 1) + k - 1).choose k : ℤ) *
          ((2 * a + 2 * (b + 1) + 2).choose (2 * (b + 1) + k - 1) : ℤ)
          = ((2 * a + 2 * (b + 1) + 2).choose (2 * b + 1) : ℤ) * ((2 * a + 3).choose k : ℤ) := by
        exact_mod_cast OMAaux.factor a b k
      linear_combination ((2 * a + (2 - k)).choose (2 - k) : ℤ) * (-1) ^ k * hz
    rw [Finset.sum_congr rfl key, ← Finset.mul_sum]
    have inner : (∑ k ∈ range 3, (-1 : ℤ) ^ k * ((2 * a + 3).choose k : ℤ) *
        ((2 * a + (2 - k)).choose (2 - k) : ℤ)) = 1 := by
      have hx := OMAaux.choose_two (2 * a + 1)
      have hy := OMAaux.choose_two (2 * a + 2)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_zero_right,
        Nat.choose_one_right, Nat.sub_zero, Nat.sub_self, Nat.add_zero, pow_zero, pow_one,
        zero_add, Nat.cast_one, one_mul, mul_one]
      have e1 : 2 - 1 = 1 := rfl
      rw [e1, Nat.choose_one_right]
      push_cast at hx hy ⊢
      linarith
    rw [inner, mul_one]
  have hR : (∑ k ∈ range (2 * a + 1),
      ((2 * (b + 1) + k - 1).choose k : ℤ) * ((2 + (2 * a - k)).choose (2 * a - k) : ℤ) *
        (-1) ^ k * ((2 * a + 2 * (b + 1) + 2).choose (2 * (b + 1) + k - 1) : ℤ))
      = ((2 * a + 2 * (b + 1) + 2).choose (2 * b + 1) : ℤ) := by
    have key : ∀ k ∈ range (2 * a + 1),
        ((2 * (b + 1) + k - 1).choose k : ℤ) * ((2 + (2 * a - k)).choose (2 * a - k) : ℤ) *
          (-1) ^ k * ((2 * a + 2 * (b + 1) + 2).choose (2 * (b + 1) + k - 1) : ℤ)
        = ((2 * a + 2 * (b + 1) + 2).choose (2 * b + 1) : ℤ) *
          ((-1) ^ k * ((2 * a + 3).choose k : ℤ) * ((2 * a + 2 - k).choose 2 : ℤ)) := by
      intro k hk
      have hk1 : k ≤ 2 * a := by
        have := Finset.mem_range.mp hk
        omega
      have hz : ((2 * (b + 1) + k - 1).choose k : ℤ) *
          ((2 * a + 2 * (b + 1) + 2).choose (2 * (b + 1) + k - 1) : ℤ)
          = ((2 * a + 2 * (b + 1) + 2).choose (2 * b + 1) : ℤ) * ((2 * a + 3).choose k : ℤ) := by
        exact_mod_cast OMAaux.factor a b k
      have hs : (2 + (2 * a - k)).choose (2 * a - k) = (2 * a + 2 - k).choose 2 := by
        have e : 2 * a + 2 - k = 2 + (2 * a - k) := by omega
        rw [e]
        exact (Nat.choose_symm_add).symm
      rw [hs]
      linear_combination ((2 * a + 2 - k).choose 2 : ℤ) * (-1) ^ k * hz
    rw [Finset.sum_congr rfl key, ← Finset.mul_sum]
    have inner := OMAaux.partial_sum (2 * a) 0 (2 * a) (by omega)
    have hpow : (-1 : ℤ) ^ (2 * a) = 1 := by
      rw [pow_mul]
      simp
    have h12 : (0 + 1).choose 2 = 0 := by decide
    rw [inner, hpow, h12, Nat.choose_self]
    simp
  rw [hL, hR]
