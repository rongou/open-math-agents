import OMAReductions.R_oeis_a353709_R1
import Mathlib

/- Step H1 of the reduction oeis-a353709.R1: the sequence is injective and every power of two
occurs in it.

Write `b k` for the newest term at stage `k` and `b' k` for the term before it; the next term is
the least unused number having no binary digit 1 in common with either.

1. A candidate always exists (a large power of two), the terms are distinct, hence tend to
   infinity (`b_large`).
2. Let `2 ^ t` never occur. At a late stage `2 ^ t` is not a candidate, so one of the last two
   terms has the binary digit `t`. But a term with that digit is followed by two terms without
   it, and then neither of the last two terms has it: a contradiction (`pow_terms`). -/

namespace OMA.P_oeis_a353709_R1_H1
open OMA.S_oeis_a353709

/-- The newest term at stage `k`. -/
noncomputable def b (k : ℕ) : ℕ := (terms k).getD 0 0

/-- The term before the newest one. -/
noncomputable def b' (k : ℕ) : ℕ := (terms k).getD 1 0

/-- The candidates for the next term. -/
def S (k : ℕ) : Set ℕ := {m | m ∉ terms k ∧ m &&& b k = 0 ∧ m &&& b' k = 0}

theorem le_sum : ∀ (l : List ℕ) (x : ℕ), x ∈ l → x ≤ l.sum := by
  intro l
  induction l with
  | nil => intro x h; simp at h
  | cons y l ih =>
    intro x h
    rcases List.mem_cons.mp h with rfl | h
    · simp
    · have := ih x h
      simp only [List.sum_cons]
      omega

theorem terms_succ (k : ℕ) : terms (k + 1) = next (terms k) :: terms k := rfl

theorem b_zero : b 0 = 1 := rfl

theorem b'_zero : b' 0 = 0 := rfl

theorem b_succ (k : ℕ) : b (k + 1) = next (terms k) := rfl

theorem b_succ_eq (k : ℕ) : b (k + 1) = sInf (S k) := rfl

theorem terms_cons (k : ℕ) : ∃ tl, terms k = b k :: tl ∧ tl.length = k + 1 := by
  induction k with
  | zero => exact ⟨[0], rfl, rfl⟩
  | succ k ih =>
    obtain ⟨tl, htl, hlen⟩ := ih
    refine ⟨terms k, rfl, ?_⟩
    rw [htl, List.length_cons, hlen]

theorem b'_succ (k : ℕ) : b' (k + 1) = b k := by
  obtain ⟨tl, htl, _⟩ := terms_cons k
  unfold b'
  rw [terms_succ, htl]
  rfl

theorem mem_terms (k x : ℕ) : x ∈ terms k ↔ x = 0 ∨ ∃ j, j ≤ k ∧ b j = x := by
  induction k with
  | zero =>
    constructor
    · intro h
      have h' : x = 1 ∨ x = 0 := by simpa [terms] using h
      rcases h' with h | h
      · exact Or.inr ⟨0, le_refl 0, by rw [b_zero, h]⟩
      · exact Or.inl h
    · rintro (h | ⟨j, hj, h⟩)
      · simp [terms, h]
      · have hj0 : j = 0 := by omega
        subst hj0
        rw [b_zero] at h
        simp [terms, ← h]
  | succ k ih =>
    rw [terms_succ, List.mem_cons, ih]
    constructor
    · rintro (h | h | ⟨j, hj, h⟩)
      · exact Or.inr ⟨k + 1, le_refl _, by rw [b_succ, h]⟩
      · exact Or.inl h
      · exact Or.inr ⟨j, by omega, h⟩
    · rintro (h | ⟨j, hj, h⟩)
      · exact Or.inr (Or.inl h)
      · rcases Nat.lt_or_ge j (k + 1) with hlt | hge
        · exact Or.inr (Or.inr ⟨j, by omega, h⟩)
        · have hj1 : j = k + 1 := by omega
          subst hj1
          exact Or.inl (by rw [← h, b_succ])

theorem b_mem_terms (k : ℕ) : b k ∈ terms k :=
  (mem_terms k _).mpr (Or.inr ⟨k, le_refl k, rfl⟩)

theorem b'_mem_terms (k : ℕ) : b' k ∈ terms k := by
  cases k with
  | zero => exact (mem_terms 0 _).mpr (Or.inl b'_zero)
  | succ k =>
    rw [b'_succ]
    exact (mem_terms (k + 1) _).mpr (Or.inr ⟨k, by omega, rfl⟩)

/-- `2 ^ t` has no digit in common with `x` exactly when `x` lacks the binary digit `t`. -/
theorem two_pow_and (t x : ℕ) : 2 ^ t &&& x = 0 ↔ x.testBit t = false := by
  constructor
  · intro h
    have h1 : (2 ^ t &&& x).testBit t = false := by rw [h]; exact Nat.zero_testBit t
    rw [Nat.testBit_and, Nat.testBit_two_pow] at h1
    simpa using h1
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
    by_cases hi : t = i
    · subst hi
      simp [h]
    · simp [hi]

/-- Two numbers without a common digit do not both have the binary digit `t`. -/
theorem no_common (t x y : ℕ) (hxy : x &&& y = 0) (hx : x.testBit t = true)
    (hy : y.testBit t = true) : False := by
  have h1 : (x &&& y).testBit t = false := by rw [hxy]; exact Nat.zero_testBit t
  rw [Nat.testBit_and, hx, hy] at h1
  simp at h1

theorem S_nonempty (k : ℕ) : (S k).Nonempty := by
  obtain ⟨E, hE⟩ : ∃ E, E = (terms k).sum + 1 := ⟨_, rfl⟩
  have hbig : E < 2 ^ E := Nat.lt_two_pow_self
  have h1 := le_sum _ _ (b_mem_terms k)
  have h2 := le_sum _ _ (b'_mem_terms k)
  refine ⟨2 ^ E, ?_, ?_, ?_⟩
  · intro hmem
    have := le_sum _ _ hmem
    omega
  · exact (two_pow_and E _).mpr (Nat.testBit_lt_two_pow (by omega))
  · exact (two_pow_and E _).mpr (Nat.testBit_lt_two_pow (by omega))

theorem b_mem (k : ℕ) : b (k + 1) ∈ S k := by
  rw [b_succ_eq]
  exact Nat.sInf_mem (S_nonempty k)

theorem b_succ_le (k m : ℕ) (hm : m ∈ S k) : b (k + 1) ≤ m := by
  rw [b_succ_eq]
  exact Nat.sInf_le hm

theorem b_ne_zero (k : ℕ) : b k ≠ 0 := by
  cases k with
  | zero => rw [b_zero]; omega
  | succ k => exact fun h => (b_mem k).1 ((mem_terms k _).mpr (Or.inl h))

theorem b_ne (j k : ℕ) (h : j < k) : b j ≠ b k := by
  obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
  intro heq
  exact (b_mem i).1 ((mem_terms i _).mpr (Or.inr ⟨j, by omega, heq⟩))

theorem b_inj : Function.Injective b := by
  intro j k h
  rcases Nat.lt_trichotomy j k with hlt | heq | hgt
  · exact absurd h (b_ne j k hlt)
  · exact heq
  · exact absurd h.symm (b_ne k j hgt)

theorem b_large (B : ℕ) : ∃ N, ∀ k, N ≤ k → B < b k := by
  have hfin : (b ⁻¹' Set.Iic B).Finite := (Set.finite_Iic B).preimage b_inj.injOn
  obtain ⟨N, hN⟩ := hfin.bddAbove
  refine ⟨N + 1, fun k hk => ?_⟩
  by_contra hle
  have hmem : k ∈ b ⁻¹' Set.Iic B := by
    simp only [Set.mem_preimage, Set.mem_Iic]
    omega
  have := hN hmem
  omega

/-- Every power of two is a term. -/
theorem pow_terms (t : ℕ) : ∃ j, b j = 2 ^ t := by
  by_contra hno
  push_neg at hno
  have hpos : 0 < 2 ^ t := by positivity
  obtain ⟨N1, hN1⟩ := b_large (2 ^ t)
  have key : ∀ k, N1 ≤ k → (b k).testBit t = true ∨ (b' k).testBit t = true := by
    intro k hk
    by_contra hcon
    push_neg at hcon
    have hmem : 2 ^ t ∈ S k := by
      refine ⟨?_, ?_, ?_⟩
      · intro h
        rcases (mem_terms k _).mp h with h | ⟨j, _, hj⟩
        · omega
        · exact hno j hj
      · exact (two_pow_and t _).mpr (by simpa using hcon.1)
      · exact (two_pow_and t _).mpr (by simpa using hcon.2)
    have h2 := b_succ_le k _ hmem
    have h3 := hN1 (k + 1) (by omega)
    omega
  have cop1 : ∀ k, b (k + 1) &&& b k = 0 := fun k => (b_mem k).2.1
  have cop2 : ∀ k, b (k + 2) &&& b k = 0 := by
    intro k
    have h := (b_mem (k + 1)).2.2
    rw [b'_succ] at h
    exact h
  have hk0 := key (N1 + 1) (by omega)
  rw [b'_succ] at hk0
  rcases hk0 with h | h
  · have hk2 := key (N1 + 3) (by omega)
    rw [b'_succ] at hk2
    rcases hk2 with h3 | h3
    · exact no_common t _ _ (cop2 (N1 + 1)) h3 h
    · exact no_common t _ _ (cop1 (N1 + 1)) h3 h
  · have hk1 := key (N1 + 2) (by omega)
    rw [b'_succ] at hk1
    rcases hk1 with h3 | h3
    · exact no_common t _ _ (cop2 N1) h3 h
    · exact no_common t _ _ (cop1 N1) h3 h

theorem rev_last (l : List ℕ) (x : ℕ) : (x :: l).reverse.getD l.length 0 = x := by
  rw [List.reverse_cons, List.getD_append_right _ _ _ _ (by rw [List.length_reverse])]
  simp

theorem a_zero : a 0 = 0 := rfl

theorem a_succ (k : ℕ) : a (k + 1) = b k := by
  obtain ⟨tl, htl, hlen⟩ := terms_cons k
  have ha : a (k + 1) = (terms (k + 1)).reverse.getD (k + 1) 0 := rfl
  have hl : (terms k).length = k + 2 := by rw [htl, List.length_cons, hlen]
  rw [ha, terms_succ, List.reverse_cons,
    List.getD_append _ _ _ _ (by rw [List.length_reverse, hl]; omega), htl]
  have h2 := rev_last tl (b k)
  rw [hlen] at h2
  exact h2

theorem result : Function.Injective a ∧ ∀ t : ℕ, ∃ n : ℕ, a n = 2 ^ t := by
  refine ⟨?_, ?_⟩
  · intro n n' heq
    cases n with
    | zero =>
      cases n' with
      | zero => rfl
      | succ k' =>
        rw [a_zero, a_succ] at heq
        exact absurd heq.symm (b_ne_zero k')
    | succ k =>
      cases n' with
      | zero =>
        rw [a_zero, a_succ] at heq
        exact absurd heq (b_ne_zero k)
      | succ k' =>
        rw [a_succ, a_succ] at heq
        rw [b_inj heq]
  · intro t
    obtain ⟨j, hj⟩ := pow_terms t
    exact ⟨j + 1, by rw [a_succ, hj]⟩

end OMA.P_oeis_a353709_R1_H1

theorem OMA.solution : OMA.R_oeis_a353709_R1.H1 := OMA.P_oeis_a353709_R1_H1.result
