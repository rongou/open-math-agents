import OMAStatements.S_oeis_a222945

/-!
Credit: @ivillar (PR #10520).
For n ≥ 2 the allowed sums fill the interval [-2n, 2n]. The numbers ending
in 01 form the progression 5, 9, 13, …, indexed here by Nat.nth.
-/

open Finset OMA.S_oeis_a222945

theorem sums_eq (n : ℕ) (hn : 2 ≤ n) : sums n = Icc (-(2*(n:ℤ))) (2*n:ℤ) := by
  ext t
  simp only [sums, mem_image, mem_filter, mem_product, mem_Icc, Prod.exists]
  constructor
  · rintro ⟨x,y,z,⟨⟨hx,hy,hz⟩, hp⟩, rfl⟩
    simp only [← abs_le] at hx hy hz ⊢
    rw [abs_mul,abs_mul] at hp
    have e := abs_add_le (x+y) z
    have e' := abs_add_le x y
    by_cases h : |x| = 0 ∨ |y| = 0 ∨ |z| = 0
    · rcases h with h | h | h <;> omega
    push Not at h
    have := abs_nonneg x
    have := abs_nonneg y
    have := abs_nonneg z
    have A := mul_nonneg (mul_nonneg (show 0≤|x|-1 by omega) (show 0≤|y|-1 by omega))
      (abs_nonneg z)
    have B := mul_nonneg (show 0≤|x|+|y|-2 by omega) (show 0≤|z|-1 by omega)
    linarith only [A,B,e,e',hp,show (2:ℤ)≤n by exact_mod_cast hn]
  · intro ht
    let x := min (max t (-(n:ℤ))) (n:ℤ)
    refine ⟨x, t-x, 0, ⟨⟨?_,?_,by omega⟩,by simp⟩, by omega⟩
    all_goals dsimp [x]; omega

theorem ends_iff (m : ℕ) : endsIn01 m ↔ 5 ≤ m ∧ m % 4 = 1 := by
  rcases lt_or_ge m 2 with h | h
  · interval_cases m <;> unfold endsIn01 <;> decide
  unfold endsIn01
  rw [Nat.digits_def' (by decide) (by omega : 0 < m),
    Nat.digits_def' (by decide) (by omega : 0 < m/2)]
  simp only [List.take_succ_cons, List.take_zero, List.cons.injEq, and_true]
  omega

theorem nth_ends (n : ℕ) : Nat.nth endsIn01 n = 4*n+5 := by
  induction n using Nat.strong_induction_on
  next n ih =>
    rw [Nat.nth_eq_sInf]
    apply IsLeast.csInf_eq
    simp only [ends_iff]
    refine ⟨⟨by omega, fun m hm => by rw [ih m hm]; omega⟩, ?_⟩
    rintro m ⟨hm,h⟩
    by_cases h₀ : n=0
    · omega
    · have hl := h (n-1) (by omega)
      rw [ih _ (by omega)] at hl
      omega

theorem OMA.solution : type_of% @OMA.S_oeis_a222945.main := by
  intro n hn
  rw [a, sums_eq n hn, Int.card_Icc, A004766, nth_ends]
  omega
