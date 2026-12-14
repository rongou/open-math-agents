import OMAStatements.S_mo_242701
import Mathlib
-- Credit: @pankajarm
namespace OMA.X186w1B

open Polynomial

theorem absIntCast {R : Type} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] (c : ℤ) :
    |(c : R)| = ((c.natAbs : ℕ) : R) := by
  rw [← Int.cast_abs, Int.abs_eq_natAbs]; simp

theorem lowerBound {R : Type} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (a : R) (ha : ∀ n : ℕ, (n : R) < a) :
    ∀ n : ℕ, ∀ P : Polynomial ℤ, P.natDegree ≤ n → P ≠ 0 →
      1 ≤ |Polynomial.eval₂ (Int.castRingHom R) a P| := by
  intro n
  induction n with
  | zero =>
    intro P hP hP0
    rw [Polynomial.eq_C_of_natDegree_le_zero hP] at hP0 ⊢
    rw [eval₂_C]
    have hc : P.coeff 0 ≠ 0 := by
      intro h; apply hP0; rw [h, map_zero]
    simp only [eq_intCast]
    rw [absIntCast]
    have : 1 ≤ (P.coeff 0).natAbs := Int.natAbs_pos.mpr hc
    exact_mod_cast this
  | succ n ih =>
    intro P hP hP0
    have hdec := Polynomial.divX_mul_X_add P
    by_cases hq : P.divX = 0
    · rw [hq, zero_mul, zero_add] at hdec
      rw [← hdec] at hP0 ⊢
      rw [eval₂_C]
      have hc : P.coeff 0 ≠ 0 := by
        intro h; apply hP0; rw [h, map_zero]
      simp only [eq_intCast]
      rw [absIntCast]
      have : 1 ≤ (P.coeff 0).natAbs := Int.natAbs_pos.mpr hc
      exact_mod_cast this
    · have hdeg : P.divX.natDegree ≤ n := by
        rw [Polynomial.natDegree_divX_eq_natDegree_tsub_one]; omega
      have hq1 := ih P.divX hdeg hq
      rw [← hdec, eval₂_add, eval₂_mul, eval₂_X, eval₂_C]
      simp only [eq_intCast]
      set q := Polynomial.eval₂ (Int.castRingHom R) a P.divX
      set c : ℤ := P.coeff 0
      have hca := ha (c.natAbs + 1)
      have hcabs := absIntCast (R := R) c
      have ha0 : 0 ≤ a := le_trans (by exact_mod_cast Nat.zero_le 0) (ha 0).le
      have h1 : a ≤ |q * a| := by
        rw [abs_mul, abs_of_nonneg ha0]
        nlinarith
      have h2 : |q * a| - |(c : R)| ≤ |q * a + c| := by
        have := abs_add_le (q * a + c) (-(c : R))
        rw [add_neg_cancel_right, abs_neg] at this
        linarith
      push_cast at hca
      linarith

theorem partOne' {R : Type} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (a : R) (ha : ∀ n : ℕ, (n : R) < a) (P : Polynomial ℤ)
    (hP : Polynomial.eval₂ (Int.castRingHom R) a P = 0) : P = 0 := by
  by_contra h
  have := lowerBound a ha P.natDegree P le_rfl h
  rw [hP, abs_zero] at this
  linarith

theorem partTwo' {R : Type} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (hdisc : ∀ x : R, 0 < x → 1 ≤ x)
    (a : R) (ha : ∀ n : ℕ, (n : R) < a) (d : ℕ) (hd : 2 ≤ d) :
        ∃ M' : Set R,
          (∀ x ∈ M', 0 ≤ x) ∧
          0 ∈ M' ∧ 1 ∈ M' ∧
          (∀ x ∈ M', ∀ y ∈ M', x + y ∈ M' ∧ x * y ∈ M') ∧
          (∀ x ∈ M', ∀ y ∈ M', x ≤ y → ∃ z ∈ M', x + z = y) ∧
          (∀ x ∈ M', x = 0 ∨ ∃ y ∈ M', y + 1 = x) ∧
          (∀ n : ℕ, (n : R) ∈ M') ∧
          a ∉ M' ∧
          (∃ b ∈ M', a < b) := by
  let ev : Polynomial ℤ → R := fun Q => Polynomial.eval₂ (Int.castRingHom R) a (expand ℤ d Q)
  have ev_add : ∀ P Q, ev (P + Q) = ev P + ev Q := by
    intro P Q; simp only [ev, map_add, eval₂_add]
  have ev_mul : ∀ P Q, ev (P * Q) = ev P * ev Q := by
    intro P Q; simp only [ev, map_mul, eval₂_mul]
  have ev_sub : ∀ P Q, ev (P - Q) = ev P - ev Q := by
    intro P Q; simp only [ev, map_sub, eval₂_sub]
  have ev_C : ∀ c : ℤ, ev (C c) = (c : R) := by
    intro c; show eval₂ (Int.castRingHom R) a (expand ℤ d (C c)) = _; rw [expand_C, eval₂_C]; exact eq_intCast _ c
  refine ⟨{x | 0 ≤ x ∧ ∃ Q, ev Q = x}, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx; exact hx.1
  · exact ⟨le_rfl, 0, by simpa using ev_C 0⟩
  · exact ⟨zero_le_one, 1, by simpa using ev_C 1⟩
  · rintro x ⟨hx, P, rfl⟩ y ⟨hy, Q, rfl⟩
    exact ⟨⟨add_nonneg hx hy, P + Q, ev_add P Q⟩, ⟨mul_nonneg hx hy, P * Q, ev_mul P Q⟩⟩
  · rintro x ⟨hx, P, rfl⟩ y ⟨hy, Q, rfl⟩ hxy
    exact ⟨ev Q - ev P, ⟨sub_nonneg.mpr hxy, Q - P, ev_sub Q P⟩, by ring⟩
  · rintro x ⟨hx, P, rfl⟩
    rcases hx.eq_or_lt with h | h
    · left; exact h.symm
    · right
      have h1 := hdisc _ h
      refine ⟨ev P - 1, ⟨sub_nonneg.mpr h1, P - 1, ?_⟩, by ring⟩
      rw [ev_sub]; simpa using congrArg (ev P - ·) (ev_C 1)
  · intro n
    exact ⟨Nat.cast_nonneg n, C (n : ℤ), by rw [ev_C]; push_cast; rfl⟩
  · rintro ⟨_, Q, hQ⟩
    have h0 : Polynomial.eval₂ (Int.castRingHom R) a (expand ℤ d Q - X) = 0 := by
      rw [eval₂_sub, eval₂_X]; exact sub_eq_zero.mpr hQ
    have h1 := partOne' a ha _ h0
    have h2 := congrArg (fun P => Polynomial.coeff P 1) h1
    simp only [coeff_sub, coeff_expand (by omega : 0 < d), coeff_X_one, coeff_zero] at h2
    have hnd : ¬ d ∣ 1 := by
      intro h; have := Nat.le_of_dvd one_pos h; omega
    rw [if_neg hnd] at h2
    norm_num at h2
  · have ha1 : (1 : R) < a := by exact_mod_cast ha 1
    have ha0 : (0 : R) < a := lt_trans one_pos ha1
    refine ⟨a ^ d, ⟨(pow_pos ha0 d).le, X, by simp [ev]⟩, ?_⟩
    calc a = a ^ 1 := (pow_one a).symm
      _ < a ^ d := pow_lt_pow_right₀ ha1 (by omega)

theorem solution' : type_of% @OMA.S_mo_242701.main :=
  ⟨fun a ha P hP => partOne' a ha P hP, fun hdisc a ha d hd => partTwo' hdisc a ha d hd⟩

end OMA.X186w1B

theorem OMA.solution : type_of% @OMA.S_mo_242701.main := OMA.X186w1B.solution'
