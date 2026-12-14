import OMAReductions.R_oeis_a394957_R1_H2_R1

-- Reduction oeis-a394957.R1.H2.R1.H1.R1 of step oeis-a394957.R1.H2.R1.H1
-- Credit: @SubLebOw
-- The step lists seven collision shapes (a, a+s, a+k, a+l) of span s = 3 or 4. Proved here: the shapes
-- (3,1,1), (4,1,1), (4,1,2), (4,1,3) have no solution for n > 400 (each is a polynomial equation in n and
-- x = n - 2a - s whose sign is fixed on the admissible range), and neither has (3,2,2) (it has n = 19, a = 4):
-- with t = n^2 + 22n + 9 - x^2 - 4nx the curve reads t (x + 4) = 72n + 24, which pins 270 <= t <= 304 for
-- n > 400, and each such t leaves a quadratic in n with no integer root above 400.
-- Left: the shapes (4,2,3) and (4,3,3), whose curves have real points in the range.

namespace OMA.R_oeis_a394957_R1_H2_R1_H1_R1

def H1 : Prop := ∀ n a : ℕ, 400 < n → a + 4 ≤ n / 2 →
    n.choose a + n.choose (a + 4) = n.choose (a + 2) + n.choose (a + 3) →
    (n = 6 ∨ n = 7 ∨ n = 19 ∨ n = 52 ∨
      ∃ d : ℕ, 4 ≤ d ∧ (n + 4 = d ^ 2 ∨ n + 3 = d ^ 2 ∨ n + 2 = d ^ 2))

def H2 : Prop := ∀ n a : ℕ, 400 < n → a + 4 ≤ n / 2 →
    n.choose a + n.choose (a + 4) = n.choose (a + 3) + n.choose (a + 3) →
    (n = 6 ∨ n = 7 ∨ n = 19 ∨ n = 52 ∨
      ∃ d : ℕ, 4 ≤ d ∧ (n + 4 = d ^ 2 ∨ n + 3 = d ^ 2 ∨ n + 2 = d ^ 2))

lemma eT (n m : ℕ) (hm : m ≤ n) :
    ((n.choose (m + 1) : ℕ) : ℤ) * ((m : ℤ) + 1) = (n.choose m : ℤ) * ((n : ℤ) - m) := by
  have := Nat.choose_succ_right_eq n m
  rw [← Nat.cast_sub hm]; exact_mod_cast this

lemma sh311_poly (n a : ℕ) (ha : a + 3 ≤ n / 2)
    (h : n.choose a + n.choose (a + 3) = n.choose (a + 1) + n.choose (a + 1)) :
    ∃ x : ℤ, 3 ≤ x ∧ x + 3 ≤ (n : ℤ) ∧ (n:ℤ)^2*x - 4*(n:ℤ)^2 + 4*(n:ℤ)*x^2 + 6*(n:ℤ)*x - 16*(n:ℤ) - x^3 + 4*x^2 + 9*x - 12 = 0 := by
  have e0 := eT n a (by omega)
  have e1 : (n.choose (a + 2) : ℤ) * ((a : ℤ) + 2) = (n.choose (a + 1) : ℤ) * ((n : ℤ) - (a + 1)) := by
    have := eT n (a + 1) (by omega); push_cast at this; linear_combination this
  have e2 : (n.choose (a + 3) : ℤ) * ((a : ℤ) + 3) = (n.choose (a + 2) : ℤ) * ((n : ℤ) - (a + 2)) := by
    have := eT n (a + 2) (by omega); push_cast at this; linear_combination this
  have hz : (n.choose a : ℤ) + n.choose (a + 3) = n.choose (a + 1) + n.choose (a + 1) := by exact_mod_cast h
  have hp : (0 : ℤ) < n.choose a := by exact_mod_cast Nat.choose_pos (by omega)
  have hQ : (n.choose a : ℤ) * (2*(a:ℤ)^3 + (a:ℤ)^2*(n:ℤ) + 13*(a:ℤ)^2 - 3*(a:ℤ)*(n:ℤ)^2 - 4*(a:ℤ)*(n:ℤ) + 21*(a:ℤ) + (n:ℤ)^3 - 3*(n:ℤ)^2 - 10*(n:ℤ) + 6) = 0 := by
    linear_combination ((a:ℤ)^3 + 6*(a:ℤ)^2 + 11*(a:ℤ) + 6) * hz - (-(a:ℤ)^2 - 2*(a:ℤ)*(n:ℤ) - 7*(a:ℤ) + (n:ℤ)^2 - 3*(n:ℤ) - 10) * e0 - (-(a:ℤ)^2 + (a:ℤ)*(n:ℤ) - 3*(a:ℤ) + (n:ℤ) - 2) * e1 - ((a:ℤ)^2 + 3*(a:ℤ) + 2) * e2
  have hP := (mul_eq_zero.mp hQ).resolve_left hp.ne'
  refine ⟨(n : ℤ) - 2 * a - 3, by omega, by omega, ?_⟩
  linear_combination (4) * hP

lemma sh411_poly (n a : ℕ) (ha : a + 4 ≤ n / 2)
    (h : n.choose a + n.choose (a + 4) = n.choose (a + 1) + n.choose (a + 1)) :
    ∃ x : ℤ, 4 ≤ x ∧ x + 4 ≤ (n : ℤ) ∧ (n:ℤ)^3*x - 3*(n:ℤ)^3 + 3*(n:ℤ)^2*x^2 + 9*(n:ℤ)^2*x - 18*(n:ℤ)^2 - (n:ℤ)*x^3 + 3*(n:ℤ)*x^2 + 24*(n:ℤ)*x - 24*(n:ℤ) + x^4 - x^3 - 10*x^2 + 16*x = 0 := by
  have e0 := eT n a (by omega)
  have e1 : (n.choose (a + 2) : ℤ) * ((a : ℤ) + 2) = (n.choose (a + 1) : ℤ) * ((n : ℤ) - (a + 1)) := by
    have := eT n (a + 1) (by omega); push_cast at this; linear_combination this
  have e2 : (n.choose (a + 3) : ℤ) * ((a : ℤ) + 3) = (n.choose (a + 2) : ℤ) * ((n : ℤ) - (a + 2)) := by
    have := eT n (a + 2) (by omega); push_cast at this; linear_combination this
  have e3 : (n.choose (a + 4) : ℤ) * ((a : ℤ) + 4) = (n.choose (a + 3) : ℤ) * ((n : ℤ) - (a + 3)) := by
    have := eT n (a + 3) (by omega); push_cast at this; linear_combination this
  have hz : (n.choose a : ℤ) + n.choose (a + 4) = n.choose (a + 1) + n.choose (a + 1) := by exact_mod_cast h
  have hp : (0 : ℤ) < n.choose a := by exact_mod_cast Nat.choose_pos (by omega)
  have hQ : (n.choose a : ℤ) * (4*(a:ℤ)^4 - 6*(a:ℤ)^3*(n:ℤ) + 34*(a:ℤ)^3 + 6*(a:ℤ)^2*(n:ℤ)^2 - 36*(a:ℤ)^2*(n:ℤ) + 98*(a:ℤ)^2 - 4*(a:ℤ)*(n:ℤ)^3 + 18*(a:ℤ)*(n:ℤ)^2 - 74*(a:ℤ)*(n:ℤ) + 104*(a:ℤ) + (n:ℤ)^4 - 6*(n:ℤ)^3 + 11*(n:ℤ)^2 - 54*(n:ℤ) + 24) = 0 := by
    linear_combination ((a:ℤ)^4 + 10*(a:ℤ)^3 + 35*(a:ℤ)^2 + 50*(a:ℤ) + 24) * hz - (-3*(a:ℤ)^3 + 3*(a:ℤ)^2*(n:ℤ) - 24*(a:ℤ)^2 - 3*(a:ℤ)*(n:ℤ)^2 + 12*(a:ℤ)*(n:ℤ) - 63*(a:ℤ) + (n:ℤ)^3 - 6*(n:ℤ)^2 + 11*(n:ℤ) - 54) * e0 - ((a:ℤ)^3 - 2*(a:ℤ)^2*(n:ℤ) + 6*(a:ℤ)^2 + (a:ℤ)*(n:ℤ)^2 - 7*(a:ℤ)*(n:ℤ) + 11*(a:ℤ) + (n:ℤ)^2 - 5*(n:ℤ) + 6) * e1 - (-(a:ℤ)^3 + (a:ℤ)^2*(n:ℤ) - 6*(a:ℤ)^2 + 3*(a:ℤ)*(n:ℤ) - 11*(a:ℤ) + 2*(n:ℤ) - 6) * e2 - ((a:ℤ)^3 + 6*(a:ℤ)^2 + 11*(a:ℤ) + 6) * e3
  have hP := (mul_eq_zero.mp hQ).resolve_left hp.ne'
  refine ⟨(n : ℤ) - 2 * a - 4, by omega, by omega, ?_⟩
  linear_combination (4) * hP

lemma sh412_poly (n a : ℕ) (ha : a + 4 ≤ n / 2)
    (h : n.choose a + n.choose (a + 4) = n.choose (a + 1) + n.choose (a + 2)) :
    ∃ x : ℤ, 4 ≤ x ∧ x + 4 ≤ (n : ℤ) ∧ (n:ℤ)^3*x - 7*(n:ℤ)^3 + 7*(n:ℤ)^2*x^2 + 9*(n:ℤ)^2*x - 46*(n:ℤ)^2 - (n:ℤ)*x^3 + 15*(n:ℤ)*x^2 + 24*(n:ℤ)*x - 80*(n:ℤ) + x^4 - x^3 - 2*x^2 + 16*x - 32 = 0 := by
  have e0 := eT n a (by omega)
  have e1 : (n.choose (a + 2) : ℤ) * ((a : ℤ) + 2) = (n.choose (a + 1) : ℤ) * ((n : ℤ) - (a + 1)) := by
    have := eT n (a + 1) (by omega); push_cast at this; linear_combination this
  have e2 : (n.choose (a + 3) : ℤ) * ((a : ℤ) + 3) = (n.choose (a + 2) : ℤ) * ((n : ℤ) - (a + 2)) := by
    have := eT n (a + 2) (by omega); push_cast at this; linear_combination this
  have e3 : (n.choose (a + 4) : ℤ) * ((a : ℤ) + 4) = (n.choose (a + 3) : ℤ) * ((n : ℤ) - (a + 3)) := by
    have := eT n (a + 3) (by omega); push_cast at this; linear_combination this
  have hz : (n.choose a : ℤ) + n.choose (a + 4) = n.choose (a + 1) + n.choose (a + 2) := by exact_mod_cast h
  have hp : (0 : ℤ) < n.choose a := by exact_mod_cast Nat.choose_pos (by omega)
  have hQ : (n.choose a : ℤ) * (2*(a:ℤ)^4 - 3*(a:ℤ)^3*(n:ℤ) + 17*(a:ℤ)^3 + 5*(a:ℤ)^2*(n:ℤ)^2 - 12*(a:ℤ)^2*(n:ℤ) + 53*(a:ℤ)^2 - 4*(a:ℤ)*(n:ℤ)^3 + 11*(a:ℤ)*(n:ℤ)^2 - 17*(a:ℤ)*(n:ℤ) + 68*(a:ℤ) + (n:ℤ)^4 - 6*(n:ℤ)^3 - (n:ℤ)^2 - 18*(n:ℤ) + 24) = 0 := by
    linear_combination ((a:ℤ)^4 + 10*(a:ℤ)^3 + 35*(a:ℤ)^2 + 50*(a:ℤ) + 24) * hz - (-(a:ℤ)^3 + 2*(a:ℤ)^2*(n:ℤ) - 7*(a:ℤ)^2 - 3*(a:ℤ)*(n:ℤ)^2 + 5*(a:ℤ)*(n:ℤ) - 18*(a:ℤ) + (n:ℤ)^3 - 6*(n:ℤ)^2 - (n:ℤ) - 18) * e0 - (-2*(a:ℤ)^2*(n:ℤ) - 2*(a:ℤ)^2 + (a:ℤ)*(n:ℤ)^2 - 7*(a:ℤ)*(n:ℤ) - 8*(a:ℤ) + (n:ℤ)^2 - 5*(n:ℤ) - 6) * e1 - (-(a:ℤ)^3 + (a:ℤ)^2*(n:ℤ) - 6*(a:ℤ)^2 + 3*(a:ℤ)*(n:ℤ) - 11*(a:ℤ) + 2*(n:ℤ) - 6) * e2 - ((a:ℤ)^3 + 6*(a:ℤ)^2 + 11*(a:ℤ) + 6) * e3
  have hP := (mul_eq_zero.mp hQ).resolve_left hp.ne'
  refine ⟨(n : ℤ) - 2 * a - 4, by omega, by omega, ?_⟩
  linear_combination (8) * hP

lemma sh413_poly (n a : ℕ) (ha : a + 4 ≤ n / 2)
    (h : n.choose a + n.choose (a + 4) = n.choose (a + 1) + n.choose (a + 3)) :
    ∃ x : ℤ, 4 ≤ x ∧ x + 4 ≤ (n : ℤ) ∧ -3*(n:ℤ)^3 + 3*(n:ℤ)^2*x^2 - 18*(n:ℤ)^2 + 3*(n:ℤ)*x^2 - 24*(n:ℤ) + x^4 - 10*x^2 = 0 := by
  have e0 := eT n a (by omega)
  have e1 : (n.choose (a + 2) : ℤ) * ((a : ℤ) + 2) = (n.choose (a + 1) : ℤ) * ((n : ℤ) - (a + 1)) := by
    have := eT n (a + 1) (by omega); push_cast at this; linear_combination this
  have e2 : (n.choose (a + 3) : ℤ) * ((a : ℤ) + 3) = (n.choose (a + 2) : ℤ) * ((n : ℤ) - (a + 2)) := by
    have := eT n (a + 2) (by omega); push_cast at this; linear_combination this
  have e3 : (n.choose (a + 4) : ℤ) * ((a : ℤ) + 4) = (n.choose (a + 3) : ℤ) * ((n : ℤ) - (a + 3)) := by
    have := eT n (a + 3) (by omega); push_cast at this; linear_combination this
  have hz : (n.choose a : ℤ) + n.choose (a + 4) = n.choose (a + 1) + n.choose (a + 3) := by exact_mod_cast h
  have hp : (0 : ℤ) < n.choose a := by exact_mod_cast Nat.choose_pos (by omega)
  have hQ : (n.choose a : ℤ) * (4*(a:ℤ)^4 - 8*(a:ℤ)^3*(n:ℤ) + 32*(a:ℤ)^3 + 9*(a:ℤ)^2*(n:ℤ)^2 - 45*(a:ℤ)^2*(n:ℤ) + 86*(a:ℤ)^2 - 5*(a:ℤ)*(n:ℤ)^3 + 33*(a:ℤ)*(n:ℤ)^2 - 74*(a:ℤ)*(n:ℤ) + 88*(a:ℤ) + (n:ℤ)^4 - 10*(n:ℤ)^3 + 23*(n:ℤ)^2 - 38*(n:ℤ) + 24) = 0 := by
    linear_combination ((a:ℤ)^4 + 10*(a:ℤ)^3 + 35*(a:ℤ)^2 + 50*(a:ℤ) + 24) * hz - (-3*(a:ℤ)^3 + 5*(a:ℤ)^2*(n:ℤ) - 22*(a:ℤ)^2 - 4*(a:ℤ)*(n:ℤ)^2 + 23*(a:ℤ)*(n:ℤ) - 51*(a:ℤ) + (n:ℤ)^3 - 10*(n:ℤ)^2 + 23*(n:ℤ) - 38) * e0 - (2*(a:ℤ)^3 - 3*(a:ℤ)^2*(n:ℤ) + 13*(a:ℤ)^2 + (a:ℤ)*(n:ℤ)^2 - 12*(a:ℤ)*(n:ℤ) + 25*(a:ℤ) + (n:ℤ)^2 - 9*(n:ℤ) + 14) * e1 - (-2*(a:ℤ)^3 + (a:ℤ)^2*(n:ℤ) - 13*(a:ℤ)^2 + 3*(a:ℤ)*(n:ℤ) - 25*(a:ℤ) + 2*(n:ℤ) - 14) * e2 - ((a:ℤ)^3 + 6*(a:ℤ)^2 + 11*(a:ℤ) + 6) * e3
  have hP := (mul_eq_zero.mp hQ).resolve_left hp.ne'
  refine ⟨(n : ℤ) - 2 * a - 4, by omega, by omega, ?_⟩
  linear_combination (4) * hP

lemma c311 (N x : ℤ) (hN : 400 < N) (hx : 3 ≤ x) (hxN : x + 3 ≤ N)
    (h : N^2*x - 4*N^2 + 4*N*x^2 + 6*N*x - 16*N - x^3 + 4*x^2 + 9*x - 12 = 0) : False := by
  rcases eq_or_lt_of_le hx with rfl | hx4
  · nlinarith
  · have hx4 : 4 ≤ x := by omega
    nlinarith [mul_nonneg (sq_nonneg N) (sub_nonneg.mpr hx4), mul_nonneg (sq_nonneg x) (by linarith : (0:ℤ) ≤ 4*N - x),
      mul_pos (by linarith : (0:ℤ) < N) (by linarith : (0:ℤ) < 6*x - 16)]

lemma c411 (N x : ℤ) (hN : 400 < N) (hx : 4 ≤ x) (hxN : x + 4 ≤ N)
    (h : N^3*x - 3*N^3 + 3*N^2*x^2 + 9*N^2*x - 18*N^2 - N*x^3 + 3*N*x^2 + 24*N*x - 24*N + x^4 - x^3 - 10*x^2 + 16*x = 0) :
    False := by
  have h1 : 0 < N^3 * (x - 3) := by
    have : 0 < x - 3 := by linarith
    positivity
  have h2 : 0 ≤ N * x^2 * (3*N - x) := by
    have : 0 ≤ 3*N - x := by linarith
    positivity
  have h3 : 0 < N^2 * (9*x - 18) := by
    have : 0 < 9*x - 18 := by linarith
    positivity
  have h4 : 0 ≤ x^2 * (x - 4) * (x + 3) := by
    have : 0 ≤ x - 4 := by linarith
    have : 0 ≤ x + 3 := by linarith
    positivity
  have h5 : 0 < N * (3*x^2 + 24*x - 24) := by
    have : 0 < 3*x^2 + 24*x - 24 := by nlinarith
    positivity
  nlinarith

lemma c412 (N x : ℤ) (hN : 400 < N) (hx : 4 ≤ x) (hxN : x + 4 ≤ N)
    (h : N^3*x - 7*N^3 + 7*N^2*x^2 + 9*N^2*x - 46*N^2 - N*x^3 + 15*N*x^2 + 24*N*x - 80*N + x^4 - x^3 - 2*x^2 + 16*x - 32 = 0) :
    False := by
  rcases (show x = 4 ∨ x = 5 ∨ x = 6 ∨ 7 ≤ x by omega) with rfl | rfl | rfl | h7
  · nlinarith [sq_nonneg N]
  · nlinarith [sq_nonneg N]
  · nlinarith [sq_nonneg N]
  · have h1 : 0 ≤ N^3 * (x - 7) := by
      have : 0 ≤ x - 7 := by linarith
      positivity
    have h2 : 0 ≤ N * x^2 * (7*N - x) := by
      have : 0 ≤ 7*N - x := by linarith
      positivity
    have h3 : 0 < N^2 * (9*x - 46) := by
      have : 0 < 9*x - 46 := by linarith
      positivity
    have h4 : 0 ≤ x^2 * (x - 7) * (x + 6) := by
      have : 0 ≤ x - 7 := by linarith
      have : 0 ≤ x + 6 := by linarith
      positivity
    have h5 : 0 < N * (15*x^2 + 24*x - 80) := by
      have : 0 < 15*x^2 + 24*x - 80 := by nlinarith
      positivity
    nlinarith

lemma c413 (N x : ℤ) (hN : 400 < N) (hx : 4 ≤ x) (hxN : x + 4 ≤ N)
    (h : -3*N^3 + 3*N^2*x^2 - 18*N^2 + 3*N*x^2 - 24*N + x^4 - 10*x^2 = 0) : False := by
  obtain ⟨Y, hY⟩ : ∃ Y, Y = x^2 := ⟨_, rfl⟩
  have hY0 : 16 ≤ Y := by nlinarith
  have h' : -3*N^3 + 3*N^2*Y - 18*N^2 + 3*N*Y - 24*N + Y^2 - 10*Y = 0 := by
    rw [hY]; linear_combination h
  rcases le_or_gt Y (N + 4) with h1 | h1
  · have a1 : 0 ≤ N^2 * (N + 4 - Y) := by
      have : 0 ≤ N + 4 - Y := by linarith
      positivity
    have a2 : 0 ≤ N * (N + 4 - Y) := by
      have : 0 ≤ N + 4 - Y := by linarith
      positivity
    have a3 : Y^2 ≤ (N + 4)^2 := by nlinarith
    nlinarith
  · have h5 : N + 5 ≤ Y := by omega
    have a1 : 0 ≤ N^2 * (Y - N - 5) := by
      have : 0 ≤ Y - N - 5 := by linarith
      positivity
    have a2 : 0 ≤ N * (Y - N - 5) := by
      have : 0 ≤ Y - N - 5 := by linarith
      positivity
    have a3 : (N + 5) * (N - 5) ≤ Y * (Y - 10) := by nlinarith
    nlinarith

lemma sh322_poly (n a : ℕ) (ha : a + 3 ≤ n / 2)
    (h : n.choose a + n.choose (a + 3) = n.choose (a + 2) + n.choose (a + 2)) :
    ∃ x : ℤ, 3 ≤ x ∧ x + 3 ≤ (n : ℤ) ∧ -(n:ℤ)^2*x - 4*(n:ℤ)^2 + 4*(n:ℤ)*x^2 - 6*(n:ℤ)*x - 16*(n:ℤ) + x^3 + 4*x^2 - 9*x - 12 = 0 := by
  have e0 := eT n a (by omega)
  have e1 : (n.choose (a + 2) : ℤ) * ((a : ℤ) + 2) = (n.choose (a + 1) : ℤ) * ((n : ℤ) - (a + 1)) := by
    have := eT n (a + 1) (by omega); push_cast at this; linear_combination this
  have e2 : (n.choose (a + 3) : ℤ) * ((a : ℤ) + 3) = (n.choose (a + 2) : ℤ) * ((n : ℤ) - (a + 2)) := by
    have := eT n (a + 2) (by omega); push_cast at this; linear_combination this
  have hz : (n.choose a : ℤ) + n.choose (a + 3) = n.choose (a + 2) + n.choose (a + 2) := by exact_mod_cast h
  have hp : (0 : ℤ) < n.choose a := by exact_mod_cast Nat.choose_pos (by omega)
  have hQ : (n.choose a : ℤ) * (-2*(a:ℤ)^3 + 7*(a:ℤ)^2*(n:ℤ) - 5*(a:ℤ)^2 - 5*(a:ℤ)*(n:ℤ)^2 + 20*(a:ℤ)*(n:ℤ) + 3*(a:ℤ) + (n:ℤ)^3 - 9*(n:ℤ)^2 + 8*(n:ℤ) + 6) = 0 := by
    linear_combination ((a:ℤ)^3 + 6*(a:ℤ)^2 + 11*(a:ℤ) + 6) * hz - (3*(a:ℤ)^2 - 4*(a:ℤ)*(n:ℤ) + 11*(a:ℤ) + (n:ℤ)^2 - 9*(n:ℤ) + 8) * e0 - (-3*(a:ℤ)^2 + (a:ℤ)*(n:ℤ) - 11*(a:ℤ) + (n:ℤ) - 8) * e1 - ((a:ℤ)^2 + 3*(a:ℤ) + 2) * e2
  have hP := (mul_eq_zero.mp hQ).resolve_left hp.ne'
  refine ⟨(n : ℤ) - 2 * a - 3, by omega, by omega, ?_⟩
  linear_combination (4) * hP

lemma c322 (N x : ℤ) (hN : 400 < N) (hx : 3 ≤ x) (hxN : x + 3 ≤ N)
    (h : -N^2*x - 4*N^2 + 4*N*x^2 - 6*N*x - 16*N + x^3 + 4*x^2 - 9*x - 12 = 0) : False := by
  obtain ⟨t, ht⟩ : ∃ t : ℤ, t = N^2 + 22*N + 9 - x^2 - 4*N*x := ⟨_, rfl⟩
  have E1 : t * (x + 4) = 72*N + 24 := by rw [ht]; linear_combination (-1 : ℤ) * h
  have tpos : 0 < t := by
    by_contra hc
    simp only [not_lt, not_le] at hc
    nlinarith
  have t7 : 7 * t ≤ 72*N + 24 := by nlinarith
  have tup : t ≤ 304 := by
    by_contra hc
    simp only [not_lt, not_le] at hc
    have hxb : 305 * x ≤ 72*N - 1196 := by nlinarith
    nlinarith [mul_nonneg (by linarith : (0:ℤ) ≤ 72*N - 1196 - 305*x) (by linarith : (0:ℤ) ≤ 1292*N - 1196 + 305*x)]
  have tlo : 270 ≤ t := by
    by_contra hc
    simp only [not_lt, not_le] at hc
    have hxb : 72*N - 1052 ≤ 269 * x := by nlinarith
    nlinarith [mul_nonneg (by linarith : (0:ℤ) ≤ 269*x - 72*N + 1052) (by linarith : (0:ℤ) ≤ 269*x + 72*N - 1052 + 1076*N)]
  have hX : t * x = 72*N + 24 - 4*t := by linear_combination E1
  have hq : t^2*(N^2 + 22*N + 9) - (72*N + 24 - 4*t)^2 - 4*N*t*(72*N + 24 - 4*t) - t^3 = 0 := by
    rw [← hX]; linear_combination (-t^2) * ht
  clear E1 hX ht h t7 tpos hx hxN
  interval_cases t
  · nlinarith [mul_nonneg (by linarith : (0:ℤ) ≤ N - 401) (by linarith : (0:ℤ) ≤ N - 401)]
  · nlinarith [mul_nonneg (by linarith : (0:ℤ) ≤ N - 401) (by linarith : (0:ℤ) ≤ N - 401)]
  · nlinarith [mul_nonneg (by linarith : (0:ℤ) ≤ N - 401) (by linarith : (0:ℤ) ≤ N - 401)]
  · nlinarith [mul_nonneg (by linarith : (0:ℤ) ≤ N - 401) (by linarith : (0:ℤ) ≤ N - 401)]
  · nlinarith [mul_nonneg (by linarith : (0:ℤ) ≤ N - 401) (by linarith : (0:ℤ) ≤ N - 401)]
  · nlinarith [mul_nonneg (by linarith : (0:ℤ) ≤ N - 401) (by linarith : (0:ℤ) ≤ N - 401)]
  · nlinarith [mul_nonneg (by linarith : (0:ℤ) ≤ N - 401) (by linarith : (0:ℤ) ≤ N - 401)]
  · nlinarith [mul_nonneg (by linarith : (0:ℤ) ≤ N - 401) (by linarith : (0:ℤ) ≤ N - 401)]
  · nlinarith [mul_nonneg (by linarith : (0:ℤ) ≤ N - 401) (by linarith : (0:ℤ) ≤ N - 401)]
  · nlinarith [mul_nonneg (by linarith : (0:ℤ) ≤ N - 401) (by linarith : (0:ℤ) ≤ N - 401)]
  · rcases le_or_gt N 411 with h1 | h1
    · nlinarith [mul_nonneg (by linarith : (0:ℤ) ≤ N - 401) (by linarith : (0:ℤ) ≤ 411 - N)]
    · nlinarith [mul_nonneg (by linarith : (0:ℤ) ≤ N - 412) (by linarith : (0:ℤ) ≤ N - 412)]
  · rcases le_or_gt N 430 with h1 | h1
    · nlinarith [mul_nonneg (by linarith : (0:ℤ) ≤ N - 401) (by linarith : (0:ℤ) ≤ 430 - N)]
    · nlinarith [mul_nonneg (by linarith : (0:ℤ) ≤ N - 431) (by linarith : (0:ℤ) ≤ N - 431)]
  · rcases le_or_gt N 451 with h1 | h1
    · nlinarith [mul_nonneg (by linarith : (0:ℤ) ≤ N - 401) (by linarith : (0:ℤ) ≤ 451 - N)]
    · nlinarith [mul_nonneg (by linarith : (0:ℤ) ≤ N - 452) (by linarith : (0:ℤ) ≤ N - 452)]
  · rcases le_or_gt N 473 with h1 | h1
    · nlinarith [mul_nonneg (by linarith : (0:ℤ) ≤ N - 401) (by linarith : (0:ℤ) ≤ 473 - N)]
    · nlinarith [mul_nonneg (by linarith : (0:ℤ) ≤ N - 474) (by linarith : (0:ℤ) ≤ N - 474)]
  · rcases le_or_gt N 498 with h1 | h1
    · nlinarith [mul_nonneg (by linarith : (0:ℤ) ≤ N - 401) (by linarith : (0:ℤ) ≤ 498 - N)]
    · nlinarith [mul_nonneg (by linarith : (0:ℤ) ≤ N - 499) (by linarith : (0:ℤ) ≤ N - 499)]
  · rcases le_or_gt N 525 with h1 | h1
    · nlinarith [mul_nonneg (by linarith : (0:ℤ) ≤ N - 401) (by linarith : (0:ℤ) ≤ 525 - N)]
    · nlinarith [mul_nonneg (by linarith : (0:ℤ) ≤ N - 526) (by linarith : (0:ℤ) ≤ N - 526)]
  · rcases le_or_gt N 555 with h1 | h1
    · nlinarith [mul_nonneg (by linarith : (0:ℤ) ≤ N - 401) (by linarith : (0:ℤ) ≤ 555 - N)]
    · nlinarith [mul_nonneg (by linarith : (0:ℤ) ≤ N - 556) (by linarith : (0:ℤ) ≤ N - 556)]
  · rcases le_or_gt N 589 with h1 | h1
    · nlinarith [mul_nonneg (by linarith : (0:ℤ) ≤ N - 401) (by linarith : (0:ℤ) ≤ 589 - N)]
    · nlinarith [mul_nonneg (by linarith : (0:ℤ) ≤ N - 590) (by linarith : (0:ℤ) ≤ N - 590)]
  · rcases le_or_gt N 626 with h1 | h1
    · nlinarith [mul_nonneg (by linarith : (0:ℤ) ≤ N - 401) (by linarith : (0:ℤ) ≤ 626 - N)]
    · nlinarith [mul_nonneg (by linarith : (0:ℤ) ≤ N - 627) (by linarith : (0:ℤ) ≤ N - 627)]
  · rcases le_or_gt N 668 with h1 | h1
    · nlinarith [mul_nonneg (by linarith : (0:ℤ) ≤ N - 401) (by linarith : (0:ℤ) ≤ 668 - N)]
    · nlinarith [mul_nonneg (by linarith : (0:ℤ) ≤ N - 669) (by linarith : (0:ℤ) ≤ N - 669)]
  · rcases le_or_gt N 716 with h1 | h1
    · nlinarith [mul_nonneg (by linarith : (0:ℤ) ≤ N - 401) (by linarith : (0:ℤ) ≤ 716 - N)]
    · nlinarith [mul_nonneg (by linarith : (0:ℤ) ≤ N - 717) (by linarith : (0:ℤ) ≤ N - 717)]
  · rcases le_or_gt N 770 with h1 | h1
    · nlinarith [mul_nonneg (by linarith : (0:ℤ) ≤ N - 401) (by linarith : (0:ℤ) ≤ 770 - N)]
    · nlinarith [mul_nonneg (by linarith : (0:ℤ) ≤ N - 771) (by linarith : (0:ℤ) ≤ N - 771)]
  · rcases le_or_gt N 833 with h1 | h1
    · nlinarith [mul_nonneg (by linarith : (0:ℤ) ≤ N - 401) (by linarith : (0:ℤ) ≤ 833 - N)]
    · nlinarith [mul_nonneg (by linarith : (0:ℤ) ≤ N - 834) (by linarith : (0:ℤ) ≤ N - 834)]
  · rcases le_or_gt N 906 with h1 | h1
    · nlinarith [mul_nonneg (by linarith : (0:ℤ) ≤ N - 401) (by linarith : (0:ℤ) ≤ 906 - N)]
    · nlinarith [mul_nonneg (by linarith : (0:ℤ) ≤ N - 907) (by linarith : (0:ℤ) ≤ N - 907)]
  · rcases le_or_gt N 993 with h1 | h1
    · nlinarith [mul_nonneg (by linarith : (0:ℤ) ≤ N - 401) (by linarith : (0:ℤ) ≤ 993 - N)]
    · nlinarith [mul_nonneg (by linarith : (0:ℤ) ≤ N - 994) (by linarith : (0:ℤ) ≤ N - 994)]
  · rcases le_or_gt N 1096 with h1 | h1
    · nlinarith [mul_nonneg (by linarith : (0:ℤ) ≤ N - 401) (by linarith : (0:ℤ) ≤ 1096 - N)]
    · nlinarith [mul_nonneg (by linarith : (0:ℤ) ≤ N - 1097) (by linarith : (0:ℤ) ≤ N - 1097)]
  · rcases le_or_gt N 1223 with h1 | h1
    · nlinarith [mul_nonneg (by linarith : (0:ℤ) ≤ N - 401) (by linarith : (0:ℤ) ≤ 1223 - N)]
    · nlinarith [mul_nonneg (by linarith : (0:ℤ) ≤ N - 1224) (by linarith : (0:ℤ) ≤ N - 1224)]
  · rcases le_or_gt N 1382 with h1 | h1
    · nlinarith [mul_nonneg (by linarith : (0:ℤ) ≤ N - 401) (by linarith : (0:ℤ) ≤ 1382 - N)]
    · nlinarith [mul_nonneg (by linarith : (0:ℤ) ≤ N - 1383) (by linarith : (0:ℤ) ≤ N - 1383)]
  · rcases le_or_gt N 1586 with h1 | h1
    · nlinarith [mul_nonneg (by linarith : (0:ℤ) ≤ N - 401) (by linarith : (0:ℤ) ≤ 1586 - N)]
    · nlinarith [mul_nonneg (by linarith : (0:ℤ) ≤ N - 1587) (by linarith : (0:ℤ) ≤ N - 1587)]
  · rcases le_or_gt N 1858 with h1 | h1
    · nlinarith [mul_nonneg (by linarith : (0:ℤ) ≤ N - 401) (by linarith : (0:ℤ) ≤ 1858 - N)]
    · nlinarith [mul_nonneg (by linarith : (0:ℤ) ≤ N - 1859) (by linarith : (0:ℤ) ≤ N - 1859)]
  · rcases le_or_gt N 2240 with h1 | h1
    · nlinarith [mul_nonneg (by linarith : (0:ℤ) ≤ N - 401) (by linarith : (0:ℤ) ≤ 2240 - N)]
    · nlinarith [mul_nonneg (by linarith : (0:ℤ) ≤ N - 2241) (by linarith : (0:ℤ) ≤ N - 2241)]
  · rcases le_or_gt N 2811 with h1 | h1
    · nlinarith [mul_nonneg (by linarith : (0:ℤ) ≤ N - 401) (by linarith : (0:ℤ) ≤ 2811 - N)]
    · nlinarith [mul_nonneg (by linarith : (0:ℤ) ≤ N - 2812) (by linarith : (0:ℤ) ≤ N - 2812)]
  · rcases le_or_gt N 3765 with h1 | h1
    · nlinarith [mul_nonneg (by linarith : (0:ℤ) ≤ N - 401) (by linarith : (0:ℤ) ≤ 3765 - N)]
    · nlinarith [mul_nonneg (by linarith : (0:ℤ) ≤ N - 3766) (by linarith : (0:ℤ) ≤ N - 3766)]
  · rcases le_or_gt N 5674 with h1 | h1
    · nlinarith [mul_nonneg (by linarith : (0:ℤ) ≤ N - 401) (by linarith : (0:ℤ) ≤ 5674 - N)]
    · nlinarith [mul_nonneg (by linarith : (0:ℤ) ≤ N - 5675) (by linarith : (0:ℤ) ≤ N - 5675)]
  · rcases le_or_gt N 11411 with h1 | h1
    · nlinarith [mul_nonneg (by linarith : (0:ℤ) ≤ N - 401) (by linarith : (0:ℤ) ≤ 11411 - N)]
    · nlinarith [mul_nonneg (by linarith : (0:ℤ) ≤ N - 11412) (by linarith : (0:ℤ) ≤ N - 11412)]

theorem main : H1 → H2 → OMA.R_oeis_a394957_R1_H2_R1.H1 := by
  intro h1 h2 n i k l j hn hik hkl hlj hj hs hs3 n3 n4 h
  have hN : (400 : ℤ) < n := by exact_mod_cast hn
  rcases (show (j = i + 3 ∧ k = i + 1 ∧ l = i + 1) ∨ (j = i + 3 ∧ k = i + 2 ∧ l = i + 2) ∨
      (j = i + 4 ∧ k = i + 1 ∧ l = i + 1) ∨ (j = i + 4 ∧ k = i + 1 ∧ l = i + 2) ∨
      (j = i + 4 ∧ k = i + 1 ∧ l = i + 3) ∨ (j = i + 4 ∧ k = i + 2 ∧ l = i + 3) ∨
      (j = i + 4 ∧ k = i + 3 ∧ l = i + 3) by omega) with
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · obtain ⟨x, hx1, hx2, hq⟩ := sh311_poly n i hj h
    exact (c311 n x hN hx1 hx2 hq).elim
  · obtain ⟨x, hx1, hx2, hq⟩ := sh322_poly n i hj h
    exact (c322 n x hN hx1 hx2 hq).elim
  · obtain ⟨x, hx1, hx2, hq⟩ := sh411_poly n i hj h
    exact (c411 n x hN hx1 hx2 hq).elim
  · obtain ⟨x, hx1, hx2, hq⟩ := sh412_poly n i hj h
    exact (c412 n x hN hx1 hx2 hq).elim
  · obtain ⟨x, hx1, hx2, hq⟩ := sh413_poly n i hj h
    exact (c413 n x hN hx1 hx2 hq).elim
  · exact h1 n i hn hj h
  · exact h2 n i hn hj h

end OMA.R_oeis_a394957_R1_H2_R1_H1_R1
