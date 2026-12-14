import OMAReductions.R_oeis_a030063_R3

-- Reduction oeis-a030063.R3.H2.R1 of step oeis-a030063.R3.H2
-- Credit: @daniel-dona
--
-- H2 asks that the quadruple a < b < c < d recovered from N be non-Diophantine in its last pair.
-- Writing N = a i^2 + i = b j^2 + j = c k^2 + k = d l^2 - l, every element x of the quadruple
-- satisfies 4 x N + 1 = (2 x n + 1)^2 or (2 x n - 1)^2, so a, b, c, d are all common extensions of
-- the Diophantine pair {a, b} (and of every other pair of the quadruple).  The step therefore
-- follows from two facts about the extensions of a Diophantine pair {a, b} with a b + 1 = r^2:
--   H1 (elementary gap lemma): a positive common extension z of {a, b} with z > b is at least the
--       regular extension a + b + 2 r; nothing sits strictly between a + b - 2 r and a + b + 2 r;
--   H2 (the arithmetic content): among those extensions, the only one compatible with the index
--       structure above (x = (N - n)/n^2 or (N + n)/n^2 with n a positive integer) is the regular
--       one, i.e. the minus case d of the step is forced to be d = a + b + 2 r.
-- Then c >= a + b + 2 r = d contradicts c < d, which is what main proves.

namespace OMA.R_oeis_a030063_R3_H2_R1

/-- Gap lemma: a common extension z of a Diophantine pair a < b (a b + 1 = r^2) that exceeds b is at
least the regular extension a + b + 2 r. -/
def H1 : Prop :=
  ∀ a b z r s t : ℤ, 0 < a → a < b → b < z → 0 < r → r*r = a*b+1 → s*s = a*z+1 → t*t = b*z+1 →
    a + b + 2*r ≤ z

/-- The extension of the pair {a, b} that is compatible with the index structure of N
(N = a i^2 + i = b j^2 + j = d l^2 - l, with l < j < i) is the regular extension d = a + b + 2 r. -/
def H2 : Prop :=
  ∀ a b d N i j l r u v : ℤ, 0 < a → a < b → b < d → 0 < l → l < j → j < i →
    a*i^2 + i = N → b*j^2 + j = N → d*l^2 - l = N →
    0 < r → r*r = a*b+1 → u*u = a*d+1 → v*v = b*d+1 →
    d = a + b + 2*r

theorem main : H1 → H2 → OMA.R_oeis_a030063_R3.H2 := by
  intro H1 H2 N i j k l hN hl hlk hkj hji hiN hi hj hk hlplus
  -- the four `let` bindings a b c d, then the nine hypotheses
  intro a b c d ha hab hbc hcd sab sac sbc sad sbd
  -- the divisibility hypotheses give the four integer equations N = a i^2 + i, ...
  have hai : a * i^2 = N - i := Int.ediv_mul_cancel hi
  have hbj : b * j^2 = N - j := Int.ediv_mul_cancel hj
  have hck : c * k^2 = N - k := Int.ediv_mul_cancel hk
  have hdl : d * l^2 = N + l := Int.ediv_mul_cancel hlplus
  -- positive roots of the five square hypotheses
  obtain ⟨p, hp⟩ := sab
  obtain ⟨q, hq⟩ := sac
  obtain ⟨t, ht⟩ := sbc
  obtain ⟨u, hu⟩ := sad
  obtain ⟨v, hv⟩ := sbd
  obtain ⟨P, hPpos, hP⟩ : ∃ P : ℤ, 0 < P ∧ P*P = a*b+1 := by
    have hne : p ≠ 0 := by intro h; rw [h] at hp; nlinarith
    exact ⟨|p|, abs_pos.mpr hne, by rw [abs_mul_abs_self, hp]⟩
  obtain ⟨Q, hQpos, hQ⟩ : ∃ Q : ℤ, 0 < Q ∧ Q*Q = a*c+1 := by
    have hne : q ≠ 0 := by intro h; rw [h] at hq; nlinarith
    exact ⟨|q|, abs_pos.mpr hne, by rw [abs_mul_abs_self, hq]⟩
  obtain ⟨T, hTpos, hT⟩ : ∃ T : ℤ, 0 < T ∧ T*T = b*c+1 := by
    have hne : t ≠ 0 := by intro h; rw [h] at ht; nlinarith
    exact ⟨|t|, abs_pos.mpr hne, by rw [abs_mul_abs_self, ht]⟩
  obtain ⟨U, hUpos, hU⟩ : ∃ U : ℤ, 0 < U ∧ U*U = a*d+1 := by
    have hne : u ≠ 0 := by intro h; rw [h] at hu; nlinarith
    exact ⟨|u|, abs_pos.mpr hne, by rw [abs_mul_abs_self, hu]⟩
  obtain ⟨V, hVpos, hV⟩ : ∃ V : ℤ, 0 < V ∧ V*V = b*d+1 := by
    have hne : v ≠ 0 := by intro h; rw [h] at hv; nlinarith
    exact ⟨|v|, abs_pos.mpr hne, by rw [abs_mul_abs_self, hv]⟩
  -- the gap lemma bounds the third element c from below by the regular extension
  have hcge : a + b + 2*P ≤ c := H1 a b c P Q T ha hab hbc hPpos hP hQ hT
  -- and the index structure forces the fourth element d to be that regular extension
  have hdeq : d = a + b + 2*P :=
    H2 a b d N i j l P U V ha hab (by omega) hl (by omega) hji
      (by linarith) (by linarith) (by linarith) hPpos hP hU hV
  intro _
  omega

end OMA.R_oeis_a030063_R3_H2_R1
