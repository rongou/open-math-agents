import OMAStatements.S_oeis_a320926
import Mathlib

open Nat List Real Int
-- Both words satisfy S = 0 π(S). With F(n) = ⌊n α + ρ⌋ the image of the prefix of length n of the Sturmian word
-- has length G(n) = 1 + 3n - 2F(n), and F(G(n) + r) = n - F(n) for r = 0, 1, 2 (r = 0 is all that is needed
-- when the n-th letter is 1), because 1 - 3α = α (1 - 2α).

namespace OMA.A320926

open OMA.S_oeis_a320926

noncomputable def α : ℝ := 1 - 1 / Real.sqrt 2
noncomputable def ρ : ℝ := 3 / 2 - Real.sqrt 2

noncomputable def F (n : ℕ) : ℤ := ⌊(n : ℝ) * α + ρ⌋

lemma s2 : Real.sqrt 2 * Real.sqrt 2 = 2 := mul_self_sqrt (by norm_num)
lemma lo : (1.414 : ℝ) < Real.sqrt 2 := lt_sqrt_of_sq_lt (by norm_num)
lemma hi : Real.sqrt 2 < 1.415 := (sqrt_lt' (by norm_num)).2 (by norm_num)

lemma ae : α = 1 - Real.sqrt 2 / 2 := by
  have h : Real.sqrt 2 ≠ 0 := by have := lo; positivity
  unfold α
  field_simp
  nlinarith [s2]

lemma Fl (n : ℕ) : (F n : ℝ) ≤ n * α + ρ := floor_le _
lemma lF (n : ℕ) : (n : ℝ) * α + ρ < F n + 1 := lt_floor_add_one _

lemma Fz : F 0 = 0 := by
  unfold F ρ
  rw [Int.floor_eq_iff]
  have := lo; have := hi
  push_cast
  constructor <;> linarith

lemma Fb (n : ℕ) : 0 ≤ F n ∧ F n ≤ n := by
  have h1 := lo; have h2 := hi
  have hn : (0 : ℝ) ≤ n := cast_nonneg n
  constructor
  · apply floor_nonneg.2
    rw [ae, ρ]
    nlinarith
  · have h := Fl n
    rw [ae, ρ] at h
    have : (F n : ℝ) < (n : ℝ) + 1 := by nlinarith
    have : F n < (n : ℤ) + 1 := by exact_mod_cast this
    omega

/-- strictness, from irrationality of `√2` -/
lemma Fn (n : ℕ) : (F n : ℝ) ≠ n * α + ρ := by
  intro h
  rw [ae, ρ] at h
  have hirr := irrational_sqrt_two
  apply hirr
  refine ⟨((n : ℚ) + 3 / 2 - F n) / ((n : ℚ) / 2 + 1), ?_⟩
  push_cast
  have hn : (0 : ℝ) ≤ n := cast_nonneg n
  rw [div_eq_iff (by positivity)]
  linarith

noncomputable def G (n : ℕ) : ℕ := (1 + 3 * (n : ℤ) - 2 * F n).toNat

lemma Ge (n : ℕ) : (G n : ℤ) = 1 + 3 * n - 2 * F n := by
  have := Fb n
  exact toNat_of_nonneg (by omega)

lemma FG (n r : ℕ) (hr : r ≤ 2) : F (G n + r) = n - F n := by
  have hG : (G n : ℝ) = 1 + 3 * n - 2 * F n := by exact_mod_cast Ge n
  have h1 := Fl n
  have h2 := lF n
  have h3 : (F n : ℝ) < n * α + ρ := lt_of_le_of_ne h1 (Fn n)
  have hs := s2; have hl := lo; have hu := hi
  have hr0 : (0 : ℝ) ≤ r := cast_nonneg r
  have hr2 : (r : ℝ) ≤ 2 := by exact_mod_cast hr
  unfold F at *
  rw [Int.floor_eq_iff]
  push_cast
  rw [hG]
  set f : ℝ := ((⌊(n : ℝ) * α + ρ⌋ : ℤ) : ℝ) with hf
  rw [ae, ρ] at *
  constructor
  · nlinarith [mul_pos (show (0 : ℝ) < Real.sqrt 2 - 1 by linarith) (sub_pos.2 h2),
      mul_nonneg hr0 (show (0 : ℝ) ≤ 1 - Real.sqrt 2 / 2 by linarith)]
  · nlinarith [mul_pos (show (0 : ℝ) < Real.sqrt 2 - 1 by linarith) (sub_pos.2 h3),
      mul_nonneg (sub_nonneg.2 hr2) (show (0 : ℝ) ≤ 1 - Real.sqrt 2 / 2 by linarith)]

noncomputable def t (i : ℕ) : ℕ := (F (i + 1) - F i).toNat

lemma tc (i : ℕ) : F (i + 1) = F i ∨ F (i + 1) = F i + 1 := by
  have h1 := Fl i; have h2 := lF i
  have h3 := Fl (i + 1); have h4 := lF (i + 1)
  have hl := lo; have hu := hi
  rw [ae] at *
  push_cast at *
  have a1 : (F i : ℝ) < F (i + 1) + 1 := by linarith
  have a2 : (F (i + 1) : ℝ) < F i + 2 := by linarith
  have b1 : F i < F (i + 1) + 1 := by exact_mod_cast a1
  have b2 : F (i + 1) < F i + 2 := by exact_mod_cast a2
  omega

noncomputable def T (n : ℕ) : List ℕ := (List.range n).map t

lemma Ts (n : ℕ) : T (n + 1) = T n ++ [t n] := by
  simp [T, range_succ]

lemma ma (u v : List ℕ) : pellMorph (u ++ v) = pellMorph u ++ pellMorph v := by
  simp [pellMorph]

lemma Ti (n : ℕ) : [0] ++ pellMorph (T n) = T (G n) := by
  induction n with
  | zero =>
    have hG : G 0 = 0 + 1 := by simp [G, Fz]
    have h := FG 0 0 (by norm_num)
    rw [hG] at h
    rw [hG, Ts]
    simp only [Fz] at h
    simp [T, t, pellMorph, Fz, h]
  | succ n ih =>
    rw [Ts, ma, ← append_assoc, ih]
    have g0 := FG n 0 (by norm_num)
    have g1 := FG n 1 (by norm_num)
    have g2 := FG n 2 (by norm_num)
    have g3 := FG (n + 1) 0 (by norm_num)
    have e := Ge n
    have e' := Ge (n + 1)
    simp only [add_zero] at g0 g3
    rcases tc n with h | h
    · have hG : G (n + 1) = G n + 1 + 1 + 1 := by push_cast at e'; omega
      rw [hG] at g3 ⊢
      rw [Ts, Ts, Ts]
      have ht : t n = 0 := by simp [t, h]
      have t0 : t (G n) = 0 := by simp [t, g0, g1]
      have t1 : t (G n + 1) = 0 := by simp [t, g1, g2]
      have t2 : t (G n + 1 + 1) = 1 := by
        unfold t
        rw [g3, show G n + 1 + 1 = G n + 2 by omega, g2, h]
        push_cast
        simp
      rw [ht, t0, t1, t2]
      simp [pellMorph]
    · have hG : G (n + 1) = G n + 1 := by push_cast at e'; omega
      rw [hG, Ts]
      have ht : t n = 1 := by simp [t, h]
      have t0 : t (G n) = 0 := by simp [t, g0, g1]
      rw [ht, t0]
      simp [pellMorph]

lemma cs (k : ℕ) : prefixConcat (k + 1) = [0] ++ pellMorph (prefixConcat k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show prefixConcat (k + 1 + 1) = prefixConcat (k + 1) ++ segment (k + 1 + 1) from rfl]
    conv_lhs => rw [ih]
    rw [show prefixConcat (k + 1) = prefixConcat k ++ segment (k + 1) from rfl, ma,
      append_assoc]
    rfl

lemma ce (k : ℕ) : ∃ N, k + 1 ≤ N ∧ prefixConcat k = T N := by
  induction k with
  | zero =>
    refine ⟨G 0, ?_, ?_⟩
    · have := Ge 0; rw [Fz] at this; push_cast at this; omega
    · rw [← Ti]; rfl
  | succ k ih =>
    obtain ⟨N, h1, h2⟩ := ih
    refine ⟨G N, ?_, ?_⟩
    · have := Ge N; have := Fb N; omega
    · rw [cs, h2, Ti]

end OMA.A320926

open OMA.A320926 in
theorem OMA.solution : type_of% @OMA.S_oeis_a320926.main := by
  intro n hn
  obtain ⟨N, h1, h2⟩ := ce n
  unfold OMA.S_oeis_a320926.a OMA.S_oeis_a320926.sturmian
  rw [if_neg (by omega), h2]
  have hg : (T N).getD (n - 1) 0 = t (n - 1) := by
    unfold T
    rw [getD_eq_getElem _ _ (by simp; omega)]
    simp
  rw [hg]
  have hf : F (n - 1 + 1) - F (n - 1) = ((t (n - 1) : ℕ) : ℤ) := by
    unfold t
    rw [toNat_of_nonneg]
    rcases tc (n - 1) with h | h <;> omega
  rw [← hf]
  rfl
