import OMAStatements.S_mo_391235
import Mathlib

/-!
Since n u * n v = n (u v) * d, conjugating x b 1 by both sides in two ways gives
x (u v b) (s u (v b) * s v b) = x (u v b) (s (u v) b * χ b d), and injectivity gives the
composition law. As the signs square to 1, χ b d is a product of signs, hence ±1.
-/

theorem OMA.solution : type_of% @OMA.S_mo_391235.main := by
  intro G W R K _ _ _ _ N p n hp x hx χ ht s hs hn u v b d
  have hd : ((d : N) : G) = ((n (u*v) : N) : G)⁻¹ * (((n u : N) : G) * ((n v : N) : G)) := rfl
  have key : ((n u : N) : G) * ((n v : N) : G) = ((n (u*v) : N) : G) * ((d : N) : G) := by
    rw [hd, mul_inv_cancel_left]
  have e1 : (((n u : N) : G) * ((n v : N) : G)) * x b 1 * (((n u : N) : G) * ((n v : N) : G))⁻¹
      = x (u • v • b) (s u (v • b) * (s v b * 1)) := by
    rw [← hn u (v • b) (s v b * 1), ← hn v b 1]
    simp only [mul_inv_rev, mul_assoc]
  have e2 : (((n u : N) : G) * ((n v : N) : G)) * x b 1 * (((n u : N) : G) * ((n v : N) : G))⁻¹
      = x (u • v • b) (s (u*v) b * ((χ b d : K) * 1)) := by
    rw [key, ← mul_smul, ← hn (u*v) b ((χ b d : K) * 1), ← ht d b 1]
    simp only [mul_inv_rev, mul_assoc]
  have e3 := hx _ (e1.symm.trans e2)
  simp only [mul_one] at e3
  have h1 : s (u*v) b * (χ b d : K) = s u (v • b) * s v b := e3.symm
  refine ⟨h1, ?_⟩
  have hsq : s (u*v) b * s (u*v) b = 1 := by
    rcases hs (u*v) b with h | h <;> rw [h] <;> norm_num
  have hχ : (χ b d : K) = s (u*v) b * (s u (v • b) * s v b) := by
    linear_combination (s (u*v) b) * h1 - (χ b d : K) * hsq
  rcases hs (u*v) b with h | h <;> rcases hs u (v • b) with h' | h' <;>
    rcases hs v b with h'' | h'' <;> rw [h, h', h''] at hχ <;> norm_num at hχ <;> simp [hχ]
