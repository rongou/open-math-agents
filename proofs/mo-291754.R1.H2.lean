import OMAReductions.R_mo_291754_R1
import Mathlib

-- Fewer than 100 integer points on each sphere x^2+y^2+z^2 = n with n < 74 (box search).
theorem OMA.r3_small : ∀ n : Fin 74,
    (((Finset.Icc (-8 : ℤ) 8) ×ˢ (Finset.Icc (-8 : ℤ) 8) ×ˢ (Finset.Icc (-8 : ℤ) 8)).filter
      (fun p => p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 = (n.val : ℤ))).card < 100 := by
  decide +kernel

open OMA.S_mo_291754 in
theorem OMA.solution : OMA.R_mo_291754_R1.H2 := by
  rintro x ⟨hx0, hcard⟩
  by_contra hlt
  push_neg at hlt
  have hx2 : x ^ 2 < 74 := by
    have h74 : Real.sqrt 74 ^ 2 = 74 := Real.sq_sqrt (by norm_num)
    have hs : 0 ≤ Real.sqrt 74 := Real.sqrt_nonneg _
    nlinarith
  have hne : (spherePoints x).Nonempty := by
    by_contra hem
    rw [Set.not_nonempty_iff_eq_empty] at hem
    rw [hem, Set.ncard_empty] at hcard
    omega
  obtain ⟨q, hq⟩ := hne
  have hq' : ((q.1 : ℝ) ^ 2 + (q.2.1 : ℝ) ^ 2 + (q.2.2 : ℝ) ^ 2) = x ^ 2 := hq
  set m : ℤ := q.1 ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2 with hm
  have hmx : (m : ℝ) = x ^ 2 := by rw [hm]; push_cast; exact hq'
  have hm0 : 0 ≤ m := by positivity
  have hm74 : m < 74 := by
    have : (m : ℝ) < 74 := by rw [hmx]; exact hx2
    exact_mod_cast this
  obtain ⟨n, hn⟩ : ∃ n : Fin 74, (n.val : ℤ) = m := ⟨⟨m.toNat, by omega⟩, by simp [hm0]⟩
  have hsub : spherePoints x ⊆ ((((Finset.Icc (-8 : ℤ) 8) ×ˢ (Finset.Icc (-8 : ℤ) 8) ×ˢ
      (Finset.Icc (-8 : ℤ) 8)).filter
      (fun p => p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 = (n.val : ℤ)) : Finset (ℤ × ℤ × ℤ)) :
        Set (ℤ × ℤ × ℤ)) := by
    intro p hp
    have hp' : ((p.1 : ℝ) ^ 2 + (p.2.1 : ℝ) ^ 2 + (p.2.2 : ℝ) ^ 2) = x ^ 2 := hp
    have hpm : p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 = m := by
      have : ((p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 : ℤ) : ℝ) = (m : ℝ) := by
        push_cast; rw [hp', hmx]
      exact_mod_cast this
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_product]
    simp only [Finset.mem_Icc]
    refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, by rw [hn]; exact hpm⟩ <;>
      nlinarith [sq_nonneg p.1, sq_nonneg p.2.1, sq_nonneg p.2.2]
  have hle := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset] at hle
  have := OMA.r3_small n
  omega
