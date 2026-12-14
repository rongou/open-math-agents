import OMAStatements.S_mo_50922

open OMA.S_mo_50922

namespace OMA.P_mo_50922

lemma mem_roots (v a : ℚ) : a ∈ roots v ↔ a ^ 2 = v := by
  unfold roots
  split_ifs with h
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl)
      · exact h
      · rw [neg_sq]; exact h
    · intro ha
      rw [← h] at ha
      exact sq_eq_sq_iff_eq_or_eq_neg.mp ha
  · simp only [Finset.notMem_empty, false_iff]
    intro ha
    apply h
    rw [← ha, show a^2 = a*a by ring, Rat.sqrt_eq, sq_abs]; ring

lemma mem_lifts (b C D x y : ℚ) : (x, y) ∈ lifts b C D ↔
    x ^ 2 = b^2+D-b^2*C ∧ y ^ 2 = b^2-D-b^2*C := by
  unfold lifts
  rw [Finset.product_eq_sprod, Finset.mem_product, mem_roots, mem_roots]

end OMA.P_mo_50922

open OMA.P_mo_50922 in
theorem OMA.solution : type_of% @OMA.S_mo_50922.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y h
    unfold onSurface at h
    nlinarith [sq_nonneg (x*y)]
  · intro b x y hb
    unfold onSurface
    constructor
    · intro h
      have : (x^2-1)*(y^2-1) = 0 := by linear_combination h + (x^2+y^2)*hb
      rcases mul_eq_zero.mp this with h1 | h1
      · left; linarith
      · right; linarith
    · rintro (h1 | h1)
      · rw [hb, h1]; ring
      · rw [hb, h1]; ring
  · intro b C D hb hconic x y
    rw [mem_lifts]
    unfold onConic at hconic
    have hb2 : (2*b^2) ≠ 0 := by positivity
    constructor
    · rintro ⟨hx, hy⟩
      refine ⟨?_, ?_⟩
      · unfold onSurface
        rw [hx, hy]
        linear_combination (-1:ℚ)*hconic
      · unfold projection
        refine Prod.ext ?_ ?_
        · show (2*b^2-x^2-y^2)/(2*b^2) = C
          rw [div_eq_iff hb2, hx, hy]; ring
        · show (x^2-y^2)/2 = D
          rw [hx, hy]; ring
    · rintro ⟨_, hp⟩
      unfold projection at hp
      rw [Prod.mk.injEq] at hp
      obtain ⟨hC, hD⟩ := hp
      subst hC hD
      constructor
      · field_simp; ring
      · field_simp; ring
  · intro b x y hb hb4
    have hb2 : b^2 ≠ 0 := by positivity
    constructor
    · intro h
      unfold onSurface at h
      have key : (x^2-b^2)*(b^2-y^2) = 1-b^4 := by linear_combination (-1:ℚ)*h
      have ht : x^2-b^2 ≠ 0 := by
        intro ht
        rw [ht, zero_mul] at key
        exact hb4 (by linarith)
      refine ⟨x^2-b^2, ht, ?_⟩
      have hk : (1-b^4)/(x^2-b^2) = b^2-y^2 := by
        rw [div_eq_iff ht]; linear_combination -key
      rw [mem_lifts]
      simp only [lineParam, hk]
      constructor
      · field_simp; ring
      · field_simp; ring
    · rintro ⟨t, ht, hmem⟩
      rw [mem_lifts] at hmem
      obtain ⟨hx, hy⟩ := hmem
      simp only [lineParam] at hx hy
      unfold onSurface
      rw [hx, hy]
      field_simp
      ring
