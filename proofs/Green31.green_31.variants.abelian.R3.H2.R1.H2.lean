import OMAReductions.R_Green31_green_31_variants_abelian_R3_H2_R1

-- Step Green31.green_31.variants.abelian.R3.H2.R1.H2: hypothesis H2 of reduction Green31.green_31.variants.abelian.R3.H2.R1
-- Credit: @MatEE404
-- H2 := every finite field K has a group-Sidon set in K × K with |K| elements.
-- Proof: the curve {(x, x^k)}. If 2 is invertible take k = 2: from a + b = c + d and
-- a^2 + b^2 = c^2 + d^2 one gets 2 (a - c) (a - d) = 0. In characteristic 2 take k = 3:
-- then (c + d) (a - c) (a - d) = 0, and c + d = 0 gives a = b and c = d.

theorem OMA.solution : OMA.R_Green31_green_31_variants_abelian_R3_H2_R1.H2 := by
  intro K _ _
  classical
  by_cases h2 : (2 : K) = 0
  · refine ⟨Finset.univ.image (fun x : K => (x, x ^ 3)), ?_, ?_⟩
    · intro a b c d ha hb hc hd h
      simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and] at ha hb hc hd
      obtain ⟨x, rfl⟩ := ha
      obtain ⟨y, rfl⟩ := hb
      obtain ⟨z, rfl⟩ := hc
      obtain ⟨w, rfl⟩ := hd
      simp only [Prod.mk_add_mk, Prod.mk.injEq] at h
      obtain ⟨h1, h3⟩ := h
      have hy : y = z + w - x := by linear_combination h1
      subst hy
      have key : (z + w) * ((x - z) * (x - w)) = 0 := by
        linear_combination h3 - (z + w) * ((x - z) * (x - w)) * h2
      rcases mul_eq_zero.mp key with hs | hs
      · right
        right
        have e1 : x = z + w - x := by linear_combination x * h2 - hs
        have e2 : z = w := by linear_combination z * h2 - hs
        exact ⟨by rw [← e1], by rw [e2]⟩
      · rcases mul_eq_zero.mp hs with h | h
        · have hxz : x = z := by linear_combination h
          subst hxz
          exact Or.inl ⟨rfl, by rw [add_sub_cancel_left]⟩
        · have hxw : x = w := by linear_combination h
          subst hxw
          exact Or.inr (Or.inl ⟨rfl, by rw [add_sub_cancel_right]⟩)
    · rw [Finset.card_image_of_injective _ (fun x y hxy => (Prod.mk.inj hxy).1), Finset.card_univ]
  · refine ⟨Finset.univ.image (fun x : K => (x, x ^ 2)), ?_, ?_⟩
    · intro a b c d ha hb hc hd h
      simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and] at ha hb hc hd
      obtain ⟨x, rfl⟩ := ha
      obtain ⟨y, rfl⟩ := hb
      obtain ⟨z, rfl⟩ := hc
      obtain ⟨w, rfl⟩ := hd
      simp only [Prod.mk_add_mk, Prod.mk.injEq] at h
      obtain ⟨h1, h3⟩ := h
      have hy : y = z + w - x := by linear_combination h1
      subst hy
      have key2 : (2 : K) * ((x - z) * (x - w)) = 0 := by linear_combination h3
      have key := (mul_eq_zero.mp key2).resolve_left h2
      rcases mul_eq_zero.mp key with h | h
      · have hxz : x = z := by linear_combination h
        subst hxz
        exact Or.inl ⟨rfl, by rw [add_sub_cancel_left]⟩
      · have hxw : x = w := by linear_combination h
        subst hxw
        exact Or.inr (Or.inl ⟨rfl, by rw [add_sub_cancel_right]⟩)
    · rw [Finset.card_image_of_injective _ (fun x y hxy => (Prod.mk.inj hxy).1), Finset.card_univ]
