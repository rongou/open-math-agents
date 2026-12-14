import OMAStatements.S_arxiv_2611_26644

open OMA.S_arxiv_2611_26644

private lemma q1 {F : Type*} [Field F]
    {x y : HahnSeries ℚ F} (hx : x ≠ 0) (hy : y ≠ 0)
    (ho : x.orderTop = y.orderTop) (hne : x.leadingCoeff + y.leadingCoeff ≠ 0) :
    (x + y).leadingCoeff = x.leadingCoeff + y.leadingCoeff := by
  have hg : x.orderTop = (x.order : WithTop ℚ) := (HahnSeries.order_eq_orderTop_of_ne_zero hx).symm
  have z7 : y.orderTop = (y.order : WithTop ℚ) := (HahnSeries.order_eq_orderTop_of_ne_zero hy).symm
  have z5 : y.order = x.order := WithTop.coe_injective (z7.symm.trans (ho.symm.trans hg))
  have hc : (x + y).coeff x.order = x.leadingCoeff + y.leadingCoeff := by
    rw [HahnSeries.coeff_add, ← HahnSeries.leadingCoeff_eq, ← z5, ← HahnSeries.leadingCoeff_eq]
  have z0 : (x + y).coeff x.order ≠ 0 := by rwa [hc]
  have z2 : x + y ≠ 0 := by
    intro h
    rw [h, HahnSeries.coeff_zero] at z0
    exact z0 rfl
  have z3 : (x + y).orderTop ≤ (x.order : WithTop ℚ) :=
    HahnSeries.orderTop_le_of_coeff_ne_zero z0
  have z4 : (x.order : WithTop ℚ) ≤ (x + y).orderTop := by
    have hm : min x.orderTop y.orderTop = (x.order : WithTop ℚ) := by
      rw [← ho, min_self, hg]
    exact hm ▸ HahnSeries.min_orderTop_le_orderTop_add
  have z6 : (x + y).orderTop = (x.order : WithTop ℚ) := le_antisymm z3 z4
  have z1 : (x + y).order = x.order :=
    WithTop.coe_injective ((HahnSeries.order_eq_orderTop_of_ne_zero z2).trans z6)
  rw [HahnSeries.leadingCoeff_eq, z1, hc]

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_26644.main := by
  intro F e S hS z20 z12
  rcases hS with ⟨z17, z6, z10, z11, z2⟩
  have z3 : Function.Injective e := RingHom.injective e
  have z4 : (e 0).leadingCoeff ∈ S := by
    rw [map_zero, HahnSeries.leadingCoeff_zero]
    exact z17
  have z5 : (e 1).leadingCoeff ∈ S := by
    rw [map_one, HahnSeries.leadingCoeff_one]
    exact z6
  have z9 : ∀ ⦃a b : ℂ⦄, (e a).leadingCoeff ∈ S → (e b).leadingCoeff ∈ S →
      (e (a + b)).leadingCoeff ∈ S := by
    intro a b ha hb
    rw [map_add]
    by_cases hza : e a = 0
    · simpa [hza] using hb
    by_cases hzb : e b = 0
    · simpa [hzb] using ha
    rcases lt_trichotomy (e a).orderTop (e b).orderTop with z7 | z21 | z23
    · rw [HahnSeries.leadingCoeff_add_eq_left z7]
      exact ha
    · have z24 : (e a).leadingCoeff + (e b).leadingCoeff ≠ 0 := by
        intro z15
        have z14 : -(e a).leadingCoeff = (e b).leadingCoeff := by
          calc -(e a).leadingCoeff = -(e a).leadingCoeff + ((e a).leadingCoeff + (e b).leadingCoeff) := by
                rw [z15, add_zero]
            _ = (e b).leadingCoeff := by ring
        have z18 : (e a).leadingCoeff = 0 := z2 ha (z14.symm ▸ hb)
        exact hza (HahnSeries.leadingCoeff_eq_zero.mp z18)
      rw [q1 hza hzb z21 z24]
      exact z10 ha hb
    · rw [HahnSeries.leadingCoeff_add_eq_right z23]
      exact hb
  have z1 : ∀ ⦃a b : ℂ⦄, (e a).leadingCoeff ∈ S → (e b).leadingCoeff ∈ S →
      (e (a * b)).leadingCoeff ∈ S := by
    intro a b ha hb
    rw [map_mul, HahnSeries.leadingCoeff_mul]
    exact z11 ha hb
  have z0 : ∀ ⦃a : ℂ⦄, (e a).leadingCoeff ∈ S → (e (-a)).leadingCoeff ∈ S → a = 0 := by
    intro a ha z13
    rw [map_neg, HahnSeries.leadingCoeff_neg] at z13
    have h0 : (e a).leadingCoeff = 0 := z2 ha z13
    have z19 : e a = 0 := HahnSeries.leadingCoeff_eq_zero.mp h0
    exact z3 (z19.trans (map_zero e).symm)
  refine ⟨⟨z4, z5, z9, z1, z0⟩, ?_, ?_, ?_⟩
  · intro z
    by_cases hz : z = 0
    · subst hz
      exact ⟨0, z4, 0, z4, by ring⟩
    · have z22 : e z ≠ 0 := by
        intro h
        exact hz (z3 (h.trans (map_zero e).symm))
      obtain ⟨w, hwo, hwl⟩ := z12 (e z).order
      have z7 : (e w).orderTop < (e z).orderTop := by
        rwa [← HahnSeries.order_eq_orderTop_of_ne_zero z22]
      have z25 : (e w).leadingCoeff ∈ S := by
        rw [hwl]
        exact z6
      have z16 : (e (z + w)).leadingCoeff ∈ S := by
        rw [map_add, HahnSeries.leadingCoeff_add_eq_right z7, hwl]
        exact z6
      exact ⟨z + w, z16, w, z25, by ring⟩
  · intro a
    change (e (a : ℂ)).leadingCoeff ∈ S ↔ a ∈ S
    rw [z20 a, HahnSeries.leadingCoeff_of_single]
  · refine ⟨Complex.I, ?_, ?_⟩
    · intro hI
      have z8 : (e (-1 : ℂ)).leadingCoeff ∈ S := by
        have h := z1 hI hI
        rwa [Complex.I_mul_I] at h
      exact one_ne_zero (z0 z5 z8)
    · intro hI
      have z8 : (e (-1 : ℂ)).leadingCoeff ∈ S := by
        have h := z1 hI hI
        rwa [neg_mul_neg, Complex.I_mul_I] at h
      exact one_ne_zero (z0 z5 z8)
