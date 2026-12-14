import OMAStatements.S_mo_41645
import Mathlib

open OMA.S_mo_41645

lemma oma41645_comm {R : Type*} [Ring R] [IsDomain R] {a b : R} (h : a * b = 1) :
    b * a = 1 := by
  have hb : b ≠ 0 := by
    rintro rfl
    rw [mul_zero] at h
    exact zero_ne_one h
  apply mul_right_cancel₀ hb
  rw [mul_assoc, h, mul_one, one_mul]

lemma oma41645_top {R : Type*} [Ring R] [IsDomain R] (x : R) :
    FactorsUniquely (⊤ : Subring R) x := by
  constructor
  · refine ⟨⟨x, Subring.mem_top x⟩, 1, mul_one x, ?_⟩
    intro s y hsy
    exact isUnit_iff_exists.2
      ⟨⟨y, Subring.mem_top y⟩, Subtype.ext hsy, Subtype.ext (oma41645_comm hsy)⟩
  · intro s t y z hsy htz hy hz
    obtain ⟨uy, huy⟩ := hy ⟨y, Subring.mem_top y⟩ 1 (mul_one y)
    obtain ⟨uz, huz⟩ := hz ⟨z, Subring.mem_top z⟩ 1 (mul_one z)
    have huy' : ((uy : (⊤ : Subring R)) : R) = y := by rw [huy]
    have huz' : ((uz : (⊤ : Subring R)) : R) = z := by rw [huz]
    have hzi : z * (((uz⁻¹ : (⊤ : Subring R)ˣ) : (⊤ : Subring R)) : R) = 1 := by
      have h := congrArg Subtype.val (Units.mul_inv uz)
      rw [Subring.coe_mul, huz', Subring.coe_one] at h
      exact h
    have hzi' : (((uz⁻¹ : (⊤ : Subring R)ˣ) : (⊤ : Subring R)) : R) * z = 1 :=
      oma41645_comm hzi
    refine ⟨uy * uz⁻¹, ?_, ?_⟩
    · apply Subtype.ext
      simp only [Subring.coe_mul, Units.val_mul, huy']
      rw [← mul_assoc, hsy, ← htz, mul_assoc, hzi, mul_one]
    · simp only [Subring.coe_mul, Units.val_mul, huy']
      rw [mul_assoc, hzi', mul_one]

lemma oma41645_exists {R : Type*} [Ring R] [IsDomain R] [IsNoetherianRing R] (S : Subring R)
    (hunit : ∀ s : S, IsUnit (s : R) → IsUnit s) :
    ∀ I : Ideal R, ∀ y : R, y ≠ 0 → Ideal.span {y} = I →
      ∃ (s : S) (y' : R), (s : R) * y' = y ∧ LeftPrimitive S y' := by
  intro I
  refine WellFoundedGT.induction (motive := fun I => ∀ y : R, y ≠ 0 → Ideal.span {y} = I →
      ∃ (s : S) (y' : R), (s : R) * y' = y ∧ LeftPrimitive S y') I ?_
  intro I ih y hy hI
  by_cases hprim : LeftPrimitive S y
  · exact ⟨1, y, by simp, hprim⟩
  · unfold OMA.S_mo_41645.LeftPrimitive at hprim
    push_neg at hprim
    obtain ⟨s', y', hsy, hnu⟩ := hprim
    have hy' : y' ≠ 0 := by
      rintro rfl
      exact hy (by rw [← hsy, mul_zero])
    have hlt : I < Ideal.span {y'} := by
      rw [← hI]
      refine lt_of_le_of_ne ?_ ?_
      · rw [Ideal.span_singleton_le_iff_mem]
        exact Ideal.mem_span_singleton'.2 ⟨s', hsy⟩
      · intro heq
        have hmem : y' ∈ Ideal.span {y} := by
          rw [heq]
          exact Ideal.mem_span_singleton_self y'
        obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.1 hmem
        have h1 : r * (s' : R) = 1 := by
          apply mul_right_cancel₀ hy'
          rw [mul_assoc, hsy, hr, one_mul]
        have h2 : (s' : R) * r = 1 := oma41645_comm h1
        exact hnu (hunit s' (isUnit_iff_exists.2 ⟨r, h2, h1⟩))
    obtain ⟨s'', y'', h3, h4⟩ := ih _ hlt y' hy' rfl
    exact ⟨s' * s'', y'', by rw [Subring.coe_mul, mul_assoc, h3, hsy], h4⟩

theorem OMA.solution : type_of% @OMA.S_mo_41645.main := by
  intro R _ _ _ S _
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro h
    refine ⟨?_, ?_⟩
    · intro s hs
      obtain ⟨⟨s0, y0, h0, hy0⟩, -⟩ := h 1 one_ne_zero
      obtain ⟨r, hr⟩ := hs.exists_right_inv
      exact hy0 s (r * y0) (by rw [← mul_assoc, hr, one_mul])
    · intro s t x hx hsx htx
      obtain ⟨a, ha⟩ := hsx
      obtain ⟨b, hb⟩ := htx
      have ha0 : a ≠ 0 := by
        rintro rfl
        exact hx (by rw [ha, mul_zero])
      have hb0 : b ≠ 0 := by
        rintro rfl
        exact hx (by rw [hb, mul_zero])
      obtain ⟨⟨s1, y1, h1, hy1⟩, -⟩ := h a ha0
      obtain ⟨⟨t1, z1, h2, hz1⟩, -⟩ := h b hb0
      obtain ⟨u, hu1, hu2⟩ := (h x hx).2 (s * s1) (t * t1) y1 z1
        (by rw [Subring.coe_mul, mul_assoc, h1, ← ha])
        (by rw [Subring.coe_mul, mul_assoc, h2, ← hb]) hy1 hz1
      refine ⟨s * s1, ⟨s1, rfl⟩, ⟨t1 * ((u⁻¹ : Sˣ) : S), ?_⟩, ⟨y1, ?_⟩⟩
      · rw [← mul_assoc, hu1, mul_assoc (s * s1), Units.mul_inv, mul_one]
      · rw [Subring.coe_mul, mul_assoc, h1, ha]
  · rintro ⟨hunit, hcov⟩ x hx
    refine ⟨oma41645_exists S hunit _ x hx rfl, ?_⟩
    intro s t y z hsy htz hy hz
    obtain ⟨w, ⟨c, hc⟩, ⟨d, hd⟩, ⟨e, he⟩⟩ := hcov s t x hx ⟨y, hsy.symm⟩ ⟨z, htz.symm⟩
    have hs0 : (s : R) ≠ 0 := by
      intro h0
      exact hx (by rw [← hsy, h0, zero_mul])
    have ht0 : (t : R) ≠ 0 := by
      intro h0
      exact hx (by rw [← htz, h0, zero_mul])
    have hye : y = (c : R) * e := by
      apply mul_left_cancel₀ hs0
      rw [hsy, he, hc, Subring.coe_mul, mul_assoc]
    have hze : z = (d : R) * e := by
      apply mul_left_cancel₀ ht0
      rw [htz, he, hd, Subring.coe_mul, mul_assoc]
    obtain ⟨uc, huc⟩ := hy c e hye.symm
    obtain ⟨ud, hud⟩ := hz d e hze.symm
    have hdi : (((ud⁻¹ : Sˣ) : S) : R) * (d : R) = 1 := by
      have h := congrArg Subtype.val (Units.inv_mul ud)
      rw [Subring.coe_mul, hud, Subring.coe_one] at h
      exact h
    refine ⟨uc * ud⁻¹, ?_, ?_⟩
    · rw [Units.val_mul, huc, ← mul_assoc, ← hc, hd, mul_assoc, ← hud, Units.mul_inv, mul_one]
    · rw [Units.val_mul, huc, Subring.coe_mul, hze, mul_assoc, ← mul_assoc _ (d : R) e, hdi,
        one_mul]
      exact hye
  · intro h
    obtain ⟨⟨s0, y0, h0, hy0⟩, huniq0⟩ := h 0
    have key : ∀ x : R, ∃ s : S, (s : R) * y0 = x := by
      intro x
      obtain ⟨⟨s, y, hsy, hy⟩, -⟩ := h x
      obtain ⟨u, -, hu⟩ := huniq0 0 0 y y0 (by simp) (by simp) hy hy0
      exact ⟨s * u, by rw [Subring.coe_mul, mul_assoc, ← hu, hsy]⟩
    obtain ⟨s1, hs1⟩ := key 1
    have hy0ne : y0 ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hs1
      exact zero_ne_one hs1
    rw [Subring.eq_top_iff']
    intro x
    obtain ⟨s, hs⟩ := key (x * y0)
    have hsx : (s : R) = x := mul_right_cancel₀ hy0ne hs
    rw [← hsx]
    exact s.2
  · intro h x
    subst h
    exact oma41645_top x
