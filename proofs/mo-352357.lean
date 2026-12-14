import OMAStatements.S_mo_352357

open OMA.S_mo_352357

theorem OMA.solution : type_of% @OMA.S_mo_352357.main := by
  intro R inst hn he a
  have annmem (b x : Rᵐᵒᵖ) : x ∈ annihilator b ↔ x * b = 0 := by
    rfl
  obtain ⟨K, L, hc, hle, hess⟩ := he (annihilator a)
  have hK : K ≤ annihilator a := by
    intro k hk
    apply (annmem a k).mpr
    apply hn
    refine ⟨le_top, ?_⟩
    intro J _ hJ
    obtain ⟨j, hj, hj0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ
    by_cases h : j * k = 0
    · exact ⟨j, hj, (annmem _ _).mpr (by rw [← mul_assoc, h, zero_mul]), hj0⟩
    · let P : Ideal Rᵐᵒᵖ := Ideal.span {j * k}
      have hp : P ≤ K := by
        intro x hx
        obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.mp hx
        exact K.mul_mem_left t (K.mul_mem_left j hk)
      have hp0 : P ≠ ⊥ := by
        intro hp'
        have hm : j * k ∈ P := Ideal.mem_span_singleton_self _
        rw [hp', Submodule.mem_bot] at hm
        exact h hm
      obtain ⟨z, hz, hza, hz0⟩ := hess P hp hp0
      obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp hz
      refine ⟨t * j, J.mul_mem_left t hj, (annmem _ _).mpr ?_, ?_⟩
      · rw [mul_assoc, ← mul_assoc j k a, ← mul_assoc, ht]
        exact (annmem _ _).mp hza
      · intro hzero
        apply hz0
        rw [← ht, ← mul_assoc, hzero, zero_mul]
  have htop : (1 : Rᵐᵒᵖ) ∈ K ⊔ L := by rw [hc.sup_eq_top]; trivial
  obtain ⟨e, heK, f, hfL, hef⟩ := Submodule.mem_sup.mp htop
  have hfix : ∀ x ∈ K, x * e = x := by
    intro x hx
    have hsum : x * e + x * f = x := by rw [← mul_add, hef, mul_one]
    have hfK : x * f ∈ K := by
      have hsub : x - x * e ∈ K := K.sub_mem hx (K.mul_mem_left x heK)
      have heq : x - x * e = x * f := by exact sub_eq_of_eq_add (by simpa [add_comm] using hsum.symm)
      exact heq ▸ hsub
    have hf0 : x * f = 0 :=
      Submodule.disjoint_def.mp hc.disjoint _ hfK (L.mul_mem_left x hfL)
    simpa [hf0] using hsum
  refine ⟨e, hfix e heK, ?_⟩
  intro x
  constructor
  · intro hx
    exact ⟨x, (hfix x (hle ((annmem _ _).mpr hx))).symm⟩
  · rintro ⟨y, rfl⟩
    exact (annmem _ _).mp (hK (K.mul_mem_left y heK))
