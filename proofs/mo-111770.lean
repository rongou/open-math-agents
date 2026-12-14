import OMAStatements.S_mo_111770

open OMA.S_mo_111770

theorem OMA.solution : type_of% @OMA.S_mo_111770.main := by
  classical
  intro n z
  let w (m : Multiset ℕ) : ℂ :=
    ((((-1 : ℤˣ) ^ (m.sum + m.card) : ℤˣ) : ℤ) : ℂ) *
    (z + Real.eulerMascheroniConstant) ^ (n - m.sum) *
    (m.map fun j => riemannZeta (j : ℂ)).prod
  have hmem (m : Multiset ℕ) : m ∈ shapes n ↔ m.sum ≤ n ∧ ∀ j ∈ m, 2 ≤ j := by
    simp only [shapes, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image,
      Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨k, hk, p, hp, rfl⟩
      exact ⟨by simpa only [p.parts_sum] using (Nat.lt_succ_iff.mp hk : k ≤ n), hp⟩
    · rintro ⟨hk, hp⟩
      exact ⟨m.sum, Nat.lt_succ_of_le hk, ⟨m, fun hj => lt_of_lt_of_le (by decide : 0 < 2) (hp _ hj), rfl⟩, hp, rfl⟩
  have hmaps : Set.MapsTo
      (fun σ : Equiv.Perm (Fin n) => σ.cycleType) (Finset.univ : Finset (Equiv.Perm (Fin n))) (shapes n) := by
    intro σ _
    exact (hmem _).2 ⟨by simpa using σ.sum_cycleType_le,
      fun _ hj => Equiv.Perm.two_le_of_mem_cycleType hj⟩
  trans ∑ σ : Equiv.Perm (Fin n), w σ.cycleType
  · rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    apply Finset.sum_congr rfl
    intro m hm
    let d := Nat.factorial (n - m.sum) * m.prod *
      ∏ j ∈ m.toFinset, Nat.factorial (m.count j)
    have hc := Equiv.Perm.card_of_cycleType_mul_eq (Fin n) m
    simp only [Fintype.card_fin, if_pos ((hmem _).mp hm)] at hc
    have hd : d ≠ 0 := by
      intro h
      change _ * d = _ at hc
      rw [h, mul_zero] at hc
      exact (Nat.factorial_ne_zero _ hc.symm)
    have hcount : ((Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ.cycleType = m)).card : ℂ)
        = (Nat.factorial n : ℂ) / d := by
      apply (eq_div_iff (by exact_mod_cast hd)).mpr
      exact_mod_cast hc
    rw [Finset.sum_congr rfl fun σ hσ => congrArg w (Finset.mem_filter.mp hσ).2,
      Finset.sum_const, nsmul_eq_mul, hcount]
    simp only [w, d, mul_assoc]
  · apply Finset.sum_congr rfl
    intro σ _
    rw [σ.sign_of_cycleType, σ.card_fixedPoints, Fintype.card_fin]

