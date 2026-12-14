import OMAStatements.S_mo_281405

open OMA.S_mo_281405

-- Credit: @Oceanswave
/-! Direct proof of `mo-281405`: left multiplication by the adjacent transposition `s i` increases Coxeter length by 1 iff `v⁻¹ i < v⁻¹ (i + 1)`, and `i ↦ s i * v` is injective. -/

theorem OMA.solution : type_of% @OMA.S_mo_281405.main := by
  intro n v
  have hsval : ∀ (i : Fin n) (z : Fin (n + 1)),
      (s i z).val = if z.val = i.val then i.val + 1 else if z.val = i.val + 1 then i.val else z.val := fun i z => by
    simp only [s, Equiv.swap_apply_def, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
    split_ifs <;> simp
  have hord : ∀ (i : Fin n) (x y : Fin (n + 1)),
      ¬ (x.val = i.val ∧ y.val = i.val + 1) → ¬ (x.val = i.val + 1 ∧ y.val = i.val) →
      (s i y < s i x ↔ y < x) := fun i x y h1 h2 => by
    simp only [Fin.lt_def, hsval]
    split_ifs <;> omega
  have hinc : ∀ (u : Equiv.Perm (Fin (n + 1))) (i : Fin n), u⁻¹ i.castSucc < u⁻¹ i.succ →
      length (s i * u) = length u + 1 := fun u i hab => by
    set a := u⁻¹ i.castSucc
    set b := u⁻¹ i.succ
    have hnot : (a, b) ∉ Finset.univ.filter (fun p : Fin (n + 1) × Fin (n + 1) => p.1 < p.2 ∧ u p.2 < u p.1) := fun h => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, a, b, Equiv.Perm.coe_inv, Equiv.apply_symm_apply, Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at h
      omega
    have hins : Finset.univ.filter (fun p : Fin (n + 1) × Fin (n + 1) => p.1 < p.2 ∧ (s i * u) p.2 < (s i * u) p.1) =
        insert (a, b) (Finset.univ.filter (fun p : Fin (n + 1) × Fin (n + 1) => p.1 < p.2 ∧ u p.2 < u p.1)) := by
      apply Finset.ext
      rintro ⟨p₁, p₂⟩
      rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, Prod.mk.injEq, Equiv.Perm.mul_apply]
      by_cases hp : p₁ = a ∧ p₂ = b
      · rcases hp with ⟨rfl, rfl⟩
        constructor
        · intro _
          exact Or.inl ⟨rfl, rfl⟩
        · intro _
          refine ⟨hab, ?_⟩
          simp only [a, b, s, Equiv.Perm.coe_inv, Equiv.apply_symm_apply,
            Equiv.swap_apply_left, Equiv.swap_apply_right, Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
          omega
      · simp only [hp, false_or]
        refine and_congr_right fun hlt => hord i (u p₁) (u p₂)
          (fun ⟨h1, h2⟩ => hp ⟨Equiv.Perm.eq_inv_iff_eq.mpr (Fin.ext h1 : u p₁ = i.castSucc),
            Equiv.Perm.eq_inv_iff_eq.mpr (Fin.ext h2 : u p₂ = i.succ)⟩)
          (fun ⟨h1, h2⟩ => by
            have hp1 : p₁ = b := Equiv.Perm.eq_inv_iff_eq.mpr (Fin.ext h1 : u p₁ = i.succ)
            have hp2 : p₂ = a := Equiv.Perm.eq_inv_iff_eq.mpr (Fin.ext h2 : u p₂ = i.castSucc)
            rw [hp1, hp2] at hlt
            exact lt_asymm hab hlt)
    dsimp only [length]
    rw [hins, Finset.card_insert_of_notMem hnot]
  have hiff : ∀ i : Fin n, length (s i * v) = length v + 1 ↔
      v⁻¹ i.castSucc < v⁻¹ i.succ := fun i => ⟨fun h => by
    by_contra hle
    have hlt : v⁻¹ i.succ < v⁻¹ i.castSucc := lt_of_le_of_ne (le_of_not_gt hle) (v⁻¹.injective.ne (Fin.castSucc_lt_succ (i := i)).ne')
    have h2 : (s i * v)⁻¹ i.castSucc < (s i * v)⁻¹ i.succ := by
      simpa only [mul_inv_rev, Equiv.Perm.mul_apply, s, Equiv.swap_inv, Equiv.swap_apply_left, Equiv.swap_apply_right] using hlt
    have hback := hinc (s i * v) i h2
    rw [show s i * (s i * v) = v from Equiv.swap_mul_self_mul _ _ _] at hback
    omega, hinc v i⟩
  have hinj : Function.Injective (fun i : Fin n => s i * v) := fun i j hij => by
    have h1 := congrArg (fun p : Equiv.Perm (Fin (n + 1)) => (p i.castSucc).val) (mul_right_cancel hij)
    simp only [hsval, Fin.val_castSucc] at h1
    split_ifs at h1 <;> exact Fin.ext (by omega)
  set A := Finset.univ.filter fun i : Fin n => v⁻¹ i.castSucc < v⁻¹ i.succ
  refine ⟨fun ⟨w, hw⟩ => Finset.card_le_one.mpr fun i hi j hj =>
      hinj ((hw i ((hiff i).mpr (Finset.mem_filter.mp hi).2)).symm.trans (hw j ((hiff j).mpr (Finset.mem_filter.mp hj).2))),
    fun hle => ?_⟩
  by_cases hne : A.Nonempty
  · obtain ⟨i₀, hi₀⟩ := hne
    exact ⟨s i₀ * v, fun i hi => by
      rw [Finset.card_le_one.mp hle i₀ hi₀ i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hiff i).mp hi⟩)]⟩
  · exact ⟨1, fun i hi => (hne ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hiff i).mp hi⟩⟩).elim⟩

