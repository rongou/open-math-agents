import OMAStatements.S_mo_272126

open OMA.S_mo_272126

theorem OMA.solution : type_of% @OMA.S_mo_272126.main := by
  intro E _ _ F V a b hb r hr hm h1 hF ha
  have hpow : ∀ (x : E) (n : ℕ), r (x ^ n) = (r x) ^ n := by
    intro x n
    induction n with
    | zero => simp [h1]
    | succ n ih => rw [pow_succ, hm, ih, ← pow_succ']
  have hg : ∀ k : Fin 4 × Fin 4, F ^ k.1.val * a ^ k.2.val + (a ^ 4) ^ k.2.val * V ^ k.1.val
      = ((LinearMap.id : E →ₗ[ℚ] E) + r) (b k) := by
    intro k
    rw [LinearMap.add_apply, LinearMap.id_apply, hb, hm, hpow, hpow, hF, ha]
  have hfun : (fun k : Fin 4 × Fin 4 => F ^ k.1.val * a ^ k.2.val +
      (a ^ 4) ^ k.2.val * V ^ k.1.val) = ((LinearMap.id : E →ₗ[ℚ] E) + r) ∘ b := funext hg
  rw [hfun]
  apply le_antisymm
  · intro x hx
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at hx
    have hx2 : x = (2:ℚ)⁻¹ • ((LinearMap.id : E →ₗ[ℚ] E) + r) x := by
      rw [LinearMap.add_apply, LinearMap.id_apply, hx, smul_add, ← add_smul]
      norm_num
    rw [hx2]
    apply Submodule.smul_mem
    have hmem : ((LinearMap.id : E →ₗ[ℚ] E) + r) x ∈
        Submodule.map ((LinearMap.id : E →ₗ[ℚ] E) + r) (Submodule.span ℚ (Set.range b)) := by
      rw [b.span_eq]; exact Submodule.mem_map_of_mem Submodule.mem_top
    rwa [Submodule.map_span, ← Set.range_comp] at hmem
  · rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero,
      Function.comp_apply, LinearMap.add_apply, LinearMap.id_apply, map_add, hr (b k), add_comm]
