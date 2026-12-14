import OMAStatements.S_arxiv_1801_01942

open OMA.S_arxiv_1801_01942

namespace OMA.P_arxiv_1801_01942

lemma key (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (p : ℕ) (X : Module.End ℂ V) (hp : 1 < p) (hX : X ^ p = 1) :
    (cyclicNorm p X).range = LinearMap.ker (X - 1) ∧
    LinearMap.range (X - 1) = (cyclicNorm p X).ker := by
  have h1 : (X - 1) * cyclicNorm p X = 0 := by
    unfold cyclicNorm; rw [mul_geom_sum, hX, sub_self]
  have h2 : cyclicNorm p X * (X - 1) = 0 := by
    unfold cyclicNorm; rw [geom_sum_mul, hX, sub_self]
  have hA : (cyclicNorm p X).range = LinearMap.ker (X - 1) := by
    apply le_antisymm
    · rintro v ⟨w, rfl⟩
      rw [LinearMap.mem_ker, ← Module.End.mul_apply, h1, LinearMap.zero_apply]
    · intro v hv
      rw [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero] at hv
      have hr : ∀ r : ℕ, (X ^ r) v = v := by
        intro r
        induction r with
        | zero => simp
        | succ n ih => rw [pow_succ, Module.End.mul_apply, hv, ih]
      have hN : ∀ w : V, (X w = w) → cyclicNorm p X w = (p : ℂ) • w := by
        intro w hw
        have hr' : ∀ r : ℕ, (X ^ r) w = w := by
          intro r
          induction r with
          | zero => simp
          | succ n ih => rw [pow_succ, Module.End.mul_apply, hw, ih]
        unfold cyclicNorm
        rw [LinearMap.sum_apply]
        simp [hr', Nat.cast_smul_eq_nsmul]
      have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
      refine ⟨((p : ℂ)⁻¹) • v, ?_⟩
      rw [hN _ (by rw [LinearMap.map_smul, hv]), smul_smul, mul_inv_cancel₀ hp0, one_smul]
  refine ⟨hA, ?_⟩
  have hle : LinearMap.range (X - 1) ≤ (cyclicNorm p X).ker := by
    rintro v ⟨w, rfl⟩
    rw [LinearMap.mem_ker, ← Module.End.mul_apply, h2, LinearMap.zero_apply]
  apply Submodule.eq_of_le_of_finrank_eq hle
  have e1 := LinearMap.finrank_range_add_finrank_ker (X - 1)
  have e2 := LinearMap.finrank_range_add_finrank_ker (cyclicNorm p X)
  rw [hA] at e2
  omega

end OMA.P_arxiv_1801_01942

open OMA.P_arxiv_1801_01942 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1801_01942.main := by
  intro V _ _ _ p X l hp hX hl
  obtain ⟨m, -, hm⟩ := Nat.exists_mul_mod_eq_one_of_coprime hl hp
  have hXm : (X ^ l) ^ m = X := by
    rw [← pow_mul, ← Nat.div_add_mod (l * m) p, hm, pow_add, pow_mul, hX, one_pow, one_mul,
      pow_one]
  set A : Module.End ℂ V := ∑ i ∈ Finset.range l, X ^ i
  set B : Module.End ℂ V := ∑ j ∈ Finset.range m, (X ^ l) ^ j
  have e1 : X ^ l - 1 = A * (X - 1) := (geom_sum_mul X l).symm
  have e2 : X ^ l - 1 = (X - 1) * A := (mul_geom_sum X l).symm
  have e3 : X - 1 = B * (X ^ l - 1) := by
    have := geom_sum_mul (X ^ l) m
    rw [hXm] at this
    exact this.symm
  have e4 : X - 1 = (X ^ l - 1) * B := by
    have := mul_geom_sum (X ^ l) m
    rw [hXm] at this
    exact this.symm
  have hker : LinearMap.ker (X ^ l - 1) = LinearMap.ker (X - 1) := by
    apply le_antisymm
    · rw [e3, Module.End.mul_eq_comp]; exact LinearMap.ker_le_ker_comp _ _
    · rw [e1, Module.End.mul_eq_comp]; exact LinearMap.ker_le_ker_comp _ _
  have hran : LinearMap.range (X ^ l - 1) = LinearMap.range (X - 1) := by
    apply le_antisymm
    · rw [e2, Module.End.mul_eq_comp]; exact LinearMap.range_comp_le_range _ _
    · rw [e4, Module.End.mul_eq_comp]; exact LinearMap.range_comp_le_range _ _
  obtain ⟨k1, k2⟩ := key V p X hp hX
  exact ⟨by rw [hker, k1], by rw [hran, k2]⟩
