import OMAStatements.S_mo_416078

open OMA.S_mo_416078

namespace OMA.P_mo_416078

noncomputable def chi (k : ℤ) : ℂˣ →* ℂ where
  toFun t := (t : ℂ) ^ k
  map_one' := by simp
  map_mul' a b := by simp [mul_zpow]

lemma chi_inj : Function.Injective chi := by
  intro a b h
  have h2 := DFunLike.congr_fun h (Units.mk0 (2 : ℂ) (by norm_num))
  simp only [chi, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mk0] at h2
  have h3 : (((2 : ℝ) ^ a : ℝ) : ℂ) = (((2 : ℝ) ^ b : ℝ) : ℂ) := by
    rw [Complex.ofReal_zpow, Complex.ofReal_zpow, Complex.ofReal_ofNat]
    exact h2
  exact zpow_right_injective₀ (by norm_num : (0 : ℝ) < 2) (by norm_num) (Complex.ofReal_injective h3)

lemma chi_li : LinearIndependent ℂ (fun k : ℤ => ((chi k : ℂˣ →* ℂ) : ℂˣ → ℂ)) :=
  (linearIndependent_monoidHom ℂˣ ℂ).comp chi chi_inj

noncomputable def compL : (ℤ →₀ ℂ) →ₗ[ℂ] (ℤ →₀ (ℤ →₀ ℂ)) :=
  Finsupp.lsum ℂ (fun i => (Finsupp.lsingle i).comp (Finsupp.lsingle i))

lemma compL_eq (v : ℤ →₀ ℂ) :
    compL v = v.sum (fun k a => Finsupp.single k (Finsupp.single k a)) := rfl

lemma compL_apply (v : ℤ →₀ ℂ) (i : ℤ) : compL v i = Finsupp.single i (v i) := by
  classical
  rw [compL_eq, Finsupp.sum_apply]
  simp only [Finsupp.single_apply]
  rw [Finsupp.sum_ite_eq']
  split_ifs with hi
  · rfl
  · simp only [Finsupp.notMem_support_iff] at hi
    simp [hi]

noncomputable def D : Weights (ℤ →₀ ℂ) where
  comp := compL
  total v := by
    classical
    have : (compL v).sum (fun _ w => w) = v.sum (fun i a => Finsupp.single i a) := by
      rw [compL_eq, Finsupp.sum_sum_index]
      · apply Finsupp.sum_congr
        intro i _
        rw [Finsupp.sum_single_index rfl]
      · intro _; rfl
      · intro _ _ _; rfl
    rw [this, Finsupp.sum_single]
  proj v i j := by
    classical
    rw [compL_apply, compL_apply, Finsupp.single_apply]
    by_cases h : i = j
    · subst h; simp
    · simp [h, Ne.symm h]

end OMA.P_mo_416078

open OMA.P_mo_416078 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_416078.main) := by
  classical
  intro h
  obtain ⟨E, hE⟩ := h (ℤ →₀ ℂ) D
  let f : (ℤ →₀ ℂ) →ₗ[ℂ] ℂ := Finsupp.linearCombination ℂ (fun _ => (1 : ℂ))
  obtain ⟨m, hm⟩ := Infinite.exists_notMem_finset (E.comp f).support
  set x : ℤ →₀ ℂ := Finsupp.single (-m) 1 with hx
  have key : ∀ t : ℂˣ, act E t f x = (t : ℂ) ^ m := by
    intro t
    have h1 := hE t f x
    have hD : act D t x = ((t : ℂ) ^ (-m)) • x := by
      simp only [act, D]
      rw [hx]
      have : compL (Finsupp.single (-m) (1 : ℂ)) =
          Finsupp.single (-m) (Finsupp.single (-m) 1) := by
        ext i : 1
        rw [compL_apply, Finsupp.single_apply, Finsupp.single_apply]
        split_ifs with h
        · subst h; rfl
        · simp
      rw [this, Finsupp.sum_single_index]
      simp
    rw [hD, LinearMap.map_smul] at h1
    have hf : f x = 1 := by simp [f, hx]
    rw [hf, smul_eq_mul] at h1
    have ht : (t : ℂ) ≠ 0 := t.ne_zero
    rw [zpow_neg] at h1
    field_simp at h1
    rw [h1]
  have hmem : ((chi m : ℂˣ →* ℂ) : ℂˣ → ℂ) ∈ Submodule.span ℂ
      ((fun k : ℤ => ((chi k : ℂˣ →* ℂ) : ℂˣ → ℂ)) '' ((E.comp f).support : Set ℤ)) := by
    have : ((chi m : ℂˣ →* ℂ) : ℂˣ → ℂ) =
        ∑ k ∈ (E.comp f).support, ((E.comp f) k x) • ((chi k : ℂˣ →* ℂ) : ℂˣ → ℂ) := by
      funext t
      rw [Finset.sum_apply]
      have := key t
      simp only [act, Finsupp.sum] at this
      simp only [chi, MonoidHom.coe_mk, OneHom.coe_mk, Pi.smul_apply, smul_eq_mul]
      rw [← this, LinearMap.sum_apply]
      apply Finset.sum_congr rfl
      intro k _
      rw [LinearMap.smul_apply, smul_eq_mul]
      ring
    rw [this]
    apply Submodule.sum_mem
    intro k hk
    apply Submodule.smul_mem
    apply Submodule.subset_span
    exact ⟨k, hk, rfl⟩
  exact chi_li.notMem_span_image (by simpa using hm) hmem
