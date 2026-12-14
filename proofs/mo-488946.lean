import OMAStatements.S_mo_488946
import Mathlib.GroupTheory.SemidirectProduct

theorem OMA.solution : type_of% @OMA.S_mo_488946.main := by
  intro N _ x hx φ hφ
  set t : N ⋊[φ] Multiplicative ℤ := SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ))
  set H : Subgroup (N ⋊[φ] Multiplicative ℤ) :=
    Subgroup.closure {SemidirectProduct.inl (x 0), t}
  have hx0 : SemidirectProduct.inl (x 0) ∈ H := Subgroup.subset_closure (by simp)
  have ht : t ∈ H := Subgroup.subset_closure (by simp)
  have hconj : ∀ n : N,
      t * SemidirectProduct.inl n * t⁻¹ =
        SemidirectProduct.inl (φ (Multiplicative.ofAdd (1 : ℤ)) n) := by
    intro n
    ext <;> simp [t]
  have hconj_inv : ∀ n : N,
      t⁻¹ * SemidirectProduct.inl n * t =
        SemidirectProduct.inl ((φ (Multiplicative.ofAdd (1 : ℤ)))⁻¹ n) := by
    intro n
    ext <;> simp [t, ← map_inv]
  have hxn : ∀ k : ℤ, SemidirectProduct.inl (x k) ∈ H := by
    intro k
    refine Int.induction_on k hx0 ?_ ?_
    · intro i hi
      have h1 : t * SemidirectProduct.inl (x (i : ℤ)) * t⁻¹ ∈ H :=
        H.mul_mem (H.mul_mem ht hi) (H.inv_mem ht)
      rwa [hconj, hφ] at h1
    · intro i hi
      have h1 : t⁻¹ * SemidirectProduct.inl (x (-(i : ℤ))) * t ∈ H :=
        H.mul_mem (H.mul_mem (H.inv_mem ht) hi) ht
      rw [hconj_inv] at h1
      have h2 : (φ (Multiplicative.ofAdd (1 : ℤ)))⁻¹ (x (-(i : ℤ))) = x (-(i : ℤ) - 1) := by
        have hstep := hφ (-(i : ℤ) - 1)
        have hsub : (-(i : ℤ) - 1) + 1 = -(i : ℤ) := by omega
        rw [hsub] at hstep
        rw [← hstep]
        exact (φ (Multiplicative.ofAdd (1 : ℤ))).symm_apply_apply _
      rwa [h2] at h1
  have hinl : ∀ n : N, SemidirectProduct.inl n ∈ H := by
    have hle : Subgroup.closure (Set.range x) ≤ H.comap SemidirectProduct.inl := by
      rw [Subgroup.closure_le]
      rintro _ ⟨k, rfl⟩
      exact hxn k
    intro n
    have hn : n ∈ Subgroup.closure (Set.range x) := by rw [hx]; trivial
    exact hle hn
  have hinr : ∀ g : Multiplicative ℤ, SemidirectProduct.inr g ∈ H := by
    intro g
    have hpow : SemidirectProduct.inr g = t ^ (Multiplicative.toAdd g) := by
      rw [← map_zpow]
      congr 1
      change g = (Multiplicative.ofAdd (1 : ℤ)) ^ (Multiplicative.toAdd g)
      rw [← ofAdd_zsmul, zsmul_eq_mul, Int.cast_id, mul_one, ofAdd_toAdd]
    rw [hpow]
    exact H.zpow_mem ht _
  rw [eq_top_iff]
  intro p _
  have hp : p = SemidirectProduct.inl p.left * SemidirectProduct.inr p.right := by
    ext <;> simp
  rw [hp]
  exact H.mul_mem (hinl p.left) (hinr p.right)
