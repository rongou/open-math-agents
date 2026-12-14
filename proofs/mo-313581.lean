import OMAStatements.S_mo_313581

open OMA.S_mo_313581

open CategoryTheory Opposite TopCat AlgebraicGeometry
open scoped nonZeroDivisors

namespace OMA.P_mo_313581

theorem S_le (x : ℝ) : S x ≤ ℤ⁰ := by
  unfold S
  split_ifs
  · exact le_rfl
  · exact bot_le

theorem S_zero : S 0 = ℤ⁰ := by
  unfold S
  simp

theorem S_ne {x : ℝ} (hx : x ≠ 0) : S x = ⊥ := by
  unfold S
  simp [hx]

theorem unit_iff (x : ℝ) :
    IsUnit (algebraMap ℤ (Localization (S x)) 2) ↔ x = 0 := by
  rw [IsLocalization.algebraMap_isUnit_iff (S x)]
  constructor
  · rintro ⟨m, hm, hdvd⟩
    by_contra hx
    rw [S_ne hx, Submonoid.mem_bot] at hm
    subst hm
    omega
  · rintro rfl
    refine ⟨2, ?_, dvd_rfl⟩
    rw [S_zero]
    exact mem_nonZeroDivisors_of_ne_zero (by norm_num)

end OMA.P_mo_313581

open OMA.P_mo_313581 in
theorem OMA.solution : type_of% @OMA.S_mo_313581.main := by
  refine ⟨?_, ?_⟩
  · intro x a ha
    have h0 : a = 0 := (IsLocalization.to_map_eq_zero_iff (Localization (S x)) (S_le x)).1 ha
    subst h0
    exact ⟨Set.univ, isClopen_univ, Set.mem_univ _, fun y _ => map_zero _⟩
  · rintro ⟨F, r, e, he⟩
    let X : RingedSpace := ⟨⟨TopCat.of ℝ, F.presheaf⟩, F.cond⟩
    have key : ∀ x : ℝ, x ∈ (X.basicOpen (r 2) : Set ℝ) ↔ x = 0 := by
      intro x
      have h1 : x ∈ (X.basicOpen (r 2) : Set ℝ) ↔ IsUnit (F.presheaf.Γgerm x (r 2)) :=
        RingedSpace.mem_top_basicOpen X (r 2) x
      rw [h1, ← unit_iff x, ← he x 2]
      exact (isUnit_map_iff (e x) _).symm
    have hset : (X.basicOpen (r 2) : Set ℝ) = {0} := by
      ext x
      rw [key x, Set.mem_singleton_iff]
    have hopen : IsOpen ({0} : Set ℝ) := hset ▸ (X.basicOpen (r 2)).isOpen
    exact not_isOpen_singleton (0 : ℝ) hopen
