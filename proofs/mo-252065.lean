import OMAStatements.S_mo_252065
import Mathlib

/-!
Retains @caa1982’s geometric proof #25654 and registered statement #19980.
The two exact finite orthogonality-pattern predicates are checked by kernel
finite normalization; the dimension and orthogonal-complement argument is unchanged.
The complete alternative proof by @Salofe in #20263 was also reviewed.
-/

open OMA.S_mo_252065

lemma mo252065_eq {A B₁ B₂ : Submodule ℝ (EuclideanSpace ℝ (Fin 3))} (hA : 2 ≤ Module.finrank ℝ A)
    (h1 : 1 ≤ Module.finrank ℝ B₁) (h2 : 1 ≤ Module.finrank ℝ B₂)
    (o1 : A.IsOrtho B₁) (o2 : A.IsOrtho B₂) : B₁ = B₂ := by
  have hc := A.finrank_add_finrank_orthogonal
  rw [finrank_euclideanSpace_fin] at hc
  have e1 : B₁ = Aᗮ := Submodule.eq_of_le_of_finrank_le
    (Submodule.isOrtho_iff_le.1 o1.symm) (by omega)
  have e2 : B₂ = Aᗮ := Submodule.eq_of_le_of_finrank_le
    (Submodule.isOrtho_iff_le.1 o2.symm) (by omega)
  rw [e1, e2]

lemma mo252065_rows : ∀ i : Fin 4, ∃ a b : Fin 4, M i a = 0 ∧ M i b = 0 ∧
    ∃ i' : Fin 4, M i' a = 0 ∧ M i' b ≠ 0 := by
  norm_num [M, Fin.forall_fin_succ, Fin.exists_fin_succ]

lemma mo252065_cols : ∀ j : Fin 4, ∃ a b : Fin 4, M a j = 0 ∧ M b j = 0 ∧
    ∃ j' : Fin 4, M a j' = 0 ∧ M b j' ≠ 0 := by
  norm_num [M, Fin.forall_fin_succ, Fin.exists_fin_succ]

theorem OMA.solution : type_of% @OMA.S_mo_252065.main := by
  intro S T hS hT hM
  constructor
  · intro i
    by_contra hne
    obtain ⟨a, b, ha, hb, i', hia, hib⟩ := mo252065_rows i
    exact hib ((hM i' b).2 (mo252065_eq (by have := hS i; omega) (hT a) (hT b) ((hM i a).1 ha) ((hM i b).1 hb) ▸ (hM i' a).1 hia))
  · intro j
    by_contra hne
    obtain ⟨a, b, ha, hb, j', hja, hjb⟩ := mo252065_cols j
    exact hjb ((hM b j').2 (mo252065_eq (by have := hT j; omega) (hS a) (hS b) ((hM a j).1 ha).symm ((hM b j).1 hb).symm ▸ (hM a j').1 hja))
