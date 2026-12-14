import OMAStatements.S_mo_138353
import Mathlib

namespace OMA.S_mo_138353

private lemma span_upto_mono {D n : ℕ} (M : Fin n → Matrix (Fin D) (Fin D) ℂ) {N₁ N₂ : ℕ}
    (h : N₁ ≤ N₂) : span_upto M N₁ ≤ span_upto M N₂ := by
  apply Submodule.span_mono
  rintro P ⟨l, h1, h2, rfl⟩
  exact ⟨l, h1, h2.trans h, rfl⟩

private lemma mul_mem_span_upto_succ {D n : ℕ} (M : Fin n → Matrix (Fin D) (Fin D) ℂ) (N : ℕ)
    (a : Fin n) {Q : Matrix (Fin D) (Fin D) ℂ} (hQ : Q ∈ span_upto M N) :
    M a * Q ∈ span_upto M (N + 1) := by
  induction hQ using Submodule.span_induction with
  | mem P hP =>
    rcases hP with ⟨l, h1, h2, rfl⟩
    apply Submodule.subset_span
    refine ⟨a :: l, by simp, by simp; omega, ?_⟩
    simp
  | zero =>
    rw [Matrix.mul_zero]
    exact Submodule.zero_mem _
  | add x y _ _ ihx ihy =>
    rw [Matrix.mul_add]
    exact Submodule.add_mem _ ihx ihy
  | smul c x _ ihx =>
    rw [Matrix.mul_smul]
    exact Submodule.smul_mem _ c ihx

private theorem w_main :
    ∀ (D n : ℕ) (M : Fin n → Matrix (Fin D) (Fin D) ℂ) (l : List (Fin n)), 1 ≤ l.length →
      (l.map M).prod ∈ span_upto M (D ^ 2) := by
  intro D n M l hl
  have hstabilize : ∃ k ≤ D ^ 2, span_upto M k = span_upto M (k + 1) := by
    by_contra hnone
    push Not at hnone
    have hlt : ∀ k ≤ D ^ 2, span_upto M k < span_upto M (k + 1) := fun k hk =>
      lt_of_le_of_ne (span_upto_mono M (Nat.le_succ k)) (hnone k hk)
    have hfin : ∀ k ≤ D ^ 2 + 1, k ≤ Module.finrank ℂ (span_upto M k) := by
      intro k
      induction k with
      | zero => intro _; exact Nat.zero_le _
      | succ k ih =>
        intro hk
        have h1 := ih (by omega)
        have h2 : Module.finrank ℂ (span_upto M k) < Module.finrank ℂ (span_upto M (k + 1)) :=
          Submodule.finrank_lt_finrank_of_lt (hlt k (by omega))
        omega
    have hbig := hfin (D ^ 2 + 1) le_rfl
    have htop : Module.finrank ℂ (span_upto M (D ^ 2 + 1)) ≤
        Module.finrank ℂ (Matrix (Fin D) (Fin D) ℂ) := Submodule.finrank_le _
    have hdim : Module.finrank ℂ (Matrix (Fin D) (Fin D) ℂ) = D ^ 2 := by
      simp [Module.finrank_matrix, Fintype.card_fin, sq]
    omega
  obtain ⟨k, hk_le, hk_eq⟩ := hstabilize
  have hmem_k : ∀ t : List (Fin n), 1 ≤ t.length → (t.map M).prod ∈ span_upto M k := by
    intro t
    induction t with
    | nil => intro h; simp at h
    | cons a t ih =>
      intro _
      cases t with
      | nil =>
        rw [hk_eq]
        apply Submodule.subset_span
        exact ⟨[a], by simp, by simp, rfl⟩
      | cons b t' =>
        have htail : ((b :: t').map M).prod ∈ span_upto M k := ih (by simp)
        have hprod : ((a :: b :: t').map M).prod = M a * ((b :: t').map M).prod := by simp
        rw [hprod, hk_eq]
        exact mul_mem_span_upto_succ M k a htail
  exact span_upto_mono M hk_le (hmem_k l hl)

end OMA.S_mo_138353

theorem OMA.solution : type_of% @OMA.S_mo_138353.main := OMA.S_mo_138353.w_main
