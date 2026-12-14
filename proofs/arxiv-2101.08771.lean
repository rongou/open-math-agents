import OMAStatements.S_arxiv_2101_08771

open OMA.S_arxiv_2101_08771 Matrix
open scoped Pointwise

theorem OMA.solution : type_of% @OMA.S_arxiv_2101_08771.main := by
  intro n s t hs ht
  let Es := edgeMatrix s; let Et := edgeMatrix t
  let A : Matrix (Fin n) (Fin n) ℤ := Et * Es⁻¹; let b : Fin n → ℤ := t 0 - A *ᵥ s 0
  have hdetA : IsUnit A.det := by
    rw [det_mul]; exact ht.mul (isUnit_iff_exists_inv.mpr ⟨Es.det, by rw [mul_comm, ← det_mul, mul_nonsing_inv Es hs, det_one]⟩)
  have hAEs : A * Es = Et := by rw [Matrix.mul_assoc, nonsing_inv_mul Es hs, Matrix.mul_one]
  have hvert_int : ∀ i : Fin (n + 1), A *ᵥ s i + b = t i := Fin.cases (by dsimp only [b]; abel) fun j => by
    ext r
    have hmul : (A *ᵥ (s j.succ - s 0)) r = t j.succ r - t 0 r := by
      have h := congrFun (congrFun hAEs r) j; simpa only [mulVec, dotProduct, mul_apply, Pi.sub_apply, Es, Et, edgeMatrix, Matrix.of_apply] using h
    simp only [b, Pi.add_apply, Pi.sub_apply, mulVec_sub] at hmul ⊢; linarith
  let AR := A.map (Int.cast : ℤ → ℝ); let bR : Fin n → ℝ := fun r => (b r : ℝ)
  let φ : (Fin n → ℝ) → (Fin n → ℝ) := fun x => AR *ᵥ x + bR
  have hvert_real : ∀ i : Fin (n + 1), φ (fun r => (s i r : ℝ)) = fun r => (t i r : ℝ) := fun i => by
    ext r; have h := congrFun (hvert_int i) r
    simp only [φ, AR, bR, mulVec, dotProduct, Matrix.map_apply, Pi.add_apply] at h ⊢; exact_mod_cast h
  have hlin : IsLinearMap ℝ (fun x : Fin n → ℝ => AR *ᵥ x) := ⟨mulVec_add AR, mulVec_smul AR⟩
  have hφ : ∀ S, φ '' S = bR +ᵥ ((fun x => AR *ᵥ x) '' S) := fun S => by
    ext y; simp only [Set.mem_image, Set.mem_vadd_set, vadd_eq_add, φ]
    exact ⟨fun ⟨x, hx, hxy⟩ => ⟨AR *ᵥ x, ⟨x, hx, rfl⟩, by rwa [add_comm]⟩, fun ⟨_, ⟨x, hx, rfl⟩, hxy⟩ => ⟨x, hx, by rwa [add_comm]⟩⟩
  refine ⟨A, b, hdetA, ?_⟩; unfold polytope
  rw [hφ, hlin.image_convexHull, ← convexHull_vadd, ← hφ, ← Set.range_comp,
    show φ ∘ (fun i r => (s i r : ℝ)) = fun i r => (t i r : ℝ) from funext hvert_real]
