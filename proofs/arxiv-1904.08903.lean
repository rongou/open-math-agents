import OMAStatements.S_arxiv_1904_08903

open OMA.S_arxiv_1904_08903

namespace OMA.P_arxiv_1904_08903

lemma inc_mulVec {n w : ℕ} (S : Finset (Label n w)) (x : Fin n → ℝ) (e : S) :
    (incidence S).mulVec x e = x e.val.1.val.1 + x e.val.1.val.2 := by
  simp [Matrix.mulVec, dotProduct, incidence, add_mul, Finset.sum_add_distrib, ite_mul]

lemma aug_mulVec {n w : ℕ} (S : Finset (Label n w)) (y : Option (Fin n) → ℝ) :
    (augmented S).mulVec y = y none • heights S + (incidence S).mulVec (fun j => y (some j)) := by
  funext e
  simp [Matrix.mulVec, dotProduct, Fintype.sum_option, augmented, mul_comm]

lemma normals_eq {n w : ℕ} (S : Finset (Label n w)) :
    normals S = (incidence S).mulVecLin := by
  apply LinearMap.ext
  intro x
  funext e
  simp [normals, inc_mulVec]

lemma ker_eq {n w : ℕ} (S : Finset (Label n w)) :
    Module.finrank ℝ (LinearMap.ker (normals S)) = n - (incidence S).rank := by
  have h := LinearMap.finrank_range_add_finrank_ker (normals S)
  rw [Module.finrank_fin_fun, normals_eq] at h
  have : (incidence S).rank = Module.finrank ℝ (LinearMap.range (incidence S).mulVecLin) := rfl
  rw [normals_eq]
  omega

lemma solv_iff {n w : ℕ} (l : ℕ) (S : Finset (Label n w)) :
    (∃ x : Fin n → ℝ, ∀ e : S,
      x e.val.1.val.1 + x e.val.1.val.2 = (heights S e) - l) ↔
      (incidence S).rank = (augmented S).rank := by
  set V := LinearMap.range (incidence S).mulVecLin with hV
  set W := LinearMap.range (augmented S).mulVecLin with hW
  have hVW : V ≤ W := by
    rintro _ ⟨x, rfl⟩
    refine ⟨fun o => o.elim 0 x, ?_⟩
    simp only [Matrix.mulVecLin_apply, aug_mulVec]
    simp
  have hhW : heights S ∈ W := by
    refine ⟨fun o => o.elim 1 0, ?_⟩
    simp only [Matrix.mulVecLin_apply, aug_mulVec]
    simp only [Option.elim, one_smul]
    show heights S + (incidence S).mulVec 0 = heights S
    rw [Matrix.mulVec_zero, add_zero]
  have key : (∃ x : Fin n → ℝ, ∀ e : S,
      x e.val.1.val.1 + x e.val.1.val.2 = (heights S e) - l) ↔ heights S ∈ V := by
    constructor
    · rintro ⟨x, hx⟩
      refine ⟨fun j => x j + (l : ℝ) / 2, ?_⟩
      funext e
      rw [Matrix.mulVecLin_apply, inc_mulVec, ← sub_eq_zero]
      have := hx e
      linarith
    · rintro ⟨x, hx⟩
      refine ⟨fun j => x j - (l : ℝ) / 2, fun e => ?_⟩
      have := congrFun hx e
      rw [Matrix.mulVecLin_apply, inc_mulVec] at this
      simp only
      linarith
  rw [key]
  show heights S ∈ V ↔ Module.finrank ℝ V = Module.finrank ℝ W
  constructor
  · intro hh
    have hWV : W ≤ V := by
      rintro _ ⟨y, rfl⟩
      rw [Matrix.mulVecLin_apply, aug_mulVec]
      exact V.add_mem (V.smul_mem _ hh) ⟨_, rfl⟩
    rw [le_antisymm hVW hWV]
  · intro hr
    rw [Submodule.eq_of_le_of_finrank_eq hVW hr]
    exact hhW

end OMA.P_arxiv_1904_08903

theorem OMA.solution : type_of% @OMA.S_arxiv_1904_08903.main := by
  intro n l m _
  unfold charPoly
  refine Finset.sum_congr rfl (fun S _ => ?_)
  rw [OMA.P_arxiv_1904_08903.ker_eq]
  have hiff := OMA.P_arxiv_1904_08903.solv_iff l S
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (hiff.1 h1) h2
  · exact absurd (hiff.2 h2) h1
  · rfl
