import OMAStatements.S_mo_278118
import Mathlib
-- Credit: @pankajarm

namespace OMA.X198w7C

open OMA.S_mo_278118

lemma part1 (K : Type) [Field K] (n m : ℕ) (g : Matrix (Fin n) (Fin n) K) (hg : isBorel g)
    (v : Fin n → K) (hv : v ∈ stdFlag K n m) : g.mulVec v ∈ stdFlag K n m := by
  intro i hi
  simp only [Matrix.mulVec, dotProduct]
  apply Finset.sum_eq_zero
  intro j _
  rcases lt_or_ge j i with h | h
  · rw [hg.2 i j h, zero_mul]
  · rw [hv j (le_trans hi (by exact_mod_cast h)), mul_zero]

def elemM (K : Type) [Field K] (n : ℕ) (a k : Fin n) : Matrix (Fin n) (Fin n) K :=
  1 + Matrix.single a k 1

lemma elemM_apply (K : Type) [Field K] (n : ℕ) (a k i j : Fin n) :
    elemM K n a k i j = (1 : Matrix (Fin n) (Fin n) K) i j + Matrix.single a k (1 : K) i j := rfl

lemma elem_borel (K : Type) [Field K] (n : ℕ) (a k : Fin n) (hk : a < k) :
    isBorel (elemM K n a k) := by
  have low : ∀ i j : Fin n, j < i →
      (elemM K n a k) i j = 0 := by
    intro i j hij
    rw [elemM_apply, Matrix.one_apply_ne (ne_of_gt hij), zero_add, Matrix.single_apply]
    rw [if_neg]
    rintro ⟨rfl, rfl⟩
    exact absurd (hij.trans hk) (lt_irrefl _)
  refine ⟨?_, low⟩
  have hbt : Matrix.BlockTriangular (elemM K n a k) id :=
    fun i j hij => low i j hij
  rw [Matrix.det_of_isUpperTriangular hbt]
  have : ∀ i, (elemM K n a k) i i = 1 := by
    intro i
    rw [elemM_apply, Matrix.one_apply_eq, Matrix.single_apply, if_neg, add_zero]
    rintro ⟨rfl, h⟩
    exact absurd (h ▸ hk) (lt_irrefl _)
  simp [this]

lemma mulVec_elem (K : Type) [Field K] (n : ℕ) (a k : Fin n) (w : Fin n → K) :
    (elemM K n a k).mulVec w - w
      = w k • Pi.single a (1 : K) := by
  rw [elemM, Matrix.add_mulVec, Matrix.one_mulVec, add_sub_cancel_left]
  funext i
  simp only [Matrix.mulVec, dotProduct, Matrix.single_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hi : i = a
  · subst hi; simp
  · simp [Ne.symm hi]

lemma part2 (K : Type) [Field K] (n : ℕ) (a : Fin n) (ha : a.val = 0)
    (W : Submodule K (Fin n → K))
    (hinv : ∀ g, isBorel g → ∀ w ∈ W, g.mulVec w ∈ W) (hW : W ≠ ⊥) :
    Pi.single a (1 : K) ∈ W := by
  obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff W).1 hW
  by_cases hk : ∃ k : Fin n, k ≠ a ∧ w k ≠ 0
  · obtain ⟨k, hka, hwk⟩ := hk
    have hak : a < k := by
      rcases lt_or_gt_of_ne hka with h | h
      · exact absurd h (by rw [Fin.lt_def, ha]; omega)
      · exact h
    have h1 := W.sub_mem (hinv _ (elem_borel K n a k hak) w hw) hw
    rw [mulVec_elem] at h1
    have h2 := W.smul_mem (w k)⁻¹ h1
    rwa [smul_smul, inv_mul_cancel₀ hwk, one_smul] at h2
  · push Not at hk
    have hwa : w a ≠ 0 := by
      intro h; apply hw0; funext i
      by_cases hi : i = a
      · subst hi; exact h
      · exact hk i hi
    obtain ⟨c, hc⟩ : ∃ c, w a = c := ⟨_, rfl⟩
    have hweq : w = c • Pi.single a (1 : K) := by
      funext i
      by_cases hi : i = a
      · subst hi; simp [hc]
      · simp [hi, hk i hi]
    rw [hc] at hwa
    rw [hweq] at hw
    have h2 := W.smul_mem c⁻¹ hw
    rwa [smul_smul, inv_mul_cancel₀ hwa, one_smul] at h2

theorem solC : type_of% @OMA.S_mo_278118.main := by
  intro K _ n m hm hmn
  refine ⟨fun g hg v hv => part1 K n m g hg v hv, fun W _ hinv hW => part2 K n _ rfl W hinv hW,
    ?_⟩
  intro W₁ W₂ _ _ h1 h2 _ hinf
  by_contra hcon
  push Not at hcon
  have e1 := part2 K n ⟨0, by omega⟩ rfl W₁ h1 hcon.1
  have e2 := part2 K n ⟨0, by omega⟩ rfl W₂ h2 hcon.2
  have : Pi.single (⟨0, by omega⟩ : Fin n) (1 : K) ∈ W₁ ⊓ W₂ := ⟨e1, e2⟩
  rw [hinf, Submodule.mem_bot] at this
  have h3 := congrFun this ⟨0, by omega⟩
  simp at h3

end OMA.X198w7C

theorem OMA.solution : type_of% @OMA.S_mo_278118.main := OMA.X198w7C.solC
