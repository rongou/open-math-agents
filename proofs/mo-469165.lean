import OMAStatements.S_mo_469165

open Finset OMA.S_mo_469165
open scoped BigOperators Matrix

lemma oma469_upper (n : ℕ) (f : Fin n → Fin n → ℝ) (hf : admissible f)
    (T : Finset (Fin n × Fin n)) : (∑ p ∈ T, f p.1 p.2) ≤ n := by
  classical
  have hT : (univ : Finset (Fin n × Fin n)).filter (fun p => p ∈ T) = T := by
    ext p
    simp
  rw [← hT, sum_filter, ← univ_product_univ, sum_product]
  calc
    _ = ∑ i : Fin n, rectangle f {i} (univ.filter fun j => (i,j) ∈ T) := by
      apply sum_congr rfl
      intro i hi
      simp [rectangle, sum_filter]
    _ ≤ ∑ _ : Fin n, (1 : ℝ) := by
      apply sum_le_sum
      intro i hi
      exact (abs_le.mp (hf.2 _ _)).2
    _ = n := by simp

def oma469_z : Fin 4 → Fin 4 → ℤ :=
  ![![1,-1,-3,3], ![3,1,-1,-3], ![-3,3,1,-1], ![-1,-3,3,1]]

def oma469_Z (S T : Finset (Fin 4)) : ℤ := ∑ i ∈ S, ∑ j ∈ T, oma469_z i j

def oma469_pos : Finset (Fin 4 × Fin 4) := univ.filter fun p => 0 < oma469_z p.1 p.2

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
lemma oma469_zbound : ∀ S T, |oma469_Z S T| ≤ 4 := by decide

lemma oma469_ztot : oma469_Z univ univ = 0 := by decide

lemma oma469_zpos : (∑ p ∈ oma469_pos, oma469_z p.1 p.2) = 16 := by decide

lemma oma469_witness : ∃ (f : Fin 4 → Fin 4 → ℝ) (T : Finset (Fin 4 × Fin 4)),
    admissible f ∧ (∑ p ∈ T, f p.1 p.2) = 4 := by
  let f : Fin 4 → Fin 4 → ℝ := fun i j => (oma469_z i j : ℝ) / 4
  have hrect (S T : Finset (Fin 4)) : rectangle f S T = (oma469_Z S T : ℝ) / 4 := by
    simp only [rectangle, f, oma469_Z, Int.cast_sum, sum_div]
  refine ⟨f, oma469_pos, ⟨?_, ?_⟩, ?_⟩
  · rw [hrect, oma469_ztot]
    norm_num
  · intro S T
    have h : |(oma469_Z S T : ℝ)| ≤ 4 := by exact_mod_cast oma469_zbound S T
    rw [hrect, abs_div]
    norm_num
    linarith
  · change (∑ p ∈ oma469_pos, (oma469_z p.1 p.2 : ℝ) / 4) = 4
    rw [← sum_div, ← Int.cast_sum, oma469_zpos]
    norm_num

lemma oma469_diag (f : Fin 4 → Fin 4 → ℝ) (hf : admissible f) : (∑ i, f i i) ≤ 3 := by
  have pair (a b : Fin 4) (hab : a ≠ b) : f a a + f a b + (f b a + f b b) ≤ 1 := by
    simpa [rectangle, sum_insert, hab] using (abs_le.mp (hf.2 {a,b} {a,b})).2
  have htot := hf.1
  simp only [rectangle, Fin.sum_univ_four] at htot ⊢
  linarith only [htot, pair 0 1 (by decide), pair 0 2 (by decide), pair 0 3 (by decide),
    pair 1 2 (by decide), pair 1 3 (by decide), pair 2 3 (by decide)]

theorem OMA.solution : type_of% @OMA.S_mo_469165.main := by
  exact ⟨oma469_upper, oma469_witness, oma469_diag⟩
