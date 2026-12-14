import OMAStatements.S_mo_470476
import Mathlib

-- Problem: mo-470476
-- Upstream: https://mathoverflow.net/questions/470476
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_470476
open OMA.S_mo_470476
open scoped BigOperators

lemma finSum_eq (n : ℕ) (f : Fin n → ℤ) : finSum n f = ∑ i, f i := by
  induction n with
  | zero => simp [finSum]
  | succ n ih => rw [finSum, ih, Fin.sum_univ_castSucc]; rfl

lemma even_of_symm {n : ℕ} {M : Fin n → Fin n → ℤ}
    (h : IsSymmetric n M) (hd : ∀ i, 2 ∣ M i i) :
    IsEvenLattice n M := by
  intro v
  unfold quadForm bilinForm
  simp only [finSum_eq, Finset.mul_sum]
  have aux (s : Finset (Fin n)) : 2 ∣ ∑ i ∈ s, ∑ j ∈ s, v i * (M i j * v j) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      simp only [Finset.sum_insert ha, Finset.sum_add_distrib]
      have hc : (∑ j ∈ s, v a * (M a j * v j)) =
          ∑ j ∈ s, v j * (M j a * v a) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [h a j]
        ring
      rw [hc]
      have hh : 2 ∣ v a * (M a a * v a) := by
        obtain ⟨k, hk⟩ := hd a
        refine ⟨v a * k * v a, ?_⟩
        rw [hk]
        ring
      obtain ⟨b, hb⟩ := hh
      obtain ⟨c, hc'⟩ := ih
      refine ⟨b + (∑ j ∈ s, v j * (M j a * v a)) + c, ?_⟩
      rw [hb, hc']
      ring
  exact aux Finset.univ

lemma det4_eq (M : Matrix (Fin 4) (Fin 4) ℤ) : det4 M = M.det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply]
  unfold det4 det3
  simp only [show (0 : Fin 4).succAbove (0 : Fin 3) = 1 from rfl,
    show (0 : Fin 4).succAbove (1 : Fin 3) = 2 from rfl,
    show (0 : Fin 4).succAbove (2 : Fin 3) = 3 from rfl,
    show (1 : Fin 4).succAbove (0 : Fin 3) = 0 from rfl,
    show (1 : Fin 4).succAbove (1 : Fin 3) = 2 from rfl,
    show (1 : Fin 4).succAbove (2 : Fin 3) = 3 from rfl,
    show (2 : Fin 4).succAbove (0 : Fin 3) = 0 from rfl,
    show (2 : Fin 4).succAbove (1 : Fin 3) = 1 from rfl,
    show (2 : Fin 4).succAbove (2 : Fin 3) = 3 from rfl,
    show (3 : Fin 4).succAbove (0 : Fin 3) = 0 from rfl,
    show (3 : Fin 4).succAbove (1 : Fin 3) = 1 from rfl,
    show (3 : Fin 4).succAbove (2 : Fin 3) = 2 from rfl]
  simp only [show (2 : Fin 3).succ = (3 : Fin 4) from rfl]
  norm_num
  ring

lemma unimod_det (M : Fin 4 → Fin 4 → ℤ) (h : IsUnimodular 4 M) :
    det4 M = 1 ∨ det4 M = -1 := by
  obtain ⟨N, hN, _⟩ := h
  let A : Matrix (Fin 4) (Fin 4) ℤ := M
  let B : Matrix (Fin 4) (Fin 4) ℤ := N
  have e : A * B = 1 := by
    apply Matrix.ext
    intro i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hh := congrFun (congrFun hN i) j
    simp only [matMul, finSum_eq, matId] at hh
    exact hh
  have he := congrArg Matrix.det e
  rw [Matrix.det_mul, Matrix.det_one, Int.mul_eq_one_iff_eq_one_or_neg_one] at he
  change det4 A = 1 ∨ det4 A = -1
  rw [det4_eq A]
  exact he.imp And.left And.left

lemma target_sym : IsSymmetric 4 targetMat := by
  unfold IsSymmetric
  decide

lemma target_even : IsEvenLattice 4 targetMat :=
  even_of_symm target_sym (by decide)

lemma target_det : det4 targetMat = -12 := by decide

lemma target_sig : HasHodgeSignature 4 targetMat := by
  let P : Fin 4 → Fin 4 → ℤ := ![![1,1,-4,0], ![1,-1,-2,0], ![0,0,1,1], ![0,0,1,-1]]
  let Q : Fin 4 → Fin 4 → ℤ := ![![1,1,3,3], ![1,-1,1,1], ![0,0,1,1], ![0,0,1,-1]]
  let d : Fin 4 → ℤ := ![2,-2,-12,-4]
  refine ⟨P,Q,2,d, by decide, ?_, ?_, ?_, ?_⟩
  · funext i j
    exact (show ∀ i j, matMul 4 P Q i j = matScale 4 2 (matId 4) i j from by decide) i j
  · funext i j
    exact (show ∀ i j, matMul 4 Q P i j = matScale 4 2 (matId 4) i j from by decide) i j
  · funext i j
    exact (show ∀ i j, matMul 4 (matMul 4 (matTranspose 4 P) targetMat) P i j =
      matDiag 4 d i j from by decide) i j
  · decide

lemma target_neg (v : Fin 4 → ℤ) (hv : bilinForm 4 targetMat (fun _ => 1) v = 0)
    (hn : ∃ i, v i ≠ 0) : quadForm 4 targetMat v < 0 := by
  have e : 3 * v 0 + 5 * (v 1 + v 2 + v 3) = 0 := by
    convert hv using 1
    simp [bilinForm, finSum_eq, Fin.sum_univ_four, targetMat]
    ring
  have q : quadForm 4 targetMat v =
      2 * v 0 * (v 1 + v 2 + v 3) + 4 * (v 1 * v 2 + v 1 * v 3 + v 2 * v 3) := by
    simp [quadForm, bilinForm, finSum_eq, Fin.sum_univ_four, targetMat]
    ring
  have eq : 3 * quadForm 4 targetMat v =
      -4 * (v 1 + v 2 + v 3)^2 - 6 * (v 1^2 + v 2^2 + v 3^2) := by
    rw [q]
    linear_combination 2 * (v 1 + v 2 + v 3) * e
  have hpos : 0 < v 1^2 + v 2^2 + v 3^2 := by
    by_contra! hbad
    have h1 : v 1 = 0 := by nlinarith [sq_nonneg (v 2), sq_nonneg (v 3)]
    have h2 : v 2 = 0 := by nlinarith [sq_nonneg (v 1), sq_nonneg (v 3)]
    have h3 : v 3 = 0 := by nlinarith [sq_nonneg (v 1), sq_nonneg (v 2)]
    have h0 : v 0 = 0 := by omega
    obtain ⟨i, hi⟩ := hn
    fin_cases i <;> contradiction
  nlinarith [sq_nonneg (v 1 + v 2 + v 3)]

end OMA.Aux_mo_470476

namespace OMA.Aux_mo_470476
open OMA.S_mo_470476
open scoped BigOperators

def quadCols : Fin 4 → Fin 8 → ℤ :=
  ![![1,0,0,0,0,0,0,0], ![1,1,-1,-1,0,0,0,0],
    ![1,1,0,0,-1,-1,0,0], ![1,1,0,0,0,0,-1,-1]]

def p2Cols : Fin 4 → Fin 8 → ℤ :=
  ![![1,0,-1,0,0,0,0,0], ![1,0,0,-1,0,0,0,0],
    ![2,-1,-1,0,-1,-1,0,0], ![2,-1,-1,0,0,0,-1,-1]]

def k3Cols : Fin 4 → Fin 22 → ℤ :=
  fun i j => if h : j.val < 6 then
    (![![1,0,0,0,0,0], ![0,1,0,0,0,0],
       ![2,1,1,-2,0,0], ![2,1,0,-2,1,-2]] : Fin 4 → Fin 6 → ℤ) i ⟨j.val,h⟩
  else 0

lemma quad_embed :
    IsPrimitiveIsometricEmbedding 4 8 targetMat (blQuadMat 6) quadCols := by
  constructor
  · decide
  · intro k v _ h i
    have h0 := h 0
    have h1 := h 2
    have h2 := h 4
    have h3 := h 6
    change k ∣ 0 + v 0*1 + v 1*1 + v 2*1 + v 3*1 at h0
    change k ∣ 0 + v 0*0 + v 1*(-1) + v 2*0 + v 3*0 at h1
    change k ∣ 0 + v 0*0 + v 1*0 + v 2*(-1) + v 3*0 at h2
    change k ∣ 0 + v 0*0 + v 1*0 + v 2*0 + v 3*(-1) at h3
    simp at h0 h1 h2 h3
    fin_cases i
    · change k ∣ v 0
      have hh := dvd_sub (dvd_sub (dvd_sub h0 h3) h2) h1
      have he : v 0 + v 1 + v 2 + v 3 - v 3 - v 2 - v 1 = v 0 := by ring
      rw [he] at hh
      exact hh
    · exact h1
    · exact h2
    · exact h3

lemma p2_embed :
    IsPrimitiveIsometricEmbedding 4 8 targetMat (blP2Mat 7) p2Cols := by
  constructor
  · decide
  · intro k v _ h i
    have h0 := h 2
    have h1 := h 3
    have h2 := h 4
    have h3 := h 6
    change k ∣ 0 + v 0*(-1) + v 1*0 + v 2*(-1) + v 3*(-1) at h0
    change k ∣ 0 + v 0*0 + v 1*(-1) + v 2*0 + v 3*0 at h1
    change k ∣ 0 + v 0*0 + v 1*0 + v 2*(-1) + v 3*0 at h2
    change k ∣ 0 + v 0*0 + v 1*0 + v 2*0 + v 3*(-1) at h3
    simp at h0 h1 h2 h3
    fin_cases i
    · change k ∣ v 0
      have hh := dvd_add (dvd_add (dvd_neg.mpr h0) (dvd_neg.mpr h2)) (dvd_neg.mpr h3)
      have he : -(-v 0 + -v 2 + -v 3) + -v 2 + -v 3 = v 0 := by ring
      rw [he] at hh
      exact hh
    · exact h1
    · exact h2
    · exact h3

lemma quad_adj : ∀ i : Fin 4,
        quadForm 8 (blQuadMat 6) (quadCols i) +
          bilinForm 8 (blQuadMat 6) (quadCols i) (blQuadCanonical 6) = -2 ∧
        0 ≤ bilinForm 8 (blQuadMat 6) (quadCols i) (blQuadRuling1 6) ∧
        0 ≤ bilinForm 8 (blQuadMat 6) (quadCols i) (blQuadRuling2 6) := by decide

lemma p2_adj : ∀ i : Fin 4,
        quadForm 8 (blP2Mat 7) (p2Cols i) +
          bilinForm 8 (blP2Mat 7) (p2Cols i) (blP2Canonical 7) = -2 ∧
        0 < bilinForm 8 (blP2Mat 7) (p2Cols i) (blP2Hyperplane 7) := by decide

lemma k3_embed : IsPrimitiveIsometricEmbedding 4 22 targetMat k3LatticeMat k3Cols := by
  constructor
  · decide
  · intro k v _ h i
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    have h3 := h 4
    change k ∣ 0 + v 0*1 + v 1*0 + v 2*2 + v 3*2 at h0
    change k ∣ 0 + v 0*0 + v 1*1 + v 2*1 + v 3*1 at h1
    change k ∣ 0 + v 0*0 + v 1*0 + v 2*1 + v 3*0 at h2
    change k ∣ 0 + v 0*0 + v 1*0 + v 2*0 + v 3*1 at h3
    simp at h0 h1 h2 h3
    fin_cases i
    · change k ∣ v 0
      have hh := dvd_sub (dvd_sub h0 (dvd_mul_of_dvd_left h2 2)) (dvd_mul_of_dvd_left h3 2)
      have he : v 0 + v 2 * 2 + v 3 * 2 - v 2 * 2 - v 3 * 2 = v 0 := by ring
      rw [he] at hh
      exact hh
    · change k ∣ v 1
      have hh := dvd_sub (dvd_sub h1 h2) h3
      have he : v 1 + v 2 + v 3 - v 2 - v 3 = v 1 := by ring
      rw [he] at hh
      exact hh
    · exact h2
    · exact h3

lemma diag_mul (n : ℕ) (d e : Fin n → ℤ) :
    matMul n (matDiag n d) (matDiag n e) = matDiag n (fun i => d i * e i) := by
  funext i j
  unfold matMul
  rw [finSum_eq, Finset.sum_eq_single i]
  · by_cases hij : i = j <;> simp [matDiag, hij]
  · intro b _ h
    simp [matDiag, Ne.symm h]
  · simp

lemma id_diag (n : ℕ) : matId n = matDiag n (fun _ => 1) := rfl

def diagD (r : ℕ) (i : Fin (r+1)) : ℤ := if i.val = 0 then 1 else -1

lemma p2_mat_diag (r : ℕ) : blP2Mat r = matDiag (r+1) (diagD r) := rfl

lemma p2_all (r : ℕ) : IsSymmetric (r+1) (blP2Mat r) ∧
    IsUnimodular (r+1) (blP2Mat r) ∧ HasHodgeSignature (r+1) (blP2Mat r) := by
  have hm : matMul (r+1) (blP2Mat r) (blP2Mat r) = matId (r+1) := by
    rw [p2_mat_diag, diag_mul, id_diag]
    congr 1
    funext i
    unfold diagD
    split <;> decide
  refine ⟨?_, ⟨blP2Mat r, hm, hm⟩, ?_⟩
  · intro i j
    by_cases h : i = j
    · subst j
      rfl
    · simp [blP2Mat, h, Ne.symm h]
  · refine ⟨matId (r+1), matId (r+1), 1, diagD r, by decide, ?_, ?_, ?_, ?_⟩
    · rw [id_diag, diag_mul]
      funext i j
      simp [matScale]
    · rw [id_diag, diag_mul]
      funext i j
      simp [matScale]
    · have ht : matTranspose (r+1) (matId (r+1)) = matId (r+1) := by
        funext i j
        by_cases h : i = j <;> simp [matTranspose, matId, h, eq_comm]
      rw [ht, id_diag, p2_mat_diag, diag_mul, diag_mul]
      simp
    · intro i
      unfold diagD
      split <;> decide

lemma k3_sym : IsSymmetric 22 k3LatticeMat := by
  unfold IsSymmetric
  decide

lemma k3_even : IsEvenLattice 22 k3LatticeMat :=
  even_of_symm k3_sym (by decide)

end OMA.Aux_mo_470476

namespace OMA.Aux_mo_470476
open OMA.S_mo_470476

def e8Inv : Fin 8 → Fin 8 → ℤ :=
  ![![-4,-7,-10,-8,-6,-4,-2,-5], ![-7,-14,-20,-16,-12,-8,-4,-10],
    ![-10,-20,-30,-24,-18,-12,-6,-15], ![-8,-16,-24,-20,-15,-10,-5,-12],
    ![-6,-12,-18,-15,-12,-8,-4,-9], ![-4,-8,-12,-10,-8,-6,-3,-6],
    ![-2,-4,-6,-5,-4,-3,-2,-3], ![-5,-10,-15,-12,-9,-6,-3,-8]]

def k3Inv (i j : Fin 22) : ℤ :=
  if i.val < 6 ∧ j.val < 6 then k3LatticeMat i j
  else if h : 6 ≤ i.val ∧ i.val < 14 ∧ 6 ≤ j.val ∧ j.val < 14 then
    e8Inv ⟨i.val-6, by omega⟩ ⟨j.val-6, by omega⟩
  else if h : 14 ≤ i.val ∧ 14 ≤ j.val then
    e8Inv ⟨i.val-14, by omega⟩ ⟨j.val-14, by omega⟩
  else 0

lemma k3_unimod : IsUnimodular 22 k3LatticeMat := by
  refine ⟨k3Inv, ?_, ?_⟩
  · funext i j
    exact (show ∀ i j : Fin 22, matMul 22 k3LatticeMat k3Inv i j = matId 22 i j from by decide) i j
  · funext i j
    exact (show ∀ i j : Fin 22, matMul 22 k3Inv k3LatticeMat i j = matId 22 i j from by decide) i j

end OMA.Aux_mo_470476

open OMA.S_mo_470476 OMA.Aux_mo_470476 in
theorem OMA.solution : type_of% @OMA.S_mo_470476.main := by
  refine ⟨⟨target_sym, target_even, target_det, ?_, target_sig, ?_⟩,
    ⟨quadCols, quad_embed, quad_adj⟩, ⟨p2Cols, p2_embed, p2_adj⟩,
    ⟨k3_sym, k3_even, k3_unimod, k3Cols, k3_embed⟩, unimod_det, p2_all⟩
  · intro h
    rcases unimod_det _ h with h|h <;> rw [target_det] at h <;> omega
  · exact ⟨by decide, target_neg⟩
