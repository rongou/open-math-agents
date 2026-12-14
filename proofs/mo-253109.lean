import OMAStatements.S_mo_253109
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_253109

namespace X186w3B

lemma pair_eq {r : ℕ} (P : Matrix (Fin r) (Fin r) ℤ) (y x : Fin r → ℤ) :
    matPairing P y x = (Matrix.vecMul y P) ⬝ᵥ x := by
  simp only [matPairing, dotProduct, Matrix.vecMul, Finset.sum_mul]
  rw [Finset.sum_comm]

def dotLin {r : ℕ} (v : Fin r → ℤ) : (Fin r → ℤ) →ₗ[ℤ] ℤ where
  toFun x := v ⬝ᵥ x
  map_add' x y := dotProduct_add v x y
  map_smul' c x := by rw [dotProduct_smul]; rfl

lemma bij_iff {r : ℕ} (P : Matrix (Fin r) (Fin r) ℤ)
    (F : (Fin r → ℤ) → ((Fin r → ℤ) →ₗ[ℤ] ℤ)) (hF : ∀ y x, F y x = matPairing P y x) :
    Function.Bijective F ↔ IsUnit P := by
  constructor
  · rintro ⟨-, hs⟩
    rw [← Matrix.vecMul_surjective_iff_isUnit]
    intro v
    obtain ⟨y, hy⟩ := hs (dotLin v)
    refine ⟨y, funext fun j => ?_⟩
    have := LinearMap.congr_fun hy (Pi.single j 1)
    rw [hF, pair_eq] at this
    simpa [dotProduct_single, dotLin] using this
  · intro hu
    constructor
    · intro y y' h
      apply Matrix.vecMul_injective_of_isUnit hu
      funext j
      have := LinearMap.congr_fun h (Pi.single j 1)
      rw [hF, hF, pair_eq, pair_eq] at this
      simpa [dotProduct_single] using this
    · intro g
      obtain ⟨y, hy⟩ := (Matrix.vecMul_surjective_iff_isUnit.mpr hu) (fun j => g (Pi.single j 1))
      refine ⟨y, ?_⟩
      ext j
      simp only [LinearMap.coe_comp, Function.comp_apply]
      rw [hF, pair_eq]
      have := congrFun hy j
      simp only at this
      simp [dotProduct_single, this]

theorem part1 (r : ℕ) (P : Matrix (Fin r) (Fin r) ℤ) :
    IsPerfectPairing P ↔ P.det = 1 ∨ P.det = -1 := by
  unfold IsPerfectPairing
  rw [bij_iff P _ (fun y x => rfl), Matrix.isUnit_iff_isUnit_det, Int.isUnit_iff]


lemma perfect_one (r : ℕ) : IsPerfectPairing (1 : Matrix (Fin r) (Fin r) ℤ) :=
  (part1 r 1).mpr (Or.inl Matrix.det_one)

def dsc {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ) : LusztigRootDatum A where
  pairing := 1
  perfect := perfect_one r
  coroot := stdBasis
  root := fun j i => A i j
  cartan_eq := by
    intro i j
    rw [pair_eq]
    simp [stdBasis, dotProduct, Matrix.vecMul_one]

def dad {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ) : LusztigRootDatum A where
  pairing := 1
  perfect := perfect_one r
  coroot := fun i k => A i k
  root := stdBasis
  cartan_eq := by
    intro i j
    rw [pair_eq]
    simp [stdBasis, dotProduct, Matrix.vecMul_one]

theorem part2 (r : ℕ) (A : Matrix (Fin r) (Fin r) ℤ) :
      ∃ (Dsc Dad : LusztigRootDatum A),
        Dsc.pairing = 1 ∧ Dsc.coroot = stdBasis ∧
        Dad.pairing = 1 ∧ Dad.root = stdBasis ∧
        (∀ y x : Fin r → ℤ,
          matPairing Dad.pairing (A.transpose.mulVec y) x = matPairing A y x ∧
          matPairing Dsc.pairing y (A.mulVec x) = matPairing A y x) := by
  refine ⟨dsc A, dad A, rfl, rfl, rfl, rfl, fun y x => ⟨?_, ?_⟩⟩
  · show matPairing 1 _ _ = _
    rw [pair_eq, pair_eq, Matrix.vecMul_one, Matrix.mulVec_transpose]
  · show matPairing 1 _ _ = _
    rw [pair_eq, pair_eq, Matrix.vecMul_one, Matrix.dotProduct_mulVec]

lemma pair_sub_right {r : ℕ} (P : Matrix (Fin r) (Fin r) ℤ) (y x x' : Fin r → ℤ) :
    matPairing P y (x - x') = matPairing P y x - matPairing P y x' := by
  simp [pair_eq, dotProduct_sub]

lemma pair_smul_right {r : ℕ} (P : Matrix (Fin r) (Fin r) ℤ) (y x : Fin r → ℤ) (c : ℤ) :
    matPairing P y (c • x) = c * matPairing P y x := by
  rw [pair_eq, pair_eq, dotProduct_smul, smul_eq_mul]

lemma pair_sub_left {r : ℕ} (P : Matrix (Fin r) (Fin r) ℤ) (y y' x : Fin r → ℤ) :
    matPairing P (y - y') x = matPairing P y x - matPairing P y' x := by
  simp [pair_eq, Matrix.sub_vecMul, sub_dotProduct]

lemma pair_smul_left {r : ℕ} (P : Matrix (Fin r) (Fin r) ℤ) (y x : Fin r → ℤ) (c : ℤ) :
    matPairing P (c • y) x = c * matPairing P y x := by
  rw [pair_eq, pair_eq, Matrix.smul_vecMul, smul_dotProduct, smul_eq_mul]

theorem part3 (r : ℕ) (A : Matrix (Fin r) (Fin r) ℤ) (hA : ∀ i : Fin r, A i i = 2)
    (D : LusztigRootDatum A) (i : Fin r) (y x : Fin r → ℤ) :
        simpleReflX D i (simpleReflX D i x) = x ∧
        simpleReflY D i (simpleReflY D i y) = y ∧
        matPairing D.pairing (simpleReflY D i y) x =
          matPairing D.pairing y (simpleReflX D i x) := by
  have h2 : matPairing D.pairing (D.coroot i) (D.root i) = 2 := by rw [D.cartan_eq, hA]
  refine ⟨?_, ?_, ?_⟩
  · simp only [simpleReflX, pair_sub_right, pair_smul_right, h2]
    funext k
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · simp only [simpleReflY, pair_sub_left, pair_smul_left, h2]
    funext k
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · simp only [simpleReflX, simpleReflY, pair_sub_right, pair_smul_right, pair_sub_left,
      pair_smul_left]
    ring

lemma an_sub_succ (n : ℕ) :
    (cartanAn (n+2)).submatrix Fin.succ Fin.succ = cartanAn (n+1) := by
  ext i j
  simp [cartanAn, Fin.val_succ]

lemma an_sub_two (n : ℕ) :
    (cartanAn (n+2)).submatrix (fun i : Fin n => i.succ.succ)
      (fun j : Fin n => (Fin.succ 0 : Fin (n+2)).succAbove j.succ) = cartanAn n := by
  ext i j
  have : ((Fin.succ 0 : Fin (n+2)).succAbove j.succ).val = j.val + 2 := by
    rw [Fin.succAbove_of_le_castSucc]
    · simp
    · simp [Fin.le_def]
  simp only [Matrix.submatrix_apply, cartanAn, Matrix.of_apply, this, Fin.val_succ]
  congr 1
  · simp
  · congr 1
    simp only [eq_iff_iff]
    omega

lemma an_rec (n : ℕ) :
    (cartanAn (n+2)).det = 2 * (cartanAn (n+1)).det - (cartanAn n).det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_succ]
  rw [Finset.sum_eq_zero (fun j _ => by simp [cartanAn, Fin.val_succ])]
  have hM : ((cartanAn (n + 2)).submatrix Fin.succ (Fin.succ 0).succAbove).det =
      -(cartanAn n).det := by
    rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
    rw [Finset.sum_eq_zero (fun j _ => by simp [cartanAn, Fin.val_succ])]
    rw [Matrix.submatrix_submatrix]
    have e1 : (Fin.succ ∘ (0 : Fin (n+1)).succAbove) = (fun i : Fin n => i.succ.succ) := by
      funext i; simp
    have e2 : ((Fin.succ 0 : Fin (n+2)).succAbove ∘ Fin.succ) =
        (fun j : Fin n => (Fin.succ 0 : Fin (n+2)).succAbove j.succ) := rfl
    rw [e1, e2, an_sub_two]
    simp [cartanAn]
  rw [hM, Fin.succAbove_zero, an_sub_succ]
  simp [cartanAn]
  ring


lemma an_det (n : ℕ) : (cartanAn n).det = (n + 1 : ℤ) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => simp
    | 1, _ => simp [cartanAn, Matrix.det_unique]
    | k + 2, ih =>
      rw [an_rec, ih k (by omega), ih (k+1) (by omega)]
      push_cast
      ring

theorem part4 (n : ℕ) (hn : 1 ≤ n) :
    (cartanAn n).det = (n + 1 : ℤ) ∧ ¬ IsPerfectPairing (cartanAn n) := by
  refine ⟨an_det n, ?_⟩
  rw [part1, an_det]
  omega

lemma b2_det : cartanB2.det = 2 := by
  simp [cartanB2, Matrix.det_fin_two]

lemma g2_det : cartanG2.det = 1 := by
  simp [cartanG2, Matrix.det_fin_two]

lemma d4_det : cartanD4.det = 4 := by
  simp [cartanD4, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]

lemma f4_det : cartanF4.det = 1 := by
  simp [cartanF4, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]

theorem part5 :
    (cartanB2.det = 2 ∧ ¬ IsPerfectPairing cartanB2 ∧
     cartanD4.det = 4 ∧ ¬ IsPerfectPairing cartanD4 ∧
     cartanG2.det = 1 ∧ IsPerfectPairing cartanG2 ∧
     cartanF4.det = 1 ∧ IsPerfectPairing cartanF4) := by
  refine ⟨b2_det, ?_, d4_det, ?_, g2_det, ?_, f4_det, ?_⟩
  · rw [part1, b2_det]; decide
  · rw [part1, d4_det]; decide
  · rw [part1, g2_det]; simp
  · rw [part1, f4_det]; simp

end X186w3B

theorem OMA.solution : type_of% @OMA.S_mo_253109.main :=
  ⟨X186w3B.part1, X186w3B.part2, X186w3B.part3, X186w3B.part4, X186w3B.part5⟩
