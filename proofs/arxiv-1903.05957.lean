import OMAStatements.S_arxiv_1903_05957
import Mathlib

namespace OMA.W281

open Polynomial OMA.S_arxiv_1903_05957

noncomputable def pts : Fin 4 → (Fin 3 → ℝ) :=
  ![![0, 0, 0], ![-6, -6, -3], ![-6, 2, -3], ![-6, 2, 3]]

lemma pts_inj : Function.Injective pts := by
  intro a b h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  fin_cases a <;> fin_cases b <;> simp [pts] at h0 h1 h2 ⊢ <;> linarith

noncomputable def cfg : Configuration 4 := ⟨pts, pts_inj⟩

noncomputable def Ltab : Fin 4 → Fin 4 → ℝ :=
  ![![1, 9, 7, 7], ![9, 1, 8, 10], ![7, 8, 1, 6], ![7, 10, 6, 1]]

lemma Ltab_pos (a b : Fin 4) : 0 < Ltab a b := by
  fin_cases a <;> fin_cases b <;> simp [Ltab]

lemma Ltab_sq (a b : Fin 4) (hab : a ≠ b) :
    ∑ k : Fin 3, (pts b k - pts a k) ^ 2 = Ltab a b ^ 2 := by
  fin_cases a <;> fin_cases b <;> simp [pts, Ltab, Fin.sum_univ_three] at hab ⊢ <;> try norm_num

lemma dir_eq (a b : Fin 4) (hab : a ≠ b) :
    direction cfg a b = fun j => (pts b j - pts a j) / Ltab a b := by
  funext j
  simp only [direction, cfg]
  rw [Ltab_sq a b hab, Real.sqrt_sq (Ltab_pos a b).le]

noncomputable def T : Fin 4 → Fin 4 → ℂ × ℂ :=
  ![![(0, 0), (4/3, -2/3 - 2/3 * Complex.I), (10/7, -6/7 + 2/7 * Complex.I),
      (4/7, -6/7 + 2/7 * Complex.I)],
    ![(2/3, 2/3 + 2/3 * Complex.I), (0, 0), (1, Complex.I), (2/5, 4/5 * Complex.I)],
    ![(4/7, 6/7 - 2/7 * Complex.I), (1, -Complex.I), (0, 0), (0, -1)],
    ![(10/7, 6/7 - 2/7 * Complex.I), (8/5, -4/5 * Complex.I), (2, 0), (0, 0)]]

lemma hT (a b : Fin 4) (hab : a ≠ b) : stereo (direction cfg a b) = T a b := by
  rw [dir_eq a b hab]
  fin_cases a <;> fin_cases b <;> simp [stereo, pts, Ltab, T] at hab ⊢ <;> norm_num <;>
    try ring


lemma nd_congr {n : ℕ} (t t' : Fin n → Fin n → ℂ × ℂ) (h : ∀ a b, a ≠ b → t a b = t' a b) :
    normalizedDet t = normalizedDet t' := by
  have hp : ∀ a, ∏ b ∈ Finset.univ.erase a, linearFactor (t a b) =
      ∏ b ∈ Finset.univ.erase a, linearFactor (t' a b) := fun a =>
    Finset.prod_congr rfl (fun b hb => by rw [h a b (Finset.ne_of_mem_erase hb).symm])
  have hq : (∏ a : Fin n, ∏ b ∈ Finset.univ.filter (a < ·), bracket (t a b) (t b a)) =
      ∏ a : Fin n, ∏ b ∈ Finset.univ.filter (a < ·), bracket (t' a b) (t' b a) := by
    apply Finset.prod_congr rfl
    intro a _
    apply Finset.prod_congr rfl
    intro b hb
    have hab : a < b := (Finset.mem_filter.1 hb).2
    rw [h a b hab.ne, h b a hab.ne']
  simp only [normalizedDet, hp, hq]

lemma cubic (z w u : ℂ × ℂ) : linearFactor z * (linearFactor w * linearFactor u) =
    C (z.1 * w.1 * u.1) * X ^ 3 + C (-(z.1 * w.1 * u.2 + z.1 * w.2 * u.1 + z.2 * w.1 * u.1)) * X ^ 2
      + C (z.1 * w.2 * u.2 + z.2 * w.1 * u.2 + z.2 * w.2 * u.1) * X + C (-(z.2 * w.2 * u.2)) := by
  simp only [linearFactor, C_mul, C_add, C_neg]
  ring

lemma pe (f : Fin 4 → ℂ[X]) :
    (∏ b ∈ Finset.univ.erase 0, f b = f 1 * (f 2 * f 3)) ∧
    (∏ b ∈ Finset.univ.erase 1, f b = f 0 * (f 2 * f 3)) ∧
    (∏ b ∈ Finset.univ.erase 2, f b = f 0 * (f 1 * f 3)) ∧
    (∏ b ∈ Finset.univ.erase 3, f b = f 0 * (f 1 * f 2)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show Finset.univ.erase (0 : Fin 4) = {1, 2, 3} by decide]; simp
  · rw [show Finset.univ.erase (1 : Fin 4) = {0, 2, 3} by decide]; simp
  · rw [show Finset.univ.erase (2 : Fin 4) = {0, 1, 3} by decide]; simp
  · rw [show Finset.univ.erase (3 : Fin 4) = {0, 1, 2} by decide]; simp

noncomputable def Mexp : Matrix (Fin 4) (Fin 4) ℂ :=
  !![160/147, 4/15, 0, 32/7;
     416/147 - 32/147 * Complex.I, -4/15 - 16/15 * Complex.I, 4/7, -96/35 + 16/5 * Complex.I;
     352/147 + 16/147 * Complex.I, -4/3 + 4/5 * Complex.I, -6/7 + 6/7 * Complex.I,
       -16/35 - 48/35 * Complex.I;
     16/21 + 16/147 * Complex.I, 8/15 + 8/15 * Complex.I, -2/7 - 6/7 * Complex.I, 0]

def o1 : Fin 4 → Fin 4 := ![1, 0, 0, 0]
def o2 : Fin 4 → Fin 4 := ![2, 2, 1, 1]
def o3 : Fin 4 → Fin 4 := ![3, 3, 3, 2]

lemma hprod (a : Fin 4) : ∏ b ∈ Finset.univ.erase a, linearFactor (T a b) =
    linearFactor (T a (o1 a)) * (linearFactor (T a (o2 a)) * linearFactor (T a (o3 a))) := by
  fin_cases a
  · exact (pe (fun b => linearFactor (T 0 b))).1
  · exact (pe (fun b => linearFactor (T 1 b))).2.1
  · exact (pe (fun b => linearFactor (T 2 b))).2.2.1
  · exact (pe (fun b => linearFactor (T 3 b))).2.2.2

lemma cub_coeff (a b c d : ℂ) (k : ℕ) : (C a * X ^ 3 + C b * X ^ 2 + C c * X + C d).coeff k =
    if k = 3 then a else if k = 2 then b else if k = 1 then c else if k = 0 then d else 0 := by
  rcases k with _ | _ | _ | _ | k <;> simp [coeff_X, coeff_C, coeff_X_pow]

lemma hM : (fun i a => (∏ b ∈ Finset.univ.erase a, linearFactor (T a b)).coeff (4 - 1 - (i : ℕ)) :
    Matrix (Fin 4) (Fin 4) ℂ) = Mexp := by
  simp only [hprod, cubic, cub_coeff]
  funext i a
  fin_cases i <;> fin_cases a <;> simp [Mexp, T, o1, o2, o3] <;>
    apply Complex.ext <;> simp <;> norm_num

lemma hdet : Mexp.det = -31627264/540225 - 1501184/180075 * Complex.I := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, Mexp, Fin.succAbove]
  apply Complex.ext <;> simp <;> norm_num

lemma hden : (∏ a : Fin 4, ∏ b ∈ Finset.univ.filter (a < ·), bracket (T a b) (T b a)) =
    -4096/105 - 4096/735 * Complex.I := by
  simp [Finset.prod_filter, Fin.prod_univ_four, bracket, T]
  apply Complex.ext <;> simp <;> norm_num

lemma ndT : normalizedDet T = 1103 / 735 - Complex.I / 1470 := by
  unfold normalizedDet
  simp only [hM, hden, hdet]
  have hne : (-4096/105 - 4096/735 * Complex.I : ℂ) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    norm_num at this
  rw [div_eq_iff hne]
  apply Complex.ext <;> simp <;> norm_num

end OMA.W281

open OMA.S_arxiv_1903_05957 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1903_05957.main) := by
  intro h
  obtain ⟨terms, ht⟩ := h 4 (by norm_num)
  have h1 : atiyahSutcliffe OMA.W281.cfg = 1103 / 735 - Complex.I / 1470 := by
    rw [← OMA.W281.ndT]
    exact OMA.W281.nd_congr _ _ OMA.W281.hT
  have key := congrArg Complex.im (ht OMA.W281.cfg)
  rw [Complex.ofReal_im, h1] at key
  norm_num at key

