import OMAStatements.S_arxiv_2301_00098
import Mathlib.Tactic

open OMA.S_arxiv_2301_00098

namespace OMA.P_arxiv_2301_00098

lemma pp_nonneg (x : ℝ) : 0 ≤ positivePart x := le_max_left _ _

lemma pp_ge (x : ℝ) : x ≤ positivePart x := le_max_right _ _

lemma pp_le_abs (x : ℝ) : positivePart x ≤ |x| := max_le (abs_nonneg x) (le_abs_self x)

lemma pp_of_nonneg {x : ℝ} (h : 0 ≤ x) : positivePart x = x := max_eq_right h

lemma pp_of_nonpos {x : ℝ} (h : x ≤ 0) : positivePart x = 0 := max_eq_left h

lemma pp_shift (x x' δ : ℝ) (h : |x' - x| ≤ δ) : positivePart x - δ ≤ positivePart x' := by
  have h1 := neg_abs_le (x' - x)
  have h2 := abs_nonneg (x' - x)
  have h3 := pp_nonneg x'
  have h4 := pp_ge x'
  rw [sub_le_iff_le_add]
  show max 0 x ≤ positivePart x' + δ
  apply max_le <;> linarith

lemma prod_shift (x y x' y' δ : ℝ) (hx : |x' - x| ≤ δ) (hy : |y' - y| ≤ δ) :
    positivePart x * positivePart y - δ * (|x| + |y|) ≤ positivePart x' * positivePart y' := by
  have hA := pp_nonneg x
  have hB := pp_nonneg y
  have hA' := pp_nonneg x'
  have hB' := pp_nonneg y'
  have sA := pp_shift x x' δ hx
  have sB := pp_shift y y' δ hy
  have lA := pp_le_abs x
  have lB := pp_le_abs y
  have hδ : 0 ≤ δ := le_trans (abs_nonneg _) hx
  have hP : 0 ≤ positivePart x' * positivePart y' := mul_nonneg hA' hB'
  have key : positivePart x * positivePart y - δ * (positivePart x + positivePart y)
      ≤ positivePart x' * positivePart y' := by
    rcases le_total δ (positivePart x) with h1 | h1
    · rcases le_total δ (positivePart y) with h2 | h2
      · have := mul_le_mul sA sB (by linarith) hA'
        nlinarith
      · nlinarith [mul_le_mul_of_nonneg_left h2 hA, mul_nonneg hδ hB]
    · nlinarith [mul_le_mul_of_nonneg_right h1 hB, mul_nonneg hδ hA]
  nlinarith [mul_le_mul_of_nonneg_left lA hδ, mul_le_mul_of_nonneg_left lB hδ]

lemma sym_sum (m e : ℝ) :
    m ^ 2 ≤ tetrahedronQuadratic m e + tetrahedronQuadratic e m ∧
    e ^ 2 ≤ tetrahedronQuadratic m e + tetrahedronQuadratic e m := by
  unfold tetrahedronQuadratic
  rcases le_total 0 m with hm | hm <;> rcases le_total 0 e with he | he <;>
    rcases le_total 0 (m + e) with hme | hme <;>
    simp only [pp_of_nonneg, pp_of_nonpos, hm, he, hme, neg_nonneg, neg_nonpos,
      add_comm e m] <;>
    constructor <;> nlinarith

lemma core (N N' a b : ℝ)
    (hR : 4 * (2 + |N + N'| + 48 * |N - N'|) ≤ max |a| |b|) :
    2 * max |a| |b| ≤ twiceSummandDegree N N' a b := by
  obtain ⟨M, hM⟩ : ∃ M, M = max |a| |b| := ⟨_, rfl⟩
  rw [← hM] at hR ⊢
  have haM : |a| ≤ M := hM ▸ le_max_left _ _
  have hbM : |b| ≤ M := hM ▸ le_max_right _ _
  have hM0 : 0 ≤ M := le_trans (abs_nonneg a) haM
  have hdabs := abs_nonneg (N - N')
  have hd1 := le_abs_self (N - N')
  have hd2 := neg_abs_le (N - N')
  obtain ⟨hS1, hS2⟩ := sym_sum a (a + b)
  have hM2 : M ^ 2 ≤ 4 * (tetrahedronQuadratic a (a + b) + tetrahedronQuadratic (a + b) a) := by
    rcases max_choice |a| |b| with h | h
    · rw [← hM] at h
      rw [h, sq_abs]
      nlinarith
    · rw [← hM] at h
      rw [h, sq_abs]
      nlinarith [sq_nonneg (2 * a + b)]
  have hδ : 0 ≤ 2 * |N - N'| := by positivity
  have p1 := prod_shift (a + b) (a + b + a) (a + b - (N - N'))
    (a + b - (N - N') + (a - (N - N'))) (2 * |N - N'|)
    (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)
  have p2 := prod_shift (-(a + b)) a (-(a + b - (N - N'))) (a - (N - N')) (2 * |N - N'|)
    (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)
  have p3 := prod_shift (-a) (-(a + b + a)) (-(a - (N - N')))
    (-(a + b - (N - N') + (a - (N - N')))) (2 * |N - N'|)
    (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)
  simp only [abs_neg] at p2 p3
  have hab : |a + b| ≤ 2 * M := by have := abs_add_le a b; linarith
  have h2ab : |a + b + a| ≤ 3 * M := by have := abs_add_le (a + b) a; linarith
  have l1 : 2 * |N - N'| * (|a + b| + |a + b + a|) ≤ 2 * |N - N'| * (5 * M) :=
    mul_le_mul_of_nonneg_left (by linarith) hδ
  have l2 : 2 * |N - N'| * (|a + b| + |a|) ≤ 2 * |N - N'| * (3 * M) :=
    mul_le_mul_of_nonneg_left (by linarith) hδ
  have l3 : 2 * |N - N'| * (|a| + |a + b + a|) ≤ 2 * |N - N'| * (4 * M) :=
    mul_le_mul_of_nonneg_left (by linarith) hδ
  have m1 : 0 ≤ max (max 0 a) (-(a + b)) := le_trans (le_max_left 0 a) (le_max_left _ _)
  have m2 : 0 ≤ max (max 0 (a + b - (N - N'))) (-(a - (N - N'))) :=
    le_trans (le_max_left 0 _) (le_max_left _ _)
  have hbs : -(M * |N + N'|) ≤ b * (N + N') := by
    have h1 := neg_abs_le (b * (N + N'))
    rw [abs_mul] at h1
    have := mul_le_mul_of_nonneg_right hbM (abs_nonneg (N + N'))
    linarith
  have hRM := mul_le_mul_of_nonneg_left hR hM0
  have hdM := mul_nonneg hdabs hM0
  unfold tetrahedronQuadratic at hM2
  unfold twiceSummandDegree twiceTetDegree tetrahedronQuadratic
  nlinarith

end OMA.P_arxiv_2301_00098

theorem OMA.solution : type_of% @OMA.S_arxiv_2301_00098.main := by
  intro n n'
  exact ⟨4 * (2 + |(n : ℝ) + (n' : ℝ)| + 48 * |(n : ℝ) - (n' : ℝ)|),
    fun k₁ k₂ hR => OMA.P_arxiv_2301_00098.core _ _ _ _ hR⟩
