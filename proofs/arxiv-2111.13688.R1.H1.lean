import OMAReductions.R_arxiv_2111_13688_R1

/-!
# Step H1 of reduction R1 for arxiv-2111.13688: the cases d = 1 and d = 2

Credit: @bigdegenenergy (proof of this step); statement credit @faddat.

We take N = 1. After scaling by the smallest speed, the speeds are 1 ≤ r (≤ q).

* d = 1 (δ = 1/3): if r ≤ 2 take s = 1/3; otherwise s ∈ [1/3, 2/3] and r s sweeps an interval
  of length ≥ 2/3, which meets every closed window [k + 1/3, k + 2/3].
* d = 2 (δ = 1/4): if r ≥ 7/3, the interval [1/4, 3/4] contains a full window of r,
  of length 1/(2r), on which q s sweeps length ≥ 1/2. If r ≤ 7/3 and q ≥ 7, use
  [1/4, 3/(4r)]. The bounded rest is covered by three explicit cells (k_r, k_q) ∈
  {(0,0), (0,1), (1,2)}.
-/

namespace OMA.Aux_2111_13688_R1_H1

/-- `x` lies in a closed window `[k + δ, k + 1 - δ]`. -/
def G (δ x : ℝ) : Prop := ∃ k : ℤ, (k : ℝ) + δ ≤ x ∧ x ≤ k + 1 - δ

theorem fr (δ x : ℝ) (hδ : 0 < δ) (h : G δ x) : δ ≤ Int.fract x ∧ Int.fract x ≤ 1 - δ := by
  obtain ⟨k, h1, h2⟩ := h
  have hf : ⌊x⌋ = k := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
  rw [← Int.self_sub_floor, hf]
  constructor <;> linarith

theorem refine' (δ q a b : ℝ) (hδ : δ ≤ 1 / 2) (hq : 0 < q) (hab : a ≤ b)
    (hlen : 2 * δ ≤ q * (b - a)) : ∃ s, a ≤ s ∧ s ≤ b ∧ G δ (q * s) := by
  have h1 : q * a - (1 - δ) ≤ (⌈q * a - (1 - δ)⌉ : ℝ) := Int.le_ceil _
  have h2 : (⌈q * a - (1 - δ)⌉ : ℝ) < q * a - (1 - δ) + 1 := Int.ceil_lt_add_one _
  set k : ℤ := ⌈q * a - (1 - δ)⌉ with hk
  have e : q * (((k : ℝ) + δ) / q) = k + δ := by field_simp
  refine ⟨max a (((k : ℝ) + δ) / q), le_max_left _ _, max_le hab ?_, k, ?_, ?_⟩
  · have : q * (((k : ℝ) + δ) / q) ≤ q * b := by rw [e]; nlinarith
    exact le_of_mul_le_mul_left this hq
  · have hm := mul_le_mul_of_nonneg_left (le_max_right a (((k : ℝ) + δ) / q)) hq.le
    linarith
  · rcases le_total a (((k : ℝ) + δ) / q) with h | h
    · rw [max_eq_right h, e]; linarith
    · rw [max_eq_left h]; linarith

theorem cell (r q : ℝ) (hr : 0 < r) (hq : 0 < q) (a b : ℤ)
    (h1 : r ≤ 4 * a + 3) (h2 : 4 * a + 1 ≤ 3 * r) (h3 : q ≤ 4 * b + 3) (h4 : 4 * b + 1 ≤ 3 * q)
    (h5 : q * (4 * a + 1) ≤ r * (4 * b + 3)) (h6 : r * (4 * b + 1) ≤ q * (4 * a + 3)) :
    ∃ s, 0 ≤ s ∧ s ≤ 1 ∧ G (1 / 4) s ∧ G (1 / 4) (r * s) ∧ G (1 / 4) (q * s) := by
  have hu : r * (((a : ℝ) + 1 / 4) / r) = a + 1 / 4 := by field_simp
  have hv : q * (((b : ℝ) + 1 / 4) / q) = b + 1 / 4 := by field_simp
  set u := ((a : ℝ) + 1 / 4) / r with hu'
  set v := ((b : ℝ) + 1 / 4) / q with hv'
  set s := max (max (1 / 4 : ℝ) u) v with hs
  have hs1 : (1 / 4 : ℝ) ≤ s := le_trans (le_max_left _ _) (le_max_left _ _)
  have hs2 : u ≤ s := le_trans (le_max_right _ _) (le_max_left _ _)
  have hs3 : v ≤ s := le_max_right _ _
  have hru := mul_le_mul_of_nonneg_left hs2 hr.le
  have hqv := mul_le_mul_of_nonneg_left hs3 hq.le
  have key : s ≤ 3 / 4 ∧ r * s ≤ a + 3 / 4 ∧ q * s ≤ b + 3 / 4 := by
    have hc : s = 1 / 4 ∨ s = u ∨ s = v := by
      rcases max_choice (max (1 / 4 : ℝ) u) v with h | h
      · rcases max_choice (1 / 4 : ℝ) u with h' | h'
        · left; rw [hs, h, h']
        · right; left; rw [hs, h, h']
      · right; right; rw [hs, h]
    rcases hc with h | h | h
    · rw [h]; refine ⟨by norm_num, by linarith, by linarith⟩
    · rw [h]
      have e1 : q * (r * u) = q * (a + 1 / 4) := by rw [hu]
      refine ⟨by nlinarith, by linarith, by nlinarith⟩
    · rw [h]
      have e1 : r * (q * v) = r * (b + 1 / 4) := by rw [hv]
      refine ⟨by nlinarith, by nlinarith, by linarith⟩
  obtain ⟨k1, k2, k3⟩ := key
  refine ⟨s, by linarith, by linarith, ⟨0, by push_cast; linarith, by push_cast; linarith⟩,
    ⟨a, by linarith, by linarith⟩, ⟨b, by linarith, by linarith⟩⟩

theorem core3 (r q : ℝ) (h1 : 1 ≤ r) (h2 : r ≤ q) :
    ∃ s, 0 ≤ s ∧ s ≤ 1 ∧ G (1 / 4) s ∧ G (1 / 4) (r * s) ∧ G (1 / 4) (q * s) := by
  have hr : 0 < r := by linarith
  have hq : 0 < q := by linarith
  rcases le_total (7 / 3) r with hr7 | hr7
  · have hk1 : (r - 1) / 4 ≤ (⌈(r - 1) / 4⌉ : ℝ) := Int.le_ceil _
    have hk2 : (⌈(r - 1) / 4⌉ : ℝ) < (r - 1) / 4 + 1 := Int.ceil_lt_add_one _
    set k : ℤ := ⌈(r - 1) / 4⌉ with hk
    have hk3 : (k : ℝ) + 3 / 4 ≤ 3 * r / 4 := by
      rcases le_total 3 r with h | h
      · linarith
      · have h' : k ≤ 1 := Int.ceil_le.mpr (by push_cast; linarith)
        have h'' : (k : ℝ) ≤ 1 := by exact_mod_cast h'
        linarith
    have hA : r * (((k : ℝ) + 1 / 4) / r) = k + 1 / 4 := by field_simp
    have hB : r * (((k : ℝ) + 3 / 4) / r) = k + 3 / 4 := by field_simp
    set A := ((k : ℝ) + 1 / 4) / r
    set B := ((k : ℝ) + 3 / 4) / r
    have hAB : A ≤ B := le_of_mul_le_mul_left (by rw [hA, hB]; linarith) hr
    have hA4 : 1 / 4 ≤ A := by nlinarith
    have hB4 : B ≤ 3 / 4 := by nlinarith
    have hlen : 2 * (1 / 4 : ℝ) ≤ q * (B - A) := by
      nlinarith [mul_le_mul_of_nonneg_right h2 (sub_nonneg.2 hAB)]
    obtain ⟨s, hs1, hs2, hg⟩ := refine' (1 / 4) q A B (by norm_num) hq hAB hlen
    have m1 := mul_le_mul_of_nonneg_left hs1 hr.le
    have m2 := mul_le_mul_of_nonneg_left hs2 hr.le
    exact ⟨s, by linarith, by linarith, ⟨0, by push_cast; linarith, by push_cast; linarith⟩,
      ⟨k, by linarith, by linarith⟩, hg⟩
  rcases le_total 7 q with hq7 | hq7
  · have hB : r * (3 / (4 * r)) = 3 / 4 := by field_simp
    have hB0 : 0 < 3 / (4 * r) := by positivity
    set B := 3 / (4 * r)
    have hB1 : 9 / 28 ≤ B := by nlinarith [mul_le_mul_of_nonneg_right hr7 hB0.le]
    have hB2 : B ≤ 3 / 4 := by nlinarith
    have hlen : 2 * (1 / 4 : ℝ) ≤ q * (B - 1 / 4) := by
      nlinarith [mul_le_mul_of_nonneg_right hq7 (show (0 : ℝ) ≤ B - 1 / 4 by linarith)]
    obtain ⟨s, hs1, hs2, hg⟩ := refine' (1 / 4) q (1 / 4) B (by norm_num) hq (by linarith) hlen
    have m1 := mul_le_mul_of_nonneg_left hs1 hr.le
    have m2 := mul_le_mul_of_nonneg_left hs2 hr.le
    exact ⟨s, by linarith, by linarith, ⟨0, by push_cast; linarith, by push_cast; linarith⟩,
      ⟨0, by push_cast; linarith, by push_cast; linarith⟩, hg⟩
  rcases le_total (5 / 3) q with ha | ha
  · rcases le_total (5 * r) (3 * q) with hb | hb
    · exact cell r q hr hq 0 1 (by push_cast; linarith) (by push_cast; linarith)
        (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
        (by push_cast; linarith)
    · rcases le_total q 3 with hc | hc
      · exact cell r q hr hq 0 0 (by push_cast; linarith) (by push_cast; linarith)
          (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
          (by push_cast; linarith)
      · exact cell r q hr hq 1 2 (by push_cast; linarith) (by push_cast; linarith)
          (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
          (by push_cast; linarith)
  · exact cell r q hr hq 0 0 (by push_cast; linarith) (by push_cast; linarith)
      (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
      (by push_cast; linarith)

theorem core2 (r : ℝ) (h1 : 1 ≤ r) :
    ∃ s, 0 ≤ s ∧ s ≤ 1 ∧ G (1 / 3) s ∧ G (1 / 3) (r * s) := by
  rcases le_total r 2 with h | h
  · exact ⟨1 / 3, by norm_num, by norm_num, ⟨0, by norm_num, by norm_num⟩,
      ⟨0, by push_cast; linarith, by push_cast; linarith⟩⟩
  · obtain ⟨s, hs1, hs2, hg⟩ := refine' (1 / 3) r (1 / 3) (2 / 3) (by norm_num) (by linarith)
      (by norm_num) (by nlinarith)
    exact ⟨s, by linarith, by linarith, ⟨0, by push_cast; linarith, by push_cast; linarith⟩, hg⟩

theorem ord2 (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    ∃ t, 0 ≤ t ∧ t * a ≤ 1 ∧ G (1 / 3) (t * a) ∧ G (1 / 3) (t * b) := by
  obtain ⟨s, hs0, hs1, g1, g2⟩ := core2 (b / a) (by rw [le_div_iff₀ ha]; linarith)
  have e1 : s / a * a = s := by field_simp
  have e2 : s / a * b = b / a * s := by ring
  exact ⟨s / a, div_nonneg hs0 ha.le, by rw [e1]; exact hs1, by rw [e1]; exact g1,
    by rw [e2]; exact g2⟩

theorem ord3 (a b c : ℝ) (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c) :
    ∃ t, 0 ≤ t ∧ t * a ≤ 1 ∧ G (1 / 4) (t * a) ∧ G (1 / 4) (t * b) ∧ G (1 / 4) (t * c) := by
  have hr : 1 ≤ b / a := by rw [le_div_iff₀ ha]; linarith
  have hrq : b / a ≤ c / a := div_le_div_of_nonneg_right hbc ha.le
  obtain ⟨s, hs0, hs1, g1, g2, g3⟩ := core3 (b / a) (c / a) hr hrq
  have e1 : s / a * a = s := by field_simp
  have e2 : s / a * b = b / a * s := by ring
  have e3 : s / a * c = c / a * s := by ring
  exact ⟨s / a, div_nonneg hs0 ha.le, by rw [e1]; exact hs1, by rw [e1]; exact g1,
    by rw [e2]; exact g2, by rw [e3]; exact g3⟩

theorem sym2 (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ∃ t, 0 ≤ t ∧ (t * a ≤ 1 ∨ t * b ≤ 1) ∧ G (1 / 3) (t * a) ∧ G (1 / 3) (t * b) := by
  rcases le_total a b with h | h
  · obtain ⟨t, h0, h1, g1, g2⟩ := ord2 a b ha h
    exact ⟨t, h0, Or.inl h1, g1, g2⟩
  · obtain ⟨t, h0, h1, g1, g2⟩ := ord2 b a hb h
    exact ⟨t, h0, Or.inr h1, g2, g1⟩

theorem sym3 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ∃ t, 0 ≤ t ∧ (t * a ≤ 1 ∨ t * b ≤ 1 ∨ t * c ≤ 1) ∧
      G (1 / 4) (t * a) ∧ G (1 / 4) (t * b) ∧ G (1 / 4) (t * c) := by
  rcases le_total a b with h1 | h1 <;> rcases le_total b c with h2 | h2 <;>
    rcases le_total a c with h3 | h3
  · obtain ⟨t, h0, hh, g1, g2, g3⟩ := ord3 a b c ha h1 h2
    exact ⟨t, h0, Or.inl hh, g1, g2, g3⟩
  · obtain ⟨t, h0, hh, g1, g2, g3⟩ := ord3 a b c ha h1 h2
    exact ⟨t, h0, Or.inl hh, g1, g2, g3⟩
  · obtain ⟨t, h0, hh, g1, g2, g3⟩ := ord3 a c b ha h3 h2
    exact ⟨t, h0, Or.inl hh, g1, g3, g2⟩
  · obtain ⟨t, h0, hh, g1, g2, g3⟩ := ord3 c a b hc h3 h1
    exact ⟨t, h0, Or.inr (Or.inr hh), g2, g3, g1⟩
  · obtain ⟨t, h0, hh, g1, g2, g3⟩ := ord3 b a c hb h1 h3
    exact ⟨t, h0, Or.inr (Or.inl hh), g2, g1, g3⟩
  · obtain ⟨t, h0, hh, g1, g2, g3⟩ := ord3 b c a hb h2 h3
    exact ⟨t, h0, Or.inr (Or.inl hh), g3, g1, g2⟩
  · obtain ⟨t, h0, hh, g1, g2, g3⟩ := ord3 c b a hc h2 h1
    exact ⟨t, h0, Or.inr (Or.inr hh), g3, g2, g1⟩
  · obtain ⟨t, h0, hh, g1, g2, g3⟩ := ord3 c b a hc h2 h1
    exact ⟨t, h0, Or.inr (Or.inr hh), g3, g2, g1⟩

end OMA.Aux_2111_13688_R1_H1

open OMA.Aux_2111_13688_R1_H1 in
theorem OMA.solution : OMA.R_arxiv_2111_13688_R1.H1 := by
  intro d hd1 hd2
  obtain rfl | rfl : d = 1 ∨ d = 2 := by omega
  · refine ⟨1, le_refl _, fun w hw => ?_⟩
    obtain ⟨t, ht, hor, g0, g1⟩ := sym2 (w 0) (w 1) (hw 0) (hw 1)
    have e : (1 : ℝ) / (((1 : ℕ) : ℝ) + 2) = 1 / 3 := by norm_num
    refine ⟨t, ht, ?_, ?_⟩
    · rcases hor with h | h
      · exact ⟨0, by exact_mod_cast h⟩
      · exact ⟨1, by exact_mod_cast h⟩
    · intro i
      rw [e]
      fin_cases i
      · exact fr _ _ (by norm_num) g0
      · exact fr _ _ (by norm_num) g1
  · refine ⟨1, le_refl _, fun w hw => ?_⟩
    obtain ⟨t, ht, hor, g0, g1, g2⟩ := sym3 (w 0) (w 1) (w 2) (hw 0) (hw 1) (hw 2)
    have e : (1 : ℝ) / (((2 : ℕ) : ℝ) + 2) = 1 / 4 := by norm_num
    refine ⟨t, ht, ?_, ?_⟩
    · rcases hor with h | h | h
      · exact ⟨0, by exact_mod_cast h⟩
      · exact ⟨1, by exact_mod_cast h⟩
      · exact ⟨2, by exact_mod_cast h⟩
    · intro i
      rw [e]
      fin_cases i
      · exact fr _ _ (by norm_num) g0
      · exact fr _ _ (by norm_num) g1
      · exact fr _ _ (by norm_num) g2
