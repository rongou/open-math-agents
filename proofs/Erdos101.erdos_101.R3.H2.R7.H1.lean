import OMAReductions.R_Erdos101_erdos_101_R3_H2_R7

/-!
# Geometric Padding Theorem (`H1`)

Given a nonempty one-round configuration `(T, B)` with `NonCollinearFor 5 T`,
we pick an anchor `c₀ ∈ B`, add two generic anchors `c₁, c₂`, and then
iteratively add anchors `c₃, ..., cₘ` (`m = 5 * B.card ≥ 5`) together with
`3, 3, 4, ..., m - 1` generated intersection points using a single master
general-position step proved via `MvPolynomial.funext`.

At each step `k ≥ 3`, the newly added anchor `cₖ` avoids every line spanned by
two prior points, so every line `line[ℝ, cᵢ, cₖ]` contains at most 3 points of
the current set and avoids all lines of `T`. At step `k + 1`, we pair `cᵢ` with
`line[ℝ, c_{(i+1) % k}, cₖ]` for `i ∈ Fin k`, adding `1` anchor and `k` new
generated points while preserving `NonCollinearFor 5` and all exact four-point
lines of `T`.
-/

open EuclideanGeometry
open scoped Classical

namespace Erdos101PaddingH1

noncomputable section

/-- Convert a coordinate pair `Fin 2 → ℝ` into a point of `ℝ²`. -/
private def q0 (x : Fin 2 → ℝ) : ℝ² :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm x

@[simp]
private lemma q1 (x : Fin 2 → ℝ) (i : Fin 2) : q0 x i = x i := rfl

@[simp]
private lemma q2 (a b : ℝ²) (i : Fin 2) : (a + b) i = a i + b i := rfl

@[simp]
private lemma q3 (a b : ℝ²) (i : Fin 2) : (a - b) i = a i - b i := rfl

@[simp]
private lemma q4 (r : ℝ) (a : ℝ²) (i : Fin 2) : (r • a) i = r * a i := rfl

/-- Standard 2D determinant of two vectors in `ℝ²`. -/
private def q5 (a b : ℝ²) : ℝ :=
  a 0 * b 1 - a 1 * b 0

/-- Signed doubled area determinant of three points in `ℝ²`. -/
private def q6 (a b c : ℝ²) : ℝ :=
  q5 (b - a) (c - a)

private lemma q7 {a b : ℝ²} (h0 : a 0 = b 0) (h1 : a 1 = b 1) : a = b := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

private lemma q8 {u v : ℝ²} (hu : u ≠ 0) :
    q5 u v = 0 ↔ ∃ r : ℝ, v = r • u := by
  constructor
  · intro hdet
    unfold q5 at hdet
    by_cases h0 : u 0 ≠ 0
    · refine ⟨v 0 / u 0, q7 ?_ ?_⟩
      · simp only [q4]
        field_simp [h0]
      · simp only [q4]
        field_simp [h0]
        linarith
    · push Not at h0
      have h1 : u 1 ≠ 0 := by
        intro h1
        apply hu
        exact q7 h0 h1
      have hv0 : v 0 = 0 := by
        rw [h0, zero_mul, zero_sub, neg_eq_zero] at hdet
        exact (mul_eq_zero.mp hdet).resolve_left h1
      refine ⟨v 1 / u 1, q7 ?_ ?_⟩
      · simp only [q4, h0, hv0, mul_zero]
      · simp only [q4]
        field_simp [h1]
  · rintro ⟨r, rfl⟩
    unfold q5
    simp only [q4]
    ring

private lemma q9 {a b p : ℝ²} (hab : a ≠ b) :
    p ∈ line[ℝ, a, b] ↔ q6 a b p = 0 := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  rw [q6, q8 hba]
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨r, ?_⟩
    rw [← hr, AffineMap.lineMap_apply_module]
    ext i
    simp only [q2, q3, q4]
    ring
  · rintro ⟨r, hr⟩
    refine ⟨r, ?_⟩
    rw [AffineMap.lineMap_apply_module]
    have hsub : p = r • (b - a) + a := eq_add_of_sub_eq hr
    rw [hsub]
    ext i
    simp only [q2, q3, q4]
    ring

private lemma q10 {a b c : ℝ²}
    (hcol : Collinear ℝ ({a, b, c} : Set ℝ²)) : q6 a b c = 0 := by
  rw [collinear_iff_of_mem (show a ∈ ({a, b, c} : Set ℝ²) by simp)] at hcol
  obtain ⟨v, hv⟩ := hcol
  obtain ⟨rb, hrb⟩ := hv b (by simp)
  obtain ⟨rc, hrc⟩ := hv c (by simp)
  have hb : b - a = rb • v := by
    rw [hrb, vadd_eq_add, add_sub_cancel_right]
  have hc : c - a = rc • v := by
    rw [hrc, vadd_eq_add, add_sub_cancel_right]
  rw [q6, hb, hc]
  unfold q5
  simp only [q4]
  ring

private lemma q11 (a b : ℝ²) : Collinear ℝ (line[ℝ, a, b] : Set ℝ²) := by
  rw [collinear_iff_of_mem (left_mem_affineSpan_pair ℝ a b)]
  refine ⟨b -ᵥ a, fun x hx => ?_⟩
  obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hx
  exact ⟨r, by rw [← hr, AffineMap.lineMap_apply]⟩

private lemma q12 (S : Finset ℝ²) :
    NonCollinearFor 5 (S : Set ℝ²) ↔
      ∀ a b : ℝ², a ≠ b → (S.filter (fun p => p ∈ line[ℝ, a, b])).card ≤ 4 := by
  constructor
  · intro hnc a b _
    by_contra hgt
    push Not at hgt
    obtain ⟨W, hWS, hW5⟩ := Finset.exists_subset_card_eq
      (show 5 ≤ (S.filter (fun p => p ∈ line[ℝ, a, b])).card by omega)
    have hWsub : (W : Set ℝ²) ⊆ (S : Set ℝ²) := fun x hx =>
      (Finset.mem_filter.mp (hWS hx)).1
    have hW_sub_L : (W : Set ℝ²) ⊆ (line[ℝ, a, b] : Set ℝ²) := fun x hx =>
      (Finset.mem_filter.mp (hWS hx)).2
    exact hnc (W : Set ℝ²) hWsub W.finite_toSet
      (by rw [Set.ncard_coe_finset]; exact hW5) ((q11 a b).subset hW_sub_L)
  · intro hcap A hAS hAfin hA5 hAcol
    have hAf_card : hAfin.toFinset.card = 5 := by
      rw [← Set.ncard_eq_toFinset_card A hAfin]
      exact hA5
    have hA2 : 1 < hAfin.toFinset.card := by omega
    obtain ⟨a, ha', b, hb', hab⟩ := Finset.one_lt_card.mp hA2
    have ha : a ∈ A := (Set.Finite.mem_toFinset hAfin).mp ha'
    have hb : b ∈ A := (Set.Finite.mem_toFinset hAfin).mp hb'
    have hsub_line : A ⊆ (line[ℝ, a, b] : Set ℝ²) := by
      intro p hp
      change p ∈ line[ℝ, a, b]
      rw [q9 hab]
      apply q10
      apply hAcol.subset
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hsub_filt : A ⊆ ((S.filter (fun p => p ∈ line[ℝ, a, b]) : Finset ℝ²) : Set ℝ²) := by
      intro p hp
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_coe.mp (hAS hp), hsub_line hp⟩)
    have hle : A.ncard ≤ (S.filter (fun p => p ∈ line[ℝ, a, b])).card := by
      rw [← Set.ncard_coe_finset]
      exact Set.ncard_le_ncard hsub_filt (Finset.finite_toSet _)
    have hfour := hcap a b hab
    omega

private lemma q13 (S : Finset ℝ²) :
    (linesWithPointsFor 4 (S : Set ℝ²)).Finite := by
  apply (S.finite_toSet.image2 (fun p q => line[ℝ, p, q]) S.finite_toSet).subset
  rintro L ⟨⟨p, hp, q, hq, _, he⟩, _⟩
  exact ⟨p, hp, q, hq, he⟩

/-- A finite collection of non-identically-zero bivariate polynomials over `ℝ`
has a simultaneous non-root. -/
private lemma q14 (fs : Finset (MvPolynomial (Fin 2) ℝ))
    (hfs : ∀ f ∈ fs, ∃ x : Fin 2 → ℝ, MvPolynomial.eval x f ≠ 0) :
    ∃ x : Fin 2 → ℝ, ∀ f ∈ fs, MvPolynomial.eval x f ≠ 0 := by
  have hne : ∀ f ∈ fs, f ≠ 0 := by
    intro f hf h0
    obtain ⟨x, hx⟩ := hfs f hf
    exact hx (by simp [h0])
  have hprod_ne : ∏ f ∈ fs, f ≠ 0 := Finset.prod_ne_zero_iff.mpr hne
  by_contra! hall
  apply hprod_ne
  apply MvPolynomial.funext
  intro x
  rw [map_zero, map_prod]
  obtain ⟨f, hf, hfx⟩ := hall x
  exact Finset.prod_eq_zero hf hfx

/-- Linear polynomial whose evaluation at `x` equals `q6 a b (q0 x)`. -/
private def q15 (a b : ℝ²) : MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.C (b 0 - a 0) * (MvPolynomial.X 1 - MvPolynomial.C (a 1)) -
    MvPolynomial.C (b 1 - a 1) * (MvPolynomial.X 0 - MvPolynomial.C (a 0))

private lemma q16 (a b : ℝ²) (x : Fin 2 → ℝ) :
    MvPolynomial.eval x (q15 a b) = q6 a b (q0 x) := by
  simp [q15, q6, q5]

private lemma q17 {a b : ℝ²} (hab : a ≠ b) :
    ∃ x : Fin 2 → ℝ, MvPolynomial.eval x (q15 a b) ≠ 0 := by
  refine ⟨![a 0 - (b 1 - a 1), a 1 + (b 0 - a 0)], ?_⟩
  rw [q16]
  unfold q6 q5
  simp only [q3, q1, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hne : b 0 - a 0 ≠ 0 ∨ b 1 - a 1 ≠ 0 := by
    by_contra h
    push Not at h
    apply hab
    exact q7 (by linarith) (by linarith)
  have hpos : 0 < (b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2 := by
    rcases hne with h0 | h1
    · positivity
    · positivity
  have heq :
      (b 0 - a 0) * (a 1 + (b 0 - a 0) - a 1) - (b 1 - a 1) * (a 0 - (b 1 - a 1) - a 0) =
        (b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2 := by
    ring
  rw [heq]
  exact ne_of_gt hpos

/-- Numerator constant for intersecting `line[ℝ, x, w]` with `line[ℝ, u, v]`. -/
private def q18 (w u v : ℝ²) : ℝ :=
  q5 (u - w) (v - u)

/-- Denominator function for intersecting `line[ℝ, x, w]` with `line[ℝ, u, v]`. -/
private def q19 (w u v x : ℝ²) : ℝ :=
  q5 (x - w) (v - u)

/-- Explicit intersection point of `line[ℝ, x, w]` with `line[ℝ, u, v]` when `q19 ≠ 0`. -/
private def q20 (w u v x : ℝ²) : ℝ² :=
  w + (q18 w u v / q19 w u v x) • (x - w)

private lemma q21 (w u v : ℝ²) :
    q18 w u v = q6 u v w := by
  unfold q18 q6 q5
  simp only [q3]
  ring

private lemma q22 (w u v x : ℝ²) :
    q20 w u v x ∈ line[ℝ, x, w] := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  refine ⟨1 - q18 w u v / q19 w u v x, ?_⟩
  rw [AffineMap.lineMap_apply_module]
  unfold q20
  ext i
  simp only [q2, q3, q4]
  ring

private lemma q23 {w u v x : ℝ²} (huv : u ≠ v) (hD : q19 w u v x ≠ 0) :
    q20 w u v x ∈ line[ℝ, u, v] := by
  rw [q9 huv]
  have hlin : q6 u v (q20 w u v x) =
      q18 w u v - (q18 w u v / q19 w u v x) * q19 w u v x := by
    unfold q6 q20 q18 q19
    unfold q5
    simp only [q2, q3, q4]
    ring
  rw [hlin, div_mul_cancel₀ _ hD, sub_self]

private lemma q24 {w u v x : ℝ²} (huv : u ≠ v)
    (hx : x ∈ line[ℝ, u, v]) : q19 w u v x = q18 w u v := by
  have h0 : q6 u v x = 0 := (q9 huv).mp hx
  unfold q19 q18 q6 q5 at *
  simp only [q3] at *
  linarith

private lemma q25 {w u v x : ℝ²} (huv : u ≠ v)
    (hw : w ∉ line[ℝ, u, v]) (hx : x ∈ line[ℝ, u, v]) :
    q19 w u v x ≠ 0 ∧ q20 w u v x = x := by
  have hα : q18 w u v ≠ 0 := by
    rw [q21]
    intro h0
    exact hw ((q9 huv).mpr h0)
  have hD : q19 w u v x = q18 w u v := q24 huv hx
  refine ⟨by rw [hD]; exact hα, ?_⟩
  unfold q20
  rw [hD, div_self hα, one_smul, add_sub_cancel]

private def q26 (w u v : ℝ²) : MvPolynomial (Fin 2) ℝ :=
  (MvPolynomial.X 0 - MvPolynomial.C (w 0)) * MvPolynomial.C (v 1 - u 1) -
    (MvPolynomial.X 1 - MvPolynomial.C (w 1)) * MvPolynomial.C (v 0 - u 0)

private lemma q27 (w u v : ℝ²) (x : Fin 2 → ℝ) :
    MvPolynomial.eval x (q26 w u v) = q19 w u v (q0 x) := by
  simp [q26, q19, q5]

private lemma q28 {w u v : ℝ²} (huv : u ≠ v) :
    ∃ x : Fin 2 → ℝ, MvPolynomial.eval x (q26 w u v) ≠ 0 := by
  refine ⟨![w 0 + (v 1 - u 1), w 1 - (v 0 - u 0)], ?_⟩
  rw [q27]
  unfold q19 q5
  simp only [q3, q1, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hne : v 0 - u 0 ≠ 0 ∨ v 1 - u 1 ≠ 0 := by
    by_contra h
    push Not at h
    apply huv
    exact q7 (by linarith) (by linarith)
  have hpos : 0 < (v 1 - u 1) ^ 2 + (v 0 - u 0) ^ 2 := by
    rcases hne with h0 | h1
    · positivity
    · positivity
  have heq :
      (w 0 + (v 1 - u 1) - w 0) * (v 1 - u 1) - (w 1 - (v 0 - u 0) - w 1) * (v 0 - u 0) =
        (v 1 - u 1) ^ 2 + (v 0 - u 0) ^ 2 := by
    ring
  rw [heq]
  exact ne_of_gt hpos

private def q29 (w u v : ℝ²) : MvPolynomial (Fin 2) ℝ :=
  q26 w u v * MvPolynomial.C (w 0) +
    MvPolynomial.C (q18 w u v) * (MvPolynomial.X 0 - MvPolynomial.C (w 0))

private def q30 (w u v : ℝ²) : MvPolynomial (Fin 2) ℝ :=
  q26 w u v * MvPolynomial.C (w 1) +
    MvPolynomial.C (q18 w u v) * (MvPolynomial.X 1 - MvPolynomial.C (w 1))

private lemma q31 {w u v : ℝ²} {x : Fin 2 → ℝ} (hD : q19 w u v (q0 x) ≠ 0) :
    MvPolynomial.eval x (q29 w u v) = q19 w u v (q0 x) * q20 w u v (q0 x) 0 := by
  simp only [q29, map_add, map_mul, map_sub, MvPolynomial.eval_C, MvPolynomial.eval_X,
    q27]
  unfold q20
  simp only [q2, q3, q4, q1]
  field_simp [hD]

private lemma q32 {w u v : ℝ²} {x : Fin 2 → ℝ} (hD : q19 w u v (q0 x) ≠ 0) :
    MvPolynomial.eval x (q30 w u v) = q19 w u v (q0 x) * q20 w u v (q0 x) 1 := by
  simp only [q30, map_add, map_mul, map_sub, MvPolynomial.eval_C, MvPolynomial.eval_X,
    q27]
  unfold q20
  simp only [q2, q3, q4, q1]
  field_simp [hD]

/-- Cleared-denominator polynomial testing whether `q20 w u v (q0 x)` lies on `line[ℝ, a, b]`. -/
private def q33 (w u v a b : ℝ²) : MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.C (b 0 - a 0) * (q30 w u v - q26 w u v * MvPolynomial.C (a 1)) -
    MvPolynomial.C (b 1 - a 1) * (q29 w u v - q26 w u v * MvPolynomial.C (a 0))

private lemma q34 {w u v a b : ℝ²} {x : Fin 2 → ℝ}
    (hD : q19 w u v (q0 x) ≠ 0) :
    MvPolynomial.eval x (q33 w u v a b) =
      q19 w u v (q0 x) * q6 a b (q20 w u v (q0 x)) := by
  simp only [q33, map_sub, map_mul, MvPolynomial.eval_C, q27,
    q31 hD, q32 hD]
  unfold q6 q5
  simp only [q3]
  ring

private lemma q35 {w u v a b : ℝ²}
    (huv : u ≠ v) (hab : a ≠ b) (hw : w ∉ line[ℝ, u, v])
    (hne : line[ℝ, u, v] ≠ line[ℝ, a, b]) :
    ∃ x : Fin 2 → ℝ, MvPolynomial.eval x (q33 w u v a b) ≠ 0 := by
  have hor : u ∉ line[ℝ, a, b] ∨ v ∉ line[ℝ, a, b] := by
    by_contra h
    push Not at h
    exact hne (affineSpan_pair_eq_of_mem_of_mem_of_ne h.1 h.2 huv)
  rcases hor with hu | hv
  · refine ⟨fun i => u i, ?_⟩
    have hpt : q0 (fun i => u i) = u := by ext i; rfl
    have hself := q25 huv hw (left_mem_affineSpan_pair ℝ u v)
    have hD : q19 w u v (q0 (fun i => u i)) ≠ 0 := by rw [hpt]; exact hself.1
    rw [q34 hD, hpt, hself.2]
    exact mul_ne_zero hself.1 (fun h0 => hu ((q9 hab).mpr h0))
  · refine ⟨fun i => v i, ?_⟩
    have hpt : q0 (fun i => v i) = v := by ext i; rfl
    have hself := q25 huv hw (right_mem_affineSpan_pair ℝ u v)
    have hD : q19 w u v (q0 (fun i => v i)) ≠ 0 := by rw [hpt]; exact hself.1
    rw [q34 hD, hpt, hself.2]
    exact mul_ne_zero hself.1 (fun h0 => hv ((q9 hab).mpr h0))

/-- Cleared-denominator polynomial testing collinearity of three rational intersection points. -/
private def q36 (w₁ u₁ v₁ w₂ u₂ v₂ w₃ u₃ v₃ : ℝ²) : MvPolynomial (Fin 2) ℝ :=
  (q29 w₁ u₁ v₁ * q30 w₂ u₂ v₂ - q30 w₁ u₁ v₁ * q29 w₂ u₂ v₂) * q26 w₃ u₃ v₃ +
    (q29 w₂ u₂ v₂ * q30 w₃ u₃ v₃ - q30 w₂ u₂ v₂ * q29 w₃ u₃ v₃) * q26 w₁ u₁ v₁ +
    (q29 w₃ u₃ v₃ * q30 w₁ u₁ v₁ - q30 w₃ u₃ v₃ * q29 w₁ u₁ v₁) * q26 w₂ u₂ v₂

private lemma q37 {w₁ u₁ v₁ w₂ u₂ v₂ w₃ u₃ v₃ : ℝ²} {x : Fin 2 → ℝ}
    (hD₁ : q19 w₁ u₁ v₁ (q0 x) ≠ 0) (hD₂ : q19 w₂ u₂ v₂ (q0 x) ≠ 0)
    (hD₃ : q19 w₃ u₃ v₃ (q0 x) ≠ 0) :
    MvPolynomial.eval x (q36 w₁ u₁ v₁ w₂ u₂ v₂ w₃ u₃ v₃) =
      q19 w₁ u₁ v₁ (q0 x) * q19 w₂ u₂ v₂ (q0 x) * q19 w₃ u₃ v₃ (q0 x) *
        q6 (q20 w₁ u₁ v₁ (q0 x)) (q20 w₂ u₂ v₂ (q0 x))
          (q20 w₃ u₃ v₃ (q0 x)) := by
  simp only [q36, map_add, map_sub, map_mul, q27,
    q31 hD₁, q32 hD₁,
    q31 hD₂, q32 hD₂,
    q31 hD₃, q32 hD₃]
  unfold q6 q5
  simp only [q3]
  ring

/-- Pick a point avoiding a finite set `S` and all lines spanned by pairs of `S`. -/
private lemma q38 (S : Finset ℝ²) :
    ∃ x : ℝ², x ∉ S ∧ ∀ s₁ ∈ S, ∀ s₂ ∈ S, s₁ ≠ s₂ → x ∉ line[ℝ, s₁, s₂] := by
  let e₀ : ℝ² := q0 ![1, 0]
  have he₀ : e₀ ≠ 0 := by
    intro h
    have h0 : e₀ 0 = (0 : ℝ²) 0 := congrArg (fun p => p 0) h
    norm_num [e₀] at h0
  let fsPts : Finset (MvPolynomial (Fin 2) ℝ) :=
    S.image (fun s => q15 s (s + e₀))
  let fsLines : Finset (MvPolynomial (Fin 2) ℝ) :=
    ((S.product S).filter (fun p => p.1 ≠ p.2)).image (fun p => q15 p.1 p.2)
  let fs := fsPts ∪ fsLines
  have hfs : ∀ f ∈ fs, ∃ x : Fin 2 → ℝ, MvPolynomial.eval x f ≠ 0 := by
    intro f hf
    rcases Finset.mem_union.mp hf with h1 | h2
    · obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp h1
      apply q17
      intro heq
      apply he₀
      have : s + e₀ - s = 0 := by rw [← heq, sub_self]
      simpa using this
    · obtain ⟨⟨s₁, s₂⟩, hp, rfl⟩ := Finset.mem_image.mp h2
      exact q17 (Finset.mem_filter.mp hp).2
  obtain ⟨x, hx⟩ := q14 fs hfs
  refine ⟨q0 x, ?_, ?_⟩
  · intro hmem
    have hne := hx (q15 (q0 x) (q0 x + e₀))
      (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨q0 x, hmem, rfl⟩))
    rw [q16] at hne
    apply hne
    unfold q6 q5
    simp
  · intro s₁ hs₁ s₂ hs₂ hne hmem
    have hpoly := hx (q15 s₁ s₂)
      (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨(s₁, s₂),
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hs₁, hs₂⟩, hne⟩, rfl⟩))
    rw [q16] at hpoly
    exact hpoly ((q9 hne).mp hmem)

/-- Adding one generic point preserves `NonCollinearFor 5` and all exact four-point lines. -/
private lemma q39 {S : Finset ℝ²} (hnc : NonCollinearFor 5 (S : Set ℝ²))
    {x : ℝ²} (hxL : ∀ s₁ ∈ S, ∀ s₂ ∈ S, s₁ ≠ s₂ → x ∉ line[ℝ, s₁, s₂]) :
    NonCollinearFor 5 ((insert x S : Finset ℝ²) : Set ℝ²) ∧
      (∀ s ∈ S, ((insert x S).filter (fun p => p ∈ line[ℝ, s, x])).card ≤ 2) ∧
      linesWithPointsFor 4 (S : Set ℝ²) ⊆
        linesWithPointsFor 4 ((insert x S : Finset ℝ²) : Set ℝ²) := by
  have hnc' : NonCollinearFor 5 ((insert x S : Finset ℝ²) : Set ℝ²) := by
    rw [q12] at hnc ⊢
    intro a b hab
    by_cases hxM : x ∈ line[ℝ, a, b]
    · have hS1 : (S.filter (fun p => p ∈ line[ℝ, a, b])).card ≤ 1 := by
        by_contra hgt
        push Not at hgt
        obtain ⟨s₁, hs₁, s₂, hs₂, hne⟩ := Finset.one_lt_card.mp hgt
        obtain ⟨hs₁S, hs₁M⟩ := Finset.mem_filter.mp hs₁
        obtain ⟨hs₂S, hs₂M⟩ := Finset.mem_filter.mp hs₂
        have heq : line[ℝ, s₁, s₂] = line[ℝ, a, b] :=
          affineSpan_pair_eq_of_mem_of_mem_of_ne hs₁M hs₂M hne
        exact hxL s₁ hs₁S s₂ hs₂S hne (heq.symm ▸ hxM)
      have hfilt : (insert x S).filter (fun p => p ∈ line[ℝ, a, b]) =
          insert x (S.filter (fun p => p ∈ line[ℝ, a, b])) := by
        rw [Finset.filter_insert, if_pos hxM]
      rw [hfilt]
      have hle := Finset.card_insert_le x (S.filter (fun p => p ∈ line[ℝ, a, b]))
      omega
    · have hfilt : (insert x S).filter (fun p => p ∈ line[ℝ, a, b]) =
          S.filter (fun p => p ∈ line[ℝ, a, b]) := by
        rw [Finset.filter_insert, if_neg hxM]
      rw [hfilt]
      exact hnc a b hab
  have hsec : ∀ s ∈ S, ((insert x S).filter (fun p => p ∈ line[ℝ, s, x])).card ≤ 2 := by
    intro s _
    have hS1 : (S.filter (fun p => p ∈ line[ℝ, s, x])).card ≤ 1 := by
      by_contra hgt
      push Not at hgt
      obtain ⟨s₁, hs₁, s₂, hs₂, hne⟩ := Finset.one_lt_card.mp hgt
      obtain ⟨hs₁S, hs₁M⟩ := Finset.mem_filter.mp hs₁
      obtain ⟨hs₂S, hs₂M⟩ := Finset.mem_filter.mp hs₂
      have heq : line[ℝ, s₁, s₂] = line[ℝ, s, x] :=
        affineSpan_pair_eq_of_mem_of_mem_of_ne hs₁M hs₂M hne
      exact hxL s₁ hs₁S s₂ hs₂S hne (heq.symm ▸ right_mem_affineSpan_pair ℝ s x)
    have hfilt : (insert x S).filter (fun p => p ∈ line[ℝ, s, x]) =
        insert x (S.filter (fun p => p ∈ line[ℝ, s, x])) := by
      rw [Finset.filter_insert, if_pos (right_mem_affineSpan_pair ℝ s x)]
    rw [hfilt]
    have hle := Finset.card_insert_le x (S.filter (fun p => p ∈ line[ℝ, s, x]))
    omega
  have h4 : linesWithPointsFor 4 (S : Set ℝ²) ⊆
      linesWithPointsFor 4 ((insert x S : Finset ℝ²) : Set ℝ²) := by
    rintro L ⟨⟨p, hp, q, hq, hpq, rfl⟩, hcard⟩
    refine ⟨⟨p, Finset.mem_coe.mpr (Finset.mem_insert_of_mem hp),
      q, Finset.mem_coe.mpr (Finset.mem_insert_of_mem hq), hpq, rfl⟩, ?_⟩
    have hxM : x ∉ line[ℝ, p, q] := hxL p hp q hq hpq
    have heq : (line[ℝ, p, q] : Set ℝ²) ∩ ((insert x S : Finset ℝ²) : Set ℝ²) =
        (line[ℝ, p, q] : Set ℝ²) ∩ (S : Set ℝ²) := by
      ext z
      simp only [Set.mem_inter_iff, Finset.mem_coe, Finset.mem_insert]
      constructor
      · rintro ⟨hzL, rfl | hzS⟩
        · exact (hxM hzL).elim
        · exact ⟨hzL, hzS⟩
      · rintro ⟨hzL, hzS⟩
        exact ⟨hzL, Or.inr hzS⟩
    rw [heq]
    exact hcard
  exact ⟨hnc', hsec, h4⟩

/-- Master general-position step: given `k ≥ 2` distinct anchor points `w i ∈ S`
and `k` pairwise distinct lines `line[ℝ, u i, v i]` of `S`, each missing `w i`
and containing at most 3 points of `S`, together with a non-collinearity witness
for every distinct triple, there exists a generic new anchor `x` whose `k`
intersections `q i = line[ℝ, x, w i] ∩ line[ℝ, u i, v i]` are all new and
distinct, preserve `NonCollinearFor 5`, put at most 3 points on every new
secant `line[ℝ, s, x]` (`s ∈ S`), and avoid all other lines of `S`. -/
private lemma q40
    {S : Finset ℝ²} (hnc : NonCollinearFor 5 (S : Set ℝ²))
    {k : ℕ} (hk : 2 ≤ k)
    (w u v : Fin k → ℝ²)
    (hw_mem : ∀ i, w i ∈ S) (hw_inj : Function.Injective w)
    (hu_mem : ∀ i, u i ∈ S) (hv_mem : ∀ i, v i ∈ S) (huv : ∀ i, u i ≠ v i)
    (hw_notMem : ∀ i, w i ∉ line[ℝ, u i, v i])
    (hL_inj : ∀ i j, i ≠ j → line[ℝ, u i, v i] ≠ line[ℝ, u j, v j])
    (hL_cap : ∀ i, (S.filter (fun p => p ∈ line[ℝ, u i, v i])).card ≤ 3)
    (hcol_wit : ∀ i j l : Fin k, i ≠ j → j ≠ l → i ≠ l →
      ∃ x₀ : ℝ², q19 (w i) (u i) (v i) x₀ ≠ 0 ∧
        q19 (w j) (u j) (v j) x₀ ≠ 0 ∧ q19 (w l) (u l) (v l) x₀ ≠ 0 ∧
        q6 (q20 (w i) (u i) (v i) x₀) (q20 (w j) (u j) (v j) x₀)
          (q20 (w l) (u l) (v l) x₀) ≠ 0) :
    ∃ (x : ℝ²) (q : Fin k → ℝ²),
      x ∉ S ∧
      (∀ s₁ ∈ S, ∀ s₂ ∈ S, s₁ ≠ s₂ → x ∉ line[ℝ, s₁, s₂]) ∧
      (∀ i, q i ∉ S) ∧
      (∀ i, q i ≠ x) ∧
      Function.Injective q ∧
      (∀ i, q i ∈ line[ℝ, x, w i] ∧ q i ∈ line[ℝ, u i, v i] ∧
        line[ℝ, x, w i] ≠ line[ℝ, u i, v i]) ∧
      (∀ i, ∀ s₁ ∈ S, ∀ s₂ ∈ S, s₁ ≠ s₂ →
        line[ℝ, s₁, s₂] ≠ line[ℝ, u i, v i] → q i ∉ line[ℝ, s₁, s₂]) ∧
      (S ∪ insert x (Finset.univ.image q)).card = S.card + (k + 1) ∧
      NonCollinearFor 5 ((S ∪ insert x (Finset.univ.image q) : Finset ℝ²) : Set ℝ²) ∧
      (∀ s ∈ S, ((S ∪ insert x (Finset.univ.image q)).filter
        (fun p => p ∈ line[ℝ, s, x])).card ≤ 3) := by
  let pairsS := (S.product S).filter (fun p => p.1 ≠ p.2)
  let fs1 : Finset (MvPolynomial (Fin 2) ℝ) :=
    pairsS.image (fun p => q15 p.1 p.2)
  let fs2 : Finset (MvPolynomial (Fin 2) ℝ) :=
    Finset.univ.image (fun i : Fin k => q26 (w i) (u i) (v i))
  let fs3 : Finset (MvPolynomial (Fin 2) ℝ) :=
    (((Finset.univ : Finset (Fin k)).product pairsS).filter
      (fun t => line[ℝ, t.2.1, t.2.2] ≠ line[ℝ, u t.1, v t.1])).image
      (fun t => q33 (w t.1) (u t.1) (v t.1) t.2.1 t.2.2)
  let triples :=
    (((Finset.univ : Finset (Fin k)).product
      ((Finset.univ : Finset (Fin k)).product (Finset.univ : Finset (Fin k)))).filter
      (fun t => t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2))
  let fs4 : Finset (MvPolynomial (Fin 2) ℝ) :=
    triples.image (fun t =>
      q36 (w t.1) (u t.1) (v t.1) (w t.2.1) (u t.2.1) (v t.2.1)
        (w t.2.2) (u t.2.2) (v t.2.2))
  let fs := fs1 ∪ fs2 ∪ fs3 ∪ fs4
  have hfs : ∀ f ∈ fs, ∃ x : Fin 2 → ℝ, MvPolynomial.eval x f ≠ 0 := by
    intro f hf
    rcases Finset.mem_union.mp hf with h123 | h4
    · rcases Finset.mem_union.mp h123 with h12 | h3
      · rcases Finset.mem_union.mp h12 with h1 | h2
        · obtain ⟨⟨s₁, s₂⟩, hp, rfl⟩ := Finset.mem_image.mp h1
          exact q17 (Finset.mem_filter.mp hp).2
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h2
          exact q28 (huv i)
      · obtain ⟨⟨i, ⟨s₁, s₂⟩⟩, ht, rfl⟩ := Finset.mem_image.mp h3
        obtain ⟨hprod, hneL⟩ := Finset.mem_filter.mp ht
        have hp := (Finset.mem_product.mp hprod).2
        have hne : s₁ ≠ s₂ := (Finset.mem_filter.mp hp).2
        exact q35 (huv i) hne (hw_notMem i) hneL.symm
    · obtain ⟨⟨i, ⟨j, l⟩⟩, ht, rfl⟩ := Finset.mem_image.mp h4
      obtain ⟨_, hij, hjl, hil⟩ := Finset.mem_filter.mp ht
      obtain ⟨x₀, hDi, hDj, hDl, hor⟩ := hcol_wit i j l hij hjl hil
      refine ⟨fun m => x₀ m, ?_⟩
      have hpt : q0 (fun m => x₀ m) = x₀ := by ext m; rfl
      have hDi' : q19 (w i) (u i) (v i) (q0 (fun m => x₀ m)) ≠ 0 := by rw [hpt]; exact hDi
      have hDj' : q19 (w j) (u j) (v j) (q0 (fun m => x₀ m)) ≠ 0 := by rw [hpt]; exact hDj
      have hDl' : q19 (w l) (u l) (v l) (q0 (fun m => x₀ m)) ≠ 0 := by rw [hpt]; exact hDl
      rw [q37 hDi' hDj' hDl', hpt]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero hDi hDj) hDl) hor
  obtain ⟨xcoord, hxcoord⟩ := q14 fs hfs
  let x : ℝ² := q0 xcoord
  let q : Fin k → ℝ² := fun i => q20 (w i) (u i) (v i) x
  have hxL : ∀ s₁ ∈ S, ∀ s₂ ∈ S, s₁ ≠ s₂ → x ∉ line[ℝ, s₁, s₂] := by
    intro s₁ hs₁ s₂ hs₂ hne hmem
    have hpoly := hxcoord (q15 s₁ s₂)
      (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨(s₁, s₂),
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hs₁, hs₂⟩, hne⟩, rfl⟩))))
    rw [q16] at hpoly
    exact hpoly ((q9 hne).mp hmem)
  have hxS : x ∉ S := by
    intro hxmem
    have h01 : (⟨0, by omega⟩ : Fin k) ≠ ⟨1, by omega⟩ := by simp
    have hw01 : w ⟨0, by omega⟩ ≠ w ⟨1, by omega⟩ := fun h => h01 (hw_inj h)
    by_cases hx0 : x = w ⟨0, by omega⟩
    · apply hxL (w ⟨0, by omega⟩) (hw_mem _) (w ⟨1, by omega⟩) (hw_mem _) hw01
      rw [hx0]
      exact left_mem_affineSpan_pair ℝ _ _
    · exact hxL x hxmem (w ⟨0, by omega⟩) (hw_mem _) hx0
        (left_mem_affineSpan_pair ℝ _ _)
  have hD : ∀ i : Fin k, q19 (w i) (u i) (v i) x ≠ 0 := by
    intro i
    have hpoly := hxcoord (q26 (w i) (u i) (v i))
      (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩))))
    rw [q27] at hpoly
    exact hpoly
  have hq_mem_sec : ∀ i, q i ∈ line[ℝ, x, w i] := fun i => q22 (w i) (u i) (v i) x
  have hq_mem_L : ∀ i, q i ∈ line[ℝ, u i, v i] := fun i => q23 (huv i) (hD i)
  have hsec_ne_L : ∀ i, line[ℝ, x, w i] ≠ line[ℝ, u i, v i] := by
    intro i heq
    exact hw_notMem i (heq ▸ right_mem_affineSpan_pair ℝ x (w i))
  have hq_not_line : ∀ i, ∀ s₁ ∈ S, ∀ s₂ ∈ S, s₁ ≠ s₂ →
      line[ℝ, s₁, s₂] ≠ line[ℝ, u i, v i] → q i ∉ line[ℝ, s₁, s₂] := by
    intro i s₁ hs₁ s₂ hs₂ hne hneL hmem
    have hpoly := hxcoord (q33 (w i) (u i) (v i) s₁ s₂)
      (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨(i, (s₁, s₂)),
          Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨Finset.mem_univ i,
              Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hs₁, hs₂⟩, hne⟩⟩,
            hneL⟩,
          rfl⟩)))
    rw [q34 (hD i)] at hpoly
    have hor0 : q6 s₁ s₂ (q20 (w i) (u i) (v i) x) = 0 :=
      (q9 hne).mp hmem
    exact hpoly (by rw [show q0 xcoord = x from rfl, hor0, mul_zero])
  have hq_not_other_L : ∀ i j, i ≠ j → q j ∉ line[ℝ, u i, v i] := by
    intro i j hij
    exact hq_not_line j (u i) (hu_mem i) (v i) (hv_mem i) (huv i) (hL_inj i j hij)
  have hq_inj : Function.Injective q := by
    intro i j heq
    by_contra hij
    exact hq_not_other_L i j hij (heq ▸ hq_mem_L i)
  have hq_ne_x : ∀ i, q i ≠ x := by
    intro i heq
    exact hxL (u i) (hu_mem i) (v i) (hv_mem i) (huv i) (heq ▸ hq_mem_L i)
  have hq_not_S : ∀ i, q i ∉ S := by
    intro i hmem
    by_cases hqw : q i = w i
    · exact hw_notMem i (hqw ▸ hq_mem_L i)
    · have hneL : line[ℝ, w i, q i] ≠ line[ℝ, u i, v i] := by
        intro heq
        exact hw_notMem i (heq ▸ left_mem_affineSpan_pair ℝ (w i) (q i))
      exact hq_not_line i (w i) (hw_mem i) (q i) hmem (Ne.symm hqw) hneL
        (right_mem_affineSpan_pair ℝ (w i) (q i))
  have hq_noncol : ∀ i j l : Fin k, i ≠ j → j ≠ l → i ≠ l →
      q6 (q i) (q j) (q l) ≠ 0 := by
    intro i j l hij hjl hil
    have hpoly := hxcoord
      (q36 (w i) (u i) (v i) (w j) (u j) (v j) (w l) (u l) (v l))
      (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨(i, (j, l)),
          Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨Finset.mem_univ i,
              Finset.mem_product.mpr ⟨Finset.mem_univ j, Finset.mem_univ l⟩⟩,
            ⟨hij, hjl, hil⟩⟩,
          rfl⟩))
    rw [q37 (hD i) (hD j) (hD l)] at hpoly
    intro hor0
    exact hpoly (by
      change q19 (w i) (u i) (v i) x * q19 (w j) (u j) (v j) x *
        q19 (w l) (u l) (v l) x * q6 (q i) (q j) (q l) = 0
      rw [hor0, mul_zero])
  let Qnew : Finset ℝ² := Finset.univ.image q
  let S' : Finset ℝ² := S ∪ insert x Qnew
  have hQcard : Qnew.card = k := by
    rw [Finset.card_image_of_injective _ hq_inj, Finset.card_univ, Fintype.card_fin]
  have hxQ : x ∉ Qnew := by
    intro hmem
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
    exact hq_ne_x i hi
  have hdisj : Disjoint S (insert x Qnew) := by
    rw [Finset.disjoint_right]
    intro p hp hpS
    rcases Finset.mem_insert.mp hp with rfl | hpQ
    · exact hxS hpS
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hpQ
      exact hq_not_S i hpS
  have hScard : S'.card = S.card + (k + 1) := by
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_insert_of_notMem hxQ, hQcard]
  have hQ_cap_line_through_x : ∀ a b : ℝ², a ≠ b → x ∈ line[ℝ, a, b] →
      (Qnew.filter (fun p => p ∈ line[ℝ, a, b])).card ≤ 1 := by
    intro a b _ hxM
    by_contra hgt
    push Not at hgt
    obtain ⟨p₁, hp₁, p₂, hp₂, hp12⟩ := Finset.one_lt_card.mp hgt
    obtain ⟨hp₁Q, hp₁M⟩ := Finset.mem_filter.mp hp₁
    obtain ⟨hp₂Q, hp₂M⟩ := Finset.mem_filter.mp hp₂
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp₁Q
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hp₂Q
    have hij : i ≠ j := fun h => hp12 (by rw [h])
    have hM1 : line[ℝ, x, q i] = line[ℝ, a, b] :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne hxM hp₁M (hq_ne_x i).symm
    have hM2 : line[ℝ, x, q j] = line[ℝ, a, b] :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne hxM hp₂M (hq_ne_x j).symm
    have hxw1 : line[ℝ, x, q i] = line[ℝ, x, w i] :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne
        (left_mem_affineSpan_pair ℝ x (w i)) (hq_mem_sec i) (hq_ne_x i).symm
    have hxw2 : line[ℝ, x, q j] = line[ℝ, x, w j] :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne
        (left_mem_affineSpan_pair ℝ x (w j)) (hq_mem_sec j) (hq_ne_x j).symm
    have hwiM : w i ∈ line[ℝ, a, b] := by
      rw [← hM1, hxw1]
      exact right_mem_affineSpan_pair ℝ x (w i)
    have hwjM : w j ∈ line[ℝ, a, b] := by
      rw [← hM2, hxw2]
      exact right_mem_affineSpan_pair ℝ x (w j)
    have hwij : w i ≠ w j := fun h => hij (hw_inj h)
    have hMww : line[ℝ, w i, w j] = line[ℝ, a, b] :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne hwiM hwjM hwij
    exact hxL (w i) (hw_mem i) (w j) (hw_mem j) hwij (hMww.symm ▸ hxM)
  have hS_cap_line_through_x : ∀ a b : ℝ², a ≠ b → x ∈ line[ℝ, a, b] →
      (S.filter (fun p => p ∈ line[ℝ, a, b])).card ≤ 1 := by
    intro a b _ hxM
    by_contra hgt
    push Not at hgt
    obtain ⟨s₁, hs₁, s₂, hs₂, hne⟩ := Finset.one_lt_card.mp hgt
    obtain ⟨hs₁S, hs₁M⟩ := Finset.mem_filter.mp hs₁
    obtain ⟨hs₂S, hs₂M⟩ := Finset.mem_filter.mp hs₂
    have heq : line[ℝ, s₁, s₂] = line[ℝ, a, b] :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne hs₁M hs₂M hne
    exact hxL s₁ hs₁S s₂ hs₂S hne (heq.symm ▸ hxM)
  have hline_through_x_cap3 : ∀ a b : ℝ², a ≠ b → x ∈ line[ℝ, a, b] →
      (S'.filter (fun p => p ∈ line[ℝ, a, b])).card ≤ 3 := by
    intro a b hab hxM
    have hsub : S'.filter (fun p => p ∈ line[ℝ, a, b]) ⊆
        (S.filter (fun p => p ∈ line[ℝ, a, b])) ∪
          insert x (Qnew.filter (fun p => p ∈ line[ℝ, a, b])) := by
      intro p hp
      obtain ⟨hpS', hpM⟩ := Finset.mem_filter.mp hp
      rcases Finset.mem_union.mp hpS' with hpS | hpN
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpS, hpM⟩)
      · rcases Finset.mem_insert.mp hpN with rfl | hpQ
        · exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
        · exact Finset.mem_union_right _
            (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hpQ, hpM⟩))
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le
      (S.filter (fun p => p ∈ line[ℝ, a, b]))
      (insert x (Qnew.filter (fun p => p ∈ line[ℝ, a, b])))
    have h3 := Finset.card_insert_le x (Qnew.filter (fun p => p ∈ line[ℝ, a, b]))
    have h4 := hS_cap_line_through_x a b hab hxM
    have h5 := hQ_cap_line_through_x a b hab hxM
    omega
  have hnc' : NonCollinearFor 5 (S' : Set ℝ²) := by
    rw [q12] at hnc ⊢
    intro a b hab
    by_cases hxM : x ∈ line[ℝ, a, b]
    · have h3 := hline_through_x_cap3 a b hab hxM
      omega
    · by_cases hML : ∃ i : Fin k, line[ℝ, a, b] = line[ℝ, u i, v i]
      · obtain ⟨i, hMi⟩ := hML
        have hsub : S'.filter (fun p => p ∈ line[ℝ, a, b]) ⊆
            insert (q i) (S.filter (fun p => p ∈ line[ℝ, u i, v i])) := by
          intro p hp
          obtain ⟨hpS', hpM⟩ := Finset.mem_filter.mp hp
          rw [hMi] at hpM
          rcases Finset.mem_union.mp hpS' with hpS | hpN
          · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hpS, hpM⟩)
          · rcases Finset.mem_insert.mp hpN with rfl | hpQ
            · exact (hxM (hMi.symm ▸ hpM)).elim
            · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hpQ
              by_cases hij : i = j
              · rw [hij]; exact Finset.mem_insert_self _ _
              · exact (hq_not_other_L i j hij hpM).elim
        have h1 := Finset.card_le_card hsub
        have h2 := Finset.card_insert_le (q i) (S.filter (fun p => p ∈ line[ℝ, u i, v i]))
        have h3 := hL_cap i
        omega
      · push Not at hML
        by_cases hQM : (Qnew.filter (fun p => p ∈ line[ℝ, a, b])).Nonempty
        · obtain ⟨p₀, hp₀⟩ := hQM
          obtain ⟨hp₀Q, hp₀M⟩ := Finset.mem_filter.mp hp₀
          obtain ⟨i₀, _, rfl⟩ := Finset.mem_image.mp hp₀Q
          have hS1 : (S.filter (fun p => p ∈ line[ℝ, a, b])).card ≤ 1 := by
            by_contra hgt
            push Not at hgt
            obtain ⟨s₁, hs₁, s₂, hs₂, hne⟩ := Finset.one_lt_card.mp hgt
            obtain ⟨hs₁S, hs₁M⟩ := Finset.mem_filter.mp hs₁
            obtain ⟨hs₂S, hs₂M⟩ := Finset.mem_filter.mp hs₂
            have heq : line[ℝ, s₁, s₂] = line[ℝ, a, b] :=
              affineSpan_pair_eq_of_mem_of_mem_of_ne hs₁M hs₂M hne
            exact hq_not_line i₀ s₁ hs₁S s₂ hs₂S hne (heq.trans_ne (hML i₀)) (heq.symm ▸ hp₀M)
          have hQ2 : (Qnew.filter (fun p => p ∈ line[ℝ, a, b])).card ≤ 2 := by
            by_contra hgt
            push Not at hgt
            obtain ⟨W, hWsub, hW3⟩ := Finset.exists_subset_card_eq
              (show 3 ≤ (Qnew.filter (fun p => p ∈ line[ℝ, a, b])).card by omega)
            obtain ⟨p₁, p₂, p₃, hp12, hp13, hp23, rfl⟩ := Finset.card_eq_three.mp hW3
            have hm1 := Finset.mem_filter.mp (hWsub (Finset.mem_insert_self p₁ {p₂, p₃}))
            have hm2 := Finset.mem_filter.mp
              (hWsub (Finset.mem_insert_of_mem (Finset.mem_insert_self p₂ {p₃})))
            have hm3 := Finset.mem_filter.mp
              (hWsub (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                (Finset.mem_singleton_self p₃))))
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hm1.1
            obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hm2.1
            obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hm3.1
            have hij : i ≠ j := fun h => hp12 (by rw [h])
            have hjl : j ≠ l := fun h => hp23 (by rw [h])
            have hil : i ≠ l := fun h => hp13 (by rw [h])
            have hcol : Collinear ℝ ({q i, q j, q l} : Set ℝ²) := by
              apply (q11 a b).subset
              intro z hz
              simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
              rcases hz with rfl | rfl | rfl
              · exact hm1.2
              · exact hm2.2
              · exact hm3.2
            exact hq_noncol i j l hij hjl hil (q10 hcol)
          have hsub : S'.filter (fun p => p ∈ line[ℝ, a, b]) ⊆
              (S.filter (fun p => p ∈ line[ℝ, a, b])) ∪
                (Qnew.filter (fun p => p ∈ line[ℝ, a, b])) := by
            intro p hp
            obtain ⟨hpS', hpM⟩ := Finset.mem_filter.mp hp
            rcases Finset.mem_union.mp hpS' with hpS | hpN
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpS, hpM⟩)
            · rcases Finset.mem_insert.mp hpN with rfl | hpQ
              · exact (hxM hpM).elim
              · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hpQ, hpM⟩)
          have h1 := Finset.card_le_card hsub
          have h2 := Finset.card_union_le
            (S.filter (fun p => p ∈ line[ℝ, a, b]))
            (Qnew.filter (fun p => p ∈ line[ℝ, a, b]))
          omega
        · rw [Finset.not_nonempty_iff_eq_empty] at hQM
          have hsub : S'.filter (fun p => p ∈ line[ℝ, a, b]) ⊆
              S.filter (fun p => p ∈ line[ℝ, a, b]) := by
            intro p hp
            obtain ⟨hpS', hpM⟩ := Finset.mem_filter.mp hp
            rcases Finset.mem_union.mp hpS' with hpS | hpN
            · exact Finset.mem_filter.mpr ⟨hpS, hpM⟩
            · rcases Finset.mem_insert.mp hpN with rfl | hpQ
              · exact (hxM hpM).elim
              · have : p ∈ Qnew.filter (fun p => p ∈ line[ℝ, a, b]) :=
                  Finset.mem_filter.mpr ⟨hpQ, hpM⟩
                rw [hQM] at this
                exact (Finset.notMem_empty p this).elim
          exact (Finset.card_le_card hsub).trans (hnc a b hab)
  have hsec3 : ∀ s ∈ S, (S'.filter (fun p => p ∈ line[ℝ, s, x])).card ≤ 3 := by
    intro s hs
    have hsx : s ≠ x := fun h => hxS (h ▸ hs)
    exact hline_through_x_cap3 s x hsx (right_mem_affineSpan_pair ℝ s x)
  refine ⟨x, q, hxS, hxL, hq_not_S, hq_ne_x, hq_inj,
    fun i => ⟨hq_mem_sec i, hq_mem_L i, hsec_ne_L i⟩, hq_not_line, hScard, hnc', hsec3⟩

/-- Non-collinearity witness for the base triangle `c₀, c₁, c₂` using its centroid. -/
private lemma q41 {c₀ c₁ c₂ : ℝ²} (hnc : q6 c₀ c₁ c₂ ≠ 0) :
    let w : Fin 3 → ℝ² := ![c₀, c₁, c₂]
    let u : Fin 3 → ℝ² := ![c₁, c₀, c₀]
    let v : Fin 3 → ℝ² := ![c₂, c₂, c₁]
    ∀ i j l : Fin 3, i ≠ j → j ≠ l → i ≠ l →
      ∃ x₀ : ℝ², q19 (w i) (u i) (v i) x₀ ≠ 0 ∧
        q19 (w j) (u j) (v j) x₀ ≠ 0 ∧ q19 (w l) (u l) (v l) x₀ ≠ 0 ∧
        q6 (q20 (w i) (u i) (v i) x₀) (q20 (w j) (u j) (v j) x₀)
          (q20 (w l) (u l) (v l) x₀) ≠ 0 := by
  intro w u v i j l hij hjl hil
  let x₀ : ℝ² := (1 / 3 : ℝ) • (c₀ + c₁ + c₂)
  have hD0 : q19 c₀ c₁ c₂ x₀ = (2 / 3 : ℝ) * q6 c₀ c₁ c₂ := by
    unfold q19 q6 q5 x₀
    simp only [q2, q3, q4]
    ring
  have hD1 : q19 c₁ c₀ c₂ x₀ = -(2 / 3 : ℝ) * q6 c₀ c₁ c₂ := by
    unfold q19 q6 q5 x₀
    simp only [q2, q3, q4]
    ring
  have hD2 : q19 c₂ c₀ c₁ x₀ = (2 / 3 : ℝ) * q6 c₀ c₁ c₂ := by
    unfold q19 q6 q5 x₀
    simp only [q2, q3, q4]
    ring
  have hD0_ne : q19 c₀ c₁ c₂ x₀ ≠ 0 := by rw [hD0]; exact mul_ne_zero (by norm_num) hnc
  have hD1_ne : q19 c₁ c₀ c₂ x₀ ≠ 0 := by rw [hD1]; exact mul_ne_zero (by norm_num) hnc
  have hD2_ne : q19 c₂ c₀ c₁ x₀ ≠ 0 := by rw [hD2]; exact mul_ne_zero (by norm_num) hnc
  have hq0 : q20 c₀ c₁ c₂ x₀ = (1 / 2 : ℝ) • (c₁ + c₂) := by
    have hα : q18 c₀ c₁ c₂ = q6 c₀ c₁ c₂ := by
      unfold q18 q6 q5; simp only [q3]; ring
    unfold q20 x₀
    rw [hα, hD0]
    ext m
    simp only [q2, q3, q4]
    field_simp [hnc]
    ring
  have hq1 : q20 c₁ c₀ c₂ x₀ = (1 / 2 : ℝ) • (c₀ + c₂) := by
    have hα : q18 c₁ c₀ c₂ = -q6 c₀ c₁ c₂ := by
      unfold q18 q6 q5; simp only [q3]; ring
    unfold q20 x₀
    rw [hα, hD1]
    ext m
    simp only [q2, q3, q4]
    field_simp [hnc]
    ring
  have hq2 : q20 c₂ c₀ c₁ x₀ = (1 / 2 : ℝ) • (c₀ + c₁) := by
    have hα : q18 c₂ c₀ c₁ = q6 c₀ c₁ c₂ := by
      unfold q18 q6 q5; simp only [q3]; ring
    unfold q20 x₀
    rw [hα, hD2]
    ext m
    simp only [q2, q3, q4]
    field_simp [hnc]
    ring
  let m0 : ℝ² := (1 / 2 : ℝ) • (c₁ + c₂)
  let m1 : ℝ² := (1 / 2 : ℝ) • (c₀ + c₂)
  let m2 : ℝ² := (1 / 2 : ℝ) • (c₀ + c₁)
  have hm012 : q6 m0 m1 m2 ≠ 0 := by
    have h : q6 m0 m1 m2 = (1 / 4 : ℝ) * q6 c₀ c₁ c₂ := by
      unfold q6 q5 m0 m1 m2; simp only [q2, q3, q4]; ring
    rw [h]; exact mul_ne_zero (by norm_num) hnc
  have hm021 : q6 m0 m2 m1 ≠ 0 := by
    have h : q6 m0 m2 m1 = -(1 / 4 : ℝ) * q6 c₀ c₁ c₂ := by
      unfold q6 q5 m0 m1 m2; simp only [q2, q3, q4]; ring
    rw [h]; exact mul_ne_zero (by norm_num) hnc
  have hm102 : q6 m1 m0 m2 ≠ 0 := by
    have h : q6 m1 m0 m2 = -(1 / 4 : ℝ) * q6 c₀ c₁ c₂ := by
      unfold q6 q5 m0 m1 m2; simp only [q2, q3, q4]; ring
    rw [h]; exact mul_ne_zero (by norm_num) hnc
  have hm120 : q6 m1 m2 m0 ≠ 0 := by
    have h : q6 m1 m2 m0 = (1 / 4 : ℝ) * q6 c₀ c₁ c₂ := by
      unfold q6 q5 m0 m1 m2; simp only [q2, q3, q4]; ring
    rw [h]; exact mul_ne_zero (by norm_num) hnc
  have hm201 : q6 m2 m0 m1 ≠ 0 := by
    have h : q6 m2 m0 m1 = (1 / 4 : ℝ) * q6 c₀ c₁ c₂ := by
      unfold q6 q5 m0 m1 m2; simp only [q2, q3, q4]; ring
    rw [h]; exact mul_ne_zero (by norm_num) hnc
  have hm210 : q6 m2 m1 m0 ≠ 0 := by
    have h : q6 m2 m1 m0 = -(1 / 4 : ℝ) * q6 c₀ c₁ c₂ := by
      unfold q6 q5 m0 m1 m2; simp only [q2, q3, q4]; ring
    rw [h]; exact mul_ne_zero (by norm_num) hnc
  refine ⟨x₀, ?_⟩
  fin_cases i <;> fin_cases j <;> fin_cases l <;>
    first
    | exact (hij rfl).elim
    | exact (hjl rfl).elim
    | exact (hil rfl).elim
    | (dsimp [w, u, v]; rw [hq0, hq1, hq2])
  · exact ⟨hD0_ne, hD1_ne, hD2_ne, hm012⟩
  · exact ⟨hD0_ne, hD2_ne, hD1_ne, hm021⟩
  · exact ⟨hD1_ne, hD0_ne, hD2_ne, hm102⟩
  · exact ⟨hD1_ne, hD2_ne, hD0_ne, hm120⟩
  · exact ⟨hD2_ne, hD0_ne, hD1_ne, hm201⟩
  · exact ⟨hD2_ne, hD1_ne, hD0_ne, hm210⟩

/-- Non-collinearity witness when all `k` lines pass through a common apex `ck`
not lying on any line spanned by two of `w 0, ..., w (k-1)`. -/
private lemma q42 {k : ℕ} (w u : Fin k → ℝ²) (ck : ℝ²)
    (hw_inj : Function.Injective w)
    (huck : ∀ i, u i ≠ ck)
    (hw_notMem : ∀ i, w i ∉ line[ℝ, u i, ck])
    (hL_inj : ∀ i j, i ≠ j → line[ℝ, u i, ck] ≠ line[ℝ, u j, ck])
    (hck_not : ∀ j l : Fin k, j ≠ l → ck ∉ line[ℝ, w j, w l]) :
    ∀ i j l : Fin k, i ≠ j → j ≠ l → i ≠ l →
      ∃ x₀ : ℝ², q19 (w i) (u i) ck x₀ ≠ 0 ∧
        q19 (w j) (u j) ck x₀ ≠ 0 ∧ q19 (w l) (u l) ck x₀ ≠ 0 ∧
        q6 (q20 (w i) (u i) ck x₀) (q20 (w j) (u j) ck x₀)
          (q20 (w l) (u l) ck x₀) ≠ 0 := by
  intro i j l hij hjl hil
  have hslope : ∀ m : Fin k, i ≠ m → q5 (u i - ck) (ck - u m) ≠ 0 := by
    intro m him h0
    have h1 : q6 (u m) ck (u i) = 0 := by
      unfold q6
      unfold q5 at h0 ⊢
      simp only [q3] at h0 ⊢
      linarith
    have hui_mem : u i ∈ line[ℝ, u m, ck] := (q9 (huck m)).mpr h1
    exact hL_inj i m him
      (affineSpan_pair_eq_of_mem_of_mem_of_ne hui_mem (right_mem_affineSpan_pair ℝ (u m) ck)
        (huck i))
  have hSj : q5 (u i - ck) (ck - u j) ≠ 0 := hslope j hij
  have hSl : q5 (u i - ck) (ck - u l) ≠ 0 := hslope l hil
  let tj : ℝ := -q5 (ck - w j) (ck - u j) / q5 (u i - ck) (ck - u j)
  let tl : ℝ := -q5 (ck - w l) (ck - u l) / q5 (u i - ck) (ck - u l)
  let A_wl : ℝ := q6 (w j) (w l) ck
  let B_wl : ℝ := q5 (w l - w j) (u i - ck)
  let twl : ℝ := -A_wl / B_wl
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset ({0, tj, tl, twl} : Finset ℝ)
  have ht0 : t ≠ 0 := by intro h; exact ht (by simp [h])
  have htj : t ≠ tj := by intro h; exact ht (by simp [h])
  have htl : t ≠ tl := by intro h; exact ht (by simp [h])
  have htwl : t ≠ twl := by intro h; exact ht (by simp [h])
  let x₀ : ℝ² := ck + t • (u i - ck)
  have hx₀_mem_Li : x₀ ∈ line[ℝ, u i, ck] := by
    rw [q9 (huck i)]
    unfold q6 q5 x₀
    simp only [q2, q3, q4]
    ring
  have hself := q25 (huck i) (hw_notMem i) hx₀_mem_Li
  have hDi : q19 (w i) (u i) ck x₀ ≠ 0 := hself.1
  have hDj : q19 (w j) (u j) ck x₀ ≠ 0 := by
    have hlin : q19 (w j) (u j) ck x₀ =
        q5 (ck - w j) (ck - u j) + t * q5 (u i - ck) (ck - u j) := by
      unfold q19 q5 x₀
      simp only [q2, q3, q4]
      ring
    rw [hlin]
    intro h0
    apply htj
    dsimp only [tj]
    field_simp [hSj]
    linarith
  have hDl : q19 (w l) (u l) ck x₀ ≠ 0 := by
    have hlin : q19 (w l) (u l) ck x₀ =
        q5 (ck - w l) (ck - u l) + t * q5 (u i - ck) (ck - u l) := by
      unfold q19 q5 x₀
      simp only [q2, q3, q4]
      ring
    rw [hlin]
    intro h0
    apply htl
    dsimp only [tl]
    field_simp [hSl]
    linarith
  have hwjl_ne : w j ≠ w l := fun h => hjl (hw_inj h)
  have hx₀_not_wjl : x₀ ∉ line[ℝ, w j, w l] := by
    rw [q9 hwjl_ne]
    have hlin : q6 (w j) (w l) x₀ = A_wl + t * B_wl := by
      unfold A_wl B_wl q6 q5 x₀
      simp only [q2, q3, q4]
      ring
    rw [hlin]
    have hA_ne : A_wl ≠ 0 := fun h0 =>
      hck_not j l hjl ((q9 hwjl_ne).mpr h0)
    by_cases hB : B_wl = 0
    · rw [hB, mul_zero, add_zero]
      exact hA_ne
    · intro h0
      apply htwl
      dsimp only [twl]
      field_simp [hB]
      linarith
  have hx₀_ne_ck : x₀ ≠ ck := by
    intro h
    have hsub : x₀ - ck = 0 := sub_eq_zero.mpr h
    have hsmul : t • (u i - ck) = 0 := by
      simpa only [x₀, add_sub_cancel_left] using hsub
    rcases smul_eq_zero.mp hsmul with ht' | hu'
    · exact ht0 ht'
    · exact huck i (sub_eq_zero.mp hu')
  have hqj_ne : q20 (w j) (u j) ck x₀ ≠ x₀ := by
    intro heq
    have hx₀_mem_Lj : x₀ ∈ line[ℝ, u j, ck] := heq ▸ q23 (huck j) hDj
    have h1 : line[ℝ, x₀, ck] = line[ℝ, u i, ck] :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne hx₀_mem_Li
        (right_mem_affineSpan_pair ℝ (u i) ck) hx₀_ne_ck
    have h2 : line[ℝ, x₀, ck] = line[ℝ, u j, ck] :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne hx₀_mem_Lj
        (right_mem_affineSpan_pair ℝ (u j) ck) hx₀_ne_ck
    exact hL_inj i j hij (h1.symm.trans h2)
  have hql_ne : q20 (w l) (u l) ck x₀ ≠ x₀ := by
    intro heq
    have hx₀_mem_Ll : x₀ ∈ line[ℝ, u l, ck] := heq ▸ q23 (huck l) hDl
    have h1 : line[ℝ, x₀, ck] = line[ℝ, u i, ck] :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne hx₀_mem_Li
        (right_mem_affineSpan_pair ℝ (u i) ck) hx₀_ne_ck
    have h2 : line[ℝ, x₀, ck] = line[ℝ, u l, ck] :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne hx₀_mem_Ll
        (right_mem_affineSpan_pair ℝ (u l) ck) hx₀_ne_ck
    exact hL_inj i l hil (h1.symm.trans h2)
  refine ⟨x₀, hDi, hDj, hDl, ?_⟩
  rw [hself.2]
  intro hcol0
  have hql_on : q20 (w l) (u l) ck x₀ ∈ line[ℝ, x₀, q20 (w j) (u j) ck x₀] :=
    (q9 hqj_ne.symm).mpr hcol0
  have hline_jl : line[ℝ, x₀, q20 (w l) (u l) ck x₀] =
      line[ℝ, x₀, q20 (w j) (u j) ck x₀] :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne
      (left_mem_affineSpan_pair ℝ x₀ _) hql_on hql_ne.symm
  have hline_j : line[ℝ, x₀, q20 (w j) (u j) ck x₀] = line[ℝ, x₀, w j] :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne
      (left_mem_affineSpan_pair ℝ x₀ (w j)) (q22 (w j) (u j) ck x₀) hqj_ne.symm
  have hline_l : line[ℝ, x₀, q20 (w l) (u l) ck x₀] = line[ℝ, x₀, w l] :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne
      (left_mem_affineSpan_pair ℝ x₀ (w l)) (q22 (w l) (u l) ck x₀) hql_ne.symm
  have hww : line[ℝ, x₀, w l] = line[ℝ, x₀, w j] := hline_l.symm.trans (hline_jl.trans hline_j)
  have hwl_in : w l ∈ line[ℝ, x₀, w j] := hww ▸ right_mem_affineSpan_pair ℝ x₀ (w l)
  have hwj_in : w j ∈ line[ℝ, x₀, w j] := right_mem_affineSpan_pair ℝ x₀ (w j)
  have hline_ww : line[ℝ, w j, w l] = line[ℝ, x₀, w j] :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne hwj_in hwl_in hwjl_ne
  exact hx₀_not_wjl (hline_ww.symm ▸ left_mem_affineSpan_pair ℝ x₀ (w j))

/-- Inductive state after adding `k` new anchors `c 1, ..., c k` (with `c 0 ∈ B`)
and `k.choose 2` generated points to `(T, B)`. -/
private structure PadState (T B : Finset ℝ²) (k : ℕ) where
  S : Finset ℝ²
  A : Finset ℝ²
  c : Fin (k + 1) → ℝ²
  hnc : NonCollinearFor 5 (S : Set ℝ²)
  hAS : A ⊆ S
  hTS : T ⊆ S
  hBA : B ⊆ A
  hgen : ∀ p ∈ S, p ∈ A ∨ ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, ∃ d ∈ A,
    a ≠ b ∧ c ≠ d ∧ line[ℝ, a, b] ≠ line[ℝ, c, d] ∧
    p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d]
  hAcard : A.card = B.card + k
  hScard : S.card = T.card + (k + 1).choose 2
  h4 : linesWithPointsFor 4 (T : Set ℝ²) ⊆ linesWithPointsFor 4 (S : Set ℝ²)
  hc_inj : Function.Injective c
  hc_mem : ∀ i, c i ∈ A
  hck_not_prev : ∀ i j : Fin k, i ≠ j →
    c ⟨k, Nat.lt_succ_self k⟩ ∉ line[ℝ, c ⟨i.1, Nat.lt_succ_of_lt i.2⟩,
      c ⟨j.1, Nat.lt_succ_of_lt j.2⟩]
  hck_sec_cap : ∀ i : Fin k,
    (S.filter (fun p => p ∈ line[ℝ, c ⟨i.1, Nat.lt_succ_of_lt i.2⟩,
      c ⟨k, Nat.lt_succ_self k⟩])).card ≤ 3
  hck_not_T : ∀ t₁ ∈ T, ∀ t₂ ∈ T, t₁ ≠ t₂ →
    c ⟨k, Nat.lt_succ_self k⟩ ∉ line[ℝ, t₁, t₂]

/-- Base case `k = 3`: add two generic anchors `c₁, c₂`, then apply the master step
to triangle `c₀, c₁, c₂` to add `c₃` and its 3 generated intersections. -/
private lemma q43 {T B : Finset ℝ²}
    (hTpos : 0 < T.card) (hnc : NonCollinearFor 5 (T : Set ℝ²)) (hBT : B ⊆ T)
    (hgen : ∀ p ∈ T, p ∈ B ∨ ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
      a ≠ b ∧ c ≠ d ∧ line[ℝ, a, b] ≠ line[ℝ, c, d] ∧
      p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d]) :
    Nonempty (PadState T B 3) := by
  have hBne : B.Nonempty := by
    obtain ⟨p, hp⟩ := Finset.card_pos.mp hTpos
    rcases hgen p hp with hpB | ⟨a, haB, _⟩
    · exact ⟨p, hpB⟩
    · exact ⟨a, haB⟩
  obtain ⟨c₀, hc₀B⟩ := hBne
  have hc₀T : c₀ ∈ T := hBT hc₀B
  obtain ⟨c₁, hc₁T, hc₁L⟩ := q38 T
  have hstep1 := q39 hnc hc₁L
  let S₁ : Finset ℝ² := insert c₁ T
  let A₁ : Finset ℝ² := insert c₁ B
  obtain ⟨c₂, hc₂S₁, hc₂L⟩ := q38 S₁
  have hstep2 := q39 hstep1.1 hc₂L
  let S₂ : Finset ℝ² := insert c₂ S₁
  let A₂ : Finset ℝ² := insert c₂ A₁
  have hc₀_ne_c₁ : c₀ ≠ c₁ := fun h => hc₁T (h ▸ hc₀T)
  have hc₀S₁ : c₀ ∈ S₁ := Finset.mem_insert_of_mem hc₀T
  have hc₁S₁ : c₁ ∈ S₁ := Finset.mem_insert_self c₁ T
  have hc₂_not_01 : c₂ ∉ line[ℝ, c₀, c₁] := hc₂L c₀ hc₀S₁ c₁ hc₁S₁ hc₀_ne_c₁
  have hor012 : q6 c₀ c₁ c₂ ≠ 0 := fun h0 =>
    hc₂_not_01 ((q9 hc₀_ne_c₁).mpr h0)
  have hc₀_ne_c₂ : c₀ ≠ c₂ := fun h => hc₂S₁ (h ▸ hc₀S₁)
  have hc₁_ne_c₂ : c₁ ≠ c₂ := fun h => hc₂S₁ (h ▸ hc₁S₁)
  let w : Fin 3 → ℝ² := ![c₀, c₁, c₂]
  let u : Fin 3 → ℝ² := ![c₁, c₀, c₀]
  let v : Fin 3 → ℝ² := ![c₂, c₂, c₁]
  have hw_mem : ∀ i : Fin 3, w i ∈ S₂ := by
    intro i; fin_cases i
    · exact Finset.mem_insert_of_mem hc₀S₁
    · exact Finset.mem_insert_of_mem hc₁S₁
    · exact Finset.mem_insert_self c₂ S₁
  have hw_inj : Function.Injective w := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp [w] at h ⊢ <;>
      first | exact (hc₀_ne_c₁ h).elim | exact (hc₀_ne_c₁ h.symm).elim
            | exact (hc₀_ne_c₂ h).elim | exact (hc₀_ne_c₂ h.symm).elim
            | exact (hc₁_ne_c₂ h).elim | exact (hc₁_ne_c₂ h.symm).elim
  have hu_mem : ∀ i : Fin 3, u i ∈ S₂ := by
    intro i; fin_cases i
    · exact Finset.mem_insert_of_mem hc₁S₁
    · exact Finset.mem_insert_of_mem hc₀S₁
    · exact Finset.mem_insert_of_mem hc₀S₁
  have hv_mem : ∀ i : Fin 3, v i ∈ S₂ := by
    intro i; fin_cases i
    · exact Finset.mem_insert_self c₂ S₁
    · exact Finset.mem_insert_self c₂ S₁
    · exact Finset.mem_insert_of_mem hc₁S₁
  have huv : ∀ i : Fin 3, u i ≠ v i := by
    intro i; fin_cases i
    · exact hc₁_ne_c₂
    · exact hc₀_ne_c₂
    · exact hc₀_ne_c₁
  have hw_notMem : ∀ i : Fin 3, w i ∉ line[ℝ, u i, v i] := by
    intro i; fin_cases i
    · intro h
      have h0 : q6 c₁ c₂ c₀ = 0 := (q9 hc₁_ne_c₂).mp h
      exact hor012 (by unfold q6 q5 at h0 ⊢; simp only [q3] at h0 ⊢; linarith)
    · intro h
      have h0 : q6 c₀ c₂ c₁ = 0 := (q9 hc₀_ne_c₂).mp h
      exact hor012 (by unfold q6 q5 at h0 ⊢; simp only [q3] at h0 ⊢; linarith)
    · exact hc₂_not_01
  have hL_inj : ∀ i j : Fin 3, i ≠ j → line[ℝ, u i, v i] ≠ line[ℝ, u j, v j] := by
    intro i j hij heq
    fin_cases i <;> fin_cases j <;> simp at hij heq
    · exact hw_notMem 1 (heq ▸ left_mem_affineSpan_pair ℝ c₁ c₂)
    · exact hw_notMem 2 (heq ▸ right_mem_affineSpan_pair ℝ c₁ c₂)
    · exact hw_notMem 0 (heq ▸ left_mem_affineSpan_pair ℝ c₀ c₂)
    · exact hw_notMem 2 (heq ▸ right_mem_affineSpan_pair ℝ c₀ c₂)
    · exact hw_notMem 0 (heq ▸ left_mem_affineSpan_pair ℝ c₀ c₁)
    · exact hw_notMem 1 (heq ▸ right_mem_affineSpan_pair ℝ c₀ c₁)
  have hL_cap : ∀ i : Fin 3, (S₂.filter (fun p => p ∈ line[ℝ, u i, v i])).card ≤ 3 := by
    intro i; fin_cases i
    · exact (hstep2.2.1 c₁ hc₁S₁).trans (by omega)
    · exact (hstep2.2.1 c₀ hc₀S₁).trans (by omega)
    · have hfilt : S₂.filter (fun p => p ∈ line[ℝ, c₀, c₁]) =
          S₁.filter (fun p => p ∈ line[ℝ, c₀, c₁]) := by
        rw [Finset.filter_insert, if_neg hc₂_not_01]
      change (S₂.filter (fun p => p ∈ line[ℝ, c₀, c₁])).card ≤ 3
      rw [hfilt]
      exact (hstep1.2.1 c₀ hc₀T).trans (by omega)
  obtain ⟨c₃, q, hc₃S₂, hc₃L, _, _, _, hq_spec, hq_not_line, hScard3, hnc3, hsec3⟩ :=
    q40 hstep2.1 (by omega) w u v hw_mem hw_inj hu_mem hv_mem huv
      hw_notMem hL_inj hL_cap (q41 hor012)
  let Qnew : Finset ℝ² := Finset.univ.image q
  let S₃ : Finset ℝ² := S₂ ∪ insert c₃ Qnew
  let A₃ : Finset ℝ² := insert c₃ A₂
  have hTS₁ : T ⊆ S₁ := Finset.subset_insert c₁ T
  have hS₁S₂ : S₁ ⊆ S₂ := Finset.subset_insert c₂ S₁
  have hTS₂ : T ⊆ S₂ := hTS₁.trans hS₁S₂
  have hTS₃ : T ⊆ S₃ := hTS₂.trans Finset.subset_union_left
  have hBA₁ : B ⊆ A₁ := Finset.subset_insert c₁ B
  have hA₁A₂ : A₁ ⊆ A₂ := Finset.subset_insert c₂ A₁
  have hBA₃ : B ⊆ A₃ := (hBA₁.trans hA₁A₂).trans (Finset.subset_insert c₃ A₂)
  have hA₁S₁ : A₁ ⊆ S₁ := Finset.insert_subset_insert c₁ hBT
  have hA₂S₂ : A₂ ⊆ S₂ := Finset.insert_subset_insert c₂ hA₁S₁
  have hA₃S₃ : A₃ ⊆ S₃ := by
    intro p hp
    rcases Finset.mem_insert.mp hp with hpEq | hpA₂
    · rw [hpEq]
      exact Finset.mem_union_right _ (Finset.mem_insert_self c₃ _)
    · exact Finset.mem_union_left _ (hA₂S₂ hpA₂)
  have hc₁B : c₁ ∉ B := fun h => hc₁T (hBT h)
  have hc₂A₁ : c₂ ∉ A₁ := fun h => hc₂S₁ (hA₁S₁ h)
  have hc₃A₂ : c₃ ∉ A₂ := fun h => hc₃S₂ (hA₂S₂ h)
  have hA₃card : A₃.card = B.card + 3 := by
    rw [Finset.card_insert_of_notMem hc₃A₂, Finset.card_insert_of_notMem hc₂A₁,
      Finset.card_insert_of_notMem hc₁B]
  have hS₃card : S₃.card = T.card + (3 + 1).choose 2 := by
    have hS₂card : S₂.card = T.card + 2 := by
      rw [Finset.card_insert_of_notMem hc₂S₁, Finset.card_insert_of_notMem hc₁T]
    have hch : (3 + 1).choose 2 = 6 := by decide
    rw [hScard3, hS₂card, hch]
  have hgen₃ : ∀ p ∈ S₃, p ∈ A₃ ∨ ∃ a ∈ A₃, ∃ b ∈ A₃, ∃ c ∈ A₃, ∃ d ∈ A₃,
      a ≠ b ∧ c ≠ d ∧ line[ℝ, a, b] ≠ line[ℝ, c, d] ∧
      p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d] := by
    intro p hp
    rcases Finset.mem_union.mp hp with hpS₂ | hpN
    · rcases Finset.mem_insert.mp hpS₂ with hpEq | hpS₁
      · rw [hpEq]
        exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_insert_self c₂ A₁))
      · rcases Finset.mem_insert.mp hpS₁ with hpEq | hpT
        · rw [hpEq]
          exact Or.inl (Finset.mem_insert_of_mem
            (Finset.mem_insert_of_mem (Finset.mem_insert_self c₁ B)))
        · rcases hgen p hpT with hpB | ⟨a, haB, b, hbB, c, hcB, d, hdB, hrest⟩
          · exact Or.inl (hBA₃ hpB)
          · exact Or.inr ⟨a, hBA₃ haB, b, hBA₃ hbB, c, hBA₃ hcB, d, hBA₃ hdB, hrest⟩
    · rcases Finset.mem_insert.mp hpN with hpEq | hpQ
      · rw [hpEq]
        exact Or.inl (Finset.mem_insert_self c₃ A₂)
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hpQ
        have hwA : w i ∈ A₃ := by
          fin_cases i
          · exact hBA₃ hc₀B
          · exact Finset.mem_insert_of_mem
              (Finset.mem_insert_of_mem (Finset.mem_insert_self c₁ B))
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_self c₂ A₁)
        have huA : u i ∈ A₃ := by
          fin_cases i
          · exact Finset.mem_insert_of_mem
              (Finset.mem_insert_of_mem (Finset.mem_insert_self c₁ B))
          · exact hBA₃ hc₀B
          · exact hBA₃ hc₀B
        have hvA : v i ∈ A₃ := by
          fin_cases i
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_self c₂ A₁)
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_self c₂ A₁)
          · exact Finset.mem_insert_of_mem
              (Finset.mem_insert_of_mem (Finset.mem_insert_self c₁ B))
        have hspec := hq_spec i
        exact Or.inr ⟨c₃, Finset.mem_insert_self c₃ A₂, w i, hwA, u i, huA, v i, hvA,
          fun h => hc₃S₂ (h ▸ hw_mem i), huv i, hspec.2.2, hspec.1, hspec.2.1⟩
  have hT_ne_L : ∀ i : Fin 3, ∀ t₁ ∈ T, ∀ t₂ ∈ T, t₁ ≠ t₂ →
      line[ℝ, t₁, t₂] ≠ line[ℝ, u i, v i] := by
    intro i t₁ ht₁ t₂ ht₂ hne heq
    fin_cases i
    · exact hc₁L t₁ ht₁ t₂ ht₂ hne (heq.symm ▸ left_mem_affineSpan_pair ℝ c₁ c₂)
    · exact hc₂L t₁ (hTS₁ ht₁) t₂ (hTS₁ ht₂) hne (heq.symm ▸ right_mem_affineSpan_pair ℝ c₀ c₂)
    · exact hc₁L t₁ ht₁ t₂ ht₂ hne (heq.symm ▸ right_mem_affineSpan_pair ℝ c₀ c₁)
  have h4_3 : linesWithPointsFor 4 (T : Set ℝ²) ⊆ linesWithPointsFor 4 (S₃ : Set ℝ²) := by
    intro L hL
    have hL2 : L ∈ linesWithPointsFor 4 (S₂ : Set ℝ²) := hstep2.2.2 (hstep1.2.2 hL)
    obtain ⟨⟨t₁, ht₁, t₂, ht₂, ht12, rfl⟩, _⟩ := hL
    refine ⟨⟨t₁, Finset.mem_coe.mpr (hTS₃ ht₁), t₂, Finset.mem_coe.mpr (hTS₃ ht₂), ht12, rfl⟩, ?_⟩
    have heq : (line[ℝ, t₁, t₂] : Set ℝ²) ∩ (S₃ : Set ℝ²) =
        (line[ℝ, t₁, t₂] : Set ℝ²) ∩ (S₂ : Set ℝ²) := by
      ext z
      simp only [Set.mem_inter_iff, Finset.mem_coe, S₃, Finset.mem_union, Finset.mem_insert]
      constructor
      · rintro ⟨hzL, hzS₂ | rfl | hzQ⟩
        · exact ⟨hzL, hzS₂⟩
        · exact (hc₃L t₁ (hTS₂ ht₁) t₂ (hTS₂ ht₂) ht12 hzL).elim
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hzQ
          exact (hq_not_line i t₁ (hTS₂ ht₁) t₂ (hTS₂ ht₂) ht12
            (hT_ne_L i t₁ ht₁ t₂ ht₂ ht12) hzL).elim
      · rintro ⟨hzL, hzS₂⟩
        exact ⟨hzL, Or.inl hzS₂⟩
    rw [heq]
    exact hL2.2
  let c : Fin 4 → ℝ² := ![c₀, c₁, c₂, c₃]
  have hc_inj : Function.Injective c := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp [c] at h ⊢ <;>
      first | exact (hc₀_ne_c₁ h).elim | exact (hc₀_ne_c₁ h.symm).elim
            | exact (hc₀_ne_c₂ h).elim | exact (hc₀_ne_c₂ h.symm).elim
            | exact (hc₁_ne_c₂ h).elim | exact (hc₁_ne_c₂ h.symm).elim
            | exact (hc₃S₂ (h ▸ hw_mem 0)).elim | exact (hc₃S₂ (h.symm ▸ hw_mem 0)).elim
            | exact (hc₃S₂ (h ▸ hw_mem 1)).elim | exact (hc₃S₂ (h.symm ▸ hw_mem 1)).elim
            | exact (hc₃S₂ (h ▸ hw_mem 2)).elim | exact (hc₃S₂ (h.symm ▸ hw_mem 2)).elim
  have hc_mem : ∀ i : Fin 4, c i ∈ A₃ := by
    intro i; fin_cases i
    · exact hBA₃ hc₀B
    · exact Finset.mem_insert_of_mem
        (Finset.mem_insert_of_mem (Finset.mem_insert_self c₁ B))
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_self c₂ A₁)
    · exact Finset.mem_insert_self c₃ A₂
  refine ⟨⟨S₃, A₃, c, hnc3, hA₃S₃, hTS₃, hBA₃, hgen₃, hA₃card, hS₃card, h4_3,
    hc_inj, hc_mem, ?_, ?_, ?_⟩⟩
  · intro i j hij
    have hci : c ⟨i.1, Nat.lt_succ_of_lt i.2⟩ = w i := by fin_cases i <;> rfl
    have hcj : c ⟨j.1, Nat.lt_succ_of_lt j.2⟩ = w j := by fin_cases j <;> rfl
    rw [hci, hcj]
    exact hc₃L (w i) (hw_mem i) (w j) (hw_mem j) (fun h => hij (hw_inj h))
  · intro i
    have hci : c ⟨i.1, Nat.lt_succ_of_lt i.2⟩ = w i := by fin_cases i <;> rfl
    rw [hci]
    exact hsec3 (w i) (hw_mem i)
  · intro t₁ ht₁ t₂ ht₂ ht12
    exact hc₃L t₁ (hTS₂ ht₁) t₂ (hTS₂ ht₂) ht12

/-- Inductive step `k → k + 1` for `k ≥ 3`: pair each anchor `c i` (`i ∈ Fin k`)
with the free secant `line[ℝ, c_{(i+1) % k}, c_k]`. -/
private lemma q44 {T B : Finset ℝ²} {k : ℕ} (hk : 3 ≤ k)
    (st : PadState T B k) : Nonempty (PadState T B (k + 1)) := by
  let ck : ℝ² := st.c ⟨k, Nat.lt_succ_self k⟩
  let w : Fin k → ℝ² := fun i => st.c ⟨i.1, Nat.lt_succ_of_lt i.2⟩
  let nxt : Fin k → Fin k := fun i => ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩
  let u : Fin k → ℝ² := fun i => w (nxt i)
  let v : Fin k → ℝ² := fun _ => ck
  have hnxt_inj : Function.Injective nxt := by
    intro i j h
    have hmod : (i.1 + 1) % k = (j.1 + 1) % k := congrArg Fin.val h
    ext
    have hi := i.2
    have hj := j.2
    by_cases hi1 : i.1 + 1 = k <;> by_cases hj1 : j.1 + 1 = k
    · omega
    · rw [hi1, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hmod; omega
    · rw [hj1, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hmod; omega
    · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod; omega
  have hnxt_ne : ∀ i : Fin k, nxt i ≠ i := by
    intro i h
    have hmod : (i.1 + 1) % k = i.1 := congrArg Fin.val h
    have hi := i.2
    by_cases hi1 : i.1 + 1 = k
    · rw [hi1, Nat.mod_self] at hmod; omega
    · rw [Nat.mod_eq_of_lt (by omega)] at hmod; omega
  have hw_inj : Function.Injective w := by
    intro i j h
    have heq := st.hc_inj h
    exact Fin.ext (by simpa using congrArg Fin.val heq)
  have hw_memA : ∀ i : Fin k, w i ∈ st.A := fun i => st.hc_mem _
  have hw_mem : ∀ i : Fin k, w i ∈ st.S := fun i => st.hAS (hw_memA i)
  have hu_memA : ∀ i : Fin k, u i ∈ st.A := fun i => hw_memA (nxt i)
  have hu_mem : ∀ i : Fin k, u i ∈ st.S := fun i => st.hAS (hu_memA i)
  have hck_memA : ck ∈ st.A := st.hc_mem _
  have hck_mem : ck ∈ st.S := st.hAS hck_memA
  have huv : ∀ i : Fin k, u i ≠ ck := by
    intro i h
    have heq : (⟨(nxt i).1, Nat.lt_succ_of_lt (nxt i).2⟩ : Fin (k + 1)) =
        ⟨k, Nat.lt_succ_self k⟩ := st.hc_inj h
    have hval : (nxt i).1 = k := congrArg Fin.val heq
    exact (Nat.ne_of_lt (nxt i).2) hval
  have hw_notMem : ∀ i : Fin k, w i ∉ line[ℝ, u i, ck] := by
    intro i hmem
    have hne : w i ≠ u i := fun h => hnxt_ne i (hw_inj h).symm
    have heq : line[ℝ, w i, u i] = line[ℝ, u i, ck] :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne hmem (left_mem_affineSpan_pair ℝ (u i) ck) hne
    exact st.hck_not_prev i (nxt i) (hnxt_ne i).symm
      (heq.symm ▸ right_mem_affineSpan_pair ℝ (u i) ck)
  have hL_inj : ∀ i j : Fin k, i ≠ j → line[ℝ, u i, ck] ≠ line[ℝ, u j, ck] := by
    intro i j hij heq
    have hne : nxt i ≠ nxt j := fun h => hij (hnxt_inj h)
    have hu_ne : u i ≠ u j := fun h => hne (hw_inj h)
    have hui_in : u i ∈ line[ℝ, u j, ck] := heq ▸ left_mem_affineSpan_pair ℝ (u i) ck
    have hline : line[ℝ, u i, u j] = line[ℝ, u j, ck] :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne hui_in (left_mem_affineSpan_pair ℝ (u j) ck) hu_ne
    exact st.hck_not_prev (nxt i) (nxt j) hne
      (hline.symm ▸ right_mem_affineSpan_pair ℝ (u j) ck)
  have hL_cap : ∀ i : Fin k, (st.S.filter (fun p => p ∈ line[ℝ, u i, ck])).card ≤ 3 :=
    fun i => st.hck_sec_cap (nxt i)
  have hcol_wit := q42 w u ck hw_inj huv hw_notMem hL_inj st.hck_not_prev
  obtain ⟨ck1, q, hck1S, hck1L, _, _, _, hq_spec, hq_not_line, hScard', hnc', hsec3⟩ :=
    q40 st.hnc (by omega) w u v hw_mem hw_inj hu_mem
      (fun _ => hck_mem) huv hw_notMem hL_inj hL_cap hcol_wit
  let Qnew : Finset ℝ² := Finset.univ.image q
  let S' : Finset ℝ² := st.S ∪ insert ck1 Qnew
  let A' : Finset ℝ² := insert ck1 st.A
  have hSS' : st.S ⊆ S' := Finset.subset_union_left
  have hTS' : T ⊆ S' := st.hTS.trans hSS'
  have hAA' : st.A ⊆ A' := Finset.subset_insert ck1 st.A
  have hBA' : B ⊆ A' := st.hBA.trans hAA'
  have hA'S' : A' ⊆ S' := by
    intro p hp
    rcases Finset.mem_insert.mp hp with hpEq | hpA
    · rw [hpEq]
      exact Finset.mem_union_right _ (Finset.mem_insert_self ck1 _)
    · exact hSS' (st.hAS hpA)
  have hck1A : ck1 ∉ st.A := fun h => hck1S (st.hAS h)
  have hA'card : A'.card = B.card + (k + 1) := by
    rw [Finset.card_insert_of_notMem hck1A, st.hAcard]
    omega
  have hS'card : S'.card = T.card + (k + 1 + 1).choose 2 := by
    have hch : (k + 1 + 1).choose 2 = (k + 1).choose 2 + (k + 1) := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right]
      ring
    rw [hScard', st.hScard, hch]
    omega
  have hgen' : ∀ p ∈ S', p ∈ A' ∨ ∃ a ∈ A', ∃ b ∈ A', ∃ c ∈ A', ∃ d ∈ A',
      a ≠ b ∧ c ≠ d ∧ line[ℝ, a, b] ≠ line[ℝ, c, d] ∧
      p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d] := by
    intro p hp
    rcases Finset.mem_union.mp hp with hpS | hpN
    · rcases st.hgen p hpS with hpA | ⟨a, ha, b, hb, c, hc, d, hd, hrest⟩
      · exact Or.inl (hAA' hpA)
      · exact Or.inr ⟨a, hAA' ha, b, hAA' hb, c, hAA' hc, d, hAA' hd, hrest⟩
    · rcases Finset.mem_insert.mp hpN with hpEq | hpQ
      · rw [hpEq]
        exact Or.inl (Finset.mem_insert_self ck1 st.A)
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hpQ
        have hspec := hq_spec i
        exact Or.inr ⟨ck1, Finset.mem_insert_self ck1 st.A, w i, hAA' (hw_memA i),
          u i, hAA' (hu_memA i), ck, hAA' hck_memA,
          fun h => hck1S (h ▸ hw_mem i), huv i, hspec.2.2, hspec.1, hspec.2.1⟩
  have h4' : linesWithPointsFor 4 (T : Set ℝ²) ⊆ linesWithPointsFor 4 (S' : Set ℝ²) := by
    intro L hL
    have hLS : L ∈ linesWithPointsFor 4 (st.S : Set ℝ²) := st.h4 hL
    obtain ⟨⟨t₁, ht₁, t₂, ht₂, ht12, rfl⟩, _⟩ := hL
    refine ⟨⟨t₁, Finset.mem_coe.mpr (hTS' ht₁), t₂, Finset.mem_coe.mpr (hTS' ht₂), ht12, rfl⟩, ?_⟩
    have heq : (line[ℝ, t₁, t₂] : Set ℝ²) ∩ (S' : Set ℝ²) =
        (line[ℝ, t₁, t₂] : Set ℝ²) ∩ (st.S : Set ℝ²) := by
      ext z
      simp only [Set.mem_inter_iff, Finset.mem_coe, S', Finset.mem_union, Finset.mem_insert]
      constructor
      · rintro ⟨hzL, hzS | rfl | hzQ⟩
        · exact ⟨hzL, hzS⟩
        · exact (hck1L t₁ (st.hTS ht₁) t₂ (st.hTS ht₂) ht12 hzL).elim
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hzQ
          have hneL : line[ℝ, t₁, t₂] ≠ line[ℝ, u i, ck] := fun heqL =>
            st.hck_not_T t₁ ht₁ t₂ ht₂ ht12 (heqL.symm ▸ right_mem_affineSpan_pair ℝ (u i) ck)
          exact (hq_not_line i t₁ (st.hTS ht₁) t₂ (st.hTS ht₂) ht12 hneL hzL).elim
      · rintro ⟨hzL, hzS⟩
        exact ⟨hzL, Or.inl hzS⟩
    rw [heq]
    exact hLS.2
  let c' : Fin (k + 2) → ℝ² := fun i =>
    if h : i.1 < k + 1 then st.c ⟨i.1, h⟩ else ck1
  have hc'_last : c' ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ = ck1 := by
    simp [c']
  have hc'_lt : ∀ i : Fin (k + 1), c' ⟨i.1, Nat.lt_succ_of_lt i.2⟩ = st.c i := by
    intro i
    simp only [c', dif_pos i.2]
  have hc'_inj : Function.Injective c' := by
    intro i j h
    by_cases hi : i.1 < k + 1 <;> by_cases hj : j.1 < k + 1
    · simp only [c', dif_pos hi, dif_pos hj] at h
      exact Fin.ext (by simpa using congrArg Fin.val (st.hc_inj h))
    · simp only [c', dif_pos hi, dif_neg hj] at h
      exact (hck1S (h ▸ st.hAS (st.hc_mem _))).elim
    · simp only [c', dif_neg hi, dif_pos hj] at h
      exact (hck1S (h.symm ▸ st.hAS (st.hc_mem _))).elim
    · exact Fin.ext (by omega)
  have hc'_mem : ∀ i : Fin (k + 2), c' i ∈ A' := by
    intro i
    by_cases hi : i.1 < k + 1
    · simp only [c', dif_pos hi]
      exact hAA' (st.hc_mem _)
    · simp only [c', dif_neg hi]
      exact Finset.mem_insert_self ck1 st.A
  refine ⟨⟨S', A', c', hnc', hA'S', hTS', hBA', hgen', hA'card, hS'card, h4',
    hc'_inj, hc'_mem, ?_, ?_, ?_⟩⟩
  · intro i j hij
    rw [hc'_last, hc'_lt i, hc'_lt j]
    exact hck1L (st.c i) (st.hAS (st.hc_mem i)) (st.c j) (st.hAS (st.hc_mem j))
      (fun h => hij (st.hc_inj h))
  · intro i
    rw [hc'_last, hc'_lt i]
    exact hsec3 (st.c i) (st.hAS (st.hc_mem i))
  · intro t₁ ht₁ t₂ ht₂ ht12
    rw [hc'_last]
    exact hck1L t₁ (st.hTS ht₁) t₂ (st.hTS ht₂) ht12

private lemma q45 {T B : Finset ℝ²}
    (hTpos : 0 < T.card) (hnc : NonCollinearFor 5 (T : Set ℝ²)) (hBT : B ⊆ T)
    (hgen : ∀ p ∈ T, p ∈ B ∨ ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
      a ≠ b ∧ c ≠ d ∧ line[ℝ, a, b] ≠ line[ℝ, c, d] ∧
      p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d])
    (n : ℕ) : Nonempty (PadState T B (3 + n)) := by
  induction n with
  | zero => exact q43 hTpos hnc hBT hgen
  | succ n ih =>
    obtain ⟨st⟩ := ih
    exact q44 (Nat.le_add_right 3 n) st

end

end Erdos101PaddingH1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R7.H1 := by
  intro T B hTpos hnc hBT hgen
  have hBpos : 0 < B.card := by
    obtain ⟨p, hp⟩ := Finset.card_pos.mp hTpos
    rcases hgen p hp with hpB | ⟨a, haB, _⟩
    · exact Finset.card_pos.mpr ⟨p, hpB⟩
    · exact Finset.card_pos.mpr ⟨a, haB⟩
  have hm3 : 3 ≤ 5 * B.card := by omega
  obtain ⟨st⟩ := Erdos101PaddingH1.q45 hTpos hnc hBT hgen (5 * B.card - 3)
  have hkm : 3 + (5 * B.card - 3) = 5 * B.card := by omega
  refine ⟨st.S, st.A, st.hnc, st.hAS, st.hgen, ?_, ?_, ?_⟩
  · rw [st.hAcard, hkm]
    omega
  · rw [st.hScard, hkm]
  · exact Set.ncard_le_ncard st.h4 (Erdos101PaddingH1.q13 st.S)
