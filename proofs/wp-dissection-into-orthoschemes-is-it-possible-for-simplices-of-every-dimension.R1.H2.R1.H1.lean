import OMAReductions.R_wp_dissection_into_orthoschemes_is_it_possible_for_simplices_of_every_dimension_R1_H2_R1

-- Proof of step wp-dissection-into-orthoschemes-is-it-possible-for-simplices-of-every-dimension.R1.H2.R1.H1
-- Coxeter's (d + 1)! Barycentric Subdivision Orthoscheme Dissection Theorem for Regular d-Simplices

/-!
Complete `0`-`sorry` proof of `H1` of
`wp-dissection-into-orthoschemes-is-it-possible-for-simplices-of-every-dimension.R1.H2.R1`:
every regular `d`-simplex in `ℝ^d` (`6 ≤ d`, and in fact every `d : ℕ`) dissects into
`k = (d + 1)!` congruent orthoschemes via barycentric subdivision indexed by permutations
`σ : Equiv.Perm (Fin (d + 1))`.

Proof architecture:
1. Barycentric Subdivision Simplices (`baryWeight`, `baryVertex`):
   For each permutation `σ : Equiv.Perm (Fin (d + 1))` and `m : Fin (d + 1)`, the `m`-th vertex
   `baryVertex v σ m` is the centroid of `{v (σ 0), …, v (σ m)}`.
2. Orthoscheme Property (`isOrthoscheme_barycentric_regular`):
   - Consecutive differences equal `((i + 1)(i + 2))⁻¹ • baryDiffVec v σ i`, which are nonzero by
     `AffineIndependent ℝ v`.
   - For `i < j`, expanding both `baryDiffVec` vectors into sums of vertex differences and applying
     the four-point polarization identity
     `2 ⟪a - b, c - w⟫ = ‖a - w‖² + ‖b - c‖² - ‖a - c‖² - ‖b - w‖²` cancels all uniform edge
     lengths `r²`, leaving `-r² + r² = 0`.
3. Exact Union (`barycentric_iUnion_eq_convexHull`):
   - Each barycentric piece lies in `convexHull ℝ (Set.range v)` by convexity.
   - Conversely, sorting negated barycentric coordinates `-B.coord i x` via `Tuple.sort` and
     applying downward summation by parts expresses `x` as a convex combination of `baryVertex v σ`.
4. Pairwise Disjoint Open Interiors (`disjoint_interior_barycentric`):
   - Along `baryVertex v σ`, `k ↦ B.coord (σ k) z` is antitone on the piece (`convexHull_min`) and
     strictly antitone on its open interior (by small ball perturbation along `v (σ k₁) - v (σ k₂)`).
   - `Tuple.unique_antitone` plus injectivity of `StrictAnti` forces `σ₁ = σ₂` on any shared
     interior point.
-/

open OMA.S_wp_dissection_into_orthoschemes_is_it_possible_for_simplices_of_every_dimension

private noncomputable def baryWeight {d : ℕ} (m l : Fin (d + 1)) : ℝ :=
  if l.1 ≤ m.1 then ((m.1 + 1 : ℝ)⁻¹) else 0

private noncomputable def baryVertex {d : ℕ}
    (v : Fin (d + 1) → EuclideanSpace ℝ (Fin d))
    (σ : Equiv.Perm (Fin (d + 1))) (m : Fin (d + 1)) : EuclideanSpace ℝ (Fin d) :=
  ∑ l : Fin (d + 1), baryWeight m l • v (σ l)

private noncomputable def baryDiffVec {d : ℕ}
    (v : Fin (d + 1) → EuclideanSpace ℝ (Fin d))
    (σ : Equiv.Perm (Fin (d + 1))) (i : Fin d) : EuclideanSpace ℝ (Fin d) :=
  (i.1 + 1 : ℝ) • v (σ i.succ) - ∑ l : Fin (d + 1), if l.1 ≤ i.1 then v (σ l) else 0

private noncomputable def simplexBasis {d : ℕ}
    (v : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) (hv : AffineIndependent ℝ v) :
    AffineBasis (Fin (d + 1)) ℝ (EuclideanSpace ℝ (Fin d)) :=
  ⟨v, hv, hv.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr
    (by rw [Fintype.card_fin, finrank_euclideanSpace_fin])⟩

private lemma sum_ite_le_fin {d : ℕ} (m : Fin (d + 1)) :
    (∑ l : Fin (d + 1), if l.1 ≤ m.1 then (1 : ℝ) else 0) = (m.1 + 1 : ℝ) := by
  suffices h : ∀ k : ℕ, k ≤ d →
      (∑ l : Fin (d + 1), if l.1 ≤ k then (1 : ℝ) else 0) = (k + 1 : ℝ) from
    h m.1 (by omega)
  intro k
  induction k with
  | zero =>
    intro hk
    have hterm : ∀ l : Fin (d + 1),
        (if l.1 ≤ 0 then (1 : ℝ) else 0) = if l = 0 then (1 : ℝ) else 0 := by
      intro l
      by_cases hl : l = 0
      · subst hl
        simp
      · have hne : l.1 ≠ 0 := fun h0 => hl (Fin.ext h0)
        have hnle : ¬ l.1 ≤ 0 := by omega
        simp [hl, hnle]
    simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    norm_num
  | succ k ih =>
    intro hk
    let idx : Fin (d + 1) := ⟨k + 1, by omega⟩
    have hsplit : ∀ l : Fin (d + 1),
        (if l.1 ≤ k + 1 then (1 : ℝ) else 0) =
          (if l.1 ≤ k then (1 : ℝ) else 0) + (if l = idx then (1 : ℝ) else 0) := by
      intro l
      by_cases hl : l = idx
      · subst hl
        have hnle : ¬ (idx : ℕ) ≤ k := by simp [idx]
        simp [idx, hnle]
      · have hne : l.1 ≠ k + 1 := fun h => hl (Fin.ext h)
        have hiff : (l.1 ≤ k + 1) ↔ (l.1 ≤ k) := by omega
        simp [hl, hiff]
    simp_rw [hsplit, Finset.sum_add_distrib, ih (by omega),
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    push_cast
    ring

private lemma baryWeight_nonneg {d : ℕ} (m l : Fin (d + 1)) : 0 ≤ baryWeight m l := by
  dsimp only [baryWeight]
  split_ifs
  · positivity
  · exact le_refl 0

private lemma sum_baryWeight {d : ℕ} (m : Fin (d + 1)) :
    (∑ l : Fin (d + 1), baryWeight m l) = 1 := by
  have hne : (m.1 + 1 : ℝ) ≠ 0 := by positivity
  have hrew :
      (∑ l : Fin (d + 1), baryWeight m l) =
        ((m.1 + 1 : ℝ)⁻¹) * ∑ l : Fin (d + 1), if l.1 ≤ m.1 then (1 : ℝ) else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    dsimp only [baryWeight]
    split_ifs <;> ring
  rw [hrew, sum_ite_le_fin m, inv_mul_cancel₀ hne]

private lemma baryVertex_eq_inv_smul {d : ℕ}
    (v : Fin (d + 1) → EuclideanSpace ℝ (Fin d))
    (σ : Equiv.Perm (Fin (d + 1))) (m : Fin (d + 1)) :
    baryVertex v σ m =
      ((m.1 + 1 : ℝ)⁻¹) • ∑ l : Fin (d + 1), if l.1 ≤ m.1 then v (σ l) else 0 := by
  rw [baryVertex, Finset.smul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  dsimp only [baryWeight]
  split_ifs <;> simp

private lemma baryVertex_succ_sub_castSucc {d : ℕ}
    (v : Fin (d + 1) → EuclideanSpace ℝ (Fin d))
    (σ : Equiv.Perm (Fin (d + 1))) (i : Fin d) :
    baryVertex v σ i.succ - baryVertex v σ i.castSucc =
      (((i.1 + 1 : ℝ) * (i.1 + 2 : ℝ))⁻¹) • baryDiffVec v σ i := by
  rw [baryVertex_eq_inv_smul, baryVertex_eq_inv_smul]
  have hs_val : (i.succ.1 + 1 : ℝ) = (i.1 + 2 : ℝ) := by
    simp only [Fin.val_succ]
    push_cast
    ring
  have hc_val : (i.castSucc.1 + 1 : ℝ) = (i.1 + 1 : ℝ) := by
    simp only [Fin.val_castSucc]
  have hsum_succ :
      (∑ l : Fin (d + 1), if l.1 ≤ i.succ.1 then v (σ l) else 0) =
        (∑ l : Fin (d + 1), if l.1 ≤ i.1 then v (σ l) else 0) + v (σ i.succ) := by
    have hterm : ∀ l : Fin (d + 1),
        (if l.1 ≤ i.succ.1 then v (σ l) else 0) =
          (if l.1 ≤ i.1 then v (σ l) else 0) + (if l = i.succ then v (σ l) else 0) := by
      intro l
      by_cases hl : l = i.succ
      · subst hl
        rw [if_pos (le_refl _), if_pos rfl, if_neg (by simp [Fin.val_succ]), zero_add]
      · have hne : l.1 ≠ i.1 + 1 := fun h => hl (Fin.ext (by simpa [Fin.val_succ] using h))
        rw [if_neg hl, add_zero]
        by_cases hle : l.1 ≤ i.1
        · rw [if_pos hle, if_pos (by simp [Fin.val_succ]; omega)]
        · rw [if_neg hle, if_neg (by simp [Fin.val_succ]; omega)]
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [hs_val, hc_val, Fin.val_castSucc, hsum_succ]
  let S : EuclideanSpace ℝ (Fin d) := ∑ l : Fin (d + 1), if l.1 ≤ i.1 then v (σ l) else 0
  change ((i.1 + 2 : ℝ)⁻¹) • (S + v (σ i.succ)) - ((i.1 + 1 : ℝ)⁻¹) • S =
    (((i.1 + 1 : ℝ) * (i.1 + 2 : ℝ))⁻¹) • ((i.1 + 1 : ℝ) • v (σ i.succ) - S)
  have ha : (i.1 + 1 : ℝ) ≠ 0 := by positivity
  have hb : (i.1 + 2 : ℝ) ≠ 0 := by positivity
  have h1 : ((i.1 + 2 : ℝ)⁻¹) = (((i.1 + 1 : ℝ) * (i.1 + 2 : ℝ))⁻¹) * (i.1 + 1 : ℝ) := by
    field_simp
  have h2 : ((i.1 + 2 : ℝ)⁻¹) - ((i.1 + 1 : ℝ)⁻¹) = -(((i.1 + 1 : ℝ) * (i.1 + 2 : ℝ))⁻¹) := by
    field_simp
    ring
  have hcomb :
      ((i.1 + 2 : ℝ)⁻¹) • (S + v (σ i.succ)) - ((i.1 + 1 : ℝ)⁻¹) • S =
        ((i.1 + 2 : ℝ)⁻¹) • v (σ i.succ) + (((i.1 + 2 : ℝ)⁻¹) - ((i.1 + 1 : ℝ)⁻¹)) • S := by
    module
  rw [hcomb, h2, h1, mul_smul, neg_smul, ← sub_eq_add_neg, ← smul_sub]

private lemma baryDiffVec_ne_zero {d : ℕ}
    {v : Fin (d + 1) → EuclideanSpace ℝ (Fin d)} (hv : AffineIndependent ℝ v)
    (σ : Equiv.Perm (Fin (d + 1))) (i : Fin d) :
    baryDiffVec v σ i ≠ 0 := by
  intro h0
  have hvσ : AffineIndependent ℝ (v ∘ σ) := hv.comp_embedding σ.toEmbedding
  let w : Fin (d + 1) → ℝ := fun l =>
    (if l = i.succ then (i.1 + 1 : ℝ) else 0) - (if l.1 ≤ i.1 then (1 : ℝ) else 0)
  have hw_sum : (∑ l : Fin (d + 1), w l) = 0 := by
    dsimp only [w]
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
    have hc : (∑ l : Fin (d + 1), if l.1 ≤ i.1 then (1 : ℝ) else 0) = (i.1 + 1 : ℝ) :=
      sum_ite_le_fin i.castSucc
    linarith
  have hw_comb : (∑ l : Fin (d + 1), w l • (v ∘ σ) l) = 0 := by
    have hexp :
        (∑ l : Fin (d + 1), w l • (v ∘ σ) l) = baryDiffVec v σ i := by
      dsimp only [w, baryDiffVec, Function.comp_apply]
      simp_rw [sub_smul, Finset.sum_sub_distrib]
      congr 1
      · have ht : ∀ l : Fin (d + 1),
            (if l = i.succ then (i.1 + 1 : ℝ) else 0) • v (σ l) =
              if l = i.succ then (i.1 + 1 : ℝ) • v (σ i.succ) else 0 := by
          intro l
          by_cases hl : l = i.succ
          · subst hl
            simp
          · simp [hl]
        simp_rw [ht, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      · refine Finset.sum_congr rfl fun l _ => ?_
        split_ifs <;> simp
    rw [hexp, h0]
  rw [affineIndependent_iff_of_fintype] at hvσ
  have hw_zero := hvσ w hw_sum
    (by rwa [Finset.univ.weightedVSub_eq_linear_combination hw_sum]) i.succ
  have hnle : ¬ i.succ.1 ≤ i.1 := by simp [Fin.val_succ]
  simp only [w, ↓reduceIte, hnle, sub_zero] at hw_zero
  have hpos : (0 : ℝ) < (i.1 + 1 : ℝ) := by positivity
  linarith

private lemma baryDiffVec_eq_sum_sub {d : ℕ}
    (v : Fin (d + 1) → EuclideanSpace ℝ (Fin d))
    (σ : Equiv.Perm (Fin (d + 1))) (i : Fin d) :
    baryDiffVec v σ i =
      ∑ l : Fin (d + 1), if l.1 ≤ i.1 then (v (σ i.succ) - v (σ l)) else 0 := by
  have hterm : ∀ l : Fin (d + 1),
      (if l.1 ≤ i.1 then (v (σ i.succ) - v (σ l)) else 0) =
        (if l.1 ≤ i.1 then (1 : ℝ) else 0) • v (σ i.succ) -
          (if l.1 ≤ i.1 then v (σ l) else 0) := by
    intro l
    split_ifs <;> simp
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_smul]
  have hcnt : (∑ l : Fin (d + 1), if l.1 ≤ i.1 then (1 : ℝ) else 0) = (i.1 + 1 : ℝ) :=
    sum_ite_le_fin i.castSucc
  rw [hcnt, baryDiffVec]

private lemma inner_baryDiffVec_eq_zero_of_lt {d : ℕ}
    {v : Fin (d + 1) → EuclideanSpace ℝ (Fin d)} {r : ℝ}
    (hdist : ∀ p q : Fin (d + 1), p ≠ q → ‖v p - v q‖ = r)
    (σ : Equiv.Perm (Fin (d + 1))) {i j : Fin d} (hij : i.1 < j.1) :
    inner ℝ (baryDiffVec v σ i) (baryDiffVec v σ j) = 0 := by
  rw [baryDiffVec_eq_sum_sub v σ i, sum_inner]
  refine Finset.sum_eq_zero fun l _ => ?_
  by_cases hl : l.1 ≤ i.1
  · simp only [hl, ↓reduceIte]
    let p : Fin (d + 1) := i.succ
    let q : Fin (d + 1) := l
    have hp_le : p.1 ≤ j.1 := by simp only [p, Fin.val_succ]; omega
    have hq_le : q.1 ≤ j.1 := by dsimp only [q]; omega
    have hpq : p ≠ q := fun h => by
      have hv : p.1 = q.1 := congr_arg Fin.val h
      simp only [p, q, Fin.val_succ] at hv
      omega
    have hp_jsucc : σ p ≠ σ j.succ := fun h => by
      have hv : p.1 = j.succ.1 := congr_arg Fin.val (σ.injective h)
      simp only [p, Fin.val_succ] at hv
      omega
    have hq_jsucc : σ q ≠ σ j.succ := fun h => by
      have hv : q.1 = j.succ.1 := congr_arg Fin.val (σ.injective h)
      simp only [q, Fin.val_succ] at hv
      omega
    suffices h2 : 2 * inner ℝ (v (σ p) - v (σ q)) (baryDiffVec v σ j) = 0 by linarith
    rw [baryDiffVec_eq_sum_sub v σ j, inner_sum, Finset.mul_sum]
    have hterm : ∀ t : Fin (d + 1),
        2 * inner ℝ (v (σ p) - v (σ q)) (if t.1 ≤ j.1 then v (σ j.succ) - v (σ t) else 0) =
          (if t = q then r ^ 2 else 0) - (if t = p then r ^ 2 else 0) := by
      intro t
      by_cases ht : t.1 ≤ j.1
      · simp only [ht, ↓reduceIte]
        have h4pt :
            2 * inner ℝ (v (σ p) - v (σ q)) (v (σ j.succ) - v (σ t)) =
              ‖v (σ p) - v (σ t)‖ ^ 2 + ‖v (σ q) - v (σ j.succ)‖ ^ 2 -
                ‖v (σ p) - v (σ j.succ)‖ ^ 2 - ‖v (σ q) - v (σ t)‖ ^ 2 := by
          rw [inner_sub_left, inner_sub_right, inner_sub_right,
            norm_sub_sq_real, norm_sub_sq_real, norm_sub_sq_real, norm_sub_sq_real]
          ring
        rw [h4pt, hdist _ _ hp_jsucc, hdist _ _ hq_jsucc]
        by_cases htp : t = p
        · have htq : t ≠ q := htp ▸ hpq
          have hσqp : σ q ≠ σ t := fun h => htq (σ.injective h).symm
          rw [hdist _ _ hσqp, htp, sub_self, norm_zero, if_neg hpq, if_pos rfl]
          ring
        · by_cases htq : t = q
          · have hσpt : σ p ≠ σ t := fun h => htp (σ.injective h).symm
            rw [hdist _ _ hσpt, htq, sub_self, norm_zero, if_pos rfl, if_neg hpq.symm]
            ring
          · have hσpt : σ p ≠ σ t := fun h => htp (σ.injective h).symm
            have hσqt : σ q ≠ σ t := fun h => htq (σ.injective h).symm
            rw [hdist _ _ hσpt, hdist _ _ hσqt, if_neg htq, if_neg htp]
            ring
      · have htp : t ≠ p := fun h => ht (h ▸ hp_le)
        have htq : t ≠ q := fun h => ht (h ▸ hq_le)
        simp [ht, htp, htq]
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, sub_self]
  · simp [hl]

private lemma isOrthoscheme_barycentric_regular {d : ℕ}
    {v : Fin (d + 1) → EuclideanSpace ℝ (Fin d)} (hv : AffineIndependent ℝ v)
    {r : ℝ} (hdist : ∀ p q : Fin (d + 1), p ≠ q → ‖v p - v q‖ = r)
    (σ : Equiv.Perm (Fin (d + 1))) :
    IsOrthoscheme (convexHull ℝ (Set.range (baryVertex v σ))) := by
  refine ⟨baryVertex v σ, ?_, ?_, rfl⟩
  · intro i
    rw [baryVertex_succ_sub_castSucc]
    have hsc : (((i.1 + 1 : ℝ) * (i.1 + 2 : ℝ))⁻¹) ≠ 0 := by positivity
    exact smul_ne_zero hsc (baryDiffVec_ne_zero hv σ i)
  · intro i j hij
    rw [baryVertex_succ_sub_castSucc, baryVertex_succ_sub_castSucc,
      real_inner_smul_left, real_inner_smul_right]
    have hij_val : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
    rcases lt_or_gt_of_ne hij_val with hlt | hgt
    · rw [inner_baryDiffVec_eq_zero_of_lt hdist σ hlt, mul_zero, mul_zero]
    · rw [real_inner_comm, inner_baryDiffVec_eq_zero_of_lt hdist σ hgt, mul_zero, mul_zero]

private lemma sum_tail_diff_fin {d : ℕ} (g : Fin (d + 1) → ℝ) (l : Fin (d + 1)) :
    (∑ m : Fin (d + 1),
      if l.1 ≤ m.1 then
        (if hm : m.1 + 1 < d + 1 then g m - g ⟨m.1 + 1, hm⟩ else g m)
      else 0) = g l := by
  let β : Fin (d + 1) → ℝ := fun m =>
    if hm : m.1 + 1 < d + 1 then g m - g ⟨m.1 + 1, hm⟩ else g m
  suffices h : ∀ (n : ℕ) (hn : n ≤ d),
      (∑ m : Fin (d + 1), if d - n ≤ m.1 then β m else 0) = g ⟨d - n, by omega⟩ by
    have hl := h (d - l.1) (by omega)
    have hsub : d - (d - l.1) = l.1 := by omega
    simpa [β, hsub] using hl
  intro n
  induction n with
  | zero =>
    intro hn
    have hterm : ∀ m : Fin (d + 1),
        (if d - 0 ≤ m.1 then β m else 0) = if m = ⟨d, by omega⟩ then β m else 0 := by
      intro m
      by_cases hm : m = ⟨d, by omega⟩
      · subst hm
        simp
      · have hne : m.1 ≠ d := fun h => hm (Fin.ext h)
        have hnle : ¬ (d - 0 ≤ m.1) := by omega
        rw [if_neg hnle, if_neg hm]
    simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    simp [β]
  | succ n ih =>
    intro hn
    let k : ℕ := d - (n + 1)
    have hk_lt : k < d := by omega
    have hk1_eq : k + 1 = d - n := by omega
    let idx : Fin (d + 1) := ⟨k, by omega⟩
    have hsplit : ∀ m : Fin (d + 1),
        (if k ≤ m.1 then β m else 0) =
          (if m = idx then β m else 0) + (if d - n ≤ m.1 then β m else 0) := by
      intro m
      by_cases hm : m = idx
      · subst hm
        have hnle : ¬ (d - n ≤ idx.1) := by simp [idx]; omega
        simp [idx, hnle]
      · have hne : m.1 ≠ k := fun h => hm (Fin.ext h)
        have hiff : (k ≤ m.1) ↔ (d - n ≤ m.1) := by omega
        simp [hm, hiff]
    change (∑ m : Fin (d + 1), if k ≤ m.1 then β m else 0) = g idx
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      ih (by omega)]
    have hβ : β idx = g idx - g ⟨d - n, by omega⟩ := by
      dsimp only [β, idx]
      have hlt : k + 1 < d + 1 := by omega
      rw [dif_pos hlt]
      congr 2
      exact Fin.ext hk1_eq
    rw [hβ]
    ring

private lemma affineMap_decomp {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    f x = f.linear x + f 0 := by
  have hx : x = x +ᵥ (0 : EuclideanSpace ℝ (Fin d)) := by simp
  conv_lhs => rw [hx]
  rw [f.map_vadd, vadd_eq_add]

private lemma affineMap_sum_smul {d : ℕ} {ι : Type} [Fintype ι]
    (f : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ) {w : ι → ℝ} (hw : (∑ i : ι, w i) = 1)
    (z : ι → EuclideanSpace ℝ (Fin d)) :
    f (∑ i : ι, w i • z i) = ∑ i : ι, w i * f (z i) := by
  rw [affineMap_decomp, map_sum]
  simp_rw [map_smul, smul_eq_mul]
  have hf0 : f 0 = ∑ i : ι, w i * f 0 := by
    rw [← Finset.sum_mul, hw, one_mul]
  rw [hf0, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_add, ← affineMap_decomp f (z i)]

private lemma affineMap_sub_smul_sub {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ)
    (z p q : EuclideanSpace ℝ (Fin d)) (ε : ℝ) :
    f (z - ε • (p - q)) = f z - ε * (f p - f q) := by
  rw [affineMap_decomp f (z - ε • (p - q)), affineMap_decomp f z,
    affineMap_decomp f p, affineMap_decomp f q, map_sub, map_smul, map_sub, smul_eq_mul]
  ring

private lemma barycentric_iUnion_eq_convexHull {d : ℕ}
    (v : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) (hv : AffineIndependent ℝ v)
    (e : Fin ((d + 1).factorial) ≃ Equiv.Perm (Fin (d + 1))) :
    (⋃ idx : Fin ((d + 1).factorial), convexHull ℝ (Set.range (baryVertex v (e idx)))) =
      convexHull ℝ (Set.range v) := by
  apply Set.Subset.antisymm
  · refine Set.iUnion_subset fun idx => convexHull_min ?_ (convex_convexHull ℝ _)
    rintro y ⟨m, rfl⟩
    exact mem_convexHull_of_exists_fintype (baryWeight m) (v ∘ e idx)
      (baryWeight_nonneg m) (sum_baryWeight m) (fun l => ⟨e idx l, rfl⟩) rfl
  · intro x hx
    let B := simplexBasis v hv
    have hB_coe : (B : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) = v := rfl
    have hxB : x ∈ convexHull ℝ (Set.range B) := by rwa [hB_coe]
    rw [B.convexHull_eq_nonneg_coord] at hxB
    let c : Fin (d + 1) → ℝ := fun i => B.coord i x
    have hc_nn : ∀ i : Fin (d + 1), 0 ≤ c i := hxB
    have hc_sum : (∑ i : Fin (d + 1), c i) = 1 := B.sum_coord_apply_eq_one x
    have hc_comb : (∑ i : Fin (d + 1), c i • v i) = x := B.linear_combination_coord_eq_self x
    let σ : Equiv.Perm (Fin (d + 1)) := Tuple.sort (fun i => -c i)
    have hanti : Antitone (c ∘ σ) := by
      intro m₁ m₂ hm
      have hmono := Tuple.monotone_sort (fun i => -c i) hm
      simp only [Function.comp_apply] at hmono ⊢
      linarith
    let β : Fin (d + 1) → ℝ := fun m =>
      if hm : m.1 + 1 < d + 1 then c (σ m) - c (σ ⟨m.1 + 1, hm⟩) else c (σ m)
    let α : Fin (d + 1) → ℝ := fun m => (m.1 + 1 : ℝ) * β m
    have hβ_nn : ∀ m : Fin (d + 1), 0 ≤ β m := by
      intro m
      dsimp only [β]
      split_ifs with hm
      · have hle : m ≤ ⟨m.1 + 1, hm⟩ := Fin.le_def.mpr (Nat.le_succ m.1)
        have hcm := hanti hle
        simp only [Function.comp_apply] at hcm
        linarith
      · exact hc_nn (σ m)
    have hα_nn : ∀ m : Fin (d + 1), 0 ≤ α m := fun m =>
      mul_nonneg (by positivity) (hβ_nn m)
    have htail : ∀ l : Fin (d + 1),
        (∑ m : Fin (d + 1), if l.1 ≤ m.1 then β m else 0) = c (σ l) :=
      sum_tail_diff_fin (c ∘ σ)
    have hα_sum : (∑ m : Fin (d + 1), α m) = 1 := by
      calc
        (∑ m : Fin (d + 1), α m)
            = ∑ m : Fin (d + 1),
                β m * (∑ l : Fin (d + 1), if l.1 ≤ m.1 then (1 : ℝ) else 0) := by
              refine Finset.sum_congr rfl fun m _ => ?_
              rw [sum_ite_le_fin m]
              dsimp only [α]
              ring
        _ = ∑ m : Fin (d + 1), ∑ l : Fin (d + 1), if l.1 ≤ m.1 then β m else 0 := by
              refine Finset.sum_congr rfl fun m _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun l _ => ?_
              split_ifs <;> ring
        _ = ∑ l : Fin (d + 1), ∑ m : Fin (d + 1), if l.1 ≤ m.1 then β m else 0 :=
              Finset.sum_comm
        _ = ∑ l : Fin (d + 1), c (σ l) := by
              refine Finset.sum_congr rfl fun l _ => htail l
        _ = ∑ i : Fin (d + 1), c i := Equiv.sum_comp σ c
        _ = 1 := hc_sum
    have hα_comb : (∑ m : Fin (d + 1), α m • baryVertex v σ m) = x := by
      calc
        (∑ m : Fin (d + 1), α m • baryVertex v σ m)
            = ∑ m : Fin (d + 1),
                β m • ∑ l : Fin (d + 1), if l.1 ≤ m.1 then v (σ l) else 0 := by
              refine Finset.sum_congr rfl fun m _ => ?_
              rw [baryVertex_eq_inv_smul, smul_smul]
              congr 1
              have hne : (m.1 + 1 : ℝ) ≠ 0 := by positivity
              dsimp only [α]
              field_simp
        _ = ∑ m : Fin (d + 1), ∑ l : Fin (d + 1),
              (if l.1 ≤ m.1 then β m else 0) • v (σ l) := by
              refine Finset.sum_congr rfl fun m _ => ?_
              rw [Finset.smul_sum]
              refine Finset.sum_congr rfl fun l _ => ?_
              split_ifs <;> simp
        _ = ∑ l : Fin (d + 1), ∑ m : Fin (d + 1),
              (if l.1 ≤ m.1 then β m else 0) • v (σ l) := Finset.sum_comm
        _ = ∑ l : Fin (d + 1), c (σ l) • v (σ l) := by
              refine Finset.sum_congr rfl fun l _ => ?_
              rw [← Finset.sum_smul, htail l]
        _ = ∑ i : Fin (d + 1), c i • v i := Equiv.sum_comp σ (fun i => c i • v i)
        _ = x := hc_comb
    rw [Set.mem_iUnion]
    refine ⟨e.symm σ, ?_⟩
    rw [e.apply_symm_apply]
    exact mem_convexHull_of_exists_fintype α (baryVertex v σ) hα_nn hα_sum
      (fun m => ⟨m, rfl⟩) hα_comb

private lemma coord_baryVertex {d : ℕ}
    (v : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) (hv : AffineIndependent ℝ v)
    (σ : Equiv.Perm (Fin (d + 1))) (k m : Fin (d + 1)) :
    (simplexBasis v hv).coord (σ k) (baryVertex v σ m) = baryWeight m k := by
  let B := simplexBasis v hv
  change B.coord (σ k) (∑ l : Fin (d + 1), baryWeight m l • v (σ l)) = baryWeight m k
  rw [affineMap_sum_smul (B.coord (σ k)) (sum_baryWeight m)]
  have hterm : ∀ l : Fin (d + 1),
      baryWeight m l * B.coord (σ k) (v (σ l)) = if l = k then baryWeight m l else 0 := by
    intro l
    by_cases hlk : l = k
    · subst hlk
      have heq : B.coord (σ l) (B (σ l)) = 1 := B.coord_apply_eq (σ l)
      change baryWeight m l * B.coord (σ l) (B (σ l)) = _
      rw [heq, mul_one, if_pos rfl]
    · have hne : σ k ≠ σ l := fun h => hlk (σ.injective h).symm
      have h0 : B.coord (σ k) (B (σ l)) = 0 := B.coord_apply_ne hne
      change baryWeight m l * B.coord (σ k) (B (σ l)) = _
      rw [h0, mul_zero, if_neg hlk]
  simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, if_true]

private lemma antitone_coord_on_barycentric {d : ℕ}
    (v : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) (hv : AffineIndependent ℝ v)
    (σ : Equiv.Perm (Fin (d + 1))) {z : EuclideanSpace ℝ (Fin d)}
    (hz : z ∈ convexHull ℝ (Set.range (baryVertex v σ))) :
    Antitone (fun k : Fin (d + 1) => (simplexBasis v hv).coord (σ k) z) := by
  let B := simplexBasis v hv
  intro k₁ k₂ hk
  have hconv : Convex ℝ {x : EuclideanSpace ℝ (Fin d) | B.coord (σ k₂) x ≤ B.coord (σ k₁) x} := by
    intro x hx y hy a b ha hb hab
    change B.coord (σ k₂) x ≤ B.coord (σ k₁) x at hx
    change B.coord (σ k₂) y ≤ B.coord (σ k₁) y at hy
    change B.coord (σ k₂) (a • x + b • y) ≤ B.coord (σ k₁) (a • x + b • y)
    have hf₁ : B.coord (σ k₁) (a • x + b • y) =
        a * B.coord (σ k₁) x + b * B.coord (σ k₁) y := by
      have h0 : B.coord (σ k₁) 0 = (a + b) * B.coord (σ k₁) 0 := by rw [hab, one_mul]
      rw [affineMap_decomp (B.coord (σ k₁)) (a • x + b • y),
        affineMap_decomp (B.coord (σ k₁)) x, affineMap_decomp (B.coord (σ k₁)) y,
        map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      nth_rw 1 [h0]
      ring
    have hf₂ : B.coord (σ k₂) (a • x + b • y) =
        a * B.coord (σ k₂) x + b * B.coord (σ k₂) y := by
      have h0 : B.coord (σ k₂) 0 = (a + b) * B.coord (σ k₂) 0 := by rw [hab, one_mul]
      rw [affineMap_decomp (B.coord (σ k₂)) (a • x + b • y),
        affineMap_decomp (B.coord (σ k₂)) x, affineMap_decomp (B.coord (σ k₂)) y,
        map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      nth_rw 1 [h0]
      ring
    rw [hf₁, hf₂]
    nlinarith
  have hsub :
      convexHull ℝ (Set.range (baryVertex v σ)) ⊆
        {x : EuclideanSpace ℝ (Fin d) | B.coord (σ k₂) x ≤ B.coord (σ k₁) x} := by
    refine convexHull_min ?_ hconv
    rintro x ⟨m, rfl⟩
    change B.coord (σ k₂) (baryVertex v σ m) ≤ B.coord (σ k₁) (baryVertex v σ m)
    rw [coord_baryVertex v hv σ k₂ m, coord_baryVertex v hv σ k₁ m]
    dsimp only [baryWeight]
    by_cases hk₂ : k₂.1 ≤ m.1
    · have hk₁ : k₁.1 ≤ m.1 := le_trans (Fin.le_def.mp hk) hk₂
      simp [hk₁, hk₂]
    · simp only [hk₂, ↓reduceIte]
      split_ifs
      · positivity
      · exact le_refl 0
  exact hsub hz

private lemma strictAnti_coord_on_interior_barycentric {d : ℕ}
    (v : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) (hv : AffineIndependent ℝ v)
    (σ : Equiv.Perm (Fin (d + 1))) {z : EuclideanSpace ℝ (Fin d)}
    (hz : z ∈ interior (convexHull ℝ (Set.range (baryVertex v σ)))) :
    StrictAnti (fun k : Fin (d + 1) => (simplexBasis v hv).coord (σ k) z) := by
  let B := simplexBasis v hv
  intro k₁ k₂ hk
  have hk_ne : k₁ ≠ k₂ := ne_of_lt hk
  have hσ_ne : σ k₁ ≠ σ k₂ := fun h => hk_ne (σ.injective h)
  let u : EuclideanSpace ℝ (Fin d) := v (σ k₁) - v (σ k₂)
  have hu_ne : u ≠ 0 := sub_ne_zero.mpr fun h => hσ_ne (hv.injective h)
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
  rcases Metric.isOpen_iff.mp isOpen_interior z hz with ⟨r, hr_pos, hball⟩
  let ε : ℝ := r / (2 * ‖u‖)
  have hε_pos : 0 < ε := div_pos hr_pos (mul_pos zero_lt_two hu_pos)
  let y : EuclideanSpace ℝ (Fin d) := z - ε • u
  have hy_ball : y ∈ Metric.ball z r := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hdiff : y - z = -(ε • u) := by dsimp only [y]; abel
    rw [hdiff, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hε_pos]
    have hεu : ε * ‖u‖ = r / 2 := by
      dsimp only [ε]
      field_simp [hu_pos.ne']
    linarith
  have hy_mem : y ∈ convexHull ℝ (Set.range (baryVertex v σ)) :=
    interior_subset (hball hy_ball)
  have hy_le : B.coord (σ k₂) y ≤ B.coord (σ k₁) y :=
    antitone_coord_on_barycentric v hv σ hy_mem (le_of_lt hk)
  have hc₁ : B.coord (σ k₁) y = B.coord (σ k₁) z - ε := by
    dsimp only [y, u]
    rw [affineMap_sub_smul_sub]
    have h11 : B.coord (σ k₁) (B (σ k₁)) = 1 := B.coord_apply_eq (σ k₁)
    have h12 : B.coord (σ k₁) (B (σ k₂)) = 0 := B.coord_apply_ne hσ_ne
    change B.coord (σ k₁) z - ε * (B.coord (σ k₁) (B (σ k₁)) - B.coord (σ k₁) (B (σ k₂))) = _
    rw [h11, h12]
    ring
  have hc₂ : B.coord (σ k₂) y = B.coord (σ k₂) z + ε := by
    dsimp only [y, u]
    rw [affineMap_sub_smul_sub]
    have h21 : B.coord (σ k₂) (B (σ k₁)) = 0 := B.coord_apply_ne hσ_ne.symm
    have h22 : B.coord (σ k₂) (B (σ k₂)) = 1 := B.coord_apply_eq (σ k₂)
    change B.coord (σ k₂) z - ε * (B.coord (σ k₂) (B (σ k₁)) - B.coord (σ k₂) (B (σ k₂))) = _
    rw [h21, h22]
    ring
  linarith

private lemma disjoint_interior_barycentric {d : ℕ}
    (v : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) (hv : AffineIndependent ℝ v)
    {σ₁ σ₂ : Equiv.Perm (Fin (d + 1))} (hσ : σ₁ ≠ σ₂) :
    Disjoint (interior (convexHull ℝ (Set.range (baryVertex v σ₁))))
      (interior (convexHull ℝ (Set.range (baryVertex v σ₂)))) := by
  rw [Set.disjoint_left]
  intro z hz₁ hz₂
  let f : Fin (d + 1) → ℝ := fun i => (simplexBasis v hv).coord i z
  have hs₁ : StrictAnti (f ∘ σ₁) := strictAnti_coord_on_interior_barycentric v hv σ₁ hz₁
  have hs₂ : StrictAnti (f ∘ σ₂) := strictAnti_coord_on_interior_barycentric v hv σ₂ hz₂
  have hfeq : f ∘ σ₁ = f ∘ σ₂ := Tuple.unique_antitone hs₁.antitone hs₂.antitone
  apply hσ
  apply Equiv.ext
  intro k
  have hk : (f ∘ σ₁) k = (f ∘ σ₁) (σ₁.symm (σ₂ k)) := by
    have hfk := congr_fun hfeq k
    simpa [Function.comp_apply] using hfk
  have hinj := hs₁.injective hk
  have happly := congr_arg σ₁ hinj
  simpa using happly

theorem OMA.solution :
    OMA.R_wp_dissection_into_orthoschemes_is_it_possible_for_simplices_of_every_dimension_R1_H2_R1.H1 := by
  intro d _hd v hv hreg
  rcases hreg with ⟨r, _hr, hdist⟩
  let e : Fin ((d + 1).factorial) ≃ Equiv.Perm (Fin (d + 1)) :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_perm, Fintype.card_fin])).symm
  refine ⟨(d + 1).factorial,
    fun idx => convexHull ℝ (Set.range (baryVertex v (e idx))), ?_, ?_, ?_⟩
  · intro idx
    exact isOrthoscheme_barycentric_regular hv hdist (e idx)
  · exact barycentric_iUnion_eq_convexHull v hv e
  · intro idx₁ idx₂ hne
    exact disjoint_interior_barycentric v hv (fun h => hne (e.injective h))
