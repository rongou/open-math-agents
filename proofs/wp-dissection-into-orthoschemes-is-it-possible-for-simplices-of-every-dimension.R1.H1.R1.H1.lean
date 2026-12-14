import OMAReductions.R_wp_dissection_into_orthoschemes_is_it_possible_for_simplices_of_every_dimension_R1_H1_R1

-- Proof of step wp-dissection-into-orthoschemes-is-it-possible-for-simplices-of-every-dimension.R1.H1.R1.H1
-- Unified Coxeter (d + 1)! Barycentric Dissection & Schläfli d! Harmonic Right-Corner Dissection

/-!
Complete `0`-`sorry` proof of `H1` of
`wp-dissection-into-orthoschemes-is-it-possible-for-simplices-of-every-dimension.R1.H1.R1`:
across `3 ≤ d ≤ 5` (and in fact every `d : ℕ`), both every regular `d`-simplex and every
right-corner (orthogonal-vertex / trirectangular) `d`-simplex with arbitrary positive leg lengths
can be dissected into finitely many orthoschemes with pairwise disjoint open interiors.

Proof architecture:
1. Branch 1 — Regular `d`-Simplices (`k = (d + 1)!`, Coxeter's Barycentric Subdivision Theorem):
   - For each `σ : Equiv.Perm (Fin (d + 1))`, `baryVertex v σ m` is the centroid of
     `{v (σ 0), …, v (σ m)}`.
   - Consecutive differences equal `((i + 1)(i + 2))⁻¹ • baryDiffVec v σ i`, which are nonzero by
     `AffineIndependent ℝ v` and pairwise orthogonal by four-point polarization cancelling `r²`.
   - Sorting negated barycentric coordinates via `Tuple.sort` gives exact union, and ball
     perturbations along `v (σ k₁) - v (σ k₂)` plus `Tuple.unique_antitone` give disjoint open
     interiors.
2. Branch 2 — Right-Corner `d`-Simplices (`k = d!`, Schläfli's Harmonic Reciprocal-Square Theorem):
   - Swapping the right-corner vertex `i₀` to `0` yields pairwise orthogonal nonzero leg vectors
     `u m = v' m.succ - v' 0` with reciprocal squared norms `legInvSq u m = (‖u m‖ ^ 2)⁻¹`.
   - For each permutation `τ : Equiv.Perm (Fin d)`, `cornerVertex (v' 0) u τ` starts at `v' 0` and
     visits the harmonic facet points `v' 0 + cornerLeg u τ m` (`m : Fin d`).
   - Key inner-product identities (`inner_cornerLeg` and `inner_cornerLeg_right_of_const`):
     `inner ℝ (cornerLeg u τ m) (u (τ r))` equals `(tailInvSq u τ m)⁻¹` for `m ≤ r` and `0` for
     `r < m`, immediately yielding nonzeroness and pairwise orthogonality of consecutive steps.
   - Orthogonal expansion `x = v' 0 + ∑ l, (legInvSq u l * inner ℝ (x - v' 0) (u l)) • u l`,
     sorting `y l = inner ℝ (x - v' 0) (u l)` via `Tuple.sort`, and prefix summation by parts yield
     exact union; orthogonal ball perturbations `- ε • u (τ r₂)` plus `Tuple.unique_monotone` yield
     pairwise disjoint open interiors.
-/

open OMA.S_wp_dissection_into_orthoschemes_is_it_possible_for_simplices_of_every_dimension

-- ============================================================================
-- Section 1: Coxeter's (d + 1)! Barycentric Subdivision for Regular d-Simplices
-- ============================================================================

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
    intro _hk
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
      · have _hne : l.1 ≠ i.1 + 1 := fun h => hl (Fin.ext (by simpa [Fin.val_succ] using h))
        rw [if_neg hl, add_zero]
        by_cases hle : l.1 ≤ i.1
        · rw [if_pos hle, if_pos (by simp [Fin.val_succ]; omega)]
        · rw [if_neg hle, if_neg (by simp [Fin.val_succ]; omega)]
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [hs_val, hc_val, Fin.val_castSucc, hsum_succ]
  let S : EuclideanSpace ℝ (Fin d) := ∑ l : Fin (d + 1), if l.1 ≤ i.1 then v (σ l) else 0
  change ((i.1 + 2 : ℝ)⁻¹) • (S + v (σ i.succ)) - ((i.1 + 1 : ℝ)⁻¹) • S =
    (((i.1 + 1 : ℝ) * (i.1 + 2 : ℝ))⁻¹) • ((i.1 + 1 : ℝ) • v (σ i.succ) - S)
  have _ha : (i.1 + 1 : ℝ) ≠ 0 := by positivity
  have _hb : (i.1 + 2 : ℝ) ≠ 0 := by positivity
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
    intro _hn
    have hterm : ∀ m : Fin (d + 1),
        (if d - 0 ≤ m.1 then β m else 0) = if m = ⟨d, by omega⟩ then β m else 0 := by
      intro m
      by_cases hm : m = ⟨d, by omega⟩
      · subst hm
        simp
      · have _hne : m.1 ≠ d := fun h => hm (Fin.ext h)
        have hnle : ¬ (d - 0 ≤ m.1) := by omega
        rw [if_neg hnle, if_neg hm]
    simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    simp [β]
  | succ n ih =>
    intro hn
    let k : ℕ := d - (n + 1)
    have _hk_lt : k < d := by omega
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
      · have _hne : m.1 ≠ k := fun h => hm (Fin.ext h)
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
              have _hne : (m.1 + 1 : ℝ) ≠ 0 := by positivity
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

-- ============================================================================
-- Section 2: Schläfli's d! Harmonic Dissection for Right-Corner d-Simplices
-- ============================================================================

private noncomputable def legInvSq {d : ℕ}
    (u : Fin d → EuclideanSpace ℝ (Fin d)) (m : Fin d) : ℝ :=
  (‖u m‖ ^ 2)⁻¹

private noncomputable def tailInvSq {d : ℕ}
    (u : Fin d → EuclideanSpace ℝ (Fin d)) (τ : Equiv.Perm (Fin d)) (m : Fin d) : ℝ :=
  ∑ l : Fin d, if m.1 ≤ l.1 then legInvSq u (τ l) else 0

private noncomputable def cornerLeg {d : ℕ}
    (u : Fin d → EuclideanSpace ℝ (Fin d)) (τ : Equiv.Perm (Fin d))
    (m : Fin d) : EuclideanSpace ℝ (Fin d) :=
  (tailInvSq u τ m)⁻¹ • ∑ l : Fin d, if m.1 ≤ l.1 then legInvSq u (τ l) • u (τ l) else 0

private noncomputable def cornerVertex {d : ℕ}
    (v₀ : EuclideanSpace ℝ (Fin d)) (u : Fin d → EuclideanSpace ℝ (Fin d))
    (τ : Equiv.Perm (Fin d)) : Fin (d + 1) → EuclideanSpace ℝ (Fin d) :=
  Fin.cases v₀ (fun m => v₀ + cornerLeg u τ m)

private lemma legInvSq_pos {d : ℕ}
    {u : Fin d → EuclideanSpace ℝ (Fin d)} (hu_ne : ∀ m : Fin d, u m ≠ 0) (m : Fin d) :
    0 < legInvSq u m :=
  inv_pos.mpr (sq_pos_of_pos (norm_pos_iff.mpr (hu_ne m)))

private lemma legInvSq_mul_norm_sq {d : ℕ}
    {u : Fin d → EuclideanSpace ℝ (Fin d)} (hu_ne : ∀ m : Fin d, u m ≠ 0) (m : Fin d) :
    legInvSq u m * ‖u m‖ ^ 2 = 1 :=
  inv_mul_cancel₀ (sq_pos_of_pos (norm_pos_iff.mpr (hu_ne m))).ne'

private lemma tailInvSq_pos {d : ℕ}
    {u : Fin d → EuclideanSpace ℝ (Fin d)} (hu_ne : ∀ m : Fin d, u m ≠ 0)
    (τ : Equiv.Perm (Fin d)) (m : Fin d) :
    0 < tailInvSq u τ m := by
  have hpos : 0 < legInvSq u (τ m) := legInvSq_pos hu_ne (τ m)
  have hle : (if m.1 ≤ m.1 then legInvSq u (τ m) else 0) ≤ tailInvSq u τ m := by
    refine Finset.single_le_sum
      (f := fun l : Fin d => if m.1 ≤ l.1 then legInvSq u (τ l) else 0)
      (fun l _ => ?_) (Finset.mem_univ m)
    split_ifs
    · exact (legInvSq_pos hu_ne (τ l)).le
    · exact le_refl 0
  simp only [le_refl, ↓reduceIte] at hle
  exact lt_of_lt_of_le hpos hle

private lemma inner_cornerLeg {d : ℕ}
    {u : Fin d → EuclideanSpace ℝ (Fin d)}
    (hu_ne : ∀ m : Fin d, u m ≠ 0)
    (hu_orth : ∀ m n : Fin d, m ≠ n → inner ℝ (u m) (u n) = 0)
    (τ : Equiv.Perm (Fin d)) (m r : Fin d) :
    inner ℝ (cornerLeg u τ m) (u (τ r)) =
      if m.1 ≤ r.1 then (tailInvSq u τ m)⁻¹ else 0 := by
  rw [cornerLeg, real_inner_smul_left, sum_inner]
  have hterm : ∀ l : Fin d,
      inner ℝ (if m.1 ≤ l.1 then legInvSq u (τ l) • u (τ l) else 0) (u (τ r)) =
        if l = r then (if m.1 ≤ r.1 then (1 : ℝ) else 0) else 0 := by
    intro l
    by_cases hlr : l = r
    · subst hlr
      by_cases hml : m.1 ≤ l.1
      · simp only [hml, ↓reduceIte, real_inner_smul_left, real_inner_self_eq_norm_sq]
        exact legInvSq_mul_norm_sq hu_ne (τ l)
      · simp [hml]
    · have hτ : τ l ≠ τ r := fun h => hlr (τ.injective h)
      by_cases hml : m.1 ≤ l.1
      · simp [hlr, hml, real_inner_smul_left, hu_orth _ _ hτ]
      · simp [hlr, hml]
  simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  split_ifs <;> ring

private lemma inner_cornerLeg_right_of_const {d : ℕ}
    {u : Fin d → EuclideanSpace ℝ (Fin d)}
    (hu_ne : ∀ m : Fin d, u m ≠ 0)
    (τ : Equiv.Perm (Fin d)) (m : Fin d)
    {z : EuclideanSpace ℝ (Fin d)} {C : ℝ}
    (hconst : ∀ r : Fin d, m.1 ≤ r.1 → inner ℝ z (u (τ r)) = C) :
    inner ℝ z (cornerLeg u τ m) = C := by
  rw [cornerLeg, real_inner_smul_right, inner_sum]
  have hterm : ∀ l : Fin d,
      inner ℝ z (if m.1 ≤ l.1 then legInvSq u (τ l) • u (τ l) else 0) =
        (if m.1 ≤ l.1 then legInvSq u (τ l) else 0) * C := by
    intro l
    by_cases hml : m.1 ≤ l.1
    · simp only [hml, ↓reduceIte, real_inner_smul_right, hconst l hml]
    · simp [hml]
  simp_rw [hterm, ← Finset.sum_mul]
  change (tailInvSq u τ m)⁻¹ * (tailInvSq u τ m * C) = C
  rw [← mul_assoc, inv_mul_cancel₀ (tailInvSq_pos hu_ne τ m).ne', one_mul]

private lemma inner_cornerDiff_eq_zero_of_lt {d : ℕ}
    (v₀ : EuclideanSpace ℝ (Fin d))
    {u : Fin d → EuclideanSpace ℝ (Fin d)}
    (hu_ne : ∀ m : Fin d, u m ≠ 0)
    (hu_orth : ∀ m n : Fin d, m ≠ n → inner ℝ (u m) (u n) = 0)
    (τ : Equiv.Perm (Fin d)) {i j : Fin d} (hij : i.1 < j.1) :
    inner ℝ (cornerVertex v₀ u τ i.succ - cornerVertex v₀ u τ i.castSucc)
      (cornerVertex v₀ u τ j.succ - cornerVertex v₀ u τ j.castSucc) = 0 := by
  let j' : Fin d := ⟨j.1 - 1, by omega⟩
  have hj_cs : j.castSucc = j'.succ :=
    Fin.ext (by simp only [j', Fin.val_castSucc, Fin.val_succ]; omega)
  have hj_diff : cornerVertex v₀ u τ j.succ - cornerVertex v₀ u τ j.castSucc =
      cornerLeg u τ j - cornerLeg u τ j' := by
    rw [hj_cs]
    change (v₀ + cornerLeg u τ j) - (v₀ + cornerLeg u τ j') = _
    abel
  let z : EuclideanSpace ℝ (Fin d) :=
    cornerVertex v₀ u τ i.succ - cornerVertex v₀ u τ i.castSucc
  have hexC : ∃ C : ℝ, ∀ r : Fin d, j'.1 ≤ r.1 → inner ℝ z (u (τ r)) = C := by
    by_cases hi : i.1 = 0
    · refine ⟨(tailInvSq u τ i)⁻¹, fun r _hr => ?_⟩
      have hcs : i.castSucc = 0 := Fin.ext (by simpa [Fin.val_castSucc] using hi)
      have hz : z = cornerLeg u τ i := by
        dsimp only [z]
        rw [hcs]
        change (v₀ + cornerLeg u τ i) - v₀ = _
        abel
      have hir : i.1 ≤ r.1 := by omega
      rw [hz, inner_cornerLeg hu_ne hu_orth τ i r, if_pos hir]
    · let i' : Fin d := ⟨i.1 - 1, by omega⟩
      refine ⟨(tailInvSq u τ i)⁻¹ - (tailInvSq u τ i')⁻¹, fun r hr => ?_⟩
      have hcs : i.castSucc = i'.succ :=
        Fin.ext (by simp only [i', Fin.val_castSucc, Fin.val_succ]; omega)
      have hz : z = cornerLeg u τ i - cornerLeg u τ i' := by
        dsimp only [z]
        rw [hcs]
        change (v₀ + cornerLeg u τ i) - (v₀ + cornerLeg u τ i') = _
        abel
      have hir : i.1 ≤ r.1 := by dsimp only [j'] at hr; omega
      have hi'r : i'.1 ≤ r.1 := by dsimp only [i', j'] at hr ⊢; omega
      rw [hz, inner_sub_left, inner_cornerLeg hu_ne hu_orth τ i r,
        inner_cornerLeg hu_ne hu_orth τ i' r, if_pos hir, if_pos hi'r]
  rcases hexC with ⟨C, hC⟩
  change inner ℝ z (cornerVertex v₀ u τ j.succ - cornerVertex v₀ u τ j.castSucc) = 0
  rw [hj_diff, inner_sub_right,
    inner_cornerLeg_right_of_const hu_ne τ j (fun r hr => hC r (by dsimp only [j']; omega)),
    inner_cornerLeg_right_of_const hu_ne τ j' hC, sub_self]

private lemma isOrthoscheme_cornerPiece {d : ℕ}
    (v₀ : EuclideanSpace ℝ (Fin d))
    {u : Fin d → EuclideanSpace ℝ (Fin d)}
    (hu_ne : ∀ m : Fin d, u m ≠ 0)
    (hu_orth : ∀ m n : Fin d, m ≠ n → inner ℝ (u m) (u n) = 0)
    (τ : Equiv.Perm (Fin d)) :
    IsOrthoscheme (convexHull ℝ (Set.range (cornerVertex v₀ u τ))) := by
  refine ⟨cornerVertex v₀ u τ, ?_, ?_, rfl⟩
  · intro i
    by_cases hi : i.1 = 0
    · have hcs : i.castSucc = 0 := Fin.ext (by simpa [Fin.val_castSucc] using hi)
      rw [hcs]
      have hsub : cornerVertex v₀ u τ i.succ - cornerVertex v₀ u τ 0 = cornerLeg u τ i := by
        change (v₀ + cornerLeg u τ i) - v₀ = cornerLeg u τ i
        abel
      rw [hsub]
      intro h0
      have hin := inner_cornerLeg hu_ne hu_orth τ i i
      rw [h0, inner_zero_left, if_pos (le_refl _)] at hin
      exact (inv_pos.mpr (tailInvSq_pos hu_ne τ i)).ne' hin.symm
    · let i' : Fin d := ⟨i.1 - 1, by omega⟩
      have hcs : i.castSucc = i'.succ :=
        Fin.ext (by simp only [i', Fin.val_castSucc, Fin.val_succ]; omega)
      rw [hcs]
      have hsub : cornerVertex v₀ u τ i.succ - cornerVertex v₀ u τ i'.succ =
          cornerLeg u τ i - cornerLeg u τ i' := by
        change (v₀ + cornerLeg u τ i) - (v₀ + cornerLeg u τ i') = _
        abel
      rw [hsub]
      intro h0
      have hin : inner ℝ (cornerLeg u τ i - cornerLeg u τ i') (u (τ i')) = 0 := by
        rw [h0, inner_zero_left]
      have hnle : ¬ i.1 ≤ i'.1 := by simp only [i']; omega
      rw [inner_sub_left, inner_cornerLeg hu_ne hu_orth τ i i',
        inner_cornerLeg hu_ne hu_orth τ i' i', if_neg hnle, if_pos (le_refl _),
        zero_sub, neg_eq_zero] at hin
      exact (inv_pos.mpr (tailInvSq_pos hu_ne τ i')).ne' hin
  · intro i j hij
    have hij_val : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
    rcases lt_or_gt_of_ne hij_val with hlt | hgt
    · exact inner_cornerDiff_eq_zero_of_lt v₀ hu_ne hu_orth τ hlt
    · rw [real_inner_comm]
      exact inner_cornerDiff_eq_zero_of_lt v₀ hu_ne hu_orth τ hgt

private lemma eq_zero_of_forall_inner_eq_zero {d : ℕ}
    {u : Fin d → EuclideanSpace ℝ (Fin d)}
    (hu_ne : ∀ m : Fin d, u m ≠ 0)
    (hu_orth : ∀ m n : Fin d, m ≠ n → inner ℝ (u m) (u n) = 0)
    {w : EuclideanSpace ℝ (Fin d)}
    (hw : ∀ m : Fin d, inner ℝ w (u m) = 0) :
    w = 0 := by
  by_contra hw_ne
  let u' : Fin (d + 1) → EuclideanSpace ℝ (Fin d) := Fin.cases w u
  have hu'_ne : ∀ i : Fin (d + 1), u' i ≠ 0 := Fin.cases hw_ne hu_ne
  have hu'_orth : ∀ i j : Fin (d + 1), i ≠ j → inner ℝ (u' i) (u' j) = 0 := by
    intro i j hij
    by_cases hi : i = 0
    · subst hi
      obtain ⟨n, rfl⟩ := Fin.eq_succ_of_ne_zero hij.symm
      exact hw n
    · obtain ⟨m, rfl⟩ := Fin.eq_succ_of_ne_zero hi
      by_cases hj : j = 0
      · subst hj
        change inner ℝ (u m) w = 0
        rw [real_inner_comm]
        exact hw m
      · obtain ⟨n, rfl⟩ := Fin.eq_succ_of_ne_zero hj
        have hmn : m ≠ n := fun h => hij (congr_arg Fin.succ h)
        exact hu_orth m n hmn
  have hli : LinearIndependent ℝ u' :=
    linearIndependent_of_ne_zero_of_inner_eq_zero hu'_ne hu'_orth
  have hcard := hli.fintype_card_le_finrank
  rw [Fintype.card_fin, finrank_euclideanSpace_fin] at hcard
  omega

private lemma eq_add_sum_legInvSq_inner {d : ℕ}
    (v₀ : EuclideanSpace ℝ (Fin d))
    {u : Fin d → EuclideanSpace ℝ (Fin d)}
    (hu_ne : ∀ m : Fin d, u m ≠ 0)
    (hu_orth : ∀ m n : Fin d, m ≠ n → inner ℝ (u m) (u n) = 0)
    (x : EuclideanSpace ℝ (Fin d)) :
    x = v₀ + ∑ l : Fin d, (legInvSq u l * inner ℝ (x - v₀) (u l)) • u l := by
  let s : EuclideanSpace ℝ (Fin d) :=
    ∑ l : Fin d, (legInvSq u l * inner ℝ (x - v₀) (u l)) • u l
  suffices hw : (x - v₀) - s = 0 by
    have heq : x - v₀ = s := sub_eq_zero.mp hw
    calc
      x = v₀ + (x - v₀) := by abel
      _ = v₀ + s := by rw [heq]
  refine eq_zero_of_forall_inner_eq_zero hu_ne hu_orth fun m => ?_
  rw [inner_sub_left]
  dsimp only [s]
  rw [sum_inner]
  have hterm : ∀ l : Fin d,
      inner ℝ ((legInvSq u l * inner ℝ (x - v₀) (u l)) • u l) (u m) =
        if l = m then inner ℝ (x - v₀) (u m) else 0 := by
    intro l
    by_cases hlm : l = m
    · subst hlm
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq, if_pos rfl]
      calc
        (legInvSq u l * inner ℝ (x - v₀) (u l)) * ‖u l‖ ^ 2
            = inner ℝ (x - v₀) (u l) * (legInvSq u l * ‖u l‖ ^ 2) := by ring
        _ = inner ℝ (x - v₀) (u l) := by rw [legInvSq_mul_norm_sq hu_ne l, mul_one]
    · rw [real_inner_smul_left, hu_orth l m hlm, mul_zero, if_neg hlm]
  simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, if_true, sub_self]

private lemma sum_prefix_diff_fin {d : ℕ} (g : Fin d → ℝ) (l : Fin d) :
    (∑ m : Fin d,
      if m.1 ≤ l.1 then
        (if hm : 0 < m.1 then g m - g ⟨m.1 - 1, by omega⟩ else g m)
      else 0) = g l := by
  let δ : Fin d → ℝ := fun m =>
    if hm : 0 < m.1 then g m - g ⟨m.1 - 1, by omega⟩ else g m
  suffices h : ∀ (k : ℕ) (hk : k < d),
      (∑ m : Fin d, if m.1 ≤ k then δ m else 0) = g ⟨k, hk⟩ from h l.1 l.2
  intro k
  induction k with
  | zero =>
    intro hk
    let z : Fin d := ⟨0, hk⟩
    have hterm : ∀ m : Fin d,
        (if m.1 ≤ 0 then δ m else 0) = if m = z then δ m else 0 := by
      intro m
      by_cases hm : m = z
      · subst hm
        simp [z]
      · have _hne : m.1 ≠ 0 := fun h0 => hm (Fin.ext h0)
        have hnle : ¬ m.1 ≤ 0 := by omega
        rw [if_neg hnle, if_neg hm]
    simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    simp [δ, z]
  | succ k ih =>
    intro hk
    let idx : Fin d := ⟨k + 1, hk⟩
    have hsplit : ∀ m : Fin d,
        (if m.1 ≤ k + 1 then δ m else 0) =
          (if m.1 ≤ k then δ m else 0) + (if m = idx then δ m else 0) := by
      intro m
      by_cases hm : m = idx
      · subst hm
        have hnle : ¬ idx.1 ≤ k := by simp [idx]
        simp [idx, hnle]
      · have _hne : m.1 ≠ k + 1 := fun h => hm (Fin.ext h)
        have hiff : (m.1 ≤ k + 1) ↔ (m.1 ≤ k) := by omega
        simp [hm, hiff]
    simp_rw [hsplit, Finset.sum_add_distrib, ih (by omega),
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have hδ : δ idx = g idx - g ⟨k, by omega⟩ := by
      dsimp only [δ, idx]
      rw [dif_pos (Nat.succ_pos k)]
      congr 2
    rw [hδ]
    ring

private lemma inner_nonneg_on_rightCorner {d : ℕ}
    {v' : Fin (d + 1) → EuclideanSpace ℝ (Fin d)}
    (hu_orth : ∀ m n : Fin d, m ≠ n → inner ℝ (v' m.succ - v' 0) (v' n.succ - v' 0) = 0)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ convexHull ℝ (Set.range v'))
    (l : Fin d) :
    0 ≤ inner ℝ (x - v' 0) (v' l.succ - v' 0) := by
  let u : Fin d → EuclideanSpace ℝ (Fin d) := fun m => v' m.succ - v' 0
  have hconv : Convex ℝ {z : EuclideanSpace ℝ (Fin d) | 0 ≤ inner ℝ (z - v' 0) (u l)} := by
    intro p hp q hq a b ha hb hab
    change 0 ≤ inner ℝ (p - v' 0) (u l) at hp
    change 0 ≤ inner ℝ (q - v' 0) (u l) at hq
    change 0 ≤ inner ℝ (a • p + b • q - v' 0) (u l)
    have hcomb : a • p + b • q - v' 0 = a • (p - v' 0) + b • (q - v' 0) := by
      have hv0 : v' 0 = (a + b) • v' 0 := by rw [hab, one_smul]
      nth_rw 1 [hv0]
      module
    rw [hcomb, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    nlinarith
  refine convexHull_min ?_ hconv hx
  rintro z ⟨k, rfl⟩
  change 0 ≤ inner ℝ (v' k - v' 0) (u l)
  by_cases hk0 : k = 0
  · subst hk0
    simp
  · obtain ⟨m, rfl⟩ := Fin.eq_succ_of_ne_zero hk0
    change 0 ≤ inner ℝ (u m) (u l)
    by_cases hml : m = l
    · subst hml
      rw [real_inner_self_eq_norm_sq]
      positivity
    · rw [hu_orth m l hml]

private lemma sum_legInvSq_inner_le_one_on_rightCorner {d : ℕ}
    {v' : Fin (d + 1) → EuclideanSpace ℝ (Fin d)}
    (hu_ne : ∀ m : Fin d, v' m.succ - v' 0 ≠ 0)
    (hu_orth : ∀ m n : Fin d, m ≠ n → inner ℝ (v' m.succ - v' 0) (v' n.succ - v' 0) = 0)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ convexHull ℝ (Set.range v')) :
    (∑ l : Fin d, legInvSq (fun m => v' m.succ - v' 0) l *
      inner ℝ (x - v' 0) (v' l.succ - v' 0)) ≤ 1 := by
  let u : Fin d → EuclideanSpace ℝ (Fin d) := fun m => v' m.succ - v' 0
  have hconv : Convex ℝ {z : EuclideanSpace ℝ (Fin d) |
      (∑ l : Fin d, legInvSq u l * inner ℝ (z - v' 0) (u l)) ≤ 1} := by
    intro p hp q hq a b ha hb hab
    change (∑ l : Fin d, legInvSq u l * inner ℝ (p - v' 0) (u l)) ≤ 1 at hp
    change (∑ l : Fin d, legInvSq u l * inner ℝ (q - v' 0) (u l)) ≤ 1 at hq
    change (∑ l : Fin d, legInvSq u l * inner ℝ (a • p + b • q - v' 0) (u l)) ≤ 1
    have hcomb : a • p + b • q - v' 0 = a • (p - v' 0) + b • (q - v' 0) := by
      have hv0 : v' 0 = (a + b) • v' 0 := by rw [hab, one_smul]
      nth_rw 1 [hv0]
      module
    have hsplit :
        (∑ l : Fin d, legInvSq u l * inner ℝ (a • p + b • q - v' 0) (u l)) =
          a * (∑ l : Fin d, legInvSq u l * inner ℝ (p - v' 0) (u l)) +
            b * (∑ l : Fin d, legInvSq u l * inner ℝ (q - v' 0) (u l)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [hcomb, inner_add_left, real_inner_smul_left, real_inner_smul_left]
      ring
    rw [hsplit]
    nlinarith
  refine convexHull_min ?_ hconv hx
  rintro z ⟨k, rfl⟩
  change (∑ l : Fin d, legInvSq u l * inner ℝ (v' k - v' 0) (u l)) ≤ 1
  by_cases hk0 : k = 0
  · subst hk0
    simp
  · obtain ⟨m, rfl⟩ := Fin.eq_succ_of_ne_zero hk0
    have hterm : ∀ l : Fin d,
        legInvSq u l * inner ℝ (v' m.succ - v' 0) (u l) = if l = m then (1 : ℝ) else 0 := by
      intro l
      change legInvSq u l * inner ℝ (u m) (u l) = _
      by_cases hlm : l = m
      · subst hlm
        rw [real_inner_self_eq_norm_sq, legInvSq_mul_norm_sq hu_ne l, if_pos rfl]
      · rw [hu_orth m l (Ne.symm hlm), mul_zero, if_neg hlm]
    simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    exact le_refl 1

private lemma corner_iUnion_eq_convexHull {d : ℕ}
    (v' : Fin (d + 1) → EuclideanSpace ℝ (Fin d))
    (hu_ne : ∀ m : Fin d, v' m.succ - v' 0 ≠ 0)
    (hu_orth : ∀ m n : Fin d, m ≠ n → inner ℝ (v' m.succ - v' 0) (v' n.succ - v' 0) = 0)
    (e : Fin (d.factorial) ≃ Equiv.Perm (Fin d)) :
    (⋃ idx : Fin (d.factorial),
      convexHull ℝ (Set.range (cornerVertex (v' 0) (fun m => v' m.succ - v' 0) (e idx)))) =
      convexHull ℝ (Set.range v') := by
  let u : Fin d → EuclideanSpace ℝ (Fin d) := fun m => v' m.succ - v' 0
  apply Set.Subset.antisymm
  · refine Set.iUnion_subset fun idx => convexHull_min ?_ (convex_convexHull ℝ _)
    rintro z ⟨k, rfl⟩
    by_cases hk0 : k = 0
    · subst hk0
      exact subset_convexHull ℝ (Set.range v') ⟨0, rfl⟩
    · obtain ⟨m, rfl⟩ := Fin.eq_succ_of_ne_zero hk0
      let τ : Equiv.Perm (Fin d) := e idx
      let γ : Fin d → ℝ := fun l =>
        (tailInvSq u τ m)⁻¹ * (if m.1 ≤ l.1 then legInvSq u (τ l) else 0)
      have hγ_nn : ∀ l : Fin d, 0 ≤ γ l := by
        intro l
        refine mul_nonneg (inv_nonneg.mpr (tailInvSq_pos hu_ne τ m).le) ?_
        split_ifs
        · exact (legInvSq_pos hu_ne (τ l)).le
        · exact le_refl 0
      have hγ_sum : (∑ l : Fin d, γ l) = 1 := by
        dsimp only [γ]
        rw [← Finset.mul_sum]
        exact inv_mul_cancel₀ (tailInvSq_pos hu_ne τ m).ne'
      have hγ_comb : (∑ l : Fin d, γ l • v' (τ l).succ) = cornerVertex (v' 0) u τ m.succ := by
        have hv_succ : ∀ l : Fin d, v' (τ l).succ = v' 0 + u (τ l) := fun l => by
          dsimp only [u]
          abel
        simp_rw [hv_succ, smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, hγ_sum, one_smul]
        change v' 0 + ∑ l : Fin d, γ l • u (τ l) = v' 0 + cornerLeg u τ m
        congr 1
        rw [cornerLeg, Finset.smul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        dsimp only [γ]
        split_ifs <;> simp [smul_smul]
      exact mem_convexHull_of_exists_fintype γ (fun l => v' (τ l).succ)
        hγ_nn hγ_sum (fun l => ⟨(τ l).succ, rfl⟩) hγ_comb
  · intro x hx
    let y : Fin d → ℝ := fun l => inner ℝ (x - v' 0) (u l)
    have hy_nn : ∀ l : Fin d, 0 ≤ y l := inner_nonneg_on_rightCorner hu_orth hx
    have hy_sum : (∑ l : Fin d, legInvSq u l * y l) ≤ 1 :=
      sum_legInvSq_inner_le_one_on_rightCorner hu_ne hu_orth hx
    have hx_eq : x = v' 0 + ∑ l : Fin d, (legInvSq u l * y l) • u l :=
      eq_add_sum_legInvSq_inner (v' 0) hu_ne hu_orth x
    let τ : Equiv.Perm (Fin d) := Tuple.sort y
    have hmono : Monotone (y ∘ τ) := Tuple.monotone_sort y
    let δ : Fin d → ℝ := fun m =>
      if hm : 0 < m.1 then y (τ m) - y (τ ⟨m.1 - 1, by omega⟩) else y (τ m)
    let βs : Fin d → ℝ := fun m => tailInvSq u τ m * δ m
    have hδ_nn : ∀ m : Fin d, 0 ≤ δ m := by
      intro m
      dsimp only [δ]
      split_ifs with hm
      · have hle : (⟨m.1 - 1, by omega⟩ : Fin d) ≤ m := Fin.le_def.mpr (Nat.sub_le m.1 1)
        have hym := hmono hle
        simp only [Function.comp_apply] at hym
        linarith
      · exact hy_nn (τ m)
    have hβs_nn : ∀ m : Fin d, 0 ≤ βs m := fun m =>
      mul_nonneg (tailInvSq_pos hu_ne τ m).le (hδ_nn m)
    have hpref : ∀ l : Fin d, (∑ m : Fin d, if m.1 ≤ l.1 then δ m else 0) = y (τ l) :=
      sum_prefix_diff_fin (y ∘ τ)
    have hβs_sum_eq : (∑ m : Fin d, βs m) = ∑ i : Fin d, legInvSq u i * y i := by
      calc
        (∑ m : Fin d, βs m)
            = ∑ m : Fin d, (∑ l : Fin d, if m.1 ≤ l.1 then legInvSq u (τ l) else 0) * δ m := rfl
        _ = ∑ m : Fin d, ∑ l : Fin d, if m.1 ≤ l.1 then legInvSq u (τ l) * δ m else 0 := by
              refine Finset.sum_congr rfl fun m _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun l _ => ?_
              split_ifs <;> ring
        _ = ∑ l : Fin d, ∑ m : Fin d, if m.1 ≤ l.1 then legInvSq u (τ l) * δ m else 0 :=
              Finset.sum_comm
        _ = ∑ l : Fin d, legInvSq u (τ l) * y (τ l) := by
              refine Finset.sum_congr rfl fun l _ => ?_
              have hpull :
                  (∑ m : Fin d, if m.1 ≤ l.1 then legInvSq u (τ l) * δ m else 0) =
                    legInvSq u (τ l) * ∑ m : Fin d, if m.1 ≤ l.1 then δ m else 0 := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun m _ => ?_
                split_ifs <;> ring
              rw [hpull, hpref l]
        _ = ∑ i : Fin d, legInvSq u i * y i :=
              Equiv.sum_comp τ (fun i => legInvSq u i * y i)
    have hβs_le : (∑ m : Fin d, βs m) ≤ 1 := hβs_sum_eq.trans_le hy_sum
    let β : Fin (d + 1) → ℝ := Fin.cases (1 - ∑ m : Fin d, βs m) βs
    have hβ_nn : ∀ k : Fin (d + 1), 0 ≤ β k :=
      Fin.cases (show 0 ≤ 1 - ∑ m : Fin d, βs m by linarith) hβs_nn
    have hβ_sum : (∑ k : Fin (d + 1), β k) = 1 := by
      rw [Fin.sum_univ_succ]
      change (1 - ∑ m : Fin d, βs m) + ∑ m : Fin d, βs m = 1
      ring
    have hβ_comb : (∑ k : Fin (d + 1), β k • cornerVertex (v' 0) u τ k) = x := by
      rw [Fin.sum_univ_succ]
      change (1 - ∑ m : Fin d, βs m) • v' 0 +
        ∑ m : Fin d, βs m • (v' 0 + cornerLeg u τ m) = x
      have hv0_split :
          (1 - ∑ m : Fin d, βs m) • v' 0 +
            ∑ m : Fin d, βs m • (v' 0 + cornerLeg u τ m) =
              v' 0 + ∑ m : Fin d, βs m • cornerLeg u τ m := by
        simp_rw [smul_add, Finset.sum_add_distrib, ← Finset.sum_smul]
        module
      rw [hv0_split, hx_eq]
      congr 1
      calc
        (∑ m : Fin d, βs m • cornerLeg u τ m)
            = ∑ m : Fin d, δ m • ∑ l : Fin d,
                if m.1 ≤ l.1 then legInvSq u (τ l) • u (τ l) else 0 := by
              refine Finset.sum_congr rfl fun m _ => ?_
              dsimp only [βs, cornerLeg]
              rw [smul_smul]
              congr 1
              have hne_t : tailInvSq u τ m ≠ 0 := (tailInvSq_pos hu_ne τ m).ne'
              field_simp [hne_t]
        _ = ∑ m : Fin d, ∑ l : Fin d,
              (if m.1 ≤ l.1 then δ m * legInvSq u (τ l) else 0) • u (τ l) := by
              refine Finset.sum_congr rfl fun m _ => ?_
              rw [Finset.smul_sum]
              refine Finset.sum_congr rfl fun l _ => ?_
              split_ifs <;> simp [smul_smul]
        _ = ∑ l : Fin d, ∑ m : Fin d,
              (if m.1 ≤ l.1 then δ m * legInvSq u (τ l) else 0) • u (τ l) := Finset.sum_comm
        _ = ∑ l : Fin d, (legInvSq u (τ l) * y (τ l)) • u (τ l) := by
              refine Finset.sum_congr rfl fun l _ => ?_
              rw [← Finset.sum_smul]
              congr 1
              have hpull :
                  (∑ m : Fin d, if m.1 ≤ l.1 then δ m * legInvSq u (τ l) else 0) =
                    legInvSq u (τ l) * ∑ m : Fin d, if m.1 ≤ l.1 then δ m else 0 := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun m _ => ?_
                split_ifs <;> ring
              rw [hpull, hpref l]
        _ = ∑ i : Fin d, (legInvSq u i * y i) • u i :=
              Equiv.sum_comp τ (fun i => (legInvSq u i * y i) • u i)
    rw [Set.mem_iUnion]
    refine ⟨e.symm τ, ?_⟩
    rw [e.apply_symm_apply]
    exact mem_convexHull_of_exists_fintype β (cornerVertex (v' 0) u τ)
      hβ_nn hβ_sum (fun k => ⟨k, rfl⟩) hβ_comb

private lemma monotone_inner_on_cornerPiece {d : ℕ}
    (v₀ : EuclideanSpace ℝ (Fin d))
    {u : Fin d → EuclideanSpace ℝ (Fin d)}
    (hu_ne : ∀ m : Fin d, u m ≠ 0)
    (hu_orth : ∀ m n : Fin d, m ≠ n → inner ℝ (u m) (u n) = 0)
    (τ : Equiv.Perm (Fin d)) {z : EuclideanSpace ℝ (Fin d)}
    (hz : z ∈ convexHull ℝ (Set.range (cornerVertex v₀ u τ))) :
    Monotone (fun r : Fin d => inner ℝ (z - v₀) (u (τ r))) := by
  intro r₁ r₂ hr
  have hconv : Convex ℝ {x : EuclideanSpace ℝ (Fin d) |
      inner ℝ (x - v₀) (u (τ r₁)) ≤ inner ℝ (x - v₀) (u (τ r₂))} := by
    intro p hp q hq a b ha hb hab
    change inner ℝ (p - v₀) (u (τ r₁)) ≤ inner ℝ (p - v₀) (u (τ r₂)) at hp
    change inner ℝ (q - v₀) (u (τ r₁)) ≤ inner ℝ (q - v₀) (u (τ r₂)) at hq
    change inner ℝ (a • p + b • q - v₀) (u (τ r₁)) ≤ inner ℝ (a • p + b • q - v₀) (u (τ r₂))
    have hcomb : a • p + b • q - v₀ = a • (p - v₀) + b • (q - v₀) := by
      have hv0 : v₀ = (a + b) • v₀ := by rw [hab, one_smul]
      nth_rw 1 [hv0]
      module
    rw [hcomb, inner_add_left, inner_add_left,
      real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_left]
    nlinarith
  refine convexHull_min ?_ hconv hz
  rintro x ⟨k, rfl⟩
  change inner ℝ (cornerVertex v₀ u τ k - v₀) (u (τ r₁)) ≤
    inner ℝ (cornerVertex v₀ u τ k - v₀) (u (τ r₂))
  by_cases hk0 : k = 0
  · subst hk0
    change inner ℝ (v₀ - v₀) (u (τ r₁)) ≤ inner ℝ (v₀ - v₀) (u (τ r₂))
    simp
  · obtain ⟨m, rfl⟩ := Fin.eq_succ_of_ne_zero hk0
    have hsub : cornerVertex v₀ u τ m.succ - v₀ = cornerLeg u τ m := by
      change (v₀ + cornerLeg u τ m) - v₀ = cornerLeg u τ m
      abel
    rw [hsub, inner_cornerLeg hu_ne hu_orth τ m r₁, inner_cornerLeg hu_ne hu_orth τ m r₂]
    by_cases hmr₁ : m.1 ≤ r₁.1
    · have hmr₂ : m.1 ≤ r₂.1 := le_trans hmr₁ (Fin.le_def.mp hr)
      simp [hmr₁, hmr₂]
    · simp only [hmr₁, ↓reduceIte]
      split_ifs
      · exact inv_nonneg.mpr (tailInvSq_pos hu_ne τ m).le
      · exact le_refl 0

private lemma strictMono_inner_on_interior_cornerPiece {d : ℕ}
    (v₀ : EuclideanSpace ℝ (Fin d))
    {u : Fin d → EuclideanSpace ℝ (Fin d)}
    (hu_ne : ∀ m : Fin d, u m ≠ 0)
    (hu_orth : ∀ m n : Fin d, m ≠ n → inner ℝ (u m) (u n) = 0)
    (τ : Equiv.Perm (Fin d)) {z : EuclideanSpace ℝ (Fin d)}
    (hz : z ∈ interior (convexHull ℝ (Set.range (cornerVertex v₀ u τ)))) :
    StrictMono (fun r : Fin d => inner ℝ (z - v₀) (u (τ r))) := by
  intro r₁ r₂ hr
  have hr_ne : r₁ ≠ r₂ := ne_of_lt hr
  have hτ_ne : τ r₁ ≠ τ r₂ := fun h => hr_ne (τ.injective h)
  have hu₂_pos : 0 < ‖u (τ r₂)‖ := norm_pos_iff.mpr (hu_ne (τ r₂))
  rcases Metric.isOpen_iff.mp isOpen_interior z hz with ⟨rad, hrad_pos, hball⟩
  let ε : ℝ := rad / (2 * ‖u (τ r₂)‖)
  have hε_pos : 0 < ε := div_pos hrad_pos (mul_pos zero_lt_two hu₂_pos)
  let z' : EuclideanSpace ℝ (Fin d) := z - ε • u (τ r₂)
  have hz'_ball : z' ∈ Metric.ball z rad := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hdiff : z' - z = -(ε • u (τ r₂)) := by dsimp only [z']; abel
    rw [hdiff, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hε_pos]
    have hεu : ε * ‖u (τ r₂)‖ = rad / 2 := by
      dsimp only [ε]
      field_simp [hu₂_pos.ne']
    linarith
  have hz'_mem : z' ∈ convexHull ℝ (Set.range (cornerVertex v₀ u τ)) :=
    interior_subset (hball hz'_ball)
  have hz'_le : inner ℝ (z' - v₀) (u (τ r₁)) ≤ inner ℝ (z' - v₀) (u (τ r₂)) :=
    monotone_inner_on_cornerPiece v₀ hu_ne hu_orth τ hz'_mem (le_of_lt hr)
  have hsub : z' - v₀ = (z - v₀) - ε • u (τ r₂) := by dsimp only [z']; abel
  have hi₁ : inner ℝ (z' - v₀) (u (τ r₁)) = inner ℝ (z - v₀) (u (τ r₁)) := by
    rw [hsub, inner_sub_left, real_inner_smul_left, hu_orth (τ r₂) (τ r₁) hτ_ne.symm,
      mul_zero, sub_zero]
  have hi₂ : inner ℝ (z' - v₀) (u (τ r₂)) =
      inner ℝ (z - v₀) (u (τ r₂)) - ε * ‖u (τ r₂)‖ ^ 2 := by
    rw [hsub, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  have hdrop : 0 < ε * ‖u (τ r₂)‖ ^ 2 := mul_pos hε_pos (sq_pos_of_pos hu₂_pos)
  linarith

private lemma disjoint_interior_cornerPiece {d : ℕ}
    (v₀ : EuclideanSpace ℝ (Fin d))
    {u : Fin d → EuclideanSpace ℝ (Fin d)}
    (hu_ne : ∀ m : Fin d, u m ≠ 0)
    (hu_orth : ∀ m n : Fin d, m ≠ n → inner ℝ (u m) (u n) = 0)
    {τ₁ τ₂ : Equiv.Perm (Fin d)} (hτ : τ₁ ≠ τ₂) :
    Disjoint (interior (convexHull ℝ (Set.range (cornerVertex v₀ u τ₁))))
      (interior (convexHull ℝ (Set.range (cornerVertex v₀ u τ₂)))) := by
  rw [Set.disjoint_left]
  intro z hz₁ hz₂
  let f : Fin d → ℝ := fun l => inner ℝ (z - v₀) (u l)
  have hs₁ : StrictMono (f ∘ τ₁) :=
    strictMono_inner_on_interior_cornerPiece v₀ hu_ne hu_orth τ₁ hz₁
  have hs₂ : StrictMono (f ∘ τ₂) :=
    strictMono_inner_on_interior_cornerPiece v₀ hu_ne hu_orth τ₂ hz₂
  have hfeq : f ∘ τ₁ = f ∘ τ₂ := Tuple.unique_monotone hs₁.monotone hs₂.monotone
  apply hτ
  apply Equiv.ext
  intro r
  have hr : (f ∘ τ₁) r = (f ∘ τ₁) (τ₁.symm (τ₂ r)) := by
    have hfr := congr_fun hfeq r
    simpa [Function.comp_apply] using hfr
  have hinj := hs₁.injective hr
  have happly := congr_arg τ₁ hinj
  simpa using happly

theorem OMA.solution :
    OMA.R_wp_dissection_into_orthoschemes_is_it_possible_for_simplices_of_every_dimension_R1_H1_R1.H1 := by
  intro d _hd3 _hd5 v hv hspec
  rcases hspec with hreg | hcorner
  · rcases hreg with ⟨r, _hr, hdist⟩
    let e : Fin ((d + 1).factorial) ≃ Equiv.Perm (Fin (d + 1)) :=
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_perm, Fintype.card_fin])).symm
    refine ⟨(d + 1).factorial,
      fun idx => convexHull ℝ (Set.range (baryVertex v (e idx))), ?_, ?_, ?_⟩
    · intro idx
      exact isOrthoscheme_barycentric_regular hv hdist (e idx)
    · exact barycentric_iUnion_eq_convexHull v hv e
    · intro idx₁ idx₂ hne
      exact disjoint_interior_barycentric v hv (fun h => hne (e.injective h))
  · rcases hcorner with ⟨i₀, horth⟩
    let σ₀ : Equiv.Perm (Fin (d + 1)) := Equiv.swap 0 i₀
    let v' : Fin (d + 1) → EuclideanSpace ℝ (Fin d) := v ∘ σ₀
    have hv' : AffineIndependent ℝ v' := hv.comp_embedding σ₀.toEmbedding
    have hrange_v' : Set.range v' = Set.range v := σ₀.surjective.range_comp v
    let u : Fin d → EuclideanSpace ℝ (Fin d) := fun m => v' m.succ - v' 0
    have hu_ne : ∀ m : Fin d, u m ≠ 0 := by
      intro m h0
      have heq : v' m.succ = v' 0 := sub_eq_zero.mp h0
      exact Fin.succ_ne_zero m (hv'.injective heq)
    have hu_orth : ∀ m n : Fin d, m ≠ n → inner ℝ (u m) (u n) = 0 := by
      intro m n hmn
      have hm_ne : σ₀ m.succ ≠ i₀ := by
        intro h
        have h0 : σ₀ m.succ = σ₀ 0 := by simpa [σ₀] using h
        exact Fin.succ_ne_zero m (σ₀.injective h0)
      have hn_ne : σ₀ n.succ ≠ i₀ := by
        intro h
        have h0 : σ₀ n.succ = σ₀ 0 := by simpa [σ₀] using h
        exact Fin.succ_ne_zero n (σ₀.injective h0)
      have hmn_σ : σ₀ m.succ ≠ σ₀ n.succ := fun h => by
        have hs : m.succ = n.succ := σ₀.injective h
        have hv_eq : (m.succ : ℕ) = (n.succ : ℕ) := congr_arg Fin.val hs
        simp only [Fin.val_succ] at hv_eq
        exact hmn (Fin.ext (by omega))
      change inner ℝ (v (σ₀ m.succ) - v (σ₀ 0)) (v (σ₀ n.succ) - v (σ₀ 0)) = 0
      rw [Equiv.swap_apply_left]
      exact horth (σ₀ m.succ) (σ₀ n.succ) hm_ne hn_ne hmn_σ
    let e : Fin (d.factorial) ≃ Equiv.Perm (Fin d) :=
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_perm, Fintype.card_fin])).symm
    refine ⟨d.factorial,
      fun idx => convexHull ℝ (Set.range (cornerVertex (v' 0) u (e idx))), ?_, ?_, ?_⟩
    · intro idx
      exact isOrthoscheme_cornerPiece (v' 0) hu_ne hu_orth (e idx)
    · rw [← hrange_v']
      exact corner_iUnion_eq_convexHull v' hu_ne hu_orth e
    · intro idx₁ idx₂ hne
      exact disjoint_interior_cornerPiece (v' 0) hu_ne hu_orth (fun h => hne (e.injective h))
