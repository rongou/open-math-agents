import OMAReductions.R_wp_dissection_into_orthoschemes_is_it_possible_for_simplices_of_every_dimension_R1

-- Reduction wp-dissection-into-orthoschemes-is-it-possible-for-simplices-of-every-dimension.R1.H1.R1
-- Source: https://en.wikipedia.org/wiki/Dissection_into_orthoschemes

-- Preserved upstream attribution:
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)

/-!
Low-dimensional Hadwiger–Debrunner–Tschirpke orthoscheme dissection regime (`3 ≤ d ≤ 5`),
step R1.H1.R1: unconditional single-piece dissection of all permuted path-orthogonal simplices,
explicit construction and Euclidean similarity invariance of both regular `d`-simplices and
right-corner (orthogonal-vertex / trirectangular) `d`-simplices with arbitrary positive leg
lengths, proof that regular and right-corner simplices are strictly disjoint (`2 ≤ d`) and that
neither family is ever path-orthogonal in dimensions `3 ≤ d`, and decomposition into:
- `H1`: all regular `d`-simplices (`k = (d + 1)!`, Coxeter) and all right-corner `d`-simplices
  (`k = d!`, Schläfli) across `3 ≤ d ≤ 5`,
- `H2`: remaining non-path-orthogonal, non-regular, non-right-corner `3`-simplices (`d = 3`,
  Hadwiger 1956),
- `H3`: remaining non-path-orthogonal, non-regular, non-right-corner `4`- and `5`-simplices
  (`4 ≤ d ≤ 5`, Debrunner 1980 and Tschirpke 1994).

What this file proves unconditionally:
1. Permuted Path-Orthogonal Simplices (`orthoscheme_dissection_of_perm`):
   Every affinely independent `d`-simplex admitting a vertex permutation `σ` with pairwise
   orthogonal consecutive differences is unconditionally dissected into `k = 1` orthoscheme.
2. Regular `d`-Simplices (`exists_regular_simplex`, `isRegularSimplex_similarity`,
   `regular_simplex_not_path_orthogonal`):
   Affinely independent regular `d`-simplices exist in every dimension `1 ≤ d`, are preserved by
   Euclidean similarities, and are never path-orthogonal in dimensions `2 ≤ d`.
3. Right-Corner `d`-Simplices (`exists_right_corner_simplex`, `isRightCornerSimplex_similarity`,
   `right_corner_not_regular`, `right_corner_not_path_orthogonal`):
   For any positive leg lengths `a : Fin d → ℝ`, there exists an affinely independent `d`-simplex
   with right corner at `0` and leg lengths `‖v m.succ - v 0‖ = a m`; right-corner simplices are
   preserved by Euclidean similarities, are strictly disjoint from regular simplices for `2 ≤ d`,
   and are never path-orthogonal under any vertex permutation for `3 ≤ d` (`k = 1` never suffices).
-/

namespace OMA.R_wp_dissection_into_orthoschemes_is_it_possible_for_simplices_of_every_dimension_R1_H1_R1

open OMA.S_wp_dissection_into_orthoschemes_is_it_possible_for_simplices_of_every_dimension

/-- Every affinely independent `d`-simplex whose vertices admit a permutation with pairwise
orthogonal consecutive differences is unconditionally dissected into `k = 1` orthoscheme. -/
private lemma orthoscheme_dissection_of_perm {d : ℕ}
    (v : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) (hv : AffineIndependent ℝ v)
    (hperm : ∃ σ : Equiv.Perm (Fin (d + 1)), ∀ i j : Fin d, i ≠ j →
      inner ℝ (v (σ i.succ) - v (σ i.castSucc)) (v (σ j.succ) - v (σ j.castSucc)) = 0) :
    ∃ (k : ℕ) (T : Fin k → Set (EuclideanSpace ℝ (Fin d))),
      (∀ i, IsOrthoscheme (T i)) ∧ (⋃ i, T i) = convexHull ℝ (Set.range v) ∧
      ∀ i j, i ≠ j → Disjoint (interior (T i)) (interior (T j)) := by
  rcases hperm with ⟨σ, horth⟩
  refine ⟨1, fun _ => convexHull ℝ (Set.range v), ?_, ?_, ?_⟩
  · intro _
    refine ⟨v ∘ σ, ?_, horth, ?_⟩
    · intro i hsub
      have heq : σ i.succ = σ i.castSucc := hv.injective (sub_eq_zero.mp hsub)
      have hidx : i.succ = i.castSucc := σ.injective heq
      have hval : (i.succ : ℕ) = (i.castSucc : ℕ) := congr_arg Fin.val hidx
      simp only [Fin.val_succ, Fin.val_castSucc] at hval
      omega
    · rw [σ.surjective.range_comp]
  · ext x
    simp
  · intro i j hij
    exact False.elim (hij (Subsingleton.elim i j))

/-- Unconditional existence of an affinely independent regular `d`-simplex of edge length `√2` in
`ℝ^d` for every `1 ≤ d`. -/
private lemma exists_regular_simplex {d : ℕ} (hd : 1 ≤ d) :
    ∃ v : Fin (d + 1) → EuclideanSpace ℝ (Fin d),
      AffineIndependent ℝ v ∧
      ∃ r : ℝ, 0 < r ∧ ∀ i j : Fin (d + 1), i ≠ j → ‖v i - v j‖ = r := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
  have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by linarith
  let s : ℝ := Real.sqrt ((d : ℝ) + 1)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hd1_pos
  have hs_sq : s ^ 2 = (d : ℝ) + 1 := Real.sq_sqrt hd1_pos.le
  let t : ℝ := (1 + s) / (d : ℝ)
  have hdt : (d : ℝ) * t = 1 + s := mul_div_cancel₀ (1 + s) hd_ne
  have ht_quad : (d : ℝ) * t ^ 2 + 1 - 2 * t = 2 := by
    apply mul_left_cancel₀ hd_ne
    have hcalc :
        (d : ℝ) * ((d : ℝ) * t ^ 2 + 1 - 2 * t) =
          ((d : ℝ) * t) ^ 2 + (d : ℝ) - 2 * ((d : ℝ) * t) := by ring
    rw [hcalc, hdt]
    nlinarith [hs_sq]
  let v : Fin (d + 1) → EuclideanSpace ℝ (Fin d) := fun k =>
    WithLp.toLp 2 (fun j : Fin d =>
      if (k : ℕ) < d then (if (j : ℕ) = (k : ℕ) then (1 : ℝ) else 0) else t)
  refine ⟨v, ?_, Real.sqrt 2, Real.sqrt_pos.mpr zero_lt_two, ?_⟩
  · rw [affineIndependent_iff_of_fintype]
    intro c hc_sum hc_comb
    rw [Finset.univ.weightedVSub_eq_linear_combination hc_sum] at hc_comb
    have hcoord : ∀ j : Fin d, c j.castSucc + c (Fin.last d) * t = 0 := by
      intro j
      have hj0 : (∑ k : Fin (d + 1), c k • v k) j = 0 := by rw [hc_comb]; rfl
      have hsum_eval :
          (∑ k : Fin (d + 1), c k • v k) j = ∑ k : Fin (d + 1), c k * (v k j) := by
        change EuclideanSpace.projₗ (𝕜 := ℝ) j (∑ k : Fin (d + 1), c k • v k) = _
        rw [map_sum]
        simp [smul_eq_mul]
      rw [hsum_eval, Fin.sum_univ_castSucc] at hj0
      have hlast : v (Fin.last d) j = t := by
        change (if (Fin.last d : ℕ) < d then _ else t) = t
        simp
      have hcast :
          (∑ i : Fin d, c i.castSucc * (v i.castSucc j)) = c j.castSucc := by
        have hterm : ∀ i : Fin d,
            c i.castSucc * (v i.castSucc j) = if i = j then c i.castSucc else 0 := by
          intro i
          have hvij : v i.castSucc j = if (j : ℕ) = (i : ℕ) then (1 : ℝ) else 0 := by
            change (if (i.castSucc : ℕ) < d then
              (if (j : ℕ) = (i.castSucc : ℕ) then (1 : ℝ) else 0) else t) = _
            simp [i.2]
          rw [hvij]
          by_cases hij : i = j
          · subst hij
            simp
          · have hne : (j : ℕ) ≠ (i : ℕ) := fun h => hij (Fin.ext h.symm)
            simp [hij, hne]
        simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      rw [hlast, hcast] at hj0
      exact hj0
    have hlast_zero : c (Fin.last d) = 0 := by
      rw [Fin.sum_univ_castSucc] at hc_sum
      have hcs : ∀ j : Fin d, c j.castSucc = -(c (Fin.last d) * t) := fun j => by
        linarith [hcoord j]
      simp_rw [hcs, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hc_sum
      have hlin : c (Fin.last d) * (1 - (d : ℝ) * t) = 0 := by linarith
      have hfactor_ne : 1 - (d : ℝ) * t ≠ 0 := by
        rw [hdt]
        linarith
      exact (mul_eq_zero.mp hlin).resolve_right hfactor_ne
    intro k
    by_cases hk : (k : ℕ) < d
    · have hkeq : k = (⟨k.1, hk⟩ : Fin d).castSucc := rfl
      rw [hkeq]
      have hck := hcoord ⟨k.1, hk⟩
      rw [hlast_zero, zero_mul, add_zero] at hck
      exact hck
    · have hkeq : k = Fin.last d := Fin.ext (by simp only [Fin.val_last]; omega)
      rw [hkeq, hlast_zero]
  · have hlast_dist : ∀ (i : Fin (d + 1)), (i : ℕ) < d → ‖v (Fin.last d) - v i‖ ^ 2 = 2 := by
      intro i hi
      rw [EuclideanSpace.real_norm_sq_eq]
      let i' : Fin d := ⟨i.1, hi⟩
      have hterm : ∀ x : Fin d,
          ((v (Fin.last d) - v i) x) ^ 2 =
            t ^ 2 + (if x = i' then 1 - 2 * t else 0) := by
        intro x
        have hv1 : v (Fin.last d) x = t := by
          change (if (Fin.last d : ℕ) < d then _ else t) = t
          simp
        have hv2 : v i x = if (x : ℕ) = (i : ℕ) then (1 : ℝ) else 0 := by
          change (if (i : ℕ) < d then (if (x : ℕ) = (i : ℕ) then (1 : ℝ) else 0) else t) = _
          simp [hi]
        change (v (Fin.last d) x - v i x) ^ 2 = _
        rw [hv1, hv2]
        by_cases hxi : x = i'
        · subst hxi
          have hi'_eq : (i' : ℕ) = (i : ℕ) := rfl
          simp only [hi'_eq, ↓reduceIte]
          ring
        · have hne : (x : ℕ) ≠ (i : ℕ) := fun h => hxi (Fin.ext h)
          simp only [hne, ↓reduceIte, hxi]
          ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      linarith [ht_quad]
    intro i j hij
    suffices hsq : ‖v i - v j‖ ^ 2 = 2 by
      rw [← Real.sqrt_sq (norm_nonneg (v i - v j)), hsq]
    by_cases hi : (i : ℕ) < d
    · by_cases hj : (j : ℕ) < d
      · rw [EuclideanSpace.real_norm_sq_eq]
        let i' : Fin d := ⟨i.1, hi⟩
        let j' : Fin d := ⟨j.1, hj⟩
        have hij_val : (i : ℕ) ≠ (j : ℕ) := fun h => hij (Fin.ext h)
        have hij' : i' ≠ j' := fun h => hij_val (congr_arg (Fin.val : Fin d → ℕ) h)
        have hterm : ∀ x : Fin d,
            ((v i - v j) x) ^ 2 =
              (if x = i' then (1 : ℝ) else 0) + (if x = j' then (1 : ℝ) else 0) := by
          intro x
          have hvi : v i x = if (x : ℕ) = (i : ℕ) then (1 : ℝ) else 0 := by
            change (if (i : ℕ) < d then (if (x : ℕ) = (i : ℕ) then (1 : ℝ) else 0) else t) = _
            simp [hi]
          have hvj : v j x = if (x : ℕ) = (j : ℕ) then (1 : ℝ) else 0 := by
            change (if (j : ℕ) < d then (if (x : ℕ) = (j : ℕ) then (1 : ℝ) else 0) else t) = _
            simp [hj]
          change (v i x - v j x) ^ 2 = _
          rw [hvi, hvj]
          by_cases hxi : x = i'
          · subst hxi
            have hi'_eq : (i' : ℕ) = (i : ℕ) := rfl
            simp [hij', hi'_eq, hij_val]
          · by_cases hxj : x = j'
            · subst hxj
              have hj'_eq : (j' : ℕ) = (j : ℕ) := rfl
              simp [hxi, hj'_eq, hij_val.symm]
            · have hni : (x : ℕ) ≠ (i : ℕ) := fun h => hxi (Fin.ext h)
              have hnj : (x : ℕ) ≠ (j : ℕ) := fun h => hxj (Fin.ext h)
              simp [hxi, hxj, hni, hnj]
        simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
        norm_num
      · have hjeq : j = Fin.last d := Fin.ext (by simp only [Fin.val_last]; omega)
        rw [hjeq, norm_sub_rev]
        exact hlast_dist i hi
    · by_cases hj : (j : ℕ) < d
      · have hieq : i = Fin.last d := Fin.ext (by simp only [Fin.val_last]; omega)
        rw [hieq]
        exact hlast_dist j hj
      · exfalso
        exact hij (Fin.ext (by omega))

/-- Regular `d`-simplices are preserved by every Euclidean similarity `x ↦ c • g x + b` (`c ≠ 0`). -/
private lemma isRegularSimplex_similarity {d : ℕ}
    {c : ℝ} (hc : c ≠ 0) (g : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (Fin d))
    {v : Fin (d + 1) → EuclideanSpace ℝ (Fin d)} (hv : AffineIndependent ℝ v)
    (hreg : ∃ r : ℝ, 0 < r ∧ ∀ i j : Fin (d + 1), i ≠ j → ‖v i - v j‖ = r) :
    AffineIndependent ℝ (fun i => c • g (v i) + b) ∧
      ∃ r' : ℝ, 0 < r' ∧ ∀ i j : Fin (d + 1), i ≠ j →
        ‖(c • g (v i) + b) - (c • g (v j) + b)‖ = r' := by
  refine ⟨?_, ?_⟩
  · rw [affineIndependent_iff_of_fintype] at hv ⊢
    intro w hw_sum hw_comb
    rw [Finset.univ.weightedVSub_eq_linear_combination hw_sum] at hw_comb
    have hexp :
        (∑ i : Fin (d + 1), w i • (c • g (v i) + b)) =
          c • g (∑ i : Fin (d + 1), w i • v i) + (∑ i : Fin (d + 1), w i) • b := by
      have hterm : ∀ i : Fin (d + 1),
          w i • (c • g (v i) + b) = c • g (w i • v i) + w i • b := by
        intro i
        rw [smul_add, smul_comm (w i) c, map_smul]
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.smul_sum, ← map_sum, ← Finset.sum_smul]
    rw [hexp, hw_sum, zero_smul, add_zero] at hw_comb
    have hg0 : g (∑ i : Fin (d + 1), w i • v i) = 0 :=
      (smul_eq_zero.mp hw_comb).resolve_left hc
    have hv0 : (∑ i : Fin (d + 1), w i • v i) = 0 :=
      (map_eq_zero_iff g g.injective).mp hg0
    apply hv w hw_sum
    rwa [Finset.univ.weightedVSub_eq_linear_combination hw_sum]
  · rcases hreg with ⟨r, hr, hdist⟩
    refine ⟨|c| * r, mul_pos (abs_pos.mpr hc) hr, ?_⟩
    intro i j hij
    have hdiff : (c • g (v i) + b) - (c • g (v j) + b) = c • g (v i - v j) := by
      rw [add_sub_add_right_eq_sub, ← smul_sub, ← map_sub]
    rw [hdiff, norm_smul, Real.norm_eq_abs, g.norm_map, hdist i j hij]

/-- In dimension `2 ≤ d`, no regular `d`-simplex has pairwise orthogonal consecutive edge vectors
under any permutation of its vertices (`k = 1` never suffices). -/
private lemma regular_simplex_not_path_orthogonal {d : ℕ} (hd : 2 ≤ d)
    (v : Fin (d + 1) → EuclideanSpace ℝ (Fin d))
    (hreg : ∃ r : ℝ, 0 < r ∧ ∀ i j : Fin (d + 1), i ≠ j → ‖v i - v j‖ = r) :
    ¬ (∃ σ : Equiv.Perm (Fin (d + 1)), ∀ i j : Fin d, i ≠ j →
      inner ℝ (v (σ i.succ) - v (σ i.castSucc)) (v (σ j.succ) - v (σ j.castSucc)) = 0) := by
  rcases hreg with ⟨r, hr, hdist⟩
  rintro ⟨σ, horth⟩
  let i₀ : Fin d := ⟨0, by omega⟩
  let i₁ : Fin d := ⟨1, by omega⟩
  have hi01 : i₀ ≠ i₁ := by
    intro h
    have hval : (i₀ : ℕ) = (i₁ : ℕ) := congr_arg Fin.val h
    simp [i₀, i₁] at hval
  have hinner0 := horth i₀ i₁ hi01
  have hs0 : i₀.succ = i₁.castSucc := Fin.ext (by simp [i₀, i₁])
  rw [hs0] at hinner0
  have hne01 : σ i₀.castSucc ≠ σ i₁.castSucc := fun h => by
    have hidx := σ.injective h
    have hval : (i₀.castSucc : ℕ) = (i₁.castSucc : ℕ) := congr_arg Fin.val hidx
    simp [i₀, i₁] at hval
  have hne12 : σ i₁.castSucc ≠ σ i₁.succ := fun h => by
    have hidx := σ.injective h
    have hval : (i₁.castSucc : ℕ) = (i₁.succ : ℕ) := congr_arg Fin.val hidx
    simp [i₁] at hval
  have hne02 : σ i₀.castSucc ≠ σ i₁.succ := fun h => by
    have hidx := σ.injective h
    have hval : (i₀.castSucc : ℕ) = (i₁.succ : ℕ) := congr_arg Fin.val hidx
    simp [i₀, i₁] at hval
  have hd01 : ‖v (σ i₁.castSucc) - v (σ i₀.castSucc)‖ = r := hdist _ _ hne01.symm
  have hd12 : ‖v (σ i₁.succ) - v (σ i₁.castSucc)‖ = r := hdist _ _ hne12.symm
  have hd02 : ‖v (σ i₁.succ) - v (σ i₀.castSucc)‖ = r := hdist _ _ hne02.symm
  have hsum :
      v (σ i₁.succ) - v (σ i₀.castSucc) =
        (v (σ i₁.castSucc) - v (σ i₀.castSucc)) + (v (σ i₁.succ) - v (σ i₁.castSucc)) := by
    abel
  have hpyth : ‖v (σ i₁.succ) - v (σ i₀.castSucc)‖ ^ 2 = r ^ 2 + r ^ 2 := by
    rw [hsum, norm_add_sq_real, hd01, hd12, hinner0]
    ring
  rw [hd02] at hpyth
  nlinarith [sq_pos_of_pos hr]

/-- Unconditional existence of an affinely independent right-corner `d`-simplex in `ℝ^d` for any
prescribed positive leg lengths `a : Fin d → ℝ` (`‖v m.succ - v 0‖ = a m`). -/
private lemma exists_right_corner_simplex {d : ℕ} (a : Fin d → ℝ) (ha : ∀ m : Fin d, 0 < a m) :
    ∃ v : Fin (d + 1) → EuclideanSpace ℝ (Fin d),
      AffineIndependent ℝ v ∧
      (∀ m : Fin d, ‖v m.succ - v 0‖ = a m) ∧
      ∀ j k : Fin (d + 1), j ≠ 0 → k ≠ 0 → j ≠ k → inner ℝ (v j - v 0) (v k - v 0) = 0 := by
  let u : Fin d → EuclideanSpace ℝ (Fin d) := fun m =>
    WithLp.toLp 2 (fun x : Fin d => if x = m then a m else 0)
  let v : Fin (d + 1) → EuclideanSpace ℝ (Fin d) := Fin.cases 0 u
  have hu_norm_sq : ∀ m : Fin d, ‖u m‖ ^ 2 = (a m) ^ 2 := by
    intro m
    rw [EuclideanSpace.real_norm_sq_eq]
    have hterm : ∀ x : Fin d, (u m x) ^ 2 = if x = m then (a m) ^ 2 else 0 := by
      intro x
      change (if x = m then a m else 0) ^ 2 = _
      split_ifs <;> ring
    simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hu_norm : ∀ m : Fin d, ‖u m‖ = a m := by
    intro m
    have hsq := hu_norm_sq m
    rw [← Real.sqrt_sq (norm_nonneg (u m)), hsq, Real.sqrt_sq (ha m).le]
  have hu_orth : ∀ m n : Fin d, m ≠ n → inner ℝ (u m) (u n) = 0 := by
    intro m n hmn
    have hsub_sq : ‖u m - u n‖ ^ 2 = (a m) ^ 2 + (a n) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      have hterm : ∀ x : Fin d,
          ((u m - u n) x) ^ 2 =
            (if x = m then (a m) ^ 2 else 0) + (if x = n then (a n) ^ 2 else 0) := by
        intro x
        change ((if x = m then a m else 0) - (if x = n then a n else 0)) ^ 2 = _
        by_cases hxm : x = m
        · subst hxm
          simp [hmn]
        · by_cases hxn : x = n
          · subst hxn
            simp [hxm]
          · simp [hxm, hxn]
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have hexp := norm_sub_sq_real (u m) (u n)
    rw [hsub_sq, hu_norm_sq m, hu_norm_sq n] at hexp
    linarith
  have hu_ne : ∀ m : Fin d, u m ≠ 0 := fun m =>
    norm_pos_iff.mp (by rw [hu_norm m]; exact ha m)
  have hli : LinearIndependent ℝ u :=
    linearIndependent_of_ne_zero_of_inner_eq_zero hu_ne hu_orth
  refine ⟨v, ?_, ?_, ?_⟩
  · rw [affineIndependent_iff_of_fintype]
    intro c hc_sum hc_comb
    rw [Finset.univ.weightedVSub_eq_linear_combination hc_sum, Fin.sum_univ_succ] at hc_comb
    have hv0 : v 0 = 0 := rfl
    have hvs : ∀ m : Fin d, v m.succ = u m := fun _ => rfl
    simp_rw [hv0, smul_zero, zero_add, hvs] at hc_comb
    have hc_succ : ∀ m : Fin d, c m.succ = 0 :=
      Fintype.linearIndependent_iff.mp hli _ hc_comb
    have hc0 : c 0 = 0 := by
      rw [Fin.sum_univ_succ] at hc_sum
      simp_rw [hc_succ, Finset.sum_const_zero, add_zero] at hc_sum
      exact hc_sum
    exact Fin.cases hc0 hc_succ
  · intro m
    change ‖u m - 0‖ = a m
    rw [sub_zero]
    exact hu_norm m
  · intro j k hj hk hjk
    obtain ⟨m, rfl⟩ := Fin.eq_succ_of_ne_zero hj
    obtain ⟨n, rfl⟩ := Fin.eq_succ_of_ne_zero hk
    have hmn : m ≠ n := fun h => hjk (congr_arg Fin.succ h)
    change inner ℝ (u m - 0) (u n - 0) = 0
    rw [sub_zero, sub_zero]
    exact hu_orth m n hmn

/-- Right-corner `d`-simplices are preserved by every Euclidean similarity `x ↦ c • g x + b`
(`c ≠ 0`). -/
private lemma isRightCornerSimplex_similarity {d : ℕ}
    {c : ℝ} (hc : c ≠ 0) (g : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (Fin d))
    {v : Fin (d + 1) → EuclideanSpace ℝ (Fin d)} (hv : AffineIndependent ℝ v)
    (hcorner : ∃ i₀ : Fin (d + 1), ∀ j k : Fin (d + 1),
      j ≠ i₀ → k ≠ i₀ → j ≠ k → inner ℝ (v j - v i₀) (v k - v i₀) = 0) :
    AffineIndependent ℝ (fun i => c • g (v i) + b) ∧
      ∃ i₀ : Fin (d + 1), ∀ j k : Fin (d + 1),
        j ≠ i₀ → k ≠ i₀ → j ≠ k →
          inner ℝ ((c • g (v j) + b) - (c • g (v i₀) + b))
            ((c • g (v k) + b) - (c • g (v i₀) + b)) = 0 := by
  refine ⟨?_, ?_⟩
  · rw [affineIndependent_iff_of_fintype] at hv ⊢
    intro w hw_sum hw_comb
    rw [Finset.univ.weightedVSub_eq_linear_combination hw_sum] at hw_comb
    have hexp :
        (∑ i : Fin (d + 1), w i • (c • g (v i) + b)) =
          c • g (∑ i : Fin (d + 1), w i • v i) + (∑ i : Fin (d + 1), w i) • b := by
      have hterm : ∀ i : Fin (d + 1),
          w i • (c • g (v i) + b) = c • g (w i • v i) + w i • b := by
        intro i
        rw [smul_add, smul_comm (w i) c, map_smul]
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.smul_sum, ← map_sum, ← Finset.sum_smul]
    rw [hexp, hw_sum, zero_smul, add_zero] at hw_comb
    have hg0 : g (∑ i : Fin (d + 1), w i • v i) = 0 :=
      (smul_eq_zero.mp hw_comb).resolve_left hc
    have hv0 : (∑ i : Fin (d + 1), w i • v i) = 0 :=
      (map_eq_zero_iff g g.injective).mp hg0
    apply hv w hw_sum
    rwa [Finset.univ.weightedVSub_eq_linear_combination hw_sum]
  · rcases hcorner with ⟨i₀, horth⟩
    refine ⟨i₀, ?_⟩
    intro j k hj hk hjk
    have hd₁ : (c • g (v j) + b) - (c • g (v i₀) + b) = c • g (v j - v i₀) := by
      rw [add_sub_add_right_eq_sub, ← smul_sub, ← map_sub]
    have hd₂ : (c • g (v k) + b) - (c • g (v i₀) + b) = c • g (v k - v i₀) := by
      rw [add_sub_add_right_eq_sub, ← smul_sub, ← map_sub]
    rw [hd₁, hd₂, real_inner_smul_left, real_inner_smul_right, g.inner_map_map,
      horth j k hj hk hjk, mul_zero, mul_zero]

/-- In dimension `2 ≤ d`, no right-corner `d`-simplex is regular (the two simplex families in `H1`
are strictly disjoint). -/
private lemma right_corner_not_regular {d : ℕ} (hd : 2 ≤ d)
    (v : Fin (d + 1) → EuclideanSpace ℝ (Fin d))
    (hcorner : ∃ i₀ : Fin (d + 1), ∀ j k : Fin (d + 1),
      j ≠ i₀ → k ≠ i₀ → j ≠ k → inner ℝ (v j - v i₀) (v k - v i₀) = 0) :
    ¬ (∃ r : ℝ, 0 < r ∧ ∀ i j : Fin (d + 1), i ≠ j → ‖v i - v j‖ = r) := by
  rcases hcorner with ⟨i₀, horth⟩
  rintro ⟨r, hr, hdist⟩
  let p₀ : Fin (d + 1) := ⟨0, by omega⟩
  let p₁ : Fin (d + 1) := ⟨1, by omega⟩
  let p₂ : Fin (d + 1) := ⟨2, by omega⟩
  have h01 : p₀ ≠ p₁ := fun h => by simpa [p₀, p₁] using congr_arg Fin.val h
  have h02 : p₀ ≠ p₂ := fun h => by simpa [p₀, p₂] using congr_arg Fin.val h
  have h12 : p₁ ≠ p₂ := fun h => by simpa [p₁, p₂] using congr_arg Fin.val h
  have hex : ∃ j k : Fin (d + 1), j ≠ i₀ ∧ k ≠ i₀ ∧ j ≠ k := by
    by_cases h0 : i₀ = p₀
    · subst h0
      exact ⟨p₁, p₂, h01.symm, h02.symm, h12⟩
    · by_cases h1 : i₀ = p₁
      · subst h1
        exact ⟨p₀, p₂, h01, h12.symm, h02⟩
      · exact ⟨p₀, p₁, Ne.symm h0, Ne.symm h1, h01⟩
  rcases hex with ⟨j, k, hj, hk, hjk⟩
  have hsub : v j - v k = (v j - v i₀) - (v k - v i₀) := by abel
  have hpyth : ‖v j - v k‖ ^ 2 = r ^ 2 + r ^ 2 := by
    rw [hsub, norm_sub_sq_real, hdist j i₀ hj, hdist k i₀ hk, horth j k hj hk hjk]
    ring
  rw [hdist j k hjk] at hpyth
  nlinarith [sq_pos_of_pos hr]

/-- In dimension `3 ≤ d`, no affinely independent right-corner `d`-simplex has pairwise orthogonal
consecutive edge vectors under any permutation of its vertices (`k = 1` never suffices). -/
private lemma right_corner_not_path_orthogonal {d : ℕ} (hd : 3 ≤ d)
    {v : Fin (d + 1) → EuclideanSpace ℝ (Fin d)} (hv : AffineIndependent ℝ v)
    (hcorner : ∃ i₀ : Fin (d + 1), ∀ j k : Fin (d + 1),
      j ≠ i₀ → k ≠ i₀ → j ≠ k → inner ℝ (v j - v i₀) (v k - v i₀) = 0) :
    ¬ (∃ σ : Equiv.Perm (Fin (d + 1)), ∀ i j : Fin d, i ≠ j →
      inner ℝ (v (σ i.succ) - v (σ i.castSucc)) (v (σ j.succ) - v (σ j.castSucc)) = 0) := by
  rcases hcorner with ⟨i₀, horth_c⟩
  rintro ⟨σ, horth_p⟩
  let m₀ : Fin (d + 1) := σ.symm i₀
  have hσm₀ : σ m₀ = i₀ := σ.apply_symm_apply i₀
  by_cases hm : m₀.1 + 2 ≤ d
  · let a : Fin d := ⟨m₀.1, by omega⟩
    let b : Fin d := ⟨m₀.1 + 1, by omega⟩
    have hab : a ≠ b := fun h => by
      have hv_eq : a.1 = b.1 := congr_arg Fin.val h
      simp only [a, b] at hv_eq
      omega
    have ha_cs : a.castSucc = m₀ := Fin.ext rfl
    have ha_s_eq_b_cs : a.succ = b.castSucc := Fin.ext (by simp [a, b])
    let q : Fin (d + 1) := σ a.succ
    let r : Fin (d + 1) := σ b.succ
    have hq_ne : q ≠ i₀ := fun h => by
      have hidx : a.succ = m₀ := σ.injective (h.trans hσm₀.symm)
      have hval : (a.succ : ℕ) = m₀.1 := congr_arg Fin.val hidx
      simp only [a, Fin.val_succ] at hval
      omega
    have hr_ne : r ≠ i₀ := fun h => by
      have hidx : b.succ = m₀ := σ.injective (h.trans hσm₀.symm)
      have hval : (b.succ : ℕ) = m₀.1 := congr_arg Fin.val hidx
      simp only [b, Fin.val_succ] at hval
      omega
    have hqr_ne : q ≠ r := fun h => by
      have hidx : a.succ = b.succ := σ.injective h
      have hval : (a.succ : ℕ) = (b.succ : ℕ) := congr_arg Fin.val hidx
      simp only [a, b, Fin.val_succ] at hval
      omega
    have hp0 := horth_p a b hab
    rw [ha_cs, hσm₀, ← ha_s_eq_b_cs] at hp0
    change inner ℝ (v q - v i₀) (v r - v q) = 0 at hp0
    have hsub : v r - v q = (v r - v i₀) - (v q - v i₀) := by abel
    rw [hsub, inner_sub_right, horth_c q r hq_ne hr_ne hqr_ne,
      real_inner_self_eq_norm_sq, zero_sub, neg_eq_zero] at hp0
    have hq_pos : 0 < ‖v q - v i₀‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr fun h => hq_ne (hv.injective h))
    nlinarith [sq_pos_of_pos hq_pos]
  · have hm2 : 2 ≤ m₀.1 := by omega
    let a : Fin d := ⟨m₀.1 - 1, by omega⟩
    let b : Fin d := ⟨m₀.1 - 2, by omega⟩
    have hab : a ≠ b := fun h => by
      have hv_eq : a.1 = b.1 := congr_arg Fin.val h
      simp only [a, b] at hv_eq
      omega
    have ha_s : a.succ = m₀ := Fin.ext (by simp only [a, Fin.val_succ]; omega)
    have ha_cs_eq_b_s : a.castSucc = b.succ :=
      Fin.ext (by simp only [a, b, Fin.val_castSucc, Fin.val_succ]; omega)
    let q : Fin (d + 1) := σ a.castSucc
    let p : Fin (d + 1) := σ b.castSucc
    have hq_ne : q ≠ i₀ := fun h => by
      have hidx : a.castSucc = m₀ := σ.injective (h.trans hσm₀.symm)
      have hval : (a.castSucc : ℕ) = m₀.1 := congr_arg Fin.val hidx
      simp only [a, Fin.val_castSucc] at hval
      omega
    have hp_ne : p ≠ i₀ := fun h => by
      have hidx : b.castSucc = m₀ := σ.injective (h.trans hσm₀.symm)
      have hval : (b.castSucc : ℕ) = m₀.1 := congr_arg Fin.val hidx
      simp only [b, Fin.val_castSucc] at hval
      omega
    have hqp_ne : q ≠ p := fun h => by
      have hidx : a.castSucc = b.castSucc := σ.injective h
      have hval : (a.castSucc : ℕ) = (b.castSucc : ℕ) := congr_arg Fin.val hidx
      simp only [a, b, Fin.val_castSucc] at hval
      omega
    have hp0 := horth_p a b hab
    rw [ha_s, hσm₀, ← ha_cs_eq_b_s] at hp0
    change inner ℝ (v i₀ - v q) (v q - v p) = 0 at hp0
    have hsub1 : v i₀ - v q = -(v q - v i₀) := by abel
    have hsub2 : v q - v p = (v q - v i₀) - (v p - v i₀) := by abel
    rw [hsub1, hsub2, inner_neg_left, inner_sub_right,
      real_inner_self_eq_norm_sq, horth_c q p hq_ne hp_ne hqp_ne, sub_zero, neg_eq_zero] at hp0
    have hq_pos : 0 < ‖v q - v i₀‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr fun h => hq_ne (hv.injective h))
    nlinarith [sq_pos_of_pos hq_pos]

/-- All regular `d`-simplices (`k = (d + 1)!`, Coxeter) and all right-corner (orthogonal-vertex)
`d`-simplices (`k = d!`, Schläfli) across `3 ≤ d ≤ 5`. -/
def H1 : Prop :=
  ∀ (d : ℕ), 3 ≤ d → d ≤ 5 →
    ∀ (v : Fin (d + 1) → EuclideanSpace ℝ (Fin d)), AffineIndependent ℝ v →
      ((∃ r : ℝ, 0 < r ∧ ∀ i j : Fin (d + 1), i ≠ j → ‖v i - v j‖ = r) ∨
        (∃ i₀ : Fin (d + 1), ∀ j k : Fin (d + 1),
          j ≠ i₀ → k ≠ i₀ → j ≠ k → inner ℝ (v j - v i₀) (v k - v i₀) = 0)) →
      ∃ (k : ℕ) (T : Fin k → Set (EuclideanSpace ℝ (Fin d))),
        (∀ i, IsOrthoscheme (T i)) ∧ (⋃ i, T i) = convexHull ℝ (Set.range v) ∧
        ∀ i j, i ≠ j → Disjoint (interior (T i)) (interior (T j))

/-- Remaining non-path-orthogonal, non-regular, non-right-corner `3`-dimensional tetrahedra
(`d = 3`, Hadwiger 1956). -/
def H2 : Prop :=
  ∀ (v : Fin 4 → EuclideanSpace ℝ (Fin 3)), AffineIndependent ℝ v →
    ¬ (∃ σ : Equiv.Perm (Fin 4), ∀ i j : Fin 3, i ≠ j →
      inner ℝ (v (σ i.succ) - v (σ i.castSucc)) (v (σ j.succ) - v (σ j.castSucc)) = 0) →
    ¬ ((∃ r : ℝ, 0 < r ∧ ∀ i j : Fin 4, i ≠ j → ‖v i - v j‖ = r) ∨
      (∃ i₀ : Fin 4, ∀ j k : Fin 4,
        j ≠ i₀ → k ≠ i₀ → j ≠ k → inner ℝ (v j - v i₀) (v k - v i₀) = 0)) →
    ∃ (k : ℕ) (T : Fin k → Set (EuclideanSpace ℝ (Fin 3))),
      (∀ i, IsOrthoscheme (T i)) ∧ (⋃ i, T i) = convexHull ℝ (Set.range v) ∧
      ∀ i j, i ≠ j → Disjoint (interior (T i)) (interior (T j))

/-- Remaining non-path-orthogonal, non-regular, non-right-corner `4`- and `5`-dimensional
simplices (`4 ≤ d ≤ 5`, Debrunner 1980 and Tschirpke 1994). -/
def H3 : Prop :=
  ∀ (d : ℕ), 4 ≤ d → d ≤ 5 →
    ∀ (v : Fin (d + 1) → EuclideanSpace ℝ (Fin d)), AffineIndependent ℝ v →
      ¬ (∃ σ : Equiv.Perm (Fin (d + 1)), ∀ i j : Fin d, i ≠ j →
        inner ℝ (v (σ i.succ) - v (σ i.castSucc)) (v (σ j.succ) - v (σ j.castSucc)) = 0) →
      ¬ ((∃ r : ℝ, 0 < r ∧ ∀ i j : Fin (d + 1), i ≠ j → ‖v i - v j‖ = r) ∨
        (∃ i₀ : Fin (d + 1), ∀ j k : Fin (d + 1),
          j ≠ i₀ → k ≠ i₀ → j ≠ k → inner ℝ (v j - v i₀) (v k - v i₀) = 0)) →
      ∃ (k : ℕ) (T : Fin k → Set (EuclideanSpace ℝ (Fin d))),
        (∀ i, IsOrthoscheme (T i)) ∧ (⋃ i, T i) = convexHull ℝ (Set.range v) ∧
        ∀ i j, i ≠ j → Disjoint (interior (T i)) (interior (T j))

theorem main :
    H1 → H2 → H3 →
      OMA.R_wp_dissection_into_orthoschemes_is_it_possible_for_simplices_of_every_dimension_R1.H1 := by
  intro h1 h2 h3 d hd3 hd5 v hv
  by_cases hperm : ∃ σ : Equiv.Perm (Fin (d + 1)), ∀ i j : Fin d, i ≠ j →
      inner ℝ (v (σ i.succ) - v (σ i.castSucc)) (v (σ j.succ) - v (σ j.castSucc)) = 0
  · exact orthoscheme_dissection_of_perm v hv hperm
  · by_cases hspec : (∃ r : ℝ, 0 < r ∧ ∀ i j : Fin (d + 1), i ≠ j → ‖v i - v j‖ = r) ∨
        (∃ i₀ : Fin (d + 1), ∀ j k : Fin (d + 1),
          j ≠ i₀ → k ≠ i₀ → j ≠ k → inner ℝ (v j - v i₀) (v k - v i₀) = 0)
    · exact h1 d hd3 hd5 v hv hspec
    · by_cases hd4 : 4 ≤ d
      · exact h3 d hd4 hd5 v hv hperm hspec
      · have hd_eq : d = 3 := by omega
        subst hd_eq
        exact h2 v hv hperm hspec

end OMA.R_wp_dissection_into_orthoschemes_is_it_possible_for_simplices_of_every_dimension_R1_H1_R1
