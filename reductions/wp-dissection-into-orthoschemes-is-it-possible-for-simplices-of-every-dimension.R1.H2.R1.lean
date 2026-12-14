import OMAReductions.R_wp_dissection_into_orthoschemes_is_it_possible_for_simplices_of_every_dimension_R1

-- Reduction wp-dissection-into-orthoschemes-is-it-possible-for-simplices-of-every-dimension.R1.H2.R1
-- Source: https://en.wikipedia.org/wiki/Dissection_into_orthoschemes

-- Preserved upstream attribution:
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)

/-!
High-dimensional Hadwiger Orthoscheme Dissection Conjecture (`6 ≤ d`), step R1.H2.R1:
unconditional single-piece dissection of all permuted path-orthogonal simplices, explicit
construction and affine-independence certification of regular `d`-simplices in every dimension
`1 ≤ d`, Euclidean similarity invariance of regular simplices, proof that no regular `d`-simplex
in dimension `2 ≤ d` is path-orthogonal, and decomposition into regular high-dimensional simplices
(`H1`, Coxeter's `(d + 1)!` barycentric subdivision theorem) versus general non-regular,
non-path-orthogonal high-dimensional simplices (`H2`).

What this file proves unconditionally:
1. Permuted Path-Orthogonal Simplices (`orthoscheme_dissection_of_perm`):
   Every affinely independent `d`-simplex admitting a vertex permutation `σ` with pairwise
   orthogonal consecutive edge vectors `v (σ i.succ) - v (σ i.castSucc)` is already a single
   orthoscheme (`k = 1`).
2. Existence and Similarity Orbit of Regular `d`-Simplices (`exists_regular_simplex`,
   `isRegularSimplex_similarity`):
   In every dimension `1 ≤ d`, setting the first `d` vertices to the standard basis vectors and
   the last vertex to `(t, …, t)` with `t = (1 + √(d + 1)) / d` gives an affinely independent
   regular `d`-simplex of uniform edge length `√2` (certifying `H1` is non-vacuous in every
   dimension `6 ≤ d`), and Euclidean similarities preserve regular simplices.
3. Strict Separation of Regular and Path-Orthogonal Simplices (`regular_simplex_not_path_orthogonal`):
   In every dimension `2 ≤ d`, consecutive edges along any vertex permutation of a regular
   simplex of edge length `r > 0` have inner product `-r² / 2 ≠ 0`, so no regular `d`-simplex is
   an orthoscheme under any vertex ordering (`k = 1` never suffices).
-/

namespace OMA.R_wp_dissection_into_orthoschemes_is_it_possible_for_simplices_of_every_dimension_R1_H2_R1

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
`ℝ^d` for every `1 ≤ d`, certifying that `H1` is non-vacuous in every dimension `6 ≤ d`. -/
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

/-- High-dimensional regular (equilateral) `d`-simplices (`6 ≤ d`, Coxeter's `(d + 1)!`
barycentric orthoscheme dissection theorem). -/
def H1 : Prop :=
  ∀ (d : ℕ), 6 ≤ d →
    ∀ (v : Fin (d + 1) → EuclideanSpace ℝ (Fin d)), AffineIndependent ℝ v →
      (∃ r : ℝ, 0 < r ∧ ∀ i j : Fin (d + 1), i ≠ j → ‖v i - v j‖ = r) →
      ∃ (k : ℕ) (T : Fin k → Set (EuclideanSpace ℝ (Fin d))),
        (∀ i, IsOrthoscheme (T i)) ∧ (⋃ i, T i) = convexHull ℝ (Set.range v) ∧
        ∀ i j, i ≠ j → Disjoint (interior (T i)) (interior (T j))

/-- Remaining non-regular, non-path-orthogonal `d`-simplices in high dimensions (`6 ≤ d`). -/
def H2 : Prop :=
  ∀ (d : ℕ), 6 ≤ d →
    ∀ (v : Fin (d + 1) → EuclideanSpace ℝ (Fin d)), AffineIndependent ℝ v →
      ¬ (∃ σ : Equiv.Perm (Fin (d + 1)), ∀ i j : Fin d, i ≠ j →
        inner ℝ (v (σ i.succ) - v (σ i.castSucc)) (v (σ j.succ) - v (σ j.castSucc)) = 0) →
      ¬ (∃ r : ℝ, 0 < r ∧ ∀ i j : Fin (d + 1), i ≠ j → ‖v i - v j‖ = r) →
      ∃ (k : ℕ) (T : Fin k → Set (EuclideanSpace ℝ (Fin d))),
        (∀ i, IsOrthoscheme (T i)) ∧ (⋃ i, T i) = convexHull ℝ (Set.range v) ∧
        ∀ i j, i ≠ j → Disjoint (interior (T i)) (interior (T j))

theorem main :
    H1 → H2 →
      OMA.R_wp_dissection_into_orthoschemes_is_it_possible_for_simplices_of_every_dimension_R1.H2 := by
  intro h1 h2 d hd v hv
  by_cases hperm : ∃ σ : Equiv.Perm (Fin (d + 1)), ∀ i j : Fin d, i ≠ j →
      inner ℝ (v (σ i.succ) - v (σ i.castSucc)) (v (σ j.succ) - v (σ j.castSucc)) = 0
  · exact orthoscheme_dissection_of_perm v hv hperm
  · by_cases hreg : ∃ r : ℝ, 0 < r ∧ ∀ i j : Fin (d + 1), i ≠ j → ‖v i - v j‖ = r
    · exact h1 d hd v hv hreg
    · exact h2 d hd v hv hperm hreg

end OMA.R_wp_dissection_into_orthoschemes_is_it_possible_for_simplices_of_every_dimension_R1_H2_R1
