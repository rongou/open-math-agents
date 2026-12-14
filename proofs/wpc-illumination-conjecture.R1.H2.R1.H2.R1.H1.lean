import OMAReductions.R_wpc_illumination_conjecture_R1_H2_R1_H2_R1

-- Proof of step wpc-illumination-conjecture.R1.H2.R1.H2.R1.H1

/-!
# Convex bodies with at most `2ⁿ - 2` singular boundary points are illuminated by `2ⁿ - 1` directions

Let `c` be an interior point of `K` and `r > 0` with `ball c r ⊆ interior K`. Enumerate the
singular points as `x₀, …, x_{s-1}` (`s ≤ 2ⁿ - 2`). The direction `c - x_j` illuminates `x_j`, and
so does every direction within `r` of it. For `j < n` we use the perturbed direction
`D j = (c - x_j) + t • e_j` (`c - x_j` replaced by `0` when `j ≥ s`), where `0 < t < r` is chosen so
that the matrix with rows `D 0, …, D (n-1)` is invertible (its determinant is a monic polynomial in
`t`). The directions are `D j` for `j < n`, `c - x_j` for `n ≤ j < s`, and `-(D 0 + ⋯ + D (n-1))`.
This is at most `max (n + 1) (s + 1) ≤ 2ⁿ - 1` directions.

* Interior points are illuminated by any direction.
* A singular point `x_j` is illuminated by the `j`-th direction.
* A nonsingular boundary point `x` has an outer normal `u ≠ 0` (Hahn-Banach). Since the `D j`
  span the space and their sum is negated, some direction `v` has `⟪u, v⟫ < 0`. If `v` did not
  illuminate `x`, separating the open ray `x + ε • v` from `interior K` would give a second outer
  normal `w ≠ 0` with `⟪w, v⟫ ≥ 0`, which is not a positive multiple of `u`: `x` would be singular.
-/

namespace OMA.WpcIllumH1

open Set

/-- A continuous linear functional bounded above by `a` on the interior of a convex set with
nonempty interior is bounded above by `a` on the whole set. -/
theorem le_on_of_le_on_interior {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hK : Convex ℝ K) (hne : (interior K).Nonempty) (f : E →L[ℝ] ℝ) (a : ℝ)
    (h : ∀ y ∈ interior K, f y ≤ a) : ∀ y ∈ K, f y ≤ a := by
  intro y hy
  have hcl : y ∈ closure (interior K) := by
    rw [hK.closure_interior_eq_closure_of_nonempty_interior hne]
    exact subset_closure hy
  have hclosed : IsClosed {z : E | f z ≤ a} := isClosed_le f.continuous continuous_const
  exact closure_minimal (fun z hz => h z hz) hclosed hcl

/-- An interior point is illuminated by every direction. -/
theorem illuminates_of_mem_interior {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} {x : E} (hx : x ∈ interior K) (v : E) :
    ∃ ε : ℝ, 0 < ε ∧ x + ε • v ∈ interior K := by
  have hcont : ContinuousAt (fun ε : ℝ => x + ε • v) 0 := by fun_prop
  have h0 : (fun ε : ℝ => x + ε • v) 0 ∈ interior K := by simpa using hx
  have hev : ∀ᶠ ε in nhds (0 : ℝ), x + ε • v ∈ interior K :=
    hcont.eventually (isOpen_interior.mem_nhds h0)
  have hev2 : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), x + ε • v ∈ interior K :=
    hev.filter_mono nhdsWithin_le_nhds
  obtain ⟨ε, hε, hpos⟩ := (hev2.and self_mem_nhdsWithin).exists
  exact ⟨ε, hpos, hε⟩

/-- At a boundary point that is not singular, a direction making a negative inner product with
an outer normal illuminates the point. -/
theorem illuminates_of_not_singular {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : Convex ℝ K) (hne : (interior K).Nonempty) {x : EuclideanSpace ℝ (Fin n)}
    (hns : ¬ ∃ u v : EuclideanSpace ℝ (Fin n), u ≠ 0 ∧ v ≠ 0 ∧
        (∀ y ∈ K, inner ℝ u (y - x) ≤ 0) ∧ (∀ y ∈ K, inner ℝ v (y - x) ≤ 0) ∧
        ∀ t : ℝ, 0 < t → v ≠ t • u)
    {u v : EuclideanSpace ℝ (Fin n)} (hu0 : u ≠ 0) (hu : ∀ y ∈ K, inner ℝ u (y - x) ≤ 0)
    (huv : inner ℝ u v < 0) : ∃ ε : ℝ, 0 < ε ∧ x + ε • v ∈ interior K := by
  by_contra hcon
  have hcon' : ∀ ε : ℝ, 0 < ε → x + ε • v ∉ interior K := fun ε hε hmem => hcon ⟨ε, hε, hmem⟩
  obtain ⟨c, hc⟩ := hne
  have hRconv : Convex ℝ {z : EuclideanSpace ℝ (Fin n) | ∃ ε : ℝ, 0 < ε ∧ z = x + ε • v} := by
    rintro _ ⟨e1, he1, rfl⟩ _ ⟨e2, he2, rfl⟩ a b ha hb hab
    refine ⟨a * e1 + b * e2, ?_, ?_⟩
    · rcases ha.eq_or_lt with h0 | h0
      · have hb1 : b = 1 := by linarith
        rw [← h0, hb1]
        linarith
      · have h1 := mul_pos h0 he1
        have h2 := mul_nonneg hb he2.le
        linarith
    · have hb1 : b = 1 - a := by linarith
      subst hb1
      module
  have hdisj : Disjoint (interior K)
      {z : EuclideanSpace ℝ (Fin n) | ∃ ε : ℝ, 0 < ε ∧ z = x + ε • v} := by
    rw [Set.disjoint_left]
    rintro z hz ⟨ε, hε, rfl⟩
    exact hcon' ε hε hz
  obtain ⟨g, s, hg1, hg2⟩ := geometric_hahn_banach_open hK.interior isOpen_interior hRconv hdisj
  have key : ∀ y ∈ interior K, ∀ ε : ℝ, 0 < ε → g y < g x + ε * g v := by
    intro y hy ε hε
    have h1 := hg1 y hy
    have h2 := hg2 (x + ε • v) ⟨ε, hε, rfl⟩
    have h3 : g (x + ε • v) = g x + ε * g v := by simp
    linarith
  have hgv : 0 ≤ g v := by
    by_contra hneg
    have hneg' : g v < 0 := lt_of_not_ge hneg
    have h1 := key c hc 1 one_pos
    have hnum : 0 < g x - g c + 1 := by linarith
    have hden : 0 < -(g v) := neg_pos.mpr hneg'
    have h2 := key c hc ((g x - g c + 1) / (-(g v))) (div_pos hnum hden)
    have h3 : (g x - g c + 1) / (-(g v)) * (-(g v)) = g x - g c + 1 :=
      div_mul_cancel₀ _ hden.ne'
    linarith
  have hle : ∀ y ∈ interior K, g y ≤ g x := by
    intro y hy
    by_contra hlt
    have hlt' : g x < g y := lt_of_not_ge hlt
    rcases hgv.eq_or_lt with h0 | h0
    · have h1 := key y hy 1 one_pos
      rw [← h0] at h1
      linarith
    · have h1 := key y hy ((g y - g x) / g v) (div_pos (by linarith) h0)
      have h2 : (g y - g x) / g v * g v = g y - g x := div_mul_cancel₀ _ h0.ne'
      linarith
  have hleK : ∀ y ∈ K, g y ≤ g x := le_on_of_le_on_interior hK ⟨c, hc⟩ g (g x) hle
  have hwin : ∀ z : EuclideanSpace ℝ (Fin n),
      inner ℝ ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm g) z = g z :=
    fun z => InnerProductSpace.toDual_symm_apply
  generalize (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm g = w at hwin
  have hw0 : w ≠ 0 := by
    intro h0
    have h1 := key c hc 1 one_pos
    have h2 := hwin c
    have h3 := hwin x
    have h4 := hwin v
    rw [h0, inner_zero_left] at h2 h3 h4
    linarith
  apply hns
  refine ⟨u, w, hu0, hw0, hu, ?_, ?_⟩
  · intro y hy
    rw [inner_sub_right, hwin, hwin]
    linarith [hleK y hy]
  · intro t ht heq
    have h1 : inner ℝ w v = t * inner ℝ u v := by rw [heq, real_inner_smul_left]
    rw [hwin] at h1
    have h2 := mul_neg_of_pos_of_neg ht huv
    linarith

/-- Shifting a real square matrix by a suitable small positive multiple of the identity makes it
invertible. -/
theorem exists_small_shift_det_ne_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) {r : ℝ}
    (hr : 0 < r) :
    ∃ t : ℝ, 0 < t ∧ t < r ∧ (A + t • (1 : Matrix (Fin n) (Fin n) ℝ)).det ≠ 0 := by
  have hp : (-A).charpoly ≠ 0 := (Matrix.charpoly_monic (-A)).ne_zero
  have hfin : ((-A).charpoly.roots.toFinset : Set ℝ).Finite := Finset.finite_toSet _
  obtain ⟨t, ht, hnr⟩ := ((Set.Ioo_infinite hr).sdiff hfin).nonempty
  refine ⟨t, ht.1, ht.2, ?_⟩
  intro hdet
  apply hnr
  rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hp, Polynomial.IsRoot.def,
    Matrix.eval_charpoly]
  have hmat : Matrix.scalar (Fin n) t - -A = A + t • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    rw [sub_neg_eq_add, add_comm, Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]
  rw [hmat]
  exact hdet

theorem add_two_le_two_pow {n : ℕ} (hn : 3 ≤ n) : n + 2 ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ]
    omega

/-- The illumination statement, with the set of singular points abstracted. -/
theorem illum {n : ℕ} (hn : 3 ≤ n) {K : Set (EuclideanSpace ℝ (Fin n))} (hK : Convex ℝ K)
    (hne : (interior K).Nonempty) (Sing : Set (EuclideanSpace ℝ (Fin n)))
    (hSing : ∀ x ∈ K, x ∉ interior K → x ∉ Sing →
      ¬ ∃ u v : EuclideanSpace ℝ (Fin n), u ≠ 0 ∧ v ≠ 0 ∧
        (∀ y ∈ K, inner ℝ u (y - x) ≤ 0) ∧ (∀ y ∈ K, inner ℝ v (y - x) ≤ 0) ∧
        ∀ t : ℝ, 0 < t → v ≠ t • u)
    (hcard : Sing.encard ≤ ((2 ^ n - 2 : ℕ) : ℕ∞)) :
    ∃ d : Fin (2 ^ n - 1) → EuclideanSpace ℝ (Fin n),
      ∀ x ∈ K, ∃ i, ∃ ε : ℝ, 0 < ε ∧ x + ε • d i ∈ interior K := by
  classical
  have hfin : Sing.Finite := Set.finite_of_encard_le_coe hcard
  have hs : hfin.toFinset.card ≤ 2 ^ n - 2 := by
    rw [hfin.encard_eq_coe_toFinset_card] at hcard
    exact_mod_cast hcard
  have hpow := add_two_le_two_pow hn
  generalize hSdef : hfin.toFinset = S at hs
  have hmemS : ∀ x ∈ Sing, x ∈ S := fun x hx => hSdef ▸ hfin.mem_toFinset.mpr hx
  obtain ⟨c, hc⟩ := hne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior c hc
  -- an enumeration of the singular points
  let xs : ℕ → EuclideanSpace ℝ (Fin n) := fun i =>
    if h : i < S.card then ((S.equivFin.symm ⟨i, h⟩ : S) : EuclideanSpace ℝ (Fin n)) else c
  have hxs : ∀ x ∈ Sing, ∃ j, j < S.card ∧ xs j = x := by
    intro x hx
    have hxS : x ∈ S := hmemS x hx
    refine ⟨(S.equivFin ⟨x, hxS⟩ : ℕ), (S.equivFin ⟨x, hxS⟩).isLt, ?_⟩
    simp [xs]
  let A : Matrix (Fin n) (Fin n) ℝ := fun i j => (c - xs (i : ℕ)) j
  obtain ⟨t, ht0, htr, hdet⟩ := exists_small_shift_det_ne_zero A hr
  let Dn : Fin n → EuclideanSpace ℝ (Fin n) := fun i =>
    (c - xs (i : ℕ)) + t • EuclideanSpace.single i (1 : ℝ)
  let D : ℕ → EuclideanSpace ℝ (Fin n) := fun i => if h : i < n then Dn ⟨i, h⟩ else c - xs i
  have hD : ∀ i, xs i + D i ∈ interior K := by
    intro i
    apply hball
    rw [Metric.mem_ball, dist_eq_norm]
    by_cases h : i < n
    · have h1 : xs i + D i - c = t • EuclideanSpace.single (⟨i, h⟩ : Fin n) (1 : ℝ) := by
        simp only [D, dif_pos h, Dn]
        abel
      rw [h1, norm_smul, PiLp.norm_single, norm_one, mul_one,
        Real.norm_of_nonneg ht0.le]
      exact htr
    · have h1 : xs i + D i - c = 0 := by
        simp only [D, dif_neg h]
        abel
      rw [h1, norm_zero]
      exact hr
  have hspan : ∀ u : EuclideanSpace ℝ (Fin n), (∀ i : Fin n, inner ℝ u (Dn i) = 0) → u = 0 := by
    intro u hu
    have hM : ∀ i j : Fin n, (A + t • (1 : Matrix (Fin n) (Fin n) ℝ)) i j =
        (c - xs (i : ℕ)) j + t * (if i = j then 1 else 0) := by
      intro i j
      rw [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    have hmv : (A + t • (1 : Matrix (Fin n) (Fin n) ℝ)).mulVec (fun j => u j) = 0 := by
      funext i
      rw [Pi.zero_apply, ← hu i]
      simp only [Matrix.mulVec, dotProduct, hM, PiLp.inner_apply, Dn, PiLp.add_apply,
        PiLp.smul_apply, PiLp.single_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hij : i = j
      · subst hij
        simp [mul_comm]
      · have hji : ¬ j = i := fun h => hij h.symm
        simp [hij, hji, mul_comm]
    have h0 := Matrix.eq_zero_of_mulVec_eq_zero hdet hmv
    ext j
    exact congrFun h0 j
  let d : Fin (2 ^ n - 1) → EuclideanSpace ℝ (Fin n) := fun i =>
    if (i : ℕ) = 2 ^ n - 2 then -(∑ j : Fin n, Dn j) else D i
  have hd_of_lt : ∀ (j : ℕ) (hj : j < 2 ^ n - 2), d ⟨j, by omega⟩ = D j := by
    intro j hj
    show (if j = 2 ^ n - 2 then -(∑ j : Fin n, Dn j) else D j) = D j
    rw [if_neg (by omega)]
  have hd_last : d ⟨2 ^ n - 2, by omega⟩ = -(∑ j : Fin n, Dn j) := by
    show (if 2 ^ n - 2 = 2 ^ n - 2 then -(∑ j : Fin n, Dn j) else D (2 ^ n - 2)) = _
    rw [if_pos rfl]
  have hpos_span : ∀ u : EuclideanSpace ℝ (Fin n), u ≠ 0 → ∃ i, inner ℝ u (d i) < 0 := by
    intro u hu0
    by_contra hcon
    have hcon' : ∀ i, 0 ≤ inner ℝ u (d i) := fun i => le_of_not_gt fun h => hcon ⟨i, h⟩
    have h1 : ∀ j : Fin n, 0 ≤ inner ℝ u (Dn j) := by
      intro j
      have hj := j.isLt
      have h := hcon' ⟨(j : ℕ), by omega⟩
      rw [hd_of_lt (j : ℕ) (by omega)] at h
      simpa [D, hj] using h
    have h2 := hcon' ⟨2 ^ n - 2, by omega⟩
    rw [hd_last, inner_neg_right, inner_sum] at h2
    have hsum : ∑ j : Fin n, inner ℝ u (Dn j) = 0 :=
      le_antisymm (by linarith) (Finset.sum_nonneg fun j _ => h1 j)
    have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => h1 j).mp hsum
    exact hu0 (hspan u fun j => h4 j (Finset.mem_univ j))
  refine ⟨d, fun x hx => ?_⟩
  by_cases hxi : x ∈ interior K
  · exact ⟨⟨0, by omega⟩, illuminates_of_mem_interior hxi _⟩
  · by_cases hxS : x ∈ Sing
    · obtain ⟨j, hj, rfl⟩ := hxs x hxS
      refine ⟨⟨j, by omega⟩, 1, one_pos, ?_⟩
      rw [hd_of_lt j (by omega), one_smul]
      exact hD j
    · obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hK.interior isOpen_interior hxi
      have hfK : ∀ y ∈ K, f y ≤ f x :=
        le_on_of_le_on_interior hK ⟨c, hc⟩ f (f x) fun y hy => (hf y hy).le
      have huin : ∀ z : EuclideanSpace ℝ (Fin n),
          inner ℝ ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm f) z = f z :=
        fun z => InnerProductSpace.toDual_symm_apply
      generalize (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm f = u at huin
      have hu0 : u ≠ 0 := by
        intro h0
        have h1 := hf c hc
        have h2 := huin c
        have h3 := huin x
        rw [h0, inner_zero_left] at h2 h3
        linarith
      have hun : ∀ y ∈ K, inner ℝ u (y - x) ≤ 0 := by
        intro y hy
        rw [inner_sub_right, huin, huin]
        linarith [hfK y hy]
      obtain ⟨i, hi⟩ := hpos_span u hu0
      obtain ⟨ε, hε, hmem⟩ :=
        illuminates_of_not_singular hK ⟨c, hc⟩ (hSing x hx hxi hxS) hu0 hun hi
      exact ⟨i, ε, hε, hmem⟩

end OMA.WpcIllumH1

theorem OMA.solution : OMA.R_wpc_illumination_conjecture_R1_H2_R1_H2_R1.H1 := by
  intro n hn K hK _ hne hcard
  refine OMA.WpcIllumH1.illum hn hK hne _ ?_ hcard
  intro x hxK hxi hxS hex
  exact hxS ⟨hxK, hxi, hex⟩
