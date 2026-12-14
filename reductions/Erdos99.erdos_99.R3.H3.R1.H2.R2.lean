import OMAReductions.R_Erdos99_erdos_99_R3_H3_R1

-- Reduction Erdos99.erdos_99.R3.H3.R1.H2.R2 of step Erdos99.erdos_99.R3.H3.R1.H2
-- Credit: @Stratkoss

/-!
# Reduction `Erdos99.erdos_99.R3.H3.R1.H2.R2` of Quadrangulated Core `Erdos99.erdos_99.R3.H3.R1.H2`

Credit: `@Stratkoss`

Unconditionally proves inside this file (zero `sorry`, standard axioms only):

1. **Diametral Vertex Unit-Degree Bound (`diam_vertex_unit_degree_le_three`)**:
   In any `1`-separated triangle-free planar set `A` with `diam(A) > 1`, every diametral vertex `p`
   has all its unit neighbors strictly inside the open inward half-plane `{u | <u - p, q - p> >= 1/2}`,
   spanning an angular arc of width `< pi`. Since triangle-freeness forces pairwise angular gaps
   `> pi / 3`, every diametral vertex has at most `3` unit neighbors (`d_1(p) <= 3`).
2. **Exact Second-Order Circular Buckling Relaxation (`second_order_circular_relax`) and
   Collinear Pivot Non-Diametrality (`collinear_pivot_not_diametral`)**:
   - Any unit neighbor `u0` collinear with a diametral chord `p -> q` lies strictly inside the open
     segment `(p, q)`, and by the exact Euclidean convexity identity
     `||u0 - x||^2 <= D^2 - (D - 1) < D^2`, `u0` can never be a diametral vertex.
   - Rotating a diametral vertex `p` along the unit circle around a collinear pivot `u0` by a small
     angle `delta > 0` preserves `dist(p', u0) = 1` exactly, increases all other unit distances in
     first order, and strictly shrinks every diametral chord incident to `p` (via the exact identity
     `||p(delta) - q||^2 - D^2 = 2 sin(delta) <p - q, w> + 2(1 - cos(delta))(1 - <p - q, p - u0>)`).
3. **Iterative Second-Order Peeling (`exists_second_order_locked_diam_pair`)**:
   Since collinear pivots are never diametral vertices, peeling all first- or second-order
   relaxable diametral vertices never moves any remaining vertex's pivot and never creates new unit
   edges or diametral pairs. Hence either there exists an `n`-point `1`-separated set `B` with
   `diam(B) < diam(A)`, or `A` itself contains a diametral pair `(p, q)` both of whose endpoints
   are non-isolated and second-order circularly locked (formally ruling out the entire family of
   collinearly locked sheared rhombic cutouts `A(L)`).

Splits the remaining quadrangulated core into two hypotheses:
- `H1`: Diametral vertex near-degree bound `d_{<}(p) <= 4` (elementary angular-gap lemma in the
  inward open half-plane of width `pi`, forcing at most `O(sqrt(n))` diametral vertices in `H2`).
- `H2`: Second-order locked sub-Thue quadrangulated core with `O(sqrt(n))` diametral vertices,
  `d_1(p) <= 3` at every diametral vertex, `n - O(sqrt(n))` vertices of near-degree `>= 6`,
  `O(sqrt(n))` total near-neighbor stretch, and global first-order Farkas rigidity.
-/

open Set Metric EuclideanGeometry Filter MeasureTheory Real
open scoped InnerProductSpace Topology BigOperators ENNReal

namespace OMA.R_Erdos99_erdos_99_R3_H3_R1_H2_R2

/- ### Part 1: Diametral vertex unit-degree bound `d_1(p) <= 3` -/

lemma inner_inward_ge_half {A : Finset ℝ²} {p q u : ℝ²}
    (huA : u ∈ A) (hqA : q ∈ A) (hpq : dist p q = diam (A : Set ℝ²)) (hpu : dist p u = 1) :
    (1 : ℝ) / 2 ≤ ⟪p - q, p - u⟫_ℝ := by
  have huq : dist u q ≤ diam (A : Set ℝ²) :=
    dist_le_diam_of_mem A.finite_toSet.isBounded huA hqA
  have hsq : dist u q ^ 2 ≤ dist p q ^ 2 := by
    rw [hpq]
    exact sq_le_sq' (by linarith [dist_nonneg (x := u) (y := q), diam_nonneg (s := (A : Set ℝ²))]) huq
  have hsplit : u - q = (p - q) - (p - u) := by abel
  rw [dist_eq_norm, dist_eq_norm, hsplit, norm_sub_sq_real] at hsq
  have hpu_sq : ‖p - u‖ ^ 2 = 1 := by rw [← dist_eq_norm, hpu]; norm_num
  linarith

lemma diam_vertex_unit_degree_le_three (A : Finset ℝ²)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q)
    (htri : ¬ ∃ p ∈ A, ∃ q ∈ A, ∃ r ∈ A, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1)
    (hD_gt1 : 1 < diam (A : Set ℝ²))
    (p : ℝ²) (hp : p ∈ A) (hdiam : ∃ q ∈ A, dist p q = diam (A : Set ℝ²)) :
    (A.filter (fun u => dist p u = 1)).card ≤ 3 := by
  classical
  obtain ⟨q0, hq0, hpq0⟩ := hdiam
  let D : ℝ := diam (A : Set ℝ²)
  have hD_pos : 0 < D := lt_trans zero_lt_one hD_gt1
  let e : ℝ² := D⁻¹ • (q0 - p)
  have he_norm : ‖e‖ = 1 := by
    dsimp only [e]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hD_pos.le), ← dist_eq_norm, dist_comm,
      hpq0, inv_mul_cancel₀ hD_pos.ne']
  have he_sq : e 0 ^ 2 + e 1 ^ 2 = 1 := by
    have h := congrArg (· ^ 2) he_norm
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two] at h
    simpa [Real.norm_eq_abs, sq_abs] using h
  let rot : ℝ² → ℝ² := fun z =>
    WithLp.toLp 2 ![e 0 * z 0 + e 1 * z 1, -e 1 * z 0 + e 0 * z 1]
  have hrot_norm : ∀ z : ℝ², ‖rot z‖ = ‖z‖ := by
    intro z
    have hsq : ‖rot z‖ ^ 2 = ‖z‖ ^ 2 := by
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq,
        Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
        Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [rot, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
      linear_combination (z 0 ^ 2 + z 1 ^ 2) * he_sq
    nlinarith [norm_nonneg (rot z), norm_nonneg z]
  have hrot_inner : ∀ z w : ℝ², ⟪rot z, rot w⟫_ℝ = ⟪z, w⟫_ℝ := by
    intro z w
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [rot, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      star_trivial]
    linear_combination (z 0 * w 0 + z 1 * w 1) * he_sq
  let U : Finset ℝ² := A.filter (fun u => dist p u = 1)
  by_contra! hgt
  have h4 : 4 ≤ U.card := by dsimp only [U] at hgt ⊢; omega
  let wv : ℝ² → ℝ² := fun u => rot (u - p)
  let ang : ℝ² → ℝ := fun u => (⟨(wv u) 0, (wv u) 1⟩ : ℂ).arg
  have hwv_norm : ∀ u ∈ U, ‖wv u‖ = 1 := by
    intro u hu
    have hpu : dist p u = 1 := (Finset.mem_filter.mp hu).2
    dsimp only [wv]
    rw [hrot_norm, ← dist_eq_norm, dist_comm, hpu]
  have hwv0_pos : ∀ u ∈ U, 0 < (wv u) 0 := by
    intro u hu
    obtain ⟨huA, hpu⟩ := Finset.mem_filter.mp hu
    have hin : (1 : ℝ) / 2 ≤ ⟪p - q0, p - u⟫_ℝ := inner_inward_ge_half huA hq0 hpq0 hpu
    have hsign : ⟪q0 - p, u - p⟫_ℝ = ⟪p - q0, p - u⟫_ℝ := by
      rw [show q0 - p = -(p - q0) by abel, show u - p = -(p - u) by abel,
        inner_neg_left, inner_neg_right, neg_neg]
    have hinner_e : (wv u) 0 = ⟪u - p, e⟫_ℝ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [wv, rot, dotProduct, Fin.sum_univ_two, mul_comm]
    rw [hinner_e, real_inner_comm]
    dsimp only [e]
    rw [inner_smul_left]
    simp only [conj_trivial]
    have hpos_in : 0 < ⟪q0 - p, u - p⟫_ℝ := by linarith
    exact mul_pos (inv_pos.mpr hD_pos) hpos_in
  have hang_range : ∀ u ∈ U, -(Real.pi / 2) < ang u ∧ ang u < Real.pi / 2 := by
    intro u hu
    have hre : 0 < (⟨(wv u) 0, (wv u) 1⟩ : ℂ).re := hwv0_pos u hu
    have hcos : 0 < Real.cos (ang u) := by
      have hz : (⟨(wv u) 0, (wv u) 1⟩ : ℂ) ≠ 0 := fun h0 => by
        have := congrArg Complex.re h0; simp at this; linarith
      have hrc := Complex.cos_arg hz
      have hnorm_pos : 0 < ‖(⟨(wv u) 0, (wv u) 1⟩ : ℂ)‖ := norm_pos_iff.mpr hz
      change Real.cos (ang u) = (⟨(wv u) 0, (wv u) 1⟩ : ℂ).re / ‖(⟨(wv u) 0, (wv u) 1⟩ : ℂ)‖ at hrc
      rw [hrc]
      exact div_pos hre hnorm_pos
    have hbd : -Real.pi < ang u ∧ ang u ≤ Real.pi :=
      ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩
    have habs_lt : |ang u| < Real.pi / 2 := by
      by_contra! hge
      have hle_pi : |ang u| ≤ Real.pi := abs_le.mpr ⟨hbd.1.le, hbd.2⟩
      have hc := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) hle_pi hge
      rw [Real.cos_abs, Real.cos_pi_div_two] at hc
      linarith
    exact abs_lt.mp habs_lt
  have hinner_lt : ∀ u ∈ U, ∀ v ∈ U, u ≠ v → ⟪wv u, wv v⟫_ℝ < 1 / 2 := by
    intro u hu v hv huv
    obtain ⟨huA, hpu⟩ := Finset.mem_filter.mp hu
    obtain ⟨hvA, hpv⟩ := Finset.mem_filter.mp hv
    have huv1 : 1 ≤ dist u v := hsep u huA v hvA huv
    have huv_ne1 : dist u v ≠ 1 := fun h1 => htri ⟨p, hp, u, huA, v, hvA, hpu, h1, hpv⟩
    have huv_gt1 : 1 < dist u v := lt_of_le_of_ne huv1 huv_ne1.symm
    have hsq : 1 < dist u v ^ 2 := by nlinarith
    have hsub : u - v = (u - p) - (v - p) := by abel
    rw [dist_eq_norm, hsub, norm_sub_sq_real] at hsq
    have hu2 : ‖u - p‖ ^ 2 = 1 := by rw [← dist_eq_norm, dist_comm, hpu]; norm_num
    have hv2 : ‖v - p‖ ^ 2 = 1 := by rw [← dist_eq_norm, dist_comm, hpv]; norm_num
    dsimp only [wv]
    rw [hrot_inner]
    linarith
  have hang_inj : Set.InjOn ang U := by
    intro u hu v hv heq
    by_contra hne
    have hc := OMA.R_Erdos99_erdos_99_R3.unit_inner_of_arg_diff
      (hwv_norm u hu) (hwv_norm v hv) rfl rfl
    change ⟪wv u, wv v⟫_ℝ = Real.cos (ang u - ang v) at hc
    rw [heq, sub_self, Real.cos_zero] at hc
    linarith [hinner_lt u hu v hv hne]
  let θs : Finset ℝ := U.image ang
  have hθcard : 4 ≤ θs.card := by rwa [Finset.card_image_of_injOn hang_inj]
  let L : List ℝ := θs.sort (· ≤ ·)
  have hLlen : 4 ≤ L.length := by simpa [L, Finset.length_sort] using hθcard
  have hLle : L.Pairwise (· ≤ ·) := θs.pairwise_sort (· ≤ ·)
  have hLnodup : L.Nodup := θs.sort_nodup (· ≤ ·)
  let x : Fin 4 → ℝ := fun i => L[i.val]'(lt_of_lt_of_le i.isLt hLlen)
  have hLmem : ∀ i : Fin 4, x i ∈ θs := fun i =>
    (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
  have hLlt : ∀ (i j : Fin 4), i < j → x i < x j := by
    intro i j hij
    have hi : i.val < L.length := lt_of_lt_of_le i.isLt hLlen
    have hj : j.val < L.length := lt_of_lt_of_le j.isLt hLlen
    have hle' : x i ≤ x j := List.pairwise_iff_getElem.mp hLle i.val j.val hi hj hij
    have hne' : x i ≠ x j := fun heq => by
      have hinj := List.nodup_iff_injective_getElem.mp hLnodup
      have := hinj (a₁ := ⟨i.val, hi⟩) (a₂ := ⟨j.val, hj⟩) heq
      have hval : i.val = j.val := congrArg (fun t : Fin L.length => t.val) this
      omega
    exact lt_of_le_of_ne hle' hne'
  have hx_range : ∀ i : Fin 4, -(Real.pi / 2) < x i ∧ x i < Real.pi / 2 := by
    intro i
    obtain ⟨u, hu, hxu⟩ := Finset.mem_image.mp (hLmem i)
    rw [← hxu]
    exact hang_range u hu
  have hx_gap : ∀ (i j : Fin 4), i < j → Real.pi / 3 < x j - x i := by
    intro i j hij
    obtain ⟨u, hu, hxu⟩ := Finset.mem_image.mp (hLmem i)
    obtain ⟨v, hv, hxv⟩ := Finset.mem_image.mp (hLmem j)
    have hlt := hLlt i j hij
    have huv : u ≠ v := fun h => by rw [← hxu, ← hxv, h] at hlt; exact lt_irrefl _ hlt
    have hc := OMA.R_Erdos99_erdos_99_R3.unit_inner_of_arg_diff
      (hwv_norm u hu) (hwv_norm v hv) rfl rfl
    change ⟪wv u, wv v⟫_ℝ = Real.cos (ang u - ang v) at hc
    rw [hxu, hxv] at hc
    have hcos_lt : Real.cos (x j - x i) < Real.cos (Real.pi / 3) := by
      have hsymm : Real.cos (x j - x i) = Real.cos (x i - x j) := by
        rw [← Real.cos_neg]; congr 1; ring
      rw [hsymm, ← hc, Real.cos_pi_div_three]
      exact hinner_lt u hu v hv huv
    by_contra! hle
    have hge : Real.cos (Real.pi / 3) ≤ Real.cos (x j - x i) :=
      Real.cos_le_cos_of_nonneg_of_le_pi (sub_nonneg.mpr hlt.le) (by linarith [Real.pi_pos]) hle
    linarith
  have g0 := hx_gap 0 1 (by decide)
  have g1 := hx_gap 1 2 (by decide)
  have g2 := hx_gap 2 3 (by decide)
  have r0 := (hx_range 0).1
  have r3 := (hx_range 3).2
  linarith

/- ### Part 2: Collinear pivot non-diametrality and exact 1st/2nd-order single-vertex relaxations -/

lemma collinear_pivot_not_diametral {A : Finset ℝ²} {p q0 u0 : ℝ²}
    (hpA : p ∈ A) (hq0A : q0 ∈ A) (hD_gt1 : 1 < diam (A : Set ℝ²))
    (hpq0 : dist p q0 = diam (A : Set ℝ²)) (hcol : p - q0 = diam (A : Set ℝ²) • (p - u0)) :
    ∀ x ∈ A, dist u0 x < diam (A : Set ℝ²) := by
  let D : ℝ := diam (A : Set ℝ²)
  have hD_pos : 0 < D := lt_trans zero_lt_one hD_gt1
  intro x hxA
  let t : ℝ := D⁻¹
  have ht_pos : 0 < t := inv_pos.mpr hD_pos
  have ht_lt1 : t < 1 := inv_lt_one_of_one_lt₀ hD_gt1
  have h1mt_pos : 0 < 1 - t := sub_pos.mpr ht_lt1
  have hu0_eq : u0 - x = (1 - t) • (p - x) + t • (q0 - x) := by
    have hpu : p - u0 = t • (p - q0) := by
      dsimp only [t, D] at hcol ⊢
      rw [hcol, smul_smul, inv_mul_cancel₀ hD_pos.ne', one_smul]
    have hu0_p : u0 = p - t • (p - q0) := by
      calc u0 = p - (p - u0) := by abel
        _ = p - t • (p - q0) := by rw [hpu]
    rw [hu0_p]
    simp only [sub_smul, one_smul, smul_sub]
    abel
  have hident : ‖(1 - t) • (p - x) + t • (q0 - x)‖ ^ 2 =
      (1 - t) * ‖p - x‖ ^ 2 + t * ‖q0 - x‖ ^ 2 - t * (1 - t) * ‖p - q0‖ ^ 2 := by
    have hdiff : (p - x) - (q0 - x) = p - q0 := by abel
    have hsub := norm_sub_sq_real (p - x) (q0 - x)
    rw [hdiff] at hsub
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg h1mt_pos.le,
      Real.norm_of_nonneg ht_pos.le, inner_smul_left, inner_smul_right]
    simp only [conj_trivial]
    linear_combination t * (1 - t) * hsub
  have hpx_le : ‖p - x‖ ^ 2 ≤ D ^ 2 := by
    rw [← dist_eq_norm]
    have := dist_le_diam_of_mem A.finite_toSet.isBounded hpA hxA
    exact sq_le_sq' (by linarith [dist_nonneg (x := p) (y := x), hD_pos]) this
  have hqx_le : ‖q0 - x‖ ^ 2 ≤ D ^ 2 := by
    rw [← dist_eq_norm]
    have := dist_le_diam_of_mem A.finite_toSet.isBounded hq0A hxA
    exact sq_le_sq' (by linarith [dist_nonneg (x := q0) (y := x), hD_pos]) this
  have hpq_sq : ‖p - q0‖ ^ 2 = D ^ 2 := by rw [← dist_eq_norm, hpq0]
  have hu_sq : dist u0 x ^ 2 < D ^ 2 := by
    rw [dist_eq_norm, hu0_eq, hident, hpq_sq]
    have htD : t * (1 - t) * D ^ 2 = D - 1 := by
      dsimp only [t]
      field_simp [hD_pos.ne']
    have hcomb : (1 - t) * ‖p - x‖ ^ 2 + t * ‖q0 - x‖ ^ 2 ≤ D ^ 2 := by nlinarith
    linarith
  nlinarith [dist_nonneg (x := u0) (y := x)]

lemma first_order_vertex_relax {B : Finset ℝ²} {D : ℝ} (hD_pos : 0 < D)
    (hBsep : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → 1 ≤ dist x y)
    (hBdiam : ∀ x ∈ B, ∀ y ∈ B, dist x y ≤ D)
    {s : ℝ²} (hsB : s ∈ B) {v : ℝ²}
    (hv_u : ∀ u ∈ B.erase s, dist s u = 1 → 0 < ⟪s - u, v⟫_ℝ)
    (hv_d : ∀ q ∈ B.erase s, dist s q = D → ⟪s - q, v⟫_ℝ < 0) :
    ∃ s' : ℝ², s' ∉ B.erase s ∧
      (∀ x ∈ B.erase s, 1 < dist s' x) ∧
      (∀ x ∈ B.erase s, dist s' x < D) := by
  classical
  have hpair : ∀ x ∈ B.erase s, ∀ᶠ t : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      1 < dist (s + t • v) x ∧ dist (s + t • v) x < D := by
    intro x hx
    obtain ⟨hxs, hxB⟩ := Finset.mem_erase.mp hx
    have h1 : 1 ≤ dist s x := hBsep s hsB x hxB hxs.symm
    have hD : dist s x ≤ D := hBdiam s hsB x hxB
    have hgt1 : ∀ᶠ t : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0), 1 < dist (s + t • v) x := by
      by_cases heq1 : dist s x = 1
      · have hpos : 0 < ⟪s - x, v⟫_ℝ := hv_u x hx heq1
        filter_upwards [self_mem_nhdsWithin] with t ht
        have hsq : 1 < dist (s + t • v) x ^ 2 := by
          have hsp : (s + t • v) - x = (s - x) + t • v := by abel
          rw [dist_eq_norm, hsp, norm_add_sq_real, inner_smul_right, norm_smul,
            Real.norm_of_nonneg (le_of_lt ht)]
          have hsx2 : ‖s - x‖ ^ 2 = 1 := by rw [← dist_eq_norm, heq1]; norm_num
          have h2 : 0 < 2 * (t * ⟪s - x, v⟫_ℝ) := mul_pos (by norm_num) (mul_pos ht hpos)
          have h3 : 0 ≤ (t * ‖v‖) ^ 2 := sq_nonneg _
          linarith
        nlinarith [dist_nonneg (x := s + t • v) (y := x)]
      · have hlt1 : 1 < dist s x := lt_of_le_of_ne h1 (Ne.symm heq1)
        have hcont : Continuous (fun t : ℝ => dist (s + t • v) x) :=
          (continuous_const.add (continuous_id.smul continuous_const)).dist continuous_const
        have hopen : ∀ᶠ t : ℝ in nhds (0 : ℝ), 1 < dist (s + t • v) x :=
          hcont.continuousAt.eventually (isOpen_Ioi.mem_nhds (by simpa using hlt1))
        exact hopen.filter_mono nhdsWithin_le_nhds
    have hltD : ∀ᶠ t : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0), dist (s + t • v) x < D := by
      by_cases heqD : dist s x = D
      · have hneg : ⟪s - x, v⟫_ℝ < 0 := hv_d x hx heqD
        have hlin : ∀ᶠ t : ℝ in nhds (0 : ℝ), 2 * ⟪s - x, v⟫_ℝ + t * ‖v‖ ^ 2 < 0 :=
          ((continuous_const.add (continuous_id.mul continuous_const)).continuousAt).eventually
            (isOpen_Iio.mem_nhds (by simp; linarith))
        filter_upwards [hlin.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t hlt ht
        have hsq : dist (s + t • v) x ^ 2 < D ^ 2 := by
          have hsp : (s + t • v) - x = (s - x) + t • v := by abel
          rw [dist_eq_norm, hsp, norm_add_sq_real, inner_smul_right, norm_smul,
            Real.norm_of_nonneg (le_of_lt ht)]
          have hsx2 : ‖s - x‖ ^ 2 = D ^ 2 := by rw [← dist_eq_norm, heqD]
          have hmul : t * (2 * ⟪s - x, v⟫_ℝ + t * ‖v‖ ^ 2) < 0 := mul_neg_of_pos_of_neg ht hlt
          nlinarith
        nlinarith [dist_nonneg (x := s + t • v) (y := x)]
      · have hlt : dist s x < D := lt_of_le_of_ne hD heqD
        have hcont : Continuous (fun t : ℝ => dist (s + t • v) x) :=
          (continuous_const.add (continuous_id.smul continuous_const)).dist continuous_const
        have hopen : ∀ᶠ t : ℝ in nhds (0 : ℝ), dist (s + t • v) x < D :=
          hcont.continuousAt.eventually (isOpen_Iio.mem_nhds (by simpa using hlt))
        exact hopen.filter_mono nhdsWithin_le_nhds
    exact hgt1.and hltD
  have hall : ∀ᶠ t : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      ∀ x ∈ B.erase s, 1 < dist (s + t • v) x ∧ dist (s + t • v) x < D :=
    (Finset.eventually_all (B.erase s)).mpr hpair
  obtain ⟨t, ht⟩ := hall.exists
  refine ⟨s + t • v, ?_, fun x hx => (ht x hx).1, fun x hx => (ht x hx).2⟩
  intro hmem
  have h1 := (ht (s + t • v) hmem).1
  rw [dist_self] at h1
  linarith

lemma orthonormal_parseval_2d {e w v : ℝ²} (he : ‖e‖ = 1) (hw : ‖w‖ = 1) (horth : ⟪e, w⟫_ℝ = 0) :
    ⟪v, e⟫_ℝ ^ 2 + ⟪v, w⟫_ℝ ^ 2 = ‖v‖ ^ 2 := by
  have h1 : e 0 ^ 2 + e 1 ^ 2 = 1 := by
    have h := congrArg (· ^ 2) he
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two] at h
    simpa [Real.norm_eq_abs, sq_abs] using h
  have h2 : w 0 ^ 2 + w 1 ^ 2 = 1 := by
    have h := congrArg (· ^ 2) hw
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two] at h
    simpa [Real.norm_eq_abs, sq_abs] using h
  have h3 : e 0 * w 0 + e 1 * w 1 = 0 := by
    have h := horth
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h
    simpa [dotProduct, Fin.sum_univ_two, mul_comm] using h
  have hcol1 : e 0 ^ 2 + w 0 ^ 2 = 1 := by
    linear_combination (1 - e 0 ^ 2) * h2 + w 1 ^ 2 * h1 + (e 0 * w 0 - e 1 * w 1) * h3
  have hcol2 : e 1 ^ 2 + w 1 ^ 2 = 1 := by linear_combination h1 + h2 - hcol1
  have hdet : (e 0 * w 1 - e 1 * w 0) ^ 2 = 1 := by
    linear_combination (w 0 ^ 2 + w 1 ^ 2) * h1 + h2 - (e 0 * w 0 + e 1 * w 1) * h3
  have hcross : e 0 * e 1 + w 0 * w 1 = 0 := by
    have hsq : (e 0 * e 1 + w 0 * w 1) ^ 2 = 0 := by
      linear_combination (e 1 ^ 2 + w 1 ^ 2) * hcol1 + hcol2 - hdet
    exact sq_eq_zero_iff.mp hsq
  have hnorm2 : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  rw [hnorm2, EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, Fin.sum_univ_two, star_trivial]
  linear_combination v 0 ^ 2 * hcol1 + v 1 ^ 2 * hcol2 + 2 * v 0 * v 1 * hcross

lemma second_order_circular_relax {B : Finset ℝ²} {D : ℝ} (hD_gt1 : 1 < D)
    (hBsep : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → 1 ≤ dist x y)
    (hBdiam : ∀ x ∈ B, ∀ y ∈ B, dist x y ≤ D)
    {s u0 : ℝ²} (hsB : s ∈ B) (hu0B : u0 ∈ B) (hsu0 : dist s u0 = 1)
    {w : ℝ²} (hw_norm : ‖w‖ = 1) (hw_orth : ⟪s - u0, w⟫_ℝ = 0)
    (hw_u : ∀ u ∈ B.erase s, u ≠ u0 → dist s u = 1 → 0 < ⟪s - u, w⟫_ℝ)
    (hw_d : ∀ q ∈ B.erase s, dist s q = D → ⟪s - q, w⟫_ℝ ≤ 0) :
    ∃ s' : ℝ², s' ∉ B.erase s ∧
      dist s' u0 = 1 ∧
      (∀ x ∈ B.erase s, x ≠ u0 → 1 < dist s' x) ∧
      (∀ x ∈ B.erase s, dist s' x < D) := by
  classical
  have hD_pos : 0 < D := lt_trans zero_lt_one hD_gt1
  let e0 : ℝ² := s - u0
  have he0_norm : ‖e0‖ = 1 := by dsimp only [e0]; rw [← dist_eq_norm, hsu0]
  let γ : ℝ → ℝ² := fun δ => u0 + (Real.cos δ) • e0 + (Real.sin δ) • w
  have hγ_u0 : ∀ δ : ℝ, dist (γ δ) u0 = 1 := by
    intro δ
    have hsub : γ δ - u0 = (Real.cos δ) • e0 + (Real.sin δ) • w := by dsimp only [γ]; abel
    have hsq : dist (γ δ) u0 ^ 2 = 1 := by
      rw [dist_eq_norm, hsub, norm_add_sq_real, norm_smul, norm_smul, he0_norm, hw_norm,
        mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
        inner_smul_left, inner_smul_right, hw_orth]
      simp only [conj_trivial, mul_zero, add_zero]
      exact Real.cos_sq_add_sin_sq δ
    nlinarith [dist_nonneg (x := γ δ) (y := u0)]
  have hγ_diff : ∀ δ : ℝ, γ δ - s = (Real.sin δ) • w - (1 - Real.cos δ) • e0 := by
    intro δ
    dsimp only [γ, e0]
    rw [sub_smul, one_smul]
    abel
  have hγ_step_sq : ∀ δ : ℝ, ‖γ δ - s‖ ^ 2 = 2 * (1 - Real.cos δ) := by
    intro δ
    rw [hγ_diff δ, norm_sub_sq_real, norm_smul, norm_smul, hw_norm, he0_norm, mul_one, mul_one,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, inner_smul_left, inner_smul_right,
      real_inner_comm, hw_orth]
    simp only [conj_trivial, mul_zero, sub_zero]
    have hcs := Real.sin_sq_add_cos_sq δ
    nlinarith
  have hγ_cont : Continuous γ :=
    (continuous_const.add (Real.continuous_cos.smul continuous_const)).add
      (Real.continuous_sin.smul continuous_const)
  have hγ0 : γ 0 = s := by dsimp only [γ, e0]; simp [Real.cos_zero, Real.sin_zero]
  have hpair : ∀ x ∈ B.erase s, ∀ᶠ δ : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      (x ≠ u0 → 1 < dist (γ δ) x) ∧ dist (γ δ) x < D := by
    intro x hx
    obtain ⟨hxs, hxB⟩ := Finset.mem_erase.mp hx
    have h1 : 1 ≤ dist s x := hBsep s hsB x hxB hxs.symm
    have hD : dist s x ≤ D := hBdiam s hsB x hxB
    have hgt1 : ∀ᶠ δ : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0), x ≠ u0 → 1 < dist (γ δ) x := by
      by_cases hxu0 : x = u0
      · exact Filter.Eventually.of_forall (fun _ hne => (hne hxu0).elim)
      · by_cases heq1 : dist s x = 1
        · have hpos : 0 < ⟪s - x, w⟫_ℝ := hw_u x hx hxu0 heq1
          let g : ℝ → ℝ := fun δ =>
            2 * Real.cos (δ / 2) * ⟪s - x, w⟫_ℝ + 2 * Real.sin (δ / 2) * (1 - ⟪s - x, e0⟫_ℝ)
          have hg_cont : Continuous g :=
            ((continuous_const.mul (Real.continuous_cos.comp (continuous_id.div_const 2))).mul
              continuous_const).add
              ((continuous_const.mul (Real.continuous_sin.comp (continuous_id.div_const 2))).mul
                continuous_const)
          have hg0 : 0 < g 0 := by dsimp only [g]; simp [Real.cos_zero, Real.sin_zero]; linarith
          have hg_ev : ∀ᶠ δ : ℝ in nhds (0 : ℝ), 0 < g δ :=
            hg_cont.continuousAt.eventually (isOpen_Ioi.mem_nhds hg0)
          have hpi_ev : ∀ᶠ δ : ℝ in nhds (0 : ℝ), δ < Real.pi :=
            isOpen_Iio.mem_nhds Real.pi_pos
          filter_upwards [hg_ev.filter_mono nhdsWithin_le_nhds,
            hpi_ev.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with δ hgd hdpi hdpos _
          have hd0 : 0 < δ := hdpos
          have hsin_pos : 0 < Real.sin (δ / 2) :=
            Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
          have hsin_eq : Real.sin δ = 2 * Real.sin (δ / 2) * Real.cos (δ / 2) := by
            have := Real.sin_two_mul (δ / 2)
            rwa [show 2 * (δ / 2) = δ by ring] at this
          have h1cos_eq : 1 - Real.cos δ = 2 * Real.sin (δ / 2) ^ 2 := by
            have h1c := Real.cos_two_mul' (δ / 2)
            rw [show 2 * (δ / 2) = δ by ring] at h1c
            have hsc := Real.sin_sq_add_cos_sq (δ / 2)
            nlinarith
          have hsq : 1 < dist (γ δ) x ^ 2 := by
            have hsp : γ δ - x = (s - x) + (γ δ - s) := by abel
            rw [dist_eq_norm, hsp, norm_add_sq_real, hγ_step_sq δ, hγ_diff δ,
              inner_sub_right, inner_smul_right, inner_smul_right]
            have hsx2 : ‖s - x‖ ^ 2 = 1 := by rw [← dist_eq_norm, heq1]; norm_num
            have hfac : 2 * (Real.sin δ * ⟪s - x, w⟫_ℝ - (1 - Real.cos δ) * ⟪s - x, e0⟫_ℝ) +
                2 * (1 - Real.cos δ) = 2 * Real.sin (δ / 2) * g δ := by
              dsimp only [g]; rw [hsin_eq, h1cos_eq]; ring
            have hprod : 0 < 2 * Real.sin (δ / 2) * g δ :=
              mul_pos (mul_pos (by norm_num) hsin_pos) hgd
            linarith
          nlinarith [dist_nonneg (x := γ δ) (y := x)]
        · have hlt1 : 1 < dist s x := lt_of_le_of_ne h1 (Ne.symm heq1)
          have hcont : Continuous (fun δ : ℝ => dist (γ δ) x) := hγ_cont.dist continuous_const
          have hopen : ∀ᶠ δ : ℝ in nhds (0 : ℝ), 1 < dist (γ δ) x :=
            hcont.continuousAt.eventually (isOpen_Ioi.mem_nhds (by simpa [hγ0] using hlt1))
          filter_upwards [hopen.filter_mono nhdsWithin_le_nhds] with δ hδ _
          exact hδ
    have hltD : ∀ᶠ δ : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0), dist (γ δ) x < D := by
      by_cases heqD : dist s x = D
      · have hle0 : ⟪s - x, w⟫_ℝ ≤ 0 := hw_d x hx heqD
        by_cases hneg : ⟪s - x, w⟫_ℝ < 0
        · let g : ℝ → ℝ := fun δ =>
            2 * Real.cos (δ / 2) * ⟪s - x, w⟫_ℝ + 2 * Real.sin (δ / 2) * (1 - ⟪s - x, e0⟫_ℝ)
          have hg_cont : Continuous g :=
            ((continuous_const.mul (Real.continuous_cos.comp (continuous_id.div_const 2))).mul
              continuous_const).add
              ((continuous_const.mul (Real.continuous_sin.comp (continuous_id.div_const 2))).mul
                continuous_const)
          have hg0 : g 0 < 0 := by dsimp only [g]; simp [Real.cos_zero, Real.sin_zero]; linarith
          have hg_ev : ∀ᶠ δ : ℝ in nhds (0 : ℝ), g δ < 0 :=
            hg_cont.continuousAt.eventually (isOpen_Iio.mem_nhds hg0)
          have hpi_ev : ∀ᶠ δ : ℝ in nhds (0 : ℝ), δ < Real.pi :=
            isOpen_Iio.mem_nhds Real.pi_pos
          filter_upwards [hg_ev.filter_mono nhdsWithin_le_nhds,
            hpi_ev.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with δ hgd hdpi hdpos
          have hd0 : 0 < δ := hdpos
          have hsin_pos : 0 < Real.sin (δ / 2) :=
            Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
          have hsin_eq : Real.sin δ = 2 * Real.sin (δ / 2) * Real.cos (δ / 2) := by
            have := Real.sin_two_mul (δ / 2)
            rwa [show 2 * (δ / 2) = δ by ring] at this
          have h1cos_eq : 1 - Real.cos δ = 2 * Real.sin (δ / 2) ^ 2 := by
            have h1c := Real.cos_two_mul' (δ / 2)
            rw [show 2 * (δ / 2) = δ by ring] at h1c
            have hsc := Real.sin_sq_add_cos_sq (δ / 2)
            nlinarith
          have hsq : dist (γ δ) x ^ 2 < D ^ 2 := by
            have hsp : γ δ - x = (s - x) + (γ δ - s) := by abel
            rw [dist_eq_norm, hsp, norm_add_sq_real, hγ_step_sq δ, hγ_diff δ,
              inner_sub_right, inner_smul_right, inner_smul_right]
            have hsx2 : ‖s - x‖ ^ 2 = D ^ 2 := by rw [← dist_eq_norm, heqD]
            have hfac : 2 * (Real.sin δ * ⟪s - x, w⟫_ℝ - (1 - Real.cos δ) * ⟪s - x, e0⟫_ℝ) +
                2 * (1 - Real.cos δ) = 2 * Real.sin (δ / 2) * g δ := by
              dsimp only [g]; rw [hsin_eq, h1cos_eq]; ring
            have hprod : 2 * Real.sin (δ / 2) * g δ < 0 :=
              mul_neg_of_pos_of_neg (mul_pos (by norm_num) hsin_pos) hgd
            linarith
          nlinarith [dist_nonneg (x := γ δ) (y := x)]
        · have hzero : ⟪s - x, w⟫_ℝ = 0 := le_antisymm hle0 (not_lt.mp hneg)
          have hin_ge : (1 : ℝ) / 2 ≤ ⟪s - x, e0⟫_ℝ := by
            have huq : dist u0 x ≤ D := hBdiam u0 hu0B x hxB
            have hsq : dist u0 x ^ 2 ≤ dist s x ^ 2 := by
              rw [heqD]
              exact sq_le_sq' (by linarith [dist_nonneg (x := u0) (y := x), hD_pos]) huq
            have hsp : u0 - x = (s - x) - e0 := by dsimp only [e0]; abel
            rw [dist_eq_norm, dist_eq_norm, hsp, norm_sub_sq_real, he0_norm] at hsq
            linarith
          have he0_eq_D : ⟪s - x, e0⟫_ℝ = D := by
            have hdecomp : ⟪s - x, e0⟫_ℝ ^ 2 + ⟪s - x, w⟫_ℝ ^ 2 = ‖s - x‖ ^ 2 :=
              orthonormal_parseval_2d he0_norm hw_norm hw_orth
            rw [hzero, zero_pow (by norm_num), add_zero, ← dist_eq_norm, heqD] at hdecomp
            nlinarith
          have hpi_ev : ∀ᶠ δ : ℝ in nhds (0 : ℝ), δ < Real.pi :=
            isOpen_Iio.mem_nhds Real.pi_pos
          filter_upwards [hpi_ev.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with δ hdpi hdpos
          have hd0 : 0 < δ := hdpos
          have h1cos_pos : 0 < 1 - Real.cos δ := by
            have hlt : Real.cos δ < Real.cos 0 :=
              Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hdpi.le hd0
            rw [Real.cos_zero] at hlt; linarith
          have hsq : dist (γ δ) x ^ 2 < D ^ 2 := by
            have hsp : γ δ - x = (s - x) + (γ δ - s) := by abel
            rw [dist_eq_norm, hsp, norm_add_sq_real, hγ_step_sq δ, hγ_diff δ,
              inner_sub_right, inner_smul_right, inner_smul_right, hzero, he0_eq_D]
            have hsx2 : ‖s - x‖ ^ 2 = D ^ 2 := by rw [← dist_eq_norm, heqD]
            nlinarith
          nlinarith [dist_nonneg (x := γ δ) (y := x)]
      · have hlt : dist s x < D := lt_of_le_of_ne hD heqD
        have hcont : Continuous (fun δ : ℝ => dist (γ δ) x) := hγ_cont.dist continuous_const
        have hopen : ∀ᶠ δ : ℝ in nhds (0 : ℝ), dist (γ δ) x < D :=
          hcont.continuousAt.eventually (isOpen_Iio.mem_nhds (by simpa [hγ0] using hlt))
        exact hopen.filter_mono nhdsWithin_le_nhds
    exact hgt1.and hltD
  have hall : ∀ᶠ δ : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      ∀ x ∈ B.erase s, (x ≠ u0 → 1 < dist (γ δ) x) ∧ dist (γ δ) x < D :=
    (Finset.eventually_all (B.erase s)).mpr hpair
  obtain ⟨δ, hδ⟩ := hall.exists
  refine ⟨γ δ, ?_, hγ_u0 δ, fun x hx hne => (hδ x hx).1 hne, fun x hx => (hδ x hx).2⟩
  intro hmem
  by_cases hgu : γ δ = u0
  · have h1 := hγ_u0 δ; rw [hgu, dist_self] at h1; linarith
  · have h1 := (hδ (γ δ) hmem).1 hgu; rw [dist_self] at h1; linarith

/- ### Part 3: Iterative second-order peeling of unlockable diametral vertices -/

lemma exists_second_order_locked_diam_pair (A : Finset ℝ²)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q)
    (hD_gt1 : 1 < diam (A : Set ℝ²))
    (hmin : ∀ B : Finset ℝ², B.card = A.card →
      (∀ p ∈ B, ∀ q ∈ B, p ≠ q → 1 ≤ dist p q) → diam (A : Set ℝ²) ≤ diam (B : Set ℝ²)) :
    ∃ p ∈ A, ∃ q ∈ A, dist p q = diam (A : Set ℝ²) ∧
      ∀ z ∈ ({p, q} : Finset ℝ²), (∃ u ∈ A, dist z u = 1) ∧
        (∀ u0 ∈ A, dist z u0 = 1 → ∀ w : ℝ², ‖w‖ = 1 → ⟪z - u0, w⟫_ℝ = 0 →
          (∀ u ∈ A, u ≠ u0 → dist z u = 1 → 0 < ⟪z - u, w⟫_ℝ) →
          ∃ r ∈ A, dist z r = diam (A : Set ℝ²) ∧ 0 < ⟪z - r, w⟫_ℝ) := by
  classical
  let D : ℝ := diam (A : Set ℝ²)
  have hD_pos : 0 < D := lt_trans zero_lt_one hD_gt1
  let Locked2 : ℝ² → Prop := fun z =>
    (∃ u ∈ A, dist z u = 1) ∧
    (∀ u0 ∈ A, dist z u0 = 1 → ∀ w : ℝ², ‖w‖ = 1 → ⟪z - u0, w⟫_ℝ = 0 →
      (∀ u ∈ A, u ≠ u0 → dist z u = 1 → 0 < ⟪z - u, w⟫_ℝ) →
      ∃ r ∈ A, dist z r = D ∧ 0 < ⟪z - r, w⟫_ℝ)
  by_contra hno
  have hcover_diam : ∀ a ∈ A, ∀ b ∈ A, dist a b = D → ¬ Locked2 a ∨ ¬ Locked2 b := by
    intro a ha b hb hab
    by_contra hboth; push Not at hboth
    apply hno
    refine ⟨a, ha, b, hb, hab, fun z hz => ?_⟩
    rcases Finset.mem_insert.mp hz with rfl | hz2
    · exact hboth.1
    · rw [Finset.mem_singleton.mp hz2]
      exact hboth.2
  let S : Finset ℝ² := A.filter (fun z => (∃ r ∈ A, dist z r = D) ∧ ¬ Locked2 z)
  have hstep : ∀ T : Finset ℝ², T ⊆ S →
      ∃ B : Finset ℝ², B.card = A.card ∧
        (∀ x ∈ B, ∀ y ∈ B, x ≠ y → 1 ≤ dist x y) ∧
        (∀ x ∈ B, ∀ y ∈ B, dist x y ≤ D) ∧
        (∀ x ∈ A, x ∉ T → x ∈ B) ∧
        (∀ x ∈ B, ∀ y ∈ B, dist x y = D → x ∈ A ∧ y ∈ A ∧ x ∉ T ∧ y ∉ T) ∧
        (∀ z ∈ S \ T, ∀ u ∈ B, dist z u = 1 → u ∈ A) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨A, rfl, hsep,
        fun x hx y hy => dist_le_diam_of_mem A.finite_toSet.isBounded hx hy,
        fun x hx _ => hx,
        fun x hx y hy _ => ⟨hx, hy, Finset.notMem_empty _, Finset.notMem_empty _⟩,
        fun _ _ _ hu _ => hu⟩
    | @insert s T0 hs_not_T0 ih =>
      intro hsub
      have hsS : s ∈ S := hsub (Finset.mem_insert_self s T0)
      have hT0_sub : T0 ⊆ S := (Finset.subset_insert s T0).trans hsub
      obtain ⟨B, hBcard, hBsep, hBdiam, hA_in_B, hBdiam_src, hBunit_src⟩ := ih hT0_sub
      have hsA : s ∈ A := (Finset.mem_filter.mp hsS).1
      have hsB : s ∈ B := hA_in_B s hsA hs_not_T0
      have hs_SminusT0 : s ∈ S \ T0 := Finset.mem_sdiff.mpr ⟨hsS, hs_not_T0⟩
      have hnot_lock : ¬ Locked2 s := (Finset.mem_filter.mp hsS).2.2
      have hrelax : ∃ s' : ℝ², s' ∉ B.erase s ∧
          (∀ x ∈ B.erase s, 1 ≤ dist s' x) ∧
          (∀ x ∈ B.erase s, dist s' x = 1 → x ∈ A ∧ ∀ r ∈ A, dist x r < D) ∧
          (∀ x ∈ B.erase s, dist s' x < D) := by
        by_cases hiso : ∀ u ∈ A, dist s u ≠ 1
        · by_cases hQ_empty : ∀ q ∈ B.erase s, dist s q ≠ D
          · refine ⟨s, Finset.notMem_erase s B,
              fun x hx => hBsep s hsB x (Finset.mem_of_mem_erase hx) (Finset.ne_of_mem_erase hx).symm,
              fun x hx h1 => by
                have hxA : x ∈ A := hBunit_src s hs_SminusT0 x (Finset.mem_of_mem_erase hx) h1
                exact (hiso x hxA h1).elim,
              fun x hx => lt_of_le_of_ne (hBdiam s hsB x (Finset.mem_of_mem_erase hx)) (hQ_empty x hx)⟩
          · push Not at hQ_empty
            obtain ⟨q0, hq0_er, hsq0⟩ := hQ_empty
            have hq0B : q0 ∈ B := Finset.mem_of_mem_erase hq0_er
            have hv_u : ∀ u ∈ B.erase s, dist s u = 1 → 0 < ⟪s - u, q0 - s⟫_ℝ := by
              intro u hu h1
              have huA : u ∈ A := hBunit_src s hs_SminusT0 u (Finset.mem_of_mem_erase hu) h1
              exact (hiso u huA h1).elim
            have hv_d : ∀ q ∈ B.erase s, dist s q = D → ⟪s - q, q0 - s⟫_ℝ < 0 := by
              intro q hq hsq
              have hqq0 : dist q q0 ≤ D := hBdiam q (Finset.mem_of_mem_erase hq) q0 hq0B
              have hsq_le : dist q q0 ^ 2 ≤ D ^ 2 :=
                sq_le_sq' (by linarith [dist_nonneg (x := q) (y := q0), hD_pos]) hqq0
              have hsp : q - q0 = (q - s) + (s - q0) := by abel
              rw [dist_eq_norm, hsp, norm_add_sq_real] at hsq_le
              have h1 : ‖q - s‖ ^ 2 = D ^ 2 := by rw [← dist_eq_norm, dist_comm, hsq]
              have h2 : ‖s - q0‖ ^ 2 = D ^ 2 := by rw [← dist_eq_norm, hsq0]
              have h3 : ⟪s - q, q0 - s⟫_ℝ = ⟪q - s, s - q0⟫_ℝ := by
                rw [show s - q = -(q - s) by abel, show q0 - s = -(s - q0) by abel,
                  inner_neg_left, inner_neg_right, neg_neg]
              nlinarith
            obtain ⟨s', hs'_not, hs'_gt1, hs'_ltD⟩ :=
              first_order_vertex_relax hD_pos hBsep hBdiam hsB hv_u hv_d
            exact ⟨s', hs'_not, fun x hx => (hs'_gt1 x hx).le,
              fun x hx h1 => by linarith [hs'_gt1 x hx], hs'_ltD⟩
        · push Not at hiso
          have h2fail : ¬ (∀ u0 ∈ A, dist s u0 = 1 → ∀ w : ℝ², ‖w‖ = 1 → ⟪s - u0, w⟫_ℝ = 0 →
              (∀ u ∈ A, u ≠ u0 → dist s u = 1 → 0 < ⟪s - u, w⟫_ℝ) →
              ∃ r ∈ A, dist s r = D ∧ 0 < ⟪s - r, w⟫_ℝ) := fun h => hnot_lock ⟨hiso, h⟩
          push Not at h2fail
          obtain ⟨u0, hu0A, hsu0, w, hw_norm, hw_orth, hw_uA, hw_dA⟩ := h2fail
          by_cases hstrict_d : ∀ q ∈ B.erase s, dist s q = D → ⟪s - q, w⟫_ℝ < 0
          · -- All active diametral chords in B have strictly negative inner product with w:
            -- tilt w slightly outward along s - u0 to get a pure 1st-order strict relaxation!
            have hlin_u : ∀ u ∈ B.erase s, dist s u = 1 →
                ∀ᶠ η : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
                  0 < ⟪s - u, w + η • (s - u0)⟫_ℝ := by
              intro u hu h1
              by_cases hu_eq : u = u0
              · subst hu_eq
                filter_upwards [self_mem_nhdsWithin] with η hη
                have hη0 : 0 < η := hη
                rw [inner_add_right, inner_smul_right, hw_orth, zero_add,
                  real_inner_self_eq_norm_sq, ← dist_eq_norm, hsu0]
                nlinarith
              · have huA : u ∈ A := hBunit_src s hs_SminusT0 u (Finset.mem_of_mem_erase hu) h1
                have hpos : 0 < ⟪s - u, w⟫_ℝ := hw_uA u huA hu_eq h1
                have hcont : Continuous (fun η : ℝ => ⟪s - u, w + η • (s - u0)⟫_ℝ) :=
                  continuous_const.inner (continuous_const.add (continuous_id.smul continuous_const))
                have hopen : ∀ᶠ η : ℝ in nhds (0 : ℝ), 0 < ⟪s - u, w + η • (s - u0)⟫_ℝ :=
                  hcont.continuousAt.eventually (isOpen_Ioi.mem_nhds (by simpa using hpos))
                exact hopen.filter_mono nhdsWithin_le_nhds
            have hlin_d : ∀ q ∈ B.erase s, dist s q = D →
                ∀ᶠ η : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
                  ⟪s - q, w + η • (s - u0)⟫_ℝ < 0 := by
              intro q hq hsq
              have hneg : ⟪s - q, w⟫_ℝ < 0 := hstrict_d q hq hsq
              have hcont : Continuous (fun η : ℝ => ⟪s - q, w + η • (s - u0)⟫_ℝ) :=
                continuous_const.inner (continuous_const.add (continuous_id.smul continuous_const))
              have hopen : ∀ᶠ η : ℝ in nhds (0 : ℝ), ⟪s - q, w + η • (s - u0)⟫_ℝ < 0 :=
                hcont.continuousAt.eventually (isOpen_Iio.mem_nhds (by simpa using hneg))
              exact hopen.filter_mono nhdsWithin_le_nhds
            have hall_η : ∀ᶠ η : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
                ∀ x ∈ B.erase s,
                  (dist s x = 1 → 0 < ⟪s - x, w + η • (s - u0)⟫_ℝ) ∧
                  (dist s x = D → ⟪s - x, w + η • (s - u0)⟫_ℝ < 0) := by
              refine (Finset.eventually_all (B.erase s)).mpr (fun x hx => ?_)
              have h1ev : ∀ᶠ η : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
                  dist s x = 1 → 0 < ⟪s - x, w + η • (s - u0)⟫_ℝ := by
                by_cases h1 : dist s x = 1
                · filter_upwards [hlin_u x hx h1] with η hη _; exact hη
                · exact Filter.Eventually.of_forall (fun _ h => (h1 h).elim)
              have hDev : ∀ᶠ η : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
                  dist s x = D → ⟪s - x, w + η • (s - u0)⟫_ℝ < 0 := by
                by_cases hD : dist s x = D
                · filter_upwards [hlin_d x hx hD] with η hη _; exact hη
                · exact Filter.Eventually.of_forall (fun _ h => (hD h).elim)
              exact h1ev.and hDev
            obtain ⟨η, hη⟩ := hall_η.exists
            obtain ⟨s', hs'_not, hs'_gt1, hs'_ltD⟩ :=
              first_order_vertex_relax hD_pos hBsep hBdiam hsB
                (fun u hu h1 => (hη u hu).1 h1) (fun q hq hD => (hη q hq).2 hD)
            exact ⟨s', hs'_not, fun x hx => (hs'_gt1 x hx).le,
              fun x hx h1 => by linarith [hs'_gt1 x hx], hs'_ltD⟩
          · -- Some active diametral partner q0 in B has <s - q0, w> = 0, so u0 is strictly
            -- collinear on (s, q0) and hence u0 is NEVER diametral in A (so u0 ∉ T0 and u0 ∈ B)!
            push Not at hstrict_d
            obtain ⟨q0, hq0_er, hsq0, hge0⟩ := hstrict_d
            have hq0A : q0 ∈ A := (hBdiam_src s hsB q0 (Finset.mem_of_mem_erase hq0_er) hsq0).2.1
            have hle0 : ⟪s - q0, w⟫_ℝ ≤ 0 := hw_dA q0 hq0A hsq0
            have hzero : ⟪s - q0, w⟫_ℝ = 0 := le_antisymm hle0 hge0
            have he0_norm : ‖s - u0‖ = 1 := by rw [← dist_eq_norm, hsu0]
            have hin_ge : (1 : ℝ) / 2 ≤ ⟪s - q0, s - u0⟫_ℝ :=
              inner_inward_ge_half hu0A hq0A hsq0 hsu0
            have hcol : s - q0 = D • (s - u0) := by
              have hdecomp : ⟪s - q0, s - u0⟫_ℝ ^ 2 + ⟪s - q0, w⟫_ℝ ^ 2 = ‖s - q0‖ ^ 2 :=
                orthonormal_parseval_2d he0_norm hw_norm hw_orth
              rw [hzero, zero_pow (by norm_num), add_zero, ← dist_eq_norm, hsq0] at hdecomp
              have hin_eq_D : ⟪s - q0, s - u0⟫_ℝ = D := by nlinarith
              have hdiff_sq : ‖(s - q0) - D • (s - u0)‖ ^ 2 = 0 := by
                rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hD_pos.le, he0_norm, mul_one,
                  inner_smul_right, hin_eq_D, ← dist_eq_norm, hsq0]
                ring
              have hdiff0 : (s - q0) - D • (s - u0) = 0 :=
                norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff_sq)
              exact sub_eq_zero.mp hdiff0
            have hu0_not_diam : ∀ r ∈ A, dist u0 r < D :=
              collinear_pivot_not_diametral hsA hq0A hD_gt1 hsq0 hcol
            have hu0_not_T0 : u0 ∉ T0 := fun hu0T0 => by
              obtain ⟨r, hrA, hru0⟩ := (Finset.mem_filter.mp (hT0_sub hu0T0)).2.1
              linarith [hu0_not_diam r hrA]
            have hu0B : u0 ∈ B := hA_in_B u0 hu0A hu0_not_T0
            have hw_uB : ∀ u ∈ B.erase s, u ≠ u0 → dist s u = 1 → 0 < ⟪s - u, w⟫_ℝ := by
              intro u hu hne h1
              have huA : u ∈ A := hBunit_src s hs_SminusT0 u (Finset.mem_of_mem_erase hu) h1
              exact hw_uA u huA hne h1
            have hw_dB : ∀ q ∈ B.erase s, dist s q = D → ⟪s - q, w⟫_ℝ ≤ 0 := by
              intro q hq hsq
              have hqA : q ∈ A := (hBdiam_src s hsB q (Finset.mem_of_mem_erase hq) hsq).2.1
              exact hw_dA q hqA hsq
            obtain ⟨s', hs'_not, hs'_u0, hs'_gt1, hs'_ltD⟩ :=
              second_order_circular_relax hD_gt1 hBsep hBdiam hsB hu0B hsu0 hw_norm hw_orth hw_uB hw_dB
            refine ⟨s', hs'_not, ?_, ?_, hs'_ltD⟩
            · intro x hx
              by_cases hxu0 : x = u0
              · rw [hxu0, hs'_u0]
              · exact (hs'_gt1 x hx hxu0).le
            · intro x hx h1
              by_cases hxu0 : x = u0
              · rw [hxu0]; exact ⟨hu0A, hu0_not_diam⟩
              · linarith [hs'_gt1 x hx hxu0]
      obtain ⟨s', hs'_not, hs'_ge1, hs'_unit_nondiam, hs'_ltD⟩ := hrelax
      let B' : Finset ℝ² := insert s' (B.erase s)
      have hB'card : B'.card = A.card := by
        dsimp only [B']
        rw [Finset.card_insert_of_notMem hs'_not, Finset.card_erase_of_mem hsB, hBcard]
        have hpos : 0 < A.card := Finset.card_pos.mpr ⟨s, hsA⟩
        omega
      refine ⟨B', hB'card, ?_, ?_, ?_, ?_, ?_⟩
      · intro x hx y hy hxy
        rcases Finset.mem_insert.mp hx with rfl | hx_er
        · rcases Finset.mem_insert.mp hy with rfl | hy_er
          · exact (hxy rfl).elim
          · exact hs'_ge1 y hy_er
        · rcases Finset.mem_insert.mp hy with rfl | hy_er
          · rw [dist_comm]; exact hs'_ge1 x hx_er
          · exact hBsep x (Finset.mem_of_mem_erase hx_er) y (Finset.mem_of_mem_erase hy_er) hxy
      · intro x hx y hy
        rcases Finset.mem_insert.mp hx with rfl | hx_er
        · rcases Finset.mem_insert.mp hy with rfl | hy_er
          · rw [dist_self]; exact hD_pos.le
          · exact (hs'_ltD y hy_er).le
        · rcases Finset.mem_insert.mp hy with rfl | hy_er
          · rw [dist_comm]; exact (hs'_ltD x hx_er).le
          · exact hBdiam x (Finset.mem_of_mem_erase hx_er) y (Finset.mem_of_mem_erase hy_er)
      · intro x hxA hx_not
        have hxs : x ≠ s := fun h => hx_not (h ▸ Finset.mem_insert_self s T0)
        have hx_not_T0 : x ∉ T0 := fun h => hx_not (Finset.mem_insert_of_mem h)
        exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxs, hA_in_B x hxA hx_not_T0⟩)
      · intro x hx y hy hxyD
        rcases Finset.mem_insert.mp hx with rfl | hx_er
        · rcases Finset.mem_insert.mp hy with rfl | hy_er
          · rw [dist_self] at hxyD; linarith
          · linarith [hs'_ltD y hy_er]
        · rcases Finset.mem_insert.mp hy with rfl | hy_er
          · rw [dist_comm] at hxyD; linarith [hs'_ltD x hx_er]
          · obtain ⟨hxA, hyA, hxT0, hyT0⟩ :=
              hBdiam_src x (Finset.mem_of_mem_erase hx_er) y (Finset.mem_of_mem_erase hy_er) hxyD
            refine ⟨hxA, hyA, ?_, ?_⟩
            · intro hmem
              rcases Finset.mem_insert.mp hmem with rfl | hmem0
              · exact (Finset.ne_of_mem_erase hx_er) rfl
              · exact hxT0 hmem0
            · intro hmem
              rcases Finset.mem_insert.mp hmem with rfl | hmem0
              · exact (Finset.ne_of_mem_erase hy_er) rfl
              · exact hyT0 hmem0
      · intro z hz u hu hzu1
        have hzS : z ∈ S := (Finset.mem_sdiff.mp hz).1
        have hz_not_ins : z ∉ insert s T0 := (Finset.mem_sdiff.mp hz).2
        have hzs : z ≠ s := fun h => hz_not_ins (h ▸ Finset.mem_insert_self s T0)
        have hz_not_T0 : z ∉ T0 := fun h => hz_not_ins (Finset.mem_insert_of_mem h)
        rcases Finset.mem_insert.mp hu with rfl | hu_er
        · have hz_er : z ∈ B.erase s :=
            Finset.mem_erase.mpr ⟨hzs, hA_in_B z (Finset.mem_filter.mp hzS).1 hz_not_T0⟩
          have hz_nondiam := (hs'_unit_nondiam z hz_er (by rw [dist_comm]; exact hzu1)).2
          obtain ⟨r, hrA, hzr⟩ := (Finset.mem_filter.mp hzS).2.1
          linarith [hz_nondiam r hrA]
        · exact hBunit_src z (Finset.mem_sdiff.mpr ⟨hzS, hz_not_T0⟩) u
            (Finset.mem_of_mem_erase hu_er) hzu1
  obtain ⟨B, hBcard, hBsep, hBdiam, _hA_in_B, hBdiam_src, _hBunit_src⟩ := hstep S Subset.rfl
  have hBne : B.Nonempty := by
    have hAne : A.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      rw [hempty] at hD_gt1
      simp only [Finset.coe_empty, Metric.diam_empty] at hD_gt1
      linarith
    exact Finset.card_pos.mp (hBcard.symm ▸ Finset.card_pos.mpr hAne)
  obtain ⟨x, hxB, y, hyB, hxy_diam⟩ := OMA.R_Erdos99_erdos_99_R3.exists_dist_eq_diam B hBne
  have hD_le_B : D ≤ diam (B : Set ℝ²) := hmin B hBcard hBsep
  have hB_le_D : diam (B : Set ℝ²) ≤ D := by
    rw [← hxy_diam]; exact hBdiam x hxB y hyB
  have hxyD : dist x y = D := by linarith
  obtain ⟨hxA, hyA, hxS, hyS⟩ := hBdiam_src x hxB y hyB hxyD
  rcases hcover_diam x hxA y hyA hxyD with hxl | hyl
  · exact hxS (Finset.mem_filter.mpr ⟨hxA, ⟨y, hyA, hxyD⟩, hxl⟩)
  · exact hyS (Finset.mem_filter.mpr ⟨hyA, ⟨x, hxA, by rw [dist_comm]; exact hxyD⟩, hyl⟩)

/- ### Part 4: Reduction hypotheses H1, H2 and main theorem -/

/-- Diametral vertex near-degree bound: in any 1-separated planar point set of diameter `> 1`,
every diametral vertex has at most `4` near-neighbors at distance `< 2 / sqrt(3)`. -/
def H1 : Prop :=
  ∀ A : Finset ℝ², (∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) →
    1 < diam (A : Set ℝ²) →
    ∀ p ∈ A, (∃ q ∈ A, dist p q = diam (A : Set ℝ²)) →
      ((A.erase p).filter (fun r => dist p r < 2 / Real.sqrt 3)).card ≤ 4

/-- Second-order locked sub-Thue quadrangulated jamming core: inside the `2 / sqrt(3)` Thue
diameter window, with `n - O(sqrt(n))` vertices of near-degree `>= 6`, at most `O(sqrt(n))`
diametral vertices (each of unit degree `<= 3`), `O(sqrt(n))` total near-neighbor stretch,
global first-order Farkas rigidity on the non-isolated core, and at least one diametral pair
whose endpoints are both non-isolated and second-order circularly locked, no triangle-free
configuration in `3n <= |E_1^{ord}| <= 4n - 8` is optimal. -/
def H2 : Prop :=
  ∀ᶠ n : ℕ in Filter.atTop, ∀ A : Finset ℝ², A.card = n →
    (∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) → (∃ p ∈ A, ∃ q ∈ A, dist p q = 1) →
    Real.sqrt (2 * Real.sqrt 3 / Real.pi * (n : ℝ)) - 2 / Real.sqrt 3 ≤ diam (A : Set ℝ²) →
    diam (A : Set ℝ²) < Real.sqrt (2 * Real.sqrt 3 / Real.pi * (n : ℝ)) →
    ((n : ℝ) - (Real.pi / Real.sqrt 3 * Real.sqrt (2 * Real.sqrt 3 / Real.pi * (n : ℝ)) +
      Real.pi / 3) / (Real.pi / 18 - Real.sqrt 3 / 12) ≤
      ((A.filter (fun p => 6 ≤ ((A.erase p).filter (fun q => dist p q < 2 / Real.sqrt 3)).card)).card : ℝ)) →
    (((A.filter (fun p => ∃ q ∈ A, dist p q = diam (A : Set ℝ²))).card : ℝ) ≤
      (Real.pi / Real.sqrt 3 * Real.sqrt (2 * Real.sqrt 3 / Real.pi * (n : ℝ)) +
        Real.pi / 3) / (Real.pi / 18 - Real.sqrt 3 / 12)) →
    (∑ p ∈ A, ∑ q ∈ (A.erase p).filter (fun q => dist p q < 2 / Real.sqrt 3), (dist p q - 1) ≤
      12 * (Real.pi / Real.sqrt 3 * Real.sqrt (2 * Real.sqrt 3 / Real.pi * (n : ℝ)) + Real.pi / 3)) →
    (∀ p ∈ A, (∃ q ∈ A, dist p q = diam (A : Set ℝ²)) → (A.filter (fun u => dist p u = 1)).card ≤ 3) →
    (∀ v : ℝ² → ℝ², (∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → 0 ≤ ⟪p - q, v p - v q⟫_ℝ) →
      ∃ p ∈ A, ∃ q ∈ A, (∃ u ∈ A, dist p u = 1) ∧ (∃ w ∈ A, dist q w = 1) ∧
        dist p q = diam (A : Set ℝ²) ∧ 0 ≤ ⟪p - q, v p - v q⟫_ℝ) →
    (∃ p ∈ A, ∃ q ∈ A, dist p q = diam (A : Set ℝ²) ∧
      ∀ z ∈ ({p, q} : Finset ℝ²), (∃ u ∈ A, dist z u = 1) ∧
        (∀ u0 ∈ A, dist z u0 = 1 → ∀ w : ℝ², ‖w‖ = 1 → ⟪z - u0, w⟫_ℝ = 0 →
          (∀ u ∈ A, u ≠ u0 → dist z u = 1 → 0 < ⟪z - u, w⟫_ℝ) →
          ∃ r ∈ A, dist z r = diam (A : Set ℝ²) ∧ 0 < ⟪z - r, w⟫_ℝ)) →
    (¬ ∃ p ∈ A, ∃ q ∈ A, ∃ r ∈ A, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1) →
    3 * n ≤ ((A ×ˢ A).filter (fun z => dist z.1 z.2 = 1)).card →
    ((A ×ˢ A).filter (fun z => dist z.1 z.2 = 1)).card ≤ 4 * n - 8 →
    ∃ B : Finset ℝ², B.card = n ∧ (∀ p ∈ B, ∀ q ∈ B, p ≠ q → 1 ≤ dist p q) ∧ diam (B : Set ℝ²) < diam (A : Set ℝ²)

theorem main : H1 → H2 → OMA.R_Erdos99_erdos_99_R3_H3_R1.H2 := by
  intro h1 h2
  filter_upwards [(eventually_ge_atTop 10).and h2] with n ⟨hn10, hn_h2⟩
  intro A hcard hsep hex1 hd_lb hd_ub hhigh_lb hstretch _hdeg5 _hplanar _hhp hfarkas_core
    htri hquad_lo hquad_hi
  classical
  have hD_gt1 : 1 < diam (A : Set ℝ²) := by
    have hs3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hs3_gt : (173 : ℝ) / 100 < Real.sqrt 3 := by
      have : ((173 : ℝ) / 100) ^ 2 < 3 := by norm_num
      nlinarith
    have hpi_lt : Real.pi < 3.15 := lt_trans Real.pi_lt_d4 (by norm_num)
    have hn_ge : (10 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn10
    have hrad : (3 : ℝ) ^ 2 < 2 * Real.sqrt 3 / Real.pi * (n : ℝ) := by
      have hfrac : (1 : ℝ) < 2 * Real.sqrt 3 / Real.pi := by
        rw [one_lt_div Real.pi_pos]; linarith
      nlinarith
    have hD0_gt3 : (3 : ℝ) < Real.sqrt (2 * Real.sqrt 3 / Real.pi * (n : ℝ)) := by
      have h := Real.sqrt_lt_sqrt (by norm_num) hrad
      rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)] at h
    have h2s3_lt : 2 / Real.sqrt 3 < 2 / ((173 : ℝ) / 100) :=
      div_lt_div_of_pos_left (by norm_num) (by norm_num) hs3_gt
    linarith
  by_cases hbetter : ∃ B : Finset ℝ², B.card = n ∧
      (∀ p ∈ B, ∀ q ∈ B, p ≠ q → 1 ≤ dist p q) ∧ diam (B : Set ℝ²) < diam (A : Set ℝ²)
  · exact hbetter
  · have hmin : ∀ B : Finset ℝ², B.card = A.card →
        (∀ p ∈ B, ∀ q ∈ B, p ≠ q → 1 ≤ dist p q) → diam (A : Set ℝ²) ≤ diam (B : Set ℝ²) := by
      intro B hBc hBsep
      by_contra! hlt
      exact hbetter ⟨B, hBc.trans hcard, hBsep, hlt⟩
    have hdiam_deg3 : ∀ p ∈ A, (∃ q ∈ A, dist p q = diam (A : Set ℝ²)) →
        (A.filter (fun u => dist p u = 1)).card ≤ 3 :=
      fun p hp hd => diam_vertex_unit_degree_le_three A hsep htri hD_gt1 p hp hd
    have hlocked2 := exists_second_order_locked_diam_pair A hsep hD_gt1 hmin
    have hdiam_count : ((A.filter (fun p => ∃ q ∈ A, dist p q = diam (A : Set ℝ²))).card : ℝ) ≤
        (Real.pi / Real.sqrt 3 * Real.sqrt (2 * Real.sqrt 3 / Real.pi * (n : ℝ)) +
          Real.pi / 3) / (Real.pi / 18 - Real.sqrt 3 / 12) := by
      let diamSet : Finset ℝ² := A.filter (fun p => ∃ q ∈ A, dist p q = diam (A : Set ℝ²))
      let highSet : Finset ℝ² :=
        A.filter (fun p => 6 ≤ ((A.erase p).filter (fun q => dist p q < 2 / Real.sqrt 3)).card)
      have hdisj : Disjoint diamSet highSet := by
        rw [Finset.disjoint_left]
        intro p hpD hpH
        obtain ⟨hpA, hd⟩ := Finset.mem_filter.mp hpD
        have hle4 := h1 A hsep hD_gt1 p hpA hd
        have hge6 := (Finset.mem_filter.mp hpH).2
        omega
      have hsub : diamSet ∪ highSet ⊆ A :=
        Finset.union_subset (Finset.filter_subset _ A) (Finset.filter_subset _ A)
      have hcard_le : diamSet.card + highSet.card ≤ n := by
        rw [← Finset.card_union_of_disjoint hdisj, ← hcard]
        exact Finset.card_le_card hsub
      have hcard_real : (diamSet.card : ℝ) + (highSet.card : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast hcard_le
      change (diamSet.card : ℝ) ≤ _
      linarith [hhigh_lb]
    exact hn_h2 A hcard hsep hex1 hd_lb hd_ub hhigh_lb hdiam_count hstretch hdiam_deg3
      hfarkas_core hlocked2 htri hquad_lo hquad_hi

end OMA.R_Erdos99_erdos_99_R3_H3_R1_H2_R2
