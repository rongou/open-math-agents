import OMAStatements.S_itp_gaussian_interference_channel

-- Credit: @Ethant35
/-!
# A scalar converse for the two-user Gaussian interference channel

A single phase gives a vector in nine dimensions. Its first two entries are
negative powers and the remaining seven are the compact Han–Kobayashi bounds.
All coordinates use the same time-sharing weights, so the feasible vectors
form the downward closure of a convex hull.

H1 asks for coding only under strict slack in all nine inequalities.
H2 asks to transfer each linear upper bound on individual phases to
operational codes. It involves neither mixtures nor an auxiliary alphabet.
The nonnegative functional prices the power costs and the rate constraints
simultaneously. No closure of a phase image, bounded phase power, or
attainment of a supporting value is assumed. The theorem support_iff
proves this scalar criterion is exact at each nonnegative rate pair.
-/

namespace OMA.R_itp_gaussian_interference_channel_R2

open OMA.S_itp_gaussian_interference_channel Filter Topology

/-- Strict coding with spare power and spare rate in every decoding inequality. -/
def H1 : Prop :=
  ∀ a b P Q : ℝ, 0 ≤ a → 0 ≤ b → 0 < P → 0 < Q →
  let V := fun c p d q : ℝ =>
    let A := fun x : ℝ => (1 / 2 : ℝ) * log2 (1 + x / (1 + a ^ 2 * q))
    let B := fun x : ℝ => (1 / 2 : ℝ) * log2 (1 + x / (1 + b ^ 2 * p))
    ![-(c+p), -(d+q), A (c+p), B (d+q),
      A (c+p+a^2*d) + B q, A p + B (d+q+b^2*c),
      A (p+a^2*d) + B (q+b^2*c),
      A (c+p+a^2*d) + A p + B (q+b^2*c),
      B (d+q+b^2*c) + B q + A (p+a^2*d)]
  let S := {v : Fin 9 → ℝ | ∃ c p d q : ℝ,
    0 ≤ c ∧ 0 ≤ p ∧ 0 ≤ d ∧ 0 ≤ q ∧ V c p d q = v}
  ∀ r s : ℝ, 0 ≤ r → 0 ≤ s →
    (∃ y ∈ convexHull ℝ S, ∀ i, (![-P, -Q, r, s, r+s, r+s, r+s, 2*r+s, r+2*s] : Fin 9 → ℝ) i < y i) →
    (r,s) ∈ closure {p : ℝ × ℝ | InGaussianICAchievable a b P Q p.1 p.2}

/-- Any scalar upper bound valid at every single nonnegative power allocation
also bounds every achievable pair after charging its two power budgets. -/
def H2 : Prop :=
  ∀ a b P Q : ℝ, 0 ≤ a → 0 ≤ b → 0 < P → 0 < Q →
  let V := fun c p d q : ℝ =>
    let A := fun x : ℝ => (1 / 2 : ℝ) * log2 (1 + x / (1 + a ^ 2 * q))
    let B := fun x : ℝ => (1 / 2 : ℝ) * log2 (1 + x / (1 + b ^ 2 * p))
    ![-(c+p), -(d+q), A (c+p), B (d+q),
      A (c+p+a^2*d) + B q, A p + B (d+q+b^2*c),
      A (p+a^2*d) + B (q+b^2*c),
      A (c+p+a^2*d) + A p + B (q+b^2*c),
      B (d+q+b^2*c) + B q + A (p+a^2*d)]
  ∀ (L : (Fin 9 → ℝ) →L[ℝ] ℝ), Monotone L → ∀ u : ℝ,
    (∀ c p d q : ℝ, 0 ≤ c → 0 ≤ p → 0 ≤ d → 0 ≤ q → L (V c p d q) ≤ u) →
    ∀ r s : ℝ, InGaussianICAchievable a b P Q r s →
      L ![-P, -Q, r, s, r+s, r+s, r+s, 2*r+s, r+2*s] ≤ u

/-- An upper separator of a downward hull must be monotone. -/
lemma support_closure (S : Set (Fin 9 → ℝ)) (hs : S.Nonempty)
    (x : Fin 9 → ℝ)
    (h : ∀ L : (Fin 9 → ℝ) →L[ℝ] ℝ, Monotone L → ∀ u : ℝ,
      (∀ z ∈ S, L z ≤ u) → L x ≤ u) :
    x ∈ closure {z | ∃ y ∈ convexHull ℝ S, z ≤ y} := by
  let D := {z | ∃ y ∈ convexHull ℝ S, z ≤ y}
  have hconv : Convex ℝ D := by
    rintro z ⟨u, hu, hzu⟩ w ⟨v, hv, hwv⟩ a b ha hb hab
    exact ⟨a • u + b • v, convex_convexHull ℝ S hu hv ha hb hab,
      fun i => add_le_add (mul_le_mul_of_nonneg_left (hzu i) ha)
        (mul_le_mul_of_nonneg_left (hwv i) hb)⟩
  by_contra hx
  obtain ⟨L, u, hsep, hlt⟩ := geometric_hahn_banach_closed_point hconv.closure isClosed_closure hx
  obtain ⟨v, hv⟩ := hs
  have hv' := subset_convexHull ℝ S hv
  have huv := hsep v (subset_closure ⟨v, hv', le_rfl⟩)
  have hmono : Monotone L := by
    intro z w hzw
    by_contra! hbad
    let t := (u - L v) / (L z - L w)
    have hpos : 0 < t := div_pos (sub_pos.mpr huv) (sub_pos.mpr hbad)
    have hmem : v + t • (z - w) ∈ D := by
      refine ⟨v, hv', fun i => ?_⟩
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
      exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hpos.le (sub_nonpos.mpr (hzw i)))
    have hk := hsep _ (subset_closure hmem)
    rw [map_add, map_smul, map_sub, smul_eq_mul, div_mul_cancel₀ _ (sub_ne_zero.mpr hbad.ne')] at hk
    linarith
  exact hlt.not_ge (h L hmono u (fun z hz =>
    (hsep z (subset_closure ⟨z, subset_convexHull ℝ S hz, le_rfl⟩)).le))

/-- Mix a strict base point with a point which is only in the closure of
the downward hull. The open neighborhood is in the full nine-dimensional space. -/
private lemma mix_strict (S : Set (Fin 9 → ℝ)) (x z : Fin 9 → ℝ)
    (hx : x ∈ closure {v | ∃ y ∈ convexHull ℝ S, v ≤ y})
    (hz : ∃ w ∈ S, ∀ i, z i < w i)
    (t : ℝ) (ht : 0 < t) (ht1 : t < 1) :
    ∃ y ∈ convexHull ℝ S, ∀ i, (t • z + (1-t) • x) i < y i := by
  obtain ⟨w, hw, hzw⟩ := hz
  let U := ⋂ i : Fin 9, {v : Fin 9 → ℝ | t * z i + (1-t) * x i < t * w i + (1-t) * v i}
  have ho : IsOpen U := isOpen_iInter_of_finite fun i => isOpen_lt continuous_const
    (continuous_const.add (continuous_const.mul (continuous_apply i)))
  have hxu : x ∈ U := Set.mem_iInter.mpr fun i =>
    add_lt_add_left (mul_lt_mul_of_pos_left (hzw i) ht) _
  obtain ⟨v, hvo, y, hy, hvy⟩ := mem_closure_iff.mp hx U ho hxu
  have hnn := (sub_pos.mpr ht1).le
  refine ⟨t • w + (1-t) • y,
    convex_convexHull ℝ S (subset_convexHull ℝ S hw) hy ht.le hnn (by ring), ?_⟩
  intro i
  exact lt_of_lt_of_le (Set.mem_iInter.mp hvo i)
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hvy i) hnn))

private lemma scale_rates (P Q : ℝ) (S : Set (Fin 9 → ℝ)) (T : Set (ℝ × ℝ)) :
  let X := fun r s : ℝ => (![-P, -Q, r, s, r+s, r+s, r+s, 2*r+s, r+2*s] : Fin 9 → ℝ)
  (∃ w ∈ S, ∀ i, X 0 0 i < w i) →
  (∀ r s : ℝ, 0 ≤ r → 0 ≤ s → (∃ y ∈ convexHull ℝ S, ∀ i, X r s i < y i) → (r,s) ∈ T) →
  ∀ r s : ℝ, 0 ≤ r → 0 ≤ s →
    X r s ∈ closure {v | ∃ y ∈ convexHull ℝ S, v ≤ y} → (r,s) ∈ closure T := by
  intro X hz ht r s hr hs hmem
  have hlim : Tendsto (fun t : ℝ => ((1-t)*r, (1-t)*s)) (𝓝[>] 0) (𝓝 (r,s)) := by
    have hc : Continuous (fun t : ℝ => ((1-t)*r, (1-t)*s)) := by fun_prop
    simpa using hc.continuousWithinAt (x := 0) (s := Set.Ioi 0) |>.tendsto
  apply mem_closure_of_tendsto hlim
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1)] with t h
  have hnn := (sub_pos.mpr h.2).le
  apply ht _ _ (mul_nonneg hnn hr) (mul_nonneg hnn hs)
  have he : X ((1-t)*r) ((1-t)*s) = t • X 0 0 + (1-t) • X r s := by
    ext i
    fin_cases i <;> simp [X] <;> ring
  rw [he]
  exact mix_strict S (X r s) (X 0 0) hmem hz t h.1 h.2

/-- Half of each budget devoted entirely to private messages gives a strict
witness at the origin, even when a cross gain vanishes. -/
private lemma base_phase (a b P Q : ℝ) (hp : 0 < P) (hq : 0 < Q) :
  let V := fun c p d q : ℝ =>
    let A := fun x : ℝ => (1 / 2 : ℝ) * log2 (1 + x / (1 + a ^ 2 * q))
    let B := fun x : ℝ => (1 / 2 : ℝ) * log2 (1 + x / (1 + b ^ 2 * p))
    ![-(c+p), -(d+q), A (c+p), B (d+q),
      A (c+p+a^2*d) + B q, A p + B (d+q+b^2*c),
      A (p+a^2*d) + B (q+b^2*c),
      A (c+p+a^2*d) + A p + B (q+b^2*c),
      B (d+q+b^2*c) + B q + A (p+a^2*d)]
  let S := {v : Fin 9 → ℝ | ∃ c p d q : ℝ,
    0 ≤ c ∧ 0 ≤ p ∧ 0 ≤ d ∧ 0 ≤ q ∧ V c p d q = v}
  let X := fun r s : ℝ => (![-P, -Q, r, s, r+s, r+s, r+s, 2*r+s, r+2*s] : Fin 9 → ℝ)
  ∃ w ∈ S, ∀ i, X 0 0 i < w i := by
  intro V S X
  have hcap (x y g : ℝ) (hx : 0 < x) (hy : 0 < y) :
      0 < (1 / 2 : ℝ) * log2 (1 + x / 2 / (1 + g ^ 2 * (y / 2))) := by
    unfold log2
    have hlog := Real.log_pos (show 1 < 1 + x / 2 / (1 + g ^ 2 * (y / 2)) from
      lt_add_of_pos_right _ (by positivity))
    exact mul_pos (by norm_num) (div_pos hlog (Real.log_pos (by norm_num)))
  have hA := hcap P Q a hp hq
  have hB := hcap Q P b hq hp
  refine ⟨V 0 (P/2) 0 (Q/2), ⟨0, P/2, 0, Q/2, le_rfl, by positivity, le_rfl, by positivity, rfl⟩, ?_⟩
  intro i
  fin_cases i <;> simp [X, V] <;> linarith

set_option maxHeartbeats 800000 in
/-- A coded mixture is a common convex combination in all nine coordinates. -/
private lemma hk_to_hull (a b P Q r s : ℝ) (hh : InGaussianHKRegion a b P Q r s) :
  let V := fun c p d q : ℝ =>
    let A := fun x : ℝ => (1 / 2 : ℝ) * log2 (1 + x / (1 + a ^ 2 * q))
    let B := fun x : ℝ => (1 / 2 : ℝ) * log2 (1 + x / (1 + b ^ 2 * p))
    ![-(c+p), -(d+q), A (c+p), B (d+q),
      A (c+p+a^2*d) + B q, A p + B (d+q+b^2*c),
      A (p+a^2*d) + B (q+b^2*c),
      A (c+p+a^2*d) + A p + B (q+b^2*c),
      B (d+q+b^2*c) + B q + A (p+a^2*d)]
  let S := {v : Fin 9 → ℝ | ∃ c p d q : ℝ,
    0 ≤ c ∧ 0 ≤ p ∧ 0 ≤ d ∧ 0 ≤ q ∧ V c p d q = v}
  let X := fun r s : ℝ => (![-P, -Q, r, s, r+s, r+s, r+s, 2*r+s, r+2*s] : Fin 9 → ℝ)
  ∃ y ∈ convexHull ℝ S, X r s ≤ y := by
  intro V S X
  obtain ⟨_, _, m, w, c, p, d, q, hw, he, hn, hP, hQ, h⟩ := hh
  let v := fun i => V (c i) (p i) (d i) (q i)
  have hv (i : Fin m) : v i ∈ S :=
    ⟨c i, p i, d i, q i, (hn i).1, (hn i).2.1, (hn i).2.2.1, (hn i).2.2.2, rfl⟩
  refine ⟨∑ i, w i • v i, (convex_convexHull ℝ S).sum_mem (fun i _ => hw i) he
    (fun i _ => subset_convexHull ℝ S (hv i)), ?_⟩
  dsimp only at h
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := h
  intro j
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul]
  fin_cases j
  · change -P ≤ ∑ i, w i * -(c i + p i)
    simpa only [mul_neg, Finset.sum_neg_distrib, neg_le_neg_iff] using hP
  · change -Q ≤ ∑ i, w i * -(d i + q i)
    simpa only [mul_neg, Finset.sum_neg_distrib, neg_le_neg_iff] using hQ
  · exact h₁
  · exact h₂
  · exact h₃
  · exact h₄
  · exact h₅
  · exact h₆
  · exact h₇

set_option maxHeartbeats 1000000 in
/-- Recover one finite phase law without requiring an optimizer for the
single-phase support problem. -/
private lemma hk_of_hull (a b P Q r s : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s) :
  let V := fun c p d q : ℝ =>
    let A := fun x : ℝ => (1 / 2 : ℝ) * log2 (1 + x / (1 + a ^ 2 * q))
    let B := fun x : ℝ => (1 / 2 : ℝ) * log2 (1 + x / (1 + b ^ 2 * p))
    ![-(c+p), -(d+q), A (c+p), B (d+q),
      A (c+p+a^2*d) + B q, A p + B (d+q+b^2*c),
      A (p+a^2*d) + B (q+b^2*c),
      A (c+p+a^2*d) + A p + B (q+b^2*c),
      B (d+q+b^2*c) + B q + A (p+a^2*d)]
  let S := {v : Fin 9 → ℝ | ∃ c p d q : ℝ,
    0 ≤ c ∧ 0 ≤ p ∧ 0 ≤ d ∧ 0 ≤ q ∧ V c p d q = v}
  let X := fun r s : ℝ => (![-P, -Q, r, s, r+s, r+s, r+s, 2*r+s, r+2*s] : Fin 9 → ℝ)
  (∃ y ∈ convexHull ℝ S, X r s ≤ y) → InGaussianHKRegion a b P Q r s := by
  intro V S X h
  obtain ⟨y, hy, hxy⟩ := h
  obtain ⟨ι, inst, z, w, hz, _, hw, hsum, havg⟩ :=
    eq_pos_convex_span_of_mem_convexHull hy
  choose c p d q hn using fun i => hz (Set.mem_range_self i)
  let e := (Fintype.equivFin ι).symm
  have hc (i : ι) : V (c i) (p i) (d i) (q i) = z i := (hn i).2.2.2.2
  have hcoord (j : Fin 9) :
      X r s j ≤ ∑ i, w (e i) * V (c (e i)) (p (e i)) (d (e i)) (q (e i)) j := by
    simp_rw [hc]
    rw [e.sum_comp (fun i => w i * z i j)]
    rw [← havg] at hxy
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hxy j
  refine ⟨hr, hs, Fintype.card ι, fun i => w (e i), fun i => c (e i), fun i => p (e i),
    fun i => d (e i), fun i => q (e i), fun i => (hw _).le, (e.sum_comp w).trans hsum,
    fun i => ⟨(hn _).1, (hn _).2.1, (hn _).2.2.1, (hn _).2.2.2.1⟩, ?_, ?_,
    hcoord 2, hcoord 3, hcoord 4, hcoord 5, hcoord 6, hcoord 7, hcoord 8⟩
  · have hP := hcoord 0
    change -P ≤ ∑ i, w (e i) * -(c (e i) + p (e i)) at hP
    simpa only [mul_neg, Finset.sum_neg_distrib, neg_le_neg_iff] using hP
  · have hQ := hcoord 1
    change -Q ≤ ∑ i, w (e i) * -(d (e i) + q (e i)) at hQ
    simpa only [mul_neg, Finset.sum_neg_distrib, neg_le_neg_iff] using hQ

set_option maxHeartbeats 1200000 in
/-- Exact dual test for the closed HK region. In particular the single-phase
converse does not impose any stronger outer bound than the full conjecture. -/
theorem support_iff (a b P Q r s : ℝ) (hp : 0 < P) (hq : 0 < Q)
    (hr : 0 ≤ r) (hs : 0 ≤ s) :
  let V := fun c p d q : ℝ =>
    let A := fun x : ℝ => (1 / 2 : ℝ) * log2 (1 + x / (1 + a ^ 2 * q))
    let B := fun x : ℝ => (1 / 2 : ℝ) * log2 (1 + x / (1 + b ^ 2 * p))
    ![-(c+p), -(d+q), A (c+p), B (d+q),
      A (c+p+a^2*d) + B q, A p + B (d+q+b^2*c),
      A (p+a^2*d) + B (q+b^2*c),
      A (c+p+a^2*d) + A p + B (q+b^2*c),
      B (d+q+b^2*c) + B q + A (p+a^2*d)]
  let X := fun r s : ℝ => (![-P, -Q, r, s, r+s, r+s, r+s, 2*r+s, r+2*s] : Fin 9 → ℝ)
  (∀ L : (Fin 9 → ℝ) →L[ℝ] ℝ, Monotone L → ∀ u : ℝ,
    (∀ c p d q : ℝ, 0 ≤ c → 0 ≤ p → 0 ≤ d → 0 ≤ q → L (V c p d q) ≤ u) →
    L (X r s) ≤ u) ↔
    (r,s) ∈ closure {p : ℝ × ℝ | InGaussianHKRegion a b P Q p.1 p.2} := by
  intro V X
  let S := {v : Fin 9 → ℝ | ∃ c p d q : ℝ,
    0 ≤ c ∧ 0 ≤ p ∧ 0 ≤ d ∧ 0 ≤ q ∧ V c p d q = v}
  constructor
  · intro h
    have hbase : ∃ w ∈ S, ∀ i, X 0 0 i < w i := base_phase a b P Q hp hq
    have hne : S.Nonempty := ⟨hbase.choose, hbase.choose_spec.1⟩
    refine scale_rates P Q S {p | InGaussianHKRegion a b P Q p.1 p.2}
      hbase ?_ r s hr hs ?_
    · rintro u v hu hv ⟨y, hy, hlt⟩
      exact hk_of_hull a b P Q u v hu hv ⟨y,hy,fun i => (hlt i).le⟩
    · apply support_closure S hne (X r s)
      intro L hL u hu
      exact h L hL u (fun c p d q hc hx hd hy => hu (V c p d q) ⟨c,p,d,q,hc,hx,hd,hy,rfl⟩)
  · intro h L hL u hu
    have hc : Continuous (fun p : ℝ × ℝ => L (X p.1 p.2)) := by
      have hcX : Continuous (fun p : ℝ × ℝ => X p.1 p.2) := by
        apply continuous_pi
        intro i
        fin_cases i <;> simp [X] <;> fun_prop
      exact L.continuous.comp hcX
    have hbnd : convexHull ℝ S ⊆ {v | L v ≤ u} := by
      apply convexHull_min
      · rintro _ ⟨c,p,d,q,hc',hx,hd,hy,rfl⟩
        exact hu c p d q hc' hx hd hy
      · intro v hv w hw t z ht hz htz
        change L v ≤ u at hv
        change L w ≤ u at hw
        change L (t • v + z • w) ≤ u
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        calc
          _ ≤ t * u + z * u := add_le_add (mul_le_mul_of_nonneg_left hv ht)
            (mul_le_mul_of_nonneg_left hw hz)
          _ = u := by rw [← add_mul, htz, one_mul]
    have hsub : {p : ℝ × ℝ | InGaussianHKRegion a b P Q p.1 p.2} ⊆
        {p : ℝ × ℝ | L (X p.1 p.2) ≤ u} := by
      rintro ⟨r',s'⟩ hh
      obtain ⟨y, hy, hxy⟩ := hk_to_hull a b P Q r' s' hh
      exact (hL hxy).trans (hbnd hy)
    exact closure_minimal hsub (isClosed_le hc continuous_const) h

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → type_of% @OMA.S_itp_gaussian_interference_channel.main := by
  intro coding converse a b P Q ha hb hp hq
  let V := fun c p d q : ℝ =>
    let A := fun x : ℝ => (1 / 2 : ℝ) * log2 (1 + x / (1 + a ^ 2 * q))
    let B := fun x : ℝ => (1 / 2 : ℝ) * log2 (1 + x / (1 + b ^ 2 * p))
    ![-(c+p), -(d+q), A (c+p), B (d+q),
      A (c+p+a^2*d) + B q, A p + B (d+q+b^2*c),
      A (p+a^2*d) + B (q+b^2*c),
      A (c+p+a^2*d) + A p + B (q+b^2*c),
      B (d+q+b^2*c) + B q + A (p+a^2*d)]
  let S := {v : Fin 9 → ℝ | ∃ c p d q : ℝ,
    0 ≤ c ∧ 0 ≤ p ∧ 0 ≤ d ∧ 0 ≤ q ∧ V c p d q = v}
  apply Set.Subset.antisymm
  · apply closure_minimal _ isClosed_closure
    rintro ⟨r,s⟩ h
    change InGaussianICAchievable a b P Q r s at h
    exact (support_iff a b P Q r s hp hq h.1 h.2.1).mp
      (fun L hL u hu => converse a b P Q ha hb hp hq L hL u hu r s h)
  · apply closure_minimal _ isClosed_closure
    rintro ⟨r,s⟩ h
    change InGaussianHKRegion a b P Q r s at h
    have hmem := scale_rates P Q S
      (closure {p : ℝ × ℝ | InGaussianICAchievable a b P Q p.1 p.2})
      (base_phase a b P Q hp hq) (coding a b P Q ha hb hp hq) r s h.1 h.2.1
      (subset_closure (hk_to_hull a b P Q r s h))
    rwa [closure_closure] at hmem

end OMA.R_itp_gaussian_interference_channel_R2
