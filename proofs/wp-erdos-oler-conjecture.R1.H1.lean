import OMAReductions.R_wp_erdos_oler_conjecture_R1

/-!
# Proof of Oler's Theorem (1961) (`wp-erdos-oler-conjecture.R1.H1`)

For every integer `k ≥ 2`, the optimal side length of an equilateral triangle packing
`T_k = k * (k + 1) / 2` unit circles is `2 * (k - 1) + 2 * √3`.
-/

namespace OlerProof

open OMA.S_wp_erdos_oler_conjecture
open scoped BigOperators Interval

abbrev P2 := EuclideanSpace ℝ (Fin 2)

@[simp] lemma vec2_zero (x y : ℝ) : (!₂[x, y] : P2).ofLp 0 = x := rfl
@[simp] lemma vec2_one (x y : ℝ) : (!₂[x, y] : P2).ofLp 1 = y := rfl

lemma p2_ext {u v : P2} (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  ext i
  fin_cases i <;> assumption

lemma norm_sq_eq (u : P2) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

lemma dist_sq_eq (u v : P2) : dist u v ^ 2 = (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 := by
  rw [dist_eq_norm, norm_sq_eq]
  rfl

def eqTriHalf (a : ℝ) : Set P2 :=
  {z | 0 ≤ z 1 ∧ 0 ≤ Real.sqrt 3 * z 0 - z 1 ∧ 0 ≤ Real.sqrt 3 * (a - z 0) - z 1}

lemma convex_eqTriHalf (a : ℝ) : Convex ℝ (eqTriHalf a) := by
  intro x hx y hy u v hu hv huv
  rcases hx with ⟨hx1, hx2, hx3⟩
  rcases hy with ⟨hy1, hy2, hy3⟩
  refine ⟨?_, ?_, ?_⟩
  · change 0 ≤ u * x 1 + v * y 1
    nlinarith
  · change 0 ≤ Real.sqrt 3 * (u * x 0 + v * y 0) - (u * x 1 + v * y 1)
    have : Real.sqrt 3 * (u * x 0 + v * y 0) - (u * x 1 + v * y 1) =
        u * (Real.sqrt 3 * x 0 - x 1) + v * (Real.sqrt 3 * y 0 - y 1) := by ring
    nlinarith
  · change 0 ≤ Real.sqrt 3 * (a - (u * x 0 + v * y 0)) - (u * x 1 + v * y 1)
    have : Real.sqrt 3 * (a - (u * x 0 + v * y 0)) - (u * x 1 + v * y 1) =
        u * (Real.sqrt 3 * (a - x 0) - x 1) + v * (Real.sqrt 3 * (a - y 0) - y 1) := by
      calc Real.sqrt 3 * (a - (u * x 0 + v * y 0)) - (u * x 1 + v * y 1)
        _ = Real.sqrt 3 * ((u + v) * a - (u * x 0 + v * y 0)) - (u * x 1 + v * y 1) := by rw [huv, one_mul]
        _ = u * (Real.sqrt 3 * (a - x 0) - x 1) + v * (Real.sqrt 3 * (a - y 0) - y 1) := by ring
    nlinarith

lemma eqTriangle_subset_half {a : ℝ} (ha : 0 ≤ a) : eqTriangle a ⊆ eqTriHalf a := by
  have hs3 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  apply convexHull_min _ (convex_eqTriHalf a)
  intro z hz
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with rfl | rfl | rfl
  · refine ⟨by simp, by simp, ?_⟩
    change 0 ≤ Real.sqrt 3 * (a - 0) - 0
    nlinarith
  · refine ⟨by simp, ?_, by simp⟩
    change 0 ≤ Real.sqrt 3 * a - 0
    nlinarith
  · refine ⟨?_, ?_, ?_⟩
    · change 0 ≤ a * Real.sqrt 3 / 2; positivity
    · change 0 ≤ Real.sqrt 3 * (a / 2) - a * Real.sqrt 3 / 2; linarith
    · change 0 ≤ Real.sqrt 3 * (a - a / 2) - a * Real.sqrt 3 / 2; linarith

lemma half_subset_eqTriangle {a : ℝ} (ha : 0 ≤ a) : eqTriHalf a ⊆ eqTriangle a := by
  intro z ⟨hz1, hz2, hz3⟩
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hy0 : z 1 = 0 := by nlinarith
    have hx0 : z 0 = 0 := by nlinarith
    have hz_eq : z = !₂[0, 0] := p2_ext hx0 hy0
    rw [hz_eq]
    exact subset_convexHull ℝ _ (by simp)
  · set d := a * Real.sqrt 3
    have hd : 0 < d := mul_pos ha_pos hs3_pos
    set w0 := (Real.sqrt 3 * (a - z 0) - z 1) / d
    set w1 := (Real.sqrt 3 * z 0 - z 1) / d
    set w2 := 2 * z 1 / d
    have hw0 : 0 ≤ w0 := div_nonneg hz3 hd.le
    have hw1 : 0 ≤ w1 := div_nonneg hz2 hd.le
    have hw2 : 0 ≤ w2 := div_nonneg (by linarith) hd.le
    have hw_sum : w0 + w1 + w2 = 1 := by
      have hd_ne : d ≠ 0 := hd.ne'
      dsimp [w0, w1, w2, d]
      field_simp
      ring
    have hz_comb : w0 • (!₂[0, 0] : P2) + w1 • (!₂[a, 0] : P2) + w2 • (!₂[a / 2, a * Real.sqrt 3 / 2] : P2) = z := by
      have hd_ne : d ≠ 0 := hd.ne'
      have hs3_ne : Real.sqrt 3 ≠ 0 := hs3_pos.ne'
      apply p2_ext
      · change w0 * 0 + w1 * a + w2 * (a / 2) = z 0
        dsimp [w0, w1, w2, d]
        field_simp
        ring
      · change w0 * 0 + w1 * 0 + w2 * (a * Real.sqrt 3 / 2) = z 1
        dsimp [w0, w1, w2, d]
        field_simp
        ring
    rw [← hz_comb]
    have hv0 : (!₂[0, 0] : P2) ∈ eqTriangle a := subset_convexHull ℝ _ (by simp)
    have hv1 : (!₂[a, 0] : P2) ∈ eqTriangle a := subset_convexHull ℝ _ (by simp)
    have hv2 : (!₂[a / 2, a * Real.sqrt 3 / 2] : P2) ∈ eqTriangle a := subset_convexHull ℝ _ (by simp)
    have hconv : Convex ℝ (eqTriangle a) := convex_convexHull ℝ _
    rcases eq_or_lt_of_le (add_nonneg hw0 hw1) with hw01_zero | hw01_pos
    · have hw0_z : w0 = 0 := by linarith
      have hw1_z : w1 = 0 := by linarith
      have hw2_1 : w2 = 1 := by linarith
      simp [hw0_z, hw1_z, hw2_1, hv2]
    · have h01_mem : (w0 / (w0 + w1)) • (!₂[0, 0] : P2) + (w1 / (w0 + w1)) • (!₂[a, 0] : P2) ∈ eqTriangle a := by
        apply hconv hv0 hv1 (div_nonneg hw0 hw01_pos.le) (div_nonneg hw1 hw01_pos.le)
        field_simp [hw01_pos.ne']
      have h_all : (w0 + w1) • ((w0 / (w0 + w1)) • (!₂[0, 0] : P2) + (w1 / (w0 + w1)) • (!₂[a, 0] : P2)) +
          w2 • (!₂[a / 2, a * Real.sqrt 3 / 2] : P2) ∈ eqTriangle a :=
        hconv h01_mem hv2 hw01_pos.le hw2 hw_sum
      have h_eq : (w0 + w1) • ((w0 / (w0 + w1)) • (!₂[0, 0] : P2) + (w1 / (w0 + w1)) • (!₂[a, 0] : P2)) =
          w0 • (!₂[0, 0] : P2) + w1 • (!₂[a, 0] : P2) := by
        rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hw01_pos.ne', mul_div_cancel₀ _ hw01_pos.ne']
      rwa [h_eq] at h_all

lemma mem_eqTriangle_iff {a : ℝ} (ha : 0 ≤ a) (z : P2) :
    z ∈ eqTriangle a ↔ z ∈ eqTriHalf a :=
  ⟨fun h => eqTriangle_subset_half ha h, fun h => half_subset_eqTriangle ha h⟩

/-! ### Part 1: Upper Bound (`Packs (k*(k+1)/2) (2*(k-1) + 2*√3)`) -/

def triGridFinset (k : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range k ×ˢ Finset.range k).filter (fun pq => pq.1 + pq.2 ≤ k - 1)

lemma sum_sub_range : ∀ k : ℕ, 2 * (∑ p ∈ Finset.range k, (k - p)) = k * (k + 1) := by
  intro k
  induction k with
  | zero => simp
  | succ n ih =>
    have h_step : ∑ x ∈ Finset.range (n + 1), (n + 1 - x) = (n + 1) + ∑ x ∈ Finset.range n, (n - x) := by
      rw [Finset.sum_range_succ']
      simp only [Nat.sub_zero]
      have h_congr : ∑ k_1 ∈ Finset.range n, (n + 1 - (k_1 + 1)) = ∑ x ∈ Finset.range n, (n - x) :=
        Finset.sum_congr rfl (fun x _ => by omega)
      omega
    rw [h_step]
    linarith

lemma card_triGridFinset (k : ℕ) (hk : 1 ≤ k) : (triGridFinset k).card = k * (k + 1) / 2 := by
  have h_eq : triGridFinset k = (Finset.range k).biUnion (fun p => (Finset.range (k - p)).image (fun q => (p, q))) := by
    ext ⟨p, q⟩
    simp only [triGridFinset, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
      Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro ⟨⟨hp, _⟩, hpq⟩
      exact ⟨p, hp, q, by omega, rfl⟩
    · rintro ⟨p', hp', q', hq', hpair⟩
      injection hpair with hp_eq hq_eq
      subst hp_eq hq_eq
      exact ⟨⟨hp', by omega⟩, by omega⟩
  rw [h_eq, Finset.card_biUnion]
  · have h_img : ∑ p ∈ Finset.range k, ((Finset.range (k - p)).image (fun q => (p, q))).card =
        ∑ p ∈ Finset.range k, (k - p) := by
      refine Finset.sum_congr rfl (fun p _ => ?_)
      rw [Finset.card_image_of_injective _ (fun q1 q2 h => by injection h), Finset.card_range]
    rw [h_img]
    have h2 := sum_sub_range k
    omega
  · intro p1 _ p2 _ hpne
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_image] at hx1 hx2
    rcases hx1 with ⟨q1, _, rfl⟩
    rcases hx2 with ⟨q2, _, h⟩
    injection h with hp_eq _
    exact hpne hp_eq.symm

lemma packs_upper (k : ℕ) (hk : 2 ≤ k) :
    Packs (k * (k + 1) / 2) (2 * ((k : ℝ) - 1) + 2 * Real.sqrt 3) := by
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hkr : (2 : ℝ) ≤ k := by exact_mod_cast hk
  set a0 := 2 * ((k : ℝ) - 1) + 2 * Real.sqrt 3
  have ha0 : 0 ≤ a0 := by dsimp [a0]; nlinarith
  set e := (triGridFinset k).equivFinOfCardEq (card_triGridFinset k (by omega))
  let c : Fin (k * (k + 1) / 2) → P2 := fun i =>
    let pq := (e.symm i).1
    !₂[Real.sqrt 3 + 2 * (pq.1 : ℝ) + (pq.2 : ℝ), 1 + Real.sqrt 3 * (pq.2 : ℝ)]
  refine ⟨c, ?_, ?_⟩
  · intro i z hz
    rw [mem_eqTriangle_iff ha0]
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    set u : P2 := z - c i
    have hu_sq : u 0 ^ 2 + u 1 ^ 2 ≤ 1 := by
      have h1 : ‖u‖ ^ 2 ≤ 1 ^ 2 := sq_le_sq' (by linarith [norm_nonneg u]) hz
      linarith [norm_sq_eq u]
    have hz_eq : z = c i + u := (add_sub_cancel (c i) z).symm
    have hpq_mem := (e.symm i).2
    simp only [triGridFinset, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hpq_mem
    set p : ℕ := (e.symm i).1.1
    set q : ℕ := (e.symm i).1.2
    have hpq_le : (p : ℝ) + (q : ℝ) ≤ (k : ℝ) - 1 := by
      have h_nat : p + q ≤ k - 1 := hpq_mem.2
      have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := Nat.cast_pred (by omega)
      have h_cast : ((p + q : ℕ) : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast h_nat
      rw [Nat.cast_add, hk1] at h_cast
      exact h_cast
    have hp_nn : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    have hq_nn : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    have hu1 : -1 ≤ u 1 := by nlinarith [sq_nonneg (u 0)]
    have hu2 : -2 ≤ Real.sqrt 3 * u 0 - u 1 := by
      have h_id : (Real.sqrt 3 * u 0 - u 1) ^ 2 + (u 0 + Real.sqrt 3 * u 1) ^ 2 =
          4 * (u 0 ^ 2 + u 1 ^ 2) := by
        calc (Real.sqrt 3 * u 0 - u 1) ^ 2 + (u 0 + Real.sqrt 3 * u 1) ^ 2
          _ = (Real.sqrt 3 ^ 2 + 1) * (u 0 ^ 2 + u 1 ^ 2) := by ring
          _ = 4 * (u 0 ^ 2 + u 1 ^ 2) := by rw [hs3_sq]; ring
      nlinarith [sq_nonneg (u 0 + Real.sqrt 3 * u 1), sq_nonneg (Real.sqrt 3 * u 0 - u 1 + 2)]
    have hu3 : -2 ≤ -Real.sqrt 3 * u 0 - u 1 := by
      have h_id : (Real.sqrt 3 * u 0 + u 1) ^ 2 + (u 0 - Real.sqrt 3 * u 1) ^ 2 =
          4 * (u 0 ^ 2 + u 1 ^ 2) := by
        calc (Real.sqrt 3 * u 0 + u 1) ^ 2 + (u 0 - Real.sqrt 3 * u 1) ^ 2
          _ = (Real.sqrt 3 ^ 2 + 1) * (u 0 ^ 2 + u 1 ^ 2) := by ring
          _ = 4 * (u 0 ^ 2 + u 1 ^ 2) := by rw [hs3_sq]; ring
      nlinarith [sq_nonneg (u 0 - Real.sqrt 3 * u 1), sq_nonneg (Real.sqrt 3 * u 0 + u 1 - 2)]
    have hc0 : (c i) 0 = Real.sqrt 3 + 2 * (p : ℝ) + (q : ℝ) := rfl
    have hc1 : (c i) 1 = 1 + Real.sqrt 3 * (q : ℝ) := rfl
    have hz0 : z 0 = (c i) 0 + u 0 := by rw [hz_eq]; rfl
    have hz1 : z 1 = (c i) 1 + u 1 := by rw [hz_eq]; rfl
    refine ⟨?_, ?_, ?_⟩
    · rw [hz1, hc1]
      nlinarith
    · rw [hz0, hz1, hc0, hc1]
      have h_alg : Real.sqrt 3 * (Real.sqrt 3 + 2 * (p : ℝ) + (q : ℝ) + u 0) -
          (1 + Real.sqrt 3 * (q : ℝ) + u 1) =
          Real.sqrt 3 ^ 2 - 1 + 2 * Real.sqrt 3 * (p : ℝ) + (Real.sqrt 3 * u 0 - u 1) := by ring
      rw [h_alg, hs3_sq]
      nlinarith
    · rw [hz0, hz1, hc0, hc1]
      have h_alg : Real.sqrt 3 * (a0 - (Real.sqrt 3 + 2 * (p : ℝ) + (q : ℝ) + u 0)) -
          (1 + Real.sqrt 3 * (q : ℝ) + u 1) =
          Real.sqrt 3 ^ 2 - 1 + 2 * Real.sqrt 3 * ((k : ℝ) - 1 - (p : ℝ) - (q : ℝ)) +
          (-Real.sqrt 3 * u 0 - u 1) := by
        dsimp [a0]
        ring
      rw [h_alg, hs3_sq]
      nlinarith
  · intro i j hij
    have hpq_ne : (e.symm i).1 ≠ (e.symm j).1 := by
      intro h_eq
      exact hij (e.symm.injective (Subtype.ext h_eq))
    set p1 : ℤ := ((e.symm i).1.1 : ℤ)
    set q1 : ℤ := ((e.symm i).1.2 : ℤ)
    set p2 : ℤ := ((e.symm j).1.1 : ℤ)
    set q2 : ℤ := ((e.symm j).1.2 : ℤ)
    set dp : ℤ := p1 - p2
    set dq : ℤ := q1 - q2
    have h_not_both : ¬ (dp = 0 ∧ dq = 0) := by
      rintro ⟨hdp, hdq⟩
      apply hpq_ne
      ext
      · dsimp [dp, p1, p2] at hdp; omega
      · dsimp [dq, q1, q2] at hdq; omega
    have h_int : 1 ≤ dp ^ 2 + dp * dq + dq ^ 2 := by
      by_cases hdp : dp = 0
      · have hdq : dq ≠ 0 := fun h => h_not_both ⟨hdp, h⟩
        have : 1 ≤ dq ^ 2 := by nlinarith [Int.one_le_abs hdq, sq_abs dq]
        nlinarith
      · have h1 : 1 ≤ dp ^ 2 := by nlinarith [Int.one_le_abs hdp, sq_abs dp]
        by_cases hdq : dq = 0
        · nlinarith
        · by_cases hsum : dp + dq = 0
          · have hdq_eq : dq = -dp := by omega
            rw [hdq_eq]
            nlinarith
          · have h2 : 1 ≤ dq ^ 2 := by nlinarith [Int.one_le_abs hdq, sq_abs dq]
            have h3 : 1 ≤ (dp + dq) ^ 2 := by nlinarith [Int.one_le_abs hsum, sq_abs (dp + dq)]
            nlinarith
    have h_real : (1 : ℝ) ≤ (dp : ℝ) ^ 2 + (dp : ℝ) * (dq : ℝ) + (dq : ℝ) ^ 2 := by
      exact_mod_cast h_int
    have h_dist_sq : 4 ≤ dist (c i) (c j) ^ 2 := by
      rw [dist_sq_eq]
      have h0 : (c i) 0 - (c j) 0 = 2 * (dp : ℝ) + (dq : ℝ) := by
        change (Real.sqrt 3 + 2 * ((e.symm i).1.1 : ℝ) + ((e.symm i).1.2 : ℝ)) -
          (Real.sqrt 3 + 2 * ((e.symm j).1.1 : ℝ) + ((e.symm j).1.2 : ℝ)) = _
        push_cast [dp, dq, p1, p2, q1, q2]
        ring
      have h1 : (c i) 1 - (c j) 1 = Real.sqrt 3 * (dq : ℝ) := by
        change (1 + Real.sqrt 3 * ((e.symm i).1.2 : ℝ)) -
          (1 + Real.sqrt 3 * ((e.symm j).1.2 : ℝ)) = _
        push_cast [dq, q1, q2]
        ring
      rw [h0, h1]
      have h_id : (2 * (dp : ℝ) + (dq : ℝ)) ^ 2 + (Real.sqrt 3 * (dq : ℝ)) ^ 2 =
          4 * ((dp : ℝ) ^ 2 + (dp : ℝ) * (dq : ℝ) + (dq : ℝ) ^ 2) := by
        calc (2 * (dp : ℝ) + (dq : ℝ)) ^ 2 + (Real.sqrt 3 * (dq : ℝ)) ^ 2
          _ = 4 * (dp : ℝ) ^ 2 + 4 * (dp : ℝ) * (dq : ℝ) + (1 + Real.sqrt 3 ^ 2) * (dq : ℝ) ^ 2 := by ring
          _ = 4 * ((dp : ℝ) ^ 2 + (dp : ℝ) * (dq : ℝ) + (dq : ℝ) ^ 2) := by rw [hs3_sq]; ring
      linarith
    nlinarith [dist_nonneg (x := c i) (y := c j)]

/-! ### Step 2.1a: Inward Shrink & Rescaling by 1/2 -/

lemma packs_shrink {m : ℕ} (hm : 2 ≤ m) {a : ℝ} (ha : 0 ≤ a) (hp : Packs m a) :
    2 * Real.sqrt 3 < a ∧
      ∃ p : Fin m → P2,
        (∀ i, p i ∈ eqTriangle ((a - 2 * Real.sqrt 3) / 2)) ∧
        (∀ i j, i ≠ j → 1 ≤ dist (p i) (p j)) := by
  rcases hp with ⟨c, hc_mem, hc_sep⟩
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hc_ineq : ∀ i, 1 ≤ (c i) 1 ∧ 2 ≤ Real.sqrt 3 * (c i) 0 - (c i) 1 ∧
      2 ≤ Real.sqrt 3 * (a - (c i) 0) - (c i) 1 := by
    intro i
    have hball := fun u (hu : ‖u‖ ≤ 1) =>
      (mem_eqTriangle_iff ha (c i + u)).mp (hc_mem i (by
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
        exact hu))
    have h1 : 1 ≤ (c i) 1 := by
      have h := (hball !₂[0, -1] (by
        have : ‖(!₂[0, -1] : P2)‖ ^ 2 = 1 := by rw [norm_sq_eq]; simp
        nlinarith [norm_nonneg (!₂[0, -1] : P2)])).1
      change 0 ≤ (c i) 1 + (-1) at h
      linarith
    have h2 : 2 ≤ Real.sqrt 3 * (c i) 0 - (c i) 1 := by
      let u2 : P2 := !₂[-Real.sqrt 3 / 2, 1 / 2]
      have hu2 : ‖u2‖ ≤ 1 := by
        have : ‖u2‖ ^ 2 = 1 := by
          rw [norm_sq_eq]
          change (-Real.sqrt 3 / 2) ^ 2 + (1 / 2 : ℝ) ^ 2 = 1
          nlinarith
        nlinarith [norm_nonneg u2]
      have h := (hball u2 hu2).2.1
      change 0 ≤ Real.sqrt 3 * ((c i) 0 + (-Real.sqrt 3 / 2)) - ((c i) 1 + 1 / 2) at h
      nlinarith
    have h3 : 2 ≤ Real.sqrt 3 * (a - (c i) 0) - (c i) 1 := by
      let u3 : P2 := !₂[Real.sqrt 3 / 2, 1 / 2]
      have hu3 : ‖u3‖ ≤ 1 := by
        have : ‖u3‖ ^ 2 = 1 := by
          rw [norm_sq_eq]
          change (Real.sqrt 3 / 2) ^ 2 + (1 / 2 : ℝ) ^ 2 = 1
          nlinarith
        nlinarith [norm_nonneg u3]
      have h := (hball u3 hu3).2.2
      change 0 ≤ Real.sqrt 3 * (a - ((c i) 0 + Real.sqrt 3 / 2)) - ((c i) 1 + 1 / 2) at h
      nlinarith
    exact ⟨h1, h2, h3⟩
  set i0 : Fin m := ⟨0, by omega⟩
  set i1 : Fin m := ⟨1, by omega⟩
  have ha_ge : 2 * Real.sqrt 3 ≤ a := by
    rcases hc_ineq i0 with ⟨h1, h2, h3⟩
    nlinarith
  set L := (a - 2 * Real.sqrt 3) / 2
  have hL_nn : 0 ≤ L := by dsimp [L]; linarith
  let p : Fin m → P2 := fun i => (1 / 2 : ℝ) • (c i - !₂[Real.sqrt 3, 1])
  have hp_mem : ∀ i, p i ∈ eqTriangle L := by
    intro i
    rw [mem_eqTriangle_iff hL_nn]
    rcases hc_ineq i with ⟨h1, h2, h3⟩
    have hp0 : (p i) 0 = ((c i) 0 - Real.sqrt 3) / 2 := by
      change (1 / 2 : ℝ) * ((c i) 0 - Real.sqrt 3) = _
      ring
    have hp1 : (p i) 1 = ((c i) 1 - 1) / 2 := by
      change (1 / 2 : ℝ) * ((c i) 1 - 1) = _
      ring
    refine ⟨?_, ?_, ?_⟩
    · rw [hp1]; linarith
    · rw [hp0, hp1]; nlinarith
    · rw [hp0, hp1]
      dsimp [L]
      nlinarith
  have hp_sep : ∀ i j, i ≠ j → 1 ≤ dist (p i) (p j) := by
    intro i j hij
    have h_dist : dist (p i) (p j) = (1 / 2 : ℝ) * dist (c i) (c j) := by
      dsimp [p]
      rw [dist_smul₀, Real.norm_of_nonneg (by norm_num), dist_sub_right]
    linarith [hc_sep i j hij]
  have ha_gt : 2 * Real.sqrt 3 < a := by
    rcases lt_or_eq_of_le ha_ge with hlt | heq
    · exact hlt
    · exfalso
      have hL0 : L = 0 := by dsimp [L]; linarith
      have hp0_eq : ∀ i, p i = !₂[0, 0] := by
        intro i
        have hm_i := (mem_eqTriangle_iff hL_nn (p i)).mp (hp_mem i)
        rw [hL0] at hm_i
        rcases hm_i with ⟨hy, hx1, hx2⟩
        apply p2_ext <;> (change _ = (0 : ℝ); nlinarith)
      have hd := hp_sep i0 i1 (by intro h; injection h; omega)
      rw [hp0_eq i0, hp0_eq i1, dist_self] at hd
      linarith
  exact ⟨ha_gt, p, hp_mem, hp_sep⟩

/-! ### Module A: Delaunay Flip Algebra & Universal Triangle Inequality -/

def det2 (u v : P2) : ℝ := u 0 * v 1 - u 1 * v 0
def dot2 (u v : P2) : ℝ := u 0 * v 0 + u 1 * v 1
def normSq2 (u : P2) : ℝ := u 0 ^ 2 + u 1 ^ 2

lemma normSq2_sub_eq_dist_sq (u v : P2) : normSq2 (u - v) = dist u v ^ 2 := by
  rw [dist_sq_eq]
  rfl

lemma det2_lagrange (u v : P2) : det2 u v ^ 2 + dot2 u v ^ 2 = normSq2 u * normSq2 v := by
  dsimp [det2, dot2, normSq2]
  ring

noncomputable def triAreaPt (A B C : P2) : ℝ := (1 / 2 : ℝ) * det2 (B - A) (C - A)
noncomputable def cosAngle (A B C : P2) : ℝ := dot2 (A - C) (B - C) / (dist A C * dist B C)
noncomputable def edgeTau (A B C : P2) : ℝ := -(1 / 2 : ℝ) * (dist A B - 1) * cosAngle A B C

lemma det2_vertex_shift (A B C : P2) : det2 (A - C) (B - C) = det2 (B - A) (C - A) := by
  dsimp [det2]
  ring

lemma dist_pos_of_det2_pos {A B C : P2} (h : 0 < det2 (B - A) (C - A)) :
    0 < dist A B ∧ 0 < dist A C ∧ 0 < dist B C := by
  have h1 : A ≠ B := by
    rintro rfl
    have : det2 (A - A) (C - A) = 0 := by dsimp [det2]; ring
    linarith
  have h2 : A ≠ C := by
    rintro rfl
    have : det2 (B - A) (A - A) = 0 := by dsimp [det2]; ring
    linarith
  have h3 : B ≠ C := by
    rintro rfl
    have : det2 (B - A) (B - A) = 0 := by dsimp [det2]; ring
    linarith
  exact ⟨dist_pos.mpr h1, dist_pos.mpr h2, dist_pos.mpr h3⟩

lemma sin_cos_sq_eq_one {A B C : P2} (h : 0 < det2 (B - A) (C - A)) :
    (det2 (B - A) (C - A) / (dist A C * dist B C)) ^ 2 + cosAngle A B C ^ 2 = 1 := by
  rcases dist_pos_of_det2_pos h with ⟨_, hb, ha⟩
  have hprod : dist A C * dist B C ≠ 0 := (mul_pos hb ha).ne'
  dsimp [cosAngle]
  rw [← det2_vertex_shift]
  have hlag := det2_lagrange (A - C) (B - C)
  rw [normSq2_sub_eq_dist_sq, normSq2_sub_eq_dist_sq] at hlag
  field_simp [hprod]
  linarith

lemma cosAngle_ge_neg_one {A B C : P2} (h : 0 < det2 (B - A) (C - A)) :
    -1 ≤ cosAngle A B C := by
  have hsq := sin_cos_sq_eq_one h
  nlinarith [sq_nonneg (det2 (B - A) (C - A) / (dist A C * dist B C)), sq_nonneg (cosAngle A B C + 1)]

lemma edgeTau_le_boundary {A B C : P2} (h : 0 < det2 (B - A) (C - A)) (hlen : 1 ≤ dist A B) :
    edgeTau A B C ≤ (1 / 2 : ℝ) * (dist A B - 1) := by
  dsimp [edgeTau]
  have hc := cosAngle_ge_neg_one h
  nlinarith

lemma sin_sum_neg_of_cos_sum_neg {sC cC sD cD : ℝ}
    (hsC : 0 < sC) (hsD : 0 < sD)
    (hC : sC ^ 2 + cC ^ 2 = 1) (hD : sD ^ 2 + cD ^ 2 = 1)
    (hsum : cC + cD < 0) :
    sC * cD + cC * sD < 0 := by
  by_cases hcD : 0 ≤ cD
  · have hcC_neg : cC < -cD := by linarith
    have hcC_sq : cD ^ 2 < cC ^ 2 := by nlinarith
    have hsC_lt : sC ≤ sD := by nlinarith
    have hid : sC * cD + cC * sD = cD * (sC - sD) + sD * (cC + cD) := by ring
    nlinarith
  · have hcD' : cD < 0 := lt_of_not_ge hcD
    by_cases hcC : 0 ≤ cC
    · have hcD_neg : cD < -cC := by linarith
      have hcD_sq : cC ^ 2 < cD ^ 2 := by nlinarith
      have hsD_lt : sD ≤ sC := by nlinarith
      have hid : sC * cD + cC * sD = cC * (sD - sC) + sC * (cC + cD) := by ring
      nlinarith
    · have hcC' : cC < 0 := lt_of_not_ge hcC
      nlinarith

lemma delaunay_flip_algebra {A B C D : P2}
    (hs1 : 0 < det2 (B - A) (C - A))
    (hs2 : 0 < det2 (A - B) (D - B))
    (hcos : cosAngle A B C + cosAngle B A D < 0) :
    0 < det2 (D - A) (C - A) ∧
    0 < det2 (B - D) (C - D) ∧
    triAreaPt A D C * (normSq2 A + normSq2 D + normSq2 C) +
      triAreaPt D B C * (normSq2 D + normSq2 B + normSq2 C) <
    triAreaPt A B C * (normSq2 A + normSq2 B + normSq2 C) +
      triAreaPt B A D * (normSq2 B + normSq2 A + normSq2 D) := by
  rcases dist_pos_of_det2_pos hs1 with ⟨hc_pos, hb1_pos, ha1_pos⟩
  rcases dist_pos_of_det2_pos hs2 with ⟨_, hb2_pos, ha2_pos⟩
  set d1 := dist A C * dist B C
  set d2 := dist B D * dist A D
  have hd1 : 0 < d1 := mul_pos hb1_pos ha1_pos
  have hd2 : 0 < d2 := mul_pos hb2_pos ha2_pos
  set sC := det2 (B - A) (C - A) / d1
  set sD := det2 (A - B) (D - B) / d2
  have hsC : 0 < sC := div_pos hs1 hd1
  have hsD : 0 < sD := div_pos hs2 hd2
  have hsin_sum : sC * cosAngle B A D + cosAngle A B C * sD < 0 :=
    sin_sum_neg_of_cos_sum_neg hsC hsD (sin_cos_sq_eq_one hs1) (sin_cos_sq_eq_one hs2) hcos
  set expr := det2 (A - C) (B - C) * dot2 (B - D) (A - D) +
      dot2 (A - C) (B - C) * det2 (B - D) (A - D)
  have hexpr_eq : expr = d1 * d2 * (sC * cosAngle B A D + cosAngle A B C * sD) := by
    dsimp [expr, sC, sD, cosAngle, d1, d2]
    rw [det2_vertex_shift A B C, det2_vertex_shift B A D]
    have hd1_ne : dist A C * dist B C ≠ 0 := hd1.ne'
    have hd2_ne : dist B D * dist A D ≠ 0 := hd2.ne'
    field_simp
  have hexpr_neg : expr < 0 := by
    rw [hexpr_eq]
    exact mul_neg_of_pos_of_neg (mul_pos hd1 hd2) hsin_sum
  have hid_t1 : expr = det2 (B - A) (C - A) * normSq2 (D - A) +
      det2 (A - B) (D - B) * normSq2 (C - A) - normSq2 (B - A) * det2 (D - A) (C - A) := by
    dsimp [expr, det2, dot2, normSq2]
    ring
  have hid_t2 : expr = det2 (B - A) (C - A) * normSq2 (B - D) +
      det2 (A - B) (D - B) * normSq2 (B - C) - normSq2 (B - A) * det2 (B - D) (C - D) := by
    dsimp [expr, det2, dot2, normSq2]
    ring
  have hid_psi : (triAreaPt A B C * (normSq2 A + normSq2 B + normSq2 C) +
      triAreaPt B A D * (normSq2 B + normSq2 A + normSq2 D)) -
      (triAreaPt A D C * (normSq2 A + normSq2 D + normSq2 C) +
      triAreaPt D B C * (normSq2 D + normSq2 B + normSq2 C)) = -(1 / 2 : ℝ) * expr := by
    dsimp [triAreaPt, expr, det2, dot2, normSq2]
    ring
  have hu_pos : 0 < normSq2 (B - A) := by
    rw [normSq2_sub_eq_dist_sq, dist_comm B A]
    exact pow_pos hc_pos 2
  have hDA_nn : 0 ≤ normSq2 (D - A) := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hCA_nn : 0 ≤ normSq2 (C - A) := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hBD_nn : 0 ≤ normSq2 (B - D) := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hBC_nn : 0 ≤ normSq2 (B - C) := add_nonneg (sq_nonneg _) (sq_nonneg _)
  refine ⟨?_, ?_, ?_⟩
  · have : 0 < normSq2 (B - A) * det2 (D - A) (C - A) := by nlinarith
    exact (mul_pos_iff_of_pos_left hu_pos).mp this
  · have : 0 < normSq2 (B - A) * det2 (B - D) (C - D) := by nlinarith
    exact (mul_pos_iff_of_pos_left hu_pos).mp this
  · linarith

lemma folkman_graham_local_ineq {A B C : P2}
    (hpos : 0 < det2 (B - A) (C - A))
    (ha : 1 ≤ dist B C) (hb : 1 ≤ dist A C) (hc : 1 ≤ dist A B) :
    0 ≤ (2 / Real.sqrt 3) * triAreaPt A B C - 1 / 2 +
      edgeTau B C A + edgeTau A C B + edgeTau A B C := by
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  set a := dist B C
  set b := dist A C
  set c := dist A B
  have ha_pos : 0 < a := by linarith
  have hb_pos : 0 < b := by linarith
  have hc_pos : 0 < c := by linarith
  set s := (a + b + c) / 2
  set x := s - a
  set y := s - b
  set z := s - c
  have hx_nn : 0 ≤ x := by
    dsimp [x, s, a, b, c]
    have htri := dist_triangle B A C
    rw [dist_comm B A] at htri
    linarith
  have hy_nn : 0 ≤ y := by
    dsimp [y, s, a, b, c]
    have htri := dist_triangle A B C
    linarith
  have hz_nn : 0 ≤ z := by
    dsimp [z, s, a, b, c]
    have htri := dist_triangle A C B
    rw [dist_comm C B] at htri
    linarith
  have hcosC : dot2 (A - C) (B - C) = (a ^ 2 + b ^ 2 - c ^ 2) / 2 := by
    dsimp [a, b, c]
    rw [dist_sq_eq B C, dist_sq_eq A C, dist_sq_eq A B]
    dsimp [dot2]
    ring
  have hcosA : dot2 (B - A) (C - A) = (b ^ 2 + c ^ 2 - a ^ 2) / 2 := by
    dsimp [a, b, c]
    rw [dist_sq_eq B C, dist_sq_eq A C, dist_sq_eq A B]
    dsimp [dot2]
    ring
  have hcosB : dot2 (A - B) (C - B) = (a ^ 2 + c ^ 2 - b ^ 2) / 2 := by
    dsimp [a, b, c]
    rw [dist_sq_eq B C, dist_sq_eq A C, dist_sq_eq A B]
    dsimp [dot2]
    ring
  have hheron : triAreaPt A B C ^ 2 = s * x * y * z := by
    have hlag := det2_lagrange (A - C) (B - C)
    rw [det2_vertex_shift, normSq2_sub_eq_dist_sq, normSq2_sub_eq_dist_sq, hcosC] at hlag
    have h_area : det2 (B - A) (C - A) = 2 * triAreaPt A B C := by dsimp [triAreaPt]; ring
    rw [h_area] at hlag
    change (2 * triAreaPt A B C) ^ 2 + ((a ^ 2 + b ^ 2 - c ^ 2) / 2) ^ 2 = b ^ 2 * a ^ 2 at hlag
    have h_poly : b ^ 2 * a ^ 2 - ((a ^ 2 + b ^ 2 - c ^ 2) / 2) ^ 2 = 4 * (s * x * y * z) := by
      dsimp [s, x, y, z]
      ring
    linarith
  have hrhs_eq : 1 / 2 - (edgeTau B C A + edgeTau A C B + edgeTau A B C) =
      2 * x * y * z * (2 * s - 1) / (a * b * c) := by
    dsimp [edgeTau, cosAngle]
    rw [hcosA, hcosB, hcosC, dist_comm B A, dist_comm C A, dist_comm C B]
    change 1 / 2 - (-(1 / 2) * (a - 1) * ((b ^ 2 + c ^ 2 - a ^ 2) / 2 / (c * b)) +
      -(1 / 2) * (b - 1) * ((a ^ 2 + c ^ 2 - b ^ 2) / 2 / (c * a)) +
      -(1 / 2) * (c - 1) * ((a ^ 2 + b ^ 2 - c ^ 2) / 2 / (b * a))) = _
    have ha_ne : a ≠ 0 := ha_pos.ne'
    have hb_ne : b ≠ 0 := hb_pos.ne'
    have hc_ne : c ≠ 0 := hc_pos.ne'
    dsimp [x, y, z, s]
    field_simp
    ring
  have h_amgm : 8 * x * y * z ≤ a * b * c := by
    have h1 : 4 * y * z ≤ a ^ 2 := by
      have : a = y + z := by dsimp [y, z, s]; ring
      rw [this]
      nlinarith [sq_nonneg (y - z)]
    have h2 : 4 * x * z ≤ b ^ 2 := by
      have : b = x + z := by dsimp [x, z, s]; ring
      rw [this]
      nlinarith [sq_nonneg (x - z)]
    have h3 : 4 * x * y ≤ c ^ 2 := by
      have : c = x + y := by dsimp [x, y, s]; ring
      rw [this]
      nlinarith [sq_nonneg (x - y)]
    have hprod12 : (4 * y * z) * (4 * x * z) ≤ a ^ 2 * b ^ 2 :=
      mul_le_mul h1 h2 (by nlinarith) (sq_nonneg a)
    have hprod123 : (4 * y * z * (4 * x * z)) * (4 * x * y) ≤ a ^ 2 * b ^ 2 * c ^ 2 :=
      mul_le_mul hprod12 h3 (by nlinarith) (mul_nonneg (sq_nonneg a) (sq_nonneg b))
    have hsq : (8 * x * y * z) ^ 2 ≤ (a * b * c) ^ 2 := by
      have hL : (4 * y * z * (4 * x * z)) * (4 * x * y) = (8 * x * y * z) ^ 2 := by ring
      have hR : a ^ 2 * b ^ 2 * c ^ 2 = (a * b * c) ^ 2 := by ring
      linarith
    have habc_nn : 0 ≤ a * b * c := mul_nonneg (mul_nonneg ha_pos.le hb_pos.le) hc_pos.le
    exact (abs_le_of_sq_le_sq' hsq habc_nn).2
  have h_cubic : 3 * (2 * s - 1) ^ 2 ≤ 8 * s * (a * b * c) := by
    set u := a - 1
    set v := b - 1
    set w := c - 1
    have hu : 0 ≤ u := by linarith
    have hv : 0 ≤ v := by linarith
    have hw : 0 ≤ w := by linarith
    have h_diff : 8 * s * (a * b * c) - 3 * (2 * s - 1) ^ 2 =
        4 * (u + v + w) + (u + v + w) ^ 2 + 12 * (u * v + v * w + w * u) +
        4 * (u + v + w) * (u * v + v * w + w * u) + 12 * (u * v * w) +
        4 * (u + v + w) * (u * v * w) := by
      dsimp [s, u, v, w]
      ring
    have hsum_nn : 0 ≤ u + v + w := by linarith
    have hp2_nn : 0 ≤ u * v + v * w + w * u :=
      add_nonneg (add_nonneg (mul_nonneg hu hv) (mul_nonneg hv hw)) (mul_nonneg hw hu)
    have hp3_nn : 0 ≤ u * v * w := mul_nonneg (mul_nonneg hu hv) hw
    have hp_prod1 : 0 ≤ (u + v + w) * (u * v + v * w + w * u) := mul_nonneg hsum_nn hp2_nn
    have hp_prod2 : 0 ≤ (u + v + w) * (u * v * w) := mul_nonneg hsum_nn hp3_nn
    have hsq_nn : 0 ≤ (u + v + w) ^ 2 := sq_nonneg _
    linarith
  have habc_pos : 0 < a * b * c := mul_pos (mul_pos ha_pos hb_pos) hc_pos
  have hs_pos : 0 < s := by dsimp [s]; linarith
  have hxyz_nn : 0 ≤ x * y * z := mul_nonneg (mul_nonneg hx_nn hy_nn) hz_nn
  have h_key : 3 * (x * y * z) * (2 * s - 1) ^ 2 ≤ s * (a * b * c) ^ 2 := by
    have hA : (8 * x * y * z) * (3 * (2 * s - 1) ^ 2) ≤ (a * b * c) * (8 * s * (a * b * c)) :=
      mul_le_mul h_amgm h_cubic (mul_nonneg (by norm_num) (sq_nonneg _)) habc_pos.le
    linarith
  have h_lhs_pos : 0 < (2 / Real.sqrt 3) * triAreaPt A B C := by
    have : 0 < triAreaPt A B C := by dsimp [triAreaPt]; linarith
    exact mul_pos (div_pos (by norm_num) hs3_pos) this
  have h_sq_cmp : (2 * x * y * z * (2 * s - 1) / (a * b * c)) ^ 2 ≤
      ((2 / Real.sqrt 3) * triAreaPt A B C) ^ 2 := by
    have h_lhs_sq : ((2 / Real.sqrt 3) * triAreaPt A B C) ^ 2 = 4 / 3 * (s * x * y * z) := by
      rw [mul_pow, div_pow, hs3_sq, hheron]
      ring
    rw [h_lhs_sq, div_pow]
    rw [div_le_iff₀ (pow_pos habc_pos 2)]
    have h_mul := mul_le_mul_of_nonneg_left h_key (show 0 ≤ 4 * (x * y * z) / 3 by linarith)
    linarith
  set R := 2 * x * y * z * (2 * s - 1) / (a * b * c)
  set Q := (2 / Real.sqrt 3) * triAreaPt A B C
  have h_le : R ≤ Q := (abs_le_of_sq_le_sq' h_sq_cmp h_lhs_pos.le).2
  linarith [hrhs_eq]

/-! ### Module B: Supporting-Edge Slab Bounds for Perimeter & Shoelace Area -/

lemma sum_edge_diff_zero {m : ℕ} (B : Finset (Fin m × Fin m))
    (hB_bal : ∀ w : Fin m, (B.filter (fun e => e.2 = w)).card = (B.filter (fun e => e.1 = w)).card)
    (g : Fin m → ℝ) :
    ∑ e ∈ B, (g e.2 - g e.1) = 0 := by
  rw [Finset.sum_sub_distrib, sub_eq_zero]
  have hL : ∑ e ∈ B, g e.2 = ∑ w : Fin m, ((B.filter (fun e => e.2 = w)).card : ℝ) * g w := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun e : Fin m × Fin m => e.2) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl (fun w _ => ?_)
    have : ∑ x ∈ B.filter (fun e => e.2 = w), g x.2 = ∑ _x ∈ B.filter (fun e => e.2 = w), g w :=
      Finset.sum_congr rfl (fun x hx => by rw [(Finset.mem_filter.mp hx).2])
    rw [this, Finset.sum_const, nsmul_eq_mul]
  have hR : ∑ e ∈ B, g e.1 = ∑ w : Fin m, ((B.filter (fun e => e.1 = w)).card : ℝ) * g w := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun e : Fin m × Fin m => e.1) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl (fun w _ => ?_)
    have : ∑ x ∈ B.filter (fun e => e.1 = w), g x.1 = ∑ _x ∈ B.filter (fun e => e.1 = w), g w :=
      Finset.sum_congr rfl (fun x hx => by rw [(Finset.mem_filter.mp hx).2])
    rw [this, Finset.sum_const, nsmul_eq_mul]
  rw [hL, hR]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  rw [hB_bal w]

lemma sum_fin_sub_interval {k : ℕ} (hk : 2 ≤ k) (G : Fin k → ℝ) (ia ib : Fin k) (hle : ia.1 ≤ ib.1) :
    ∑ r : Fin (k - 1),
      (if ia.1 ≤ r.1 ∧ r.1 + 1 ≤ ib.1 then G ⟨r.1 + 1, by omega⟩ - G ⟨r.1, by omega⟩ else 0) =
    G ib - G ia := by
  let g : ℕ → ℝ := fun n => if h : n < k then G ⟨n, h⟩ else 0
  have h_congr : ∀ r : Fin (k - 1),
      (if ia.1 ≤ r.1 ∧ r.1 + 1 ≤ ib.1 then G ⟨r.1 + 1, by omega⟩ - G ⟨r.1, by omega⟩ else 0) =
      (if ia.1 ≤ r.1 ∧ r.1 + 1 ≤ ib.1 then g (r.1 + 1) - g r.1 else 0) := by
    intro r
    have h1 : r.1 + 1 < k := by omega
    have h0 : r.1 < k := by omega
    simp [g, h1, h0]
  simp_rw [h_congr]
  rw [Fin.sum_univ_eq_sum_range (fun n => if ia.1 ≤ n ∧ n + 1 ≤ ib.1 then g (n + 1) - g n else 0) (k - 1)]
  rw [← Finset.sum_filter]
  have hfilt : (Finset.range (k - 1)).filter (fun n => ia.1 ≤ n ∧ n + 1 ≤ ib.1) = Finset.Ico ia.1 ib.1 := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    have := ib.2
    omega
  rw [hfilt, Finset.sum_Ico_sub g hle]
  simp [g, ia.2, ib.2]

lemma card_up_le_one {m : ℕ} {q : Fin m → P2}
    (h_nocol : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → det2 (q j - q i) (q k - q i) ≠ 0)
    {B : Finset (Fin m × Fin m)}
    (hB_irrefl : ∀ e ∈ B, e.1 ≠ e.2)
    (hB_supp : ∀ e ∈ B, ∀ x : Fin m, 0 ≤ det2 (q e.2 - q e.1) (q x - q e.1))
    {u : P2} (hu : normSq2 u = 1) (t : ℝ) :
    (B.filter (fun e => dot2 (q e.1) u < t ∧ t < dot2 (q e.2) u)).card ≤ 1 := by
  rw [Finset.card_le_one_iff]
  intro e1 e2 he1 he2
  simp only [Finset.mem_filter] at he1 he2
  rcases he1 with ⟨he1B, h1_lo, h1_hi⟩
  rcases he2 with ⟨he2B, h2_lo, h2_hi⟩
  rcases e1 with ⟨a1, b1⟩
  rcases e2 with ⟨a2, b2⟩
  set fa1 := dot2 (q a1) u
  set fb1 := dot2 (q b1) u
  set fa2 := dot2 (q a2) u
  set fb2 := dot2 (q b2) u
  have hd1_pos : 0 < fb1 - fa1 := by linarith
  have hd2_pos : 0 < fb2 - fa2 := by linarith
  set α1 := (t - fa1) / (fb1 - fa1)
  set α2 := (t - fa2) / (fb2 - fa2)
  have hα1_pos : 0 < α1 := div_pos (by linarith) hd1_pos
  have hα1_lt : α1 < 1 := (div_lt_one hd1_pos).mpr (by linarith)
  have hα2_pos : 0 < α2 := div_pos (by linarith) hd2_pos
  have hα2_lt : α2 < 1 := (div_lt_one hd2_pos).mpr (by linarith)
  set p1 : P2 := (1 - α1) • q a1 + α1 • q b1
  set p2 : P2 := (1 - α2) • q a2 + α2 • q b2
  have hp1_f : dot2 p1 u = t := by
    have : dot2 p1 u = (1 - α1) * fa1 + α1 * fb1 := by
      dsimp [p1, dot2, fa1, fb1]
      change ((1 - α1) * (q a1) 0 + α1 * (q b1) 0) * u 0 + ((1 - α1) * (q a1) 1 + α1 * (q b1) 1) * u 1 = _
      ring
    rw [this]
    dsimp [α1]
    have hne : fb1 - fa1 ≠ 0 := hd1_pos.ne'
    field_simp
    ring
  have hp2_f : dot2 p2 u = t := by
    have : dot2 p2 u = (1 - α2) * fa2 + α2 * fb2 := by
      dsimp [p2, dot2, fa2, fb2]
      change ((1 - α2) * (q a2) 0 + α2 * (q b2) 0) * u 0 + ((1 - α2) * (q a2) 1 + α2 * (q b2) 1) * u 1 = _
      ring
    rw [this]
    dsimp [α2]
    have hne : fb2 - fa2 ≠ 0 := hd2_pos.ne'
    field_simp
    ring
  set u_perp : P2 := !₂[-u 1, u 0]
  set lam := dot2 (p2 - p1) u_perp
  have hw_eq : p2 - p1 = lam • u_perp := by
    have hdot0 : dot2 (p2 - p1) u = 0 := by
      have : dot2 (p2 - p1) u = dot2 p2 u - dot2 p1 u := by dsimp [dot2]; ring
      rw [this, hp1_f, hp2_f, sub_self]
    apply p2_ext
    · have h1 : p2.ofLp 0 - p1.ofLp 0 = (p2.ofLp 0 - p1.ofLp 0) * (u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2) := by
        have : u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2 = 1 := hu
        rw [this, mul_one]
      have h2 : (p2.ofLp 0 - p1.ofLp 0) * u.ofLp 0 + (p2.ofLp 1 - p1.ofLp 1) * u.ofLp 1 = 0 := hdot0
      change p2.ofLp 0 - p1.ofLp 0 = ((p2.ofLp 0 - p1.ofLp 0) * (-u.ofLp 1) + (p2.ofLp 1 - p1.ofLp 1) * u.ofLp 0) * (-u.ofLp 1)
      linear_combination h1 + u.ofLp 0 * h2
    · have h1 : p2.ofLp 1 - p1.ofLp 1 = (p2.ofLp 1 - p1.ofLp 1) * (u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2) := by
        have : u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2 = 1 := hu
        rw [this, mul_one]
      have h2 : (p2.ofLp 0 - p1.ofLp 0) * u.ofLp 0 + (p2.ofLp 1 - p1.ofLp 1) * u.ofLp 1 = 0 := hdot0
      change p2.ofLp 1 - p1.ofLp 1 = ((p2.ofLp 0 - p1.ofLp 0) * (-u.ofLp 1) + (p2.ofLp 1 - p1.ofLp 1) * u.ofLp 0) * u.ofLp 0
      linear_combination h1 + u.ofLp 1 * h2
  have h_supp1_p2 : 0 ≤ det2 (q b1 - q a1) (p2 - p1) := by
    have hs_a2 := hB_supp (a1, b1) he1B a2
    have hs_b2 := hB_supp (a1, b1) he1B b2
    have hid : det2 (q b1 - q a1) (p2 - p1) =
        (1 - α2) * det2 (q b1 - q a1) (q a2 - q a1) + α2 * det2 (q b1 - q a1) (q b2 - q a1) := by
      dsimp [p1, p2, det2]
      change ((q b1 - q a1) 0) * (((1 - α2) * (q a2) 1 + α2 * (q b2) 1) - ((1 - α1) * (q a1) 1 + α1 * (q b1) 1)) -
        ((q b1 - q a1) 1) * (((1 - α2) * (q a2) 0 + α2 * (q b2) 0) - ((1 - α1) * (q a1) 0 + α1 * (q b1) 0)) = _
      dsimp
      ring
    rw [hid]
    have h1 : 0 ≤ (1 - α2) * det2 (q b1 - q a1) (q a2 - q a1) := mul_nonneg (by linarith) hs_a2
    have h2 : 0 ≤ α2 * det2 (q b1 - q a1) (q b2 - q a1) := mul_nonneg hα2_pos.le hs_b2
    linarith
  have h_supp2_p1 : 0 ≤ det2 (q b2 - q a2) (p1 - p2) := by
    have hs_a1 := hB_supp (a2, b2) he2B a1
    have hs_b1 := hB_supp (a2, b2) he2B b1
    have hid : det2 (q b2 - q a2) (p1 - p2) =
        (1 - α1) * det2 (q b2 - q a2) (q a1 - q a2) + α1 * det2 (q b2 - q a2) (q b1 - q a2) := by
      dsimp [p1, p2, det2]
      change ((q b2 - q a2) 0) * (((1 - α1) * (q a1) 1 + α1 * (q b1) 1) - ((1 - α2) * (q a2) 1 + α2 * (q b2) 1)) -
        ((q b2 - q a2) 1) * (((1 - α1) * (q a1) 0 + α1 * (q b1) 0) - ((1 - α2) * (q a2) 0 + α2 * (q b2) 0)) = _
      dsimp
      ring
    rw [hid]
    have h1 : 0 ≤ (1 - α1) * det2 (q b2 - q a2) (q a1 - q a2) := mul_nonneg (by linarith) hs_a1
    have h2 : 0 ≤ α1 * det2 (q b2 - q a2) (q b1 - q a2) := mul_nonneg hα1_pos.le hs_b1
    linarith
  have hdet_lam1 : det2 (q b1 - q a1) (p2 - p1) = lam * (fb1 - fa1) := by
    rw [hw_eq]
    dsimp [det2, u_perp, fb1, fa1, dot2]
    change ((q b1) 0 - (q a1) 0) * (lam * u 0) - ((q b1) 1 - (q a1) 1) * (lam * (-u 1)) = _
    ring
  have hdet_lam2 : det2 (q b2 - q a2) (p1 - p2) = -lam * (fb2 - fa2) := by
    have hneg : p1 - p2 = -(p2 - p1) := by abel
    rw [hneg, hw_eq]
    dsimp [det2, u_perp, fb2, fa2, dot2]
    change ((q b2) 0 - (q a2) 0) * (-(lam * u 0)) - ((q b2) 1 - (q a2) 1) * (-(lam * (-u 1))) = _
    ring
  have hlam0 : lam = 0 := by
    have hge : 0 ≤ lam := nonneg_of_mul_nonneg_left (by linarith) hd1_pos
    have hle : lam ≤ 0 := by
      have : 0 ≤ -lam := nonneg_of_mul_nonneg_left (by linarith) hd2_pos
      linarith
    linarith
  have hp_eq : p1 = p2 := by
    have : p2 - p1 = 0 := by rw [hw_eq, hlam0, zero_smul]
    exact (sub_eq_zero.mp this).symm
  have hsum_zero : (1 - α2) * det2 (q b1 - q a1) (q a2 - q a1) + α2 * det2 (q b1 - q a1) (q b2 - q a1) = 0 := by
    have hid : (1 - α2) * det2 (q b1 - q a1) (q a2 - q a1) + α2 * det2 (q b1 - q a1) (q b2 - q a1) =
        det2 (q b1 - q a1) (p2 - p1) := by
      dsimp [p1, p2, det2]
      change _ = ((q b1 - q a1) 0) * (((1 - α2) * (q a2) 1 + α2 * (q b2) 1) - ((1 - α1) * (q a1) 1 + α1 * (q b1) 1)) -
        ((q b1 - q a1) 1) * (((1 - α2) * (q a2) 0 + α2 * (q b2) 0) - ((1 - α1) * (q a1) 0 + α1 * (q b1) 0))
      dsimp
      ring
    rw [hid, hp_eq, sub_self]
    dsimp [det2]
    ring
  have hs_a2 := hB_supp (a1, b1) he1B a2
  have hs_b2 := hB_supp (a1, b1) he1B b2
  have hdet_a2 : det2 (q b1 - q a1) (q a2 - q a1) = 0 := by
    have h2 : 0 ≤ α2 * det2 (q b1 - q a1) (q b2 - q a1) := mul_nonneg hα2_pos.le hs_b2
    have h1_le : (1 - α2) * det2 (q b1 - q a1) (q a2 - q a1) ≤ 0 := by linarith
    have h1_ge : 0 ≤ (1 - α2) * det2 (q b1 - q a1) (q a2 - q a1) := mul_nonneg (by linarith) hs_a2
    have h1_z : (1 - α2) * det2 (q b1 - q a1) (q a2 - q a1) = 0 := le_antisymm h1_le h1_ge
    exact (mul_eq_zero.mp h1_z).resolve_left (by linarith)
  have hdet_b2 : det2 (q b1 - q a1) (q b2 - q a1) = 0 := by
    rw [hdet_a2, mul_zero, zero_add] at hsum_zero
    exact (mul_eq_zero.mp hsum_zero).resolve_left hα2_pos.ne'
  have hab1 : a1 ≠ b1 := hB_irrefl (a1, b1) he1B
  have hab2 : a2 ≠ b2 := hB_irrefl (a2, b2) he2B
  have ha2_mem : a2 = a1 ∨ a2 = b1 := by
    by_contra h
    rcases not_or.mp h with ⟨hne1, hne2⟩
    exact h_nocol a1 b1 a2 hab1 (Ne.symm hne2) (Ne.symm hne1) hdet_a2
  have hb2_mem : b2 = a1 ∨ b2 = b1 := by
    by_contra h
    rcases not_or.mp h with ⟨hne1, hne2⟩
    exact h_nocol a1 b1 b2 hab1 (Ne.symm hne2) (Ne.symm hne1) hdet_b2
  rcases ha2_mem with rfl | rfl <;> rcases hb2_mem with rfl | rfl
  · exact absurd rfl hab2
  · rfl
  · exfalso; linarith
  · exact absurd rfl hab2

lemma card_up_eq_dn {m : ℕ} {q : Fin m → P2}
    {B : Finset (Fin m × Fin m)}
    (hB_bal : ∀ w : Fin m, (B.filter (fun e => e.2 = w)).card = (B.filter (fun e => e.1 = w)).card)
    (u : P2) {t : ℝ} (ht : ∀ x : Fin m, dot2 (q x) u ≠ t) :
    (B.filter (fun e => dot2 (q e.1) u < t ∧ t < dot2 (q e.2) u)).card =
    (B.filter (fun e => dot2 (q e.2) u < t ∧ t < dot2 (q e.1) u)).card := by
  let ind : Fin m → ℝ := fun x => if t < dot2 (q x) u then 1 else 0
  have hbal_sum := sum_edge_diff_zero B hB_bal ind
  have hterm : ∀ e ∈ B, ind e.2 - ind e.1 =
      (if dot2 (q e.1) u < t ∧ t < dot2 (q e.2) u then (1 : ℝ) else 0) -
      (if dot2 (q e.2) u < t ∧ t < dot2 (q e.1) u then (1 : ℝ) else 0) := by
    intro e _
    dsimp [ind]
    have h1 : dot2 (q e.1) u < t ∨ t < dot2 (q e.1) u := lt_or_gt_of_ne (ht e.1)
    have h2 : dot2 (q e.2) u < t ∨ t < dot2 (q e.2) u := lt_or_gt_of_ne (ht e.2)
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · have : ¬ t < dot2 (q e.2) u := not_lt_of_gt h2
      have : ¬ t < dot2 (q e.1) u := not_lt_of_gt h1
      simp [*]
    · have : ¬ t < dot2 (q e.1) u := not_lt_of_gt h1
      have : ¬ dot2 (q e.2) u < t := not_lt_of_gt h2
      simp [*]
    · have : ¬ t < dot2 (q e.2) u := not_lt_of_gt h2
      have : ¬ dot2 (q e.1) u < t := not_lt_of_gt h1
      simp [*]
    · have : ¬ dot2 (q e.1) u < t := not_lt_of_gt h1
      have : ¬ dot2 (q e.2) u < t := not_lt_of_gt h2
      simp [*]
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, sub_eq_zero] at hbal_sum
  simp only [Finset.sum_boole] at hbal_sum
  exact_mod_cast hbal_sum

/-! ### Projection Bound & Perimeter Bound (`perimeter_le`) -/

lemma sum_abs_proj_le {m : ℕ} {q : Fin m → P2}
    (h_nocol : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → det2 (q j - q i) (q k - q i) ≠ 0)
    {B : Finset (Fin m × Fin m)}
    (hB_irrefl : ∀ e ∈ B, e.1 ≠ e.2)
    (hB_bal : ∀ w : Fin m, (B.filter (fun e => e.2 = w)).card = (B.filter (fun e => e.1 = w)).card)
    (hB_supp : ∀ e ∈ B, ∀ x : Fin m, 0 ≤ det2 (q e.2 - q e.1) (q x - q e.1))
    {u : P2} (hu : normSq2 u = 1)
    {lo hi : ℝ} (h_lohi : lo ≤ hi)
    (hq_lu : ∀ x : Fin m, lo ≤ dot2 (q x) u ∧ dot2 (q x) u ≤ hi) :
    ∑ e ∈ B, |dot2 (q e.2 - q e.1) u| ≤ 2 * (hi - lo) := by
  let f : P2 → ℝ := fun p => dot2 p u
  have hsub : ∀ e : Fin m × Fin m, dot2 (q e.2 - q e.1) u = f (q e.2) - f (q e.1) := by
    intro e; dsimp [f, dot2]; ring
  have hsum_zero : ∑ e ∈ B, (f (q e.2) - f (q e.1)) = 0 :=
    sum_edge_diff_zero B hB_bal (fun x => f (q x))
  have habs_eq : ∑ e ∈ B, |dot2 (q e.2 - q e.1) u| = 2 * ∑ e ∈ B, max 0 (f (q e.2) - f (q e.1)) := by
    have hpt : ∀ e ∈ B, |dot2 (q e.2 - q e.1) u| + (f (q e.2) - f (q e.1)) = 2 * max 0 (f (q e.2) - f (q e.1)) := by
      intro e _
      rw [hsub e]
      set d := f (q e.2) - f (q e.1)
      rcases le_or_gt 0 d with hd | hd
      · rw [abs_of_nonneg hd, max_eq_right hd]; ring
      · rw [abs_of_neg hd, max_eq_left hd.le]; ring
    have := Finset.sum_congr rfl hpt
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum_zero, add_zero] at this
    exact this
  rw [habs_eq]
  suffices hmax_le : ∑ e ∈ B, max 0 (f (q e.2) - f (q e.1)) ≤ hi - lo by linarith
  let S : Finset ℝ := insert lo (insert hi (Finset.univ.image (fun x => f (q x))))
  have hlo_S : lo ∈ S := Finset.mem_insert_self _ _
  have hhi_S : hi ∈ S := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hq_S : ∀ x : Fin m, f (q x) ∈ S := fun x =>
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ x)))
  have hS_bounds : ∀ z ∈ S, lo ≤ z ∧ z ≤ hi := by
    intro z hz
    simp only [S, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hz
    rcases hz with rfl | rfl | ⟨x, rfl⟩
    · exact ⟨le_rfl, h_lohi⟩
    · exact ⟨h_lohi, le_rfl⟩
    · exact hq_lu x
  set k := S.card
  have hk_pos : 1 ≤ k := Finset.card_pos.mpr ⟨lo, hlo_S⟩
  set y := S.orderEmbOfFin rfl
  rcases eq_or_lt_of_le hk_pos with hk1 | hk2
  · have h_all_eq : ∀ z1 ∈ S, ∀ z2 ∈ S, z1 = z2 := by
      intro z1 hz1 z2 hz2
      have hcard1 : S.card ≤ 1 := by omega
      exact Finset.card_le_one_iff.mp hcard1 hz1 hz2
    have hhi_eq : hi = lo := h_all_eq hi hhi_S lo hlo_S
    have hzero : ∑ e ∈ B, max 0 (f (q e.2) - f (q e.1)) = 0 := by
      refine Finset.sum_eq_zero (fun e _ => ?_)
      rw [h_all_eq (f (q e.2)) (hq_S e.2) (f (q e.1)) (hq_S e.1), sub_self, max_self]
    linarith
  · have hy_min : y ⟨0, by omega⟩ = lo := by
      have hmem : y ⟨0, by omega⟩ ∈ S := S.orderEmbOfFin_mem rfl _
      have hge : lo ≤ y ⟨0, by omega⟩ := (hS_bounds _ hmem).1
      rcases (Finset.mem_coe.mp hlo_S |> (S.range_orderEmbOfFin rfl).symm.subset) with ⟨idx, hidx⟩
      have hle : y ⟨0, by omega⟩ ≤ y idx := y.monotone (show (0 : ℕ) ≤ idx.1 from Nat.zero_le _)
      rw [hidx] at hle
      exact le_antisymm hle hge
    have hy_max : y ⟨k - 1, by omega⟩ = hi := by
      have hmem : y ⟨k - 1, by omega⟩ ∈ S := S.orderEmbOfFin_mem rfl _
      have hle : y ⟨k - 1, by omega⟩ ≤ hi := (hS_bounds _ hmem).2
      rcases (Finset.mem_coe.mp hhi_S |> (S.range_orderEmbOfFin rfl).symm.subset) with ⟨idx, hidx⟩
      have hge : y idx ≤ y ⟨k - 1, by omega⟩ := y.monotone (by change idx.1 ≤ k - 1; omega)
      rw [hidx] at hge
      exact le_antisymm hle hge
    let yr (r : Fin (k - 1)) : ℝ := y ⟨r.1, by omega⟩
    let yr1 (r : Fin (k - 1)) : ℝ := y ⟨r.1 + 1, by omega⟩
    let tr (r : Fin (k - 1)) : ℝ := (yr r + yr1 r) / 2
    have hyr_lt : ∀ r : Fin (k - 1), yr r < yr1 r := fun r =>
      y.strictMono (by change r.1 < r.1 + 1; omega)
    have hedge_decomp : ∀ e : Fin m × Fin m,
        max 0 (f (q e.2) - f (q e.1)) =
        ∑ r : Fin (k - 1), (if f (q e.1) < tr r ∧ tr r < f (q e.2) then yr1 r - yr r else 0) := by
      intro e
      rcases (Finset.mem_coe.mp (hq_S e.1) |> (S.range_orderEmbOfFin rfl).symm.subset) with ⟨ia, hia⟩
      rcases (Finset.mem_coe.mp (hq_S e.2) |> (S.range_orderEmbOfFin rfl).symm.subset) with ⟨ib, hib⟩
      change y ia = f (q e.1) at hia
      change y ib = f (q e.2) at hib
      rw [← hia, ← hib]
      have hcond : ∀ r : Fin (k - 1),
          (y ia < tr r ∧ tr r < y ib) ↔ (ia.1 ≤ r.1 ∧ r.1 + 1 ≤ ib.1) := by
        intro r
        have hlt_r := hyr_lt r
        have htr_lo : yr r < tr r := by dsimp [tr]; linarith
        have htr_hi : tr r < yr1 r := by dsimp [tr]; linarith
        constructor
        · rintro ⟨h1, h2⟩
          have hia_lt : ia.1 < r.1 + 1 := by
            by_contra h
            have : y ⟨r.1 + 1, by omega⟩ ≤ y ia := y.monotone (by change r.1 + 1 ≤ ia.1; omega)
            dsimp [yr1] at htr_hi; linarith
          have hr_lt : r.1 < ib.1 := by
            by_contra h
            have : y ib ≤ y ⟨r.1, by omega⟩ := y.monotone (by change ib.1 ≤ r.1; omega)
            dsimp [yr] at htr_lo; linarith
          omega
        · rintro ⟨h1, h2⟩
          have hia_le : y ia ≤ yr r := y.monotone h1
          have hib_ge : yr1 r ≤ y ib := y.monotone h2
          exact ⟨lt_of_le_of_lt hia_le htr_lo, lt_of_lt_of_le htr_hi hib_ge⟩
      simp only [hcond]
      rcases le_or_gt ib ia with hle | hlt
      · have hy_le : y ib - y ia ≤ 0 := sub_nonpos.mpr (y.monotone hle)
        rw [max_eq_left hy_le]
        symm
        refine Finset.sum_eq_zero (fun r _ => ?_)
        have hnot : ¬ (ia.1 ≤ r.1 ∧ r.1 + 1 ≤ ib.1) := by
          have : ib.1 ≤ ia.1 := hle
          omega
        exact if_neg hnot
      · have hy_gt : 0 ≤ y ib - y ia := sub_nonneg.mpr (y.monotone hlt.le)
        rw [max_eq_right hy_gt]
        exact (sum_fin_sub_interval hk2 y ia ib hlt.le).symm
    have hswap : ∑ e ∈ B, max 0 (f (q e.2) - f (q e.1)) =
        ∑ r : Fin (k - 1), ∑ e ∈ B, (if f (q e.1) < tr r ∧ tr r < f (q e.2) then yr1 r - yr r else 0) := by
      rw [Finset.sum_congr rfl (fun e _ => hedge_decomp e), Finset.sum_comm]
    rw [hswap]
    have hslab_le : ∀ r : Fin (k - 1),
        ∑ e ∈ B, (if f (q e.1) < tr r ∧ tr r < f (q e.2) then yr1 r - yr r else 0) ≤ yr1 r - yr r := by
      intro r
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hcard : ((B.filter (fun e => f (q e.1) < tr r ∧ tr r < f (q e.2))).card : ℝ) ≤ 1 := by
        exact_mod_cast card_up_le_one h_nocol hB_irrefl hB_supp hu (tr r)
      have hpos : 0 ≤ yr1 r - yr r := (sub_pos.mpr (hyr_lt r)).le
      nlinarith
    have htot := Finset.sum_le_sum (s := Finset.univ) (fun r _ => hslab_le r)
    have htel : ∑ r : Fin (k - 1), (yr1 r - yr r) = hi - lo := by
      have h := sum_fin_sub_interval hk2 y ⟨0, by omega⟩ ⟨k - 1, by omega⟩ (Nat.zero_le _)
      have hcond : ∀ r : Fin (k - 1), (0 ≤ r.1 ∧ r.1 + 1 ≤ k - 1) := fun r => ⟨Nat.zero_le _, by omega⟩
      dsimp only at h
      simp only [hcond, and_self, ite_true] at h
      rw [hy_min, hy_max] at h
      exact h
    linarith

lemma max_min_three_le_perim (a b c : ℝ) :
    2 * (max a (max b c) - min a (min b c)) ≤ |b - a| + |c - b| + |a - c| := by
  have hab : |b - a| = |a - b| := abs_sub_comm b a
  have hbc : |c - b| = |b - c| := abs_sub_comm c b
  have hca : |a - c| = |c - a| := abs_sub_comm a c
  have h1 : 2 * (a - b) ≤ |b - a| + |c - b| + |a - c| := by
    have t1 : a - b ≤ |a - b| := le_abs_self _
    have t2 : a - b ≤ |a - c| + |c - b| := by
      have := abs_add_le (a - c) (c - b)
      have heq : (a - c) + (c - b) = a - b := by ring
      rw [heq] at this
      exact le_trans (le_abs_self _) this
    linarith
  have h2 : 2 * (b - a) ≤ |b - a| + |c - b| + |a - c| := by
    have t1 : b - a ≤ |b - a| := le_abs_self _
    have t2 : b - a ≤ |b - c| + |c - a| := by
      have := abs_add_le (b - c) (c - a)
      have heq : (b - c) + (c - a) = b - a := by ring
      rw [heq] at this
      exact le_trans (le_abs_self _) this
    linarith
  have h3 : 2 * (a - c) ≤ |b - a| + |c - b| + |a - c| := by
    have t1 : a - c ≤ |a - c| := le_abs_self _
    have t2 : a - c ≤ |a - b| + |b - c| := by
      have := abs_add_le (a - b) (b - c)
      have heq : (a - b) + (b - c) = a - c := by ring
      rw [heq] at this
      exact le_trans (le_abs_self _) this
    linarith
  have h4 : 2 * (c - a) ≤ |b - a| + |c - b| + |a - c| := by
    have t1 : c - a ≤ |c - a| := le_abs_self _
    have t2 : c - a ≤ |c - b| + |b - a| := by
      have := abs_add_le (c - b) (b - a)
      have heq : (c - b) + (b - a) = c - a := by ring
      rw [heq] at this
      exact le_trans (le_abs_self _) this
    linarith
  have h5 : 2 * (b - c) ≤ |b - a| + |c - b| + |a - c| := by
    have t1 : b - c ≤ |b - c| := le_abs_self _
    have t2 : b - c ≤ |b - a| + |a - c| := by
      have := abs_add_le (b - a) (a - c)
      have heq : (b - a) + (a - c) = b - c := by ring
      rw [heq] at this
      exact le_trans (le_abs_self _) this
    linarith
  have h6 : 2 * (c - b) ≤ |b - a| + |c - b| + |a - c| := by
    have t1 : c - b ≤ |c - b| := le_abs_self _
    have t2 : c - b ≤ |c - a| + |a - b| := by
      have := abs_add_le (c - a) (a - b)
      have heq : (c - a) + (a - b) = c - b := by ring
      rw [heq] at this
      exact le_trans (le_abs_self _) this
    linarith
  rcases max_choice b c with hmax1 | hmax1 <;> rw [hmax1] <;>
  rcases max_choice a _ with hmax2 | hmax2 <;> rw [hmax2] <;>
  rcases min_choice b c with hmin1 | hmin1 <;> rw [hmin1] <;>
  rcases min_choice a _ with hmin2 | hmin2 <;> rw [hmin2] <;>
  linarith [abs_nonneg (b - a), abs_nonneg (c - b), abs_nonneg (a - c)]

lemma eqTriHalf_proj_bounds {L : ℝ} (hL : 0 < L) {z : P2} (hz : z ∈ eqTriHalf L) (u : P2) :
    let V0 : P2 := !₂[0, 0]
    let V1 : P2 := !₂[L, 0]
    let V2 : P2 := !₂[L / 2, L * Real.sqrt 3 / 2]
    min (dot2 V0 u) (min (dot2 V1 u) (dot2 V2 u)) ≤ dot2 z u ∧
    dot2 z u ≤ max (dot2 V0 u) (max (dot2 V1 u) (dot2 V2 u)) := by
  intro V0 V1 V2
  rcases hz with ⟨hz1, hz2, hz3⟩
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  set d := L * Real.sqrt 3
  have hd : 0 < d := mul_pos hL hs3_pos
  set w0 := (Real.sqrt 3 * (L - z 0) - z 1) / d
  set w1 := (Real.sqrt 3 * z 0 - z 1) / d
  set w2 := 2 * z 1 / d
  have hw0 : 0 ≤ w0 := div_nonneg hz3 hd.le
  have hw1 : 0 ≤ w1 := div_nonneg hz2 hd.le
  have hw2 : 0 ≤ w2 := div_nonneg (by linarith) hd.le
  have hw_sum : w0 + w1 + w2 = 1 := by
    have hd_ne : d ≠ 0 := hd.ne'
    dsimp [w0, w1, w2, d]; field_simp; ring
  have hdot : dot2 z u = w0 * dot2 V0 u + w1 * dot2 V1 u + w2 * dot2 V2 u := by
    have hd_ne : d ≠ 0 := hd.ne'
    have hs3_ne : Real.sqrt 3 ≠ 0 := hs3_pos.ne'
    dsimp [dot2, V0, V1, V2, w0, w1, w2, d]
    field_simp
    ring
  set lo := min (dot2 V0 u) (min (dot2 V1 u) (dot2 V2 u))
  set hi := max (dot2 V0 u) (max (dot2 V1 u) (dot2 V2 u))
  have h0_lo : lo ≤ dot2 V0 u := min_le_left _ _
  have h1_lo : lo ≤ dot2 V1 u := le_trans (min_le_right _ _) (min_le_left _ _)
  have h2_lo : lo ≤ dot2 V2 u := le_trans (min_le_right _ _) (min_le_right _ _)
  have h0_hi : dot2 V0 u ≤ hi := le_max_left _ _
  have h1_hi : dot2 V1 u ≤ hi := le_trans (le_max_left _ _) (le_max_right _ _)
  have h2_hi : dot2 V2 u ≤ hi := le_trans (le_max_right _ _) (le_max_right _ _)
  rw [hdot]
  constructor
  · calc lo = (w0 + w1 + w2) * lo := by rw [hw_sum, one_mul]
      _ = w0 * lo + w1 * lo + w2 * lo := by ring
      _ ≤ w0 * dot2 V0 u + w1 * dot2 V1 u + w2 * dot2 V2 u := by
        nlinarith
  · calc w0 * dot2 V0 u + w1 * dot2 V1 u + w2 * dot2 V2 u
      _ ≤ w0 * hi + w1 * hi + w2 * hi := by nlinarith
      _ = (w0 + w1 + w2) * hi := by ring
      _ = hi := by rw [hw_sum, one_mul]

lemma integral_abs_cos_pos : 0 < ∫ θ in (0 : ℝ)..(2 * Real.pi), |Real.cos θ| := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hcont : Continuous (fun θ : ℝ => |Real.cos θ|) := continuous_abs.comp Real.continuous_cos
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
    (a := (0 : ℝ)) (b := Real.pi / 2) (c := 2 * Real.pi)
    (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)
  have h1 : ∫ θ in (0 : ℝ)..(Real.pi / 2), |Real.cos θ| = 1 := by
    have hcongr : Set.EqOn (fun θ => |Real.cos θ|) Real.cos (Set.uIcc 0 (Real.pi / 2)) := by
      intro θ hθ
      rw [Set.uIcc_of_le (by linarith)] at hθ
      exact abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1], hθ.2⟩)
    rw [intervalIntegral.integral_congr hcongr, integral_cos, Real.sin_pi_div_two, Real.sin_zero, sub_zero]
  have h2 : 0 ≤ ∫ θ in (Real.pi / 2)..(2 * Real.pi), |Real.cos θ| :=
    intervalIntegral.integral_nonneg (by linarith) (fun θ _ => abs_nonneg _)
  linarith

lemma integral_abs_dot_unit (w : P2) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), |dot2 w !₂[Real.cos θ, Real.sin θ]| =
    (∫ θ in (0 : ℝ)..(2 * Real.pi), |Real.cos θ|) * ‖w‖ := by
  by_cases hw : w = 0
  · subst hw
    have : (fun θ : ℝ => |dot2 (0 : P2) !₂[Real.cos θ, Real.sin θ]|) = fun _ => 0 := by
      ext θ; simp [dot2]
    rw [this, intervalIntegral.integral_zero, norm_zero, mul_zero]
  · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    set c := w 0 / ‖w‖
    set s := w 1 / ‖w‖
    have hcs_sq : c ^ 2 + s ^ 2 = 1 := by
      dsimp [c, s]
      have hne : ‖w‖ ≠ 0 := hw_pos.ne'
      field_simp
      exact (norm_sq_eq w).symm
    have hc_le : |c| ≤ 1 := by
      have : c ^ 2 ≤ 1 ^ 2 := by nlinarith [sq_nonneg s]
      exact (sq_le_sq.mp this).trans_eq (abs_one)
    rcases abs_le.mp hc_le with ⟨hc_lo, hc_hi⟩
    set α : ℝ := if 0 ≤ s then Real.arccos c else -Real.arccos c
    have hcos_α : Real.cos α = c := by
      dsimp [α]
      split_ifs
      · exact Real.cos_arccos hc_lo hc_hi
      · rw [Real.cos_neg, Real.cos_arccos hc_lo hc_hi]
    have hsin_α : Real.sin α = s := by
      have hsin_acos : Real.sin (Real.arccos c) = |s| := by
        rw [Real.sin_arccos, show 1 - c ^ 2 = s ^ 2 by linarith, Real.sqrt_sq_eq_abs]
      dsimp [α]
      split_ifs with hs
      · rw [hsin_acos, abs_of_nonneg hs]
      · rw [Real.sin_neg, hsin_acos, abs_of_neg (lt_of_not_ge hs), neg_neg]
    have hpt : ∀ θ : ℝ, |dot2 w !₂[Real.cos θ, Real.sin θ]| = ‖w‖ * |Real.cos (θ - α)| := by
      intro θ
      have hw0 : w 0 = ‖w‖ * Real.cos α := by rw [hcos_α]; dsimp [c]; field_simp [hw_pos.ne']
      have hw1 : w 1 = ‖w‖ * Real.sin α := by rw [hsin_α]; dsimp [s]; field_simp [hw_pos.ne']
      have hd : dot2 w !₂[Real.cos θ, Real.sin θ] = ‖w‖ * Real.cos (θ - α) := by
        dsimp [dot2]
        rw [hw0, hw1, Real.cos_sub]
        ring
      rw [hd, abs_mul, abs_of_pos hw_pos]
    simp_rw [hpt]
    rw [intervalIntegral.integral_const_mul, mul_comm]
    congr 1
    rw [intervalIntegral.integral_comp_sub_right (fun u => |Real.cos u|) α]
    have hper : Function.Periodic (fun u : ℝ => |Real.cos u|) (2 * Real.pi) := by
      intro u
      simp [Real.cos_add_two_pi]
    have hshift := hper.intervalIntegral_add_eq (-α) 0
    simpa [sub_eq_add_neg, add_comm] using hshift

lemma perimeter_le {m : ℕ} {q : Fin m → P2}
    (h_nocol : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → det2 (q j - q i) (q k - q i) ≠ 0)
    {L : ℝ} (hL : 0 < L)
    (hq_mem : ∀ x : Fin m, q x ∈ eqTriHalf L)
    {B : Finset (Fin m × Fin m)}
    (hB_irrefl : ∀ e ∈ B, e.1 ≠ e.2)
    (hB_bal : ∀ w : Fin m, (B.filter (fun e => e.2 = w)).card = (B.filter (fun e => e.1 = w)).card)
    (hB_supp : ∀ e ∈ B, ∀ x : Fin m, 0 ≤ det2 (q e.2 - q e.1) (q x - q e.1)) :
    ∑ e ∈ B, dist (q e.1) (q e.2) ≤ 3 * L := by
  set V0 : P2 := !₂[0, 0]
  set V1 : P2 := !₂[L, 0]
  set V2 : P2 := !₂[L / 2, L * Real.sqrt 3 / 2]
  let uθ (θ : ℝ) : P2 := !₂[Real.cos θ, Real.sin θ]
  have huθ_norm : ∀ θ : ℝ, normSq2 (uθ θ) = 1 := fun θ => Real.cos_sq_add_sin_sq θ
  have hpt_bound : ∀ θ : ℝ,
      ∑ e ∈ B, |dot2 (q e.2 - q e.1) (uθ θ)| ≤
      |dot2 (V1 - V0) (uθ θ)| + |dot2 (V2 - V1) (uθ θ)| + |dot2 (V0 - V2) (uθ θ)| := by
    intro θ
    set lo := min (dot2 V0 (uθ θ)) (min (dot2 V1 (uθ θ)) (dot2 V2 (uθ θ)))
    set hi := max (dot2 V0 (uθ θ)) (max (dot2 V1 (uθ θ)) (dot2 V2 (uθ θ)))
    have hlohi : lo ≤ hi := le_trans (min_le_left _ _) (le_max_left _ _)
    have h1 := sum_abs_proj_le h_nocol hB_irrefl hB_bal hB_supp (huθ_norm θ) hlohi
      (fun x => eqTriHalf_proj_bounds hL (hq_mem x) (uθ θ))
    have h2 := max_min_three_le_perim (dot2 V0 (uθ θ)) (dot2 V1 (uθ θ)) (dot2 V2 (uθ θ))
    have hd1 : dot2 (V1 - V0) (uθ θ) = dot2 V1 (uθ θ) - dot2 V0 (uθ θ) := by dsimp [dot2]; ring
    have hd2 : dot2 (V2 - V1) (uθ θ) = dot2 V2 (uθ θ) - dot2 V1 (uθ θ) := by dsimp [dot2]; ring
    have hd3 : dot2 (V0 - V2) (uθ θ) = dot2 V0 (uθ θ) - dot2 V2 (uθ θ) := by dsimp [dot2]; ring
    rw [hd1, hd2, hd3]
    linarith
  have hcont_dot : ∀ w : P2, Continuous (fun θ : ℝ => |dot2 w (uθ θ)|) := by
    intro w
    dsimp [dot2, uθ]
    continuity
  have hint_le := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (a := 0) (b := 2 * Real.pi)
    (f := fun θ => ∑ e ∈ B, |dot2 (q e.2 - q e.1) (uθ θ)|)
    (g := fun θ => |dot2 (V1 - V0) (uθ θ)| + |dot2 (V2 - V1) (uθ θ)| + |dot2 (V0 - V2) (uθ θ)|)
    (by linarith [Real.pi_pos])
    ((continuous_finsetSum B (fun e _ => hcont_dot (q e.2 - q e.1))).intervalIntegrable _ _)
    (((hcont_dot (V1 - V0)).add (hcont_dot (V2 - V1)) |>.add (hcont_dot (V0 - V2))).intervalIntegrable _ _)
    (fun θ _ => hpt_bound θ)
  rw [intervalIntegral.integral_finsetSum (μ := MeasureTheory.volume) (fun e _ => (hcont_dot (q e.2 - q e.1)).intervalIntegrable _ _)] at hint_le
  have hint_rhs1 := intervalIntegral.integral_add (μ := MeasureTheory.volume) (a := 0) (b := 2 * Real.pi)
    (f := fun θ => |dot2 (V1 - V0) (uθ θ)| + |dot2 (V2 - V1) (uθ θ)|)
    (g := fun θ => |dot2 (V0 - V2) (uθ θ)|)
    (((hcont_dot (V1 - V0)).add (hcont_dot (V2 - V1))).intervalIntegrable _ _)
    ((hcont_dot (V0 - V2)).intervalIntegrable _ _)
  have hint_rhs2 := intervalIntegral.integral_add (μ := MeasureTheory.volume) (a := 0) (b := 2 * Real.pi)
    (f := fun θ => |dot2 (V1 - V0) (uθ θ)|)
    (g := fun θ => |dot2 (V2 - V1) (uθ θ)|)
    ((hcont_dot (V1 - V0)).intervalIntegrable _ _)
    ((hcont_dot (V2 - V1)).intervalIntegrable _ _)
  change _ ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi),
      ((|dot2 (V1 - V0) (uθ θ)| + |dot2 (V2 - V1) (uθ θ)|) + |dot2 (V0 - V2) (uθ θ)|) at hint_le
  rw [hint_rhs1, hint_rhs2] at hint_le
  dsimp only [uθ] at hint_le
  simp_rw [integral_abs_dot_unit] at hint_le
  rw [← Finset.mul_sum] at hint_le
  have hV10 : ‖V1 - V0‖ = L := by
    have : ‖V1 - V0‖ ^ 2 = L ^ 2 := by rw [norm_sq_eq]; dsimp [V0, V1]; ring
    exact (sq_eq_sq₀ (norm_nonneg _) hL.le).mp this
  have hV21 : ‖V2 - V1‖ = L := by
    have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have : ‖V2 - V1‖ ^ 2 = L ^ 2 := by
      rw [norm_sq_eq]
      change (L / 2 - L) ^ 2 + (L * Real.sqrt 3 / 2 - 0) ^ 2 = L ^ 2
      linear_combination (L ^ 2 / 4) * hs3
    exact (sq_eq_sq₀ (norm_nonneg _) hL.le).mp this
  have hV02 : ‖V0 - V2‖ = L := by
    have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have : ‖V0 - V2‖ ^ 2 = L ^ 2 := by
      rw [norm_sq_eq]
      change (0 - L / 2) ^ 2 + (0 - L * Real.sqrt 3 / 2) ^ 2 = L ^ 2
      linear_combination (L ^ 2 / 4) * hs3
    exact (sq_eq_sq₀ (norm_nonneg _) hL.le).mp this
  rw [hV10, hV21, hV02] at hint_le
  have hC_pos := integral_abs_cos_pos
  set C_int := ∫ θ in (0 : ℝ)..(2 * Real.pi), |Real.cos θ|
  have hdist_eq : ∑ e ∈ B, ‖q e.2 - q e.1‖ = ∑ e ∈ B, dist (q e.1) (q e.2) := by
    refine Finset.sum_congr rfl (fun e _ => ?_)
    rw [← dist_eq_norm, dist_comm]
  rw [hdist_eq] at hint_le
  have : C_int * ∑ e ∈ B, dist (q e.1) (q e.2) ≤ C_int * (3 * L) := by linarith
  exact le_of_mul_le_mul_left this hC_pos

/-! ### Shoelace Area Bound (`shoelace_area_le`) -/

lemma shoelace_area_le {m : ℕ} {q : Fin m → P2}
    (h_nocol : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → det2 (q j - q i) (q k - q i) ≠ 0)
    {L : ℝ} (hL : 0 < L)
    (hq_mem : ∀ x : Fin m, q x ∈ eqTriHalf L)
    {B : Finset (Fin m × Fin m)}
    (hB_irrefl : ∀ e ∈ B, e.1 ≠ e.2)
    (hB_bal : ∀ w : Fin m, (B.filter (fun e => e.2 = w)).card = (B.filter (fun e => e.1 = w)).card)
    (hB_supp : ∀ e ∈ B, ∀ x : Fin m, 0 ≤ det2 (q e.2 - q e.1) (q x - q e.1)) :
    (1 / 2 : ℝ) * ∑ e ∈ B, ((q e.1) 0 * (q e.2) 1 - (q e.1) 1 * (q e.2) 0) ≤
    (Real.sqrt 3 / 4) * L ^ 2 := by
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h_trap_id : (1 / 2 : ℝ) * ∑ e ∈ B, ((q e.1) 0 * (q e.2) 1 - (q e.1) 1 * (q e.2) 0) =
      ∑ e ∈ B, (((q e.1) 0 + (q e.2) 0) / 2) * ((q e.2) 1 - (q e.1) 1) := by
    have hxy_zero : ∑ e ∈ B, ((q e.2) 0 * (q e.2) 1 - (q e.1) 0 * (q e.1) 1) = 0 :=
      sum_edge_diff_zero B hB_bal (fun x => (q x) 0 * (q x) 1)
    have hpt : ∀ e ∈ B,
        ((q e.1) 0 * (q e.2) 1 - (q e.1) 1 * (q e.2) 0) +
        ((q e.2) 0 * (q e.2) 1 - (q e.1) 0 * (q e.1) 1) =
        2 * ((((q e.1) 0 + (q e.2) 0) / 2) * ((q e.2) 1 - (q e.1) 1)) := by
      intro e _; ring
    have := Finset.sum_congr rfl hpt
    rw [Finset.sum_add_distrib, hxy_zero, add_zero, ← Finset.mul_sum] at this
    linarith
  rw [h_trap_id]
  set hi := L * Real.sqrt 3 / 2
  have hhi_pos : 0 < hi := by dsimp [hi]; positivity
  have hq_y : ∀ x : Fin m, 0 ≤ (q x) 1 ∧ (q x) 1 ≤ hi := by
    intro x
    rcases hq_mem x with ⟨h1, h2, h3⟩
    exact ⟨h1, by dsimp [hi]; linarith⟩
  let S : Finset ℝ := insert 0 (insert hi (Finset.univ.image (fun x => (q x) 1)))
  have h0_S : (0 : ℝ) ∈ S := Finset.mem_insert_self _ _
  have hhi_S : hi ∈ S := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hq_S : ∀ x : Fin m, (q x) 1 ∈ S := fun x =>
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ x)))
  have hS_bounds : ∀ z ∈ S, 0 ≤ z ∧ z ≤ hi := by
    intro z hz
    simp only [S, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hz
    rcases hz with rfl | rfl | ⟨x, rfl⟩
    · exact ⟨le_rfl, hhi_pos.le⟩
    · exact ⟨hhi_pos.le, le_rfl⟩
    · exact hq_y x
  set k := S.card
  have hk2 : 2 ≤ k := by
    have hsub : ({0, hi} : Finset ℝ) ⊆ S := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact h0_S
      · exact hhi_S
    have hcard2 : ({0, hi} : Finset ℝ).card = 2 := Finset.card_pair hhi_pos.ne
    exact hcard2 ▸ Finset.card_le_card hsub
  set y := S.orderEmbOfFin rfl
  have hy_min : y ⟨0, by omega⟩ = 0 := by
    have hmem : y ⟨0, by omega⟩ ∈ S := S.orderEmbOfFin_mem rfl _
    have hge : 0 ≤ y ⟨0, by omega⟩ := (hS_bounds _ hmem).1
    rcases (Finset.mem_coe.mp h0_S |> (S.range_orderEmbOfFin rfl).symm.subset) with ⟨idx, hidx⟩
    have hle : y ⟨0, by omega⟩ ≤ y idx := y.monotone (show (0 : ℕ) ≤ idx.1 from Nat.zero_le _)
    rw [hidx] at hle
    exact le_antisymm hle hge
  have hy_max : y ⟨k - 1, by omega⟩ = hi := by
    have hmem : y ⟨k - 1, by omega⟩ ∈ S := S.orderEmbOfFin_mem rfl _
    have hle : y ⟨k - 1, by omega⟩ ≤ hi := (hS_bounds _ hmem).2
    rcases (Finset.mem_coe.mp hhi_S |> (S.range_orderEmbOfFin rfl).symm.subset) with ⟨idx, hidx⟩
    have hge : y idx ≤ y ⟨k - 1, by omega⟩ := y.monotone (by change idx.1 ≤ k - 1; omega)
    rw [hidx] at hge
    exact le_antisymm hle hge
  let yr (r : Fin (k - 1)) : ℝ := y ⟨r.1, by omega⟩
  let yr1 (r : Fin (k - 1)) : ℝ := y ⟨r.1 + 1, by omega⟩
  let tr (r : Fin (k - 1)) : ℝ := (yr r + yr1 r) / 2
  have hyr_lt : ∀ r : Fin (k - 1), yr r < yr1 r := fun r =>
    y.strictMono (by change r.1 < r.1 + 1; omega)
  let xAt (e : Fin m × Fin m) (t : ℝ) : ℝ :=
    (q e.1) 0 + ((q e.2) 0 - (q e.1) 0) / ((q e.2) 1 - (q e.1) 1) * (t - (q e.1) 1)
  let slabTerm (e : Fin m × Fin m) (r : Fin (k - 1)) : ℝ :=
    if (q e.1) 1 < tr r ∧ tr r < (q e.2) 1 then xAt e (tr r) * (yr1 r - yr r)
    else if (q e.2) 1 < tr r ∧ tr r < (q e.1) 1 then -xAt e (tr r) * (yr1 r - yr r)
    else 0
  have hedge_decomp : ∀ e : Fin m × Fin m,
      (((q e.1) 0 + (q e.2) 0) / 2) * ((q e.2) 1 - (q e.1) 1) = ∑ r : Fin (k - 1), slabTerm e r := by
    intro e
    rcases (Finset.mem_coe.mp (hq_S e.1) |> (S.range_orderEmbOfFin rfl).symm.subset) with ⟨ia, hia⟩
    rcases (Finset.mem_coe.mp (hq_S e.2) |> (S.range_orderEmbOfFin rfl).symm.subset) with ⟨ib, hib⟩
    change y ia = (q e.1) 1 at hia
    change y ib = (q e.2) 1 at hib
    have hcond : ∀ (i1 i2 : Fin k) (r : Fin (k - 1)),
        (y i1 < tr r ∧ tr r < y i2) ↔ (i1.1 ≤ r.1 ∧ r.1 + 1 ≤ i2.1) := by
      intro i1 i2 r
      have hlt_r := hyr_lt r
      have htr_lo : yr r < tr r := by dsimp [tr]; linarith
      have htr_hi : tr r < yr1 r := by dsimp [tr]; linarith
      constructor
      · rintro ⟨h1, h2⟩
        have hi1_lt : i1.1 < r.1 + 1 := by
          by_contra h
          have : y ⟨r.1 + 1, by omega⟩ ≤ y i1 := y.monotone (by change r.1 + 1 ≤ i1.1; omega)
          dsimp [yr1] at htr_hi; linarith
        have hr_lt : r.1 < i2.1 := by
          by_contra h
          have : y i2 ≤ y ⟨r.1, by omega⟩ := y.monotone (by change i2.1 ≤ r.1; omega)
          dsimp [yr] at htr_lo; linarith
        omega
      · rintro ⟨h1, h2⟩
        exact ⟨lt_of_le_of_lt (y.monotone h1) htr_lo, lt_of_lt_of_le htr_hi (y.monotone h2)⟩
    rcases lt_trichotomy ia ib with hlt | rfl | hgt
    · have hdy_pos : 0 < (q e.2) 1 - (q e.1) 1 := by rw [← hia, ← hib]; exact sub_pos.mpr (y.strictMono hlt)
      have hdy_ne : (q e.2) 1 - (q e.1) 1 ≠ 0 := hdy_pos.ne'
      let G (idx : Fin k) : ℝ :=
        (q e.1) 0 * y idx + ((q e.2) 0 - (q e.1) 0) / (2 * ((q e.2) 1 - (q e.1) 1)) * (y idx - (q e.1) 1) ^ 2
      have hterm_eq : ∀ r : Fin (k - 1),
          slabTerm e r = if ia.1 ≤ r.1 ∧ r.1 + 1 ≤ ib.1 then G ⟨r.1 + 1, by omega⟩ - G ⟨r.1, by omega⟩ else 0 := by
        intro r
        dsimp only [slabTerm]
        have hnot : ¬ (ib.1 ≤ r.1 ∧ r.1 + 1 ≤ ia.1) := by have : ia.1 < ib.1 := hlt; omega
        simp only [← hia, ← hib, hcond, hnot, ite_false]
        split_ifs with h_in
        · dsimp [xAt, G, tr, yr, yr1]
          field_simp [hdy_ne]
          ring
        · rfl
      simp_rw [hterm_eq]
      rw [sum_fin_sub_interval hk2 G ia ib hlt.le]
      dsimp [G]
      rw [hia, hib]
      field_simp [hdy_ne]
      ring
    · rw [← hia, ← hib, sub_self, mul_zero]
      symm
      refine Finset.sum_eq_zero (fun r _ => ?_)
      dsimp only [slabTerm]
      have hnot : ¬ (ia.1 ≤ r.1 ∧ r.1 + 1 ≤ ia.1) := by omega
      simp only [← hia, ← hib, hcond, hnot, ite_false]
    · have hdy_neg : (q e.2) 1 - (q e.1) 1 < 0 := by rw [← hia, ← hib]; exact sub_neg.mpr (y.strictMono hgt)
      have hdy_ne : (q e.2) 1 - (q e.1) 1 ≠ 0 := hdy_neg.ne
      let G (idx : Fin k) : ℝ :=
        -((q e.1) 0 * y idx + ((q e.2) 0 - (q e.1) 0) / (2 * ((q e.2) 1 - (q e.1) 1)) * (y idx - (q e.1) 1) ^ 2)
      have hterm_eq : ∀ r : Fin (k - 1),
          slabTerm e r = if ib.1 ≤ r.1 ∧ r.1 + 1 ≤ ia.1 then G ⟨r.1 + 1, by omega⟩ - G ⟨r.1, by omega⟩ else 0 := by
        intro r
        dsimp only [slabTerm]
        have hnot : ¬ (ia.1 ≤ r.1 ∧ r.1 + 1 ≤ ib.1) := by have : ib.1 < ia.1 := hgt; omega
        simp only [← hia, ← hib, hcond, hnot, ite_false]
        split_ifs with h_in
        · dsimp [xAt, G, tr, yr, yr1]
          field_simp [hdy_ne]
          ring
        · rfl
      simp_rw [hterm_eq]
      rw [sum_fin_sub_interval hk2 G ib ia hgt.le]
      dsimp [G]
      rw [hia, hib]
      field_simp [hdy_ne]
      ring
  rw [Finset.sum_congr rfl (fun e _ => hedge_decomp e), Finset.sum_comm]
  let uY : P2 := !₂[0, 1]
  have huY : normSq2 uY = 1 := by dsimp [normSq2, uY]; norm_num
  have hdotY : ∀ p : P2, dot2 p uY = p 1 := fun p => by dsimp [dot2, uY]; ring
  have hxAt_bounds : ∀ (e : Fin m × Fin m) (t : ℝ),
      ((q e.1) 1 < t ∧ t < (q e.2) 1) ∨ ((q e.2) 1 < t ∧ t < (q e.1) 1) →
      t / Real.sqrt 3 ≤ xAt e t ∧ xAt e t ≤ L - t / Real.sqrt 3 := by
    intro e t hcond_t
    set α := (t - (q e.1) 1) / ((q e.2) 1 - (q e.1) 1)
    have hα : 0 ≤ α ∧ α ≤ 1 := by
      rcases hcond_t with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hd : 0 < (q e.2) 1 - (q e.1) 1 := by linarith
        exact ⟨div_nonneg (by linarith) hd.le, (div_le_one hd).mpr (by linarith)⟩
      · have hd' : 0 < (q e.1) 1 - (q e.2) 1 := by linarith
        have h_eq : α = ((q e.1) 1 - t) / ((q e.1) 1 - (q e.2) 1) := by
          dsimp [α]
          have h1_ne : (q e.2) 1 - (q e.1) 1 ≠ 0 := by linarith
          have h2_ne : (q e.1) 1 - (q e.2) 1 ≠ 0 := hd'.ne'
          field_simp
          ring
        rw [h_eq]
        exact ⟨div_nonneg (by linarith) hd'.le, (div_le_one hd').mpr (by linarith)⟩
    have hdy_ne : (q e.2) 1 - (q e.1) 1 ≠ 0 := by
      rcases hcond_t with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
    set pt : P2 := (1 - α) • q e.1 + α • q e.2
    have hpt_mem : pt ∈ eqTriHalf L :=
      convex_eqTriHalf L (hq_mem e.1) (hq_mem e.2) (by linarith [hα.2]) hα.1 (by ring)
    have hpt0 : pt 0 = xAt e t := by
      change (1 - α) * (q e.1) 0 + α * (q e.2) 0 = _
      dsimp [α, xAt]
      field_simp [hdy_ne]
      ring
    have hpt1 : pt 1 = t := by
      change (1 - α) * (q e.1) 1 + α * (q e.2) 1 = t
      dsimp [α]
      field_simp [hdy_ne]
      ring
    rcases hpt_mem with ⟨_, h_lo, h_hi⟩
    rw [hpt0, hpt1] at h_lo h_hi
    constructor
    · rw [div_le_iff₀ hs3_pos]; linarith
    · rw [le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ hs3_pos]; linarith
  have hslab_bound : ∀ r : Fin (k - 1),
      ∑ e ∈ B, slabTerm e r ≤ (L - 2 * tr r / Real.sqrt 3) * (yr1 r - yr r) := by
    intro r
    have htr_not_S : ∀ x : Fin m, (q x) 1 ≠ tr r := by
      intro x hx_eq
      rcases (Finset.mem_coe.mp (hq_S x) |> (S.range_orderEmbOfFin rfl).symm.subset) with ⟨idx, hidx⟩
      have hlt_r := hyr_lt r
      have htr_lo : yr r < tr r := by dsimp [tr]; linarith
      have htr_hi : tr r < yr1 r := by dsimp [tr]; linarith
      rw [← hidx] at hx_eq
      rcases le_or_gt idx.1 r.1 with hle | hgt
      · have : y idx ≤ yr r := y.monotone hle
        linarith
      · have : yr1 r ≤ y idx := y.monotone (by change r.1 + 1 ≤ idx.1; omega)
        linarith
    set Bup := B.filter (fun e => (q e.1) 1 < tr r ∧ tr r < (q e.2) 1)
    set Bdn := B.filter (fun e => (q e.2) 1 < tr r ∧ tr r < (q e.1) 1)
    have hBup_le1 : Bup.card ≤ 1 := by
      have := card_up_le_one h_nocol hB_irrefl hB_supp huY (tr r)
      simpa only [hdotY] using this
    have hBup_eq_dn : Bup.card = Bdn.card := by
      have := card_up_eq_dn hB_bal uY (t := tr r) (by intro x; rw [hdotY]; exact htr_not_S x)
      simpa only [hdotY] using this
    have hsum_split : ∑ e ∈ B, slabTerm e r =
        (∑ e ∈ Bup, xAt e (tr r) * (yr1 r - yr r)) - (∑ e ∈ Bdn, xAt e (tr r) * (yr1 r - yr r)) := by
      have hpt : ∀ e ∈ B, slabTerm e r =
          (if (q e.1) 1 < tr r ∧ tr r < (q e.2) 1 then xAt e (tr r) * (yr1 r - yr r) else 0) -
          (if (q e.2) 1 < tr r ∧ tr r < (q e.1) 1 then xAt e (tr r) * (yr1 r - yr r) else 0) := by
        intro e _
        dsimp [slabTerm]
        split_ifs with h1 h2
        · exfalso; linarith [h1.1, h2.2]
        · ring
        · ring
        · ring
      rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
    rw [hsum_split]
    have hdy_pos : 0 < yr1 r - yr r := sub_pos.mpr (hyr_lt r)
    rcases Nat.eq_zero_or_pos Bup.card with hcard0 | hcard_pos
    · have hdn0 : Bdn.card = 0 := by omega
      rw [Finset.card_eq_zero.mp hcard0, Finset.card_eq_zero.mp hdn0]
      simp only [Finset.sum_empty, sub_self]
      have htr_hi : tr r ≤ hi := by
        have h1 : yr1 r ≤ hi := by
          rw [← hy_max]
          exact y.monotone (by change r.1 + 1 ≤ k - 1; omega)
        have h0 : yr r ≤ yr1 r := (hyr_lt r).le
        dsimp [tr]; linarith
      have hwidth_nn : 0 ≤ L - 2 * tr r / Real.sqrt 3 := by
        rw [sub_nonneg, div_le_iff₀ hs3_pos]
        dsimp [hi] at htr_hi
        linarith
      exact mul_nonneg hwidth_nn hdy_pos.le
    · have hcard1 : Bup.card = 1 := by omega
      have hdn1 : Bdn.card = 1 := by omega
      rcases Finset.card_eq_one.mp hcard1 with ⟨e_up, he_up⟩
      rcases Finset.card_eq_one.mp hdn1 with ⟨e_dn, he_dn⟩
      have hmem_up : e_up ∈ Bup := he_up ▸ Finset.mem_singleton_self e_up
      have hmem_dn : e_dn ∈ Bdn := he_dn ▸ Finset.mem_singleton_self e_dn
      rw [he_up, he_dn, Finset.sum_singleton, Finset.sum_singleton]
      have hb_up := (hxAt_bounds e_up (tr r) (Or.inl (Finset.mem_filter.mp hmem_up).2)).2
      have hb_dn := (hxAt_bounds e_dn (tr r) (Or.inr (Finset.mem_filter.mp hmem_dn).2)).1
      have h2tr : 2 * tr r / Real.sqrt 3 = tr r / Real.sqrt 3 + tr r / Real.sqrt 3 := by ring
      have hdiff : xAt e_up (tr r) - xAt e_dn (tr r) ≤ L - 2 * tr r / Real.sqrt 3 := by linarith
      have : xAt e_up (tr r) * (yr1 r - yr r) - xAt e_dn (tr r) * (yr1 r - yr r) =
          (xAt e_up (tr r) - xAt e_dn (tr r)) * (yr1 r - yr r) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right hdiff hdy_pos.le
  have htot := Finset.sum_le_sum (s := Finset.univ) (fun r _ => hslab_bound r)
  let H (idx : Fin k) : ℝ := L * y idx - (y idx) ^ 2 / Real.sqrt 3
  have hH_step : ∀ r : Fin (k - 1),
      (L - 2 * tr r / Real.sqrt 3) * (yr1 r - yr r) = H ⟨r.1 + 1, by omega⟩ - H ⟨r.1, by omega⟩ := by
    intro r
    dsimp [H, tr, yr, yr1]
    have hs3_ne : Real.sqrt 3 ≠ 0 := hs3_pos.ne'
    field_simp
    ring
  simp_rw [hH_step] at htot
  have htel := sum_fin_sub_interval hk2 H ⟨0, by omega⟩ ⟨k - 1, by omega⟩ (Nat.zero_le _)
  have hcond : ∀ r : Fin (k - 1), (0 ≤ r.1 ∧ r.1 + 1 ≤ k - 1) := fun r => ⟨Nat.zero_le _, by omega⟩
  dsimp only at htel
  simp only [hcond, and_self, ite_true] at htel
  rw [htel] at htot
  have hH_diff : H ⟨k - 1, by omega⟩ - H ⟨0, by omega⟩ = (Real.sqrt 3 / 4) * L ^ 2 := by
    dsimp [H]
    rw [hy_min, hy_max]
    dsimp [hi]
    have hs3_ne : Real.sqrt 3 ≠ 0 := hs3_pos.ne'
    field_simp
    rw [hs3_sq]
    ring
  linarith

/-! ### Module C1: Finite Pigeonhole General-Position Perturbation -/

lemma exists_fin_not_mem {α : Type*} [DecidableEq α] {N : ℕ}
    (f : Fin (N + 1) → α) (hf : Function.Injective f)
    (bad : Finset α) (hbad : bad.card ≤ N) :
    ∃ t : Fin (N + 1), f t ∉ bad := by
  by_contra hall
  have hsub : Finset.univ.image f ⊆ bad := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨t, _, rfl⟩
    by_contra hnot
    exact hall ⟨t, hnot⟩
  have hcard1 : (Finset.univ.image f).card = N + 1 := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_fin]
  have hcard2 : (Finset.univ.image f).card ≤ bad.card := Finset.card_le_card hsub
  omega

lemma det2_collinear_symm {A B C : P2} (h : det2 (B - A) (C - A) ≠ 0) :
    det2 (A - B) (C - B) ≠ 0 ∧ det2 (C - A) (B - A) ≠ 0 ∧
    det2 (B - C) (A - C) ≠ 0 ∧ det2 (A - C) (B - C) ≠ 0 ∧ det2 (C - B) (A - B) ≠ 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h0; apply h; dsimp [det2] at h0 ⊢; linarith
  · intro h0; apply h; dsimp [det2] at h0 ⊢; linarith
  · intro h0; apply h; dsimp [det2] at h0 ⊢; linarith
  · intro h0; apply h; dsimp [det2] at h0 ⊢; linarith
  · intro h0; apply h; dsimp [det2] at h0 ⊢; linarith

lemma perturb_prefix {m : ℕ} (p : Fin m → P2) {δ : ℝ} (hδ : 0 < δ) :
    ∀ r : ℕ, (hr : r ≤ m) →
      ∃ q : Fin r → P2,
        (∀ i : Fin r, ‖q i - p ⟨i.1, by omega⟩‖ ≤ δ) ∧
        (∀ i j : Fin r, i ≠ j → (q i) 0 ≠ (q j) 0) ∧
        (∀ i j k : Fin r, i ≠ j → j ≠ k → i ≠ k → det2 (q j - q i) (q k - q i) ≠ 0) := by
  intro r
  induction r with
  | zero =>
    intro _
    exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ r ih =>
    intro hr
    rcases ih (by omega) with ⟨q, hq_norm, hq_x, hq_col⟩
    set pr : P2 := p ⟨r, by omega⟩
    let stepX : ℝ := δ / (2 * ((r : ℝ) + 1))
    have hstepX : 0 < stepX := div_pos hδ (by positivity)
    let xCand (t : Fin (r + 1)) : ℝ := pr 0 + (t.1 : ℝ) * stepX
    have hxCand_inj : Function.Injective xCand := by
      intro t1 t2 heq
      dsimp [xCand] at heq
      have hmul : (t1.1 : ℝ) * stepX = (t2.1 : ℝ) * stepX := by linarith
      have hnat : (t1.1 : ℝ) = (t2.1 : ℝ) := mul_right_cancel₀ hstepX.ne' hmul
      exact Fin.ext (Nat.cast_injective hnat)
    let badX : Finset ℝ := Finset.univ.image (fun i : Fin r => (q i) 0)
    have hbadX : badX.card ≤ r := by
      calc badX.card ≤ (Finset.univ : Finset (Fin r)).card := Finset.card_image_le
        _ = r := Finset.card_fin r
    rcases exists_fin_not_mem xCand hxCand_inj badX hbadX with ⟨t0, ht0⟩
    set xr := xCand t0
    have hxr_ne : ∀ i : Fin r, xr ≠ (q i) 0 := by
      intro i heq
      apply ht0
      rw [heq]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
    have hxr_dist : |xr - pr 0| ≤ δ / 2 := by
      have hdiff : xr - pr 0 = (t0.1 : ℝ) * stepX := by dsimp [xr, xCand]; ring
      rw [hdiff, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hstepX.le)]
      have ht_le : (t0.1 : ℝ) ≤ (r : ℝ) + 1 := by exact_mod_cast (by omega : t0.1 ≤ r + 1)
      calc (t0.1 : ℝ) * stepX ≤ ((r : ℝ) + 1) * stepX := mul_le_mul_of_nonneg_right ht_le hstepX.le
        _ = δ / 2 := by dsimp [stepX]; field_simp
    set M := r * r
    let stepY : ℝ := δ / (2 * ((M : ℝ) + 1))
    have hstepY : 0 < stepY := div_pos hδ (by positivity)
    let yCand (s : Fin (M + 1)) : ℝ := pr 1 + (s.1 : ℝ) * stepY
    have hyCand_inj : Function.Injective yCand := by
      intro s1 s2 heq
      dsimp [yCand] at heq
      have hmul : (s1.1 : ℝ) * stepY = (s2.1 : ℝ) * stepY := by linarith
      have hnat : (s1.1 : ℝ) = (s2.1 : ℝ) := mul_right_cancel₀ hstepY.ne' hmul
      exact Fin.ext (Nat.cast_injective hnat)
    let badYOf (ij : Fin r × Fin r) : ℝ :=
      (q ij.1) 1 + ((q ij.2) 1 - (q ij.1) 1) / ((q ij.2) 0 - (q ij.1) 0) * (xr - (q ij.1) 0)
    let badY : Finset ℝ := (Finset.univ : Finset (Fin r × Fin r)).image badYOf
    have hbadY : badY.card ≤ M := by
      calc badY.card ≤ (Finset.univ : Finset (Fin r × Fin r)).card := Finset.card_image_le
        _ = r * r := by simp
    rcases exists_fin_not_mem yCand hyCand_inj badY hbadY with ⟨s0, hs0⟩
    set yr := yCand s0
    have hyr_dist : |yr - pr 1| ≤ δ / 2 := by
      have hdiff : yr - pr 1 = (s0.1 : ℝ) * stepY := by dsimp [yr, yCand]; ring
      rw [hdiff, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hstepY.le)]
      have hs_le : (s0.1 : ℝ) ≤ (M : ℝ) + 1 := by exact_mod_cast (by omega : s0.1 ≤ M + 1)
      calc (s0.1 : ℝ) * stepY ≤ ((M : ℝ) + 1) * stepY := mul_le_mul_of_nonneg_right hs_le hstepY.le
        _ = δ / 2 := by dsimp [stepY]; field_simp
    set qr : P2 := !₂[xr, yr]
    have hqr_norm : ‖qr - pr‖ ≤ δ := by
      have hsq : ‖qr - pr‖ ^ 2 ≤ δ ^ 2 := by
        rw [norm_sq_eq]
        change (xr - pr 0) ^ 2 + (yr - pr 1) ^ 2 ≤ δ ^ 2
        have hx2 : (xr - pr 0) ^ 2 ≤ (δ / 2) ^ 2 :=
          sq_le_sq.mpr (hxr_dist.trans_eq (abs_of_pos (half_pos hδ)).symm)
        have hy2 : (yr - pr 1) ^ 2 ≤ (δ / 2) ^ 2 :=
          sq_le_sq.mpr (hyr_dist.trans_eq (abs_of_pos (half_pos hδ)).symm)
        linarith [sq_nonneg δ]
      exact (abs_le_of_sq_le_sq' hsq hδ.le).2
    have hqr_nocol : ∀ i j : Fin r, i ≠ j → det2 (q j - q i) (qr - q i) ≠ 0 := by
      intro i j hij hdet0
      apply hs0
      have hdx : (q j) 0 - (q i) 0 ≠ 0 := sub_ne_zero.mpr (hq_x j i hij.symm)
      have hy_eq : yr = badYOf (i, j) := by
        dsimp [det2, qr] at hdet0
        change ((q j) 0 - (q i) 0) * (yr - (q i) 1) - ((q j) 1 - (q i) 1) * (xr - (q i) 0) = 0 at hdet0
        dsimp [badYOf]
        field_simp [hdx]
        linarith
      rw [hy_eq]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ (i, j))
    let q' : Fin (r + 1) → P2 := fun i =>
      if h : i.1 < r then q ⟨i.1, h⟩ else qr
    have cast_ne : ∀ {a b : Fin (r + 1)} (ha : a.1 < r) (hb : b.1 < r),
        a ≠ b → (⟨a.1, ha⟩ : Fin r) ≠ ⟨b.1, hb⟩ := by
      intro a b ha hb hab heq
      apply hab
      ext
      exact congrArg (Fin.val : Fin r → ℕ) heq
    refine ⟨q', ?_, ?_, ?_⟩
    · intro i
      dsimp [q']
      split_ifs with hi
      · exact hq_norm ⟨i.1, hi⟩
      · have hir : i.1 = r := by omega
        have hp_eq : p ⟨i.1, by omega⟩ = pr := by congr 1; ext; exact hir
        rw [hp_eq]
        exact hqr_norm
    · intro i j hij
      by_cases hi : i.1 < r <;> by_cases hj : j.1 < r <;> simp only [q', hi, hj, dite_true, dite_false]
      · exact hq_x _ _ (cast_ne hi hj hij)
      · exact (hxr_ne ⟨i.1, hi⟩).symm
      · exact hxr_ne ⟨j.1, hj⟩
      · exfalso; apply hij; ext; omega
    · intro i j k hij hjk hik
      by_cases hi : i.1 < r <;> by_cases hj : j.1 < r <;> by_cases hk : k.1 < r <;>
        simp only [q', hi, hj, hk, dite_true, dite_false]
      · exact hq_col _ _ _ (cast_ne hi hj hij) (cast_ne hj hk hjk) (cast_ne hi hk hik)
      · exact hqr_nocol _ _ (cast_ne hi hj hij)
      · exact (det2_collinear_symm (hqr_nocol _ _ (cast_ne hi hk hik))).2.1
      · exfalso; apply hjk; ext; omega
      · exact (det2_collinear_symm (hqr_nocol _ _ (cast_ne hj hk hjk))).2.2.2.1
      · exfalso; apply hik; ext; omega
      · exfalso; apply hij; ext; omega
      · exfalso; apply hij; ext; omega

lemma perturb_general_position {m : ℕ} {L : ℝ} (hL : 0 < L)
    (p : Fin m → P2) (hp_mem : ∀ i, p i ∈ eqTriHalf L)
    (hp_sep : ∀ i j, i ≠ j → 1 ≤ dist (p i) (p j))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ L' : ℝ, 0 < L' ∧ L' ≤ L + ε ∧
      ∃ q : Fin m → P2,
        (∀ i, q i ∈ eqTriHalf L') ∧
        (∀ i j, i ≠ j → 1 ≤ dist (q i) (q j)) ∧
        (∀ i j, i < j → (q i) 0 < (q j) 0) ∧
        (∀ i j k, i ≠ j → j ≠ k → i ≠ k → det2 (q j - q i) (q k - q i) ≠ 0) := by
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_gt : (17 : ℝ) / 10 < Real.sqrt 3 := by
    have : ((17 : ℝ) / 10) ^ 2 < Real.sqrt 3 ^ 2 := by rw [hs3_sq]; norm_num
    exact (abs_lt_of_sq_lt_sq' this hs3_pos.le).2
  set δ := min (1 / 8 : ℝ) (ε / (16 * (L + 6)))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hε (by linarith))
  have hδ_le8 : δ ≤ 1 / 8 := min_le_left _ _
  have hδ_eps : δ ≤ ε / (16 * (L + 6)) := min_le_right _ _
  rcases perturb_prefix p hδ_pos m le_rfl with ⟨p', hp'_norm, hp'_x, hp'_col⟩
  set sc : ℝ := (1 - 2 * δ)⁻¹
  have h12δ : 0 < 1 - 2 * δ := by linarith
  have hsc_pos : 0 < sc := inv_pos.mpr h12δ
  set L' : ℝ := sc * (L + 6 * δ)
  have hL'_pos : 0 < L' := mul_pos hsc_pos (by linarith)
  have hL'_le : L' ≤ L + ε := by
    dsimp [L', sc]
    rw [inv_mul_le_iff₀ h12δ]
    have hmul : δ * (16 * (L + 6)) ≤ ε := (le_div_iff₀ (by linarith)).mp hδ_eps
    nlinarith
  let q0 : Fin m → P2 := fun i => sc • (p' i + !₂[3 * δ, δ])
  have hq0_mem : ∀ i, q0 i ∈ eqTriHalf L' := by
    intro i
    have hp_eq : p ⟨i.1, i.2⟩ = p i := rfl
    have hnorm := hp'_norm i
    rw [hp_eq] at hnorm
    set u := p' i - p i
    have hu_sq : u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2 ≤ δ ^ 2 := by
      have : ‖u‖ ^ 2 ≤ δ ^ 2 := sq_le_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg u), abs_of_pos hδ_pos])
      linarith [norm_sq_eq u]
    have hu0 : |u.ofLp 0| ≤ δ := by
      have h0 : u.ofLp 0 ^ 2 ≤ δ ^ 2 := by linarith [sq_nonneg (u.ofLp 1)]
      exact (sq_le_sq.mp h0).trans_eq (abs_of_pos hδ_pos)
    have hu1 : |u.ofLp 1| ≤ δ := by
      have h1 : u.ofLp 1 ^ 2 ≤ δ ^ 2 := by linarith [sq_nonneg (u.ofLp 0)]
      exact (sq_le_sq.mp h1).trans_eq (abs_of_pos hδ_pos)
    rcases abs_le.mp hu0 with ⟨hu0_lo, hu0_hi⟩
    rcases abs_le.mp hu1 with ⟨hu1_lo, hu1_hi⟩
    rcases hp_mem i with ⟨hp1, hp2, hp3⟩
    have hp'0 : (p' i).ofLp 0 = (p i).ofLp 0 + u.ofLp 0 := by dsimp [u]; ring
    have hp'1 : (p' i).ofLp 1 = (p i).ofLp 1 + u.ofLp 1 := by dsimp [u]; ring
    have hq0_0 : (q0 i).ofLp 0 = sc * ((p i).ofLp 0 + u.ofLp 0 + 3 * δ) := by
      change sc * ((p' i).ofLp 0 + 3 * δ) = _
      rw [hp'0]
    have hq0_1 : (q0 i).ofLp 1 = sc * ((p i).ofLp 1 + u.ofLp 1 + δ) := by
      change sc * ((p' i).ofLp 1 + δ) = _
      rw [hp'1]
    refine ⟨?_, ?_, ?_⟩
    · change 0 ≤ (q0 i).ofLp 1
      rw [hq0_1]
      exact mul_nonneg hsc_pos.le (by linarith)
    · change 0 ≤ Real.sqrt 3 * (q0 i).ofLp 0 - (q0 i).ofLp 1
      rw [hq0_0, hq0_1]
      have hid : Real.sqrt 3 * (sc * ((p i).ofLp 0 + u.ofLp 0 + 3 * δ)) - sc * ((p i).ofLp 1 + u.ofLp 1 + δ) =
          sc * ((Real.sqrt 3 * (p i).ofLp 0 - (p i).ofLp 1) + Real.sqrt 3 * (u.ofLp 0 + 3 * δ) - (u.ofLp 1 + δ)) := by ring
      rw [hid]
      apply mul_nonneg hsc_pos.le
      have : (0 : ℝ) ≤ (Real.sqrt 3 * (p i).ofLp 0 - (p i).ofLp 1) := hp2
      nlinarith
    · change 0 ≤ Real.sqrt 3 * (L' - (q0 i).ofLp 0) - (q0 i).ofLp 1
      rw [hq0_0, hq0_1]
      have hid : Real.sqrt 3 * (L' - sc * ((p i).ofLp 0 + u.ofLp 0 + 3 * δ)) - sc * ((p i).ofLp 1 + u.ofLp 1 + δ) =
          sc * ((Real.sqrt 3 * (L - (p i).ofLp 0) - (p i).ofLp 1) + Real.sqrt 3 * (3 * δ - u.ofLp 0) - (u.ofLp 1 + δ)) := by
        dsimp [L']; ring
      rw [hid]
      apply mul_nonneg hsc_pos.le
      have : (0 : ℝ) ≤ (Real.sqrt 3 * (L - (p i).ofLp 0) - (p i).ofLp 1) := hp3
      nlinarith
  have hq0_sep : ∀ i j, i ≠ j → 1 ≤ dist (q0 i) (q0 j) := by
    intro i j hij
    have hd_q0 : dist (q0 i) (q0 j) = sc * dist (p' i) (p' j) := by
      dsimp [q0]
      rw [dist_smul₀, Real.norm_of_nonneg hsc_pos.le, dist_add_right]
    have htri1 := dist_triangle (p i) (p' i) (p j)
    have htri2 := dist_triangle (p' i) (p' j) (p j)
    have hn_i : dist (p i) (p' i) ≤ δ := by rw [dist_comm, dist_eq_norm]; exact hp'_norm i
    have hn_j : dist (p' j) (p j) ≤ δ := by rw [dist_eq_norm]; exact hp'_norm j
    have hsep := hp_sep i j hij
    have hp'_dist : 1 - 2 * δ ≤ dist (p' i) (p' j) := by linarith
    rw [hd_q0]
    dsimp [sc]
    rw [le_inv_mul_iff₀ h12δ]
    linarith
  have hq0_x : ∀ i j, i ≠ j → (q0 i) 0 ≠ (q0 j) 0 := by
    intro i j hij heq
    apply hp'_x i j hij
    change sc * ((p' i) 0 + 3 * δ) = sc * ((p' j) 0 + 3 * δ) at heq
    have := mul_left_cancel₀ hsc_pos.ne' heq
    linarith
  have hq0_col : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → det2 (q0 j - q0 i) (q0 k - q0 i) ≠ 0 := by
    intro i j k hij hjk hik hdet0
    apply hp'_col i j k hij hjk hik
    have hid : det2 (q0 j - q0 i) (q0 k - q0 i) = sc ^ 2 * det2 (p' j - p' i) (p' k - p' i) := by
      dsimp [det2, q0]
      change (sc * ((p' j) 0 + 3 * δ) - sc * ((p' i) 0 + 3 * δ)) *
          (sc * ((p' k) 1 + δ) - sc * ((p' i) 1 + δ)) -
        (sc * ((p' j) 1 + δ) - sc * ((p' i) 1 + δ)) *
          (sc * ((p' k) 0 + 3 * δ) - sc * ((p' i) 0 + 3 * δ)) = _
      dsimp
      ring
    rw [hid] at hdet0
    exact (mul_eq_zero.mp hdet0).resolve_left (pow_ne_zero 2 hsc_pos.ne')
  let σ : Fin m ≃ Fin m := Tuple.sort (fun i => (q0 i) 0)
  let q : Fin m → P2 := fun i => q0 (σ i)
  have hmono : Monotone (fun i => (q i) 0) := Tuple.monotone_sort (fun i => (q0 i) 0)
  refine ⟨L', hL'_pos, hL'_le, q, fun i => hq0_mem (σ i),
    fun i j hij => hq0_sep (σ i) (σ j) (σ.injective.ne hij), ?_,
    fun i j k hij hjk hik => hq0_col (σ i) (σ j) (σ k)
      (σ.injective.ne hij) (σ.injective.ne hjk) (σ.injective.ne hik)⟩
  intro i j hij
  exact lt_of_le_of_ne (hmono hij.le) (hq0_x (σ i) (σ j) (σ.injective.ne hij.ne))

/-! ### Module C2: Combinatorial-Geometric Triangulations & Incremental x-Monotone Construction -/

abbrev Tri (m : ℕ) := Fin m × Fin m × Fin m

def crossO (O u v : P2) : ℝ := det2 (u - O) (v - O)

lemma det2_eq_crossO_sum (O A B C : P2) :
    det2 (B - A) (C - A) = crossO O A B + crossO O B C + crossO O C A := by
  dsimp [crossO, det2]
  ring

lemma crossO_swap (O u v : P2) : crossO O v u = -crossO O u v := by
  dsimp [crossO, det2]
  ring

def openTriPt (A B C p : P2) : Prop :=
  0 < det2 (B - A) (p - A) ∧ 0 < det2 (C - B) (p - B) ∧ 0 < det2 (A - C) (p - C)

lemma openTriPt_cycle (A B C p : P2) : openTriPt B C A p ↔ openTriPt A B C p := by
  dsimp [openTriPt]
  tauto

lemma openTriPt_barycentric {A B C p : P2}
    (hs : 0 < det2 (B - A) (C - A)) (hp : openTriPt A B C p) :
    ∃ α β γ : ℝ, 0 < α ∧ 0 < β ∧ 0 < γ ∧ α + β + γ = 1 ∧ p = α • A + β • B + γ • C := by
  rcases hp with ⟨hγ, hα, hβ⟩
  set s := det2 (B - A) (C - A)
  have hs_ne : s ≠ 0 := hs.ne'
  set α := det2 (C - B) (p - B) / s
  set β := det2 (A - C) (p - C) / s
  set γ := det2 (B - A) (p - A) / s
  refine ⟨α, β, γ, div_pos hα hs, div_pos hβ hs, div_pos hγ hs, ?_, ?_⟩
  · dsimp only [α, β, γ]
    rw [← add_div, ← add_div, div_eq_one_iff_eq hs_ne]
    dsimp [s, det2]
    ring
  · apply p2_ext
    · change p.ofLp 0 = α * A.ofLp 0 + β * B.ofLp 0 + γ * C.ofLp 0
      dsimp only [α, β, γ]
      have hne : s ≠ 0 := hs_ne
      field_simp [hne]
      dsimp [s, det2]
      ring
    · change p.ofLp 1 = α * A.ofLp 1 + β * B.ofLp 1 + γ * C.ofLp 1
      dsimp only [α, β, γ]
      have hne : s ≠ 0 := hs_ne
      field_simp [hne]
      dsimp [s, det2]
      ring

/-! ### Canonical Positively Oriented Triangles & Half-Edges -/

def canonTri {m : ℕ} (a b c : Fin m) : Tri m :=
  if a ≤ b ∧ a ≤ c then (a, b, c)
  else if b ≤ a ∧ b ≤ c then (b, c, a)
  else (c, a, b)

def triEdges {m : ℕ} (t : Tri m) : Finset (Fin m × Fin m) :=
  {(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)}

lemma canonTri_canon {m : ℕ} {a b c : Fin m} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    (canonTri a b c).1 < (canonTri a b c).2.1 ∧ (canonTri a b c).1 < (canonTri a b c).2.2 := by
  dsimp [canonTri]
  split_ifs with h1 h2
  · exact ⟨lt_of_le_of_ne h1.1 hab, lt_of_le_of_ne h1.2 hac⟩
  · exact ⟨lt_of_le_of_ne h2.2 hbc, lt_of_le_of_ne h2.1 hab.symm⟩
  · have hca : c ≤ a := by
      by_contra h
      have hac' : a ≤ c := le_of_not_ge h
      by_cases hab' : a ≤ b
      · exact h1 ⟨hab', hac'⟩
      · exact h2 ⟨le_of_not_ge hab', le_trans (le_of_not_ge hab') hac'⟩
    have hcb : c ≤ b := by
      by_contra h
      have hbc' : b ≤ c := le_of_not_ge h
      exact h2 ⟨le_trans hbc' hca, hbc'⟩
    exact ⟨lt_of_le_of_ne hca hac.symm, lt_of_le_of_ne hcb hbc.symm⟩

lemma canonTri_edges {m : ℕ} (a b c : Fin m) :
    triEdges (canonTri a b c) = {(a, b), (b, c), (c, a)} := by
  ext e
  dsimp [canonTri, triEdges]
  split_ifs <;> simp only [Finset.mem_insert, Finset.mem_singleton] <;> tauto

lemma canonTri_det2 {m : ℕ} (q : Fin m → P2) (a b c : Fin m) :
    det2 (q (canonTri a b c).2.1 - q (canonTri a b c).1)
      (q (canonTri a b c).2.2 - q (canonTri a b c).1) =
    det2 (q b - q a) (q c - q a) := by
  dsimp [canonTri, det2]
  split_ifs <;> ring

lemma canonTri_open {m : ℕ} (q : Fin m → P2) (a b c : Fin m) (p : P2) :
    openTriPt (q (canonTri a b c).1) (q (canonTri a b c).2.1) (q (canonTri a b c).2.2) p ↔
    openTriPt (q a) (q b) (q c) p := by
  dsimp [canonTri, openTriPt]
  split_ifs <;> tauto

lemma canonTri_eq_self {m : ℕ} {t : Tri m} (h : t.1 < t.2.1 ∧ t.1 < t.2.2) :
    canonTri t.1 t.2.1 t.2.2 = t := by
  rcases t with ⟨a, b, c⟩
  dsimp at h
  have hle : a ≤ b ∧ a ≤ c := ⟨h.1.le, h.2.le⟩
  dsimp [canonTri]
  rw [if_pos hle]

lemma canonTri_cycle {m : ℕ} {a b c : Fin m} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    canonTri b c a = canonTri a b c ∧ canonTri c a b = canonTri a b c := by
  have h1 : a.1 ≠ b.1 := fun h => hab (Fin.ext h)
  have h2 : b.1 ≠ c.1 := fun h => hbc (Fin.ext h)
  have h3 : a.1 ≠ c.1 := fun h => hac (Fin.ext h)
  constructor
  · dsimp [canonTri]
    split_ifs <;> try rfl
    all_goals { exfalso; change _ at *; omega }
  · dsimp [canonTri]
    split_ifs <;> try rfl
    all_goals { exfalso; change _ at *; omega }

lemma tri_distinct_of_det2_pos {m : ℕ} {q : Fin m → P2} {a b c : Fin m}
    (h : 0 < det2 (q b - q a) (q c - q a)) :
    a ≠ b ∧ b ≠ c ∧ a ≠ c := by
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl; have : det2 (q a - q a) (q c - q a) = 0 := by dsimp [det2]; ring
    linarith
  · rintro rfl; have : det2 (q b - q a) (q b - q a) = 0 := by dsimp [det2]; ring
    linarith
  · rintro rfl; have : det2 (q b - q a) (q a - q a) = 0 := by dsimp [det2]; ring
    linarith

lemma sum_triEdges {m : ℕ} {t : Tri m} (hab : t.1 ≠ t.2.1) (hbc : t.2.1 ≠ t.2.2) (_hac : t.1 ≠ t.2.2)
    (f : Fin m × Fin m → ℝ) :
    ∑ e ∈ triEdges t, f e = f (t.1, t.2.1) + f (t.2.1, t.2.2) + f (t.2.2, t.1) := by
  dsimp [triEdges]
  have h1 : (t.1, t.2.1) ∉ ({(t.2.1, t.2.2), (t.2.2, t.1)} : Finset _) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    rintro (⟨h, _⟩ | ⟨_, h⟩)
    · exact hab h
    · exact hab h.symm
  have h2 : (t.2.1, t.2.2) ≠ (t.2.2, t.1) := by
    intro h
    injection h with h' _
    exact hbc h'
  rw [Finset.sum_insert h1, Finset.sum_pair h2, add_assoc]

/-! ### `IsValidTri` and Half-Edge Shoelace Telescoping -/

structure IsValidTri {m : ℕ} (q : Fin m → P2) (B : Finset (Fin m × Fin m))
    (F : Finset (Tri m)) : Prop where
  canon : ∀ t ∈ F, t.1 < t.2.1 ∧ t.1 < t.2.2
  orient : ∀ t ∈ F, 0 < det2 (q t.2.1 - q t.1) (q t.2.2 - q t.1)
  disj : ∀ t1 ∈ F, ∀ t2 ∈ F, t1 ≠ t2 → ∀ p : P2,
    ¬ (openTriPt (q t1.1) (q t1.2.1) (q t1.2.2) p ∧ openTriPt (q t2.1) (q t2.2.1) (q t2.2.2) p)
  edge_le_one : ∀ e : Fin m × Fin m, (F.filter (fun t => e ∈ triEdges t)).card ≤ 1
  edge_bdry : ∀ e ∈ B,
    (F.filter (fun t => e ∈ triEdges t)).card = 1 ∧
    (F.filter (fun t => e.swap ∈ triEdges t)).card = 0
  edge_int : ∀ e : Fin m × Fin m, e ∉ B → e.swap ∉ B →
    (F.filter (fun t => e ∈ triEdges t)).card = (F.filter (fun t => e.swap ∈ triEdges t)).card

lemma valid_shoelace_sum {m : ℕ} {q : Fin m → P2} {B : Finset (Fin m × Fin m)}
    {F : Finset (Tri m)} (hV : IsValidTri q B F) (O : P2) :
    ∑ t ∈ F, det2 (q t.2.1 - q t.1) (q t.2.2 - q t.1) =
    ∑ e ∈ B, crossO O (q e.1) (q e.2) := by
  have ht_sum : ∀ t ∈ F, det2 (q t.2.1 - q t.1) (q t.2.2 - q t.1) =
      ∑ e ∈ triEdges t, crossO O (q e.1) (q e.2) := by
    intro t ht
    rcases tri_distinct_of_det2_pos (hV.orient t ht) with ⟨hab, hbc, hac⟩
    rw [sum_triEdges hab hbc hac, det2_eq_crossO_sum O]
  rw [Finset.sum_congr rfl ht_sum]
  have hdisj : (F : Set (Tri m)).PairwiseDisjoint triEdges := by
    intro t1 ht1 t2 ht2 hne
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro e he1 he2
    have hsub : ({t1, t2} : Finset (Tri m)) ⊆ F.filter (fun t => e ∈ triEdges t) := by
      intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨by assumption, by assumption⟩
    have h2 : 2 ≤ (F.filter (fun t => e ∈ triEdges t)).card := by
      rw [← Finset.card_pair hne]
      exact Finset.card_le_card hsub
    exact absurd (hV.edge_le_one e) (by omega)
  rw [← Finset.sum_biUnion hdisj]
  set allE := F.biUnion triEdges
  have hmem_allE : ∀ e, e ∈ allE ↔ 1 ≤ (F.filter (fun t => e ∈ triEdges t)).card := by
    intro e
    rw [Finset.one_le_card]
    simp only [allE, Finset.mem_biUnion, Finset.Nonempty, Finset.mem_filter]
  have hB_sub : B ⊆ allE := by
    intro e he
    rw [hmem_allE, (hV.edge_bdry e he).1]
  set intE := allE \ B
  have hunion : allE = B ∪ intE := (Finset.union_sdiff_of_subset hB_sub).symm
  rw [hunion, Finset.sum_union disjoint_sdiff_self_right]
  suffices hint0 : ∑ e ∈ intE, crossO O (q e.1) (q e.2) = 0 by linarith
  have hswap_mem : ∀ e, e ∈ intE ↔ e.swap ∈ intE := by
    intro e
    suffices hdir : ∀ x, x ∈ intE → x.swap ∈ intE by
      exact ⟨hdir e, fun h => by simpa using hdir e.swap h⟩
    intro x hx
    rcases Finset.mem_sdiff.mp hx with ⟨hx_all, hx_notB⟩
    have hx_swap_notB : x.swap ∉ B := by
      intro hswB
      have h0 := (hV.edge_bdry x.swap hswB).2
      have hsw2 : x.swap.swap = x := Prod.swap_swap x
      rw [hsw2] at h0
      have h1 := (hmem_allE x).mp hx_all
      omega
    rw [Finset.mem_sdiff]
    refine ⟨?_, hx_swap_notB⟩
    rw [hmem_allE, ← hV.edge_int x hx_notB hx_swap_notB]
    exact (hmem_allE x).mp hx_all
  have hsum_swap : ∑ e ∈ intE, crossO O (q e.1) (q e.2) =
      ∑ e ∈ intE, crossO O (q e.2) (q e.1) := by
    refine Finset.sum_equiv (Equiv.prodComm _ _) (fun e => ?_) (fun e _ => rfl)
    exact hswap_mem e
  have hsum_neg : ∑ e ∈ intE, crossO O (q e.2) (q e.1) = - ∑ e ∈ intE, crossO O (q e.1) (q e.2) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun e _ => crossO_swap O (q e.1) (q e.2))
  linarith

/-! ### Incremental `x`-Monotone Triangulation (`exists_initial_triangulation`) -/

lemma cramer_2d (A B C : P2) :
    det2 A B • C = det2 C B • A + det2 A C • B := by
  apply p2_ext
  · change det2 A B * C.ofLp 0 = det2 C B * A.ofLp 0 + det2 A C * B.ofLp 0
    dsimp [det2]; ring
  · change det2 A B * C.ofLp 1 = det2 C B * A.ofLp 1 + det2 A C * B.ofLp 1
    dsimp [det2]; ring

structure StageState {m : ℕ} (q : Fin m → P2) (r : ℕ) : Prop where
  exists_FB : ∃ (F : Finset (Tri m)) (B : Finset (Fin m × Fin m)),
    (∀ t ∈ F, t.1.1 < r ∧ t.2.1.1 < r ∧ t.2.2.1 < r) ∧
    (∀ e ∈ B, e.1.1 < r ∧ e.2.1 < r ∧ e.1 ≠ e.2) ∧
    IsValidTri q B F ∧
    (∀ w : Fin m, (B.filter (fun e => e.2 = w)).card = (B.filter (fun e => e.1 = w)).card ∧
      (B.filter (fun e => e.1 = w)).card ≤ 1) ∧
    (∀ e ∈ B, ∀ x : Fin m, x.1 < r → 0 ≤ det2 (q e.2 - q e.1) (q x - q e.1)) ∧
    2 * r = 2 + F.card + B.card ∧
    F.Nonempty

lemma stage_base {m : ℕ} (hm : 3 ≤ m) {q : Fin m → P2}
    (hq_nocol : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → det2 (q j - q i) (q k - q i) ≠ 0) :
    StageState q 3 := by
  let v0 : Fin m := ⟨0, by omega⟩
  let v1 : Fin m := ⟨1, by omega⟩
  let v2 : Fin m := ⟨2, by omega⟩
  have h01 : v0 ≠ v1 := by intro h; injection h; omega
  have h12 : v1 ≠ v2 := by intro h; injection h; omega
  have h02 : v0 ≠ v2 := by intro h; injection h; omega
  have build_single : ∀ (a b : Fin m), a.1 < 3 → b.1 < 3 → v0 < a → v0 < b → a ≠ b →
      (∀ x : Fin m, x.1 < 3 → x = v0 ∨ x = a ∨ x = b) →
      0 < det2 (q a - q v0) (q b - q v0) → StageState q 3 := by
    intro a b ha3 hb3 hv0a hv0b hab hcover hpos
    let t0 : Tri m := (v0, a, b)
    let F : Finset (Tri m) := {t0}
    let B : Finset (Fin m × Fin m) := {(v0, a), (a, b), (b, v0)}
    have hv0_ne_a : v0 ≠ a := hv0a.ne
    have hv0_ne_b : v0 ≠ b := hv0b.ne
    have he12 : (v0, a) ≠ (a, b) := by intro h; injection h with h' _; exact hv0_ne_a h'
    have he23 : (a, b) ≠ (b, v0) := by intro h; injection h with h' _; exact hab h'
    have he13 : (v0, a) ≠ (b, v0) := by intro h; injection h with h' _; exact hv0_ne_b h'
    have hB_card : B.card = 3 := by
      dsimp [B]
      rw [Finset.card_insert_of_notMem (by simp [he12, he13]), Finset.card_pair he23]
    have hB_eq_edges : triEdges t0 = B := rfl
    have hswap_not_B : ∀ e ∈ B, e.swap ∉ B := by
      intro e he
      simp only [B, Finset.mem_insert, Finset.mem_singleton] at he ⊢
      rcases he with rfl | rfl | rfl <;> simp only [Prod.swap, Prod.mk.injEq, not_or]
      · exact ⟨fun h => hv0_ne_a h.1.symm, fun h => hv0_ne_b h.2, fun h => hab h.1⟩
      · exact ⟨fun h => hv0_ne_b h.1.symm, fun h => hab h.1.symm, fun h => hv0_ne_a h.2.symm⟩
      · exact ⟨fun h => hab h.2.symm, fun h => hv0_ne_a h.1, fun h => hv0_ne_b h.1⟩
    have hfilt_card : ∀ e : Fin m × Fin m,
        (F.filter (fun t => e ∈ triEdges t)).card = if e ∈ B then 1 else 0 := by
      intro e
      dsimp [F]
      rw [Finset.filter_singleton, hB_eq_edges]
      split_ifs <;> simp
    refine ⟨⟨F, B, ?_, ?_, ?_, ?_, ?_, ?_, ⟨t0, Finset.mem_singleton_self t0⟩⟩⟩
    · intro t ht
      rw [Finset.mem_singleton.mp ht]
      exact ⟨by change 0 < 3; omega, ha3, hb3⟩
    · intro e he
      simp only [B, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl
      · exact ⟨by change 0 < 3; omega, ha3, hv0_ne_a⟩
      · exact ⟨ha3, hb3, hab⟩
      · exact ⟨hb3, by change 0 < 3; omega, hv0_ne_b.symm⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro t ht; rw [Finset.mem_singleton.mp ht]; exact ⟨hv0a, hv0b⟩
      · intro t ht; rw [Finset.mem_singleton.mp ht]; exact hpos
      · intro t1 ht1 t2 ht2 hne
        exfalso; exact hne ((Finset.mem_singleton.mp ht1).trans (Finset.mem_singleton.mp ht2).symm)
      · intro e; rw [hfilt_card]; split_ifs <;> omega
      · intro e he
        rw [hfilt_card, if_pos he, hfilt_card, if_neg (hswap_not_B e he)]
        exact ⟨rfl, rfl⟩
      · intro e he1 he2
        rw [hfilt_card, if_neg he1, hfilt_card, if_neg he2]
    · intro w
      dsimp only [B]
      rw [Finset.filter_insert, Finset.filter_insert, Finset.filter_singleton,
          Finset.filter_insert, Finset.filter_insert, Finset.filter_singleton]
      dsimp only
      by_cases hw0 : v0 = w
      · subst hw0
        have ha0 : a ≠ v0 := hv0_ne_a.symm
        have hb0 : b ≠ v0 := hv0_ne_b.symm
        simp [ha0, hb0]
      · by_cases hwa : a = w
        · subst hwa
          have h0a : v0 ≠ a := hv0_ne_a
          have hba : b ≠ a := hab.symm
          simp [h0a, hba]
        · by_cases hwb : b = w
          · subst hwb
            simp [hv0_ne_b, hab]
          · simp [hw0, hwa, hwb]
    · intro e he x hx3
      simp only [B, Finset.mem_insert, Finset.mem_singleton] at he
      rcases hcover x hx3 with rfl | rfl | rfl <;> rcases he with rfl | rfl | rfl <;>
        (dsimp [det2] at hpos ⊢; linarith)
    · rw [Finset.card_singleton, hB_card]
  have hdet_ne := hq_nocol v0 v1 v2 h01 h12 h02
  rcases lt_or_gt_of_ne hdet_ne with hneg | hpos
  · apply build_single v2 v1 (by change 2 < 3; omega) (by change 1 < 3; omega)
      (by change 0 < 2; omega) (by change 0 < 1; omega) h12.symm
    · intro x hx3
      rcases (by omega : x.1 = 0 ∨ x.1 = 2 ∨ x.1 = 1) with hx | hx | hx
      · left; ext; exact hx
      · right; left; ext; exact hx
      · right; right; ext; exact hx
    · dsimp [det2] at hneg ⊢; linarith
  · apply build_single v1 v2 (by change 1 < 3; omega) (by change 2 < 3; omega)
      (by change 0 < 1; omega) (by change 0 < 2; omega) h12
    · intro x hx3
      rcases (by omega : x.1 = 0 ∨ x.1 = 1 ∨ x.1 = 2) with hx | hx | hx
      · left; ext; exact hx
      · right; left; ext; exact hx
      · right; right; ext; exact hx
    · exact hpos

set_option maxHeartbeats 800000 in
lemma stage_step {m : ℕ} {q : Fin m → P2}
    (hq_x : ∀ i j : Fin m, i < j → (q i) 0 < (q j) 0)
    (hq_nocol : ∀ i j k : Fin m, i ≠ j → j ≠ k → i ≠ k → det2 (q j - q i) (q k - q i) ≠ 0)
    {r : ℕ} (hr3 : 3 ≤ r) (hrm : r + 1 ≤ m) (hS : StageState q r) :
    StageState q (r + 1) := by
  rcases hS.exists_FB with ⟨F, B, hF_sub, hB_sub, hV, hB_deg, hB_supp, heuler, hF_ne⟩
  set vr : Fin m := ⟨r, by omega⟩
  have hdx_pos : ∀ x : Fin m, x.1 < r → 0 < (q vr) 0 - (q x) 0 := by
    intro x hx
    exact sub_pos.mpr (hq_x x vr hx)
  let slp (x : Fin m) : ℝ := ((q x) 1 - (q vr) 1) / ((q x) 0 - (q vr) 0)
  have det2_vr_slope : ∀ a b : Fin m, a.1 < r → b.1 < r →
      det2 (q b - q a) (q vr - q a) =
      ((q vr) 0 - (q a) 0) * ((q vr) 0 - (q b) 0) * (slp b - slp a) := by
    intro a b ha hb
    have hda : (q a) 0 - (q vr) 0 ≠ 0 := (neg_pos.mp (by simpa using hdx_pos a ha)).ne
    have hdb : (q b) 0 - (q vr) 0 ≠ 0 := (neg_pos.mp (by simpa using hdx_pos b hb)).ne
    dsimp [det2, slp]
    field_simp [hda, hdb]
    ring
  have slp_inj : ∀ a b : Fin m, a.1 < r → b.1 < r → slp a = slp b → a = b := by
    intro a b ha hb hslp
    by_contra hab
    have hdet0 : det2 (q b - q a) (q vr - q a) = 0 := by
      rw [det2_vr_slope a b ha hb, hslp, sub_self, mul_zero]
    have hav : a ≠ vr := by intro h; have := congrArg Fin.val h; dsimp [vr] at this; omega
    have hbv : b ≠ vr := by intro h; have := congrArg Fin.val h; dsimp [vr] at this; omega
    exact hq_nocol a b vr hab hbv hav hdet0
  have hB_det_ne : ∀ e ∈ B, det2 (q e.2 - q e.1) (q vr - q e.1) ≠ 0 := by
    intro e he
    rcases hB_sub e he with ⟨h1, h2, hne⟩
    have h1v : e.1 ≠ vr := by intro h; have := congrArg Fin.val h; dsimp [vr] at this; omega
    have h2v : e.2 ≠ vr := by intro h; have := congrArg Fin.val h; dsimp [vr] at this; omega
    exact hq_nocol e.1 e.2 vr hne h2v h1v
  set B_vis := B.filter (fun e => det2 (q e.2 - q e.1) (q vr - q e.1) < 0)
  set B_keep := B.filter (fun e => 0 < det2 (q e.2 - q e.1) (q vr - q e.1))
  have hB_part : B = B_vis ∪ B_keep ∧ Disjoint B_vis B_keep := by
    constructor
    · ext e
      simp only [B_vis, B_keep, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro he
        rcases lt_or_gt_of_ne (hB_det_ne e he) with hlt | hgt
        · exact Or.inl ⟨he, hlt⟩
        · exact Or.inr ⟨he, hgt⟩
      · rintro (⟨he, _⟩ | ⟨he, _⟩) <;> exact he
    · rw [Finset.disjoint_left]
      intro e h1 h2
      have l1 := (Finset.mem_filter.mp h1).2
      have l2 := (Finset.mem_filter.mp h2).2
      linarith
  have hvis_slp : ∀ e ∈ B_vis, slp e.2 < slp e.1 := by
    intro e he
    rcases Finset.mem_filter.mp he with ⟨heB, hneg⟩
    rcases hB_sub e heB with ⟨h1, h2, _⟩
    rw [det2_vr_slope e.1 e.2 h1 h2] at hneg
    have hp : 0 < ((q vr) 0 - (q e.1) 0) * ((q vr) 0 - (q e.2) 0) :=
      mul_pos (hdx_pos e.1 h1) (hdx_pos e.2 h2)
    have : slp e.2 - slp e.1 < 0 := neg_of_mul_neg_right hneg hp.le
    linarith
  have hkeep_slp : ∀ e ∈ B_keep, slp e.1 < slp e.2 := by
    intro e he
    rcases Finset.mem_filter.mp he with ⟨heB, hpos⟩
    rcases hB_sub e heB with ⟨h1, h2, _⟩
    rw [det2_vr_slope e.1 e.2 h1 h2] at hpos
    have hp : 0 < ((q vr) 0 - (q e.1) 0) * ((q vr) 0 - (q e.2) 0) :=
      mul_pos (hdx_pos e.1 h1) (hdx_pos e.2 h2)
    have : 0 < slp e.2 - slp e.1 := pos_of_mul_pos_right hpos hp.le
    linarith
  -- B_keep.Nonempty and B_vis.Nonempty
  have hkeep_ne : B_keep.Nonempty := by
    have hshoe := valid_shoelace_sum hV (q vr)
    have hpos_F : 0 < ∑ t ∈ F, det2 (q t.2.1 - q t.1) (q t.2.2 - q t.1) :=
      Finset.sum_pos (fun t ht => hV.orient t ht) hF_ne
    have hcross_eq : ∀ e : Fin m × Fin m, crossO (q vr) (q e.1) (q e.2) = det2 (q e.2 - q e.1) (q vr - q e.1) := by
      intro e; dsimp [crossO, det2]; ring
    simp_rw [hcross_eq] at hshoe
    rw [hB_part.1, Finset.sum_union hB_part.2] at hshoe
    by_contra h_empty
    rw [Finset.not_nonempty_iff_eq_empty.mp h_empty, Finset.sum_empty, add_zero] at hshoe
    have hle0 : ∑ e ∈ B_vis, det2 (q e.2 - q e.1) (q vr - q e.1) ≤ 0 :=
      Finset.sum_nonpos (fun e he => (Finset.mem_filter.mp he).2.le)
    linarith
  have hvis_ne : B_vis.Nonempty := by
    have hbal_slp := sum_edge_diff_zero B (fun w => (hB_deg w).1) slp
    rw [hB_part.1, Finset.sum_union hB_part.2] at hbal_slp
    by_contra h_empty
    rw [Finset.not_nonempty_iff_eq_empty.mp h_empty, Finset.sum_empty, zero_add] at hbal_slp
    have hpos : 0 < ∑ e ∈ B_keep, (slp e.2 - slp e.1) :=
      Finset.sum_pos (fun e he => sub_pos.mpr (hkeep_slp e he)) hkeep_ne
    linarith
  -- Global slope extrema on S_lt := {x | x.1 < r}
  let S_lt : Finset (Fin m) := Finset.univ.filter (fun x => x.1 < r)
  have hS_lt_ne : S_lt.Nonempty := ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, show 0 < r by omega⟩⟩
  rcases S_lt.exists_max_image slp hS_lt_ne with ⟨w_top, hw_top_mem, hw_top_max⟩
  rcases S_lt.exists_min_image slp hS_lt_ne with ⟨w_bot, hw_bot_mem, hw_bot_min⟩
  have hw_top_lt : w_top.1 < r := (Finset.mem_filter.mp hw_top_mem).2
  have hw_bot_lt : w_bot.1 < r := (Finset.mem_filter.mp hw_bot_mem).2
  have htop_ne_bot : w_top ≠ w_bot := by
    intro heq
    let z0 : Fin m := ⟨0, by omega⟩
    let z1 : Fin m := ⟨1, by omega⟩
    have hz0 : z0 ∈ S_lt := Finset.mem_filter.mpr ⟨Finset.mem_univ _, show 0 < r by omega⟩
    have hz1 : z1 ∈ S_lt := Finset.mem_filter.mpr ⟨Finset.mem_univ _, show 1 < r by omega⟩
    have hle0 : slp z0 ≤ slp w_top := hw_top_max z0 hz0
    have hge0 : slp w_bot ≤ slp z0 := hw_bot_min z0 hz0
    have hle1 : slp z1 ≤ slp w_top := hw_top_max z1 hz1
    have hge1 : slp w_bot ≤ slp z1 := hw_bot_min z1 hz1
    rw [heq] at hle0 hle1
    have h01_slp : slp z0 = slp z1 := by linarith
    have hz01 : z0 = z1 := slp_inj z0 z1 (by change 0 < r; omega) (by change 1 < r; omega) h01_slp
    injection hz01; omega
  -- Helper: two edges in B sharing vertex w cannot be reverses of each other (since r ≥ 3)
  have hB_no_rev : ∀ u w : Fin m, (u, w) ∈ B → (w, u) ∉ B := by
    intro u w huw hwu
    have hcard := (hV.edge_bdry (u, w) huw).2
    have hcard' := (hV.edge_bdry (w, u) hwu).1
    dsimp [Prod.swap] at hcard
    omega
  -- Local transition keep → vis forces w = w_top; vis → keep forces w = w_bot
  have htrans_top : ∀ u w v : Fin m, (u, w) ∈ B_keep → (w, v) ∈ B_vis → w = w_top := by
    intro u w v huw hwv
    rcases Finset.mem_filter.mp huw with ⟨huwB, hdet_uw⟩
    rcases Finset.mem_filter.mp hwv with ⟨hwvB, hdet_wv⟩
    rcases hB_sub (u, w) huwB with ⟨hu_lt, hw_lt, hu_ne_w⟩
    rcases hB_sub (w, v) hwvB with ⟨_, hv_lt, hw_ne_v⟩
    have hu_ne_v : u ≠ v := fun h => hB_no_rev u w huwB (h ▸ hwvB)
    set A := q w - q u
    set Bv := q v - q w
    set C := q vr - q w
    have hAB_ge : 0 ≤ det2 A Bv := by
      have hid : det2 A Bv = det2 (q w - q u) (q v - q u) := by dsimp [A, Bv, det2]; ring
      rw [hid]
      exact hB_supp (u, w) huwB v hv_lt
    have hAB_ne : det2 A Bv ≠ 0 := by
      intro h0
      have hid : det2 (q w - q u) (q v - q u) = det2 A Bv := by dsimp [A, Bv, det2]; ring
      exact hq_nocol u w v hu_ne_w hw_ne_v hu_ne_v (hid.trans h0)
    have hAB_pos : 0 < det2 A Bv := lt_of_le_of_ne hAB_ge hAB_ne.symm
    have hAC_pos : 0 < det2 A C := by
      have hid : det2 A C = det2 (q w - q u) (q vr - q u) := by dsimp [A, C, det2]; ring
      rw [hid]; exact hdet_uw
    have hCB_pos : 0 < det2 C Bv := by
      have hid : det2 C Bv = -det2 (q v - q w) (q vr - q w) := by dsimp [C, Bv, det2]; ring
      rw [hid]; linarith
    have hall_le : ∀ x ∈ S_lt, slp x ≤ slp w := by
      intro x hxS
      have hx_lt : x.1 < r := (Finset.mem_filter.mp hxS).2
      have hAx : 0 ≤ det2 A (q x - q w) := by
        have hid : det2 A (q x - q w) = det2 (q w - q u) (q x - q u) := by dsimp [A, det2]; ring
        rw [hid]; exact hB_supp (u, w) huwB x hx_lt
      have hBx : 0 ≤ det2 Bv (q x - q w) := hB_supp (w, v) hwvB x hx_lt
      have hcram := cramer_2d A Bv C
      have hdet_cram : det2 A Bv * det2 C (q x - q w) =
          det2 C Bv * det2 A (q x - q w) + det2 A C * det2 Bv (q x - q w) := by
        have h1 : det2 (det2 A Bv • C) (q x - q w) =
            det2 (det2 C Bv • A + det2 A C • Bv) (q x - q w) := by rw [hcram]
        dsimp [det2] at h1 ⊢
        change (det2 A Bv * C.ofLp 0) * ((q x).ofLp 1 - (q w).ofLp 1) -
            (det2 A Bv * C.ofLp 1) * ((q x).ofLp 0 - (q w).ofLp 0) =
          (det2 C Bv * A.ofLp 0 + det2 A C * Bv.ofLp 0) * ((q x).ofLp 1 - (q w).ofLp 1) -
            (det2 C Bv * A.ofLp 1 + det2 A C * Bv.ofLp 1) * ((q x).ofLp 0 - (q w).ofLp 0) at h1
        dsimp [det2] at h1
        linarith [show (det2 A Bv * C.ofLp 0) * ((q x).ofLp 1 - (q w).ofLp 1) -
            (det2 A Bv * C.ofLp 1) * ((q x).ofLp 0 - (q w).ofLp 0) =
            (A.ofLp 0 * Bv.ofLp 1 - A.ofLp 1 * Bv.ofLp 0) *
              (C.ofLp 0 * ((q x).ofLp 1 - (q w).ofLp 1) - C.ofLp 1 * ((q x).ofLp 0 - (q w).ofLp 0)) by dsimp [det2]; ring,
          show (det2 C Bv * A.ofLp 0 + det2 A C * Bv.ofLp 0) * ((q x).ofLp 1 - (q w).ofLp 1) -
            (det2 C Bv * A.ofLp 1 + det2 A C * Bv.ofLp 1) * ((q x).ofLp 0 - (q w).ofLp 0) =
            (C.ofLp 0 * Bv.ofLp 1 - C.ofLp 1 * Bv.ofLp 0) *
              (A.ofLp 0 * ((q x).ofLp 1 - (q w).ofLp 1) - A.ofLp 1 * ((q x).ofLp 0 - (q w).ofLp 0)) +
            (A.ofLp 0 * C.ofLp 1 - A.ofLp 1 * C.ofLp 0) *
              (Bv.ofLp 0 * ((q x).ofLp 1 - (q w).ofLp 1) - Bv.ofLp 1 * ((q x).ofLp 0 - (q w).ofLp 0)) by dsimp [det2]; ring]
      have hCx_nn : 0 ≤ det2 C (q x - q w) :=
        nonneg_of_mul_nonneg_right (by nlinarith) hAB_pos
      have hCx_slp : det2 C (q x - q w) = ((q vr) 0 - (q w) 0) * ((q vr) 0 - (q x) 0) * (slp w - slp x) := by
        have hid : det2 C (q x - q w) = -det2 (q x - q w) (q vr - q w) := by dsimp [C, det2]; ring
        rw [hid, det2_vr_slope w x hw_lt hx_lt]; ring
      rw [hCx_slp] at hCx_nn
      have hp : 0 < ((q vr) 0 - (q w) 0) * ((q vr) 0 - (q x) 0) :=
        mul_pos (hdx_pos w hw_lt) (hdx_pos x hx_lt)
      have : 0 ≤ slp w - slp x := nonneg_of_mul_nonneg_right hCx_nn hp
      linarith
    have hw_S : w ∈ S_lt := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_lt⟩
    have hslp_eq : slp w = slp w_top := le_antisymm (hw_top_max w hw_S) (hall_le w_top hw_top_mem)
    exact slp_inj w w_top hw_lt hw_top_lt hslp_eq
  have htrans_bot : ∀ u w v : Fin m, (u, w) ∈ B_vis → (w, v) ∈ B_keep → w = w_bot := by
    intro u w v huw hwv
    rcases Finset.mem_filter.mp huw with ⟨huwB, hdet_uw⟩
    rcases Finset.mem_filter.mp hwv with ⟨hwvB, hdet_wv⟩
    rcases hB_sub (u, w) huwB with ⟨hu_lt, hw_lt, hu_ne_w⟩
    rcases hB_sub (w, v) hwvB with ⟨_, hv_lt, hw_ne_v⟩
    have hu_ne_v : u ≠ v := fun h => hB_no_rev u w huwB (h ▸ hwvB)
    set A := q w - q u
    set Bv := q v - q w
    set C := q w - q vr
    have hAB_ge : 0 ≤ det2 A Bv := by
      have hid : det2 A Bv = det2 (q w - q u) (q v - q u) := by dsimp [A, Bv, det2]; ring
      rw [hid]; exact hB_supp (u, w) huwB v hv_lt
    have hAB_ne : det2 A Bv ≠ 0 := by
      intro h0
      have hid : det2 (q w - q u) (q v - q u) = det2 A Bv := by dsimp [A, Bv, det2]; ring
      exact hq_nocol u w v hu_ne_w hw_ne_v hu_ne_v (hid.trans h0)
    have hAB_pos : 0 < det2 A Bv := lt_of_le_of_ne hAB_ge hAB_ne.symm
    have hAC_pos : 0 < det2 A C := by
      have hid : det2 A C = -det2 (q w - q u) (q vr - q u) := by dsimp [A, C, det2]; ring
      rw [hid]; linarith
    have hCB_pos : 0 < det2 C Bv := by
      have hid : det2 C Bv = det2 (q v - q w) (q vr - q w) := by dsimp [C, Bv, det2]; ring
      rw [hid]; exact hdet_wv
    have hall_ge : ∀ x ∈ S_lt, slp w ≤ slp x := by
      intro x hxS
      have hx_lt : x.1 < r := (Finset.mem_filter.mp hxS).2
      have hAx : 0 ≤ det2 A (q x - q w) := by
        have hid : det2 A (q x - q w) = det2 (q w - q u) (q x - q u) := by dsimp [A, det2]; ring
        rw [hid]; exact hB_supp (u, w) huwB x hx_lt
      have hBx : 0 ≤ det2 Bv (q x - q w) := hB_supp (w, v) hwvB x hx_lt
      have hdet_cram : det2 A Bv * det2 C (q x - q w) =
          det2 C Bv * det2 A (q x - q w) + det2 A C * det2 Bv (q x - q w) := by
        dsimp [det2]; ring
      have hCx_nn : 0 ≤ det2 C (q x - q w) :=
        nonneg_of_mul_nonneg_right (by nlinarith) hAB_pos
      have hCx_slp : det2 C (q x - q w) = ((q vr) 0 - (q w) 0) * ((q vr) 0 - (q x) 0) * (slp x - slp w) := by
        have hid : det2 C (q x - q w) = det2 (q x - q w) (q vr - q w) := by dsimp [C, det2]; ring
        rw [hid, det2_vr_slope w x hw_lt hx_lt]
      rw [hCx_slp] at hCx_nn
      have hp : 0 < ((q vr) 0 - (q w) 0) * ((q vr) 0 - (q x) 0) :=
        mul_pos (hdx_pos w hw_lt) (hdx_pos x hx_lt)
      have : 0 ≤ slp x - slp w := nonneg_of_mul_nonneg_right hCx_nn hp
      linarith
    have hw_S : w ∈ S_lt := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_lt⟩
    have hslp_eq : slp w = slp w_bot := le_antisymm (hall_ge w_bot hw_bot_mem) (hw_bot_min w hw_S)
    exact slp_inj w w_bot hw_lt hw_bot_lt hslp_eq
  -- Degree analysis on B_vis and B_keep
  let inV (w : Fin m) : ℕ := (B_vis.filter (fun e => e.2 = w)).card
  let outV (w : Fin m) : ℕ := (B_vis.filter (fun e => e.1 = w)).card
  let inK (w : Fin m) : ℕ := (B_keep.filter (fun e => e.2 = w)).card
  let outK (w : Fin m) : ℕ := (B_keep.filter (fun e => e.1 = w)).card
  have hin_sum : ∀ w : Fin m, inV w + inK w = (B.filter (fun e => e.2 = w)).card := by
    intro w
    dsimp [inV, inK]
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hB_part.2), ← Finset.filter_union, ← hB_part.1]
  have hout_sum : ∀ w : Fin m, outV w + outK w = (B.filter (fun e => e.1 = w)).card := by
    intro w
    dsimp [outV, outK]
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hB_part.2), ← Finset.filter_union, ← hB_part.1]
  have hdeg_le : ∀ w : Fin m, inV w + inK w = outV w + outK w ∧ outV w + outK w ≤ 1 := by
    intro w
    rw [hin_sum, hout_sum]
    exact hB_deg w
  have hnot_top : ∀ w : Fin m, w ≠ w_top → ¬ (inK w = 1 ∧ outV w = 1) := by
    intro w hw ⟨h1, h2⟩
    rcases Finset.card_eq_one.mp h1 with ⟨⟨u, w'⟩, huw⟩
    rcases Finset.card_eq_one.mp h2 with ⟨⟨w'', v⟩, hwv⟩
    have m1 : (u, w') ∈ B_keep.filter (fun e => e.2 = w) := huw ▸ Finset.mem_singleton_self _
    have m2 : (w'', v) ∈ B_vis.filter (fun e => e.1 = w) := hwv ▸ Finset.mem_singleton_self _
    rcases Finset.mem_filter.mp m1 with ⟨m1K, hw'⟩
    rcases Finset.mem_filter.mp m2 with ⟨m2V, hw''⟩
    dsimp at hw' hw''
    rw [hw'] at m1K
    rw [hw''] at m2V
    exact hw (htrans_top u w v m1K m2V)
  have hnot_bot : ∀ w : Fin m, w ≠ w_bot → ¬ (inV w = 1 ∧ outK w = 1) := by
    intro w hw ⟨h1, h2⟩
    rcases Finset.card_eq_one.mp h1 with ⟨⟨u, w'⟩, huw⟩
    rcases Finset.card_eq_one.mp h2 with ⟨⟨w'', v⟩, hwv⟩
    have m1 : (u, w') ∈ B_vis.filter (fun e => e.2 = w) := huw ▸ Finset.mem_singleton_self _
    have m2 : (w'', v) ∈ B_keep.filter (fun e => e.1 = w) := hwv ▸ Finset.mem_singleton_self _
    rcases Finset.mem_filter.mp m1 with ⟨m1V, hw'⟩
    rcases Finset.mem_filter.mp m2 with ⟨m2K, hw''⟩
    dsimp at hw' hw''
    rw [hw'] at m1V
    rw [hw''] at m2K
    exact hw (htrans_bot u w v m1V m2K)
  have hother_eq : ∀ w : Fin m, w ≠ w_top → w ≠ w_bot → inV w = outV w ∧ inK w = outK w := by
    intro w h1 h2
    have hd := hdeg_le w
    have nt := hnot_top w h1
    have nb := hnot_bot w h2
    omega
  have hnot_all_eq : ¬ (∀ w : Fin m, inV w = outV w) := by
    intro hall
    have hsum0 := sum_edge_diff_zero B_vis hall slp
    have hneg : ∑ e ∈ B_vis, (slp e.2 - slp e.1) < 0 :=
      Finset.sum_neg (fun e he => sub_neg.mpr (hvis_slp e he)) hvis_ne
    linarith
  have hsum_inV : ∑ w : Fin m, inV w = B_vis.card := by
    dsimp [inV]
    exact Finset.card_eq_sum_card_fiberwise (f := fun e : Fin m × Fin m => e.2)
      (fun _ _ => Finset.mem_univ _) |>.symm
  have hsum_outV : ∑ w : Fin m, outV w = B_vis.card := by
    dsimp [outV]
    exact Finset.card_eq_sum_card_fiberwise (f := fun e : Fin m × Fin m => e.1)
      (fun _ _ => Finset.mem_univ _) |>.symm
  have htop_bot_deg :
      inV w_top = 0 ∧ outV w_top = 1 ∧ inK w_top = 1 ∧ outK w_top = 0 ∧
      inV w_bot = 1 ∧ outV w_bot = 0 ∧ inK w_bot = 0 ∧ outK w_bot = 1 := by
    have hd_top := hdeg_le w_top
    have nb_top := hnot_bot w_top htop_ne_bot
    have hd_bot := hdeg_le w_bot
    have nt_bot := hnot_top w_bot htop_ne_bot.symm
    -- Sum of (inV w - outV w) in ℤ is 0, and equals (inV w_top - outV w_top) + (inV w_bot - outV w_bot)
    have hdiff_z : ∑ w : Fin m, ((inV w : ℤ) - (outV w : ℤ)) = 0 := by
      rw [Finset.sum_sub_distrib]
      have h1 : ∑ w : Fin m, (inV w : ℤ) = (B_vis.card : ℤ) := by exact_mod_cast hsum_inV
      have h2 : ∑ w : Fin m, (outV w : ℤ) = (B_vis.card : ℤ) := by exact_mod_cast hsum_outV
      linarith
    have hrest_z : ∑ w ∈ (Finset.univ \ {w_top, w_bot}), ((inV w : ℤ) - (outV w : ℤ)) = 0 := by
      refine Finset.sum_eq_zero (fun w hw => ?_)
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, not_or] at hw
      rw [(hother_eq w hw.1 hw.2).1, sub_self]
    have hpair_sub : ({w_top, w_bot} : Finset (Fin m)) ⊆ Finset.univ := fun _ _ => Finset.mem_univ _
    rw [← Finset.union_sdiff_of_subset hpair_sub, Finset.sum_union disjoint_sdiff_self_right,
      hrest_z, add_zero, Finset.sum_pair htop_ne_bot] at hdiff_z
    by_cases htop_eq : inV w_top = outV w_top
    · exfalso
      apply hnot_all_eq
      intro w
      by_cases hwt : w = w_top
      · subst hwt; exact htop_eq
      · by_cases hwb : w = w_bot
        · subst hwb; omega
        · exact (hother_eq w hwt hwb).1
    · omega
  rcases htop_bot_deg with ⟨hinV_top, houtV_top, hinK_top, houtK_top, hinV_bot, houtV_bot, hinK_bot, houtK_bot⟩
  -- Construct F' and B'
  let mkTri (e : Fin m × Fin m) : Tri m := canonTri e.2 e.1 vr
  let F_new : Finset (Tri m) := B_vis.image mkTri
  let F' : Finset (Tri m) := F ∪ F_new
  let B' : Finset (Fin m × Fin m) := insert (w_top, vr) (insert (vr, w_bot) B_keep)
  -- Properties of mkTri on B_vis
  have hmk_orient : ∀ e ∈ B_vis, 0 < det2 (q (mkTri e).2.1 - q (mkTri e).1) (q (mkTri e).2.2 - q (mkTri e).1) := by
    intro e he
    dsimp [mkTri]
    rw [canonTri_det2]
    have hneg := (Finset.mem_filter.mp he).2
    dsimp [det2] at hneg ⊢; linarith
  have hmk_canon : ∀ e ∈ B_vis, (mkTri e).1 < (mkTri e).2.1 ∧ (mkTri e).1 < (mkTri e).2.2 := by
    intro e he
    rcases hB_sub e (Finset.mem_filter.mp he).1 with ⟨h1, h2, hne⟩
    have h1v : e.1 ≠ vr := by intro h; have := congrArg Fin.val h; dsimp [vr] at this; omega
    have h2v : e.2 ≠ vr := by intro h; have := congrArg Fin.val h; dsimp [vr] at this; omega
    exact canonTri_canon hne.symm h1v h2v
  have hmk_has_vr : ∀ e ∈ B_vis, (mkTri e).1 = vr ∨ (mkTri e).2.1 = vr ∨ (mkTri e).2.2 = vr := by
    intro e _
    dsimp [mkTri, canonTri]
    split_ifs <;> simp
  have hF_disj_Fnew : Disjoint F F_new := by
    rw [Finset.disjoint_left]
    intro t htF htN
    rcases Finset.mem_image.mp htN with ⟨e, he, rfl⟩
    rcases hF_sub _ htF with ⟨h1, h2, h3⟩
    rcases hmk_has_vr e he with h | h | h
    · rw [h] at h1; dsimp [vr] at h1; omega
    · rw [h] at h2; dsimp [vr] at h2; omega
    · rw [h] at h3; dsimp [vr] at h3; omega
  have hmk_inj : Set.InjOn mkTri B_vis := by
    intro e1 he1 e2 he2 heq
    have hedges : triEdges (mkTri e1) = triEdges (mkTri e2) := by rw [heq]
    dsimp [mkTri] at hedges
    rw [canonTri_edges, canonTri_edges] at hedges
    rcases hB_sub e1 (Finset.mem_filter.mp he1).1 with ⟨h11, h12, _⟩
    rcases hB_sub e2 (Finset.mem_filter.mp he2).1 with ⟨h21, h22, _⟩
    have hmem : (e1.2, e1.1) ∈ ({(e2.2, e2.1), (e2.1, vr), (vr, e2.2)} : Finset _) := by
      rw [← hedges]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨hA, hB⟩ | ⟨_, hB⟩ | ⟨hA, _⟩
    · exact Prod.ext hB hA
    · rw [hB] at h11; dsimp [vr] at h11; omega
    · rw [hA] at h12; dsimp [vr] at h12; omega
  -- Supporting property of the two new boundary edges (w_top, vr) and (vr, w_bot)
  have hsupp_top : ∀ x : Fin m, x.1 < r + 1 → 0 ≤ det2 (q vr - q w_top) (q x - q w_top) := by
    intro x hx
    rcases eq_or_lt_of_le (by omega : x.1 ≤ r) with hxr | hx_lt
    · have : x = vr := Fin.ext hxr
      subst this; dsimp [det2]; ring_nf; exact le_rfl
    · have hxS : x ∈ S_lt := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx_lt⟩
      have hslp_le : slp x ≤ slp w_top := hw_top_max x hxS
      have hid : det2 (q vr - q w_top) (q x - q w_top) = -det2 (q x - q w_top) (q vr - q w_top) := by
        dsimp [det2]; ring
      rw [hid, det2_vr_slope w_top x hw_top_lt hx_lt]
      have hp : 0 ≤ ((q vr) 0 - (q w_top) 0) * ((q vr) 0 - (q x) 0) :=
        mul_nonneg (hdx_pos w_top hw_top_lt).le (hdx_pos x hx_lt).le
      have : 0 ≤ slp w_top - slp x := by linarith
      nlinarith
  have hsupp_bot : ∀ x : Fin m, x.1 < r + 1 → 0 ≤ det2 (q w_bot - q vr) (q x - q vr) := by
    intro x hx
    rcases eq_or_lt_of_le (by omega : x.1 ≤ r) with hxr | hx_lt
    · have : x = vr := Fin.ext hxr
      subst this; simp [det2]
    · have hxS : x ∈ S_lt := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx_lt⟩
      have hslp_ge : slp w_bot ≤ slp x := hw_bot_min x hxS
      have hid : det2 (q w_bot - q vr) (q x - q vr) = det2 (q x - q w_bot) (q vr - q w_bot) := by
        dsimp [det2]; ring
      rw [hid, det2_vr_slope w_bot x hw_bot_lt hx_lt]
      have hp : 0 ≤ ((q vr) 0 - (q w_bot) 0) * ((q vr) 0 - (q x) 0) :=
        mul_nonneg (hdx_pos w_bot hw_bot_lt).le (hdx_pos x hx_lt).le
      have : 0 ≤ slp x - slp w_bot := by linarith
      nlinarith
  -- Disjointness of new open triangles from F and from each other
  have hdisj_old_new : ∀ t1 ∈ F, ∀ e ∈ B_vis, ∀ p : P2,
      ¬ (openTriPt (q t1.1) (q t1.2.1) (q t1.2.2) p ∧
         openTriPt (q (mkTri e).1) (q (mkTri e).2.1) (q (mkTri e).2.2) p) := by
    intro t1 ht1 e he p ⟨hp1, hp2⟩
    dsimp [mkTri] at hp2
    rw [canonTri_open] at hp2
    have hside_neg : det2 (q e.2 - q e.1) (p - q e.1) < 0 := by
      have h1 := hp2.1
      dsimp [det2] at h1 ⊢; linarith
    rcases openTriPt_barycentric (hV.orient t1 ht1) hp1 with ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩
    rcases hF_sub t1 ht1 with ⟨hx1, hx2, hx3⟩
    have heB := (Finset.mem_filter.mp he).1
    have s1 := hB_supp e heB t1.1 hx1
    have s2 := hB_supp e heB t1.2.1 hx2
    have s3 := hB_supp e heB t1.2.2 hx3
    have hid : det2 (q e.2 - q e.1) ((α • q t1.1 + β • q t1.2.1 + γ • q t1.2.2) - q e.1) =
        α * det2 (q e.2 - q e.1) (q t1.1 - q e.1) +
        β * det2 (q e.2 - q e.1) (q t1.2.1 - q e.1) +
        γ * det2 (q e.2 - q e.1) (q t1.2.2 - q e.1) := by
      dsimp [det2]
      change ((q e.2).ofLp 0 - (q e.1).ofLp 0) *
          ((α * (q t1.1).ofLp 1 + β * (q t1.2.1).ofLp 1 + γ * (q t1.2.2).ofLp 1) - (q e.1).ofLp 1) -
        ((q e.2).ofLp 1 - (q e.1).ofLp 1) *
          ((α * (q t1.1).ofLp 0 + β * (q t1.2.1).ofLp 0 + γ * (q t1.2.2).ofLp 0) - (q e.1).ofLp 0) = _
      have hγ_eq : γ = 1 - α - β := by linarith
      rw [hγ_eq]
      ring
    rw [hid] at hside_neg
    have h_nn : 0 ≤ α * det2 (q e.2 - q e.1) (q t1.1 - q e.1) +
        β * det2 (q e.2 - q e.1) (q t1.2.1 - q e.1) +
        γ * det2 (q e.2 - q e.1) (q t1.2.2 - q e.1) :=
      add_nonneg (add_nonneg (mul_nonneg hα.le s1) (mul_nonneg hβ.le s2)) (mul_nonneg hγ.le s3)
    linarith
  have hdisj_new_new : ∀ e1 ∈ B_vis, ∀ e2 ∈ B_vis, e1 ≠ e2 → ∀ p : P2,
      ¬ (openTriPt (q (mkTri e1).1) (q (mkTri e1).2.1) (q (mkTri e1).2.2) p ∧
         openTriPt (q (mkTri e2).1) (q (mkTri e2).2.1) (q (mkTri e2).2.2) p) := by
    intro e1 he1 e2 he2 hne p ⟨hp1, hp2⟩
    dsimp [mkTri] at hp1 hp2
    rw [canonTri_open] at hp1 hp2
    have ho1 : 0 < det2 (q e1.1 - q e1.2) (q vr - q e1.2) := by
      have := (Finset.mem_filter.mp he1).2; dsimp [det2] at this ⊢; linarith
    have ho2 : 0 < det2 (q e2.1 - q e2.2) (q vr - q e2.2) := by
      have := (Finset.mem_filter.mp he2).2; dsimp [det2] at this ⊢; linarith
    rcases openTriPt_barycentric ho1 hp1 with ⟨α1, β1, γ1, hα1, hβ1, hγ1, hsum1, hp_eq1⟩
    rcases openTriPt_barycentric ho2 hp2 with ⟨α2, β2, γ2, hα2, hβ2, hγ2, hsum2, hp_eq2⟩
    set t1 := α1 + β1
    set t2 := α2 + β2
    have ht1_pos : 0 < t1 := by dsimp [t1]; linarith
    have ht2_pos : 0 < t2 := by dsimp [t2]; linarith
    set p1 : P2 := (α1 / t1) • q e1.2 + (β1 / t1) • q e1.1
    set p2 : P2 := (α2 / t2) • q e2.2 + (β2 / t2) • q e2.1
    have hray1 : p - q vr = t1 • (p1 - q vr) := by
      rw [hp_eq1]
      apply p2_ext
      · change (α1 * (q e1.2).ofLp 0 + β1 * (q e1.1).ofLp 0 + γ1 * (q vr).ofLp 0) - (q vr).ofLp 0 =
          t1 * (((α1 / t1) * (q e1.2).ofLp 0 + (β1 / t1) * (q e1.1).ofLp 0) - (q vr).ofLp 0)
        have hγ1_eq : γ1 = 1 - t1 := by dsimp [t1]; linarith
        rw [hγ1_eq]; field_simp [ht1_pos.ne']; ring
      · change (α1 * (q e1.2).ofLp 1 + β1 * (q e1.1).ofLp 1 + γ1 * (q vr).ofLp 1) - (q vr).ofLp 1 =
          t1 * (((α1 / t1) * (q e1.2).ofLp 1 + (β1 / t1) * (q e1.1).ofLp 1) - (q vr).ofLp 1)
        have hγ1_eq : γ1 = 1 - t1 := by dsimp [t1]; linarith
        rw [hγ1_eq]; field_simp [ht1_pos.ne']; ring
    have hray2 : p - q vr = t2 • (p2 - q vr) := by
      rw [hp_eq2]
      apply p2_ext
      · change (α2 * (q e2.2).ofLp 0 + β2 * (q e2.1).ofLp 0 + γ2 * (q vr).ofLp 0) - (q vr).ofLp 0 =
          t2 * (((α2 / t2) * (q e2.2).ofLp 0 + (β2 / t2) * (q e2.1).ofLp 0) - (q vr).ofLp 0)
        have hγ2_eq : γ2 = 1 - t2 := by dsimp [t2]; linarith
        rw [hγ2_eq]; field_simp [ht2_pos.ne']; ring
      · change (α2 * (q e2.2).ofLp 1 + β2 * (q e2.1).ofLp 1 + γ2 * (q vr).ofLp 1) - (q vr).ofLp 1 =
          t2 * (((α2 / t2) * (q e2.2).ofLp 1 + (β2 / t2) * (q e2.1).ofLp 1) - (q vr).ofLp 1)
        have hγ2_eq : γ2 = 1 - t2 := by dsimp [t2]; linarith
        rw [hγ2_eq]; field_simp [ht2_pos.ne']; ring
    have he1B := (Finset.mem_filter.mp he1).1
    have he2B := (Finset.mem_filter.mp he2).1
    rcases hB_sub e1 he1B with ⟨he1_1, he1_2, he1_ne⟩
    rcases hB_sub e2 he2B with ⟨he2_1, he2_2, he2_ne⟩
    -- Prove t1 = t2 by testing p2 against e1 and p1 against e2
    have hp1_on_e1 : det2 (q e1.2 - q e1.1) (p1 - q e1.1) = 0 := by
      dsimp [p1, det2]
      change ((q e1.2).ofLp 0 - (q e1.1).ofLp 0) *
          (((α1 / t1) * (q e1.2).ofLp 1 + (β1 / t1) * (q e1.1).ofLp 1) - (q e1.1).ofLp 1) -
        ((q e1.2).ofLp 1 - (q e1.1).ofLp 1) *
          (((α1 / t1) * (q e1.2).ofLp 0 + (β1 / t1) * (q e1.1).ofLp 0) - (q e1.1).ofLp 0) = 0
      have h_ab : α1 + β1 = t1 := rfl
      field_simp [ht1_pos.ne']
      linear_combination ((q e1.2).ofLp 0 - (q e1.1).ofLp 0) * (q e1.1).ofLp 1 * h_ab -
        ((q e1.2).ofLp 1 - (q e1.1).ofLp 1) * (q e1.1).ofLp 0 * h_ab
    have hp2_on_e2 : det2 (q e2.2 - q e2.1) (p2 - q e2.1) = 0 := by
      dsimp [p2, det2]
      change ((q e2.2).ofLp 0 - (q e2.1).ofLp 0) *
          (((α2 / t2) * (q e2.2).ofLp 1 + (β2 / t2) * (q e2.1).ofLp 1) - (q e2.1).ofLp 1) -
        ((q e2.2).ofLp 1 - (q e2.1).ofLp 1) *
          (((α2 / t2) * (q e2.2).ofLp 0 + (β2 / t2) * (q e2.1).ofLp 0) - (q e2.1).ofLp 0) = 0
      have h_ab : α2 + β2 = t2 := rfl
      field_simp [ht2_pos.ne']
      linear_combination ((q e2.2).ofLp 0 - (q e2.1).ofLp 0) * (q e2.1).ofLp 1 * h_ab -
        ((q e2.2).ofLp 1 - (q e2.1).ofLp 1) * (q e2.1).ofLp 0 * h_ab
    have hp2_supp_e1 : det2 (q e1.2 - q e1.1) (p2 - q e1.1) =
        (α2 / t2) * det2 (q e1.2 - q e1.1) (q e2.2 - q e1.1) +
        (β2 / t2) * det2 (q e1.2 - q e1.1) (q e2.1 - q e1.1) := by
      dsimp [p2, det2]
      change ((q e1.2).ofLp 0 - (q e1.1).ofLp 0) *
          (((α2 / t2) * (q e2.2).ofLp 1 + (β2 / t2) * (q e2.1).ofLp 1) - (q e1.1).ofLp 1) -
        ((q e1.2).ofLp 1 - (q e1.1).ofLp 1) *
          (((α2 / t2) * (q e2.2).ofLp 0 + (β2 / t2) * (q e2.1).ofLp 0) - (q e1.1).ofLp 0) = _
      have h_ab : α2 + β2 = t2 := rfl
      field_simp [ht2_pos.ne']
      linear_combination ((q e1.2).ofLp 0 - (q e1.1).ofLp 0) * (q e1.1).ofLp 1 * h_ab -
        ((q e1.2).ofLp 1 - (q e1.1).ofLp 1) * (q e1.1).ofLp 0 * h_ab
    have hp1_supp_e2 : det2 (q e2.2 - q e2.1) (p1 - q e2.1) =
        (α1 / t1) * det2 (q e2.2 - q e2.1) (q e1.2 - q e2.1) +
        (β1 / t1) * det2 (q e2.2 - q e2.1) (q e1.1 - q e2.1) := by
      dsimp [p1, det2]
      change ((q e2.2).ofLp 0 - (q e2.1).ofLp 0) *
          (((α1 / t1) * (q e1.2).ofLp 1 + (β1 / t1) * (q e1.1).ofLp 1) - (q e2.1).ofLp 1) -
        ((q e2.2).ofLp 1 - (q e2.1).ofLp 1) *
          (((α1 / t1) * (q e1.2).ofLp 0 + (β1 / t1) * (q e1.1).ofLp 0) - (q e2.1).ofLp 0) = _
      have h_ab : α1 + β1 = t1 := rfl
      field_simp [ht1_pos.ne']
      linear_combination ((q e2.2).ofLp 0 - (q e2.1).ofLp 0) * (q e2.1).ofLp 1 * h_ab -
        ((q e2.2).ofLp 1 - (q e2.1).ofLp 1) * (q e2.1).ofLp 0 * h_ab
    have hp2_ge0 : 0 ≤ det2 (q e1.2 - q e1.1) (p2 - q e1.1) := by
      rw [hp2_supp_e1]
      exact add_nonneg (mul_nonneg (div_nonneg hα2.le ht2_pos.le) (hB_supp e1 he1B e2.2 he2_2))
        (mul_nonneg (div_nonneg hβ2.le ht2_pos.le) (hB_supp e1 he1B e2.1 he2_1))
    have hp1_ge0 : 0 ≤ det2 (q e2.2 - q e2.1) (p1 - q e2.1) := by
      rw [hp1_supp_e2]
      exact add_nonneg (mul_nonneg (div_nonneg hα1.le ht1_pos.le) (hB_supp e2 he2B e1.2 he1_2))
        (mul_nonneg (div_nonneg hβ1.le ht1_pos.le) (hB_supp e2 he2B e1.1 he1_1))
    have hray_eq : t1 • (p1 - q vr) = t2 • (p2 - q vr) := hray1.symm.trans hray2
    have ht_eq : t1 = t2 := by
      have h1 : t2 * det2 (q e1.2 - q e1.1) (p2 - q e1.1) =
          (t2 - t1) * det2 (q e1.2 - q e1.1) (q vr - q e1.1) + t1 * det2 (q e1.2 - q e1.1) (p1 - q e1.1) := by
        have h0 := congrArg (fun v : P2 => v.ofLp 0) hray_eq
        have h1' := congrArg (fun v : P2 => v.ofLp 1) hray_eq
        change t1 * (p1.ofLp 0 - (q vr).ofLp 0) = t2 * (p2.ofLp 0 - (q vr).ofLp 0) at h0
        change t1 * (p1.ofLp 1 - (q vr).ofLp 1) = t2 * (p2.ofLp 1 - (q vr).ofLp 1) at h1'
        dsimp [det2]
        linear_combination -((q e1.2).ofLp 0 - (q e1.1).ofLp 0) * h1' + ((q e1.2).ofLp 1 - (q e1.1).ofLp 1) * h0
      have h2 : t1 * det2 (q e2.2 - q e2.1) (p1 - q e2.1) =
          (t1 - t2) * det2 (q e2.2 - q e2.1) (q vr - q e2.1) + t2 * det2 (q e2.2 - q e2.1) (p2 - q e2.1) := by
        have h0 := congrArg (fun v : P2 => v.ofLp 0) hray_eq
        have h1' := congrArg (fun v : P2 => v.ofLp 1) hray_eq
        change t1 * (p1.ofLp 0 - (q vr).ofLp 0) = t2 * (p2.ofLp 0 - (q vr).ofLp 0) at h0
        change t1 * (p1.ofLp 1 - (q vr).ofLp 1) = t2 * (p2.ofLp 1 - (q vr).ofLp 1) at h1'
        dsimp [det2]
        linear_combination ((q e2.2).ofLp 0 - (q e2.1).ofLp 0) * h1' - ((q e2.2).ofLp 1 - (q e2.1).ofLp 1) * h0
      rw [hp1_on_e1, mul_zero, add_zero] at h1
      rw [hp2_on_e2, mul_zero, add_zero] at h2
      have hvis1 := (Finset.mem_filter.mp he1).2
      have hvis2 := (Finset.mem_filter.mp he2).2
      have hnn1 : 0 ≤ det2 (q e1.2 - q e1.1) (q vr - q e1.1) * (t2 - t1) := by
        rw [mul_comm, ← h1]; exact mul_nonneg ht2_pos.le hp2_ge0
      have hnn2 : 0 ≤ det2 (q e2.2 - q e2.1) (q vr - q e2.1) * (t1 - t2) := by
        rw [mul_comm, ← h2]; exact mul_nonneg ht1_pos.le hp1_ge0
      have hle1 : t2 - t1 ≤ 0 := nonpos_of_mul_nonneg_right hnn1 hvis1
      have hle2 : t1 - t2 ≤ 0 := nonpos_of_mul_nonneg_right hnn2 hvis2
      linarith
    have hp12_eq : p1 = p2 := by
      rw [ht_eq] at hray_eq
      have := smul_right_injective P2 ht2_pos.ne' hray_eq
      exact sub_left_injective this
    rw [← hp12_eq, hp1_on_e1] at hp2_supp_e1
    have hw_a2_pos : 0 < α2 / t2 := div_pos hα2 ht2_pos
    have hw_b2_pos : 0 < β2 / t2 := div_pos hβ2 ht2_pos
    have hs_22 := hB_supp e1 he1B e2.2 he2_2
    have hs_21 := hB_supp e1 he1B e2.1 he2_1
    have ht1_nn := mul_nonneg hw_a2_pos.le hs_22
    have ht2_nn := mul_nonneg hw_b2_pos.le hs_21
    have hd_22 : det2 (q e1.2 - q e1.1) (q e2.2 - q e1.1) = 0 := by
      have : (α2 / t2) * det2 (q e1.2 - q e1.1) (q e2.2 - q e1.1) = 0 :=
        le_antisymm (by linarith) ht1_nn
      exact (mul_eq_zero.mp this).resolve_left hw_a2_pos.ne'
    have hd_21 : det2 (q e1.2 - q e1.1) (q e2.1 - q e1.1) = 0 := by
      have : (β2 / t2) * det2 (q e1.2 - q e1.1) (q e2.1 - q e1.1) = 0 :=
        le_antisymm (by linarith) ht2_nn
      exact (mul_eq_zero.mp this).resolve_left hw_b2_pos.ne'
    have m22 : e2.2 = e1.1 ∨ e2.2 = e1.2 := by
      by_contra h
      rcases not_or.mp h with ⟨n1, n2⟩
      exact hq_nocol e1.1 e1.2 e2.2 he1_ne (Ne.symm n2) (Ne.symm n1) hd_22
    have m21 : e2.1 = e1.1 ∨ e2.1 = e1.2 := by
      by_contra h
      rcases not_or.mp h with ⟨n1, n2⟩
      exact hq_nocol e1.1 e1.2 e2.1 he1_ne (Ne.symm n2) (Ne.symm n1) hd_21
    have hslp1 := hvis_slp e1 he1
    have hslp2 := hvis_slp e2 he2
    rcases m21 with hA | hA <;> rcases m22 with hB | hB
    · exact he2_ne (hA.trans hB.symm)
    · exact hne (Prod.ext hA.symm hB.symm)
    · rw [hA, hB] at hslp2; linarith
    · exact he2_ne (hA.trans hB.symm)
  -- Half-edge count in F_new: for any pair d = (u, v), count in F_new!
  have hcard_Fnew : ∀ d : Fin m × Fin m,
      (F_new.filter (fun t => d ∈ triEdges t)).card =
      if d.1.1 < r ∧ d.2.1 < r then (if d.swap ∈ B_vis then 1 else 0)
      else if d.2 = vr then outV d.1
      else if d.1 = vr then inV d.2
      else 0 := by
    intro ⟨u, v⟩
    dsimp [F_new]
    rw [Finset.filter_image, Finset.card_image_of_injOn (hmk_inj.mono (Finset.filter_subset _ _))]
    have hmem_edges : ∀ e ∈ B_vis,
        (u, v) ∈ triEdges (mkTri e) ↔ (u = e.2 ∧ v = e.1) ∨ (u = e.1 ∧ v = vr) ∨ (u = vr ∧ v = e.2) := by
      intro e _
      dsimp [mkTri]
      rw [canonTri_edges]
      simp [Prod.mk.injEq]
    by_cases huv_lt : u.1 < r ∧ v.1 < r
    · rw [if_pos huv_lt]
      have huv_vr1 : v ≠ vr := by intro h; rw [h] at huv_lt; dsimp [vr] at huv_lt; omega
      have huv_vr2 : u ≠ vr := by intro h; rw [h] at huv_lt; dsimp [vr] at huv_lt; omega
      have hfilt_eq : B_vis.filter (fun e => (u, v) ∈ triEdges (mkTri e)) =
          if (v, u) ∈ B_vis then {(v, u)} else ∅ := by
        ext ⟨a, b⟩
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨habV, hmem⟩
          rw [hmem_edges (a, b) habV] at hmem
          rcases hmem with ⟨rfl, rfl⟩ | ⟨_, h⟩ | ⟨h, _⟩
          · rw [if_pos habV]; exact Finset.mem_singleton_self _
          · exact absurd h huv_vr1
          · exact absurd h huv_vr2
        · intro h
          split_ifs at h with hvu
          · rw [Finset.mem_singleton.mp h]
            exact ⟨hvu, (hmem_edges (v, u) hvu).mpr (Or.inl ⟨rfl, rfl⟩)⟩
          · exact absurd h (Finset.notMem_empty _)
      rw [hfilt_eq]
      split_ifs <;> simp
    · rw [if_neg huv_lt]
      by_cases hv_vr : v = vr
      · rw [if_pos hv_vr]
        subst hv_vr
        by_cases hu_vr : u = vr
        · subst hu_vr
          have h1 : (B_vis.filter (fun e => (vr, vr) ∈ triEdges (mkTri e))) = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro e hm
            rcases Finset.mem_filter.mp hm with ⟨he, hmem⟩
            rcases hB_sub e (Finset.mem_filter.mp he).1 with ⟨h1, h2, _⟩
            rw [hmem_edges e he] at hmem
            rcases hmem with ⟨_, h⟩ | ⟨h, _⟩ | ⟨_, h⟩
            · rw [← h] at h1; dsimp [vr] at h1; omega
            · rw [← h] at h1; dsimp [vr] at h1; omega
            · rw [← h] at h2; dsimp [vr] at h2; omega
          have h2 : outV vr = 0 := by
            dsimp [outV]; rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
            intro e he
            rcases Finset.mem_filter.mp he with ⟨heV, he1⟩
            have := (hB_sub e (Finset.mem_filter.mp heV).1).1
            rw [he1] at this; dsimp [vr] at this; omega
          rw [h1, Finset.card_empty, h2]
        · dsimp [outV]
          congr 1; ext e
          simp only [Finset.mem_filter]
          refine and_congr_right (fun he => ?_)
          rw [hmem_edges e he]
          rcases hB_sub e (Finset.mem_filter.mp he).1 with ⟨h1, h2, _⟩
          have ne1 : e.1 ≠ vr := by intro h; rw [h] at h1; dsimp [vr] at h1; omega
          have ne2 : e.2 ≠ vr := by intro h; rw [h] at h2; dsimp [vr] at h2; omega
          constructor
          · rintro (⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩)
            · exact absurd h.symm ne1
            · exact h.symm
            · exact absurd h hu_vr
          · intro h; exact Or.inr (Or.inl ⟨h.symm, rfl⟩)
      · rw [if_neg hv_vr]
        by_cases hu_vr : u = vr
        · rw [if_pos hu_vr]
          subst hu_vr
          dsimp [inV]
          congr 1; ext e
          simp only [Finset.mem_filter]
          refine and_congr_right (fun he => ?_)
          rw [hmem_edges e he]
          rcases hB_sub e (Finset.mem_filter.mp he).1 with ⟨h1, h2, _⟩
          have ne1 : e.1 ≠ vr := by intro h; rw [h] at h1; dsimp [vr] at h1; omega
          have ne2 : e.2 ≠ vr := by intro h; rw [h] at h2; dsimp [vr] at h2; omega
          constructor
          · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩)
            · exact absurd h.symm ne2
            · exact absurd h.symm ne1
            · exact h.symm
          · intro h; exact Or.inr (Or.inr ⟨rfl, h.symm⟩)
        · rw [if_neg hu_vr, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro e he
          rcases Finset.mem_filter.mp he with ⟨heV, hmem⟩
          rcases hB_sub e (Finset.mem_filter.mp heV).1 with ⟨h1, h2, _⟩
          rw [hmem_edges e heV] at hmem
          rcases hmem with ⟨rfl, rfl⟩ | ⟨_, h⟩ | ⟨h, _⟩
          · exact huv_lt ⟨h2, h1⟩
          · exact hv_vr h
          · exact hu_vr h
  have hcard_Fold_outside : ∀ d : Fin m × Fin m, ¬ (d.1.1 < r ∧ d.2.1 < r) →
      (F.filter (fun t => d ∈ triEdges t)).card = 0 := by
    intro ⟨u, v⟩ hnot
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro t ht
    rcases Finset.mem_filter.mp ht with ⟨htF, hmem⟩
    rcases hF_sub t htF with ⟨h1, h2, h3⟩
    simp only [triEdges, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hnot ⟨by assumption, by assumption⟩
  have hcard_Fprime : ∀ d : Fin m × Fin m,
      (F'.filter (fun t => d ∈ triEdges t)).card =
      (F.filter (fun t => d ∈ triEdges t)).card + (F_new.filter (fun t => d ∈ triEdges t)).card := by
    intro d
    dsimp [F']
    rw [Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hF_disj_Fnew)]
  -- Disjointness of new boundary edges from B_keep
  have htop_not_Bkeep : (w_top, vr) ∉ B_keep := by
    intro h; have := (hB_sub _ (Finset.mem_filter.mp h).1).2.1; dsimp [vr] at this; omega
  have hbot_not_Bkeep : (vr, w_bot) ∉ B_keep := by
    intro h; have := (hB_sub _ (Finset.mem_filter.mp h).1).1; dsimp [vr] at this; omega
  have htop_ne_bot_edge : (w_top, vr) ≠ (vr, w_bot) := by
    intro h; injection h with h1 _; rw [h1] at hw_top_lt; dsimp [vr] at hw_top_lt; omega
  have hB'_card : B'.card = B_keep.card + 2 := by
    dsimp [B']
    rw [Finset.card_insert_of_notMem (by simp [htop_ne_bot_edge, htop_not_Bkeep]),
      Finset.card_insert_of_notMem hbot_not_Bkeep]
  -- Assemble StageState q (r + 1)
  refine ⟨⟨F', B', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · -- F'_sub
    intro t ht
    rcases Finset.mem_union.mp ht with htF | htN
    · rcases hF_sub t htF with ⟨h1, h2, h3⟩; exact ⟨by omega, by omega, by omega⟩
    · rcases Finset.mem_image.mp htN with ⟨e, he, rfl⟩
      rcases hB_sub e (Finset.mem_filter.mp he).1 with ⟨h1, h2, _⟩
      dsimp [mkTri, canonTri]
      split_ifs <;> refine ⟨?_, ?_, ?_⟩ <;> dsimp [vr] <;> omega
  · -- B'_sub
    intro e he
    simp only [B', Finset.mem_insert] at he
    rcases he with rfl | rfl | heK
    · dsimp only; exact ⟨by omega, by dsimp [vr]; omega, by intro h; rw [h] at hw_top_lt; dsimp [vr] at hw_top_lt; omega⟩
    · dsimp only; exact ⟨by dsimp [vr]; omega, by omega, by intro h; rw [← h] at hw_bot_lt; dsimp [vr] at hw_bot_lt; omega⟩
    · rcases hB_sub e (Finset.mem_filter.mp heK).1 with ⟨h1, h2, hne⟩
      exact ⟨by omega, by omega, hne⟩
  · -- IsValidTri q B' F'
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro t ht
      rcases Finset.mem_union.mp ht with htF | htN
      · exact hV.canon t htF
      · rcases Finset.mem_image.mp htN with ⟨e, he, rfl⟩; exact hmk_canon e he
    · intro t ht
      rcases Finset.mem_union.mp ht with htF | htN
      · exact hV.orient t htF
      · rcases Finset.mem_image.mp htN with ⟨e, he, rfl⟩; exact hmk_orient e he
    · intro t1 ht1 t2 ht2 hne p ⟨hp1, hp2⟩
      rcases Finset.mem_union.mp ht1 with ht1F | ht1N <;> rcases Finset.mem_union.mp ht2 with ht2F | ht2N
      · exact hV.disj t1 ht1F t2 ht2F hne p ⟨hp1, hp2⟩
      · rcases Finset.mem_image.mp ht2N with ⟨e2, he2, rfl⟩
        exact hdisj_old_new t1 ht1F e2 he2 p ⟨hp1, hp2⟩
      · rcases Finset.mem_image.mp ht1N with ⟨e1, he1, rfl⟩
        exact hdisj_old_new t2 ht2F e1 he1 p ⟨hp2, hp1⟩
      · rcases Finset.mem_image.mp ht1N with ⟨e1, he1, rfl⟩
        rcases Finset.mem_image.mp ht2N with ⟨e2, he2, rfl⟩
        exact hdisj_new_new e1 he1 e2 he2 (fun h => hne (congrArg mkTri h)) p ⟨hp1, hp2⟩
    · -- edge_le_one
      intro d
      rw [hcard_Fprime, hcard_Fnew]
      by_cases hlt : d.1.1 < r ∧ d.2.1 < r
      · rw [if_pos hlt]
        by_cases hsw : d.swap ∈ B_vis
        · rw [if_pos hsw]
          have hd_zero : (F.filter (fun t => d ∈ triEdges t)).card = 0 := by
            have := (hV.edge_bdry d.swap (Finset.mem_filter.mp hsw).1).2
            rwa [Prod.swap_swap] at this
          omega
        · rw [if_neg hsw, add_zero]; exact hV.edge_le_one d
      · rw [if_neg hlt, hcard_Fold_outside d hlt, zero_add]
        split_ifs with h1 h2
        · exact le_trans (Nat.le_add_right _ _) (hdeg_le d.1).2
        · have := (hdeg_le d.2).1; have := (hdeg_le d.2).2; omega
        · omega
    · -- edge_bdry
      intro e he
      simp only [B', Finset.mem_insert] at he
      rcases he with rfl | rfl | heK
      · -- (w_top, vr)
        have hnot1 : ¬ (w_top.1 < r ∧ vr.1 < r) := by dsimp [vr]; omega
        have hnot2 : ¬ (vr.1 < r ∧ w_top.1 < r) := by dsimp [vr]; omega
        have hw_ne_vr : w_top ≠ vr := by intro h; rw [h] at hw_top_lt; dsimp [vr] at hw_top_lt; omega
        rw [hcard_Fprime, hcard_Fold_outside _ hnot1, zero_add, hcard_Fnew, if_neg hnot1, if_pos rfl, houtV_top]
        dsimp [Prod.swap]
        rw [hcard_Fprime, hcard_Fold_outside _ hnot2, zero_add, hcard_Fnew, if_neg hnot2, if_neg hw_ne_vr, if_pos rfl, hinV_top]
        exact ⟨rfl, rfl⟩
      · -- (vr, w_bot)
        have hnot1 : ¬ (vr.1 < r ∧ w_bot.1 < r) := by dsimp [vr]; omega
        have hnot2 : ¬ (w_bot.1 < r ∧ vr.1 < r) := by dsimp [vr]; omega
        have hw_ne_vr : w_bot ≠ vr := by intro h; rw [h] at hw_bot_lt; dsimp [vr] at hw_bot_lt; omega
        rw [hcard_Fprime, hcard_Fold_outside _ hnot1, zero_add, hcard_Fnew, if_neg hnot1, if_neg hw_ne_vr, if_pos rfl, hinV_bot]
        dsimp [Prod.swap]
        rw [hcard_Fprime, hcard_Fold_outside _ hnot2, zero_add, hcard_Fnew, if_neg hnot2, if_pos rfl, houtV_bot]
        exact ⟨rfl, rfl⟩
      · -- e ∈ B_keep
        have heB := (Finset.mem_filter.mp heK).1
        rcases hB_sub e heB with ⟨h1, h2, _⟩
        have hlt1 : e.1.1 < r ∧ e.2.1 < r := ⟨h1, h2⟩
        have hlt2 : e.swap.1.1 < r ∧ e.swap.2.1 < r := ⟨h2, h1⟩
        have hsw_not_vis : e.swap ∉ B_vis := fun h => hB_no_rev e.1 e.2 heB (Finset.mem_filter.mp h).1
        have he_not_vis : e ∉ B_vis := Finset.disjoint_left.mp hB_part.2 |> fun f => fun h => f h heK
        rw [hcard_Fprime, hcard_Fnew, if_pos hlt1, if_neg hsw_not_vis, add_zero, (hV.edge_bdry e heB).1]
        rw [hcard_Fprime, hcard_Fnew, if_pos hlt2, Prod.swap_swap, if_neg he_not_vis, add_zero, (hV.edge_bdry e heB).2]
        exact ⟨rfl, rfl⟩
    · -- edge_int
      intro e he_notB' hsw_notB'
      simp only [B', Finset.mem_insert, not_or] at he_notB' hsw_notB'
      rcases he_notB' with ⟨he_ne_top, he_ne_bot, he_notK⟩
      rcases hsw_notB' with ⟨hsw_ne_top, hsw_ne_bot, hsw_notK⟩
      rw [hcard_Fprime, hcard_Fprime, hcard_Fnew, hcard_Fnew]
      by_cases hlt : e.1.1 < r ∧ e.2.1 < r
      · have hlt_sw : e.swap.1.1 < r ∧ e.swap.2.1 < r := ⟨hlt.2, hlt.1⟩
        rw [if_pos hlt, if_pos hlt_sw, Prod.swap_swap]
        by_cases heV : e ∈ B_vis
        · have heB := (Finset.mem_filter.mp heV).1
          have hsw_notV : e.swap ∉ B_vis := fun h => hB_no_rev e.1 e.2 heB (Finset.mem_filter.mp h).1
          rw [if_neg hsw_notV, if_pos heV, (hV.edge_bdry e heB).1, (hV.edge_bdry e heB).2]
        · by_cases hswV : e.swap ∈ B_vis
          · have hswB := (Finset.mem_filter.mp hswV).1
            rw [if_pos hswV, if_neg heV, (hV.edge_bdry e.swap hswB).1]
            have h0 := (hV.edge_bdry e.swap hswB).2
            rw [Prod.swap_swap] at h0; rw [h0]
          · rw [if_neg hswV, if_neg heV, add_zero, add_zero]
            have he_notB : e ∉ B := by rw [hB_part.1, Finset.mem_union]; exact not_or.mpr ⟨heV, he_notK⟩
            have hsw_notB : e.swap ∉ B := by rw [hB_part.1, Finset.mem_union]; exact not_or.mpr ⟨hswV, hsw_notK⟩
            exact hV.edge_int e he_notB hsw_notB
      · have hlt_sw : ¬ (e.swap.1.1 < r ∧ e.swap.2.1 < r) := fun h => hlt ⟨h.2, h.1⟩
        rw [if_neg hlt, if_neg hlt_sw, hcard_Fold_outside e hlt, hcard_Fold_outside e.swap hlt_sw, zero_add, zero_add]
        rcases e with ⟨u, v⟩
        dsimp [Prod.swap] at *
        by_cases hv : v = vr
        · subst hv
          by_cases hu : u = vr
          · subst hu
            simp only [ite_true]
          · simp only [ite_true, hu, ite_false]
            have hu_ne_top : u ≠ w_top := fun h => he_ne_top (Prod.ext h rfl)
            have hu_ne_bot : u ≠ w_bot := fun h => hsw_ne_bot (Prod.ext rfl h)
            exact (hother_eq u hu_ne_top hu_ne_bot).1.symm
        · by_cases hu : u = vr
          · subst hu
            simp only [hv, ite_false, ite_true]
            have hv_ne_bot : v ≠ w_bot := fun h => he_ne_bot (Prod.ext rfl h)
            have hv_ne_top : v ≠ w_top := fun h => hsw_ne_top (Prod.ext h rfl)
            exact (hother_eq v hv_ne_top hv_ne_bot).1
          · simp [hv, hu]
  · -- B'_deg
    intro w
    have hinB' : (B'.filter (fun e => e.2 = w)).card =
        (if vr = w then 1 else 0) + (if w_bot = w then 1 else 0) + inK w := by
      dsimp only [B', inK]
      rw [Finset.filter_insert, Finset.filter_insert]
      dsimp only
      by_cases h1 : vr = w <;> by_cases h2 : w_bot = w
      · exfalso; rw [← h1] at h2; rw [h2] at hw_bot_lt; dsimp [vr] at hw_bot_lt; omega
      · subst h1
        simp only [ite_true, h2, ite_false]
        have hnot : (w_top, vr) ∉ B_keep.filter (fun e => e.2 = vr) := fun h => htop_not_Bkeep (Finset.mem_filter.mp h).1
        rw [Finset.card_insert_of_notMem hnot]; omega
      · subst h2
        simp only [h1, ite_false, ite_true]
        have hnot : (vr, w_bot) ∉ B_keep.filter (fun e => e.2 = w_bot) := fun h => hbot_not_Bkeep (Finset.mem_filter.mp h).1
        rw [Finset.card_insert_of_notMem hnot]; omega
      · simp only [h1, h2, ite_false]; omega
    have houtB' : (B'.filter (fun e => e.1 = w)).card =
        (if w_top = w then 1 else 0) + (if vr = w then 1 else 0) + outK w := by
      dsimp only [B', outK]
      rw [Finset.filter_insert, Finset.filter_insert]
      dsimp only
      by_cases h1 : w_top = w <;> by_cases h2 : vr = w
      · exfalso; rw [← h2] at h1; rw [h1] at hw_top_lt; dsimp [vr] at hw_top_lt; omega
      · subst h1
        simp only [ite_true, h2, ite_false]
        have hnot : (w_top, vr) ∉ B_keep.filter (fun e => e.1 = w_top) := fun h => htop_not_Bkeep (Finset.mem_filter.mp h).1
        rw [Finset.card_insert_of_notMem hnot]; omega
      · subst h2
        simp only [h1, ite_false, ite_true]
        have hnot : (vr, w_bot) ∉ B_keep.filter (fun e => e.1 = vr) := fun h => hbot_not_Bkeep (Finset.mem_filter.mp h).1
        rw [Finset.card_insert_of_notMem hnot]; omega
      · simp only [h1, h2, ite_false]; omega
    rw [hinB', houtB']
    by_cases hw_vr : vr = w
    · subst hw_vr
      have hinK_vr : inK vr = 0 := by
        dsimp [inK]; rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro x hx; have := (hB_sub x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).2.1
        rw [(Finset.mem_filter.mp hx).2] at this; dsimp [vr] at this; omega
      have houtK_vr : outK vr = 0 := by
        dsimp [outK]; rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro x hx; have := (hB_sub x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).1
        rw [(Finset.mem_filter.mp hx).2] at this; dsimp [vr] at this; omega
      have hbot_ne_vr : w_bot ≠ vr := by intro h; rw [h] at hw_bot_lt; dsimp [vr] at hw_bot_lt; omega
      have htop_ne_vr : w_top ≠ vr := by intro h; rw [h] at hw_top_lt; dsimp [vr] at hw_top_lt; omega
      simp [hbot_ne_vr, htop_ne_vr, hinK_vr, houtK_vr]
    · by_cases hw_t : w_top = w
      · subst hw_t
        simp [hw_vr, htop_ne_bot.symm, hinK_top, houtK_top]
      · by_cases hw_b : w_bot = w
        · subst hw_b
          simp [hw_vr, htop_ne_bot, hinK_bot, houtK_bot]
        · have hk_eq := (hother_eq w (Ne.symm hw_t) (Ne.symm hw_b)).2
          have hk_le := (hdeg_le w).2
          simp only [hw_vr, hw_t, hw_b, ite_false, zero_add]
          omega
  · -- B'_supp
    intro e he x hx
    simp only [B', Finset.mem_insert] at he
    rcases he with rfl | rfl | heK
    · exact hsupp_top x hx
    · exact hsupp_bot x hx
    · rcases Finset.mem_filter.mp heK with ⟨heB, hvr_pos⟩
      rcases eq_or_lt_of_le (by omega : x.1 ≤ r) with hxr | hx_lt
      · have : x = vr := Fin.ext hxr; subst this; exact hvr_pos.le
      · exact hB_supp e heB x hx_lt
  · -- euler
    have hB_card_split : B.card = B_vis.card + B_keep.card := by
      rw [hB_part.1, Finset.card_union_of_disjoint hB_part.2]
    have hF'_card : F'.card = F.card + B_vis.card := by
      dsimp [F', F_new]
      rw [Finset.card_union_of_disjoint hF_disj_Fnew, Finset.card_image_of_injOn hmk_inj]
    rw [hF'_card, hB'_card]
    omega
  · -- F'.Nonempty
    exact hF_ne.mono Finset.subset_union_left

lemma exists_initial_triangulation {m : ℕ} (hm : 3 ≤ m) {q : Fin m → P2}
    (hq_x : ∀ i j : Fin m, i < j → (q i) 0 < (q j) 0)
    (hq_nocol : ∀ i j k : Fin m, i ≠ j → j ≠ k → i ≠ k → det2 (q j - q i) (q k - q i) ≠ 0) :
    ∃ (F : Finset (Tri m)) (B : Finset (Fin m × Fin m)),
      IsValidTri q B F ∧
      (∀ e ∈ B, e.1 ≠ e.2) ∧
      (∀ w : Fin m, (B.filter (fun e => e.2 = w)).card = (B.filter (fun e => e.1 = w)).card) ∧
      (∀ e ∈ B, ∀ x : Fin m, 0 ≤ det2 (q e.2 - q e.1) (q x - q e.1)) ∧
      2 * m = 2 + F.card + B.card := by
  have hall : ∀ k : ℕ, k + 3 ≤ m → StageState q (k + 3) := by
    intro k
    induction k with
    | zero =>
      intro _
      have heq0 : 0 + 3 = 3 := rfl
      rw [heq0]
      exact stage_base hm hq_nocol
    | succ k ih =>
      intro hk
      have hstep := stage_step hq_x hq_nocol (show 3 ≤ k + 3 by omega) (show (k + 3) + 1 ≤ m by omega) (ih (by omega))
      have heq1 : (k + 1) + 3 = (k + 3) + 1 := by omega
      rwa [heq1]
  have hm_eq : (m - 3) + 3 = m := by omega
  have hSm : StageState q m := by
    have := hall (m - 3) (by omega)
    rwa [hm_eq] at this
  rcases hSm.exists_FB with ⟨F, B, _, hB_sub, hV, hB_deg, hB_supp, heuler, _⟩
  exact ⟨F, B, hV, fun e he => (hB_sub e he).2.2, fun w => (hB_deg w).1,
    fun e he x => hB_supp e he x x.2, heuler⟩

/-! ### Module C3: Convex Quadrilateral Perturbations & Diagonal Flip Validity -/

noncomputable def psiTri {m : ℕ} (q : Fin m → P2) (t : Tri m) : ℝ :=
  triAreaPt (q t.1) (q t.2.1) (q t.2.2) *
    (normSq2 (q t.1) + normSq2 (q t.2.1) + normSq2 (q t.2.2))

noncomputable def psi {m : ℕ} (q : Fin m → P2) (F : Finset (Tri m)) : ℝ :=
  ∑ t ∈ F, psiTri q t

/-! ### Reusable Helpers from `ModTriangInit` -/

lemma barycentric_mem_openTriPt {A B C : P2} (hs : 0 < det2 (B - A) (C - A))
    {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hsum : α + β + γ = 1) :
    openTriPt A B C (α • A + β • B + γ • C) := by
  refine ⟨?_, ?_, ?_⟩
  · have hid : det2 (B - A) ((α • A + β • B + γ • C) - A) = γ * det2 (B - A) (C - A) := by
      have ha : α = 1 - β - γ := by linarith
      dsimp [det2]
      change (B.ofLp 0 - A.ofLp 0) * ((α * A.ofLp 1 + β * B.ofLp 1 + γ * C.ofLp 1) - A.ofLp 1) -
        (B.ofLp 1 - A.ofLp 1) * ((α * A.ofLp 0 + β * B.ofLp 0 + γ * C.ofLp 0) - A.ofLp 0) = _
      rw [ha]; ring
    rw [hid]; exact mul_pos hγ hs
  · have hid : det2 (C - B) ((α • A + β • B + γ • C) - B) = α * det2 (B - A) (C - A) := by
      have hb : β = 1 - α - γ := by linarith
      dsimp [det2]
      change (C.ofLp 0 - B.ofLp 0) * ((α * A.ofLp 1 + β * B.ofLp 1 + γ * C.ofLp 1) - B.ofLp 1) -
        (C.ofLp 1 - B.ofLp 1) * ((α * A.ofLp 0 + β * B.ofLp 0 + γ * C.ofLp 0) - B.ofLp 0) = _
      rw [hb]; ring
    rw [hid]; exact mul_pos hα hs
  · have hid : det2 (A - C) ((α • A + β • B + γ • C) - C) = β * det2 (B - A) (C - A) := by
      have hc : γ = 1 - α - β := by linarith
      dsimp [det2]
      change (A.ofLp 0 - C.ofLp 0) * ((α * A.ofLp 1 + β * B.ofLp 1 + γ * C.ofLp 1) - C.ofLp 1) -
        (A.ofLp 1 - C.ofLp 1) * ((α * A.ofLp 0 + β * B.ofLp 0 + γ * C.ofLp 0) - C.ofLp 0) = _
      rw [hc]; ring
    rw [hid]; exact mul_pos hβ hs


lemma canonTri_psiTri {m : ℕ} (q : Fin m → P2) (a b c : Fin m) :
    psiTri q (canonTri a b c) =
    triAreaPt (q a) (q b) (q c) * (normSq2 (q a) + normSq2 (q b) + normSq2 (q c)) := by
  dsimp [psiTri, triAreaPt]
  rw [canonTri_det2]
  congr 1
  dsimp [canonTri]
  split_ifs <;> ring


lemma exists_small_pos_five {a1 a2 a3 a4 a5 : ℝ}
    (h1 : 0 < a1) (h2 : 0 < a2) (h3 : 0 < a3) (h4 : 0 < a4) (h5 : 0 < a5)
    (b1 b2 b3 b4 b5 : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
      0 < a1 + ε * b1 ∧ 0 < a2 + ε * b2 ∧ 0 < a3 + ε * b3 ∧ 0 < a4 + ε * b4 ∧ 0 < a5 + ε * b5 := by
  set m0 := min a1 (min a2 (min a3 (min a4 a5)))
  have hm0 : 0 < m0 := lt_min h1 (lt_min h2 (lt_min h3 (lt_min h4 h5)))
  set M := 1 + |b1| + |b2| + |b3| + |b4| + |b5|
  have hM : 0 < M := by
    have := abs_nonneg b1; have := abs_nonneg b2; have := abs_nonneg b3
    have := abs_nonneg b4; have := abs_nonneg b5
    dsimp [M]; linarith
  set ε := min (1 / 2 : ℝ) (m0 / (2 * M))
  have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos hm0 (by linarith))
  have hε_lt1 : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hεM : ε * M ≤ m0 / 2 := by
    have hle : ε ≤ m0 / (2 * M) := min_le_right _ _
    have := mul_le_mul_of_nonneg_right hle hM.le
    have hne : M ≠ 0 := hM.ne'
    have heq : m0 / (2 * M) * M = m0 / 2 := by field_simp [hne]
    linarith
  have bound_one : ∀ {a b : ℝ}, m0 ≤ a → |b| ≤ M - 1 → 0 < a + ε * b := by
    intro a b ha hb
    have hneg_b : -M ≤ b := by have := neg_abs_le b; linarith
    have hmul : - (ε * M) ≤ ε * b := by
      have := mul_le_mul_of_nonneg_left hneg_b hε_pos.le
      linarith
    linarith
  have hm1 : m0 ≤ a1 := min_le_left _ _
  have hm2 : m0 ≤ a2 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hm3 : m0 ≤ a3 := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hm4 : m0 ≤ a4 := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hm5 : m0 ≤ a5 := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
  have hb_nonneg : 0 ≤ |b1| ∧ 0 ≤ |b2| ∧ 0 ≤ |b3| ∧ 0 ≤ |b4| ∧ 0 ≤ |b5| :=
    ⟨abs_nonneg _, abs_nonneg _, abs_nonneg _, abs_nonneg _, abs_nonneg _⟩
  refine ⟨ε, hε_pos, hε_lt1,
    bound_one hm1 (by dsimp [M]; linarith),
    bound_one hm2 (by dsimp [M]; linarith),
    bound_one hm3 (by dsimp [M]; linarith),
    bound_one hm4 (by dsimp [M]; linarith),
    bound_one hm5 (by dsimp [M]; linarith)⟩

lemma quad_outer_pos {A B C D p : P2}
    (hs1 : 0 < det2 (B - A) (C - A))
    (hs2 : 0 < det2 (A - B) (D - B))
    (hu1 : 0 < det2 (D - A) (C - A))
    (hu2 : 0 < det2 (B - D) (C - D))
    (hp : openTriPt A D C p ∨ openTriPt D B C p) :
    0 < det2 (D - A) (p - A) ∧ 0 < det2 (B - D) (p - D) ∧
    0 < det2 (C - B) (p - B) ∧ 0 < det2 (A - C) (p - C) := by
  rcases hp with hp1 | hp2
  · refine ⟨hp1.1, ?_, ?_, hp1.2.2⟩
    · rcases openTriPt_barycentric hu1 hp1 with ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩
      have hid : det2 (B - D) ((α • A + β • D + γ • C) - D) =
          α * det2 (A - B) (D - B) + γ * det2 (B - D) (C - D) := by
        have hb : β = 1 - α - γ := by linarith
        dsimp [det2]
        change (B.ofLp 0 - D.ofLp 0) * ((α * A.ofLp 1 + β * D.ofLp 1 + γ * C.ofLp 1) - D.ofLp 1) -
          (B.ofLp 1 - D.ofLp 1) * ((α * A.ofLp 0 + β * D.ofLp 0 + γ * C.ofLp 0) - D.ofLp 0) = _
        rw [hb]; ring
      rw [hid]; exact add_pos (mul_pos hα hs2) (mul_pos hγ hu2)
    · rcases openTriPt_barycentric hu1 hp1 with ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩
      have hid : det2 (C - B) ((α • A + β • D + γ • C) - B) =
          α * det2 (B - A) (C - A) + β * det2 (B - D) (C - D) := by
        have hc : γ = 1 - α - β := by linarith
        dsimp [det2]
        change (C.ofLp 0 - B.ofLp 0) * ((α * A.ofLp 1 + β * D.ofLp 1 + γ * C.ofLp 1) - B.ofLp 1) -
          (C.ofLp 1 - B.ofLp 1) * ((α * A.ofLp 0 + β * D.ofLp 0 + γ * C.ofLp 0) - B.ofLp 0) = _
        rw [hc]; ring
      rw [hid]; exact add_pos (mul_pos hα hs1) (mul_pos hβ hu2)
  · refine ⟨?_, hp2.1, hp2.2.1, ?_⟩
    · rcases openTriPt_barycentric hu2 hp2 with ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩
      have hid : det2 (D - A) ((α • D + β • B + γ • C) - A) =
          β * det2 (A - B) (D - B) + γ * det2 (D - A) (C - A) := by
        have ha : α = 1 - β - γ := by linarith
        dsimp [det2]
        change (D.ofLp 0 - A.ofLp 0) * ((α * D.ofLp 1 + β * B.ofLp 1 + γ * C.ofLp 1) - A.ofLp 1) -
          (D.ofLp 1 - A.ofLp 1) * ((α * D.ofLp 0 + β * B.ofLp 0 + γ * C.ofLp 0) - A.ofLp 0) = _
        rw [ha]; ring
      rw [hid]; exact add_pos (mul_pos hβ hs2) (mul_pos hγ hu1)
    · rcases openTriPt_barycentric hu2 hp2 with ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩
      have hid : det2 (A - C) ((α • D + β • B + γ • C) - C) =
          α * det2 (D - A) (C - A) + β * det2 (B - A) (C - A) := by
        have hc : γ = 1 - α - β := by linarith
        dsimp [det2]
        change (A.ofLp 0 - C.ofLp 0) * ((α * D.ofLp 1 + β * B.ofLp 1 + γ * C.ofLp 1) - C.ofLp 1) -
          (A.ofLp 1 - C.ofLp 1) * ((α * D.ofLp 0 + β * B.ofLp 0 + γ * C.ofLp 0) - C.ofLp 0) = _
        rw [hc]; ring
      rw [hid]; exact add_pos (mul_pos hα hu1) (mul_pos hβ hs1)

lemma quad_open_disj_third {A B C D E1 E2 E3 p : P2}
    (hs1 : 0 < det2 (B - A) (C - A))
    (hs2 : 0 < det2 (A - B) (D - B))
    (hu1 : 0 < det2 (D - A) (C - A))
    (hu2 : 0 < det2 (B - D) (C - D))
    (hp_new : openTriPt A D C p ∨ openTriPt D B C p)
    (hp_E : openTriPt E1 E2 E3 p) :
    (∃ q' : P2, openTriPt A B C q' ∧ openTriPt E1 E2 E3 q') ∨
    (∃ q' : P2, openTriPt B A D q' ∧ openTriPt E1 E2 E3 q') := by
  rcases quad_outer_pos hs1 hs2 hu1 hu2 hp_new with ⟨ho1, ho2, ho3, ho4⟩
  rcases lt_trichotomy 0 (det2 (B - A) (p - A)) with hpos | hzero | hneg
  · exact Or.inl ⟨p, ⟨hpos, ho3, ho4⟩, hp_E⟩
  · -- Perturb p slightly perpendicular to B - A into openTriPt A B C
    let n : P2 := !₂[-(B.ofLp 1 - A.ofLp 1), B.ofLp 0 - A.ofLp 0]
    have hAB_pos : 0 < (B.ofLp 0 - A.ofLp 0) ^ 2 + (B.ofLp 1 - A.ofLp 1) ^ 2 := by
      by_contra hle
      have h0 : B.ofLp 0 - A.ofLp 0 = 0 := by nlinarith [sq_nonneg (B.ofLp 0 - A.ofLp 0), sq_nonneg (B.ofLp 1 - A.ofLp 1)]
      have h1 : B.ofLp 1 - A.ofLp 1 = 0 := by nlinarith [sq_nonneg (B.ofLp 0 - A.ofLp 0), sq_nonneg (B.ofLp 1 - A.ofLp 1)]
      dsimp [det2] at hs1
      rw [h0, h1] at hs1
      linarith
    rcases hp_E with ⟨he1, he2, he3⟩
    rcases exists_small_pos_five ho3 ho4 he1 he2 he3
      (det2 (C - B) n) (det2 (A - C) n) (det2 (E2 - E1) n) (det2 (E3 - E2) n) (det2 (E1 - E3) n) with
      ⟨ε, hε_pos, _, g1, g2, g3, g4, g5⟩
    let q' : P2 := p + ε • n
    have hlin : ∀ X Y : P2, det2 (Y - X) (q' - X) = det2 (Y - X) (p - X) + ε * det2 (Y - X) n := by
      intro X Y
      dsimp [q', det2]
      change (Y.ofLp 0 - X.ofLp 0) * ((p.ofLp 1 + ε * n.ofLp 1) - X.ofLp 1) -
        (Y.ofLp 1 - X.ofLp 1) * ((p.ofLp 0 + ε * n.ofLp 0) - X.ofLp 0) = _
      ring
    have hBA_pos : 0 < det2 (B - A) (q' - A) := by
      rw [hlin A B, ← hzero, zero_add]
      have hid : det2 (B - A) n = (B.ofLp 0 - A.ofLp 0) ^ 2 + (B.ofLp 1 - A.ofLp 1) ^ 2 := by
        dsimp [det2, n]; ring
      rw [hid]
      exact mul_pos hε_pos hAB_pos
    refine Or.inl ⟨q', ⟨hBA_pos, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
    · rw [hlin B C]; exact g1
    · rw [hlin C A]; exact g2
    · rw [hlin E1 E2]; exact g3
    · rw [hlin E2 E3]; exact g4
    · rw [hlin E3 E1]; exact g5
  · have hAB_pos : 0 < det2 (A - B) (p - B) := by
      dsimp [det2] at hneg ⊢; linarith
    exact Or.inr ⟨p, ⟨hAB_pos, ho1, ho2⟩, hp_E⟩

lemma quad_diag_probe_dc {A B C D E : P2}
    (hs1 : 0 < det2 (B - A) (C - A))
    (hs2 : 0 < det2 (A - B) (D - B))
    (hu1 : 0 < det2 (D - A) (C - A))
    (hE : 0 < det2 (C - D) (E - D)) :
    ∃ p : P2, openTriPt A D C p ∧ openTriPt D C E p := by
  set s1 := det2 (B - A) (C - A)
  set s2 := det2 (A - B) (D - B)
  have hs12 : 0 < s1 + s2 := add_pos hs1 hs2
  set wC := s2 / (s1 + s2)
  set wD := s1 / (s1 + s2)
  have hwC : 0 < wC := div_pos hs2 hs12
  have hwD : 0 < wD := div_pos hs1 hs12
  have hw_sum : wC + wD = 1 := by dsimp [wC, wD]; field_simp [hs12.ne']; ring
  set M : P2 := wC • C + wD • D
  have hM1 : 0 < det2 (D - A) (M - A) := by
    have hid : det2 (D - A) (M - A) = wC * det2 (D - A) (C - A) := by
      have hd : wD = 1 - wC := by linarith
      dsimp [M, det2]
      change (D.ofLp 0 - A.ofLp 0) * ((wC * C.ofLp 1 + wD * D.ofLp 1) - A.ofLp 1) -
        (D.ofLp 1 - A.ofLp 1) * ((wC * C.ofLp 0 + wD * D.ofLp 0) - A.ofLp 0) = _
      rw [hd]; ring
    rw [hid]; exact mul_pos hwC hu1
  have hM3 : 0 < det2 (A - C) (M - C) := by
    have hid : det2 (A - C) (M - C) = wD * det2 (D - A) (C - A) := by
      have hc : wC = 1 - wD := by linarith
      dsimp [M, det2]
      change (A.ofLp 0 - C.ofLp 0) * ((wC * C.ofLp 1 + wD * D.ofLp 1) - C.ofLp 1) -
        (A.ofLp 1 - C.ofLp 1) * ((wC * C.ofLp 0 + wD * D.ofLp 0) - C.ofLp 0) = _
      rw [hc]; ring
    rw [hid]; exact mul_pos hwD hu1
  rcases exists_small_pos_five hM1 hM3 one_pos one_pos one_pos
    (det2 (D - A) (E - M)) (det2 (A - C) (E - M)) 0 0 0 with
    ⟨ε, hε_pos, hε_lt1, hp1, hp3, _, _, _⟩
  set p : P2 := (1 - ε) • M + ε • E
  have hlin : ∀ X Y : P2, det2 (Y - X) (p - X) = det2 (Y - X) (M - X) + ε * det2 (Y - X) (E - M) := by
    intro X Y
    dsimp [p, det2]
    change (Y.ofLp 0 - X.ofLp 0) * (((1 - ε) * M.ofLp 1 + ε * E.ofLp 1) - X.ofLp 1) -
      (Y.ofLp 1 - X.ofLp 1) * (((1 - ε) * M.ofLp 0 + ε * E.ofLp 0) - X.ofLp 0) = _
    ring
  have hp2 : 0 < det2 (C - D) (p - D) := by
    have hid : det2 (C - D) (p - D) = ε * det2 (C - D) (E - D) := by
      have hd : wD = 1 - wC := by linarith
      dsimp [p, M, det2]
      change (C.ofLp 0 - D.ofLp 0) * (((1 - ε) * (wC * C.ofLp 1 + wD * D.ofLp 1) + ε * E.ofLp 1) - D.ofLp 1) -
        (C.ofLp 1 - D.ofLp 1) * (((1 - ε) * (wC * C.ofLp 0 + wD * D.ofLp 0) + ε * E.ofLp 0) - D.ofLp 0) = _
      rw [hd]; ring
    rw [hid]; exact mul_pos hε_pos hE
  have hp_bary : p = ((1 - ε) * wD) • D + ((1 - ε) * wC) • C + ε • E := by
    dsimp [p, M]
    apply p2_ext
    · change (1 - ε) * (wC * C.ofLp 0 + wD * D.ofLp 0) + ε * E.ofLp 0 =
        ((1 - ε) * wD) * D.ofLp 0 + ((1 - ε) * wC) * C.ofLp 0 + ε * E.ofLp 0
      ring
    · change (1 - ε) * (wC * C.ofLp 1 + wD * D.ofLp 1) + ε * E.ofLp 1 =
        ((1 - ε) * wD) * D.ofLp 1 + ((1 - ε) * wC) * C.ofLp 1 + ε * E.ofLp 1
      ring
  have hp_DCE : openTriPt D C E p := by
    rw [hp_bary]
    exact barycentric_mem_openTriPt hE (mul_pos (by linarith) hwD) (mul_pos (by linarith) hwC) hε_pos
      (by linear_combination (1 - ε) * hw_sum)
  refine ⟨p, ⟨?_, hp2, ?_⟩, hp_DCE⟩
  · rw [hlin A D]; exact hp1
  · rw [hlin C A]; exact hp3

lemma quad_diag_probe_cd {A B C D E : P2}
    (hs1 : 0 < det2 (B - A) (C - A))
    (hs2 : 0 < det2 (A - B) (D - B))
    (hu2 : 0 < det2 (B - D) (C - D))
    (hE : 0 < det2 (D - C) (E - C)) :
    ∃ p : P2, openTriPt D B C p ∧ openTriPt C D E p := by
  -- Notice quad D B A C (swapping A↔B, C↔D? Let's apply quad_diag_probe_dc to (B, A, D, C, E)!)
  -- Check: for (A':=B, B':=A, C':=D, D':=C, E':=E):
  -- hs1' : 0 < det2 (A - B) (D - B) = hs2!
  -- hs2' : 0 < det2 (B - A) (C - A) = hs1!
  -- hu1' : 0 < det2 (C - B) (D - B) = det2 (B - D) (C - D) = hu2!
  -- hE'  : 0 < det2 (D - C) (E - C) = hE!
  -- Returns openTriPt B C D p (= openTriPt D B C p!) and openTriPt C D E p!
  have hu1' : 0 < det2 (C - B) (D - B) := by dsimp [det2] at hu2 ⊢; linarith
  rcases quad_diag_probe_dc hs2 hs1 hu1' hE with ⟨p, hp1, hp2⟩
  refine ⟨p, ?_, hp2⟩
  dsimp [openTriPt] at hp1 ⊢
  tauto

/-! ### Extracting Opposite Vertex & Diagonal Flip Validity (`flip_valid`) -/

lemma opp_of_mem_triEdges {m : ℕ} {q : Fin m → P2} {B : Finset (Fin m × Fin m)}
    {F : Finset (Tri m)} (hV : IsValidTri q B F) {t : Tri m} (ht : t ∈ F)
    {u v : Fin m} (huv : (u, v) ∈ triEdges t) :
    ∃ w : Fin m, 0 < det2 (q v - q u) (q w - q u) ∧ t = canonTri u v w ∧
      triEdges t = {(u, v), (v, w), (w, u)} := by
  have hc := hV.canon t ht
  have ho := hV.orient t ht
  rcases tri_distinct_of_det2_pos ho with ⟨hab, hbc, hac⟩
  have ht_self := (canonTri_eq_self hc).symm
  rcases canonTri_cycle hab hbc hac with ⟨hcyc1, hcyc2⟩
  have hmem := huv
  simp only [triEdges, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨t.2.2, ho, ht_self, rfl⟩
  · refine ⟨t.1, ?_, ?_, ?_⟩
    · dsimp [det2] at ho ⊢; linarith
    · rw [hcyc1]; exact ht_self
    · ext x; simp only [triEdges, Finset.mem_insert, Finset.mem_singleton]; tauto
  · refine ⟨t.2.1, ?_, ?_, ?_⟩
    · dsimp [det2] at ho ⊢; linarith
    · rw [hcyc2]; exact ht_self
    · ext x; simp only [triEdges, Finset.mem_insert, Finset.mem_singleton]; tauto

lemma flip_valid {m : ℕ} {q : Fin m → P2} {B : Finset (Fin m × Fin m)}
    {F : Finset (Tri m)} (hV : IsValidTri q B F)
    {t1 t2 : Tri m} (ht1 : t1 ∈ F) (ht2 : t2 ∈ F)
    {a b c d : Fin m}
    (hs1 : 0 < det2 (q b - q a) (q c - q a))
    (hs2 : 0 < det2 (q a - q b) (q d - q b))
    (ht1_eq : t1 = canonTri a b c)
    (ht2_eq : t2 = canonTri b a d)
    (hu1 : 0 < det2 (q d - q a) (q c - q a))
    (hu2 : 0 < det2 (q b - q d) (q c - q d))
    (hpsi_lt : triAreaPt (q a) (q d) (q c) * (normSq2 (q a) + normSq2 (q d) + normSq2 (q c)) +
        triAreaPt (q d) (q b) (q c) * (normSq2 (q d) + normSq2 (q b) + normSq2 (q c)) <
      triAreaPt (q a) (q b) (q c) * (normSq2 (q a) + normSq2 (q b) + normSq2 (q c)) +
        triAreaPt (q b) (q a) (q d) * (normSq2 (q b) + normSq2 (q a) + normSq2 (q d))) :
    ∃ F' : Finset (Tri m), IsValidTri q B F' ∧ F'.card = F.card ∧ psi q F' < psi q F := by
  rcases tri_distinct_of_det2_pos hs1 with ⟨hab, hbc, hac⟩
  rcases tri_distinct_of_det2_pos hs2 with ⟨_, had_sym, hbd⟩
  have had : a ≠ d := had_sym
  have hcd : c ≠ d := by
    rintro rfl
    dsimp [det2] at hs1 hs2; linarith
  -- Edges of t1, t2, t1', t2'
  set t1' : Tri m := canonTri a d c
  set t2' : Tri m := canonTri d b c
  have ht1_edges : triEdges t1 = {(a, b), (b, c), (c, a)} := by rw [ht1_eq, canonTri_edges]
  have ht2_edges : triEdges t2 = {(b, a), (a, d), (d, b)} := by rw [ht2_eq, canonTri_edges]
  have ht1'_edges : triEdges t1' = {(a, d), (d, c), (c, a)} := canonTri_edges a d c
  have ht2'_edges : triEdges t2' = {(d, b), (b, c), (c, d)} := canonTri_edges d b c
  have ht1_ne_t2 : t1 ≠ t2 := by
    intro heq
    have hmem : (a, b) ∈ triEdges t2 := by rw [← heq, ht1_edges]; simp
    rw [ht2_edges] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩
    · exact hab h
    · exact hbd h
    · exact had h
  have ht1'_ne_t2' : t1' ≠ t2' := by
    intro heq
    have hmem : (d, c) ∈ triEdges t2' := by rw [← heq, ht1'_edges]; simp
    rw [ht2'_edges] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · exact hbc h.symm
    · exact hbd h.symm
    · exact hcd h.symm
  set F_rem := (F.erase t1).erase t2
  have ht1_not_rem : t1 ∉ F_rem := by
    simp [F_rem]
  have ht2_not_rem : t2 ∉ F_rem := Finset.notMem_erase t2 _
  have hF_decomp : F = insert t1 (insert t2 F_rem) := by
    ext t
    simp only [F_rem, Finset.mem_insert, Finset.mem_erase]
    by_cases h1 : t = t1
    · subst h1; simp [ht1]
    · by_cases h2 : t = t2
      · subst h2; simp [ht2, h1]
      · simp [h1, h2]
  -- Disjointness of openTriPt of t1', t2' from all t3 ∈ F_rem
  have hdisj_rem : ∀ t3 ∈ F_rem, ∀ p : P2,
      ¬ ((openTriPt (q a) (q d) (q c) p ∨ openTriPt (q d) (q b) (q c) p) ∧
         openTriPt (q t3.1) (q t3.2.1) (q t3.2.2) p) := by
    intro t3 ht3 p ⟨hp_new, hp3⟩
    have ht3F : t3 ∈ F := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ht3)
    have hne1 : t1 ≠ t3 := fun h => ht1_not_rem (h ▸ ht3)
    have hne2 : t2 ≠ t3 := fun h => ht2_not_rem (h ▸ ht3)
    rcases quad_open_disj_third hs1 hs2 hu1 hu2 hp_new hp3 with ⟨q', hq1, hq3⟩ | ⟨q', hq2, hq3⟩
    · apply hV.disj t1 ht1 t3 ht3F hne1 q'
      rw [ht1_eq, canonTri_open]
      exact ⟨hq1, hq3⟩
    · apply hV.disj t2 ht2 t3 ht3F hne2 q'
      rw [ht2_eq, canonTri_open]
      exact ⟨hq2, hq3⟩
  -- Neither (d, c) nor (c, d) occurs in F_rem (nor in {t1, t2})!
  have hdc_not_t12 : (d, c) ∉ triEdges t1 ∧ (d, c) ∉ triEdges t2 ∧
      (c, d) ∉ triEdges t1 ∧ (c, d) ∉ triEdges t2 := by
    rw [ht1_edges, ht2_edges]
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or]
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
    · exact fun h => had h.1.symm
    · exact fun h => hbd h.1.symm
    · exact fun h => hcd h.1.symm
    · exact fun h => hbd h.1.symm
    · exact fun h => had h.1.symm
    · exact fun h => hbc h.2.symm
    · exact fun h => hac h.1.symm
    · exact fun h => hbc h.1.symm
    · exact fun h => had h.2.symm
    · exact fun h => hbc h.1.symm
    · exact fun h => hac h.1.symm
    · exact fun h => hcd h.1
  have hdc_not_F : ∀ t ∈ F, (d, c) ∉ triEdges t ∧ (c, d) ∉ triEdges t := by
    intro t ht
    rw [hF_decomp] at ht
    simp only [Finset.mem_insert] at ht
    rcases ht with rfl | rfl | ht_rem
    · exact ⟨hdc_not_t12.1, hdc_not_t12.2.2.1⟩
    · exact ⟨hdc_not_t12.2.1, hdc_not_t12.2.2.2⟩
    · have htF : t ∈ F := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ht_rem)
      constructor
      · intro hdc
        rcases opp_of_mem_triEdges hV htF hdc with ⟨e, hE_pos, ht_eq_e, _⟩
        rcases quad_diag_probe_dc hs1 hs2 hu1 hE_pos with ⟨p, hp_adc, hp_dce⟩
        apply hdisj_rem t ht_rem p ⟨Or.inl hp_adc, ?_⟩
        rw [ht_eq_e, canonTri_open]
        exact hp_dce
      · intro hcd_mem
        rcases opp_of_mem_triEdges hV htF hcd_mem with ⟨e, hE_pos, ht_eq_e, _⟩
        rcases quad_diag_probe_cd hs1 hs2 hu2 hE_pos with ⟨p, hp_dbc, hp_cde⟩
        apply hdisj_rem t ht_rem p ⟨Or.inr hp_dbc, ?_⟩
        rw [ht_eq_e, canonTri_open]
        exact hp_cde
  have ht1'_not_rem : t1' ∉ F_rem := by
    intro h
    have hF : t1' ∈ F := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h)
    apply (hdc_not_F t1' hF).1
    rw [ht1'_edges]; simp
  have ht2'_not_rem : t2' ∉ F_rem := by
    intro h
    have hF : t2' ∈ F := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h)
    apply (hdc_not_F t2' hF).2
    rw [ht2'_edges]; simp
  set F' : Finset (Tri m) := insert t1' (insert t2' F_rem)
  have hcard_eq : F'.card = F.card := by
    dsimp [F']
    rw [hF_decomp,
      Finset.card_insert_of_notMem (by simp [ht1'_ne_t2', ht1'_not_rem]),
      Finset.card_insert_of_notMem ht2'_not_rem,
      Finset.card_insert_of_notMem (by simp [ht1_ne_t2, ht1_not_rem]),
      Finset.card_insert_of_notMem ht2_not_rem]
  have hpsi_drop : psi q F' < psi q F := by
    dsimp [psi, F']
    rw [hF_decomp,
      Finset.sum_insert (by simp [ht1'_ne_t2', ht1'_not_rem]),
      Finset.sum_insert ht2'_not_rem,
      Finset.sum_insert (by simp [ht1_ne_t2, ht1_not_rem]),
      Finset.sum_insert ht2_not_rem]
    dsimp [t1', t2']
    rw [ht1_eq, ht2_eq, canonTri_psiTri, canonTri_psiTri, canonTri_psiTri, canonTri_psiTri]
    linarith
  -- Edge count formula for F and F' relative to F_rem
  have hcount_pair : ∀ (x y : Tri m) (hxy : x ≠ y) (hx : x ∉ F_rem) (hy : y ∉ F_rem) (e : Fin m × Fin m),
      ((insert x (insert y F_rem)).filter (fun t => e ∈ triEdges t)).card =
      (if e ∈ triEdges x then 1 else 0) + (if e ∈ triEdges y then 1 else 0) +
      (F_rem.filter (fun t => e ∈ triEdges t)).card := by
    intro x y hxy hx hy e
    rw [Finset.filter_insert, Finset.filter_insert]
    have hy_not : y ∉ F_rem.filter (fun t => e ∈ triEdges t) := fun h => hy (Finset.mem_filter.mp h).1
    have hx_not_rem : x ∉ F_rem.filter (fun t => e ∈ triEdges t) := fun h => hx (Finset.mem_filter.mp h).1
    have hx_not_ins : x ∉ insert y (F_rem.filter (fun t => e ∈ triEdges t)) := by
      simp [hxy, hx_not_rem]
    by_cases hx_e : e ∈ triEdges x <;> by_cases hy_e : e ∈ triEdges y <;>
      simp only [hx_e, hy_e, ite_true, ite_false]
    · rw [Finset.card_insert_of_notMem hx_not_ins, Finset.card_insert_of_notMem hy_not]; omega
    · rw [Finset.card_insert_of_notMem hx_not_rem]; omega
    · rw [Finset.card_insert_of_notMem hy_not]; omega
    · omega
  have hcount_F : ∀ e, (F.filter (fun t => e ∈ triEdges t)).card =
      (if e ∈ triEdges t1 then 1 else 0) + (if e ∈ triEdges t2 then 1 else 0) +
      (F_rem.filter (fun t => e ∈ triEdges t)).card := by
    intro e; rw [hF_decomp]; exact hcount_pair t1 t2 ht1_ne_t2 ht1_not_rem ht2_not_rem e
  have hcount_F' : ∀ e, (F'.filter (fun t => e ∈ triEdges t)).card =
      (if e ∈ triEdges t1' then 1 else 0) + (if e ∈ triEdges t2' then 1 else 0) +
      (F_rem.filter (fun t => e ∈ triEdges t)).card :=
    hcount_pair t1' t2' ht1'_ne_t2' ht1'_not_rem ht2'_not_rem
  -- Exact delta on {t1', t2'} vs {t1, t2}:
  -- Notice:
  -- {(a,d), (d,c), (c,a)} + {(d,b), (b,c), (c,d)} vs {(a,b), (b,c), (c,a)} + {(b,a), (a,d), (d,b)}!
  -- Outer edges (a,d), (d,b), (b,c), (c,a) each appear ONCE in both!
  -- (a,b), (b,a) appear ONCE in old, ZERO in new (and ZERO in F_rem since edge_le_one!).
  -- (d,c), (c,d) appear ZERO in old, ONCE in new (and ZERO in F_rem by hdc_not_F!).
  have hab_rem0 : (F_rem.filter (fun t => (a, b) ∈ triEdges t)).card = 0 := by
    have hle := hV.edge_le_one (a, b)
    rw [hcount_F, ht1_edges] at hle
    have : (a, b) ∈ ({(a, b), (b, c), (c, a)} : Finset _) := by simp
    rw [if_pos this] at hle; omega
  have hba_rem0 : (F_rem.filter (fun t => (b, a) ∈ triEdges t)).card = 0 := by
    have hle := hV.edge_le_one (b, a)
    rw [hcount_F, ht2_edges] at hle
    have : (b, a) ∈ ({(b, a), (a, d), (d, b)} : Finset _) := by simp
    rw [if_pos this] at hle; omega
  have hdc_rem0 : (F_rem.filter (fun t => (d, c) ∈ triEdges t)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro t ht
    rcases Finset.mem_filter.mp ht with ⟨htR, hmem⟩
    exact (hdc_not_F t (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase htR))).1 hmem
  have hcd_rem0 : (F_rem.filter (fun t => (c, d) ∈ triEdges t)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro t ht
    rcases Finset.mem_filter.mp ht with ⟨htR, hmem⟩
    exact (hdc_not_F t (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase htR))).2 hmem
  have hab_notB : (a, b) ∉ B ∧ (b, a) ∉ B := by
    constructor
    · intro hB
      have h0 := (hV.edge_bdry (a, b) hB).2
      dsimp [Prod.swap] at h0
      rw [hcount_F, ht2_edges] at h0
      have : (b, a) ∈ ({(b, a), (a, d), (d, b)} : Finset _) := by simp
      rw [if_pos this] at h0; omega
    · intro hB
      have h0 := (hV.edge_bdry (b, a) hB).2
      dsimp [Prod.swap] at h0
      rw [hcount_F, ht1_edges] at h0
      have : (a, b) ∈ ({(a, b), (b, c), (c, a)} : Finset _) := by simp
      rw [if_pos this] at h0; omega
  have hdc_notB : (d, c) ∉ B ∧ (c, d) ∉ B := by
    constructor
    · intro hB
      have h1 := (hV.edge_bdry (d, c) hB).1
      have h0 : (F.filter (fun t => (d, c) ∈ triEdges t)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro t ht; exact (hdc_not_F t (Finset.mem_filter.mp ht).1).1 (Finset.mem_filter.mp ht).2
      omega
    · intro hB
      have h1 := (hV.edge_bdry (c, d) hB).1
      have h0 : (F.filter (fun t => (c, d) ∈ triEdges t)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro t ht; exact (hdc_not_F t (Finset.mem_filter.mp ht).1).2 (Finset.mem_filter.mp ht).2
      omega
  have hcount_exact : ∀ e : Fin m × Fin m,
      (F'.filter (fun t => e ∈ triEdges t)).card =
      if e = (a, b) ∨ e = (b, a) then 0
      else if e = (d, c) ∨ e = (c, d) then 1
      else (F.filter (fun t => e ∈ triEdges t)).card := by
    intro e
    rw [hcount_F', hcount_F, ht1_edges, ht2_edges, ht1'_edges, ht2'_edges]
    by_cases h1 : e = (a, b)
    · subst h1
      rw [if_pos (Or.inl rfl), hab_rem0]
      have n1 : (a, b) ∉ ({(a, d), (d, c), (c, a)} : Finset _) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or]
        exact ⟨fun h => hbd h.2, fun h => had h.1, fun h => hac h.1⟩
      have n2 : (a, b) ∉ ({(d, b), (b, c), (c, d)} : Finset _) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or]
        exact ⟨fun h => had h.1, fun h => hab h.1, fun h => hac h.1⟩
      rw [if_neg n1, if_neg n2]
    · by_cases h2 : e = (b, a)
      · subst h2
        rw [if_pos (Or.inr rfl), hba_rem0]
        have n1 : (b, a) ∉ ({(a, d), (d, c), (c, a)} : Finset _) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or]
          exact ⟨fun h => hab h.1.symm, fun h => hbd h.1, fun h => hbc h.1⟩
        have n2 : (b, a) ∉ ({(d, b), (b, c), (c, d)} : Finset _) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or]
          exact ⟨fun h => hbd h.1, fun h => hac h.2, fun h => hbc h.1⟩
        rw [if_neg n1, if_neg n2]
      · rw [if_neg (not_or.mpr ⟨h1, h2⟩)]
        by_cases h3 : e = (d, c)
        · subst h3
          rw [if_pos (Or.inl rfl), hdc_rem0]
          have m1 : (d, c) ∈ ({(a, d), (d, c), (c, a)} : Finset _) := by simp
          have n2 : (d, c) ∉ ({(d, b), (b, c), (c, d)} : Finset _) := by
            simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or]
            exact ⟨fun h => hbc h.2.symm, fun h => hbd h.1.symm, fun h => hcd h.1.symm⟩
          rw [if_pos m1, if_neg n2]
        · by_cases h4 : e = (c, d)
          · subst h4
            rw [if_pos (Or.inr rfl), hcd_rem0]
            have n1 : (c, d) ∉ ({(a, d), (d, c), (c, a)} : Finset _) := by
              simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or]
              exact ⟨fun h => hac h.1.symm, fun h => hcd h.1, fun h => had h.2.symm⟩
            have m2 : (c, d) ∈ ({(d, b), (b, c), (c, d)} : Finset _) := by simp
            rw [if_neg n1, if_pos m2]
          · rw [if_neg (not_or.mpr ⟨h3, h4⟩)]
            -- Remaining edges: check membership in the 4 outer edges (a,d), (d,b), (b,c), (c,a)
            have hsum_same :
                (if e ∈ ({(a, d), (d, c), (c, a)} : Finset _) then 1 else 0) +
                (if e ∈ ({(d, b), (b, c), (c, d)} : Finset _) then 1 else 0) =
                (if e ∈ ({(a, b), (b, c), (c, a)} : Finset _) then 1 else 0) +
                (if e ∈ ({(b, a), (a, d), (d, b)} : Finset _) then 1 else 0) := by
              simp only [Finset.mem_insert, Finset.mem_singleton, h1, h2, h3, h4, or_false, false_or]
              by_cases had_e : e = (a, d)
              · simp [had_e, hab, hac, had, had.symm, hbd.symm, hcd.symm]
              · by_cases hdb_e : e = (d, b)
                · simp [hdb_e, hbc, hbd, hab.symm, had.symm, hbd.symm, hcd.symm]
                · by_cases hbc_e : e = (b, c)
                  · simp [hbc_e, hbc, hbd, hcd, hab.symm, hbc.symm, hac.symm]
                  · by_cases hca_e : e = (c, a)
                    · simp [hca_e, hab, hac, had, hcd, hbc.symm, hac.symm]
                    · simp [had_e, hdb_e, hbc_e, hca_e]
            omega
  refine ⟨F', ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, hcard_eq, hpsi_drop⟩
  · -- canon
    intro t ht
    simp only [F', Finset.mem_insert] at ht
    rcases ht with rfl | rfl | htR
    · exact canonTri_canon had hcd.symm hac
    · exact canonTri_canon hbd.symm hbc hcd.symm
    · exact hV.canon t (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase htR))
  · -- orient
    intro t ht
    simp only [F', Finset.mem_insert] at ht
    rcases ht with rfl | rfl | htR
    · dsimp [t1']; rw [canonTri_det2]; exact hu1
    · dsimp [t2']; rw [canonTri_det2]; exact hu2
    · exact hV.orient t (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase htR))
  · -- disj
    intro x hx y hy hxy p ⟨hpx, hpy⟩
    simp only [F', Finset.mem_insert] at hx hy
    rcases hx with rfl | rfl | hxR <;> rcases hy with rfl | rfl | hyR
    · exact hxy rfl
    · dsimp [t1'] at hpx; dsimp [t2'] at hpy
      rw [canonTri_open] at hpx; rw [canonTri_open] at hpy
      have l1 := hpx.2.1; have l2 := hpy.2.2
      dsimp [det2] at l1 l2; linarith
    · dsimp [t1'] at hpx; rw [canonTri_open] at hpx
      exact hdisj_rem y hyR p ⟨Or.inl hpx, hpy⟩
    · dsimp [t2'] at hpx; dsimp [t1'] at hpy
      rw [canonTri_open] at hpx; rw [canonTri_open] at hpy
      have l1 := hpy.2.1; have l2 := hpx.2.2
      dsimp [det2] at l1 l2; linarith
    · exact hxy rfl
    · dsimp [t2'] at hpx; rw [canonTri_open] at hpx
      exact hdisj_rem y hyR p ⟨Or.inr hpx, hpy⟩
    · dsimp [t1'] at hpy; rw [canonTri_open] at hpy
      exact hdisj_rem x hxR p ⟨Or.inl hpy, hpx⟩
    · dsimp [t2'] at hpy; rw [canonTri_open] at hpy
      exact hdisj_rem x hxR p ⟨Or.inr hpy, hpx⟩
    · exact hV.disj x (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hxR))
        y (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hyR)) hxy p ⟨hpx, hpy⟩
  · -- edge_le_one
    intro e
    rw [hcount_exact]
    split_ifs
    · omega
    · omega
    · exact hV.edge_le_one e
  · -- edge_bdry
    intro e heB
    have h1 : ¬ (e = (a, b) ∨ e = (b, a)) := by
      rintro (rfl | rfl)
      · exact hab_notB.1 heB
      · exact hab_notB.2 heB
    have h2 : ¬ (e = (d, c) ∨ e = (c, d)) := by
      rintro (rfl | rfl)
      · exact hdc_notB.1 heB
      · exact hdc_notB.2 heB
    have h1_sw : ¬ (e.swap = (a, b) ∨ e.swap = (b, a)) := by
      rintro (h | h)
      · have : e = (b, a) := by rw [← Prod.swap_swap e, h]; rfl
        exact hab_notB.2 (this ▸ heB)
      · have : e = (a, b) := by rw [← Prod.swap_swap e, h]; rfl
        exact hab_notB.1 (this ▸ heB)
    have h2_sw : ¬ (e.swap = (d, c) ∨ e.swap = (c, d)) := by
      rintro (h | h)
      · have : e = (c, d) := by rw [← Prod.swap_swap e, h]; rfl
        exact hdc_notB.2 (this ▸ heB)
      · have : e = (d, c) := by rw [← Prod.swap_swap e, h]; rfl
        exact hdc_notB.1 (this ▸ heB)
    rw [hcount_exact e, if_neg h1, if_neg h2, hcount_exact e.swap, if_neg h1_sw, if_neg h2_sw]
    exact hV.edge_bdry e heB
  · -- edge_int
    intro e he1 he2
    rw [hcount_exact e, hcount_exact e.swap]
    have hiff1 : (e.swap = (a, b) ∨ e.swap = (b, a)) ↔ (e = (a, b) ∨ e = (b, a)) := by
      rcases e with ⟨u, v⟩; dsimp [Prod.swap]; simp [Prod.mk.injEq, and_comm, or_comm]
    have hiff2 : (e.swap = (d, c) ∨ e.swap = (c, d)) ↔ (e = (d, c) ∨ e = (c, d)) := by
      rcases e with ⟨u, v⟩; dsimp [Prod.swap]; simp [Prod.mk.injEq, and_comm, or_comm]
    by_cases c1 : e = (a, b) ∨ e = (b, a)
    · rw [if_pos c1, if_pos (hiff1.mpr c1)]
    · rw [if_neg c1, if_neg (mt hiff1.mp c1)]
      by_cases c2 : e = (d, c) ∨ e = (c, d)
      · rw [if_pos c2, if_pos (hiff2.mpr c2)]
      · rw [if_neg c2, if_neg (mt hiff2.mp c2)]
        exact hV.edge_int e he1 he2

/-! ### Module C4: Paraboloid Minimization, Global Telescoping & Main Theorem -/

lemma edgeTau_symm (A B C : P2) : edgeTau B A C = edgeTau A B C := by
  dsimp [edgeTau, cosAngle, dot2]
  rw [dist_comm B A, mul_comm (dist B C) (dist A C)]
  congr 2
  ring

noncomputable def oppIdx {m : ℕ} (t : Tri m) (e : Fin m × Fin m) : Fin m :=
  if e = (t.1, t.2.1) then t.2.2
  else if e = (t.2.1, t.2.2) then t.1
  else t.2.1

lemma oppIdx_spec {m : ℕ} {q : Fin m → P2} {B : Finset (Fin m × Fin m)}
    {F : Finset (Tri m)} (hV : IsValidTri q B F) {t : Tri m} (ht : t ∈ F)
    {e : Fin m × Fin m} (he : e ∈ triEdges t) :
    0 < det2 (q e.2 - q e.1) (q (oppIdx t e) - q e.1) ∧
    t = canonTri e.1 e.2 (oppIdx t e) := by
  have hc := hV.canon t ht
  have ho := hV.orient t ht
  rcases tri_distinct_of_det2_pos ho with ⟨hab, hbc, hac⟩
  have ht_self := (canonTri_eq_self hc).symm
  rcases canonTri_cycle hab hbc hac with ⟨hcyc1, hcyc2⟩
  simp only [triEdges, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl
  · dsimp [oppIdx]; rw [if_pos rfl]
    exact ⟨ho, ht_self⟩
  · have ne1 : (t.2.1, t.2.2) ≠ (t.1, t.2.1) := by intro h; injection h with h' _; exact hab h'.symm
    dsimp [oppIdx]; rw [if_neg ne1, if_pos rfl]
    refine ⟨by dsimp [det2] at ho ⊢; linarith, ?_⟩
    rw [hcyc1]; exact ht_self
  · have ne1 : (t.2.2, t.1) ≠ (t.1, t.2.1) := by intro h; injection h with h' _; exact hac h'.symm
    have ne2 : (t.2.2, t.1) ≠ (t.2.1, t.2.2) := by intro h; injection h with h' _; exact hbc h'.symm
    dsimp [oppIdx]; rw [if_neg ne1, if_neg ne2]
    refine ⟨by dsimp [det2] at ho ⊢; linarith, ?_⟩
    rw [hcyc2]; exact ht_self

/-! ### Global Telescoping & Reduction from GP to Arbitrary Configurations -/

lemma folkman_graham_gp_glue
    -- Hypotheses representing our already-proved theorems:
    (h_edgeTau_bdry : ∀ {A B C : P2}, 0 < det2 (B - A) (C - A) → 1 ≤ dist A B →
      edgeTau A B C ≤ (1 / 2 : ℝ) * (dist A B - 1))
    (h_delaunay_alg : ∀ {A B C D : P2},
      0 < det2 (B - A) (C - A) → 0 < det2 (A - B) (D - B) →
      cosAngle A B C + cosAngle B A D < 0 →
      0 < det2 (D - A) (C - A) ∧ 0 < det2 (B - D) (C - D) ∧
      triAreaPt A D C * (normSq2 A + normSq2 D + normSq2 C) +
        triAreaPt D B C * (normSq2 D + normSq2 B + normSq2 C) <
      triAreaPt A B C * (normSq2 A + normSq2 B + normSq2 C) +
        triAreaPt B A D * (normSq2 B + normSq2 A + normSq2 D))
    (h_local_ineq : ∀ {A B C : P2}, 0 < det2 (B - A) (C - A) →
      1 ≤ dist B C → 1 ≤ dist A C → 1 ≤ dist A B →
      0 ≤ (2 / Real.sqrt 3) * triAreaPt A B C - 1 / 2 +
        edgeTau B C A + edgeTau A C B + edgeTau A B C)
    (h_perim : ∀ {m : ℕ} {q : Fin m → P2},
      (∀ i j k, i ≠ j → j ≠ k → i ≠ k → det2 (q j - q i) (q k - q i) ≠ 0) →
      ∀ {L : ℝ}, 0 < L → (∀ x, q x ∈ eqTriHalf L) →
      ∀ {B : Finset (Fin m × Fin m)}, (∀ e ∈ B, e.1 ≠ e.2) →
      (∀ w, (B.filter (fun e => e.2 = w)).card = (B.filter (fun e => e.1 = w)).card) →
      (∀ e ∈ B, ∀ x, 0 ≤ det2 (q e.2 - q e.1) (q x - q e.1)) →
      ∑ e ∈ B, dist (q e.1) (q e.2) ≤ 3 * L)
    (h_area : ∀ {m : ℕ} {q : Fin m → P2},
      (∀ i j k, i ≠ j → j ≠ k → i ≠ k → det2 (q j - q i) (q k - q i) ≠ 0) →
      ∀ {L : ℝ}, 0 < L → (∀ x, q x ∈ eqTriHalf L) →
      ∀ {B : Finset (Fin m × Fin m)}, (∀ e ∈ B, e.1 ≠ e.2) →
      (∀ w, (B.filter (fun e => e.2 = w)).card = (B.filter (fun e => e.1 = w)).card) →
      (∀ e ∈ B, ∀ x, 0 ≤ det2 (q e.2 - q e.1) (q x - q e.1)) →
      (1 / 2 : ℝ) * ∑ e ∈ B, ((q e.1) 0 * (q e.2) 1 - (q e.1) 1 * (q e.2) 0) ≤ (Real.sqrt 3 / 4) * L ^ 2)
    (h_shoelace : ∀ {m : ℕ} {q : Fin m → P2} {B : Finset (Fin m × Fin m)} {F : Finset (Tri m)},
      IsValidTri q B F → ∀ O : P2,
      ∑ t ∈ F, det2 (q t.2.1 - q t.1) (q t.2.2 - q t.1) = ∑ e ∈ B, crossO O (q e.1) (q e.2))
    (h_init : ∀ {m : ℕ}, 3 ≤ m → ∀ {q : Fin m → P2},
      (∀ i j, i < j → (q i) 0 < (q j) 0) →
      (∀ i j k, i ≠ j → j ≠ k → i ≠ k → det2 (q j - q i) (q k - q i) ≠ 0) →
      ∃ (F : Finset (Tri m)) (B : Finset (Fin m × Fin m)),
        IsValidTri q B F ∧ (∀ e ∈ B, e.1 ≠ e.2) ∧
        (∀ w, (B.filter (fun e => e.2 = w)).card = (B.filter (fun e => e.1 = w)).card) ∧
        (∀ e ∈ B, ∀ x, 0 ≤ det2 (q e.2 - q e.1) (q x - q e.1)) ∧
        2 * m = 2 + F.card + B.card)
    (h_flip : ∀ {m : ℕ} {q : Fin m → P2} {B : Finset (Fin m × Fin m)} {F : Finset (Tri m)},
      IsValidTri q B F → ∀ {t1 t2 : Tri m}, t1 ∈ F → t2 ∈ F →
      ∀ {a b c d : Fin m},
      0 < det2 (q b - q a) (q c - q a) → 0 < det2 (q a - q b) (q d - q b) →
      t1 = canonTri a b c → t2 = canonTri b a d →
      0 < det2 (q d - q a) (q c - q a) → 0 < det2 (q b - q d) (q c - q d) →
      triAreaPt (q a) (q d) (q c) * (normSq2 (q a) + normSq2 (q d) + normSq2 (q c)) +
        triAreaPt (q d) (q b) (q c) * (normSq2 (q d) + normSq2 (q b) + normSq2 (q c)) <
      triAreaPt (q a) (q b) (q c) * (normSq2 (q a) + normSq2 (q b) + normSq2 (q c)) +
        triAreaPt (q b) (q a) (q d) * (normSq2 (q b) + normSq2 (q a) + normSq2 (q d)) →
      ∃ F' : Finset (Tri m), IsValidTri q B F' ∧ F'.card = F.card ∧ psi q F' < psi q F)
    {m : ℕ} (hm : 3 ≤ m) {L : ℝ} (hL : 0 < L)
    (q : Fin m → P2)
    (hq_mem : ∀ i, q i ∈ eqTriHalf L)
    (hq_sep : ∀ i j, i ≠ j → 1 ≤ dist (q i) (q j))
    (hq_x : ∀ i j, i < j → (q i) 0 < (q j) 0)
    (hq_nocol : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → det2 (q j - q i) (q k - q i) ≠ 0) :
    (m : ℝ) ≤ (L + 1) * (L + 2) / 2 := by
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_ne : Real.sqrt 3 ≠ 0 := hs3_pos.ne'
  rcases h_init hm hq_x hq_nocol with ⟨F0, B, hV0, hB_irrefl, hB_bal, hB_supp, heuler0⟩
  -- Minimize psi on {F | IsValidTri q B F ∧ F.card = F0.card}
  have hex_opt : ∃ F : Finset (Tri m), IsValidTri q B F ∧ F.card = F0.card ∧
      ∀ F' : Finset (Tri m), IsValidTri q B F' → F'.card = F0.card → psi q F ≤ psi q F' := by
    classical
    let validSet : Finset (Finset (Tri m)) :=
      Finset.univ.filter (fun F => IsValidTri q B F ∧ F.card = F0.card)
    have hF0_mem : F0 ∈ validSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hV0, rfl⟩
    rcases validSet.exists_min_image (psi q) ⟨F0, hF0_mem⟩ with ⟨F, hF_mem, hF_min⟩
    rcases Finset.mem_filter.mp hF_mem with ⟨_, hVF, hcardF⟩
    exact ⟨F, hVF, hcardF, fun F' hVF' hcardF' =>
      hF_min F' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hVF', hcardF'⟩)⟩
  rcases hex_opt with ⟨F, hV, hF_card, hF_min⟩
  have heuler : 2 * m = 2 + F.card + B.card := by rw [hF_card]; exact heuler0
  let tauGlobal (e : Fin m × Fin m) : ℝ :=
    ∑ t ∈ F.filter (fun t => e ∈ triEdges t), edgeTau (q e.1) (q e.2) (q (oppIdx t e))
  have htau_of_mem : ∀ {t : Tri m}, t ∈ F → ∀ {e : Fin m × Fin m}, e ∈ triEdges t →
      tauGlobal e = edgeTau (q e.1) (q e.2) (q (oppIdx t e)) := by
    intro t ht e he
    have hsub : {t} ⊆ F.filter (fun t' => e ∈ triEdges t') := by
      intro x hx; rw [Finset.mem_singleton.mp hx]; exact Finset.mem_filter.mpr ⟨ht, he⟩
    have hcard1 : (F.filter (fun t' => e ∈ triEdges t')).card = 1 :=
      le_antisymm (hV.edge_le_one e) (by simpa using Finset.card_le_card hsub)
    have heq_sing : F.filter (fun t' => e ∈ triEdges t') = {t} :=
      (Finset.eq_of_subset_of_card_le hsub (by rw [hcard1, Finset.card_singleton])).symm
    dsimp [tauGlobal]
    rw [heq_sing, Finset.sum_singleton]
  -- Local inequality summed over t ∈ F
  have htri_ineq : ∀ t ∈ F,
      0 ≤ (2 / Real.sqrt 3) * triAreaPt (q t.1) (q t.2.1) (q t.2.2) - 1 / 2 +
        ∑ e ∈ triEdges t, tauGlobal e := by
    intro t ht
    have ho := hV.orient t ht
    rcases tri_distinct_of_det2_pos ho with ⟨hab, hbc, hac⟩
    have hsum_e : ∑ e ∈ triEdges t, tauGlobal e =
        edgeTau (q t.2.1) (q t.2.2) (q t.1) + edgeTau (q t.1) (q t.2.2) (q t.2.1) +
        edgeTau (q t.1) (q t.2.1) (q t.2.2) := by
      rw [sum_triEdges hab hbc hac]
      have m1 : (t.1, t.2.1) ∈ triEdges t := by simp [triEdges]
      have m2 : (t.2.1, t.2.2) ∈ triEdges t := by simp [triEdges]
      have m3 : (t.2.2, t.1) ∈ triEdges t := by simp [triEdges]
      rw [htau_of_mem ht m1, htau_of_mem ht m2, htau_of_mem ht m3]
      have o1 : oppIdx t (t.1, t.2.1) = t.2.2 := by dsimp [oppIdx]; rw [if_pos rfl]
      have ne21 : (t.2.1, t.2.2) ≠ (t.1, t.2.1) := by intro h; injection h with h' _; exact hab h'.symm
      have o2 : oppIdx t (t.2.1, t.2.2) = t.1 := by dsimp [oppIdx]; rw [if_neg ne21, if_pos rfl]
      have ne31 : (t.2.2, t.1) ≠ (t.1, t.2.1) := by intro h; injection h with h' _; exact hac h'.symm
      have ne32 : (t.2.2, t.1) ≠ (t.2.1, t.2.2) := by intro h; injection h with h' _; exact hbc h'.symm
      have o3 : oppIdx t (t.2.2, t.1) = t.2.1 := by dsimp [oppIdx]; rw [if_neg ne31, if_neg ne32]
      rw [o1, o2, o3, edgeTau_symm (q t.2.2) (q t.1) (q t.2.1)]
      ring
    rw [hsum_e]
    have hloc := h_local_ineq ho (hq_sep _ _ hbc) (hq_sep _ _ hac) (hq_sep _ _ hab)
    linarith
  have hsum_F := Finset.sum_nonneg htri_ineq
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, nsmul_eq_mul] at hsum_F
  -- Rewrite ∑ t ∈ F, ∑ e ∈ triEdges t, tauGlobal e = ∑ e ∈ B, tauGlobal e + ∑ e ∈ intE, tauGlobal e
  have hdisj : (F : Set (Tri m)).PairwiseDisjoint triEdges := by
    intro t1 ht1 t2 ht2 hne
    dsimp [Function.onFun]; rw [Finset.disjoint_left]
    intro e he1 he2
    have hsub : ({t1, t2} : Finset (Tri m)) ⊆ F.filter (fun t => e ∈ triEdges t) := by
      intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨by assumption, by assumption⟩
    have h2 : 2 ≤ (F.filter (fun t => e ∈ triEdges t)).card := by
      rw [← Finset.card_pair hne]; exact Finset.card_le_card hsub
    exact absurd (hV.edge_le_one e) (by omega)
  rw [← Finset.sum_biUnion hdisj] at hsum_F
  set allE := F.biUnion triEdges
  have hmem_allE : ∀ e, e ∈ allE ↔ 1 ≤ (F.filter (fun t => e ∈ triEdges t)).card := by
    intro e; rw [Finset.one_le_card]
    simp only [allE, Finset.mem_biUnion, Finset.Nonempty, Finset.mem_filter]
  have hB_sub : B ⊆ allE := fun e he => (hmem_allE e).mpr (by rw [(hV.edge_bdry e he).1])
  set intE := allE \ B
  have hunion : allE = B ∪ intE := (Finset.union_sdiff_of_subset hB_sub).symm
  rw [hunion, Finset.sum_union disjoint_sdiff_self_right] at hsum_F
  -- 1. Boundary sum bound: ∑ e ∈ B, tauGlobal e ≤ (1/2) * (∑ e ∈ B, dist) - B.card / 2
  have hbdry_tau : ∀ e ∈ B, tauGlobal e ≤ (1 / 2 : ℝ) * (dist (q e.1) (q e.2) - 1) := by
    intro e he
    rcases Finset.card_eq_one.mp (hV.edge_bdry e he).1 with ⟨t0, ht0_eq⟩
    have ht0_mem : t0 ∈ F.filter (fun t => e ∈ triEdges t) := ht0_eq ▸ Finset.mem_singleton_self t0
    rcases Finset.mem_filter.mp ht0_mem with ⟨ht0F, he_t0⟩
    rw [htau_of_mem ht0F he_t0]
    exact h_edgeTau_bdry (oppIdx_spec hV ht0F he_t0).1 (hq_sep _ _ (hB_irrefl e he))
  have hsum_bdry_le : ∑ e ∈ B, tauGlobal e ≤
      (1 / 2 : ℝ) * (∑ e ∈ B, dist (q e.1) (q e.2)) - (B.card : ℝ) * (1 / 2 : ℝ) := by
    have h1 := Finset.sum_le_sum hbdry_tau
    have h2 : ∑ e ∈ B, (1 / 2 : ℝ) * (dist (q e.1) (q e.2) - 1) =
        (1 / 2 : ℝ) * (∑ e ∈ B, dist (q e.1) (q e.2)) - (B.card : ℝ) * (1 / 2 : ℝ) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      ring
    linarith
  -- 2. Interior sum bound: ∑ e ∈ intE, tauGlobal e ≤ 0
  have hswap_mem : ∀ e, e ∈ intE ↔ e.swap ∈ intE := by
    intro e
    suffices hdir : ∀ x, x ∈ intE → x.swap ∈ intE by
      exact ⟨hdir e, fun h => by simpa using hdir e.swap h⟩
    intro x hx
    rcases Finset.mem_sdiff.mp hx with ⟨hx_all, hx_notB⟩
    have hx_swap_notB : x.swap ∉ B := by
      intro hswB
      have h0 := (hV.edge_bdry x.swap hswB).2
      rw [Prod.swap_swap] at h0
      have h1 := (hmem_allE x).mp hx_all
      omega
    rw [Finset.mem_sdiff]
    refine ⟨?_, hx_swap_notB⟩
    rw [hmem_allE, ← hV.edge_int x hx_notB hx_swap_notB]
    exact (hmem_allE x).mp hx_all
  have hint_pair_le : ∀ e ∈ intE, tauGlobal e + tauGlobal e.swap ≤ 0 := by
    intro e he
    have he_sw := (hswap_mem e).mp he
    have hc1 : (F.filter (fun t => e ∈ triEdges t)).card = 1 :=
      le_antisymm (hV.edge_le_one e) ((hmem_allE e).mp (Finset.mem_sdiff.mp he).1)
    have hc2 : (F.filter (fun t => e.swap ∈ triEdges t)).card = 1 :=
      le_antisymm (hV.edge_le_one e.swap) ((hmem_allE e.swap).mp (Finset.mem_sdiff.mp he_sw).1)
    rcases Finset.card_eq_one.mp hc1 with ⟨t1, ht1_eq⟩
    rcases Finset.card_eq_one.mp hc2 with ⟨t2, ht2_eq⟩
    rcases Finset.mem_filter.mp (ht1_eq ▸ Finset.mem_singleton_self t1) with ⟨ht1F, he_t1⟩
    rcases Finset.mem_filter.mp (ht2_eq ▸ Finset.mem_singleton_self t2) with ⟨ht2F, hsw_t2⟩
    rcases e with ⟨a, b⟩
    dsimp [Prod.swap] at hsw_t2 ⊢
    rw [htau_of_mem ht1F he_t1, htau_of_mem ht2F hsw_t2]
    set c := oppIdx t1 (a, b)
    set d := oppIdx t2 (b, a)
    rcases oppIdx_spec hV ht1F he_t1 with ⟨hs1, ht1_canon⟩
    rcases oppIdx_spec hV ht2F hsw_t2 with ⟨hs2, ht2_canon⟩
    have hab : a ≠ b := (tri_distinct_of_det2_pos hs1).1
    have hlen : 1 ≤ dist (q a) (q b) := hq_sep a b hab
    have hcos_nn : 0 ≤ cosAngle (q a) (q b) (q c) + cosAngle (q b) (q a) (q d) := by
      by_contra hneg_not
      have hneg : cosAngle (q a) (q b) (q c) + cosAngle (q b) (q a) (q d) < 0 := lt_of_not_ge hneg_not
      rcases h_delaunay_alg hs1 hs2 hneg with ⟨hu1, hu2, hpsi_lt⟩
      rcases h_flip hV ht1F ht2F hs1 hs2 ht1_canon ht2_canon hu1 hu2 hpsi_lt with
        ⟨F', hVF', hcardF', hpsi_drop⟩
      have hmin_le := hF_min F' hVF' (hcardF'.trans hF_card)
      linarith
    have hpair_eq : edgeTau (q a) (q b) (q c) + edgeTau (q b) (q a) (q d) =
        -(1 / 2 : ℝ) * (dist (q a) (q b) - 1) *
          (cosAngle (q a) (q b) (q c) + cosAngle (q b) (q a) (q d)) := by
      dsimp [edgeTau]
      rw [dist_comm (q b) (q a)]
      ring
    dsimp only at hpair_eq ⊢
    rw [hpair_eq]
    have hprod_nn : 0 ≤ (dist (q a) (q b) - 1) * (cosAngle (q a) (q b) (q c) + cosAngle (q b) (q a) (q d)) :=
      mul_nonneg (by linarith) hcos_nn
    linarith
  have hsum_int_le : ∑ e ∈ intE, tauGlobal e ≤ 0 := by
    have hswap_sum : ∑ e ∈ intE, tauGlobal e = ∑ e ∈ intE, tauGlobal e.swap :=
      Finset.sum_equiv (Equiv.prodComm _ _) (fun e => hswap_mem e) (fun _ _ => rfl)
    have h2 : 2 * ∑ e ∈ intE, tauGlobal e ≤ 0 := by
      calc 2 * ∑ e ∈ intE, tauGlobal e
        _ = ∑ e ∈ intE, tauGlobal e + ∑ e ∈ intE, tauGlobal e.swap := by linarith
        _ = ∑ e ∈ intE, (tauGlobal e + tauGlobal e.swap) := Finset.sum_add_distrib.symm
        _ ≤ ∑ _e ∈ intE, (0 : ℝ) := Finset.sum_le_sum hint_pair_le
        _ = 0 := Finset.sum_const_zero
    linarith
  -- 3. Combine with area, perimeter, and Euler's relation!
  have harea_eq : ∑ t ∈ F, triAreaPt (q t.1) (q t.2.1) (q t.2.2) =
      (1 / 2 : ℝ) * ∑ e ∈ B, ((q e.1) 0 * (q e.2) 1 - (q e.1) 1 * (q e.2) 0) := by
    dsimp [triAreaPt]
    rw [← Finset.mul_sum, h_shoelace hV 0]
    congr 1
    refine Finset.sum_congr rfl (fun e _ => ?_)
    dsimp [crossO, det2]; ring
  have harea_le : ∑ t ∈ F, triAreaPt (q t.1) (q t.2.1) (q t.2.2) ≤ (Real.sqrt 3 / 4) * L ^ 2 := by
    rw [harea_eq]
    exact h_area hq_nocol hL hq_mem hB_irrefl hB_bal hB_supp
  have hperim_le : ∑ e ∈ B, dist (q e.1) (q e.2) ≤ 3 * L :=
    h_perim hq_nocol hL hq_mem hB_irrefl hB_bal hB_supp
  have harea_term : (2 / Real.sqrt 3) * ∑ t ∈ F, triAreaPt (q t.1) (q t.2.1) (q t.2.2) ≤ L ^ 2 / 2 := by
    calc (2 / Real.sqrt 3) * ∑ t ∈ F, triAreaPt (q t.1) (q t.2.1) (q t.2.2)
      _ ≤ (2 / Real.sqrt 3) * ((Real.sqrt 3 / 4) * L ^ 2) :=
        mul_le_mul_of_nonneg_left harea_le (by positivity)
      _ = L ^ 2 / 2 := by field_simp [hs3_ne]; ring
  have heuler_real : (2 : ℝ) * (m : ℝ) = 2 + (F.card : ℝ) + (B.card : ℝ) := by
    exact_mod_cast heuler
  linarith

lemma folkman_graham_gp {m : ℕ} (hm : 3 ≤ m) {L : ℝ} (hL : 0 < L)
    (q : Fin m → P2)
    (hq_mem : ∀ i, q i ∈ eqTriHalf L)
    (hq_sep : ∀ i j, i ≠ j → 1 ≤ dist (q i) (q j))
    (hq_x : ∀ i j, i < j → (q i) 0 < (q j) 0)
    (hq_nocol : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → det2 (q j - q i) (q k - q i) ≠ 0) :
    (m : ℝ) ≤ (L + 1) * (L + 2) / 2 :=
  folkman_graham_gp_glue
    edgeTau_le_boundary delaunay_flip_algebra folkman_graham_local_ineq
    perimeter_le shoelace_area_le valid_shoelace_sum
    exists_initial_triangulation flip_valid
    hm hL q hq_mem hq_sep hq_x hq_nocol

lemma folkman_graham_triangle_tail
    (h_perturb : ∀ {m : ℕ} {L : ℝ}, 0 < L → ∀ (p : Fin m → P2),
      (∀ i, p i ∈ eqTriHalf L) → (∀ i j, i ≠ j → 1 ≤ dist (p i) (p j)) →
      ∀ {ε : ℝ}, 0 < ε → ∃ L' : ℝ, 0 < L' ∧ L' ≤ L + ε ∧
        ∃ q : Fin m → P2, (∀ i, q i ∈ eqTriHalf L') ∧ (∀ i j, i ≠ j → 1 ≤ dist (q i) (q j)) ∧
          (∀ i j, i < j → (q i) 0 < (q j) 0) ∧
          (∀ i j k, i ≠ j → j ≠ k → i ≠ k → det2 (q j - q i) (q k - q i) ≠ 0))
    (h_gp : ∀ {m : ℕ}, 3 ≤ m → ∀ {L : ℝ}, 0 < L → ∀ (q : Fin m → P2),
      (∀ i, q i ∈ eqTriHalf L) → (∀ i j, i ≠ j → 1 ≤ dist (q i) (q j)) →
      (∀ i j, i < j → (q i) 0 < (q j) 0) →
      (∀ i j k, i ≠ j → j ≠ k → i ≠ k → det2 (q j - q i) (q k - q i) ≠ 0) →
      (m : ℝ) ≤ (L + 1) * (L + 2) / 2)
    {m : ℕ} (hm : 3 ≤ m) {L : ℝ} (hL : 0 < L)
    (p : Fin m → P2) (hp_mem : ∀ i, p i ∈ eqTriHalf L)
    (hp_sep : ∀ i j, i ≠ j → 1 ≤ dist (p i) (p j)) :
    (m : ℝ) ≤ (L + 1) * (L + 2) / 2 := by
  by_contra h_gt_not
  have h_gt : (L + 1) * (L + 2) / 2 < (m : ℝ) := lt_of_not_ge h_gt_not
  set δ := (m : ℝ) - (L + 1) * (L + 2) / 2
  have hδ : 0 < δ := sub_pos.mpr h_gt
  set ε := min (1 : ℝ) (δ / (L + 3))
  have hε_pos : 0 < ε := lt_min one_pos (div_pos hδ (by linarith))
  have hε_le1 : ε ≤ 1 := min_le_left _ _
  have hε_bound : ε * (L + 3) ≤ δ := by
    have := min_le_right (1 : ℝ) (δ / (L + 3))
    exact (le_div_iff₀ (by linarith)).mp this
  rcases h_perturb hL p hp_mem hp_sep hε_pos with ⟨L', hL'_pos, hL'_le, q, hq_mem, hq_sep, hq_x, hq_col⟩
  have hgp_le := h_gp hm hL'_pos q hq_mem hq_sep hq_x hq_col
  have hmon : (L' + 1) * (L' + 2) / 2 ≤ (L + ε + 1) * (L + ε + 2) / 2 := by
    nlinarith
  have hexp : (L + ε + 1) * (L + ε + 2) / 2 = (L + 1) * (L + 2) / 2 + ε * (2 * L + 3 + ε) / 2 := by ring
  have hstrict : ε * (2 * L + 3 + ε) / 2 < ε * (L + 3) := by nlinarith
  dsimp [δ] at hε_bound
  linarith

lemma oler_main_tail
    (h_mem_iff : ∀ {a : ℝ}, 0 ≤ a → ∀ z : P2, z ∈ eqTriangle a ↔ z ∈ eqTriHalf a)
    (h_upper : ∀ k : ℕ, 2 ≤ k → Packs (k * (k + 1) / 2) (2 * ((k : ℝ) - 1) + 2 * Real.sqrt 3))
    (h_shrink : ∀ {m : ℕ}, 2 ≤ m → ∀ {a : ℝ}, 0 ≤ a → Packs m a →
      2 * Real.sqrt 3 < a ∧ ∃ p : Fin m → P2,
        (∀ i, p i ∈ eqTriangle ((a - 2 * Real.sqrt 3) / 2)) ∧
        (∀ i j, i ≠ j → 1 ≤ dist (p i) (p j)))
    (h_fg : ∀ {m : ℕ}, 3 ≤ m → ∀ {L : ℝ}, 0 < L → ∀ (p : Fin m → P2),
      (∀ i, p i ∈ eqTriHalf L) → (∀ i j, i ≠ j → 1 ≤ dist (p i) (p j)) →
      (m : ℝ) ≤ (L + 1) * (L + 2) / 2) :
    OMA.R_wp_erdos_oler_conjecture_R1.H1 := by
  intro k hk
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hkr : (2 : ℝ) ≤ k := by exact_mod_cast hk
  set m := k * (k + 1) / 2
  have hm_two : 2 * m = k * (k + 1) := by
    dsimp [m]
    exact Nat.mul_div_cancel' (Nat.even_iff.mp (Nat.even_mul_succ_self k) |> fun h => Nat.dvd_of_mod_eq_zero h)
  have hm3 : 3 ≤ m := by
    have : 6 ≤ k * (k + 1) := Nat.mul_le_mul hk (by omega : 3 ≤ k + 1)
    omega
  set a0 := 2 * ((k : ℝ) - 1) + 2 * Real.sqrt 3
  have ha0 : 0 ≤ a0 := by dsimp [a0]; linarith
  have hpack0 : Packs m a0 := h_upper k hk
  let S : Set ℝ := {a : ℝ | 0 ≤ a ∧ Packs m a}
  have hbdd : BddBelow S := ⟨0, fun a ha => ha.1⟩
  have hne : S.Nonempty := ⟨a0, ha0, hpack0⟩
  change sInf S = a0
  apply le_antisymm
  · exact csInf_le hbdd ⟨ha0, hpack0⟩
  · apply le_csInf hne
    rintro a ⟨ha, hp⟩
    rcases h_shrink (by omega : 2 ≤ m) ha hp with ⟨ha_gt, p, hp_mem, hp_sep⟩
    set L := (a - 2 * Real.sqrt 3) / 2
    have hL_pos : 0 < L := by dsimp [L]; linarith
    have hp_half : ∀ i, p i ∈ eqTriHalf L := fun i => (h_mem_iff hL_pos.le (p i)).mp (hp_mem i)
    have hfg := h_fg hm3 hL_pos p hp_half hp_sep
    have hm_real : (m : ℝ) = (k : ℝ) * ((k : ℝ) + 1) / 2 := by
      have hcast : (2 : ℝ) * (m : ℝ) = (k : ℝ) * ((k : ℝ) + 1) := by exact_mod_cast hm_two
      linarith
    rw [hm_real] at hfg
    have hquad : 0 ≤ (L - ((k : ℝ) - 1)) * (L + (k : ℝ) + 2) := by
      have hid : (L - ((k : ℝ) - 1)) * (L + (k : ℝ) + 2) =
          (L + 1) * (L + 2) - (k : ℝ) * ((k : ℝ) + 1) := by ring
      linarith
    have hpos_fac : 0 < L + (k : ℝ) + 2 := by linarith
    have hL_ge : (k : ℝ) - 1 ≤ L := by
      have := nonneg_of_mul_nonneg_left hquad hpos_fac
      linarith
    dsimp [a0, L] at hL_ge ⊢
    linarith

lemma folkman_graham_triangle {m : ℕ} (hm : 3 ≤ m) {L : ℝ} (hL : 0 < L)
    (p : Fin m → P2) (hp_mem : ∀ i, p i ∈ eqTriHalf L)
    (hp_sep : ∀ i j, i ≠ j → 1 ≤ dist (p i) (p j)) :
    (m : ℝ) ≤ (L + 1) * (L + 2) / 2 :=
  folkman_graham_triangle_tail perturb_general_position folkman_graham_gp hm hL p hp_mem hp_sep

lemma oler_main : OMA.R_wp_erdos_oler_conjecture_R1.H1 :=
  oler_main_tail mem_eqTriangle_iff packs_upper packs_shrink folkman_graham_triangle

end OlerProof

theorem OMA.solution : OMA.R_wp_erdos_oler_conjecture_R1.H1 :=
  OlerProof.oler_main
