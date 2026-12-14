import OMAStatements.S_mo_488033

/-!
# Proof of MathOverflow 488033: Unifying Three Versions of the Maximal Ergodic Theorem

We prove all four parts of the main theorem with zero additional imports beyond the
statement module:

1. **Section 1**: Discrete layer-cake summation by parts combined with pointwise Young's
   inequality yields both the general `(c, p)` strong-type bound and the sharp Wiener-Doob
   `(p / (p - 1)) ^ p` bound from localized weak-type `(1,1)` inequalities.
2. **Section 2**: Garsia's argument proves Hopf's localized weak-type `(1,1)` maximal ergodic
   inequality for positive Dunford-Schwartz operators, and Section 1 immediately yields the
   strong-type `(p,p)` corollary.
3. **Section 3**: Disjoint-support shaving induction proves the Rota-Dunford-Schwartz maximal
   inequality for sequences satisfying `T₀ = I` and `T_{j+1} T_j = T_{j+1}`, and Section 1
   immediately yields the strong-type `(p,p)` corollary.
4. **Section 4**: Combining Version 1 at `p = 2` for `Q = P²` with an elementary telescoping
   square-function identity and summation by parts yields Stein's `L²` maximal ergodic bound
   with universal constant `18`, together with the `L∞` contraction bound.
-/

open scoped BigOperators

namespace OMA.P_mo_488033

open OMA.S_mo_488033

/-! ### Section 1: Master Localized Weak-Type `(1,1)` to Strong-Type `(p,p)` Principle -/

/-- Elementary Young-inequality bound `(v^p - u^p) / v ≤ (p / (p - 1)) * (v^(p-1) - u^(p-1))`
for `0 ≤ u < v` and `p > 1`. -/
private lemma rpow_diff_div_le {u v p : ℝ} (hu : 0 ≤ u) (huv : u < v) (hp : 1 < p) :
    (v ^ p - u ^ p) / v ≤ (p / (p - 1)) * (v ^ (p - 1) - u ^ (p - 1)) := by
  have hv : 0 < v := lt_of_le_of_lt hu huv
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  let x : ℝ := u / v
  have hx0 : 0 ≤ x := div_nonneg hu hv.le
  have hq : p.HolderConjugate (p / (p - 1)) := Real.holderConjugate_iff.mpr ⟨hp, by
    field_simp; ring⟩
  have hyoung := Real.young_inequality_of_nonneg (a := (1 : ℝ)) (b := x ^ (p - 1))
    zero_le_one (Real.rpow_nonneg hx0 _) hq
  have hxp : (x ^ (p - 1)) ^ (p / (p - 1)) = x ^ p := by
    rw [← Real.rpow_mul hx0]
    congr 1
    field_simp
  rw [Real.one_rpow, one_mul, hxp] at hyoung
  have hkey : 1 - x ^ p ≤ (p / (p - 1)) * (1 - x ^ (p - 1)) := by
    have hmul : p * x ^ (p - 1) ≤ 1 + (p - 1) * x ^ p := by
      have := mul_le_mul_of_nonneg_left hyoung hp0.le
      have hrhs : p * (1 / p + x ^ p / (p / (p - 1))) = 1 + (p - 1) * x ^ p := by
        field_simp
      linarith
    have hmul2 : (p - 1) * (1 - x ^ p) ≤ p * (1 - x ^ (p - 1)) := by linarith
    rw [div_mul_eq_mul_div, le_div_iff₀ hp1]
    linarith
  have hv1 : 0 < v ^ (p - 1) := Real.rpow_pos_of_pos hv _
  have hscaled := mul_le_mul_of_nonneg_left hkey hv1.le
  have hlhs : v ^ (p - 1) * (1 - x ^ p) = (v ^ p - u ^ p) / v := by
    have hx_rpow : x ^ p = u ^ p / v ^ p := Real.div_rpow hu hv.le p
    rw [hx_rpow]
    have hvp : v ^ (p - 1) * v = v ^ p := by
      rw [← Real.rpow_add_one hv.ne', sub_add_cancel]
    have hvp_ne : v ^ p ≠ 0 := (Real.rpow_pos_of_pos hv p).ne'
    have hvp1_ne : v ^ (p - 1) ≠ 0 := hv1.ne'
    field_simp [hv.ne', hvp_ne, hvp1_ne]
    rw [← hvp]; ring
  have hrhs : v ^ (p - 1) * ((p / (p - 1)) * (1 - x ^ (p - 1))) =
      (p / (p - 1)) * (v ^ (p - 1) - u ^ (p - 1)) := by
    have hx_rpow : x ^ (p - 1) = u ^ (p - 1) / v ^ (p - 1) := Real.div_rpow hu hv.le (p - 1)
    rw [hx_rpow]
    have hvp1_ne : v ^ (p - 1) ≠ 0 := hv1.ne'
    field_simp [hvp1_ne]
  linarith

/-- Discrete telescoping identity for `r > 0` along a strictly increasing grid `t` starting at `0`
that contains `a`. -/
private lemma rpow_eq_sum_grid_diffs {m : ℕ} (t : Fin (m + 1) → ℝ) (ht0 : t 0 = 0)
    (ht_mono : StrictMono t) {r : ℝ} (hr : 0 < r) {a : ℝ} (ha : a ∈ Set.range t) :
    a ^ r = ∑ k : Fin m, if t k.succ ≤ a then (t k.succ) ^ r - (t k.castSucc) ^ r else 0 := by
  classical
  rcases ha with ⟨j, rfl⟩
  induction j using Fin.induction with
  | zero =>
    rw [ht0, Real.zero_rpow hr.ne']
    symm
    apply Finset.sum_eq_zero
    intro k _
    have hlt : 0 < t k.succ := ht0 ▸ ht_mono (Fin.succ_pos k)
    simp [not_le.mpr hlt]
  | succ i ih =>
    have hsplit : ∀ k : Fin m,
        (if t k.succ ≤ t i.succ then (t k.succ) ^ r - (t k.castSucc) ^ r else 0) =
        (if t k.succ ≤ t i.castSucc then (t k.succ) ^ r - (t k.castSucc) ^ r else 0) +
        (if k = i then (t i.succ) ^ r - (t i.castSucc) ^ r else 0) := by
      intro k
      by_cases hki : k = i
      · subst hki
        have h2 : ¬ t k.succ ≤ t k.castSucc := not_le.mpr (ht_mono (Fin.castSucc_lt_succ (i := k)))
        simp [h2]
      · have hiff : t k.succ ≤ t i.succ ↔ t k.succ ≤ t i.castSucc := by
          rw [ht_mono.le_iff_le, ht_mono.le_iff_le]
          constructor
          · intro h
            have hlt : k.succ < i.succ := lt_of_le_of_ne h (fun heq => hki (Fin.succ_injective _ heq))
            exact Fin.le_castSucc_iff.mpr hlt
          · intro h
            exact le_trans h (le_of_lt (Fin.castSucc_lt_succ (i := i)))
        simp [hki, hiff]
    simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    linarith

/-- Swapping the discrete layer-cake sum over grid steps and points in `X`. -/
private lemma sum_grid_layercake {X : Type*} [Fintype X] {m : ℕ} (t : Fin (m + 1) → ℝ)
    (ht0 : t 0 = 0) (ht_mono : StrictMono t) {r : ℝ} (hr : 0 < r)
    (coeff g : X → ℝ) (hg : ∀ x, g x ∈ Set.range t) :
    ∑ x : X, coeff x * (g x) ^ r =
      ∑ k : Fin m, ((t k.succ) ^ r - (t k.castSucc) ^ r) *
        ∑ x ∈ Finset.univ.filter (fun x => t k.succ ≤ g x), coeff x := by
  classical
  calc
    ∑ x : X, coeff x * (g x) ^ r
        = ∑ x : X, coeff x *
            ∑ k : Fin m, if t k.succ ≤ g x then (t k.succ) ^ r - (t k.castSucc) ^ r else 0 := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [rpow_eq_sum_grid_diffs t ht0 ht_mono hr (hg x)]
    _ = ∑ x : X, ∑ k : Fin m,
          if t k.succ ≤ g x then ((t k.succ) ^ r - (t k.castSucc) ^ r) * coeff x else 0 := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          split_ifs <;> ring
    _ = ∑ k : Fin m, ∑ x : X,
          if t k.succ ≤ g x then ((t k.succ) ^ r - (t k.castSucc) ^ r) * coeff x else 0 := by
          rw [Finset.sum_comm]
    _ = ∑ k : Fin m, ((t k.succ) ^ r - (t k.castSucc) ^ r) *
          ∑ x ∈ Finset.univ.filter (fun x => t k.succ ≤ g x), coeff x := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum, Finset.sum_filter]

/-- Left-limit upgrade: if `u * A ≤ B` for every `u` in `(a, b)`, then `b * A ≤ B`. -/
private lemma mul_le_of_forall_lt {a b A B : ℝ} (hab : a < b) (hA : 0 ≤ A)
    (h : ∀ u, a < u → u < b → u * A ≤ B) : b * A ≤ B := by
  by_contra hlt
  push Not at hlt
  have hApos : 0 < A := by
    by_contra hA0
    have hAeq : A = 0 := le_antisymm (not_lt.mp hA0) hA
    have hmid := h ((a + b) / 2) (by linarith) (by linarith)
    rw [hAeq, mul_zero] at hmid hlt
    linarith
  let eps : ℝ := min ((b - a) / 2) ((b * A - B) / (2 * A))
  have heps_pos : 0 < eps := lt_min (by linarith) (div_pos (by linarith) (by linarith))
  have heps1 : eps ≤ (b - a) / 2 := min_le_left _ _
  have heps2 : eps ≤ (b * A - B) / (2 * A) := min_le_right _ _
  have hu := h (b - eps) (by linarith) (by linarith)
  have hmul : eps * A ≤ (b * A - B) / 2 := by
    have := mul_le_mul_of_nonneg_right heps2 hApos.le
    have hcancel : (b * A - B) / (2 * A) * A = (b * A - B) / 2 := by
      field_simp [hApos.ne']
    linarith
  linarith

open Classical in
/-- Master strong-type `(p,p)` bound from a localized weak-type `(1,1)` inequality at level `c`. -/
private lemma master_lp_of_weak_union {X : Type*} [Fintype X] (w : X → ℝ) (hw : ∀ x, 0 ≤ w x)
    (M f : X → ℝ) (hM : ∀ x, 0 ≤ M x) {c p : ℝ} (hc : 0 < c) (hp : 1 < p)
    (hweak : ∀ t : ℝ, 0 < t →
      t * ∑ x ∈ Finset.univ.filter (fun x => M x > c * t ∨ |f x| > t), w x ≤
        ∑ x ∈ Finset.univ.filter (fun x => M x > c * t ∨ |f x| > t), w x * |f x|) :
    ∑ x, w x * (M x) ^ p ≤
      (2 * c ^ p * (2 ^ (p - 1) + p) / (p - 1)) * ∑ x, w x * |f x| ^ p := by
  classical
  let g : X → ℝ := fun x => M x / c
  have hg_nonneg : ∀ x, 0 ≤ g x := fun x => div_nonneg (hM x) hc.le
  let S : Finset ℝ :=
    ({0} ∪ Finset.univ.image g) ∪ Finset.univ.image (fun x => |f x|)
  have h0S : (0 : ℝ) ∈ S := by simp [S]
  have hS_nonneg : ∀ r ∈ S, 0 ≤ r := by
    intro r hr
    simp only [S, Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ,
      true_and] at hr
    rcases hr with (rfl | ⟨x, rfl⟩) | ⟨x, rfl⟩
    · exact le_rfl
    · exact hg_nonneg x
    · exact abs_nonneg _
  have hcard_pos : 0 < S.card := Finset.card_pos.mpr ⟨0, h0S⟩
  obtain ⟨m, hm⟩ : ∃ m : ℕ, S.card = m + 1 := Nat.exists_eq_succ_of_ne_zero hcard_pos.ne'
  let e : Fin (m + 1) ↪o ℝ := S.orderEmbOfFin hm
  let t : Fin (m + 1) → ℝ := fun i => e i
  have ht_mono : StrictMono t := e.strictMono
  have ht_mem : ∀ i, t i ∈ S := fun i => Finset.orderEmbOfFin_mem S hm i
  have ht_range : Set.range t = (S : Set ℝ) := by
    ext r
    constructor
    · rintro ⟨i, rfl⟩; exact ht_mem i
    · intro hr
      have : r ∈ Set.range (S.orderEmbOfFin hm) := by
        rw [Finset.range_orderEmbOfFin]
        exact hr
      exact this
  have ht0 : t 0 = 0 := by
    apply le_antisymm
    · have : (0 : ℝ) ∈ Set.range t := by rw [ht_range]; exact h0S
      rcases this with ⟨j, hj⟩
      rw [← hj]
      exact ht_mono.monotone (Fin.zero_le j)
    · exact hS_nonneg (t 0) (ht_mem 0)
  have hg_range : ∀ x, g x ∈ Set.range t := by
    intro x; rw [ht_range]; simp [S]
  have hf_range : ∀ x, |f x| ∈ Set.range t := by
    intro x; rw [ht_range]; simp [S]
  -- Step 1: On each grid interval `(t k.castSucc, t k.succ)`, level sets are constant.
  have hstep : ∀ k : Fin m,
      t k.succ * ∑ x ∈ Finset.univ.filter (fun x => t k.succ ≤ g x), w x ≤
        ∑ x ∈ Finset.univ.filter (fun x => t k.succ ≤ g x), w x * |f x| +
        ∑ x ∈ Finset.univ.filter (fun x => t k.succ ≤ |f x|), w x * |f x| := by
    intro k
    have hlt : t k.castSucc < t k.succ := ht_mono (Fin.castSucc_lt_succ (i := k))
    have htk0 : 0 ≤ t k.castSucc := hS_nonneg _ (ht_mem k.castSucc)
    have hA_nonneg : 0 ≤ ∑ x ∈ Finset.univ.filter (fun x => t k.succ ≤ g x), w x :=
      Finset.sum_nonneg fun x _ => hw x
    apply mul_le_of_forall_lt hlt hA_nonneg
    intro u hu1 hu2
    have hu_pos : 0 < u := lt_of_le_of_lt htk0 hu1
    have hiff_g : ∀ x : X, M x > c * u ↔ t k.succ ≤ g x := by
      intro x
      have h1 : M x > c * u ↔ u < g x := by
        simp only [g, gt_iff_lt, lt_div_iff₀ hc, mul_comm]
      rw [h1]
      rcases hg_range x with ⟨j, hj⟩
      rw [← hj]
      constructor
      · intro hju
        have hlt_j : t k.castSucc < t j := lt_trans hu1 hju
        have hlt_idx : k.castSucc < j := ht_mono.lt_iff_lt.mp hlt_j
        exact ht_mono.monotone (show k.succ ≤ j from Nat.succ_le_of_lt hlt_idx)
      · intro hle
        exact lt_of_lt_of_le hu2 hle
    have hiff_f : ∀ x : X, |f x| > u ↔ t k.succ ≤ |f x| := by
      intro x
      rcases hf_range x with ⟨j, hj⟩
      rw [← hj]
      constructor
      · intro hju
        have hlt_j : t k.castSucc < t j := lt_trans hu1 hju
        have hlt_idx : k.castSucc < j := ht_mono.lt_iff_lt.mp hlt_j
        exact ht_mono.monotone (show k.succ ≤ j from Nat.succ_le_of_lt hlt_idx)
      · intro hle
        exact lt_of_lt_of_le hu2 hle
    have hfilt_eq : Finset.univ.filter (fun x => M x > c * u ∨ |f x| > u) =
        Finset.univ.filter (fun x => t k.succ ≤ g x) ∪
        Finset.univ.filter (fun x => t k.succ ≤ |f x|) := by
      ext x
      simp [hiff_g x, hiff_f x]
    have hsub : Finset.univ.filter (fun x => t k.succ ≤ g x) ⊆
        Finset.univ.filter (fun x => M x > c * u ∨ |f x| > u) := by
      rw [hfilt_eq]; exact Finset.subset_union_left
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => hw x)
    have h2 := hweak u hu_pos
    have h3 : ∑ x ∈ Finset.univ.filter (fun x => M x > c * u ∨ |f x| > u), w x * |f x| ≤
        ∑ x ∈ Finset.univ.filter (fun x => t k.succ ≤ g x), w x * |f x| +
        ∑ x ∈ Finset.univ.filter (fun x => t k.succ ≤ |f x|), w x * |f x| := by
      rw [hfilt_eq]
      have hui := Finset.sum_union_inter (s₁ := Finset.univ.filter (fun x => t k.succ ≤ g x))
        (s₂ := Finset.univ.filter (fun x => t k.succ ≤ |f x|)) (f := fun x => w x * |f x|)
      have hinter : 0 ≤ ∑ x ∈ Finset.univ.filter (fun x => t k.succ ≤ g x) ∩
          Finset.univ.filter (fun x => t k.succ ≤ |f x|), w x * |f x| :=
        Finset.sum_nonneg fun x _ => mul_nonneg (hw x) (abs_nonneg _)
      linarith
    calc
      u * ∑ x ∈ Finset.univ.filter (fun x => t k.succ ≤ g x), w x
          ≤ u * ∑ x ∈ Finset.univ.filter (fun x => M x > c * u ∨ |f x| > u), w x :=
            mul_le_mul_of_nonneg_left h1 hu_pos.le
      _ ≤ ∑ x ∈ Finset.univ.filter (fun x => M x > c * u ∨ |f x| > u), w x * |f x| := h2
      _ ≤ _ := h3
  -- Step 2: Multiply by `(t_{k+1}^p - t_k^p) / t_{k+1}` and sum over `k : Fin m`.
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have hsum_ineq :
      ∑ x : X, w x * (g x) ^ p ≤
        (p / (p - 1)) * (∑ x : X, w x * |f x| * (g x) ^ (p - 1) +
          ∑ x : X, w x * |f x| * |f x| ^ (p - 1)) := by
    rw [sum_grid_layercake t ht0 ht_mono hp0 w g hg_range,
      sum_grid_layercake t ht0 ht_mono hp1 (fun x => w x * |f x|) g hg_range,
      sum_grid_layercake t ht0 ht_mono hp1 (fun x => w x * |f x|) (fun x => |f x|) hf_range,
      ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have hlt : t k.castSucc < t k.succ := ht_mono (Fin.castSucc_lt_succ (i := k))
    have htk0 : 0 ≤ t k.castSucc := hS_nonneg _ (ht_mem k.castSucc)
    have htk1_pos : 0 < t k.succ := lt_of_le_of_lt htk0 hlt
    have hdiff_nonneg : 0 ≤ (t k.succ) ^ p - (t k.castSucc) ^ p :=
      sub_nonneg.mpr (Real.rpow_le_rpow htk0 hlt.le hp0.le)
    have hratio := rpow_diff_div_le htk0 hlt hp
    have hrhs_nonneg : 0 ≤ ∑ x ∈ Finset.univ.filter (fun x => t k.succ ≤ g x), w x * |f x| +
        ∑ x ∈ Finset.univ.filter (fun x => t k.succ ≤ |f x|), w x * |f x| :=
      add_nonneg (Finset.sum_nonneg fun x _ => mul_nonneg (hw x) (abs_nonneg _))
        (Finset.sum_nonneg fun x _ => mul_nonneg (hw x) (abs_nonneg _))
    calc
      ((t k.succ) ^ p - (t k.castSucc) ^ p) *
          ∑ x ∈ Finset.univ.filter (fun x => t k.succ ≤ g x), w x
          = ((t k.succ) ^ p - (t k.castSucc) ^ p) / t k.succ *
              (t k.succ * ∑ x ∈ Finset.univ.filter (fun x => t k.succ ≤ g x), w x) := by
            field_simp [htk1_pos.ne']
      _ ≤ ((t k.succ) ^ p - (t k.castSucc) ^ p) / t k.succ *
            (∑ x ∈ Finset.univ.filter (fun x => t k.succ ≤ g x), w x * |f x| +
             ∑ x ∈ Finset.univ.filter (fun x => t k.succ ≤ |f x|), w x * |f x|) :=
            mul_le_mul_of_nonneg_left (hstep k) (div_nonneg hdiff_nonneg htk1_pos.le)
      _ ≤ (p / (p - 1)) * ((t k.succ) ^ (p - 1) - (t k.castSucc) ^ (p - 1)) *
            (∑ x ∈ Finset.univ.filter (fun x => t k.succ ≤ g x), w x * |f x| +
             ∑ x ∈ Finset.univ.filter (fun x => t k.succ ≤ |f x|), w x * |f x|) :=
            mul_le_mul_of_nonneg_right hratio hrhs_nonneg
      _ = (p / (p - 1)) * (((t k.succ) ^ (p - 1) - (t k.castSucc) ^ (p - 1)) *
            ∑ x ∈ Finset.univ.filter (fun x => t k.succ ≤ g x), w x * |f x| +
            ((t k.succ) ^ (p - 1) - (t k.castSucc) ^ (p - 1)) *
            ∑ x ∈ Finset.univ.filter (fun x => t k.succ ≤ |f x|), w x * |f x|) := by
            ring
  -- Step 3: Apply pointwise Young's inequality to absorb `g^p`.
  have hq : p.HolderConjugate (p / (p - 1)) := Real.holderConjugate_iff.mpr ⟨hp, by
    field_simp; ring⟩
  let alpha : ℝ := (2 : ℝ) ^ ((p - 1) / p)
  have halpha_pos : 0 < alpha := Real.rpow_pos_of_pos two_pos _
  have halpha_p : alpha ^ p = (2 : ℝ) ^ (p - 1) := by
    simp only [alpha, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1; field_simp
  have halpha_q : alpha ^ (p / (p - 1)) = 2 := by
    simp only [alpha, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have : (p - 1) / p * (p / (p - 1)) = 1 := by field_simp
    rw [this, Real.rpow_one]
  have hpoint : ∀ x : X,
      (p / (p - 1)) * (w x * |f x| * (g x) ^ (p - 1)) ≤
        ((2 : ℝ) ^ (p - 1) / (p - 1)) * (w x * |f x| ^ p) + (1 / 2) * (w x * (g x) ^ p) := by
    intro x
    have hy := Real.young_inequality_of_nonneg (a := alpha * |f x|)
      (b := alpha⁻¹ * (g x) ^ (p - 1))
      (mul_nonneg halpha_pos.le (abs_nonneg _))
      (mul_nonneg (inv_nonneg.mpr halpha_pos.le) (Real.rpow_nonneg (hg_nonneg x) _)) hq
    have hprod : (alpha * |f x|) * (alpha⁻¹ * (g x) ^ (p - 1)) = |f x| * (g x) ^ (p - 1) := by
      field_simp [halpha_pos.ne']
    have ha_pow : (alpha * |f x|) ^ p = (2 : ℝ) ^ (p - 1) * |f x| ^ p := by
      rw [Real.mul_rpow halpha_pos.le (abs_nonneg _), halpha_p]
    have hb_pow : (alpha⁻¹ * (g x) ^ (p - 1)) ^ (p / (p - 1)) = (1 / 2) * (g x) ^ p := by
      rw [Real.mul_rpow (inv_nonneg.mpr halpha_pos.le) (Real.rpow_nonneg (hg_nonneg x) _),
        Real.inv_rpow halpha_pos.le, halpha_q, ← Real.rpow_mul (hg_nonneg x)]
      have hmul : (p - 1) * (p / (p - 1)) = p := by field_simp
      rw [hmul]; ring
    rw [hprod, ha_pow, hb_pow] at hy
    have hscaled := mul_le_mul_of_nonneg_left hy
      (mul_nonneg (div_nonneg hp0.le hp1.le) (hw x))
    have hlhs : (p / (p - 1)) * w x * (|f x| * (g x) ^ (p - 1)) =
        (p / (p - 1)) * (w x * |f x| * (g x) ^ (p - 1)) := by ring
    have hrhs : (p / (p - 1)) * w x *
        ((2 : ℝ) ^ (p - 1) * |f x| ^ p / p + 1 / 2 * (g x) ^ p / (p / (p - 1))) =
        ((2 : ℝ) ^ (p - 1) / (p - 1)) * (w x * |f x| ^ p) + (1 / 2) * (w x * (g x) ^ p) := by
      field_simp [hp0.ne', hp1.ne']
    linarith
  have hsum_young :
      (p / (p - 1)) * ∑ x : X, w x * |f x| * (g x) ^ (p - 1) ≤
        ((2 : ℝ) ^ (p - 1) / (p - 1)) * ∑ x : X, w x * |f x| ^ p +
        (1 / 2) * ∑ x : X, w x * (g x) ^ p := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun x _ => hpoint x
  have hf_pow : ∑ x : X, w x * |f x| * |f x| ^ (p - 1) = ∑ x : X, w x * |f x| ^ p := by
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hfx : |f x| = 0
    · simp [hfx, Real.zero_rpow hp0.ne']
    · have hfx_pos : 0 < |f x| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hfx)
      rw [mul_assoc, ← Real.rpow_one_add' hfx_pos.le (by linarith)]
      ring_nf
  have hhalf : (1 / 2) * ∑ x : X, w x * (g x) ^ p ≤
      (((2 : ℝ) ^ (p - 1) + p) / (p - 1)) * ∑ x : X, w x * |f x| ^ p := by
    have hcomb : ∑ x : X, w x * (g x) ^ p ≤
        ((2 : ℝ) ^ (p - 1) / (p - 1)) * ∑ x : X, w x * |f x| ^ p +
        (1 / 2) * ∑ x : X, w x * (g x) ^ p +
        (p / (p - 1)) * ∑ x : X, w x * |f x| ^ p := by
      rw [mul_add, hf_pow] at hsum_ineq
      linarith
    have hadd : ((2 : ℝ) ^ (p - 1) / (p - 1)) * ∑ x : X, w x * |f x| ^ p +
        (p / (p - 1)) * ∑ x : X, w x * |f x| ^ p =
        (((2 : ℝ) ^ (p - 1) + p) / (p - 1)) * ∑ x : X, w x * |f x| ^ p := by
      ring
    linarith
  have hM_eq : ∑ x : X, w x * (M x) ^ p = c ^ p * ∑ x : X, w x * (g x) ^ p := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hgx : (g x) ^ p = (M x) ^ p / c ^ p := Real.div_rpow (hM x) hc.le p
    rw [hgx]
    have hcp_ne : c ^ p ≠ 0 := (Real.rpow_pos_of_pos hc p).ne'
    field_simp [hcp_ne]
  rw [hM_eq]
  have hcp_pos : 0 < c ^ p := Real.rpow_pos_of_pos hc p
  have hmul := mul_le_mul_of_nonneg_left hhalf (by positivity : 0 ≤ 2 * c ^ p)
  have hlhs_eq : 2 * c ^ p * ((1 / 2) * ∑ x : X, w x * (g x) ^ p) =
      c ^ p * ∑ x : X, w x * (g x) ^ p := by ring
  have hrhs_eq : 2 * c ^ p * ((((2 : ℝ) ^ (p - 1) + p) / (p - 1)) * ∑ x : X, w x * |f x| ^ p) =
      (2 * c ^ p * (2 ^ (p - 1) + p) / (p - 1)) * ∑ x : X, w x * |f x| ^ p := by ring
  linarith

open Classical in
/-- Sharp Wiener-Doob strong-type `(p,p)` bound from Hopf's localized weak-type `(1,1)` bound. -/
private lemma master_lp_of_weak_hopf {X : Type*} [Fintype X] (w : X → ℝ) (hw : ∀ x, 0 ≤ w x)
    (M f : X → ℝ) (hM : ∀ x, 0 ≤ M x) {p : ℝ} (hp : 1 < p)
    (hweak : ∀ t : ℝ, 0 < t →
      t * ∑ x ∈ Finset.univ.filter (fun x => M x > t), w x ≤
        ∑ x ∈ Finset.univ.filter (fun x => M x > t), w x * |f x|) :
    ∑ x, w x * (M x) ^ p ≤ (p / (p - 1)) ^ p * ∑ x, w x * |f x| ^ p := by
  classical
  let S : Finset ℝ := {0} ∪ Finset.univ.image M
  have h0S : (0 : ℝ) ∈ S := by simp [S]
  have hS_nonneg : ∀ r ∈ S, 0 ≤ r := by
    intro r hr
    simp only [S, Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ,
      true_and] at hr
    rcases hr with rfl | ⟨x, rfl⟩
    · exact le_rfl
    · exact hM x
  have hcard_pos : 0 < S.card := Finset.card_pos.mpr ⟨0, h0S⟩
  obtain ⟨m, hm⟩ : ∃ m : ℕ, S.card = m + 1 := Nat.exists_eq_succ_of_ne_zero hcard_pos.ne'
  let e : Fin (m + 1) ↪o ℝ := S.orderEmbOfFin hm
  let t : Fin (m + 1) → ℝ := fun i => e i
  have ht_mono : StrictMono t := e.strictMono
  have ht_mem : ∀ i, t i ∈ S := fun i => Finset.orderEmbOfFin_mem S hm i
  have ht_range : Set.range t = (S : Set ℝ) := by
    ext r
    constructor
    · rintro ⟨i, rfl⟩; exact ht_mem i
    · intro hr
      have : r ∈ Set.range (S.orderEmbOfFin hm) := by
        rw [Finset.range_orderEmbOfFin]
        exact hr
      exact this
  have ht0 : t 0 = 0 := by
    apply le_antisymm
    · have : (0 : ℝ) ∈ Set.range t := by rw [ht_range]; exact h0S
      rcases this with ⟨j, hj⟩
      rw [← hj]
      exact ht_mono.monotone (Fin.zero_le j)
    · exact hS_nonneg (t 0) (ht_mem 0)
  have hM_range : ∀ x, M x ∈ Set.range t := by
    intro x; rw [ht_range]; simp [S]
  have hstep : ∀ k : Fin m,
      t k.succ * ∑ x ∈ Finset.univ.filter (fun x => t k.succ ≤ M x), w x ≤
        ∑ x ∈ Finset.univ.filter (fun x => t k.succ ≤ M x), w x * |f x| := by
    intro k
    have hlt : t k.castSucc < t k.succ := ht_mono (Fin.castSucc_lt_succ (i := k))
    have htk0 : 0 ≤ t k.castSucc := hS_nonneg _ (ht_mem k.castSucc)
    apply mul_le_of_forall_lt hlt (Finset.sum_nonneg fun x _ => hw x)
    intro u hu1 hu2
    have hu_pos : 0 < u := lt_of_le_of_lt htk0 hu1
    have hfilt_eq : Finset.univ.filter (fun x => M x > u) =
        Finset.univ.filter (fun x => t k.succ ≤ M x) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, gt_iff_lt]
      rcases hM_range x with ⟨j, hj⟩
      rw [← hj]
      constructor
      · intro hju
        have hlt_j : t k.castSucc < t j := lt_trans hu1 hju
        exact ht_mono.monotone (show k.succ ≤ j from Nat.succ_le_of_lt (ht_mono.lt_iff_lt.mp hlt_j))
      · intro hle
        exact lt_of_lt_of_le hu2 hle
    have h2 := hweak u hu_pos
    simpa [hfilt_eq] using h2
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have hsum_ineq :
      ∑ x : X, w x * (M x) ^ p ≤
        (p / (p - 1)) * ∑ x : X, w x * |f x| * (M x) ^ (p - 1) := by
    rw [sum_grid_layercake t ht0 ht_mono hp0 w M hM_range,
      sum_grid_layercake t ht0 ht_mono hp1 (fun x => w x * |f x|) M hM_range,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have hlt : t k.castSucc < t k.succ := ht_mono (Fin.castSucc_lt_succ (i := k))
    have htk0 : 0 ≤ t k.castSucc := hS_nonneg _ (ht_mem k.castSucc)
    have htk1_pos : 0 < t k.succ := lt_of_le_of_lt htk0 hlt
    have hdiff_nonneg : 0 ≤ (t k.succ) ^ p - (t k.castSucc) ^ p :=
      sub_nonneg.mpr (Real.rpow_le_rpow htk0 hlt.le hp0.le)
    have hratio := rpow_diff_div_le htk0 hlt hp
    have hrhs_nonneg : 0 ≤ ∑ x ∈ Finset.univ.filter (fun x => t k.succ ≤ M x), w x * |f x| :=
      Finset.sum_nonneg fun x _ => mul_nonneg (hw x) (abs_nonneg _)
    calc
      ((t k.succ) ^ p - (t k.castSucc) ^ p) *
          ∑ x ∈ Finset.univ.filter (fun x => t k.succ ≤ M x), w x
          = ((t k.succ) ^ p - (t k.castSucc) ^ p) / t k.succ *
              (t k.succ * ∑ x ∈ Finset.univ.filter (fun x => t k.succ ≤ M x), w x) := by
            field_simp [htk1_pos.ne']
      _ ≤ ((t k.succ) ^ p - (t k.castSucc) ^ p) / t k.succ *
            ∑ x ∈ Finset.univ.filter (fun x => t k.succ ≤ M x), w x * |f x| :=
            mul_le_mul_of_nonneg_left (hstep k) (div_nonneg hdiff_nonneg htk1_pos.le)
      _ ≤ (p / (p - 1)) * ((t k.succ) ^ (p - 1) - (t k.castSucc) ^ (p - 1)) *
            ∑ x ∈ Finset.univ.filter (fun x => t k.succ ≤ M x), w x * |f x| :=
            mul_le_mul_of_nonneg_right hratio hrhs_nonneg
      _ = (p / (p - 1)) * (((t k.succ) ^ (p - 1) - (t k.castSucc) ^ (p - 1)) *
            ∑ x ∈ Finset.univ.filter (fun x => t k.succ ≤ M x), w x * |f x|) := by
            ring
  have hq : p.HolderConjugate (p / (p - 1)) := Real.holderConjugate_iff.mpr ⟨hp, by
    field_simp; ring⟩
  have hpoint : ∀ x : X,
      (p / (p - 1)) * (w x * |f x| * (M x) ^ (p - 1)) ≤
        ((1 / p) * (p / (p - 1)) ^ p) * (w x * |f x| ^ p) +
        (1 - 1 / p) * (w x * (M x) ^ p) := by
    intro x
    have hy := Real.young_inequality_of_nonneg
      (a := (p / (p - 1)) * |f x|) (b := (M x) ^ (p - 1))
      (mul_nonneg (div_nonneg hp0.le hp1.le) (abs_nonneg _))
      (Real.rpow_nonneg (hM x) _) hq
    have ha_pow : ((p / (p - 1)) * |f x|) ^ p = (p / (p - 1)) ^ p * |f x| ^ p :=
      Real.mul_rpow (div_nonneg hp0.le hp1.le) (abs_nonneg _)
    have hb_pow : ((M x) ^ (p - 1)) ^ (p / (p - 1)) = (M x) ^ p := by
      rw [← Real.rpow_mul (hM x)]
      congr 1; field_simp
    rw [ha_pow, hb_pow] at hy
    have hscaled := mul_le_mul_of_nonneg_left hy (hw x)
    have hlhs : w x * (p / (p - 1) * |f x| * (M x) ^ (p - 1)) =
        (p / (p - 1)) * (w x * |f x| * (M x) ^ (p - 1)) := by ring
    have hrhs : w x * ((p / (p - 1)) ^ p * |f x| ^ p / p + (M x) ^ p / (p / (p - 1))) =
        ((1 / p) * (p / (p - 1)) ^ p) * (w x * |f x| ^ p) +
        (1 - 1 / p) * (w x * (M x) ^ p) := by
      field_simp [hp0.ne', hp1.ne']
    linarith
  have hsum_young :
      (p / (p - 1)) * ∑ x : X, w x * |f x| * (M x) ^ (p - 1) ≤
        ((1 / p) * (p / (p - 1)) ^ p) * ∑ x : X, w x * |f x| ^ p +
        (1 - 1 / p) * ∑ x : X, w x * (M x) ^ p := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun x _ => hpoint x
  have hdiv : (1 / p) * ∑ x : X, w x * (M x) ^ p ≤
      ((1 / p) * (p / (p - 1)) ^ p) * ∑ x : X, w x * |f x| ^ p := by linarith
  have hmul := mul_le_mul_of_nonneg_left hdiv hp0.le
  have hlhs : p * ((1 / p) * ∑ x : X, w x * (M x) ^ p) = ∑ x : X, w x * (M x) ^ p := by
    field_simp [hp0.ne']
  have hrhs : p * (((1 / p) * (p / (p - 1)) ^ p) * ∑ x : X, w x * |f x| ^ p) =
      (p / (p - 1)) ^ p * ∑ x : X, w x * |f x| ^ p := by
    field_simp [hp0.ne']
  linarith

/-! ### Section 2: Version 1 (Hopf-Dunford-Schwartz Maximal Ergodic Theorem) -/

private lemma isPositiveOp_mono {X : Type*} {T : (X → ℝ) →ₗ[ℝ] (X → ℝ)}
    (hpos : IsPositiveOp T) {f g : X → ℝ} (hfg : ∀ x, f x ≤ g x) (x : X) :
    T f x ≤ T g x := by
  have h0 : ∀ y, 0 ≤ (g - f) y := fun y => sub_nonneg.mpr (hfg y)
  have hT := hpos (g - f) h0 x
  rw [map_sub, Pi.sub_apply] at hT
  linarith

private lemma isPositiveOp_iter {X : Type*} {T : (X → ℝ) →ₗ[ℝ] (X → ℝ)}
    (hpos : IsPositiveOp T) (i : ℕ) :
    ∀ f, (∀ x, 0 ≤ f x) → ∀ x, 0 ≤ (T^[i] f) x := by
  induction i with
  | zero => intro f hf x; exact hf x
  | succ i ih =>
    intro f hf x
    rw [Function.iterate_succ_apply']
    exact hpos _ (ih f hf) x

private lemma cesaroAvg_nonneg {X : Type*} {T : (X → ℝ) →ₗ[ℝ] (X → ℝ)}
    (hpos : IsPositiveOp T) {f : X → ℝ} (hf : ∀ x, 0 ≤ f x) (k : ℕ) (x : X) :
    0 ≤ cesaroAvg T k f x := by
  unfold cesaroAvg
  exact div_nonneg (Finset.sum_nonneg fun i _ => isPositiveOp_iter hpos i f hf x) (Nat.cast_nonneg k)

private lemma cesaroMax_nonneg {X : Type*} {T : (X → ℝ) →ₗ[ℝ] (X → ℝ)}
    (hpos : IsPositiveOp T) {f : X → ℝ} (hf : ∀ x, 0 ≤ f x) (n : ℕ) (x : X) :
    0 ≤ cesaroMax T n f x := by
  unfold cesaroMax
  exact le_trans (cesaroAvg_nonneg hpos hf 1 x)
    (Finset.le_sup' (f := fun k => cesaroAvg T (k + 1) f x)
      (Finset.mem_range.mpr (Nat.succ_pos n)))

open Classical in
private lemma version1_hopf {X : Type*} [Fintype X] (w : X → ℝ) (hw : ∀ x, 0 ≤ w x)
    (T : (X → ℝ) →ₗ[ℝ] (X → ℝ)) (hDS : IsDunfordSchwartz w T) (hpos : IsPositiveOp T)
    (n : ℕ) (f : X → ℝ) (_hf : ∀ x, 0 ≤ f x) (t : ℝ) (ht : 0 < t) :
    t * ∑ x ∈ Finset.univ.filter (fun x => cesaroMax T n f x > t), w x ≤
      ∑ x ∈ Finset.univ.filter (fun x => cesaroMax T n f x > t), w x * f x := by
  classical
  let S : ℕ → (X → ℝ) := fun k x => ∑ i ∈ Finset.range (k + 1), (T^[i] f) x
  let h : ℕ → (X → ℝ) := fun k x => S k x - ((k : ℝ) + 1) * t
  let M : X → ℝ := fun x =>
    (Finset.range (n + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩ (fun k => h k x)
  let Mp : X → ℝ := fun x => max 0 (M x)
  have hT1 : ∀ x, T (fun _ => (1 : ℝ)) x ≤ 1 := fun x => by
    have := hDS.2 (fun _ => (1 : ℝ)) 1 zero_le_one (fun _ => by simp) x
    exact (abs_le.mp this).2
  have hMp_nonneg : ∀ x, 0 ≤ Mp x := fun x => le_max_left 0 (M x)
  have hTMp_nonneg : ∀ x, 0 ≤ T Mp x := hpos Mp hMp_nonneg
  -- Key Garsia pointwise bound: `h k x ≤ f x - t + T Mp x` for all `k ≤ n`.
  have h_le : ∀ k ∈ Finset.range (n + 1), ∀ x : X, h k x ≤ f x - t + T Mp x := by
    intro k hk x
    cases k with
    | zero =>
      have hS0 : S 0 x = f x := by simp [S]
      simp only [h, hS0, Nat.cast_zero, zero_add, one_mul]
      linarith [hTMp_nonneg x]
    | succ j =>
      have hj_mem : j ∈ Finset.range (n + 1) :=
        Finset.mem_range.mpr (lt_trans (Nat.lt_succ_self j) (Finset.mem_range.mp hk))
      have hSj_le : ∀ y, S j y ≤ Mp y + ((j : ℝ) + 1) * t := by
        intro y
        have h1 : h j y ≤ M y := Finset.le_sup' (f := fun k => h k y) hj_mem
        have h2 : M y ≤ Mp y := le_max_right 0 (M y)
        simp only [h] at h1
        linarith
      have hT_Sj : T (S j) x ≤ T Mp x + ((j : ℝ) + 1) * t := by
        have hmono := isPositiveOp_mono hpos hSj_le x
        have hlin : T (fun y => Mp y + ((j : ℝ) + 1) * t) x =
            T Mp x + ((j : ℝ) + 1) * t * T (fun _ => (1 : ℝ)) x := by
          have heq : (fun y => Mp y + ((j : ℝ) + 1) * t) =
              Mp + (((j : ℝ) + 1) * t) • (fun _ => (1 : ℝ)) := by
            ext y; simp
          rw [heq, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [hlin] at hmono
        have hc_nonneg : 0 ≤ ((j : ℝ) + 1) * t := by positivity
        nlinarith [hT1 x]
      have hS_succ : S (j + 1) x = f x + T (S j) x := by
        have hTsum : T (S j) = ∑ i ∈ Finset.range (j + 1), T^[i + 1] f := by
          have hSfun : S j = ∑ i ∈ Finset.range (j + 1), T^[i] f := by
            ext y; simp [S]
          rw [hSfun, map_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Function.iterate_succ_apply']
        have hTsum_x : T (S j) x = ∑ i ∈ Finset.range (j + 1), (T^[i + 1] f) x := by
          rw [hTsum]; simp
        rw [hTsum_x]
        simp only [S, Finset.sum_range_succ', Function.iterate_zero_apply]
        ring
      simp only [h, hS_succ, Nat.cast_succ]
      linarith
  have hM_le : ∀ x, M x ≤ f x - t + T Mp x := fun x =>
    Finset.sup'_le _ _ fun k hk => h_le k hk x
  -- Identify `{cesaroMax T n f x > t}` with `{M x > 0}`.
  let E := Finset.univ.filter (fun x => cesaroMax T n f x > t)
  have hE_iff : ∀ x, x ∈ E ↔ 0 < M x := by
    intro x
    simp only [E, Finset.mem_filter, Finset.mem_univ, true_and, gt_iff_lt]
    constructor
    · intro hgt
      obtain ⟨k, hk, heq⟩ := Finset.exists_mem_eq_sup'
        ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩ (fun k => cesaroAvg T (k + 1) f x)
      have hgt' : t < cesaroAvg T (k + 1) f x := by simpa [cesaroMax, heq] using hgt
      have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hhk : 0 < h k x := by
        simp only [h, S, cesaroAvg, Nat.cast_succ] at hgt' ⊢
        have := (lt_div_iff₀ hkpos).mp hgt'
        linarith
      exact lt_of_lt_of_le hhk (Finset.le_sup' (f := fun k => h k x) hk)
    · intro hgt
      obtain ⟨k, hk, heq⟩ := Finset.exists_mem_eq_sup'
        ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩ (fun k => h k x)
      have hhk : 0 < h k x := by simpa [M, heq] using hgt
      have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have havg : t < cesaroAvg T (k + 1) f x := by
        simp only [h, S, cesaroAvg, Nat.cast_succ] at hhk ⊢
        rw [lt_div_iff₀ hkpos]
        linarith
      exact lt_of_lt_of_le havg (Finset.le_sup' (f := fun k => cesaroAvg T (k + 1) f x) hk)
  have hE_point : ∀ x ∈ E, w x * t + w x * Mp x - w x * T Mp x ≤ w x * f x := by
    intro x hx
    have hMx : 0 < M x := (hE_iff x).mp hx
    have hMpeq : Mp x = M x := max_eq_right hMx.le
    have := hM_le x
    rw [hMpeq]
    nlinarith [hw x]
  have hsum_E : t * ∑ x ∈ E, w x + ∑ x ∈ E, w x * Mp x - ∑ x ∈ E, w x * T Mp x ≤
      ∑ x ∈ E, w x * f x := by
    have h1 := Finset.sum_le_sum hE_point
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib] at h1
    have hcomm : ∑ x ∈ E, w x * t = t * ∑ x ∈ E, w x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => mul_comm _ _
    linarith
  have hMp_eq_univ : ∑ x ∈ E, w x * Mp x = ∑ x : X, w x * Mp x := by
    refine Finset.sum_subset (Finset.subset_univ E) fun x _ hx => ?_
    have hMx : M x ≤ 0 := not_lt.mp ((not_iff_not.mpr (hE_iff x)).mp hx)
    simp [Mp, max_eq_left hMx]
  have hTMp_le_univ : ∑ x ∈ E, w x * T Mp x ≤ ∑ x : X, w x * T Mp x :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ E)
      fun x _ _ => mul_nonneg (hw x) (hTMp_nonneg x)
  have hL1 : ∑ x : X, w x * T Mp x ≤ ∑ x : X, w x * Mp x := by
    have := hDS.1 Mp
    have h1 : ∀ x, |T Mp x| = T Mp x := fun x => abs_of_nonneg (hTMp_nonneg x)
    have h2 : ∀ x, |Mp x| = Mp x := fun x => abs_of_nonneg (hMp_nonneg x)
    simp_rw [h1, h2] at this
    exact this
  linarith

/-! ### Section 3: Version 3 (Rota-Dunford-Schwartz Maximal Inequality via Shaving) -/

open Classical in
private noncomputable def shave {X : Type*} (D : Finset X) (a : ℝ) (h : X → ℝ) (x : X) : ℝ :=
  if x ∈ D then (if 0 ≤ h x then h x - a else h x + a) else h x

open Classical in
private noncomputable def cap {X : Type*} (D : Finset X) (a : ℝ) (h : X → ℝ) (x : X) : ℝ :=
  if x ∈ D then (if 0 ≤ h x then a else -a) else 0

private lemma shave_add_cap {X : Type*} (D : Finset X) (a : ℝ) (h : X → ℝ) :
    shave D a h + cap D a h = h := by
  ext x
  simp only [Pi.add_apply, shave, cap]
  split_ifs <;> ring

private lemma abs_cap_le {X : Type*} (D : Finset X) {a : ℝ} (ha : 0 ≤ a) (h : X → ℝ) (x : X) :
    |cap D a h x| ≤ a := by
  simp only [cap]
  split_ifs
  · exact le_of_eq (abs_of_nonneg ha)
  · rw [abs_neg, abs_of_nonneg ha]
  · simpa using ha

private lemma cap_eq_zero_of_notMem {X : Type*} {D : Finset X} (a : ℝ) (h : X → ℝ) {x : X}
    (hx : x ∉ D) : cap D a h x = 0 := by
  simp [cap, hx]

open Classical in
private lemma sum_abs_shave {X : Type*} [Fintype X] (w : X → ℝ) (D : Finset X) {a : ℝ}
    (_ha : 0 ≤ a) (h : X → ℝ) (hD : ∀ x ∈ D, a ≤ |h x|) :
    ∑ x : X, w x * |shave D a h x| =
      ∑ x : X, w x * |h x| - a * ∑ x ∈ D, w x := by
  have hpoint : ∀ x : X, w x * |shave D a h x| =
      w x * |h x| - if x ∈ D then a * w x else 0 := by
    intro x
    by_cases hx : x ∈ D
    · have hax : a ≤ |h x| := hD x hx
      by_cases h0 : 0 ≤ h x
      · rw [abs_of_nonneg h0] at hax
        have hsh : |shave D a h x| = h x - a := by
          simp only [shave, hx, h0, ↓reduceIte]
          exact abs_of_nonneg (by linarith)
        rw [hsh, abs_of_nonneg h0]
        simp [hx]; ring
      · have hneg : h x < 0 := not_le.mp h0
        rw [abs_of_neg hneg] at hax
        have hsh : |shave D a h x| = -(h x + a) := by
          simp only [shave, hx, h0, ↓reduceIte]
          exact abs_of_nonpos (by linarith)
        rw [hsh, abs_of_neg hneg]
        simp [hx]; ring
    · simp [shave, hx]
  simp_rw [hpoint, Finset.sum_sub_distrib, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
    Finset.univ_inter, ← Finset.mul_sum]

open Classical in
private noncomputable def shavingPair {X : Type*} (T : ℕ → (X → ℝ) →ₗ[ℝ] (X → ℝ))
    (D : ℕ → Finset X) (a : ℝ) (fU : X → ℝ) : ℕ → (X → ℝ) × (X → ℝ)
  | 0 => (shave (D 0) a fU, cap (D 0) a fU)
  | k + 1 =>
    let prev := (shavingPair T D a fU k).1
    (shave (D (k + 1)) a (T (k + 1) prev), cap (D (k + 1)) a (T (k + 1) prev))

open Classical in
private lemma version3_rota {X : Type*} [Fintype X] (w : X → ℝ) (hw : ∀ x, 0 ≤ w x)
    (T : ℕ → (X → ℝ) →ₗ[ℝ] (X → ℝ)) (n : ℕ)
    (hDS : ∀ j ≤ n, IsDunfordSchwartz w (T j))
    (h0 : T 0 = LinearMap.id)
    (hcomp : ∀ j < n, ∀ g, T (j + 1) (T j g) = T (j + 1) g)
    (f : X → ℝ) (a : ℝ) (ha : 0 < a) :
    a * ∑ x ∈ Finset.univ.filter (fun x => seqMax T n f x > 2 * a ∨ |f x| > a), w x ≤
      ∑ x ∈ Finset.univ.filter (fun x => seqMax T n f x > 2 * a ∨ |f x| > a), w x * |f x| := by
  classical
  let U : Finset X := Finset.univ.filter (fun x => seqMax T n f x > 2 * a ∨ |f x| > a)
  let D : ℕ → Finset X := fun k =>
    match k with
    | 0 => Finset.univ.filter (fun x => |f x| > a)
    | m + 1 => Finset.univ.filter (fun x =>
        (|f x| ≤ a) ∧ (∀ j ∈ Finset.range m, |T (j + 1) f x| ≤ 2 * a) ∧ |T (m + 1) f x| > 2 * a)
  have hD_disj : ∀ i j, i < j → Disjoint (D i) (D j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro x hxi hxj
    cases j with
    | zero => omega
    | succ m =>
      simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, gt_iff_lt] at hxj
      cases i with
      | zero =>
        simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, gt_iff_lt] at hxi
        linarith [hxj.1]
      | succ r =>
        simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, gt_iff_lt] at hxi
        have hr_lt : r ∈ Finset.range m := Finset.mem_range.mpr (by omega)
        linarith [hxj.2.1 r hr_lt, hxi.2.2]
  have hD_sub_U : ∀ k ≤ n, D k ⊆ U := by
    intro k hk x hx
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, gt_iff_lt]
    cases k with
    | zero =>
      simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, gt_iff_lt] at hx
      exact Or.inr hx
    | succ m =>
      simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, gt_iff_lt] at hx
      left
      exact lt_of_lt_of_le hx.2.2
        (Finset.le_sup' (f := fun j => |T j f x|) (Finset.mem_range.mpr (by omega)))
  have hU_eq_biUnion : U = (Finset.range (n + 1)).biUnion D := by
    ext x
    rw [Finset.mem_biUnion]
    constructor
    · intro hx
      by_cases hf_gt : |f x| > a
      · exact ⟨0, Finset.mem_range.mpr (Nat.succ_pos n), by simp [D, hf_gt]⟩
      · simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, gt_iff_lt] at hx
        have hseq : 2 * a < seqMax T n f x := hx.resolve_right hf_gt
        have hex : ∃ j, j ≤ n ∧ 2 * a < |T j f x| := by
          obtain ⟨j, hj, heq⟩ := Finset.exists_mem_eq_sup'
            ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩ (fun j => |T j f x|)
          exact ⟨j, Nat.lt_succ_iff.mp (Finset.mem_range.mp hj), by simpa [seqMax, heq] using hseq⟩
        let j0 := Nat.find hex
        have hj0_spec : j0 ≤ n ∧ 2 * a < |T j0 f x| := Nat.find_spec hex
        have hj0_ne : j0 ≠ 0 := by
          intro hzero
          have hT0 : T 0 f x = f x := by rw [h0]; rfl
          have : 2 * a < |f x| := by simpa [hzero, hT0] using hj0_spec.2
          linarith [not_lt.mp hf_gt]
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hj0_ne
        refine ⟨m + 1, Finset.mem_range.mpr (by omega), ?_⟩
        simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, gt_iff_lt]
        refine ⟨not_lt.mp hf_gt, ?_, by simpa [hm] using hj0_spec.2⟩
        intro r hr
        have hr_lt : r + 1 < j0 := by
          have := Finset.mem_range.mp hr; omega
        have hmin := Nat.find_min hex hr_lt
        push Not at hmin
        exact hmin (by omega)
    · rintro ⟨k, hk, hxk⟩
      exact hD_sub_U k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hxk
  -- Define `ψ₀` (part outside `U`, bounded by `a`) and recursive shaving `(h_k, φ_k)`.
  let ψ₀ : X → ℝ := fun x => if x ∈ U then 0 else f x
  let fU : X → ℝ := fun x => if x ∈ U then f x else 0
  have hψ₀_add : ψ₀ + fU = f := by
    ext x; simp only [Pi.add_apply, ψ₀, fU]; split_ifs <;> ring
  have hψ₀_le : ∀ x, |ψ₀ x| ≤ a := by
    intro x
    by_cases hx : x ∈ U
    · simp [ψ₀, hx, ha.le]
    · simp only [ψ₀, hx, ↓reduceIte]
      have hx' : ¬ (seqMax T n f x > 2 * a ∨ |f x| > a) := by
        simpa [U] using hx
      push Not at hx'
      exact hx'.2
  let h : ℕ → (X → ℝ) := fun k => (shavingPair T D a fU k).1
  let φ : ℕ → (X → ℝ) := fun k => (shavingPair T D a fU k).2
  have hφ_supp : ∀ k x, x ∉ D k → φ k x = 0 := by
    intro k x hx
    cases k with
    | zero => exact cap_eq_zero_of_notMem a fU hx
    | succ m => exact cap_eq_zero_of_notMem a (T (m + 1) (h m)) hx
  have hφ_le : ∀ k x, |φ k x| ≤ a := by
    intro k x
    cases k with
    | zero => exact abs_cap_le (D 0) ha.le fU x
    | succ m => exact abs_cap_le (D (m + 1)) ha.le (T (m + 1) (h m)) x
  -- Disjointness implies `|ψ₀ x + ∑ j < k, φ j x| ≤ a` everywhere!
  have hbound_sum : ∀ k ≤ n + 1, ∀ x : X, |ψ₀ x + ∑ j ∈ Finset.range k, φ j x| ≤ a := by
    intro k hk x
    by_cases hxU : x ∈ U
    · have hψ0 : ψ₀ x = 0 := by simp [ψ₀, hxU]
      rw [hψ0, zero_add]
      by_cases hex : ∃ j ∈ Finset.range k, x ∈ D j
      · rcases hex with ⟨j0, hj0, hxj0⟩
        have hsum_eq : ∑ j ∈ Finset.range k, φ j x = φ j0 x := by
          refine Finset.sum_eq_single j0 ?_ (fun h => absurd hj0 h)
          intro j _ hjne
          apply hφ_supp j x
          intro hxj
          rcases lt_or_gt_of_ne hjne with hlt | hgt
          · exact Finset.disjoint_left.mp (hD_disj j j0 hlt) hxj hxj0
          · exact Finset.disjoint_left.mp (hD_disj j0 j hgt) hxj0 hxj
        rw [hsum_eq]
        exact hφ_le j0 x
      · push Not at hex
        have hsum0 : ∑ j ∈ Finset.range k, φ j x = 0 :=
          Finset.sum_eq_zero fun j hj => hφ_supp j x (hex j hj)
        rw [hsum0, abs_zero]
        exact ha.le
    · have hsum0 : ∑ j ∈ Finset.range k, φ j x = 0 := by
        refine Finset.sum_eq_zero fun j hj => hφ_supp j x ?_
        intro hxj
        exact hxU (hD_sub_U j (by have := Finset.mem_range.mp hj; omega) hxj)
      rw [hsum0, add_zero]
      exact hψ₀_le x
  -- Induction: for `k ≤ n`,
  -- (1) `T k f = T k (ψ₀ + ∑ j ∈ range (k + 1), φ j) + T k (h k)` (wait: at `k`, `T k f = T k (ψ₀ + ∑_{j<k} φ_j) + ...`)
  -- Actually even cleaner: prove `∀ k ≤ n`,
  -- (a) `T k f = T k (ψ₀ + ∑ j ∈ range (k + 1), φ j) + T k (h k)`?
  -- Wait: for `k = 0`, `f = ψ₀ + fU = ψ₀ + φ 0 + h 0`, and `T 0 = id`, so `T 0 f = T 0 (ψ₀ + φ 0) + T 0 (h 0)`!
  -- For `k + 1 ≤ n`: `T (k+1) f = T (k+1) (T k f) = T (k+1) (T k (ψ₀ + ∑_{j≤k} φ_j)) + T (k+1) (T k (h k))`
  --   `= T (k+1) (ψ₀ + ∑_{j≤k} φ_j) + T (k+1) (h k)`!
  -- And since `T (k+1) (h k) = h (k+1) + φ (k+1)`, wait: `T (k+1)` does NOT commute with `h (k+1)`!
  -- Rather, `T (k+1) f = T (k+1) (ψ₀ + ∑_{j≤k} φ_j) + φ (k+1) + h (k+1)`!
  -- CHECK `T (k+2)` on that:
  -- `T (k+2) f = T (k+2) (T (k+1) f) = T (k+2) (T (k+1) (ψ₀ + ∑_{j≤k} φ_j) + φ (k+1) + h (k+1))`
  --   `= T (k+2) (ψ₀ + ∑_{j≤k} φ_j) + T (k+2) (φ (k+1)) + T (k+2) (h (k+1))`
  --   `= T (k+2) (ψ₀ + ∑_{j≤k+1} φ_j) + T (k+2) (h (k+1))`!!
  -- YES!! THAT'S THE EXACT INVARIANT!
  have hinv : ∀ k ≤ n,
      (T k f = T k (ψ₀ + ∑ j ∈ Finset.range k, φ j) + φ k + h k) ∧
      (∑ x : X, w x * |h k x| ≤
        ∑ x ∈ U, w x * |f x| - a * ∑ j ∈ Finset.range (k + 1), ∑ x ∈ D j, w x) := by
    intro k hk
    induction k with
    | zero =>
      constructor
      · simp only [Finset.range_zero, Finset.sum_empty, add_zero, h0, LinearMap.id_apply]
        have hsh : h 0 + φ 0 = fU := shave_add_cap (D 0) a fU
        ext x
        have h1 := congrFun hψ₀_add x
        have h2 := congrFun hsh x
        simp only [Pi.add_apply] at h1 h2 ⊢
        linarith
      · have hD0 : ∀ x ∈ D 0, a ≤ |fU x| := by
          intro x hx
          have hxU : x ∈ U := hD_sub_U 0 (Nat.zero_le n) hx
          simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, gt_iff_lt] at hx
          simp only [fU, hxU, ↓reduceIte]
          exact hx.le
        have hsh := sum_abs_shave w (D 0) ha.le fU hD0
        have hfU_sum : ∑ x : X, w x * |fU x| = ∑ x ∈ U, w x * |f x| := by
          have : ∀ x : X, w x * |fU x| = if x ∈ U then w x * |f x| else 0 := by
            intro x; simp only [fU]; split_ifs <;> simp
          simp_rw [this, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
        change ∑ x : X, w x * |shave (D 0) a fU x| ≤
          ∑ x ∈ U, w x * |f x| - a * ∑ j ∈ Finset.range 1, ∑ x ∈ D j, w x
        rw [Finset.sum_range_one, hsh, hfU_sum]
    | succ m ih =>
      rcases ih (by omega) with ⟨hdecomp_m, hL1_m⟩
      have hT_split : T (m + 1) f =
          T (m + 1) (ψ₀ + ∑ j ∈ Finset.range (m + 1), φ j) + T (m + 1) (h m) := by
        have hstep1 : T (m + 1) f = T (m + 1) (T m f) := (hcomp m (by omega) f).symm
        rw [hstep1, hdecomp_m, map_add, map_add, hcomp m (by omega)]
        rw [Finset.sum_range_succ, ← add_assoc]
        simp only [map_add]
      constructor
      · have hsh : h (m + 1) + φ (m + 1) = T (m + 1) (h m) :=
          shave_add_cap (D (m + 1)) a (T (m + 1) (h m))
        ext x
        have h1 := congrFun hT_split x
        have h2 := congrFun hsh x
        simp only [Pi.add_apply] at h1 h2 ⊢
        linarith
      · have hDm : ∀ x ∈ D (m + 1), a ≤ |T (m + 1) (h m) x| := by
          intro x hx
          have hxgt : 2 * a < |T (m + 1) f x| := by
            simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, gt_iff_lt] at hx
            exact hx.2.2
          have hT_bound : |T (m + 1) (ψ₀ + ∑ j ∈ Finset.range (m + 1), φ j) x| ≤ a :=
            (hDS (m + 1) hk).2 _ a ha.le (fun y => by
              have := hbound_sum (m + 1) (by omega) y
              simpa [Pi.add_apply, Finset.sum_apply] using this) x
          have h1 := congrFun hT_split x
          simp only [Pi.add_apply] at h1
          have htri : |T (m + 1) f x| ≤
              |T (m + 1) (ψ₀ + ∑ j ∈ Finset.range (m + 1), φ j) x| + |T (m + 1) (h m) x| := by
            rw [h1]; exact abs_add_le _ _
          linarith
        have hsh := sum_abs_shave w (D (m + 1)) ha.le (T (m + 1) (h m)) hDm
        have hcontr : ∑ x : X, w x * |T (m + 1) (h m) x| ≤ ∑ x : X, w x * |h m x| :=
          (hDS (m + 1) hk).1 (h m)
        change ∑ x : X, w x * |shave (D (m + 1)) a (T (m + 1) (h m)) x| ≤ _
        rw [hsh, Finset.sum_range_succ]
        linarith
  rcases hinv n le_rfl with ⟨_, hL1_n⟩
  have hnonneg : 0 ≤ ∑ x : X, w x * |h n x| :=
    Finset.sum_nonneg fun x _ => mul_nonneg (hw x) (abs_nonneg _)
  have hsum_U : ∑ j ∈ Finset.range (n + 1), ∑ x ∈ D j, w x = ∑ x ∈ U, w x := by
    rw [hU_eq_biUnion, Finset.sum_biUnion]
    intro i _ j _ hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hD_disj i j hlt
    · exact (hD_disj j i hgt).symm
  rw [hsum_U] at hL1_n
  linarith

/-! ### Section 4: Version 2 (Stein's `L²` and `L∞` Maximal Ergodic Theorem) -/

private lemma abs_apply_le_apply_abs {X : Type*} {P : (X → ℝ) →ₗ[ℝ] (X → ℝ)}
    (hpos : IsPositiveOp P) (f : X → ℝ) (x : X) :
    |P f x| ≤ P (fun y => |f y|) x := by
  rw [abs_le]
  constructor
  · have h1 := isPositiveOp_mono hpos (fun y => neg_abs_le (f y)) x
    have hneg : P (fun y => -|f y|) x = -P (fun y => |f y|) x := by
      have : (fun y => -|f y|) = -(fun y => |f y|) := rfl
      rw [this, map_neg, Pi.neg_apply]
    linarith
  · exact isPositiveOp_mono hpos (fun y => le_abs_self (f y)) x

private lemma abs_iter_le_iter_abs {X : Type*} {P : (X → ℝ) →ₗ[ℝ] (X → ℝ)}
    (hpos : IsPositiveOp P) (j : ℕ) (f : X → ℝ) (x : X) :
    |(P^[j] f) x| ≤ (P^[j] (fun y => |f y|)) x := by
  induction j generalizing f x with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact le_trans (abs_apply_le_apply_abs hpos _ x)
      (isPositiveOp_mono hpos (fun y => ih f y) x)

/-- Pointwise Jensen/Cauchy-Schwarz inequality `(P |f| x)^2 ≤ P (f^2) x` for any positive
Dunford-Schwartz operator `P`. -/
private lemma sq_apply_abs_le_apply_sq {X : Type*} [Fintype X] {w : X → ℝ}
    {P : (X → ℝ) →ₗ[ℝ] (X → ℝ)} (hDS : IsDunfordSchwartz w P) (hpos : IsPositiveOp P)
    (f : X → ℝ) (x : X) :
    (P (fun y => |f y|) x) ^ 2 ≤ P (fun y => (f y) ^ 2) x := by
  let t : ℝ := P (fun y => |f y|) x
  have hquad : ∀ y : X, 0 ≤ (|f y| - t) ^ 2 := fun y => sq_nonneg _
  have hPquad := hpos (fun y => (|f y| - t) ^ 2) hquad x
  have hexpand : (fun y => (|f y| - t) ^ 2) =
      (fun y => (f y) ^ 2) + ((-2 * t) • (fun y => |f y|) + (t ^ 2) • (fun _ => (1 : ℝ))) := by
    ext y; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring_nf; rw [sq_abs]; ring
  rw [hexpand, map_add, map_add, map_smul, map_smul, Pi.add_apply, Pi.add_apply,
    Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul] at hPquad
  have hP1 : P (fun _ => (1 : ℝ)) x ≤ 1 :=
    (abs_le.mp (hDS.2 (fun _ => (1 : ℝ)) 1 zero_le_one (fun _ => by simp) x)).2
  have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
  nlinarith

/-- Any positive Dunford-Schwartz operator is an `L²(X, w)` contraction. -/
private lemma l2_contraction_of_pos_DS {X : Type*} [Fintype X] {w : X → ℝ} (hw : ∀ x, 0 ≤ w x)
    {P : (X → ℝ) →ₗ[ℝ] (X → ℝ)} (hDS : IsDunfordSchwartz w P) (hpos : IsPositiveOp P)
    (f : X → ℝ) :
    ∑ x : X, w x * (P f x) ^ 2 ≤ ∑ x : X, w x * (f x) ^ 2 := by
  have hstep1 : ∑ x : X, w x * (P f x) ^ 2 ≤ ∑ x : X, w x * P (fun y => (f y) ^ 2) x := by
    refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hw x)
    have h1 : (P f x) ^ 2 = |P f x| ^ 2 := (sq_abs _).symm
    rw [h1]
    exact le_trans
      (sq_le_sq' (by linarith [abs_nonneg (P f x), abs_apply_le_apply_abs hpos f x])
        (abs_apply_le_apply_abs hpos f x))
      (sq_apply_abs_le_apply_sq hDS hpos f x)
  have hstep2 : ∑ x : X, w x * P (fun y => (f y) ^ 2) x ≤ ∑ x : X, w x * (f x) ^ 2 := by
    have h1 := hDS.1 (fun y => (f y) ^ 2)
    have hpos_sq : ∀ x, 0 ≤ P (fun y => (f y) ^ 2) x := hpos _ (fun y => sq_nonneg _)
    have hl : ∑ x : X, w x * |P (fun y => (f y) ^ 2) x| = ∑ x : X, w x * P (fun y => (f y) ^ 2) x :=
      Finset.sum_congr rfl fun x _ => by rw [abs_of_nonneg (hpos_sq x)]
    have hr : ∑ x : X, w x * |(f x) ^ 2| = ∑ x : X, w x * (f x) ^ 2 :=
      Finset.sum_congr rfl fun x _ => by rw [abs_of_nonneg (sq_nonneg (f x))]
    linarith
  exact le_trans hstep1 hstep2

private lemma isDunfordSchwartz_comp {X : Type*} [Fintype X] {w : X → ℝ}
    {P Q : (X → ℝ) →ₗ[ℝ] (X → ℝ)} (hP : IsDunfordSchwartz w P) (hQ : IsDunfordSchwartz w Q) :
    IsDunfordSchwartz w (P.comp Q) := by
  refine ⟨fun f => le_trans (hP.1 (Q f)) (hQ.1 f), fun f C hC hf x => ?_⟩
  exact hP.2 (Q f) C hC (hQ.2 f C hC hf) x

private lemma isPositiveOp_comp {X : Type*} {P Q : (X → ℝ) →ₗ[ℝ] (X → ℝ)}
    (hP : IsPositiveOp P) (hQ : IsPositiveOp Q) : IsPositiveOp (P.comp Q) :=
  fun f hf => hP (Q f) (hQ f hf)

private lemma isSelfAdjointOp_sq {X : Type*} [Fintype X] {w : X → ℝ}
    {P : (X → ℝ) →ₗ[ℝ] (X → ℝ)} (hsa : IsSelfAdjointOp w P) :
    IsSelfAdjointOp w (P.comp P) := by
  intro f g
  simp only [LinearMap.comp_apply]
  rw [hsa (P f) g, hsa f (P g)]

/-- Discrete telescoping square-function bound for `Q = P²` where `P` is a positive self-adjoint
Dunford-Schwartz contraction. -/
private lemma square_function_bound {X : Type*} [Fintype X] {w : X → ℝ} (hw : ∀ x, 0 ≤ w x)
    {P : (X → ℝ) →ₗ[ℝ] (X → ℝ)} (hDS : IsDunfordSchwartz w P) (hpos : IsPositiveOp P)
    (hsa : IsSelfAdjointOp w P) (n : ℕ) (g : X → ℝ) :
    ∑ k ∈ Finset.range n, ((k : ℝ) + 1) *
      ∑ x : X, w x * (((P.comp P)^[k + 1] g) x - ((P.comp P)^[k] g) x) ^ 2 ≤
      ∑ x : X, w x * (g x) ^ 2 := by
  let Q : (X → ℝ) →ₗ[ℝ] (X → ℝ) := P.comp P
  have hQ_DS : IsDunfordSchwartz w Q := isDunfordSchwartz_comp hDS hDS
  have hQ_pos : IsPositiveOp Q := isPositiveOp_comp hpos hpos
  have hQ_sa : IsSelfAdjointOp w Q := isSelfAdjointOp_sq hsa
  let ip : (X → ℝ) → (X → ℝ) → ℝ := fun u v => ∑ x : X, w x * u x * v x
  have hip_symm : ∀ u v, ip u v = ip v u := fun u v =>
    Finset.sum_congr rfl fun x _ => by ring
  have hip_self : ∀ u, ip u u = ∑ x : X, w x * (u x) ^ 2 := fun u =>
    Finset.sum_congr rfl fun x _ => by ring
  have hip_Q_nonneg : ∀ u, 0 ≤ ip (Q u) u := by
    intro u
    have : ip (Q u) u = ip (P u) (P u) := hsa (P u) u
    rw [this, hip_self]
    exact Finset.sum_nonneg fun x _ => mul_nonneg (hw x) (sq_nonneg _)
  have hip_Q_le : ∀ u, ip (Q u) u ≤ ip u u := by
    intro u
    have : ip (Q u) u = ip (P u) (P u) := hsa (P u) u
    rw [this, hip_self, hip_self]
    exact l2_contraction_of_pos_DS hw hDS hpos u
  have hip_sub_left : ∀ u v z, ip (u - v) z = ip u z - ip v z := by
    intro u v z
    simp only [ip, Pi.sub_apply, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  have hip_sub_right : ∀ u v z, ip u (v - z) = ip u v - ip u z := by
    intro u v z
    rw [hip_symm, hip_sub_left, hip_symm v u, hip_symm z u]
  let c : ℕ → ℝ := fun k => ip (Q^[k] g - Q^[k + 1] g) (Q^[k] g)
  have hc_nonneg : ∀ k, 0 ≤ c k := by
    intro k
    simp only [c, hip_sub_left]
    have := hip_Q_le (Q^[k] g)
    rw [Function.iterate_succ_apply']
    linarith
  -- Step 1: `‖Q^{k+1} g - Q^k g‖² ≤ c k - c (k + 1)`.
  have hstep_diff : ∀ k,
      ∑ x : X, w x * ((Q^[k + 1] g) x - (Q^[k] g) x) ^ 2 ≤ c k - c (k + 1) := by
    intro k
    let u : X → ℝ := Q^[k] g
    have h1 : ∑ x : X, w x * (Q u x - u x) ^ 2 = ip (u - Q u) (u - Q u) := by
      rw [hip_self]
      refine Finset.sum_congr rfl fun x _ => by simp only [Pi.sub_apply]; ring
    have hck : c k = ip (u - Q u) u := by
      simp only [c, u, Function.iterate_succ_apply']
    have hck1 : c (k + 1) = ip (Q (u - Q u)) (Q u) := by
      simp only [c, u, Function.iterate_succ_apply', map_sub]
    have hdiff : c k - c (k + 1) - ip (u - Q u) (u - Q u) = ip (Q (u - Q u)) (u - Q u) := by
      have hsym : ip (u - Q u) (Q u) = ip (Q (u - Q u)) u := (hQ_sa (u - Q u) u).symm
      rw [hck, hck1, hip_sub_right, hip_sub_right, hsym]
      ring
    have hnn := hip_Q_nonneg (u - Q u)
    rw [Function.iterate_succ_apply']
    change ∑ x : X, w x * (Q u x - u x) ^ 2 ≤ c k - c (k + 1)
    linarith
  -- Step 2: `c k ≤ ‖Q^k g‖² - ‖Q^{k+1} g‖²`.
  have hc_le_norm : ∀ k, c k ≤ ip (Q^[k] g) (Q^[k] g) - ip (Q^[k + 1] g) (Q^[k + 1] g) := by
    intro k
    let u : X → ℝ := Q^[k] g
    have h1 : ip u u - ip (Q u) (Q u) - c k = ip (Q u) u - ip (Q u) (Q u) := by
      simp only [c, u, Function.iterate_succ_apply', hip_sub_left]
      linarith
    have h2 : ip (Q u) u - ip (Q u) (Q u) = ip (P u) (P u) - ip (Q (P u)) (P u) := by
      have ha1 : ip (Q u) u = ip (P u) (P u) := hsa (P u) u
      have ha2 : ip (Q u) (Q u) = ip (Q (P u)) (P u) := by
        calc
          ip (Q u) (Q u) = ip (P (P u)) (P (P u)) := rfl
          _ = ip (P (P (P u))) (P u) := (hsa (P (P u)) (P u)).symm
          _ = ip (Q (P u)) (P u) := rfl
      linarith
    have hnn := hip_Q_le (P u)
    rw [Function.iterate_succ_apply']
    change c k ≤ ip u u - ip (Q u) (Q u)
    linarith
  -- Step 3: Summation by parts on `∑_{k=0}^{n-1} (k+1) (c k - c (k+1))`.
  have hsbp : ∑ k ∈ Finset.range n, ((k : ℝ) + 1) * (c k - c (k + 1)) =
      ∑ k ∈ Finset.range n, c k - (n : ℝ) * c n := by
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
      push_cast
      ring
  -- Step 4: Telescoping `∑_{k=0}^{n-1} (‖Q^k g‖² - ‖Q^{k+1} g‖²) = ‖g‖² - ‖Q^n g‖²`.
  have hteles : ∑ k ∈ Finset.range n, (ip (Q^[k] g) (Q^[k] g) - ip (Q^[k + 1] g) (Q^[k + 1] g)) =
      ip g g - ip (Q^[n] g) (Q^[n] g) := by
    clear hsbp
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      ring
  have hip_n_nonneg : 0 ≤ ip (Q^[n] g) (Q^[n] g) := by
    rw [hip_self]
    exact Finset.sum_nonneg fun x _ => mul_nonneg (hw x) (sq_nonneg _)
  calc
    ∑ k ∈ Finset.range n, ((k : ℝ) + 1) *
        ∑ x : X, w x * ((Q^[k + 1] g) x - (Q^[k] g) x) ^ 2
        ≤ ∑ k ∈ Finset.range n, ((k : ℝ) + 1) * (c k - c (k + 1)) :=
          Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hstep_diff k) (by positivity)
    _ = ∑ k ∈ Finset.range n, c k - (n : ℝ) * c n := hsbp
    _ ≤ ∑ k ∈ Finset.range n, c k := by
          have : 0 ≤ (n : ℝ) * c n := mul_nonneg (Nat.cast_nonneg n) (hc_nonneg n)
          linarith
    _ ≤ ∑ k ∈ Finset.range n, (ip (Q^[k] g) (Q^[k] g) - ip (Q^[k + 1] g) (Q^[k + 1] g)) :=
          Finset.sum_le_sum fun k _ => hc_le_norm k
    _ = ip g g - ip (Q^[n] g) (Q^[n] g) := hteles
    _ ≤ ip g g := by linarith
    _ = ∑ x : X, w x * (g x) ^ 2 := hip_self g

/-- Summation by parts for the difference between an iterate and its Cesaro average. -/
private lemma iter_sub_cesaroAvg {X : Type*} (Q : (X → ℝ) →ₗ[ℝ] (X → ℝ)) (m : ℕ) (g : X → ℝ)
    (x : X) :
    (Q^[m] g) x - cesaroAvg Q (m + 1) g x =
      (∑ k ∈ Finset.range m, ((k : ℝ) + 1) * ((Q^[k + 1] g) x - (Q^[k] g) x)) / ((m : ℝ) + 1) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  simp only [cesaroAvg, Nat.cast_succ]
  rw [eq_div_iff hm_pos.ne', sub_mul, div_mul_cancel₀ _ hm_pos.ne']
  clear hm_pos
  induction m with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ (f := fun i => (Q^[i] g) x),
      Finset.sum_range_succ (f := fun k => ((k : ℝ) + 1) * ((Q^[k + 1] g) x - (Q^[k] g) x))]
    push_cast
    linarith

/-- Pointwise Cauchy-Schwarz bound for `|Q^m g x - cesaroAvg Q (m+1) g x|²`. -/
private lemma sq_iter_sub_cesaroAvg_le {X : Type*} (Q : (X → ℝ) →ₗ[ℝ] (X → ℝ)) {m n : ℕ}
    (hmn : m ≤ n) (g : X → ℝ) (x : X) :
    ((Q^[m] g) x - cesaroAvg Q (m + 1) g x) ^ 2 ≤
      (1 / 2) * ∑ k ∈ Finset.range n, ((k : ℝ) + 1) * ((Q^[k + 1] g) x - (Q^[k] g) x) ^ 2 := by
  rw [iter_sub_cesaroAvg]
  have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hcs : (∑ k ∈ Finset.range m, ((k : ℝ) + 1) * ((Q^[k + 1] g) x - (Q^[k] g) x)) ^ 2 ≤
      (∑ k ∈ Finset.range m, ((k : ℝ) + 1)) *
      (∑ k ∈ Finset.range m, ((k : ℝ) + 1) * ((Q^[k + 1] g) x - (Q^[k] g) x) ^ 2) := by
    have hrewrite : ∀ k ∈ Finset.range m,
        ((k : ℝ) + 1) * ((Q^[k + 1] g) x - (Q^[k] g) x) =
        Real.sqrt ((k : ℝ) + 1) * (Real.sqrt ((k : ℝ) + 1) * ((Q^[k + 1] g) x - (Q^[k] g) x)) := by
      intro k _
      rw [← mul_assoc, Real.mul_self_sqrt (by positivity)]
    rw [Finset.sum_congr rfl hrewrite]
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range m)
      (fun k => Real.sqrt ((k : ℝ) + 1))
      (fun k => Real.sqrt ((k : ℝ) + 1) * ((Q^[k + 1] g) x - (Q^[k] g) x))
    have h1 : ∑ k ∈ Finset.range m, Real.sqrt ((k : ℝ) + 1) ^ 2 =
        ∑ k ∈ Finset.range m, ((k : ℝ) + 1) :=
      Finset.sum_congr rfl fun k _ => Real.sq_sqrt (by positivity)
    have h2 : ∑ k ∈ Finset.range m,
          (Real.sqrt ((k : ℝ) + 1) * ((Q^[k + 1] g) x - (Q^[k] g) x)) ^ 2 =
        ∑ k ∈ Finset.range m, ((k : ℝ) + 1) * ((Q^[k + 1] g) x - (Q^[k] g) x) ^ 2 :=
      Finset.sum_congr rfl fun k _ => by rw [mul_pow, Real.sq_sqrt (by positivity)]
    rw [h1, h2] at hsq
    exact hsq
  have hsum_k : ∑ k ∈ Finset.range m, ((k : ℝ) + 1) = (m : ℝ) * ((m : ℝ) + 1) / 2 := by
    clear hmn hm_pos hcs
    induction m with
    | zero => simp
    | succ r ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring
  have hsub : ∑ k ∈ Finset.range m, ((k : ℝ) + 1) * ((Q^[k + 1] g) x - (Q^[k] g) x) ^ 2 ≤
      ∑ k ∈ Finset.range n, ((k : ℝ) + 1) * ((Q^[k + 1] g) x - (Q^[k] g) x) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmn)
      fun k _ _ => mul_nonneg (by positivity) (sq_nonneg _)
  have hS_nonneg : 0 ≤ ∑ k ∈ Finset.range n, ((k : ℝ) + 1) * ((Q^[k + 1] g) x - (Q^[k] g) x) ^ 2 :=
    Finset.sum_nonneg fun k _ => mul_nonneg (by positivity) (sq_nonneg _)
  rw [div_pow, div_le_iff₀ (sq_pos_of_pos hm_pos)]
  have hfactor : (m : ℝ) * ((m : ℝ) + 1) / 2 ≤ (1 / 2) * ((m : ℝ) + 1) ^ 2 := by
    have : (0 : ℝ) ≤ (m : ℝ) + 1 := by positivity
    nlinarith
  calc
    (∑ k ∈ Finset.range m, ((k : ℝ) + 1) * ((Q^[k + 1] g) x - (Q^[k] g) x)) ^ 2
        ≤ ((m : ℝ) * ((m : ℝ) + 1) / 2) *
            ∑ k ∈ Finset.range m, ((k : ℝ) + 1) * ((Q^[k + 1] g) x - (Q^[k] g) x) ^ 2 := by
          rwa [hsum_k] at hcs
    _ ≤ ((m : ℝ) * ((m : ℝ) + 1) / 2) *
          ∑ k ∈ Finset.range n, ((k : ℝ) + 1) * ((Q^[k + 1] g) x - (Q^[k] g) x) ^ 2 :=
          mul_le_mul_of_nonneg_left hsub (by positivity)
    _ ≤ ((1 / 2) * ((m : ℝ) + 1) ^ 2) *
          ∑ k ∈ Finset.range n, ((k : ℝ) + 1) * ((Q^[k + 1] g) x - (Q^[k] g) x) ^ 2 :=
          mul_le_mul_of_nonneg_right hfactor hS_nonneg
    _ = _ := by ring

open Classical in
/-- `L²` maximal bound for `Q = P²` on nonnegative functions `g ≥ 0` with constant `9`. -/
private lemma powerMax_sq_bound_of_nonneg {X : Type*} [Fintype X] {w : X → ℝ} (hw : ∀ x, 0 ≤ w x)
    {P : (X → ℝ) →ₗ[ℝ] (X → ℝ)} (hDS : IsDunfordSchwartz w P) (hpos : IsPositiveOp P)
    (hsa : IsSelfAdjointOp w P) (n : ℕ) (g : X → ℝ) (hg : ∀ x, 0 ≤ g x) :
    ∑ x : X, w x * (powerMax (P.comp P) n g x) ^ 2 ≤ 9 * ∑ x : X, w x * (g x) ^ 2 := by
  let Q : (X → ℝ) →ₗ[ℝ] (X → ℝ) := P.comp P
  have hQ_DS : IsDunfordSchwartz w Q := isDunfordSchwartz_comp hDS hDS
  have hQ_pos : IsPositiveOp Q := isPositiveOp_comp hpos hpos
  let S : X → ℝ := fun x =>
    ∑ k ∈ Finset.range n, ((k : ℝ) + 1) * ((Q^[k + 1] g) x - (Q^[k] g) x) ^ 2
  have hpoint : ∀ x : X,
      (powerMax Q n g x) ^ 2 ≤ 2 * (cesaroMax Q n g x) ^ 2 + S x := by
    intro x
    have hpm_nonneg : 0 ≤ powerMax Q n g x :=
      le_trans (abs_nonneg _)
        (Finset.le_sup' (f := fun j => |(Q^[j] g) x|) (Finset.mem_range.mpr (Nat.succ_pos n)))
    obtain ⟨m, hm_mem, hm_eq⟩ := Finset.exists_mem_eq_sup'
      ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩ (fun j => |(Q^[j] g) x|)
    have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm_mem)
    have hQm_nonneg : 0 ≤ (Q^[m] g) x := isPositiveOp_iter hQ_pos m g hg x
    have hpm_eq : powerMax Q n g x = (Q^[m] g) x := by
      unfold powerMax
      rw [hm_eq, abs_of_nonneg hQm_nonneg]
    have havg_le : cesaroAvg Q (m + 1) g x ≤ cesaroMax Q n g x :=
      Finset.le_sup' (f := fun k => cesaroAvg Q (k + 1) g x) hm_mem
    have havg_nn : 0 ≤ cesaroAvg Q (m + 1) g x := cesaroAvg_nonneg hQ_pos hg (m + 1) x
    have hdiff_sq := sq_iter_sub_cesaroAvg_le Q hmn g x
    have hsq_add : ((Q^[m] g) x) ^ 2 ≤
        2 * (cesaroAvg Q (m + 1) g x) ^ 2 + 2 * ((Q^[m] g) x - cesaroAvg Q (m + 1) g x) ^ 2 := by
      nlinarith [sq_nonneg ((Q^[m] g) x - 2 * cesaroAvg Q (m + 1) g x)]
    have havg_sq : (cesaroAvg Q (m + 1) g x) ^ 2 ≤ (cesaroMax Q n g x) ^ 2 :=
      sq_le_sq' (by linarith [cesaroMax_nonneg hQ_pos hg n x]) havg_le
    rw [hpm_eq]
    linarith
  have hcesaro_l2 : ∑ x : X, w x * (cesaroMax Q n g x) ^ 2 ≤ 4 * ∑ x : X, w x * (g x) ^ 2 := by
    have hweak := fun t ht => version1_hopf w hw Q hQ_DS hQ_pos n g hg t ht
    have hweak_abs : ∀ t : ℝ, 0 < t →
          t * ∑ x ∈ Finset.univ.filter (fun x => cesaroMax Q n g x > t), w x ≤
          ∑ x ∈ Finset.univ.filter (fun x => cesaroMax Q n g x > t), w x * |g x| := by
      intro t ht
      have h1 := hweak t ht
      have habs : ∀ x, |g x| = g x := fun x => abs_of_nonneg (hg x)
      simpa [habs] using h1
    have hlp := master_lp_of_weak_hopf w hw (cesaroMax Q n g) g
      (cesaroMax_nonneg hQ_pos hg n) (p := (2 : ℝ)) (by norm_num) hweak_abs
    have hconst : ((2 : ℝ) / (2 - 1)) ^ (2 : ℝ) = 4 := by norm_num
    rw [hconst] at hlp
    have hlhs : ∑ x : X, w x * (cesaroMax Q n g x) ^ (2 : ℝ) =
        ∑ x : X, w x * (cesaroMax Q n g x) ^ 2 :=
      Finset.sum_congr rfl fun x _ => by rw [Real.rpow_two]
    have hrhs : ∑ x : X, w x * |g x| ^ (2 : ℝ) = ∑ x : X, w x * (g x) ^ 2 :=
      Finset.sum_congr rfl fun x _ => by rw [Real.rpow_two, sq_abs]
    linarith
  have hS_sum : ∑ x : X, w x * S x ≤ ∑ x : X, w x * (g x) ^ 2 := by
    have hswap : ∑ x : X, w x * S x =
        ∑ k ∈ Finset.range n, ((k : ℝ) + 1) *
          ∑ x : X, w x * ((Q^[k + 1] g) x - (Q^[k] g) x) ^ 2 := by
      simp only [S, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [hswap]
    exact square_function_bound hw hDS hpos hsa n g
  have htot := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (hpoint x) (hw x)
  have hrhs_split : ∑ x : X, w x * (2 * (cesaroMax Q n g x) ^ 2 + S x) =
      2 * ∑ x : X, w x * (cesaroMax Q n g x) ^ 2 + ∑ x : X, w x * S x := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  linarith

private lemma iter_comp_self {X : Type*} (P : (X → ℝ) →ₗ[ℝ] (X → ℝ)) (k : ℕ) (g : X → ℝ) :
    (P.comp P)^[k] g = P^[2 * k] g := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, LinearMap.comp_apply]
    have h2 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [h2, Function.iterate_succ_apply', Function.iterate_succ_apply']

private lemma version2_stein {X : Type*} [Fintype X] (w : X → ℝ) (hw : ∀ x, 0 ≤ w x)
    (P : (X → ℝ) →ₗ[ℝ] (X → ℝ)) (hDS : IsDunfordSchwartz w P) (hpos : IsPositiveOp P)
    (hsa : IsSelfAdjointOp w P) (n : ℕ) (f : X → ℝ) :
    (∑ x, w x * (powerMax P n f x) ^ 2 ≤ 18 * ∑ x, w x * (f x) ^ 2) ∧
    (∀ C : ℝ, 0 ≤ C → (∀ x, |f x| ≤ C) → ∀ x, powerMax P n f x ≤ C) := by
  constructor
  · let g : X → ℝ := fun x => |f x|
    have hg : ∀ x, 0 ≤ g x := fun x => abs_nonneg _
    have hPg : ∀ x, 0 ≤ P g x := hpos g hg
    let Q : (X → ℝ) →ₗ[ℝ] (X → ℝ) := P.comp P
    have hpoint : ∀ x : X,
        (powerMax P n f x) ^ 2 ≤
          (powerMax Q n g x) ^ 2 + (powerMax Q n (P g) x) ^ 2 := by
      intro x
      obtain ⟨j, hj_mem, hj_eq⟩ := Finset.exists_mem_eq_sup'
        ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩ (fun j => |(P^[j] f) x|)
      have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj_mem)
      have hpm_eq : powerMax P n f x = |(P^[j] f) x| := hj_eq
      have hle_g : |(P^[j] f) x| ≤ (P^[j] g) x := abs_iter_le_iter_abs hpos j f x
      rcases Nat.even_or_odd j with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · have hkn : k ≤ n := by omega
        have hiter : (P^[k + k] g) x = (Q^[k] g) x := by
          have : k + k = 2 * k := by omega
          rw [this, iter_comp_self]
        have hle_Q : |(P^[k + k] f) x| ≤ powerMax Q n g x := by
          calc
            |(P^[k + k] f) x| ≤ (Q^[k] g) x := by rwa [← hiter]
            _ ≤ |(Q^[k] g) x| := le_abs_self _
            _ ≤ powerMax Q n g x :=
              Finset.le_sup' (f := fun i => |(Q^[i] g) x|) (Finset.mem_range.mpr (by omega))
        have hsq : (powerMax P n f x) ^ 2 ≤ (powerMax Q n g x) ^ 2 := by
          rw [hpm_eq]
          exact sq_le_sq' (by linarith [abs_nonneg ((P^[k + k] f) x)]) hle_Q
        linarith [sq_nonneg (powerMax Q n (P g) x)]
      · have hkn : k ≤ n := by omega
        have hiter : (P^[2 * k + 1] g) x = (Q^[k] (P g)) x := by
          rw [iter_comp_self, Function.iterate_succ_apply]
        have hle_Q : |(P^[2 * k + 1] f) x| ≤ powerMax Q n (P g) x := by
          calc
            |(P^[2 * k + 1] f) x| ≤ (Q^[k] (P g)) x := by rwa [← hiter]
            _ ≤ |(Q^[k] (P g)) x| := le_abs_self _
            _ ≤ powerMax Q n (P g) x :=
              Finset.le_sup' (f := fun i => |(Q^[i] (P g)) x|) (Finset.mem_range.mpr (by omega))
        have hsq : (powerMax P n f x) ^ 2 ≤ (powerMax Q n (P g) x) ^ 2 := by
          rw [hpm_eq]
          exact sq_le_sq' (by linarith [abs_nonneg ((P^[2 * k + 1] f) x)]) hle_Q
        linarith [sq_nonneg (powerMax Q n g x)]
    have h1 := powerMax_sq_bound_of_nonneg hw hDS hpos hsa n g hg
    have h2 := powerMax_sq_bound_of_nonneg hw hDS hpos hsa n (P g) hPg
    have h3 := l2_contraction_of_pos_DS hw hDS hpos g
    have hg_sq : ∑ x : X, w x * (g x) ^ 2 = ∑ x : X, w x * (f x) ^ 2 :=
      Finset.sum_congr rfl fun x _ => by simp [g]
    have htot := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_left (hpoint x) (hw x)
    simp only [mul_add, Finset.sum_add_distrib] at htot
    linarith
  · intro C hC hf x
    have hiter : ∀ j : ℕ, ∀ y : X, |(P^[j] f) y| ≤ C := by
      intro j
      induction j with
      | zero => exact hf
      | succ j ih =>
        intro y
        rw [Function.iterate_succ_apply']
        exact hDS.2 (P^[j] f) C hC ih y
    unfold powerMax
    exact Finset.sup'_le _ _ fun j _ => hiter j x

end OMA.P_mo_488033

open OMA.S_mo_488033 OMA.P_mo_488033

theorem OMA.solution : type_of% @OMA.S_mo_488033.main := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X _ w hw M f hM c p hc hp
    exact ⟨fun hweak => master_lp_of_weak_union w hw M f hM hc hp hweak,
           fun hweak => master_lp_of_weak_hopf w hw M f hM hp hweak⟩
  · intro X _ w hw T hDS hpos n f hf
    refine ⟨fun t ht => version1_hopf w hw T hDS hpos n f hf t ht, fun p hp => ?_⟩
    have hweak_abs : ∀ t : ℝ, 0 < t →
          t * ∑ x ∈ Finset.univ.filter (fun x => cesaroMax T n f x > t), w x ≤
          ∑ x ∈ Finset.univ.filter (fun x => cesaroMax T n f x > t), w x * |f x| := by
      intro t ht
      have h1 := version1_hopf w hw T hDS hpos n f hf t ht
      have habs : ∀ x, |f x| = f x := fun x => abs_of_nonneg (hf x)
      simpa [habs] using h1
    have hlp := master_lp_of_weak_hopf w hw (cesaroMax T n f) f
      (cesaroMax_nonneg hpos hf n) hp hweak_abs
    have habs : ∀ x, |f x| = f x := fun x => abs_of_nonneg (hf x)
    simpa [habs] using hlp
  · intro X _ w hw T n hDS h0 hcomp f
    refine ⟨fun a ha => version3_rota w hw T n hDS h0 hcomp f a ha, fun p hp => ?_⟩
    have hseq_nonneg : ∀ x, 0 ≤ seqMax T n f x := fun x =>
      le_trans (abs_nonneg _)
        (Finset.le_sup' (f := fun j => |T j f x|) (Finset.mem_range.mpr (Nat.succ_pos n)))
    exact master_lp_of_weak_union w hw (seqMax T n f) f hseq_nonneg (c := 2) two_pos hp
      (fun a ha => version3_rota w hw T n hDS h0 hcomp f a ha)
  · intro X _ w hw P hDS hpos hsa n f
    exact version2_stein w hw P hDS hpos hsa n f
