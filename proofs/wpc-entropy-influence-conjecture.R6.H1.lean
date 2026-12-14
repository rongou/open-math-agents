import OMAReductions.R_wpc_entropy_influence_conjecture_R6

/-!
# Unconditional proof of `wpc-entropy-influence-conjecture.R6.H1`
(Block-Marginal Gross Logarithmic Sobolev Inequality)

We prove `OMA.R_wpc_entropy_influence_conjecture_R6.H1` completely from scratch with exact
sharp constant `2 / ln 2`:

1. **Sharp 2-Point Gross Logarithmic Sobolev Inequality (`two_point_gross_lsi`)**:
   For all `a, b : ℝ`,
   `(a² ln(a²) + b² ln(b²)) / 2 - ((a² + b²) / 2) ln((a² + b²) / 2) ≤ (a - b)² / 2`.
2. **Full `n`-Dimensional Gross Logarithmic Sobolev Inequality on `{±1}ⁿ` (`gross_lsi_cube`)**:
   By induction on `n` (tensorization + Cauchy–Schwarz + Parseval), for every real-valued function
   `g : (Fin n → Bool) → ℝ`,
   `E[g² ln(g²)] - E[g²] ln(E[g²]) ≤ 2 · ∑_S |S| · ĝ(S)²`.
3. **Block-Restriction Fourier Identity & `R6.H1` Closure**:
   For a block `Y : Finset (Fin n)` and each `A : Finset (Fin n)`, define
   `G_A(y) := fourier (fun x => f (fun i => if i ∈ Y then y i else x i)) A`.
   By `OMA.R_wpc_entropy_influence_conjecture_R6.restr_coeff`, `fhat (G A) B` equals
   `fourier f (A ∪ B)` when `B ⊆ Y` and `A ∩ Y = ∅`, and `0` otherwise.
   Hence `avg (G A ^ 2) = P_Y(A)` and `∑_A dirichlet (G A) = ∑_S |S ∩ Y| · fourier f S ^ 2`.
   Summing `gross_lsi_cube n (G A)` over all `A : Finset (Fin n)` yields
   `H(P_Y) ≤ E_y[H(f̂_{Y,y}²)] + (2 / ln 2) · I_Y(f)`.
-/

-- Credit: @asystemoffields

namespace OMA.FEIR6H1

open OMA.S_wpc_entropy_influence_conjecture

/-! ### Part 1: Sharp 2-Point Gross Logarithmic Sobolev Inequality -/

private lemma gross_phi_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ 2 * x ^ 2 + (1 + x ^ 2) * Real.log (1 + x ^ 2) -
      (1 + x) ^ 2 * Real.log (1 + x) - (1 - x) ^ 2 * Real.log (1 - x) := by
  by_cases hx_eq1 : x = 1
  · subst hx_eq1
    have hlog2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
    have h1 : (1 + (1 : ℝ)) = 2 := by norm_num
    have h2 : (1 + (1 : ℝ) ^ 2) = 2 := by norm_num
    have h3 : (1 - (1 : ℝ)) = 0 := by norm_num
    rw [h1, h2, h3]
    simp only [one_pow, mul_one, zero_pow (by norm_num : 2 ≠ 0), zero_mul, sub_zero]
    linarith
  · have hx_lt1 : x < 1 := lt_of_le_of_ne hx1 hx_eq1
    let φ : ℝ → ℝ := fun t =>
      2 * t ^ 2 + (1 + t ^ 2) * Real.log (1 + t ^ 2) -
        (1 + t) ^ 2 * Real.log (1 + t) - (1 - t) ^ 2 * Real.log (1 - t)
    let φ' : ℝ → ℝ := fun t =>
      4 * t + 2 * t * Real.log (1 + t ^ 2) -
        2 * (1 + t) * Real.log (1 + t) + 2 * (1 - t) * Real.log (1 - t)
    have hderiv_φ : ∀ t ∈ Set.Ico (0 : ℝ) 1, HasDerivAt φ (φ' t) t := by
      intro t ht
      have ht0 : 0 ≤ t := ht.1
      have ht1 : t < 1 := ht.2
      have h1pt : 1 + t ≠ 0 := by linarith
      have h1mt : 1 - t ≠ 0 := by linarith
      have h1pt2 : 1 + t ^ 2 ≠ 0 := by positivity
      have hd1 : HasDerivAt (fun t : ℝ => 2 * t ^ 2) (4 * t) t := by
        have h := (hasDerivAt_pow 2 t).const_mul (2 : ℝ)
        rwa [show (2 : ℝ) * ((2 : ℕ) * t ^ (2 - 1)) = 4 * t by norm_num; ring] at h
      have hd_1pt2 : HasDerivAt (fun t : ℝ => 1 + t ^ 2) (2 * t) t := by
        have h := (hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_pow 2 t)
        rwa [show (0 : ℝ) + (2 : ℕ) * t ^ (2 - 1) = 2 * t by norm_num] at h
      have hd2 : HasDerivAt (fun t : ℝ => (1 + t ^ 2) * Real.log (1 + t ^ 2))
          (2 * t * Real.log (1 + t ^ 2) + (1 + t ^ 2) * (2 * t / (1 + t ^ 2))) t :=
        hd_1pt2.mul (hd_1pt2.log h1pt2)
      have hd_1pt : HasDerivAt (fun t : ℝ => 1 + t) 1 t := by
        have h := (hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)
        rwa [zero_add] at h
      have hd_1pt_sq : HasDerivAt (fun t : ℝ => (1 + t) ^ 2) (2 * (1 + t)) t := by
        have h := hd_1pt.pow 2
        rwa [show ((2 : ℕ) : ℝ) * (1 + t) ^ (2 - 1) * 1 = 2 * (1 + t) by norm_num] at h
      have hd3 : HasDerivAt (fun t : ℝ => (1 + t) ^ 2 * Real.log (1 + t))
          (2 * (1 + t) * Real.log (1 + t) + (1 + t) ^ 2 * (1 / (1 + t))) t :=
        hd_1pt_sq.mul (hd_1pt.log h1pt)
      have hd_1mt : HasDerivAt (fun t : ℝ => 1 - t) (-1) t := by
        have h := (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
        rwa [zero_sub] at h
      have hd_1mt_sq : HasDerivAt (fun t : ℝ => (1 - t) ^ 2) (-2 * (1 - t)) t := by
        have h := hd_1mt.pow 2
        rwa [show ((2 : ℕ) : ℝ) * (1 - t) ^ (2 - 1) * (-1) = -2 * (1 - t) by norm_num] at h
      have hd4 : HasDerivAt (fun t : ℝ => (1 - t) ^ 2 * Real.log (1 - t))
          (-2 * (1 - t) * Real.log (1 - t) + (1 - t) ^ 2 * (-1 / (1 - t))) t :=
        hd_1mt_sq.mul (hd_1mt.log h1mt)
      have hderiv_eq : 4 * t + (2 * t * Real.log (1 + t ^ 2) + (1 + t ^ 2) * (2 * t / (1 + t ^ 2))) -
          (2 * (1 + t) * Real.log (1 + t) + (1 + t) ^ 2 * (1 / (1 + t))) -
          (-2 * (1 - t) * Real.log (1 - t) + (1 - t) ^ 2 * (-1 / (1 - t))) = φ' t := by
        dsimp only [φ']
        field_simp [h1pt, h1mt, h1pt2]
        ring
      rw [← hderiv_eq]
      exact ((hd1.add hd2).sub hd3).sub hd4
    have hderiv_φ' : ∀ t ∈ Set.Ico (0 : ℝ) 1,
        HasDerivAt φ' (2 * Real.log ((1 + t ^ 2) / (1 - t ^ 2)) + 4 * t ^ 2 / (1 + t ^ 2)) t := by
      intro t ht
      have ht0 : 0 ≤ t := ht.1
      have ht1 : t < 1 := ht.2
      have h1pt_pos : 0 < 1 + t := by linarith
      have h1mt_pos : 0 < 1 - t := by linarith
      have h1pt2_pos : 0 < 1 + t ^ 2 := by positivity
      have h1mt2_pos : 0 < 1 - t ^ 2 := by nlinarith
      have h1pt : 1 + t ≠ 0 := ne_of_gt h1pt_pos
      have h1mt : 1 - t ≠ 0 := ne_of_gt h1mt_pos
      have h1pt2 : 1 + t ^ 2 ≠ 0 := ne_of_gt h1pt2_pos
      have hd1 : HasDerivAt (fun t : ℝ => 4 * t) 4 t := by
        have h := (hasDerivAt_id t).const_mul (4 : ℝ)
        rwa [mul_one] at h
      have hd_1pt2 : HasDerivAt (fun t : ℝ => 1 + t ^ 2) (2 * t) t := by
        have h := (hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_pow 2 t)
        rwa [show (0 : ℝ) + (2 : ℕ) * t ^ (2 - 1) = 2 * t by norm_num] at h
      have hd2 : HasDerivAt (fun t : ℝ => 2 * t * Real.log (1 + t ^ 2))
          (2 * Real.log (1 + t ^ 2) + 2 * t * (2 * t / (1 + t ^ 2))) t := by
        have hd_2t : HasDerivAt (fun t : ℝ => 2 * t) 2 t := by
          have h := (hasDerivAt_id t).const_mul (2 : ℝ)
          rwa [mul_one] at h
        exact hd_2t.mul (hd_1pt2.log h1pt2)
      have hd_1pt : HasDerivAt (fun t : ℝ => 1 + t) 1 t := by
        have h := (hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)
        rwa [zero_add] at h
      have hd3 : HasDerivAt (fun t : ℝ => 2 * (1 + t) * Real.log (1 + t))
          (2 * Real.log (1 + t) + 2 * (1 + t) * (1 / (1 + t))) t := by
        have hd_2 : HasDerivAt (fun t : ℝ => 2 * (1 + t)) 2 t := by
          have h := hd_1pt.const_mul (2 : ℝ)
          rwa [mul_one] at h
        exact hd_2.mul (hd_1pt.log h1pt)
      have hd_1mt : HasDerivAt (fun t : ℝ => 1 - t) (-1) t := by
        have h := (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
        rwa [zero_sub] at h
      have hd4 : HasDerivAt (fun t : ℝ => 2 * (1 - t) * Real.log (1 - t))
          (-2 * Real.log (1 - t) + 2 * (1 - t) * (-1 / (1 - t))) t := by
        have hd_2 : HasDerivAt (fun t : ℝ => 2 * (1 - t)) (-2) t := by
          have h := hd_1mt.const_mul (2 : ℝ)
          rwa [show (2 : ℝ) * (-1) = -2 by norm_num] at h
        exact hd_2.mul (hd_1mt.log h1mt)
      have hlog_comb : Real.log ((1 + t ^ 2) / (1 - t ^ 2)) =
          Real.log (1 + t ^ 2) - Real.log (1 + t) - Real.log (1 - t) := by
        have hfac : 1 - t ^ 2 = (1 + t) * (1 - t) := by ring
        rw [Real.log_div h1pt2 (ne_of_gt h1mt2_pos), hfac, Real.log_mul h1pt h1mt]
        ring
      have hderiv_eq : (4 : ℝ) + (2 * Real.log (1 + t ^ 2) + 2 * t * (2 * t / (1 + t ^ 2))) -
          (2 * Real.log (1 + t) + 2 * (1 + t) * (1 / (1 + t))) +
          (-2 * Real.log (1 - t) + 2 * (1 - t) * (-1 / (1 - t))) =
          2 * Real.log ((1 + t ^ 2) / (1 - t ^ 2)) + 4 * t ^ 2 / (1 + t ^ 2) := by
        rw [hlog_comb]
        field_simp [h1pt, h1mt, h1pt2]
        ring
      rw [← hderiv_eq]
      exact ((hd1.add hd2).sub hd3).add hd4
    have hφ'_mono : MonotoneOn φ' (Set.Ico 0 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ico 0 1) ?_ ?_ ?_
      · exact fun t ht => (hderiv_φ' t ht).continuousAt.continuousWithinAt
      · exact fun t ht => (hderiv_φ' t (interior_subset ht)).differentiableAt.differentiableWithinAt
      · intro t ht
        have ht' : t ∈ Set.Ico (0 : ℝ) 1 := interior_subset ht
        rw [(hderiv_φ' t ht').deriv]
        have h1mt2 : 0 < 1 - t ^ 2 := by nlinarith [ht'.1, ht'.2]
        have hge1 : 1 ≤ (1 + t ^ 2) / (1 - t ^ 2) := by
          rw [one_le_div h1mt2]; nlinarith [sq_nonneg t]
        have hlog_nn : 0 ≤ Real.log ((1 + t ^ 2) / (1 - t ^ 2)) := Real.log_nonneg hge1
        have hfrac_nn : 0 ≤ 4 * t ^ 2 / (1 + t ^ 2) := by positivity
        linarith
    have hφ'_nn : ∀ t ∈ Set.Ico (0 : ℝ) 1, 0 ≤ φ' t := by
      intro t ht
      have h0 : φ' 0 = 0 := by simp [φ']
      rw [← h0]
      exact hφ'_mono ⟨le_refl 0, by norm_num⟩ ht ht.1
    have hφ_mono : MonotoneOn φ (Set.Ico 0 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ico 0 1) ?_ ?_ ?_
      · exact fun t ht => (hderiv_φ t ht).continuousAt.continuousWithinAt
      · exact fun t ht => (hderiv_φ t (interior_subset ht)).differentiableAt.differentiableWithinAt
      · intro t ht
        have ht' : t ∈ Set.Ico (0 : ℝ) 1 := interior_subset ht
        rw [(hderiv_φ t ht').deriv]
        exact hφ'_nn t ht'
    have h0 : φ 0 = 0 := by simp [φ]
    change 0 ≤ φ x
    rw [← h0]
    exact hφ_mono ⟨le_refl 0, by norm_num⟩ ⟨hx0, hx_lt1⟩ hx0

/-- **Sharp 2-Point Gross Logarithmic Sobolev Inequality**:
For all `a, b : ℝ`, `(a² ln(a²) + b² ln(b²)) / 2 - ((a² + b²) / 2) ln((a² + b²) / 2) ≤ (a - b)² / 2`. -/
lemma two_point_gross_lsi (a b : ℝ) :
    (a ^ 2 * Real.log (a ^ 2) + b ^ 2 * Real.log (b ^ 2)) / 2 -
      ((a ^ 2 + b ^ 2) / 2) * Real.log ((a ^ 2 + b ^ 2) / 2) ≤
    (a - b) ^ 2 / 2 := by
  have habs_le : (|a| - |b|) ^ 2 ≤ (a - b) ^ 2 := by
    have h1 : a * b ≤ |a| * |b| := by
      rw [← abs_mul]; exact le_abs_self _
    have h2 : |a| ^ 2 = a ^ 2 := sq_abs a
    have h3 : |b| ^ 2 = b ^ 2 := sq_abs b
    nlinarith
  suffices hnonneg : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → v ≤ u →
      (u ^ 2 * Real.log (u ^ 2) + v ^ 2 * Real.log (v ^ 2)) / 2 -
        ((u ^ 2 + v ^ 2) / 2) * Real.log ((u ^ 2 + v ^ 2) / 2) ≤ (u - v) ^ 2 / 2 by
    have hsym : (|a| ^ 2 * Real.log (|a| ^ 2) + |b| ^ 2 * Real.log (|b| ^ 2)) / 2 -
        ((|a| ^ 2 + |b| ^ 2) / 2) * Real.log ((|a| ^ 2 + |b| ^ 2) / 2) ≤ (|a| - |b|) ^ 2 / 2 := by
      rcases le_total |b| |a| with hba | hab
      · exact hnonneg |a| |b| (abs_nonneg a) (abs_nonneg b) hba
      · have := hnonneg |b| |a| (abs_nonneg b) (abs_nonneg a) hab
        have heq1 : |b| ^ 2 + |a| ^ 2 = |a| ^ 2 + |b| ^ 2 := add_comm _ _
        have heq2 : (|b| - |a|) ^ 2 = (|a| - |b|) ^ 2 := by ring
        rw [heq1, heq2] at this
        linarith
    rw [sq_abs, sq_abs] at hsym
    linarith
  intro u v hu0 hv0 hvu
  by_cases hu : u = 0
  · have hv : v = 0 := le_antisymm (hu ▸ hvu) hv0
    simp [hu, hv]
  · have hu_pos : 0 < u := lt_of_le_of_ne hu0 (Ne.symm hu)
    set s := (u + v) / 2
    set x := (u - v) / (u + v)
    have hs_pos : 0 < s := by dsimp [s]; linarith
    have hx0 : 0 ≤ x := by dsimp [x]; exact div_nonneg (by linarith) (by linarith)
    have hx1 : x ≤ 1 := by dsimp [x]; rw [div_le_one (by linarith)]; linarith
    have hu_eq : u = s * (1 + x) := by dsimp [s, x]; field_simp [show u + v ≠ 0 by linarith]; ring
    have hv_eq : v = s * (1 - x) := by dsimp [s, x]; field_simp [show u + v ≠ 0 by linarith]; ring
    have huv_eq : (u ^ 2 + v ^ 2) / 2 = s ^ 2 * (1 + x ^ 2) := by rw [hu_eq, hv_eq]; ring
    have hdiff_eq : (u - v) ^ 2 / 2 = 2 * s ^ 2 * x ^ 2 := by rw [hu_eq, hv_eq]; ring
    have hlog_u : u ^ 2 * Real.log (u ^ 2) =
        2 * s ^ 2 * (1 + x) ^ 2 * Real.log s + 2 * s ^ 2 * (1 + x) ^ 2 * Real.log (1 + x) := by
      rw [hu_eq, mul_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
      push_cast; ring
    have hlog_v : v ^ 2 * Real.log (v ^ 2) =
        2 * s ^ 2 * (1 - x) ^ 2 * Real.log s + 2 * s ^ 2 * (1 - x) ^ 2 * Real.log (1 - x) := by
      by_cases hx_eq1 : x = 1
      · rw [hv_eq, hx_eq1]; simp
      · have h1mx_pos : 0 < 1 - x := by linarith [lt_of_le_of_ne hx1 hx_eq1]
        rw [hv_eq, mul_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
        push_cast; ring
    have hlog_avg : ((u ^ 2 + v ^ 2) / 2) * Real.log ((u ^ 2 + v ^ 2) / 2) =
        2 * s ^ 2 * (1 + x ^ 2) * Real.log s + s ^ 2 * (1 + x ^ 2) * Real.log (1 + x ^ 2) := by
      rw [huv_eq, Real.log_mul (by positivity) (by positivity), Real.log_pow]
      push_cast; ring
    have hphi := gross_phi_nonneg hx0 hx1
    have hmul := mul_nonneg (sq_nonneg s) hphi
    rw [hlog_u, hlog_v, hlog_avg, hdiff_eq]
    linarith

/-! ### Part 2: Full `n`-Dimensional Gross Logarithmic Sobolev Inequality on `{±1}ⁿ` -/

private noncomputable def avg {m : ℕ} (g : (Fin m → Bool) → ℝ) : ℝ :=
  (∑ x : Fin m → Bool, g x) / (2 : ℝ) ^ m

private def chi {m : ℕ} (T : Finset (Fin m)) (x : Fin m → Bool) : ℝ :=
  ∏ i ∈ T, sgn (x i)

private noncomputable def fhat {m : ℕ} (g : (Fin m → Bool) → ℝ) (T : Finset (Fin m)) : ℝ :=
  avg (fun x => g x * chi T x)

private noncomputable def entSq {m : ℕ} (g : (Fin m → Bool) → ℝ) : ℝ :=
  avg (fun x => g x ^ 2 * Real.log (g x ^ 2)) -
    avg (fun x => g x ^ 2) * Real.log (avg (fun x => g x ^ 2))

private noncomputable def dirichlet {m : ℕ} (g : (Fin m → Bool) → ℝ) : ℝ :=
  ∑ S : Finset (Fin m), (S.card : ℝ) * fhat g S ^ 2

private lemma avg_nonneg {m : ℕ} {g : (Fin m → Bool) → ℝ} (hg : ∀ x, 0 ≤ g x) : 0 ≤ avg g :=
  div_nonneg (Finset.sum_nonneg fun x _ => hg x) (by positivity)

private lemma sum_insertNth0 {m : ℕ} (F : (Fin (m + 1) → Bool) → ℝ) :
    ∑ x : Fin (m + 1) → Bool, F x =
      ∑ y : Fin m → Bool, (F (Fin.insertNth 0 false y) + F (Fin.insertNth 0 true y)) := by
  let e : Bool × (Fin m → Bool) ≃ (Fin (m + 1) → Bool) :=
    { toFun := fun p => Fin.insertNth (α := fun _ => Bool) 0 p.1 p.2
      invFun := fun x => (x 0, fun j => x (Fin.succAbove 0 j))
      left_inv := fun ⟨b, y⟩ => by
        dsimp only
        refine Prod.ext (Fin.insertNth_apply_same (α := fun _ => Bool) 0 b y) ?_
        ext j; exact Fin.insertNth_apply_succAbove (α := fun _ => Bool) 0 b y j
      right_inv := fun x => by
        dsimp only; ext j
        refine Fin.succAboveCases 0 ?_ ?_ j
        · exact Fin.insertNth_apply_same (α := fun _ => Bool) 0 (x 0) _
        · intro k; exact Fin.insertNth_apply_succAbove (α := fun _ => Bool) 0 (x 0) _ k }
  rw [← Equiv.sum_comp e F, Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  change F (Fin.insertNth 0 true y) + F (Fin.insertNth 0 false y) = _
  ring

private lemma avg_insertNth0 {m : ℕ} (F : (Fin (m + 1) → Bool) → ℝ) :
    avg F = (avg (fun y => F (Fin.insertNth 0 false y)) +
             avg (fun y => F (Fin.insertNth 0 true y))) / 2 := by
  unfold avg
  rw [sum_insertNth0, Finset.sum_add_distrib, pow_succ]
  ring

private lemma not_mem_map_succAbove0 {m : ℕ} (T : Finset (Fin m)) :
    (0 : Fin (m + 1)) ∉ T.map (Fin.succAboveEmb 0) := by
  simp

private lemma chi_map0 {m : ℕ} (T : Finset (Fin m)) (b : Bool) (y : Fin m → Bool) :
    chi (T.map (Fin.succAboveEmb 0)) (Fin.insertNth 0 b y) = chi T y := by
  unfold chi
  rw [Finset.prod_map]
  refine Finset.prod_congr rfl fun j _ => by simp [Fin.succAboveEmb]

private lemma chi_insert_map0 {m : ℕ} (T : Finset (Fin m)) (b : Bool) (y : Fin m → Bool) :
    chi (insert 0 (T.map (Fin.succAboveEmb 0))) (Fin.insertNth 0 b y) = sgn b * chi T y := by
  unfold chi
  rw [Finset.prod_insert (not_mem_map_succAbove0 T), Fin.insertNth_apply_same]
  exact congrArg (sgn b * ·) (chi_map0 T b y)

private lemma sum_finset_split0 {m : ℕ} (F : Finset (Fin (m + 1)) → ℝ) :
    ∑ S : Finset (Fin (m + 1)), F S =
      ∑ T : Finset (Fin m),
        (F (T.map (Fin.succAboveEmb 0)) + F (insert 0 (T.map (Fin.succAboveEmb 0)))) := by
  let e : Bool × Finset (Fin m) ≃ Finset (Fin (m + 1)) :=
    { toFun := fun p =>
        if p.1 then insert 0 (p.2.map (Fin.succAboveEmb 0)) else p.2.map (Fin.succAboveEmb 0)
      invFun := fun S => (0 ∈ S, Finset.univ.filter (fun j : Fin m => Fin.succAbove 0 j ∈ S))
      left_inv := fun ⟨b, T⟩ => by
        cases b
        · ext
          · simp
          · simp [Fin.succAboveEmb]
        · ext
          · simp
          · simp [Fin.succAboveEmb]
      right_inv := fun S => by
        dsimp only
        split_ifs with h0
        · ext x
          simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
            true_and, Fin.succAboveEmb_apply]
          constructor
          · rintro (rfl | ⟨j, hj, rfl⟩)
            · exact of_decide_eq_true h0
            · exact hj
          · intro hx
            by_cases hx0 : x = 0
            · exact Or.inl hx0
            · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hx0
              exact Or.inr ⟨j, hx, rfl⟩
        · ext x
          simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
            Fin.succAboveEmb_apply]
          constructor
          · rintro ⟨j, hj, rfl⟩; exact hj
          · intro hx
            have hx0 : x ≠ 0 := fun h => h0 (decide_eq_true (h ▸ hx))
            obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hx0
            exact ⟨j, hx, rfl⟩ }
  rw [← Equiv.sum_comp e F, Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun T _ => by simp [e, add_comm]

private lemma fhat_map0 {m : ℕ} (g : (Fin (m + 1) → Bool) → ℝ) (T : Finset (Fin m)) :
    fhat g (T.map (Fin.succAboveEmb 0)) =
      (fhat (fun y => g (Fin.insertNth 0 false y)) T +
       fhat (fun y => g (Fin.insertNth 0 true y)) T) / 2 := by
  unfold fhat
  rw [avg_insertNth0]
  simp_rw [chi_map0]

private lemma fhat_insert_map0 {m : ℕ} (g : (Fin (m + 1) → Bool) → ℝ) (T : Finset (Fin m)) :
    fhat g (insert 0 (T.map (Fin.succAboveEmb 0))) =
      (fhat (fun y => g (Fin.insertNth 0 false y)) T -
       fhat (fun y => g (Fin.insertNth 0 true y)) T) / 2 := by
  unfold fhat
  rw [avg_insertNth0]
  simp_rw [chi_insert_map0]
  have hs0 : sgn false = 1 := rfl
  have hs1 : sgn true = -1 := rfl
  simp_rw [hs0, hs1, one_mul, neg_one_mul]
  have hneg : avg (fun y => -(g (Fin.insertNth 0 true y) * chi T y)) =
      -avg (fun y => g (Fin.insertNth 0 true y) * chi T y) := by
    unfold avg; rw [Finset.sum_neg_distrib, neg_div]
  have hrew : (fun y => g (Fin.insertNth 0 true y) * -chi T y) =
      (fun y => -(g (Fin.insertNth 0 true y) * chi T y)) := by funext y; ring
  rw [hrew, hneg]; ring

private lemma parseval_real : ∀ (m : ℕ) (g : (Fin m → Bool) → ℝ),
    ∑ S : Finset (Fin m), fhat g S ^ 2 = avg (fun x => g x ^ 2) := by
  intro m
  induction m with
  | zero =>
    intro g
    have huniv : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by
      ext S; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Finset.eq_empty_of_isEmpty S
    have hfun : (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := by
      ext x; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Subsingleton.elim x Fin.elim0
    rw [huniv, Finset.sum_singleton]
    unfold fhat avg chi
    rw [hfun]; simp
  | succ m ih =>
    intro g
    rw [sum_finset_split0]
    let g0 : (Fin m → Bool) → ℝ := fun y => g (Fin.insertNth 0 false y)
    let g1 : (Fin m → Bool) → ℝ := fun y => g (Fin.insertNth 0 true y)
    have hstep : ∀ T : Finset (Fin m),
        fhat g (T.map (Fin.succAboveEmb 0)) ^ 2 +
          fhat g (insert 0 (T.map (Fin.succAboveEmb 0))) ^ 2 =
        (fhat g0 T ^ 2 + fhat g1 T ^ 2) / 2 := by
      intro T; rw [fhat_map0, fhat_insert_map0]; dsimp [g0, g1]; ring
    simp_rw [hstep]
    rw [← Finset.sum_div, Finset.sum_add_distrib, ih g0, ih g1, avg_insertNth0]

private lemma dirichlet_split {m : ℕ} (g : (Fin (m + 1) → Bool) → ℝ) :
    dirichlet g =
      (dirichlet (fun y => g (Fin.insertNth 0 false y)) +
       dirichlet (fun y => g (Fin.insertNth 0 true y))) / 2 +
      avg (fun y => ((g (Fin.insertNth 0 false y) - g (Fin.insertNth 0 true y)) / 2) ^ 2) := by
  let g0 : (Fin m → Bool) → ℝ := fun y => g (Fin.insertNth 0 false y)
  let g1 : (Fin m → Bool) → ℝ := fun y => g (Fin.insertNth 0 true y)
  unfold dirichlet
  rw [sum_finset_split0]
  have hterm : ∀ T : Finset (Fin m),
      ((T.map (Fin.succAboveEmb 0)).card : ℝ) * fhat g (T.map (Fin.succAboveEmb 0)) ^ 2 +
        ((insert 0 (T.map (Fin.succAboveEmb 0))).card : ℝ) *
          fhat g (insert 0 (T.map (Fin.succAboveEmb 0))) ^ 2 =
      ((T.card : ℝ) * fhat g0 T ^ 2 + (T.card : ℝ) * fhat g1 T ^ 2) / 2 +
        fhat (fun y => (g0 y - g1 y) / 2) T ^ 2 := by
    intro T
    rw [Finset.card_insert_of_notMem (not_mem_map_succAbove0 T), Finset.card_map,
      fhat_map0, fhat_insert_map0]
    have hdiff : fhat (fun y => (g0 y - g1 y) / 2) T = (fhat g0 T - fhat g1 T) / 2 := by
      unfold fhat avg
      rw [← sub_div, div_right_comm, ← Finset.sum_sub_distrib]
      congr 1
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun y _ => by ring
    rw [hdiff]
    push_cast
    dsimp [g0, g1]
    ring
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_add_distrib, parseval_real]

private lemma avg_mul_le_sqrt_mul_sqrt {m : ℕ} (u v : (Fin m → Bool) → ℝ) :
    avg (fun y => u y * v y) ≤ Real.sqrt (avg (fun y => u y ^ 2)) * Real.sqrt (avg (fun y => v y ^ 2)) := by
  have hu : 0 ≤ avg (fun y => u y ^ 2) := avg_nonneg fun _ => sq_nonneg _
  have hv : 0 ≤ avg (fun y => v y ^ 2) := avg_nonneg fun _ => sq_nonneg _
  have hcs : avg (fun y => u y * v y) ^ 2 ≤ avg (fun y => u y ^ 2) * avg (fun y => v y ^ 2) := by
    unfold avg
    have hsum := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m → Bool)) u v
    have h2 : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    rw [div_pow, div_mul_div_comm, ← sq]
    exact div_le_div_of_nonneg_right hsum (sq_nonneg _)
  have hsq : (Real.sqrt (avg (fun y => u y ^ 2)) * Real.sqrt (avg (fun y => v y ^ 2))) ^ 2 =
      avg (fun y => u y ^ 2) * avg (fun y => v y ^ 2) := by
    rw [mul_pow, Real.sq_sqrt hu, Real.sq_sqrt hv]
  have hprod_nn : 0 ≤ Real.sqrt (avg (fun y => u y ^ 2)) * Real.sqrt (avg (fun y => v y ^ 2)) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  nlinarith

/-- **Full `n`-Dimensional Gross Logarithmic Sobolev Inequality on `{±1}ⁿ`**:
For every `m : ℕ` and every `g : (Fin m → Bool) → ℝ`,
`E[g² ln(g²)] - E[g²] ln(E[g²]) ≤ 2 · ∑_S |S| · ĝ(S)²`. -/
theorem gross_lsi_cube : ∀ (m : ℕ) (g : (Fin m → Bool) → ℝ),
    entSq g ≤ 2 * dirichlet g := by
  intro m
  induction m with
  | zero =>
    intro g
    have hfun : (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := by
      ext x; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Subsingleton.elim x Fin.elim0
    have huniv : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by
      ext S; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Finset.eq_empty_of_isEmpty S
    unfold entSq dirichlet avg
    rw [hfun, huniv]; simp
  | succ m ih =>
    intro g
    let g0 : (Fin m → Bool) → ℝ := fun y => g (Fin.insertNth 0 false y)
    let g1 : (Fin m → Bool) → ℝ := fun y => g (Fin.insertNth 0 true y)
    set P0 := avg (fun y => g0 y ^ 2)
    set P1 := avg (fun y => g1 y ^ 2)
    have hP0 : 0 ≤ P0 := avg_nonneg fun _ => sq_nonneg _
    have hP1 : 0 ≤ P1 := avg_nonneg fun _ => sq_nonneg _
    have hent_split : entSq g =
        (entSq g0 + entSq g1) / 2 +
        ((P0 * Real.log P0 + P1 * Real.log P1) / 2 -
          ((P0 + P1) / 2) * Real.log ((P0 + P1) / 2)) := by
      unfold entSq
      rw [avg_insertNth0 (fun x => g x ^ 2 * Real.log (g x ^ 2)),
        avg_insertNth0 (fun x => g x ^ 2)]
      change (avg (fun y => g0 y ^ 2 * Real.log (g0 y ^ 2)) +
              avg (fun y => g1 y ^ 2 * Real.log (g1 y ^ 2))) / 2 -
          ((P0 + P1) / 2) * Real.log ((P0 + P1) / 2) = _
      ring
    have h2pt : (P0 * Real.log P0 + P1 * Real.log P1) / 2 -
        ((P0 + P1) / 2) * Real.log ((P0 + P1) / 2) ≤ (Real.sqrt P0 - Real.sqrt P1) ^ 2 / 2 := by
      have := two_point_gross_lsi (Real.sqrt P0) (Real.sqrt P1)
      rwa [Real.sq_sqrt hP0, Real.sq_sqrt hP1] at this
    have hmink : (Real.sqrt P0 - Real.sqrt P1) ^ 2 / 2 ≤
        2 * avg (fun y => ((g0 y - g1 y) / 2) ^ 2) := by
      have hcs := avg_mul_le_sqrt_mul_sqrt g0 g1
      have hsq_eq : 2 * avg (fun y => ((g0 y - g1 y) / 2) ^ 2) =
          (P0 + P1 - 2 * avg (fun y => g0 y * g1 y)) / 2 := by
        dsimp [P0, P1]
        unfold avg
        have hsum : ∑ y : Fin m → Bool, ((g0 y - g1 y) / 2) ^ 2 =
            ((∑ y, g0 y ^ 2) + (∑ y, g1 y ^ 2) - 2 * ∑ y, g0 y * g1 y) / 4 := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.sum_div]
          refine Finset.sum_congr rfl fun y _ => by ring
        rw [hsum]; ring
      have hlhs_eq : (Real.sqrt P0 - Real.sqrt P1) ^ 2 / 2 =
          (P0 + P1 - 2 * (Real.sqrt P0 * Real.sqrt P1)) / 2 := by
        rw [sub_sq, Real.sq_sqrt hP0, Real.sq_sqrt hP1]; ring
      rw [hsq_eq, hlhs_eq]
      linarith
    have ih0 := ih g0
    have ih1 := ih g1
    rw [hent_split, dirichlet_split g]
    change (entSq g0 + entSq g1) / 2 +
        ((P0 * Real.log P0 + P1 * Real.log P1) / 2 -
          ((P0 + P1) / 2) * Real.log ((P0 + P1) / 2)) ≤
      2 * ((dirichlet g0 + dirichlet g1) / 2 + avg (fun y => ((g0 y - g1 y) / 2) ^ 2))
    linarith

/-! ### Part 3: Block-Restriction Fourier Identity and Proof of `R6.H1` -/

/-- Main theorem proving `OMA.R_wpc_entropy_influence_conjecture_R6.H1` with exact constant `2 / ln 2`. -/
theorem r6_h1_proof : OMA.R_wpc_entropy_influence_conjecture_R6.H1 := by
  intro n f Y
  let G : Finset (Fin n) → (Fin n → Bool) → ℝ := fun A y =>
    fourier (fun x => f (fun i => if i ∈ Y then y i else x i)) A
  let P : Finset (Fin n) → ℝ := fun A =>
    ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S \ Y = A), fourier f S ^ 2
  -- Fourier coefficient of `y ↦ G A y` at `B`.
  have hfhat_G : ∀ A B : Finset (Fin n), fhat (G A) B =
      if B ⊆ Y ∧ A ∩ Y = ∅ then fourier f (A ∪ B) else 0 := by
    intro A B
    unfold fhat avg chi
    dsimp only [G]
    simp_rw [OMA.R_wpc_entropy_influence_conjecture_R6.fourier_eq_div]
    exact OMA.R_wpc_entropy_influence_conjecture_R6.restr_coeff (fun z => sgn (f z)) Y A B
  -- Second moment of `G A` equals the block marginal `P A`.
  have havg_GA : ∀ A : Finset (Fin n), avg (fun y => G A y ^ 2) = P A := by
    intro A
    unfold avg
    dsimp only [G, P]
    have h := OMA.R_wpc_entropy_influence_conjecture_R6.avg_restr_weighted f Y
      (fun B => if B = A then 1 else 0)
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
    rw [h, Finset.sum_filter]
  -- Sum `gross_lsi_cube n (G A)` over all `A : Finset (Fin n)`.
  have hsum_lsi :
      ∑ A : Finset (Fin n), entSq (G A) ≤ 2 * ∑ A : Finset (Fin n), dirichlet (G A) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun A _ => gross_lsi_cube n (G A)
  -- Evaluate LHS in natural log: `∑ A, entSq (G A) = ln 2 · (H(P_Y) - E_y[H(f̂_{Y,y}²)])`.
  have hlog_inv : ∀ u : ℝ, u * Real.log (1 / u) = -(u * Real.log u) := by
    intro u; rw [one_div, Real.log_inv]; ring
  have hLHS : ∑ A : Finset (Fin n), entSq (G A) =
      Real.log 2 *
        ((∑ A : Finset (Fin n), P A * Real.logb 2 (1 / P A)) -
         (∑ y : Fin n → Bool,
           spectralEntropy (fun x => f (fun i => if i ∈ Y then y i else x i))) / (2 : ℝ) ^ n) := by
    have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
    have hterm : ∀ A : Finset (Fin n), entSq (G A) =
        P A * Real.log (1 / P A) - avg (fun y => G A y ^ 2 * Real.log (1 / G A y ^ 2)) := by
      intro A
      unfold entSq
      rw [havg_GA A]
      have h1 : avg (fun y => G A y ^ 2 * Real.log (1 / G A y ^ 2)) =
          -avg (fun y => G A y ^ 2 * Real.log (G A y ^ 2)) := by
        unfold avg
        simp_rw [hlog_inv]
        rw [Finset.sum_neg_distrib, neg_div]
      rw [h1, hlog_inv]; ring
    simp_rw [hterm, Finset.sum_sub_distrib]
    have hswap : ∑ A : Finset (Fin n), avg (fun y => G A y ^ 2 * Real.log (1 / G A y ^ 2)) =
        Real.log 2 * ((∑ y : Fin n → Bool,
          spectralEntropy (fun x => f (fun i => if i ∈ Y then y i else x i))) / (2 : ℝ) ^ n) := by
      unfold avg spectralEntropy
      rw [← Finset.sum_div, Finset.sum_comm, mul_div_assoc', Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun A _ => ?_
      dsimp [G]
      rw [Real.logb]
      field_simp [hlog2]
    have hP_log : ∑ A : Finset (Fin n), P A * Real.log (1 / P A) =
        Real.log 2 * ∑ A : Finset (Fin n), P A * Real.logb 2 (1 / P A) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun A _ => ?_
      rw [Real.logb]
      field_simp [hlog2]
    rw [hP_log, hswap]; ring
  -- Evaluate RHS: `∑ A, dirichlet (G A) = I_Y(f)`.
  have hRHS : ∑ A : Finset (Fin n), dirichlet (G A) =
      ∑ S : Finset (Fin n), ((S ∩ Y).card : ℝ) * fourier f S ^ 2 := by
    unfold dirichlet
    have hterm : ∀ A B : Finset (Fin n), (B.card : ℝ) * fhat (G A) B ^ 2 =
        if B ⊆ Y ∧ A ∩ Y = ∅ then (B.card : ℝ) * fourier f (A ∪ B) ^ 2 else 0 := by
      intro A B
      rw [hfhat_G]
      split_ifs <;> simp
    simp_rw [hterm]
    rw [OMA.R_wpc_entropy_influence_conjecture_R6.sum_split_sdiff_inter]
    simp_rw [Finset.sdiff_union_inter]
  rw [hLHS, hRHS] at hsum_lsi
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hdiv := div_le_div_of_nonneg_right hsum_lsi hlog2_pos.le
  rw [mul_div_cancel_left₀ _ (ne_of_gt hlog2_pos)] at hdiv
  have hrhs_eq : (2 * ∑ S : Finset (Fin n), ((S ∩ Y).card : ℝ) * fourier f S ^ 2) / Real.log 2 =
      (2 / Real.log 2) * ∑ S : Finset (Fin n), ((S ∩ Y).card : ℝ) * fourier f S ^ 2 := by ring
  dsimp only [P] at hdiv
  linarith

end OMA.FEIR6H1

theorem OMA.solution : OMA.R_wpc_entropy_influence_conjecture_R6.H1 :=
  OMA.FEIR6H1.r6_h1_proof
