import OMAStatements.S_oeis_a335636
import Mathlib

namespace TanProd
open Finset Filter Topology PowerSeries

/-! ### truncated l1 norm -/

noncomputable def nrm (J : ℕ) (p : PowerSeries ℝ) : ℝ := ∑ i ∈ range (J+1), |coeff i p|

lemma nrm_nonneg (J : ℕ) (p : PowerSeries ℝ) : 0 ≤ nrm J p := sum_nonneg fun _ _ => abs_nonneg _

lemma nrm_mul (J : ℕ) (p q : PowerSeries ℝ) : nrm J (p * q) ≤ nrm J p * nrm J q := by
  unfold nrm
  calc ∑ n ∈ range (J+1), |coeff n (p * q)| ≤ ∑ n ∈ range (J+1), ∑ x ∈ antidiagonal n, |coeff x.1 p| * |coeff x.2 q| := by
        refine sum_le_sum fun n _ => ?_
        rw [coeff_mul]
        refine (abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
        exact sum_congr rfl fun x _ => abs_mul _ _
    _ ≤ ∑ x ∈ range (J+1) ×ˢ range (J+1), |coeff x.1 p| * |coeff x.2 q| := by
        rw [← sum_biUnion]
        · refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
          intro x hx
          obtain ⟨n, hn, hx⟩ := mem_biUnion.1 hx
          have := mem_antidiagonal.1 hx
          have := mem_range.1 hn
          exact mem_product.2 ⟨mem_range.2 (by omega), mem_range.2 (by omega)⟩
        · intro m _ n _ hmn
          rw [Function.onFun, Finset.disjoint_left]
          intro x h1 h2
          exact hmn ((mem_antidiagonal.1 h1).symm.trans (mem_antidiagonal.1 h2))
    _ = _ := by rw [sum_product, sum_mul]; exact sum_congr rfl fun x _ => by rw [mul_sum]

lemma nrm_add (J : ℕ) (p q : PowerSeries ℝ) : nrm J (p + q) ≤ nrm J p + nrm J q := by
  unfold nrm
  rw [← sum_add_distrib]
  exact sum_le_sum fun i _ => by rw [map_add]; exact abs_add_le _ _

lemma nrm_one (J : ℕ) : nrm J (1 : PowerSeries ℝ) = 1 := by
  unfold nrm
  rw [sum_eq_single 0]
  · simp
  · intro i _ hi; simp [coeff_one, hi]
  · simp

/-- absolutely convergent series multiply -/
lemma hasSum_mul (p q : PowerSeries ℝ) (P Q : ℝ) (hp : Summable fun i => |coeff i p|) (hq : Summable fun i => |coeff i q|)
    (hP : HasSum (fun i => coeff i p) P) (hQ : HasSum (fun i => coeff i q) Q) :
    (Summable fun i => |coeff i (p * q)|) ∧ HasSum (fun i => coeff i (p * q)) (P * Q) := by
  have hp' : Summable fun i => ‖coeff i p‖ := hp
  have hq' : Summable fun i => ‖coeff i q‖ := hq
  have h1 := summable_norm_sum_mul_antidiagonal_of_summable_norm hp' hq'
  have h2 := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hp' hq'
  rw [hP.tsum_eq, hQ.tsum_eq] at h2
  have e : ∀ n, coeff n (p * q) = ∑ kl ∈ antidiagonal n, coeff kl.1 p * coeff kl.2 q := fun n => coeff_mul n p q
  constructor
  · simp only [e]; exact h1
  · simp only [e]
    rw [h2]; exact h1.of_norm.hasSum

/-! ### infinite products -/

section lim
variable (A : ℕ → PowerSeries ℝ) (s : ℕ → ℝ) (V : ℕ → ℝ)
  (hA : ∀ k J, nrm J (A k - 1) ≤ s k) (hs : Summable s)
  (hc : ∀ k j, j ≤ k → coeff j (A k - 1) = 0)
  (hab : ∀ k, Summable fun i => |coeff i (A k)|) (hV : ∀ k, HasSum (fun i => coeff i (A k)) (V k))
  (L : ℝ) (hL : Tendsto (fun N => ∏ k ∈ range N, V k) atTop (𝓝 L))
include hA hs hc hab hV hL

lemma prod_lim : Tendsto (fun J => ∑ j ∈ range (J+1), coeff j (∏ k ∈ range J, A k)) atTop (𝓝 L) := by
  set p : ℕ → PowerSeries ℝ := fun N => ∏ k ∈ range N, A k with hp
  have s0 : ∀ k, 0 ≤ s k := fun k => (nrm_nonneg 0 _).trans (hA k 0)
  set C := Real.exp (∑' k, s k) with hC
  have hpb : ∀ J N, nrm J (p N) ≤ C := by
    intro J N
    have h1 : nrm J (p N) ≤ Real.exp (∑ k ∈ range N, s k) := by
      induction N with
      | zero => simp [hp, nrm_one]
      | succ N ih =>
        have e : p (N+1) = p N * A N := prod_range_succ _ _
        rw [e, sum_range_succ, Real.exp_add]
        refine (nrm_mul J _ _).trans (mul_le_mul ih ?_ (nrm_nonneg _ _) (Real.exp_pos _).le)
        have : A N = (A N - 1) + 1 := by ring
        rw [this]
        refine (nrm_add J _ _).trans ?_
        rw [nrm_one]
        exact (add_le_add (hA N J) le_rfl).trans (Real.add_one_le_exp _)
    exact h1.trans (Real.exp_le_exp.2 (sum_le_hasSum _ (fun k _ => s0 k) hs.hasSum))
  have hdiff : ∀ J N M, N ≤ M → nrm J (p M - p N) ≤ C * (∑ k ∈ range M, s k - ∑ k ∈ range N, s k) := by
    intro J N M hNM
    induction M, hNM using Nat.le_induction with
    | base => simp [nrm]
    | succ M hM ih =>
      have e : p (M+1) - p N = (p M - p N) + p M * (A M - 1) := by
        have : p (M+1) = p M * A M := prod_range_succ _ _
        rw [this]; ring
      rw [e, sum_range_succ]
      refine (nrm_add J _ _).trans ?_
      have : nrm J (p M * (A M - 1)) ≤ C * s M :=
        (nrm_mul J _ _).trans (mul_le_mul (hpb J M) (hA M J) (nrm_nonneg _ _) (Real.exp_pos _).le)
      linarith
  have hval : ∀ N, (Summable fun i => |coeff i (p N)|) ∧ HasSum (fun i => coeff i (p N)) (∏ k ∈ range N, V k) := by
    intro N
    induction N with
    | zero =>
      have h1 : ∀ i, i ∉ ({0} : Finset ℕ) → coeff i (p 0) = 0 := by
        intro i hi
        simp only [hp, range_zero, prod_empty, coeff_one]
        rw [if_neg (by simpa using hi)]
      constructor
      · exact (hasSum_sum_of_ne_finset_zero (s := ({0} : Finset ℕ)) (f := fun i => |coeff i (p 0)|) (L := SummationFilter.unconditional ℕ) fun i hi => by rw [h1 i hi, abs_zero]).summable
      · have := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℕ) h1
        simpa [hp] using this
    | succ N ih =>
      have e : p (N+1) = p N * A N := prod_range_succ _ _
      rw [e, prod_range_succ]
      exact hasSum_mul _ _ _ _ ih.1 (hab N) ih.2 (hV N)
  -- uniform closeness
  have hclose : ∀ N J, N ≤ J → |∑ j ∈ range (J+1), coeff j (p J) - ∑ j ∈ range (J+1), coeff j (p N)| ≤
      C * (∑' k, s k - ∑ k ∈ range N, s k) := by
    intro N J hNJ
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have h1 := hdiff J N J hNJ
    unfold nrm at h1
    simp only [map_sub] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
    have hh : HasSum s (∑' k, s k) := hs.hasSum
    have := sum_le_hasSum (range J) (fun k _ => s0 k) hh
    linarith
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hC0 : 0 < C := Real.exp_pos _
  have ht : Tendsto (fun N => C * (∑' k, s k - ∑ k ∈ range N, s k)) atTop (𝓝 0) := by
    have hh : HasSum s (∑' k, s k) := hs.hasSum
    have := (hh.tendsto_sum_nat.const_sub (∑' k, s k)).const_mul C
    simpa using this
  obtain ⟨N, hN1, hN2⟩ := ((ht.eventually (gt_mem_nhds (show (0:ℝ) < ε/3 by linarith))).and
    ((Metric.tendsto_nhds.1 hL) (ε/3) (by linarith))).exists
  have hv := (hval N).2.tendsto_sum_nat
  have hv' := (tendsto_add_atTop_iff_nat 1).2 hv
  obtain ⟨J0, hJ0⟩ := (Metric.tendsto_atTop.1 hv') (ε/3) (by linarith)
  refine ⟨max N J0, fun J hJ => ?_⟩
  have h1 := hclose N J (le_trans (le_max_left _ _) hJ)
  have h2 := hJ0 J (le_trans (le_max_right _ _) hJ)
  rw [Real.dist_eq] at h2 hN2 ⊢
  have e : ∑ j ∈ range (J+1), coeff j (p J) - L = (∑ j ∈ range (J+1), coeff j (p J) - ∑ j ∈ range (J+1), coeff j (p N)) +
      (∑ j ∈ range (J+1), coeff j (p N) - ∏ k ∈ range N, V k) + (∏ k ∈ range N, V k - L) := by ring
  rw [e]
  refine (abs_add_three _ _ _).trans_lt ?_
  linarith

end lim

/-! ### series in `X^K` -/

noncomputable def Y (K : ℕ) (b : ℕ → ℝ) : PowerSeries ℝ := PowerSeries.mk fun n => if K ∣ n then b (n / K) else 0

lemma coeff_Y_mul (K : ℕ) (hK : 0 < K) (b : ℕ → ℝ) (m : ℕ) : coeff (K * m) (Y K b) = b m := by
  unfold Y; rw [coeff_mk, if_pos (dvd_mul_right K m), Nat.mul_div_cancel_left _ hK]

lemma coeff_Y_not (K : ℕ) (b : ℕ → ℝ) (n : ℕ) (h : ¬ K ∣ n) : coeff n (Y K b) = 0 := by
  unfold Y; rw [coeff_mk, if_neg h]

lemma Y_mul (K : ℕ) (hK : 0 < K) (b c : ℕ → ℝ) : Y K b * Y K c = Y K fun m => ∑ x ∈ antidiagonal m, b x.1 * c x.2 := by
  ext n
  rw [coeff_mul]
  by_cases h : K ∣ n
  · obtain ⟨m, rfl⟩ := h
    rw [coeff_Y_mul K hK]
    symm
    refine sum_of_injOn (fun x => (K * x.1, K * x.2)) ?_ ?_ ?_ ?_
    · intro x _ y _ hxy
      simp only [Prod.mk.injEq] at hxy
      exact Prod.ext (Nat.eq_of_mul_eq_mul_left hK hxy.1) (Nat.eq_of_mul_eq_mul_left hK hxy.2)
    · intro x hx
      have := mem_antidiagonal.1 hx
      exact mem_antidiagonal.2 (by rw [← mul_add, this])
    · intro y hy hny
      have hy' := mem_antidiagonal.1 hy
      by_cases hd : K ∣ y.1
      · exfalso
        apply hny
        have hd2 : K ∣ y.2 := (Nat.dvd_add_right hd).1 (hy' ▸ dvd_mul_right K m)
        obtain ⟨u, hu⟩ := hd
        obtain ⟨v, hv⟩ := hd2
        refine ⟨(u, v), mem_antidiagonal.2 ?_, Prod.ext hu.symm hv.symm⟩
        rw [hu, hv, ← mul_add] at hy'
        exact Nat.eq_of_mul_eq_mul_left hK hy'
      · rw [coeff_Y_not K b _ hd, zero_mul]
    · intro x _
      rw [coeff_Y_mul K hK, coeff_Y_mul K hK]
  · rw [coeff_Y_not K _ n h]
    refine sum_eq_zero fun x hx => ?_
    have hx' := mem_antidiagonal.1 hx
    by_cases hd : K ∣ x.1
    · rw [coeff_Y_not K c x.2 (fun h2 => h (hx' ▸ dvd_add hd h2)), mul_zero]
    · rw [coeff_Y_not K b x.1 hd, zero_mul]

lemma Y_hasSum (K : ℕ) (hK : 0 < K) (b : ℕ → ℝ) (B : ℝ) (hb : HasSum b B) : HasSum (fun i => coeff i (Y K b)) B := by
  have hinj : Function.Injective (fun m : ℕ => K * m) := fun _ _ h => Nat.eq_of_mul_eq_mul_left hK h
  refine (hinj.hasSum_iff (fun x hx => ?_)).1 ?_
  · refine coeff_Y_not K b x fun ⟨m, hm⟩ => hx ⟨m, hm.symm⟩
  · simpa [Function.comp_def, coeff_Y_mul K hK] using hb

lemma Y_summable (K : ℕ) (hK : 0 < K) (b : ℕ → ℝ) (hb : Summable fun i => |b i|) : Summable fun i => |coeff i (Y K b)| := by
  have hinj : Function.Injective (fun m : ℕ => K * m) := fun _ _ h => Nat.eq_of_mul_eq_mul_left hK h
  refine (hinj.summable_iff (fun x hx => ?_)).1 ?_
  · rw [coeff_Y_not K b x fun ⟨m, hm⟩ => hx ⟨m, hm.symm⟩, abs_zero]
  · simpa [Function.comp_def, coeff_Y_mul K hK] using hb

lemma Y_one (K : ℕ) : (1 : PowerSeries ℝ) = Y K fun m => if m = 0 then 1 else 0 := by
  ext n
  unfold Y
  rw [coeff_mk, coeff_one]
  by_cases h : n = 0
  · subst h; simp
  · rw [if_neg h]
    by_cases hd : K ∣ n
    · rw [if_pos hd]
      show (0:ℝ) = if n / K = 0 then 1 else 0
      rw [if_neg]
      intro h0
      obtain ⟨m, rfl⟩ := hd
      rcases K.eq_zero_or_pos with hK | hK
      · subst hK; simp at h
      · rw [Nat.mul_div_cancel_left _ hK] at h0
        subst h0; simp at h
    · rw [if_neg hd]

/-- norm of a series in `X^K` with vanishing low terms -/
lemma nrm_Y (K : ℕ) (hK : 0 < K) (b : ℕ → ℝ) (B : ℝ) (hb : ∀ J, ∑ i ∈ range (J+1), |b i| ≤ B) (J : ℕ) : nrm J (Y K b) ≤ B := by
  unfold nrm
  refine le_trans ?_ (hb J)
  have : ∑ i ∈ range (J+1), |coeff i (Y K b)| = ∑ i ∈ (range (J+1)).filter (K ∣ ·), |coeff i (Y K b)| := by
    rw [sum_filter]
    refine sum_congr rfl fun i _ => ?_
    split_ifs with h
    · rfl
    · rw [coeff_Y_not K b i h, abs_zero]
  rw [this]
  have h2 : ∑ i ∈ (range (J+1)).filter (K ∣ ·), |coeff i (Y K b)| = ∑ m ∈ ((range (J+1)).filter (K ∣ ·)).image (· / K), |b m| := by
    rw [sum_image]
    · refine sum_congr rfl fun i hi => ?_
      obtain ⟨m, rfl⟩ := (mem_filter.1 hi).2
      rw [coeff_Y_mul K hK, Nat.mul_div_cancel_left _ hK]
    · intro x hx y hy hxy
      obtain ⟨u, rfl⟩ := (mem_filter.1 (mem_coe.1 hx)).2
      obtain ⟨v, rfl⟩ := (mem_filter.1 (mem_coe.1 hy)).2
      simp only [Nat.mul_div_cancel_left _ hK] at hxy
      rw [hxy]
  rw [h2]
  refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => abs_nonneg _
  intro m hm
  obtain ⟨i, hi, rfl⟩ := mem_image.1 hm
  have := mem_range.1 (mem_filter.1 hi).1
  have := Nat.div_le_self i K
  exact mem_range.2 (by omega)

/-! ### the exponential factors -/

/-- `exp(-X^K/K)` -/
noncomputable def ek (K m : ℕ) : ℝ := (-(1 / (K:ℝ))) ^ m / m.factorial
noncomputable def Ek (K : ℕ) : PowerSeries ℝ := Y K (ek K)

lemma ek_hasSum (K : ℕ) : HasSum (ek K) (Real.exp (-(1 / (K:ℝ)))) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp (-(1 / (K:ℝ)))

lemma ek_abs (K : ℕ) : Summable fun i => |ek K i| := by
  have := Real.summable_pow_div_factorial (1 / (K:ℝ))
  refine this.congr fun m => ?_
  unfold ek
  rw [abs_div, abs_pow, abs_neg, abs_of_nonneg (by positivity : (0:ℝ) ≤ 1 / K), abs_of_nonneg (by positivity : (0:ℝ) ≤ (m.factorial : ℝ))]

/-- `X * E' = -X^K E` -/
lemma Ek_rec (K : ℕ) (hK : 0 < K) (n : ℕ) : (n:ℝ) * coeff n (Ek K) = if K ≤ n then -coeff (n - K) (Ek K) else 0 := by
  unfold Ek
  by_cases h : K ∣ n
  · obtain ⟨m, rfl⟩ := h
    rw [coeff_Y_mul K hK]
    rcases m with _ | m
    · simp; omega
    · rw [if_pos (by nlinarith), show K * (m+1) - K = K * m by rw [mul_add, mul_one, Nat.add_sub_cancel], coeff_Y_mul K hK]
      unfold ek
      rw [pow_succ, Nat.factorial_succ]
      have : (K:ℝ) ≠ 0 := by positivity
      push_cast
      field_simp
  · rw [coeff_Y_not K _ n h, mul_zero]
    split_ifs with hle
    · rw [coeff_Y_not K _ _ (fun h2 => h ((Nat.dvd_sub_iff_left hle dvd_rfl).1 h2)), neg_zero]
    · rfl

/-- `P_N = ∏ E_k` agrees with `1 - X` up to degree `N` -/
noncomputable def PN (N : ℕ) : PowerSeries ℝ := ∏ k ∈ range N, Ek (k+1)

lemma PN_rec (N n : ℕ) : (n:ℝ) * coeff n (PN N) = -∑ k ∈ range N, if k + 1 ≤ n then coeff (n - (k+1)) (PN N) else 0 := by
  induction N generalizing n with
  | zero =>
    simp only [PN, range_zero, prod_empty, sum_empty, neg_zero, coeff_one]
    split_ifs with h <;> simp [h]
  | succ N ih =>
    have e : PN (N+1) = PN N * Ek (N+1) := prod_range_succ _ _
    -- coefficientwise Leibniz
    have hL : (n:ℝ) * coeff n (PN (N+1)) = ∑ x ∈ antidiagonal n, ((x.1:ℝ) * coeff x.1 (PN N)) * coeff x.2 (Ek (N+1)) +
        ∑ x ∈ antidiagonal n, coeff x.1 (PN N) * ((x.2:ℝ) * coeff x.2 (Ek (N+1))) := by
      rw [e, coeff_mul, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun x hx => ?_
      have : (n:ℝ) = x.1 + x.2 := by exact_mod_cast (mem_antidiagonal.1 hx).symm
      rw [this]; ring
    have shiftL : ∀ (p q : PowerSeries ℝ) (K : ℕ), ∑ x ∈ antidiagonal n, (if K ≤ x.1 then coeff (x.1 - K) p else 0) * coeff x.2 q =
        if K ≤ n then coeff (n - K) (p * q) else 0 := by
      intro p q K
      have h1 : ∀ m, (if K ≤ m then coeff (m - K) p else 0) = coeff m (X ^ K * p) := fun m => (coeff_X_pow_mul' p K m).symm
      simp only [h1]
      rw [← coeff_mul, mul_assoc, coeff_X_pow_mul']
    rw [hL, sum_range_succ, neg_add]
    congr 1
    · simp only [ih]
      have : ∀ x ∈ antidiagonal n, (-∑ k ∈ range N, if k + 1 ≤ x.1 then coeff (x.1 - (k+1)) (PN N) else 0) * coeff x.2 (Ek (N+1)) =
          -∑ k ∈ range N, (if k + 1 ≤ x.1 then coeff (x.1 - (k+1)) (PN N) else 0) * coeff x.2 (Ek (N+1)) := by
        intro x _; rw [neg_mul, sum_mul]
      rw [sum_congr rfl this, sum_neg_distrib, sum_comm]
      congr 1
      refine sum_congr rfl fun k _ => ?_
      rw [shiftL, ← e]
    · simp only [Ek_rec (N+1) (Nat.succ_pos N)]
      have : ∀ x ∈ antidiagonal n, coeff x.1 (PN N) * (if N + 1 ≤ x.2 then -coeff (x.2 - (N+1)) (Ek (N+1)) else 0) =
          -((fun y : ℕ × ℕ => (if N + 1 ≤ y.1 then coeff (y.1 - (N+1)) (Ek (N+1)) else 0) * coeff y.2 (PN N)) x.swap) := by
        intro x _
        simp only [Prod.fst_swap, Prod.snd_swap]
        split_ifs <;> ring
      rw [sum_congr rfl this, sum_neg_distrib, Finset.Nat.sum_antidiagonal_swap (n := n)
        (f := fun y : ℕ × ℕ => (if N + 1 ≤ y.1 then coeff (y.1 - (N+1)) (Ek (N+1)) else 0) * coeff y.2 (PN N)), shiftL, mul_comm, ← e]

lemma PN_coeff (N n : ℕ) (hn : n ≤ N) : coeff n (PN N) = coeff n (1 - X : PowerSeries ℝ) := by
  have hc0 : coeff 0 (PN N) = 1 := by
    unfold PN
    rw [coeff_zero_eq_constantCoeff, map_prod]
    refine prod_eq_one fun k _ => ?_
    rw [← coeff_zero_eq_constantCoeff_apply]
    have := coeff_Y_mul (k+1) (Nat.succ_pos k) (ek (k+1)) 0
    rw [mul_zero] at this
    unfold Ek; rw [this]; simp [ek]
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · rw [hc0]; simp
    · have h := PN_rec N (n+1)
      have e : ∑ k ∈ range N, (if k + 1 ≤ n + 1 then coeff (n + 1 - (k+1)) (PN N) else 0) = ∑ j ∈ range (n+1), coeff j (PN N) := by
        rw [← sum_filter]
        have : (range N).filter (fun k => k + 1 ≤ n + 1) = range (n+1) := by
          ext k; simp only [mem_filter, mem_range]; omega
        rw [this, ← sum_range_reflect (fun j => coeff j (PN N)) (n+1)]
        refine sum_congr rfl fun k hk => ?_
        have := mem_range.1 hk
        rw [show n + 1 - (k+1) = n + 1 - 1 - k by omega]
      rw [e] at h
      have e2 : ∑ j ∈ range (n+1), coeff j (PN N) = if n = 0 then 1 else 0 := by
        rw [sum_congr rfl fun j hj => ih j (by have := mem_range.1 hj; omega) (by have := mem_range.1 hj; omega)]
        simp only [map_sub, sum_sub_distrib, coeff_one, coeff_X, sum_ite_eq', mem_range]
        split_ifs <;> first | omega | norm_num
      rw [e2] at h
      have hn0 : ((n+1 : ℕ) : ℝ) ≠ 0 := by positivity
      apply mul_left_cancel₀ hn0
      rw [h]
      rcases n with _ | n
      · simp [coeff_one, coeff_X]
      · simp [coeff_one, coeff_X]

/-- prefix sums of `F * P_N` are coefficients of `F` -/
lemma prefix_eq (N j : ℕ) (hj : j ≤ N) (F : PowerSeries ℝ) : ∑ i ∈ range (j+1), coeff i (F * PN N) = coeff j F := by
  have h : ∀ i ≤ N, coeff i (F * PN N) = coeff i (F * (1 - X)) := by
    intro i hi
    rw [coeff_mul, coeff_mul]
    refine sum_congr rfl fun x hx => ?_
    rw [PN_coeff N x.2 (by have := mem_antidiagonal.1 hx; omega)]
  rw [sum_congr rfl fun i hi => h i (by have := mem_range.1 hi; omega)]
  have h2 : ∀ i, coeff i (F * (1 - X)) = coeff i F - if i = 0 then 0 else coeff (i-1) F := by
    intro i
    rw [mul_sub, mul_one, map_sub]
    rcases i with _ | i
    · simp
    · rw [coeff_succ_mul_X]; simp
  induction j with
  | zero => rw [range_one, sum_singleton, h2]; simp
  | succ j ih => rw [sum_range_succ, ih (by omega), h2]; simp

/-! ### renewal and Toeplitz -/

lemma toeplitz (w : ℕ → ℕ → ℝ) (hw : ∀ n j, 0 ≤ w n j) (h0 : ∀ j, Tendsto (fun n => w n j) atTop (𝓝 0))
    (κ : ℝ) (hκ : Tendsto (fun n => ∑ j ∈ range (n+1), w n j) atTop (𝓝 κ)) (φ : ℕ → ℝ) (L : ℝ) (hφ : Tendsto φ atTop (𝓝 L)) :
    Tendsto (fun n => ∑ j ∈ range (n+1), w n j * φ j) atTop (𝓝 (κ * L)) := by
  suffices h : Tendsto (fun n => ∑ j ∈ range (n+1), w n j * (φ j - L)) atTop (𝓝 0) by
    have := h.add (hκ.mul_const L)
    rw [zero_add] at this
    refine this.congr fun n => ?_
    rw [sum_mul, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by ring
  have hκ0 : 0 ≤ κ := ge_of_tendsto' hκ fun n => sum_nonneg fun j _ => hw n j
  rw [Metric.tendsto_atTop]
  intro ε hε
  set δ := ε / (2 * (κ + 2)) with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hφ) δ hδ0
  have hfin : Tendsto (fun n => ∑ j ∈ range N, w n j * |φ j - L|) atTop (𝓝 0) := by
    have := tendsto_finset_sum (range N) fun j _ => (h0 j).mul_const (|φ j - L|)
    simpa using this
  obtain ⟨n1, h1⟩ := (hfin.eventually (gt_mem_nhds (show (0:ℝ) < ε/2 by linarith))).exists_forall_of_atTop
  obtain ⟨n2, h2⟩ := (hκ.eventually (gt_mem_nhds (show κ < κ + 1 by linarith))).exists_forall_of_atTop
  refine ⟨max N (max n1 n2), fun n hn => ?_⟩
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : n1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn2 : n2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  rw [dist_zero_right, Real.norm_eq_abs]
  refine (abs_sum_le_sum_abs _ _).trans_lt ?_
  simp only [abs_mul, abs_of_nonneg (hw _ _)]
  rw [← sum_range_add_sum_Ico _ (show N ≤ n + 1 by omega)]
  have a1 := h1 n hn1
  have a2 : ∑ j ∈ Ico N (n+1), w n j * |φ j - L| ≤ ∑ j ∈ Ico N (n+1), w n j * δ := by
    refine sum_le_sum fun j hj => mul_le_mul_of_nonneg_left ?_ (hw n j)
    have := hN j (mem_Ico.1 hj).1
    rw [Real.dist_eq] at this
    exact this.le
  have a3 : ∑ j ∈ Ico N (n+1), w n j ≤ ∑ j ∈ range (n+1), w n j :=
    sum_le_sum_of_subset_of_nonneg (fun j hj => mem_range.2 (mem_Ico.1 hj).2) fun j _ _ => hw n j
  have a4 := h2 n hn2
  rw [← sum_mul] at a2
  have a5 : (∑ j ∈ Ico N (n+1), w n j) * δ ≤ (κ + 1) * δ := mul_le_mul_of_nonneg_right (by linarith) hδ0.le
  have a6 : (κ + 1) * δ < ε/2 := by
    have : (κ + 2) * δ = ε / 2 := by rw [hδ]; field_simp
    nlinarith
  linarith

end TanProd

namespace TanProd
open Finset Filter Topology PowerSeries

lemma hsc {f g : ℕ → ℝ} {a : ℝ} (hg : HasSum g a) (e : ∀ k, f k = g k) : HasSum f a := by
  rw [funext e]; exact hg

section renewal
variable (p c : ℕ → ℝ) (μ : ℝ) (hp : ∀ k, 0 ≤ p k) (hp1 : HasSum p 1) (p0 : p 0 = 0) (p1 : 0 < p 1)
  (hμ : HasSum (fun k : ℕ => (k:ℝ) * p k) μ) (hc : ∀ n, 0 ≤ c n) (c0 : c 0 = 1)
  (hr : ∀ n, c (n+1) = ∑ k ∈ range (n+2), p k * c (n+1-k))

noncomputable def rr (p : ℕ → ℝ) (k : ℕ) : ℝ := 1 - ∑ m ∈ range (k+1), p m

include hp hp1 in
lemma rr_nonneg (k : ℕ) : 0 ≤ rr p k := sub_nonneg.2 (sum_le_hasSum _ (fun i _ => hp i) hp1)

include p0 c0 hr in
lemma rr_id (n : ℕ) : ∑ k ∈ range (n+1), rr p k * c (n-k) = 1 := by
  induction n with
  | zero => simp [rr, p0, c0]
  | succ n ih =>
    rw [sum_range_succ']
    have e : ∀ k ∈ range (n+1), rr p (k+1) * c (n+1-(k+1)) = rr p k * c (n-k) - p (k+1) * c (n-k) := by
      intro k _
      rw [show n+1-(k+1) = n-k by omega]
      unfold rr
      rw [sum_range_succ _ (k+1)]; ring
    rw [sum_congr rfl e, sum_sub_distrib, ih]
    have h := hr n
    rw [sum_range_succ', p0, zero_mul, add_zero] at h
    have e2 : ∑ k ∈ range (n+1), p (k+1) * c (n+1-(k+1)) = ∑ k ∈ range (n+1), p (k+1) * c (n-k) :=
      sum_congr rfl fun k _ => by rw [show n+1-(k+1) = n-k by omega]
    rw [e2] at h
    have r0 : rr p 0 = 1 := by simp [rr, p0]
    rw [r0, Nat.sub_zero, ← h]; ring

include hp hp1 hμ in
lemma rr_hasSum : HasSum (rr p) μ := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (rr_nonneg p hp hp1)]
  have e : ∀ N, ∑ k ∈ range N, rr p k = ∑ m ∈ range (N+1), (m:ℝ) * p m + N * rr p N := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [sum_range_succ, ih, sum_range_succ _ (N+1)]
      have : rr p (N+1) = rr p N - p (N+1) := by unfold rr; rw [sum_range_succ _ (N+1)]; ring
      rw [this]; push_cast; ring
  have h1 : Tendsto (fun N => ∑ m ∈ range (N+1), (m:ℝ) * p m) atTop (𝓝 μ) := (tendsto_add_atTop_iff_nat 1).2 hμ.tendsto_sum_nat
  have h2 : Tendsto (fun N : ℕ => (N:ℝ) * rr p N) atTop (𝓝 0) := by
    have h3 : Tendsto (fun N => μ - ∑ m ∈ range (N+1), (m:ℝ) * p m) atTop (𝓝 0) := by
      have := h1.const_sub μ; rwa [sub_self] at this
    refine squeeze_zero (fun N => mul_nonneg (by positivity) (rr_nonneg p hp hp1 N)) (fun N => ?_) h3
    have h4 := hμ.sub (hp1.mul_left (N:ℝ))
    have h5 := (hasSum_nat_add_iff' (N+1)).2 h4
    have h6 := h5.nonneg fun i => by
      have hi0 : (0:ℝ) ≤ i := by positivity
      have : (N:ℝ) ≤ ((i + (N+1) : ℕ) : ℝ) := by push_cast; linarith
      have := mul_le_mul_of_nonneg_right this (hp (i + (N+1)))
      linarith
    rw [sum_sub_distrib, ← mul_sum] at h6
    unfold rr
    linarith
  have := h1.add h2
  rw [add_zero] at this
  exact this.congr fun N => (e N).symm

include hp hp1 p0 hc c0 hr in
lemma c_le (n : ℕ) : c n ≤ 1 := by
  rw [← rr_id p c p0 c0 hr n]
  have r0 : rr p 0 = 1 := by simp [rr, p0]
  have := single_le_sum (f := fun k => rr p k * c (n-k)) (fun k _ => mul_nonneg (rr_nonneg p hp hp1 k) (hc _)) (mem_range.2 (Nat.succ_pos n))
  simpa [r0] using this

def Lim (c : ℕ → ℝ) (U : Ultrafilter ℕ) (x : ℝ) : Prop := (U : Filter ℕ) ≤ atTop ∧ Tendsto c U (𝓝 x)

include hp hp1 p0 hc c0 hr in
lemma exists_lim (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop) : ∃ x, x ∈ Set.Icc (0:ℝ) 1 ∧ Lim c U x := by
  have hK : IsCompact (Set.Icc (0:ℝ) 1) := isCompact_Icc
  have h := isCompact_iff_ultrafilter_le_nhds'.1 hK (U.map c) (by
    refine Filter.mem_map.2 (Filter.univ_mem' fun n => ?_)
    exact ⟨hc n, c_le p c hp hp1 p0 hc c0 hr n⟩)
  obtain ⟨x, hx, hl⟩ := h
  exact ⟨x, hx, hU, hl⟩

def sh (k : ℕ) (U : Ultrafilter ℕ) : Ultrafilter ℕ := U.map (fun n => n - k)

lemma sh_le (k : ℕ) (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop) : (sh k U : Filter ℕ) ≤ atTop := by
  have : Tendsto (fun n : ℕ => n - k) atTop atTop := tendsto_sub_atTop_nat k
  exact this.mono_left hU

lemma sh_sh (j k : ℕ) (U : Ultrafilter ℕ) : sh j (sh k U) = sh (k + j) U := by
  unfold sh
  rw [Ultrafilter.map_map]
  congr 1
  ext n; simp only [Function.comp]; omega

include hp hp1 p0 hc c0 hr in
/-- limit of a convolution along an ultrafilter -/
lemma conv_lim (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop) (x : ℕ → ℝ) (hx : ∀ k, Lim c (sh k U) (x k))
    (q : ℕ → ℝ) (hq : ∀ k, 0 ≤ q k) (hqs : Summable q) :
    Tendsto (fun n => ∑ k ∈ range (n+1), q k * c (n-k)) U (𝓝 (∑' k, q k * x k)) := by
  have h := tendsto_tsum_of_dominated_convergence (𝓕 := (U : Filter ℕ))
    (f := fun n k => if k ≤ n then q k * c (n-k) else 0) (g := fun k => q k * x k) (bound := q) hqs (fun k => ?_) ?_
  · refine h.congr fun n => ?_
    rw [tsum_eq_sum (s := range (n+1))]
    · exact sum_congr rfl fun k hk => if_pos (by have := mem_range.1 hk; omega)
    · intro k hk; rw [if_neg]; intro h; exact hk (mem_range.2 (by omega))
  · have h1 : Tendsto (fun n => c (n-k)) U (𝓝 (x k)) := (hx k).2
    refine (h1.const_mul (q k)).congr' ?_
    filter_upwards [hU (eventually_ge_atTop k)] with n hn
    rw [if_pos hn]
  · refine Eventually.of_forall fun n k => ?_
    split_ifs
    · rw [Real.norm_of_nonneg (mul_nonneg (hq k) (hc _))]
      exact mul_le_of_le_one_right (hq k) (c_le p c hp hp1 p0 hc c0 hr _)
    · rw [norm_zero]; exact hq k

include hp hp1 p0 p1 hμ hc c0 hr in
lemma extreme (ℓ : ℝ) (U : Ultrafilter ℕ) (hU : Lim c U ℓ) (σ : ℝ) (hσ : σ ≠ 0)
    (hext : ∀ (W : Ultrafilter ℕ) (y : ℝ), Lim c W y → 0 ≤ σ * (ℓ - y)) : ℓ * μ = 1 := by
  have step : ∀ W : Ultrafilter ℕ, Lim c W ℓ → Lim c (sh 1 W) ℓ := by
    intro W hW
    choose x hx1 hx2 using fun k => exists_lim p c hp hp1 p0 hc c0 hr (sh k W) (sh_le k W hW.1)
    have h1 := conv_lim p c hp hp1 p0 hc c0 hr W hW.1 x hx2 p hp hp1.summable
    have h2 : Tendsto (fun n => ∑ k ∈ range (n+1), p k * c (n-k)) W (𝓝 ℓ) := by
      refine hW.2.congr' ?_
      filter_upwards [hW.1 (eventually_ge_atTop 1)] with n hn
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n-1, by omega⟩
      exact hr m
    have h3 := tendsto_nhds_unique h2 h1
    have hxs : Summable fun k => p k * x k := by
      refine Summable.of_nonneg_of_le (fun k => mul_nonneg (hp k) (hx1 k).1) (fun k => ?_) hp1.summable
      exact mul_le_of_le_one_right (hp k) (hx1 k).2
    have h4 : HasSum (fun k => σ * (p k * (ℓ - x k))) (σ * (1 * ℓ - ℓ)) := by
      refine HasSum.mul_left σ ?_
      have := (hp1.mul_right ℓ).sub hxs.hasSum
      rw [← h3] at this
      exact hsc this fun k => by ring
    rw [one_mul, sub_self, mul_zero] at h4
    have h5 : ∀ k, 0 ≤ σ * (p k * (ℓ - x k)) := fun k => by
      have := mul_nonneg (hp k) (hext _ _ (hx2 k)); nlinarith
    have h6 := (hasSum_zero_iff_of_nonneg h5).1 h4
    have h7 : σ * (p 1 * (ℓ - x 1)) = 0 := congrFun h6 1
    have h8 : ℓ = x 1 := by
      rcases mul_eq_zero.1 h7 with h | h
      · exact absurd h hσ
      · rcases mul_eq_zero.1 h with h | h
        · exact absurd h p1.ne'
        · linarith
    rw [h8]; exact hx2 1
  have all : ∀ k, Lim c (sh k U) ℓ := by
    intro k
    induction k with
    | zero => simpa [sh] using hU
    | succ k ih => have := step _ ih; rwa [sh_sh] at this
  have hrs := rr_hasSum p μ hp hp1 hμ
  have h1 := conv_lim p c hp hp1 p0 hc c0 hr U hU.1 (fun _ => ℓ) all (rr p) (rr_nonneg p hp hp1) hrs.summable
  have h2 : Tendsto (fun n => ∑ k ∈ range (n+1), rr p k * c (n-k)) U (𝓝 1) :=
    tendsto_const_nhds.congr fun n => (rr_id p c p0 c0 hr n).symm
  have h3 := tendsto_nhds_unique h2 h1
  rw [tsum_mul_right, hrs.tsum_eq] at h3
  linarith

include hp hp1 p0 p1 hμ hc c0 hr in
theorem renewal : Tendsto c atTop (𝓝 (1 / μ)) := by
  set K := {x : ℝ | MapClusterPt x atTop c} with hKd
  have hKm : ∀ x, x ∈ K ↔ ∃ U : Ultrafilter ℕ, Lim c U x := fun x => mapClusterPt_iff_ultrafilter
  have hcl : IsClosed K := isClosed_setOf_clusterPt
  have hsub : K ⊆ Set.Icc 0 1 := by
    intro x hx
    obtain ⟨U, hU⟩ := (hKm x).1 hx
    exact isClosed_Icc.mem_of_tendsto hU.2 (Eventually.of_forall fun n => ⟨hc n, c_le p c hp hp1 p0 hc c0 hr n⟩)
  have hcomp : IsCompact K := isCompact_Icc.of_isClosed_subset hcl hsub
  have hne : K.Nonempty := by
    obtain ⟨x, _, hx⟩ := exists_lim p c hp hp1 p0 hc c0 hr (Ultrafilter.of atTop) (Ultrafilter.of_le _)
    exact ⟨x, (hKm x).2 ⟨_, hx⟩⟩
  have hbd : BddAbove K := hcomp.bddAbove
  have hbb : BddBelow K := hcomp.bddBelow
  obtain ⟨U1, hU1⟩ := (hKm _).1 (hcomp.sSup_mem hne)
  obtain ⟨U2, hU2⟩ := (hKm _).1 (hcomp.sInf_mem hne)
  have e1 := extreme p c μ hp hp1 p0 p1 hμ hc c0 hr _ U1 hU1 1 one_ne_zero fun W y hy => by
    have := le_csSup hbd ((hKm y).2 ⟨W, hy⟩); linarith
  have e2 := extreme p c μ hp hp1 p0 p1 hμ hc c0 hr _ U2 hU2 (-1) (by norm_num) fun W y hy => by
    have := csInf_le hbb ((hKm y).2 ⟨W, hy⟩); linarith
  have hμ0 : μ ≠ 0 := by intro h; rw [h, mul_zero] at e1; norm_num at e1
  rw [tendsto_iff_ultrafilter]
  intro U hU
  obtain ⟨x, _, hx⟩ := exists_lim p c hp hp1 p0 hc c0 hr U hU
  have hxK := (hKm x).2 ⟨U, hx⟩
  have l1 := le_csSup hbd hxK
  have l2 := csInf_le hbb hxK
  have f1 : sSup K = 1 / μ := by rw [eq_div_iff hμ0]; exact e1
  have f2 : sInf K = 1 / μ := by rw [eq_div_iff hμ0]; exact e2
  have : x = 1 / μ := le_antisymm (f1 ▸ l1) (f2 ▸ l2)
  rw [← this]; exact hx.2

end renewal

/-! ### the tangent series -/

noncomputable def T : PowerSeries ℝ := PowerSeries.sin ℝ * (PowerSeries.cos ℝ)⁻¹

lemma coeff_sin' (n : ℕ) : coeff n (PowerSeries.sin ℝ) = if Even n then 0 else (-1) ^ (n/2) / (n.factorial : ℝ) := by
  unfold PowerSeries.sin
  rw [coeff_mk]
  split_ifs <;> simp
lemma coeff_cos' (n : ℕ) : coeff n (PowerSeries.cos ℝ) = if Even n then (-1) ^ (n/2) / (n.factorial : ℝ) else 0 := by
  unfold PowerSeries.cos
  rw [coeff_mk]
  split_ifs <;> simp

lemma cos0 : constantCoeff (PowerSeries.cos ℝ) ≠ 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_cos']; simp

lemma cos_ne : (PowerSeries.cos ℝ) ≠ 0 := fun h => cos0 (by rw [h]; simp)

lemma T_cos : T * PowerSeries.cos ℝ = PowerSeries.sin ℝ := by
  unfold T; rw [mul_assoc, PowerSeries.inv_mul_cancel _ cos0, mul_one]

lemma d_sin : d⁄dX ℝ (PowerSeries.sin ℝ) = PowerSeries.cos ℝ := by
  ext n
  rw [coeff_derivative, coeff_sin', coeff_cos']
  by_cases h : Even n
  · have h2 : ¬ Even (n+1) := by rw [Nat.even_add_one]; simpa using h
    rw [if_neg h2, if_pos h]
    obtain ⟨m, rfl⟩ := h
    rw [show (m + m + 1)/2 = m by omega, show (m+m)/2 = m by omega, Nat.factorial_succ]
    push_cast; field_simp
  · have h2 : Even (n+1) := Nat.even_add_one.2 h
    rw [if_pos h2, if_neg h, zero_mul]

lemma d_cos : d⁄dX ℝ (PowerSeries.cos ℝ) = -PowerSeries.sin ℝ := by
  ext n
  rw [coeff_derivative, map_neg, coeff_sin', coeff_cos']
  by_cases h : Even n
  · have h2 : ¬ Even (n+1) := by rw [Nat.even_add_one]; simpa using h
    rw [if_neg h2, if_pos h]; simp
  · have h2 : Even (n+1) := Nat.even_add_one.2 h
    rw [if_pos h2, if_neg h]
    obtain ⟨m, rfl⟩ := Nat.not_even_iff_odd.1 h
    rw [show (2*m+1+1)/2 = m+1 by omega, show (2*m+1)/2 = m by omega, Nat.factorial_succ (2*m+1), pow_succ]
    push_cast; field_simp

lemma d_T : d⁄dX ℝ T = 1 + T * T := by
  have h := congrArg (d⁄dX ℝ) T_cos
  rw [Derivation.leibniz, d_sin, d_cos, smul_eq_mul, smul_eq_mul] at h
  apply mul_right_cancel₀ cos_ne
  rw [add_mul, one_mul, mul_assoc, T_cos]
  linear_combination h

lemma T_zero : coeff 0 T = 0 := by
  have := congrArg (coeff 0) T_cos
  rw [coeff_mul] at this
  simpa [coeff_sin', coeff_cos'] using this

lemma T_rec (n : ℕ) : ((n:ℝ) + 1) * coeff (n+1) T = coeff n (1 + T * T) := by
  rw [← d_T, coeff_derivative]; ring

lemma T_nonneg (n : ℕ) : 0 ≤ coeff n T := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · rw [T_zero]
    · have h := T_rec n
      have : 0 ≤ coeff n (1 + T * T) := by
        rw [map_add, coeff_one, coeff_mul]
        refine add_nonneg (by split_ifs <;> norm_num) (sum_nonneg fun x hx => ?_)
        have := mem_antidiagonal.1 hx
        exact mul_nonneg (ih _ (by omega)) (ih _ (by omega))
      rw [← h] at this
      exact nonneg_of_mul_nonneg_right this (by positivity)

lemma T_one : coeff 1 T = 1 := by
  have h := T_rec 0
  rw [map_add, coeff_mul] at h
  simpa [T_zero] using h

noncomputable def ρ : ℝ := Real.pi / 4
lemma ρ_pos : 0 < ρ := by unfold ρ; have := Real.pi_pos; positivity
lemma ρ_lt : ρ < 0.79 := by unfold ρ; have := Real.pi_lt_d2; linarith

noncomputable def TT : PowerSeries ℝ := rescale ρ T

lemma coeff_TT (n : ℕ) : coeff n TT = ρ ^ n * coeff n T := coeff_rescale _ _ _

lemma TT_nonneg (n : ℕ) : 0 ≤ coeff n TT := by
  rw [coeff_TT]; exact mul_nonneg (pow_nonneg ρ_pos.le n) (T_nonneg n)

lemma nrm_sin (J : ℕ) : nrm J (rescale ρ (PowerSeries.sin ℝ)) ≤ Real.exp ρ := by
  unfold nrm
  refine le_trans (sum_le_sum fun i _ => ?_) (Real.sum_le_exp_of_nonneg ρ_pos.le (J+1))
  rw [coeff_rescale, coeff_sin', abs_mul, abs_of_nonneg (pow_nonneg ρ_pos.le i)]
  split_ifs
  · rw [abs_zero, mul_zero]; have := ρ_pos; positivity
  · rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_nonneg (by positivity : (0:ℝ) ≤ i.factorial), mul_one_div]

lemma cosY : rescale ρ (PowerSeries.cos ℝ) = Y 2 fun m => (-1) ^ m * ρ ^ (2*m) / ((2*m).factorial : ℝ) := by
  ext n
  unfold Y
  rw [coeff_rescale, coeff_cos', coeff_mk]
  by_cases h : Even n
  · obtain ⟨m, rfl⟩ := h.two_dvd
    rw [if_pos h, if_pos (dvd_mul_right 2 m), Nat.mul_div_cancel_left _ (by norm_num)]
    ring
  · rw [if_neg h, if_neg (fun h2 => h (even_iff_two_dvd.2 h2)), mul_zero]

lemma nrm_cos (J : ℕ) : nrm J (1 - rescale ρ (PowerSeries.cos ℝ)) ≤ 1/2 := by
  have e : 1 - rescale ρ (PowerSeries.cos ℝ) = Y 2 fun m => (if m = 0 then 1 else 0) - (-1) ^ m * ρ ^ (2*m) / ((2*m).factorial : ℝ) := by
    rw [cosY, Y_one 2]
    ext n; unfold Y; rw [map_sub, coeff_mk, coeff_mk, coeff_mk]; split_ifs <;> ring
  rw [e]
  refine nrm_Y 2 (by norm_num) _ _ (fun K => ?_) J
  rw [sum_range_succ']
  have h0 : |(if (0:ℕ) = 0 then (1:ℝ) else 0) - (-1) ^ 0 * ρ ^ (2*0) / ((2*0).factorial : ℝ)| = 0 := by simp
  rw [h0, add_zero]
  set x := ρ ^ 2 / 2 with hx
  have hx1 : x ≤ 1/3 := by have := ρ_lt; have := ρ_pos; rw [hx]; nlinarith
  have hx0 : 0 ≤ x := by positivity
  have hterm : ∀ m ∈ range K, |(if m + 1 = 0 then (1:ℝ) else 0) - (-1) ^ (m+1) * ρ ^ (2*(m+1)) / ((2*(m+1)).factorial : ℝ)| ≤ (1/3) ^ (m+1) := by
    intro m _
    rw [if_neg (Nat.succ_ne_zero m), zero_sub, abs_neg, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (by have := ρ_pos; positivity), abs_of_nonneg (by positivity : (0:ℝ) ≤ ((2*(m+1)).factorial : ℝ))]
    have hf : ∀ k : ℕ, 2 ^ k ≤ (2*k).factorial := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [show 2*(k+1) = 2*k+1+1 by ring, Nat.factorial_succ, Nat.factorial_succ, pow_succ]
        have h1 : (2*k).factorial ≤ (2*k+1) * (2*k).factorial := Nat.le_mul_of_pos_left _ (by omega)
        calc 2 ^ k * 2 ≤ (2*k).factorial * 2 := Nat.mul_le_mul_right _ ih
          _ = 2 * (2*k).factorial := Nat.mul_comm _ _
          _ ≤ (2*k+1+1) * ((2*k+1) * (2*k).factorial) := Nat.mul_le_mul (by omega) h1
    calc ρ ^ (2*(m+1)) / ((2*(m+1)).factorial : ℝ) ≤ ρ ^ (2*(m+1)) / 2 ^ (m+1) :=
          div_le_div_of_nonneg_left (pow_nonneg ρ_pos.le _) (by positivity) (by exact_mod_cast hf (m+1))
      _ = x ^ (m+1) := by rw [hx, div_pow, ← pow_mul]
      _ ≤ _ := pow_le_pow_left₀ hx0 hx1 _
  refine (sum_le_sum hterm).trans ?_
  have : ∀ K : ℕ, ∑ m ∈ range K, ((1:ℝ)/3) ^ (m+1) = 1/2 - 1/2 * (1/3) ^ K := by
    intro K
    induction K with
    | zero => simp
    | succ K ih => rw [sum_range_succ, ih]; ring
  rw [this]
  have : (0:ℝ) ≤ (1/3) ^ K := by positivity
  linarith

lemma TT_cos : TT * rescale ρ (PowerSeries.cos ℝ) = rescale ρ (PowerSeries.sin ℝ) := by
  unfold TT; rw [← map_mul, T_cos]

lemma nrm_TT (J : ℕ) : nrm J TT ≤ 2 * Real.exp ρ := by
  have e : TT = rescale ρ (PowerSeries.sin ℝ) + TT * (1 - rescale ρ (PowerSeries.cos ℝ)) := by
    rw [← TT_cos]; ring
  have h : nrm J TT ≤ Real.exp ρ + nrm J TT * (1/2) := by
    conv_lhs => rw [e]
    refine (nrm_add J _ _).trans (add_le_add (nrm_sin J) ((nrm_mul J _ _).trans ?_))
    exact mul_le_mul_of_nonneg_left (nrm_cos J) (nrm_nonneg _ _)
  linarith

lemma TT_summable : Summable fun i => coeff i TT := by
  refine summable_of_sum_range_le (c := 2 * Real.exp ρ) TT_nonneg fun n => ?_
  rcases n with _ | n
  · simp; positivity
  · have := nrm_TT n
    unfold nrm at this
    simpa [abs_of_nonneg (TT_nonneg _)] using this

lemma cos_hasSum : HasSum (fun i => coeff i (rescale ρ (PowerSeries.cos ℝ))) (Real.cos ρ) := by
  rw [cosY]
  refine Y_hasSum 2 (by norm_num) _ _ ?_
  exact Real.hasSum_cos ρ

lemma cos_summable : Summable fun i => |coeff i (rescale ρ (PowerSeries.cos ℝ))| := by
  rw [cosY]
  refine Y_summable 2 (by norm_num) _ ?_
  have h := (Real.summable_pow_div_factorial ρ).comp_injective (i := fun m : ℕ => 2 * m) (fun a b h => by simpa using h)
  refine h.congr fun m => ?_
  simp only [Function.comp]
  rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (by have := ρ_pos; positivity),
    abs_of_nonneg (by positivity : (0:ℝ) ≤ ((2*m).factorial : ℝ))]

lemma sin_hasSum : HasSum (fun i => coeff i (rescale ρ (PowerSeries.sin ℝ))) (Real.sin ρ) := by
  have hinj : Function.Injective (fun m : ℕ => 2 * m + 1) := fun a b h => by simpa using h
  refine (hinj.hasSum_iff (fun x hx => ?_)).1 ?_
  · rw [coeff_rescale, coeff_sin', if_pos, mul_zero]
    by_contra h
    obtain ⟨m, rfl⟩ := Nat.not_even_iff_odd.1 h
    exact hx ⟨m, rfl⟩
  · refine hsc (Real.hasSum_sin ρ) fun m => ?_
    simp only [Function.comp]
    rw [coeff_rescale, coeff_sin', if_neg (by simp), show (2*m+1)/2 = m by omega]
    ring

lemma TT_hasSum : HasSum (fun i => coeff i TT) 1 := by
  have h1 := TT_summable.hasSum
  have habs : Summable fun i => |coeff i TT| := by simpa [abs_of_nonneg (TT_nonneg _)] using TT_summable
  have h2 := (hasSum_mul TT _ _ _ habs cos_summable h1 cos_hasSum).2
  rw [TT_cos] at h2
  have h3 := h2.unique sin_hasSum
  have e : Real.cos ρ = Real.sin ρ := by unfold ρ; rw [Real.cos_pi_div_four, Real.sin_pi_div_four]
  have hpos : Real.cos ρ ≠ 0 := by unfold ρ; rw [Real.cos_pi_div_four]; positivity
  rw [e] at h3 hpos
  have : ∑' i, coeff i TT = 1 := mul_right_cancel₀ hpos (by rw [h3, one_mul])
  rw [← this]; exact h1

lemma TT_abs : Summable fun i => |coeff i TT| := by simpa [abs_of_nonneg (TT_nonneg _)] using TT_summable

lemma pow_hasSum (j : ℕ) : (Summable fun i => |coeff i (TT ^ j)|) ∧ HasSum (fun i => coeff i (TT ^ j)) 1 := by
  induction j with
  | zero =>
    have h1 : ∀ i, i ∉ ({0} : Finset ℕ) → coeff i (TT ^ 0) = 0 := by
      intro i hi
      rw [pow_zero, coeff_one, if_neg (by simpa using hi)]
    constructor
    · exact (hasSum_sum_of_ne_finset_zero (s := ({0} : Finset ℕ)) (f := fun i => |coeff i (TT ^ 0)|) (L := SummationFilter.unconditional ℕ) fun i hi => by rw [h1 i hi, abs_zero]).summable
    · have := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℕ) h1
      simpa using this
  | succ j ih =>
    have := hasSum_mul _ _ _ _ ih.1 TT_abs ih.2 TT_hasSum
    rw [← pow_succ, one_mul] at this
    exact this

lemma mean : HasSum (fun k : ℕ => (k:ℝ) * coeff k TT) (Real.pi / 2) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [range_one, sum_singleton, Nat.cast_zero, zero_mul, sub_zero]
  have h := ((pow_hasSum 0).2.add (pow_hasSum 2).2).mul_left ρ
  have e : ρ * (1 + 1) = Real.pi / 2 := by unfold ρ; ring
  rw [e] at h
  refine hsc h fun k => ?_
  rw [coeff_TT, pow_succ, pow_zero]
  have h1 : coeff k (TT ^ 2) = ρ ^ k * coeff k (T * T) := by
    rw [sq]; unfold TT; rw [← map_mul, coeff_rescale]
  have h2 := T_rec k
  rw [map_add] at h2
  have h3 : coeff k (1 : PowerSeries ℝ) = ρ ^ k * coeff k (1 : PowerSeries ℝ) := by
    rw [coeff_one]; split_ifs with h
    · subst h; simp
    · simp
  rw [h1, h3]
  push_cast
  calc ((k:ℝ) + 1) * (ρ ^ k * ρ * coeff (k+1) T) = ρ * (ρ ^ k * (((k:ℝ) + 1) * coeff (k+1) T)) := by ring
    _ = _ := by rw [h2]; ring

/-! ### `1/(1 - tan)` -/

noncomputable def Cs : PowerSeries ℝ := (1 - TT)⁻¹

lemma TT_coeff_zero : constantCoeff TT = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_TT, T_zero, mul_zero]

lemma Cs_eq : Cs = 1 + TT * Cs := by
  have h0 : constantCoeff (1 - TT) ≠ 0 := by rw [map_sub, TT_coeff_zero]; simp
  have h : (1 - TT) * Cs = 1 := PowerSeries.mul_inv_cancel _ h0
  linear_combination h

lemma Cs_succ (n : ℕ) : coeff (n+1) Cs = ∑ k ∈ range (n+2), coeff k TT * coeff (n+1-k) Cs := by
  conv_lhs => rw [Cs_eq]
  rw [map_add, coeff_one, if_neg (Nat.succ_ne_zero n), zero_add, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

lemma Cs_zero : coeff 0 Cs = 1 := by
  rw [Cs_eq, map_add, coeff_mul]
  simp [TT_coeff_zero]

lemma Cs_nonneg (n : ℕ) : 0 ≤ coeff n Cs := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · rw [Cs_zero]; norm_num
    · rw [Cs_succ]
      refine sum_nonneg fun k _ => ?_
      rcases k with _ | k
      · rw [coeff_zero_eq_constantCoeff_apply, TT_coeff_zero, zero_mul]
      · exact mul_nonneg (TT_nonneg _) (ih _ (by omega))

lemma Cs_lim : Tendsto (fun n => coeff n Cs) atTop (𝓝 (2 / Real.pi)) := by
  have h := renewal (fun k => coeff k TT) (fun n => coeff n Cs) (Real.pi / 2) TT_nonneg TT_hasSum
    (by rw [coeff_zero_eq_constantCoeff_apply, TT_coeff_zero]) (by rw [coeff_TT, T_one]; have := ρ_pos; positivity) mean Cs_nonneg Cs_zero Cs_succ
  rwa [one_div_div] at h

lemma pow_nonneg' (j n : ℕ) : 0 ≤ coeff n (TT ^ j) := by
  induction j generalizing n with
  | zero => rw [pow_zero, coeff_one]; split_ifs <;> norm_num
  | succ j ih => rw [pow_succ, coeff_mul]; exact sum_nonneg fun x _ => mul_nonneg (ih _) (TT_nonneg _)

lemma pow_tendsto (j : ℕ) : Tendsto (fun n => coeff n (TT ^ j)) atTop (𝓝 0) := (pow_hasSum j).2.summable.tendsto_atTop_zero

lemma pow_high (j n : ℕ) (h : n < j) (q : PowerSeries ℝ) : coeff n (TT ^ j * q) = 0 := by
  have hd : (X : PowerSeries ℝ) ^ j ∣ TT ^ j := pow_dvd_pow_of_dvd (X_dvd_iff.2 TT_coeff_zero) j
  exact X_pow_dvd_iff.1 (hd.mul_right q) n h

lemma geo (q : PowerSeries ℝ) (i n : ℕ) (hi : i ≤ n) : ∑ j ∈ Ico i (n+1), coeff n (TT ^ j * q) = coeff n (TT ^ i * (Cs * q)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hi
  clear hi
  have hgen : ∀ d m, ∑ j ∈ Ico i (i + d), coeff m (TT ^ j * q) = coeff m (TT ^ i * (Cs * q)) - coeff m (TT ^ (i+d) * (Cs * q)) := by
    intro d m
    induction d with
    | zero => simp
    | succ d ih =>
      rw [← add_assoc, sum_Ico_succ_top (by omega), ih]
      have : TT ^ (i+d) * (Cs * q) = TT ^ (i+d) * q + TT ^ (i+d+1) * (Cs * q) := by
        conv_lhs => rw [Cs_eq]
        ring
      rw [this, map_add]; ring
  rw [add_assoc, hgen, pow_high (i+(d+1)) _ (by omega), sub_zero]

lemma conv_cesaro : Tendsto (fun n : ℕ => (∑ i ∈ range (n+1), coeff i Cs * coeff (n-i) Cs) / ((n:ℝ) + 1)) atTop (𝓝 ((2 / Real.pi) * (2 / Real.pi))) := by
  have hw : Tendsto (fun n : ℕ => ∑ j ∈ range (n+1), coeff (n-j) Cs / ((n:ℝ) + 1)) atTop (𝓝 (2 / Real.pi)) := by
    have h := (Cs_lim.cesaro)
    have h' := (tendsto_add_atTop_iff_nat 1).2 h
    refine h'.congr fun n => ?_
    rw [← sum_div, sum_range_reflect (fun j => coeff j Cs) (n+1) |>.symm]
    push_cast
    rw [inv_mul_eq_div]
  have h := toeplitz (fun n j => coeff (n-j) Cs / ((n:ℝ) + 1)) (fun n j => div_nonneg (Cs_nonneg _) (by positivity)) (fun j => ?_) _ hw
    (fun j => coeff j Cs) _ Cs_lim
  · refine h.congr fun n => ?_
    rw [sum_div]
    exact sum_congr rfl fun j _ => by ring
  · have h1 : Tendsto (fun n : ℕ => coeff (n-j) Cs) atTop (𝓝 (2 / Real.pi)) := Cs_lim.comp (tendsto_sub_atTop_nat j)
    have h2 : Tendsto (fun n : ℕ => 1 / ((n:ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have := h1.mul h2
    rw [mul_zero] at this
    exact this.congr fun n => by ring

lemma w2_sum (n : ℕ) : ∑ j ∈ range (n+1), ((j:ℝ) + 1) * coeff n (TT ^ j) = ∑ i ∈ range (n+1), coeff i Cs * coeff (n-i) Cs := by
  have h1 : ∑ i ∈ range (n+1), coeff i Cs * coeff (n-i) Cs = coeff n (Cs * Cs) := by
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have h2 := geo Cs 0 n (Nat.zero_le n)
  rw [pow_zero, one_mul, Nat.Ico_zero_eq_range] at h2
  have h3 : ∀ i ∈ range (n+1), coeff n (TT ^ i * Cs) = ∑ j ∈ Ico i (n+1), coeff n (TT ^ j) := by
    intro i hi
    have := geo 1 i n (by have := mem_range.1 hi; omega)
    simp only [mul_one] at this
    exact this.symm
  rw [h1, ← h2, sum_congr rfl h3]
  have h4 : ∀ j ∈ range (n+1), ((j:ℝ) + 1) * coeff n (TT ^ j) = ∑ i ∈ range (j+1), coeff n (TT ^ j) := by
    intro j _; rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
  rw [sum_congr rfl h4, range_eq_Ico]
  exact (Finset.sum_Ico_Ico_comm 0 (n+1) (fun i j => coeff n (TT ^ j))).symm ▸ by
    simp only [range_eq_Ico]

lemma final2 (f : ℕ → ℝ) (L : ℝ) (hf : Tendsto (fun j => f j / ((j:ℝ) + 1)) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ => (∑ j ∈ range (n+1), coeff n (TT ^ j) * f j) / ((n:ℝ) + 1)) atTop (𝓝 ((2 / Real.pi) * (2 / Real.pi) * L)) := by
  have h := toeplitz (fun n j => ((j:ℝ) + 1) * coeff n (TT ^ j) / ((n:ℝ) + 1))
    (fun n j => div_nonneg (mul_nonneg (by positivity) (pow_nonneg' j n)) (by positivity)) (fun j => ?_)
    ((2 / Real.pi) * (2 / Real.pi)) ?_ _ L hf
  · refine h.congr fun n => ?_
    rw [sum_div]
    refine sum_congr rfl fun j _ => ?_
    field_simp
  · have h1 := (pow_tendsto j).const_mul ((j:ℝ) + 1)
    have h2 : Tendsto (fun n : ℕ => 1 / ((n:ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have := h1.mul h2
    rw [mul_zero] at this
    exact this.congr fun n => by ring
  · refine conv_cesaro.congr fun n => ?_
    rw [← w2_sum, sum_div]

end TanProd

namespace TanProd
open Finset Filter Topology PowerSeries

/-! ### product limits -/

lemma Y_sub_one (K : ℕ) (a : ℕ → ℝ) : Y K a - 1 = Y K fun m => a m - if m = 0 then 1 else 0 := by
  rw [Y_one K]
  ext n; unfold Y; rw [map_sub, coeff_mk, coeff_mk, coeff_mk]; split_ifs <;> ring

lemma Y_low (k : ℕ) (a : ℕ → ℝ) (h0 : a 0 = 1) (j : ℕ) (hj : j ≤ k) : coeff j (Y (k+1) a - 1) = 0 := by
  rw [Y_sub_one]
  by_cases hd : (k+1) ∣ j
  · have : j = 0 := Nat.eq_zero_of_dvd_of_lt hd (by omega)
    subst this
    have := coeff_Y_mul (k+1) (Nat.succ_pos k) (fun m => a m - if m = 0 then 1 else 0) 0
    rw [mul_zero] at this
    rw [this, h0]; simp
  · exact coeff_Y_not _ _ _ hd

/-- convolution with the exponential -/
noncomputable def cv (b : ℕ → ℝ) (K m : ℕ) : ℝ := ∑ i ∈ range (m+1), b i * ek K (m - i)

lemma Y_cv (K : ℕ) (hK : 0 < K) (b : ℕ → ℝ) : Y K b * Ek K = Y K (cv b K) := by
  unfold Ek
  rw [Y_mul K hK]
  congr 1; ext m
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]; rfl

lemma ek_zero (K : ℕ) : ek K 0 = 1 := by simp [ek]
lemma ek_one (K : ℕ) : ek K 1 = -(1 / (K:ℝ)) := by simp [ek]
lemma ek_absv (K m : ℕ) : |ek K m| = (1 / (K:ℝ)) ^ m / m.factorial := by
  unfold ek
  rw [abs_div, abs_pow, abs_neg, abs_of_nonneg (by positivity : (0:ℝ) ≤ 1 / K), abs_of_nonneg (by positivity : (0:ℝ) ≤ (m.factorial : ℝ))]

lemma sum_fact (n : ℕ) : ∑ i ∈ range n, 1 / (i.factorial : ℝ) ≤ 3 := by
  have := Real.sum_le_exp_of_nonneg (show (0:ℝ) ≤ 1 by norm_num) n
  simp only [one_pow] at this
  linarith [Real.exp_one_lt_d9]

/-- generic limit theorem -/
lemma gen (b : ℕ → ℕ → ℝ) (hb0 : ∀ k, b k 0 = 1) (hbs : ∀ k, Summable fun i => |b k i|) (W : ℕ → ℝ) (hW : ∀ k, HasSum (b k) (W k))
    (hbd : ∀ k J, ∑ i ∈ range (J+1), |cv (b k) (k+1) i - if i = 0 then 1 else 0| ≤ 6 / ((k:ℝ)+1) ^ 2)
    (L : ℝ) (hL : Tendsto (fun N => ∏ k ∈ range N, (W k * Real.exp (-(1 / ((k+1 : ℕ):ℝ))))) atTop (𝓝 L)) :
    Tendsto (fun J => coeff J (∏ k ∈ range J, Y (k+1) (b k))) atTop (𝓝 L) := by
  have hs : Summable fun k : ℕ => 6 / ((k:ℝ)+1) ^ 2 := by
    have h := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (by norm_num : 1 < 2))
    refine (h.mul_left 6).congr fun k => ?_
    push_cast; ring
  have hcv0 : ∀ k, cv (b k) (k+1) 0 = 1 := by
    intro k; simp [cv, hb0, ek_zero]
  have hE : ∀ K, 0 < K → (Summable fun i => |coeff i (Ek K)|) ∧ HasSum (fun i => coeff i (Ek K)) (Real.exp (-(1 / (K:ℝ)))) :=
    fun K hK => ⟨Y_summable K hK _ (ek_abs K), Y_hasSum K hK _ _ (ek_hasSum K)⟩
  have hprod : ∀ k, (Summable fun i => |coeff i (Y (k+1) (cv (b k) (k+1)))|) ∧
      HasSum (fun i => coeff i (Y (k+1) (cv (b k) (k+1)))) (W k * Real.exp (-(1 / ((k+1 : ℕ):ℝ)))) := by
    intro k
    rw [← Y_cv (k+1) (Nat.succ_pos k)]
    exact hasSum_mul _ _ _ _ (Y_summable _ (Nat.succ_pos k) _ (hbs k)) (hE _ (Nat.succ_pos k)).1
      (Y_hasSum _ (Nat.succ_pos k) _ _ (hW k)) (hE _ (Nat.succ_pos k)).2
  have h := prod_lim (fun k => Y (k+1) (cv (b k) (k+1))) (fun k : ℕ => 6 / ((k:ℝ)+1) ^ 2) _ (fun k J => by
      rw [Y_sub_one]; exact nrm_Y _ (Nat.succ_pos k) _ _ (hbd k) J) hs
    (fun k j hj => Y_low k _ (hcv0 k) j hj) (fun k => (hprod k).1) (fun k => (hprod k).2) L hL
  refine h.congr fun J => ?_
  have e : ∏ k ∈ range J, Y (k+1) (cv (b k) (k+1)) = (∏ k ∈ range J, Y (k+1) (b k)) * PN J := by
    unfold PN
    rw [← prod_mul_distrib]
    exact prod_congr rfl fun k _ => (Y_cv (k+1) (Nat.succ_pos k) (b k)).symm
  rw [e, prefix_eq J J le_rfl]

/-- stability of coefficients -/
lemma stable (b : ℕ → ℕ → ℝ) (hb0 : ∀ k, b k 0 = 1) (j n : ℕ) (h : j ≤ n) :
    coeff j (∏ k ∈ range n, Y (k+1) (b k)) = coeff j (∏ k ∈ range j, Y (k+1) (b k)) := by
  induction n, h using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    rw [prod_range_succ, ← ih]
    have e : (∏ k ∈ range n, Y (k+1) (b k)) * Y (n+1) (b n) = (∏ k ∈ range n, Y (k+1) (b k)) * (Y (n+1) (b n) - 1) + ∏ k ∈ range n, Y (k+1) (b k) := by ring
    rw [e, map_add, coeff_mul]
    rw [sum_eq_zero, zero_add]
    intro x hx
    have := mem_antidiagonal.1 hx
    rw [Y_low n _ (hb0 n) x.2 (by omega), mul_zero]

/-! ### composition with tan -/

lemma hsT : PowerSeries.HasSubst T := PowerSeries.HasSubst.of_constantCoeff_zero' (by
  rw [← coeff_zero_eq_constantCoeff_apply, T_zero])

lemma coeff_T_pow_high (n d : ℕ) (h : n < d) : coeff n (T ^ d) = 0 := by
  have h0 : constantCoeff T = 0 := by rw [← coeff_zero_eq_constantCoeff_apply, T_zero]
  exact X_pow_dvd_iff.1 (pow_dvd_pow_of_dvd (X_dvd_iff.2 h0) d) n h

lemma coeff_comp (F : PowerSeries ℝ) (n : ℕ) : coeff n (F.subst T) = ∑ j ∈ range (n+1), coeff n (T ^ j) * coeff j F := by
  rw [PowerSeries.coeff_subst' hsT, finsum_eq_sum_of_support_subset (s := range (n+1))]
  · exact sum_congr rfl fun j _ => by rw [smul_eq_mul, mul_comm]
  · intro d hd
    rw [Function.mem_support] at hd
    simp only [coe_range, Set.mem_Iio]
    by_contra hc
    exact hd (by rw [coeff_T_pow_high n d (by omega), smul_zero])

lemma coeff_T_pow (n j : ℕ) : ρ ^ n * coeff n (T ^ j) = coeff n (TT ^ j) := by
  unfold TT; rw [← map_pow, coeff_rescale]

lemma comp_scaled (F : PowerSeries ℝ) (n : ℕ) : ρ ^ n * coeff n (F.subst T) = ∑ j ∈ range (n+1), coeff n (TT ^ j) * coeff j F := by
  rw [coeff_comp, mul_sum]
  exact sum_congr rfl fun j _ => by rw [← mul_assoc, coeff_T_pow]

/-- rational to real -/
lemma map_inv' (p : PowerSeries ℚ) (h : constantCoeff p ≠ 0) : PowerSeries.map (algebraMap ℚ ℝ) p⁻¹ = (PowerSeries.map (algebraMap ℚ ℝ) p)⁻¹ := by
  rw [PowerSeries.eq_inv_iff_mul_eq_one, ← map_mul, PowerSeries.inv_mul_cancel _ h, map_one]
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply]
  exact fun h2 => h ((_root_.map_eq_zero _).1 h2)

lemma map_tan : PowerSeries.map (algebraMap ℚ ℝ) (PowerSeries.sin ℚ * (PowerSeries.cos ℚ)⁻¹) = T := by
  rw [map_mul, PowerSeries.map_sin, map_inv', PowerSeries.map_cos]
  · rfl
  · rw [← coeff_zero_eq_constantCoeff_apply]; unfold PowerSeries.cos; rw [coeff_mk]; simp

/-! ### first family: `1 + X^k/k` -/

noncomputable def b2 (k m : ℕ) : ℝ := if k = 0 then (if m = 0 then 1 else 0) else (1 / ((k+1 : ℕ):ℝ)) ^ m

lemma x_lt (k : ℕ) (hk : k ≠ 0) : 1 / ((k+1 : ℕ):ℝ) ≤ 1/2 := by
  have : 2 ≤ k + 1 := by omega
  have : (2:ℝ) ≤ ((k+1 : ℕ):ℝ) := by exact_mod_cast this
  exact one_div_le_one_div_of_le (by norm_num) this

lemma b2_hasSum (k : ℕ) : HasSum (b2 k) (if k = 0 then 1 else (1 - 1 / ((k+1 : ℕ):ℝ))⁻¹) := by
  by_cases hk : k = 0
  · subst hk
    have : ∀ i, i ∉ ({0} : Finset ℕ) → b2 0 i = 0 := by
      intro i hi; unfold b2; rw [if_pos rfl, if_neg (by simpa using hi)]
    have := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℕ) this
    simpa [b2] using this
  · rw [if_neg hk]
    have e : b2 k = fun m => (1 / ((k+1 : ℕ):ℝ)) ^ m := by ext m; unfold b2; rw [if_neg hk]
    rw [e]
    exact hasSum_geometric_of_lt_one (by positivity) (by linarith [x_lt k hk])

lemma b2_abs (k : ℕ) : Summable fun i => |b2 k i| := by
  refine (b2_hasSum k).summable.congr fun i => ?_
  rw [abs_of_nonneg]
  unfold b2; split_ifs <;> positivity

lemma bd2 (k J : ℕ) : ∑ i ∈ range (J+1), |cv (b2 k) (k+1) i - if i = 0 then 1 else 0| ≤ 6 / ((k:ℝ)+1) ^ 2 := by
  by_cases hk : k = 0
  · subst hk
    have e : ∀ i, cv (b2 0) (0+1) i = ek 1 i := by
      intro i
      unfold cv
      rw [sum_range_succ', sum_eq_zero]
      · simp [b2]
      · intro j _; simp [b2]
    simp only [e]
    rw [sum_range_succ']
    simp only [Nat.succ_ne_zero, if_false, if_true, sub_zero, ek_zero, sub_self, abs_zero, add_zero, ek_absv]
    have : ∑ i ∈ range J, (1 / ((1:ℕ):ℝ)) ^ (i+1) / ((i+1).factorial : ℝ) ≤ 3 := by
      have := sum_fact (J+1)
      rw [sum_range_succ'] at this
      have a2 : (0:ℝ) ≤ 1 / ((0).factorial : ℝ) := by positivity
      simp only [Nat.cast_one, div_one, one_pow]
      linarith
    refine this.trans ?_
    norm_num
  · set x : ℝ := 1 / ((k+1 : ℕ):ℝ) with hx
    have hx0 : 0 ≤ x := by positivity
    have hx1 : x ≤ 1/2 := x_lt k hk
    have hb : ∀ m, b2 k m = x ^ m := by intro m; unfold b2; rw [if_neg hk]
    have h0 : cv (b2 k) (k+1) 0 = 1 := by simp [cv, hb, ek_zero]
    have h1 : cv (b2 k) (k+1) 1 = 0 := by
      unfold cv
      rw [sum_range_succ, sum_range_one]
      simp [hb, ek_zero, ek_one, hx]
    have h2 : ∀ m, |cv (b2 k) (k+1) (m+2)| ≤ 3 * x ^ 2 * (1/2) ^ m := by
      intro m
      unfold cv
      refine (abs_sum_le_sum_abs _ _).trans ?_
      have e : ∀ i ∈ range (m+2+1), |b2 k i * ek (k+1) (m+2-i)| = x ^ (m+2) * (1 / ((m+2-i).factorial : ℝ)) := by
        intro i hi
        have := mem_range.1 hi
        rw [abs_mul, hb, ek_absv, ← hx, abs_of_nonneg (pow_nonneg hx0 i), mul_one_div, ← mul_div_assoc, ← pow_add,
          show i + (m+2-i) = m+2 by omega]
      rw [sum_congr rfl e, ← mul_sum]
      have e2 : ∑ i ∈ range (m+2+1), 1 / ((m+2-i).factorial : ℝ) = ∑ i ∈ range (m+2+1), 1 / (i.factorial : ℝ) := by
        rw [← sum_range_reflect (fun i => 1 / (i.factorial : ℝ)) (m+2+1)]
        exact sum_congr rfl fun i _ => by rw [show m+2+1-1-i = m+2-i by omega]
      rw [e2]
      have e3 := sum_fact (m+2+1)
      have e4 : x ^ m ≤ (1/2) ^ m := pow_le_pow_left₀ hx0 hx1 m
      calc x ^ (m+2) * ∑ i ∈ range (m+2+1), 1 / (i.factorial : ℝ) ≤ x ^ (m+2) * 3 := mul_le_mul_of_nonneg_left e3 (by positivity)
        _ = 3 * x ^ 2 * x ^ m := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left e4 (by positivity)
    have hx2 : 6 / ((k:ℝ)+1) ^ 2 = 6 * x ^ 2 := by rw [hx]; push_cast; field_simp
    rw [hx2]
    have hle : ∑ i ∈ range (J+1), |cv (b2 k) (k+1) i - if i = 0 then 1 else 0| ≤
        ∑ i ∈ range (J+2), |cv (b2 k) (k+1) i - if i = 0 then 1 else 0| :=
      sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun _ _ _ => abs_nonneg _
    refine hle.trans ?_
    rw [sum_range_succ', sum_range_succ', h0, h1]
    simp only [Nat.succ_ne_zero, if_false, if_true, sub_zero, sub_self, abs_zero, add_zero]
    refine (sum_le_sum fun m _ => h2 m).trans ?_
    rw [← mul_sum]
    have : ∀ J : ℕ, ∑ m ∈ range J, ((1:ℝ)/2) ^ m = 2 - 2 * (1/2) ^ J := by
      intro J
      induction J with
      | zero => simp
      | succ J ih => rw [sum_range_succ, ih]; ring
    rw [this]
    have : (0:ℝ) ≤ (1/2) ^ J := by positivity
    nlinarith [sq_nonneg x]

lemma V2 (N : ℕ) (hN : 0 < N) : ∏ k ∈ range N, ((if k = 0 then 1 else (1 - 1 / ((k+1 : ℕ):ℝ))⁻¹) * Real.exp (-(1 / ((k+1 : ℕ):ℝ)))) =
    Real.exp (-Real.eulerMascheroniSeq' N) := by
  have hp : ∏ k ∈ range N, (if k = 0 then 1 else (1 - 1 / ((k+1 : ℕ):ℝ))⁻¹) = N := by
    induction N, hN using Nat.le_induction with
    | base => simp
    | succ N hN ih =>
      rw [prod_range_succ, ih, if_neg (by omega)]
      have : (N:ℝ) ≠ 0 := by have : 0 < N := hN; positivity
      push_cast
      field_simp
      rw [add_sub_cancel_right]; field_simp
  have hN0 : (0:ℝ) < N := by exact_mod_cast hN
  rw [prod_mul_distrib, hp, ← Real.exp_sum]
  unfold Real.eulerMascheroniSeq'
  rw [if_neg hN.ne', neg_sub, Real.exp_sub, Real.exp_log hN0, sum_neg_distrib, Real.exp_neg, div_eq_mul_inv]
  congr 3
  unfold harmonic
  push_cast
  exact sum_congr rfl fun k _ => by rw [one_div]

lemma phi2 : Tendsto (fun J => coeff J (∏ k ∈ range J, Y (k+1) (b2 k))) atTop (𝓝 (Real.exp (-Real.eulerMascheroniConstant))) := by
  refine gen b2 (fun k => by by_cases hk : k = 0 <;> simp [b2, hk]) b2_abs _ b2_hasSum bd2 _ ?_
  refine ((Real.tendsto_eulerMascheroniSeq'.neg).rexp).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  exact (V2 N hN).symm

lemma Y_b2 (k : ℕ) (hk : k ≠ 0) : Y (k+1) (b2 k) * (1 - C (1 / ((k+1 : ℕ):ℝ)) * X ^ (k+1)) = 1 := by
  set x : ℝ := 1 / ((k+1 : ℕ):ℝ) with hx
  ext n
  rw [mul_sub, mul_one, map_sub, ← mul_assoc, mul_comm (Y (k+1) (b2 k)) (C x), mul_assoc, coeff_C_mul, coeff_mul_X_pow', coeff_one]
  by_cases h : (k+1) ∣ n
  · obtain ⟨m, rfl⟩ := h
    rw [coeff_Y_mul _ (Nat.succ_pos k)]
    rcases m with _ | m
    · simp [b2, hk]
    · rw [if_pos (by nlinarith), show (k+1) * (m+1) - (k+1) = (k+1) * m by rw [mul_add, mul_one, Nat.add_sub_cancel], coeff_Y_mul _ (Nat.succ_pos k),
        if_neg (by positivity)]
      unfold b2
      rw [if_neg hk, if_neg hk, ← hx, pow_succ]; ring
  · rw [coeff_Y_not _ _ _ h, if_neg (fun h2 : n = 0 => h (h2 ▸ dvd_zero _))]
    split_ifs with hle
    · rw [coeff_Y_not _ _ _ (fun h2 => h ((Nat.dvd_sub_iff_left hle dvd_rfl).1 h2))]; simp
    · simp

end TanProd

open TanProd Finset Filter Topology in
theorem OMA.solution : type_of% @OMA.S_oeis_a335636.main := by
  have hpi := Real.pi_pos
  have hrho := ρ_pos
  have hb0 : ∀ k, b2 k 0 = 1 := fun k => by by_cases hk : k = 0 <;> simp [b2, hk]
  set φ : ℕ → ℝ := fun J => PowerSeries.coeff J (∏ k ∈ range J, Y (k+1) (b2 k)) with hφ
  set f : ℕ → ℝ := fun j => ∑ i ∈ range (j+1), φ i with hf
  set G : PowerSeries ℝ := PowerSeries.mk fun _ => 1 with hG
  have hG1 : G * (1 - PowerSeries.X) = 1 := PowerSeries.mk_one_mul_one_sub_eq_one ℝ
  -- `F_n` for `n ≥ 1`
  have key : ∀ n : ℕ, 0 < n → ((OMA.S_oeis_a335636.a n : ℚ) : ℝ) = (n.factorial : ℝ) * ((ρ ^ n)⁻¹ * ∑ j ∈ range (n+1), PowerSeries.coeff n (TT ^ j) * f j) := by
    intro n hn
    have hI : Finset.Icc 1 n = Finset.Ico 1 (n+1) := by ext x; simp
    have ht : PowerSeries.map (algebraMap ℚ ℝ) OMA.S_oeis_a335636.tanSeries = T := map_tan
    have hX : (PowerSeries.substAlgHom hsT) (PowerSeries.X : PowerSeries ℝ) = T := PowerSeries.substAlgHom_X hsT
    have T0 : PowerSeries.constantCoeff T = 0 := by rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, T_zero]
    have tq0 : PowerSeries.constantCoeff OMA.S_oeis_a335636.tanSeries = 0 := by
      unfold OMA.S_oeis_a335636.tanSeries
      rw [map_mul]
      have : PowerSeries.constantCoeff (PowerSeries.sin ℚ) = 0 := by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]; unfold PowerSeries.sin; rw [PowerSeries.coeff_mk]; simp
      rw [this, zero_mul]
    have fac : ∀ k : ℕ, PowerSeries.map (algebraMap ℚ ℝ) (1 - (((k+1 : ℕ) : ℚ)⁻¹) • OMA.S_oeis_a335636.tanSeries ^ (k+1))⁻¹ =
        (PowerSeries.substAlgHom hsT) ((if k = 0 then G else 1) * Y (k+1) (b2 k)) := by
      intro k
      have c0 : PowerSeries.constantCoeff (1 - (((k+1 : ℕ) : ℚ)⁻¹) • OMA.S_oeis_a335636.tanSeries ^ (k+1)) ≠ 0 := by
        rw [map_sub, PowerSeries.smul_eq_C_mul, map_mul, map_pow, tq0]; simp
      rw [map_inv' _ c0]
      have hm : PowerSeries.map (algebraMap ℚ ℝ) (1 - (((k+1 : ℕ) : ℚ)⁻¹) • OMA.S_oeis_a335636.tanSeries ^ (k+1)) =
          1 - PowerSeries.C (1 / ((k+1 : ℕ):ℝ)) * T ^ (k+1) := by
        rw [map_sub, map_one, PowerSeries.smul_eq_C_mul, map_mul, map_pow, ht, PowerSeries.map_C]
        congr 3; simp
      have c1 : PowerSeries.constantCoeff (1 - PowerSeries.C (1 / ((k+1 : ℕ):ℝ)) * T ^ (k+1)) ≠ 0 := by
        rw [map_sub, map_mul, map_pow, T0]; simp
      rw [hm]
      symm
      rw [PowerSeries.eq_inv_iff_mul_eq_one c1]
      have hC : (PowerSeries.substAlgHom hsT) (PowerSeries.C (1 / ((k+1 : ℕ):ℝ))) = PowerSeries.C (1 / ((k+1 : ℕ):ℝ)) :=
        (PowerSeries.substAlgHom hsT).commutes _
      have hs : 1 - PowerSeries.C (1 / ((k+1 : ℕ):ℝ)) * T ^ (k+1) =
          (PowerSeries.substAlgHom hsT) (1 - PowerSeries.C (1 / ((k+1 : ℕ):ℝ)) * PowerSeries.X ^ (k+1)) := by
        rw [map_sub, map_one, map_mul, map_pow, hX, hC]
      rw [hs, ← map_mul]
      have : (if k = 0 then G else 1) * Y (k+1) (b2 k) * (1 - PowerSeries.C (1 / ((k+1 : ℕ):ℝ)) * PowerSeries.X ^ (k+1)) = 1 := by
        by_cases hk : k = 0
        · subst hk
          have hY : Y (0+1) (b2 0) = 1 := by
            rw [Y_one (0+1)]; congr 1
          rw [hY]
          simpa using hG1
        · rw [if_neg hk, one_mul, Y_b2 k hk]
      rw [this, map_one]
    have h1 : PowerSeries.map (algebraMap ℚ ℝ) (∏ k ∈ Finset.Icc 1 n, (1 - ((k : ℚ)⁻¹) • OMA.S_oeis_a335636.tanSeries ^ k)⁻¹) =
        (G * ∏ k ∈ range n, Y (k+1) (b2 k)).subst T := by
      rw [← PowerSeries.coe_substAlgHom hsT, map_prod, hI, prod_Ico_eq_prod_range, Nat.add_sub_cancel]
      have e : ∀ k ∈ range n, PowerSeries.map (algebraMap ℚ ℝ) (1 - (((1 + k : ℕ) : ℚ)⁻¹) • OMA.S_oeis_a335636.tanSeries ^ (1 + k))⁻¹ =
          (PowerSeries.substAlgHom hsT) ((if k = 0 then G else 1) * Y (k+1) (b2 k)) := by
        intro k _; rw [add_comm 1 k]; exact fac k
      rw [prod_congr rfl e, ← map_prod, prod_mul_distrib, prod_ite_eq' (range n) 0 (fun _ => G), if_pos (mem_range.2 hn)]
    have h2 := comp_scaled (G * ∏ k ∈ range n, Y (k+1) (b2 k)) n
    rw [← h1, PowerSeries.coeff_map] at h2
    have h3 : ∀ j ∈ range (n+1), PowerSeries.coeff j (G * ∏ k ∈ range n, Y (k+1) (b2 k)) = f j := by
      intro j hj
      rw [mul_comm, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      refine sum_congr rfl fun i hi => ?_
      have := mem_range.1 hi
      have := mem_range.1 hj
      rw [hG, PowerSeries.coeff_mk, mul_one]
      exact stable b2 hb0 i n (by omega)
    rw [sum_congr rfl fun j hj => by rw [h3 j hj]] at h2
    rw [← h2]
    unfold OMA.S_oeis_a335636.a
    push_cast
    have : ρ ^ n ≠ 0 := by positivity
    rw [← mul_assoc (ρ ^ n)⁻¹, inv_mul_cancel₀ this, one_mul]
    rfl
  have hfl : Tendsto (fun j => f j / ((j:ℝ) + 1)) atTop (𝓝 (Real.exp (-Real.eulerMascheroniConstant))) := by
    have h := (tendsto_add_atTop_iff_nat 1).2 phi2.cesaro
    refine h.congr fun j => ?_
    rw [inv_mul_eq_div]; push_cast; rfl
  have hlim := final2 f _ hfl
  set L := 2 / Real.pi * (2 / Real.pi) * Real.exp (-Real.eulerMascheroniConstant) with hL
  have hL0 : L ≠ 0 := by positivity
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · have h := ((hlim.div_const L).mul ((tendsto_natCast_div_add_atTop (1:ℝ)).inv₀ one_ne_zero)).congr' (f₂ := fun n : ℕ => (∑ j ∈ range (n+1), PowerSeries.coeff n (TT ^ j) * f j) / n / L) ?_
    · rw [div_self hL0, inv_one, mul_one] at h
      refine h.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      simp only [Pi.div_apply]
      rw [key n hn]
      have hf : (n.factorial : ℝ) ≠ 0 := by positivity
      have hn0 : (n:ℝ) ≠ 0 := by positivity
      have hr : (ρ ^ n)⁻¹ = 4 ^ n / Real.pi ^ n := by unfold ρ; rw [div_pow, inv_div]
      have h4 : (2:ℝ) ^ (2*n+2) = 4 * 4 ^ n := by rw [pow_add, pow_mul]; norm_num; ring
      rw [hr, h4, hL, pow_add Real.pi n 2]
      have := Real.exp_pos (-Real.eulerMascheroniConstant)
      field_simp
      try ring
    · filter_upwards [eventually_gt_atTop 0] with n hn
      have hn0 : (n:ℝ) ≠ 0 := by positivity
      field_simp
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have := Real.exp_pos (-Real.eulerMascheroniConstant)
    have hn0 : (0:ℝ) < n := by exact_mod_cast hn
    positivity
