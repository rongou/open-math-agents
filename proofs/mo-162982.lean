import OMAStatements.S_mo_162982
import Mathlib


namespace OMA.Aux189

open Finset Real Filter Topology

noncomputable def gp (u L : ℝ) (n k : ℕ) : ℝ := u + k * L / 2 ^ n

noncomputable def gX (f : ℝ → ℝ) (u L : ℝ) (n k : ℕ) : ℝ := f (gp u L n (k+1)) - f (gp u L n k)

noncomputable def gQ (f : ℝ → ℝ) (u L : ℝ) (n : ℕ) : ℝ :=
  2 ^ n * ∑ k ∈ range (2 ^ n), (gX f u L n k) ^ 2

lemma gQ_nonneg (f : ℝ → ℝ) (u L : ℝ) (n : ℕ) : 0 ≤ gQ f u L n := by
  unfold gQ; positivity

lemma sum_range_two_mul (F : ℕ → ℝ) (m : ℕ) :
    ∑ k ∈ range (2*m), F k = ∑ k ∈ range m, (F (2*k) + F (2*k+1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2*(m+1) = 2*m+1+1 by ring, sum_range_succ, sum_range_succ, ih, sum_range_succ]
    ring

noncomputable def gD (f : ℝ → ℝ) (u L : ℝ) (n k : ℕ) : ℝ :=
  f (gp u L (n+1) (2*k+1) + L/2^(n+1)) + f (gp u L (n+1) (2*k+1) - L/2^(n+1))
    - 2 * f (gp u L (n+1) (2*k+1))

lemma gQ_succ (f : ℝ → ℝ) (u L : ℝ) (n : ℕ) :
    gQ f u L (n+1) = gQ f u L n + 2^n * ∑ k ∈ range (2^n), (gD f u L n k)^2 := by
  have hpt : ∀ k : ℕ, (gX f u L (n+1) (2*k))^2 + (gX f u L (n+1) (2*k+1))^2
      = ((gX f u L n k)^2 + (gD f u L n k)^2) / 2 := by
    intro k
    have e0 : gp u L (n+1) (2*k) = gp u L n k := by
      unfold gp; push_cast; field_simp; ring
    have e1 : gp u L (n+1) (2*k+1+1) = gp u L n (k+1) := by
      unfold gp; push_cast; field_simp; ring
    have h1 : gp u L (n+1) (2*k+1) + L/2^(n+1) = gp u L n (k+1) := by
      unfold gp; push_cast; field_simp; ring
    have h2 : gp u L (n+1) (2*k+1) - L/2^(n+1) = gp u L n k := by
      unfold gp; push_cast; field_simp; ring
    unfold gX gD
    rw [e0, e1, h1, h2]
    ring
  unfold gQ
  rw [show (2:ℕ)^(n+1) = 2*2^n by ring, sum_range_two_mul, sum_congr rfl (fun k _ => hpt k),
    ← sum_div, sum_add_distrib]
  ring

lemma gD_bound {f : ℝ → ℝ} {α : ℝ} (hα : 1/2 < α) {K : ℝ}
    (hK : ∀ x δ : ℝ, 0 < |δ| → |δ| < 1 →
      |f (x + δ) + f (x - δ) - 2 * f x| ≤ K * |δ| / Real.log (1 / |δ|) ^ α)
    {u L : ℝ} (hL0 : 0 < L) (hL1 : L < 1) (n k : ℕ) :
    (gD f u L n k)^2 ≤ (K * (L/2^(n+1)))^2 /
      ((Real.log 2)^(2*α) * ((n:ℝ)+1)^(2*α)) := by
  set δ : ℝ := L/2^(n+1) with hδ
  have hδ0 : 0 < δ := by positivity
  have h2 : (1:ℝ) ≤ 2^(n+1) := one_le_pow₀ (by norm_num)
  have hδ1 : δ < 1 := by
    rw [hδ, div_lt_one (by positivity)]; linarith
  have habs : |δ| = δ := abs_of_pos hδ0
  have hlogge : ((n:ℝ)+1) * Real.log 2 ≤ Real.log (1/δ) := by
    have : (2:ℝ)^(n+1) ≤ 1/δ := by
      rw [hδ, one_div_div, le_div_iff₀ hL0]; nlinarith
    calc ((n:ℝ)+1) * Real.log 2 = Real.log ((2:ℝ)^(n+1)) := by
          rw [Real.log_pow]; push_cast; ring
      _ ≤ Real.log (1/δ) := Real.log_le_log (by positivity) this
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hn0 : 0 < ((n:ℝ)+1) * Real.log 2 := by positivity
  have hlogpos : 0 < Real.log (1/δ) := lt_of_lt_of_le hn0 hlogge
  have hb := hK (gp u L (n+1) (2*k+1)) δ (by rw [habs]; exact hδ0) (by rw [habs]; exact hδ1)
  rw [habs] at hb
  have hlam : 0 < Real.log (1/δ) ^ α := Real.rpow_pos_of_pos hlogpos α
  have hD : |gD f u L n k| ≤ K * δ / Real.log (1/δ) ^ α := hb
  have hsq : (gD f u L n k)^2 ≤ (K * δ / Real.log (1/δ) ^ α)^2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hD 2
  have hlam2 : (Real.log 2)^(2*α) * ((n:ℝ)+1)^(2*α) ≤ (Real.log (1/δ) ^ α)^2 := by
    rw [← Real.rpow_mul_natCast hlogpos.le, ← Real.mul_rpow hl2.le (by positivity)]
    push_cast
    rw [mul_comm α 2]
    exact Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
  calc (gD f u L n k)^2 ≤ (K * δ / Real.log (1/δ) ^ α)^2 := hsq
    _ = (K*δ)^2 / (Real.log (1/δ) ^ α)^2 := by rw [div_pow]
    _ ≤ (K*δ)^2 / ((Real.log 2)^(2*α) * ((n:ℝ)+1)^(2*α)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hlam2

noncomputable def gt (K L α : ℝ) (n : ℕ) : ℝ :=
  K^2 * L^2 / ((Real.log 2)^(2*α) * ((n:ℝ)+1)^(2*α))

lemma gt_nonneg (K L α : ℝ) (n : ℕ) : 0 ≤ gt K L α n := by
  unfold gt
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  positivity

lemma gt_summable (K L : ℝ) {α : ℝ} (hα : 1/2 < α) : Summable (gt K L α) := by
  have hs : Summable (fun n : ℕ => (((n+1 : ℕ) : ℝ) ^ (2*α))⁻¹) :=
    (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow_inv.mpr (by linarith))
  have := hs.mul_left (K^2 * L^2 / (Real.log 2)^(2*α))
  refine this.congr (fun n => ?_)
  unfold gt; push_cast
  rw [div_mul_eq_div_div, div_eq_mul_inv _ (((n:ℝ)+1) ^ (2*α))]

lemma gQ_step {f : ℝ → ℝ} {α : ℝ} (hα : 1/2 < α) {K : ℝ}
    (hK : ∀ x δ : ℝ, 0 < |δ| → |δ| < 1 →
      |f (x + δ) + f (x - δ) - 2 * f x| ≤ K * |δ| / Real.log (1 / |δ|) ^ α)
    {u L : ℝ} (hL0 : 0 < L) (hL1 : L < 1) (n : ℕ) :
    gQ f u L (n+1) ≤ gQ f u L n + gt K L α n := by
  rw [gQ_succ]
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsum : ∑ k ∈ range (2^n), (gD f u L n k)^2 ≤ (2:ℝ)^n * ((K * (L/2^(n+1)))^2 /
      ((Real.log 2)^(2*α) * ((n:ℝ)+1)^(2*α))) := by
    calc ∑ k ∈ range (2^n), (gD f u L n k)^2
        ≤ ∑ k ∈ range (2^n), (K * (L/2^(n+1)))^2 /
            ((Real.log 2)^(2*α) * ((n:ℝ)+1)^(2*α)) :=
          sum_le_sum (fun k _ => gD_bound hα hK hL0 hL1 n k)
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
  have : (2:ℝ)^n * ((2:ℝ)^n * ((K * (L/2^(n+1)))^2 /
      ((Real.log 2)^(2*α) * ((n:ℝ)+1)^(2*α)))) ≤ gt K L α n := by
    unfold gt
    rw [show (2:ℝ)^n * ((2:ℝ)^n * ((K * (L/2^(n+1)))^2 /
      ((Real.log 2)^(2*α) * ((n:ℝ)+1)^(2*α)))) = (K^2 * L^2 / ((Real.log 2)^(2*α) * ((n:ℝ)+1)^(2*α))) / 4 by
        field_simp; ring]
    have : 0 ≤ K^2 * L^2 / ((Real.log 2)^(2*α) * ((n:ℝ)+1)^(2*α)) := by positivity
    linarith
  have h2n : (0:ℝ) ≤ 2^n := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hsum h2n]

lemma gQ_bound {f : ℝ → ℝ} {α : ℝ} (hα : 1/2 < α) {K : ℝ}
    (hK : ∀ x δ : ℝ, 0 < |δ| → |δ| < 1 →
      |f (x + δ) + f (x - δ) - 2 * f x| ≤ K * |δ| / Real.log (1 / |δ|) ^ α)
    {u L : ℝ} (hL0 : 0 < L) (hL1 : L < 1) (n : ℕ) :
    gQ f u L n ≤ gQ f u L 0 + ∑' j, gt K L α j := by
  have h : ∀ n, gQ f u L n ≤ gQ f u L 0 + ∑ j ∈ range n, gt K L α j := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ]
      linarith [gQ_step hα hK hL0 hL1 (u := u) n]
  have := (gt_summable K L hα).sum_le_tsum (range n) (fun i _ => gt_nonneg K L α i)
  linarith [h n]


noncomputable def gi (u L : ℝ) (n : ℕ) (p : ℝ) : ℕ := ⌊(p - u) * 2^n / L⌋₊

lemma gi_le {u L : ℝ} (hL0 : 0 < L) (n : ℕ) {p : ℝ} (hp : p ≤ u + L) : gi u L n p ≤ 2^n := by
  unfold gi
  apply Nat.floor_le_of_le
  rw [div_le_iff₀ hL0]; push_cast
  have : (0:ℝ) ≤ 2^n := by positivity
  nlinarith

lemma gp_gi_le {u L : ℝ} (hL0 : 0 < L) (n : ℕ) {p : ℝ} (hp : u ≤ p) :
    gp u L n (gi u L n p) ≤ p := by
  unfold gp gi
  have h := Nat.floor_le (a := (p - u) * 2^n / L) (by positivity)
  have h2 : (0:ℝ) < 2^n := by positivity
  have : (⌊(p - u) * 2^n / L⌋₊ : ℝ) * L / 2^n ≤ ((p - u) * 2^n / L) * L / 2^n := by
    gcongr
  rw [show ((p - u) * 2^n / L) * L / 2^n = p - u by field_simp] at this
  linarith

lemma lt_gp_gi {u L : ℝ} (hL0 : 0 < L) (n : ℕ) (p : ℝ) :
    p < gp u L n (gi u L n p) + L / 2^n := by
  unfold gp gi
  have h := Nat.lt_floor_add_one ((p - u) * 2^n / L)
  have h2 : (0:ℝ) < 2^n := by positivity
  have : ((p - u) * 2^n / L) * L / 2^n < ((⌊(p - u) * 2^n / L⌋₊ : ℝ) + 1) * L / 2^n := by
    gcongr
  rw [show ((p - u) * 2^n / L) * L / 2^n = p - u by field_simp] at this
  rw [add_mul, add_div, one_mul] at this
  linarith

lemma gi_mono {u L : ℝ} (hL0 : 0 < L) (n : ℕ) {p q : ℝ} (hpq : p ≤ q) :
    gi u L n p ≤ gi u L n q := by
  unfold gi
  apply Nat.floor_le_floor
  gcongr

lemma tele (f : ℝ → ℝ) (u L : ℝ) (n i j : ℕ) (h : i ≤ j) :
    |f (gp u L n j) - f (gp u L n i)| ≤ ∑ k ∈ Ico i j, |gX f u L n k| := by
  induction j, h using Nat.le_induction with
  | base => simp
  | succ j hij ih =>
    rw [sum_Ico_succ_top hij]
    have : f (gp u L n (j+1)) - f (gp u L n i)
        = (f (gp u L n j) - f (gp u L n i)) + gX f u L n j := by unfold gX; ring
    rw [this]
    exact (abs_add_le _ _).trans (by linarith)

lemma gp_sub_gp (u L : ℝ) (n i j : ℕ) :
    gp u L n j - gp u L n i = ((j:ℝ) - i) * L / 2^n := by
  unfold gp; ring

lemma n_bound (f : ℝ → ℝ) {u L : ℝ} (hL0 : 0 < L) (n N : ℕ) (a b : ℕ → ℝ)
    (hab : ∀ i ∈ range N, a i ∈ Set.Icc u (u+L) ∧ b i ∈ Set.Icc u (u+L))
    (hdisj : (range N : Set ℕ).PairwiseDisjoint (fun i => Set.uIoc (a i) (b i))) :
    (∑ i ∈ range N, |f (gp u L n (gi u L n (max (a i) (b i))))
        - f (gp u L n (gi u L n (min (a i) (b i))))|)^2
      ≤ (∑ i ∈ range N, dist (a i) (b i) + N * (L/2^n)) * (gQ f u L n / L) := by
  classical
  set J : ℕ → Finset ℕ := fun i => Ico (gi u L n (min (a i) (b i))) (gi u L n (max (a i) (b i)))
    with hJ
  have hdJ : (range N : Set ℕ).PairwiseDisjoint J := by
    intro i hi j hj hne
    have hd := hdisj hi hj hne
    simp only [Function.onFun, Set.uIoc] at hd
    rw [Set.Ioc_disjoint_Ioc] at hd
    simp only [Function.onFun, hJ]
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_Ico] at hk1 hk2
    rcases le_total (max (a i) (b i)) (max (a j) (b j)) with h | h
    · rw [min_eq_left h] at hd
      rcases le_total (min (a i) (b i)) (min (a j) (b j)) with h' | h'
      · rw [max_eq_right h'] at hd
        have := gi_mono hL0 n (u := u) hd
        omega
      · rw [max_eq_left h'] at hd
        have := gi_mono hL0 n (u := u) hd
        have := gi_mono hL0 n (u := u) (min_le_max (a := a i) (b := b i))
        omega
    · rw [min_eq_right h] at hd
      rcases le_total (min (a i) (b i)) (min (a j) (b j)) with h' | h'
      · rw [max_eq_right h'] at hd
        have := gi_mono hL0 n (u := u) hd
        have := gi_mono hL0 n (u := u) (min_le_max (a := a j) (b := b j))
        omega
      · rw [max_eq_left h'] at hd
        have := gi_mono hL0 n (u := u) hd
        omega
  set T := (range N).biUnion J with hT
  have h1 : ∑ i ∈ range N, |f (gp u L n (gi u L n (max (a i) (b i))))
        - f (gp u L n (gi u L n (min (a i) (b i))))| ≤ ∑ k ∈ T, |gX f u L n k| := by
    rw [hT, sum_biUnion hdJ]
    exact sum_le_sum (fun i _ => tele f u L n _ _ (gi_mono hL0 n min_le_max))
  have hTsub : T ⊆ range (2^n) := by
    intro k hk
    rw [hT, mem_biUnion] at hk
    obtain ⟨i, hi, hk⟩ := hk
    simp only [hJ, Finset.mem_Ico] at hk
    have := gi_le hL0 n (u := u) (p := max (a i) (b i))
      (max_le (hab i hi).1.2 (hab i hi).2.2)
    rw [mem_range]; omega
  have hcs := sq_sum_le_card_mul_sum_sq (s := T) (f := fun k => |gX f u L n k|)
  have hS : ∑ k ∈ T, |gX f u L n k|^2 ≤ gQ f u L n / 2^n := by
    simp only [sq_abs]
    unfold gQ
    rw [mul_div_cancel_left₀ _ (by positivity)]
    exact sum_le_sum_of_subset_of_nonneg hTsub (fun _ _ _ => sq_nonneg _)
  have hcard : (T.card : ℝ) * (L / 2^n) ≤ ∑ i ∈ range N, dist (a i) (b i) + N * (L/2^n) := by
    rw [hT, card_biUnion hdJ]
    push_cast
    rw [sum_mul]
    have : (N:ℝ) * (L/2^n) = ∑ i ∈ range N, L/2^n := by simp
    rw [this, ← sum_add_distrib]
    apply sum_le_sum
    intro i hi
    simp only [hJ, Nat.card_Ico]
    have hm := gi_mono hL0 n (u := u) (min_le_max (a := a i) (b := b i))
    rw [Nat.cast_sub hm, mul_div_assoc', ← gp_sub_gp u L n]
    have e1 := gp_gi_le hL0 n (u := u) (p := max (a i) (b i)) (le_max_of_le_left (hab i hi).1.1)
    have e2 := lt_gp_gi hL0 n (u := u) (min (a i) (b i))
    rw [Real.dist_eq, ← max_sub_min_eq_abs']
    linarith
  have hnn : 0 ≤ ∑ i ∈ range N, |f (gp u L n (gi u L n (max (a i) (b i))))
        - f (gp u L n (gi u L n (min (a i) (b i))))| := sum_nonneg (fun _ _ => abs_nonneg _)
  have hQ := gQ_nonneg f u L n
  calc _ ≤ (∑ k ∈ T, |gX f u L n k|)^2 := pow_le_pow_left₀ hnn h1 2
    _ ≤ (T.card : ℝ) * ∑ k ∈ T, |gX f u L n k|^2 := hcs
    _ ≤ (T.card : ℝ) * (gQ f u L n / 2^n) := by gcongr
    _ = ((T.card : ℝ) * (L / 2^n)) * (gQ f u L n / L) := by field_simp
    _ ≤ _ := by gcongr


lemma tendsto_L_div_pow (L : ℝ) : Tendsto (fun n : ℕ => L / 2^n) atTop (𝓝 0) := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).const_mul L
  rw [mul_zero] at h
  exact h.congr (fun n => by rw [one_div_pow, mul_one_div])

lemma gp_gi_tendsto {u L : ℝ} (hL0 : 0 < L) {p : ℝ} (hp : u ≤ p) :
    Tendsto (fun n => gp u L n (gi u L n p)) atTop (𝓝 p) := by
  have hlow : Tendsto (fun n : ℕ => p - L / 2^n) atTop (𝓝 p) := by
    have := (tendsto_L_div_pow L).const_sub p
    rwa [sub_zero] at this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds (fun n => ?_)
    (fun n => gp_gi_le hL0 n hp)
  have := lt_gp_gi hL0 n (u := u) p
  simp only
  linarith

theorem zyg_ac {f : ℝ → ℝ} (hf : Continuous f) {α : ℝ} (hα : 1/2 < α) {K : ℝ}
    (hK : ∀ x δ : ℝ, 0 < |δ| → |δ| < 1 →
      |f (x + δ) + f (x - δ) - 2 * f x| ≤ K * |δ| / Real.log (1 / |δ|) ^ α)
    {u L : ℝ} (hL0 : 0 < L) (hL1 : L < 1) : AbsolutelyContinuousOnInterval f u (u + L) := by
  rw [absolutelyContinuousOnInterval_iff]
  intro ε hε
  set B := gQ f u L 0 + ∑' j, gt K L α j with hBdef
  have hB : ∀ n, gQ f u L n ≤ B := gQ_bound hα hK hL0 hL1
  have hB0 : 0 ≤ B := (gQ_nonneg f u L 0).trans (hB 0)
  refine ⟨ε^2 * L / (B+1), by positivity, ?_⟩
  rintro ⟨N, I⟩ hE hlen
  obtain ⟨hE1, hE2⟩ := hE
  simp only at hlen hE1 hE2 ⊢
  rw [Set.uIcc_of_le (by linarith)] at hE1
  have hs_eq : ∑ i ∈ range N, dist (f (I i).1) (f (I i).2)
      = ∑ i ∈ range N, |f (max (I i).1 (I i).2) - f (min (I i).1 (I i).2)| := by
    refine sum_congr rfl (fun i _ => ?_)
    rw [Real.dist_eq]
    rcases le_total (I i).1 (I i).2 with h | h
    · rw [max_eq_right h, min_eq_left h, abs_sub_comm]
    · rw [max_eq_left h, min_eq_right h]
  rw [hs_eq]
  have htend : Tendsto (fun n => ∑ i ∈ range N,
      |f (gp u L n (gi u L n (max (I i).1 (I i).2))) - f (gp u L n (gi u L n (min (I i).1 (I i).2)))|)
      atTop (𝓝 (∑ i ∈ range N, |f (max (I i).1 (I i).2) - f (min (I i).1 (I i).2)|)) := by
    refine tendsto_finsetSum _ (fun i hi => ?_)
    have h1 := gp_gi_tendsto hL0 (u := u) (p := max (I i).1 (I i).2)
      (le_max_of_le_left (hE1 i hi).1.1)
    have h2 := gp_gi_tendsto hL0 (u := u) (p := min (I i).1 (I i).2)
      (le_min (hE1 i hi).1.1 (hE1 i hi).2.1)
    exact (continuous_abs.tendsto _).comp
      (((hf.tendsto _).comp h1).sub ((hf.tendsto _).comp h2))
  have hbound : ∀ n : ℕ, (∑ i ∈ range N,
      |f (gp u L n (gi u L n (max (I i).1 (I i).2))) - f (gp u L n (gi u L n (min (I i).1 (I i).2)))|)^2
      ≤ (∑ i ∈ range N, dist (I i).1 (I i).2 + N * (L/2^n)) * (B / L) := by
    intro n
    refine (n_bound f hL0 n N (fun i => (I i).1) (fun i => (I i).2) hE1 hE2).trans ?_
    have : 0 ≤ ∑ i ∈ range N, dist (I i).1 (I i).2 + N * (L/2^n) := by positivity
    gcongr
    exact hB n
  have hR : Tendsto (fun n : ℕ => (∑ i ∈ range N, dist (I i).1 (I i).2 + N * (L/2^n)) * (B / L))
      atTop (𝓝 ((∑ i ∈ range N, dist (I i).1 (I i).2 + N * 0) * (B / L))) :=
    ((tendsto_const_nhds.add ((tendsto_L_div_pow L).const_mul _)).mul_const _)
  have hsq := le_of_tendsto_of_tendsto' (htend.pow 2) hR hbound
  rw [mul_zero, add_zero] at hsq
  have hlen0 : 0 ≤ ∑ i ∈ range N, dist (I i).1 (I i).2 := sum_nonneg (fun _ _ => dist_nonneg)
  have hl2 : (∑ i ∈ range N, dist (I i).1 (I i).2) * (B + 1) < ε^2 * L :=
    (lt_div_iff₀ (by positivity)).mp hlen
  have hlt : (∑ i ∈ range N, dist (I i).1 (I i).2) * (B / L) < ε^2 := by
    rw [mul_div_assoc', div_lt_iff₀ hL0]
    nlinarith
  exact lt_of_pow_lt_pow_left₀ 2 hε.le (hsq.trans_lt hlt)

end OMA.Aux189


namespace OMA.Aux189C

open Set

/-- secant error bound by the maximum principle -/
lemma secant_err {f : ℝ → ℝ} (hf : Continuous f) {M L : ℝ}
    (hZ : ∀ y δ : ℝ, 0 < δ → δ ≤ L → |f (y + δ) + f (y - δ) - 2 * f y| ≤ M * δ)
    {p q : ℝ} (hpq : p < q) (hqL : q - p ≤ L) :
    ∀ y ∈ Icc p q, |f y - (f p + (f q - f p) / (q - p) * (y - p))| ≤ M * (q - p) / 2 := by
  set s := (f q - f p) / (q - p) with hs
  set e : ℝ → ℝ := fun y => f y - (f p + s * (y - p)) with he
  have hec : Continuous e := by
    simp only [he]; fun_prop
  have hep : e p = 0 := by simp [he]
  have heq : e q = 0 := by
    simp only [he, hs]
    have : q - p ≠ 0 := by linarith
    field_simp; ring
  have hD : ∀ y δ : ℝ, 0 < δ → δ ≤ L → |e (y + δ) + e (y - δ) - 2 * e y| ≤ M * δ := by
    intro y δ h1 h2
    have := hZ y δ h1 h2
    have hh : e (y + δ) + e (y - δ) - 2 * e y = f (y + δ) + f (y - δ) - 2 * f y := by
      simp only [he]; ring
    rw [hh]; exact this
  obtain ⟨y0, hy0, hmax⟩ := (isCompact_Icc (a := p) (b := q)).exists_isMaxOn
    (nonempty_Icc.2 hpq.le) (hec.abs.continuousOn)
  have hmax' : ∀ y ∈ Icc p q, |e y| ≤ |e y0| := fun y hy => hmax hy
  have key : |e y0| ≤ M * (q - p) / 2 := by
    rcases le_total (y0 - p) (q - y0) with h | h
    · set d := y0 - p with hd
      rcases eq_or_lt_of_le (show 0 ≤ d by linarith [hy0.1]) with h0 | h0
      · have : y0 = p := by linarith
        rw [this, hep]; simp
        have : 0 ≤ M := by
          have := hZ p ((q - p) / 2) (by linarith) (by linarith)
          nlinarith [abs_nonneg (f (p + (q - p) / 2) + f (p - (q - p) / 2) - 2 * f p)]
        nlinarith
      · have h1 := hD y0 d h0 (by linarith)
        have h2 : y0 - d = p := by linarith
        rw [h2, hep] at h1
        have h3 := hmax' (y0 + d) ⟨by linarith, by linarith⟩
        have h4 : |2 * e y0| ≤ |e (y0 + d)| + M * d := by
          have : 2 * e y0 = e (y0 + d) + 0 - (e (y0 + d) + 0 - 2 * e y0) := by ring
          rw [this]
          calc |e (y0 + d) + 0 - (e (y0 + d) + 0 - 2 * e y0)|
              ≤ |e (y0 + d) + 0| + |e (y0 + d) + 0 - 2 * e y0| := abs_sub _ _
            _ ≤ |e (y0 + d)| + M * d := by simp only [add_zero] at h1 ⊢; linarith
        rw [abs_mul] at h4
        have : M * d ≤ M * (q - p) / 2 := by
          have hM : 0 ≤ M := by
            have := abs_nonneg (e (y0 + d) + 0 - 2 * e y0)
            nlinarith
          nlinarith
        norm_num at h4
        linarith
    · set d := q - y0 with hd
      rcases eq_or_lt_of_le (show 0 ≤ d by linarith [hy0.2]) with h0 | h0
      · have : y0 = q := by linarith
        rw [this, heq]; simp
        have : 0 ≤ M := by
          have := hZ p ((q - p) / 2) (by linarith) (by linarith)
          nlinarith [abs_nonneg (f (p + (q - p) / 2) + f (p - (q - p) / 2) - 2 * f p)]
        nlinarith
      · have h1 := hD y0 d h0 (by linarith)
        have h2 : y0 + d = q := by linarith
        rw [h2, heq] at h1
        have h3 := hmax' (y0 - d) ⟨by linarith, by linarith⟩
        have h4 : |2 * e y0| ≤ |e (y0 - d)| + M * d := by
          have : 2 * e y0 = 0 + e (y0 - d) - (0 + e (y0 - d) - 2 * e y0) := by ring
          rw [this]
          calc |0 + e (y0 - d) - (0 + e (y0 - d) - 2 * e y0)|
              ≤ |0 + e (y0 - d)| + |0 + e (y0 - d) - 2 * e y0| := abs_sub _ _
            _ ≤ |e (y0 - d)| + M * d := by simp only [zero_add] at h1 ⊢; linarith
        rw [abs_mul] at h4
        have : M * d ≤ M * (q - p) / 2 := by
          have hM : 0 ≤ M := by
            have := abs_nonneg (0 + e (y0 - d) - 2 * e y0)
            nlinarith
          nlinarith
        norm_num at h4
        linarith
  intro y hy
  exact (hmax' y hy).trans key

lemma avg_err {f : ℝ → ℝ} (hf : Continuous f) {M L : ℝ}
    (hZ : ∀ y δ : ℝ, 0 < δ → δ ≤ L → |f (y + δ) + f (y - δ) - 2 * f y| ≤ M * δ)
    {p q : ℝ} (hpq : p < q) (hqL : q - p ≤ L) :
    |(∫ y in p..q, f y) - (q - p) * (f p + f q) / 2| ≤ M * (q - p) ^ 2 / 2 := by
  set s := (f q - f p) / (q - p) with hs
  have hE := secant_err hf hZ hpq hqL
  have hlin : (∫ y in p..q, (f p + s * (y - p))) = (q - p) * (f p + f q) / 2 := by
    rw [intervalIntegral.integral_add (by simp) (by apply Continuous.intervalIntegrable; fun_prop)]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_right
      (fun y => y)]
    simp only [integral_id, intervalIntegral.integral_const, smul_eq_mul, sub_self]
    simp only [hs]
    have : q - p ≠ 0 := by linarith
    field_simp; ring
  have hsplit : (∫ y in p..q, f y) =
      (∫ y in p..q, (f y - (f p + s * (y - p)))) + ∫ y in p..q, (f p + s * (y - p)) := by
    rw [← intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop)]
    congr 1; funext y; ring
  rw [hsplit, hlin, add_sub_cancel_right]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := p) (b := q)
    (C := M * (q - p) / 2) (f := fun y => f y - (f p + s * (y - p))) (by
      intro y hy
      rw [uIoc_of_le hpq.le] at hy
      exact hE y ⟨hy.1.le, hy.2⟩)
  rw [Real.norm_eq_abs, abs_of_pos (by linarith : (0:ℝ) < q - p)] at this
  calc _ ≤ M * (q - p) / 2 * (q - p) := this
    _ = M * (q - p) ^ 2 / 2 := by ring

lemma doubling {f : ℝ → ℝ} {M L : ℝ}
    (hZ : ∀ y δ : ℝ, 0 < δ → δ ≤ L → |f (y + δ) + f (y - δ) - 2 * f y| ≤ M * δ)
    (p : ℝ) {t : ℝ} (ht : 0 < t) (htL : t ≤ L) :
    |(f (p + t) - f p) / t - (f (p + 2 * t) - f p) / (2 * t)| ≤ M / 2 := by
  have h := hZ (p + t) t ht htL
  have e1 : p + t + t = p + 2 * t := by ring
  have e2 : p + t - t = p := by ring
  rw [e1, e2] at h
  have : (f (p + t) - f p) / t - (f (p + 2 * t) - f p) / (2 * t)
      = -(f (p + 2 * t) + f p - 2 * f (p + t)) / (2 * t) := by
    field_simp; ring
  rw [this, abs_div, abs_neg, abs_of_pos (by linarith : (0:ℝ) < 2 * t), div_le_iff₀ (by linarith)]
  nlinarith

lemma iter_doubling {f : ℝ → ℝ} {M L : ℝ}
    (hZ : ∀ y δ : ℝ, 0 < δ → δ ≤ L → |f (y + δ) + f (y - δ) - 2 * f y| ≤ M * δ)
    (p : ℝ) {t : ℝ} (ht : 0 < t) : ∀ j : ℕ, (2:ℝ) ^ j * t ≤ L →
    |(f (p + t) - f p) / t - (f (p + 2 ^ j * t) - f p) / (2 ^ j * t)| ≤ j * M / 2 := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    have hpos : (0:ℝ) < 2 ^ j * t := by positivity
    have hj' : (2:ℝ) ^ j * t ≤ L := by
      have : (2:ℝ) ^ (j + 1) * t = 2 * (2 ^ j * t) := by ring
      linarith
    have h1 := ih hj'
    have h2 := doubling hZ p hpos hj'
    have e : (2:ℝ) ^ (j + 1) * t = 2 * (2 ^ j * t) := by ring
    rw [e]
    calc _ ≤ |(f (p + t) - f p) / t - (f (p + 2 ^ j * t) - f p) / (2 ^ j * t)|
          + |(f (p + 2 ^ j * t) - f p) / (2 ^ j * t)
              - (f (p + 2 * (2 ^ j * t)) - f p) / (2 * (2 ^ j * t))| := abs_sub_le _ _ _
      _ ≤ j * M / 2 + M / 2 := add_le_add h1 h2
      _ = ((j + 1 : ℕ) : ℝ) * M / 2 := by push_cast; ring

lemma nat_sq_le (j : ℕ) : (j : ℝ) ^ 2 ≤ 4 * 2 ^ j := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    have h := Nat.lt_two_pow_self (n := j)
    have h' : (j : ℝ) + 1 ≤ 2 ^ j := by exact_mod_cast h
    push_cast
    have e2 : (2:ℝ) ^ (j + 1) = 2 * 2 ^ j := by ring
    rw [e2]
    nlinarith

lemma left_anchor {f : ℝ → ℝ} (hf : Continuous f) {M L : ℝ}
    (hZ : ∀ y δ : ℝ, 0 < δ → δ ≤ L → |f (y + δ) + f (y - δ) - 2 * f y| ≤ M * δ)
    (hM : 0 ≤ M) (hL : 0 < L) (a : ℝ) {h : ℝ} (hh : 0 < h) (hhL : h ≤ L) :
    |(f (a + h) - f a) / h - (f (a + L) - f a) / L| ≤ M * (1 + Real.sqrt (L / h)) := by
  obtain ⟨j, hj1, hj2⟩ := exists_nat_pow_near (show (1:ℝ) ≤ L / h by
    rw [le_div_iff₀ hh]; linarith) (show (1:ℝ) < 2 by norm_num)
  set r := (2:ℝ) ^ j * h with hr
  have hrL : r ≤ L := by rw [hr]; rwa [le_div_iff₀ hh] at hj1
  have hrL2 : L < 2 * r := by
    rw [hr]; rw [div_lt_iff₀ hh, pow_succ] at hj2; linarith
  have hr0 : 0 < r := by positivity
  have h1 := iter_doubling hZ a hh j hrL
  have hE := secant_err hf hZ (p := a) (q := a + L) (by linarith) (by linarith) (a + r)
    ⟨by linarith, by linarith⟩
  have hLa : a + L - a = L := by ring
  rw [hLa] at hE
  have h2 : |(f (a + r) - f a) / r - (f (a + L) - f a) / L| ≤ M := by
    have e : (f (a + r) - f a) / r - (f (a + L) - f a) / L
        = (f (a + r) - (f a + (f (a + L) - f a) / L * (a + r - a))) / r := by
      field_simp; ring
    rw [e, abs_div, abs_of_pos hr0, div_le_iff₀ hr0]
    nlinarith
  have hjs : (j : ℝ) ≤ 2 * Real.sqrt (L / h) := by
    have hsq := nat_sq_le j
    have : (j : ℝ) ^ 2 ≤ (2 * Real.sqrt (L / h)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; linarith
    exact abs_le_of_sq_le_sq' this (by positivity) |>.2 |> fun h => by
      simpa using (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).1 this
  calc _ ≤ |(f (a + h) - f a) / h - (f (a + r) - f a) / r|
        + |(f (a + r) - f a) / r - (f (a + L) - f a) / L| := abs_sub_le _ _ _
    _ ≤ j * M / 2 + M := add_le_add h1 h2
    _ ≤ M * (1 + Real.sqrt (L / h)) := by nlinarith

lemma algebra_T (fa fx fc I1 I2 a x c : ℝ) (hx : a < x) (hxc : x < c) :
    ((x - a) * fx - I1) / (x - a) ^ 2 - (I2 - (c - x) * fx) / (c - x) ^ 2
      = (((fx - fa) / (x - a) - (fc - fa) / (c - a))
          + ((fx - fc) / (c - x) - (fa - fc) / (c - a))) / 2
        - (I1 - (x - a) * (fa + fx) / 2) / (x - a) ^ 2
        - (I2 - (c - x) * (fx + fc) / 2) / (c - x) ^ 2 := by
  have h1 : x - a ≠ 0 := by linarith
  have h2 : c - x ≠ 0 := by linarith
  have h3 : c - a ≠ 0 := by linarith
  field_simp
  ring

lemma div_sq_bound {e M h : ℝ} (hh : 0 < h) (he : |e| ≤ M * h ^ 2 / 2) : |e / h ^ 2| ≤ M / 2 := by
  rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < h ^ 2), div_le_iff₀ (by positivity)]
  linarith

lemma pointwise {f : ℝ → ℝ} (hf : Continuous f) {M a c : ℝ}
    (hZ : ∀ y δ : ℝ, 0 < δ → δ ≤ c - a → |f (y + δ) + f (y - δ) - 2 * f y| ≤ M * δ)
    (hM : 0 ≤ M) {x : ℝ} (hx : a < x) (hxc : x < c) :
    |((x - a) * f x - ∫ y in a..x, f y) / (x - a) ^ 2 -
        ((∫ y in x..c, f y) - (c - x) * f x) / (c - x) ^ 2|
      ≤ M * (2 + Real.sqrt ((c - a) / (x - a)) + Real.sqrt ((c - a) / (c - x))) := by
  have hL : 0 < c - a := by linarith
  have A1 := avg_err hf hZ (p := a) (q := x) hx (by linarith)
  have A2 := avg_err hf hZ (p := x) (q := c) hxc (by linarith)
  have S1 := left_anchor hf hZ hM hL a (h := x - a) (by linarith) (by linarith)
  have e1 : a + (x - a) = x := by ring
  have e2 : a + (c - a) = c := by ring
  rw [e1, e2] at S1
  set g : ℝ → ℝ := fun y => f (-y) with hg
  have hgc : Continuous g := by simp only [hg]; fun_prop
  have hZg : ∀ y δ : ℝ, 0 < δ → δ ≤ c - a → |g (y + δ) + g (y - δ) - 2 * g y| ≤ M * δ := by
    intro y δ h1 h2
    have := hZ (-y) δ h1 h2
    simp only [hg]
    have q1 : -(y + δ) = -y - δ := by ring
    have q2 : -(y - δ) = -y + δ := by ring
    rw [q1, q2]
    rw [show f (-y - δ) + f (-y + δ) - 2 * f (-y) = f (-y + δ) + f (-y - δ) - 2 * f (-y) by ring]
    exact this
  have S2 := left_anchor hgc hZg hM hL (-c) (h := c - x) (by linarith) (by linarith)
  simp only [hg] at S2
  have e3 : -(-c + (c - x)) = x := by ring
  have e4 : -(-c + (c - a)) = a := by ring
  have e5 : -(-c) = c := by ring
  rw [e3, e4, e5] at S2
  rw [algebra_T (f a) (f x) (f c) _ _ a x c hx hxc]
  have B1 := div_sq_bound (by linarith : (0:ℝ) < x - a) A1
  have B2 := div_sq_bound (by linarith : (0:ℝ) < c - x) A2
  set u := (f x - f a) / (x - a) - (f c - f a) / (c - a)
  set v := (f x - f c) / (c - x) - (f a - f c) / (c - a)
  set w1 := ((∫ y in a..x, f y) - (x - a) * (f a + f x) / 2) / (x - a) ^ 2
  set w2 := ((∫ y in x..c, f y) - (c - x) * (f x + f c) / 2) / (c - x) ^ 2
  have hu := abs_add_le u v
  calc |(u + v) / 2 - w1 - w2| ≤ |u + v| / 2 + |w1| + |w2| := by
        have t1 := abs_sub (((u + v) / 2) - w1) w2
        have t2 := abs_sub ((u + v) / 2) w1
        have t3 : |(u + v) / 2| = |u + v| / 2 := by rw [abs_div, abs_two]
        linarith
    _ ≤ M * (2 + Real.sqrt ((c - a) / (x - a)) + Real.sqrt ((c - a) / (c - x))) := by
        nlinarith [Real.sqrt_nonneg ((c - a) / (x - a)), Real.sqrt_nonneg ((c - a) / (c - x))]

lemma rpow_int_left {a c : ℝ} (hac : a < c) :
    IntervalIntegrable (fun x : ℝ => (x - a) ^ (-(1/2:ℝ))) MeasureTheory.volume a c ∧
    ∫ x in a..c, (x - a) ^ (-(1/2:ℝ)) = 2 * Real.sqrt (c - a) := by
  have hr : (-1:ℝ) < -(1/2) := by norm_num
  constructor
  · have := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := c - a) hr).comp_sub_right a
    simpa using this
  · rw [intervalIntegral.integral_comp_sub_right (fun x : ℝ => x ^ (-(1/2:ℝ))) a,
      integral_rpow (Or.inl hr)]
    rw [sub_self, Real.sqrt_eq_rpow]
    norm_num
    ring

lemma rpow_int_right {a c : ℝ} (hac : a < c) :
    IntervalIntegrable (fun x : ℝ => (c - x) ^ (-(1/2:ℝ))) MeasureTheory.volume a c ∧
    ∫ x in a..c, (c - x) ^ (-(1/2:ℝ)) = 2 * Real.sqrt (c - a) := by
  have hr : (-1:ℝ) < -(1/2) := by norm_num
  constructor
  · have := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := c - a) hr).comp_sub_left c
    simpa using this.symm
  · rw [intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ (-(1/2:ℝ))) c,
      integral_rpow (Or.inl hr)]
    rw [sub_self, Real.sqrt_eq_rpow]
    norm_num
    ring

lemma G_int {a c M : ℝ} (hac : a < c) :
    IntervalIntegrable (fun x : ℝ => M * (2 + Real.sqrt (c - a) * (x - a) ^ (-(1/2:ℝ))
      + Real.sqrt (c - a) * (c - x) ^ (-(1/2:ℝ)))) MeasureTheory.volume a c ∧
    ∫ x in a..c, M * (2 + Real.sqrt (c - a) * (x - a) ^ (-(1/2:ℝ))
      + Real.sqrt (c - a) * (c - x) ^ (-(1/2:ℝ))) = 6 * M * (c - a) := by
  obtain ⟨i1, v1⟩ := rpow_int_left hac
  obtain ⟨i2, v2⟩ := rpow_int_right hac
  have j1 := i1.const_mul (Real.sqrt (c - a))
  have j2 := i2.const_mul (Real.sqrt (c - a))
  have j0 : IntervalIntegrable (fun _ : ℝ => (2:ℝ)) MeasureTheory.volume a c := by simp
  have k := (j0.add j1).add j2
  refine ⟨k.const_mul M, ?_⟩
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (j0.add j1) j2,
    intervalIntegral.integral_add j0 j1, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, v1, v2]
  simp only [intervalIntegral.integral_const, smul_eq_mul]
  have := Real.mul_self_sqrt (show (0:ℝ) ≤ c - a by linarith)
  linear_combination (4 * M) * this

lemma ibp_left {f : ℝ → ℝ} {a x : ℝ} (hac : AbsolutelyContinuousOnInterval f a x) :
    ∫ y in a..x, deriv f y * (y - a) = (x - a) * f x - ∫ y in a..x, f y := by
  have hl : AbsolutelyContinuousOnInterval (fun y : ℝ => y - a) a x :=
    ContDiffOn.absolutelyContinuousOnInterval (by fun_prop)
  have := AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul hl hac
  have hd : ∀ y, deriv (fun y : ℝ => y - a) y = 1 := by intro y; simp
  simp only [hd, one_mul, sub_self, zero_mul, sub_zero] at this
  rw [← this]
  congr 1; funext y; ring

lemma ibp_right {f : ℝ → ℝ} {x c : ℝ} (hac : AbsolutelyContinuousOnInterval f x c) :
    ∫ y in x..c, deriv f y * (c - y) = (∫ y in x..c, f y) - (c - x) * f x := by
  have hl : AbsolutelyContinuousOnInterval (fun y : ℝ => c - y) x c :=
    ContDiffOn.absolutelyContinuousOnInterval (by fun_prop)
  have := AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul hl hac
  have hd : ∀ y, deriv (fun y : ℝ => c - y) y = -1 := by intro y; simp
  simp only [hd, sub_self, zero_mul, neg_one_mul, intervalIntegral.integral_neg] at this
  rw [show (∫ y in x..c, deriv f y * (c - y)) = ∫ y in x..c, (c - y) * deriv f y by
    congr 1; funext y; ring, this]
  ring

lemma sqrt_conv {L h : ℝ} (hh : 0 < h) :
    Real.sqrt (L / h) = Real.sqrt L * h ^ (-(1/2:ℝ)) := by
  rw [Real.sqrt_div' L hh.le, Real.rpow_neg hh.le, ← Real.sqrt_eq_rpow, div_eq_mul_inv]

theorem final_of_ac (α : ℝ) (hα : 1 / 2 < α) (f : ℝ → ℝ) (hf : Continuous f)
    (K : ℝ) (hK : ∀ x δ : ℝ, 0 < |δ| → |δ| < 1 →
      |f (x + δ) + f (x - δ) - 2 * f x| ≤ K * |δ| / Real.log (1 / |δ|) ^ α)
    (hAC : ∀ a c : ℝ, a < c → c - a < 1 → AbsolutelyContinuousOnInterval f a c) :
    ∃ C : ℝ, ∀ a c : ℝ, a < c → c - a < 1 →
      ∫ x in a..c, |(∫ y in a..x, deriv f y * (y - a)) / (x - a) ^ 2 -
          (∫ y in x..c, deriv f y * (c - y)) / (c - x) ^ 2| ≤
        C * (c - a) / Real.log (1 / (c - a)) ^ α := by
  have hα0 : 0 ≤ α := by linarith
  have hK0 : 0 ≤ K := by
    have h := hK 0 (1/2) (by norm_num) (by norm_num)
    have hl : 0 < Real.log (1 / |(1/2:ℝ)|) := by
      rw [abs_of_pos (by norm_num)]; apply Real.log_pos; norm_num
    have hp : 0 < Real.log (1 / |(1/2:ℝ)|) ^ α := Real.rpow_pos_of_pos hl _
    have h0 := abs_nonneg (f (0 + 1 / 2) + f (0 - 1 / 2) - 2 * f 0)
    have : 0 ≤ K * |(1/2:ℝ)| / Real.log (1 / |(1/2:ℝ)|) ^ α := h0.trans h
    rw [div_nonneg_iff] at this
    rcases this with ⟨h1, _⟩ | ⟨_, h2⟩
    · rw [abs_of_pos (by norm_num : (0:ℝ) < 1/2)] at h1; linarith
    · linarith
  refine ⟨6 * K, fun a c hac hL1 => ?_⟩
  have hL : 0 < c - a := by linarith
  have hlog : 0 < Real.log (1 / (c - a)) := by
    apply Real.log_pos; rw [lt_one_div (by norm_num) hL]; simpa using hL1
  have hlogα : 0 < Real.log (1 / (c - a)) ^ α := Real.rpow_pos_of_pos hlog _
  set M := K / Real.log (1 / (c - a)) ^ α with hMdef
  have hM : 0 ≤ M := div_nonneg hK0 hlogα.le
  have hZ : ∀ y δ : ℝ, 0 < δ → δ ≤ c - a → |f (y + δ) + f (y - δ) - 2 * f y| ≤ M * δ := by
    intro y δ h1 h2
    have h := hK y δ (by rw [abs_of_pos h1]; exact h1) (by rw [abs_of_pos h1]; linarith)
    rw [abs_of_pos h1] at h
    refine h.trans ?_
    have hle : Real.log (1 / (c - a)) ^ α ≤ Real.log (1 / δ) ^ α := by
      apply Real.rpow_le_rpow hlog.le _ hα0
      apply Real.log_le_log (by positivity)
      exact one_div_le_one_div_of_le h1 h2
    rw [hMdef, div_mul_eq_mul_div, mul_comm K δ]
    exact div_le_div_of_nonneg_left (by positivity) hlogα hle
  have hA := hAC a c hac hL1
  obtain ⟨Gi, Gv⟩ := G_int (M := M) hac
  have hbound := intervalIntegral.norm_integral_le_of_norm_le (μ := MeasureTheory.volume)
    (f := fun x => |(∫ y in a..x, deriv f y * (y - a)) / (x - a) ^ 2 -
          (∫ y in x..c, deriv f y * (c - y)) / (c - x) ^ 2|) hac.le (by
      filter_upwards [MeasureTheory.volume.ae_ne c] with t ht hmem
      have ht1 : a < t := hmem.1
      have ht2 : t < c := lt_of_le_of_ne hmem.2 ht
      have hA1 : AbsolutelyContinuousOnInterval f a t :=
        hA.mono (by
          rw [uIcc_of_le ht1.le, uIcc_of_le hac.le]; exact Icc_subset_Icc le_rfl ht2.le)
      have hA2 : AbsolutelyContinuousOnInterval f t c :=
        hA.mono (by
          rw [uIcc_of_le ht2.le, uIcc_of_le hac.le]; exact Icc_subset_Icc ht1.le le_rfl)
      rw [Real.norm_eq_abs, abs_abs, ibp_left hA1, ibp_right hA2]
      have P := pointwise hf hZ hM ht1 ht2
      rw [sqrt_conv (by linarith : (0:ℝ) < t - a), sqrt_conv (by linarith : (0:ℝ) < c - t)] at P
      exact P) Gi
  rw [Gv, Real.norm_eq_abs] at hbound
  refine (le_abs_self _).trans (hbound.trans (le_of_eq ?_))
  rw [hMdef]
  field_simp

end OMA.Aux189C

theorem OMA.solution : type_of% @OMA.S_mo_162982.main := by
  intro α hα f hf hK
  obtain ⟨K, hK⟩ := hK
  apply OMA.Aux189C.final_of_ac α hα f hf K hK
  intro a c hac hL1
  have h := OMA.Aux189.zyg_ac hf hα hK (u := a) (L := c - a) (by linarith) hL1
  rwa [show a + (c - a) = c by ring] at h
