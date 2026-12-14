import OMAStatements.S_mo_512090
open OMA.S_mo_512090
open Filter Topology BigOperators
namespace SparseProof
noncomputable def w (n : ℕ) : ℝ := (1 / 2 : ℝ)^n / 16

lemma wpos (n : ℕ) : 0 < w n := by
  unfold w
  positivity

lemma wsucc (n : ℕ) : w (n+1) ≤ w n := by
  have := wpos n
  unfold w at *
  rw [pow_succ]
  linarith

lemma wsum (s : Finset ℕ) : ∑ j ∈ s, w j ≤ 1 / 8 := by
  have h := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1/2:ℝ) < 1)).sum_le_tsum s (fun i _ => by positivity)
  have he := tsum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1/2:ℝ) < 1)
  rw [he] at h
  norm_num at h
  unfold w
  rw [← Finset.sum_div]
  linarith

abbrev Stage := ℕ × Set.Ico (0 : ℝ) 1

def Good (n : ℕ) (p q : Stage) : Prop :=
  p.1 < q.1 ∧ 2^n ≤ q.1 ∧ (p.2 : ℝ) < q.2 ∧
  1 - w n < (q.2 : ℝ) ∧ (p.2 : ℝ)^q.1 < w n ∧
  1 - w n < (q.2 : ℝ)^q.1

lemma next_exists (n : ℕ) (p : Stage) : ∃ q, Good n p q := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one p.2.property.1 p.2.property.2
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((Metric.tendsto_nhds.1 h) (w n) (wpos n))
  let k := max N (max (p.1+1) (2^n))
  have hk : (p.2 : ℝ)^k < w n := by
    have hh := hN k (le_max_left _ _)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg p.2.property.1 _)] at hh
  have hc : ContinuousAt (fun y : ℝ => y^k) 1 := by fun_prop
  obtain ⟨r, hr, hpow⟩ := Metric.continuousAt_iff.1 hc (w n) (wpos n)
  let a := max (p.2 : ℝ) (max (1-w n) (1-r))
  have ha : a < 1 := max_lt p.2.property.2 (max_lt (by linarith [wpos n]) (by linarith))
  let y := (a+1)/2
  have hy : a < y := by dsimp [y]; linarith
  have hy1 : y < 1 := by dsimp [y]; linarith
  have hpy : (p.2 : ℝ) < y := (le_max_left _ _).trans_lt hy
  have hwy : 1 - w n < y := (le_trans (le_max_left _ _) (le_max_right _ _)).trans_lt hy
  have hry : 1 - r < y := (le_trans (le_max_right _ _) (le_max_right _ _)).trans_lt hy
  have hd : dist y 1 < r := by rw [Real.dist_eq, abs_of_neg (sub_neg.2 hy1)]; linarith
  have hp := hpow hd
  rw [Real.dist_eq, one_pow, abs_lt] at hp
  refine ⟨⟨k, ⟨y, p.2.property.1.trans hpy.le, hy1⟩⟩, ?_, ?_, hpy, hwy, hk, ?_⟩
  · exact (Nat.lt_succ_self _).trans_le ((le_max_left _ _).trans (le_max_right _ _))
  · exact (le_max_right _ _).trans (le_max_right _ _)
  · linarith [hp.1]

noncomputable def stages : ℕ → Stage
  | 0 => ⟨0, ⟨0, by norm_num, by norm_num⟩⟩
  | n+1 => Classical.choose (next_exists n (stages n))

lemma stages_good (n : ℕ) : Good n (stages n) (stages (n+1)) :=
  Classical.choose_spec (next_exists n (stages n))

noncomputable def xs (n : ℕ) : ℝ := (stages (n+1)).2
noncomputable def es (n : ℕ) : ℕ := (stages (n+1)).1

lemma stage_mono : StrictMono (fun n => ((stages n).2 : ℝ)) :=
  strictMono_nat_of_lt_succ (fun n => (stages_good n).2.2.1)

lemma xs_mono : StrictMono xs := fun _ _ h => stage_mono (Nat.succ_lt_succ h)

lemma xs_bounds (n : ℕ) : 0 < xs n ∧ xs n < 1 :=
  ⟨(stages n).2.property.1.trans_lt (stages_good n).2.2.1, (stages (n+1)).2.property.2⟩

lemma xs_limit : Tendsto xs atTop (𝓝 1) := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (1/2:ℝ) < 1)).div_const (16:ℝ)
  rw [zero_div] at h
  apply Metric.tendsto_nhds.2
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.1 h ε hε] with n hn
  change dist (w n) 0 < ε at hn
  rw [Real.dist_eq, sub_zero, abs_of_pos (wpos n)] at hn
  rw [Real.dist_eq, abs_of_neg (sub_neg.2 (xs_bounds n).2)]
  have hw : 1 - w n < xs n := (stages_good n).2.2.2.1
  linarith

lemma es_mono : StrictMono es :=
  strictMono_nat_of_lt_succ (fun n => (stages_good (n+1)).1)

lemma es_sparse (q : ℕ) : SparseExponents (fun n => (es (n+q) : ℝ)) := by
  refine ⟨fun i j hij => ?_, fun n => ?_, ?_⟩
  · change (es (i+q) : ℝ) < (es (j+q) : ℝ)
    exact_mod_cast es_mono (Nat.add_lt_add_right hij q)
  · have hh := (stages_good (n+q)).1
    change (stages (n+q)).1 < es (n+q) at hh
    change (0:ℝ) < (es (n+q):ℝ)
    exact_mod_cast (Nat.zero_le _).trans_lt hh
  · apply Summable.of_nonneg_of_le (f := fun n => (1/2:ℝ)^n)
    · intro n
      positivity
    · intro n
      have hh : 2^n ≤ es n := (stages_good n).2.1
      have hh' : (2:ℝ)^n ≤ (es (n+q):ℝ) := by
        exact_mod_cast hh.trans (es_mono.monotone (Nat.le_add_right n q))
      have hi := one_div_le_one_div_of_le (by positivity : 0 < (2:ℝ)^n) hh'
      rw [one_div, one_div, ← inv_pow] at hi
      simpa only [one_div] using hi
    · exact summable_geometric_of_lt_one (by norm_num) (by norm_num)

lemma power_bound (i j : ℕ) :
    |xs i ^ es j - (if j ≤ i then 1 else 0)| ≤ w j := by
  by_cases h : j ≤ i
  · rw [if_pos h, abs_of_nonpos (sub_nonpos.2 (pow_le_one₀ (xs_bounds i).1.le
      (xs_bounds i).2.le))]
    have h₁ : 1 - w j < xs j ^ es j := (stages_good j).2.2.2.2.2
    have h₂ := pow_le_pow_left₀ (xs_bounds j).1.le (xs_mono.monotone h) (es j)
    linarith
  · rw [if_neg h, sub_zero, abs_of_nonneg (pow_nonneg (xs_bounds i).1.le _)]
    have hi : ((stages (i+1)).2 : ℝ) ≤ (stages j).2 := stage_mono.monotone (by omega)
    have h₁ := pow_le_pow_left₀ (xs_bounds i).1.le hi (es j)
    have h₂ : ((stages j).2 : ℝ) ^ es j < w j := (stages_good j).2.2.2.2.1
    exact h₁.trans h₂.le
abbrev K := pointSet xs

noncomputable def xi (n : ℕ) : K := ⟨xs n, Set.mem_insert_of_mem _ ⟨n, rfl⟩⟩

noncomputable def tip : K := ⟨1, Set.mem_insert _ _⟩

lemma casesK (y : K) : y = tip ∨ ∃ n, y = xi n := by
  rcases Set.mem_insert_iff.mp y.property with hy | ⟨n, hn⟩
  · exact Or.inl (Subtype.ext hy)
  · exact Or.inr ⟨n, Subtype.ext hn.symm⟩

lemma xi_limit : Tendsto xi atTop (𝓝 tip) := by
  exact tendsto_subtype_rng.2 xs_limit

noncomputable def poly (q : ℕ) (s : Finset ℕ) (a : ℕ → ℝ) : ContinuousMap K ℝ where
  toFun y := ∑ j ∈ s, a j * (y : ℝ)^es (j+q)
  continuous_toFun := by
    apply continuous_finsetSum
    intro j _
    fun_prop

noncomputable def step (k j : ℕ) : ℝ := if j < k then 1 else 0

noncomputable def steps (s : Finset ℕ) (a : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ s, a j * step k j

lemma sum_error (s : Finset ℕ) (a b c : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (ha : ∀ j ∈ s, |a j| ≤ C) (h : ∀ j ∈ s, |b j - c j| ≤ w j) :
    |(∑ j ∈ s, a j * b j) - ∑ j ∈ s, a j * c j| ≤ C / 8 := by
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ j ∈ s, |a j * b j - a j * c j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ s, C * w j := Finset.sum_le_sum (fun j hj => by
      rw [← mul_sub, abs_mul]
      exact mul_le_mul (ha j hj) (h j hj) (abs_nonneg _) hC)
    _ ≤ C / 8 := by
      rw [← Finset.mul_sum]
      calc
        _ ≤ C * (1 / 8) := mul_le_mul_of_nonneg_left (wsum s) hC
        _ = C / 8 := by ring

lemma error_zero (s : Finset ℕ) (a : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (ha : ∀ j ∈ s, |a j| ≤ C) (i : ℕ) :
    |poly 0 s a (xi i) - steps s a (i+1)| ≤ C / 8 := by
  apply sum_error s a _ _ C hC ha
  intro j hj
  simpa only [step, Nat.lt_succ_iff, Nat.add_zero, xi] using power_bound i j

lemma error_one (s : Finset ℕ) (a : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (ha : ∀ j ∈ s, |a j| ≤ C) (i : ℕ) :
    |poly 1 s a (xi i) - steps s a i| ≤ C / 8 := by
  apply sum_error s a _ _ C hC ha
  intro j hj
  have hh := (power_bound i (j+1)).trans (wsucc j)
  simpa only [step, Nat.succ_le_iff, xi] using hh

lemma steps_succ (s : Finset ℕ) (a : ℕ → ℝ) (k : ℕ) (hk : k ∈ s) :
    steps s a (k+1) - steps s a k = a k := by
  classical
  unfold steps
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single k]
  · simp [step]
  · intro j _ hj
    by_cases h : j < k
    · simp [step, h, show j < k+1 by omega]
    · simp [step, h, show ¬j < k+1 by omega]
  · exact fun h => (h hk).elim

lemma step_tel (b : ℕ → ℝ) (hb : b 0 = 0) (m k : ℕ) :
    steps (Finset.range m) (fun j => b (j+1) - b j) k = b (min m k) := by
  induction m with
  | zero => simp [steps, hb]
  | succ m ih =>
    unfold steps at ih ⊢
    rw [Finset.sum_range_succ, ih]
    by_cases h : m < k
    · rw [min_eq_left h.le, min_eq_left (show m+1 ≤ k by omega), step, if_pos h]
      ring
    · rw [min_eq_right (by omega : k ≤ m), min_eq_right (by omega : k ≤ m+1), step, if_neg h]
      ring

lemma poly_tip (s : Finset ℕ) (a : ℕ → ℝ) :
    poly 0 s a tip = ∑ j ∈ s, a j := by
  change (∑ j ∈ s, a j * (1:ℝ)^es (j+0)) = _
  simp

lemma poly_add (s t : Finset ℕ) (a b : ℕ → ℝ) :
    ∃ u c, ∀ y, poly 0 u c y = poly 0 s a y + poly 0 t b y := by
  classical
  refine ⟨s ∪ t, fun j => (if j ∈ s then a j else 0) +
    (if j ∈ t then b j else 0), fun y => ?_⟩
  change (∑ j ∈ s ∪ t, ((if j ∈ s then a j else 0) +
    (if j ∈ t then b j else 0)) * (y : ℝ)^es (j+0)) = _
  simp only [add_mul, Finset.sum_add_distrib]
  congr 1
  · unfold poly
    rw [← Finset.sum_subset (Finset.subset_union_left : s ⊆ s ∪ t)]
    · exact Finset.sum_congr rfl fun j hj => by simp [hj]
    · intro j _ hj
      simp [hj]
  · unfold poly
    rw [← Finset.sum_subset (Finset.subset_union_right : t ⊆ s ∪ t)]
    · exact Finset.sum_congr rfl fun j hj => by simp [hj]
    · intro j _ hj
      simp [hj]
lemma tail_bound (f : ContinuousMap K ℝ) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ i ≥ N, |f (xi i) - f tip| < ε := by
  have h := (f.continuous.continuousAt (x := tip)).tendsto.comp xi_limit
  obtain ⟨N, hN⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 h ε hε)
  exact ⟨N, fun i hi => by simpa only [Real.dist_eq, Function.comp_apply] using hN i hi⟩

lemma bound_f (f : ContinuousMap K ℝ) : ∃ B : ℝ, 0 < B ∧ ∀ y, |f y| ≤ B := by
  obtain ⟨N, hN⟩ := tail_bound f 1 zero_lt_one
  let S := ∑ j ∈ Finset.range N, |f (xi j)|
  have hS : 0 ≤ S := Finset.sum_nonneg (fun j _ => abs_nonneg _)
  refine ⟨|f tip| + 1 + S, by linarith [abs_nonneg (f tip)], fun y => ?_⟩
  rcases casesK y with rfl | ⟨i, rfl⟩
  · linarith
  · by_cases hi : i < N
    · have h : |f (xi i)| ≤ S :=
        Finset.single_le_sum (fun j _ => abs_nonneg (f (xi j))) (Finset.mem_range.2 hi)
      linarith [abs_nonneg (f tip)]
    · have h := hN i (by omega)
      have hh := abs_sub_le (f (xi i)) (f tip) 0
      rw [sub_zero, sub_zero] at hh
      linarith

lemma halve (f : ContinuousMap K ℝ) (B : ℝ) (hB : 0 < B)
    (hf : ∀ y, |f y| ≤ B) :
    ∃ s a, ∀ y, |f y - poly 0 s a y| ≤ B / 2 := by
  obtain ⟨N, hN⟩ := tail_bound f (B/8) (by positivity)
  let m := N+1
  let b : ℕ → ℝ := fun
    | 0 => 0
    | i+1 => f (xi i)
  let a := fun j => b (j+1) - b j
  have hb (j : ℕ) : |b j| ≤ B := by
    cases j with
    | zero => simpa [b] using hB.le
    | succ j => exact hf _
  have ha (j : ℕ) : |a j| ≤ 2*B := by
    have hh := abs_sub_le (b (j+1)) 0 (b j)
    rw [sub_zero, abs_sub_comm 0 (b j), sub_zero] at hh
    exact hh.trans (by linarith [hb (j+1), hb j])
  have ht (k : ℕ) : steps (Finset.range m) a k = b (min m k) :=
    step_tel b rfl m k
  refine ⟨Finset.range m, a, fun y => ?_⟩
  rcases casesK y with rfl | ⟨i, rfl⟩
  · have hh : poly 0 (Finset.range m) a tip = b m := by
      have htm := ht m
      rw [min_self] at htm
      rw [poly_tip, ← htm]
      unfold steps
      apply Finset.sum_congr rfl
      intro j hj
      simp [step, Finset.mem_range.1 hj]
    rw [hh]
    have h := hN N le_rfl
    change |f tip - f (xi N)| ≤ B / 2
    rw [abs_sub_comm]
    linarith
  · have hh := error_zero (Finset.range m) a (2*B) (by positivity) (fun j _ => ha j) i
    rw [ht] at hh
    have hclose : |f (xi i) - b (min m (i+1))| ≤ B/4 := by
      by_cases hi : i ≤ N
      · rw [min_eq_right (Nat.succ_le_succ hi)]
        change |f (xi i) - f (xi i)| ≤ _
        simpa using (by positivity : 0 ≤ B/4)
      · rw [min_eq_left (Nat.succ_le_succ (by omega))]
        change |f (xi i) - f (xi N)| ≤ _
        have h₁ := hN i (by omega)
        have h₂ := hN N le_rfl
        have h₃ := abs_sub_le (f (xi i)) (f tip) (f (xi N))
        rw [abs_sub_comm (f tip)] at h₃
        linarith
    have H := abs_sub_le (f (xi i)) (b (min m (i+1))) (poly 0 (Finset.range m) a (xi i))
    rw [abs_sub_comm (b (min m (i+1)))] at H
    linarith

lemma dense_iter (n : ℕ) (f : ContinuousMap K ℝ) (B : ℝ) (hB : 0 < B)
    (hf : ∀ y, |f y| ≤ B) :
    ∃ s a, ∀ y, |f y - poly 0 s a y| ≤ B * (1/2:ℝ)^n := by
  induction n generalizing f B with
  | zero => exact ⟨∅, 0, fun y => by simpa [poly] using hf y⟩
  | succ n ih =>
    obtain ⟨s,a,ha⟩ := halve f B hB hf
    obtain ⟨t,b,hb⟩ := ih (f - poly 0 s a) (B/2) (by positivity) ha
    obtain ⟨u,c,hc⟩ := poly_add s t a b
    refine ⟨u,c,fun y => ?_⟩
    rw [hc]
    have H := hb y
    change |f y - poly 0 s a y - poly 0 t b y| ≤ B/2 * (1/2:ℝ)^n at H
    rwa [sub_sub, show B/2 * (1/2:ℝ)^n = B * (1/2:ℝ)^(n+1) by rw [pow_succ]; ring] at H

lemma dense : UniformlyComplete K (fun j => (es (j+0) : ℝ)) := by
  intro f ε hε
  obtain ⟨B,hB,hf⟩ := bound_f f
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (1/2:ℝ) < 1)).const_mul B
  rw [mul_zero] at h
  obtain ⟨n, hn⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 h ε hε)
  have hn' := hn n le_rfl
  change dist (B * (1/2:ℝ)^n) 0 < ε at hn'
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hn'
  obtain ⟨s,a,ha⟩ := dense_iter n f B hB hf
  refine ⟨s,a,fun y => ?_⟩
  change |f y - ∑ j ∈ s, a j * (y:ℝ) ^ (es (j+0):ℝ)| < ε
  simp only [Real.rpow_natCast]
  exact (ha y).trans_lt hn'

lemma nondense : ¬ UniformlyComplete K (fun j => (es (j+1) : ℝ)) := by
  intro hd
  let f : ContinuousMap K ℝ :=
    ⟨fun y => max 0 ((xs 1 - (y : ℝ)) / (xs 1 - xs 0)), by fun_prop⟩
  have hp : 0 < xs 1 - xs 0 := sub_pos.2 (xs_mono (by decide : 0 < 1))
  have hf0 : f (xi 0) = 1 := by
    change max 0 ((xs 1 - xs 0) / (xs 1 - xs 0)) = 1
    rw [div_self hp.ne', max_eq_right zero_le_one]
  have hf (i : ℕ) (hi : 0 < i) : f (xi i) = 0 := by
    change max 0 ((xs 1 - xs i) / (xs 1 - xs 0)) = 0
    exact max_eq_left (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.2 (xs_mono.monotone (by omega))) hp.le)
  obtain ⟨s,a,ha⟩ := hd f (1/8) (by norm_num)
  let P := poly 1 s a
  let T := steps s a
  have hap (y : K) : |f y - P y| < 1/8 := by
    have hh := ha y
    change |f y - ∑ j ∈ s, a j * (y:ℝ) ^ (es (j+1):ℝ)| < 1/8 at hh
    simp only [Real.rpow_natCast] at hh
    exact hh
  have h0 := hap (xi 0)
  rw [hf0] at h0
  by_cases hs : s.Nonempty
  · obtain ⟨j,hj,hmax⟩ := s.exists_max_image (fun k => |a k|) hs
    let C := |a j|
    have hC : 0 ≤ C := abs_nonneg _
    have herr (i : ℕ) : |P (xi i) - T i| ≤ C/8 := error_one s a C hC hmax i
    have hT0 : T 0 = 0 := by simp [T, steps, step]
    have hT (i : ℕ) : |T i| ≤ 1/8 + C/8 := by
      by_cases hi : i = 0
      · subst i
        rw [hT0, abs_zero]
        positivity
      · have hpi := hap (xi i)
        rw [hf i (by omega), abs_sub_comm, sub_zero] at hpi
        have h₁ := herr i
        have h₂ := abs_sub_le (T i) (P (xi i)) 0
        rw [abs_sub_comm (T i) (P (xi i)), sub_zero, sub_zero] at h₂
        linarith
    have hC' : C ≤ 1/3 := by
      have hh := abs_sub_le (T (j+1)) 0 (T j)
      rw [sub_zero, abs_sub_comm 0 (T j), sub_zero] at hh
      have he : T (j+1) - T j = a j := steps_succ s a j hj
      rw [he] at hh
      change C ≤ _ at hh
      linarith [hT (j+1), hT j]
    have hz := herr 0
    rw [hT0, sub_zero] at hz
    have hh := abs_sub_le (1:ℝ) (P (xi 0)) 0
    rw [sub_zero, sub_zero, abs_one] at hh
    linarith
  · have he : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
    simp [P, he, poly] at h0
    norm_num at h0

end SparseProof

theorem OMA.solution : type_of% @OMA.S_mo_512090.main := by
  exact ⟨SparseProof.xs, SparseProof.xs_mono, SparseProof.xs_bounds, SparseProof.xs_limit,
    _, _, SparseProof.es_sparse 0, SparseProof.es_sparse 1, SparseProof.dense, SparseProof.nondense⟩
