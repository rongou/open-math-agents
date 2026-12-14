import OMAReductions.R_mo_145144_R1



-- Problem: Determine whether if $n$ is a primitive pseudoperfect (semiperfect) number, then $\sigma(n)<2^{\sigma_0(n)}$
-- Upstream: formal-conjectures statements/mo-145144.lean:0 (declaration OMA.S_mo_145144.main)
-- Credit: @oddscope11 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

-- Idea. (1) If n = m k and k > 1, then a representation of n as a sum of proper divisors, split by divisibility by k,
-- gives k (sigma(m) + 1) <= sigma(n), because m is not pseudoperfect.
-- (2) Order the primes of n so that a_j / E_j decreases, where E_j is the mean exponent in 1 + p + ... + p^a_j, and put
-- U_i = sigma of the product of the first i prime powers, D_i = prod_{j<i} (a_j + 1). The extremal chain has the real
-- number 2^(D_j) in place of the j-th prime and partial products 2^(D_i) - 1. If sigma(n) >= 2^(D_r), take the last i
-- with U_i <= 2^(D_i) - 1. Jensen (log sigma is convex in log p) and Abel summation bound the remaining abundancy
-- factor strictly below 1 + 1 / (2^(D_i) - 1) <= 1 + 1 / U_i, which contradicts (1) for the cut at i.
open Finset
namespace OMA145

lemma div_dvd_aux {m k d : ℕ} (hk : 0 < k) (hkd : k ∣ d) (hd : d ∣ m * k) : d / k ∣ m := by
  obtain ⟨c, rfl⟩ := hkd
  rw [Nat.mul_div_cancel_left _ hk]
  rw [mul_comm m k] at hd
  exact Nat.dvd_of_mul_dvd_mul_left hk hd

/-- key inequality: `k (σ(m) + 1) ≤ σ(m k)` when `m` is not pseudoperfect but `m k` is -/
lemma split (m k : ℕ) (hm : 0 < m) (hk : 0 < k) (S : Finset ℕ)
    (hS : S ⊆ (m * k).properDivisors) (hsum : S.sum id = m * k)
    (hnot : ∀ T ⊆ m.properDivisors, T.sum id ≠ m) :
    k * (∑ d ∈ m.divisors, d + 1) ≤ ∑ d ∈ (m * k).divisors, d := by
  classical
  have hn : m * k ≠ 0 := by positivity
  set T := (S.filter (k ∣ ·)).image (· / k) with hT
  have hinj : Set.InjOn (· / k) ((S.filter (k ∣ ·) : Finset ℕ) : Set ℕ) := by
    intro a ha b hb hab
    have ha' := (mem_filter.mp (mem_coe.mp ha)).2
    have hb' := (mem_filter.mp (mem_coe.mp hb)).2
    simp only at hab
    rw [← Nat.div_mul_cancel ha', ← Nat.div_mul_cancel hb', hab]
  have hTsub : T ⊆ m.properDivisors := by
    intro f hf
    obtain ⟨d, hd, rfl⟩ := mem_image.mp hf
    obtain ⟨hdS, hkd⟩ := mem_filter.mp hd
    obtain ⟨h1, h2⟩ := Nat.mem_properDivisors.mp (hS hdS)
    rw [Nat.mem_properDivisors]
    refine ⟨?_, ?_⟩
    · exact div_dvd_aux hk hkd h1
    · exact (Nat.div_lt_iff_lt_mul hk).mpr h2
  have hTsum : k * T.sum id = ∑ d ∈ S.filter (k ∣ ·), d := by
    rw [hT, sum_image hinj, mul_sum]
    refine sum_congr rfl fun d hd => ?_
    exact Nat.mul_div_cancel' (mem_filter.mp hd).2
  have hSsplit : ∑ d ∈ S.filter (k ∣ ·), d + ∑ d ∈ S.filter (fun d => ¬ k ∣ d), d = m * k := by
    rw [sum_filter_add_sum_filter_not]; exact hsum
  have hDsplit : ∑ d ∈ (m * k).divisors.filter (k ∣ ·), d +
      ∑ d ∈ (m * k).divisors.filter (fun d => ¬ k ∣ d), d = ∑ d ∈ (m * k).divisors, d :=
    sum_filter_add_sum_filter_not _ _ _
  have hD1 : ∑ d ∈ (m * k).divisors.filter (k ∣ ·), d = k * ∑ d ∈ m.divisors, d := by
    rw [mul_sum]
    symm
    refine sum_bij (fun f _ => k * f) ?_ ?_ ?_ ?_
    · intro f hf
      have := Nat.mem_divisors.mp hf
      rw [mem_filter, Nat.mem_divisors]
      refine ⟨⟨?_, hn⟩, dvd_mul_right _ _⟩
      rw [mul_comm m k]
      exact Nat.mul_dvd_mul_left k this.1
    · intro a _ b _ hab
      exact Nat.eq_of_mul_eq_mul_left hk hab
    · intro d hd
      obtain ⟨h1, h2⟩ := mem_filter.mp hd
      refine ⟨d / k, ?_, Nat.mul_div_cancel' h2⟩
      rw [Nat.mem_divisors]
      exact ⟨div_dvd_aux hk h2 (Nat.mem_divisors.mp h1).1, hm.ne'⟩
    · intro f _; rfl
  have hle : ∑ d ∈ S.filter (fun d => ¬ k ∣ d), d ≤
      ∑ d ∈ (m * k).divisors.filter (fun d => ¬ k ∣ d), d := by
    refine sum_le_sum_of_subset (filter_subset_filter _ ?_)
    intro d hd
    exact Nat.properDivisors_subset_divisors (hS hd)
  have hTle : T.sum id ≤ m := by
    have : k * T.sum id ≤ k * m := by
      rw [hTsum, mul_comm k m]; omega
    exact Nat.le_of_mul_le_mul_left this hk
  have hTne := hnot T hTsub
  have hT1 : T.sum id + 1 ≤ m := by omega
  have hT2 : k * T.sum id + k ≤ m * k := by
    calc k * T.sum id + k = k * (T.sum id + 1) := by ring
      _ ≤ k * m := Nat.mul_le_mul_left k hT1
      _ = m * k := mul_comm _ _
  rw [mul_add, mul_one, ← hDsplit, hD1]
  omega

/-- geometric sum -/
noncomputable def s (a : ℕ) (y : ℝ) : ℝ := ∑ t ∈ range (a + 1), y ^ t
/-- mean exponent -/
noncomputable def E (a : ℕ) (y : ℝ) : ℝ := (∑ t ∈ range (a + 1), (t : ℝ) * y ^ t) / s a y

lemma s_pos (a : ℕ) {y : ℝ} (hy : 0 < y) : 0 < s a y :=
  sum_pos (fun t _ => pow_pos hy t) ⟨0, by simp⟩

lemma one_le_s (a : ℕ) {y : ℝ} (hy : 0 < y) : 1 ≤ s a y := by
  unfold s
  rw [sum_range_succ']
  have : 0 ≤ ∑ t ∈ range a, y ^ (t + 1) := sum_nonneg fun t _ => (pow_pos hy _).le
  simp; exact this

lemma E_pos (a : ℕ) (ha : 1 ≤ a) {y : ℝ} (hy : 0 < y) : 0 < E a y := by
  unfold E
  apply div_pos _ (s_pos a hy)
  refine sum_pos' (fun t _ => mul_nonneg (Nat.cast_nonneg t) (pow_pos hy t).le) ⟨1, ?_, ?_⟩
  · rw [mem_range]; omega
  · simpa using hy

lemma E_le (a : ℕ) {y : ℝ} (hy : 0 < y) : E a y ≤ a := by
  unfold E
  rw [div_le_iff₀ (s_pos a hy)]
  unfold s
  rw [mul_sum]
  refine sum_le_sum fun t ht => ?_
  have : (t : ℝ) ≤ a := by exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp ht)
  exact mul_le_mul_of_nonneg_right this (pow_pos hy t).le

/-- convexity of `log s` in `log y` -/
lemma convex_ineq (a : ℕ) {y z : ℝ} (hy : 0 < y) (hz : 0 < z) :
    Real.log (s a y) - Real.log (s a z) ≤ E a y * (Real.log y - Real.log z) := by
  have hsp := s_pos a hy
  have hJ := strictConcaveOn_log_Ioi.concaveOn.le_map_sum (t := range (a + 1))
    (w := fun t => y ^ t / s a y) (p := fun t => (z / y) ^ t)
    (fun t _ => (div_pos (pow_pos hy t) hsp).le)
    (by rw [← sum_div]; exact div_self hsp.ne')
    (fun t _ => Set.mem_Ioi.mpr (pow_pos (div_pos hz hy) t))
  simp only [smul_eq_mul] at hJ
  have e1 : ∑ t ∈ range (a + 1), y ^ t / s a y * (z / y) ^ t = s a z / s a y := by
    have : s a z = ∑ t ∈ range (a + 1), z ^ t := rfl
    rw [this, sum_div]
    refine sum_congr rfl fun t _ => ?_
    rw [div_pow]
    have := (pow_pos hy t).ne'
    field_simp
  have e2 : ∑ t ∈ range (a + 1), y ^ t / s a y * Real.log ((z / y) ^ t) =
      E a y * (Real.log z - Real.log y) := by
    unfold E
    rw [sum_div, sum_mul]
    refine sum_congr rfl fun t _ => ?_
    rw [Real.log_pow, Real.log_div hz.ne' hy.ne']
    ring
  rw [e1, e2, Real.log_div (s_pos a hz).ne' hsp.ne'] at hJ
  linarith

lemma abel (c z : ℕ → ℝ) (i : ℕ) : ∀ k, i < k → (∀ j, i ≤ j → j + 1 < k → c (j + 1) ≤ c j) →
    (∀ l, i < l → l ≤ k → 0 ≤ ∑ j ∈ Ico i l, z j) →
    c (k - 1) * ∑ j ∈ Ico i k, z j ≤ ∑ j ∈ Ico i k, c j * z j := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    intro _ _
    simp
  | succ k hk ih =>
    intro hc hp
    have hk' : i < k := hk
    have h1 := ih (fun j hj hj' => hc j hj (by omega)) (fun l hl hl' => hp l hl (by omega))
    have h2 := hc (k - 1) (by omega) (by omega)
    have e : k - 1 + 1 = k := by omega
    rw [e] at h2
    have h3 := hp k hk' (by omega)
    rw [sum_Ico_succ_top hk'.le, sum_Ico_succ_top hk'.le]
    have : k + 1 - 1 = k := by omega
    rw [this]
    nlinarith [mul_le_mul_of_nonneg_right h2 h3]

/-- the analytic comparison -/
lemma main_real (r : ℕ) (y : ℕ → ℝ) (a : ℕ → ℕ) (hy : ∀ j, 0 < y j) (ha : ∀ j, 1 ≤ a j)
    (hc : ∀ j, j + 1 < r → (a (j + 1) : ℝ) / E (a (j + 1)) (y (j + 1)) ≤ a j / E (a j) (y j))
    (H : ∀ i, i < r → (∏ j ∈ range i, s (a j) (y j) + 1) * ∏ j ∈ Ico i r, y j ^ a j ≤
      ∏ j ∈ range r, s (a j) (y j)) :
    ∏ j ∈ range r, s (a j) (y j) < 2 ^ (∏ j ∈ range r, (a j + 1)) := by
  classical
  by_contra hcon
  rw [not_lt] at hcon
  set D : ℕ → ℕ := fun i => ∏ j ∈ range i, (a j + 1) with hD
  set U : ℕ → ℝ := fun i => ∏ j ∈ range i, s (a j) (y j) with hU
  have hDpos : ∀ i, 1 ≤ D i := fun i => Nat.one_le_iff_ne_zero.mpr
    (prod_ne_zero_iff.mpr fun j _ => by omega)
  have hDs : ∀ i, D (i + 1) = D i * (a i + 1) := fun i => prod_range_succ _ _
  have hUpos : ∀ i, 0 < U i := fun i => prod_pos fun j _ => s_pos _ (hy j)
  have hUs : ∀ i, U (i + 1) = U i * s (a i) (y i) := fun i => prod_range_succ _ _
  have hW : ∀ i, (0 : ℝ) < 2 ^ D i - 1 := by
    intro i
    have : (1 : ℝ) < 2 ^ D i := one_lt_pow₀ (by norm_num) (by have := hDpos i; omega)
    linarith
  have hgeo : ∀ i, s (a i) ((2 : ℝ) ^ D i) * (2 ^ D i - 1) = 2 ^ D (i + 1) - 1 := by
    intro i
    unfold s
    rw [geom_sum_mul, ← pow_mul, hDs]
  -- last index below the extremal chain
  obtain ⟨i, hir, hi, hi'⟩ : ∃ i, i < r ∧ U i ≤ 2 ^ D i - 1 ∧
      ∀ k, i < k → k ≤ r → (2 : ℝ) ^ D k - 1 < U k := by
    have hbot : (0 : ℕ) ∈ (range (r + 1)).filter (fun i => U i ≤ 2 ^ D i - 1) := by
      rw [mem_filter]
      refine ⟨by simp, ?_⟩
      simp [hU, hD]
      norm_num
    set F := (range (r + 1)).filter (fun i => U i ≤ 2 ^ D i - 1) with hF
    have hne : F.Nonempty := ⟨0, hbot⟩
    have hmem := F.max'_mem hne
    obtain ⟨h1, h2⟩ := mem_filter.mp hmem
    refine ⟨F.max' hne, ?_, h2, ?_⟩
    · rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp (mem_range.mp h1)) with h | h
      · exact h
      · rw [h] at h2
        have : (2 : ℝ) ^ D r ≤ U r := hcon
        linarith
    · intro k hk hkr
      by_contra h
      rw [not_lt] at h
      have : k ∈ F := mem_filter.mpr ⟨mem_range.mpr (by omega), h⟩
      have := F.le_max' k this
      omega
  set L : ℕ → ℝ := fun j => Real.log (s (a j) (y j)) with hL
  set L' : ℕ → ℝ := fun j => Real.log (s (a j) ((2 : ℝ) ^ D j)) with hL'
  have sumL : ∀ k, i ≤ k → ∑ j ∈ Ico i k, L j = Real.log (U k) - Real.log (U i) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      rw [sum_Ico_succ_top hk, ih, hUs, Real.log_mul (hUpos k).ne' (s_pos _ (hy k)).ne']
      ring
  have sumL' : ∀ k, i ≤ k → ∑ j ∈ Ico i k, L' j =
      Real.log (2 ^ D k - 1) - Real.log (2 ^ D i - 1) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      have hsp : 0 < s (a k) ((2 : ℝ) ^ D k) := s_pos _ (by positivity)
      rw [sum_Ico_succ_top hk, ih, ← hgeo k, Real.log_mul hsp.ne' (hW k).ne']
      ring
  have sumD : ∀ k, i ≤ k → ∑ j ∈ Ico i k, (a j : ℝ) * Real.log ((2 : ℝ) ^ D j) =
      ((D k : ℝ) - D i) * Real.log 2 := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      rw [sum_Ico_succ_top hk, ih, hDs, Real.log_pow]
      push_cast
      ring
  -- Abel summation
  set c : ℕ → ℝ := fun j => (a j : ℝ) / E (a j) (y j) - 1 with hcdef
  have habel := abel c (fun j => L j - L' j) i r hir
    (fun j _ hj => by have := hc j hj; simp only [hcdef]; linarith)
    (fun l hl hlr => by
      rw [sum_sub_distrib, sumL l hl.le, sumL' l hl.le]
      have h1 := Real.log_le_log (hW l) (hi' l hl hlr).le
      have h2 := Real.log_le_log (hUpos i) hi
      linarith)
  have hcnn : 0 ≤ c (r - 1) := by
    simp only [hcdef]
    have h1 := E_pos (a (r - 1)) (ha _) (hy (r - 1))
    have h2 := E_le (a (r - 1)) (hy (r - 1))
    have := (one_le_div h1).mpr h2
    linarith
  have hZ : 0 ≤ ∑ j ∈ Ico i r, (L j - L' j) := by
    rw [sum_sub_distrib, sumL r hir.le, sumL' r hir.le]
    have h1 := Real.log_le_log (hW r) (hi' r hir le_rfl).le
    have h2 := Real.log_le_log (hUpos i) hi
    linarith
  have hnn : 0 ≤ ∑ j ∈ Ico i r, c j * (L j - L' j) :=
    (mul_nonneg hcnn hZ).trans habel
  have hterm : ∀ j ∈ Ico i r, L j - a j * Real.log (y j) ≤
      L' j - a j * Real.log ((2 : ℝ) ^ D j) - c j * (L j - L' j) := by
    intro j _
    have hE := E_pos (a j) (ha j) (hy j)
    have h := convex_ineq (a j) (hy j) (z := (2 : ℝ) ^ D j) (by positivity)
    have h' : (L j - L' j) / E (a j) (y j) ≤ Real.log (y j) - Real.log ((2 : ℝ) ^ D j) := by
      rw [div_le_iff₀ hE]
      calc L j - L' j ≤ _ := h
        _ = _ := by ring
    have h'' := mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg (α := ℝ) (a j))
    have e : c j * (L j - L' j) = a j * ((L j - L' j) / E (a j) (y j)) - (L j - L' j) := by
      simp only [hcdef]; ring
    rw [e]
    linarith
  have hsum := sum_le_sum hterm
  rw [sum_sub_distrib, sum_sub_distrib, sum_sub_distrib, sumL r hir.le, sumL' r hir.le,
    sumD r hir.le] at hsum
  -- the constraint at `i`
  have hH := H i hir
  have hyprod : 0 < ∏ j ∈ Ico i r, y j ^ a j := prod_pos fun j _ => pow_pos (hy j) _
  have hlog := Real.log_le_log (mul_pos (by have := hUpos i; linarith) hyprod) hH
  rw [Real.log_mul (by have := hUpos i; positivity) hyprod.ne',
    Real.log_prod (fun j _ => (pow_pos (hy j) _).ne')] at hlog
  have hlog2 : ∑ j ∈ Ico i r, Real.log (y j ^ a j) = ∑ j ∈ Ico i r, (a j : ℝ) * Real.log (y j) :=
    sum_congr rfl fun j _ => Real.log_pow _ _
  rw [hlog2] at hlog
  change Real.log (U i + 1) + _ ≤ Real.log (U r) at hlog
  have hfin1 : Real.log (2 ^ D r - 1) < D r * Real.log 2 := by
    rw [← Real.log_pow]
    exact Real.log_lt_log (hW r) (by linarith)
  have hfin2 : D i * Real.log 2 + Real.log (U i) ≤ Real.log (U i + 1) + Real.log (2 ^ D i - 1) := by
    rw [← Real.log_pow, ← Real.log_mul (by positivity) (hUpos i).ne',
      ← Real.log_mul (by have := hUpos i; positivity) (hW i).ne']
    apply Real.log_le_log (mul_pos (by positivity) (hUpos i))
    nlinarith
  nlinarith

lemma exists_order (f : ℕ → ℝ) : ∀ (N : ℕ) (A : Finset ℕ), A.card = N →
    ∃ p : ℕ → ℕ, Set.InjOn p (range N : Finset ℕ) ∧ (range N).image p = A ∧
      ∀ j, j + 1 < N → f (p (j + 1)) ≤ f (p j) := by
  classical
  intro N
  induction N with
  | zero =>
    intro A hA
    refine ⟨id, by simp, ?_, by simp⟩
    rw [card_eq_zero.mp hA]; simp
  | succ N ih =>
    intro A hA
    obtain ⟨x, hx, hmin⟩ := A.exists_min_image f (card_pos.mp (by omega))
    obtain ⟨p, hp1, hp2, hp3⟩ := ih (A.erase x) (by rw [card_erase_of_mem hx, hA]; rfl)
    have hval : ∀ j, j < N → Function.update p N x j = p j := fun j hj =>
      Function.update_of_ne (by omega) _ _
    have hN : Function.update p N x N = x := Function.update_self _ _ _
    have hmemp : ∀ j, j < N → p j ∈ A.erase x := by
      intro j hj
      rw [← hp2]; exact mem_image_of_mem _ (mem_range.mpr hj)
    refine ⟨Function.update p N x, ?_, ?_, ?_⟩
    · intro i hi j hj hij
      have hi' := mem_range.mp (mem_coe.mp hi)
      have hj' := mem_range.mp (mem_coe.mp hj)
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi' with h1 | h1 <;>
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj' with h2 | h2
      · rw [hval i h1, hval j h2] at hij
        exact hp1 (mem_coe.mpr (mem_range.mpr h1)) (mem_coe.mpr (mem_range.mpr h2)) hij
      · subst h2
        rw [hval i h1, hN] at hij
        exact absurd hij (mem_erase.mp (hmemp i h1)).1
      · subst h1
        rw [hval j h2, hN] at hij
        exact absurd hij.symm (mem_erase.mp (hmemp j h2)).1
      · rw [h1, h2]
    · ext z
      rw [mem_image]
      constructor
      · rintro ⟨j, hj, rfl⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp (mem_range.mp hj) with h | h
        · rw [hval j h]; exact mem_of_mem_erase (hmemp j h)
        · rw [h, hN]; exact hx
      · intro hz
        by_cases hzx : z = x
        · exact ⟨N, by simp, by rw [hN, hzx]⟩
        · have : z ∈ (range N).image p := by rw [hp2]; exact mem_erase.mpr ⟨hzx, hz⟩
          obtain ⟨j, hj, rfl⟩ := mem_image.mp this
          have hj' := mem_range.mp hj
          exact ⟨j, mem_range.mpr (by omega), hval j hj'⟩
    · intro j hj
      rw [hval j (by omega)]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | h
      · rw [hval (j + 1) h]; exact hp3 j h
      · rw [h, hN]; exact hmin _ (mem_of_mem_erase (hmemp j (by omega)))

lemma sum_div_prod (A : Finset ℕ) (f : ℕ → ℕ) (hA : ∀ p ∈ A, p.Prime) :
    ∑ d ∈ (∏ p ∈ A, p ^ f p).divisors, d = ∏ p ∈ A, ∑ t ∈ range (f p + 1), p ^ t := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | insert q A hq ih =>
    have hqp := hA q (mem_insert_self _ _)
    have hcop : Nat.Coprime (q ^ f q) (∏ p ∈ A, p ^ f p) := by
      apply Nat.Coprime.prod_right
      intro p hp
      apply Nat.Coprime.pow
      rw [Nat.coprime_primes hqp (hA p (mem_insert_of_mem hp))]
      rintro rfl
      exact hq hp
    rw [prod_insert hq, prod_insert hq, hcop.sum_divisors_mul,
      ih (fun p hp => hA p (mem_insert_of_mem hp)), Nat.sum_divisors_prime_pow hqp]

theorem final (n : ℕ) (hn : 0 < n) (S : Finset ℕ) (hS : S ⊆ n.properDivisors) (hsum : S.sum id = n)
    (hprim : ∀ d ∈ n.properDivisors, ∀ T ⊆ d.properDivisors, 0 < d → T.sum id ≠ d) :
    ∑ d ∈ n.divisors, d < 2 ^ n.divisors.card := by
  classical
  set f := n.factorization with hf
  obtain ⟨p, hinj, himg, hord⟩ := exists_order (fun q => (f q : ℝ) / E (f q) q) _ n.primeFactors rfl
  set r := n.primeFactors.card with hr
  have hmem : ∀ j, j < r → p j ∈ n.primeFactors := by
    intro j hj
    rw [← himg]; exact mem_image_of_mem _ (mem_range.mpr hj)
  let q : ℕ → ℕ := fun j => if j < r then p j else 2
  let a : ℕ → ℕ := fun j => if j < r then f (p j) else 1
  have hq : ∀ j, j < r → q j = p j := fun j hj => if_pos hj
  have haq : ∀ j, j < r → a j = f (p j) := fun j hj => if_pos hj
  have hqpos : ∀ j, 0 < q j := by
    intro j
    by_cases hj : j < r
    · rw [hq j hj]; exact (Nat.prime_of_mem_primeFactors (hmem j hj)).pos
    · simp [q, hj]
  have hapos : ∀ j, 1 ≤ a j := by
    intro j
    by_cases hj : j < r
    · rw [haq j hj]
      have := hmem j hj
      rw [← Nat.support_factorization, Finsupp.mem_support_iff] at this
      exact Nat.one_le_iff_ne_zero.mpr this
    · simp [a, hj]
  have hscast : ∀ j, s (a j) (q j : ℝ) = ((∑ t ∈ range (a j + 1), q j ^ t : ℕ) : ℝ) := by
    intro j; unfold s; push_cast; rfl
  -- partial products
  have hprodimg : ∀ (B : Finset ℕ), B ⊆ range r → ∀ g : ℕ → ℕ,
      ∏ x ∈ B.image p, g x = ∏ j ∈ B, g (p j) := by
    intro B hB g
    exact prod_image fun i hi j hj hij => hinj (mem_coe.mpr (hB hi)) (mem_coe.mpr (hB hj)) hij
  have hprimes : ∀ (B : Finset ℕ), B ⊆ range r → ∀ x ∈ B.image p, x.Prime := by
    intro B hB x hx
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
    exact Nat.prime_of_mem_primeFactors (hmem j (mem_range.mp (hB hj)))
  have hσ : ∀ i, i ≤ r → ∑ d ∈ (∏ j ∈ range i, q j ^ a j).divisors, d =
      ∏ j ∈ range i, ∑ t ∈ range (a j + 1), q j ^ t := by
    intro i hi
    have hsub : range i ⊆ range r := range_subset_range.mpr hi
    have h := sum_div_prod ((range i).image p) f (hprimes _ hsub)
    rw [hprodimg _ hsub, hprodimg _ hsub] at h
    have e1 : ∏ j ∈ range i, q j ^ a j = ∏ j ∈ range i, p j ^ f (p j) :=
      prod_congr rfl fun j hj => by
        have : j < r := mem_range.mp (hsub hj)
        rw [hq j this, haq j this]
    have e2 : ∏ j ∈ range i, ∑ t ∈ range (a j + 1), q j ^ t =
        ∏ j ∈ range i, ∑ t ∈ range (f (p j) + 1), p j ^ t :=
      prod_congr rfl fun j hj => by
        have : j < r := mem_range.mp (hsub hj)
        rw [hq j this, haq j this]
    rw [e1, e2, h]
  have hnprod : ∏ j ∈ range r, q j ^ a j = n := by
    have h := Nat.prod_factorization_pow_eq_self hn.ne'
    rw [Finsupp.prod, Nat.support_factorization, ← himg, hprodimg _ (Subset.refl _)] at h
    rw [← h]
    exact prod_congr rfl fun j hj => by
      rw [hq j (mem_range.mp hj), haq j (mem_range.mp hj)]
  have hcard : n.divisors.card = ∏ j ∈ range r, (a j + 1) := by
    rw [Nat.card_divisors hn.ne', ← himg, hprodimg _ (Subset.refl _)]
    exact prod_congr rfl fun j hj => by rw [haq j (mem_range.mp hj)]
  have hmain := main_real r (fun j => (q j : ℝ)) a (fun j => by exact_mod_cast hqpos j) hapos
    (by
      intro j hj
      have h := hord j hj
      rw [← hq j (by omega), ← hq (j + 1) hj] at h
      have e1 : f (q j) = a j := by rw [hq j (by omega), haq j (by omega)]
      have e2 : f (q (j + 1)) = a (j + 1) := by rw [hq _ hj, haq _ hj]
      simp only [e1, e2] at h
      exact h)
    (by
      intro i hi
      set m := ∏ j ∈ range i, q j ^ a j with hm
      set k := ∏ j ∈ Ico i r, q j ^ a j with hk
      have hmpos : 0 < m := prod_pos fun j _ => pow_pos (hqpos j) _
      have hkpos : 0 < k := prod_pos fun j _ => pow_pos (hqpos j) _
      have hmk : m * k = n := by
        rw [hm, hk, prod_range_mul_prod_Ico _ hi.le, hnprod]
      have hk1 : 1 < k := by
        have hdvd : q i ^ a i ∣ k := dvd_prod_of_mem _ (mem_Ico.mpr ⟨le_refl i, hi⟩)
        have h2 : 2 ≤ q i := by
          rw [hq i hi]; exact (Nat.prime_of_mem_primeFactors (hmem i hi)).two_le
        have h3 : q i ≤ q i ^ a i := Nat.le_self_pow (by have := hapos i; omega) _
        have := Nat.le_of_dvd hkpos hdvd
        omega
      have hmn : m ∈ n.properDivisors := by
        rw [Nat.mem_properDivisors]
        refine ⟨⟨k, hmk.symm⟩, ?_⟩
        rw [← hmk]
        exact (Nat.lt_mul_iff_one_lt_right hmpos).mpr hk1
      have h := split m k hmpos hkpos S (by rw [hmk]; exact hS) (by rw [hmk]; exact hsum)
        (fun T hT => hprim m hmn T hT hmpos)
      rw [hmk, ← hnprod, hσ r le_rfl, hm, hσ i hi.le] at h
      have h' : ((k * (∏ j ∈ range i, ∑ t ∈ range (a j + 1), q j ^ t + 1) : ℕ) : ℝ) ≤
          ((∏ j ∈ range r, ∑ t ∈ range (a j + 1), q j ^ t : ℕ) : ℝ) := by exact_mod_cast h
      simp only [hscast]
      push_cast [hk] at h' ⊢
      linarith)
  simp only [hscast] at hmain
  have hσn := hσ r le_rfl
  rw [hnprod] at hσn
  rw [hσn, hcard]
  exact_mod_cast hmain

end OMA145

theorem OMA.root : type_of% @OMA.S_mo_145144.main := by
  intro n hn
  obtain ⟨⟨hpos, S, hS, hsum⟩, hprim⟩ := hn
  rw [ArithmeticFunction.sigma_one_apply]
  exact OMA145.final n hpos S hS hsum
    (fun d hd T hT h0 h => hprim d hd ⟨h0, T, hT, h⟩)

theorem OMA.solution : OMA.R_mo_145144_R1.H1 :=
  fun n hn _ _ _ _ => OMA.root n hn
