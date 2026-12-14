import OMAReductions.R_oeis_a372485_R1



open Filter Finset
open scoped Topology

namespace OMA.A372485Proof

/-! The binomial recurrence gives the geometric series for the probability of a unique
maximum. The first two differences have uniform limits after rescaling on each dyadic
interval. Rational Taylor bounds determine the signs of these limits, and reduction modulo
two rules out an equality of consecutive probabilities. -/

open OMA.S_oeis_a372485

private lemma ptab_length (n : ℕ) : (ptab n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ptab, ih]

private lemma p_eq_next (n : ℕ) : p n = next (ptab n) := by
  unfold p
  rw [ptab, List.getD_append_right _ _ _ _ (by simp [ptab_length]), ptab_length]
  simp

private lemma ptab_get (k n : ℕ) (h : k < n) : (ptab n).getD k 0 = p k := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h' : k < n
    · rw [ptab, List.getD_append _ _ _ _ (by simpa [ptab_length]), ih h']
    · have : n = k := by omega
      subst n
      rfl

private lemma p_zero : p 0 = 0 := by decide

private lemma p_one : p 1 = 1 := by decide

private lemma p_recurrence (n : ℕ) (hn : 2 ≤ n) :
    p n * ((2 : ℚ) ^ n - 1) = ∑ k ∈ range n, (n.choose k : ℚ) * p k := by
  have hpow : (1 : ℚ) < 2 ^ n := one_lt_pow₀ (by norm_num) (by omega)
  have hnz : (2 : ℚ) ^ n ≠ 0 := ne_of_gt (zero_lt_one.trans hpow)
  have hden : (1 : ℚ) - 1 / 2 ^ n ≠ 0 := by
    have := (div_lt_iff₀ (zero_lt_one.trans hpow)).2 (by simpa using hpow : (1 : ℚ) < 1 * 2 ^ n)
    linarith
  rw [p_eq_next, next, ptab_length, if_neg (by omega), if_neg (by omega)]
  simp_rw [div_eq_mul_inv, ← sum_mul]
  rw [show (2 : ℚ) ^ n - 1 = 2 ^ n * (1 - (2 ^ n)⁻¹) by field_simp]
  field_simp
  rw [mul_div_cancel_right₀ _ (sub_ne_zero.mpr hpow.ne')]
  apply sum_congr rfl
  intro k hk
  rw [ptab_get k n (mem_range.mp hk)]

private lemma sum_choose_weighted {R : Type*} [CommSemiring R] (n : ℕ) (y : R) :
    ∑ k ∈ range (n + 1), (n.choose k : R) * k * y ^ (k - 1) =
      (n : R) * (y + 1) ^ (n - 1) := by
  cases n with
  | zero => simp
  | succ n =>
    rw [sum_range_succ']
    simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero, Nat.add_sub_cancel]
    rw [add_pow, mul_sum]
    apply sum_congr rfl
    intro k hk
    have hh := congrArg (fun i : ℕ => (i : R)) (Nat.add_one_mul_choose_eq n k)
    push_cast at hh
    push_cast
    rw [hh.symm]
    ring

private def kernel (n : ℕ) (x : ℝ) : ℝ := n * x * (1 - x) ^ (n - 1)

private lemma kernel_binomial (n : ℕ) (x : ℝ) :
    ∑ k ∈ range (n + 1), (n.choose k : ℝ) * kernel k x =
      (2 : ℝ) ^ n * kernel n (x / 2) := by
  calc
    _ = (∑ k ∈ range (n + 1), (n.choose k : ℝ) * k * (1 - x) ^ (k - 1)) * x := by
      rw [sum_mul]
      apply sum_congr rfl
      intro k hk
      unfold kernel
      ring
    _ = _ := by
      rw [sum_choose_weighted]
      cases n with
      | zero => simp [kernel]
      | succ n =>
        simp only [kernel, Nat.add_sub_cancel, pow_succ (2 : ℝ)]
        rw [show 1 - x + 1 = 2 * (1 - x / 2) by ring, mul_pow]
        ring

private noncomputable def geom (j : ℕ) : ℝ := (1 / 2 : ℝ) ^ j

private lemma geom_pos (j : ℕ) : 0 < geom j := by unfold geom; positivity

private lemma geom_le_one (j : ℕ) : geom j ≤ 1 := by
  exact pow_le_one₀ (by norm_num) (by norm_num)

private lemma geom_succ (j : ℕ) : geom (j + 1) = geom j / 2 := by
  rw [geom, pow_succ, ← geom]
  ring

private lemma summable_kernel (n : ℕ) : Summable (fun j => kernel n (geom j)) := by
  have hg : Summable geom := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  apply (hg.mul_left (n : ℝ)).of_nonneg_of_le
  · intro i
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (geom_pos i).le) (pow_nonneg (sub_nonneg.mpr (geom_le_one i)) _)
  · intro i
    exact mul_le_of_le_one_right (mul_nonneg (Nat.cast_nonneg _) (geom_pos i).le) (pow_le_one₀
      (sub_nonneg.mpr (geom_le_one i)) (sub_le_self _ (geom_pos i).le))

private noncomputable def q (n : ℕ) : ℝ := (∑' j : ℕ, kernel n (geom j)) / 2

private lemma q_zero : q 0 = 0 := by simp [q, kernel]

private lemma q_one : q 1 = 1 := by
  simp only [q, kernel, Nat.cast_one, one_mul, Nat.reduceSub, pow_zero, mul_one, geom]
  rw [tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)]
  norm_num

private lemma q_recurrence (n : ℕ) (hn : 2 ≤ n) :
    q n * ((2 : ℝ) ^ n - 1) = ∑ k ∈ range n, (n.choose k : ℝ) * q k := by
  have hshift : (∑' j, kernel n (geom (j + 1))) = ∑' j, kernel n (geom j) := by
    have hh := (summable_kernel n).tsum_eq_zero_add
    have hz : kernel n (geom 0) = 0 := by
      simp [kernel, geom, zero_pow (by omega : n - 1 ≠ 0)]
    rwa [hz, zero_add, eq_comm] at hh
  have hraw : (∑ k ∈ range (n + 1), (n.choose k : ℝ) * ∑' j, kernel k (geom j)) =
      (2 : ℝ) ^ n * ∑' j, kernel n (geom j) := by
    simp_rw [← tsum_mul_left]
    rw [← Summable.tsum_finsetSum]
    · simp_rw [kernel_binomial, ← geom_succ]
      rw [tsum_mul_left, tsum_mul_left, hshift]
    · intro k hk
      exact (summable_kernel _).mul_left _
  have heq : (∑ k ∈ range (n + 1), (n.choose k : ℝ) * q k) = (2 : ℝ) ^ n * q n := by
    simp_rw [q, ← mul_div_assoc, ← sum_div, hraw]
  rw [sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul] at heq
  linarith

private lemma p_eq_q (n : ℕ) : (p n : ℝ) = q n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain rfl | rfl | hn := (show n = 0 ∨ n = 1 ∨ 2 ≤ n by omega)
    · simp [p_zero, q_zero]
    · simp [p_one, q_one]
    · have hp := congrArg (fun x : ℚ => (x : ℝ)) (p_recurrence n hn)
      push_cast at hp
      have hs : (∑ k ∈ range n, (n.choose k : ℝ) * (p k : ℝ)) =
          ∑ k ∈ range n, (n.choose k : ℝ) * q k := by
        apply sum_congr rfl
        intro k hk
        rw [ih k (mem_range.mp hk)]
      rw [hs, ← q_recurrence n hn] at hp
      exact mul_right_cancel₀ (sub_ne_zero.mpr
        (one_lt_pow₀ (by norm_num : (1 : ℝ) < 2) (by omega : n ≠ 0)).ne') hp

private def Rep (q : ℚ) (r : ZMod 2) : Prop :=
  ∃ z d : ℤ, (d : ZMod 2) = 1 ∧ (z : ZMod 2) = r ∧ q * (d : ℚ) = z

private lemma Rep.add {x y : ℚ} {i j : ZMod 2} (hx : Rep x i) (hy : Rep y j) :
    Rep (x + y) (i + j) := by
  obtain ⟨z,d,hd,hz,hx⟩ := hx
  obtain ⟨w,e,he,hw,hy⟩ := hy
  refine ⟨z * e + w * d, d * e, ?_, ?_, ?_⟩
  · push_cast
    simp [hd, he]
  · push_cast
    simp [hd, he, hz, hw]
  · push_cast
    linear_combination (e : ℚ) * hx + (d : ℚ) * hy

private lemma Rep.nat_mul {x : ℚ} {i : ZMod 2} (hx : Rep x i) (k : ℕ) :
    Rep ((k : ℚ) * x) ((k : ZMod 2) * i) := by
  obtain ⟨z,d,hd,hz,hx⟩ := hx
  refine ⟨(k : ℤ) * z, d, hd, ?_, ?_⟩
  · push_cast
    rw [hz]
  · push_cast
    linear_combination (k : ℚ) * hx

private lemma Rep.sum {ι : Type*} (s : Finset ι) (x : ι → ℚ) (r : ι → ZMod 2)
    (h : ∀ j ∈ s, Rep (x j) (r j)) : Rep (∑ j ∈ s, x j) (∑ j ∈ s, r j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (show Rep 0 0 from ⟨0, 1, by norm_num, by norm_num, by norm_num⟩)
  | @insert j s hj ih =>
    rw [sum_insert hj, sum_insert hj]
    exact (h j (mem_insert_self ..)).add (ih fun k hk => h k (mem_insert_of_mem hk))

private lemma Rep.unique {x : ℚ} {i j : ZMod 2} (hx : Rep x i) (hy : Rep x j) : i = j := by
  obtain ⟨z,d,hd,hz,hx⟩ := hx
  obtain ⟨w,e,he,hw,hy⟩ := hy
  have hh : z * e = w * d := by
    exact_mod_cast (show (z : ℚ) * (e : ℚ) = (w : ℚ) * (d : ℚ) by
      linear_combination -(e : ℚ) * hx + (d : ℚ) * hy)
  have hh' := congrArg (fun v : ℤ => (v : ZMod 2)) hh
  push_cast at hh'
  simpa only [hd, he, hz, hw, mul_one] using hh'

private lemma two_zero : (2 : ZMod 2) = 0 := by decide

private lemma p_rep (n : ℕ) : Rep (p n) (n : ZMod 2) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain rfl | rfl | hn := (show n = 0 ∨ n = 1 ∨ 2 ≤ n by omega)
    · exact ⟨0, 1, by norm_num, by norm_num, by simp [p_zero]⟩
    · exact ⟨1, 1, by norm_num, by norm_num, by simp [p_one]⟩
    · obtain ⟨z,d,hd,hz,hs⟩ := Rep.sum (range n) (fun k => (n.choose k : ℚ) * p k)
        (fun k => (n.choose k : ZMod 2) * k)
        (fun k hk => (ih k (mem_range.mp hk)).nat_mul (n.choose k))
      have hw := sum_choose_weighted n (1 : ZMod 2)
      simp only [one_pow, mul_one, sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul] at hw
      rw [show (1 : ZMod 2) + 1 = 2 by decide, two_zero, zero_pow (by omega), mul_zero,
        ← eq_neg_iff_add_eq_zero, ZMod.neg_eq_self_mod_two] at hw
      refine ⟨z, (((2 : ℤ) ^ n - 1) * d), ?_, hz.trans hw, ?_⟩
      · push_cast
        rw [two_zero, zero_pow (by omega), zero_sub, hd, mul_one]
        decide
      · push_cast
        rw [← mul_assoc, p_recurrence n hn]
        exact hs

private lemma p_adjacent_ne (n : ℕ) : p (n + 1) ≠ p n := by
  intro h
  have hi := (p_rep (n + 1)).unique (h.symm ▸ p_rep n)
  rw [Nat.cast_succ, add_eq_left] at hi
  exact one_ne_zero hi

private lemma dyadic_ratio {P : ℕ → Prop} (M : ℕ) (b : ℕ → ℕ) (c : ℝ)
    (hc : 0 < c)
    (hblock : ∀ m, P (b m) ∧ 2 ^ (M + m) ≤ b m ∧ b m < 2 ^ (M + m + 1))
    (hunique : ∀ m n, P n → 2 ^ (M + m) ≤ n → n < 2 ^ (M + m + 1) → n = b m)
    (hlim : Tendsto (fun m => (b m : ℝ) / (2 : ℝ) ^ (M + m)) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => (Nat.nth P n : ℝ) / Nat.nth P (n - 1)) atTop (𝓝 2) := by
  classical
  have hmono : StrictMono b := strictMono_nat_of_lt_succ fun m =>
    (hblock m).2.2.trans_le (by simpa [Nat.add_assoc] using (hblock (m + 1)).2.1)
  have hinf : (Set.ofPred P).Infinite :=
    (Set.infinite_range_of_injective hmono.injective).mono (by
      rintro _ ⟨m, rfl⟩
      exact (hblock m).1)
  have hgap (m n : ℕ) (hl : b m < n) (hr : n < b (m + 1)) : ¬ P n := by
    intro hn
    by_cases ht : n < 2 ^ (M + m + 1)
    · have := hunique m n hn ((hblock m).2.1.trans hl.le) ht
      omega
    · have := hunique (m + 1) n hn (by simpa [Nat.add_assoc] using le_of_not_gt ht)
        (hr.trans (hblock (m + 1)).2.2)
      omega
  let K := Nat.count P (b 0)
  have hb (m : ℕ) : Nat.nth P (K + m) = b m := by
    induction m with
    | zero => simpa [K] using Nat.nth_count (hblock 0).1
    | succ m ih =>
      have hl : b m < Nat.nth P (K + (m + 1)) := by
        rw [← ih]
        exact Nat.nth_strictMono hinf (by omega)
      have hle : Nat.nth P (K + (m + 1)) ≤ b (m + 1) := by
        apply (Nat.isLeast_nth_of_infinite hinf _).2
        refine ⟨(hblock _).1, fun k hk => ?_⟩
        calc
          Nat.nth P k ≤ Nat.nth P (K + m) := Nat.nth_monotone hinf (by omega)
          _ < b (m + 1) := ih ▸ hmono (Nat.lt_succ_self m)
      by_contra! hne
      exact hgap m _ hl (lt_of_le_of_ne hle hne) (Nat.nth_mem_of_infinite hinf _)
  have hratio : Tendsto (fun m => (b (m + 1) : ℝ) / b m) atTop (𝓝 2) := by
    have hs := hlim.comp (tendsto_add_atTop_nat 1)
    have hh := (hs.div hlim hc.ne').const_mul (2 : ℝ)
    rw [div_self hc.ne', mul_one] at hh
    apply hh.congr
    intro m
    dsimp
    have hb0 : (b m : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt ((Nat.two_pow_pos _).trans_le (hblock m).2.1))
    rw [show M + (m + 1) = (M + m) + 1 by omega, pow_succ]
    field_simp
  rw [← tendsto_add_atTop_iff_nat (K + 1)]
  apply hratio.congr
  intro m
  rw [show m + (K + 1) = K + (m + 1) by omega, show K + (m + 1) - 1 = K + m by omega]
  rw [hb, hb]

private noncomputable def dy (j : ℤ) : ℝ := (1 / 2 : ℝ) ^ j

private lemma dy_pos (j : ℤ) : 0 < dy j := zpow_pos (by norm_num) _

private noncomputable def decay (h t y : ℝ) : ℝ :=
  if h = 0 then Real.exp (-t * y)
  else if |h| * y < 1 then (1 - |h| * y) ^ ((t - |h|) / |h|) else 0

private noncomputable def coeff (r : ℕ) (h t y : ℝ) : ℝ :=
  (-1) ^ (r + 1) * y ^ r * (r - (t + r * |h|) * y)

private noncomputable def term (r : ℕ) (z : ℝ × ℝ) (j : ℤ) : ℝ :=
  coeff r z.1 z.2 (dy j) * decay z.1 z.2 (dy j)

private noncomputable def scaled (r : ℕ) (h t : ℝ) : ℝ :=
  ∑' j : ℤ, term r (h, t) j

private noncomputable def profile (r : ℕ) (t : ℝ) : ℝ := scaled r 0 t

private lemma decay_continuous (y t : ℝ) : ContinuousAt (fun z : ℝ × ℝ => decay z.1 z.2 y) (0,t) := by
  have hd : HasDerivAt (fun h : ℝ => Real.log (1 - h * y)) (-y) 0 := by
    have hinner : HasDerivAt (fun h : ℝ => 1 - h * y) (-y) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const y).const_sub 1
    have hlog : HasDerivAt Real.log 1 (1 - (0 : ℝ) * y) := by
      simpa using Real.hasDerivAt_log (show (1 : ℝ) ≠ 0 by norm_num)
    simpa [Function.comp_def] using hlog.comp 0 hinner
  let g := Function.update (fun h : ℝ => Real.log (1 - h * y) / h) 0 (-y)
  have hg : ContinuousAt g 0 := by
    simpa [g] using hd.continuousAt_div
  have he : ContinuousAt (fun z : ℝ × ℝ => Real.exp ((z.2 - |z.1|) * g |z.1|)) (0,t) := by
    apply Real.continuous_exp.continuousAt.comp'
    exact (continuousAt_snd.sub continuousAt_fst.abs).mul
      (hg.comp_of_eq (show ContinuousAt (fun z : ℝ × ℝ => |z.1|) (0,t) by fun_prop) (by simp))
  have hmem : ∀ᶠ z : ℝ × ℝ in 𝓝 (0,t), |z.1| * y < 1 := by
    exact (show ContinuousAt (fun z : ℝ × ℝ => |z.1| * y) (0,t) by fun_prop).eventually
      (gt_mem_nhds (by simp : |(0 : ℝ)| * y < 1))
  have heq : (fun z : ℝ × ℝ => Real.exp ((z.2 - |z.1|) * g |z.1|)) =ᶠ[𝓝 (0,t)]
      fun z => decay z.1 z.2 y := by
    filter_upwards [hmem] with z hz
    by_cases h : z.1 = 0
    · simp [decay, h, g, mul_neg, neg_mul]
    · rw [decay, if_neg h, if_pos hz, Real.rpow_def_of_pos (sub_pos.mpr hz)]
      have ha : |z.1| ≠ 0 := abs_ne_zero.mpr h
      dsimp only [g]
      rw [Function.update_of_ne ha]
      congr 1
      ring
  exact he.congr heq

private lemma decay_bound {h t y : ℝ} (hy : 0 < y) (ht : 1 / 2 ≤ t - |h|) :
    0 ≤ decay h t y ∧ decay h t y ≤ Real.exp (-(y / 2)) := by
  by_cases h0 : h = 0
  · subst h
    simp only [abs_zero, sub_zero] at ht
    rw [decay, if_pos rfl]
    exact ⟨Real.exp_nonneg _, Real.exp_le_exp.mpr (by nlinarith)⟩
  rw [decay, if_neg h0]
  split_ifs with hx
  · have ha : 0 < |h| := abs_pos.mpr h0
    have he : 0 ≤ (t - |h|) / |h| := div_nonneg (by linarith) ha.le
    have hbase : 0 ≤ 1 - |h| * y := sub_nonneg.mpr hx.le
    refine ⟨Real.rpow_nonneg hbase _, ?_⟩
    calc
      _ ≤ Real.exp (-(|h| * y)) ^ ((t - |h|) / |h|) :=
        Real.rpow_le_rpow hbase (Real.one_sub_le_exp_neg _) he
      _ = Real.exp (-(t - |h|) * y) := by
        rw [← Real.exp_mul]
        congr 1
        field_simp
      _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith)
  · exact ⟨le_rfl, Real.exp_nonneg _⟩

private noncomputable def envelope (j : ℤ) : ℝ := 50000 * geom j.natAbs

private lemma envelope_summable : Summable envelope := by
  rw [summable_int_iff_summable_nat_and_neg]
  have h : Summable (fun j : ℕ => 50000 * geom j) :=
    (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2)
      (by norm_num : (1 / 2 : ℝ) < 1)).mul_left _
  simpa [envelope] using And.intro h h

private lemma bound_term {r : ℕ} (hr : 1 ≤ r ∧ r ≤ 2) {h t : ℝ}
    (hb : 1 / 2 ≤ t - |h|) (ht : t + 2 * |h| ≤ 4) (j : ℤ) :
    ‖term r (h,t) j‖ ≤ envelope j := by
  let y := dy j
  have hy : 0 < y := dy_pos _
  have hd := decay_bound hy hb
  have hs : 0 ≤ t + (r : ℝ) * |h| ∧ t + (r : ℝ) * |h| ≤ 4 := by
    constructor
    · have : 0 ≤ (r : ℝ) * |h| := by positivity
      linarith [abs_nonneg h]
    · have hr' : (r : ℝ) ≤ 2 := by exact_mod_cast hr.2
      nlinarith [mul_nonneg (sub_nonneg.mpr hr') (abs_nonneg h)]
  have hc : |(r : ℝ) - (t + (r : ℝ) * |h|) * y| ≤ 2 + 4 * y := by
    have hr' : (r : ℝ) ≤ 2 := by exact_mod_cast hr.2
    rw [abs_le]
    constructor <;> nlinarith [mul_nonneg hs.1 hy.le,
      mul_nonneg (sub_nonneg.mpr hs.2) hy.le, Nat.cast_nonneg (α := ℝ) r]
  have hh : ‖term r (h,t) j‖ ≤ y ^ r * (2 + 4 * y) * Real.exp (-(y / 2)) := by
    simp only [term, coeff, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    change |y| ^ r * |↑r - (t + ↑r * |h|) * y| * |decay h t y| ≤ _
    rw [abs_of_pos hy, abs_of_nonneg hd.1]
    exact mul_le_mul (by gcongr) hd.2 hd.1 (by positivity)
  apply hh.trans
  rcases j with j | j
  · have hy' : y = geom j := by simp [y, dy, geom]
    have hy1 : y ≤ 1 := hy' ▸ geom_le_one j
    have hp : y ^ r ≤ y := by
      have ⟨hrl,hru⟩ := hr
      interval_cases r <;> nlinarith [mul_nonneg hy.le (sub_nonneg.mpr hy1)]
    have he : Real.exp (-(y / 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hsum : y ^ r * (2 + 4 * y) * Real.exp (-(y / 2)) ≤ y * 6 * 1 := by
      gcongr
      linarith
    simpa [envelope, ← hy'] using hsum.trans (by nlinarith : y * 6 * 1 ≤ 50000 * y)
  · have hy' : geom (j + 1) = y⁻¹ := by
      change _ = ((1 / 2 : ℝ) ^ (Int.negSucc j))⁻¹
      rw [show Int.negSucc j = -((j + 1 : ℕ) : ℤ) by omega, zpow_neg, inv_inv, zpow_natCast]
      rfl
    have hy1 : 1 ≤ y := by
      have := geom_le_one (j + 1)
      rw [hy', inv_le_one_iff₀] at this
      exact this.resolve_left (not_le_of_gt hy)
    have hp : y ^ r ≤ y ^ 2 := by
      exact pow_le_pow_right₀ hy1 hr.2
    have he : Real.exp (-(y / 2)) ≤ 384 / y ^ 4 := by
      have hb' := Real.pow_div_factorial_le_exp (y / 2) (by positivity) 4
      rw [Real.exp_neg]
      apply inv_le_of_inv_le₀ (by positivity)
      rw [inv_div]
      norm_num at hb' ⊢
      rwa [show y ^ 4 / 384 = (y / 2) ^ 4 / 24 by ring]
    have hsum : y ^ r * (2 + 4 * y) * Real.exp (-(y / 2)) ≤ y ^ 2 * (6*y) * (384 / y ^ 4) := by
      gcongr
      linarith
    simp only [envelope, Int.natAbs_negSucc, hy']
    refine hsum.trans ?_
    rw [show y ^ 2 * (6 * y) * (384 / y ^ 4) = 2304 * y⁻¹ by field_simp; ring]
    gcongr
    norm_num

private lemma term_continuous (r : ℕ) (t : ℝ) (j : ℤ) : ContinuousAt (term r · j) (0,t) := by
  have hc : Continuous (fun z : ℝ × ℝ => coeff r z.1 z.2 (dy j)) := by unfold coeff; fun_prop
  exact hc.continuousAt.mul (decay_continuous _ _)

private lemma scaled_continuous {r : ℕ} (hr : 1 ≤ r ∧ r ≤ 2) {t : ℝ}
    (ht : 1 / 2 < t) (ht' : t < 4) :
    ContinuousAt (fun z : ℝ × ℝ => scaled r z.1 z.2) (0,t) := by
  apply tendsto_tsum_of_dominated_convergence envelope_summable (term_continuous r t)
  have hh : ∀ᶠ z : ℝ × ℝ in 𝓝 ((0 : ℝ),t), 1 / 2 < z.2 - |z.1| :=
    (show ContinuousAt (fun z : ℝ × ℝ => z.2 - |z.1|) (0,t) by fun_prop).eventually
      (lt_mem_nhds (by simpa using ht))
  have hh' : ∀ᶠ z : ℝ × ℝ in 𝓝 ((0 : ℝ),t), z.2 + 2 * |z.1| < 4 :=
    (show ContinuousAt (fun z : ℝ × ℝ => z.2 + 2 * |z.1|) (0,t) by fun_prop).eventually
      (gt_mem_nhds (by simpa using ht'))
  filter_upwards [hh, hh'] with z hz hz' j
  exact bound_term hr hz.le hz'.le j

private lemma profile_continuous {r : ℕ} (hr : 1 ≤ r ∧ r ≤ 2) {t : ℝ}
    (ht : 1 / 2 < t) (ht' : t < 4) : ContinuousAt (profile r) t := by
  exact (scaled_continuous hr ht ht').comp' (f := fun t : ℝ => ((0 : ℝ),t)) (by fun_prop)

private lemma geom_tendsto : Tendsto geom atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

private lemma scaled_uniform {r : ℕ} (hr : 1 ≤ r ∧ r ≤ 2) :
    TendstoUniformlyOn (fun m t => scaled r (geom m) t) (profile r) atTop (Set.Icc 1 2) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  refine geom_tendsto.eventually (p := fun h => ∀ x ∈ Set.Icc (1 : ℝ) 2,
    dist (profile r x) (scaled r h x) < ε) ?_
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  intro t ht
  have h₁ : 1 / 2 < t := by linarith [ht.1]
  have h₂ : t < 4 := by linarith [ht.2]
  have hc := ((profile_continuous hr h₁ h₂).comp'
    (f := fun z : ℝ × ℝ => z.2) (x := (0,t)) continuousAt_snd).dist
    (scaled_continuous hr h₁ h₂)
  exact hc.eventually (gt_mem_nhds (by simpa [profile] using hε))

private noncomputable def D (n : ℕ) : ℝ := 2 * ((p (n + 1) : ℝ) - (p n : ℝ))

private lemma D_ne_zero (n : ℕ) : D n ≠ 0 := by
  unfold D
  exact mul_ne_zero (by norm_num) (sub_ne_zero.mpr (by exact_mod_cast p_adjacent_ne n))

private lemma loc_iff (n : ℕ) (hn : 1 ≤ n) :
    IsLoc n ↔ D (n - 1) < 0 ∧ 0 < D n := by
  have hn' : n - 1 + 1 = n := by omega
  simp only [IsLoc, hn, true_and, D, hn', gt_iff_lt]
  norm_cast
  constructor <;> intro h <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩

private lemma term_on_grid (r m n j : ℕ) (hn : 2 ≤ n) :
    term r (geom m, n * geom m) ((j : ℤ) - m) =
      (geom m)⁻¹ ^ r *
        ((-1) ^ (r + 1) * geom j ^ r * ((r : ℝ) - (n + r) * geom j) *
          (1 - geom j) ^ (n - 1)) := by
  have hy : geom m * dy ((j : ℤ) - m) = geom j := by
    simp only [geom, dy, zpow_sub₀ (by norm_num : (1 / 2 : ℝ) ≠ 0), zpow_natCast]
    field_simp
  have hy' : dy ((j : ℤ) - m) = (geom m)⁻¹ * geom j := by
    rw [← hy, ← mul_assoc, inv_mul_cancel₀ (geom_pos m).ne', one_mul]
  have he : ((n : ℝ) * geom m - geom m) / geom m = ((n - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    field_simp [(geom_pos m).ne']
  have hd : decay (geom m) (n * geom m) (dy ((j : ℤ) - m)) = (1 - geom j) ^ (n - 1) := by
    rw [decay, if_neg (geom_pos m).ne', abs_of_pos (geom_pos m), hy, he, Real.rpow_natCast]
    split_ifs with h
    · rfl
    · have heq := le_antisymm (geom_le_one j) (le_of_not_gt h)
      rw [heq, sub_self, zero_pow (by omega)]
  simp only [term, coeff, abs_of_pos (geom_pos m), hd]
  rw [show ((n : ℝ) * geom m + r * geom m) * dy ((j : ℤ) - m) =
    (n + r) * geom j by rw [← add_mul, mul_assoc, hy]]
  rw [hy', mul_pow]
  ring

private lemma grid_tsum (r m n : ℕ) (hn : 2 ≤ n) :
    scaled r (geom m) (n * geom m) = (geom m)⁻¹ ^ r *
      ∑' j : ℕ, (-1) ^ (r + 1) * geom j ^ r * ((r : ℝ) - (n + r) * geom j) *
        (1 - geom j) ^ (n - 1) := by
  let e : ℕ → ℤ := fun j => (j : ℤ) - m
  have h_inj : Function.Injective e := by intro a b h; dsimp [e] at h; omega
  have h_support : Function.support (term r (geom m, n * geom m)) ⊆ Set.range e := by
    intro j hj
    by_contra! hh
    have hjm : j + (m : ℤ) < 0 := by
      by_contra! hh'
      apply hh
      exact ⟨(j + (m : ℤ)).toNat, by dsimp [e]; rw [Int.toNat_of_nonneg hh']; ring⟩
    have hle : 1 ≤ geom m * dy j := by
      rw [geom, dy, ← zpow_natCast, ← zpow_add₀ (by norm_num : (1 / 2 : ℝ) ≠ 0)]
      exact one_le_zpow_of_nonpos₀ (by norm_num) (by norm_num) (by omega)
    have hz : term r (geom m, n * geom m) j = 0 := by
      simp [term, decay, (geom_pos m).ne', abs_of_pos (geom_pos m), not_lt.mpr hle]
    exact hj hz
  rw [scaled, ← h_inj.tsum_eq h_support, ← tsum_mul_left]
  exact tsum_congr (fun j => term_on_grid r m n j hn)

private lemma kernel_diff (n : ℕ) (x : ℝ) (hn : 1 ≤ n) :
    kernel (n + 1) x - kernel n x =
      x * (1 - (n + 1) * x) * (1 - x) ^ (n - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n-1, by omega⟩
  simp only [kernel, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ (1 - x) (k)]
  ring

private lemma kernel_diff_diff (n : ℕ) (x : ℝ) (hn : 1 ≤ n) :
    (kernel (n + 2) x - kernel (n + 1) x) - (kernel (n + 1) x - kernel n x) =
      x ^ 2 * ((n + 2) * x - 2) * (1 - x) ^ (n - 1) := by
  rw [kernel_diff (n + 1) x (by omega), kernel_diff n x hn]
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n-1, by omega⟩
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ (1 - x) (k)]
  ring

private lemma D_tsum (n : ℕ) :
    D n = ∑' j : ℕ, (kernel (n + 1) (geom j) - kernel n (geom j)) := by
  rw [(summable_kernel _).tsum_sub (summable_kernel _)]
  simp only [D, p_eq_q, q]
  ring

private lemma DD_tsum (n : ℕ) :
    D (n + 1) - D n = ∑' j : ℕ, ((kernel (n + 2) (geom j) - kernel (n + 1) (geom j)) -
      (kernel (n + 1) (geom j) - kernel n (geom j))) := by
  rw [((summable_kernel _).sub (summable_kernel _)).tsum_sub
    ((summable_kernel _).sub (summable_kernel _)), D_tsum, D_tsum]

private lemma scaled_D (m n : ℕ) (hn : 2 ≤ n) :
    scaled 1 (geom m) (n * geom m) = (geom m)⁻¹ * D n := by
  rw [grid_tsum 1 m n hn, pow_one, D_tsum]
  congr 1
  apply tsum_congr
  intro j
  rw [kernel_diff _ _ (by omega)]
  ring

private lemma scaled_DD (m n : ℕ) (hn : 2 ≤ n) :
    scaled 2 (geom m) (n * geom m) = (geom m)⁻¹ ^ 2 * (D (n + 1) - D n) := by
  rw [grid_tsum 2 m n hn, DD_tsum]
  congr 1
  apply tsum_congr
  intro j
  rw [kernel_diff_diff _ _ (by omega)]
  ring

private lemma profile_deriv {t : ℝ} (ht : 1 / 2 < t) (ht' : t < 4) :
    HasDerivAt (profile 1) (profile 2 t) t := by
  unfold profile scaled
  apply hasDerivAt_tsum_of_isPreconnected envelope_summable isOpen_Ioo
    (convex_Ioo (1 / 2 : ℝ) 4).isPreconnected (y₀ := t)
    (g := fun j x => term 1 (0,x) j) (g' := fun j x => term 2 (0,x) j) (y := t)
  · intro j x hx
    let y := dy j
    have hE : HasDerivAt (fun x : ℝ => Real.exp (-x * y)) (Real.exp (-x * y) * (-y)) x := by
      apply HasDerivAt.exp
      simpa using ((hasDerivAt_id x).neg.mul_const y)
    have hA : HasDerivAt (fun x : ℝ => y * (1 - x * y)) (y * (-y)) x := by
      exact HasDerivAt.const_mul y (by simpa using ((hasDerivAt_id x).mul_const y).const_sub 1)
    have hfun : (fun z : ℝ => term 1 (0,z) j) =
        (fun z : ℝ => y * (1 - z * y)) * (fun z : ℝ => Real.exp (-z * y)) := by
      funext z
      simp [term, decay, coeff, y]
    have hval : term 2 (0,x) j =
        y * (-y) * Real.exp (-x * y) + y * (1 - x * y) * (Real.exp (-x * y) * (-y)) := by
      norm_num [term, decay, coeff, y]
      ring
    rw [hfun, hval]
    exact hA.mul hE
  · intro j x hx
    exact bound_term (r := 2) (by decide) (by simpa using hx.1.le) (by simpa using hx.2.le) j
  · exact ⟨ht, ht'⟩
  · exact envelope_summable.of_norm_bounded
      (bound_term (r := 1) (by decide) (by simpa using ht.le) (by simpa using ht'.le))
  · exact ⟨ht, ht'⟩

private def expPoly {K : Type*} [DivisionRing K] (N : ℕ) (x : K) : K :=
  ∑ i ∈ range N, x ^ i / i.factorial

private def precision : ℚ := 10000000000000000

private def snap (x : ℚ) : ℚ :=
  max 0 (min 1 ((⌊x * precision⌋ : ℤ) / precision))

private def expApprox (x : ℚ) : ℚ := snap ((snap (expPoly 20 (-x / 64))) ^ (64 : ℕ))

private def dyQ (j : ℤ) : ℚ := (1 / 2 : ℚ) ^ j

private def middle : Finset ℤ :=
  (range 28).map ⟨fun j : ℕ => (j : ℤ) - 5, by intro a b h; change (a : ℤ) - 5 = (b : ℤ) - 5 at h; omega⟩

private lemma middle_eq : middle = Icc (-5) 22 := by
  ext j
  simp only [middle, Finset.mem_map, mem_range, mem_Icc]
  constructor
  · rintro ⟨k,hk,rfl⟩
    change (-5 : ℤ) ≤ (k : ℤ) - 5 ∧ (k : ℤ) - 5 ≤ 22
    omega
  · intro h
    refine ⟨(j+5).toNat, by omega, ?_⟩
    change ((j+5).toNat : ℤ) - 5 = j
    omega

private def center (k : ℕ) : ℚ := (81 + 2 * (k : ℚ)) / 80

/-! On each interval of length 1/40, expand about its midpoint. The exponential at
each midpoint is bounded by a rounded Taylor polynomial followed by a power of 64.
The variation bounds use the sum of the absolute values of the nonconstant monomials
on the interval. -/

private def expRow (c : ℚ) : List ℚ :=
  (List.range 28).map (fun j : ℕ => expApprox (c * dyQ ((j : ℤ)-5)))

private def rowAt (w : List ℚ) (j : ℤ) : ℚ := w[(j+5).toNat]!

private def rowOfInts (w : List ℤ) : List ℚ := w.map (fun z => (z : ℚ) / precision)

private def polyCoeffCore (r : ℕ) (c : ℚ) (i : ℕ) (w : List ℚ) : ℚ :=
  ∑ j ∈ middle,
    let y := dyQ j
    (-1) ^ (r + 1) * y ^ r * rowAt w j *
      ((if i < 16 then (r - c * y) * ((-y) ^ i / i.factorial) else 0) -
        (if i = 0 then 0 else y * ((-y) ^ (i - 1) / (i - 1).factorial)))

private def polyCoeff (r : ℕ) (c : ℚ) (i : ℕ) : ℚ := polyCoeffCore r c i (expRow c)

private def variationCore (r : ℕ) (k : ℕ) (w : List ℚ) : ℚ :=
  ∑ i ∈ range 16, |polyCoeffCore r (center k) (i + 1) w| * (1 / 80 : ℚ) ^ (i + 1)

private def variation (r : ℕ) (k : ℕ) : ℚ := variationCore r k (expRow (center k))

private def CellSigns (k : ℕ) (w : List ℚ) : Prop :=
  (k < 10 → variationCore 1 k w + 1/100000 < -polyCoeffCore 1 (center k) 0 w) ∧
  (8 ≤ k → k < 16 → variationCore 2 k w + 1/100000 < polyCoeffCore 2 (center k) 0 w) ∧
  (14 ≤ k → k < 30 → variationCore 1 k w + 1/100000 < polyCoeffCore 1 (center k) 0 w) ∧
  (28 ≤ k → k < 36 → variationCore 2 k w + 1/100000 < -polyCoeffCore 2 (center k) 0 w) ∧
  (35 ≤ k → variationCore 1 k w + 1/100000 < -polyCoeffCore 1 (center k) 0 w)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma cell_0 : CellSigns 0 (expRow (center 0)) := by
  rw [show expRow (center 0) = rowOfInts [84, 921360083, 3035391380788, 174223746394934, 1319938431878300, 3633095693590096, 6027516647500915,
    7763708294044088, 8811190778801730, 9386794329696233, 9688547016811236, 9843041713216123, 9921210467083170, 9960527328953587,
    9980244149795883, 9990117191402622, 9995057374223860, 9997528381667048, 9998764114462867, 9999382038137582, 9999691014295148,
    9999845505954113, 9999922752678721, 9999961376264720, 9999980688113716, 9999990344052205, 9999995172024891, 9999997586012126] by decide +kernel]
  unfold CellSigns
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma cell_1 : CellSigns 1 (expRow (center 1)) := by
  rw [show expRow (center 1) = rowOfInts [38, 617606133, 2485168271079, 157644164848544, 1255564274931970, 3543394241305875, 5952641633179214,
    7715336436720854, 8783698786229420, 9372138916079594, 9680980795394426, 9839197525913598, 9919272919883591, 9959554668700550,
    9979756845084228, 9989873295034406, 9994935364990780, 9997467361782544, 9998733600702924, 9999366780303098, 9999683385139283,
    9999841691316523, 9999920845344987, 9999960422594151, 9999980211277513, 9999990105633810, 9999995052815668, 9999997526407533] by decide +kernel]
  unfold CellSigns
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma cell_2 : CellSigns 2 (expRow (center 2)) := by
  rw [show expRow (center 2) = rowOfInts [17, 413993771, 2034683690106, 142642339089992, 1194329682667189, 3455907525769737, 5878696731223440,
    7667265960708187, 8756292572035349, 9357506383666166, 9673420482779707, 9835354839953509, 9917335751074218, 9958582103429255,
    9979269564166129, 9989629404620609, 9994813357247139, 9997406342270542, 9998703087036118, 9999351522491852, 9999675755989211,
    9999837876680366, 9999918938011612, 9999959468923671, 9999979734441269, 9999989867215485, 9999994933606447, 9999997466802875] by decide +kernel]
  unfold CellSigns
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma cell_3 : CellSigns 3 (expRow (center 3)) := by
  rw [show expRow (center 3) = rowOfInts [7, 277508324, 1665858109876, 129068125804798, 1136081536707636, 3370580864936523, 5805670387592223,
    7619494988247061, 8728971868580532, 9342896696731948, 9665866074352517, 9831513654749461, 9915398960581170, 9957609633130428,
    9978782307040491, 9989385520161084, 9994691350992790, 9997345323130912, 9998672573462385, 9999336264703971, 9999668126844997,
    9999834062045705, 9999917030678659, 9999958515253280, 9999979257605112, 9999989628797166, 9999994814397227, 9999997407198282] by decide +kernel]
  unfold CellSigns
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma cell_4 : CellSigns 4 (expRow (center 4)) := by
  rw [show expRow (center 4) = rowOfInts [3, 186019392, 1363889264820, 116785669703953, 1080674186348286, 3287360926865626, 5733551191770787,
    7572021653277800, 8701736409060992, 9328309819608774, 9658317565502146, 9827673969715354, 9913462548330583, 9956637257794734,
    9978295073706086, 9989141641655749, 9994569346227843, 9997284304363780, 9998642059981789, 9999321006939329, 9999660497706577,
    9999830247412476, 9999915123346000, 9999957561582916, 9999978780768913, 9999989390378852, 9999994695188009, 9999997347593626] by decide +kernel]
  unfold CellSigns
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma cell_5 : CellSigns 5 (expRow (center 5)) := by
  rw [show expRow (center 5) = rowOfInts [1, 124692527, 1116658084901, 105672043838526, 1027969084352859, 3206195696386698, 5662327874988067,
    7524844101367185, 8674585927505208, 9313745716684105, 9650774951621300, 9823835784265379, 9911526514248606, 9955664977412901,
    9977807864161755, 9988897769104333, 9994447342952153, 9997223285969014, 9998611546594330, 9999305749197924, 9999652868573950,
    9999826432780680, 9999913216013763, 9999956607912704, 9999978303932800, 9999989151960480, 9999994575978792, 9999997287988970] by decide +kernel]
  unfold CellSigns
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma cell_6 : CellSigns 6 (expRow (center 6)) := by
  rw [show expRow (center 6) = rowOfInts [0, 83583901, 914242314781, 95616019305434, 977834440513499, 3127034442588532, 5591989308455905,
    7477960489636114, 8647520158771576, 9299204352401124, 9643238228106280, 9819999097813766, 9909590858261341, 9954692791975723,
    9977320678406464, 9988653902506817, 9994325341165764, 9997162267946677, 9998581033300006, 9999290491479884, 9999645239447181,
    9999822618150380, 9999911308681820, 9999955654242583, 9999977827096709, 9999988913542177, 9999994456769512, 9999997228384378] by decide +kernel]
  unfold CellSigns
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma cell_7 : CellSigns 7 (expRow (center 7)) := by
  rw [show expRow (center 7) = rowOfInts [0, 56027964, 748518298877, 86516952031206, 930144892106634, 3049827687110582, 5522524501630191,
    7431368986687567, 8620538838545708, 9284685691258348, 9635707390357108, 9816163909775100, 9907655580294966, 9953720701473868,
    9976833516438922, 9988410041862928, 9994203340868595, 9997101250296767, 9998550520098754, 9999275233785083, 9999637610326206,
    9999818803521449, 9999909401350299, 9999954700572551, 9999977350260577, 9999988675123880, 9999994337560298, 9999997168779722] by decide +kernel]
  unfold CellSigns
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma cell_8 : CellSigns 8 (expRow (center 8)) := by
  rw [show expRow (center 8) = rowOfInts [0, 37556667, 612834950532, 78283775492257, 884781190420869, 2974527173217390, 5453922600493494,
    7385067772534966, 8593641703337960, 9270189697809840, 9628182433777338, 9812330219564196, 9905720680275674, 9952748705898130,
    9976346378257970, 9988166187172649, 9994081342060755, 9997040233019345, 9998520006990702, 9999259976113582, 9999629981211088,
    9999814988894078, 9999907494019136, 9999953746902608, 9999976873424532, 9999988436705589, 9999994218351085, 9999997109175131] by decide +kernel]
  unfold CellSigns
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma cell_9 : CellSigns 9 (expRow (center 9)) := by
  rw [show expRow (center 9) = rowOfInts [0, 25174987, 501746820561, 70834089290520, 841629902573100, 2901085835636544, 5386172885859247,
    7339055038531327, 8566828490480753, 9255716336665005, 9620663353773986, 9808498026596095, 9903786158129673, 9951776805239178,
    9975859263862510, 9987922338435770, 9993959344742099, 9996979216114281, 9998489493975721, 9999244718465320, 9999622352101763,
    9999811174268076, 9999905586688332, 9999952793232755, 9999976396588508, 9999988198287239, 9999994099141873, 9999997049570476] by decide +kernel]
  unfold CellSigns
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma cell_10 : CellSigns 10 (expRow (center 10)) := by
  rw [show expRow (center 10) = rowOfInts [0, 16875298, 410795552253, 64093334462563, 800583127867203, 2829457771141324, 5319264771696670,
    7293328987298364, 8540098938126165, 9241265572488501, 9613150145757906, 9804667330286069, 9901852013783057, 9950804999487747,
    9975372173251317, 9987678495652211, 9993837348912671, 9996918199581637, 9998458981053811, 9999229460840359, 9999614722998233,
    9999807359643570, 9999903679357886, 9999951839562991, 9999975919752443, 9999987959868958, 9999993979932663, 9999996989965885] by decide +kernel]
  unfold CellSigns
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma cell_11 : CellSigns 11 (expRow (center 11)) := by
  rw [show expRow (center 11) = rowOfInts [0, 11311850, 336330951857, 57994047268421, 761538227986099, 2759598209859727, 5253187803476758,
    7247887832656334, 8513452785243053, 9226837370000098, 9605642805143286, 9800838130049492, 9899918247162190, 9949833288634634,
    9974885106423294, 9987434658821697, 9993715354572455, 9996857183421411, 9998428468225100, 9999214203238699, 9999607093900559,
    9999803545020560, 9999901772027797, 9999950885893253, 9999975442916465, 9999987721450684, 9999993860723455, 9999996930361231] by decide +kernel]
  unfold CellSigns
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma cell_12 : CellSigns 12 (expRow (center 12)) := by
  rw [show expRow (center 12) = rowOfInts [0, 7582560, 275364493497, 52475183991813, 724397570342514, 2691463487291823, 5187931656538870,
    7202729799554353, 8486889771614991, 9212431693974703, 9598141327348081, 9797010425302216, 9897984858193195, 9948861672670510,
    9974398063377280, 9987190827944212, 9993593361721368, 9996796167633599, 9998397955489459, 9999198945660277, 9999599464808744,
    9999799730398919, 9999899864698131, 9999949932223669, 9999974966080509, 9999987483032415, 9999993741514247, 9999996870756577] by decide +kernel]
  unfold CellSigns
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma cell_13 : CellSigns 13 (expRow (center 13)) := by
  rw [show expRow (center 13) = rowOfInts [0, 5082742, 225449379132, 47481509994114, 689068283946622, 2625011017018060, 5123486134477248,
    7157853124001107, 8460409637837350, 9198048509242222, 9590645707793703, 9793184215460072, 9896051846802401, 9947890151586113,
    9973911044112049, 9986947003019482, 9993471370359519, 9996735152218201, 9998367442846953, 9999183688105220, 9999591835722658,
    9999795915778774, 9999897957368759, 9999948978554174, 9999974489244575, 9999987244614151, 9999993622305041, 9999996811151988] by decide +kernel]
  unfold CellSigns
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma cell_14 : CellSigns 14 (expRow (center 14)) := by
  rw [show expRow (center 14) = rowOfInts [0, 3407064, 184582339957, 42963046907523, 655462027180242, 2560199264081291, 5059841167547938,
    7113256052995665, 8434012125314762, 9183687780687411, 9583155941905260, 9789359499939306, 9894119212915961, 9946918725372178,
    9973424048626506, 9986703184047490, 9993349380486763, 9996674137175149, 9998336930297516, 9999168430573337, 9999584206642430,
    9999792101160126, 9999896050039745, 9999948024884768, 9999974012408600, 9999987006195830, 9999993503095773, 9999996751547335] by decide +kernel]
  unfold CellSigns
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma cell_15 : CellSigns 15 (expRow (center 15)) := by
  rw [show expRow (center 15) = rowOfInts [0, 2283823, 151123238198, 38874572434761, 623494766896733, 2496987719026135, 4996986811095375,
    7068936844459280, 8407696976258867, 9169349473249910, 9575672025111250, 9785536278156267, 9892186956460232, 9945947394019445,
    9972937076919426, 9986459371028026, 9993227392103145, 9996613122504570, 9998306417841277, 9999153173064819, 9999576577568059,
    9999788286542910, 9999894142711153, 9999947071215452, 9999973535572711, 9999986767777577, 9999993383886570, 9999996691942746] by decide +kernel]
  unfold CellSigns
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma cell_16 : CellSigns 16 (expRow (center 16)) := by
  rw [show expRow (center 16) = rowOfInts [0, 1530892, 123729242617, 35175167749121, 593086568294384, 2435336872579194, 4934913243998509,
    7024893767167204, 8381463933685581, 9155033551924098, 9568193952843986, 9781714549527596, 9890255077361521, 9944976157518652,
    9972450128989711, 9986215563961010, 9993105405208583, 9996552108206396, 9998275905478107, 9999137915579538, 9999568948499482,
    9999784471927127, 9999892235382855, 9999946117546226, 9999973058736844, 9999986529359331, 9999993264677368, 9999996632338094] by decide +kernel]
  unfold CellSigns
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma cell_17 : CellSigns 17 (expRow (center 17)) := by
  rw [show expRow (center 17) = rowOfInts [0, 1026187, 101300935986, 31827807965096, 564161395037770, 2375208190954575, 4873610767136171,
    6981125100681241, 8355312741412638, 9140739981758888, 9560721720539163, 9777894313470097, 9888323575546090, 9944005015860602,
    9971963204836137, 9985971762846168, 9992983419803187, 9996491094280627, 9998245393208006, 9999122658117559, 9999561319436762,
    9999780657312776, 9999890328054980, 9999945163877153, 9999972581900936, 9999986290941090, 9999993145468168, 9999996572733506] by decide +kernel]
  unfold CellSigns
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma cell_18 : CellSigns 18 (expRow (center 18)) := by
  rw [show expRow (center 18) = rowOfInts [0, 687874, 82938191607, 28798991580882, 536646919127299, 2316564091768873, 4813069801871628,
    6937629135282178, 8329243144057087, 9126468727857999, 9553255323636044, 9774075569400927, 9886392450940274, 9943033969035909,
    9971476304457607, 9985727967683483, 9992861435886810, 9996430080727195, 9998214881031102, 9999107400678880, 9999553690379772,
    9999776842699921, 9999888420727462, 9999944210208105, 9999972105065114, 9999986052522790, 9999993026258969, 9999996513128854] by decide +kernel]
  unfold CellSigns
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma cell_19 : CellSigns 19 (expRow (center 19)) := by
  rw [show expRow (center 19) = rowOfInts [0, 461095, 67904048073, 26058405184084, 510474340041542, 2259367920551102, 4753280888555904,
    6894404171903409, 8303254887032804, 9112219755379454, 9545794757577511, 9770258316737349, 9884461703470425, 9942063017035441,
    9970989427852897, 9985484178472681, 9992739453459500, 9996369067546226, 9998184368947267, 9999092143263439, 9999546061328703,
    9999773028088499, 9999886513400303, 9999943256539148, 9999971628229315, 9999985814104560, 9999992907049772, 9999996453524203] by decide +kernel]
  unfold CellSigns
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma cell_20 : CellSigns 20 (expRow (center 20)) := by
  rw [show expRow (center 20) = rowOfInts [0, 309081, 55595132416, 23578620064902, 485578212700098, 2203583927832334, 4694234685049656,
    6851448522064249, 8277347716547998, 9097993029535675, 9538340017810068, 9766442554896848, 9882531333062782, 9941092159849815,
    9970502575020910, 9985240395213746, 9992617472521236, 9996308054737655, 9998153856956563, 9999076885871299, 9999538432283364,
    9999769213478573, 9999884606073501, 9999942302870279, 9999971151393537, 9999985575686336, 9999992787840576, 9999996393919616] by decide +kernel]
  unfold CellSigns
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma cell_21 : CellSigns 21 (expRow (center 21)) := by
  rw [show expRow (center 21) = rowOfInts [0, 207183, 45517444630, 21334817700376, 461896283816798, 2149177246801199, 4635921965263419,
    6808760507804200, 8251521379602791, 9083788515593456, 9530891099783591, 9762628283297267, 9880601339643852, 9940121397469901,
    9970015745960422, 9984996617906467, 9992495493072002, 9996247042301414, 9998123345058991, 9999061628502460, 9999530803243947,
    9999765398870080, 9999882698747058, 9999941349201501, 9999970674557719, 9999985337268117, 9999992668631317, 9999996334314965] by decide +kernel]
  unfold CellSigns
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma cell_22 : CellSigns 22 (expRow (center 22)) := by
  rw [show expRow (center 22) = rowOfInts [0, 138879, 37266531720, 19304541362276, 439369336234071, 2096113871510974, 4578333617716132,
    6766338461617273, 8225775623986641, 9069606178873818, 9523447998951755, 9758815501356547, 9878671723139966, 9939150729886316,
    9969528940670272, 9984752846550700, 9992373515111779, 9996186030237566, 9998092833254551, 9999046371156859, 9999523174210259,
    9999761584263019, 9999880791420973, 9999940395532811, 9999970197721986, 9999985098849904, 9999992549422124, 9999996274710379] by decide +kernel]
  unfold CellSigns
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma cell_23 : CellSigns 23 (expRow (center 23)) := by
  rw [show expRow (center 23) = rowOfInts [0, 93093, 30511255580, 17467471362611, 417941040849198, 2044360635624734, 4521460644111296,
    6724180726386894, 8200110198275928, 9055445984751868, 9516010710771539, 9755004208492922, 9876742483477470, 9938180157089868,
    9969042159149428, 9984509081146364, 9992251538640485, 9996125018546172, 9998062321543179, 9999031113834558, 9999515545182429,
    9999757769657454, 9999878884095246, 9999939441864212, 9999969720886277, 9999984860431633, 9999992430212932, 9999996215105729] by decide +kernel]
  unfold CellSigns
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma cell_24 : CellSigns 24 (expRow (center 24)) := by
  rw [show expRow (center 24) = rowOfInts [0, 62402, 24980503258, 15805221687362, 397557815762212, 1993885191685343, 4465294157931066,
    6682285655321132, 8174524851831504, 9041307898656888, 9508579230703593, 9751194404124851, 9874813620582851, 9937209679071304,
    9968555401396538, 9984265321693184, 9992129563658166, 9996064007227102, 9998031809924937, 9999015856535558, 9999507916160456,
    9999753955053258, 9999876976769877, 9999938488195765, 9999969244050589, 9999984622013431, 9999992311003741, 9999996155501143] by decide +kernel]
  unfold CellSigns
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma cell_25 : CellSigns 25 (expRow (center 25)) := by
  rw [show expRow (center 25) = rowOfInts [0, 41829, 20452306245, 14301155983078, 378168692293248, 1944655990897222, 4409825383047743,
    6640651611888499, 8149019334796346, 9027191886071960, 9501153554212235, 9747386087670959, 9872885134382420, 9936239295821308,
    9968068667410569, 9984021568191145, 9992007590164803, 9996002996280417, 9998001298399826, 9999000599259796, 9999500287144212,
    9999750140450623, 9999875069444931, 9999937534527345, 9999968767214860, 9999984383595235, 9999992191794552, 9999996095896494] by decide +kernel]
  unfold CellSigns
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma cell_26 : CellSigns 26 (expRow (center 26)) := by
  rw [show expRow (center 26) = rowOfInts [0, 28039, 16744932094, 12940221054658, 359725187534294, 1896642263407346, 4355045652352396,
    6599276969753847, 8123593398092908, 9013097912534230, 9493733676765019, 9743579258550223, 9870957024802691, 9935269007330754,
    9967581957190362, 9983777820640036, 9991885618160379, 9995941985706180, 9997970786967782, 9998985342007334, 9999492658133891,
    9999746325849355, 9999873162120278, 9999936580859014, 9999968290379217, 9999984145177044, 9999992072585365, 9999996036291845] by decide +kernel]
  unfold CellSigns
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma cell_27 : CellSigns 27 (expRow (center 27)) := by
  rw [show expRow (center 27) = rowOfInts [0, 18795, 13709590863, 11708796207911, 342181183116660, 1849813999073041, 4300946406400613,
    6558160112714975, 8098246793420742, 8999025943634535, 9486319593833282, 9739773916181658, 9869029291770069, 9934298813590265,
    9967095270734692, 9983534079039713, 9991763647644810, 9995880975504261, 9997940275628867, 9998970084778173, 9999485029129298,
    9999742511249649, 9999871254796047, 9999935627190772, 9999967813543597, 9999983906758859, 9999991953376178, 9999995976687260] by decide +kernel]
  unfold CellSigns
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma cell_28 : CellSigns 28 (expRow (center 28)) := by
  rw [show expRow (center 28) = rowOfInts [0, 12598, 11224463652, 10594556929076, 325492809891033, 1804141928704700, 4247519192075180,
    6517299434639447, 8072979273254333, 8984975945017491, 9478911300891837, 9735970059984695, 9867101935211097, 9933328714590653,
    9966608608042462, 9983290343390030, 9991641678618144, 9995819965674720, 9997909764383083, 9998954827572249, 9999477400130564,
    9999738696651310, 9999869347472111, 9999934673522684, 9999967336707999, 9999983668340615, 9999991834166993, 9999995917082612] by decide +kernel]
  unfold CellSigns
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma cell_29 : CellSigns 29 (expRow (center 29)) := by
  rw [show expRow (center 29) = rowOfInts [0, 8445, 9189813578, 9586351536940, 309618338231768, 1759597505771606, 4194755661265157,
    6476693339401769, 8047790590840317, 8970947882381353, 9471508793418972, 9732167689378866, 9865174955052144, 9932358710322606,
    9966121969112450, 9983046613690842, 9991519711080426, 9995758956217555, 9997879253230428, 9998939570389626, 9999469771137686,
    9999734882054468, 9999867440148597, 9999933719854621, 9999966859872359, 9999983429922441, 9999991714957746, 9999995857478028] by decide +kernel]
  unfold CellSigns
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma cell_30 : CellSigns 30 (expRow (center 30)) := by
  rw [show expRow (center 30) = rowOfInts [0, 5661, 7523982992, 8674089573070, 294518073691072, 1716152888559380, 4142647569561490,
    6436340240821254, 8022680500195176, 8956941721477929, 9464112066896625, 9728366803783993, 9863248351219782, 9931388800776938,
    9965635353943495, 9982802889942003, 9991397745031445, 9995697947132765, 9997848742170839, 9998924313230303, 9999462142150603,
    9999731067459059, 9999865532825440, 9999932766186712, 9999966383036806, 9999983191504273, 9999991595748564, 9999995797873381] by decide +kernel]
  unfold CellSigns
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma cell_31 : CellSigns 31 (expRow (center 31)) := by
  rw [show expRow (center 31) = rowOfInts [0, 3794, 6160116261, 7848640813109, 280154257742216, 1673780922768023, 4091186774968867,
    6396238562599765, 7997648756103093, 8942957428112385, 9456721116810204, 9724567402620123, 9861322123640473, 9930418985944340,
    9965148762534502, 9982559172143433, 9991275780471376, 9995636938420347, 9997818231204378, 9998909056094282, 9999454513169313,
    9999727252865082, 9999863625502642, 9999931812518829, 9999965906201275, 9999982953086110, 9999991476539383, 9999995738268797] by decide +kernel]
  unfold CellSigns
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma cell_32 : CellSigns 32 (expRow (center 32)) := by
  rw [show expRow (center 32) = rowOfInts [0, 2543, 5043476625, 7101743888425, 266490973363553, 1632455124539575, 4040365236633401,
    6356386738260516, 7972695114113200, 8928994968143503, 9449335938648518, 9720769485307468, 9859396272240755, 9929449265815627,
    9964662194884309, 9982315460294922, 9991153817400073, 9995575930080299, 9997787720331046, 9998893798981497, 9999446884193880,
    9999723438272601, 9999861718180202, 9999930858851035, 9999965429365766, 9999982714667953, 9999991357330204, 9999995678664151] by decide +kernel]
  unfold CellSigns
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma cell_33 : CellSigns 33 (expRow (center 33)) := by
  rw [show expRow (center 33) = rowOfInts [0, 1705, 4129249415, 6425923603555, 253494055227249, 1592149663904899, 3990175013586367,
    6316783211086427, 7947819330537390, 8915054307483139, 9441956527904144, 9716973051266592, 9857470796947116, 9928479640381554,
    9964175650991694, 9982071754396325, 9991031855817644, 9995514922112618, 9997757209550843, 9998878541892013, 9999439255224241,
    9999719623681553, 9999859810858120, 9999929905183394, 9999964952530280, 9999982476249738, 9999991238121026, 9999995619059568] by decide +kernel]
  unfold CellSigns
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma cell_34 : CellSigns 34 (expRow (center 34)) := by
  rw [show expRow (center 34) = rowOfInts [0, 1142, 3380743483, 5814416121937, 241131004268168, 1552839348639021, 3940608263503250,
    6277426434059767, 7923021162447944, 8901135412096542, 9434582880072938, 9713178099918096, 9855545697686187, 9927510109632812,
    9963689130855497, 9981828054447497, 9990909895723945, 9995453914517302, 9997726698863704, 9998863284825765, 9999431626260459,
    9999715809092001, 9999857903536397, 9999928951515779, 9999964475694753, 9999982237831592, 9999991118911850, 9999995559454922] by decide +kernel]
  unfold CellSigns
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma cell_35 : CellSigns 35 (expRow (center 35)) := by
  rw [show expRow (center 35) = rowOfInts [0, 766, 2767918658, 5261101271160, 229370906419288, 1514499608515258, 3891657241478576,
    6238314869801434, 7898300367674950, 8887238248001985, 9427214990654391, 9709384630683060, 9853620974384486, 9926540673560159,
    9963202634474623, 9981584360448293, 9990787937119020, 9995392907294349, 9997696188269693, 9998848027782818, 9999423997302471,
    9999711994503881, 9999855996215031, 9999927997848318, 9999963998859311, 9999981999413451, 9999990999702674, 9999995499850276] by decide +kernel]
  unfold CellSigns
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma cell_36 : CellSigns 36 (expRow (center 36)) := by
  rw [show expRow (center 36) = rowOfInts [0, 513, 2266180127, 4760441290222, 218184355310426, 1477106479947962, 3843314298815493,
    6199446990510907, 7873656704804247, 8873362781270795, 9419852855151633, 9705592642982475, 9851696626968609, 9925571332154413,
    9962716161847846, 9981340672398567, 9990665980002788, 9995331900443693, 9997665677768809, 9998832770763172, 9999416368350276,
    9999708179917194, 9999854088894087, 9999927044180882, 9999963522023892, 9999981760995317, 9999990880493501, 9999995440245695] by decide +kernel]
  unfold CellSigns
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma cell_37 : CellSigns 37 (expRow (center 37)) := by
  rw [show expRow (center 37) = rowOfInts [0, 344, 1855391362, 4307425405756, 207543378736996, 1440636591014524, 3795571881830883,
    6160821277906763, 7849089933174910, 8859508978027441, 9412496469071000, 9701802136237872, 9849772655365102, 9924602085406270,
    9962229712974010, 9981096990298237, 9990544024375359, 9995270893965460, 9997635167361053, 9998817513766826, 9999408739403939,
    9999704365331939, 9999852181573438, 9999926090513600, 9999963045188496, 9999981522577188, 9999990761284265, 9999995380641050] by decide +kernel]
  unfold CellSigns
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma cell_38 : CellSigns 38 (expRow (center 38)) := by
  rw [show expRow (center 38) = rowOfInts [0, 230, 1519065967, 3897519682527, 197421368714927, 1405067146847179, 3748422530674976,
    6122436223167171, 7824599812876803, 8845676804449056, 9405145827922582, 9698013109870820, 9847849059500653, 9923632933306552,
    9961743287852016, 9980853314147032, 9990422070236586, 9995209887859582, 9997604657046360, 9998802256793717, 9999401110463395,
    9999700550748181, 9999850274253210, 9999925136846343, 9999962568353121, 9999981284159000, 9999990642075094, 9999995321036469] by decide +kernel]
  unfold CellSigns
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma cell_39 : CellSigns 39 (expRow (center 39)) := by
  rw [show expRow (center 39) = rowOfInts [0, 154, 1243706023, 3526621646282, 187793014946842, 1370375915385423, 3701858878165688,
    6084290326871071, 7800186104748439, 8831866226765691, 9397800927219975, 9694225563303113, 9845925839301774, 9922663875845892,
    9961256886480706, 9980609643944934, 9990300117586515, 9995148882125995, 9997574146824793, 9998786999843908, 9999393481528708,
    9999696736165919, 9999848366933277, 9999924183179240, 9999962091517770, 9999981045740882, 9999990522865924, 9999995261431825] by decide +kernel]
  unfold CellSigns
  decide +kernel

private lemma sign_check :
    ∀ k : Fin 40,
      (k.val < 10 → variation 1 k + 1/100000 < -polyCoeff 1 (center k) 0) ∧
      (8 ≤ k.val → k.val < 16 → variation 2 k + 1/100000 < polyCoeff 2 (center k) 0) ∧
      (14 ≤ k.val → k.val < 30 → variation 1 k + 1/100000 < polyCoeff 1 (center k) 0) ∧
      (28 ≤ k.val → k.val < 36 → variation 2 k + 1/100000 < -polyCoeff 2 (center k) 0) ∧
      (35 ≤ k.val → variation 1 k + 1/100000 < -polyCoeff 1 (center k) 0) := by
  intro k
  change CellSigns k.val (expRow (center k))
  fin_cases k
  · exact cell_0
  · exact cell_1
  · exact cell_2
  · exact cell_3
  · exact cell_4
  · exact cell_5
  · exact cell_6
  · exact cell_7
  · exact cell_8
  · exact cell_9
  · exact cell_10
  · exact cell_11
  · exact cell_12
  · exact cell_13
  · exact cell_14
  · exact cell_15
  · exact cell_16
  · exact cell_17
  · exact cell_18
  · exact cell_19
  · exact cell_20
  · exact cell_21
  · exact cell_22
  · exact cell_23
  · exact cell_24
  · exact cell_25
  · exact cell_26
  · exact cell_27
  · exact cell_28
  · exact cell_29
  · exact cell_30
  · exact cell_31
  · exact cell_32
  · exact cell_33
  · exact cell_34
  · exact cell_35
  · exact cell_36
  · exact cell_37
  · exact cell_38
  · exact cell_39

private lemma snap_mem (x : ℚ) : (snap x : ℝ) ∈ Set.Icc 0 1 := by
  constructor
  · exact_mod_cast (le_max_left (0 : ℚ) _ : 0 ≤ snap x)
  · exact_mod_cast (max_le (by norm_num : (0 : ℚ) ≤ 1) (min_le_left _ _) : snap x ≤ 1)

private lemma snap_close (x : ℚ) {y : ℝ} (hy : y ∈ Set.Icc 0 1) :
    |(snap x : ℝ) - y| ≤ |(x : ℝ) - y| + 1 / 10000000000000000 := by
  let B : ℝ := 10000000000000000
  let z : ℝ := (⌊x * precision⌋ : ℤ)
  have hB : 0 < B := by norm_num [B]
  have ha : z ≤ (x : ℝ) * B := by
    dsimp [z,B]
    exact_mod_cast (Int.floor_le (x * precision))
  have hb : (x : ℝ) * B < z + 1 := by
    dsimp [z,B]
    exact_mod_cast (Int.lt_floor_add_one (x * precision))
  have hz₀ : z / B ≤ x := (div_le_iff₀ hB).2 ha
  have hz₁ : (x : ℝ) - 1 / B ≤ z / B := by
    apply (le_div_iff₀ hB).2
    rw [sub_mul, div_mul_cancel₀ _ hB.ne']
    linarith
  have hgap₀ := (abs_le.mp (le_refl |(x : ℝ) - y|)).1
  have hgap₁ := le_abs_self ((x : ℝ) - y)
  have heq : (snap x : ℝ) = max 0 (min 1 (z / B)) := by
    rw [snap, Rat.cast_max, Rat.cast_min]
    push_cast
    rfl
  rw [heq, abs_le]
  constructor
  · have hz : y - (|(x : ℝ) - y| + 1 / B) ≤ z / B := by linarith
    have h1 : y - (|(x : ℝ) - y| + 1 / B) ≤ 1 := by
      linarith [hy.2, abs_nonneg ((x : ℝ) - y), show 0 ≤ 1 / B by positivity]
    have hh := (le_min h1 hz).trans (le_max_right (0 : ℝ) (min 1 (z / B)))
    exact (by linarith : -(|(x : ℝ) - y| + 1 / B) ≤ max 0 (min 1 (z / B)) - y)
  · have h0 : (0 : ℝ) ≤ y + (|(x : ℝ) - y| + 1 / B) :=
      add_nonneg hy.1 (add_nonneg (abs_nonneg _) (by positivity))
    have hh : z / B ≤ y + (|(x : ℝ) - y| + 1 / B) := by
      linarith [show 0 ≤ 1 / B by positivity]
    have hhh := max_le h0 ((min_le_right (1 : ℝ) (z / B)).trans hh)
    exact (by linarith : max 0 (min 1 (z / B)) - y ≤ |(x : ℝ) - y| + 1 / B)

private lemma expPoly_cast (N : ℕ) (x : ℚ) :
    ((expPoly N x : ℚ) : ℝ) = expPoly N (x : ℝ) := by
  unfold expPoly
  push_cast
  rfl

private lemma expApprox_mem (x : ℚ) : (expApprox x : ℝ) ∈ Set.Icc 0 1 :=
  snap_mem _

private lemma expApprox_close {x : ℚ} (hx : 0 ≤ x) (hx' : x ≤ 64) :
    |(expApprox x : ℝ) - Real.exp (-(x : ℝ))| ≤ 1/10000000000000 := by
  let a : ℝ := -(x : ℝ) / 64
  let b : ℚ := snap (expPoly 20 (-x / 64))
  have ha : -1 ≤ a ∧ a ≤ 0 := by
    have h0 : (0 : ℝ) ≤ x := by exact_mod_cast hx
    have h1 : (x : ℝ) ≤ 64 := by exact_mod_cast hx'
    constructor <;> dsimp [a] <;> linarith
  have he : Real.exp a ∈ Set.Icc 0 1 :=
    ⟨Real.exp_nonneg _, Real.exp_le_one_iff.mpr ha.2⟩
  have hb : (b : ℝ) ∈ Set.Icc 0 1 := snap_mem _
  have ha' : |a| ≤ 1 := abs_le.mpr ⟨ha.1,by linarith [ha.2]⟩
  have hpoly := Real.exp_bound ha' (n := 20) (by decide)
  change |Real.exp a - expPoly 20 a| ≤ _ at hpoly
  have hpoly' : |Real.exp a - expPoly 20 a| ≤ 1/10000000000000000 := by
    refine hpoly.trans ?_
    have hp : |a| ^ 20 ≤ 1 := pow_le_one₀ (abs_nonneg _) ha'
    norm_num [Nat.factorial] at *
    nlinarith
  have hs := snap_close (expPoly 20 (-x / 64)) he
  rw [expPoly_cast] at hs
  push_cast at hs
  rw [abs_sub_comm] at hpoly'
  have hb' : |(b : ℝ) - Real.exp a| ≤ 2/10000000000000000 := by
    change |↑b - Real.exp a| ≤ |expPoly 20 a - Real.exp a| + _ at hs
    linarith
  have happ := abs_pow_sub_pow_le (a := (b : ℝ)) (b := Real.exp a) (n := 64)
  rw [abs_of_nonneg hb.1, abs_of_nonneg he.1] at happ
  have hm : max (b : ℝ) (Real.exp a) ^ (64 - 1 : ℕ) ≤ 1 :=
    pow_le_one₀ (le_trans hb.1 (le_max_left ..)) (max_le hb.2 he.2)
  have hpow : |(b : ℝ) ^ (64 : ℕ) - Real.exp a ^ (64 : ℕ)| ≤ 128/10000000000000000 := by
    refine happ.trans ?_
    calc
      _ ≤ |(b : ℝ) - Real.exp a| * (64 : ℕ) * 1 :=
        mul_le_mul_of_nonneg_left hm (by positivity)
      _ ≤ _ := by linarith
  have hE : Real.exp a ^ (64 : ℕ) = Real.exp (-(x : ℝ)) := by
    rw [← Real.exp_nat_mul]
    congr 1
    dsimp [a]
    ring
  have hs' := snap_close (b ^ (64 : ℕ)) (y := Real.exp a ^ (64 : ℕ))
    ⟨pow_nonneg he.1 _, pow_le_one₀ he.1 he.2⟩
  rw [Rat.cast_pow] at hs'
  rw [← hE]
  unfold expApprox
  exact hs'.trans (by linarith)
private lemma dyQ_cast (j : ℤ) : (dyQ j : ℝ) = dy j := by
  simp [dyQ, dy]

private lemma dy_mid_le {j : ℤ} (hj : j ∈ middle) : dy j ≤ 32 := by
  have h := (mem_Icc.mp (middle_eq ▸ hj)).1
  have hle := zpow_le_zpow_right_of_le_one₀ (by norm_num : (0 : ℝ) < 1/2)
    (by norm_num : (1/2 : ℝ) ≤ 1) h
  norm_num at hle
  exact hle

private lemma abs_coeff_zero {r : ℕ} (hr : 1 ≤ r ∧ r ≤ 2) {t y : ℝ}
    (ht : t ∈ Set.Icc (1 : ℝ) 2) (hy : 0 ≤ y) :
    |coeff r 0 t y| ≤ y ^ r * (2 + 2 * y) := by
  have hr' : (r : ℝ) ≤ 2 := by exact_mod_cast hr.2
  simp only [coeff, abs_zero, mul_zero, add_zero, abs_mul, abs_pow, abs_neg,
    abs_one, one_pow, one_mul, abs_of_nonneg hy]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hy _)
  rw [abs_le]
  constructor <;> nlinarith [ht.1, ht.2, mul_nonneg (sub_nonneg.mpr ht.2) hy,
    mul_nonneg (show 0 ≤ t by linarith [ht.1]) hy, Nat.cast_nonneg (α := ℝ) r]

private lemma middle_error {r : ℕ} (hr : 1 ≤ r ∧ r ≤ 2) {c : ℚ} {t : ℝ}
    (hc : (c : ℝ) ∈ Set.Icc (1 : ℝ) 2) (ht : t ∈ Set.Icc (1 : ℝ) 2)
    (hz : |t - (c : ℝ)| ≤ 1/80) {j : ℤ} (hj : j ∈ middle) :
    |term r (0,t) j - coeff r 0 t (dy j) *
      (expApprox (c * dyQ j) : ℝ) * expPoly 16 (-(t - (c : ℝ)) * dy j)| ≤ 1/40000000 := by
  let y := dy j
  let z := -(t - (c : ℝ)) * y
  have hy : 0 < y := dy_pos _
  have hy' : y ≤ 32 := dy_mid_le hj
  have hab : |z| ≤ 2/5 := by
    dsimp [z]
    rw [abs_mul, abs_neg, abs_of_pos hy]
    calc _ ≤ (1/80 : ℝ) * 32 := mul_le_mul hz hy' hy.le (by norm_num)
         _ = _ := by norm_num
  have hc' : (0 : ℝ) ≤ (c : ℝ) * y := mul_nonneg (by linarith [hc.1]) hy.le
  have hcy : (c : ℝ) * y ≤ 64 := by
    calc _ ≤ (2 : ℝ) * 32 := mul_le_mul hc.2 hy' hy.le (by norm_num)
         _ = _ := by norm_num
  have hQ : ((c * dyQ j : ℚ) : ℝ) = (c : ℝ) * y := by simp [dyQ_cast, y]
  have hA := expApprox_close (x := c * dyQ j)
    (by exact_mod_cast (show (0 : ℝ) ≤ (c * dyQ j : ℚ) by rwa [hQ]))
    (by exact_mod_cast (show ((c * dyQ j : ℚ) : ℝ) ≤ 64 by rwa [hQ]))
  rw [hQ] at hA
  rw [← neg_mul] at hA
  have hT := Real.exp_bound (hab.trans (by norm_num : (2/5 : ℝ) ≤ 1)) (n := 16) (by decide)
  change |Real.exp z - expPoly 16 z| ≤ _ at hT
  have hT' : |Real.exp z - expPoly 16 z| ≤ 1/100000000000000 := by
    refine hT.trans ?_
    have hp := pow_le_pow_left₀ (abs_nonneg _) hab 16
    norm_num [Nat.factorial] at hp ⊢
    linarith
  have hEZ : Real.exp z ≤ 2 := by
    have hz' : z ≤ 1/2 := (le_abs_self _).trans (hab.trans (by norm_num))
    refine (Real.exp_le_exp.mpr hz').trans ?_
    rw [Real.exp_half 1]
    exact (Real.sqrt_le_left (by norm_num)).2 (Real.exp_one_lt_three.le.trans (by norm_num))
  have hB := expApprox_mem (c * dyQ j)
  let A : ℝ := expApprox (c * dyQ j)
  have heq : -t * y = -(c : ℝ) * y + z := by dsimp [z]; ring
  have he : |Real.exp (-t*y) - A * expPoly 16 z| ≤ 3/10000000000000 := by
    rw [heq, Real.exp_add, show Real.exp (-(c : ℝ) * y) * Real.exp z - A * expPoly 16 z =
      (Real.exp (-(c : ℝ) * y)-A)*Real.exp z + A*(Real.exp z-expPoly 16 z) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hB.1, abs_of_nonneg (Real.exp_nonneg _), abs_sub_comm _ A]
    have h₁ := mul_le_mul hA hEZ (Real.exp_nonneg _) (by norm_num : (0 : ℝ) ≤ 1/10000000000000)
    have h₂ := mul_le_mul hB.2 hT' (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
    linarith
  have hCoeff : |coeff r 0 t y| ≤ 70000 := by
    refine (abs_coeff_zero hr ht hy.le).trans ?_
    have hp : y ^ r ≤ 32 ^ (2 : ℕ) := (pow_le_pow_left₀ hy.le hy' _).trans
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 32) hr.2)
    calc
      _ ≤ (32 : ℝ) ^ 2 * (2 + 2*32) :=
        mul_le_mul hp (by linarith) (by positivity) (by positivity)
      _ ≤ _ := by norm_num
  change |coeff r 0 t y * decay 0 t y - coeff r 0 t y * A * expPoly 16 z| ≤ _
  rw [decay, if_pos rfl, mul_assoc, ← mul_sub, abs_mul]
  calc
    _ ≤ 70000 * (3/10000000000000 : ℝ) :=
      mul_le_mul hCoeff he (abs_nonneg _) (by norm_num)
    _ ≤ _ := by norm_num

private lemma rowAt_eq (c : ℚ) (j : ℤ) (hj : j ∈ middle) :
    rowAt (expRow c) j = expApprox (c * dyQ j) := by
  rw [middle_eq, mem_Icc] at hj
  have hi : (j+5).toNat < 28 := by omega
  unfold rowAt expRow
  rw [getElem!_pos _ _ (by simpa using hi)]
  rw [List.getElem_map (f := fun k : ℕ => expApprox (c * dyQ ((k : ℤ) - 5))),
    List.getElem_range]
  rw [show ((j + 5).toNat : ℤ) - 5 = j by omega]

private noncomputable def evaluated (r : ℕ) (c : ℚ) (δ : ℝ) : ℝ :=
  ∑ i ∈ range 17, (polyCoeff r c i : ℝ) * δ ^ i

private lemma evaluated_eq (r : ℕ) (c : ℚ) (δ : ℝ) :
    evaluated r c δ = ∑ j ∈ middle,
      coeff r 0 ((c : ℝ) + δ) (dy j) * (expApprox (c * dyQ j) : ℝ) *
      expPoly 16 (-δ * dy j) := by
  unfold evaluated
  simp_rw [polyCoeff, polyCoeffCore, Rat.cast_sum, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  simp only [rowAt_eq c j hj]
  let y := dy j
  let E : ℝ := expApprox (c * dyQ j)
  have h1 : (∑ i ∈ range 17, (if i < 16 then ((r : ℝ) - (c : ℝ) * y) *
      ((-y) ^ i / i.factorial) else 0) * δ ^ i) =
        ((r : ℝ) - (c : ℝ) * y) * expPoly 16 (-δ * y) := by
    rw [sum_range_succ]
    simp only [lt_irrefl, if_false, zero_mul, add_zero, expPoly, mul_sum]
    apply sum_congr rfl
    intro i hi
    rw [if_pos (mem_range.mp hi), show -δ * y = -y * δ by ring, mul_pow]
    ring
  have h2 : (∑ i ∈ range 17, (if i = 0 then 0 else y * ((-y) ^ (i-1) / (i-1).factorial)) *
      δ ^ i) = y * δ * expPoly 16 (-δ * y) := by
    rw [sum_range_succ']
    simp only [Nat.succ_ne_zero, if_false, if_true, zero_mul, add_zero,
      Nat.add_sub_cancel, expPoly, mul_sum]
    apply sum_congr rfl
    intro i hi
    rw [show -δ * y = -y * δ by ring, mul_pow, pow_succ δ]
    ring
  simp only [Rat.cast_mul, Rat.cast_pow, Rat.cast_neg, Rat.cast_one, Rat.cast_sub,
    Rat.cast_div, Rat.cast_natCast, apply_ite, Rat.cast_zero, dyQ_cast]
  change (∑ i ∈ range 17, ((-1 : ℝ) ^ (r+1) * y^r * E *
    ((if i < 16 then ((r : ℝ) - (c : ℝ) * y) * ((-y)^i / i.factorial) else 0) -
      (if i = 0 then 0 else y * ((-y)^(i-1) / (i-1).factorial)))) * δ^i) = _
  simp_rw [mul_assoc ((-1 : ℝ)^ (r+1) * y^r * E), sub_mul]
  simp_rw [sub_mul] at h1
  rw [← mul_sum, sum_sub_distrib, h1, h2]
  simp only [coeff, abs_zero, mul_zero, add_zero]
  change _ = (-1 : ℝ) ^ (r+1) * y^r * ((r : ℝ) - ((c : ℝ) + δ) * y) * E * _
  ring

private lemma geom_hasSum : HasSum geom 2 := by
  have h := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2)
    (by norm_num : (1/2 : ℝ) < 1)
  rw [show (1 - (1/2 : ℝ))⁻¹ = 2 by norm_num] at h
  exact h

private lemma tail_error {r : ℕ} (hr : 1 ≤ r ∧ r ≤ 2) {t : ℝ} (ht : t ∈ Set.Icc 1 2) :
    |profile r t - ∑ j ∈ middle, term r (0,t) j| ≤ 1/500000 := by
  have hterm (j : ℤ) : ‖term r (0,t) j‖ ≤ dy j ^ r * (2+2*dy j) * Real.exp (-dy j) := by
    rw [term, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, decay, if_pos rfl,
      abs_of_nonneg (Real.exp_nonneg _)]
    exact mul_le_mul (abs_coeff_zero hr ht (dy_pos j).le)
      (Real.exp_le_exp.mpr (by nlinarith [ht.1, dy_pos j])) (Real.exp_nonneg _)
      (by positivity [dy_pos j])
  let P (j : ℤ) := if 23 ≤ j then 4 * dy j else 0
  let N (j : ℤ) := if j ≤ -6 then (dy j)⁻¹ / 10000000 else 0
  have hp : HasSum P (4 * geom 23 * 2) := by
    let e : ℕ → ℤ := fun i => 23 + (i : ℤ)
    have hI : Function.Injective e := by intro a b h; dsimp [e] at h; omega
    have hS : Function.support P ⊆ Set.range e := by
      intro j hj
      have hj' : 23 ≤ j := by
        by_contra! H
        exact hj (by simp [P,not_le.mpr H])
      exact ⟨(j-23).toNat, by dsimp [e]; omega⟩
    have hZ (j : ℤ) (hj : j ∉ Set.range e) : P j = 0 := by
      by_contra hh
      exact hj (hS hh)
    apply (hI.hasSum_iff hZ).mp
    have he (i : ℕ) : P (e i) = (4 * geom 23) * geom i := by
      have h : 23 ≤ e i := by dsimp [e]; omega
      simp only [P, h, if_true, e, dy]
      rw [zpow_add₀ (by norm_num : (1 / 2 : ℝ) ≠ 0), zpow_natCast]
      have h' : (1/2 : ℝ) ^ (23 : ℤ) = geom 23 := by norm_num [geom]
      rw [h', ← mul_assoc]
      rfl
    change HasSum (fun i : ℕ => P (e i)) _
    simp_rw [he]
    exact geom_hasSum.mul_left _
  have hn : HasSum N (geom 6 / 10000000 * 2) := by
    let e : ℕ → ℤ := fun i => -6 - (i : ℤ)
    have hI : Function.Injective e := by intro a b h; dsimp [e] at h; omega
    have hS : Function.support N ⊆ Set.range e := by
      intro j hj
      have hj' : j ≤ -6 := by
        by_contra! H
        exact hj (by simp [N,not_le.mpr H])
      exact ⟨(-6-j).toNat, by dsimp [e]; omega⟩
    have hZ (j : ℤ) (hj : j ∉ Set.range e) : N j = 0 := by
      by_contra hh
      exact hj (hS hh)
    apply (hI.hasSum_iff hZ).mp
    have he (i : ℕ) : N (e i) = (geom 6 / 10000000) * geom i := by
      have h' : e i ≤ -6 := by dsimp [e]; omega
      rw [show N (e i) = (dy (e i))⁻¹ / 10000000 by simp [N,h']]
      rw [show e i = -(6 + (i : ℤ)) by dsimp [e]; ring, dy, zpow_neg, inv_inv,
        zpow_add₀ (by norm_num : (1/2 : ℝ) ≠ 0), zpow_natCast]
      have heq : (1/2 : ℝ) ^ (6 : ℤ) = geom 6 := by norm_num [geom]
      rw [heq]
      change geom 6 * geom i / _ = _
      ring
    change HasSum (fun i : ℕ => N (e i)) _
    simp_rw [he]
    exact geom_hasSum.mul_left _
  have hb (j : ℤ) (hj : j ∉ middle) : ‖term r (0,t) j‖ ≤ P j + N j := by
    rw [middle_eq, mem_Icc] at hj
    push Not at hj
    by_cases hj' : 23 ≤ j
    · have hy : dy j ≤ 1 := by
        unfold dy
        simpa using zpow_le_zpow_right_of_le_one₀ (by norm_num : (0 : ℝ) < 1/2)
          (by norm_num : (1/2 : ℝ) ≤ 1) (by omega : (0 : ℤ) ≤ j)
      have hy' : dy j ^ r ≤ dy j := by
        have ⟨h₁,h₂⟩ := hr
        interval_cases r <;> nlinarith [mul_nonneg (dy_pos j).le (sub_nonneg.mpr hy)]
      have he : Real.exp (-dy j) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [dy_pos j])
      have hh : dy j ^ r * (2+2*dy j) * Real.exp (-dy j) ≤ dy j * 4 * 1 := by
        gcongr <;> linarith [dy_pos j]
      have h' : ¬ j ≤ -6 := by omega
      simp only [P,N,hj',h',if_true,if_false,add_zero]
      exact (hterm j).trans (hh.trans (by ring_nf; rfl))
    · have hz : j ≤ -6 := by omega
      let y := dy j
      have hy : 64 ≤ y := by
        have hle := zpow_le_zpow_right_of_le_one₀ (by norm_num : (0 : ℝ) < 1/2)
          (by norm_num : (1/2 : ℝ) ≤ 1) hz
        norm_num at hle
        exact hle
      have hypos : 0 < y := by linarith
      have hy1 : 1 ≤ y := by linarith
      have hpw : y ^ r ≤ y ^ 2 := pow_le_pow_right₀ hy1 hr.2
      have he : Real.exp (-y) ≤ ((16 : ℕ).factorial : ℝ) / y ^ 16 := by
        rw [Real.exp_neg]
        apply inv_le_of_inv_le₀ (by positivity)
        rw [inv_div]
        exact Real.pow_div_factorial_le_exp _ hypos.le 16
      have hh : y ^ r * (2+2*y) * Real.exp (-y) ≤ y^2 * (4*y) * (((16 : ℕ).factorial : ℝ) / y^16) := by
        gcongr <;> linarith
      have hpow : (64 : ℝ) ^ 12 ≤ y ^ 12 := pow_le_pow_left₀ (by norm_num) hy _
      have hpow' : (4 * ((16 : ℕ).factorial : ℝ)) / y^12 ≤ 1/10000000 := by
        rw [div_le_iff₀ (pow_pos hypos _)]
        norm_num [Nat.factorial] at hpow ⊢
        linarith
      have hx : y^2 * (4*y) * (((16 : ℕ).factorial : ℝ) / y^16) =
          y⁻¹ * ((4 * ((16 : ℕ).factorial : ℝ)) / y^12) := by
        field_simp [hypos.ne']
      simp only [P,N,hj',hz,if_true,if_false,zero_add]
      change ‖term r (0,t) j‖ ≤ y⁻¹ / 10000000
      refine (hterm j).trans (hh.trans ?_)
      rw [hx]
      calc _ ≤ y⁻¹ * (1/10000000) := mul_le_mul_of_nonneg_left hpow' (inv_nonneg.mpr hypos.le)
           _ = _ := by ring
  have hS : Summable (term r (0,t)) :=
    envelope_summable.of_norm_bounded (bound_term hr (by simp; linarith [ht.1]) (by simp; linarith [ht.2]))
  have hdiff := hS.sum_add_tsum_compl (s := middle)
  change (∑ j ∈ middle, term r (0,t) j) + _ = profile r t at hdiff
  rw [← hdiff, add_sub_cancel_left]
  have hB := hp.add hn
  calc
    |∑' j : (middleᶜ : Set ℤ), term r (0,t) j| ≤
        ∑' j : (middleᶜ : Set ℤ), ‖term r (0,t) j‖ := norm_tsum_le_tsum_norm
          ((hS.norm).subtype _)
    _ ≤ ∑' j : (middleᶜ : Set ℤ), (P j + N j) :=
      ((hS.norm).subtype _).tsum_le_tsum (fun j => hb j j.property) (hB.summable.subtype _)
    _ ≤ ∑' j : ℤ, (P j + N j) := hB.summable.tsum_subtype_le _ _ (fun j => by
      dsimp [P,N]
      split_ifs <;> positivity [dy_pos j])
    _ ≤ _ := by rw [hB.tsum_eq]; norm_num [geom]

private lemma profile_approx {r : ℕ} (hr : 1 ≤ r ∧ r ≤ 2) {c : ℚ} {t : ℝ}
    (hc : (c : ℝ) ∈ Set.Icc (1 : ℝ) 2) (ht : t ∈ Set.Icc (1 : ℝ) 2) (hz : |t - (c : ℝ)| ≤ 1/80) :
    |profile r t - evaluated r c (t - (c : ℝ))| ≤ 1/250000 := by
  have hmid : |(∑ j ∈ middle, term r (0,t) j) - evaluated r c (t - (c : ℝ))| ≤ 1/1000000 := by
    rw [evaluated_eq, add_sub_cancel, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs ..).trans ?_
    calc
      _ ≤ ∑ _ ∈ middle, (1/40000000 : ℝ) :=
        sum_le_sum (fun j hj => middle_error hr hc ht hz hj)
      _ ≤ _ := by norm_num [middle]
  have hh := tail_error hr ht
  rw [← sub_add_sub_cancel (profile r t) (∑ j ∈ middle, term r (0,t) j)]
  exact (abs_add_le _ _).trans (by linarith)

private lemma evaluated_close (r k : ℕ) {δ : ℝ} (hδ : |δ| ≤ 1/80) :
    |evaluated r (center k) δ - (polyCoeff r (center k) 0 : ℝ)| ≤ variation r k := by
  rw [evaluated, sum_range_succ', pow_zero, mul_one, add_sub_cancel_right]
  refine (abs_sum_le_sum_abs ..).trans ?_
  simp only [variation, variationCore, Rat.cast_sum, Rat.cast_mul, Rat.cast_pow, Rat.cast_div,
    Rat.cast_one, Rat.cast_ofNat, Rat.cast_abs, abs_mul, abs_pow]
  exact sum_le_sum (fun i hi =>
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hδ _) (abs_nonneg _))

private lemma cell_cover (a b : ℕ) (hab : a < b) (hb : b ≤ 40) {t : ℝ}
    (ht : t ∈ Set.Icc (1 + (a : ℝ)/40) (1 + (b : ℝ)/40)) :
    ∃ k : Fin 40, a ≤ k.val ∧ k.val < b ∧ |t - (center k : ℝ)| ≤ 1/80 := by
  let s := 40 * (t-1)
  have ha : (a : ℝ) ≤ s := by dsimp [s]; linarith [ht.1]
  have hb' : s ≤ b := by dsimp [s]; linarith [ht.2]
  have hs : 0 ≤ s := (Nat.cast_nonneg a).trans ha
  have he : ∃ k : ℕ, a ≤ k ∧ k < b ∧ (k : ℝ) ≤ s ∧ s ≤ (k : ℝ) + 1 := by
    by_cases h : s = b
    · refine ⟨b-1, by omega, by omega, ?_, ?_⟩
      all_goals
        rw [Nat.cast_sub (by omega), Nat.cast_one, h]
        linarith
    · have hk : ⌊s⌋₊ < b := (Nat.floor_lt hs).mpr (lt_of_le_of_ne hb' h)
      exact ⟨⌊s⌋₊, Nat.le_floor ha,hk,Nat.floor_le hs,(Nat.lt_floor_add_one s).le⟩
  obtain ⟨k,hkl,hku,hk₀,hk₁⟩ := he
  refine ⟨⟨k,hku.trans_le hb⟩,hkl,hku,?_⟩
  dsimp [center]
  push_cast
  dsimp [s] at hk₀ hk₁
  rw [abs_le]
  constructor <;> linarith

private lemma center_mem (k : Fin 40) : (center k : ℝ) ∈ Set.Icc (1 : ℝ) 2 := by
  have hk : (k.val : ℝ) ≤ 39 := by exact_mod_cast (show k.val ≤ 39 by omega)
  simp only [center, Rat.cast_div, Rat.cast_add, Rat.cast_mul, Rat.cast_natCast, Rat.cast_ofNat]
  exact ⟨by linarith [Nat.cast_nonneg (α := ℝ) k.val],by linarith⟩

private lemma certified_error {r : ℕ} (hr : 1 ≤ r ∧ r ≤ 2) (k : Fin 40) {t : ℝ}
    (ht : t ∈ Set.Icc 1 2) (hδ : |t - (center k : ℝ)| ≤ 1/80) :
    |profile r t - (polyCoeff r (center k) 0 : ℝ)| ≤ (variation r k : ℝ) + 1/250000 := by
  rw [← sub_add_sub_cancel (profile r t) (evaluated r (center k) (t - (center k : ℝ)))]
  exact (abs_add_le _ _).trans ((add_le_add (profile_approx hr (center_mem k) ht hδ)
    (evaluated_close r k hδ)).trans_eq (add_comm _ _))

private lemma certified_neg {r : ℕ} (hr : 1 ≤ r ∧ r ≤ 2) (k : Fin 40) {t : ℝ}
    (ht : t ∈ Set.Icc 1 2) (hδ : |t - (center k : ℝ)| ≤ 1/80)
    (h : variation r k + 1/100000 < -polyCoeff r (center k) 0) :
    profile r t < -(1/1000000) := by
  have h' : (variation r k : ℝ) + 1/100000 < -(polyCoeff r (center k) 0 : ℝ) := by
    simpa only [Rat.cast_add, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_neg] using
      (Rat.cast_lt (K := ℝ)).mpr h
  have hb := (abs_le.mp (certified_error hr k ht hδ)).2
  linarith

private lemma certified_pos {r : ℕ} (hr : 1 ≤ r ∧ r ≤ 2) (k : Fin 40) {t : ℝ}
    (ht : t ∈ Set.Icc 1 2) (hδ : |t - (center k : ℝ)| ≤ 1/80)
    (h : variation r k + 1/100000 < polyCoeff r (center k) 0) :
    (1/1000000) < profile r t := by
  have h' : (variation r k : ℝ) + 1/100000 < (polyCoeff r (center k) 0 : ℝ) := by
    simpa only [Rat.cast_add, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_neg] using
      (Rat.cast_lt (K := ℝ)).mpr h
  have hb := (abs_le.mp (certified_error hr k ht hδ)).1
  linarith

private structure Signs (f g : ℝ → ℝ) (e : ℝ) : Prop where
  left : ∀ t ∈ Set.Icc 1 (5/4), f t < -e
  rising : ∀ t ∈ Set.Icc (6/5) (7/5), e < g t
  middle : ∀ t ∈ Set.Icc (27/20) (7/4), e < f t
  falling : ∀ t ∈ Set.Icc (17/10) (19/10), g t < -e
  right : ∀ t ∈ Set.Icc (15/8) 2, f t < -e

private lemma profile_signs : Signs (profile 1) (profile 2) (1 / 1000000) := by
  constructor
  · intro t ht
    obtain ⟨k, _, hk, hδ⟩ := cell_cover 0 10 (by decide) (by decide)
      (t := t) (by norm_num; exact ht)
    exact certified_neg (by decide) k ⟨ht.1, by linarith [ht.2]⟩ hδ ((sign_check k).1 hk)
  · intro t ht
    obtain ⟨k, hl, hu, hδ⟩ := cell_cover 8 16 (by decide) (by decide)
      (t := t) (by constructor <;> norm_num <;> linarith [ht.1,ht.2])
    exact certified_pos (by decide) k ⟨by linarith [ht.1], by linarith [ht.2]⟩ hδ
      ((sign_check k).2.1 hl hu)
  · intro t ht
    obtain ⟨k, hl, hu, hδ⟩ := cell_cover 14 30 (by decide) (by decide)
      (t := t) (by constructor <;> norm_num <;> linarith [ht.1,ht.2])
    exact certified_pos (by decide) k ⟨by linarith [ht.1], by linarith [ht.2]⟩ hδ
      ((sign_check k).2.2.1 hl hu)
  · intro t ht
    obtain ⟨k, hl, hu, hδ⟩ := cell_cover 28 36 (by decide) (by decide)
      (t := t) (by constructor <;> norm_num <;> linarith [ht.1,ht.2])
    exact certified_neg (by decide) k ⟨by linarith [ht.1], by linarith [ht.2]⟩ hδ
      ((sign_check k).2.2.2.1 hl hu)
  · intro t ht
    obtain ⟨k, hl, _, hδ⟩ := cell_cover 35 40 (by decide) (by decide)
      (t := t) (by constructor <;> norm_num <;> linarith [ht.1,ht.2])
    exact certified_neg (by decide) k ⟨by linarith [ht.1], ht.2⟩ hδ
      ((sign_check k).2.2.2.2 hl)

private lemma eventual_signs :
    ∀ᶠ m in atTop, Signs (scaled 1 (geom m)) (scaled 2 (geom m)) 0 := by
  have h₁ := (Metric.tendstoUniformlyOn_iff.mp (scaled_uniform (r := 1) (by decide)))
    (1 / 1000000) (by norm_num)
  have h₂ := (Metric.tendstoUniformlyOn_iff.mp (scaled_uniform (r := 2) (by decide)))
    (1 / 1000000) (by norm_num)
  have hbound {u v t : ℝ} (hu : 1 ≤ u) (hv : v ≤ 2) (ht : t ∈ Set.Icc u v) :
      t ∈ Set.Icc (1 : ℝ) 2 := ⟨hu.trans ht.1, ht.2.trans hv⟩
  filter_upwards [h₁, h₂] with m hm₁ hm₂
  constructor
  · intro t ht
    have h := hm₁ t (hbound (by norm_num) (by norm_num) ht)
    rw [Real.dist_eq, abs_lt] at h
    linarith [h.1, profile_signs.left t ht]
  · intro t ht
    have h := hm₂ t (hbound (by norm_num) (by norm_num) ht)
    rw [Real.dist_eq, abs_lt] at h
    linarith [h.2, profile_signs.rising t ht]
  · intro t ht
    have h := hm₁ t (hbound (by norm_num) (by norm_num) ht)
    rw [Real.dist_eq, abs_lt] at h
    linarith [h.2, profile_signs.middle t ht]
  · intro t ht
    have h := hm₂ t (hbound (by norm_num) (by norm_num) ht)
    rw [Real.dist_eq, abs_lt] at h
    linarith [h.1, profile_signs.falling t ht]
  · intro t ht
    have h := hm₁ t (hbound (by norm_num) (by norm_num) ht)
    rw [Real.dist_eq, abs_lt] at h
    linarith [h.1, profile_signs.right t ht]

private lemma geom_inv_pow (m : ℕ) : geom m = ((2 : ℝ) ^ m)⁻¹ := by
  simp [geom, inv_pow]

private lemma geom_scale_low (m n : ℕ) :
    (1 : ℝ) ≤ n * geom m ↔ 2 ^ m ≤ n := by
  rw [geom_inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity), one_mul]
  exact_mod_cast (Iff.rfl : 2 ^ m ≤ n ↔ 2 ^ m ≤ n)

private lemma geom_scale_high (m n : ℕ) :
    (n : ℝ) * geom m < 2 ↔ n < 2 ^ (m+1) := by
  rw [geom_inv_pow, ← div_eq_mul_inv, div_lt_iff₀ (by positivity), pow_succ']
  exact_mod_cast (Iff.rfl : n < 2 * 2 ^ m ↔ n < 2 * 2 ^ m)

private lemma grid_crossing (m : ℕ) (hm : 1 ≤ m) (hsmall : geom m ≤ 1 / 20)
    (hs : Signs (scaled 1 (geom m)) (scaled 2 (geom m)) 0) :
    (∃! n, IsLoc n ∧ 2 ^ m ≤ n ∧ n < 2 ^ (m+1)) ∧
      ∀ n, IsLoc n → 2 ^ m ≤ n → n < 2 ^ (m+1) →
        5/4 < (n : ℝ) * geom m ∧ (n : ℝ) * geom m < 7/5 := by
  classical
  let t := fun n : ℕ => (n : ℝ) * geom m
  have ht : StrictMono t := fun i j hij =>
    mul_lt_mul_of_pos_right (by exact_mod_cast hij) (geom_pos m)
  have hstep (n : ℕ) : t (n+1) = t n + geom m := by simp [t, Nat.cast_succ, add_mul]
  have htwo : (2 : ℕ) ≤ 2 ^ m := by
    simpa using (Nat.pow_le_pow_right Nat.zero_lt_two hm)
  have hlo : t (2 ^ m) = 1 := by simp [t, geom_inv_pow, ← div_eq_mul_inv]
  have hleft (n : ℕ) (hn : 2 ≤ n) (h : t n ∈ Set.Icc 1 (5/4)) : D n < 0 := by
    have hh := hs.left _ h
    change scaled 1 (geom m) (n * geom m) < -0 at hh
    rw [scaled_D m n hn, neg_zero] at hh
    exact neg_of_mul_neg_right hh (inv_pos.mpr (geom_pos m)).le
  have hmiddle (n : ℕ) (hn : 2 ≤ n) (h : t n ∈ Set.Icc (27/20) (7/4)) : 0 < D n := by
    have hh := hs.middle _ h
    change 0 < scaled 1 (geom m) (n * geom m) at hh
    rw [scaled_D m n hn] at hh
    exact (mul_pos_iff_of_pos_left (inv_pos.mpr (geom_pos m))).mp hh
  have hright (n : ℕ) (hn : 2 ≤ n) (h : t n ∈ Set.Icc (15/8) 2) : D n < 0 := by
    have hh := hs.right _ h
    change scaled 1 (geom m) (n * geom m) < -0 at hh
    rw [scaled_D m n hn, neg_zero] at hh
    exact neg_of_mul_neg_right hh (inv_pos.mpr (geom_pos m)).le
  have hrising (n : ℕ) (hn : 2 ≤ n) (h : t n ∈ Set.Icc (6/5) (7/5)) : D n < D (n+1) := by
    have hh := hs.rising _ h
    change 0 < scaled 2 (geom m) (n * geom m) at hh
    rw [scaled_DD m n hn] at hh
    exact sub_pos.mp ((mul_pos_iff_of_pos_left (pow_pos (inv_pos.mpr (geom_pos m)) _)).mp hh)
  have hfalling (n : ℕ) (hn : 2 ≤ n) (h : t n ∈ Set.Icc (17/10) (19/10)) : D (n+1) < D n := by
    have hh := hs.falling _ h
    change scaled 2 (geom m) (n * geom m) < -0 at hh
    rw [scaled_DD m n hn, neg_zero] at hh
    exact sub_neg.mp (neg_of_mul_neg_right hh (pow_pos (inv_pos.mpr (geom_pos m)) _).le)
  have h0 : D (2 ^ m) < 0 := hleft _ htwo (by rw [hlo]; norm_num)
  let N : ℕ := 3 * 2 ^ (m-1)
  have htN : t N = 3/2 := by
    have hsub : m - 1 + 1 = m := by omega
    simp only [N, t, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, geom_inv_pow]
    rw [← hsub, Nat.add_sub_cancel, pow_succ]
    field_simp
  have hN₀ : (2 : ℕ) ^ m ≤ N := (geom_scale_low _ _).mp (by change 1 ≤ t N; rw [htN]; norm_num)
  have hN₁ : N < (2 : ℕ) ^ (m+1) := (geom_scale_high _ _).mp
    (by change t N < 2; rw [htN]; norm_num)
  have hN : ∃ n, 2 ^ m ≤ n ∧ 0 < D n :=
    ⟨N, hN₀, hmiddle _ (htwo.trans hN₀) (by rw [htN]; norm_num)⟩
  let b := Nat.find hN
  have hb : 2 ^ m ≤ b ∧ 0 < D b := Nat.find_spec hN
  have hbl : 2 ^ m < b := lt_of_le_of_ne hb.1 (by intro he; rw [he] at h0; linarith [hb.2])
  have hbu : b < 2 ^ (m+1) := (Nat.find_min' hN ⟨hN₀, hmiddle _ (htwo.trans hN₀)
    (by rw [htN]; norm_num)⟩).trans_lt hN₁
  have hbp : D (b-1) < 0 := by
    have hnot := Nat.find_min hN (m := b-1) (by dsimp [b] at hbl ⊢; omega)
    have hle : 2 ^ m ≤ b - 1 := by omega
    exact lt_of_le_of_ne (le_of_not_gt (fun h => hnot ⟨hle,h⟩)) (D_ne_zero _)
  have hbloc : IsLoc b := (loc_iff b (by omega)).2 ⟨hbp,hb.2⟩
  have hwind (n : ℕ) (hL : IsLoc n) (hn₀ : 2 ^ m ≤ n) (hn₁ : n < 2 ^ (m+1)) :
      5/4 < t n ∧ t n < 7/5 := by
    have hcross := (loc_iff n (by omega)).mp hL
    have hn : 2 ^ m < n := lt_of_le_of_ne hn₀ (by intro he; rw [he] at h0; linarith [hcross.2])
    have htp : t n = t (n-1) + geom m := by rw [← hstep, Nat.sub_add_cancel (by omega)]
    have ht₀ : 1 ≤ t n := (geom_scale_low _ _).2 hn₀
    have ht₁ : t n < 2 := (geom_scale_high _ _).2 hn₁
    have hnl : 5/4 < t n := lt_of_not_ge fun h =>
      (hleft n (htwo.trans hn₀) ⟨ht₀,h⟩).not_gt hcross.2
    have hnu : t n < 7/5 := by
      by_contra! h
      have hprev : 27/20 ≤ t (n-1) := by linarith
      have hnprev : 2 ≤ n-1 := by omega
      by_cases hpos : t (n-1) ≤ 7/4
      · exact (hmiddle _ hnprev ⟨hprev,hpos⟩).not_gt hcross.1
      have hright' : t n < 15/8 :=
        lt_of_not_ge fun hh => (hright _ (htwo.trans hn₀) ⟨hh,ht₁.le⟩).not_gt hcross.2
      have hfall := hfalling (n-1) hnprev ⟨by linarith, by linarith [geom_pos m]⟩
      rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at hfall
      linarith [hcross.1, hcross.2]
    exact ⟨hnl,hnu⟩
  refine ⟨⟨b, ⟨hbloc,hb.1,hbu⟩, ?_⟩, hwind⟩
  rintro n ⟨hL,hn₀,hn₁⟩
  have hcross := (loc_iff n (by omega)).mp hL
  have hnu := (hwind n hL hn₀ hn₁).2
  have hbn : b ≤ n := Nat.find_min' hN ⟨hn₀,hcross.2⟩
  by_contra! hne
  have hbn' : b ≤ n-1 := by omega
  have hbl' := (hwind b hbloc hb.1 hbu).1
  have hmono : MonotoneOn D (Set.Icc b (n-1)) := by
    apply monotoneOn_of_le_add_one Set.ordConnected_Icc
    intro k _ hk hks
    apply (hrising k ((htwo.trans hb.1).trans hk.1) ?_).le
    exact ⟨by linarith [ht.monotone hk.1], (ht.monotone (hk.2.trans (Nat.sub_le _ _))).trans hnu.le⟩
  linarith [hmono (show b ∈ Set.Icc b (n-1) from ⟨le_rfl,hbn'⟩)
    (show n-1 ∈ Set.Icc b (n-1) from ⟨hbn',le_rfl⟩) hbn', hb.2, hcross.1]

private lemma min_root :
    ∃ c ∈ Set.Ioo (6/5 : ℝ) (7/5), profile 1 c = 0 ∧
      StrictMonoOn (profile 1) (Set.Icc (6/5) (7/5)) := by
  have hcont : ContinuousOn (profile 1) (Set.Icc (6/5) (7/5)) := by
    intro t ht
    exact (profile_continuous (by decide) (by linarith [ht.1])
      (by linarith [ht.2])).continuousWithinAt
  have hm : StrictMonoOn (profile 1) (Set.Icc (6/5) (7/5)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hcont
    intro t ht
    rw [interior_Icc] at ht
    rw [(profile_deriv (by linarith [ht.1]) (by linarith [ht.2])).deriv]
    have := profile_signs.rising t ⟨ht.1.le,ht.2.le⟩
    linarith
  have hl : profile 1 (6/5) < 0 := (profile_signs.left _ (by constructor <;> norm_num)).trans
    (by norm_num)
  have hu : 0 < profile 1 (7/5) := lt_trans (by norm_num)
    (profile_signs.middle _ (by constructor <;> norm_num))
  obtain ⟨c,hc,hcz⟩ := intermediate_value_Icc (by norm_num : (6/5:ℝ) ≤ 7/5) hcont
    (show 0 ∈ Set.Icc (profile 1 (6/5)) (profile 1 (7/5)) from ⟨hl.le,hu.le⟩)
  exact ⟨c, ⟨lt_of_le_of_ne hc.1 (by rintro rfl; linarith),
    lt_of_le_of_ne hc.2 (by rintro rfl; linarith)⟩, hcz,hm⟩

private theorem conclusion :
    Tendsto (fun n : ℕ => (Nat.nth IsLoc n : ℝ) / Nat.nth IsLoc (n - 1)) atTop (𝓝 2) := by
  classical
  have hsmall : ∀ᶠ m in atTop, geom m ≤ 1/20 :=
    (geom_tendsto.eventually (gt_mem_nhds (show (0 : ℝ) < 1/20 by norm_num))).mono
      (fun _ h => h.le)
  obtain ⟨M,hM⟩ := eventually_atTop.mp (eventually_ge_atTop (1 : ℕ) |>.and
    (hsmall.and eventual_signs))
  have hMs (m : ℕ) := hM (M+m) (Nat.le_add_right _ _)
  have hg (m : ℕ) := grid_crossing (M+m) (hMs m).1 (hMs m).2.1 (hMs m).2.2
  choose b hb huniq using fun m => (hg m).1
  obtain ⟨c,hc,hcz,hmono⟩ := min_root
  refine dyadic_ratio M b c (by linarith [hc.1]) hb
    (fun m n hn hl hu => huniq m n ⟨hn,hl,hu⟩) ?_
  have hshift : Tendsto (fun m : ℕ => M+m) atTop atTop := by
    simpa [Nat.add_comm] using tendsto_add_atTop_nat M
  rw [Metric.tendsto_nhds]
  intro ε hε
  let l : ℝ := max (6/5) (c-ε/2)
  let u : ℝ := min (7/5) (c+ε/2)
  have hlc : l < c := max_lt_iff.mpr ⟨hc.1,by linarith⟩
  have hcu : c < u := lt_min_iff.mpr ⟨hc.2,by linarith⟩
  have hl : l ∈ Set.Icc (6/5) (7/5) := ⟨le_max_left _ _, hlc.le.trans hc.2.le⟩
  have hu : u ∈ Set.Icc (6/5) (7/5) := ⟨hc.1.le.trans hcu.le, min_le_left _ _⟩
  have hfl : profile 1 l < 0 := hcz ▸ hmono hl ⟨hc.1.le,hc.2.le⟩ hlc
  have hfu : 0 < profile 1 u := hcz ▸ hmono ⟨hc.1.le,hc.2.le⟩ hu hcu
  let d := min (-profile 1 l) (profile 1 u)
  have hd : 0 < d := lt_min_iff.mpr ⟨neg_pos.mpr hfl,hfu⟩
  have hclose := hshift.eventually
    ((Metric.tendstoUniformlyOn_iff.mp (scaled_uniform (r := 1) (by decide))) d hd)
  have hstep := (geom_tendsto.comp hshift).eventually (gt_mem_nhds (show 0 < ε/2 by linarith))
  filter_upwards [hclose, hstep] with m hm hs
  have hbwin := (hg m).2 (b m) (hb m).1 (hb m).2.1 (hb m).2.2
  let t := (b m : ℝ) * geom (M+m)
  let w := ((b m - 1 : ℕ) : ℝ) * geom (M+m)
  have htwo : (2 : ℕ) ≤ 2 ^ (M+m) := by
    simpa using (Nat.pow_le_pow_right Nat.zero_lt_two (hMs m).1)
  have hbn : 2 ≤ b m := htwo.trans (hb m).2.1
  have htw : t = w + geom (M+m) := by
    dsimp [t,w]
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have ht' : t ∈ Set.Icc (6/5) (7/5) := ⟨by linarith [hbwin.1],hbwin.2.le⟩
  have hw' : w ∈ Set.Icc (6/5) (7/5) := ⟨by linarith [hbwin.1,(hMs m).2.1],
    by linarith [hbwin.2,geom_pos (M+m)]⟩
  have hbprev : 2 ≤ b m - 1 := by
    have hbl : 2 ^ (M+m) < b m := by
      apply lt_of_le_of_ne (hb m).2.1
      intro he
      have heq : t = 1 := by
        simp [t, ← he, geom_inv_pow]
      linarith [hbwin.1]
    omega
  have hsg := (loc_iff (b m) (by omega)).mp (hb m).1
  have hc_t := hm t ⟨by linarith [ht'.1], by linarith [ht'.2]⟩
  have hc_w := hm w ⟨by linarith [hw'.1], by linarith [hw'.2]⟩
  rw [Real.dist_eq, abs_lt, scaled_D _ _ hbn] at hc_t
  rw [Real.dist_eq, abs_lt, scaled_D _ _ hbprev] at hc_w
  have hlt : l < t := by
    by_contra! h
    have hf := hmono.monotoneOn ht' hl h
    have hpos := mul_pos (inv_pos.mpr (geom_pos (M+m))) hsg.2
    linarith [hc_t.1, (min_le_left (-profile 1 l) (profile 1 u) : d ≤ -profile 1 l)]
  have hwu : w < u := by
    by_contra! h
    have hf := hmono.monotoneOn hu hw' h
    have hneg := mul_neg_of_pos_of_neg (inv_pos.mpr (geom_pos (M+m))) hsg.1
    linarith [hc_w.2, (min_le_right (-profile 1 l) (profile 1 u) : d ≤ profile 1 u)]
  change geom (M + m) < ε/2 at hs
  change dist ((b m : ℝ) / 2 ^ (M+m)) c < ε
  rw [div_eq_mul_inv, ← geom_inv_pow, Real.dist_eq, abs_lt]
  change -ε < t-c ∧ t-c < ε
  exact ⟨by linarith [le_max_right (6/5 : ℝ) (c-ε/2)],
    by linarith [min_le_right (7/5 : ℝ) (c+ε/2)]⟩

private lemma abs_exp_sub_exp_le_of_le {a b u : ℝ} (ha : a ≤ u) (hb : b ≤ u) :
    |Real.exp a - Real.exp b| ≤ Real.exp u * |a - b| := by
  rcases le_total a b with hab | hba
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr hab)),
        abs_of_nonpos (sub_nonpos.mpr hab), neg_sub, neg_sub]
    have h1 : (a - b) + 1 ≤ Real.exp (a - b) := Real.add_one_le_exp (a - b)
    have h2 : Real.exp b * (1 - Real.exp (a - b)) = Real.exp b - Real.exp a := by
      rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
    have h3 : 1 - Real.exp (a - b) ≤ b - a := by linarith
    calc Real.exp b - Real.exp a
        = Real.exp b * (1 - Real.exp (a - b)) := h2.symm
      _ ≤ Real.exp b * (b - a) := mul_le_mul_of_nonneg_left h3 (Real.exp_pos b).le
      _ ≤ Real.exp u * (b - a) := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hb) (by linarith)
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hba)),
        abs_of_nonneg (sub_nonneg.mpr hba)]
    have h1 : (b - a) + 1 ≤ Real.exp (b - a) := Real.add_one_le_exp (b - a)
    have h2 : Real.exp a * (1 - Real.exp (b - a)) = Real.exp a - Real.exp b := by
      rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
    have h3 : 1 - Real.exp (b - a) ≤ a - b := by linarith
    calc Real.exp a - Real.exp b
        = Real.exp a * (1 - Real.exp (b - a)) := h2.symm
      _ ≤ Real.exp a * (a - b) := mul_le_mul_of_nonneg_left h3 (Real.exp_pos a).le
      _ ≤ Real.exp u * (a - b) := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ha) (by linarith)

private lemma poly_exp_bound (y : ℝ) (hy : 0 ≤ y) :
    y ^ 5 * Real.exp (-(y / 2)) ≤ 3840 := by
  have hpow := Real.pow_div_factorial_le_exp (y / 2) (by positivity) 5
  have hmul : (y / 2) ^ 5 ≤ Real.exp (y / 2) * ((Nat.factorial 5 : ℕ) : ℝ) := by
    rwa [div_le_iff₀ (by positivity)] at hpow
  have h1 : y ^ 5 ≤ 3840 * Real.exp (y / 2) := by
    have heq : (y / 2) ^ 5 = y ^ 5 / 32 := by ring
    norm_num [Nat.factorial] at hmul
    rw [heq] at hmul
    linarith
  have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-(y / 2))).le
  rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at h2
  exact h2

set_option maxHeartbeats 800000 in
private lemma term1_lip {h t : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1 / 20)
    (ht1 : 6 / 5 ≤ t) (ht2 : t ≤ 7 / 5) (j : ℤ) :
    |term 1 (h, t) j - term 1 (0, t) j| ≤ h * (100000000 * geom j.natAbs) := by
  set y := dy j
  have hy : 0 < y := dy_pos j
  have hth : 1 / 2 ≤ t - |h| := by rw [abs_of_pos hh0]; linarith
  have hd_h := decay_bound (h := h) (t := t) hy hth
  have hdec0 : decay 0 t y = Real.exp (-t * y) := by simp [decay]
  have hcoeff_h : coeff 1 h t y = y * (1 - (t + h) * y) := by
    unfold coeff; rw [abs_of_pos hh0]; norm_num
  have hcoeff_0 : coeff 1 0 t y = y * (1 - t * y) := by
    unfold coeff; rw [abs_zero]; norm_num
  have hmain : |term 1 (h, t) j - term 1 (0, t) j| ≤
      h * (12 * y ^ 2 + 24 * y ^ 3 + 24 * y ^ 4) * Real.exp (-(y / 2)) := by
    by_cases hhy : h * y < 1 / 2
    · have hu0 : 0 < h * y := mul_pos hh0 hy
      have hu1 : 0 < 1 - h * y := by linarith
      have hlog_hi : Real.log (1 - h * y) ≤ -(h * y) := by
        linarith [Real.log_le_sub_one_of_pos hu1]
      have hlog_lo : -(h * y) - 2 * (h * y) ^ 2 ≤ Real.log (1 - h * y) := by
        have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr hu1)
        rw [Real.log_inv] at hinv
        have hfrac : (1 - h * y)⁻¹ - 1 ≤ h * y + 2 * (h * y) ^ 2 := by
          rw [sub_le_iff_le_add, inv_le_iff_one_le_mul₀ hu1]
          have : (h * y + 2 * (h * y) ^ 2 + 1) * (1 - h * y) - 1 =
              (h * y) ^ 2 * (1 - 2 * (h * y)) := by ring
          nlinarith [sq_nonneg (h * y)]
        linarith
      have hdec_h : decay h t y = Real.exp (((t - h) / h) * Real.log (1 - h * y)) := by
        rw [decay, if_neg hh0.ne', abs_of_pos hh0, if_pos (by linarith),
            Real.rpow_def_of_pos hu1, mul_comm]
      have hexp_hi : ((t - h) / h) * Real.log (1 - h * y) ≤ -(t - h) * y := by
        have hpos : 0 ≤ (t - h) / h := div_nonneg (by linarith) hh0.le
        have h1 := mul_le_mul_of_nonneg_left hlog_hi hpos
        have h2 : (t - h) / h * -(h * y) = -(t - h) * y := by field_simp [hh0.ne']
        linarith
      have hexp_lo : -(t - h) * y - 2 * (t - h) * h * y ^ 2 ≤ ((t - h) / h) * Real.log (1 - h * y) := by
        have hpos : 0 ≤ (t - h) / h := div_nonneg (by linarith) hh0.le
        have h1 := mul_le_mul_of_nonneg_left hlog_lo hpos
        have h2 : (t - h) / h * (-(h * y) - 2 * (h * y) ^ 2) =
            -(t - h) * y - 2 * (t - h) * h * y ^ 2 := by field_simp [hh0.ne']
        linarith
      have hdiff_exp : |((t - h) / h) * Real.log (1 - h * y) - (-t * y)| ≤ h * (y + 3 * y ^ 2) := by
        rw [abs_le]
        constructor <;> nlinarith [sq_nonneg y]
      have hdec_diff : |decay h t y - decay 0 t y| ≤ Real.exp (-(y / 2)) * (h * (y + 3 * y ^ 2)) := by
        rw [hdec_h, hdec0]
        exact (abs_exp_sub_exp_le_of_le (by nlinarith) (by nlinarith)).trans
          (mul_le_mul_of_nonneg_left hdiff_exp (Real.exp_pos _).le)
      have hterm_eq : term 1 (h, t) j - term 1 (0, t) j =
          -(h * y ^ 2 * decay h t y) + (y * (1 - t * y)) * (decay h t y - decay 0 t y) := by
        change coeff 1 h t y * decay h t y - coeff 1 0 t y * decay 0 t y = _
        rw [hcoeff_h, hcoeff_0]
        ring
      rw [hterm_eq]
      have htri := abs_add_le (-(h * y ^ 2 * decay h t y)) ((y * (1 - t * y)) * (decay h t y - decay 0 t y))
      have h1 : |-(h * y ^ 2 * decay h t y)| ≤ (h * y ^ 2) * Real.exp (-(y / 2)) := by
        rw [abs_neg, abs_of_nonneg (mul_nonneg (by positivity) hd_h.1)]
        exact mul_le_mul_of_nonneg_left hd_h.2 (by positivity)
      have h2 : |y * (1 - t * y)| ≤ y * (1 + 2 * y) := by
        rw [abs_mul, abs_of_pos hy]
        have : |1 - t * y| ≤ 1 + 2 * y := by rw [abs_le]; constructor <;> nlinarith
        exact mul_le_mul_of_nonneg_left this hy.le
      have h3 : |(y * (1 - t * y)) * (decay h t y - decay 0 t y)| ≤
          (y * (1 + 2 * y)) * (Real.exp (-(y / 2)) * (h * (y + 3 * y ^ 2))) := by
        rw [abs_mul]
        exact mul_le_mul h2 hdec_diff (abs_nonneg _) (by positivity)
      have hsum : |-(h * y ^ 2 * decay h t y) + y * (1 - t * y) * (decay h t y - decay 0 t y)| ≤
          (h * y ^ 2) * Real.exp (-(y / 2)) +
          (y * (1 + 2 * y)) * (Real.exp (-(y / 2)) * (h * (y + 3 * y ^ 2))) :=
        htri.trans (add_le_add h1 h3)
      have hring : (h * y ^ 2) * Real.exp (-(y / 2)) +
          (y * (1 + 2 * y)) * (Real.exp (-(y / 2)) * (h * (y + 3 * y ^ 2))) =
          h * (2 * y ^ 2 + 5 * y ^ 3 + 6 * y ^ 4) * Real.exp (-(y / 2)) := by ring
      have hdom : h * (2 * y ^ 2 + 5 * y ^ 3 + 6 * y ^ 4) * Real.exp (-(y / 2)) ≤
          h * (12 * y ^ 2 + 24 * y ^ 3 + 24 * y ^ 4) * Real.exp (-(y / 2)) := by
        have hpoly : 2 * y ^ 2 + 5 * y ^ 3 + 6 * y ^ 4 ≤ 12 * y ^ 2 + 24 * y ^ 3 + 24 * y ^ 4 := by
          have hy2 : 0 ≤ y ^ 2 := sq_nonneg y
          have hy3 : 0 ≤ y ^ 3 := by positivity
          have hy4 : 0 ≤ y ^ 4 := by positivity
          linarith only [hy2, hy3, hy4]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpoly hh0.le) (Real.exp_pos _).le
      linarith
    · have h1le : 1 ≤ 2 * h * y := by linarith
      have hb1 : |term 1 (h, t) j| ≤ y * (1 + 2 * y) * Real.exp (-(y / 2)) := by
        change |coeff 1 h t y * decay h t y| ≤ _
        rw [hcoeff_h, abs_mul, abs_mul, abs_of_pos hy, abs_of_nonneg hd_h.1]
        have hc : |1 - (t + h) * y| ≤ 1 + 2 * y := by rw [abs_le]; constructor <;> nlinarith
        exact mul_le_mul (mul_le_mul_of_nonneg_left hc hy.le) hd_h.2 hd_h.1 (by positivity)
      have hb0 : |term 1 (0, t) j| ≤ y * (1 + 2 * y) * Real.exp (-(y / 2)) := by
        change |coeff 1 0 t y * decay 0 t y| ≤ _
        rw [hcoeff_0, hdec0, abs_mul, abs_mul, abs_of_pos hy, abs_of_pos (Real.exp_pos _)]
        have hc : |1 - t * y| ≤ 1 + 2 * y := by rw [abs_le]; constructor <;> nlinarith
        exact mul_le_mul (mul_le_mul_of_nonneg_left hc hy.le)
          (Real.exp_le_exp.mpr (by nlinarith)) (Real.exp_pos _).le (by positivity)
      have hsum : |term 1 (h, t) j - term 1 (0, t) j| ≤ 2 * y * (1 + 2 * y) * Real.exp (-(y / 2)) := by
        have := abs_sub (term 1 (h, t) j) (term 1 (0, t) j)
        linarith
      calc |term 1 (h, t) j - term 1 (0, t) j|
          ≤ 1 * (2 * y * (1 + 2 * y) * Real.exp (-(y / 2))) := by linarith
        _ ≤ (2 * h * y) * (2 * y * (1 + 2 * y) * Real.exp (-(y / 2))) :=
            mul_le_mul_of_nonneg_right h1le (by positivity)
        _ = h * (4 * y ^ 2 + 8 * y ^ 3) * Real.exp (-(y / 2)) := by ring
        _ ≤ h * (12 * y ^ 2 + 24 * y ^ 3 + 24 * y ^ 4) * Real.exp (-(y / 2)) := by
            have hpoly : 4 * y ^ 2 + 8 * y ^ 3 ≤ 12 * y ^ 2 + 24 * y ^ 3 + 24 * y ^ 4 := by
              have hy2 : 0 ≤ y ^ 2 := sq_nonneg y
              have hy3 : 0 ≤ y ^ 3 := by positivity
              have hy4 : 0 ≤ y ^ 4 := by positivity
              linarith only [hy2, hy3, hy4]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpoly hh0.le) (Real.exp_pos _).le
  apply hmain.trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hh0.le
  rcases j with j | j
  · have hy' : y = geom j := by
      change dy (Int.ofNat j) = geom j
      unfold dy geom; rw [Int.ofNat_eq_natCast, zpow_natCast]
    have hy1 : y ≤ 1 := hy' ▸ geom_le_one j
    have he1 : Real.exp (-(y / 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hnat : geom (Int.ofNat j).natAbs = y := by
      change geom j = y; exact hy'.symm
    rw [hnat]
    have hy2 : y ^ 2 ≤ y := by nlinarith only [hy, hy1]
    have hy3 : y ^ 3 ≤ y := by nlinarith only [hy, hy1, hy2]
    have hy4 : y ^ 4 ≤ y := by nlinarith only [hy, hy1, hy3]
    calc (12 * y ^ 2 + 24 * y ^ 3 + 24 * y ^ 4) * Real.exp (-(y / 2))
        ≤ (12 * y ^ 2 + 24 * y ^ 3 + 24 * y ^ 4) * 1 :=
          mul_le_mul_of_nonneg_left he1 (by positivity)
      _ ≤ 100000000 * y := by linarith
  · have hy' : y = (geom (j + 1))⁻¹ := by
      change dy (Int.negSucc j) = (geom (j + 1))⁻¹
      unfold dy geom; rw [Int.negSucc_eq, zpow_neg, ← Int.natCast_succ, zpow_natCast]
    have hnat : geom (Int.negSucc j).natAbs = y⁻¹ := by
      change geom (j + 1) = y⁻¹
      rw [hy', inv_inv]
    rw [hnat]
    have hge1 : (1 : ℝ) ≤ y := by
      rw [hy']
      exact (one_le_inv₀ (geom_pos _)).mpr (geom_le_one _)
    have hb5 := poly_exp_bound y hy.le
    have hmul : (12 * y ^ 2 + 24 * y ^ 3 + 24 * y ^ 4) * Real.exp (-(y / 2)) * y ≤
        60 * (y ^ 5 * Real.exp (-(y / 2))) := by
      have h25 : y ^ 3 ≤ y ^ 5 := pow_le_pow_right₀ hge1 (by decide)
      have h35 : y ^ 4 ≤ y ^ 5 := pow_le_pow_right₀ hge1 (by decide)
      have hpoly : 12 * y ^ 3 + 24 * y ^ 4 + 24 * y ^ 5 ≤ 60 * y ^ 5 := by linarith only [h25, h35]
      have hmul1 : (12 * y ^ 2 + 24 * y ^ 3 + 24 * y ^ 4) * Real.exp (-(y / 2)) * y =
          (12 * y ^ 3 + 24 * y ^ 4 + 24 * y ^ 5) * Real.exp (-(y / 2)) := by ring
      rw [hmul1, show 60 * (y ^ 5 * Real.exp (-(y / 2))) = (60 * y ^ 5) * Real.exp (-(y / 2)) by ring]
      exact mul_le_mul_of_nonneg_right hpoly (Real.exp_pos _).le
    have hle : (12 * y ^ 2 + 24 * y ^ 3 + 24 * y ^ 4) * Real.exp (-(y / 2)) * y ≤ 100000000 := by
      linarith
    rw [← div_eq_mul_inv, le_div_iff₀ hy]
    exact hle

private noncomputable def lipConst : ℝ := ∑' j : ℤ, (100000000 * geom j.natAbs)

private lemma lipConst_nonneg : 0 ≤ lipConst :=
  tsum_nonneg (fun j => mul_nonneg (by norm_num) (geom_pos _).le)

private lemma scaled1_sub_profile1_le {h t : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1 / 20)
    (ht1 : 6 / 5 ≤ t) (ht2 : t ≤ 7 / 5) :
    |scaled 1 h t - profile 1 t| ≤ lipConst * h := by
  have hs1 : Summable (fun j : ℤ => term 1 (h, t) j) :=
    envelope_summable.of_norm_bounded (bound_term (by decide)
      (by rw [abs_of_pos hh0]; linarith) (by rw [abs_of_pos hh0]; linarith))
  have hs0 : Summable (fun j : ℤ => term 1 (0, t) j) :=
    envelope_summable.of_norm_bounded (bound_term (by decide)
      (by simp; linarith) (by simp; linarith))
  have hdom : Summable (fun j : ℤ => h * (100000000 * geom j.natAbs)) := by
    refine (envelope_summable.mul_left (2000 * h)).congr (fun j => ?_)
    unfold envelope; ring
  have heq : scaled 1 h t - profile 1 t = ∑' j : ℤ, (term 1 (h, t) j - term 1 (0, t) j) :=
    (hs1.tsum_sub hs0).symm
  rw [heq]
  calc |∑' j : ℤ, (term 1 (h, t) j - term 1 (0, t) j)|
      = ‖∑' j : ℤ, (term 1 (h, t) j - term 1 (0, t) j)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∑' j : ℤ, ‖term 1 (h, t) j - term 1 (0, t) j‖ :=
        norm_tsum_le_tsum_norm (hs1.sub hs0).norm
    _ = ∑' j : ℤ, |term 1 (h, t) j - term 1 (0, t) j| := by simp only [Real.norm_eq_abs]
    _ ≤ ∑' j : ℤ, (h * (100000000 * geom j.natAbs)) :=
        Summable.tsum_le_tsum (fun j => term1_lip hh0 hh1 ht1 ht2 j)
          (hs1.sub hs0).abs hdom
    _ = h * lipConst := tsum_mul_left
    _ = lipConst * h := mul_comm _ _

private lemma profile1_lower_slope {x y : ℝ} (hx : x ∈ Set.Icc (6 / 5 : ℝ) (7 / 5))
    (hy : y ∈ Set.Icc (6 / 5 : ℝ) (7 / 5)) (hxy : x ≤ y) :
    (1 / 1000000 : ℝ) * (y - x) ≤ profile 1 y - profile 1 x := by
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · simp
  have hcont : ContinuousOn (profile 1) (Set.Icc x y) := by
    intro t ht
    exact (profile_continuous (by decide) (by linarith [hx.1, ht.1])
      (by linarith [hy.2, ht.2])).continuousWithinAt
  have hdiff : ∀ t ∈ Set.Ioo x y, HasDerivAt (profile 1) (profile 2 t) t := by
    intro t ht
    exact profile_deriv (by linarith [hx.1, ht.1]) (by linarith [hy.2, ht.2])
  obtain ⟨ξ, hξ, hEq⟩ := exists_hasDerivAt_eq_slope (profile 1) (profile 2) hlt hcont hdiff
  have hξ_mem : ξ ∈ Set.Icc (6 / 5 : ℝ) (7 / 5) := ⟨by linarith [hx.1, hξ.1], by linarith [hy.2, hξ.2]⟩
  have hpos := profile_signs.rising ξ hξ_mem
  have hdiff_pos : 0 < y - x := sub_pos.mpr hlt
  have hmul := (eq_div_iff hdiff_pos.ne').mp hEq
  nlinarith

theorem h2_proved : OMA.R_oeis_a372485_R1.H2 := by
  classical
  intro f hf _
  have hfeq : ∀ n : ℕ, f n = (p n : ℝ) := fun n =>
    (hf n).trans (OMA.R_oeis_a372485_R1.success_law n).symm
  have hloc_eq : ∀ n : ℕ, (1 ≤ n ∧ f (n - 1) > f n ∧ f (n + 1) > f n) ↔ IsLoc n := by
    intro n
    simp only [IsLoc, hfeq, gt_iff_lt]
    exact_mod_cast Iff.rfl
  have hsmall : ∀ᶠ m in atTop, geom m ≤ 1 / 20 :=
    (geom_tendsto.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 20 by norm_num))).mono
      (fun _ h => h.le)
  obtain ⟨M, hM⟩ := eventually_atTop.mp (eventually_ge_atTop (1 : ℕ) |>.and
    (hsmall.and eventual_signs))
  have hMs (m : ℕ) := hM (M + m) (Nat.le_add_right _ _)
  have hg (m : ℕ) := grid_crossing (M + m) (hMs m).1 (hMs m).2.1 (hMs m).2.2
  choose b hb huniq using fun m => (hg m).1
  obtain ⟨c, hc, hcz, _⟩ := min_root
  refine ⟨b, c * (2 : ℝ) ^ M, 1000000 * lipConst + 1,
    mul_pos (by linarith [hc.1]) (by positivity), ?_, ?_, ?_, ?_⟩
  · refine strictMono_nat_of_lt_succ (fun m => lt_of_lt_of_le (hb m).2.2 ?_)
    have hpow : 2 ^ (M + m + 1) = 2 ^ (M + (m + 1)) := by ring_nf
    exact hpow ▸ (hb (m + 1)).2.1
  · intro m
    exact (hloc_eq (b m)).mpr (hb m).1
  · intro m j hj1 hj2 hjloc
    have hlocj : IsLoc j := (hloc_eq j).mp hjloc
    rcases lt_or_ge j (2 ^ (M + m + 1)) with hlt | hge
    · have heq := huniq m j ⟨hlocj, le_trans (hb m).2.1 hj1.le, hlt⟩
      omega
    · have hpow : 2 ^ (M + m + 1) = 2 ^ (M + (m + 1)) := by ring_nf
      have heq := huniq (m + 1) j ⟨hlocj, hpow ▸ hge, lt_trans hj2 (hb (m + 1)).2.2⟩
      omega
  · intro m
    have hbwin := (hg m).2 (b m) (hb m).1 (hb m).2.1 (hb m).2.2
    let t := (b m : ℝ) * geom (M + m)
    let w := ((b m - 1 : ℕ) : ℝ) * geom (M + m)
    have h2pow : 2 ≤ 2 ^ (M + m) := by
      simpa using Nat.pow_le_pow_right Nat.zero_lt_two (hMs m).1
    have hbn : 2 ≤ b m := h2pow.trans (hb m).2.1
    have hbm1 : (1 : ℕ) ≤ b m := by omega
    have hw_eq : w = t - geom (M + m) := by
      dsimp only [t, w]
      rw [Nat.cast_sub hbm1, Nat.cast_one]
      ring
    have ht_mem : t ∈ Set.Icc (6 / 5 : ℝ) (7 / 5) := ⟨by linarith [hbwin.1], hbwin.2.le⟩
    have hw_mem : w ∈ Set.Icc (6 / 5 : ℝ) (7 / 5) :=
      ⟨by linarith [hbwin.1, (hMs m).2.1, hw_eq], by linarith [hbwin.2, geom_pos (M + m), hw_eq]⟩
    have hc_mem : c ∈ Set.Icc (6 / 5 : ℝ) (7 / 5) := ⟨hc.1.le, hc.2.le⟩
    have hbprev : 2 ≤ b m - 1 := by
      have hbl : 2 ^ (M + m) < b m := by
        apply lt_of_le_of_ne (hb m).2.1
        intro he
        have heq : t = 1 := by simp [t, ← he, geom_inv_pow]
        linarith [hbwin.1]
      omega
    have hsg := (loc_iff (b m) (by omega)).mp (hb m).1
    have hst_pos : 0 < scaled 1 (geom (M + m)) t := by
      rw [scaled_D (M + m) (b m) hbn]
      exact mul_pos (inv_pos.mpr (geom_pos _)) hsg.2
    have hsw_neg : scaled 1 (geom (M + m)) w < 0 := by
      rw [scaled_D (M + m) (b m - 1) hbprev]
      exact mul_neg_of_pos_of_neg (inv_pos.mpr (geom_pos _)) hsg.1
    have hlip_t := scaled1_sub_profile1_le (geom_pos (M + m)) (hMs m).2.1 ht_mem.1 ht_mem.2
    have hlip_w := scaled1_sub_profile1_le (geom_pos (M + m)) (hMs m).2.1 hw_mem.1 hw_mem.2
    have hp_t : -(lipConst * geom (M + m)) < profile 1 t := by
      linarith [(abs_le.mp hlip_t).2]
    have hp_w : profile 1 w < lipConst * geom (M + m) := by
      linarith [(abs_le.mp hlip_w).1]
    have hCnn : 0 ≤ lipConst * geom (M + m) := mul_nonneg lipConst_nonneg (geom_pos _).le
    have ht_lo : c - 1000000 * lipConst * geom (M + m) ≤ t := by
      rcases le_or_gt c t with hct | htc
      · linarith
      · have hsl := profile1_lower_slope ht_mem hc_mem htc.le
        rw [hcz] at hsl
        linarith
    have hw_hi : w ≤ c + 1000000 * lipConst * geom (M + m) := by
      rcases le_or_gt w c with hwc | hcw
      · linarith
      · have hsl := profile1_lower_slope hc_mem hw_mem hcw.le
        rw [hcz] at hsl
        linarith
    have ht_diff : |t - c| ≤ (1000000 * lipConst + 1) * geom (M + m) := by
      have hgpos := geom_pos (M + m)
      rw [abs_le]
      constructor <;> nlinarith [hw_eq]
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (M + m) := by positivity
    have hscaled_eq : (b m : ℝ) - c * (2 : ℝ) ^ M * (2 : ℝ) ^ m = (t - c) * (2 : ℝ) ^ (M + m) := by
      dsimp only [t]
      rw [geom_inv_pow, pow_add]
      field_simp
    rw [hscaled_eq, abs_mul, abs_of_pos hpow_pos]
    calc |t - c| * (2 : ℝ) ^ (M + m)
        ≤ ((1000000 * lipConst + 1) * geom (M + m)) * (2 : ℝ) ^ (M + m) :=
          mul_le_mul_of_nonneg_right ht_diff hpow_pos.le
      _ = 1000000 * lipConst + 1 := by rw [geom_inv_pow]; field_simp

end OMA.A372485Proof

theorem OMA.solution : OMA.R_oeis_a372485_R1.H2 :=
  OMA.A372485Proof.h2_proved
