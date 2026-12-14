import OMAStatements.S_mo_392003

open Set Filter Topology
namespace OMA.S_mo_392003

lemma cmp_increment {d : ℝ} {f g F G : ℝ → ℝ}
    (hf : ∀ x ∈ Ioc 0 d, HasDerivAt f (F x) x)
    (hg : ∀ x ∈ Ioc 0 d, HasDerivAt g (G x) x)
    (h : ∀ x ∈ Ioc 0 d, |F x| ≤ G x)
    {s t : ℝ} (hs : s ∈ Ioc 0 d) (ht : t ∈ Ioc 0 d) (hst : s ≤ t) :
    |f t - f s| ≤ g t - g s := by
  have hp : MonotoneOn (fun x => g x + f x) (Ioc 0 d) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioc 0 d)
      (fun x hx => ((hg x hx).add (hf x hx)).continuousAt.continuousWithinAt)
      (f' := fun x => G x + F x)
      (fun x hx => ((hg x (interior_subset hx)).add (hf x (interior_subset hx))).hasDerivWithinAt)
      (fun x hx => by linarith [(abs_le.mp (h x (interior_subset hx))).1])
  have hm : MonotoneOn (fun x => g x - f x) (Ioc 0 d) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioc 0 d)
      (fun x hx => ((hg x hx).sub (hf x hx)).continuousAt.continuousWithinAt)
      (f' := fun x => G x - F x)
      (fun x hx => ((hg x (interior_subset hx)).sub (hf x (interior_subset hx))).hasDerivWithinAt)
      (fun x hx => by linarith [(abs_le.mp (h x (interior_subset hx))).2])
  have h₁ := hp hs ht hst
  have h₂ := hm hs ht hst
  dsimp at h₁ h₂
  exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma pow_deriv_aux {c p x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => c * t ^ p) (c * p * x ^ (p - 1)) x := by
  have h := (Real.hasDerivAt_rpow_const (x := x) (p := p) (Or.inl hx.ne')).const_mul c
  simpa only [mul_assoc] using h

lemma local_interval_mem {d : ℝ} (hd : 0 < d) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioc 0 d := by
  have h : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioo 0 d :=
    inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hd))
  exact h.mono fun _ ht => ⟨ht.1, ht.2.le⟩

lemma cmp_zero {d : ℝ} {f g F G : ℝ → ℝ}
    (hf : ∀ x ∈ Ioc 0 d, HasDerivAt f (F x) x)
    (hg : ∀ x ∈ Ioc 0 d, HasDerivAt g (G x) x)
    (h : ∀ x ∈ Ioc 0 d, |F x| ≤ G x)
    (hf₀ : Tendsto f (𝓝[>] 0) (𝓝 0)) (hg₀ : Tendsto g (𝓝[>] 0) (𝓝 0))
    {t : ℝ} (ht : t ∈ Ioc 0 d) : |f t| ≤ g t := by
  have ha := ((tendsto_const_nhds (x := f t)).sub hf₀).abs
  have hb := (tendsto_const_nhds (x := g t)).sub hg₀
  have hle := le_of_tendsto_of_tendsto ha hb
    ((local_interval_mem ht.1).mono fun s hs =>
      cmp_increment hf hg h ⟨hs.1, hs.2.trans ht.2⟩ ht hs.2)
  simpa only [sub_zero] using hle

lemma abs_reverse_aux (u v : ℝ) : |u| ≤ |v| + |v - u| := by
  calc
    |u| = |v + -(v - u)| := by ring_nf
    _ ≤ |v| + |v - u| := by simpa only [abs_neg] using abs_add_le v (-(v - u))

lemma grow_power {d p K : ℝ} {f v : ℝ → ℝ} (hd : 0 < d) (hd₁ : d ≤ 1)
    (hp : 0 < p) (hK : 0 ≤ K)
    (hf : ∀ t ∈ Ioc 0 d, HasDerivAt f (v t) t)
    (hv : ∀ t ∈ Ioc 0 d, |v t| ≤ K * t ^ (-p - 1)) :
    ∃ C ≥ 0, ∀ t ∈ Ioc 0 d, |f t| ≤ C * t ^ (-p) := by
  have hc : 0 ≤ K / p := div_nonneg hK hp.le
  refine ⟨|f d| + K / p, add_nonneg (abs_nonneg _) hc, ?_⟩
  intro t ht
  have hg : ∀ x ∈ Ioc 0 d,
      HasDerivAt (fun x => -(K / p) * x ^ (-p)) (K * x ^ (-p - 1)) x := by
    intro x hx
    have h := pow_deriv_aux (c := -(K / p)) (p := -p) hx.1
    have he : -(K / p) * -p = K := by field_simp
    rwa [he] at h
  have hi := cmp_increment hf hg hv ht ⟨hd, le_rfl⟩ ht.2
  have hdpos : 0 ≤ (K / p) * d ^ (-p) :=
    mul_nonneg hc (Real.rpow_nonneg hd.le _)
  have ht₁ : 1 ≤ t ^ (-p) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht.1 (ht.2.trans hd₁) (by linarith)
  have hm := mul_le_mul_of_nonneg_left ht₁ (abs_nonneg (f d))
  linarith only [hi, hdpos, hm, abs_reverse_aux (f t) (f d)]

lemma grow_const {d K : ℝ} {f v : ℝ → ℝ} (hd : 0 < d) (hK : 0 ≤ K)
    (hf : ∀ t ∈ Ioc 0 d, HasDerivAt f (v t) t)
    (hv : ∀ t ∈ Ioc 0 d, |v t| ≤ K) :
    ∃ C ≥ 0, ∀ t ∈ Ioc 0 d, |f t| ≤ C := by
  refine ⟨|f d| + K * d, add_nonneg (abs_nonneg _) (mul_nonneg hK hd.le), ?_⟩
  intro t ht
  have hg : ∀ x ∈ Ioc 0 d, HasDerivAt (fun x => K * x) K x := by
    intro x _
    simpa using (hasDerivAt_id x).const_mul K
  have hi := cmp_increment hf hg hv ht ⟨hd, le_rfl⟩ ht.2
  linarith only [hi, mul_nonneg hK ht.1.le, abs_reverse_aux (f t) (f d)]

lemma div_weight {x a e K w v : ℝ} (hx : 0 < x) (hw : x ^ a / 2 ≤ w)
    (h : |w * v| ≤ K * x ^ (a + e)) : |v| ≤ (2 * K) * x ^ e := by
  have hpos := Real.rpow_pos_of_pos hx a
  have hwpos : 0 ≤ w := by linarith
  rw [abs_mul, abs_of_nonneg hwpos, Real.rpow_add hx] at h
  have hm := mul_le_mul_of_nonneg_right hw (abs_nonneg v)
  apply le_of_mul_le_mul_left _ hpos
  calc
    x ^ a * |v| = 2 * (x ^ a / 2 * |v|) := by ring
    _ ≤ 2 * (w * |v|) := by linarith
    _ ≤ x ^ a * (2 * K * x ^ e) := by linarith

lemma flux_gain {d a b lam C : ℝ} {w f v : ℝ → ℝ}
    (hb : b ≤ a) (hC : 0 ≤ C) (hlam : 0 ≤ lam)
    (hw : ∀ x ∈ Ioc 0 d, x ^ a / 2 ≤ w x ∧ w x ≤ 2 * x ^ a)
    (hq : ∀ x ∈ Ioc 0 d, HasDerivAt (fun s => w s * v s) (-lam * w x * f x) x)
    (hzero : Tendsto (fun s => w s * v s) (𝓝[>] 0) (𝓝 0))
    (hbound : ∀ x ∈ Ioc 0 d, |f x| ≤ C * x ^ (-b)) :
    ∀ t ∈ Ioc 0 d, |v t| ≤ (2 * (2 * lam * C)) * t ^ (1 - b) := by
  let K := 2 * lam * C
  let p := a - b + 1
  have hK : 0 ≤ K := by positivity
  have hp : 1 ≤ p := by dsimp [p]; linarith
  have hid : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hlim : Tendsto (fun x : ℝ => K * x ^ p) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := K)).mul
      (hid.rpow_const_nhds_zero (show 0 < p by linarith))
  have hc : ∀ x ∈ Ioc 0 d, |-lam * w x * f x| ≤ K * p * x ^ (p - 1) := by
    intro x hx
    have hxA := Real.rpow_nonneg hx.1.le a
    have hxB := Real.rpow_nonneg hx.1.le (-b)
    have hwa : 0 ≤ w x := (div_nonneg hxA (by norm_num)).trans (hw x hx).1
    have h₁ := mul_le_mul_of_nonneg_left (hw x hx).2 hlam
    have h₂ := mul_le_mul h₁ (hbound x hx) (abs_nonneg _) (by positivity)
    have hexp : p - 1 = a + -b := by dsimp [p]; ring
    rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg hlam, abs_of_nonneg hwa, hexp, Real.rpow_add hx.1]
    calc
      lam * w x * |f x| ≤ K * (x ^ a * x ^ (-b)) := by dsimp [K]; linarith only [h₂]
      _ ≤ K * p * (x ^ a * x ^ (-b)) :=
        mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hK hp) (mul_nonneg hxA hxB)
  intro t ht
  have hq' := cmp_zero hq (fun x hx => pow_deriv_aux (c := K) (p := p) hx.1) hc hzero hlim ht
  have he : p = a + (1 - b) := by dsimp [p]; ring
  change |w t * v t| ≤ K * t ^ p at hq'
  rw [he] at hq'
  exact div_weight ht.1 (hw t ht).1 hq'

lemma endpoint_bounds {a : ℝ} {w : ℝ → ℝ}
    (hw : Tendsto (fun t => w t / t ^ a) (𝓝[>] 0) (𝓝 1)) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, t ^ a / 2 ≤ w t ∧ w t ≤ 2 * t ^ a := by
  filter_upwards [hw.eventually (lt_mem_nhds (show (1/2 : ℝ) < 1 by norm_num)),
    hw.eventually (gt_mem_nhds (show (1 : ℝ) < 2 by norm_num)),
    (eventually_mem_nhdsWithin : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioi 0)] with t h1 h2 ht
  have hp := Real.rpow_pos_of_pos (show 0 < t from ht) a
  change 1 / 2 < w t / t ^ a at h1
  change w t / t ^ a < 2 at h2
  constructor
  · have h := (le_div_iff₀ hp).mp h1.le
    linarith
  · exact (div_le_iff₀ hp).mp h2.le

lemma left_endpoint {R a lam : ℝ} (hR : 0 < R) (ha : 0 < a) (hlam : 0 ≤ lam)
    (w f v : ℝ → ℝ)
    (hw : Tendsto (fun t => w t / t ^ a) (𝓝[>] 0) (𝓝 1))
    (hf : ∀ t ∈ Ioo 0 R, HasDerivAt f (v t) t)
    (hq : ∀ t ∈ Ioo 0 R, HasDerivAt (fun s => w s * v s) (-lam * w t * f t) t)
    (hz : Tendsto (fun s => w s * v s) (𝓝[>] 0) (𝓝 0)) :
    Tendsto v (𝓝[>] 0) (𝓝 0) := by
  have he : ∀ᶠ t : ℝ in 𝓝[>] 0,
      (t ^ a / 2 ≤ w t ∧ w t ≤ 2 * t ^ a) ∧ |w t * v t| ≤ 1 := by
    refine (endpoint_bounds hw).and ?_
    have h := hz.abs.eventually (gt_mem_nhds (show |(0 : ℝ)| < 1 by norm_num))
    exact h.mono fun t ht => le_of_lt ht
  obtain ⟨e, hepos, he⟩ := (nhdsGT_basis (0 : ℝ)).mem_iff.mp he
  let d := min R (min e 1) / 2
  have hm : 0 < min R (min e 1) := lt_min hR (lt_min hepos zero_lt_one)
  have hd : 0 < d := by dsimp [d]; linarith
  have hdm : d < min R (min e 1) := by dsimp [d]; linarith
  have hdR := hdm.trans_le (min_le_left R (min e 1))
  have hde := hdm.trans_le ((min_le_right R (min e 1)).trans (min_le_left e 1))
  have hd₁ := (hdm.trans_le ((min_le_right R (min e 1)).trans (min_le_right e 1))).le
  have hf' : ∀ t ∈ Ioc 0 d, HasDerivAt f (v t) t :=
    fun t ht => hf t ⟨ht.1, ht.2.trans_lt hdR⟩
  have hq' : ∀ t ∈ Ioc 0 d, HasDerivAt (fun s => w s * v s) (-lam * w t * f t) t :=
    fun t ht => hq t ⟨ht.1, ht.2.trans_lt hdR⟩
  have hw' : ∀ t ∈ Ioc 0 d, t ^ a / 2 ≤ w t ∧ w t ≤ 2 * t ^ a :=
    fun t ht => (he (show t ∈ Ioo 0 e from ⟨ht.1, ht.2.trans_lt hde⟩)).1
  have hbase : ∀ t ∈ Ioc 0 d, |v t| ≤ 2 * t ^ (-a - 1) := by
    intro t ht
    have h₀ : |w t * v t| ≤ 1 * t ^ (a + -a) := by
      simpa using (he (show t ∈ Ioo 0 e from ⟨ht.1, ht.2.trans_lt hde⟩)).2
    have h₁ := div_weight ht.1 (hw' t ht).1 h₀
    norm_num at h₁
    have hp : t ^ (-a) ≤ t ^ (-a - 1) :=
      Real.rpow_le_rpow_of_exponent_ge ht.1 (ht.2.trans hd₁) (by linarith)
    exact h₁.trans (mul_le_mul_of_nonneg_left hp (by norm_num : (0 : ℝ) ≤ 2))
  have hall (n : ℕ) : ∃ C ≥ 0, ∀ t ∈ Ioc 0 d, |f t| ≤ C * t ^ (-max (a - (n : ℝ)) 0) := by
    induction n with
    | zero => simpa [max_eq_left ha.le] using grow_power hd hd₁ ha (by norm_num) hf' hbase
    | succ n ih =>
      obtain ⟨C, hC, hbound⟩ := ih
      have hb : max (a - (n : ℝ)) 0 ≤ a := max_le (sub_le_self _ (Nat.cast_nonneg _)) ha.le
      have hg := flux_gain hb hC hlam hw' hq' hz hbound
      have hK : 0 ≤ 2 * (2 * lam * C) := by positivity
      by_cases hu : 1 < a - (n : ℝ)
      · have h₁ : 0 ≤ a - (n : ℝ) := by linarith
        have heq : max (a - ((n + 1 : ℕ) : ℝ)) 0 = a - (n : ℝ) - 1 := by
          rw [Nat.cast_succ, ← sub_sub, max_eq_left (by linarith)]
        rw [heq]
        refine grow_power hd hd₁ (by linarith) hK hf' ?_
        intro t ht
        have hv := hg t ht
        rw [max_eq_left h₁] at hv
        exact hv.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_ge ht.1 (ht.2.trans hd₁) (by linarith)) hK)
      · have heq : max (a - ((n + 1 : ℕ) : ℝ)) 0 = 0 := by
          rw [Nat.cast_succ, max_eq_right (by linarith)]
        rw [heq]
        simp only [neg_zero, Real.rpow_zero, mul_one]
        refine grow_const hd hK hf' ?_
        intro t ht
        have hb₁ : max (a - (n : ℝ)) 0 ≤ 1 := max_le (le_of_not_gt hu) zero_le_one
        have hp := Real.rpow_le_one ht.1.le (ht.2.trans hd₁) (sub_nonneg.mpr hb₁)
        exact (hg t ht).trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hp hK)
  obtain ⟨n, hn⟩ := exists_nat_gt a
  obtain ⟨C, hC, hb⟩ := hall n
  have hb' : ∀ t ∈ Ioc 0 d, |f t| ≤ C * t ^ (-(0 : ℝ)) := by
    simpa only [max_eq_right (sub_nonpos.mpr hn.le)] using hb
  have hv : ∀ t ∈ Ioc 0 d, |v t| ≤ (2 * (2 * lam * C)) * t := by
    simpa using flux_gain ha.le hC hlam hw' hq' hz hb'
  have hlim : Tendsto (fun t : ℝ => (2 * (2 * lam * C)) * t) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := 2 * (2 * lam * C))).mul
      (tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hlim.neg) hlim
    ((local_interval_mem hd).mono fun t ht => (abs_le.mp (hv t ht)).1)
    ((local_interval_mem hd).mono fun t ht => (abs_le.mp (hv t ht)).2)

lemma reflection_mem {R t : ℝ} (ht : t ∈ Ioo 0 R) : R - t ∈ Ioo 0 R :=
  ⟨sub_pos.mpr ht.2, sub_lt_self _ ht.1⟩

lemma reflect_filters (R : ℝ) :
    Tendsto (fun t : ℝ => R - t) (𝓝[>] 0) (𝓝[<] R) ∧
    Tendsto (fun t : ℝ => R - t) (𝓝[<] R) (𝓝[>] 0) := by
  constructor
  · refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using (tendsto_const_nhds (x := R)).sub
        (tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0))
    · filter_upwards [eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with t ht
      change R - t < R
      exact sub_lt_self R (show 0 < t from ht)
  · refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using (tendsto_const_nhds (x := R)).sub
        (tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[<] R ≤ 𝓝 R))
    · filter_upwards [eventually_mem_nhdsWithin (a := R) (s := Iio R)] with t ht
      change 0 < R - t
      exact sub_pos.mpr (show t < R from ht)

lemma neumann_of_deriv_limits {R : ℝ} {y : ℝ → ℝ} (hR : 0 < R)
    (hf : ∀ t ∈ Ioo 0 R, HasDerivAt y (deriv y t) t)
    (hcont : ContinuousOn (deriv y) (Ioo 0 R))
    (hL : Tendsto (deriv y) (𝓝[>] 0) (𝓝 0))
    (hU : Tendsto (deriv y) (𝓝[<] R) (𝓝 0)) : HasNeumannExtension R y := by
  classical
  have hmemL : Ioo 0 R ∈ 𝓝[>] (0 : ℝ) :=
    inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hR))
  have hmemU : Ioo 0 R ∈ 𝓝[<] R :=
    inter_mem (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hR)) self_mem_nhdsWithin
  let v := fun t => if t ∈ Ioo 0 R then deriv y t else 0
  have hv : EqOn v (deriv y) (Ioo 0 R) := fun t ht => if_pos ht
  have hvc : ContinuousOn v (Icc 0 R) := by
    intro x hx
    by_cases hi : x ∈ Ioo 0 R
    · exact ((hcont.congr hv).continuousAt (isOpen_Ioo.mem_nhds hi)).continuousWithinAt
    have hvx : v x = 0 := if_neg hi
    have hlim : Tendsto (deriv y) (𝓝[Ioo 0 R] x) (𝓝 0) := by
      rcases hx.1.eq_or_lt with h|h
      · subst x
        exact hL.mono_left (nhdsWithin_mono _ (fun _ ht => ht.1))
      · have h' : x = R := hx.2.eq_or_lt.resolve_right (fun h' => hi ⟨h,h'⟩)
        subst x
        exact hU.mono_left (nhdsWithin_mono _ (fun _ ht => ht.2))
    have h₁ : ContinuousWithinAt v (Ioo 0 R) x := by
      rw [ContinuousWithinAt, hvx]
      exact hlim.congr' hv.symm.eventuallyEq_nhdsWithin
    have h₂ : ContinuousWithinAt v (Icc 0 R \ Ioo 0 R) x :=
      continuousWithinAt_const.congr (fun t ht => if_neg ht.2) hvx
    have hset : Ioo (0 : ℝ) R ∪ (Icc 0 R \ Ioo 0 R) = Icc 0 R :=
      union_sdiff_cancel Ioo_subset_Icc_self
    rw [← hset]
    exact h₁.union h₂
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image hvc.norm
  have hbound : ∀ t ∈ Ioo 0 R, ‖deriv y t‖₊ ≤ Real.toNNReal C := by
    intro t ht
    have hc : ‖v t‖ ≤ C := hC ⟨t, Ioo_subset_Icc_self ht, rfl⟩
    rw [hv ht] at hc
    exact_mod_cast (hc.trans (Real.le_coe_toNNReal C))
  have hlip : LipschitzOnWith (Real.toNNReal C) y (Ioo 0 R) :=
    (convex_Ioo 0 R).lipschitzOnWith_of_nnnorm_deriv_le (fun t ht => (hf t ht).differentiableAt) hbound
  obtain ⟨Y, hY, heq⟩ := hlip.extend_real
  have hYder : ∀ t ∈ Ioo 0 R, HasDerivAt Y (deriv y t) t := fun t ht =>
    (hf t ht).congr_of_eventuallyEq (Filter.Eventually.mono (isOpen_Ioo.mem_nhds ht) fun s hs => heq.symm hs)
  have hYdiff : DifferentiableOn ℝ Y (Ioo 0 R) := fun t ht => (hYder t ht).differentiableAt.differentiableWithinAt
  have hYlim {F : Filter ℝ} (hm : Ioo 0 R ∈ F)
      (h : Tendsto (deriv y) F (𝓝 0)) : Tendsto (deriv Y) F (𝓝 0) :=
    h.congr' (Filter.Eventually.mono hm fun t ht => (hYder t ht).deriv.symm)
  refine ⟨Y, heq.symm, hY.continuous.continuousOn, ?_, ?_⟩
  · exact (hasDerivWithinAt_Ici_of_tendsto_deriv hYdiff hY.continuous.continuousWithinAt hmemL
      (hYlim hmemL hL)).mono (fun _ h => h.1)
  · exact (hasDerivWithinAt_Iic_of_tendsto_deriv hYdiff hY.continuous.continuousWithinAt hmemU
      (hYlim hmemU hU)).mono (fun _ h => h.2)

end OMA.S_mo_392003

open OMA.S_mo_392003

theorem OMA.solution : type_of% @OMA.S_mo_392003.main := by
  intro R a hR ha w hws hwp hw lam hlam y hy
  obtain ⟨hwL, hwR⟩ := hw
  obtain ⟨hy, _, _, heq, hzL, hzR⟩ := hy
  have hyD : ContDiffOn ℝ 1 (deriv y) (Ioo 0 R) := hy.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have step {f : ℝ → ℝ} {n : WithTop ENat} (hn : n ≠ 0)
      (hf : ContDiffOn ℝ n f (Ioo 0 R)) : ∀ t ∈ Ioo 0 R, HasDerivAt f (deriv f t) t := by
    intro t ht
    exact ((hf t ht).contDiffAt (isOpen_Ioo.mem_nhds ht) |>.differentiableAt hn).hasDerivAt
  have hf := step (by norm_num) hy
  have hq : ∀ t ∈ Ioo 0 R, HasDerivAt (fun s => w s * deriv y s) (-lam * w t * y t) t := by
    intro t ht
    have hdw := (step (by norm_num) hws t ht).differentiableAt
    have hdy := (step one_ne_zero hyD t ht).differentiableAt
    have h : HasDerivAt (fun s => w s * deriv y s) (deriv (fun s => w s * deriv y s) t) t :=
      (hdw.mul hdy).hasDerivAt
    have he : deriv (fun s => w s * deriv y s) t = -lam * w t * y t := by
      linarith only [heq t ht]
    rwa [he] at h
  apply neumann_of_deriv_limits hR hf hyD.continuousOn
  · exact left_endpoint hR ha hlam w y (deriv y) hwL hf hq hzL
  · obtain ⟨hr, hs⟩ := reflect_filters R
    have hsub : ∀ t : ℝ, HasDerivAt (fun s : ℝ => R - s) (-1) t := by
      intro t
      exact (hasDerivAt_id t).const_sub R
    have ht := left_endpoint hR ha hlam (fun t => w (R-t)) (fun t => y (R-t)) (fun t => -deriv y (R-t))
      (by simpa [Function.comp_def, sub_sub_cancel] using hwR.comp hr)
      (fun t ht => by simpa [Function.comp_def] using (hf _ (reflection_mem ht)).comp t (hsub t))
      (fun t ht => by
        simpa only [Function.comp_def, mul_neg, neg_mul, mul_neg_one, neg_neg, mul_one] using
          ((hq _ (reflection_mem ht)).comp t (hsub t)).fun_neg)
      (by simpa [Function.comp_def, mul_neg] using (hzR.comp hr).neg)
    simpa [Function.comp_def, sub_sub_cancel] using ht.neg.comp hs
