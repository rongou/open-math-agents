import OMAStatements.S_mo_499322
open OMA.S_mo_499322
open Set Filter MeasureTheory BoxIntegral
open scoped BigOperators Topology
open Real

abbrev Plane499 := Fin 2 → ℝ
abbrev Hen499 := IntegrationParams.Henstock
noncomputable abbrev Vol499 : (Fin 2) →ᵇᵃ[⊤] ℝ →L[ℝ] ℝ := BoxAdditiveMap.volume

noncomputable def r499 (n : ℕ) : ℝ := (1 / 8) ^ (n + 1)

lemma r499_pos (n : ℕ) : 0 < r499 n := by unfold r499; positivity

lemma r499_le (n : ℕ) : r499 n ≤ 1 / 8 := by
  unfold r499
  rw [pow_succ]
  nlinarith [pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1/8) (by norm_num : (1/8 : ℝ) ≤ 1) (n := n)]

lemma r499_gap {m n : ℕ} (h : m < n) : 4 * r499 n ≤ r499 m := by
  have H := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1/8)
    (by norm_num : (1/8 : ℝ) ≤ 1) (show m+2 ≤ n+1 by omega)
  change 4 * (1/8 : ℝ) ^ (n+1) ≤ (1/8 : ℝ) ^ (m+1)
  rw [show m+2 = (m+1)+1 by omega, pow_succ (1/8 : ℝ) (m+1)] at H
  have hp : 0 ≤ (1/8 : ℝ) ^ (m+1) := by positivity
  linarith

lemma r499_lim : Tendsto r499 atTop (𝓝 0) := by
  unfold r499
  simp only [pow_succ]
  simpa only [zero_mul] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/8)
      (by norm_num : (1/8 : ℝ) < 1)).mul_const (1/8 : ℝ)

noncomputable def tent499 (x : ℝ) : ℝ := max 0 (min 1 (min (4*(x-1)) (4*(2-x))))

lemma tent499_cont : Continuous tent499 := by unfold tent499; fun_prop
lemma tent499_nn (x : ℝ) : 0 ≤ tent499 x := le_max_left _ _
lemma tent499_le (x : ℝ) : tent499 x ≤ 1 := by unfold tent499; exact max_le (by norm_num) (min_le_left _ _)
lemma tent499_support {x : ℝ} (h : tent499 x ≠ 0) : 1 < x ∧ x < 2 := by
  unfold tent499 at h
  by_contra! hh
  apply h
  exact max_eq_left (le_trans (min_le_right _ _) (by
    by_cases hx : 1 < x
    · exact le_trans (min_le_right _ _) (by linarith [hh hx])
    · exact le_trans (min_le_left _ _) (by linarith)))
lemma tent499_one {x : ℝ} (a : 5/4 ≤ x) (b : x ≤ 7/4) : tent499 x = 1 := by
  unfold tent499
  rw [min_eq_left (le_min (by linarith) (by linarith)), max_eq_right (by norm_num)]

noncomputable def p499 (n : ℕ) (x : Plane499) : ℝ :=
  tent499 (x 0 / r499 n) * tent499 (x 1 / r499 n - 2)
noncomputable def q499 (n : ℕ) (x : Plane499) : ℝ :=
  tent499 (x 1 / r499 n) * tent499 (x 0 / r499 n - 2)
lemma p499_cont (n : ℕ) : Continuous (p499 n) := by
  unfold p499
  exact (tent499_cont.comp ((continuous_apply _).div_const _)).mul
    (tent499_cont.comp (((continuous_apply _).div_const _).sub continuous_const))
lemma q499_cont (n : ℕ) : Continuous (q499 n) := by
  unfold q499
  exact (tent499_cont.comp ((continuous_apply _).div_const _)).mul
    (tent499_cont.comp (((continuous_apply _).div_const _).sub continuous_const))
lemma p499_nn (n : ℕ) (x : Plane499) : 0 ≤ p499 n x := mul_nonneg (tent499_nn _) (tent499_nn _)
lemma q499_nn (n : ℕ) (x : Plane499) : 0 ≤ q499 n x := mul_nonneg (tent499_nn _) (tent499_nn _)
lemma p499_le (n : ℕ) (x : Plane499) : p499 n x ≤ 1 := by
  unfold p499
  simpa using mul_le_mul (tent499_le _) (tent499_le _) (tent499_nn _) (by norm_num : (0:ℝ) ≤ 1)
lemma p499_supp {n : ℕ} {x : Plane499} (h : p499 n x ≠ 0) :
    r499 n < x 0 ∧ x 0 < 2*r499 n ∧ 3*r499 n < x 1 ∧ x 1 < 4*r499 n := by
  have ha := tent499_support (left_ne_zero_of_mul h)
  have hb := tent499_support (right_ne_zero_of_mul h)
  have hr := r499_pos n
  exact ⟨by linarith [(lt_div_iff₀ hr).mp ha.1], (div_lt_iff₀ hr).mp ha.2,
    by linarith [(lt_div_iff₀ hr).mp (show 3 < x 1 / r499 n by linarith)],
    (div_lt_iff₀ hr).mp (by linarith [hb.2])⟩
lemma q499_supp {n : ℕ} {x : Plane499} (h : q499 n x ≠ 0) :
    r499 n < x 1 ∧ x 1 < 2*r499 n ∧ 3*r499 n < x 0 ∧ x 0 < 4*r499 n := by
  exact p499_supp (x := ![x 1, x 0]) h

noncomputable def bounds499 (a b : ℝ) (h : a < b) : Box (Fin 2) := ⟨fun _ => a, fun _ => b, fun _ => h⟩

lemma vol499_eq (J : Box (Fin 2)) : volume.real (J : Set Plane499) =
    (J.upper 0 - J.lower 0) * (J.upper 1 - J.lower 1) := by
  have h : (volume : Measure Plane499).toBoxAdditive.toSMul = Vol499 :=
    BoxAdditiveMap.coe_inj.mp rfl
  have e := congrArg (fun m : (Fin 2) →ᵇᵃ[⊤] ℝ →L[ℝ] ℝ => m J 1) h
  simpa [BoxAdditiveMap.toSMul_apply, Measure.toBoxAdditive_apply,
    BoxAdditiveMap.volume_apply, Fin.prod_univ_two] using e

lemma intOn499 {J : Box (Fin 2)} {g : Plane499 → ℝ} (hg : Continuous g) :
    IntegrableOn g (J : Set Plane499) := by
  exact (hg.continuousOn.integrableOn_compact J.isCompact_Icc).mono_set J.coe_subset_Icc

lemma boxInt499 {J : Box (Fin 2)} {g : Plane499 → ℝ} (hg : Continuous g) :
    HasIntegral J Hen499 g Vol499 (∫ x in (J : Set Plane499), g x) :=
  (intOn499 hg).hasBoxIntegral _ rfl

lemma point499 {J : Box (Fin 2)} {x : Plane499} (h : x ∈ J) (i : Fin 2) :
    J.lower i < x i ∧ x i ≤ J.upper i := h i

lemma closed499 {J : Box (Fin 2)} {x : Plane499} (h : x ∈ J.Icc) (i : Fin 2) :
    J.lower i ≤ x i ∧ x i ≤ J.upper i := ⟨h.1 i, h.2 i⟩
lemma supportInt499 {J : Box (Fin 2)} {g : Plane499 → ℝ}
    (hs : ∀ x, g x ≠ 0 → x ∈ J) :
    (∫ x in (J : Set Plane499), g x) = ∫ x, g x := by
  rw [← integral_indicator J.measurableSet_coe]
  congr 1
  funext x
  by_cases hx : x ∈ J
  · exact indicator_of_mem hx _
  · rw [indicator_of_notMem hx, not_ne_iff.mp (mt (hs x) hx)]

lemma supportIntegrable499 {J : Box (Fin 2)} {g : Plane499 → ℝ}
    (hg : Continuous g) (hs : ∀ x, g x ≠ 0 → x ∈ J) : MeasureTheory.Integrable g := by
  have h := (intOn499 (J := J) hg).integrable_indicator J.measurableSet_coe
  have e : (J : Set Plane499).indicator g = g := by
    funext x
    by_cases hx : x ∈ J
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx, not_ne_iff.mp (mt (hs x) hx)]
  rwa [e] at h

lemma shell499 {n : ℕ} {x : Plane499} (h : p499 n x ≠ 0 ∨ q499 n x ≠ 0) (i : Fin 2) :
    r499 n < x i ∧ x i < 4*r499 n := by
  have hr := r499_pos n
  have hi : i = 0 ∨ i = 1 := by omega
  rcases h with h | h
  · obtain ⟨a,b,c,d⟩ := p499_supp h
    rcases hi with rfl | rfl <;> exact ⟨by linarith, by linarith⟩
  · obtain ⟨a,b,c,d⟩ := q499_supp h
    rcases hi with rfl | rfl <;> exact ⟨by linarith, by linarith⟩

lemma shellSquare499 {n : ℕ} {x : Plane499} (h : p499 n x ≠ 0 ∨ q499 n x ≠ 0) :
    x ∈ square := by
  intro i
  have := shell499 h i
  have := r499_pos n
  have := r499_le n
  change -1 < x i ∧ x i ≤ 1
  exact ⟨by linarith, by linarith⟩

def rect499 (a b c d : ℝ) (ab : a < b) (cd : c < d) : Box (Fin 2) :=
  ⟨![a,c], ![b,d], by intro i; fin_cases i <;> assumption⟩

noncomputable def plat499 (n : ℕ) (b : Bool) : Box (Fin 2) :=
  let r := r499 n
  have h := r499_pos n
  if b then rect499 (5/4*r) (7/4*r) (13/4*r) (15/4*r) (by linarith) (by linarith)
  else rect499 (13/4*r) (15/4*r) (5/4*r) (7/4*r) (by linarith) (by linarith)

lemma plat499_vol (n : ℕ) (b : Bool) : volume.real (plat499 n b : Set Plane499) = (r499 n)^2/4 := by
  rw [vol499_eq]
  cases b <;> simp [plat499, rect499] <;> ring

lemma plat499_p {n : ℕ} {x : Plane499} (hx : x ∈ plat499 n true) : p499 n x = 1 := by
  have a := point499 hx 0
  have b := point499 hx 1
  simp [plat499, rect499] at a b
  unfold p499
  rw [tent499_one (by rw [le_div_iff₀ (r499_pos n)]; linarith [a.1])
    (by rw [div_le_iff₀ (r499_pos n)]; linarith [a.2]),
    tent499_one (by rw [le_sub_iff_add_le, le_div_iff₀ (r499_pos n)]; linarith [b.1])
    (by rw [sub_le_iff_le_add, div_le_iff₀ (r499_pos n)]; linarith [b.2]), mul_one]

lemma plat499_q {n : ℕ} {x : Plane499} (hx : x ∈ plat499 n false) : q499 n x = 1 := by
  apply plat499_p (x := ![x 1, x 0])
  intro i
  fin_cases i
  · exact point499 hx 1
  · exact point499 hx 0

noncomputable def pm499 (n : ℕ) : ℝ := ∫ x, p499 n x
noncomputable def qm499 (n : ℕ) : ℝ := ∫ x, q499 n x
lemma p499_int (n : ℕ) : MeasureTheory.Integrable (p499 n) :=
  supportIntegrable499 (p499_cont n) (fun _ h => shellSquare499 (Or.inl h))
lemma q499_int (n : ℕ) : MeasureTheory.Integrable (q499 n) :=
  supportIntegrable499 (q499_cont n) (fun _ h => shellSquare499 (Or.inr h))

lemma int499_lower {J : Box (Fin 2)} {g : Plane499 → ℝ}
    (hg : MeasureTheory.Integrable g) (hn : ∀ x, 0 ≤ g x)
    (hJ : ∀ x ∈ J, g x = 1) : volume.real (J : Set Plane499) ≤ ∫ x, g x := by
  have h := integral_mono (intOn499 (J := J) continuous_const |>.integrable_indicator J.measurableSet_coe)
    hg (show J.toSet.indicator (fun _ => (1:ℝ)) ≤ g by
      intro x
      by_cases hx : x ∈ J
      · rw [indicator_of_mem hx, hJ x hx]
      · rw [indicator_of_notMem hx]; exact hn x)
  simpa [integral_indicator J.measurableSet_coe, setIntegral_const] using h

lemma pm499_pos (n : ℕ) : 0 < pm499 n := by
  have h := int499_lower (J := plat499 n true) (p499_int n) (p499_nn n) (fun _ => plat499_p)
  rw [plat499_vol] at h
  exact lt_of_lt_of_le (by positivity [r499_pos n]) h
lemma qm499_pos (n : ℕ) : 0 < qm499 n := by
  have h := int499_lower (J := plat499 n false) (q499_int n) (q499_nn n) (fun _ => plat499_q)
  rw [plat499_vol] at h
  exact lt_of_lt_of_le (by positivity [r499_pos n]) h

lemma pm499_le (n : ℕ) : pm499 n ≤ 9 * (r499 n)^2 := by
  let J := bounds499 (r499 n) (4*r499 n) (by linarith [r499_pos n])
  have hs : ∀ x, p499 n x ≠ 0 → x ∈ J := fun x h i =>
    ⟨(shell499 (Or.inl h) i).1, (shell499 (Or.inl h) i).2.le⟩
  have h := setIntegral_mono_on (intOn499 (J := J) (p499_cont n))
    (intOn499 (J := J) continuous_const) J.measurableSet_coe (fun x _ => p499_le n x)
  rw [supportInt499 hs, setIntegral_const, smul_eq_mul, mul_one, vol499_eq] at h
  change pm499 n ≤ _
  have e : (J.upper 0 - J.lower 0) * (J.upper 1 - J.lower 1) = 9*(r499 n)^2 := by
    change (4*r499 n-r499 n)*(4*r499 n-r499 n) = _
    ring
  exact h.trans e.le

noncomputable def w499 (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
noncomputable def a499 (n : ℕ) : ℝ := w499 n / pm499 n
noncomputable def b499 (n : ℕ) : ℝ := w499 n / qm499 n
noncomputable def g499 (n : ℕ) (x : Plane499) : ℝ := a499 n * p499 n x - b499 n * q499 n x
noncomputable def trunc499 (N : ℕ) (x : Plane499) : ℝ := ∑ n ∈ Finset.range N, g499 n x
noncomputable def f499 (x : Plane499) : ℝ := ∑' n, g499 n x

lemma a499_pos (n : ℕ) : 0 < a499 n := div_pos (by unfold w499; positivity) (pm499_pos n)
lemma b499_pos (n : ℕ) : 0 < b499 n := div_pos (by unfold w499; positivity) (qm499_pos n)
lemma g499_cont (n : ℕ) : Continuous (g499 n) := by
  unfold g499
  exact (continuous_const.mul (p499_cont n)).sub (continuous_const.mul (q499_cont n))
lemma trunc499_cont (N : ℕ) : Continuous (trunc499 N) :=
  continuous_finsetSum _ (fun n _ => g499_cont n)

lemma g499_shell {n : ℕ} {x : Plane499} (h : g499 n x ≠ 0) (i : Fin 2) :
    r499 n < x i ∧ x i < 4*r499 n := by
  apply shell499
  by_contra! h'
  exact h (by simp [g499, h'.1, h'.2])

lemma trunc499_eq {N : ℕ} {x : Plane499} (h : ∀ n ≥ N, g499 n x = 0) :
    f499 x = trunc499 N x := by
  exact tsum_eq_sum (fun n hn => h n (by simpa using hn))

lemma g499_mass (n : ℕ) (J : Box (Fin 2)) :
    |∫ x in (J : Set Plane499), g499 n x| ≤ w499 n := by
  have aux (u : Plane499 → ℝ) (hu : MeasureTheory.Integrable u) (hn : ∀ x, 0 ≤ u x) :
      0 ≤ (∫ x in (J : Set Plane499), u x) ∧ (∫ x in (J : Set Plane499), u x) ≤ ∫ x, u x := by
    refine ⟨MeasureTheory.integral_nonneg hn, ?_⟩
    rw [← integral_indicator J.measurableSet_coe]
    apply integral_mono (hu.indicator J.measurableSet_coe) hu
    intro x
    by_cases hx : x ∈ J
    · rw [indicator_of_mem (show x ∈ (J : Set Plane499) from hx)]
    · rw [indicator_of_notMem (show x ∉ (J : Set Plane499) from hx)]
      exact hn x
  have hp := aux _ (p499_int n) (p499_nn n)
  have hq := aux _ (q499_int n) (q499_nn n)
  have ha := a499_pos n
  have hb := b499_pos n
  have hap : a499 n * pm499 n = w499 n := div_mul_cancel₀ _ (pm499_pos n).ne'
  have hbq : b499 n * qm499 n = w499 n := div_mul_cancel₀ _ (qm499_pos n).ne'
  unfold g499
  rw [MeasureTheory.integral_sub ((p499_int n).integrableOn.const_mul _) ((q499_int n).integrableOn.const_mul _),
    integral_const_mul, integral_const_mul, abs_le]
  have ep := mul_le_mul_of_nonneg_left hp.2 ha.le
  have eq := mul_le_mul_of_nonneg_left hq.2 hb.le
  change _ ≤ a499 n * pm499 n at ep
  change _ ≤ b499 n * qm499 n at eq
  constructor <;> linarith [mul_nonneg ha.le hp.1, mul_nonneg hb.le hq.1]

lemma g499_zero (n : ℕ) (J : Box (Fin 2))
    (hp : ∀ x, p499 n x ≠ 0 → x ∈ J) (hq : ∀ x, q499 n x ≠ 0 → x ∈ J) :
    (∫ x in (J : Set Plane499), g499 n x) = 0 := by
  unfold g499
  rw [MeasureTheory.integral_sub ((p499_int n).integrableOn.const_mul _) ((q499_int n).integrableOn.const_mul _),
    integral_const_mul, integral_const_mul, supportInt499 hp, supportInt499 hq]
  change a499 n * pm499 n - b499 n * qm499 n = 0
  rw [a499, b499, div_mul_cancel₀ _ (pm499_pos n).ne', div_mul_cancel₀ _ (qm499_pos n).ne', sub_self]
lemma trunc499_integral (J : Box (Fin 2)) (N : ℕ) :
    (∫ x in (J : Set Plane499), trunc499 N x) =
    ∑ n ∈ Finset.range N, ∫ x in (J : Set Plane499), g499 n x :=
  integral_finsetSum _ (fun n _ => intOn499 (g499_cont n))

lemma trunc499_zero (N : ℕ) : (∫ x in (square : Set Plane499), trunc499 N x) = 0 := by
  rw [trunc499_integral]
  exact Finset.sum_eq_zero (fun n _ => g499_zero n square
    (fun _ h => shellSquare499 (Or.inl h)) (fun _ h => shellSquare499 (Or.inr h)))

lemma trunc499_small (J : Box (Fin 2)) (hz : (0 : Plane499) ∈ J.Icc)
    (N M : ℕ) (hs : min (J.upper 0) (J.upper 1) ≤ r499 N) :
    |∫ x in (J : Set Plane499), trunc499 M x| ≤ w499 N := by
  classical
  let s := min (J.upper 0) (J.upper 1)
  have hz' (n : ℕ) (h : ¬ (r499 n < s ∧ s < 4*r499 n)) :
      (∫ x in (J : Set Plane499), g499 n x) = 0 := by
    by_cases hn : r499 n < s
    · have hh : 4*r499 n ≤ s := le_of_not_gt (fun e => h ⟨hn,e⟩)
      have hsupp (x : Plane499) (hx : p499 n x ≠ 0 ∨ q499 n x ≠ 0) : x ∈ J := by
        intro i
        have h1 := shell499 hx i
        have h2 : J.lower i ≤ 0 := (closed499 hz i).1
        have h3 : s ≤ J.upper i := by
          have hi : i = 0 ∨ i = 1 := by omega
          rcases hi with rfl | rfl
          · exact min_le_left _ _
          · exact min_le_right _ _
        exact ⟨by linarith [r499_pos n], by linarith⟩
      exact g499_zero n J (fun x hx => hsupp x (Or.inl hx)) (fun x hx => hsupp x (Or.inr hx))
    · apply setIntegral_eq_zero_of_forall_eq_zero
      intro x hx
      by_contra hne
      have h0 := (g499_shell hne 0).1
      have h1 := (g499_shell hne 1).1
      exact hn (lt_min (h0.trans_le (point499 hx 0).2) (h1.trans_le (point499 hx 1).2))
  rw [trunc499_integral]
  by_cases h : ∃ n ∈ Finset.range M, r499 n < s ∧ s < 4*r499 n
  · obtain ⟨n, hn, hns⟩ := h
    rw [Finset.sum_eq_single_of_mem n hn]
    · apply (g499_mass n J).trans
      have hN : N ≤ n := by
        by_contra! hlt
        have := r499_gap hlt
        exact (not_lt_of_ge hs) (by linarith [r499_pos N, hns.1])
      unfold w499
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hN)
    · intro m hm hmn
      apply hz'
      intro hms
      rcases lt_or_gt_of_ne hmn with hlt | hlt
      · linarith [r499_gap hlt, hms.1, hns.2]
      · linarith [r499_gap hlt, hns.1, hms.2]
  · rw [Finset.sum_eq_zero (fun n hn => hz' n (fun he => h ⟨n,hn,he⟩)), abs_zero]
    unfold w499
    positivity

lemma trunc499_near {x : Plane499} (hx : x ≠ 0) {e : ℝ} (he : 0 < e) :
    ∃ (δ : ℝ) (N : ℕ), 0 < δ ∧
      ∀ y, dist y x ≤ δ → ∀ M ≥ N, |trunc499 M y - f499 x| ≤ e := by
  have hd : 0 < dist x 0 := dist_pos.mpr hx
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (r499_lim.eventually (gt_mem_nhds (show (0:ℝ) < dist x 0 / 8 by positivity)))
  have ht (y : Plane499) (hy : dist y x ≤ dist x 0 / 2) (n : ℕ) (hn : N ≤ n) :
      g499 n y = 0 := by
    by_contra hne
    have H : dist y 0 ≤ 4*r499 n := by
      apply (dist_pi_le_iff (by positivity [r499_pos n])).mpr
      intro i
      have := g499_shell hne i
      simp only [Pi.zero_apply, Real.dist_eq, sub_zero, abs_le]
      constructor <;> linarith [r499_pos n]
    linarith [hN n hn, dist_triangle x y 0, dist_comm x y]
  have hfx : f499 x = trunc499 N x := trunc499_eq (ht x (by rw [dist_self]; positivity))
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuousAt_iff.mp (trunc499_cont N).continuousAt e he
  refine ⟨min (δ/2) (dist x 0 / 2), N, lt_min (by positivity) (by positivity), ?_⟩
  intro y hy M hM
  have hy' := hy.trans (min_le_right _ _)
  rw [← trunc499_eq (fun n hn => ht y hy' n (hM.trans hn)), trunc499_eq (ht y hy'), hfx]
  have hh : dist y x < δ := by
    have := hy.trans (min_le_left _ _)
    linarith
  exact le_of_lt (by simpa [Real.dist_eq] using hcont hh)

lemma vol499_pos (J : Box (Fin 2)) : 0 ≤ volume.real (J : Set Plane499) := ENNReal.toReal_nonneg

lemma trunc499_err (J : Box (Fin 2)) (M : ℕ) (c e : ℝ)
    (h : ∀ x ∈ J, |trunc499 M x - c| ≤ e) :
    |volume.real (J : Set Plane499) * c - ∫ x in (J : Set Plane499), trunc499 M x| ≤
      volume.real (J : Set Plane499) * e := by
  rw [abs_sub_comm, ← smul_eq_mul, ← setIntegral_const, ← MeasureTheory.integral_sub
    (intOn499 (trunc499_cont M)) (intOn499 continuous_const), abs_le]
  have lo := setIntegral_mono_on (intOn499 (J := J) (continuous_const (y := -e)))
    (intOn499 ((trunc499_cont M).sub continuous_const)) J.measurableSet_coe
    (fun x hx => (abs_le.mp (h x hx)).1)
  have hi := setIntegral_mono_on (intOn499 (J := J) ((trunc499_cont M).sub continuous_const))
    (intOn499 continuous_const) J.measurableSet_coe (fun x hx => (abs_le.mp (h x hx)).2)
  rw [setIntegral_const, smul_eq_mul, mul_neg] at lo
  rw [setIntegral_const, smul_eq_mul] at hi
  exact ⟨lo,hi⟩

lemma f499_origin : f499 0 = 0 := by
  have h (n : ℕ) : g499 n 0 = 0 := by
    by_contra hh
    exact (not_lt_of_ge (r499_pos n).le) (g499_shell hh 0).1
  simp [f499, h]

set_option maxHeartbeats 800000 in
lemma f499_hk : HKIntegrable f499 := by
  classical
  refine HasIntegral.integrable (y := 0) ?_
  rw [hasIntegral_iff]
  intro ε he
  obtain ⟨N, hN'⟩ := exists_nat_gt (2 / ε)
  have hN (n : ℕ) (hn : N ≤ n) : w499 n ≤ ε/2 := by
    unfold w499
    have hnn : (N : ℝ) ≤ n := by exact_mod_cast hn
    have h := (div_lt_iff₀ he).mp (hN'.trans_le hnn)
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith
  have hh (x : Plane499) : ∃ (δ : ℝ) (k : ℕ), 0 < δ ∧
      (x = 0 → δ ≤ r499 N) ∧ (x ≠ 0 → ∀ y, dist y x ≤ δ →
        ∀ M ≥ k, |trunc499 M y - f499 x| ≤ ε/8) := by
    by_cases hx : x = 0
    · exact ⟨r499 N, 0, r499_pos N, fun _ => le_rfl, fun hn => (hn hx).elim⟩
    · obtain ⟨δ,k,hδ,hk⟩ := trunc499_near hx (show 0 < ε/8 by positivity)
      exact ⟨δ,k,hδ,fun h => (hx h).elim,fun _ => hk⟩
  choose δ k hd hzero hnear using hh
  refine ⟨fun _ x => ⟨δ x, hd x⟩, ?_, ?_⟩
  · intro c
    intro h
    contradiction
  intro c τ hτ hp
  let M := τ.boxes.sup (fun J => k (τ.tag J))
  let V (J : Box (Fin 2)) := volume.real (J : Set Plane499)
  let A (J : Box (Fin 2)) := ∫ x in (J : Set Plane499), trunc499 M x
  have hA : ∑ J ∈ τ.boxes, A J = 0 := by
    let H := (boxInt499 (J := square) (trunc499_cont M)).integrable
    have hs := H.toBoxAdditive.sum_partition_boxes (le_refl _) hp
    rw [Finset.sum_congr rfl (fun J hJ => ?_)] at hs
    · rw [H.toBoxAdditive_apply, H.hasIntegral.unique (boxInt499 (trunc499_cont M)),
        trunc499_zero] at hs
      exact hs
    · rw [H.toBoxAdditive_apply]
      exact ((H.to_subbox (τ.toPrepartition.le_of_mem hJ)).hasIntegral.unique
        (boxInt499 (trunc499_cont M)))
  have hV : ∑ J ∈ τ.boxes, V J = 4 := by
    have hs := (volume : Measure Plane499).toBoxAdditive.sum_partition_boxes
      (show (↑square : WithTop (Box (Fin 2))) ≤ ⊤ from le_top) hp
    norm_num [Measure.toBoxAdditive_apply, square, vol499_eq] at hs
    simpa only [V, vol499_eq] using hs
  have htag {J} (hJ : J ∈ τ.boxes) : τ.tag J ∈ J.Icc :=
    hτ.isHenstock rfl J hJ
  have hsub {J} (hJ : J ∈ τ.boxes) {x : Plane499} (hx : x ∈ J.Icc) :
      dist x (τ.tag J) ≤ δ (τ.tag J) := hτ.isSubordinate J hJ hx
  let p (J : Box (Fin 2)) : Prop := τ.tag J = 0 ∧ 0 < J.upper 0 ∧ 0 < J.upper 1
  have uniq {J K : Box (Fin 2)} (hJ : J ∈ τ.boxes) (hK : K ∈ τ.boxes) (hj : p J) (hk : p K) :
      J = K := by
    by_contra hn
    have d := τ.toPrepartition.pairwiseDisjoint hJ hK hn
    let x : Plane499 := fun i => min (J.upper i) (K.upper i)
    have hpos (i : Fin 2) : 0 < x i := by
      have hi : i = 0 ∨ i = 1 := by omega
      rcases hi with rfl | rfl
      · exact lt_min hj.2.1 hk.2.1
      · exact lt_min hj.2.2 hk.2.2
    have hj0 := htag hJ
    have hk0 := htag hK
    rw [hj.1] at hj0
    rw [hk.1] at hk0
    exact Set.disjoint_left.mp d
      (show x ∈ J from fun i => ⟨(closed499 hj0 i).1.trans_lt (hpos i), min_le_left _ _⟩)
      (show x ∈ K from fun i => ⟨(closed499 hk0 i).1.trans_lt (hpos i), min_le_right _ _⟩)
  have hr {J} (hJ : J ∈ τ.boxes) (hz : τ.tag J = 0) : |A J| ≤ ε/2 := by
    have htag' := htag hJ
    rw [hz] at htag'
    apply (trunc499_small J htag' N M ?_).trans (hN N le_rfl)
    have he' : J.upper ∈ J.Icc := ⟨fun i => (J.lower_lt_upper i).le, le_rfl⟩
    have hs := hsub hJ he'
    rw [hz] at hs
    have hs' := (dist_le_pi_dist J.upper 0 0).trans (hs.trans (hzero 0 rfl))
    have hAbs : |J.upper 0| ≤ r499 N := by simpa [Real.dist_eq] using hs'
    exact (min_le_left _ _).trans ((le_abs_self _).trans hAbs)
  have herr (J) (hJ : J ∈ τ.boxes) :
      |V J * f499 (τ.tag J) - A J| ≤ V J * (ε/8) + if p J then ε/2 else 0 := by
    by_cases hz : τ.tag J = 0
    · have hft : f499 (τ.tag J) = 0 := hz ▸ f499_origin
      rw [hft, mul_zero, zero_sub, abs_neg]
      split_ifs with h
      · exact (hr hJ hz).trans (by linarith [mul_nonneg (vol499_pos J) (show 0 ≤ ε/8 by positivity)])
      · have hA0 : A J = 0 := by
          apply setIntegral_eq_zero_of_forall_eq_zero
          intro x hx
          apply Finset.sum_eq_zero
          intro n hn
          by_contra hh
          exact h ⟨hz, (r499_pos n).trans ((g499_shell hh 0).1.trans_le (point499 hx 0).2),
            (r499_pos n).trans ((g499_shell hh 1).1.trans_le (point499 hx 1).2)⟩
        rw [hA0, abs_zero, add_zero]
        positivity
    · have h := trunc499_err J M (f499 (τ.tag J)) (ε/8) (fun x hx =>
        hnear _ hz x (hsub hJ (J.coe_subset_Icc hx)) M (Finset.le_sup (f := fun J => k (τ.tag J)) hJ))
      simpa [V, A, p, hz] using h
  have hS : (∑ J ∈ τ.boxes, if p J then ε/2 else 0) ≤ ε/2 := by
    by_cases h : ∃ J ∈ τ.boxes, p J
    · obtain ⟨J,hJ,hpJ⟩ := h
      rw [Finset.sum_eq_single_of_mem J hJ (fun K hK hn =>
        if_neg (fun hpK => hn (uniq hK hJ hpK hpJ))), if_pos hpJ]
    · rw [Finset.sum_eq_zero (fun J hJ => if_neg (fun hpJ => h ⟨J,hJ,hpJ⟩))]
      positivity
  have hsum : integralSum f499 Vol499 τ = ∑ J ∈ τ.boxes, V J * f499 (τ.tag J) := by
    unfold integralSum
    apply Finset.sum_congr rfl
    intro J hJ
    dsimp only [V]
    rw [BoxAdditiveMap.volume_apply, vol499_eq, Fin.prod_univ_two, smul_eq_mul]
  rw [Real.dist_eq, sub_zero, hsum, ← sub_zero (∑ J ∈ τ.boxes, V J * f499 (τ.tag J)),
    ← hA, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ J ∈ τ.boxes, |V J * f499 (τ.tag J) - A J| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ J ∈ τ.boxes, (V J * (ε/8) + if p J then ε/2 else 0) := Finset.sum_le_sum herr
    _ ≤ ε := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, hV]
      linarith
noncomputable def quadrant499 : Box (Fin 2) := bounds499 0 1 (by norm_num)
noncomputable def angles499 : Set ℝ :=
  {t | t ∈ Ioo 0 (2*π) ∧ 7/10 < cos t ∧ cos t < 71/100 ∧ 7/10 < sin t ∧ sin t < 71/100}

lemma angles499_open : IsOpen angles499 := by
  change IsOpen (Ioo 0 (2*π) ∩
    ({t : ℝ | 7/10 < cos t} ∩ ({t : ℝ | cos t < 71/100} ∩
    ({t : ℝ | 7/10 < sin t} ∩ {t : ℝ | sin t < 71/100}))))
  exact isOpen_Ioo.inter ((isOpen_lt continuous_const continuous_cos).inter
    ((isOpen_lt continuous_cos continuous_const).inter
    ((isOpen_lt continuous_const continuous_sin).inter (isOpen_lt continuous_sin continuous_const))))

lemma angles499_mem : π/4 ∈ angles499 := by
  have hp := Real.pi_pos
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hn := Real.sqrt_nonneg (2:ℝ)
  have h1 : (7/10 : ℝ) < √2 / 2 := by by_contra! hh; nlinarith
  have h2 : √2 / 2 < (71/100 : ℝ) := by by_contra! hh; nlinarith
  exact ⟨⟨by linarith, by linarith⟩,
    by rwa [Real.cos_pi_div_four], by rwa [Real.cos_pi_div_four],
    by rwa [Real.sin_pi_div_four], by rwa [Real.sin_pi_div_four]⟩

lemma neg499_vanish {t : ℝ} (ht : t ∈ angles499) {x : Plane499} (hx : x ∈ quadrant499.Icc)
    (n : ℕ) : q499 n (OMA.S_mo_499322.rotation t x) = 0 := by
  by_contra h
  obtain ⟨a,b,c,d⟩ := q499_supp h
  have hx0 : 0 ≤ x 0 := (closed499 hx 0).1
  have hx1 : 0 ≤ x 1 := (closed499 hx 1).1
  have hs := ht.2.2.2.1
  have hc := ht.2.2.1
  have hc' := ht.2.1
  simp [OMA.S_mo_499322.rotation] at b c
  nlinarith [r499_pos n, mul_nonneg hx0 (sub_nonneg.mpr hs.le),
    mul_nonneg hx0 (sub_nonneg.mpr hc.le),
    mul_nonneg hx1 (show 0 ≤ sin t by linarith),
    mul_nonneg hx1 (show 0 ≤ cos t by linarith)]

noncomputable def rotatedPlat499 (n : ℕ) : Box (Fin 2) :=
  let r := r499 n
  rect499 (7/2*r) (71/20*r) (7/5*r) (29/20*r)
    (by linarith [r499_pos n]) (by linarith [r499_pos n])

lemma rotatedPlat499_le (n : ℕ) : rotatedPlat499 n ≤ quadrant499 := by
  rw [Box.le_iff_bounds]
  have hr := r499_pos n
  have hb := r499_le n
  constructor <;> intro i
  all_goals
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl <;> simp [rotatedPlat499, rect499, quadrant499, bounds499] <;> linarith

lemma rotatedPlat499_p {t : ℝ} (ht : t ∈ angles499) {n : ℕ} {x : Plane499}
    (hx : x ∈ rotatedPlat499 n) : p499 n (OMA.S_mo_499322.rotation t x) = 1 := by
  have a := point499 hx 0
  have b := point499 hx 1
  simp [rotatedPlat499, rect499] at a b
  have hr := r499_pos n
  obtain ⟨_, hc, hC, hs, hS⟩ := ht
  have hx0 : 0 ≤ x 0 := by linarith [a.1]
  have hx1 : 0 ≤ x 1 := by linarith [b.1]
  have hbound (y k : ℝ) (hy : 0 ≤ y) (hk : 7/10 < k) (hK : k < 71/100) :
      7/10*y ≤ y*k ∧ y*k ≤ 71/100*y := by
    constructor <;> nlinarith [mul_nonneg hy (sub_nonneg.mpr hk.le),
      mul_nonneg hy (sub_nonneg.mpr hK.le)]
  have h0 := hbound _ _ hx0 hc hC
  have h1 := hbound _ _ hx0 hs hS
  have h2 := hbound _ _ hx1 hc hC
  have h3 := hbound _ _ hx1 hs hS
  unfold p499
  simp only [OMA.S_mo_499322.rotation, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [tent499_one (by rw [le_div_iff₀ hr]; linarith [a.1,b.2,h0.1,h3.2])
    (by rw [div_le_iff₀ hr]; linarith [a.2,b.1,h0.2,h3.1]),
    tent499_one (by rw [le_sub_iff_add_le, le_div_iff₀ hr]; linarith [a.1,b.1,h1.1,h2.1])
    (by rw [sub_le_iff_le_add, div_le_iff₀ hr]; linarith [a.2,b.2,h1.2,h2.2]), mul_one]

lemma rotation499_cont (t : ℝ) : Continuous (OMA.S_mo_499322.rotation t) := by
  unfold OMA.S_mo_499322.rotation
  apply continuous_pi
  intro i
  fin_cases i <;> simp <;> fun_prop

lemma rot499_lower {t : ℝ} (ht : t ∈ angles499) (n : ℕ) :
    w499 n / 3600 ≤ ∫ x in (quadrant499 : Set Plane499), g499 n (OMA.S_mo_499322.rotation t x) := by
  let J := rotatedPlat499 n
  let I := quadrant499
  let u := fun x => g499 n (OMA.S_mo_499322.rotation t x)
  have hu : Continuous u := (g499_cont n).comp (rotation499_cont t)
  have hs : (J : Set Plane499) ⊆ (I : Set Plane499) := by
    intro x hx i
    have h := Box.le_iff_bounds.mp (rotatedPlat499_le n)
    exact ⟨(h.1 i).trans_lt (point499 hx i).1, (point499 hx i).2.trans (h.2 i)⟩
  have hn (x : Plane499) (hx : x ∈ I) : 0 ≤ u x := by
    simp [u, g499, neg499_vanish ht (I.coe_subset_Icc hx)]
    exact mul_nonneg (a499_pos n).le (p499_nn n _)
  have hmono := setIntegral_mono_set (intOn499 (J := I) hu)
    ((ae_restrict_iff' I.measurableSet_coe).mpr (ae_of_all _ hn))
    (Eventually.of_forall hs)
  have he : (∫ x in (J : Set Plane499), u x) = volume.real (J : Set Plane499) * a499 n := by
    rw [← smul_eq_mul, ← setIntegral_const]
    apply setIntegral_congr_fun J.measurableSet_coe
    intro x hx
    simp [u, g499, neg499_vanish ht (I.coe_subset_Icc (hs hx)), rotatedPlat499_p ht hx]
  have hv : volume.real (J : Set Plane499) = (r499 n)^2/400 := by
    rw [vol499_eq]
    simp [J, rotatedPlat499, rect499]
    ring
  change (∫ x in (J : Set Plane499), u x) ≤ (∫ x in (I : Set Plane499), u x) at hmono
  rw [he, hv] at hmono
  apply le_trans _ hmono
  have ha : a499 n * pm499 n = w499 n := div_mul_cancel₀ _ (pm499_pos n).ne'
  have hb := mul_le_mul_of_nonneg_left (pm499_le n) (a499_pos n).le
  rw [ha] at hb
  nlinarith

lemma rotated499_bad {t : ℝ} (ht : t ∈ angles499) : ¬ HKIntegrable (fun x => f499 (OMA.S_mo_499322.rotation t x)) := by
  intro h
  have hsub : quadrant499 ≤ square := by
    rw [Box.le_iff_bounds]
    constructor <;> intro i <;> norm_num [quadrant499, bounds499, square]
  have H := h.to_subbox hsub
  let I := quadrant499
  let F := fun x => f499 (OMA.S_mo_499322.rotation t x)
  let L := BoxIntegral.integral I Hen499 F Vol499
  have hb (N : ℕ) : ∑ n ∈ Finset.range N, w499 n / 3600 ≤ L := by
    let T := fun x => trunc499 N (OMA.S_mo_499322.rotation t x)
    have hT := boxInt499 (J := I) ((trunc499_cont N).comp (rotation499_cont t))
    have hpos : ∀ x ∈ I.Icc, 0 ≤ (F - T) x := by
      intro x hx
      have hn (n : ℕ) : 0 ≤ g499 n (OMA.S_mo_499322.rotation t x) := by
        simp [g499, neg499_vanish ht hx]
        exact mul_nonneg (a499_pos n).le (p499_nn n _)
      have hfin : ∃ K : ℕ, ∀ k ≥ K, g499 k (OMA.S_mo_499322.rotation t x) = 0 := by
        by_cases he : ∃ n, g499 n (OMA.S_mo_499322.rotation t x) ≠ 0
        · obtain ⟨n,hn⟩ := he
          have h0 := g499_shell hn 0
          obtain ⟨K,hK⟩ := eventually_atTop.mp (r499_lim.eventually
            (gt_mem_nhds (show (0:ℝ) < OMA.S_mo_499322.rotation t x 0 / 4 by linarith [r499_pos n, h0.1])))
          refine ⟨K, fun k hk => ?_⟩
          by_contra hh
          linarith [(g499_shell hh 0).2, hK k hk]
        · push Not at he
          exact ⟨0,fun k _ => he k⟩
      obtain ⟨K,hK⟩ := hfin
      have hs : Summable (fun n => g499 n (OMA.S_mo_499322.rotation t x)) :=
        summable_of_ne_finset_zero (s := Finset.range K) (fun n hn' => hK n (by simpa using hn'))
      exact sub_nonneg.mpr (hs.sum_le_tsum (Finset.range N) (fun n _ => hn n))
    have hn := BoxIntegral.integral_nonneg (l := Hen499) hpos (volume : Measure Plane499)
    change 0 ≤ BoxIntegral.integral I Hen499 (F - T) Vol499 at hn
    have hF : BoxIntegral.Integrable I Hen499 F Vol499 := H
    have hT' : HasIntegral I Hen499 T Vol499 (∫ x in (I : Set Plane499), T x) := hT
    rw [BoxIntegral.integral_sub hF hT'.integrable, hT'.integrable.hasIntegral.unique hT'] at hn
    apply le_trans _ (sub_nonneg.mp hn)
    rw [show (∫ x in (I : Set Plane499), T x) =
        ∑ n ∈ Finset.range N, ∫ x in (I : Set Plane499), g499 n (OMA.S_mo_499322.rotation t x) from
      integral_finsetSum _ (fun n _ => intOn499 ((g499_cont n).comp (rotation499_cont t)))]
    exact Finset.sum_le_sum (fun n _ => rot499_lower ht n)
  have hs : Summable (fun n => w499 n / 3600) :=
    summable_of_sum_range_le (fun n => by unfold w499; positivity) hb
  have hw : Summable w499 := by
    have e : (fun n => (3600 : ℝ) * (w499 n / 3600)) = w499 := by
      funext n
      ring
    rw [← e]
    exact hs.mul_left (3600 : ℝ)
  apply not_summable_one_div_natCast
  apply (summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ)) 1).mp
  have e : (fun n : ℕ => ((n : ℝ) + 1)⁻¹) = w499 := by
    funext n
    simp [w499, one_div]
  simpa only [Nat.cast_add, Nat.cast_one, one_div, e] using hw

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_499322.main) := by
  intro h
  have hs (x : Plane499) (hx : f499 x ≠ 0) : x 0 ^ 2 + x 1 ^ 2 ≤ 1 := by
    have he : ∃ n, g499 n x ≠ 0 := by
      by_contra! hh
      exact hx (by simp [f499, hh])
    obtain ⟨n, hn⟩ := he
    have a := g499_shell hn 0
    have b := g499_shell hn 1
    have hp := r499_pos n
    have hb := r499_le n
    have h0 : 0 ≤ x 0 ∧ x 0 ≤ 1/2 := ⟨by linarith [a.1], by linarith [a.2]⟩
    have h1 : 0 ≤ x 1 ∧ x 1 ≤ 1/2 := ⟨by linarith [b.1], by linarith [b.2]⟩
    nlinarith [mul_nonneg h0.1 (sub_nonneg.mpr h0.2), mul_nonneg h1.1 (sub_nonneg.mpr h1.2)]
  have hz := h f499 hs f499_hk
  have hm : angles499 ⊆ badAngles f499 := fun t ht =>
    ⟨⟨ht.1.1.le, ht.1.2⟩, rotated499_bad ht⟩
  have hp : (volume : Measure ℝ) angles499 ≠ 0 :=
    (angles499_open.measure_pos (volume : Measure ℝ) (show (angles499 : Set ℝ).Nonempty from ⟨_, angles499_mem⟩)).ne'
  apply hp
  exact le_antisymm ((measure_mono hm).trans hz.le) bot_le
