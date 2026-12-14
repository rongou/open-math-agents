import FormalConjectures.ErdosProblems.«513»
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.Polynomial.CauchyBound

/-!
The coefficient sequence comes from the original merged proof.
The maximum modulus principle reduces the bound to the transition circles.
-/

open Filter Set Bornology Polynomial
open scoped Nat NNReal Topology
private noncomputable def q : ℂ := -1 / 4

private lemma norm_q : ‖q‖ = (1 / 4 : ℝ) := by norm_num [q]

private noncomputable def seriesCoeff : ℕ → ℂ
  | 0 => 1
  | n + 1 => seriesCoeff n * q ^ n

private lemma coeff_ne (n : ℕ) : seriesCoeff n ≠ 0 := by
  induction n with
  | zero => exact one_ne_zero
  | succ n ih => exact mul_ne_zero ih (pow_ne_zero _ (by norm_num [q]))

private noncomputable def term (z : ℂ) (n : ℕ) := seriesCoeff n * z ^ n

private lemma term_succ (z : ℂ) (n : ℕ) : term z (n + 1) = term z n * (q ^ n * z) := by
  simp only [term, seriesCoeff, pow_succ z]
  ring

private lemma term_norm_succ (z : ℂ) (n : ℕ) :
    ‖term z (n + 1)‖ = ‖term z n‖ * ((1 / 4 : ℝ) ^ n * ‖z‖) := by
  rw [term_succ, norm_mul, norm_mul, norm_pow, norm_q]

private lemma summable_norm_term (z : ℂ) : Summable (fun n => ‖term z n‖) := by
  apply summable_of_ratio_norm_eventually_le (show (1 / 2 : ℝ) < 1 by norm_num)
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num)
    (by norm_num)).mul_const ‖z‖
  rw [zero_mul] at h
  filter_upwards [h.eventually_le_const (show (0 : ℝ) < 1 / 2 by norm_num)] with n hn
  rw [norm_norm, norm_norm, term_norm_succ, mul_comm (1 / 2 : ℝ)]
  gcongr

private noncomputable def f (z : ℂ) : ℂ := ∑' n, term z n

private lemma series : HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℂ seriesCoeff) 0 ⊤ := by
  refine ⟨?_, by simp, fun {z} _ => ?_⟩
  · rw [top_le_iff]
    refine FormalMultilinearSeries.radius_eq_top_of_summable_norm _ fun r => ?_
    simpa [term, FormalMultilinearSeries.ofScalars_norm] using summable_norm_term (r : ℂ)
  · simp only [zero_add, FormalMultilinearSeries.ofScalars_apply_eq', smul_eq_mul]
    change HasSum (term z) (f z)
    exact (summable_norm_term z).of_norm.hasSum

private lemma entire : Differentiable ℂ f :=
  fun z => (series.analyticAt_of_mem (by simp)).differentiableAt

private lemma derivative (n : ℕ) : iteratedDeriv n f 0 = (n ! : ℂ) * seriesCoeff n := by
  rw [iteratedDeriv_eq_iteratedFDeriv, series.iteratedFDeriv_eq_sum_of_completeSpace]
  simp [FormalMultilinearSeries.ofScalars, Fintype.card_perm, nsmul_eq_mul]

private lemma derivative_term (z : ℂ) (n : ℕ) :
    iteratedDeriv n f 0 * (n ! : ℝ)⁻¹ * z ^ n = term z n := by
  rw [derivative, Complex.ofReal_inv, Complex.ofReal_natCast, term]
  have hn : (n ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  field_simp

private lemma cauchy {g : ℂ → ℂ} (hg : Differentiable ℂ g) {r C : ℝ} (hr : 0 < r)
    (hC : ∀ z, ‖z‖ = r → ‖g z‖ ≤ C) (n : ℕ) :
    ‖iteratedDeriv n g 0 * (n ! : ℝ)⁻¹ * r ^ n‖ ≤ C := by
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr hg.diffContOnCl
    (fun z hz => hC z (mem_sphere_zero_iff_norm.mp hz))
  have hn : (0 : ℝ) < n ! := by exact_mod_cast Nat.factorial_pos n
  rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr hn.le), Real.norm_of_nonneg hr.le]
  rw [show ‖iteratedDeriv n g 0‖ * (n ! : ℝ)⁻¹ * r ^ n =
      ‖iteratedDeriv n g 0‖ * r ^ n / (n ! : ℝ) by ring]
  exact (div_le_iff₀ hn).mpr ((le_div_iff₀ (pow_pos hr n)).mp h |>.trans_eq (mul_comm _ _))

private noncomputable def modulus (r : ℝ) (g : ℂ → ℂ) :=
  ⨆ z : {z : ℂ // ‖z‖ = r}, ‖g z‖

private lemma term_le_modulus {g : ℂ → ℂ} (hg : Differentiable ℂ g) {r : ℝ}
    (hr : 0 < r) (n : ℕ) : ‖iteratedDeriv n g 0 * (n ! : ℝ)⁻¹ * r ^ n‖ ≤ modulus r g := by
  have hb : BddAbove (range fun z : {z : ℂ // ‖z‖ = r} => ‖g z‖) := by
    refine ((isCompact_sphere (0 : ℂ) r).image hg.continuous.norm).bddAbove.mono ?_
    rintro _ ⟨⟨w, hw⟩, rfl⟩
    exact ⟨w, mem_sphere_zero_iff_norm.mpr hw, rfl⟩
  exact cauchy hg hr (fun z hz => le_ciSup hb ⟨z, hz⟩) n

private lemma ratio_le_one {g : ℂ → ℂ} (hg : Differentiable ℂ g) {r : ℝ} (hr : 0 < r) :
    Erdos513.ratio r g ≤ 1 :=
  div_le_one_of_le₀ (ciSup_le (term_le_modulus hg hr)) (Real.iSup_nonneg fun _ => norm_nonneg _)

private lemma liminf_le_one {g : ℂ → ℂ} (hg : Differentiable ℂ g) :
    liminf (fun r => Erdos513.ratio r g) atTop ≤ 1 := by
  refine liminf_le_of_frequently_le ((eventually_gt_atTop 0).mono fun _ hr =>
    ratio_le_one hg hr).frequently (isBoundedUnder_of_eventually_ge (a := 0) ?_)
  exact Eventually.of_forall fun _ => div_nonneg (Real.iSup_nonneg fun _ => norm_nonneg _)
    (Real.iSup_nonneg fun _ => norm_nonneg _)

-- The four central terms factor into a linear term times a real factor on the unit circle.
private lemma central (w : ℂ) (hw : ‖w‖ = 1) :
    ‖q * w⁻¹ + 1 + w + q * w ^ 2‖ ≤ (29 / 16 : ℝ) := by
  have hw0 : w ≠ 0 := by intro h; simp [h] at hw
  have hinv := mul_inv_cancel₀ hw0
  let x := ‖1 + w‖
  have hx0 : 0 ≤ x := norm_nonneg _
  have hx2 : x ≤ 2 := by simpa [x, hw, one_add_one_eq_two] using norm_add_le (1 : ℂ) w
  have hx : ((x : ℝ) : ℂ) ^ 2 = 2 + w + w⁻¹ := by
    dsimp only [x]
    rw [← Complex.mul_conj', map_add, map_one, ← Complex.inv_eq_conj hw]
    linear_combination hinv
  have he : q * w⁻¹ + 1 + w + q * w ^ 2 =
      (1 + w) * (((7 - x ^ 2) / 4 : ℝ) : ℂ) := by
    push_cast
    rw [hx]
    unfold q
    linear_combination hinv / 4
  have hx4 : x ^ 2 ≤ 4 := by nlinarith [mul_nonneg (sub_nonneg.mpr hx2) hx0]
  rw [he, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  change x * ((7 - x ^ 2) / 4) ≤ _
  nlinarith [mul_nonneg (sq_nonneg (x - 3 / 2)) (show 0 ≤ x + 3 by positivity)]

private lemma transition {z : ℂ} (k : ℕ) (hz : ‖z‖ = (4 : ℝ) ^ (k + 1)) :
    ‖f z‖ ≤ (15 / 8 : ℝ) * ‖term z (k + 1)‖ := by
  let t := term z
  let w := q ^ (k + 1) * z
  have hw : ‖w‖ = 1 := by
    simp only [w, norm_mul, norm_pow, norm_q, hz, one_div, inv_pow, inv_mul_cancel₀ (by positivity : (4 : ℝ) ^ (k + 1) ≠ 0)]
  have hw0 : w ≠ 0 := by intro h; simp [h] at hw
  have ha : t k = t (k + 1) * (q * w⁻¹) := by
    rw [show t (k + 1) = t k * (q ^ k * z) from term_succ z k]
    symm
    calc
      _ = t k * (w * w⁻¹) := by simp only [w, pow_succ q]; ring
      _ = _ := by rw [mul_inv_cancel₀ hw0, mul_one]
  have hb : t (k + 2) = t (k + 1) * w := term_succ z (k + 1)
  have hc : t (k + 3) = t (k + 1) * (q * w ^ 2) := by
    rw [show t (k + 3) = t (k + 2) * (q ^ (k + 2) * z) from term_succ z (k + 2), hb]
    simp only [w, pow_succ q _]
    ring
  have hbefore : ∀ j < k, ‖t j‖ ≤ (1 / 16 : ℝ) * ‖t (j + 1)‖ := by
    intro j hj
    have hp : (4 : ℝ) ^ (j + 2) ≤ 4 ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [pow_add, show (4 : ℝ) ^ 2 = 16 by norm_num] at hp
    have hp' : 16 ≤ (1 / 4 : ℝ) ^ j * ‖z‖ := by
      rw [hz, one_div, inv_pow, inv_mul_eq_div, le_div_iff₀ (by positivity)]
      simpa [mul_comm] using hp
    rw [term_norm_succ]
    nlinarith [mul_nonneg (norm_nonneg (t j)) (sub_nonneg.mpr hp')]
  have hprefix : ∀ n ≤ k, (∑ j ∈ Finset.range n, ‖t j‖) ≤ (1 / 15 : ℝ) * ‖t n‖ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro hn
      rw [Finset.sum_range_succ]
      linarith [ih (by omega), hbefore n (by omega)]
  have hafter (j : ℕ) (hj : k + 3 ≤ j) : ‖t (j + 1)‖ ≤ (1 / 16 : ℝ) * ‖t j‖ := by
    rw [term_norm_succ]
    have hp : (4 : ℝ) ^ (k + 1 + 2) ≤ 4 ^ j := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [pow_add (4 : ℝ) (k + 1), show (4 : ℝ) ^ 2 = 16 by norm_num] at hp
    have hp' : (1 / 4 : ℝ) ^ j * ‖z‖ ≤ 1 / 16 := by
      rw [hz, one_div, inv_pow, inv_mul_eq_div, div_le_iff₀ (by positivity)]
      linarith
    rw [mul_comm (1 / 16 : ℝ)]
    gcongr
  have htail (n : ℕ) : ‖t (n + (k + 4))‖ ≤ (1 / 16 : ℝ) ^ n * ‖t (k + 4)‖ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show n + 1 + (k + 4) = n + (k + 4) + 1 by omega, pow_succ']
      exact (hafter _ (by omega)).trans (by rw [mul_assoc]; gcongr)
  have hs := (summable_nat_add_iff (k + 4)).mpr (summable_norm_term z)
  have htailSum : ‖∑' n : ℕ, t (n + (k + 4))‖ ≤ (16 / 15 : ℝ) * ‖t (k + 4)‖ := by
    refine (norm_tsum_le_tsum_norm hs).trans ?_
    have hgeom : Summable (fun n : ℕ => (1 / 16 : ℝ) ^ n * ‖t (k + 4)‖) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _
    refine (hs.tsum_le_tsum htail hgeom).trans_eq ?_
    rw [tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  have hleft : ‖t k‖ = (1 / 4 : ℝ) * ‖t (k + 1)‖ := by
    rw [ha, norm_mul, norm_mul, norm_q, norm_inv, hw, inv_one, mul_one, mul_comm]
  have hright : ‖t (k + 4)‖ ≤ (1 / 64 : ℝ) * ‖t (k + 1)‖ := by
    have h := hafter (k + 3) le_rfl
    rw [hc, norm_mul, norm_mul, norm_q, norm_pow, hw] at h
    norm_num at h
    linarith
  have hmain : ‖t k + t (k + 1) + t (k + 2) + t (k + 3)‖ ≤
      (29 / 16 : ℝ) * ‖t (k + 1)‖ := by
    rw [ha, hb, hc, show t (k + 1) * (q * w⁻¹) + t (k + 1) + t (k + 1) * w +
      t (k + 1) * (q * w ^ 2) = t (k + 1) * (q * w⁻¹ + 1 + w + q * w ^ 2) by ring,
      norm_mul, mul_comm]
    gcongr
    exact central w hw
  have hf : f z = (∑ j ∈ Finset.range k, t j) +
      (t k + t (k + 1) + t (k + 2) + t (k + 3)) + ∑' n : ℕ, t (n + (k + 4)) := by
    rw [f, ← (summable_norm_term z).of_norm.sum_add_tsum_nat_add (k + 4)]
    simp only [Finset.sum_range_succ]
    abel
  rw [hf]
  refine (norm_add_le _ _).trans ?_
  have hsum := (norm_add_le (∑ j ∈ Finset.range k, t j) _).trans
    (add_le_add (norm_sum_le _ _) hmain)
  have hp := hprefix k le_rfl
  rw [hleft] at hp
  linarith [norm_nonneg (t (k + 1))]

private lemma annulus_bound {z : ℂ} {k : ℕ} (hk : 1 ≤ k)
    (ha : (4 : ℝ) ^ k ≤ ‖z‖) (hb : ‖z‖ ≤ (4 : ℝ) ^ (k + 1)) :
    ‖f z‖ ≤ (15 / 8 : ℝ) * ‖term z (k + 1)‖ := by
  let U := (norm : ℂ → ℝ) ⁻¹' Icc (4 ^ k) (4 ^ (k + 1))
  have hU : IsClosed U := isClosed_Icc.preimage continuous_norm
  have hpos (w : ℂ) (hw : w ∈ U) : 0 < ‖w‖ := lt_of_lt_of_le (by positivity) hw.1
  have hdiff : DiffContOnCl ℂ (fun w : ℂ => f w / w ^ (k + 1)) U := by
    apply DifferentiableOn.diffContOnCl
    rw [hU.closure_eq]
    exact entire.differentiableOn.div (differentiable_id.pow _).differentiableOn
      (fun w hw => pow_ne_zero _ (norm_pos_iff.mp (hpos w hw)))
  have hbound (w : ℂ) (hw : w ∈ frontier U) :
      ‖f w / w ^ (k + 1)‖ ≤ (15 / 8 : ℝ) * ‖seriesCoeff (k + 1)‖ := by
    have hp := hpos w (hU.frontier_subset hw)
    rw [norm_div, norm_pow, div_le_iff₀ (pow_pos hp _), mul_assoc, ← norm_pow, ← norm_mul]
    change ‖f w‖ ≤ (15 / 8 : ℝ) * ‖term w (k + 1)‖
    have he := continuous_norm.frontier_preimage_subset _ hw
    rw [frontier_Icc (pow_le_pow_right₀ (by norm_num) (Nat.le_succ k))] at he
    change ‖w‖ ∈ ({(4 : ℝ) ^ k, (4 : ℝ) ^ (k + 1)} : Set ℝ) at he
    rcases Set.mem_insert_iff.mp he with h | h
    · have h' : ‖f w‖ ≤ (15 / 8 : ℝ) * ‖term w k‖ := by
        obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
        exact transition j h
      rw [term_norm_succ, h, one_div, inv_pow, inv_mul_cancel₀ (by positivity), mul_one]
      exact h'
    · exact transition k (Set.mem_singleton_iff.mp h)
  have h := Complex.norm_le_of_forall_mem_frontier_norm_le
    (isBounded_iff_forall_norm_le.mpr ⟨_, fun w (hw : w ∈ U) => hw.2⟩) hdiff hbound
    (subset_closure (show z ∈ U from ⟨ha, hb⟩))
  rwa [norm_div, norm_pow, div_le_iff₀ (pow_pos (hpos z ⟨ha, hb⟩) _), mul_assoc,
    ← norm_pow, ← norm_mul] at h

private lemma ratio_lower {r : ℝ} (hr : 4 ≤ r) : (8 / 15 : ℝ) ≤ Erdos513.ratio r f := by
  have hp : 0 < r := by linarith
  let N := Nat.floor r
  let k := Nat.log 4 N
  have hN : 4 ≤ N := Nat.le_floor (by exact_mod_cast hr)
  have hk : 1 ≤ k := Nat.le_log_of_pow_le (by norm_num) (by simpa using hN)
  have ha : (4 : ℝ) ^ k ≤ r := le_trans
    (by exact_mod_cast Nat.pow_log_le_self 4 (by omega : N ≠ 0)) (Nat.floor_le hp.le)
  have hb : r ≤ (4 : ℝ) ^ (k + 1) := (Nat.lt_floor_add_one r).le.trans
    (by exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num : 1 < 4) N)
  have hM : modulus r f ≤ (15 / 8 : ℝ) * ‖term (r : ℂ) (k + 1)‖ := by
    let : Nonempty {z : ℂ // ‖z‖ = r} := ⟨⟨r, by simp [abs_of_pos hp]⟩⟩
    refine ciSup_le fun ⟨z, hz⟩ => ?_
    have h := annulus_bound (z := z) hk (by rwa [hz]) (by rwa [hz])
    simpa only [term, norm_mul, norm_pow, hz, Complex.norm_real, Real.norm_of_nonneg hp.le] using h
  have ht (n : ℕ) : 0 < ‖term (r : ℂ) n‖ :=
    norm_pos_iff.mpr (mul_ne_zero (coeff_ne n) (pow_ne_zero _ (by exact_mod_cast hp.ne')))
  have hC (n : ℕ) := term_le_modulus entire hp n
  simp only [derivative_term] at hC
  have hMp := (ht 0).trans_le (hC 0)
  change _ ≤ (⨆ n, _) / modulus r f
  rw [le_div_iff₀ hMp]
  refine le_trans ?_ (le_ciSup ⟨modulus r f, Set.forall_mem_range.mpr ?_⟩ (k + 1))
  · rw [derivative_term]
    linarith
  · simpa only [derivative_term] using hC

-- Algebraic functions have polynomial growth by Cauchy's root bound.
private lemma transcendental : Transcendental ℂ[X] f := by
  classical
  rintro ⟨p, hp, hpf⟩
  let D := (Finset.range p.natDegree).sup (fun j => (p.coeff j).natDegree) + 1
  let P := (X : ℂ[X]) ^ D * p.leadingCoeff
  have hL := leadingCoeff_ne_zero.mpr hp
  have hP : P ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) hL
  have hdeg : P.natDegree = D + p.leadingCoeff.natDegree := by
    simp [P, natDegree_mul (pow_ne_zero _ X_ne_zero) hL]
  have hsmall : ∀ᶠ z in cobounded ℂ, ∀ j ∈ Finset.range p.natDegree,
      ‖(p.coeff j).eval z‖ ≤ ‖z‖ ^ D * ‖p.leadingCoeff.eval z‖ := by
    rw [eventually_all_finset]
    intro j hj
    have hlt : (p.coeff j).degree < P.degree := by
      rw [degree_eq_natDegree hP, hdeg]
      apply degree_le_natDegree.trans_lt
      have hj' := Finset.le_sup (f := fun i => (p.coeff i).natDegree) hj
      exact_mod_cast (show (p.coeff j).natDegree < D + p.leadingCoeff.natDegree by dsimp [D]; omega)
    simpa [P, norm_mul, norm_pow] using
      (isLittleO_cobounded_of_degree_lt hlt).bound (show (0 : ℝ) < 1 by norm_num)
  have hlead : ∀ᶠ z in cobounded ℂ, p.leadingCoeff.eval z ≠ 0 := by
    filter_upwards [eventually_cobounded_le_norm (p.leadingCoeff.cauchyBound : ℝ)] with z hz h
    exact (not_lt_of_ge hz) (by exact_mod_cast (IsRoot.norm_lt_cauchyBound hL h))
  have hgrowth : ∀ᶠ z in cobounded ℂ, ‖f z‖ ≤ 2 * ‖z‖ ^ D := by
    filter_upwards [hsmall, hlead, eventually_cobounded_le_norm (E := ℂ) 1] with z hz hl h1
    let e := evalRingHom z
    let Q := p.map e
    have hld : Q.leadingCoeff = p.leadingCoeff.eval z :=
      leadingCoeff_map_of_leadingCoeff_ne_zero e hl
    have hd : Q.natDegree = p.natDegree := natDegree_map_of_leadingCoeff_ne_zero e hl
    have hQ : Q ≠ 0 := leadingCoeff_ne_zero.mp (hld ▸ hl)
    have hroot : Q.IsRoot (f z) := by
      have h := congrArg (fun g : ℂ → ℂ => g z) hpf
      simp only [aeval_def, eval₂_eq_sum_range, Finset.sum_apply, Pi.mul_apply, Pi.pow_apply,
        Pi.zero_apply] at h
      simpa [IsRoot.def, Q, eval_eq_sum_range, hd, coeff_map, e] using h
    have hsup : ((Finset.range Q.natDegree).sup (fun j => ‖Q.coeff j‖₊) : ℝ≥0) ≤
        ‖z‖₊ ^ D * ‖Q.leadingCoeff‖₊ := by
      refine Finset.sup_le fun j hj => ?_
      rw [hd] at hj
      exact_mod_cast (show ‖Q.coeff j‖ ≤ ‖z‖ ^ D * ‖Q.leadingCoeff‖ by
        simpa [Q, e, coeff_map, hld] using hz j hj)
    have hcb : Q.cauchyBound ≤ ‖z‖₊ ^ D + 1 := by
      rw [cauchyBound]
      gcongr
      exact (div_le_iff₀ (by simpa [hld] using norm_pos_iff.mpr hl)).mpr hsup
    have hf := (hroot.norm_lt_cauchyBound hQ).le.trans hcb
    have hf' : ‖f z‖ ≤ ‖z‖ ^ D + 1 := by exact_mod_cast hf
    linarith [one_le_pow₀ h1 (n := D)]
  obtain ⟨R, _, hR⟩ := hasBasis_cobounded_norm.eventually_iff.mp hgrowth
  let r := max R (2 / ‖seriesCoeff (D + 1)‖) + 1
  have hcoeff : 0 < ‖seriesCoeff (D + 1)‖ := norm_pos_iff.mpr (coeff_ne _)
  have hr : 0 < r := by dsimp [r]; linarith [le_max_right R (2 / ‖seriesCoeff (D + 1)‖),
    (show 0 ≤ 2 / ‖seriesCoeff (D + 1)‖ by positivity)]
  have hc := cauchy entire hr (C := 2 * r ^ D) (fun z hz => by
    simpa [hz] using hR (show R ≤ ‖z‖ by rw [hz]; dsimp [r]; linarith [le_max_left R (2 / ‖seriesCoeff (D + 1)‖)])) (D + 1)
  rw [derivative_term, term, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr.le,
    pow_succ', ← mul_assoc, mul_le_mul_iff_left₀ (pow_pos hr _)] at hc
  have hlt : 2 / ‖seriesCoeff (D + 1)‖ < r := by dsimp [r]; linarith [le_max_right R (2 / ‖seriesCoeff (D + 1)‖)]
  linarith [(div_lt_iff₀ hcoeff).mp hlt]

theorem OMA.solution : type_of% @Erdos513.erdos_513.variants.lower_bound := by
  have hub := isBoundedUnder_of_eventually_le ((eventually_gt_atTop (0 : ℝ)).mono
    fun _ hr => ratio_le_one entire hr)
  have hl := le_liminf_of_le hub.isCoboundedUnder_ge ((eventually_ge_atTop (4 : ℝ)).mono
    fun _ hr => ratio_lower hr)
  let G := {g : ℂ → ℂ // Transcendental ℂ[X] g ∧ Differentiable ℂ g}
  let L (g : G) := liminf (fun r => Erdos513.ratio r g) atTop
  have hb : BddAbove (range L) := ⟨1, forall_mem_range.mpr fun g => liminf_le_one g.2.2⟩
  have hm : L ⟨f, transcendental, entire⟩ ≤ Erdos513.maxTermConstant := le_ciSup hb _
  change liminf (fun r => Erdos513.ratio r f) atTop ≤ Erdos513.maxTermConstant at hm
  linarith
