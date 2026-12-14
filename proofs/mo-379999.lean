import OMAStatements.S_mo_379999
import Mathlib
-- Credit: @pankajarm
-- Uses Mathlib's Eisenstein series E_k, E2 and its slash-action anomaly D2,
-- and the q-expansion machinery of Mathlib (EisensteinSeries/QExpansion.lean).

open Complex UpperHalfPlane ModularForm Matrix MatrixGroups ArithmeticFunction
open scoped Manifold Pointwise ArithmeticFunction.sigma

namespace OMA.S_mo_379999


noncomputable def g2 : GL (Fin 2) ℝ := GeneralLinearGroup.mkOfDetNeZero !![2, 0; 0, 1] (by simp)

lemma g2_val : (g2 : Matrix (Fin 2) (Fin 2) ℝ) = !![2, 0; 0, 1] := rfl

lemma g2_det : (g2.det : ℝ) = 2 := by
  simp [GeneralLinearGroup.val_det_apply, g2_val, det_fin_two]

lemma g2_smul (z : ℍ) : ((g2 • z : ℍ) : ℂ) = 2 * (z : ℂ) := by
  rw [coe_smul_of_det_pos (by rw [g2_det]; norm_num)]
  simp [num, denom, g2_val]

lemma g2_denom (z : ℂ) : denom g2 z = 1 := by
  simp [denom, g2_val]

lemma g2_slash (F : ℍ → ℂ) (w : ℤ) (z : ℍ) :
    (F ∣[w] g2) z = 2 ^ (w - 1) * F (g2 • z) := by
  rw [ModularForm.slash_apply, g2_denom]
  have : UpperHalfPlane.σ g2 = .refl ℝ ℂ := by
    have h2 : (0 : ℝ) < g2.det.val := by rw [g2_det]; norm_num
    rw [UpperHalfPlane.σ, if_pos h2]
  rw [this, g2_det]
  simp only [ContinuousAlgEquiv.refl_apply, _root_.one_zpow, mul_one, abs_two]
  push_cast
  ring

abbrev G0 : Subgroup (GL (Fin 2) ℝ) := (CongruenceSubgroup.Gamma0 2 : Subgroup (GL (Fin 2) ℝ))

/-- conjugate of an element of Gamma0 2 -/
def conjG (γ : SL(2, ℤ)) (h : 2 ∣ γ 1 0) : SL(2, ℤ) :=
  ⟨!![γ 0 0, 2 * γ 0 1; γ 1 0 / 2, γ 1 1], by
    obtain ⟨c, hc⟩ := h
    have hdet := γ.2
    rw [det_fin_two] at hdet
    rw [det_fin_two_of, hc, Int.mul_ediv_cancel_left _ two_ne_zero]
    rw [hc] at hdet
    linear_combination hdet⟩

lemma conjG_val (γ : SL(2, ℤ)) (h : 2 ∣ γ 1 0) :
    ((conjG γ h : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
      !![γ 0 0, 2 * γ 0 1; γ 1 0 / 2, γ 1 1] := rfl

lemma mapGL_apply (γ : SL(2, ℤ)) (i j : Fin 2) :
    ((γ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) i j = ((γ i j : ℤ) : ℝ) := by
  rfl

lemma mapGL_apply' (γ : SL(2, ℤ)) (i j : Fin 2) :
    ((SpecialLinearGroup.mapGL ℝ γ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) i j =
      ((γ i j : ℤ) : ℝ) := by
  rfl

lemma coe_eq_mapGL (γ : SL(2, ℤ)) : (γ : GL (Fin 2) ℝ) = SpecialLinearGroup.mapGL ℝ γ := rfl

lemma g2_mul (γ : SL(2, ℤ)) (h : 2 ∣ γ 1 0) :
    g2 * (γ : GL (Fin 2) ℝ) = (conjG γ h : GL (Fin 2) ℝ) * g2 := by
  have h' := h
  obtain ⟨c, hc⟩ := h'
  ext i j
  rw [Units.val_mul, Units.val_mul, Matrix.mul_apply, Matrix.mul_apply]
  simp only [Fin.sum_univ_two, mapGL_apply, conjG_val, g2_val]
  fin_cases i <;> fin_cases j <;> simp [hc] <;> ring

lemma G0_le : G0 ≤ 𝒮ℒ := Subgroup.map_le_range _ _

lemma conj_le : ConjAct.toConjAct g2 • G0 ≤ 𝒮ℒ := by
  intro x hx
  rw [Subgroup.mem_smul_pointwise_iff_exists] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  obtain ⟨γ, hγ, rfl⟩ := Subgroup.mem_map.mp hy
  rw [CongruenceSubgroup.Gamma0_mem] at hγ
  have h2 : (2 : ℤ) ∣ γ 1 0 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd (γ 1 0) 2).mp hγ
    exact_mod_cast this
  rw [ConjAct.toConjAct_smul]
  refine ⟨conjG γ h2, ?_⟩
  have := g2_mul γ h2
  rw [coe_eq_mapGL, coe_eq_mapGL] at this
  rw [this, mul_assoc, mul_inv_cancel, mul_one]

lemma isBoundedAt_sub {c : OnePoint ℝ} {f f' : ℍ → ℂ} {k : ℤ} (hf : c.IsBoundedAt f k)
    (hf' : c.IsBoundedAt f' k) : c.IsBoundedAt (f - f') k := by
  intro g hg
  have h1 := hf g hg
  have h2 := hf' g hg
  rw [sub_eq_add_neg, SlashAction.add_slash, SlashAction.neg_slash]
  exact h1.add h2.neg

noncomputable def mkForm (w : ℤ) (F : ℍ → ℂ) (hol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F)
    (hb : ∀ c : OnePoint ℝ, IsCusp c 𝒮ℒ → c.IsBoundedAt F w)
    (hinv : ∀ γ : SL(2, ℤ), γ ∈ CongruenceSubgroup.Gamma0 2 →
      (F - F ∣[w] g2) ∣[w] γ = F - F ∣[w] g2) : ModularForm G0 w where
  toFun := F - F ∣[w] g2
  slash_action_eq' γ hγ := by
    obtain ⟨γ0, hγ0, rfl⟩ := Subgroup.mem_map.mp hγ
    exact hinv γ0 hγ0
  holo' := hol.sub (hol.slash w g2)
  bdd_at_cusps' {c} hc := by
    have hc1 : IsCusp c 𝒮ℒ := hc.mono G0_le
    have hc2 : IsCusp (g2 • c) 𝒮ℒ := (hc.smul g2).mono conj_le
    exact isBoundedAt_sub (hb c hc1) (OnePoint.IsBoundedAt.smul_iff.mp (hb _ hc2))

lemma mkForm_apply (w : ℤ) (F : ℍ → ℂ) (hol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F)
    (hb : ∀ c : OnePoint ℝ, IsCusp c 𝒮ℒ → c.IsBoundedAt F w)
    (hinv : ∀ γ : SL(2, ℤ), γ ∈ CongruenceSubgroup.Gamma0 2 →
      (F - F ∣[w] g2) ∣[w] γ = F - F ∣[w] g2) (z : ℍ) :
    mkForm w F hol hb hinv z = F z - 2 ^ (w - 1) * F (g2 • z) := by
  show (F - F ∣[w] g2) z = _
  rw [Pi.sub_apply, g2_slash]

lemma slash_sub' (f f' : ℍ → ℂ) (k : ℤ) (g : GL (Fin 2) ℝ) :
    (f - f') ∣[k] g = f ∣[k] g - f' ∣[k] g := by
  rw [sub_eq_add_neg, SlashAction.add_slash, SlashAction.neg_slash, ← sub_eq_add_neg]

lemma two_dvd_of_mem {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma0 2) : (2 : ℤ) ∣ γ 1 0 := by
  rw [CongruenceSubgroup.Gamma0_mem] at hγ
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd (γ 1 0) 2).mp hγ

/-- the weight `k+1 ≥ 4` case -/
theorem formE (k : ℕ) (hk : 3 ≤ k + 1) : ∃ H : ModularForm G0 ((k : ℤ) + 1),
    ∀ z, H z = ModularForm.E hk z - 2 ^ k * ModularForm.E hk (g2 • z) := by
  have hw : (((k + 1 : ℕ) : ℤ)) = (k : ℤ) + 1 := by push_cast; ring
  have hb0 : ∀ c : OnePoint ℝ, IsCusp c 𝒮ℒ → c.IsBoundedAt (ModularForm.E hk) ((k + 1 : ℕ) : ℤ) :=
    fun c hc => ModularFormClass.bdd_at_cusps (ModularForm.E hk) hc
  have hE0 : ∀ δ : SL(2, ℤ),
      (⇑(ModularForm.E hk)) ∣[((k + 1 : ℕ) : ℤ)] (δ : GL (Fin 2) ℝ) = ModularForm.E hk :=
    fun δ => SlashInvariantForm.slash_action_eqn (ModularForm.E hk) (δ : GL (Fin 2) ℝ) ⟨δ, rfl⟩
  have hhol := ModularFormClass.holo (ModularForm.E hk)
  generalize (⇑(ModularForm.E hk) : ℍ → ℂ) = F at hb0 hE0 hhol
  rw [hw] at hb0 hE0
  have hinv : ∀ γ : SL(2, ℤ), γ ∈ CongruenceSubgroup.Gamma0 2 →
      (F - F ∣[(k : ℤ) + 1] g2) ∣[(k : ℤ) + 1] γ = F - F ∣[(k : ℤ) + 1] g2 := by
    intro γ hγ
    have h2 := two_dvd_of_mem hγ
    rw [ModularForm.SL_slash, slash_sub', hE0, ← SlashAction.slash_mul, g2_mul γ h2,
      SlashAction.slash_mul, hE0]
  refine ⟨mkForm ((k : ℤ) + 1) F hhol hb0 hinv, fun z => ?_⟩
  rw [mkForm_apply]
  congr 2
  simp

lemma D2_bdd (γ : SL(2, ℤ)) : IsBoundedAtImInfty (EisensteinSeries.D2 γ) := by
  rw [isBoundedAtImInfty_iff]
  refine ⟨2 * Real.pi, 1, fun z hz => ?_⟩
  have hden := UpperHalfPlane.c_mul_im_sq_le_normSq_denom (g := (γ : GL (Fin 2) ℝ)) (z := z)
  have hne := denom_ne_zero (γ : GL (Fin 2) ℝ) z
  have hc : ((γ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = ((γ 1 0 : ℤ) : ℝ) := mapGL_apply γ 1 0
  rw [hc] at hden
  have hnorm : ‖denom (γ : GL (Fin 2) ℝ) z‖ ^ 2 = Complex.normSq (denom (γ : GL (Fin 2) ℝ) z) :=
    (Complex.sq_norm _)
  have hc2 : |((γ 1 0 : ℤ) : ℝ)| ≤ ‖denom (γ : GL (Fin 2) ℝ) z‖ := by
    have h1 : ((γ 1 0 : ℤ) : ℝ) ^ 2 ≤ ‖denom (γ : GL (Fin 2) ℝ) z‖ ^ 2 := by
      rw [hnorm]
      refine le_trans ?_ hden
      have him : 1 ≤ z.im := hz
      rw [mul_pow]
      have : (0:ℝ) ≤ ((γ 1 0 : ℤ) : ℝ) ^ 2 := sq_nonneg _
      have h3 : (1:ℝ) ≤ z.im ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left h3 this]
    exact abs_le_of_sq_le_sq' h1 (norm_nonneg _) |>.2 |> fun h => by
      rcases abs_cases ((γ 1 0 : ℤ) : ℝ) with ⟨h', _⟩ | ⟨h', _⟩
      · rw [h']; exact h
      · rw [h']; linarith [(abs_le_of_sq_le_sq' h1 (norm_nonneg _)).1]
  simp only [EisensteinSeries.D2, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_eq_abs, Complex.norm_I, mul_one, Complex.norm_intCast]
  rw [div_le_iff₀ (norm_pos_iff.mpr hne), abs_of_pos Real.pi_pos]
  have hpi := Real.pi_pos
  nlinarith

lemma σ_g2 : UpperHalfPlane.σ g2 = .refl ℝ ℂ := by
  have h2 : (0 : ℝ) < g2.det.val := by rw [g2_det]; norm_num
  rw [UpperHalfPlane.σ, if_pos h2]

lemma D2_g2 (γ : SL(2, ℤ)) (h : 2 ∣ γ 1 0) :
    (EisensteinSeries.D2 (conjG γ h)) ∣[(2 : ℤ)] g2 = EisensteinSeries.D2 γ := by
  have h' := h
  obtain ⟨c, hc⟩ := h'
  ext z
  rw [g2_slash]
  simp only [EisensteinSeries.D2, denom, g2_smul, mapGL_apply, conjG_val]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one, hc, Int.mul_ediv_cancel_left _ two_ne_zero]
  have hne := denom_ne_zero (γ : GL (Fin 2) ℝ) z
  simp only [denom, mapGL_apply, hc] at hne
  push_cast at hne ⊢
  have hne2 : (c : ℂ) * (2 * (z : ℂ)) + ((γ 1 1 : ℤ) : ℂ) ≠ 0 := by
    contrapose! hne; linear_combination hne
  field_simp

theorem formE2 (w : ℤ) (hw : w = 2) : ∃ H : ModularForm G0 w,
    ∀ z, H z = EisensteinSeries.E2 z - 2 * EisensteinSeries.E2 (g2 • z) := by
  have hb : ∀ c : OnePoint ℝ, IsCusp c 𝒮ℒ → c.IsBoundedAt EisensteinSeries.E2 2 := by
    intro c hc
    rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
    intro γ _
    rw [EisensteinSeries.E2_slash_action]
    exact EisensteinSeries.isBoundedAtImInfty_E2.sub ((D2_bdd γ).smul _)
  have hinv : ∀ γ : SL(2, ℤ), γ ∈ CongruenceSubgroup.Gamma0 2 →
      (EisensteinSeries.E2 - EisensteinSeries.E2 ∣[(2 : ℤ)] g2) ∣[(2 : ℤ)] γ =
        EisensteinSeries.E2 - EisensteinSeries.E2 ∣[(2 : ℤ)] g2 := by
    intro γ hγ
    have h2 := two_dvd_of_mem hγ
    rw [ModularForm.SL_slash, slash_sub', ← ModularForm.SL_slash, EisensteinSeries.E2_slash_action,
      ← SlashAction.slash_mul, g2_mul γ h2, SlashAction.slash_mul, ← ModularForm.SL_slash,
      EisensteinSeries.E2_slash_action, slash_sub', ModularForm.smul_slash, D2_g2, σ_g2]
    simp only [ContinuousAlgEquiv.refl_apply]
    abel
  subst hw
  refine ⟨mkForm 2 EisensteinSeries.E2 _root_.E2_mdifferentiable hb hinv, fun z => ?_⟩
  rw [mkForm_apply]
  norm_num




lemma even_divisors (m : ℕ) :
    (2 * m).divisors.filter Even = m.divisors.image (fun e => 2 * e) := by
  ext d
  simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_image]
  constructor
  · rintro ⟨⟨hd, hm⟩, ⟨e, rfl⟩⟩
    refine ⟨e, ⟨?_, by omega⟩, by ring⟩
    have : 2 * e ∣ 2 * m := by rw [show e + e = 2 * e by ring] at hd; exact hd
    exact Nat.dvd_of_mul_dvd_mul_left (by norm_num) this
  · rintro ⟨e, ⟨he, hm⟩, rfl⟩
    exact ⟨⟨mul_dvd_mul_left 2 he, by omega⟩, ⟨e, by ring⟩⟩

lemma odd_divisors_of_odd (n : ℕ) (hn : ¬ 2 ∣ n) :
    n.divisors.filter Odd = n.divisors := by
  apply Finset.filter_true_of_mem
  intro d hd
  rw [Nat.mem_divisors] at hd
  rw [Nat.odd_iff]
  by_contra h
  have : 2 ∣ d := by omega
  exact hn (this.trans hd.1)

lemma sigma_split (k n : ℕ) :
    σ k n = sigmaOdd k n + (if 2 ∣ n then 2 ^ k * σ k (n / 2) else 0) := by
  rw [sigma_apply, sigmaOdd]
  split_ifs with h
  · obtain ⟨m, rfl⟩ := h
    rw [← Finset.sum_filter_add_sum_filter_not (2 * m).divisors Odd]
    congr 1
    have : (2 * m).divisors.filter (fun d => ¬ Odd d) = (2 * m).divisors.filter Even := by
      congr 1; ext d; simp [Nat.not_odd_iff_even]
    rw [this, even_divisors, Finset.sum_image (fun a _ b _ h => by simpa using h),
      Nat.mul_div_cancel_left _ (by norm_num), sigma_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => by ring
  · rw [odd_divisors_of_odd n h, add_zero]

lemma summable_sigma_q (k : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ => (σ k n : ℂ) * q ^ n := by
  apply Summable.of_norm_bounded
    (summable_norm_pow_mul_geometric_of_norm_lt_one (k + 1) hq)
  intro n
  simp only [norm_mul, Complex.norm_natCast, norm_pow]
  gcongr
  exact_mod_cast (ArithmeticFunction.sigma_le_pow_succ k n)

lemma summable_sigmaOdd_q (k : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ => (sigmaOdd k n : ℂ) * q ^ n := by
  apply Summable.of_norm_bounded
    (summable_norm_pow_mul_geometric_of_norm_lt_one (k + 1) hq)
  intro n
  simp only [norm_mul, Complex.norm_natCast, norm_pow]
  gcongr
  have h1 := sigma_split k n
  have h2 := ArithmeticFunction.sigma_le_pow_succ k n
  exact_mod_cast (by omega : sigmaOdd k n ≤ n ^ (k + 1))

/-- the key series identity -/
lemma series_identity (k : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    ∑' n : ℕ+, (σ k n : ℂ) * q ^ (n : ℕ) - 2 ^ k * ∑' n : ℕ+, (σ k n : ℂ) * (q ^ 2) ^ (n : ℕ) =
      ∑' n : ℕ+, (sigmaOdd k n : ℂ) * q ^ (n : ℕ) := by
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; nlinarith [norm_nonneg q]
  -- move everything to sums over ℕ
  have e1 : ∀ f : ℕ → ℂ, f 0 = 0 → ∑' n : ℕ+, f n = ∑' n : ℕ, f n := by
    intro f hf
    apply Function.Injective.tsum_eq PNat.coe_injective
    intro n hn
    have : n ≠ 0 := by rintro rfl; exact hn hf
    exact ⟨⟨n, Nat.pos_of_ne_zero this⟩, rfl⟩
  rw [e1 (fun n => (σ k n : ℂ) * q ^ n) (by simp), e1 (fun n => (σ k n : ℂ) * (q ^ 2) ^ n) (by simp),
    e1 (fun n => (sigmaOdd k n : ℂ) * q ^ n) (by simp [sigmaOdd])]
  -- the even part
  let g : ℕ → ℂ := fun n => if 2 ∣ n then 2 ^ k * (σ k (n / 2) : ℂ) * q ^ n else 0
  have hinj : Function.Injective (fun n : ℕ => 2 * n) := by intro a b h; simp at h; omega
  have hcomp : (g ∘ fun n : ℕ => 2 * n) = fun n => 2 ^ k * ((σ k n : ℂ) * (q ^ 2) ^ n) := by
    funext n
    simp only [Function.comp, g, dvd_mul_right, if_true, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
    rw [← pow_mul]; ring
  have hsupp : ∀ n ∉ Set.range (fun n : ℕ => 2 * n), g n = 0 := by
    intro n hn
    by_cases h : 2 ∣ n
    · obtain ⟨m, rfl⟩ := h; exact absurd ⟨m, rfl⟩ hn
    · simp [g, h]
  have hg : ∑' n : ℕ, g n = 2 ^ k * ∑' n : ℕ, (σ k n : ℂ) * (q ^ 2) ^ n := by
    rw [← tsum_mul_left, ← hinj.tsum_eq]
    · rw [← hcomp]; rfl
    · intro n hn
      by_contra h'
      exact hn (hsupp n h')
  have hsg : Summable g := by
    rw [← hinj.summable_iff hsupp, hcomp]
    exact (summable_sigma_q k hq2).mul_left (2 ^ k)
  rw [← hg, ← (summable_sigma_q k hq).tsum_sub hsg]
  refine tsum_congr fun n => ?_
  have := sigma_split k n
  simp only [g]
  split_ifs with h
  · rw [if_pos h] at this
    rw [this]; push_cast; ring
  · rw [if_neg h] at this
    rw [this]; push_cast; ring


lemma exp_g2 (z : ℍ) :
    cexp (2 * Real.pi * Complex.I * ((g2 • z : ℍ) : ℂ)) = cexp (2 * Real.pi * Complex.I * (z : ℂ)) ^ 2 := by
  rw [g2_smul, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

lemma part3 (k : ℕ) (hk : Odd k) : ∃ H : ModularForm G0 ((k : ℤ) + 1),
    ∀ z : ℍ, H z = (1 - (2 : ℂ) ^ k) +
      (-(2 * ((k : ℂ) + 1) / (bernoulli (k + 1) : ℂ))) * thetaSeries k z := by
  rcases Nat.lt_or_ge k 3 with hk3 | hk3
  · have hk1 : k = 1 := by obtain ⟨j, rfl⟩ := hk; omega
    subst hk1
    obtain ⟨H, hH⟩ := formE2 (((1 : ℕ) : ℤ) + 1) (by norm_num)
    refine ⟨H, fun z => ?_⟩
    rw [hH, EisensteinSeries.E2_eq_tsum_cexp, EisensteinSeries.E2_eq_tsum_cexp, exp_g2]
    have hq := UpperHalfPlane.norm_exp_two_pi_I_lt_one z
    have := series_identity 1 hq
    rw [thetaSeries, ← this, bernoulli_two]
    push_cast
    ring
  · have hk' : 3 ≤ k + 1 := by omega
    have hev : Even (k + 1) := hk.add_one
    obtain ⟨H, hH⟩ := formE k hk'
    refine ⟨H, fun z => ?_⟩
    rw [hH, EisensteinSeries.q_expansion_bernoulli hk' hev,
      EisensteinSeries.q_expansion_bernoulli hk' hev, exp_g2]
    have hq := UpperHalfPlane.norm_exp_two_pi_I_lt_one z
    have := series_identity k hq
    simp only [zpow_natCast, Nat.add_sub_cancel] at *
    rw [thetaSeries, ← this]
    push_cast
    ring

lemma sigmaOdd_le (k n : ℕ) : sigmaOdd k n ≤ n ^ (k + 1) := by
  have h1 := sigma_split k n
  have h2 := ArithmeticFunction.sigma_le_pow_succ k n
  omega

/-- coefficient sequence over ℕ -/
noncomputable def acoef (k n : ℕ) : ℂ := (sigmaOdd k n : ℂ) / (n : ℂ) ^ k

lemma acoef_zero (k : ℕ) : acoef k 0 = 0 := by
  simp [acoef, sigmaOdd]

lemma acoef_bigO (k : ℕ) :
    (acoef k) =O[Filter.atTop] (fun n : ℕ ↦ ((n : ℝ) ^ 1)) := by
  apply Asymptotics.IsBigO.of_bound 1
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  simp only [acoef, norm_div, Complex.norm_natCast, norm_pow, one_mul, pow_one,
    Real.norm_natCast]
  have hn' : (0 : ℝ) < (n : ℝ) ^ k := by positivity
  rw [div_le_iff₀ hn']
  have := sigmaOdd_le k n
  have : ((sigmaOdd k n : ℕ) : ℝ) ≤ ((n ^ (k + 1) : ℕ) : ℝ) := by exact_mod_cast this
  push_cast at this
  calc ((sigmaOdd k n : ℕ) : ℝ) ≤ (n : ℝ) ^ (k + 1) := this
    _ = n * n ^ k := by ring

lemma pnat_tsum_eq (f : ℕ → ℂ) (hf : f 0 = 0) : ∑' n : ℕ+, f n = ∑' n : ℕ, f n := by
  apply Function.Injective.tsum_eq PNat.coe_injective
  intro n hn
  have : n ≠ 0 := by rintro rfl; exact hn hf
  exact ⟨⟨n, Nat.pos_of_ne_zero this⟩, rfl⟩

lemma gExp_eq (k : ℕ) : gExp k = fun s => ∑' n : ℕ, acoef k n * cexp (2 * Real.pi * Complex.I * s) ^ n := by
  funext s
  rw [gExp, ← pnat_tsum_eq (fun n => acoef k n * cexp (2 * Real.pi * Complex.I * s) ^ n)
    (by simp [acoef_zero])]
  rfl

lemma iter_cexp (j n : ℕ) {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    iteratedDerivWithin j (fun s : ℂ => cexp (2 * Real.pi * Complex.I * s) ^ n) upperHalfPlaneSet z
      = (2 * Real.pi * Complex.I * n) ^ j * cexp (2 * Real.pi * Complex.I * z) ^ n := by
  rw [iteratedDerivWithin_of_isOpen isOpen_upperHalfPlaneSet hz]
  have : (fun s : ℂ => cexp (2 * Real.pi * Complex.I * s) ^ n) =
      fun s => cexp ((2 * Real.pi * Complex.I * n) * s) := by
    funext s
    rw [← Complex.exp_nat_mul]
    ring_nf
  rw [this, iteratedDeriv_cexp_const_mul]
  rw [← Complex.exp_nat_mul]
  ring_nf

lemma iter_term (k j n : ℕ) :
    iteratedDerivWithin j (fun s : ℂ => acoef k n * cexp (2 * Real.pi * Complex.I * s) ^ n)
      upperHalfPlaneSet =
    fun x => acoef k n * iteratedDerivWithin j (fun s : ℂ => cexp (2 * Real.pi * Complex.I * s) ^ n)
      upperHalfPlaneSet x := by
  funext x
  exact iteratedDerivWithin_const_mul_field _ _

lemma sluo (k j : ℕ) : SummableLocallyUniformlyOn
    (fun n => iteratedDerivWithin j
      (fun s : ℂ => acoef k n * cexp (2 * Real.pi * Complex.I * s) ^ n) upperHalfPlaneSet)
    upperHalfPlaneSet := by
  have := summableLocallyUniformlyOn_iteratedDerivWithin_smul_cexp j 1 (p := 1) (by norm_num)
    (acoef_bigO k)
  simp only [Complex.ofReal_one, div_one] at this
  simp only [iter_term]
  convert this using 1
  funext n x
  rfl

lemma part2 (k : ℕ) (z : ℍ) : iteratedDerivWithin k (gExp k) upperHalfPlaneSet (z : ℂ) =
      (2 * Real.pi * Complex.I) ^ k * thetaSeries k z := by
  have hz : (z : ℂ) ∈ upperHalfPlaneSet := z.2
  rw [gExp_eq, iteratedDerivWithin_tsum k isOpen_upperHalfPlaneSet hz]
  · simp only [iter_term, iter_cexp _ _ hz]
    rw [thetaSeries, pnat_tsum_eq (fun n => (sigmaOdd k n : ℂ) * cexp (2 * Real.pi * Complex.I * z) ^ n)
      (by simp [sigmaOdd]), ← tsum_mul_left]
    refine tsum_congr fun n => ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [acoef_zero, sigmaOdd]
    · have : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
      simp only [acoef]
      field_simp
      ring
  · intro t ht
    have := (sluo k 0).summable ht
    simpa using this
  · intro j _ _
    exact sluo k j
  · intro n j r _ hr
    rw [iter_term]
    exact (differentiableAt_iteratedDerivWithin_cexp n j isOpen_upperHalfPlaneSet hr).const_mul _

lemma exp_pi_I_nat (n : ℕ) : cexp (Real.pi * Complex.I * n) = (-1) ^ n := by
  rw [show (Real.pi : ℂ) * Complex.I * n = n * (Real.pi * Complex.I) by ring, Complex.exp_nat_mul,
    Complex.exp_pi_mul_I]

lemma term_eq (k : ℕ) (z : ℍ) (n : ℕ+) :
    ((-1 : ℂ) ^ ((n : ℕ) + 1)) / ((n : ℂ) ^ k * Complex.sin (Real.pi * (2 * (z : ℂ) + 1) * (n : ℂ)))
      = 2 * Complex.I * (cexp (2 * Real.pi * Complex.I * z) ^ (n : ℕ) /
        ((n : ℂ) ^ k * (1 - (cexp (2 * Real.pi * Complex.I * z) ^ (n : ℕ)) ^ 2))) := by
  set q := cexp (2 * Real.pi * Complex.I * z) with hq
  set Q := q ^ (n : ℕ) with hQ
  set s : ℂ := (-1) ^ (n : ℕ) with hs
  have hs2 : s ^ 2 = 1 := by rw [hs, ← pow_mul, mul_comm, pow_mul]; norm_num
  have hQ0 : Q ≠ 0 := pow_ne_zero _ (Complex.exp_ne_zero _)
  have hqn : ‖q‖ < 1 := UpperHalfPlane.norm_exp_two_pi_I_lt_one z
  have hQ2 : ‖Q ^ 2‖ < 1 := by
    rw [norm_pow, norm_pow, ← pow_mul]
    exact pow_lt_one₀ (norm_nonneg _) hqn (by have := n.2; positivity)
  have h1Q : 1 - Q ^ 2 ≠ 0 := by
    intro h
    have : Q ^ 2 = 1 := by linear_combination -h
    rw [this, norm_one] at hQ2
    exact lt_irrefl _ hQ2
  have hn0 : (n : ℂ) ^ k ≠ 0 := pow_ne_zero _ (by exact_mod_cast n.ne_zero)
  have hx : cexp (Real.pi * (2 * (z : ℂ) + 1) * (n : ℂ) * Complex.I) = s * Q := by
    rw [hs, hQ, hq, ← exp_pi_I_nat, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    ring
  have hx' : cexp (-(Real.pi * (2 * (z : ℂ) + 1) * (n : ℂ)) * Complex.I) = s * Q⁻¹ := by
    have : -(Real.pi * (2 * (z : ℂ) + 1) * (n : ℂ)) * Complex.I =
        -(Real.pi * (2 * (z : ℂ) + 1) * (n : ℂ) * Complex.I) := by ring
    rw [this, Complex.exp_neg, hx, mul_inv]
    congr 1
    have : s * s = 1 := by linear_combination hs2
    exact inv_eq_of_mul_eq_one_right this
  have hsin : Complex.sin (Real.pi * (2 * (z : ℂ) + 1) * (n : ℂ)) =
      s * (1 - Q ^ 2) * Complex.I / (2 * Q) := by
    rw [Complex.sin, hx, hx']
    field_simp
  have hpow : ((-1 : ℂ) ^ ((n : ℕ) + 1)) = -s := by rw [pow_succ, hs]; ring
  rw [hsin, hpow]
  have hs0 : s ≠ 0 := by intro h; rw [h] at hs2; norm_num at hs2
  field_simp
  rw [Complex.I_sq]

/-- the double-series summand -/
noncomputable def Fd (k : ℕ) (q : ℂ) (n d : ℕ+) : ℂ :=
  if Odd (d : ℕ) then q ^ ((n : ℕ) * d) / (n : ℂ) ^ k else 0

lemma inner_sum (k : ℕ) (z : ℍ) (n : ℕ+) :
    cexp (2 * Real.pi * Complex.I * z) ^ (n : ℕ) /
        ((n : ℂ) ^ k * (1 - (cexp (2 * Real.pi * Complex.I * z) ^ (n : ℕ)) ^ 2)) =
      ∑' d : ℕ+, Fd k (cexp (2 * Real.pi * Complex.I * z)) n d := by
  set q := cexp (2 * Real.pi * Complex.I * z) with hq
  set Q := q ^ (n : ℕ) with hQ
  have hqn : ‖q‖ < 1 := UpperHalfPlane.norm_exp_two_pi_I_lt_one z
  have hQ2 : ‖Q ^ 2‖ < 1 := by
    rw [norm_pow, norm_pow, ← pow_mul]
    exact pow_lt_one₀ (norm_nonneg _) hqn (by have := n.2; positivity)
  let φ : ℕ → ℕ+ := fun m => ⟨2 * m + 1, by omega⟩
  have hφ : Function.Injective φ := by
    intro a b h
    have := congrArg (fun x : ℕ+ => (x : ℕ)) h
    simp only [φ, PNat.mk_coe] at this
    omega
  rw [← hφ.tsum_eq]
  · have : ∀ m : ℕ, Fd k q n (φ m) = Q / (n : ℂ) ^ k * (Q ^ 2) ^ m := by
      intro m
      have hodd : Odd (2 * m + 1) := ⟨m, rfl⟩
      simp only [Fd, φ, PNat.mk_coe, hodd, if_true]
      rw [hQ, ← pow_mul, ← pow_mul, div_mul_eq_mul_div, ← pow_add]
      congr 2
      ring
    simp only [this]
    rw [tsum_mul_left, tsum_geometric_of_norm_lt_one hQ2]
    field_simp
  · intro d hd
    by_cases h : Odd (d : ℕ)
    · obtain ⟨m, hm⟩ := h
      exact ⟨m, PNat.coe_injective (by simp [φ, hm])⟩
    · exact absurd (by simp [Fd, h]) hd

lemma summable_Fd (k : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun c : ℕ+ × ℕ+ => Fd k q c.1 c.2 := by
  have hs := summable_prod_mul_pow (𝕜 := ℝ) 0 (r := ‖q‖) (by rwa [norm_norm])
  apply Summable.of_norm_bounded hs
  intro c
  simp only [pow_zero, one_mul, Fd]
  split_ifs
  · rw [norm_div, norm_pow, norm_pow]
    have h1 : (1 : ℝ) ≤ ‖((c.1 : ℕ) : ℂ)‖ ^ k := by
      apply one_le_pow₀
      rw [Complex.norm_natCast]
      exact_mod_cast c.1.2
    exact div_le_self (by positivity) h1
  · simp

lemma finite_sum (k : ℕ) (q : ℂ) (N : ℕ+) :
    ∑' y : (N : ℕ).divisorsAntidiagonal,
        Fd k q (sigmaAntidiagonalEquivProd ⟨N, y⟩).1 (sigmaAntidiagonalEquivProd ⟨N, y⟩).2 =
      (sigmaOdd k N : ℂ) / (N : ℂ) ^ k * q ^ (N : ℕ) := by
  rw [tsum_fintype]
  have : ∀ y : (N : ℕ).divisorsAntidiagonal,
      Fd k q (sigmaAntidiagonalEquivProd ⟨N, y⟩).1 (sigmaAntidiagonalEquivProd ⟨N, y⟩).2 =
      (fun a b : ℕ => if Odd b then q ^ (a * b) / (a : ℂ) ^ k else 0) y.1.1 y.1.2 := by
    intro y
    simp only [Fd, sigmaAntidiagonalEquivProd, divisorsAntidiagonalFactors, Equiv.coe_fn_mk,
      PNat.mk_coe]
    by_cases h : Odd (y : ℕ × ℕ).2 <;> simp [h]
  simp only [this]
  rw [Finset.sum_coe_sort (N : ℕ).divisorsAntidiagonal
    (fun y : ℕ × ℕ => (fun a b : ℕ => if Odd b then q ^ (a * b) / (a : ℂ) ^ k else 0) y.1 y.2)]
  rw [Nat.sum_divisorsAntidiagonal' (fun a b : ℕ => if Odd b then q ^ (a * b) / (a : ℂ) ^ k else 0), sigmaOdd, Nat.cast_sum, Finset.sum_div, Finset.sum_mul,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdN : d ∣ (N : ℕ) := Nat.dvd_of_mem_divisors hd
  have hd0 : d ≠ 0 := by rintro rfl; simp at hd
  split_ifs with h
  · rw [Nat.div_mul_cancel hdN, Nat.cast_div hdN (by exact_mod_cast hd0)]
    have hN0 : ((N : ℕ) : ℂ) ≠ 0 := by exact_mod_cast N.ne_zero
    have hd0' : (d : ℂ) ≠ 0 := by exact_mod_cast hd0
    push_cast
    rw [div_pow]
    field_simp
  · simp

lemma part1 (k : ℕ) (z : ℍ) : fk k (shift z) / (2 * Complex.I) =
      ∑' n : ℕ+, ((sigmaOdd k (n : ℕ) : ℂ) / (n : ℂ) ^ k) *
        cexp (2 * Real.pi * Complex.I * (z : ℂ)) ^ (n : ℕ) := by
  have hqn := UpperHalfPlane.norm_exp_two_pi_I_lt_one z
  set q := cexp (2 * Real.pi * Complex.I * z) with hq
  have hshift : ((shift z : ℍ) : ℂ) = 2 * (z : ℂ) + 1 := rfl
  rw [fk, ← tsum_div_const]
  simp only [hshift, term_eq]
  have : ∀ n : ℕ+, 2 * Complex.I * (q ^ (n : ℕ) / ((n : ℂ) ^ k * (1 - (q ^ (n : ℕ)) ^ 2))) /
      (2 * Complex.I) = ∑' d : ℕ+, Fd k q n d := by
    intro n
    rw [mul_div_cancel_left₀ _ (by simp [Complex.I_ne_zero])]
    exact inner_sum k z n
  simp only [← hq, this]
  rw [← (summable_Fd k hqn).tsum_prod, ← sigmaAntidiagonalEquivProd.tsum_eq]
  have hsum := (summable_Fd k hqn).comp_injective sigmaAntidiagonalEquivProd.injective
  exact (Summable.tsum_sigma hsum).trans (tsum_congr fun N => finite_sum k q N)

end OMA.S_mo_379999

open OMA.S_mo_379999 in
theorem OMA.solution : type_of% @OMA.S_mo_379999.main := by
  intro k hk
  obtain ⟨H, hH⟩ := part3 k hk
  exact ⟨H, fun z => part1 k z, fun z => part2 k z, hH⟩
