import OMAStatements.S_mo_435595
import Mathlib

namespace OMA.Aux435595

noncomputable section

open scoped ENNReal
open Filter Topology

abbrev L2 (Y : Type) := lp (fun _ : Y => ℂ) 2

structure Act (G Y : Type) [Group G] where
  a : G → Y → Y
  one : ∀ y, a 1 y = y
  mul : ∀ g h y, a (g * h) y = a g (a h y)

section PartA

theorem two_toReal_pos : 0 < (2 : ℝ≥0∞).toReal := by norm_num

def permFun {Y : Type} (σ : Y ≃ Y) (f : L2 Y) : L2 Y :=
  ⟨fun y => f (σ.symm y), by
    refine (memℓp_gen_iff two_toReal_pos).2 ?_
    have := (memℓp_gen_iff two_toReal_pos).1 (lp.memℓp f)
    exact (Equiv.summable_iff σ.symm (f := fun y => ‖f y‖ ^ (2 : ℝ≥0∞).toReal)).2 this⟩

theorem permFun_apply {Y : Type} (σ : Y ≃ Y) (f : L2 Y) (y : Y) :
    permFun σ f y = f (σ.symm y) := rfl

theorem permFun_norm {Y : Type} (σ : Y ≃ Y) (f : L2 Y) : ‖permFun σ f‖ = ‖f‖ := by
  rw [lp.norm_eq_tsum_rpow two_toReal_pos, lp.norm_eq_tsum_rpow two_toReal_pos]
  congr 1
  exact Equiv.tsum_eq σ.symm (fun y => ‖f y‖ ^ (2 : ℝ≥0∞).toReal)

def permLIE {Y : Type} (σ : Y ≃ Y) : L2 Y ≃ₗᵢ[ℂ] L2 Y where
  toFun := permFun σ
  invFun := permFun σ.symm
  map_add' f g := lp.ext (funext fun y => by simp [permFun_apply])
  map_smul' c f := lp.ext (funext fun y => by simp [permFun_apply])
  left_inv f := lp.ext (funext fun y => by simp [permFun_apply])
  right_inv f := lp.ext (funext fun y => by simp [permFun_apply])
  norm_map' := permFun_norm σ

theorem permLIE_apply {Y : Type} (σ : Y ≃ Y) (f : L2 Y) (y : Y) :
    permLIE σ f y = f (σ.symm y) := rfl

open Classical in
theorem permLIE_single {Y : Type} (σ : Y ≃ Y) (y : Y) (c : ℂ) :
    permLIE σ (lp.single 2 y c) = lp.single 2 (σ y) c := by
  refine lp.ext (funext fun x => ?_)
  rw [permLIE_apply, lp.single_apply, lp.single_apply]
  simp only [Pi.single_apply, Equiv.symm_apply_eq]

variable {G Y : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

def Act.perm (A : Act G Y) (g : G) : Y ≃ Y where
  toFun := A.a g
  invFun := A.a g⁻¹
  left_inv y := by rw [← A.mul, inv_mul_cancel, A.one]
  right_inv y := by rw [← A.mul, mul_inv_cancel, A.one]

open Classical in
theorem Act.cont_single (A : Act G Y) (hloc : ∀ y, ∀ᶠ u in 𝓝 (1 : G), A.a u y = y)
    (y : Y) (c : ℂ) : Continuous fun g : G => (lp.single 2 (A.a g y) c : L2 Y) := by
  refine continuous_iff_continuousAt.2 fun g₀ => ?_
  refine (continuousAt_const (y := (lp.single 2 (A.a g₀ y) c : L2 Y))).congr ?_
  rw [← map_mul_left_nhds_one g₀]
  rw [Filter.EventuallyEq, Filter.eventually_map]
  exact (hloc y).mono fun u hu => by simp only [A.mul, hu]

open Classical in
def Act.rep (A : Act G Y) (hloc : ∀ y, ∀ᶠ u in 𝓝 (1 : G), A.a u y = y) :
    OMA.S_mo_435595.UnitaryRep G (L2 Y) where
  toFun g := permLIE (A.perm g)
  map_one' v := lp.ext (funext fun y => by
    simp only [permLIE_apply]
    show v (A.a 1⁻¹ y) = v y
    rw [inv_one, A.one])
  map_mul' g₁ g₂ v := lp.ext (funext fun y => by
    simp only [permLIE_apply]
    show v (A.a (g₁ * g₂)⁻¹ y) = v (A.a g₂⁻¹ (A.a g₁⁻¹ y))
    rw [mul_inv_rev, A.mul])
  continuous_apply v := by
    refine continuous_of_uniform_approx_of_continuous fun u hu => ?_
    obtain ⟨ε, hε, hεu⟩ := Metric.mem_uniformity_dist.1 hu
    have hs := lp.hasSum_single (E := fun _ : Y => ℂ) (p := 2) ENNReal.ofNat_ne_top v
    obtain ⟨s, hs⟩ := Metric.tendsto_atTop.1 hs ε hε
    have hs' := hs s le_rfl
    refine ⟨fun g => permLIE (A.perm g) (∑ y ∈ s, lp.single 2 y (v y)), ?_, fun g => hεu ?_⟩
    · simp only [map_sum, permLIE_single]
      exact continuous_finsetSum _ fun y _ => A.cont_single hloc y (v y)
    · rw [LinearIsometryEquiv.dist_map, dist_comm]
      exact hs'

theorem Act.rep_apply (A : Act G Y) (hloc : ∀ y, ∀ᶠ u in 𝓝 (1 : G), A.a u y = y)
    (g : G) (f : L2 Y) (y : Y) : (A.rep hloc).toFun g f y = f (A.a g⁻¹ y) := rfl
end PartA

section PartC

/-- indicator of a finset, real valued -/
def ind {Y : Type} (S : Finset Y) (y : Y) : ℝ := by
  classical exact if y ∈ S then 1 else 0

theorem ind_hasSum {Y : Type} (S : Finset Y) : HasSum (ind S) (S.card : ℝ) := by
  classical
  have h : HasSum (ind S) (∑ b ∈ S, ind S b) := hasSum_sum_of_ne_finset_zero (by
    intro b hb; simp [ind, hb])
  have : ∑ b ∈ S, ind S b = (S.card : ℝ) := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    exact Finset.sum_congr rfl (fun b hb => by simp [ind, hb])
  rwa [this] at h

theorem ind_cases {Y : Type} (S : Finset Y) (y : Y) : ind S y = 0 ∨ ind S y = 1 := by
  classical
  unfold ind; split_ifs <;> simp

theorem ind_mem {Y : Type} (S : Finset Y) (y : Y) (h : y ∈ S) : ind S y = 1 := by
  classical simp [ind, h]

theorem ind_nonneg {Y : Type} (S : Finset Y) (y : Y) : 0 ≤ ind S y := by
  rcases ind_cases S y with h | h <;> rw [h] <;> norm_num

theorem hasSum_normsq {Y : Type} (f : L2 Y) : HasSum (fun y => ‖f y‖ ^ 2) (‖f‖ ^ 2) := by
  have h := lp.hasSum_norm (p := 2) (by norm_num) f
  simpa [Real.rpow_two] using h

def indVec {Y : Type} (S : Finset Y) (a : ℝ) : L2 Y :=
  ⟨fun y => ((a * ind S y : ℝ) : ℂ), by
    classical
    refine memℓp_gen ?_
    refine summable_of_ne_finset_zero (s := S) ?_
    intro b hb; simp [ind, hb]⟩

theorem indVec_apply {Y : Type} (S : Finset Y) (a : ℝ) (y : Y) :
    indVec S a y = ((a * ind S y : ℝ) : ℂ) := rfl

theorem indVec_normsq {Y : Type} (S : Finset Y) (a : ℝ) :
    ‖indVec S a‖ ^ 2 = a ^ 2 * S.card := by
  have h1 := hasSum_normsq (indVec S a)
  have h2 : HasSum (fun y => ‖indVec S a y‖ ^ 2) (a ^ 2 * S.card) := by
    have := (ind_hasSum S).mul_left (a ^ 2)
    have key : (fun y => ‖indVec S a y‖ ^ 2) = fun y => a ^ 2 * ind S y := by
      funext y
      rw [indVec_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow]
      rcases ind_cases S y with h | h <;> rw [h] <;> norm_num
    rw [key]; exact this
  exact h1.unique h2

theorem almost_inv {Q : Type} [Finite Q] [Nonempty Q] (M : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ v : L2 (Q × ℤ), ‖v‖ = 1 ∧ ∀ σ : Q × ℤ → Q × ℤ, Function.Bijective σ →
      (∀ y, |(σ y).2 - y.2| ≤ (M : ℤ)) → ∀ w : L2 (Q × ℤ), (∀ y, w y = v (σ y)) →
        ‖w - v‖ < ε := by
  classical
  haveI := Fintype.ofFinite Q
  obtain ⟨N, hN⟩ := exists_nat_gt (4 * M / ε ^ 2)
  set n : ℕ := M + N with hn
  set A : Finset (Q × ℤ) := Finset.univ ×ˢ Finset.Icc (-(n : ℤ)) n with hA
  set B : Finset (Q × ℤ) := Finset.univ ×ˢ Finset.Icc (-(N : ℤ)) N with hB
  set m : ℕ := Fintype.card Q with hm
  have hm0 : 0 < m := Fintype.card_pos
  have hAc : (A.card : ℝ) = m * (2 * n + 1) := by
    rw [hA, Finset.card_product, Int.card_Icc, Finset.card_univ]
    push_cast
    have : ((n : ℤ) + 1 - -(n : ℤ)).toNat = 2 * n + 1 := by omega
    rw [this]; push_cast; ring
  have hBc : (B.card : ℝ) = m * (2 * N + 1) := by
    rw [hB, Finset.card_product, Int.card_Icc, Finset.card_univ]
    have : ((N : ℤ) + 1 - -(N : ℤ)).toNat = 2 * N + 1 := by omega
    rw [this]; push_cast; ring
  have hD : (0 : ℝ) < m * (2 * n + 1) := by positivity
  set a : ℝ := 1 / Real.sqrt (m * (2 * n + 1)) with ha
  have ha2 : a ^ 2 = 1 / (m * (2 * n + 1)) := by
    rw [ha, div_pow, Real.sq_sqrt hD.le]; norm_num
  refine ⟨indVec A a, ?_, ?_⟩
  · have h := indVec_normsq A a
    rw [hAc, ha2, div_mul_cancel₀ _ hD.ne'] at h
    have := norm_nonneg (indVec A a)
    nlinarith
  intro σ hσ hσM w hw
  set e : Q × ℤ ≃ Q × ℤ := Equiv.ofBijective σ hσ
  have hBA : ∀ y, y ∈ B → σ y ∈ A := by
    intro y hy
    have h1 := hσM y
    rw [abs_le] at h1
    simp only [hB, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_Icc] at hy
    simp only [hA, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_Icc]
    constructor <;> push_cast [hn] <;> omega
  have hBA' : ∀ y, y ∈ B → y ∈ A := by
    intro y hy
    simp only [hB, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_Icc] at hy
    simp only [hA, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_Icc]
    constructor <;> push_cast [hn] <;> omega
  -- pointwise bound
  have hpt : ∀ y, ‖(w - indVec A a) y‖ ^ 2 ≤
      a ^ 2 * ind A (σ y) + a ^ 2 * ind A y - 2 * a ^ 2 * ind B y := by
    intro y
    rw [lp.coeFn_sub, Pi.sub_apply, hw, indVec_apply, indVec_apply, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have ha0 : 0 ≤ a ^ 2 := sq_nonneg a
    by_cases hy : y ∈ B
    · rw [ind_mem B y hy, ind_mem A y (hBA' y hy), ind_mem A (σ y) (hBA y hy)]
      nlinarith
    · have : ind B y = 0 := by simp [ind, hy]
      rw [this]
      rcases ind_cases A y with h | h <;> rcases ind_cases A (σ y) with h' | h' <;>
        rw [h, h'] <;> nlinarith
  have hs1 : HasSum (fun y => a ^ 2 * ind A (σ y)) (a ^ 2 * A.card) := by
    have := (e.hasSum_iff (f := ind A)).mpr (ind_hasSum A)
    exact this.mul_left (a ^ 2)
  have hs := ((hs1.add ((ind_hasSum A).mul_left (a ^ 2))).sub
    ((ind_hasSum B).mul_left (2 * a ^ 2)))
  have hle := hasSum_le hpt (hasSum_normsq _) hs
  have hsq : ‖w - indVec A a‖ ^ 2 < ε ^ 2 := by
    refine lt_of_le_of_lt hle ?_
    rw [hAc, hBc, ha2]
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm0
    have hNN : 4 * (M : ℝ) < N * ε ^ 2 := by
      rw [div_lt_iff₀ (by positivity)] at hN; linarith
    rw [show (n : ℝ) = M + N by simp [hn]] at *
    rw [show 1 / ((m : ℝ) * (2 * (M + N) + 1)) * (m * (2 * (M + N) + 1)) +
        1 / ((m : ℝ) * (2 * (M + N) + 1)) * (m * (2 * (M + N) + 1)) -
        2 * (1 / ((m : ℝ) * (2 * (M + N) + 1))) * (m * (2 * N + 1)) =
      4 * M / (2 * (M + N) + 1) by field_simp; ring]
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [sq_nonneg ε]
  exact lt_of_pow_lt_pow_left₀ 2 hε.le hsq

end PartC

section PartD
theorem no_inv {Q : Type} (f : L2 (Q × ℤ)) (h : ∀ q z, f (q, z + 1) = f (q, z)) : f = 0 := by
  have hc : ∀ q z, f (q, z) = f (q, 0) := by
    intro q z
    induction z using Int.induction_on with
    | zero => rfl
    | succ i ih => rw [h, ih]
    | pred i ih => rw [← ih, ← h, sub_add_cancel]
  have hs : Summable fun y : Q × ℤ => ‖f y‖ ^ (2 : ℝ≥0∞).toReal :=
    (memℓp_gen_iff (by norm_num)).1 (lp.memℓp f)
  ext ⟨q, z⟩
  have hq : Summable fun z : ℤ => ‖f (q, z)‖ ^ (2 : ℝ≥0∞).toReal :=
    hs.comp_injective (i := fun z : ℤ => (q, z)) (fun a b hab => (Prod.mk.inj hab).2)
  have ht := hq.tendsto_cofinite_zero
  simp only [hc q] at ht
  have h0 : ‖f (q, 0)‖ ^ (2 : ℝ≥0∞).toReal = 0 := tendsto_nhds_unique tendsto_const_nhds ht
  rw [hc q z]
  simpa using h0
end PartD

section PartE
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (H : Subgroup G)

noncomputable def phi' (φ : H → ℤ) (g : G) : ℤ := by
  classical exact if h : g ∈ H then φ ⟨g, h⟩ else 0

noncomputable def sec (q : G ⧸ H) : G := Quotient.out q

noncomputable def coc (φ : H → ℤ) (k : G) (q : G ⧸ H) : ℤ :=
  phi' H φ ((sec H (k • q))⁻¹ * k * sec H q)

theorem phi'_mem (φ : H → ℤ) {g : G} (hg : g ∈ H) : phi' H φ g = φ ⟨g, hg⟩ := by
  unfold phi'; rw [dif_pos hg]

theorem phi'_mul (φ : H → ℤ) (hφ : ∀ a b : H, φ (a * b) = φ a + φ b) {a b : G}
    (ha : a ∈ H) (hb : b ∈ H) : phi' H φ (a * b) = phi' H φ a + phi' H φ b := by
  rw [phi'_mem H φ (H.mul_mem ha hb), phi'_mem H φ ha, phi'_mem H φ hb]
  exact hφ ⟨a, ha⟩ ⟨b, hb⟩

theorem phi'_one (φ : H → ℤ) (hφ : ∀ a b : H, φ (a * b) = φ a + φ b) : phi' H φ 1 = 0 := by
  have := phi'_mul H φ hφ H.one_mem H.one_mem
  rw [mul_one] at this
  omega

theorem sec_coe (q : G ⧸ H) : ((sec H q : G) : G ⧸ H) = q := QuotientGroup.out_eq' q

theorem smul_coe (k g : G) : k • ((g : G) : G ⧸ H) = ((k * g : G) : G ⧸ H) := by
  rw [MulAction.Quotient.smul_mk, smul_eq_mul]

theorem coc_mem (k : G) (q : G ⧸ H) : (sec H (k • q))⁻¹ * k * sec H q ∈ H := by
  rw [mul_assoc]
  apply QuotientGroup.eq.mp
  rw [sec_coe, ← smul_coe, sec_coe]

theorem smul_eq_self (k : G) (q : G ⧸ H) (h : (sec H q)⁻¹ * k * sec H q ∈ H) : k • q = q :=
  calc k • q = k • ((sec H q : G) : G ⧸ H) := by rw [sec_coe]
    _ = ((k * sec H q : G) : G ⧸ H) := smul_coe H _ _
    _ = ((sec H q : G) : G ⧸ H) := (QuotientGroup.eq.mpr (by rw [← mul_assoc]; exact h)).symm
    _ = q := sec_coe H q

theorem coc_mul (φ : H → ℤ) (hφ : ∀ a b : H, φ (a * b) = φ a + φ b) (k₁ k₂ : G) (q : G ⧸ H) :
    coc H φ (k₁ * k₂) q = coc H φ k₁ (k₂ • q) + coc H φ k₂ q := by
  unfold coc
  rw [← phi'_mul H φ hφ (coc_mem H k₁ (k₂ • q)) (coc_mem H k₂ q), mul_smul]
  congr 1
  group

noncomputable def act (φ : H → ℤ) (hφ : ∀ a b : H, φ (a * b) = φ a + φ b) : Act G ((G ⧸ H) × ℤ) where
  a k y := (k • y.1, y.2 + coc H φ k y.1)
  one := by
    rintro ⟨q, z⟩
    simp only [one_smul, coc, mul_one, inv_mul_cancel, phi'_one H φ hφ, add_zero]
  mul := by
    rintro g h ⟨q, z⟩
    simp only [mul_smul, coc_mul H φ hφ, Prod.mk.injEq, true_and]
    ring

theorem act_loc [H.FiniteIndex] (hH : IsClosed (H : Set G)) (φ : H → ℤ)
    (hφ : ∀ a b : H, φ (a * b) = φ a + φ b) (hc : Continuous φ) :
    ∀ y, ∀ᶠ u in 𝓝 (1 : G), (act H φ hφ).a u y = y := by
  rintro ⟨q, z⟩
  have hHo : IsOpen (H : Set G) := H.isOpen_of_isClosed_of_finiteIndex hH
  set N : Set G := Subtype.val '' (φ ⁻¹' {0}) with hN
  have hNo : IsOpen N := hHo.isOpenMap_subtype_val _ ((isOpen_discrete _).preimage hc)
  set U : Set G := (fun u => (sec H q)⁻¹ * u * sec H q) ⁻¹' N with hU
  have hUo : IsOpen U := hNo.preimage (by fun_prop)
  have h1 : (1 : G) ∈ U := by
    simp only [hU, hN, Set.mem_preimage, mul_one, inv_mul_cancel, Set.mem_image]
    refine ⟨1, ?_, rfl⟩
    have := hφ 1 1
    rw [mul_one] at this
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    omega
  filter_upwards [hUo.mem_nhds h1] with u hu
  obtain ⟨⟨w, hwH⟩, hw0, hwe⟩ := hu
  simp only at hwe
  have hq : u • q = q := smul_eq_self H u q (hwe ▸ hwH)
  show (u • q, z + coc H φ u q) = (q, z)
  rw [hq]
  unfold coc
  rw [hq, ← hwe, phi'_mem H φ hwH]
  simp only [Set.mem_preimage, Set.mem_singleton_iff] at hw0
  rw [hw0, add_zero]

theorem act_shift (φ : H → ℤ) (hφ : ∀ a b : H, φ (a * b) = φ a + φ b)
    (hs : Function.Surjective φ) : ∀ q, ∃ k : G, ∀ z, (act H φ hφ).a k (q, z) = (q, z + 1) := by
  intro q
  obtain ⟨h, hh⟩ := hs 1
  refine ⟨sec H q * h * (sec H q)⁻¹, fun z => ?_⟩
  have hq : (sec H q * h * (sec H q)⁻¹) • q = q := by
    apply smul_eq_self
    have : (sec H q)⁻¹ * (sec H q * h * (sec H q)⁻¹) * sec H q = h := by group
    rw [this]; exact h.2
  show ((sec H q * h * (sec H q)⁻¹) • q, z + coc H φ _ q) = (q, z + 1)
  rw [hq]
  unfold coc
  rw [hq]
  have : (sec H q)⁻¹ * (sec H q * h * (sec H q)⁻¹) * sec H q = h := by group
  rw [this, phi'_mem H φ h.2, hh]

theorem act_bdd [H.FiniteIndex] (hH : IsClosed (H : Set G)) (φ : H → ℤ)
    (hφ : ∀ a b : H, φ (a * b) = φ a + φ b) (hc : Continuous φ) (K : Set G) (hK : IsCompact K) :
    ∃ M : ℕ, ∀ k ∈ K, ∀ y, |((act H φ hφ).a k⁻¹ y).2 - y.2| ≤ (M : ℤ) := by
  have hloc := act_loc H hH φ hφ hc
  have hcont : ∀ q, Continuous (fun g : G => coc H φ g q) := by
    intro q
    rw [continuous_iff_continuousAt]
    intro g₀
    have ht : Tendsto (fun g : G => g₀⁻¹ * g) (𝓝 g₀) (𝓝 1) := by
      have : Tendsto (fun g : G => g₀⁻¹ * g) (𝓝 g₀) (𝓝 (g₀⁻¹ * g₀)) :=
        (continuous_const.mul continuous_id).tendsto g₀
      rwa [inv_mul_cancel] at this
    refine (continuousAt_const : ContinuousAt (fun _ : G => coc H φ g₀ q) g₀).congr ?_
    filter_upwards [ht.eventually (hloc (q, 0))] with g hg
    have hg' : (g₀⁻¹ * g) • q = q ∧ 0 + coc H φ (g₀⁻¹ * g) q = 0 := Prod.mk.inj hg
    have : g = g₀ * (g₀⁻¹ * g) := by group
    show coc H φ g₀ q = coc H φ g q
    have h2 : coc H φ (g₀⁻¹ * g) q = 0 := by have := hg'.2; omega
    rw [this, coc_mul H φ hφ, hg'.1, h2, add_zero]
  have : Finite (G ⧸ H) := Subgroup.finite_quotient_of_finiteIndex
  have : Fintype (G ⧸ H) := Fintype.ofFinite _
  have hb : ∀ q, ∃ B : ℤ, ∀ k ∈ K, |coc H φ k⁻¹ q| ≤ B := by
    intro q
    have hc' : Continuous (fun g : G => |coc H φ g⁻¹ q|) :=
      continuous_abs.comp ((hcont q).comp continuous_inv)
    obtain ⟨B, hB⟩ := (hK.image hc').bddAbove
    exact ⟨B, fun k hk => hB ⟨k, hk, rfl⟩⟩
  choose B hB using hb
  refine ⟨∑ q, (B q).toNat, ?_⟩
  rintro k hk ⟨q, z⟩
  show |(z + coc H φ k⁻¹ q) - z| ≤ _
  rw [add_sub_cancel_left, Nat.cast_sum]
  calc |coc H φ k⁻¹ q| ≤ B q := hB q k hk
    _ ≤ ((B q).toNat : ℤ) := Int.self_le_toNat _
    _ ≤ ∑ q', (((B q').toNat : ℕ) : ℤ) :=
      Finset.single_le_sum (f := fun q' => (((B q').toNat : ℕ) : ℤ)) (fun _ _ => by positivity)
        (Finset.mem_univ q)
end PartE

end

end OMA.Aux435595

open OMA.Aux435595 in
theorem OMA.solution : type_of% @OMA.S_mo_435595.main := by
  intro G _ _ _ _ hT ⟨H, hfi, hH, φ, hφ, hc, hs⟩
  have hloc := act_loc H hH φ hφ hc
  obtain ⟨v, hv0, hv⟩ := hT (L2 ((G ⧸ H) × ℤ)) ((act H φ hφ).rep hloc) (by
    intro K hK ε hε
    obtain ⟨M, hM⟩ := act_bdd H hH φ hφ hc K hK
    have : Finite (G ⧸ H) := Subgroup.finite_quotient_of_finiteIndex
    obtain ⟨v, hv1, hv⟩ := almost_inv (Q := G ⧸ H) M ε hε
    refine ⟨v, hv1, fun g hg => hv ((act H φ hφ).a g⁻¹) ?_ (hM g hg) _ (fun y => Act.rep_apply (act H φ hφ) hloc g v y)⟩
    refine ⟨fun x y hxy => ?_, fun y => ⟨(act H φ hφ).a g y, ?_⟩⟩
    · have := congrArg ((act H φ hφ).a g) hxy
      rwa [← (act H φ hφ).mul, ← (act H φ hφ).mul, mul_inv_cancel, (act H φ hφ).one, (act H φ hφ).one] at this
    · rw [← (act H φ hφ).mul, inv_mul_cancel, (act H φ hφ).one])
  apply hv0
  apply no_inv
  intro q z
  obtain ⟨k, hk⟩ := act_shift H φ hφ hs q
  have := congrArg (fun f : L2 ((G ⧸ H) × ℤ) => f (q, z)) (hv k⁻¹)
  simp only [Act.rep_apply, inv_inv] at this
  rw [hk] at this
  exact this
