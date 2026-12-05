import OMAStatements.S_mo_273710
import Mathlib

open scoped ENNReal
open Filter Topology

namespace OMA.D273710

/-- membership in l^p is preserved by an injective reindexing -/
theorem mem_comp {p : ℝ≥0∞} {f : ℕ → ℂ} (e : ℕ → ℕ) (he : Function.Injective e)
    (hf : Memℓp f p) : Memℓp (fun m => f (e m)) p := by
  rcases p.trichotomy with rfl | rfl | hp
  · rw [memℓp_zero_iff] at hf ⊢
    exact hf.preimage he.injOn
  · rw [memℓp_infty_iff] at hf ⊢
    exact hf.mono (Set.range_comp_subset_range e fun i => ‖f i‖)
  · rw [memℓp_gen_iff hp] at hf ⊢
    exact hf.comp_injective he

/-- membership in l^p is preserved by composing with halving -/
theorem mem_half {p : ℝ≥0∞} (hp0 : p ≠ 0) {f : ℕ → ℂ} (hf : Memℓp f p) :
    Memℓp (fun m => f (m / 2)) p := by
  rcases p.trichotomy with rfl | rfl | hp
  · exact absurd rfl hp0
  · rw [memℓp_infty_iff] at hf ⊢
    exact hf.mono (Set.range_comp_subset_range (fun m => m / 2) fun i => ‖f i‖)
  · rw [memℓp_gen_iff hp] at hf ⊢
    have hodd : ∀ k : ℕ, (2 * k + 1) / 2 = k := fun k => by omega
    apply Summable.even_add_odd
    · simpa using hf
    · simpa [hodd] using hf

theorem inj0 : Function.Injective (fun m : ℕ => 2 * m) := fun a b h => by
  simpa using h

theorem inj1 : Function.Injective (fun m : ℕ => 2 * m + 1) := fun a b h => by
  simpa using h

theorem mem_A {p : ℝ≥0∞} (hp0 : p ≠ 0) {f : ℕ → ℂ} (hf : Memℓp f p) :
    Memℓp (fun m => f (2 * m) + f (2 * m + 1) + f (m / 2)) p :=
  ((mem_comp _ inj0 hf).add (mem_comp _ inj1 hf)).add (mem_half hp0 hf)

/-- the adjacency operator of the binary tree on l^p, as a linear map -/
noncomputable def Alin (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    lp (fun _ : ℕ => ℂ) p →ₗ[ℂ] lp (fun _ : ℕ => ℂ) p where
  toFun f := ⟨fun m => f (2 * m) + f (2 * m + 1) + f (m / 2),
    mem_A (zero_lt_one.trans_le Fact.out).ne' (lp.memℓp f)⟩
  map_add' f g := by
    apply lp.ext; funext m
    show (f + g : lp (fun _ : ℕ => ℂ) p) (2 * m) + (f + g : lp (fun _ : ℕ => ℂ) p) (2 * m + 1)
        + (f + g : lp (fun _ : ℕ => ℂ) p) (m / 2)
      = (f (2 * m) + f (2 * m + 1) + f (m / 2)) + (g (2 * m) + g (2 * m + 1) + g (m / 2))
    simp only [lp.coeFn_add, Pi.add_apply]; ring
  map_smul' c f := by
    apply lp.ext; funext m
    show (c • f : lp (fun _ : ℕ => ℂ) p) (2 * m) + (c • f : lp (fun _ : ℕ => ℂ) p) (2 * m + 1)
        + (c • f : lp (fun _ : ℕ => ℂ) p) (m / 2)
      = c * (f (2 * m) + f (2 * m + 1) + f (m / 2))
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]; ring

theorem Alin_cont (p : ℝ≥0∞) [Fact (1 ≤ p)] : Continuous (Alin p) := by
  apply LinearMap.continuous_of_seq_closed_graph
  intro u x y hu hv
  have hc : ∀ k : ℕ, Continuous (fun f : lp (fun _ : ℕ => ℂ) p => f k) := fun k =>
    (lp.lipschitzWith_one_eval p k).continuous
  apply lp.ext; funext m
  have h1 : Tendsto (fun n => (Alin p (u n)) m) atTop (𝓝 (y m)) := ((hc m).tendsto y).comp hv
  have h2 : Tendsto (fun n => (Alin p (u n)) m) atTop (𝓝 ((Alin p x) m)) := by
    have e := fun k => ((hc k).tendsto x).comp hu
    exact ((e (2 * m)).add (e (2 * m + 1))).add (e (m / 2))
  exact tendsto_nhds_unique h1 h2

noncomputable def Aop (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    lp (fun _ : ℕ => ℂ) p →L[ℂ] lp (fun _ : ℕ => ℂ) p :=
  ⟨Alin p, Alin_cont p⟩

theorem Aop_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : lp (fun _ : ℕ => ℂ) p) (m : ℕ) :
    Aop p f m = f (2 * m) + f (2 * m + 1) + f (m / 2) := rfl

theorem summable_mul_of {p q : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞) (hpq : p⁻¹ + q⁻¹ = 1)
    {u v : ℕ → ℂ} (hu : Memℓp u p) (hv : Memℓp v q) : Summable (fun n => u n * v n) := by
  apply Summable.of_norm
  simp only [norm_mul]
  rcases eq_or_ne q ∞ with rfl | hq
  · have hp1 : p = 1 := by simpa using hpq
    subst hp1
    obtain ⟨C, hC⟩ := memℓp_infty_iff.1 hv
    have hs : Summable (fun n => ‖u n‖) := by
      simpa using (memℓp_gen_iff (by simp)).1 hu
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) (hs.mul_right C)
    exact mul_le_mul_of_nonneg_left (hC ⟨n, rfl⟩) (norm_nonneg _)
  · haveI : ENNReal.HolderConjugate p q := ENNReal.holderConjugate_iff.2 hpq
    exact lp.summable_mul (ENNReal.HolderConjugate.toReal_of_ne_top hp' hq) ⟨u, hu⟩ ⟨v, hv⟩

theorem A_symm {p q : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞) (hpq : p⁻¹ + q⁻¹ = 1)
    {f g : ℕ → ℂ} (hf : Memℓp f p) (hg : Memℓp g q) :
    ∑' n, (f (2 * n) + f (2 * n + 1) + f (n / 2)) * g n
      = ∑' n, f n * (g (2 * n) + g (2 * n + 1) + g (n / 2)) := by
  obtain ⟨a, ha⟩ : Summable (fun n => f (2 * n) * g n) :=
    summable_mul_of hp hp' hpq (mem_comp _ inj0 hf) hg
  obtain ⟨b, hb⟩ : Summable (fun n => f (2 * n + 1) * g n) :=
    summable_mul_of hp hp' hpq (mem_comp _ inj1 hf) hg
  obtain ⟨c, hc⟩ : Summable (fun n => f n * g (2 * n)) :=
    summable_mul_of hp hp' hpq hf (mem_comp _ inj0 hg)
  obtain ⟨d, hd⟩ : Summable (fun n => f n * g (2 * n + 1)) :=
    summable_mul_of hp hp' hpq hf (mem_comp _ inj1 hg)
  have hodd : ∀ k : ℕ, (2 * k + 1) / 2 = k := fun k => by omega
  have h1 : HasSum (fun n => f (n / 2) * g n) (c + d) :=
    HasSum.even_add_odd (by simpa using hc) (by simpa [hodd] using hd)
  have h2 : HasSum (fun n => f n * g (n / 2)) (a + b) :=
    HasSum.even_add_odd (by simpa using ha) (by simpa [hodd] using hb)
  have hL : HasSum (fun n => (f (2 * n) + f (2 * n + 1) + f (n / 2)) * g n) (a + b + (c + d)) := by
    simpa only [add_mul] using (ha.add hb).add h1
  have hR : HasSum (fun n => f n * (g (2 * n) + g (2 * n + 1) + g (n / 2))) (c + d + (a + b)) := by
    simpa only [mul_add] using (hc.add hd).add h2
  rw [hL.tsum_eq, hR.tsum_eq]; ring

/-- the level of a vertex: the number of binary digits -/
def lev (m : ℕ) : ℕ := (Nat.digits 2 m).length

theorem lev_zero : lev 0 = 0 := by simp [lev]

theorem lev_half {m : ℕ} (hm : 0 < m) : lev m = lev (m / 2) + 1 := by
  unfold lev
  rw [Nat.digits_def' (by norm_num) hm]
  simp

theorem lev_double {m : ℕ} (hm : 0 < m) : lev (2 * m) = lev m + 1 := by
  rw [lev_half (by omega), show 2 * m / 2 = m by omega]

theorem lev_double1 (m : ℕ) : lev (2 * m + 1) = lev m + 1 := by
  rw [lev_half (by omega), show (2 * m + 1) / 2 = m by omega]

/-- a bounded eigenvector for the eigenvalue I -/
noncomputable def vfun (m : ℕ) : ℂ :=
  (4 - 3 * Complex.I) * Complex.I ^ (lev m) - 4 * (-Complex.I / 2) ^ (lev m)

theorem vfun_mem : Memℓp vfun ∞ := by
  rw [memℓp_infty_iff]
  refine ⟨‖(4 - 3 * Complex.I : ℂ)‖ + 4, ?_⟩
  rintro _ ⟨m, rfl⟩
  have hs : ‖(-Complex.I / 2 : ℂ)‖ ≤ 1 := by
    simp
    norm_num
  have h4 : ‖(4 : ℂ)‖ = 4 := by simp
  calc ‖vfun m‖ ≤ ‖(4 - 3 * Complex.I) * Complex.I ^ (lev m)‖
        + ‖4 * (-Complex.I / 2) ^ (lev m)‖ := norm_sub_le _ _
    _ ≤ ‖(4 - 3 * Complex.I : ℂ)‖ * 1 + 4 * 1 := by
        rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_I, one_pow, h4]
        gcongr
        exact pow_le_one₀ (norm_nonneg _) hs
    _ = _ := by ring

theorem vfun_eig (m : ℕ) :
    vfun (2 * m) + vfun (2 * m + 1) + vfun (m / 2) = Complex.I * vfun m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have h1 : lev 1 = 1 := by rw [lev_half one_pos]; simp [lev_zero]
    simp only [vfun, Nat.mul_zero, Nat.zero_div, lev_zero, zero_add, h1, pow_zero, pow_one]
    ring
  · have e := lev_half hm
    unfold vfun
    rw [lev_double hm, lev_double1, e]
    generalize lev (m / 2) = j
    linear_combination
      ((4 - 3 * Complex.I) * Complex.I ^ j - 4 * (-Complex.I / 2) ^ j) * Complex.I_sq

theorem vfun_zero : vfun 0 ≠ 0 := by
  have : vfun 0 = -3 * Complex.I := by
    simp only [vfun, lev_zero, pow_zero]; ring
  rw [this]
  simp

theorem I_mem_spectrum : Complex.I ∈ spectrum ℂ (Aop ∞) := by
  rw [spectrum.mem_iff]
  rintro ⟨u, hu⟩
  have hv : (u : lp (fun _ : ℕ => ℂ) ∞ →L[ℂ] lp (fun _ : ℕ => ℂ) ∞) ⟨vfun, vfun_mem⟩ = 0 := by
    rw [hu]
    apply lp.ext; funext m
    show Complex.I * vfun m - (vfun (2 * m) + vfun (2 * m + 1) + vfun (m / 2)) = 0
    rw [vfun_eig]; ring
  have hv0 : (⟨vfun, vfun_mem⟩ : lp (fun _ : ℕ => ℂ) ∞) = 0 := by
    have := congrArg (fun w => (↑u⁻¹ : lp (fun _ : ℕ => ℂ) ∞ →L[ℂ] lp (fun _ : ℕ => ℂ) ∞) w) hv
    simpa [← ContinuousLinearMap.mul_apply] using this
  exact vfun_zero (congrArg (fun w : lp (fun _ : ℕ => ℂ) ∞ => w 0) hv0)

end OMA.D273710

open OMA.D273710 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_273710.main) := by
  intro h
  have key := h (Aop ∞)
    (fun p hp f hf => mem_A (zero_lt_one.trans_le hp).ne' hf)
    (fun p _ => ⟨Aop p, fun f g hfg n => by rw [Aop_apply, Aop_apply, hfg, hfg, hfg]⟩)
    (fun p q hp hp' hpq f g hf hg => A_symm hp hp' hpq hf hg)
    (fun f g hfg n => by rw [Aop_apply, Aop_apply, hfg, hfg, hfg]; simp)
    ∞ (by simp) (Aop ∞)
    (fun f g hfg n => by rw [show g = f from lp.ext (funext hfg)])
    Complex.I I_mem_spectrum
  simp at key
