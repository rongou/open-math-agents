import OMAStatements.S_mo_156318

/-!
# A covariance operator with no realizing probability measure

The ambient space is a product of real node coordinates and Hilbert blocks indexed by
injective sequences of infinite binary branches. Each row of a block consists of a branch
coordinate and a small tail supported on finite nodes. The node probes give separable range,
while the decay of every Hilbert block obstructs an uncountable family of nonzero random
coordinates. We use differences of independent draws to remove the mean.
-/

open MeasureTheory TopologicalSpace Filter
open scoped ENNReal Topology RealInnerProductSpace
open OMA.S_mo_156318
namespace Mo156318

variable {X : Type} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
  [IsTopologicalAddGroup X] [ContinuousSMul ℝ X]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

noncomputable def pull (T : E →L[ℝ] X) : StrongDual ℝ X →L[ℝ] E :=
  (InnerProductSpace.toDual ℝ E).symm.toLinearIsometry.toContinuousLinearMap.comp
    (ContinuousLinearMap.precomp ℝ T)

omit [IsTopologicalAddGroup X] [ContinuousSMul ℝ X] in
@[simp] theorem inner_pull (T : E →L[ℝ] X) (f : StrongDual ℝ X) (v : E) :
    ⟪pull T f, v⟫ = f (T v) := by
  exact InnerProductSpace.toDual_symm_apply

theorem covariance_pull (T : E →L[ℝ] X) : IsCovarianceOperator (T.comp (pull T)) := by
  constructor
  · intro f g
    change g (T (pull T f)) = f (T (pull T g))
    rw [← inner_pull, ← inner_pull]
    exact real_inner_comm _ _
  · intro f
    change 0 ≤ f (T (pull T f))
    rw [← inner_pull]
    exact real_inner_self_nonneg

variable [MeasurableSpace X] [BorelSpace X]

/-- A realizing measure yields an L² distance representation by differences of two draws. -/
private theorem difference_norm
    (T : E →L[ℝ] X) (P : Measure X) [IsProbabilityMeasure P]
    (hP : HasCovariance P (T.comp (pull T))) (f : StrongDual ℝ X) :
    ∃ h : MemLp (fun z : X × X => f z.1 - f z.2) 2 (P.prod P),
      ‖h.toLp _‖ = Real.sqrt 2 * ‖pull T f‖ := by
  let c := ∫ x, f x ∂P
  let g := fun x => f x - c
  have hg : MemLp g 2 P := by
    apply (memLp_two_iff_integrable_sq
      ((f.continuous.measurable.sub_const c).aestronglyMeasurable)).mpr
    simpa only [g, c, pow_two] using hP.2.1 f f
  have hgint : Integrable g P := hg.integrable (by norm_num)
  have hgzero : ∫ x, g x ∂P = 0 := by
    simp [g, c, integral_sub (hP.1 f) (integrable_const _)]
  have hm := (hg.comp_fst P).sub (hg.comp_snd P)
  have heq : (fun z : X × X => g z.1 - g z.2) =
      (fun z : X × X => f z.1 - f z.2) := by ext z; dsimp [g]; ring
  change MemLp (fun z : X × X => g z.1 - g z.2) 2 (P.prod P) at hm
  rw [heq] at hm
  refine ⟨hm, ?_⟩
  have hinner : (∫ x, g x * g x ∂P) = ‖pull T f‖ ^ 2 := by
    change (∫ x, (f x - c) * (f x - c) ∂P) = _
    rw [← hP.2.2 f f]
    change f (T (pull T f)) = _
    rw [← inner_pull, real_inner_self_eq_norm_sq]
  have hsq : Integrable (fun x => g x * g x) P := by
    simpa only [g, c] using hP.2.1 f f
  have hfamb : Integrable (fun z : X × X => g z.1 * g z.2) (P.prod P) :=
    hgint.mul_prod hgint
  have hproduct : (∫ z : X × X, (f z.1 - f z.2) ^ 2 ∂(P.prod P)) =
      2 * ‖pull T f‖ ^ 2 := by
    simp_rw [← congrFun heq]
    have hr (z : X × X) : (g z.1 - g z.2) ^ 2 =
        (g z.1 * g z.1 + g z.2 * g z.2) - 2 * (g z.1 * g z.2) := by ring
    simp_rw [hr]
    have hsum : Integrable (fun z : X × X => g z.1 * g z.1 + g z.2 * g z.2) (P.prod P) :=
      (hsq.comp_fst P).add (hsq.comp_snd P)
    rw [integral_sub hsum (hfamb.const_mul (2 : ℝ)),
      integral_add (hsq.comp_fst P) (hsq.comp_snd P)]
    rw [integral_fun_fst (fun x => g x * g x), integral_fun_snd (fun x => g x * g x),
      integral_const_mul, integral_prod_mul, hgzero, hinner]
    simp [two_mul]
  have hlp : ‖hm.toLp _‖ ^ 2 =
      ∫ z : X × X, (f z.1 - f z.2) ^ 2 ∂(P.prod P) := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hm.coeFn_toLp] with z hz
    simp [hz, pow_two]
  rw [hproduct] at hlp
  have hc : (Real.sqrt 2 * ‖pull T f‖) ^ 2 = 2 * ‖pull T f‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
  nlinarith [norm_nonneg (hm.toLp _), mul_nonneg (Real.sqrt_nonneg 2) (norm_nonneg (pull T f))]


private theorem difference_representation
    (T : E →L[ℝ] X) (hT : DenseRange (pull T)) (P : Measure X) [IsProbabilityMeasure P]
    (hP : HasCovariance P (T.comp (pull T))) :
    ∃ A : E →L[ℝ] Lp ℝ 2 (P.prod P),
      (∀ v, ‖A v‖ = Real.sqrt 2 * ‖v‖) ∧
      (∀ f : StrongDual ℝ X, (A (pull T f) : X × X → ℝ)
        =ᵐ[P.prod P] fun z => f z.1 - f z.2) := by
  let d : StrongDual ℝ X →ₗ[ℝ] Lp ℝ 2 (P.prod P) :=
    { toFun := fun f => (difference_norm T P hP f).choose.toLp _
      map_add' := fun f g => by
        apply Lp.ext
        filter_upwards [(difference_norm T P hP (f + g)).choose.coeFn_toLp,
          (difference_norm T P hP f).choose.coeFn_toLp,
          (difference_norm T P hP g).choose.coeFn_toLp,
          Lp.coeFn_add ((difference_norm T P hP f).choose.toLp _)
            ((difference_norm T P hP g).choose.toLp _)] with z hfg hf hg hadd
        simp only [Pi.add_apply] at hadd
        rw [hfg, hadd, hf, hg]
        simp only [add_apply]
        ring
      map_smul' := fun c f => by
        apply Lp.ext
        filter_upwards [(difference_norm T P hP (c • f)).choose.coeFn_toLp,
          (difference_norm T P hP f).choose.coeFn_toLp,
          Lp.coeFn_smul c ((difference_norm T P hP f).choose.toLp _)] with z hcf hf hsmul
        simp only [Pi.smul_apply, smul_eq_mul] at hsmul
        simp only [RingHom.id_apply]
        rw [hcf, hsmul, hf]
        simp only [smul_apply, smul_eq_mul]
        ring }
  have hd (f : StrongDual ℝ X) : ‖d f‖ = Real.sqrt 2 * ‖pull T f‖ :=
    (difference_norm T P hP f).choose_spec
  let t := (pull T).toLinearMap
  have hk : t.ker ≤ d.ker := by
    intro f hf
    have hz : pull T f = 0 := hf
    simpa [LinearMap.mem_ker, hz, norm_eq_zero] using hd f
  let a := (t.ker.liftQ d hk).comp t.quotKerEquivRange.symm.toLinearMap
  have ha (f : StrongDual ℝ X) (hf : t f ∈ t.range) :
      a ⟨t f, hf⟩ = d f := by simp [a]
  have han (v : t.range) : ‖a v‖ = Real.sqrt 2 * ‖v‖ := by
    obtain ⟨f, hf⟩ := v.property
    obtain ⟨v, hv⟩ := v
    change t f = v at hf
    subst v
    rw [ha]
    exact hd f
  have hsub : DenseRange t.range.subtype := by
    change Dense (Set.range (Subtype.val : t.range → E))
    rw [Subtype.range_coe]
    exact hT
  have hbound : ∃ C, ∀ v, ‖a v‖ ≤ C * ‖t.range.subtype v‖ :=
    ⟨Real.sqrt 2, fun v => (han v).le⟩
  let A := a.extendOfNorm t.range.subtype
  have hA (f : StrongDual ℝ X) : A (pull T f) = d f := by
    have hf : t f ∈ t.range := ⟨f, rfl⟩
    change A (t.range.subtype ⟨t f, hf⟩) = d f
    rw [a.extendOfNorm_eq hsub hbound, ha]
  refine ⟨A, fun v => ?_, fun f => ?_⟩
  · have hclosed : IsClosed { x | ‖A x‖ = Real.sqrt 2 * ‖x‖ } :=
      isClosed_eq A.continuous.norm (continuous_const.mul continuous_norm)
    have hset : Set.range (pull T) ⊆ { x | ‖A x‖ = Real.sqrt 2 * ‖x‖ } := by
      rintro _ ⟨f, rfl⟩
      exact (congrArg norm (hA f)).trans (hd f)
    exact closure_minimal hset hclosed (by rw [hT.closure_range]; trivial)
  · rw [hA]
    exact (difference_norm T P hP f).choose.coeFn_toLp


/-- An uncountable family of nonzero L² classes cannot converge to zero in measure
along every injective sequence of indices. -/
private theorem nonzero_countable {Ω I : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] (Y : I → Lp ℝ 2 P)
    (hY : ∀ s : ℕ ↪ I, TendstoInMeasure P (fun n => Y (s n)) atTop 0) :
    Set.Countable { i | Y i ≠ 0 } := by
  let δ : ℕ → ℝ := fun n => 1 / (n + 1)
  have hδ (n : ℕ) : 0 < δ n := by dsimp [δ]; positivity
  let S := fun n m => { i | δ m ≤ P.real { z | δ n ≤ ‖Y i z‖ } }
  have hfinite (n m : ℕ) : (S n m).Finite := by
    by_contra! hinf
    let s := (hinf.natEmbedding _).trans (Function.Embedding.subtype _)
    have ht := (tendstoInMeasure_iff_measureReal_dist.mp (hY s)) (δ n) (hδ n)
    simp only [Pi.zero_apply, dist_zero_right] at ht
    obtain ⟨j, hj⟩ := eventually_atTop.mp (ht.eventually_lt_const (hδ m))
    exact (not_lt_of_ge (Subtype.property (hinf.natEmbedding _ j))) (hj j le_rfl)
  refine (Set.countable_iUnion fun n => Set.countable_iUnion fun m => (hfinite n m).countable).mono ?_
  intro i hi
  have hy0 : ¬ (Y i : Ω → ℝ) =ᵐ[P] 0 := fun hz => hi (Lp.eq_zero_iff_ae_eq_zero.mpr hz)
  have hex : ∃ n, 0 < P.real { z | δ n ≤ ‖Y i z‖ } := by
    by_contra! hz
    have ht (n : ℕ) : ∀ᵐ z ∂P, ‖Y i z‖ < δ n := by
      rw [ae_iff]
      simp only [not_lt]
      exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp (le_antisymm (hz n) (by positivity))
    apply hy0
    filter_upwards [ae_all_iff.mpr ht] with z hz
    change Y i z = 0
    by_contra! hn
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (norm_pos_iff.mpr hn)
    exact (not_lt_of_ge (hz n).le) hn
  obtain ⟨n, hn⟩ := hex
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hn
  exact Set.mem_iUnion.2 ⟨n, Set.mem_iUnion.2 ⟨m, hm.le⟩⟩

private theorem noCovariance_of_blocks {I : Type} [Uncountable I]
    (T : E →L[ℝ] X) (hT : DenseRange (pull T)) (u : I → E) (hu : ∀ i, u i ≠ 0)
    (f : (ℕ ↪ I) → ℕ → StrongDual ℝ X)
    (hpoint : ∀ s x, Tendsto (fun n => f s n x) atTop (𝓝 0))
    (hclose : ∀ s, Tendsto (fun n => ‖pull T (f s n) - u (s n)‖) atTop (𝓝 0))
    (P : Measure X) [IsProbabilityMeasure P] :
    ¬ HasCovariance P (T.comp (pull T)) := by
  intro hP
  obtain ⟨A, hA, hAf⟩ := difference_representation T hT P hP
  let Y := fun i => A (u i)
  have hnonzero (i : I) : Y i ≠ 0 := by
    intro hz
    have hp : 0 < ‖Y i‖ := by change 0 < ‖A (u i)‖; rw [hA]; exact mul_pos (Real.sqrt_pos.2 (by norm_num)) (norm_pos_iff.2 (hu i))
    simp [hz] at hp
  have ht (s : ℕ ↪ I) : TendstoInMeasure (P.prod P) (fun n => Y (s n)) atTop 0 := by
    let F := fun n => A (pull T (f s n))
    have hF : TendstoInMeasure (P.prod P) (fun n => F n) atTop 0 := by
      have hg := tendstoInMeasure_of_tendsto_ae
        (fun n => (Lp.aestronglyMeasurable (F n)))
        (μ := P.prod P) (g := (0 : X × X → ℝ))
      apply hg
      filter_upwards [ae_all_iff.mpr (fun n => hAf (f s n))] with z hz
      simpa [F, hz] using (hpoint s z.1).sub (hpoint s z.2)
    have hnorm : Tendsto (fun n => Y (s n) - F n) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have h := tendsto_const_nhds.mul (hclose s) (a := Real.sqrt 2)
      simpa [Y, F, ← map_sub, hA, norm_sub_rev] using h
    have hD := tendstoInMeasure_of_tendsto_Lp hnorm
    rw [tendstoInMeasure_iff_dist] at hF hD ⊢
    intro ε hε
    have hh : 0 < ε / 2 := half_pos hε
    have hupper (n : ℕ) : (P.prod P) { z | ε ≤ dist (Y (s n) z) (0 : ℝ) } ≤
        (P.prod P) { z | ε / 2 ≤ dist (F n z) (0 : ℝ) } +
        (P.prod P) { z | ε / 2 ≤ dist ((Y (s n) - F n) z) ((0 : Lp ℝ 2 (P.prod P)) z) } := by
      apply le_trans ?_ (measure_union_le _ _)
      apply measure_mono_ae
      filter_upwards [Lp.coeFn_sub (Y (s n)) (F n), Lp.coeFn_zero ℝ 2 (P.prod P)] with z hz hzero
      change (ε ≤ dist (Y (s n) z) 0) →
        (ε / 2 ≤ dist (F n z) 0) ∨
          (ε / 2 ≤ dist ((Y (s n) - F n) z) ((0 : Lp ℝ 2 (P.prod P)) z))
      rw [hz, hzero]
      simp only [dist_zero_right, Pi.zero_apply, Pi.sub_apply]
      intro hy
      by_contra! hbad
      have hh := norm_add_le (Y (s n) z - F n z) (F n z)
      rw [sub_add_cancel] at hh
      linarith [hbad.1, hbad.2, hh, hy]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun _ => by positivity) hupper
    simpa using (hF (ε / 2) hh).add (hD (ε / 2) hh)
  have hc := nonzero_countable Y ht
  exact not_countable (α := I) (by rwa [show { i | Y i ≠ 0 } = Set.univ from Set.eq_univ_of_forall hnonzero,
    Set.countable_univ_iff] at hc)

end Mo156318


open scoped Topology RealInnerProductSpace ENNReal
open Filter TopologicalSpace
namespace Mo156318

open Classical

abbrev Branch := ℕ → Bool
abbrev Node := Σ n : ℕ, Fin n → Bool
abbrev Hilbert (ι : Type) := lp (fun _ : ι => ℝ) 2
abbrev Space := Hilbert (Node ⊕ Branch)
abbrev Block := ℕ ↪ Branch

noncomputable def basis {ι : Type} (i : ι) : Hilbert ι := by
  classical
  exact lp.single 2 i 1

@[simp] theorem basis_apply {ι : Type} (i j : ι) :
    basis i j = if i = j then 1 else 0 := by
  classical
  by_cases h : i = j
  · subst j; simp [basis]
  · simp [basis, h, Ne.symm h]

@[simp] theorem norm_basis {ι : Type} (i : ι) : ‖basis i‖ = 1 := by
  classical
  simp [basis, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]

@[simp] theorem inner_basis {ι : Type} (i : ι) (x : Hilbert ι) :
    ⟪basis i, x⟫ = x i := by
  classical
  simp [basis, lp.inner_single_left, RCLike.inner_apply]

def nodeAt (i : Branch) (n : ℕ) : Node := ⟨n, fun k => i k⟩

theorem nodeAt_injective (i : Branch) : Function.Injective (nodeAt i) :=
  fun _ _ h => congrArg Sigma.fst h

theorem nodeAt_eventually_ne {i j : Branch} (h : i ≠ j) :
    ∀ᶠ n in atTop, nodeAt i n ≠ nodeAt j n := by
  have hex : ∃ k, i k ≠ j k := by
    by_contra! hh
    exact h (funext hh)
  obtain ⟨k, hk⟩ := hex
  filter_upwards [eventually_gt_atTop k] with n hn he
  have ht := Sigma.mk.inj_iff.mp he
  exact hk (congrFun (eq_of_heq ht.2) ⟨k, hn⟩)


/-- Each later branch starts after its first divergence from all earlier branches. -/
noncomputable def cutoff (b : Block) (n : ℕ) : ℕ :=
  (Finset.range n).sup (fun k =>
    if h : b k ≠ b n then Nat.find (Function.ne_iff.mp h) + 1 else 0) + n

theorem cutoff_le_of_lt (b : Block) {k n : ℕ} (hkn : k < n) :
    Nat.find (Function.ne_iff.mp (b.injective.ne hkn.ne)) < cutoff b n := by
  classical
  have h := Finset.le_sup (f := fun k =>
    if h : b k ≠ b n then Nat.find (Function.ne_iff.mp h) + 1 else 0)
    (Finset.mem_range.mpr hkn)
  rw [dif_pos (b.injective.ne hkn.ne)] at h
  unfold cutoff
  omega

theorem cutoff_separates (b : Block) {k n d : ℕ} (hkn : k < n) (hd : cutoff b n ≤ d) :
    nodeAt (b k) d ≠ nodeAt (b n) d := by
  have he := Nat.find_spec (Function.ne_iff.mp (b.injective.ne hkn.ne))
  intro heq
  have ht := Sigma.mk.inj_iff.mp heq
  exact he (congrFun (eq_of_heq ht.2) ⟨_, (cutoff_le_of_lt b hkn).trans_le hd⟩)

noncomputable def weight (n : ℕ) : ℝ := (1 / 2) ^ (n + 1)

private theorem tail_norm_summable (i : Branch) (N : ℕ) :
    Summable (fun j : ℕ => ‖weight (N + j) • (basis (Sum.inl (nodeAt i (N + j))) : Space)‖) := by
  simp only [norm_smul, norm_basis, mul_one, weight, norm_pow, Real.norm_eq_abs, abs_of_nonneg
    (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  simp only [show ∀ j : ℕ, N + j + 1 = N + 1 + j by omega, pow_add]
  exact (summable_geometric_of_norm_lt_one (by norm_num : ‖(1/2 : ℝ)‖ < 1)).mul_left _

private theorem tail_summable (i : Branch) (N : ℕ) :
    Summable (fun j : ℕ => weight (N + j) • (basis (Sum.inl (nodeAt i (N + j))) : Space)) :=
  (tail_norm_summable i N).of_norm

noncomputable def branchTail (i : Branch) (N : ℕ) : Space :=
  ∑' j : ℕ, weight (N + j) • (basis (Sum.inl (nodeAt i (N + j))) : Space)

theorem norm_branchTail_le (i : Branch) (N : ℕ) :
    ‖branchTail i N‖ ≤ (1 / 2 : ℝ) ^ N := by
  unfold branchTail
  refine (norm_tsum_le_tsum_norm (tail_norm_summable i N)).trans_eq ?_
  simp only [norm_smul, norm_basis, mul_one, weight, norm_pow, Real.norm_eq_abs, abs_of_nonneg
    (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  simp only [show ∀ j : ℕ, N + j + 1 = N + 1 + j by omega, pow_add, tsum_mul_left,
    tsum_geometric_of_norm_lt_one (by norm_num : ‖(1/2 : ℝ)‖ < 1)]
  rw [pow_succ]
  ring

theorem branchTail_apply (i : Branch) (N : ℕ) (z : Node ⊕ Branch) :
    branchTail i N z =
      match z with
      | Sum.inl s => if N ≤ s.1 ∧ nodeAt i s.1 = s then weight s.1 else 0
      | Sum.inr _ => 0 := by
  change (lp.evalCLM ℝ (fun _ : Node ⊕ Branch => ℝ) 2 z) (branchTail i N) = _
  rw [branchTail, (lp.evalCLM ℝ (fun _ : Node ⊕ Branch => ℝ) 2 z).map_tsum
    (tail_summable i N)]
  simp only [map_smul, smul_eq_mul]
  change (∑' j, weight (N + j) * (basis (Sum.inl (nodeAt i (N + j))) : Space) z) = _
  simp only [basis_apply]
  cases z with
  | inr j => simp
  | inl s =>
    simp only [Sum.inl.injEq]
    by_cases h : N ≤ s.1 ∧ nodeAt i s.1 = s
    · rw [if_pos h, tsum_eq_single (s.1 - N)]
      · simp [Nat.add_sub_of_le h.1, h.2]
      · intro j hj
        have hn : nodeAt i (N + j) ≠ s := fun he =>
          hj (by have := congrArg Sigma.fst he; change N + j = s.1 at this; omega)
        simp [hn]
    · rw [if_neg h]
      refine tsum_congr (g := fun _ => (0 : ℝ)) (fun j => ?_) |>.trans (by simp)
      have hn : nodeAt i (N + j) ≠ s := fun he => h (by
        have hn := congrArg Sigma.fst he
        change N + j = s.1 at hn
        exact ⟨by omega, by simpa only [hn] using he⟩)
      simp [hn]


noncomputable def row (b : Block) (n : ℕ) : Space :=
  basis (Sum.inr (b n)) + branchTail (b n) (cutoff b n)

theorem row_apply_left (b : Block) (n : ℕ) (s : Node) :
    row b n (Sum.inl s) =
      if cutoff b n ≤ s.1 ∧ nodeAt (b n) s.1 = s then weight s.1 else 0 := by
  change basis (Sum.inr (b n)) (Sum.inl s) + branchTail (b n) (cutoff b n) (Sum.inl s) = _
  simp [branchTail_apply]

theorem row_apply_right (b : Block) (n : ℕ) (i : Branch) :
    row b n (Sum.inr i) = if b n = i then 1 else 0 := by
  change basis (Sum.inr (b n)) (Sum.inr i) + branchTail (b n) (cutoff b n) (Sum.inr i) = _
  simp [branchTail_apply]

theorem row_support_disjoint (b : Block) {n m : ℕ} (hnm : n ≠ m) (z : Node ⊕ Branch) :
    row b n z = 0 ∨ row b m z = 0 := by
  cases z with
  | inr i =>
    simp only [row_apply_right]
    by_cases hn : b n = i
    · right; simp [show b m ≠ i from fun hm => hnm (b.injective (hn.trans hm.symm))]
    · left; simp [hn]
  | inl s =>
    simp only [row_apply_left]
    split_ifs with hn hm hm
    · exfalso
      rcases lt_or_gt_of_ne hnm with hlt | hlt
      · exact cutoff_separates b hlt hm.1 (hn.2.trans hm.2.symm)
      · exact cutoff_separates b hlt hn.1 (hm.2.trans hn.2.symm)
    · exact Or.inr rfl
    · exact Or.inl rfl
    · exact Or.inl rfl

theorem row_orthogonal (b : Block) {n m : ℕ} (hnm : n ≠ m) : ⟪row b n, row b m⟫ = 0 := by
  rw [lp.inner_eq_tsum]
  refine (tsum_congr (g := fun _ => (0 : ℝ)) fun z => ?_).trans (by simp)
  rcases row_support_disjoint b hnm z with hz | hz <;> simp [hz]

theorem row_nonzero (b : Block) (n : ℕ) : row b n ≠ 0 := by
  intro h
  have h' := congrArg (fun x : Space => x (Sum.inr (b n))) h
  simp [row_apply_right] at h'

theorem norm_row_le (b : Block) (n : ℕ) : ‖row b n‖ ≤ 2 := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_basis]
  have h := (norm_branchTail_le (b n) (cutoff b n)).trans
    (pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) (n := cutoff b n))
  linarith

private theorem normalized_orthonormal (b : Block) :
    Orthonormal ℝ fun n => ‖row b n‖⁻¹ • row b n := by
  rw [orthonormal_iff_ite]
  intro n m
  by_cases h : n = m
  · subst m
    simp only [if_true, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq]
    have hn := norm_ne_zero_iff.mpr (row_nonzero b n)
    field_simp
  · simp [h, inner_smul_left, inner_smul_right, row_orthogonal b h]

private theorem block_square_bound (b : Block) (x : Space) (s : Finset ℕ) :
    ∑ n ∈ s, ‖⟪row b n, x⟫‖ ^ (2 : ℝ) ≤ (2 * ‖x‖) ^ (2 : ℝ) := by
  simp only [Real.rpow_two]
  let v := fun n => ‖row b n‖⁻¹ • row b n
  have hr (n : ℕ) : row b n = ‖row b n‖ • v n := by
    dsimp [v]
    rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (row_nonzero b n)), one_smul]
  calc
    _ ≤ ∑ n ∈ s, 4 * ‖⟪v n, x⟫‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro n _
      nth_rw 1 [hr n]
      simp only [real_inner_smul_left, norm_mul, norm_norm, mul_pow]
      gcongr
      nlinarith [norm_row_le b n, norm_nonneg (row b n)]
    _ = 4 * ∑ n ∈ s, ‖⟪v n, x⟫‖ ^ 2 := by rw [Finset.mul_sum]
    _ ≤ _ := by
      calc
        _ ≤ 4 * ‖x‖ ^ 2 := by gcongr; exact (normalized_orthonormal b).sum_inner_products_le x
        _ = _ := by ring

noncomputable def blockMap (b : Block) : Space →L[ℝ] Hilbert ℕ :=
  LinearMap.mkContinuous
    { toFun := fun x => ⟨fun n => ⟪row b n, x⟫, memℓp_gen' (fun s => by
        simpa using block_square_bound b x s)⟩
      map_add' := fun x y => by ext n; exact inner_add_right _ _ _
      map_smul' := fun r x => by ext n; exact inner_smul_right _ _ _ }
    2 (fun x => lp.norm_le_of_forall_sum_le (by norm_num) (by positivity) (fun s => by
      simpa using block_square_bound b x s))

@[simp] theorem blockMap_apply (b : Block) (x : Space) (n : ℕ) :
    blockMap b x n = ⟪row b n, x⟫ := rfl


abbrev ProductSpace := (Node → ℝ) × (Block → Hilbert ℕ)

noncomputable def operator : Space →L[ℝ] ProductSpace :=
  (ContinuousLinearMap.pi (fun s : Node => lp.evalCLM ℝ (fun _ => ℝ) 2 (Sum.inl s))).prod
    (ContinuousLinearMap.pi blockMap)

@[simp] theorem operator_node (x : Space) (s : Node) :
    (operator x).1 s = x (Sum.inl s) := rfl

@[simp] theorem operator_block (x : Space) (b : Block) :
    (operator x).2 b = blockMap b x := rfl

noncomputable def nodeEval (s : Node) : StrongDual ℝ ProductSpace :=
  (ContinuousLinearMap.proj s).comp (ContinuousLinearMap.fst ℝ _ _)

noncomputable def blockEval (b : Block) (n : ℕ) : StrongDual ℝ ProductSpace :=
  (lp.evalCLM ℝ (fun _ => ℝ) 2 n).comp
    ((ContinuousLinearMap.proj b).comp (ContinuousLinearMap.snd ℝ _ _))

@[simp] theorem blockEval_apply (b : Block) (n : ℕ) (x : ProductSpace) :
    blockEval b n x = x.2 b n := rfl

theorem lp_tendsto_zero (x : Hilbert ℕ) : Tendsto (fun n => x n) atTop (𝓝 0) := by
  have h : Summable fun n => ‖x n‖ ^ 2 := by
    simpa using (lp.memℓp x).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  have ht := h.tendsto_atTop_zero
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hs : Tendsto (fun n => Real.sqrt (‖x n‖ ^ 2)) atTop (𝓝 (Real.sqrt 0)) :=
    (Real.continuous_sqrt.tendsto 0).comp ht
  simpa only [Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using hs

theorem tail_tendsto_zero (b : Block) :
    Tendsto (fun n => ‖branchTail (b n) (cutoff b n)‖) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1))
    (fun _ => norm_nonneg _) (fun n => (norm_branchTail_le _ _).trans ?_)
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by unfold cutoff; omega)

def blockWith (i : Branch) : Block where
  toFun n k := if n ≠ 0 ∧ n = k then !(i k) else i k
  inj' := by
    intro n m heq
    by_contra h
    by_cases hn : n = 0
    · have hm : m ≠ 0 := by omega
      have he := congrFun heq m
      change (if n ≠ 0 ∧ n = m then !(i m) else i m) =
          (if m ≠ 0 ∧ m = m then !(i m) else i m) at he
      rw [if_neg (fun hx => hx.1 hn), if_pos ⟨hm, rfl⟩] at he
      cases hval : i m <;> simp [hval] at he
    · have he := congrFun heq n
      change (if n ≠ 0 ∧ n = n then !(i n) else i n) =
          (if m ≠ 0 ∧ m = n then !(i n) else i n) at he
      rw [if_pos ⟨hn, rfl⟩, if_neg (fun hx => h hx.2.symm)] at he
      cases hval : i n <;> simp [hval] at he

@[simp] theorem blockWith_zero (i : Branch) : blockWith i 0 = i := by
  funext k
  change (if (0 : ℕ) ≠ 0 ∧ 0 = k then !(i k) else i k) = i k
  simp

theorem operator_injective : Function.Injective operator := by
  change Function.Injective operator.toLinearMap
  rw [← LinearMap.ker_eq_bot]
  apply le_antisymm _ bot_le
  intro x hx
  change x = 0
  have hx0 : operator x = 0 := hx
  ext z
  have hz (s : Node) : x (Sum.inl s) = 0 := congrFun (congrArg Prod.fst hx0) s
  cases z with
  | inl s => exact hz s
  | inr i =>
    have he : ⟪row (blockWith i) 0, x⟫ = 0 := by
      have h := congrArg (fun y : ProductSpace => y.2 (blockWith i) 0) hx0
      exact h
    have ht : ⟪branchTail i (cutoff (blockWith i) 0), x⟫ = 0 := by
      rw [lp.inner_eq_tsum]
      refine (tsum_congr (g := fun _ => (0 : ℝ)) fun z => ?_).trans (by simp)
      cases z with
      | inl s => simp [hz]
      | inr j => simp [branchTail_apply]
    simpa [row, inner_add_left, ht] using he


/-- A rescaled node vector tests one depth of a branch. -/
noncomputable def probe (i : Branch) (d : ℕ) : Space :=
  (weight d)⁻¹ • basis (Sum.inl (nodeAt i d))

private theorem weight_pos (d : ℕ) : 0 < weight d := by unfold weight; positivity

private theorem block_probe_apply (b : Block) (i : Branch) (d n : ℕ) :
    blockMap b (probe i d) n =
      if cutoff b n ≤ d ∧ nodeAt (b n) d = nodeAt i d then 1 else 0 := by
  rw [blockMap_apply, probe, real_inner_smul_right, real_inner_comm (basis (Sum.inl (nodeAt i d))) (row b n), inner_basis,
    row_apply_left]
  simp only [nodeAt]
  split_ifs <;> simp [ne_of_gt (weight_pos d)]

private theorem block_probe_eq (b : Block) (i : Branch) {d n : ℕ}
    (h : cutoff b n ≤ d ∧ nodeAt (b n) d = nodeAt i d) :
    blockMap b (probe i d) = basis n := by
  ext m
  rw [block_probe_apply, basis_apply]
  by_cases hnm : n = m
  · subst m
    simp [h]
  · rw [if_neg hnm]
    apply if_neg
    intro hm
    rcases lt_or_gt_of_ne hnm with hlt | hlt
    · exact cutoff_separates b hlt hm.1 (h.2.trans hm.2.symm)
    · exact cutoff_separates b hlt h.1 (hm.2.trans h.2.symm)

private theorem block_target_apply (b : Block) (i : Branch) (n : ℕ) :
    blockMap b (basis (Sum.inr i)) n = if b n = i then 1 else 0 := by
  rw [blockMap_apply, real_inner_comm, inner_basis, row_apply_right]

theorem block_weak_limit (b : Block) (i : Branch) (g : StrongDual ℝ (Hilbert ℕ)) :
    Tendsto (fun d => g (blockMap b (probe i d))) atTop
      (𝓝 (g (blockMap b (basis (Sum.inr i))))) := by
  by_cases hi : i ∈ Set.range b
  · obtain ⟨n, rfl⟩ := hi
    have htarget : blockMap b (basis (Sum.inr (b n))) = basis n := by
      ext m
      rw [block_target_apply, basis_apply]
      by_cases h : n = m
      · subst m; simp
      · simp [h, b.injective.ne (Ne.symm h)]
    rw [htarget]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (cutoff b n)] with d hd
    rw [block_probe_eq b (b n) ⟨hd, rfl⟩]
  · have htarget : blockMap b (basis (Sum.inr i)) = 0 := by
      ext n
      rw [block_target_apply, if_neg (fun he => hi ⟨n, he⟩)]
      rfl
    rw [htarget, map_zero, Metric.tendsto_nhds]
    intro ε hε
    let v := (InnerProductSpace.toDual ℝ (Hilbert ℕ)).symm g
    have hv (n : ℕ) : g (basis n) = v n := by
      rw [← InnerProductSpace.toDual_symm_apply, real_inner_comm, inner_basis]
    obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp (lp_tendsto_zero v) ε hε)
    have hh : ∀ᶠ d in atTop, ∀ n ∈ Finset.range N, nodeAt (b n) d ≠ nodeAt i d := by
      exact (Finset.eventually_all _).mpr fun n _ => nodeAt_eventually_ne (fun he => hi ⟨n, he⟩)
    filter_upwards [hh] with d hd
    by_cases he : ∃ n, cutoff b n ≤ d ∧ nodeAt (b n) d = nodeAt i d
    · obtain ⟨n, hn⟩ := he
      rw [block_probe_eq b i hn, hv]
      apply hN n
      by_contra! hnlt
      exact hd n (Finset.mem_range.mpr hnlt) hn.2
    · have hz : blockMap b (probe i d) = 0 := by
        ext n
        rw [block_probe_apply, if_neg (fun h => he ⟨n, h⟩)]
        rfl
      simpa [hz] using hε

theorem node_probe_eventually_zero (i : Branch) (s : Node) :
    ∀ᶠ d in atTop, (operator (probe i d)).1 s = 0 := by
  filter_upwards [eventually_gt_atTop s.1] with d hd
  rw [operator_node]
  have h : nodeAt i d ≠ s := fun he => hd.ne' (congrArg Sigma.fst he)
  change (weight d)⁻¹ * basis (Sum.inl (nodeAt i d) : Node ⊕ Branch) (Sum.inl s) = 0
  simp [h]


/-- For a product, a continuous linear functional uses finitely many coordinates. -/
private theorem pi_dual_limit {ι V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (x : ℕ → ι → V) (y : ι → V)
    (h : ∀ i (g : StrongDual ℝ V), Tendsto (fun n => g (x n i)) atTop (𝓝 (g (y i))))
    (g : StrongDual ℝ (ι → V)) :
    Tendsto (fun n => g (x n)) atTop (𝓝 (g y)) := by
  classical
  let U : Set (ι → V) := {v | |g v| < 1}
  have hU : U ∈ 𝓝 (0 : ι → V) := by
    apply IsOpen.mem_nhds (isOpen_lt g.continuous.abs continuous_const)
    simp
  rw [nhds_pi, Filter.mem_pi'] at hU
  obtain ⟨S, U', hU', hSU⟩ := hU
  have hzero (z : ι → V) (hz : ∀ i ∈ S, z i = 0) : g z = 0 := by
    by_contra hg
    have hv : (g z)⁻¹ • z ∈ Set.pi (↑S) U' := by
      intro i hi
      simpa [Pi.smul_apply, hz i hi] using mem_of_mem_nhds (hU' i)
    have he := hSU hv
    change |g ((g z)⁻¹ • z)| < 1 at he
    rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hg, abs_one] at he
    exact (lt_irrefl _ he)
  have heq (z : ι → V) : g z =
      ∑ i ∈ S, g ((ContinuousLinearMap.single ℝ (fun _ : ι => V) i) (z i)) := by
    let v : ι → V := ∑ i ∈ S, (ContinuousLinearMap.single ℝ (fun _ : ι => V) i) (z i)
    have hv (i : ι) (hi : i ∈ S) : v i = z i := by
      classical
      simp only [v, Finset.sum_apply, ContinuousLinearMap.single_apply]
      rw [Finset.sum_eq_single_of_mem i hi]
      · simp
      · intro j hj hji
        simp [Pi.single_eq_of_ne hji.symm]
    have hz := hzero (z - v) (by intro i hi; simp [hv i hi])
    simpa only [map_sub, sub_eq_zero, v, map_sum] using hz
  rw [heq y]
  refine (tendsto_finsetSum S (fun i _ => h i
    (g.comp (ContinuousLinearMap.single ℝ (fun _ : ι => V) i)))).congr' ?_
  exact Eventually.of_forall fun n => (heq (x n)).symm

/-- A branch basis image is the weak limit of images from the node span. -/
theorem probe_weak_limit (i : Branch) (g : StrongDual ℝ ProductSpace) :
    Tendsto (fun d => g (operator (probe i d))) atTop
      (𝓝 (g (operator (basis (Sum.inr i))))) := by
  let g₁ := g.comp (ContinuousLinearMap.inl ℝ (Node → ℝ) (Block → Hilbert ℕ))
  let g₂ := g.comp (ContinuousLinearMap.inr ℝ (Node → ℝ) (Block → Hilbert ℕ))
  have hg (x : ProductSpace) : g x = g₁ x.1 + g₂ x.2 := by
    change g x = g (x.1, 0) + g (0, x.2)
    rw [← map_add]
    congr
    ext <;> simp
  simp_rw [hg]
  apply Tendsto.add
  · apply pi_dual_limit
    intro s f
    have hz : (operator (basis (Sum.inr i))).1 s = 0 := by simp
    rw [hz, map_zero]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [node_probe_eventually_zero i s] with n hn
    rw [hn, map_zero]
  · exact pi_dual_limit _ _ (fun b f => block_weak_limit b i f) g₂

end Mo156318

namespace Mo156318

open Classical

private theorem pull_nodeEval (s : Node) :
    pull operator (nodeEval s) = basis (Sum.inl s) := by
  apply ext_inner_right ℝ
  intro x
  rw [inner_pull, inner_basis]
  rfl

private theorem pull_blockEval (b : Block) (n : ℕ) :
    pull operator (blockEval b n) = row b n := by
  apply ext_inner_right ℝ
  intro x
  rw [inner_pull, blockEval_apply, operator_block, blockMap_apply]

private theorem operator_pull_dense : DenseRange (pull operator) := by
  let S := (pull operator).toLinearMap.range
  have hbot : S.topologicalClosureᗮ = ⊥ := by
    apply le_antisymm _ bot_le
    intro x hx
    change x = 0
    have h (f : StrongDual ℝ ProductSpace) : f (operator x) = 0 := by
      rw [← inner_pull]
      exact Submodule.inner_right_of_mem_orthogonal (subset_closure (s := (S : Set Space))
        ⟨f, rfl⟩) hx
    exact operator_injective ((SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ) h).trans
      (map_zero operator).symm)
  have ht := Submodule.orthogonal_eq_bot_iff.mp hbot
  intro x
  change x ∈ S.topologicalClosure
  rw [ht]
  trivial

private theorem node_span_dense_in_range (x : Space) :
    operator x ∈ (Submodule.span ℝ (Set.range fun s : Node =>
      operator (basis (Sum.inl s)))).topologicalClosure := by
  let C := (Submodule.span ℝ (Set.range fun s : Node =>
    operator (basis (Sum.inl s)))).topologicalClosure
  by_contra hx
  obtain ⟨g, c, hg, hcx⟩ :=
    geometric_hahn_banach_closed_point (C.convex) (show IsClosed (C : Set ProductSpace) from isClosed_closure) hx
  have hzero (y : ProductSpace) (hy : y ∈ C) : g y = 0 := by
    by_contra hne
    have hh := hg ((c / g y) • y) (C.smul_mem _ hy)
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hne] at hh
    exact lt_irrefl _ hh
  have hnode (s : Node) : g (operator (basis (Sum.inl s))) = 0 :=
    hzero _ (subset_closure (Submodule.subset_span ⟨s, rfl⟩))
  have hbranch (i : Branch) : g (operator (basis (Sum.inr i))) = 0 := by
    have h : ∀ d, g (operator (probe i d)) = 0 := by
      intro d
      rw [probe, map_smul, map_smul, hnode, smul_zero]
    exact (tendsto_nhds_unique (by simpa only [h] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)))
      (probe_weak_limit i g)).symm
  have hpull : pull operator g = 0 := by
    ext z
    rw [← inner_basis, real_inner_comm, inner_pull]
    cases z with
    | inl s => simpa using hnode s
    | inr i => simpa using hbranch i
  have hxzero : g (operator x) = 0 := by rw [← inner_pull, hpull]; simp
  have hcpos : 0 < c := by simpa using hg 0 C.zero_mem
  linarith

private theorem covariance_separable :
    SeparableSpace (operator.comp (pull operator)).toLinearMap.range := by
  let R := (operator.comp (pull operator)).toLinearMap.range
  let v : Node → R := fun s => ⟨operator (basis (Sum.inl s)), ⟨nodeEval s, by
    change operator (pull operator (nodeEval s)) = _
    rw [pull_nodeEval]⟩⟩
  let S := Submodule.span ℝ (Set.range v)
  have hS : IsSeparable (S : Set R) := (Set.countable_range v).isSeparable.span
  have himage : (↑) '' (S : Set R) = (Submodule.span ℝ (Set.range fun s : Node =>
      operator (basis (Sum.inl s))) : Set ProductSpace) := by
    change (S.map R.subtype : Set ProductSpace) = _
    rw [Submodule.map_span, ← Set.range_comp]
    rfl
  have hd : Dense (S : Set R) := by
    intro z
    rw [closure_subtype, himage]
    obtain ⟨f, hf⟩ := z.property
    change operator (pull operator f) = (z : ProductSpace) at hf
    rw [← hf]
    exact node_span_dense_in_range _
  exact (hd.isSeparable_iff.mp hS)

private theorem branch_uncountable : Uncountable Branch := by
  rw [uncountable_iff_forall_not_surjective]
  intro f hf
  obtain ⟨n, hn⟩ := hf (fun j => !(f j j))
  have he := congrFun hn n
  cases h : f n n <;> simp [h] at he

end Mo156318

open Mo156318 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_156318.main) := by
  intro h
  let : MeasurableSpace ProductSpace := borel ProductSpace
  let : BorelSpace ProductSpace := ⟨rfl⟩
  let : Uncountable Branch := branch_uncountable
  obtain ⟨P, hp, hcov⟩ := h ProductSpace (operator.comp (pull operator))
    (covariance_pull operator) covariance_separable
  let : IsProbabilityMeasure P := hp
  apply noCovariance_of_blocks operator operator_pull_dense (fun i => basis (Sum.inr i))
    (fun i hi => by have := norm_basis (Sum.inr i : Node ⊕ Branch); simp [hi] at this) blockEval
    (fun s x => lp_tendsto_zero (x.2 s)) ?_ P hcov
  intro s
  simpa only [pull_blockEval, row, add_sub_cancel_left] using tail_tendsto_zero s
