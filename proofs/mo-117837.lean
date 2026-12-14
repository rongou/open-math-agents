import OMAStatements.S_mo_117837

/- References:
Fred Dashiell, Uniform closure of subspaces of Baire class 1, 2013, https://mathoverflow.net/questions/117837
René Baire, Sur les fonctions de variables réelles, 1899, https://www.e-rara.ch/zut/content/titleinfo/5913222
-/

open Filter Topology Set

namespace OMA.Mo117837

private abbrev L1 := lp (fun _ : ℕ => ℝ) 1

private def bitSign (b : Bool) : ℝ := if b then 1 else -1

@[simp] private lemma abs_bitSign (b : Bool) : |bitSign b| = 1 := by
  cases b <;> norm_num [bitSign]

private lemma bitSign_abs (r : ℝ) : bitSign (decide (0 ≤ r)) * r = |r| := by
  by_cases h : 0 ≤ r
  · simp [bitSign, h, abs_of_nonneg h]
  · simp [bitSign, h, abs_of_neg (lt_of_not_ge h)]

private lemma l1_norm (x : L1) : ‖x‖ = ∑' i, |x i| := by
  simpa [Real.norm_eq_abs] using lp.norm_eq_tsum_rpow (p := 1) (by norm_num) x

private lemma l1_summable (x : L1) : Summable (fun i => |x i|) := by
  simpa [Real.norm_eq_abs] using (lp.memℓp x).summable (p := 1) (by norm_num)

private noncomputable def signedSum (x : L1) (s : ℕ → Bool) : ℝ :=
  ∑' i, bitSign (s i) * x i

private lemma signedSummable (x : L1) (s : ℕ → Bool) :
    Summable (fun i => bitSign (s i) * x i) := by
  refine (l1_summable x).of_norm_bounded ?_
  intro i
  simp [Real.norm_eq_abs]

private lemma continuous_signedSum (x : L1) : Continuous (signedSum x) := by
  refine continuous_tsum (fun i => ?_) (l1_summable x) (fun i s => ?_)
  · exact ((continuous_of_discreteTopology : Continuous bitSign).comp (continuous_apply i)).mul
      continuous_const
  · simp [Real.norm_eq_abs]

private lemma signedSum_sub (x : L1) (s t : ℕ → Bool) (J : Finset ℕ)
    (h : ∀ i ∉ J, s i = t i) :
    signedSum x s - signedSum x t = ∑ i ∈ J, (bitSign (s i) * x i - bitSign (t i) * x i) := by
  unfold signedSum
  rw [← (signedSummable x s).tsum_sub (signedSummable x t)]
  exact tsum_eq_sum (fun i hi => by rw [h i hi, sub_self])

private lemma norm_tendsto_zero_of_signs (x : ℕ → L1)
    (h : ∀ s, Tendsto (fun n => signedSum (x n) s) atTop (𝓝 0)) :
    Tendsto (fun n => ‖x n‖) atTop (𝓝 0) := by
  classical
  have hcoord (i : ℕ) : Tendsto (fun n => x n i) atTop (𝓝 0) := by
    let s : ℕ → Bool := fun _ => true
    let t : ℕ → Bool := fun j => if j = i then false else true
    have he (n : ℕ) : signedSum (x n) s - signedSum (x n) t = 2 * x n i := by
      rw [signedSum_sub (x n) s t {i} (by
        intro j hj
        have hji : j ≠ i := by simpa using hj
        simp [s, t, hji])]
      simp [s, t, bitSign] <;> ring
    have ht := (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul ((h s).sub (h t))
    simpa [he] using ht
  -- Baire category gives an eventual bound on a cylinder with finitely many fixed coordinates.
  refine Metric.tendsto_nhds.2 (fun ε hε => ?_)
  let F (N : ℕ) : Set (ℕ → Bool) := ⋂ n : ℕ, ⋂ _ : N ≤ n,
    {s | |signedSum (x n) s| ≤ ε / 2}
  have hclosed (N : ℕ) : IsClosed (F N) :=
    isClosed_iInter fun n => isClosed_iInter fun _ =>
      isClosed_le (continuous_signedSum (x n)).abs continuous_const
  have hcover : ⋃ N, F N = univ := by
    apply eq_univ_of_forall
    intro s
    obtain ⟨N, hN⟩ := eventually_atTop.1
      (Metric.tendsto_nhds.1 (h s) (ε / 2) (by positivity))
    refine mem_iUnion.2 ⟨N, ?_⟩
    change s ∈ ⋂ n : ℕ, ⋂ _ : N ≤ n, {b | |signedSum (x n) b| ≤ ε / 2}
    refine mem_iInter.2 fun n => mem_iInter.2 fun hn => ?_
    simpa [Real.dist_eq] using (hN n hn).le
  obtain ⟨N, s, hs⟩ := nonempty_interior_of_iUnion_of_closed hclosed hcover
  obtain ⟨J, U, hU, hJU⟩ := isOpen_pi_iff.mp isOpen_interior s hs
  have hsmall : ∀ᶠ n in atTop, 2 * (∑ i ∈ J, |x n i|) < ε / 2 := by
    have ht : Tendsto (fun n => ∑ i ∈ J, |x n i|) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum J (fun i _ => (hcoord i).abs)
    have ht' : Tendsto (fun n => 2 * (∑ i ∈ J, |x n i|)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul ht
    filter_upwards [Metric.tendsto_nhds.1 ht' (ε / 2) (by positivity)] with n hn
    exact lt_of_le_of_lt (le_abs_self _) (by simpa [Real.dist_eq] using hn)
  filter_upwards [eventually_ge_atTop N, hsmall] with n hn hnsmall
  let b : ℕ → Bool := fun i => decide (0 ≤ x n i)
  let p : ℕ → Bool := fun i => if i ∈ J then s i else b i
  -- Patch a norm-attaining choice of signs into the cylinder.
  have hp : p ∈ F N := interior_subset <| hJU <| Set.mem_pi.2 (fun i hi => by
    change i ∈ J at hi
    simpa only [p, if_pos hi] using (hU i hi).2)
  have hbound : |signedSum (x n) p| ≤ ε / 2 :=
    mem_iInter.1 (mem_iInter.1 hp n) hn
  have hnorm : signedSum (x n) b = ‖x n‖ := by
    rw [signedSum, l1_norm]
    exact tsum_congr (fun i => bitSign_abs (x n i))
  have hdiff : signedSum (x n) b - signedSum (x n) p ≤ 2 * (∑ i ∈ J, |x n i|) := by
    rw [signedSum_sub (x n) b p J (fun i hi => by simp [p, hi]), Finset.mul_sum]
    refine Finset.sum_le_sum (fun i _ => ?_)
    calc
      bitSign (b i) * x n i - bitSign (p i) * x n i
          ≤ |bitSign (b i) * x n i| + |bitSign (p i) * x n i| := by
            linarith [le_abs_self (bitSign (b i) * x n i),
              neg_le_abs (bitSign (p i) * x n i)]
      _ = 2 * |x n i| := by simp [abs_mul, two_mul]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  linarith [le_abs_self (signedSum (x n) p)]

private abbrev FunctionSpace := C(unitInterval, ℝ)

private noncomputable def basisImage (T : L1 →ₗᵢ[ℝ] FunctionSpace) (i : ℕ) :
    FunctionSpace :=
  T (lp.single 1 i 1)

private lemma basis_abs_le (T : L1 →ₗᵢ[ℝ] FunctionSpace) (i : ℕ) (t : unitInterval) :
    |basisImage T i t| ≤ 1 := by
  have ht := ContinuousMap.norm_coe_le_norm (basisImage T i) t
  simpa [basisImage, lp.norm_single (by norm_num : (0 : ENNReal) < 1), Real.norm_eq_abs] using ht

private lemma eval_hasSum (T : L1 →ₗᵢ[ℝ] FunctionSpace) (x : L1) (t : unitInterval) :
    HasSum (fun i => x i * basisImage T i t) (T x t) := by
  let E := (ContinuousMap.evalCLM ℝ t).comp T.toContinuousLinearMap
  have h := E.hasSum (lp.hasSum_single (p := 1) (by norm_num) x)
  change HasSum (fun i => E (lp.single 1 i (x i))) (T x t) at h
  have he : (fun i => E (lp.single 1 i (x i))) = fun i => x i * basisImage T i t := by
    funext i
    have hsingle : lp.single (E := fun _ : ℕ => ℝ) 1 i (x i) =
        x i • lp.single (E := fun _ : ℕ => ℝ) 1 i 1 := by
      apply lp.ext
      funext j
      change lp.single (E := fun _ : ℕ => ℝ) 1 i (x i) j =
        (x i • lp.single (E := fun _ : ℕ => ℝ) 1 i 1 : L1) j
      rw [lp.coeFn_smul, Pi.smul_apply]
      by_cases hij : j = i
      · subst j
        simp [lp.single_apply_self]
      · rw [lp.single_apply_ne _ _ _ hij, lp.single_apply_ne _ _ _ hij, smul_zero]
    rw [hsingle, map_smul] <;> rfl
  rwa [he] at h

private lemma realize_signs (T : L1 →ₗᵢ[ℝ] FunctionSpace) (s : ℕ → Bool) :
    ∃ t : unitInterval, ∃ c : Bool, ∀ i, basisImage T i t = bitSign c * bitSign (s i) := by
  -- Positive weights make equality of the total absolute value force equality in every term.
  let w (i : ℕ) : ℝ := (1 / 2 : ℝ) ^ i
  have hw (i : ℕ) : 0 < w i := by dsimp [w]; positivity
  have hws : Summable w := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hxmem : Memℓp (fun i => bitSign (s i) * w i) 1 := by
    rw [memℓp_gen_iff (by norm_num)]
    simpa [Real.norm_eq_abs, abs_mul, fun i => abs_of_pos (hw i)] using hws
  let x : L1 := ⟨fun i => bitSign (s i) * w i, hxmem⟩
  have hx (i : ℕ) : x i = bitSign (s i) * w i := rfl
  have hnorm : ‖T x‖ = ∑' i, w i := by
    rw [T.norm_map, l1_norm]
    exact tsum_congr (fun i => by rw [hx, abs_mul, abs_bitSign, one_mul, abs_of_pos (hw i)])
  obtain ⟨t, -, ht⟩ := isCompact_univ.exists_isMaxOn
    (univ_nonempty : (univ : Set unitInterval).Nonempty) ((T x).continuous.abs.continuousOn)
  have hmax : ‖T x‖ = |T x t| := by
    apply le_antisymm
    · exact (ContinuousMap.norm_le _ (abs_nonneg _)).2
        (fun u => by simpa [Real.norm_eq_abs] using ht (mem_univ u))
    · simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm (T x) t
  let c : Bool := decide (0 ≤ T x t)
  refine ⟨t, c, fun i => ?_⟩
  let a (j : ℕ) : ℝ := x j * basisImage T j t
  have ha : HasSum a (T x t) := eval_hasSum T x t
  have hle (j : ℕ) : bitSign c * a j ≤ w j := by
    calc
      bitSign c * a j ≤ |bitSign c * a j| := le_abs_self _
      _ = w j * |basisImage T j t| := by
        simp [a, hx, abs_mul, abs_of_pos (hw j)]
      _ ≤ w j := by simpa using mul_le_mul_of_nonneg_left (basis_abs_le T j t) (hw j).le
  have hs := hws.sub (ha.summable.mul_left (bitSign c))
  have hz : (∑' j, (w j - bitSign c * a j)) = 0 := by
    rw [hws.tsum_sub (ha.summable.mul_left (bitSign c)), tsum_mul_left, ha.tsum_eq,
      show bitSign c * T x t = |T x t| from bitSign_abs _, ← hmax, hnorm, sub_self]
  have hi := hs.le_tsum i (fun j _ => sub_nonneg.mpr (hle j))
  rw [hz] at hi
  have heq : bitSign c * a i = w i := by linarith [hle i]
  have hm : bitSign c * bitSign (s i) * basisImage T i t = 1 := by
    apply mul_left_cancel₀ (hw i).ne'
    calc
      w i * (bitSign c * bitSign (s i) * basisImage T i t) = bitSign c * a i := by
        change w i * (bitSign c * bitSign (s i) * basisImage T i t) =
          bitSign c * (x i * basisImage T i t)
        rw [hx]
        ring
      _ = w i * 1 := by rw [heq, mul_one]
  cases hc : c <;> cases hsi : s i <;> norm_num [hc, hsi, bitSign] at hm ⊢ <;> linarith

private lemma signedSum_eq_eval (T : L1 →ₗᵢ[ℝ] FunctionSpace) (s : ℕ → Bool) :
    ∃ t : unitInterval, ∃ c : Bool, ∀ x : L1, signedSum x s = bitSign c * T x t := by
  obtain ⟨t, c, h⟩ := realize_signs T s
  refine ⟨t, c, fun x => ?_⟩
  have hh : (fun i => x i * basisImage T i t) = fun i => bitSign c * (bitSign (s i) * x i) := by
    funext i
    rw [h i]
    ring
  have he := (eval_hasSum T x t).tsum_eq
  rw [hh, tsum_mul_left, ← signedSum] at he
  cases c <;> simp [bitSign] at he ⊢ <;> linarith

private lemma cauchy_of_pointwise (T : L1 →ₗᵢ[ℝ] FunctionSpace) (u : ℕ → L1)
    (f : unitInterval → ℝ)
    (hu : ∀ t, Tendsto (fun n => T (u n) t) atTop (𝓝 (f t))) : CauchySeq u := by
  classical
  refine Metric.cauchySeq_iff.2 (fun ε hε => ?_)
  by_contra hn
  have hbad (N : ℕ) : ∃ a b : ℕ, N ≤ a ∧ N ≤ b ∧ ε ≤ dist (u a) (u b) := by
    by_contra hN
    exact hn ⟨N, fun a ha b hb => lt_of_not_ge fun h => hN ⟨a, b, ha, hb, h⟩⟩
  choose a b ha hb hab using hbad
  have h_atTop (j : ℕ → ℕ) (hj : ∀ n, n ≤ j n) : Tendsto j atTop atTop :=
    tendsto_atTop.2 fun n => (eventually_ge_atTop n).mono (fun k hk => hk.trans (hj k))
  have hzero (t : unitInterval) :
      Tendsto (fun n => T (u (a n) - u (b n)) t) atTop (𝓝 0) := by
    simpa [map_sub, ContinuousMap.sub_apply, Function.comp_def] using
      (((hu t).comp (h_atTop a ha)).sub ((hu t).comp (h_atTop b hb)))
  have hsign (s : ℕ → Bool) :
      Tendsto (fun n => signedSum (u (a n) - u (b n)) s) atTop (𝓝 0) := by
    obtain ⟨t, c, hc⟩ := signedSum_eq_eval T s
    simpa only [hc, mul_zero] using (tendsto_const_nhds (x := bitSign c)).mul (hzero t)
  have hnorm := norm_tendsto_zero_of_signs _ hsign
  obtain ⟨N, hN⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 hnorm ε hε)
  exact (not_lt_of_ge (hab N)) (by
    simpa [Real.dist_eq, dist_eq_norm, abs_of_nonneg (norm_nonneg _)] using hN N le_rfl)

private lemma pointwise_unique_limit (T : L1 →ₗᵢ[ℝ] FunctionSpace) (u : ℕ → L1)
    (f : unitInterval → ℝ)
    (hu : ∀ t, Tendsto (fun n => T (u n) t) atTop (𝓝 (f t))) :
    ∃ x : L1, ∀ t, T x t = f t := by
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete (cauchy_of_pointwise T u f hu)
  refine ⟨x, fun t => ?_⟩
  let E := (ContinuousMap.evalCLM ℝ t).comp T.toContinuousLinearMap
  exact tendsto_nhds_unique ((E.continuous.tendsto x).comp hx) (hu t)

theorem uniformly_closed (A : Submodule ℝ FunctionSpace)
    (hA : Nonempty (L1 ≃ₗᵢ[ℝ] A)) (g : ℕ → unitInterval → ℝ) (f : unitInterval → ℝ)
    (hg : ∀ k, g k ∈ OMA.S_mo_117837.B1 A) (hf : TendstoUniformly g f atTop) :
    f ∈ OMA.S_mo_117837.B1 A := by
  classical
  obtain ⟨e⟩ := hA
  let T : L1 →ₗᵢ[ℝ] FunctionSpace :=
    { toLinearMap := A.subtype.comp e.toLinearEquiv.toLinearMap
      norm_map' := fun x => e.norm_map x }
  have hpoint {p : unitInterval → ℝ} (hp : p ∈ OMA.S_mo_117837.B1 A) :
      ∃ x : L1, ∀ t, T x t = p t := by
    obtain ⟨v, hvA, hv⟩ := hp.2
    let u (n : ℕ) : L1 := e.symm ⟨v n, hvA n⟩
    have he (n : ℕ) : T (u n) = v n := by
      change (↑(e (e.symm ⟨v n, hvA n⟩)) : FunctionSpace) = v n
      rw [e.apply_symm_apply]
    exact pointwise_unique_limit T u p (fun t => by simpa only [he] using hv t)
  choose u hu using fun n => hpoint (hg n)
  obtain ⟨x, hx⟩ := pointwise_unique_limit T u f (fun t => by
    simpa only [hu] using hf.tendsto_at t)
  refine ⟨⟨‖T x‖, fun t => ?_⟩, fun _ => T x, fun _ => (e x).property, fun t => ?_⟩
  · rw [← hx t]
    simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm (T x) t
  · rw [← hx t]
    exact tendsto_const_nhds

end OMA.Mo117837

theorem OMA.solution : type_of% @OMA.S_mo_117837.main := by
  exact OMA.Mo117837.uniformly_closed
