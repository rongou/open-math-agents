import OMAStatements.S_mo_209527

/- Credit: @bigdegenenergy. -/

namespace OMA.R_mo_209527_R1

open OMA.S_mo_209527
open scoped RealInnerProductSpace
open Set Filter Topology

/-- Two-point orbit case, expressed using the four distances from the endpoints
 to the midpoint and its image. Pseudodistances allow coinciding labels when
 this configuration is pulled back to a four-element set. -/
def H1 : Prop :=
  ∀ {M : Type} [PseudoMetricSpace M] (p p' m m' : M) (C : ℝ),
    1 / 2 ≤ C →
    dist p m = dist p p' / 2 → dist p' m = dist p p' / 2 →
    dist p m' = dist p' m → dist p' m' = dist p m →
    dist m m' ^ 2 ≤ (dist p m' ^ 2 + dist p' m' ^ 2) / 2 - dist p p' ^ 2 / 4 →
    dist m m' = 0 ∧ dist m p = dist p p' / 2 ∧ dist m p ≤ C * dist p p'

/-- Euclidean angular estimate for the remaining geometric branch. The vector
 from a nearest fixed point is nonacute to each weight fixed by the germ map.
 Only the Gram matrix on weights, rather than a global Weyl action, is needed. -/
def H2 : Prop :=
  ∀ {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {r : ℕ} (a b y : Fin r → V) (O : Fin r → Set V) (c : Fin r → ℝ),
    (∀ i, ‖a i‖ ^ 2 ∈ ([2,4,6] : List ℝ)) →
    (∀ i j, ⟪b i, a j⟫ = if i = j then ‖a j‖ ^ 2 / 2 else 0) →
    (∀ j, (O j).Finite) →
    (∀ j z, z ∈ O j → (∀ i, 0 ≤ ⟪z, a i⟫) → z = b j) →
    (∀ j z, z ∈ O j → ∀ i, ∃ k : ℤ,
      ⟪z, a i⟫ = (k : ℝ) * (‖a i‖ ^ 2 / 2) ∧ z - (k : ℝ) • a i ∈ O j) →
    (∀ i, y i ∈ O i) → (∀ i j, ⟪y i, y j⟫ = ⟪b i, b j⟫) → (∀ i, 0 ≤ c i) →
    (∀ i, y i = b i → ⟪∑ j, c j • b j, b i⟫ ≤ 0) →
    ‖∑ i, c i • b i‖ ≤ weightConstant b * ‖∑ i, (c i • b i - c i • y i)‖

/-- Numerical contribution of the weight table, independent of the action. -/
def H3 : Prop :=
  ∀ (r : ℕ) (s : Fin r → ℝ),
    (∀ i, weightTable r (s i)) → Real.sqrt ((∑ i, s i) / 2) ≤ bound r

/-- A parity character trivial on the integral subgroup detects a compact
 class. Its kernel also contains every conjugate of the integral subgroup. -/
def H4 : Prop :=
  ∃ χ : P →* Multiplicative (ZMod 2),
    (∀ k ∈ K, χ k = 1) ∧ ∃ x : P, compactElement x ∧ χ x ≠ 1

theorem midpoint_special_case : H1 := by
  intro M _ p p' m m' C hC hm₁ hm₂ hswap₁ hswap₂ hcn
  rw [hswap₁, hswap₂, hm₁, hm₂] at hcn
  have hsq : dist m m' ^ 2 ≤ 0 := by nlinarith only [hcn]
  have hz : dist m m' = 0 := by
    by_contra hne
    exact (not_lt_of_ge hsq) (sq_pos_of_ne_zero hne)
  have hhalf : dist m p = dist p p' / 2 := (dist_comm m p).trans hm₁
  refine ⟨hz, hhalf, ?_⟩
  calc
    dist m p = (1 / 2) * dist p p' := by rw [hhalf]; ring
    _ ≤ C * dist p p' := mul_le_mul_of_nonneg_right hC dist_nonneg

theorem weight_ge_half {G B E : Type*} [Group G] [MetricSpace B] [MulAction G B]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {r : ℕ} (A : Geometry G B E r)
    (hr : 0 < r) : (1 : ℝ) / 2 ≤ weightConstant A.b := by
  let i : Fin r := ⟨0, hr⟩
  have hlen : 2 ≤ ‖A.a i‖ ^ 2 := by
    have h := A.len i
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h <;> rw [h] <;> norm_num
  have ha : 0 < ‖A.a i‖ := by
    by_contra! h
    have hz := le_antisymm h (norm_nonneg (A.a i))
    rw [hz] at hlen
    norm_num at hlen
  have hd := A.dual i i
  rw [if_pos rfl] at hd
  have hcs := real_inner_le_norm (A.b i) (A.a i)
  rw [hd] at hcs
  have hal : ‖A.a i‖ / 2 ≤ ‖A.b i‖ := by
    apply (mul_le_mul_iff_left₀ ha).mp
    nlinarith only [hcs]
  have hb : (1 : ℝ) / 2 ≤ ‖A.b i‖ ^ 2 := by
    have hs := pow_le_pow_left₀ (show 0 ≤ ‖A.a i‖ / 2 by positivity) hal 2
    nlinarith only [hlen, hs]
  have hsum : ‖A.b i‖ ^ 2 ≤ ∑ j, ‖A.b j‖ ^ 2 :=
    Finset.single_le_sum (f := fun j : Fin r => ‖A.b j‖ ^ 2)
      (fun j _ => sq_nonneg ‖A.b j‖) (Finset.mem_univ i)
  unfold weightConstant
  apply Real.le_sqrt_of_sq_le
  linarith only [hb, hsum]

theorem apply_midpoint_case (h1 : H1) {G B E : Type*} [Group G] [MetricSpace B]
    [MulAction G B] [NormedAddCommGroup E] [InnerProductSpace ℝ E] {r : ℕ}
    (A : Geometry G B E r) (hr : 0 < r) (x : G) (hi : Isometry (fun p : B => x • p))
    (p : B) (hp : x • (x • p) = p) :
    ∃ q : B, x • q = q ∧ dist p (x • p) / 2 ≤ dist q p ∧
      dist q p ≤ weightConstant A.b * dist p (x • p) := by
  obtain ⟨q, hm⟩ := A.midpoint p (x • p)
  have hd (z w : B) : dist (x • z) (x • w) = dist z w := hi.dist_eq z w
  have hs₁ : dist p (x • q) = dist (x • p) q := by
    nth_rw 1 [← hp]
    exact hd _ _
  have hs₂ : dist (x • p) (x • q) = dist p q := hd _ _
  let labels : Fin 4 → B := ![p, x • p, q, x • q]
  letI : PseudoMetricSpace (Fin 4) := PseudoMetricSpace.induced labels inferInstance
  have ht : dist q (x • q) = 0 ∧ dist q p = dist p (x • p) / 2 ∧
      dist q p ≤ weightConstant A.b * dist p (x • p) :=
    h1 (0 : Fin 4) 1 2 3 (weightConstant A.b) (weight_ge_half A hr)
      hm.1 hm.2 hs₁ hs₂ (A.cn _ _ _ hm _)
  exact ⟨q, (dist_eq_zero.mp ht.1).symm, ht.2.1.ge, ht.2.2⟩

/-- The midpoint inequality makes every minimizing sequence Cauchy. -/
theorem exists_metric_minimum {B : Type*} [MetricSpace B] [CompleteSpace B]
    {s : Set B} (hs : IsClosed s) (hne : s.Nonempty) (F : B → ℝ)
    (hb : BddBelow (F '' s)) (hclosed : ∀ c, IsClosed {z | F z ≤ c})
    (hstrong : ∀ a ∈ s, ∀ b ∈ s, ∃ m ∈ s,
      F m ≤ (F a + F b) / 2 - dist a b ^ 2 / 4) :
    ∃ q ∈ s, ∀ z ∈ s, F q ≤ F z := by
  classical
  let I := sInf (F '' s)
  let e : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have he : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hlo : ∀ z ∈ s, I ≤ F z := fun z hz => csInf_le hb ⟨z, hz, rfl⟩
  have happ (n : ℕ) : ∃ z ∈ s, F z < I + e n := by
    have hepos : 0 < e n := by dsimp [e]; positivity
    obtain ⟨_, ⟨z, hz, rfl⟩, hlt⟩ :=
      exists_lt_of_csInf_lt (hne.image F) (show I < I + e n by linarith only [hepos])
    exact ⟨z, hz, hlt⟩
  choose z hzs hzI using happ
  have hc : CauchySeq z := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    have hε' : 0 < ε ^ 2 / 4 := by positivity
    obtain ⟨N, hN⟩ := eventually_atTop.mp (he.eventually_lt_const hε')
    refine ⟨N, fun i hi j hj => ?_⟩
    obtain ⟨m, hm, hmid⟩ := hstrong (z i) (hzs i) (z j) (hzs j)
    have hsquare : dist (z i) (z j) ^ 2 < ε ^ 2 := by
      linarith only [hlo m hm, hmid, hzI i, hzI j, hN i hi, hN j hj]
    exact lt_of_not_ge fun hge => (not_le_of_gt hsquare) (pow_le_pow_left₀ hε.le hge 2)
  obtain ⟨q, hq⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨q, hs.mem_of_tendsto hq (Eventually.of_forall hzs), fun w hw => ?_⟩
  suffices hqI : F q ≤ I from hqI.trans (hlo w hw)
  apply le_of_forall_pos_le_add
  intro ε hε
  apply (hclosed (I + ε)).mem_of_tendsto hq
  filter_upwards [he.eventually_lt_const hε] with n hn
  exact (hzI n).le.trans (by linarith only [hn])

/-- The circumcenter of a bounded cyclic orbit supplies a fixed point. Applying
 the same minimization argument to its closed fixed set gives a nearest one. -/
theorem nearest_fixed_point {G B E : Type*} [Group G] [TopologicalSpace G]
    [MetricSpace B] [CompleteSpace B] [MulAction G B] [ContinuousSMul G B]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {r : ℕ} (A : Geometry G B E r)
    (x : G) (hi : Isometry (fun p : B => x • p)) (hc : compactElement x) (p : B) :
    ∃ q : B, x • q = q ∧ ∀ z : B, x • z = z → dist q p ≤ dist z p := by
  obtain ⟨H, hH, hpow⟩ := hc
  let R : B → ℝ := fun z => ⨆ n : ℤ, dist ((x ^ n) • p) z ^ 2
  have hb (z : B) : BddAbove (Set.range (fun n : ℤ => dist ((x ^ n) • p) z ^ 2)) := by
    have hcomp := hH.image
      (show Continuous (fun g : G => dist (g • p) z ^ 2) from
        ((continuous_id.smul continuous_const).dist continuous_const).pow 2)
    exact hcomp.bddAbove.mono (by rintro _ ⟨n, rfl⟩; exact ⟨x ^ n, hpow n, rfl⟩)
  have hR (z : B) (n : ℤ) : dist ((x ^ n) • p) z ^ 2 ≤ R z := le_ciSup (hb z) n
  have hRlower : BddBelow (R '' (Set.univ : Set B)) :=
    ⟨0, by rintro _ ⟨z, -, rfl⟩; exact (sq_nonneg _).trans (hR z 0)⟩
  have hRclosed (c : ℝ) : IsClosed {z | R z ≤ c} := by
    have heq : {z | R z ≤ c} = ⋂ n : ℤ, {z | dist ((x ^ n) • p) z ^ 2 ≤ c} := by
      ext z
      simp only [mem_setOf_eq, mem_iInter]
      exact ⟨fun hz n => (hR z n).trans hz, fun hz => ciSup_le hz⟩
    rw [heq]
    exact isClosed_iInter fun n => isClosed_le ((continuous_const.dist continuous_id).pow 2)
      continuous_const
  have hRm {a b m : B} (hm : mid a b m) :
      R m ≤ (R a + R b) / 2 - dist a b ^ 2 / 4 := by
    apply ciSup_le
    intro n
    have hcn := A.cn a b m hm ((x ^ n) • p)
    rw [dist_comm m, dist_comm a, dist_comm b ((x ^ n) • p)] at hcn
    linarith only [hcn, hR a n, hR b n]
  obtain ⟨o, -, ho⟩ := exists_metric_minimum isClosed_univ ⟨p, mem_univ p⟩ R hRlower
    hRclosed (by
      intro a _ b _
      obtain ⟨m, hm⟩ := A.midpoint a b
      exact ⟨m, mem_univ m, hRm hm⟩)
  have hshift (n : ℤ) (z : B) :
      dist ((x ^ n) • p) (x • z) = dist ((x ^ (n - 1)) • p) z := by
    have hmul : x * x ^ (n - 1) = x ^ n := by
      rw [← zpow_one_add]; congr 1 <;> omega
    rw [← hmul, mul_smul]
    exact hi.dist_eq _ _
  have hRo : R (x • o) ≤ R o := by
    apply ciSup_le
    intro n
    rw [hshift]
    exact hR o (n - 1)
  obtain ⟨m, hm⟩ := A.midpoint o (x • o)
  have hzero : dist o (x • o) ^ 2 ≤ 0 := by
    linarith only [ho m (mem_univ m), hRm hm, hRo]
  have hfix : x • o = o := by
    apply (dist_eq_zero.mp _).symm
    by_contra hne
    exact (not_lt_of_ge hzero) (sq_pos_of_ne_zero hne)
  let s : Set B := {z | x • z = z}
  have hs : IsClosed s := isClosed_eq hi.continuous continuous_id
  have hmid : ∀ a ∈ s, ∀ b ∈ s, ∃ m ∈ s,
      dist m p ^ 2 ≤ (dist a p ^ 2 + dist b p ^ 2) / 2 - dist a b ^ 2 / 4 := by
    intro a ha b hb'
    change x • a = a at ha
    change x • b = b at hb'
    obtain ⟨u, hu⟩ := A.midpoint a b
    have hd (z w : B) : dist (x • z) (x • w) = dist z w := hi.dist_eq z w
    have hu' : mid a b (x • u) :=
      ⟨by simpa only [ha] using (hd a u).trans hu.1,
       by simpa only [hb'] using (hd b u).trans hu.2⟩
    have hcn := A.cn a b u hu (x • u)
    rw [hu'.1, hu'.2] at hcn
    have hz : dist u (x • u) ^ 2 ≤ 0 := by nlinarith only [hcn]
    have hzu : dist u (x • u) = 0 := by
      by_contra hne
      exact (not_lt_of_ge hz) (sq_pos_of_ne_zero hne)
    exact ⟨u, (dist_eq_zero.mp hzu).symm, A.cn a b u hu p⟩
  obtain ⟨q, hq, hnear⟩ := exists_metric_minimum hs ⟨o, hfix⟩ (fun z => dist z p ^ 2)
    ⟨0, by rintro _ ⟨z, -, rfl⟩; exact sq_nonneg _⟩
    (fun c => isClosed_le ((continuous_id.dist continuous_const).pow 2) continuous_const) hmid
  exact ⟨q, hq, fun z hz => le_of_not_gt fun hgt =>
    (not_lt_of_ge (hnear z hz)) (pow_lt_pow_left₀ hgt dist_nonneg (by decide))⟩

/-- Only finitely many Euclidean vectors enter the angle calculation, so it
 can be posed in an ordinary finite-dimensional Euclidean coordinate space. -/
theorem apply_angular_estimate (h2 : H2) {G B E : Type*} [Group G] [MetricSpace B]
    [MulAction G B] [NormedAddCommGroup E] [InnerProductSpace ℝ E] {r : ℕ}
    (A : Geometry G B E r) (w : E ≃ₗᵢ[ℝ] E) (c : Fin r → ℝ)
    (hw : ∀ i, w (A.b i) ∈ A.orbit i) (hc : ∀ i, 0 ≤ c i)
    (hn : ∀ i, w (A.b i) = A.b i → ⟪∑ j, c j • A.b j, A.b i⟫ ≤ 0) :
    ‖∑ i, c i • A.b i‖ ≤ weightConstant A.b * ‖∑ i, c i • A.b i - w (∑ i, c i • A.b i)‖ := by
  classical
  let T := range A.a ∪ range A.b ∪ ⋃ i, A.orbit i
  have hT : T.Finite := ((finite_range A.a).union (finite_range A.b)).union
    (finite_iUnion A.finiteOrbit)
  let S := Submodule.span ℝ T
  letI : FiniteDimensional ℝ S := FiniteDimensional.span_of_finite ℝ hT
  let e := (stdOrthonormalBasis ℝ S).repr
  let f := S.subtypeₗᵢ.comp e.symm.toLinearIsometry
  let a (i : Fin r) := e ⟨A.a i, Submodule.subset_span (Or.inl (Or.inl (mem_range_self i)))⟩
  let b (i : Fin r) := e ⟨A.b i, Submodule.subset_span (Or.inl (Or.inr (mem_range_self i)))⟩
  let y (i : Fin r) := e ⟨w (A.b i), Submodule.subset_span (Or.inr (mem_iUnion.mpr ⟨i, hw i⟩))⟩
  let O (i : Fin r) := f ⁻¹' A.orbit i
  have ha (i : Fin r) : f (a i) = A.a i := by simp [f, a]
  have hb (i : Fin r) : f (b i) = A.b i := by simp [f, b]
  have hy (i : Fin r) : f (y i) = w (A.b i) := by simp [f, y]
  have hlen (i : Fin r) : ‖a i‖ ^ 2 ∈ ([2,4,6] : List ℝ) := by
    rw [← f.norm_map (a i), ha]
    exact A.len i
  have hdual (i j : Fin r) : ⟪b i, a j⟫ = if i = j then ‖a j‖ ^ 2 / 2 else 0 := by
    simpa only [f.inner_map_map, f.norm_map] using
      (show ⟪f (b i), f (a j)⟫ = if i = j then ‖f (a j)‖ ^ 2 / 2 else 0 by
        rw [ha, hb]; exact A.dual i j)
  have hdom (j : Fin r) (z : _) (hz : z ∈ O j) (hnn : ∀ i, 0 ≤ ⟪z, a i⟫) : z = b j := by
    apply f.injective
    rw [hb]
    apply A.dominant j _ hz
    intro i
    rw [← ha i, f.inner_map_map]
    exact hnn i
  have H := h2 a b y O c hlen hdual
    (fun i => (A.finiteOrbit i).preimage f.injective.injOn) hdom
    (by
      intro j z hz i
      obtain ⟨k, hk, hmem⟩ := A.reflection j (f z) (show f z ∈ A.orbit j from hz) i
      refine ⟨k, ?_, ?_⟩
      · simpa only [f.inner_map_map, f.norm_map] using
          (show ⟪f z, f (a i)⟫ = (k : ℝ) * (‖f (a i)‖ ^ 2 / 2) by rw [ha]; exact hk)
      · change f (z - (k : ℝ) • a i) ∈ A.orbit j
        simpa only [map_sub, map_smul, ha] using hmem)
    (fun i => show f (y i) ∈ A.orbit i by rw [hy]; exact hw i)
    (by
      intro i j
      rw [← f.inner_map_map (y i) (y j), ← f.inner_map_map (b i) (b j)]
      simp only [hy, hb, LinearIsometryEquiv.inner_map_map]) hc
    (by
      intro i hi
      have heq : w (A.b i) = A.b i := by simpa only [hy, hb] using congrArg f hi
      rw [← f.inner_map_map, map_sum]
      simpa only [map_smul, hb] using hn i heq)
  have hweight : weightConstant b = weightConstant A.b := by
    unfold weightConstant
    congr 2
    apply Finset.sum_congr rfl
    intro i _
    rw [← f.norm_map (b i), hb]
  rw [hweight, ← f.norm_map (∑ i, c i • b i), ← f.norm_map (∑ i, (c i • b i - c i • y i))] at H
  simpa only [map_sum, map_sub, map_smul, hb, hy, Finset.sum_sub_distrib] using H

/-- Near the projection, fixed chamber rays constrain the initial direction;
 comparison transfers a lower bound on displacement from germs to endpoints. -/
theorem angular_to_displacement (h2 : H2) {G B E : Type*} [Group G] [MetricSpace B]
    [MulAction G B] [NormedAddCommGroup E] [InnerProductSpace ℝ E] {r : ℕ}
    (A : Geometry G B E r) (x : G) (hi : Isometry (fun p : B => x • p))
    (p q : B) (hq : x • q = q) (hn : ∀ z : B, x • z = z → dist q p ≤ dist z p) :
    dist q p ≤ weightConstant A.b * dist p (x • p) := by
  classical
  obtain ⟨f, hf, hf0, c, hc, hfp⟩ := A.cover q p
  let v := ∑ i, c i • A.b i
  change f v = p at hfp
  have fi := A.iso f hf
  obtain ⟨u, w, ui, hw, hg⟩ := A.germs f hf (fun z => x • f z) (A.act x f hf)
    (by rw [hf0, hq])
  have hnv (i : Fin r) (hwi : w (A.b i) = A.b i) : ⟪v, A.b i⟫ ≤ 0 := by
    by_contra! hp
    obtain ⟨δ, hδ, hδg⟩ := hg (fun j => if j = i then 1 else 0) (by intro j; split <;> norm_num)
    have hsum : (∑ j, (if j = i then (1 : ℝ) else 0) • A.b j) = A.b i := by
      simp [ite_smul]
    let t := min δ (⟪v, A.b i⟫ / (‖A.b i‖ ^ 2 + 1))
    have ht : 0 < t := lt_min hδ (div_pos hp (by positivity))
    have htδ : t ≤ δ := min_le_left _ _
    have hle : t * (‖A.b i‖ ^ 2 + 1) ≤ ⟪v, A.b i⟫ :=
      (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    obtain ⟨hleft, hright⟩ := hδg t ht htδ
    rw [hsum] at hleft hright
    rw [map_smul, hwi, ← hleft] at hright
    have hdist : ‖v‖ ≤ ‖v - t • A.b i‖ := by
      have hnear := hn _ hright
      rw [← hf0, ← hfp, fi.dist_eq, fi.dist_eq, dist_zero_left, dist_comm (t • A.b i) v,
        dist_eq_norm] at hnear
      exact hnear
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hdist 2
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos ht] at hsq
    have hm := mul_le_mul_of_nonneg_left hle ht.le
    have hpos := mul_pos ht hp
    nlinarith only [hsq, hm, hpos, sq_nonneg t]
  have hang := apply_angular_estimate h2 A w c hw hc hnv
  obtain ⟨δ, hδ, hδg⟩ := hg c hc
  let t := min 1 δ
  have ht : 0 < t := lt_min (by norm_num) hδ
  have ht1 : t ≤ 1 := min_le_left _ _
  obtain ⟨hf', hx'⟩ := hδg t ht (min_le_right _ _)
  change f (t • v) = u (t • v) at hf'
  change x • f (t • v) = u (w (t • v)) at hx'
  have hd (a b : B) : dist (x • a) (x • b) = dist a b := hi.dist_eq a b
  have hs₁ : dist q (f (t • v)) = t * dist q p := by
    rw [← hf0, ← hfp, fi.dist_eq, fi.dist_eq, dist_zero_left, dist_zero_left, norm_smul,
      Real.norm_eq_abs, abs_of_pos ht]
  have hs₂ : dist (f (t • v)) p = (1 - t) * dist q p := by
    rw [← hf0, ← hfp, fi.dist_eq, fi.dist_eq, dist_zero_left, dist_eq_norm]
    have hv : t • v - v = (t - 1) • v := by rw [sub_smul, one_smul]
    rw [hv, norm_smul, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr ht1)]
    ring
  have hs₃ : dist q (x • f (t • v)) = t * dist q (x • p) := by
    simpa only [hq, hd] using
      (show dist (x • q) (x • f (t • v)) = t * dist (x • q) (x • p) by
        rw [hd, hd]; exact hs₁)
  have hs₄ : dist (x • f (t • v)) (x • p) = (1 - t) * dist q (x • p) := by
    rw [hd, ← hq, hd]
    exact hs₂
  have hcmp := A.comparison q p (x • p) (f (t • v)) (x • f (t • v)) t ht.le ht1 hs₁ hs₂ hs₃ hs₄
  rw [hx', hf', ui.dist_eq, map_smul, dist_eq_norm, ← smul_sub, norm_smul,
    Real.norm_eq_abs, abs_of_pos ht] at hcmp
  have hu := (mul_le_mul_iff_right₀ ht).mp hcmp
  have hdqp : dist q p = ‖v‖ := by rw [← hf0, ← hfp, fi.dist_eq, dist_zero_left]
  rw [hdqp]
  exact hang.trans (mul_le_mul_of_nonneg_left hu (Real.sqrt_nonneg _))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_209527.main := by
  intro h1 h2 h3 h4
  constructor
  · intro G B E _ _ _ _ _ _ _ _ r A hi
    refine ⟨h3 r (fun i => ‖A.b i‖ ^ 2), ?_⟩
    intro x hx p p' hp'
    subst p'
    by_cases hr : 0 < r
    · by_cases hp : x • (x • p) = p
      · exact apply_midpoint_case h1 A hr x (hi x) p hp
      · obtain ⟨q, hq, hn⟩ := nearest_fixed_point A x (hi x) hx p
        have hu := angular_to_displacement h2 A x (hi x) p q hq hn
        have hdist : dist q (x • p) = dist q p := by
          have h := (hi x).dist_eq q p
          change dist (x • q) (x • p) = dist q p at h
          simpa only [hq] using h
        have htri := dist_triangle p q (x • p)
        rw [hdist, dist_comm p q] at htri
        exact ⟨q, hq, by linarith only [htri], hu⟩
    · have hr0 : r = 0 := Nat.eq_zero_of_not_pos hr
      subst r
      obtain ⟨f, _, hf, c, _, hxp⟩ := A.cover p (x • p)
      have hz : (∑ i, c i • A.b i) = 0 := Finset.sum_of_isEmpty _
      rw [hz, hf] at hxp
      exact ⟨p, hxp.symm, by simp [← hxp], by simp [← hxp]⟩
  · obtain ⟨χ, hK, x, hx, hχ⟩ := h4
    refine ⟨x, x, ⟨1, K.one_mem, 1, K.one_mem, by simp⟩, hx, ?_⟩
    intro y hy
    apply hχ
    have hh := hK (y⁻¹ * x * y) hy
    rw [map_mul, map_mul, map_inv] at hh
    calc
      χ x = χ y * ((χ y)⁻¹ * χ x * χ y) * (χ y)⁻¹ := by group
      _ = 1 := by rw [hh]; simp

end OMA.R_mo_209527_R1
