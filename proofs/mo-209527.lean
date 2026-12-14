import OMAStatements.S_mo_209527

noncomputable section
open OMA.S_mo_209527 Filter Topology Matrix
open scoped RealInnerProductSpace
namespace FixedPoint

variable {B : Type*} [MetricSpace B] [CompleteSpace B]

/-- Minimize the squared enclosing radius with a closed midpoint-convex constraint. -/
lemma minimize (S D : Set B) (hc : IsClosed S) (hd : D.Nonempty)
    (hm : ∀ x ∈ S, ∀ y ∈ S, ∃ z ∈ S, ∀ p ∈ D,
      dist z p ^ 2 ≤ (dist x p ^ 2 + dist y p ^ 2) / 2 - dist x y ^ 2 / 4)
    (hb : ∃ x ∈ S, ∃ R : ℝ, ∀ p ∈ D, dist x p ^ 2 ≤ R) :
    ∃ z ∈ S, ∃ R : ℝ, (∀ p ∈ D, dist z p ^ 2 ≤ R) ∧
      (∀ y ∈ S, ∀ T : ℝ, (∀ p ∈ D, dist y p ^ 2 ≤ T) → R ≤ T) ∧
      ∀ y ∈ S, (∀ p ∈ D, dist y p ^ 2 ≤ R) → y = z := by
  let A := {R : ℝ | ∃ x ∈ S, ∀ p ∈ D, dist x p ^ 2 ≤ R}
  obtain ⟨p, hp⟩ := hd
  obtain ⟨x, hx, T, ht⟩ := hb
  have ha : A.Nonempty := ⟨T,x,hx,ht⟩
  have hl : BddBelow A := by
    refine ⟨0, ?_⟩
    rintro R ⟨y, _, hy⟩
    exact (sq_nonneg _).trans (hy p hp)
  have lower (y) (hy : y ∈ S) (R : ℝ) (hr : ∀ t ∈ D, dist y t ^ 2 ≤ R) :
      sInf A ≤ R := csInf_le hl ⟨y,hy,hr⟩
  have gap (y) (hy : y ∈ S) (R : ℝ) (hr : ∀ t ∈ D, dist y t ^ 2 ≤ R)
      (z) (hz : z ∈ S) (U : ℝ) (hu : ∀ t ∈ D, dist z t ^ 2 ≤ U) :
      sInf A ≤ (R+U)/2 - dist y z ^ 2/4 := by
    obtain ⟨m, hmem, h⟩ := hm y hy z hz
    apply lower m hmem
    intro t htd
    linarith [h t htd, hr t htd, hu t htd]
  obtain ⟨R, _, hlim, hR⟩ := exists_seq_tendsto_sInf ha hl
  change ∀ n, ∃ y ∈ S, ∀ t ∈ D, dist y t ^ 2 ≤ R n at hR
  choose y hy h using hR
  have hcy : CauchySeq y := by
    apply Metric.cauchySeq_iff.mpr
    intro ε he
    obtain ⟨N,hN⟩ := eventually_atTop.1 (hlim.eventually
      (gt_mem_nhds (show sInf A < sInf A + ε^2/4 by nlinarith)))
    refine ⟨N, fun i hi j hj => ?_⟩
    by_contra! hn
    nlinarith [gap _ (hy i) _ (h i) _ (hy j) _ (h j), hN i hi, hN j hj]
  obtain ⟨z,hz⟩ := cauchySeq_tendsto_of_complete hcy
  have hzs := hc.mem_of_tendsto hz (Eventually.of_forall hy)
  have best (t) (htd : t ∈ D) : dist z t ^ 2 ≤ sInf A :=
    le_of_tendsto_of_tendsto' ((hz.dist tendsto_const_nhds).pow 2) hlim
      (fun n => h n t htd)
  refine ⟨z,hzs,sInf A,best,lower,?_⟩
  intro u hu hub
  apply dist_eq_zero.mp
  nlinarith [gap _ hu _ hub _ hzs _ best, dist_nonneg (x := u) (y := z)]

variable {G E : Type*} [Group G] [TopologicalSpace G] [MulAction G B]
  [ContinuousSMul G B] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {r : ℕ} (A : Geometry G B E r)

include A in
lemma projection (hi : ∀ g : G, Isometry (fun p : B => g • p))
    (x : G) (hx : compactElement x) (p : B) :
    ∃ q : B, x • q = q ∧ ∀ y : B, x • y = y → dist q p ^ 2 ≤ dist y p ^ 2 := by
  obtain ⟨H,hH,hpow⟩ := hx
  have hX : x ∈ H := by simpa using hpow 1
  let D := (fun g : G => g • p) '' (H : Set G)
  have hd : D.Nonempty := ⟨x • p,x,hX,rfl⟩
  have hdc : IsCompact D := hH.image (by fun_prop)
  obtain ⟨T,hT⟩ := hdc.bddAbove_image
    (f := fun t => dist p t ^ 2) (by fun_prop)
  obtain ⟨z,_,R,hr,_,hu⟩ := minimize Set.univ D isClosed_univ hd
    (fun u _ v _ => by
      obtain ⟨m,h⟩ := A.midpoint u v
      exact ⟨m,trivial,fun t _ => A.cn u v m h t⟩)
    ⟨p,trivial,T,fun t ht => hT ⟨t,ht,rfl⟩⟩
  have hz : x • z = z := by
    apply hu _ trivial
    rintro _ ⟨g,hg,rfl⟩
    have h := hr _ ⟨x⁻¹*g,H.mul_mem (H.inv_mem hX) hg,rfl⟩
    change dist z ((x⁻¹*g) • p) ^ 2 ≤ R at h
    rw [← (hi x).dist_eq z ((x⁻¹*g) • p)] at h
    simpa [← mul_smul] using h
  let S := {y : B | x • y = y}
  have hs : IsClosed S := isClosed_eq (hi x).continuous continuous_id
  have hm (u) (hu : u ∈ S) (v) (hv : v ∈ S) :
      ∃ m ∈ S, ∀ t ∈ ({p} : Set B),
        dist m t ^ 2 ≤ (dist u t ^ 2 + dist v t ^ 2) / 2 - dist u v ^ 2 / 4 := by
    obtain ⟨m,h⟩ := A.midpoint u v
    refine ⟨m,?_,fun t _ => A.cn u v m h t⟩
    change x • u = u at hu
    change x • v = v at hv
    have e (a b : B) : dist (x • a) (x • b) = dist a b := (hi x).dist_eq a b
    have h1 := e u m
    have h2 := e v m
    rw [hu,h.1] at h1
    rw [hv,h.2] at h2
    have h3 := A.cn u v m h (x • m)
    rw [h1,h2] at h3
    change x • m = m
    symm
    apply dist_eq_zero.mp
    nlinarith [dist_nonneg (x := m) (y := x • m)]
  obtain ⟨q,hq,U,hU,hmin,_⟩ := minimize S {p} hs (Set.singleton_nonempty _) hm
    ⟨z,hz,dist z p ^ 2,by simp⟩
  exact ⟨q,hq,fun y hy => (hU p rfl).trans (hmin y hy _ (by simp))⟩


open GeneralLinearGroup

lemma integral_unit (u : ℤ_[2]ˣ) :
    ‖algebraMap ℤ_[2] ℚ_[2] (u : ℤ_[2])‖ = 1 := by
  have ht (v : ℤ_[2]ˣ) : ‖algebraMap ℤ_[2] ℚ_[2] (v : ℤ_[2])‖ ≤ 1 :=
    PadicInt.norm_le_one _
  apply le_antisymm (ht u)
  have h := mul_le_mul_of_nonneg_left (ht u⁻¹)
    (norm_nonneg (algebraMap ℤ_[2] ℚ_[2] (u : ℤ_[2])))
  rw [← norm_mul, ← map_mul, Units.mul_inv, map_one, norm_one, mul_one] at h
  exact h

/-- The class of the companion matrix of X² - 2 switches vertex types. -/
lemma uncovered :
    ∃ g x : P, (∃ k ∈ K, ∃ l ∈ K, x = k * g * l) ∧ compactElement x ∧
      ∀ y : P, y⁻¹ * x * y ∉ K := by
  let M : Matrix (Fin 2) (Fin 2) ℚ_[2] := !![0,2;1,0]
  have hm : M.det = -2 := by simp [M, Matrix.det_fin_two]
  let X := mkOfDetNeZero M (by rw [hm]; norm_num)
  have hsq : X ^ 2 ∈ Subgroup.center L := by
    rw [center_eq_range_scalar]
    refine ⟨Units.mk0 2 (by norm_num), Units.ext ?_⟩
    change Matrix.scalar (Fin 2) (2 : ℚ_[2]) = M ^ 2
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, pow_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.scalar_apply]
  have hfin : IsOfFinOrder (πL X) := by
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨2,by decide,?_⟩
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr hsq
  refine ⟨πL X,πL X,⟨1,K.one_mem,1,K.one_mem,by simp⟩,
    ⟨Subgroup.zpowers _,hfin.finite_zpowers.isCompact,fun n => Subgroup.mem_zpowers_iff.mpr ⟨n,rfl⟩⟩,?_⟩
  intro y hy
  obtain ⟨Y,rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center L) y
  obtain ⟨U,hu⟩ := hy
  change πL (GeneralLinearGroup.map (algebraMap ℤ_[2] ℚ_[2]) U) =
    (πL Y)⁻¹ * πL X * πL Y at hu
  rw [← map_inv, ← map_mul, ← map_mul] at hu
  have hcentral := QuotientGroup.eq.mp hu
  rw [center_eq_range_scalar] at hcentral
  obtain ⟨z,hz⟩ := hcentral
  have hd := congrArg GeneralLinearGroup.det (eq_inv_mul_iff_mul_eq.mp hz)
  rw [map_mul, GeneralLinearGroup.map_det, det_scalar, Fintype.card_fin, map_mul, map_mul, map_inv] at hd
  have hx : (GeneralLinearGroup.det X : ℚ_[2]) = -2 := hm
  rw [mul_comm _ (GeneralLinearGroup.det X), mul_assoc, inv_mul_cancel, mul_one] at hd
  have hh := congrArg (fun v : ℚ_[2]ˣ => ‖(v : ℚ_[2])‖) hd
  change ‖algebraMap ℤ_[2] ℚ_[2] (GeneralLinearGroup.det U : ℤ_[2]) * (z : ℚ_[2]) ^ 2‖ =
    ‖(GeneralLinearGroup.det X : ℚ_[2])‖ at hh
  rw [norm_mul, integral_unit, one_mul, norm_pow, hx, norm_neg,
    Padic.norm_eq_zpow_neg_valuation z.ne_zero] at hh
  have hp := Padic.norm_p (p := 2)
  norm_num at hp hh
  rw [hp] at hh
  have he : (2 : ℝ) ^ (-(z : ℚ_[2]).valuation * (2 : ℤ)) = 2 ^ (-1 : ℤ) := by
    rw [_root_.zpow_mul, _root_.zpow_neg_one]
    simpa using hh
  have := zpow_right_injective₀ (by norm_num : (0 : ℝ) < 2) (by norm_num) he
  omega


def cap (r : ℕ) : ℝ := if r = 1 then 1/2 else 8 * (r : ℝ)

lemma table_bound {d : ℝ} (ht : weightTable r d) : d ≤ cap r := by
  unfold cap
  rcases ht with ⟨n,k,hk,hkn,hn,h⟩ | h | h | h | h | h
  · have h1 : (k : ℝ) ≤ n := by exact_mod_cast hkn
    have h2 : (n : ℝ) ≤ r := by exact_mod_cast hn
    rcases h with h | ⟨hn',h|h|h⟩ | ⟨hn',h⟩
    · rw [h,div_le_iff₀ (by positivity)]
      split
      · have : k = 1 := by omega
        have : n = 1 := by omega
        norm_num [show k = 1 by omega, this]
      · nlinarith [mul_le_mul_of_nonneg_right (h1.trans h2)
          (show (0 : ℝ) ≤ n + 1 by positivity)]
    all_goals rw [if_neg (by omega)]; linarith
  all_goals
    obtain ⟨hr,hd⟩ := h
    rw [if_neg (by omega)]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    have hh : (2 : ℝ) ≤ r := by exact_mod_cast (show 2 ≤ r by omega)
    have hr' := Nat.cast_le (α := ℝ) |>.mpr hr
    push_cast at hr'
    grind

omit [CompleteSpace B] [TopologicalSpace G] [ContinuousSMul G B] in
/-- Raise a weight by simple reflections until it reaches the dominant
chamber. Maximize the sum of its pairings with the fundamental weights
among orbit points reachable by adding nonnegative integral root sums. -/
lemma raiseWeight (j : Fin r) (y : E) (hy : y ∈ A.orbit j) :
    ∃ m : Fin r → ℕ, A.b j - y = ∑ i, (m i : ℝ) • A.a i := by
  classical
  let S := {z ∈ A.orbit j | ∃ m : Fin r → ℕ, z - y = ∑ i, (m i : ℝ) • A.a i}
  have hS : S.Nonempty := ⟨y,hy,fun _ => 0,by simp⟩
  have hfin : S.Finite := (A.finiteOrbit j).subset fun _ h => h.1
  let ρ := ∑ i, A.b i
  obtain ⟨z,hzs,hmax⟩ := Finset.exists_max_image hfin.toFinset (fun z => ⟪ρ,z⟫)
    (by simpa using hS)
  simp only [Set.Finite.mem_toFinset] at hzs hmax
  obtain ⟨hz,m,hm⟩ := hzs
  have he : z = A.b j := by
    apply A.dominant j z hz
    intro i
    by_contra! hn
    obtain ⟨k,hk,hmem⟩ := A.reflection j z hz i
    have hk' : (k : ℝ) < 0 := by
      by_contra! h
      apply hn.not_ge
      rw [hk]; exact mul_nonneg h (by positivity)
    have hkn : k < 0 := by exact_mod_cast hk'
    have hz' : z - (k : ℝ) • A.a i ∈ S := by
      refine ⟨hmem,fun l => m l + if i = l then (-k).toNat else 0,?_⟩
      rw [sub_right_comm,hm]
      have heq : ((-k).toNat : ℝ) = -(k : ℝ) := by
        rw [← Int.cast_natCast,Int.toNat_of_nonneg (by omega),Int.cast_neg]
      simp [add_smul,ite_smul,Finset.sum_add_distrib,heq,sub_eq_add_neg]
    have hh := hmax _ hz'
    have hr : ⟪ρ,A.a i⟫ = ‖A.a i‖ ^ 2 / 2 := by
      simp [ρ,sum_inner,A.dual]
    change ⟪ρ,z - (k : ℝ) • A.a i⟫ ≤ ⟪ρ,z⟫ at hh
    rw [inner_sub_right,real_inner_smul_right,hr,← hk] at hh
    linarith
  exact ⟨m,he ▸ hm⟩

omit [CompleteSpace B] [TopologicalSpace G] [ContinuousSMul G B] in
/-- Integral dominance yields a uniform separation for a moved generator. -/
lemma separation (w : E ≃ₗᵢ[ℝ] E)
    (hw : ∀ i, w (A.b i) ∈ A.orbit i)
    (i j : Fin r) :
    0 ≤ ⟪A.b i, A.b j - w (A.b j)⟫ ∧
    (i = j → w (A.b i) ≠ A.b i → 1 ≤ ⟪A.b i, A.b j - w (A.b j)⟫) := by
  obtain ⟨m,hm⟩ := raiseWeight A j _ (hw j)
  have h : ⟪A.b i, A.b j - w (A.b j)⟫ = m i * (‖A.a i‖ ^ 2 / 2) := by
    rw [hm, inner_sum]
    simp [real_inner_smul_right, A.dual]
  constructor
  · rw [h]; positivity
  rintro rfl hn
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hn))
  have he := norm_sub_sq_real (A.b i) (w (A.b i))
  rw [w.norm_map] at he
  have hmpos : m i ≠ 0 := by
    intro hzero
    rw [inner_sub_right,real_inner_self_eq_norm_sq,hzero,Nat.cast_zero,zero_mul] at h
    nlinarith
  have ha := A.len i
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rw [h]
  exact one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hmpos) (by rcases ha with h'|h'|h' <;> linarith)


omit [CompleteSpace B] [TopologicalSpace G] [ContinuousSMul G B] in
/-- Only moved generators contribute positively in the normal cone of
the fixed set. Cauchy-Schwarz then costs at most a linear factor. -/
lemma chamber (w : E ≃ₗᵢ[ℝ] E)
    (hw : ∀ i, w (A.b i) ∈ A.orbit i)
    (c : Fin r → ℝ) (hc : ∀ i, 0 ≤ c i) (v : E) (hv : v = ∑ i, c i • A.b i)
    (normal : ∀ i, w (A.b i) = A.b i → ⟪v,A.b i⟫ ≤ 0) :
    ‖v‖ ≤ weightConstant A.b * ‖v - w v‖ := by
  classical
  let d := fun i => if w (A.b i) = A.b i then (0 : ℝ) else c i
  have hdi (i) : d i ^ 2 ≤ c i * ⟪v,A.b i - w (A.b i)⟫ := by
    rw [hv,sum_inner]
    simp only [real_inner_smul_left]
    have hi := Finset.single_le_sum (f := fun j => c j * ⟪A.b j,A.b i - w (A.b i)⟫)
      (fun j _ => mul_nonneg (hc j) (separation A w hw j i).1) (Finset.mem_univ i)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hi (hc i))
    dsimp [d]
    split
    · next h => simp [h]
    · next hn =>
        rw [sq]
        exact mul_le_mul_of_nonneg_left
          (le_mul_of_one_le_right (hc i) ((separation A w hw i i).2 rfl hn)) (hc i)
  have hd : (∑ i, d i ^ 2) ≤ ‖v - w v‖ ^ 2 / 2 := by
    refine le_trans (Finset.sum_le_sum (fun i _ => hdi i)) ?_
    have hsub : v - w v = ∑ i, c i • (A.b i - w (A.b i)) := by
      rw [hv]
      simp [map_sum,smul_sub,Finset.sum_sub_distrib]
    have he : ⟪v,v - w v⟫ = ∑ i, c i * ⟪v,A.b i - w (A.b i)⟫ := by
      rw [hsub,inner_sum]; simp [real_inner_smul_right]
    rw [← he,inner_sub_right,real_inner_self_eq_norm_sq,norm_sub_sq_real,w.norm_map]
    linarith
  have hvb : ‖v‖ ≤ ∑ i, d i * ‖A.b i‖ := by
    by_cases h0 : v = 0
    · rw [h0,norm_zero]
      exact Finset.sum_nonneg fun i _ => mul_nonneg
        (by dsimp [d]; split <;> simp [hc]) (norm_nonneg _)
    apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr h0)
    rw [← sq,← real_inner_self_eq_norm_sq,Finset.mul_sum]
    conv_lhs => rhs; rw [hv]
    rw [inner_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [real_inner_smul_right]
    dsimp [d]
    split
    · next h =>
        simpa only [zero_mul,mul_zero] using
          (mul_nonpos_of_nonneg_of_nonpos (hc i) (normal i h))
    · rw [mul_left_comm ‖v‖]
      exact mul_le_mul_of_nonneg_left (real_inner_le_norm v _) (hc i)
  have hcap : (∑ i, ‖A.b i‖ ^ 2) ≤ 2 * weightConstant A.b ^ 2 := by
    unfold weightConstant
    rw [Real.sq_sqrt (by positivity)]
    linarith
  have hb : 0 ≤ weightConstant A.b := Real.sqrt_nonneg _
  have hsq := (pow_le_pow_left₀ (norm_nonneg _) hvb 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ d (fun i => ‖A.b i‖))
  have h := hsq.trans (mul_le_mul hd hcap (by positivity) (by positivity))
  apply le_of_sq_le_sq _ (mul_nonneg hb (norm_nonneg _))
  linarith


omit [CompleteSpace B] in
lemma radial (f : E → B) (hf : Isometry f) (v : E) (t : ℝ) (ht : 0 < t) (ht' : t ≤ 1) :
    dist (f 0) (f (t • v)) = t * dist (f 0) (f v) ∧
    dist (f (t • v)) (f v) = (1-t) * dist (f 0) (f v) := by
  rw [hf.dist_eq,hf.dist_eq,hf.dist_eq,dist_zero_left,dist_zero_left,norm_smul,
    Real.norm_eq_abs,abs_of_pos ht,dist_comm (t • v) v,dist_eq_norm]
  have he : v - t • v = (1 - t) • v := by rw [sub_smul,one_smul]
  rw [he,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ht')]
  exact ⟨rfl,rfl⟩

include A in
lemma estimate (hi : ∀ g : G, Isometry (fun p : B => g • p))
    (x : G) (hx : compactElement x) (p : B) :
    ∃ q : B, x • q = q ∧ dist q p ≤ weightConstant A.b * dist p (x • p) := by
  obtain ⟨q,hq,hmin⟩ := projection A hi x hx p
  refine ⟨q,hq,?_⟩
  obtain ⟨f,hf,hf0,c,hc,hp⟩ := A.cover q p
  let v := ∑ i, c i • A.b i
  change f v = p at hp
  let h := fun z => x • f z
  have hh : h ∈ A.charts := A.act x f hf
  have h0 : h 0 = q := by simp [h,hf0,hq]
  obtain ⟨u,w,hu,hw,hg⟩ := A.germs f hf h hh (hf0.trans h0.symm)
  have hd : dist q p = ‖v‖ := by rw [← hp,← hf0,(A.iso f hf).dist_eq,dist_zero_left]
  have normal (i) (hiw : w (A.b i) = A.b i) : ⟪v,A.b i⟫ ≤ 0 := by
    obtain ⟨δ,hδ,hg'⟩ := hg (fun j => if i = j then 1 else 0) (by
      intro j; split <;> norm_num)
    by_contra! hn
    let t := min δ (⟪v,A.b i⟫ / (‖A.b i‖ ^ 2 + 1))
    have ht : 0 < t := by unfold t; positivity
    have hsmall := (le_div_iff₀ (by positivity : 0 < ‖A.b i‖ ^ 2 + 1)).mp
      (show t ≤ ⟪v,A.b i⟫ / (‖A.b i‖ ^ 2 + 1) from min_le_right _ _)
    have hfix : x • f (t • A.b i) = f (t • A.b i) := by
      have e := hg' t ht (min_le_left _ _)
      simp [ite_smul,hiw] at e
      exact e.2.trans e.1.symm
    have hle := hmin _ hfix
    rw [hd,dist_comm,← hp,(A.iso f hf).dist_eq,dist_eq_norm,norm_sub_sq_real,
        real_inner_smul_right,norm_smul,Real.norm_eq_abs,abs_of_pos ht] at hle
    nlinarith [mul_le_mul_of_nonneg_left hsmall ht.le,mul_pos ht hn]
  obtain ⟨δ,hδ,hg'⟩ := hg c hc
  let t := min δ 1
  have ht : 0 < t := lt_min hδ zero_lt_one
  have ht' : t ≤ 1 := min_le_right _ _
  have h1 := radial f (A.iso f hf) v t ht ht'
  have h2 := radial h (A.iso h hh) v t ht ht'
  rw [hf0,hp] at h1
  have hxp : h v = x • p := by rw [← hp]
  rw [h0,hxp] at h2
  have he := A.comparison q p (x • p) _ _ t ht.le ht' h1.1 h1.2 h2.1 h2.2
  obtain ⟨e1,e2⟩ := hg' t ht (min_le_left _ _)
  change f (t • v) = u (t • v) at e1
  change h (t • v) = u (w (t • v)) at e2
  rw [e1,e2,hu.dist_eq,map_smul,dist_eq_norm,← smul_sub,norm_smul,
    Real.norm_eq_abs,abs_of_pos ht] at he
  rw [hd]
  exact (chamber A w hw c hc v rfl normal).trans
    (mul_le_mul_of_nonneg_left (le_of_mul_le_mul_left he ht)
      (Real.sqrt_nonneg _))

end FixedPoint

open FixedPoint in
theorem OMA.solution : type_of% @OMA.S_mo_209527.main := by
  refine ⟨?_, FixedPoint.uncovered⟩
  intro G B E _ _ _ _ _ _ _ _ r A hi
  constructor
  · intro data
    have hcap : (∑ i, ‖A.b i‖ ^ 2) ≤ 2 * bound r ^ 2 := by
      refine le_trans (Finset.sum_le_sum (fun i _ => table_bound (data i))) ?_
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      unfold cap bound
      split
      · subst r; norm_num
      · exact le_of_eq (by ring)
    have hb : 0 ≤ bound r := by unfold bound; split <;> positivity
    exact (Real.sqrt_le_iff.mpr ⟨hb,by linarith⟩)
  intro x hx p₁ p₂ hp
  rw [← hp]
  obtain ⟨q,hq,hupper⟩ := FixedPoint.estimate A hi x hx p₁
  refine ⟨q,hq,?_,hupper⟩
  have he : dist (x • q) (x • p₁) = dist q p₁ := (hi x).dist_eq _ _
  rw [hq] at he
  linarith [dist_triangle p₁ q (x • p₁),dist_comm p₁ q]
