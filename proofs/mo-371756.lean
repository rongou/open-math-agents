import OMAStatements.S_mo_371756
/- References:
Johannes Huisman, MathOverflow comment on the concentric-spheres construction, 2020, https://mathoverflow.net/questions/371756
-/

-- Problem: mo-371756 (statement written in this run, statements/mo-371756.lean)
-- Credit: @julianibarz

open OMA.S_mo_371756 Set Metric Filter
open scoped Topology
namespace OMA.MO371756

noncomputable section

variable {n d : ℕ}

def deg (a : Fin n → ℕ) : ℕ := ∑ i, a i

lemma index_iff (a : Fin n → ℕ) : a ∈ monomialIndex n d ↔ deg a ≤ d := by
  unfold monomialIndex deg
  simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
  refine ⟨And.right, fun hd => ⟨fun i => ?_, hd⟩⟩
  have h := Finset.single_le_sum (f := a) (fun j _ => Nat.zero_le (a j))
    (Finset.mem_univ i)
  omega

lemma exp_apply (a : Fin n → ℕ) (i : Fin n) :
    (Finsupp.equivFunOnFinite.symm a) i = a i := rfl

def line (c : PolySpace n d) (u : Fin n → ℝ) : Polynomial ℝ :=
  ∑ a : monomialIndex n d, Polynomial.monomial (deg a.1)
    (c.ofLp a * ∏ i, u i ^ a.1 i)

lemma line_eval₂ (c : PolySpace n d) (u : Fin n → ℝ) {K : Type*}
    [CommRing K] [Algebra ℝ K] (t : K) :
    Polynomial.eval₂ (algebraMap ℝ K) t (line c u) =
      MvPolynomial.aeval (fun i => t * algebraMap ℝ K (u i)) (toMvPoly c) := by
  unfold line toMvPoly
  change Polynomial.eval₂RingHom (algebraMap ℝ K) t (∑ a : monomialIndex n d, _) = _
  rw [map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro a ha
  change Polynomial.eval₂ _ _ _ = _
  simp only [Polynomial.eval₂_monomial,
    MvPolynomial.aeval_monomial]
  rw [Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
  simp only [exp_apply, mul_pow, Finset.prod_mul_distrib, map_mul, map_prod, map_pow,
    ← Finset.prod_pow_eq_pow_sum, deg]
  ring

lemma line_eval (c : PolySpace n d) (u : Fin n → ℝ) (t : ℝ) :
    (line c u).eval t = MvPolynomial.eval (t • u) (toMvPoly c) := by
  change _ = MvPolynomial.eval (fun i => t * u i) (toMvPoly c)
  simpa [Polynomial.eval₂_id, MvPolynomial.aeval_def, Pi.smul_apply, smul_eq_mul]
    using line_eval₂ c u t

lemma line_degree (c : PolySpace n d) (u : Fin n → ℝ) :
    (line c u).natDegree ≤ d := by
  unfold line
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro a ha
  exact (Polynomial.natDegree_monomial_le _).trans ((index_iff a.1).mp a.2)

lemma continuous_eval (r : ℝ) :
    Continuous (fun z : PolySpace n d × EuclideanSpace ℝ (Fin n) =>
      MvPolynomial.eval (r • z.2.ofLp) (toMvPoly z.1)) := by
  have h (z : PolySpace n d × EuclideanSpace ℝ (Fin n)) :
      MvPolynomial.eval (r • z.2.ofLp) (toMvPoly z.1) =
        ∑ a : monomialIndex n d, z.1.ofLp a * ∏ i, (r * z.2.ofLp i) ^ a.1 i := by
    unfold toMvPoly
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro a ha
    rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
    simp only [exp_apply, Pi.smul_apply, smul_eq_mul]
  simp_rw [h]
  exact continuous_finsetSum _ (fun a _ =>
    ((PiLp.continuous_apply 2 _ a).comp continuous_fst).mul
    (continuous_finsetProd _ (fun i _ =>
      (continuous_const.mul ((PiLp.continuous_apply 2 _ i).comp continuous_snd)).pow _)))

lemma repr (p : MvPolynomial (Fin n) ℝ) (hp : p.totalDegree ≤ d) :
    ∃ c : PolySpace n d, toMvPoly c = p := by
  classical
  let c : PolySpace n d := WithLp.toLp 2 (fun a =>
    p.coeff (Finsupp.equivFunOnFinite.symm a.1))
  refine ⟨c, ?_⟩
  apply MvPolynomial.ext
  intro m
  unfold toMvPoly
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  let a : Fin n → ℕ := Finsupp.equivFunOnFinite m
  by_cases ha : a ∈ monomialIndex n d
  · let b : monomialIndex n d := ⟨a, ha⟩
    have hb : Finsupp.equivFunOnFinite.symm b.1 = m :=
      Finsupp.equivFunOnFinite.symm_apply_apply m
    rw [Finset.sum_eq_single b]
    · simp [hb, c, b, a]
    · intro j hj hne
      refine if_neg (fun he => hne (Subtype.ext ?_))
      exact Finsupp.equivFunOnFinite.symm.injective (he.trans hb.symm)
    · simp
  · have hn (j : monomialIndex n d) : Finsupp.equivFunOnFinite.symm j.1 ≠ m := by
      intro h
      apply ha
      have he : j.1 = a := Finsupp.equivFunOnFinite.symm.injective
        (h.trans (Finsupp.equivFunOnFinite.symm_apply_apply m).symm)
      exact he ▸ j.2
    simp only [hn, if_false, Finset.sum_const_zero]
    by_contra h
    have hm : m ∈ p.support := MvPolynomial.mem_support_iff.mpr (Ne.symm h)
    apply ha
    apply (index_iff a).mpr
    have hs := MvPolynomial.le_totalDegree hm
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at hs
    exact hs.trans hp


lemma compact_open {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {K : Set Y} (hK : IsCompact K) {O : Set (X × Y)} (hO : IsOpen O) :
    IsOpen {x : X | ∀ y ∈ K, (x, y) ∈ O} := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  have hh : O ∈ nhdsSet ({x} ×ˢ K) := by
    rw [mem_nhdsSet_iff_forall]
    rintro ⟨a,b⟩ ⟨ha,hb⟩
    obtain rfl := Set.mem_singleton_iff.mp ha
    exact hO.mem_nhds (hx b hb)
  rw [isCompact_singleton.nhdsSet_prod_eq hK, nhdsSet_singleton, Filter.mem_prod_iff] at hh
  obtain ⟨A, hA, B, hB, hAB⟩ := hh
  refine mem_of_superset hA (fun a ha b hb => hAB ⟨ha, ?_⟩)
  exact mem_of_mem_nhds ((mem_nhdsSet_iff_forall.mp hB) b hb)

/-- One root in each of the disjoint test intervals accounts for all complex roots. -/
lemma root_control {p : Polynomial ℝ} (hp : p ≠ 0) (hd : p.natDegree ≤ d)
    {s : ℕ → ℝ} (hs : StrictMono s) (B : ℝ)
    (hb : ∀ i ≤ d, |s i| ≤ B)
    (hsg : ∀ i < d, p.eval (s i) * p.eval (s (i+1)) < 0) :
    ∀ z : ℂ, p.eval₂ (algebraMap ℝ ℂ) z = 0 → ∃ r : ℝ, z = (r : ℂ) ∧ |r| ≤ B := by
  classical
  have hroot (i : Fin d) : ∃ r ∈ Ioo (s i) (s (i+1)), p.eval r = 0 := by
    have hi := hsg i i.2
    have hil : s (i : ℕ) < s (i+1) := hs (Nat.lt_succ_self _)
    rcases mul_neg_iff.mp hi with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · obtain ⟨r,hr,he⟩ := intermediate_value_Icc' hil.le p.continuous.continuousOn
        (show (0 : ℝ) ∈ Icc (p.eval (s (i+1))) (p.eval (s i)) from ⟨h₂.le,h₁.le⟩)
      exact ⟨r, ⟨lt_of_le_of_ne hr.1 (fun h => h₁.ne' (h ▸ he)),
        lt_of_le_of_ne hr.2 (fun h => h₂.ne (h ▸ he))⟩, he⟩
    · obtain ⟨r,hr,he⟩ := intermediate_value_Icc hil.le p.continuous.continuousOn
        (show (0 : ℝ) ∈ Icc (p.eval (s i)) (p.eval (s (i+1))) from ⟨h₁.le,h₂.le⟩)
      exact ⟨r, ⟨lt_of_le_of_ne hr.1 (fun h => h₁.ne (h ▸ he)),
        lt_of_le_of_ne hr.2 (fun h => h₂.ne' (h ▸ he))⟩, he⟩
  choose r hr hzero using hroot
  let q := p.map (algebraMap ℝ ℂ)
  have hq : q ≠ 0 := Polynomial.map_ne_zero hp
  let f : Fin d → ℂ := fun i => r i
  have hmono : StrictMono r := by
    intro i j hij
    exact (hr i).2.trans_le ((hs.monotone (show (i : ℕ)+1 ≤ j from hij)).trans (hr j).1.le)
  have hinj : Function.Injective f := Complex.ofReal_injective.comp hmono.injective
  have hsub : Finset.univ.image f ⊆ q.roots.toFinset := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hq, Polynomial.IsRoot.def]
    change (p.map (algebraMap ℝ ℂ)).eval (algebraMap ℝ ℂ (r i)) = 0
    rw [Polynomial.eval_map, Polynomial.eval₂_at_apply, hzero i, map_zero]
  have hcard : q.roots.toFinset.card ≤ d := by
    apply (Multiset.toFinset_card_le _).trans
    exact (Polynomial.card_roots' q).trans (Polynomial.natDegree_map_le.trans hd)
  have heq := Finset.eq_of_subset_of_card_le hsub
    (by simpa [Finset.card_image_of_injective _ hinj] using hcard)
  intro z hz
  have hz' : z ∈ q.roots.toFinset := by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hq, Polynomial.IsRoot.def,
      Polynomial.eval_map]
    exact hz
  rw [← heq] at hz'
  obtain ⟨i,hi,he⟩ := Finset.mem_image.mp hz'
  refine ⟨r i, he.symm, abs_le.mpr ⟨?_,?_⟩⟩
  · exact ((abs_le.mp (hb i i.2.le)).1).trans (hr i).1.le
  · exact (hr i).2.le.trans (abs_le.mp (hb (i+1) i.2)).2

/-- Alternating signs on a compact set of directions give an open family with bounded zero sets. -/
lemma interior_of_test (c₀ : PolySpace n d)
    (K : Set (EuclideanSpace ℝ (Fin n))) (hK : IsCompact K)
    (hu : ∀ u ∈ K, ‖u‖ ≤ 1)
    (hcover : ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 →
      ∃ (r : ℝ) (u : EuclideanSpace ℝ (Fin n)), u ∈ K ∧ r ≠ 0 ∧ x = r • u)
    (s : ℕ → ℝ) (hs : StrictMono s) (B : ℝ) (hB : 0 ≤ B)
    (hb : ∀ i ≤ d, |s i| ≤ B)
    (h₀ : MvPolynomial.eval (0 : Fin n → ℝ) (toMvPoly c₀) ≠ 0)
    (hsg : ∀ i < d, ∀ u ∈ K,
      (line c₀ u.ofLp).eval (s i) * (line c₀ u.ofLp).eval (s (i+1)) < 0) :
    (interior (boundedRealZeroSet n d)).Nonempty := by
  classical
  let good₀ : Set (PolySpace n d) := {c | MvPolynomial.eval (0 : Fin n → ℝ) (toMvPoly c) ≠ 0}
  let good (i : ℕ) : Set (PolySpace n d) :=
    {c | ∀ u ∈ K, (line c u.ofLp).eval (s i) * (line c u.ofLp).eval (s (i+1)) < 0}
  have ho₀ : IsOpen good₀ := by
    have hc := (continuous_eval (n := n) (d := d) 0).comp
      (continuous_id.prodMk (continuous_const (y := (0 : EuclideanSpace ℝ (Fin n)))))
    simpa [good₀] using isOpen_ne_fun hc continuous_const
  have ho (i : ℕ) : IsOpen (good i) := by
    simp only [good, line_eval]
    exact compact_open hK (isOpen_lt
      ((continuous_eval (s i)).mul (continuous_eval (s (i+1)))) continuous_const)
  let G := good₀ ∩ ⋂ i : Fin d, good i
  have hG : IsOpen G := ho₀.inter (isOpen_iInter_of_finite (fun i : Fin d => ho i))
  have hc₀ : c₀ ∈ G := ⟨h₀, Set.mem_iInter.mpr (fun i => hsg i i.2)⟩
  refine ⟨c₀, (interior_maximal ?_ hG) hc₀⟩
  rintro c ⟨hc, hc'⟩
  have hne : MvPolynomial.eval (0 : Fin n → ℝ) (toMvPoly c) ≠ 0 := hc
  have hr (u : EuclideanSpace ℝ (Fin n)) (huK : u ∈ K) :=
    root_control (p := line c u.ofLp) (by
      intro h
      apply hne
      simpa [h] using (line_eval c u.ofLp 0).symm)
      (line_degree c u.ofLp) hs B hb
      (fun i hi => (Set.mem_iInter.mp hc' ⟨i,hi⟩) u huK)
  change IsRealZero (toMvPoly c) ∧ Bornology.IsBounded _
  refine ⟨⟨hne, ?_⟩, ?_⟩
  · intro v z hz
    let x : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 v
    by_cases hx : x = 0
    · have hv : v = 0 := congrArg WithLp.ofLp hx
      subst v
      have he :
          MvPolynomial.aeval (0 : Fin n → ℂ) =
            (Algebra.ofId ℝ ℂ).comp (MvPolynomial.aeval (0 : Fin n → ℝ)) := by
        apply MvPolynomial.algHom_ext
        intro i
        simp
      have hz' : MvPolynomial.aeval (0 : Fin n → ℂ) (toMvPoly c) = 0 := by
        simpa using hz
      rw [he] at hz'
      exact False.elim (hne (Complex.ofReal_eq_zero.mp hz'))
    · obtain ⟨r,u,huK,hr0,hx'⟩ := hcover x hx
      have hv : v = r • u.ofLp := congrArg WithLp.ofLp hx'
      have hz' : (line c u.ofLp).eval₂ (algebraMap ℝ ℂ) (z * (r : ℂ)) = 0 := by
        rw [line_eval₂]
        have hv' : (fun i : Fin n => z * (r : ℂ) * algebraMap ℝ ℂ (u.ofLp i)) =
            (fun i : Fin n => z * (v i : ℂ)) := by
          funext i
          simp [hv, Pi.smul_apply, smul_eq_mul, mul_assoc]
        rw [hv']
        exact hz
      obtain ⟨a,ha,_⟩ := hr u huK _ hz'
      have hi := congrArg Complex.im ha
      simp [Complex.mul_im] at hi
      exact hi.resolve_right hr0
  · apply (Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin n))).mpr
    refine ⟨B, ?_⟩
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    by_cases h : x = 0
    · simpa [h] using hB
    obtain ⟨r,u,huK,hr0,hxu⟩ := hcover x h
    have hz : (line c u.ofLp).eval r = 0 := (line_eval c u.ofLp r).trans (by
      change MvPolynomial.eval x.ofLp (toMvPoly c) = 0 at hx
      rwa [hxu] at hx)
    have hz' : (line c u.ofLp).eval₂ (algebraMap ℝ ℂ) (r : ℂ) = 0 := by
      change (line c u.ofLp).eval₂ (algebraMap ℝ ℂ) (algebraMap ℝ ℂ r) = 0
      rw [Polynomial.eval₂_at_apply, hz, map_zero]
    obtain ⟨a,ha,hab⟩ := hr u huK _ hz'
    have hra := Complex.ofReal_injective ha
    rw [hxu, norm_smul, Real.norm_eq_abs, hra]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hu u huK)).trans hab

/-- Only the factor with index `j` changes sign between two consecutive test points. -/
lemma signs {F G : ℕ → ℝ} (hF : StrictMono F)
    (hG : ∀ j, F j < G j ∧ G j < F (j+1)) (m j : ℕ) (hj : j < m) :
    (∏ k ∈ Finset.range m, (F j - G k)) *
      (∏ k ∈ Finset.range m, (F (j+1) - G k)) < 0 := by
  rw [← Finset.prod_mul_distrib, ← Finset.prod_erase_mul _ _ (Finset.mem_range.mpr hj)]
  apply mul_neg_of_pos_of_neg
  · apply Finset.prod_pos
    intro i hi
    have hne : i ≠ j := (Finset.mem_erase.mp hi).1
    rcases lt_or_gt_of_ne hne with h | h
    · have h₁ := (hG i).2.trans_le (hF.monotone (show i+1 ≤ j by omega))
      have h₂ := h₁.trans (hF (Nat.lt_succ_self j))
      exact mul_pos (sub_pos.mpr h₁) (sub_pos.mpr h₂)
    · have h₂ := (hF.monotone (show j+1 ≤ i by omega)).trans_lt (hG i).1
      have h₁ := (hF (Nat.lt_succ_self j)).trans h₂
      exact mul_pos_of_neg_of_neg (sub_neg.mpr h₁) (sub_neg.mpr h₂)
  · exact mul_neg_of_neg_of_pos (sub_neg.mpr (hG j).1) (sub_pos.mpr (hG j).2)

def center (p : MvPolynomial (Fin n) ℝ) (G : ℕ → ℝ) (m : ℕ) :
    MvPolynomial (Fin n) ℝ :=
  ∏ k ∈ Finset.range m, (p - MvPolynomial.C (G k))

lemma center_degree (p : MvPolynomial (Fin n) ℝ) (G : ℕ → ℝ) (m k : ℕ)
    (hp : p.totalDegree ≤ k) : (center p G m).totalDegree ≤ m * k := by
  unfold center
  apply (MvPolynomial.totalDegree_finsetProd _ _).trans
  calc
    _ ≤ ∑ i ∈ Finset.range m, k := by
      apply Finset.sum_le_sum
      intro i hi
      exact (MvPolynomial.totalDegree_sub _ _).trans (by simpa using hp)
    _ = _ := by simp

lemma center_eval (p : MvPolynomial (Fin n) ℝ) (G : ℕ → ℝ) (m : ℕ) (x : Fin n → ℝ) :
    MvPolynomial.eval x (center p G m) =
      ∏ k ∈ Finset.range m, (MvPolynomial.eval x p - G k) := by
  simp [center, map_prod]

lemma center_origin (p : MvPolynomial (Fin n) ℝ) (G : ℕ → ℝ) (m : ℕ)
    (hp : MvPolynomial.eval 0 p = 0) (hG : ∀ j, 0 < G j) :
    MvPolynomial.eval 0 (center p G m) ≠ 0 := by
  rw [center_eval, hp]
  exact Finset.prod_ne_zero_iff.mpr (fun j _ => by have := hG j; linarith)

lemma one_case (d : ℕ) : (interior (boundedRealZeroSet 1 d)).Nonempty := by
  let G : ℕ → ℝ := fun j => (j : ℝ) + 1/2
  let e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let p : MvPolynomial (Fin 1) ℝ := MvPolynomial.X 0
  obtain ⟨c,hc⟩ := repr (d := d) (center p G d) (by
    simpa using center_degree p G d 1 (by simp [p]))
  refine interior_of_test c {e} isCompact_singleton ?_ ?_ (fun j => (j : ℝ)) ?_ d ?_ ?_ ?_ ?_
  · intro u hu
    obtain rfl := Set.mem_singleton_iff.mp hu
    simp [e]
  · intro x hx
    refine ⟨x.ofLp 0,e,by simp,?_,?_⟩
    · intro h
      apply hx
      apply WithLp.ofLp_injective
      funext i
      fin_cases i
      exact h
    · apply WithLp.ofLp_injective
      funext i
      fin_cases i
      simp [e]
  · exact Nat.strictMono_cast
  · positivity
  · intro i hi
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast hi
  · rw [hc]
    exact center_origin p G d (by simp [p]) (fun j => by dsimp [G]; positivity)
  · intro j hj u hu
    obtain rfl := Set.mem_singleton_iff.mp hu
    have he : e.ofLp (0 : Fin 1) = 1 := by simp [e]
    simp only [line_eval, hc, center_eval, p, MvPolynomial.eval_X,
      Pi.smul_apply, smul_eq_mul, he, mul_one]
    exact signs (F := fun i => (i : ℝ)) (G := G) Nat.strictMono_cast
      (fun k => by dsimp [G]; push_cast; constructor <;> linarith) d j hj

def quad (n : ℕ) : MvPolynomial (Fin n) ℝ :=
  ∑ i, (MvPolynomial.X i)^2

lemma quad_eval (u : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    MvPolynomial.eval (r • u.ofLp) (quad n) = r^2 * ‖u‖^2 := by
  have h : ‖u‖^2 = ∑ i, (u.ofLp i)^2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
    simp [Real.norm_eq_abs, sq_abs]
  rw [h, Finset.mul_sum]
  simp [quad, Pi.smul_apply, smul_eq_mul, mul_pow]

lemma even_case (n m : ℕ) : (interior (boundedRealZeroSet n (m+m))).Nonempty := by
  let F : ℕ → ℝ := fun j => (j : ℝ)^2
  let G : ℕ → ℝ := fun j => ((j : ℝ) + 1/2)^2
  have hF : StrictMono F := by
    intro i j hij
    have hh : (i : ℝ) < j := by exact_mod_cast hij
    dsimp [F]
    nlinarith
  have hG : ∀ j, F j < G j ∧ G j < F (j+1) := by
    intro j
    have h : 0 ≤ (j : ℝ) := by positivity
    dsimp [F,G]
    push_cast
    constructor <;> nlinarith
  let K := sphere (0 : EuclideanSpace ℝ (Fin n)) 1
  obtain ⟨c,hc⟩ := repr (d := m+m) (center (quad n) G m) (by
    have hq : (quad n).totalDegree ≤ 2 := by
      unfold quad
      apply (MvPolynomial.totalDegree_finsetSum _ _).trans
      apply Finset.sup_le
      intro i hi
      exact (MvPolynomial.totalDegree_pow _ _).trans (by simp)
    have h := center_degree (quad n) G m 2 hq
    omega)
  let s : ℕ → ℝ := fun j => (j : ℝ) - m
  refine interior_of_test c K (isCompact_sphere _ _) ?_ ?_ s ?_ m ?_ ?_ ?_ ?_
  · intro u hu
    exact (mem_sphere_zero_iff_norm.mp hu).le
  · intro x hx
    have h : 0 < ‖x‖ := norm_pos_iff.mpr hx
    refine ⟨‖x‖, ‖x‖⁻¹ • x, ?_, h.ne', ?_⟩
    · apply mem_sphere_zero_iff_norm.mpr
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos h, inv_mul_cancel₀ h.ne']
    · rw [smul_smul, mul_inv_cancel₀ h.ne', one_smul]
  · intro i j hij
    exact sub_lt_sub_right (by exact_mod_cast hij) _
  · positivity
  · intro i hi
    have h : (i : ℝ) ≤ (m : ℝ)+(m : ℝ) := by exact_mod_cast hi
    exact abs_le.mpr ⟨by dsimp [s]; linarith, by dsimp [s]; linarith⟩
  · rw [hc]
    exact center_origin (quad n) G m (by simp [quad]) (fun j => by dsimp [G]; positivity)
  · intro j hj u hu
    have hn : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
    have he (i : ℕ) : (line c u.ofLp).eval (s i) =
        ∏ k ∈ Finset.range m, ((s i)^2 - G k) := by
      simp [line_eval, hc, center_eval, quad_eval, hn]
    rw [he, he]
    by_cases h : j < m
    · let k := m - (j+1)
      have hkm : k < m := by dsimp [k]; omega
      have hk : k+j+1 = m := by dsimp [k]; omega
      have hk' : (k : ℝ) + (j : ℝ) + 1 = (m : ℝ) := by exact_mod_cast hk
      have h₁ : (s j)^2 = F (k+1) := by dsimp [s,F]; push_cast; nlinarith
      have h₂ : (s (j+1))^2 = F k := by dsimp [s,F]; push_cast; nlinarith
      rw [h₁,h₂,mul_comm]
      exact signs hF hG m k hkm
    · let k := j-m
      have hkm : k < m := by dsimp [k]; omega
      have hk : k+m = j := by dsimp [k]; omega
      have hk' : (k : ℝ) + (m : ℝ) = (j : ℝ) := by exact_mod_cast hk
      have h₁ : (s j)^2 = F k := by dsimp [s,F]; nlinarith
      have h₂ : (s (j+1))^2 = F (k+1) := by dsimp [s,F]; push_cast; nlinarith
      rw [h₁,h₂]
      exact signs hF hG m k hkm

/-- Reversing the powers makes the leading term accessible by evaluating at zero. -/
def revLine (c : PolySpace n d) (u : Fin n → ℝ) (t : ℝ) : ℝ :=
  ∑ a : monomialIndex n d, c.ofLp a * (∏ i, u i ^ a.1 i) * t ^ (d - deg a.1)

lemma eval_revLine (c : PolySpace n d) (u : Fin n → ℝ) (r : ℝ) (hr : r ≠ 0) :
    (line c u).eval r = r^d * revLine c u r⁻¹ := by
  unfold line revLine
  change Polynomial.evalRingHom r (∑ a : monomialIndex n d, _) = _
  rw [map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  change (Polynomial.monomial _ _).eval r = _
  rw [Polynomial.eval_monomial]
  have hd := (index_iff a.1).mp a.2
  have hpow : r^d * (r⁻¹)^(d-deg a.1) = r^(deg a.1) := by
    have hh : r^d = r^(deg a.1) * r^(d-deg a.1) := by
      rw [← pow_add, Nat.add_sub_of_le hd]
    rw [hh, mul_assoc, ← mul_pow, mul_inv_cancel₀ hr, one_pow, mul_one]
  linear_combination -(c.ofLp a * ∏ i, u i ^ a.1 i) * hpow

lemma revLine_add (c b : PolySpace n d) (u : Fin n → ℝ) (t : ℝ) :
    revLine (c + b) u t = revLine c u t + revLine b u t := by
  simp only [revLine, WithLp.ofLp_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma revLine_perturb (i : Fin n) (d : ℕ) :
    ∃ a : monomialIndex n d, ∀ (s : ℝ),
      revLine (EuclideanSpace.single a s)
        (EuclideanSpace.single i (1 : ℝ)).ofLp 0 = s := by
  let α : Fin n → ℕ := fun j => if j = i then d else 0
  have hα : deg α = d := by simp [α, deg]
  let a : monomialIndex n d := ⟨α, (index_iff α).mpr hα.le⟩
  refine ⟨a, fun s => ?_⟩
  unfold revLine
  rw [Finset.sum_eq_single a]
  · have hh : ∏ j : Fin n, (EuclideanSpace.single i (1 : ℝ)).ofLp j ^ α j = 1 := by
      apply Finset.prod_eq_one
      intro j hj
      by_cases h : j = i <;> simp [α, h]
    rw [show deg a.1 = d from hα,
      show (∏ j : Fin n, (EuclideanSpace.single i (1 : ℝ)).ofLp j ^ a.1 j) = 1 from hh]
    simp
  · intro b hb hba
    simp [hba]
  · simp

lemma not_bounded_odd (c : PolySpace n d) (h : 1 < n) (hd : Odd d)
    (u : EuclideanSpace ℝ (Fin n)) (hu : ‖u‖ = 1)
    (hc : revLine c u.ofLp 0 ≠ 0) :
    ¬ Bornology.IsBounded {x : EuclideanSpace ℝ (Fin n) |
      MvPolynomial.eval x.ofLp (toMvPoly c) = 0} := by
  intro hb
  obtain ⟨B,hB⟩ := (Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin n))).mp hb
  let f := revLine c u.ofLp
  have hf : Continuous f := by
    unfold f revLine
    exact continuous_finsetSum _ (fun a _ =>
      continuous_const.mul (continuous_id.pow _))
  have hopen : IsOpen {t : ℝ | 0 < f t * f (-t)} :=
    isOpen_lt continuous_const (hf.mul (hf.comp continuous_neg))
  have hzero : (0 : ℝ) ∈ {t : ℝ | 0 < f t * f (-t)} := by
    simpa only [Set.mem_ofPred_eq, neg_zero] using mul_self_pos.mpr hc
  obtain ⟨ε,hε,hεs⟩ := Metric.isOpen_iff.mp hopen 0 hzero
  obtain ⟨r,hr⟩ := exists_gt (max (max B 0) ε⁻¹)
  have hrB : B < r := (le_max_left _ _).trans_lt ((le_max_left _ _).trans_lt hr)
  have hr0 : 0 < r := (le_max_right _ _).trans_lt ((le_max_left _ _).trans_lt hr)
  have hri : ε⁻¹ < r := (le_max_right _ _).trans_lt hr
  have hrε : r⁻¹ < ε := by
    rwa [inv_lt_comm₀ hr0 hε]
  have hff : 0 < f r⁻¹ * f (-(r⁻¹)) := hεs (by
    rwa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr0)])
  let g := fun x : EuclideanSpace ℝ (Fin n) => MvPolynomial.eval x.ofLp (toMvPoly c)
  have hg : Continuous g := by
    simpa [g, Function.comp_def] using (continuous_eval (n := n) (d := d) 1).comp
      (continuous_const.prodMk continuous_id : Continuous (fun x => (c,x)))
  have hs : IsPreconnected (sphere (0 : EuclideanSpace ℝ (Fin n)) r) := by
    apply (isConnected_sphere ?_ _ hr0.le).isPreconnected
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace, Fintype.card_fin]
    exact_mod_cast h
  have hmem₁ : r • u ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) r := by
    simp [norm_smul, hu, Real.norm_eq_abs, abs_of_pos hr0]
  have hmem₂ : (-r) • u ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) r := by
    simp [norm_smul, hu, Real.norm_eq_abs, abs_of_pos hr0]
  have hsg : g (r • u) * g ((-r) • u) < 0 := by
    change MvPolynomial.eval (r • u.ofLp) (toMvPoly c) *
      MvPolynomial.eval ((-r) • u.ofLp) (toMvPoly c) < 0
    rw [← line_eval, ← line_eval, eval_revLine _ _ _ hr0.ne',
      eval_revLine _ _ _ (neg_ne_zero.mpr hr0.ne'), inv_neg, neg_pow, hd.neg_one_pow]
    change (r^d * f r⁻¹) * ((-1 * r^d) * f (-(r⁻¹))) < 0
    have hp : 0 < r^d * r^d := mul_pos (pow_pos hr0 _) (pow_pos hr0 _)
    calc
      _ = -(r^d * r^d * (f r⁻¹ * f (-(r⁻¹)))) := by ring
      _ < 0 := neg_neg_of_pos (mul_pos hp hff)
  have hroot : (0 : ℝ) ∈ g '' sphere (0 : EuclideanSpace ℝ (Fin n)) r := by
    rcases mul_neg_iff.mp hsg with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · exact hs.intermediate_value hmem₂ hmem₁ hg.continuousOn ⟨hb.le,ha.le⟩
    · exact hs.intermediate_value hmem₁ hmem₂ hg.continuousOn ⟨ha.le,hb.le⟩
  obtain ⟨x,hx,hgx⟩ := hroot
  have hxB := hB hgx
  rw [Metric.mem_closedBall, dist_zero_right, mem_sphere_zero_iff_norm.mp hx] at hxB
  exact hrB.not_ge hxB

lemma odd_case (h : 1 < n) (hd : Odd d) :
    ¬ (interior (boundedRealZeroSet n d)).Nonempty := by
  rintro ⟨c,hc⟩
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hc)
  let i : Fin n := ⟨0, by omega⟩
  let u : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i 1
  have hu : ‖u‖ = 1 := by simp [u]
  obtain ⟨a,ha⟩ := revLine_perturb i d
  by_cases hz : revLine c u.ofLp 0 = 0
  · let b : PolySpace n d := EuclideanSpace.single a (ε/2)
    have hb : c + b ∈ Metric.ball c ε := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, PiLp.norm_single,
        Real.norm_eq_abs, abs_of_pos (half_pos hε)]
      linarith
    have hnc : revLine (c + b) u.ofLp 0 ≠ 0 := by
      rw [revLine_add, hz, zero_add, ha]
      exact (half_pos hε).ne'
    exact not_bounded_odd (c+b) h hd u hu hnc (hball hb).2
  · exact not_bounded_odd c h hd u hu hz (interior_subset hc).2

end
end OMA.MO371756

theorem OMA.solution : type_of% @OMA.S_mo_371756.main := by
  intro n d hn
  constructor
  · intro hi
    by_cases h : n = 1
    · exact Or.inl h
    · apply Or.inr
      by_contra he
      exact OMA.MO371756.odd_case (by omega) (Nat.not_even_iff_odd.mp he) hi
  · rintro (rfl | ⟨m,rfl⟩)
    · exact OMA.MO371756.one_case d
    · exact OMA.MO371756.even_case n m
