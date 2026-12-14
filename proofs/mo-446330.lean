import OMAStatements.S_mo_446330

/- Crux
private lemma supporting_lines_polygon {C : Set Plane} (hc : Convex ℝ C) (hC : IsCompact C)
    (hi : (interior C).Nonempty) (S : Finset (Set Plane))
    (hs : ∀ M ∈ S, SupportingLine C M)
    (hcov : ∀ z ∈ frontier C, ∃ M ∈ S, z ∈ M) :
    ∃ (k : ℕ) (v : Fin (k + 3) → Plane), Function.Injective v ∧
      (∀ i, v i ∈ frontier C) ∧
      frontier C = ⋃ i, segment ℝ (v i) (v (i + 1)) ∧
      (Pairwise fun i j => Disjoint (openSegment ℝ (v i) (v (i + 1)))
        (openSegment ℝ (v j) (v (j + 1)))) ∧
      (∀ i j, v i ∉ openSegment ℝ (v j) (v (j + 1))) ∧
      ∀ i, ∀ y ∈ C, ∀ z ∈ C, (2⁻¹ : ℝ) • y + (2⁻¹ : ℝ) • z = v i → y = z
-/

namespace OMA
namespace Mo446330

open Set Polynomial
open scoped UpperHalfPlane
open S_mo_446330

private lemma exists_outside_countable {a b : ℝ} (hab : a < b)
    {s : Set ℝ} (hs : s.Countable) : ∃ x ∈ Ioo a b, x ∉ s := by
  by_contra! hn
  exact hab.not_ge (Cardinal.Real.Ioo_countable_iff.mp (hs.mono hn))

private def rationalTrace (P Q D : ℝ[X]) : Set (ℝ × ℝ) :=
  {q | ∃ t : ℝ, D.eval t ≠ 0 ∧
    q = (P.eval t / D.eval t, Q.eval t / D.eval t)}

private lemma countable_constant_abscissa (P D : ℝ[X]) (hD : D ≠ 0) :
    {a : ℝ | P = C a * D}.Countable := by
  apply Set.Subsingleton.countable
  intro a ha b hb
  change P = C a * D at ha
  change P = C b * D at hb
  have he := mul_right_cancel₀ hD (ha.symm.trans hb)
  exact C_injective he

private lemma countable_trace_fiber (P Q D : ℝ[X]) (a : ℝ)
    (ha : D ≠ 0 → P ≠ C a * D) :
    {b : ℝ | (a, b) ∈ rationalTrace P Q D}.Countable := by
  by_cases hD : D = 0
  · simp [hD, rationalTrace]
  have hn : P - C a * D ≠ 0 := sub_ne_zero.mpr (ha hD)
  apply (finite_setOfPred_isRoot hn).countable.image
    (fun t : ℝ => Q.eval t / D.eval t) |>.mono
  rintro b ⟨t, ht, he⟩
  have hfirst := congrArg Prod.fst he
  have hsecond := congrArg Prod.snd he
  change a = P.eval t / D.eval t at hfirst
  change b = Q.eval t / D.eval t at hsecond
  refine ⟨t, ?_, hsecond.symm⟩
  change (P - C a * D).eval t = 0
  simp [eval_sub, eval_mul, eval_C, sub_eq_zero,
    (eq_div_iff ht).mp hfirst |>.symm]

private lemma avoid_rational_traces {ι : Type*} [Countable ι]
    (P Q D : ι → ℝ[X]) {a b c d : ℝ} (hab : a < b) (hcd : c < d) :
    ∃ u ∈ Ioo a b, ∃ v ∈ Ioo c d, ∀ i, (u, v) ∉ rationalTrace (P i) (Q i) (D i) := by
  let bad : ι → Set ℝ := fun i => {u | D i ≠ 0 ∧ P i = C u * D i}
  have hb (i : ι) : (bad i).Countable := by
    by_cases hd : D i = 0
    · simp [bad, hd]
    · simpa [bad, hd] using countable_constant_abscissa (P i) (D i) hd
  obtain ⟨u, hu, hun⟩ := exists_outside_countable hab (countable_iUnion hb)
  have hy (i : ι) : {v : ℝ | (u, v) ∈ rationalTrace (P i) (Q i) (D i)}.Countable :=
    countable_trace_fiber _ _ _ _ (fun hd he => hun (mem_iUnion.mpr ⟨i, hd, he⟩))
  obtain ⟨v, hv, hvn⟩ := exists_outside_countable hcd (countable_iUnion hy)
  exact ⟨u, hu, v, hv, fun i h => hvn (mem_iUnion.mpr ⟨i, h⟩)⟩

private abbrev Lorentz := ℝ × ℝ × ℝ

private noncomputable def liftH (z : ℍ) : Lorentz :=
  let s := z.re ^ 2 + z.im ^ 2
  (z.re / z.im, (s - 1) / (2 * z.im), (s + 1) / (2 * z.im))

private noncomputable def lorentz (a b : Lorentz) : ℝ :=
  a.2.2 * b.2.2 - a.1 * b.1 - a.2.1 * b.2.1

private lemma lorentz_liftH (x y : ℍ) :
    lorentz (liftH x) (liftH y) = Real.cosh (dist x y) := by
  rw [UpperHalfPlane.cosh_dist']
  simp only [lorentz, liftH]
  field_simp [x.im_ne_zero, y.im_ne_zero]
  <;> ring

private lemma liftH_time_pos (z : ℍ) : 0 < (liftH z).2.2 := by
  dsimp [liftH]
  exact div_pos (by positivity) (by positivity)

private lemma liftH_eq_klein (z : ℍ) :
    liftH z = (liftH z).2.2 • ((klein z).1, (klein z).2, 1) := by
  have h : z.re ^ 2 + z.im ^ 2 + 1 ≠ 0 := by positivity
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp [liftH, klein]
    field_simp [z.im_ne_zero, h]
  · simp [liftH, klein]
    field_simp [z.im_ne_zero, h]
  · simp

private lemma lorentz_symm (a b : Lorentz) : lorentz a b = lorentz b a := by
  unfold lorentz
  ring

private lemma liftH_unit (z : ℍ) : lorentz (liftH z) (liftH z) = 1 := by
  simp [lorentz_liftH]

private lemma liftH_strict {x y : ℍ} (h : x ≠ y) : 1 < lorentz (liftH x) (liftH y) := by
  rw [lorentz_liftH, ← Real.cosh_zero]
  exact Real.cosh_strictMonoOn (by simp) dist_nonneg (dist_pos.mpr h)

private lemma liftH_injective : Function.Injective liftH := by
  intro x y h
  by_contra hne
  have hp := liftH_strict hne
  rw [h, liftH_unit] at hp
  exact (lt_irrefl 1) hp

private noncomputable def probeY : ℍ := ⟨⟨0, 2⟩, by norm_num⟩
private noncomputable def probeX : ℍ := ⟨⟨1, 1⟩, by norm_num⟩

private lemma hProbeI : liftH UpperHalfPlane.I = (0, 0, 1) := by
  norm_num [liftH, UpperHalfPlane.I]

private lemma hProbeY : liftH probeY = (0, 3 / 4, 5 / 4) := by
  norm_num [probeY, liftH]

private lemma hProbeX : liftH probeX = (1, 1 / 2, 3 / 2) := by
  norm_num [probeX, liftH]

private noncomputable def reconstruct (t y x : ℝ) : Lorentz :=
  (3 / 2 * t - (1 / 2) * (5 / 3 * t - 4 / 3 * y) - x, 5 / 3 * t - 4 / 3 * y, t)

private lemma reconstruct_lorentz (a : Lorentz) :
    reconstruct (lorentz a (liftH UpperHalfPlane.I)) (lorentz a (liftH probeY))
      (lorentz a (liftH probeX)) = a := by
  rw [hProbeI, hProbeY, hProbeX]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp [reconstruct, lorentz] <;> ring

private noncomputable def isoLift (g : ℍ ≃ᵢ ℍ) : Lorentz →ₗ[ℝ] Lorentz where
  toFun a := reconstruct (lorentz a (liftH (g.symm UpperHalfPlane.I)))
    (lorentz a (liftH (g.symm probeY))) (lorentz a (liftH (g.symm probeX)))
  map_add' a b := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
      simp only [reconstruct, lorentz, Prod.fst_add, Prod.snd_add] <;> ring
  map_smul' r a := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
      simp only [reconstruct, lorentz, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
        RingHom.id_apply] <;> ring

private lemma isoLift_liftH (g : ℍ ≃ᵢ ℍ) (z : ℍ) :
    isoLift g (liftH z) = liftH (g z) := by
  rw [← reconstruct_lorentz (liftH (g z))]
  change reconstruct (lorentz (liftH z) (liftH (g.symm UpperHalfPlane.I)))
    (lorentz (liftH z) (liftH (g.symm probeY)))
    (lorentz (liftH z) (liftH (g.symm probeX))) = _
  have hd (w : ℍ) : lorentz (liftH z) (liftH (g.symm w)) =
      lorentz (liftH (g z)) (liftH w) := by
    rw [lorentz_liftH, lorentz_liftH, ← g.dist_eq, g.apply_symm_apply]
  rw [hd, hd, hd]

private lemma liftH_no_collinear {x y z : ℍ} (hxy : x ≠ y) {t : ℝ}
    (he : liftH z = liftH x + t • (liftH y - liftH x)) :
    z = x ∨ z = y := by
  have h := liftH_unit z
  have hx := liftH_unit x
  have hy := liftH_unit y
  have hp := liftH_strict hxy
  rw [he] at h
  simp only [lorentz, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    Prod.fst_sub, Prod.snd_sub, smul_eq_mul] at h hx hy hp
  have hc : 2 * t * (1 - t) * (lorentz (liftH x) (liftH y) - 1) = 0 := by
    unfold lorentz
    linear_combination h - (1 - t)^2 * hx - t^2 * hy
  rcases mul_eq_zero.mp hc with h₀ | h₁
  · rcases mul_eq_zero.mp h₀ with h₂ | h₃
    · have ht : t = 0 := by simpa using h₂
      exact Or.inl (liftH_injective (by simpa [ht] using he))
    · have ht : t = 1 := by linarith
      exact Or.inr (liftH_injective (by simpa [ht] using he))
  · unfold lorentz at h₁
    linarith

private lemma continuous_klein : Continuous klein := by
  unfold klein
  have h (z : ℍ) : z.re ^ 2 + z.im ^ 2 + 1 ≠ 0 := by positivity
  refine Continuous.prodMk ?_ ?_
  · exact (continuous_const.mul UpperHalfPlane.continuous_re).div
      ((UpperHalfPlane.continuous_re.pow 2).add (UpperHalfPlane.continuous_im.pow 2)
        |>.add continuous_const) h
  · exact ((UpperHalfPlane.continuous_re.pow 2).add (UpperHalfPlane.continuous_im.pow 2)
      |>.sub continuous_const).div
      ((UpperHalfPlane.continuous_re.pow 2).add (UpperHalfPlane.continuous_im.pow 2)
        |>.add continuous_const) h

private def kleinDisk : Set (ℝ × ℝ) := {q | 0 < 1 - q.1 ^ 2 - q.2 ^ 2}

private lemma klein_mem_disk (z : ℍ) : klein z ∈ kleinDisk := by
  let s := z.re ^ 2 + z.im ^ 2
  have h : 0 < s + 1 := by dsimp [s]; positivity
  change 0 < 1 - (2 * z.re / (s + 1)) ^ 2 - ((s - 1) / (s + 1)) ^ 2
  rw [div_pow, div_pow, ← sub_add_eq_sub_sub, ← add_div, lt_sub_iff_add_lt,
    zero_add, div_lt_iff₀ (sq_pos_of_pos h)]
  dsimp [s]
  nlinarith [sq_pos_of_pos z.im_pos]

private lemma open_kleinDisk : IsOpen kleinDisk := by
  exact isOpen_lt continuous_const
    ((continuous_const.sub (continuous_fst.pow 2)).sub (continuous_snd.pow 2))

private lemma kleinDisk_snd_lt {q : ℝ × ℝ} (hq : q ∈ kleinDisk) : q.2 < 1 := by
  change 0 < 1 - q.1 ^ 2 - q.2 ^ 2 at hq
  nlinarith [sq_nonneg q.1, sq_nonneg (q.2 - 1)]

private noncomputable def kleinInv (q : kleinDisk) : ℍ :=
  ⟨⟨q.1.1 / (1 - q.1.2), Real.sqrt (1 - q.1.1 ^ 2 - q.1.2 ^ 2) / (1 - q.1.2)⟩,
    div_pos (Real.sqrt_pos.2 q.2) (sub_pos.2 (kleinDisk_snd_lt q.2))⟩

private lemma klein_kleinInv (q : kleinDisk) : klein (kleinInv q) = q.1 := by
  obtain ⟨⟨u, v⟩, hq⟩ := q
  have hd : 0 < 1 - v := sub_pos.mpr (kleinDisk_snd_lt hq)
  have hs : 0 ≤ 1 - u ^ 2 - v ^ 2 := le_of_lt hq
  have hs' :
      (u / (1 - v)) ^ 2 + (Real.sqrt (1 - u ^ 2 - v ^ 2) / (1 - v)) ^ 2 =
        (1 + v) / (1 - v) := by
    rw [div_pow, div_pow, Real.sq_sqrt hs]
    field_simp [hd.ne']
    <;> ring
  let S := (u / (1 - v)) ^ 2 + (Real.sqrt (1 - u ^ 2 - v ^ 2) / (1 - v)) ^ 2
  change (2 * (u / (1-v)) / (S + 1), (S - 1) / (S + 1)) = (u, v)
  simp only [S, hs', Prod.mk.injEq]
  have he : (1 + v) / (1 - v) + 1 = 2 / (1 - v) := by
    field_simp [hd.ne']
    <;> ring
  rw [he]
  constructor <;> field_simp [hd.ne'] <;> ring

private lemma klein_injective : Function.Injective klein := by
  intro x y h
  have he : (liftH y).2.2 • liftH x = (liftH x).2.2 • liftH y := by
    conv_lhs => rw [liftH_eq_klein x, h, smul_smul]
    conv_rhs => rw [liftH_eq_klein y, smul_smul]
    rw [mul_comm]
  have hx := liftH_time_pos x
  have hy := liftH_time_pos y
  have hsq : (liftH x).2.2 ^ 2 = (liftH y).2.2 ^ 2 := by
    have hL (r : ℝ) (a : Lorentz) : lorentz (r • a) (r • a) = r ^ 2 * lorentz a a := by
      simp [lorentz, smul_eq_mul]
      ring
    have hv := congrArg (fun a => lorentz a a) he
    simp only [hL, liftH_unit, mul_one] at hv
    exact hv.symm
  have ht : (liftH x).2.2 = (liftH y).2.2 := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with ht | ht
    · exact ht
    · linarith
  apply liftH_injective
  rw [liftH_eq_klein x, liftH_eq_klein y, h, ht]

private lemma continuous_kleinInv : Continuous kleinInv := by
  apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
  have hu : Continuous (fun q : kleinDisk => q.1.1) := continuous_fst.comp continuous_subtype_val
  have hv : Continuous (fun q : kleinDisk => q.1.2) := continuous_snd.comp continuous_subtype_val
  have hn (q : kleinDisk) : 1 - q.1.2 ≠ 0 :=
    (sub_pos.mpr (kleinDisk_snd_lt q.2)).ne'
  have h₁ : Continuous (fun _ : kleinDisk => (1 : ℝ)) := continuous_const
  have hd := h₁.sub hv
  have hs := Real.continuous_sqrt.comp ((h₁.sub (hu.pow 2)).sub (hv.pow 2))
  exact Complex.equivRealProdCLM.symm.continuous.comp
    ((hu.div hd hn).prodMk (hs.div hd hn))

private noncomputable def kleinChart : ℍ ≃ₜ kleinDisk where
  toFun z := ⟨klein z, klein_mem_disk z⟩
  invFun := kleinInv
  left_inv z := klein_injective (klein_kleinInv ⟨klein z, klein_mem_disk z⟩)
  right_inv q := Subtype.ext (klein_kleinInv q)
  continuous_toFun := continuous_klein.subtype_mk _
  continuous_invFun := continuous_kleinInv

private lemma openEmbedding_klein : Topology.IsOpenEmbedding klein :=
  open_kleinDisk.isOpenEmbedding_subtypeVal.comp kleinChart.isOpenEmbedding

private lemma deck_mul {Γ : Subgroup (ℍ ≃ᵢ ℍ)} (g h : Γ) (x : ℍ) :
    deck (g * h) x = deck g (deck h x) := rfl

private lemma deck_one {Γ : Subgroup (ℍ ≃ᵢ ℍ)} (x : ℍ) :
    deck (1 : Γ) x = x := rfl

private lemma deck_inv {Γ : Subgroup (ℍ ≃ᵢ ℍ)} (g : Γ) (x : ℍ) :
    deck g⁻¹ (deck g x) = x := by
  rw [← deck_mul, inv_mul_cancel, deck_one]

private lemma deck_dist {Γ : Subgroup (ℍ ≃ᵢ ℍ)} (g : Γ) (x y : ℍ) :
    dist (deck g x) (deck g y) = dist x y :=
  (g : ℍ ≃ᵢ ℍ).dist_eq x y

private lemma deck_stays {U : Set ℍ} {Γ : Subgroup (ℍ ≃ᵢ ℍ)}
    (cov : IsCompactHyperbolicSurfaceCover U Γ) (g : Γ) {x : ℍ} (hx : x ∈ U) :
    deck g x ∈ U := by
  obtain ⟨_, _, _, _, _, _, hU, _, _, _⟩ := cov
  rw [← hU g]
  exact mem_image_of_mem _ hx

private lemma deck_free_orbit {U : Set ℍ} {Γ : Subgroup (ℍ ≃ᵢ ℍ)}
    (cov : IsCompactHyperbolicSurfaceCover U Γ) {x : ℍ} (hx : x ∈ U) :
    Function.Injective (fun g : Γ => deck g x) := by
  obtain ⟨_, _, _, _, _, _, _, hfree, _, _⟩ := cov
  intro g h he
  change deck g x = deck h x at he
  have hgh : h⁻¹ * g = 1 := hfree _ x hx (by rw [deck_mul, he, deck_inv])
  exact (inv_mul_eq_one.mp hgh).symm

private lemma countable_deck {U : Set ℍ} {Γ : Subgroup (ℍ ≃ᵢ ℍ)}
    (cov : IsCompactHyperbolicSurfaceCover U Γ) : Countable Γ := by
  obtain ⟨hcl, _, hI, _, _, _, hInv, _, hproper, _⟩ := cov
  let K (n : ℕ) : Set ℍ := U ∩ Metric.closedBall UpperHalfPlane.I (n : ℝ)
  let T (n : ℕ) : Set Γ := {g | (deck g '' K n ∩ K n).Nonempty}
  have hT (n : ℕ) : (T n).Countable :=
    (hproper (K n) inter_subset_left
      ((isCompact_closedBall _ _).of_isClosed_subset (hcl.inter Metric.isClosed_closedBall)
        inter_subset_right)).countable
  apply Set.countable_univ_iff.mp
  apply (countable_iUnion hT).mono
  intro g _
  obtain ⟨n, hn⟩ := exists_nat_gt (dist (deck g UpperHalfPlane.I) UpperHalfPlane.I)
  refine mem_iUnion.mpr ⟨n, deck g UpperHalfPlane.I, ?_, ?_⟩
  · exact mem_image_of_mem _ ⟨hI, Metric.mem_closedBall.mpr (by simp)⟩
  · refine ⟨?_, Metric.mem_closedBall.mpr hn.le⟩
    rw [← hInv g]
    exact mem_image_of_mem _ hI

private noncomputable def row (x y : ℍ) : Lorentz := liftH x - liftH y

private lemma tied_linear {x y p : ℍ} (h : dist x p = dist y p) :
    (row x y).1 * (klein p).1 + (row x y).2.1 * (klein p).2 = (row x y).2.2 := by
  have he : lorentz (liftH x) (liftH p) = lorentz (liftH y) (liftH p) := by
    rw [lorentz_liftH, lorentz_liftH, h]
  rw [liftH_eq_klein p] at he
  simp only [lorentz, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_one] at he
  have ht := (liftH_time_pos p).ne'
  simp only [row, Prod.fst_sub, Prod.snd_sub]
  apply mul_left_cancel₀ ht
  linear_combination -he

private lemma row_ne_zero {x y : ℍ} (hxy : x ≠ y) : row x y ≠ 0 := by
  intro h
  exact hxy (liftH_injective (sub_eq_zero.mp h))

private noncomputable def spatialDet (a b : Lorentz) : ℝ := a.1 * b.2.1 - a.2.1 * b.1

private lemma tied_det_ne_zero {x y z p : ℍ} (hxy : x ≠ y) (hxz : x ≠ z)
    (hyz : y ≠ z) (hy : dist x p = dist y p) (hz : dist x p = dist z p) :
    spatialDet (row x y) (row x z) ≠ 0 := by
  let a := row x y
  let b := row x z
  let u := (klein p).1
  let v := (klein p).2
  have ha : a.1 * u + a.2.1 * v = a.2.2 := tied_linear hy
  have hb : b.1 * u + b.2.1 * v = b.2.2 := tied_linear hz
  intro hdet
  change a.1 * b.2.1 - a.2.1 * b.1 = 0 at hdet
  suffices hdep : ∃ t : ℝ, b = t • a by
    obtain ⟨t, ht⟩ := hdep
    have he : liftH z = liftH x + t • (liftH y - liftH x) := by
      change liftH x - liftH z = t • (liftH x - liftH y) at ht
      calc
        liftH z = liftH x - (liftH x - liftH z) := by abel
        _ = liftH x + t • (liftH y - liftH x) := by
          rw [ht, smul_sub, smul_sub]
          abel
    rcases liftH_no_collinear hxy he with he | he
    · exact hxz he.symm
    · exact hyz he.symm
  by_cases h1 : a.1 = 0
  · have h2 : a.2.1 ≠ 0 := by
      intro h2
      have h3 : a.2.2 = 0 := by simpa [h1, h2] using ha.symm
      exact row_ne_zero hxy (Prod.ext h1 (Prod.ext h2 h3))
    have hb1 : b.1 = 0 := by
      have he : a.2.1 * b.1 = 0 := by simpa [h1] using hdet
      exact (mul_eq_zero.mp he).resolve_left h2
    refine ⟨b.2.1 / a.2.1, Prod.ext ?_ (Prod.ext ?_ ?_)⟩
    · simp [h1, hb1]
    · simp [h2, smul_eq_mul]
    · simp only [Prod.smul_snd, smul_eq_mul]
      field_simp [h2]
      simp only [h1, hb1, zero_mul, zero_add] at ha hb
      linear_combination b.2.1 * ha - a.2.1 * hb
  · refine ⟨b.1 / a.1, Prod.ext ?_ (Prod.ext ?_ ?_)⟩
    · simp [h1, smul_eq_mul]
    · simp only [Prod.smul_snd, Prod.smul_fst, smul_eq_mul]
      field_simp [h1]
      linear_combination hdet
    · simp only [Prod.smul_snd, smul_eq_mul]
      field_simp [h1]
      linear_combination b.1 * ha - a.1 * hb + v * hdet

private abbrev PolyTriple := ℝ[X] × ℝ[X] × ℝ[X]

private noncomputable def chordRow (g : ℍ ≃ᵢ ℍ) (u v : ℝ × ℝ) : PolyTriple :=
  let B : Lorentz →ₗ[ℝ] Lorentz := LinearMap.id - isoLift g.symm
  let a := B (u.1, u.2, 1)
  let b := B (v.1, v.2, 0)
  (C a.1 + X * C b.1, C a.2.1 + X * C b.2.1, C a.2.2 + X * C b.2.2)

private noncomputable def evalTriple (a : PolyTriple) (t : ℝ) : Lorentz :=
  (a.1.eval t, a.2.1.eval t, a.2.2.eval t)

private lemma row_eq_chordRow (g : ℍ ≃ᵢ ℍ) (u v : ℝ × ℝ) {x : ℍ} {t : ℝ}
    (hx : klein x = u + t • v) :
    row x (g.symm x) = (liftH x).2.2 • evalTriple (chordRow g u v) t := by
  let B : Lorentz →ₗ[ℝ] Lorentz := LinearMap.id - isoLift g.symm
  change liftH x - liftH (g.symm x) = _
  rw [← isoLift_liftH]
  change B (liftH x) = _
  have he : ((klein x).1, (klein x).2, (1 : ℝ)) =
      (u.1, u.2, (1 : ℝ)) + t • (v.1, v.2, (0 : ℝ)) := by
    rw [hx]
    simp [smul_eq_mul]
  conv_lhs => rw [liftH_eq_klein x, he, map_smul, map_add, map_smul]
  congr 1
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    simp [chordRow, evalTriple, B, smul_eq_mul] <;> ring

private noncomputable def meetTrace (a b : PolyTriple) : PolyTriple :=
  (a.2.2 * b.2.1 - a.2.1 * b.2.2,
   a.1 * b.2.2 - a.2.2 * b.1,
   a.1 * b.2.1 - a.2.1 * b.1)

private noncomputable def traceOf (A : PolyTriple) : Set (ℝ × ℝ) :=
  rationalTrace A.1 A.2.1 A.2.2

private lemma tied_in_meetTrace (g h : ℍ ≃ᵢ ℍ) (u v : ℝ × ℝ) {x p : ℍ}
    (hx : ∃ t : ℝ, klein x = u + t • v)
    (hgy : x ≠ g.symm x) (hhz : x ≠ h.symm x) (hgh : g.symm x ≠ h.symm x)
    (hg : dist x p = dist x (g p)) (hh : dist x p = dist x (h p)) :
    klein p ∈ traceOf (meetTrace (chordRow g u v) (chordRow h u v)) := by
  obtain ⟨t, ht⟩ := hx
  have hd (f : ℍ ≃ᵢ ℍ) : dist x (f p) = dist (f.symm x) p := by
    rw [← f.symm.dist_eq, f.symm_apply_apply]
  rw [hd] at hg hh
  have hn := tied_det_ne_zero hgy hhz hgh hg hh
  have he := tied_linear hg
  have hf := tied_linear hh
  rw [row_eq_chordRow _ u v ht, row_eq_chordRow _ u v ht] at hn
  rw [row_eq_chordRow _ u v ht] at he hf
  let a := evalTriple (chordRow g u v) t
  let b := evalTriple (chordRow h u v) t
  let k := (liftH x).2.2
  have hk : k ≠ 0 := (liftH_time_pos x).ne'
  have hdet : a.1 * b.2.1 - a.2.1 * b.1 ≠ 0 := by
    change spatialDet (k • a) (k • b) ≠ 0 at hn
    intro hz
    apply hn
    simp only [spatialDet, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    linear_combination k^2 * hz
  have hA : a.1 * (klein p).1 + a.2.1 * (klein p).2 = a.2.2 := by
    change (k • a).1 * (klein p).1 + (k • a).2.1 * (klein p).2 = (k • a).2.2 at he
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at he
    apply mul_left_cancel₀ hk
    linear_combination he
  have hB : b.1 * (klein p).1 + b.2.1 * (klein p).2 = b.2.2 := by
    change (k • b).1 * (klein p).1 + (k • b).2.1 * (klein p).2 = (k • b).2.2 at hf
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hf
    apply mul_left_cancel₀ hk
    linear_combination hf
  refine ⟨t, ?_, ?_⟩
  · simp only [meetTrace, eval_mul, eval_sub]
    exact hdet
  · simp only [meetTrace, eval_mul, eval_sub]
    refine Prod.ext ((eq_div_iff hdet).mpr ?_) ((eq_div_iff hdet).mpr ?_)
    · change (klein p).1 * (a.1 * b.2.1 - a.2.1 * b.1) = a.2.2 * b.2.1 - a.2.1 * b.2.2
      linear_combination b.2.1 * hA - a.2.1 * hB
    · change (klein p).2 * (a.1 * b.2.1 - a.2.1 * b.1) = a.1 * b.2.2 - a.2.2 * b.1
      linear_combination a.1 * hB - b.1 * hA

private noncomputable def singleTrace (a : Lorentz) : PolyTriple :=
  if a.2.1 = 0 then (C (a.2.2 / a.1), X, 1)
  else (X, (C a.2.2 - C a.1 * X) * C a.2.1⁻¹, 1)

private lemma tied_in_singleTrace (g : ℍ ≃ᵢ ℍ) {x p : ℍ}
    (hx : x ≠ g.symm x) (hd : dist x p = dist x (g p)) :
    klein p ∈ traceOf (singleTrace (row x (g.symm x))) := by
  have hdist : dist x (g p) = dist (g.symm x) p := by
    rw [← g.symm.dist_eq, g.symm_apply_apply]
  rw [hdist] at hd
  let a := row x (g.symm x)
  have he : a.1 * (klein p).1 + a.2.1 * (klein p).2 = a.2.2 := tied_linear hd
  by_cases h : a.2.1 = 0
  · have hn : a.1 ≠ 0 := by
      intro h0
      have h2 : a.2.2 = 0 := by simpa [h0, h] using he.symm
      exact row_ne_zero hx (Prod.ext h0 (Prod.ext h h2))
    have hEq : (klein p).1 = a.2.2 / a.1 := (eq_div_iff hn).mpr (by simpa [h, mul_comm] using he)
    change klein p ∈ traceOf (singleTrace a)
    rw [singleTrace, if_pos h]
    exact ⟨(klein p).2, by simp, by simp [← hEq]⟩
  · have hEq : (klein p).2 = (a.2.2 - a.1 * (klein p).1) * a.2.1⁻¹ := by
      rw [← div_eq_mul_inv]
      apply (eq_div_iff h).mpr
      linear_combination he
    change klein p ∈ traceOf (singleTrace a)
    rw [singleTrace, if_neg h]
    exact ⟨(klein p).1, by simp, by simp [← hEq]⟩

private lemma avoid_traces_klein {ι : Type*} [Countable ι] (A : ι → PolyTriple)
    {V : Set ℍ} (hV : IsOpen V) (hVne : V.Nonempty) :
    ∃ p ∈ V, ∀ i, klein p ∉ traceOf (A i) := by
  obtain ⟨p, hp⟩ := hVne
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp (openEmbedding_klein.isOpenMap _ hV)
    (klein p) (mem_image_of_mem _ hp)
  let u := (klein p).1
  let v := (klein p).2
  obtain ⟨a, ha, b, hb, hab⟩ :=
    avoid_rational_traces (fun i => (A i).1) (fun i => (A i).2.1) (fun i => (A i).2.2)
      (a := u - r / 2) (b := u + r / 2) (c := v - r / 2) (d := v + r / 2)
      (by linarith) (by linarith)
  have hm : (a, b) ∈ Metric.ball (klein p) r := by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt, abs_lt]
    exact ⟨⟨by linarith [ha.1], by linarith [ha.2]⟩,
      ⟨by linarith [hb.1], by linarith [hb.2]⟩⟩
  obtain ⟨q, hq, he⟩ := hsub hm
  exact ⟨q, hq, by simpa [traceOf, he] using hab⟩

private lemma generic_centers {U : Set ℍ} {Γ : Subgroup (ℍ ≃ᵢ ℍ)}
    (cov : IsCompactHyperbolicSurfaceCover U Γ)
    {F : Set (Set ℍ)} (hF : F.Countable) (hL : ∀ L ∈ F, IsGeodesicLine L)
    {X : Set ℍ} (hX : X.Countable) (hXU : X ⊆ U)
    {V : Set ℍ} (hV : IsOpen V) (hVne : V.Nonempty) :
    ∃ p ∈ V,
      (∀ L ∈ F, ∀ x ∈ L ∩ U, ∀ g h : Γ, g ≠ 1 → h ≠ 1 → g ≠ h →
        ¬ (dist x p = dist x (deck g p) ∧ dist x p = dist x (deck h p))) ∧
      (∀ x ∈ X, ∀ g : Γ, g ≠ 1 → dist x p ≠ dist x (deck g p)) := by
  classical
  letI : Countable Γ := countable_deck cov
  letI : Countable F := hF.to_subtype
  letI : Countable X := hX.to_subtype
  have hline (L : F) :
      ∃ u v : ℝ × ℝ, v ≠ 0 ∧ (L : Set ℍ) = klein ⁻¹' {q | ∃ t : ℝ, q = u + t • v} :=
    (hL L L.2).2
  choose u v hv hu using hline
  let T : (F × Γ × Γ) ⊕ (X × Γ) → PolyTriple :=
    Sum.elim (fun i => meetTrace (chordRow i.2.1 (u i.1) (v i.1))
      (chordRow i.2.2 (u i.1) (v i.1)))
      (fun i => singleTrace (row i.1 (deck i.2⁻¹ i.1)))
  obtain ⟨p, hp, hn⟩ := avoid_traces_klein T hV hVne
  have hne {x : ℍ} (hx : x ∈ U) {g : Γ} (hg : g ≠ 1) : x ≠ deck g⁻¹ x := by
    intro he
    have he' : deck (1 : Γ) x = deck g⁻¹ x := (deck_one x).trans he
    have h := deck_free_orbit cov hx he'
    exact hg (inv_eq_one.mp h.symm)
  refine ⟨p, hp, ?_, ?_⟩
  · rintro L hLF x ⟨hxL, hxU⟩ g h hg hh hgh ⟨hdg, hdh⟩
    let M : F := ⟨L, hLF⟩
    have ht : ∃ t : ℝ, klein x = u M + t • v M := by
      change x ∈ (M : Set ℍ) at hxL
      rw [hu M] at hxL
      exact hxL
    have hneq : deck g⁻¹ x ≠ deck h⁻¹ x :=
      fun he => hgh (inv_injective (deck_free_orbit cov hxU he))
    apply hn (Sum.inl (M, g, h))
    exact tied_in_meetTrace _ _ _ _ ht (hne hxU hg) (hne hxU hh) hneq hdg hdh
  · intro x hx g hg hd
    apply hn (Sum.inr (⟨x, hx⟩, g))
    exact tied_in_singleTrace _ (hne (hXU hx) hg) hd

private def cell (U : Set ℍ) (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (p : ℍ) : Set ℍ :=
  {x ∈ U | ∀ g : Γ, dist x p ≤ dist x (deck g p)}

private lemma closed_cell {U : Set ℍ} {Γ : Subgroup (ℍ ≃ᵢ ℍ)} {p : ℍ}
    (cov : IsCompactHyperbolicSurfaceCover U Γ) : IsClosed (cell U Γ p) := by
  obtain ⟨hU, _, _, _, _, _, _, _, _, _⟩ := cov
  have he : cell U Γ p = U ∩ ⋂ g : Γ, {x | dist x p ≤ dist x (deck g p)} := by
    ext x
    simp [cell]
  rw [he]
  exact hU.inter (isClosed_iInter fun _ =>
    isClosed_le (continuous_id.dist continuous_const) (continuous_id.dist continuous_const))

private lemma compact_cell {U : Set ℍ} {Γ : Subgroup (ℍ ≃ᵢ ℍ)} {p : ℍ}
    (cov : IsCompactHyperbolicSurfaceCover U Γ) : IsCompact (cell U Γ p) := by
  have hc : IsClosed (cell U Γ p) := closed_cell cov
  obtain ⟨_, _, _, _, _, _, _, _, _, K, hK, hUK⟩ := cov
  obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall p
  apply (isCompact_closedBall p r).of_isClosed_subset hc
  rintro x ⟨hx, hd⟩
  rw [← hUK] at hx
  obtain ⟨g, k, hk, rfl⟩ := mem_iUnion.mp hx
  exact Metric.mem_closedBall.mpr ((hd g).trans (by simpa only [deck_dist] using Metric.mem_closedBall.mp (hr hk)))

private lemma orbit_finite_in_ball {U : Set ℍ} {Γ : Subgroup (ℍ ≃ᵢ ℍ)} {p : ℍ}
    (cov : IsCompactHyperbolicSurfaceCover U Γ) (hp : p ∈ U) (x : ℍ) (r : ℝ) :
    {g : Γ | dist x (deck g p) ≤ r}.Finite := by
  have hInv (g : Γ) : deck g p ∈ U := deck_stays cov g hp
  obtain ⟨hU, _, _, _, _, _, _, _, hproper, _⟩ := cov
  let K := insert p (U ∩ Metric.closedBall x r)
  have hsub : K ⊆ U := insert_subset hp inter_subset_left
  have hc : IsCompact K :=
    ((isCompact_closedBall x r).of_isClosed_subset (hU.inter Metric.isClosed_closedBall)
      inter_subset_right).insert p
  apply (hproper K hsub hc).subset
  intro g hg
  refine ⟨deck g p, mem_image_of_mem _ (mem_insert p _), mem_insert_of_mem _ ⟨hInv g, ?_⟩⟩
  change dist x (deck g p) ≤ r at hg
  exact Metric.mem_closedBall.mpr (by simpa only [dist_comm] using hg)

private lemma cells_cover {U : Set ℍ} {Γ : Subgroup (ℍ ≃ᵢ ℍ)} {p : ℍ}
    (cov : IsCompactHyperbolicSurfaceCover U Γ) (hp : p ∈ U) :
    (⋃ g : Γ, deck g '' cell U Γ p) = U := by
  ext x
  refine ⟨?_, ?_⟩
  · rintro hx
    obtain ⟨g, y, hy, rfl⟩ := mem_iUnion.mp hx
    exact deck_stays cov g hy.1
  intro hx
  let T : Set Γ := {g : Γ | dist x (deck g p) ≤ dist x p}
  have hT : T.Nonempty := ⟨1, by simp [T, deck_one]⟩
  obtain ⟨g, hg, hmin⟩ :=
    exists_min_image T (fun g => dist x (deck g p))
      (orbit_finite_in_ball cov hp x (dist x p)) hT
  have hleast (h : Γ) : dist x (deck g p) ≤ dist x (deck h p) := by
    by_cases ht : h ∈ T
    · exact hmin h ht
    · exact (show dist x (deck g p) ≤ dist x p from hg).trans (lt_of_not_ge ht).le
  refine mem_iUnion.mpr ⟨g, deck g⁻¹ x, ⟨deck_stays cov g⁻¹ hx, ?_⟩, ?_⟩
  · intro h
    have hgi : deck g (deck g⁻¹ x) = x := by rw [← deck_mul, mul_inv_cancel, deck_one]
    have he (q : ℍ) : dist (deck g⁻¹ x) q = dist x (deck g q) := by
      calc
        dist (deck g⁻¹ x) q = dist (deck g (deck g⁻¹ x)) (deck g q) :=
          (deck_dist g (deck g⁻¹ x) q).symm
        _ = _ := by rw [hgi]
    rw [he, he, ← deck_mul]
    exact hleast (g * h)
  · rw [← deck_mul, mul_inv_cancel, deck_one]

private lemma keep_strict {U : Set ℍ} {Γ : Subgroup (ℍ ≃ᵢ ℍ)} {p : ℍ}
    (cov : IsCompactHyperbolicSurfaceCover U Γ) (hp : p ∈ U) (x : ℍ) :
    ∃ W : Set ℍ, IsOpen W ∧ x ∈ W ∧
      ∀ y ∈ W, ∀ g : Γ, dist x p < dist x (deck g p) → dist y p < dist y (deck g p) := by
  let T : Set Γ := {g | dist x p < dist x (deck g p) ∧ dist x (deck g p) ≤ dist x p + 2}
  have hf : T.Finite := (orbit_finite_in_ball cov hp x (dist x p + 2)).subset
    (fun _ h => h.2)
  letI : Finite T := hf.to_subtype
  let W := Metric.ball x 1 ∩ ⋂ g : T, {y | dist y p < dist y (deck g.1 p)}
  refine ⟨W, Metric.isOpen_ball.inter ?_, ⟨by simp, ?_⟩, ?_⟩
  · exact isOpen_iInter_of_finite (fun _ =>
      isOpen_lt (continuous_id.dist continuous_const) (continuous_id.dist continuous_const))
  · exact mem_iInter.mpr (fun g => g.2.1)
  · rintro y ⟨hy, hall⟩ g hg
    by_cases hnear : dist x (deck g p) ≤ dist x p + 2
    · exact mem_iInter.mp hall ⟨g, hg, hnear⟩
    have e1 := dist_triangle y x p
    have e2 := dist_triangle x y (deck g p)
    have e3 : dist y x < 1 := hy
    rw [dist_comm x y] at e2
    linarith

private lemma mem_interior_cell_of_strict {U : Set ℍ} {Γ : Subgroup (ℍ ≃ᵢ ℍ)}
    {p x : ℍ} (cov : IsCompactHyperbolicSurfaceCover U Γ) (hp : p ∈ U)
    (hx : x ∈ interior U) (hstr : ∀ g : Γ, g ≠ 1 → dist x p < dist x (deck g p)) :
    x ∈ interior (cell U Γ p) := by
  obtain ⟨W, hWo, hxW, hW⟩ := keep_strict cov hp x
  apply mem_interior_iff_mem_nhds.mpr
  refine Filter.mem_of_superset ((hWo.inter isOpen_interior).mem_nhds (show x ∈ W ∩ interior U from ⟨hxW, hx⟩)) ?_
  rintro y ⟨hy, hyU⟩
  refine ⟨interior_subset hyU, fun g => ?_⟩
  by_cases hg : g = 1
  · simp [hg, deck_one]
  · exact (hW y hy g (hstr g hg)).le

private lemma center_in_interior_cell {U : Set ℍ} {Γ : Subgroup (ℍ ≃ᵢ ℍ)} {p : ℍ}
    (cov : IsCompactHyperbolicSurfaceCover U Γ) (hp : p ∈ interior U) :
    p ∈ interior (cell U Γ p) := by
  refine mem_interior_cell_of_strict cov (interior_subset hp) hp (fun g hg => ?_)
  rw [dist_self, dist_pos]
  intro he
  have he' : deck (1 : Γ) p = deck g p := (deck_one p).trans he
  exact hg (deck_free_orbit cov (interior_subset hp) he').symm

private lemma interior_frontier_cell_has_tie {U : Set ℍ} {Γ : Subgroup (ℍ ≃ᵢ ℍ)}
    {p x : ℍ} (cov : IsCompactHyperbolicSurfaceCover U Γ) (hp : p ∈ U)
    (hx : x ∈ frontier (cell U Γ p)) (hxU : x ∈ interior U) :
    ∃ g : Γ, g ≠ 1 ∧ dist x p = dist x (deck g p) := by
  rw [frontier, (closed_cell cov).closure_eq] at hx
  by_contra! hn
  have he (g : Γ) (hg : g ≠ 1) : dist x p < dist x (deck g p) :=
    lt_of_le_of_ne (hx.1.2 g) (hn g hg)
  exact hx.2 (mem_interior_cell_of_strict cov hp hxU he)

private lemma disjoint_cell_interiors {U : Set ℍ} {Γ : Subgroup (ℍ ≃ᵢ ℍ)} {p : ℍ}
    (cov : IsCompactHyperbolicSurfaceCover U Γ) (hp : p ∈ U) :
    Pairwise fun g h : Γ =>
      Disjoint (deck g '' interior (cell U Γ p)) (deck h '' interior (cell U Γ p)) := by
  intro g h hne
  rw [Set.disjoint_left]
  intro x hx hy
  let V := (deck g '' interior (cell U Γ p)) ∩ (deck h '' interior (cell U Γ p))
  have hVo : IsOpen V := ((g : ℍ ≃ᵢ ℍ).toHomeomorph.isOpenMap _ isOpen_interior).inter
    ((h : ℍ ≃ᵢ ℍ).toHomeomorph.isOpenMap _ isOpen_interior)
  have hVU : V ⊆ U := by
    rintro y ⟨⟨z, hz, rfl⟩, _⟩
    exact deck_stays cov g (interior_subset hz).1
  let W := deck g⁻¹ '' V
  have hWo : IsOpen W := (↑(g⁻¹ : Γ) : ℍ ≃ᵢ ℍ).toHomeomorph.isOpenMap _ hVo
  have hWne : W.Nonempty := ⟨_, mem_image_of_mem _ (show x ∈ V from ⟨hx, hy⟩)⟩
  obtain ⟨y, hyW, _, hty⟩ := generic_centers cov
    (F := ∅) countable_empty (by simp) (X := {p}) (countable_singleton p)
    (singleton_subset_iff.mpr hp) hWo hWne
  obtain ⟨w, ⟨⟨a, ha, haw⟩, ⟨b, hb, hbw⟩⟩, rfl⟩ := hyW
  have hea : deck g⁻¹ w = a := by rw [← haw, deck_inv]
  have heg : g⁻¹ * h ≠ 1 := fun he => hne (inv_mul_eq_one.mp he)
  have hei : (g⁻¹ * h)⁻¹ ≠ 1 := fun he => heg (inv_eq_one.mp he)
  have hA : dist (deck g⁻¹ w) p ≤ dist (deck g⁻¹ w) (deck (g⁻¹ * h) p) := by
    rw [hea]
    exact (interior_subset ha).2 _
  have hB : dist (deck g⁻¹ w) (deck (g⁻¹ * h) p) ≤ dist (deck g⁻¹ w) p := by
    rw [← hbw, ← deck_mul, deck_dist]
    calc
      dist b p ≤ dist b (deck (g⁻¹ * h)⁻¹ p) := (interior_subset hb).2 _
      _ = dist (deck (g⁻¹ * h) b) p := by
        rw [← deck_dist (g⁻¹ * h) b (deck (g⁻¹ * h)⁻¹ p), ← deck_mul, mul_inv_cancel, deck_one]
  have hn := hty p (mem_singleton p) (g⁻¹ * h)⁻¹ hei
  apply hn
  rw [dist_comm p, ← deck_dist (g⁻¹ * h) p (deck (g⁻¹ * h)⁻¹ (deck g⁻¹ w)),
    ← deck_mul, mul_inv_cancel, deck_one, dist_comm (deck (g⁻¹ * h) p)]
  exact hA.antisymm hB

private def chord (x y : ℍ) : Set ℍ :=
  klein ⁻¹' {q | ∃ t : ℝ, q = klein x + t • (klein y - klein x)}

private lemma chord_is_line {x y : ℍ} (h : x ≠ y) : IsGeodesicLine (chord x y) := by
  refine ⟨⟨x, 0, by simp⟩, klein x, klein y - klein x, ?_, rfl⟩
  exact sub_ne_zero.mpr (fun he => h (klein_injective he.symm))

private lemma line_subset_chord {L : Set ℍ} (hL : IsGeodesicLine L)
    {x y : ℍ} (hx : x ∈ L) (hy : y ∈ L) (hne : x ≠ y) : L ⊆ chord x y := by
  obtain ⟨_, u, v, _, rfl⟩ := hL
  obtain ⟨s, hs⟩ := hx
  obtain ⟨t, ht⟩ := hy
  have hst : t - s ≠ 0 := by
    intro he
    exact hne (klein_injective (by rw [hs, ht, sub_eq_zero.mp he]))
  rintro z ⟨r, hr⟩
  refine ⟨(r - s) / (t - s), ?_⟩
  rw [hr, hs, ht]
  have he : (u + t • v) - (u + s • v) = (t - s) • v := by rw [sub_smul]; abel
  rw [he, smul_smul, div_mul_cancel₀ _ hst, sub_smul]
  abel

private lemma mem_chord_iff {x y z : ℍ} :
    z ∈ chord x y ↔ ∃ a b : ℝ, liftH z = a • liftH x + b • liftH y := by
  let k (w : ℍ) := (liftH w).2.2
  have hk (w : ℍ) : k w ≠ 0 := (liftH_time_pos w).ne'
  have hv (w : ℍ) : liftH w = k w • ((klein w).1, (klein w).2, (1 : ℝ)) :=
    liftH_eq_klein w
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨k z * (1 - t) / k x, k z * t / k y, ?_⟩
    rw [hv z, hv x, hv y, ht]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
      simp [smul_eq_mul] <;> field_simp [hk] <;> ring
  · rintro ⟨a, b, hab⟩
    rw [hv z, hv x, hv y] at hab
    have ht := congrArg (fun q : Lorentz => q.2.2) hab
    have h₁ := congrArg (fun q : Lorentz => q.1) hab
    have h₂ := congrArg (fun q : Lorentz => q.2.1) hab
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      mul_one] at ht h₁ h₂
    have he₁ : ((klein z).1 - (klein x).1) * k z =
        (b * k y) * ((klein y).1 - (klein x).1) := by
      linear_combination h₁ - (klein x).1 * ht
    have he₂ : ((klein z).2 - (klein x).2) * k z =
        (b * k y) * ((klein y).2 - (klein x).2) := by
      linear_combination h₂ - (klein x).2 * ht
    refine ⟨b * k y / k z, Prod.ext ?_ ?_⟩
    · simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul]
      apply mul_left_cancel₀ (hk z)
      field_simp [hk]
      linear_combination he₁
    · simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul]
      apply mul_left_cancel₀ (hk z)
      field_simp [hk]
      linear_combination he₂

private lemma iso_mem_chord (g : ℍ ≃ᵢ ℍ) {x y z : ℍ} (hz : z ∈ chord x y) :
    g z ∈ chord (g x) (g y) := by
  obtain ⟨a, b, he⟩ := mem_chord_iff.mp hz
  apply mem_chord_iff.mpr
  refine ⟨a, b, ?_⟩
  simpa only [map_add, map_smul, isoLift_liftH] using congrArg (isoLift g) he

private lemma klein_image_interior (S : Set ℍ) :
    klein '' interior S = interior (klein '' S) := by
  refine (openEmbedding_klein.isOpenMap.image_interior_subset S).antisymm ?_
  intro q hq
  obtain ⟨z, hz, rfl⟩ := interior_subset hq
  refine ⟨z, ?_, rfl⟩
  change z ∈ klein ⁻¹' interior (klein '' S) at hq
  rwa [openEmbedding_klein.isOpenMap.preimage_interior_eq_interior_preimage continuous_klein,
    preimage_image_eq _ klein_injective] at hq

private lemma cover_subset_closure_interior {U : Set ℍ} {Γ : Subgroup (ℍ ≃ᵢ ℍ)}
    (cov : IsCompactHyperbolicSurfaceCover U Γ) :
    U ⊆ closure (interior U) := by
  obtain ⟨_, hne, _, hconv, _, _, _, _, _, _⟩ := cov
  intro x hx
  have hne' : (interior (klein '' U)).Nonempty := by
    rw [← klein_image_interior]
    exact hne.image _
  have hmem : klein x ∈ closure (klein '' interior U) := by
    rw [klein_image_interior, hconv.closure_interior_eq_closure_of_nonempty_interior hne']
    exact subset_closure (mem_image_of_mem _ hx)
  change x ∈ klein ⁻¹' closure (klein '' interior U) at hmem
  rwa [openEmbedding_klein.isOpenMap.preimage_closure_eq_closure_preimage continuous_klein,
    preimage_image_eq _ klein_injective] at hmem

private lemma cover_not_compact {U : Set ℍ} {Γ : Subgroup (ℍ ≃ᵢ ℍ)}
    (cov : IsCompactHyperbolicSurfaceCover U Γ) : ¬ IsCompact U := by
  obtain ⟨_, _, hI, _, hline, _, _, _, _, _⟩ := cov
  intro hc
  have hclosed : IsClosed (klein '' U) := (hc.image continuous_klein).isClosed
  have hdisk : klein '' U ⊆ kleinDisk := by
    rintro q ⟨x, _, rfl⟩
    exact klein_mem_disk x
  have hbd : (frontier U).Nonempty := by
    by_contra! hz
    have hUo : IsOpen U := (isClopen_iff_frontier_eq_empty.mpr hz).2
    have he : klein '' U = univ :=
      IsClopen.eq_univ ⟨hclosed, openEmbedding_klein.isOpenMap _ hUo⟩
        ((show U.Nonempty from ⟨_, hI⟩).image _)
    have hm : ((1 : ℝ), (0 : ℝ)) ∈ kleinDisk := hdisk (he ▸ mem_univ _)
    norm_num [kleinDisk] at hm
  obtain ⟨x, hx⟩ := hbd
  obtain ⟨L, hL, hxL, hLU⟩ := hline x hx
  obtain ⟨_, u, v, hv, rfl⟩ := hL
  let f (t : ℝ) := u + t • v
  have hf : Continuous f := continuous_const.add (continuous_id.smul continuous_const)
  have he : f ⁻¹' (klein '' U) = f ⁻¹' kleinDisk := by
    refine (preimage_mono hdisk).antisymm ?_
    intro t ht
    have hd : f t ∈ kleinDisk := ht
    let z := kleinInv ⟨f t, hd⟩
    have hz : klein z = f t := klein_kleinInv ⟨f t, hd⟩
    have hzL : z ∈ klein ⁻¹' {q | ∃ t : ℝ, q = u + t • v} := ⟨t, hz⟩
    have hzU := frontier_subset_closure (hLU hzL)
    rw [hc.isClosed.closure_eq] at hzU
    exact ⟨z, hzU, hz⟩
  have hn : (f ⁻¹' (klein '' U)).Nonempty := by
    obtain ⟨t, ht⟩ := hxL
    exact ⟨t, ⟨x, (hc.isClosed.closure_eq ▸ frontier_subset_closure hx), ht⟩⟩
  have hall : f ⁻¹' kleinDisk = univ := by
    rw [← he]
    exact IsClopen.eq_univ ⟨hclosed.preimage hf, he ▸ open_kleinDisk.preimage hf⟩ hn
  by_cases hv₁ : v.1 = 0
  · have hv₂ : v.2 ≠ 0 := fun h => hv (Prod.ext hv₁ h)
    have hh : (f ((1 - u.2) / v.2)).2 = 1 := by simp [f, smul_eq_mul, div_mul_cancel₀ _ hv₂]
    have hm : f ((1 - u.2) / v.2) ∈ kleinDisk :=
      show (1 - u.2) / v.2 ∈ f ⁻¹' kleinDisk from hall ▸ mem_univ _
    change 0 < 1 - (f _).1 ^ 2 - (f _).2 ^ 2 at hm
    rw [hh] at hm
    nlinarith
  · have hh : (f ((1 - u.1) / v.1)).1 = 1 := by simp [f, smul_eq_mul, div_mul_cancel₀ _ hv₁]
    have hm : f ((1 - u.1) / v.1) ∈ kleinDisk :=
      show (1 - u.1) / v.1 ∈ f ⁻¹' kleinDisk from hall ▸ mem_univ _
    change 0 < 1 - (f _).1 ^ 2 - (f _).2 ^ 2 at hm
    rw [hh] at hm
    nlinarith

private lemma cell_has_internal_frontier {U : Set ℍ} {Γ : Subgroup (ℍ ≃ᵢ ℍ)} {p : ℍ}
    (cov : IsCompactHyperbolicSurfaceCover U Γ) (hp : p ∈ interior U) :
    (frontier (cell U Γ p) ∩ interior U).Nonempty := by
  let D := cell U Γ p
  have hDc : IsClosed D := closed_cell cov
  have hDp : p ∈ interior D := center_in_interior_cell cov hp
  have hDne : ∃ y ∈ interior U, y ∉ D := by
    by_contra! hn
    have he : D = U := Subset.antisymm (fun _ hx => hx.1)
      ((cover_subset_closure_interior cov).trans (closure_minimal hn hDc))
    exact cover_not_compact cov (he ▸ compact_cell cov)
  obtain ⟨y, hy, hyD⟩ := hDne
  have hv : Convex ℝ (klein '' U) := cov.2.2.2.1
  have hconn : IsPreconnected (klein '' interior U) := by
    rw [klein_image_interior]
    exact hv.interior.isPreconnected
  by_contra! hnone
  let A := klein '' interior D
  let B := klein '' Dᶜ
  have hsub : klein '' interior U ⊆ A ∪ B := by
    rintro _ ⟨z, hz, rfl⟩
    by_cases hzD : z ∈ D
    · left
      refine ⟨z, ?_, rfl⟩
      by_contra hin
      have hzF : z ∈ frontier D := by
        rw [frontier, hDc.closure_eq]
        exact ⟨hzD, hin⟩
      have : z ∈ frontier D ∩ interior U := ⟨hzF, hz⟩
      exact Set.notMem_empty z (hnone ▸ this)
    · exact Or.inr ⟨z, hzD, rfl⟩
  have hA : IsOpen A := openEmbedding_klein.isOpenMap _ isOpen_interior
  have hB : IsOpen B := openEmbedding_klein.isOpenMap _ hDc.isOpen_compl
  obtain ⟨_, _, ⟨x₁, hx₁, rfl⟩, ⟨x₂, hx₂, he⟩⟩ :=
    hconn A B hA hB hsub
      ⟨klein p, mem_image_of_mem _ hp, mem_image_of_mem _ hDp⟩
      ⟨klein y, mem_image_of_mem _ hy, mem_image_of_mem _ hyD⟩
  exact hx₂ ((klein_injective he).symm ▸ interior_subset hx₁)

private lemma center_window {U : Set ℍ} {Γ : Subgroup (ℍ ≃ᵢ ℍ)}
    (cov : IsCompactHyperbolicSurfaceCover U Γ) :
    ∃ V : Set ℍ, IsOpen V ∧ V.Nonempty ∧ V ⊆ interior U ∧
      ∀ p ∈ V, UpperHalfPlane.I ∈ cell U Γ p := by
  let o := UpperHalfPlane.I
  have ho : o ∈ U := cov.2.2.1
  let T := {g : Γ | dist o (deck g o) ≤ 1} \ {1}
  have hT : T.Finite := (orbit_finite_in_ball cov ho o 1).subset diff_subset
  let E := (fun g : Γ => deck g o) '' T
  have hE : IsClosed E := (hT.image _).isClosed
  have hoE : o ∈ Eᶜ := by
    rintro ⟨g, hg, he⟩
    exact hg.2 (deck_free_orbit cov ho (he.trans (deck_one o).symm))
  obtain ⟨r, hr, hrE⟩ := Metric.isOpen_iff.mp hE.isOpen_compl o hoE
  let δ := min r 1
  have hδ : 0 < δ := lt_min hr zero_lt_one
  have hsep (g : Γ) (hg : g ≠ 1) : δ ≤ dist o (deck g o) := by
    by_contra! hn
    have hgT : g ∈ T := ⟨le_trans hn.le (min_le_right _ _), hg⟩
    apply hrE (show deck g o ∈ Metric.ball o r by
      rw [Metric.mem_ball, dist_comm]
      exact hn.trans_le (min_le_left _ _))
    exact mem_image_of_mem _ hgT
  let V := interior U ∩ Metric.ball o (δ / 3)
  have hV : V.Nonempty := by
    have := Metric.mem_closure_iff.mp (cover_subset_closure_interior cov ho)
      (δ / 3) (by positivity)
    obtain ⟨p, hp, hpo⟩ := this
    exact ⟨p, hp, Metric.mem_ball.mpr (by simpa only [dist_comm] using hpo)⟩
  refine ⟨V, isOpen_interior.inter Metric.isOpen_ball, hV, inter_subset_left, ?_⟩
  intro p hp
  refine ⟨ho, ?_⟩
  intro g
  by_cases hg : g = 1
  · simp [hg, deck_one]
  have hpo := Metric.mem_ball.mp hp.2
  have ht := dist_triangle o (deck g p) (deck g o)
  rw [deck_dist] at ht
  rw [dist_comm o p]
  linarith [hsep g hg]

private lemma deck_stays_interior {U : Set ℍ} {Γ : Subgroup (ℍ ≃ᵢ ℍ)}
    (cov : IsCompactHyperbolicSurfaceCover U Γ) (g : Γ) {x : ℍ}
    (hx : x ∈ interior U) : deck g x ∈ interior U := by
  have hgU : deck g '' U = U := cov.2.2.2.2.2.2.1 g
  refine mem_interior_iff_mem_nhds.mpr ?_
  apply Filter.mem_of_superset
    (IsOpen.mem_nhds (((g : ℍ ≃ᵢ ℍ).toHomeomorph.isOpenMap) _ isOpen_interior)
      (mem_image_of_mem (deck g) hx))
  calc
    deck g '' interior U ⊆ deck g '' U := image_mono interior_subset
    _ = U := hgU

private lemma vertex_mem_carrier (R : GeodesicPolygon) (i : Fin (R.extraSides + 3)) :
    R.vertex i ∈ R.carrier := by
  apply (closure_minimal (Subset.refl _) R.compact.isClosed)
  apply frontier_subset_closure
  rw [R.frontier_eq]
  exact mem_iUnion.mpr ⟨i, left_mem_segment ℝ _ _⟩

private def orbitVertices (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (R : GeodesicPolygon) : Set ℍ :=
  {x | ∃ (i : Fin (R.extraSides+3)) (g : Γ), deck g (R.vertex i) = x}

private lemma orbitVertices_countable {U : Set ℍ} {Γ : Subgroup (ℍ ≃ᵢ ℍ)}
    (cov : IsCompactHyperbolicSurfaceCover U Γ) (R : GeodesicPolygon) :
    (orbitVertices Γ R).Countable := by
  letI : Countable Γ := countable_deck cov
  convert Set.countable_range (fun q : Fin (R.extraSides+3) × Γ => deck q.2 (R.vertex q.1)) using 1
  ext x
  exact ⟨fun ⟨i, g, he⟩ => ⟨(i, g), he⟩, fun ⟨⟨i, g⟩, he⟩ => ⟨i, g, he⟩⟩

private lemma orbitVertices_stays {U : Set ℍ} {Γ : Subgroup (ℍ ≃ᵢ ℍ)}
    (cov : IsCompactHyperbolicSurfaceCover U Γ) {R : GeodesicPolygon}
    (hR : R.carrier ⊆ U) : orbitVertices Γ R ⊆ U := by
  rintro _ ⟨i, g, rfl⟩
  exact deck_stays cov g (hR (vertex_mem_carrier R i))

private lemma orbitVertices_deck {Γ : Subgroup (ℍ ≃ᵢ ℍ)} {R : GeodesicPolygon}
    (g : Γ) {x : ℍ} (hx : x ∈ orbitVertices Γ R) : deck g x ∈ orbitVertices Γ R := by
  obtain ⟨i, k, rfl⟩ := hx
  exact ⟨i, g * k, deck_mul g k _⟩

private def joinLines (A B : Set ℍ) : Set (Set ℍ) :=
  {L | ∃ x ∈ A, ∃ y ∈ B, x ≠ y ∧ L = chord x y}

private lemma joinLines_countable {A B : Set ℍ} (hA : A.Countable) (hB : B.Countable) :
    (joinLines A B).Countable := by
  letI : Countable A := hA.to_subtype
  letI : Countable B := hB.to_subtype
  apply (Set.countable_range (fun q : A × B => chord q.1 q.2)).mono
  rintro _ ⟨x, hx, y, hy, _, rfl⟩
  exact ⟨(⟨x, hx⟩, ⟨y, hy⟩), rfl⟩

private lemma joinLines_geodesic {A B : Set ℍ} {L : Set ℍ} (hL : L ∈ joinLines A B) :
    IsGeodesicLine L := by
  obtain ⟨x, _, y, _, hxy, rfl⟩ := hL
  exact chord_is_line hxy

private lemma dist_le_iff_linear {x a b : ℍ} :
    dist x a ≤ dist x b ↔
      (row a b).2.2 ≤ (row a b).1 * (klein x).1 + (row a b).2.1 * (klein x).2 := by
  have he : Real.cosh (dist x b) - Real.cosh (dist x a) =
      (liftH x).2.2 *
        ((row a b).1 * (klein x).1 + (row a b).2.1 * (klein x).2 - (row a b).2.2) := by
    rw [← lorentz_liftH, ← lorentz_liftH, liftH_eq_klein x]
    simp only [lorentz, row, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul, mul_one]
    ring
  have hc := Real.cosh_strictMonoOn.le_iff_le
    (show dist x a ∈ Ici 0 from dist_nonneg) (show dist x b ∈ Ici 0 from dist_nonneg)
  rw [← hc, ← sub_nonneg, he]
  exact (mul_nonneg_iff_of_pos_left (liftH_time_pos x)).trans sub_nonneg

private lemma convex_klein_cell {U : Set ℍ} {Γ : Subgroup (ℍ ≃ᵢ ℍ)} (p : ℍ)
    (cov : IsCompactHyperbolicSurfaceCover U Γ) : Convex ℝ (klein '' cell U Γ p) := by
  have he : klein '' cell U Γ p = (klein '' U) ∩ ⋂ g : Γ,
      {z | (row p (deck g p)).2.2 ≤
        (row p (deck g p)).1 * z.1 + (row p (deck g p)).2.1 * z.2} := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨mem_image_of_mem _ hx.1, mem_iInter.mpr fun g => dist_le_iff_linear.mp (hx.2 g)⟩
    · rintro ⟨⟨x, hx, rfl⟩, hz⟩
      exact ⟨x, ⟨hx, fun g => dist_le_iff_linear.mpr (mem_iInter.mp hz g)⟩, rfl⟩
  rw [he]
  apply cov.2.2.2.1.inter (convex_iInter fun g => ?_)
  rintro x hx y hy a b ha hb hab
  let r := row p (deck g p)
  change r.2.2 ≤ r.1 * x.1 + r.2.1 * x.2 at hx
  change r.2.2 ≤ r.1 * y.1 + r.2.1 * y.2 at hy
  change r.2.2 ≤ r.1 * (a • x + b • y).1 + r.2.1 * (a • x + b • y).2
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  have hh := congrArg (fun t : ℝ => t * r.2.2) hab
  linear_combination mul_nonneg ha (sub_nonneg.mpr hx) +
    mul_nonneg hb (sub_nonneg.mpr hy) - hh

private lemma klein_frontier_eq (S : Set ℍ) (hS : IsClosed S)
    (hK : IsClosed (klein '' S)) : klein '' frontier S = frontier (klein '' S) := by
  rw [frontier, frontier, hS.closure_eq, hK.closure_eq, ← klein_image_interior]
  exact image_diff klein_injective _ _

private lemma double_tie_of_extreme {U : Set ℍ} {Γ : Subgroup (ℍ ≃ᵢ ℍ)} {p x : ℍ}
    (cov : IsCompactHyperbolicSurfaceCover U Γ) (hp : p ∈ U)
    (hx : x ∈ cell U Γ p) (hxi : x ∈ interior U)
    (he : ∀ y ∈ klein '' cell U Γ p, ∀ z ∈ klein '' cell U Γ p,
      (2⁻¹ : ℝ) • y + (2⁻¹ : ℝ) • z = klein x → y = z) :
    ∃ g h : Γ, g ≠ 1 ∧ h ≠ 1 ∧ g ≠ h ∧
      dist x p = dist x (deck g p) ∧ dist x p = dist x (deck h p) := by
  obtain ⟨W, hWo, hxW, hW⟩ := keep_strict cov hp x
  let V := W ∩ interior U
  have hV : IsOpen (klein '' V) := openEmbedding_klein.isOpenMap _ (hWo.inter isOpen_interior)
  have hxV : klein x ∈ klein '' V := mem_image_of_mem _ ⟨hxW, hxi⟩
  by_contra! hn
  let T : Set Γ := {g | g ≠ 1 ∧ dist x p = dist x (deck g p)}
  have ht : T.Subsingleton := by
    intro g hg h hh
    by_contra hgh
    exact hn g h hg.1 hh.1 hgh hg.2 hh.2
  have hd : ∃ d : ℝ × ℝ, d ≠ 0 ∧ ∀ g ∈ T,
      (row p (deck g p)).1 * d.1 + (row p (deck g p)).2.1 * d.2 = 0 := by
    by_cases hT : T.Nonempty
    · obtain ⟨g, hg⟩ := hT
      let r := row p (deck g p)
      have hxg := tied_linear (x := p) (y := deck g p) (p := x)
        (by simpa only [dist_comm] using hg.2)
      refine ⟨(-r.2.1, r.1), ?_, ?_⟩
      · intro hz
        have h1 : r.1 = 0 := congrArg Prod.snd hz
        have h2 : r.2.1 = 0 := neg_eq_zero.mp (congrArg Prod.fst hz)
        change r.1 * (klein x).1 + r.2.1 * (klein x).2 = r.2.2 at hxg
        have h3 : r.2.2 = 0 := by simpa [h1, h2] using hxg.symm
        have hpg : p ≠ deck g p := fun h =>
          hg.1 (deck_free_orbit cov hp (h.symm.trans (deck_one p).symm))
        exact row_ne_zero hpg (Prod.ext h1 (Prod.ext h2 h3))
      · intro k hk
        rw [ht hk hg]
        change r.1 * (-r.2.1) + r.2.1 * r.1 = 0
        ring
    · refine ⟨(1, 0), by norm_num [Prod.ext_iff], ?_⟩
      exact fun g hg => (hT ⟨g, hg⟩).elim
  obtain ⟨d, hd, hdt⟩ := hd
  let f : ℝ → ℝ × ℝ := fun t => klein x + t • d
  have hf : Continuous f := continuous_const.add (continuous_id.smul continuous_const)
  have hf0 : (0 : ℝ) ∈ f ⁻¹' (klein '' V) := by simpa [f] using hxV
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (hV.preimage hf) 0 hf0
  have hm (t : ℝ) (hb : t ∈ Metric.ball (0 : ℝ) r) : f t ∈ klein '' cell U Γ p := by
    obtain ⟨y, hy, hyf⟩ := hball hb
    refine ⟨y, ⟨interior_subset hy.2, fun g => ?_⟩, hyf⟩
    by_cases hg : g = 1
    · simp [hg, deck_one]
    · by_cases htg : g ∈ T
      · rw [dist_le_iff_linear, hyf]
        have he := tied_linear (x := p) (y := deck g p) (p := x)
          (by simpa only [dist_comm] using htg.2)
        have hv := hdt g htg
        simp only [f, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        nlinarith [mul_eq_zero_of_left hv t]
      · have hlt : dist x p < dist x (deck g p) :=
          lt_of_le_of_ne (hx.2 g) (fun h => htg ⟨hg, h⟩)
        exact (hW y hy.1 g hlt).le
  have ha : r / 2 ∈ Metric.ball (0 : ℝ) r := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    linarith
  have hb : -(r / 2) ∈ Metric.ball (0 : ℝ) r := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos (by positivity)]
    linarith
  have heq := he _ (hm _ ha) _ (hm _ hb) (by
    ext <;> simp only [f, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring)
  have h₁ := congrArg Prod.fst heq
  have h₂ := congrArg Prod.snd heq
  simp only [f, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h₁ h₂
  have hz₁ : r * d.1 = 0 := by linear_combination h₁
  have hz₂ : r * d.2 = 0 := by linear_combination h₂
  exact hd (Prod.ext ((mul_eq_zero.mp hz₁).resolve_left hr.ne')
    ((mul_eq_zero.mp hz₂).resolve_left hr.ne'))

private abbrev Plane := ℝ × ℝ

private def affineLine (x v : Plane) : Set Plane :=
  {y | ∃ t : ℝ, y = x + t • v}

private lemma local_flat_frontier {C : Set Plane} (hc : Convex ℝ C)
    (hne : (interior C).Nonempty) {x v : Plane} (hx : x ∉ interior C) (hv : v ≠ 0)
    {ε : ℝ} (hε : 0 < ε) (hseg : ∀ t : ℝ, |t| < ε → x + t • v ∈ C) :
    ∃ (f : Plane →L[ℝ] ℝ) (W : Set Plane), f ≠ 0 ∧ IsOpen W ∧ x ∈ W ∧
      (∀ y ∈ closure C, f x ≤ f y) ∧ W ∩ frontier C ⊆ {y | f y = f x} := by
  obtain ⟨w, hw⟩ := hne
  obtain ⟨f, hf⟩ := geometric_hahn_banach_point_open hc.interior isOpen_interior hx
  have hfcl : ∀ y ∈ closure C, f x ≤ f y := by
    intro y hy
    apply closure_minimal (fun z hz => (hf z hz).le)
      (isClosed_le continuous_const f.continuous)
    rwa [hc.closure_interior_eq_closure_of_nonempty_interior ⟨w, hw⟩]
  have hfw : f x < f w := hf w hw
  have hfplus := hfcl _ (subset_closure (hseg (ε / 2) (by rw [abs_of_pos (by positivity)]; linarith)))
  have hfminus := hfcl _ (subset_closure (hseg (-(ε / 2))
    (by rw [abs_neg, abs_of_pos (by positivity)]; linarith)))
  simp only [map_add, map_smul, smul_eq_mul] at hfplus hfminus
  have hfv : f v = 0 := by
    by_contra hn
    rcases lt_or_gt_of_ne hn with hn | hn
    · nlinarith [mul_neg_of_pos_of_neg (show 0 < ε / 2 by positivity) hn]
    · nlinarith [mul_pos (show 0 < ε / 2 by positivity) hn]
  let u := w - x
  have hfu : 0 < f u := by simpa [u, map_sub, sub_pos] using hfw
  let d := v.1 * u.2 - v.2 * u.1
  have hd : d ≠ 0 := by
    intro hz
    have hu : ∃ t : ℝ, u = t • v := by
      by_cases hv1 : v.1 = 0
      · have hv2 : v.2 ≠ 0 := fun e => hv (Prod.ext hv1 e)
        refine ⟨u.2 / v.2, Prod.ext ?_ ?_⟩
        · change u.1 = (u.2 / v.2) * v.1
          rw [hv1, mul_zero]
          change v.1 * u.2 - v.2 * u.1 = 0 at hz
          rw [hv1, zero_mul, zero_sub, neg_eq_zero] at hz
          exact (mul_eq_zero.mp hz).resolve_left hv2
        · change u.2 = (u.2 / v.2) * v.2
          field_simp
      · refine ⟨u.1 / v.1, Prod.ext ?_ ?_⟩
        · change u.1 = (u.1 / v.1) * v.1
          field_simp
        · change u.2 = (u.1 / v.1) * v.2
          field_simp
          change v.1 * u.2 - v.2 * u.1 = 0 at hz
          linear_combination hz
    obtain ⟨t, ht⟩ := hu
    rw [ht, map_smul, hfv, smul_zero] at hfu
    exact (lt_irrefl 0) hfu
  let α : Plane → ℝ := fun y => ((y.1 - x.1) * u.2 - (y.2 - x.2) * u.1) / d
  let β : Plane → ℝ := fun y => (v.1 * (y.2 - x.2) - v.2 * (y.1 - x.1)) / d
  have hα : Continuous α := by fun_prop
  have hβ : Continuous β := by fun_prop
  have coords (y : Plane) : y = x + α y • v + β y • u := by
    apply Prod.ext
    · change y.1 = x.1 + α y * v.1 + β y * u.1
      dsimp [α, β]
      field_simp [hd]
      dsimp [d]
      ring
    · change y.2 = x.2 + α y * v.2 + β y * u.2
      dsimp [α, β]
      field_simp [hd]
      dsimp [d]
      ring
  let W := {y : Plane | |α y| < ε / 2} ∩ {y : Plane | β y < 1 / 2}
  have hW : IsOpen W := (isOpen_lt hα.abs continuous_const).inter (isOpen_lt hβ continuous_const)
  have hxW : x ∈ W := by
    constructor
    · show |α x| < ε / 2
      simpa [α] using (show 0 < ε / 2 by positivity)
    · norm_num [β]
  have hfne : f ≠ 0 := by
    intro hf0
    simpa [hf0] using hfw
  refine ⟨f, W, hfne, hW, hxW, hfcl, ?_⟩
  rintro y ⟨hy, hyF⟩
  have he : f y = f x + β y * f u := by
    calc
      f y = f (x + α y • v + β y • u) := congrArg f (coords y)
      _ = _ := by simp [hfv, smul_eq_mul]
  have hbnon : 0 ≤ β y := by
    have h := hfcl y (frontier_subset_closure hyF)
    rw [he] at h
    exact nonneg_of_mul_nonneg_left (by linarith : 0 ≤ β y * f u) hfu
  by_cases hb : β y = 0
  · simpa [hb] using he
  exfalso
  have hb2 : β y < 1 / 2 := hy.2
  have ha : |α y| < ε / 2 := hy.1
  have ht : 0 < 1 - β y := by linarith
  let t := α y / (1 - β y)
  have htseg : |t| < ε := by
    rw [abs_div, abs_of_pos ht, div_lt_iff₀ ht]
    nlinarith [mul_pos hε (show 0 < 1 / 2 - β y by linarith)]
  have hty : y = (1 - β y) • (x + t • v) + β y • w := by
    have hprod : (1 - β y) * t = α y := mul_div_cancel₀ _ ht.ne'
    conv_lhs => rw [coords y]
    apply Prod.ext
    · change x.1 + α y * v.1 + β y * (w.1 - x.1) =
        (1 - β y) * (x.1 + t * v.1) + β y * w.1
      linear_combination -v.1 * hprod
    · change x.2 + α y * v.2 + β y * (w.2 - x.2) =
        (1 - β y) * (x.2 + t * v.2) + β y * w.2
      linear_combination -v.2 * hprod
  exact hyF.2 (hc.openSegment_self_interior_subset_interior (hseg t htseg) hw
    ⟨1 - β y, β y, ht, lt_of_le_of_ne hbnon (Ne.symm hb), by ring, hty.symm⟩)

private def SupportingLine (C M : Set Plane) : Prop :=
  ∃ (f : Plane →L[ℝ] ℝ) (c : ℝ), f ≠ 0 ∧ M = {y | f y = c} ∧ ∀ y ∈ C, c ≤ f y

private lemma local_cover_frontier {U : Set ℍ} {Γ : Subgroup (ℍ ≃ᵢ ℍ)}
    (cov : IsCompactHyperbolicSurfaceCover U Γ) {z : ℍ} (hz : z ∈ frontier U) :
    ∃ W M : Set Plane, IsOpen W ∧ klein z ∈ W ∧ SupportingLine (klein '' U) M ∧
      W ∩ (klein '' frontier U) ⊆ M := by
  obtain ⟨hclosed, hu, _, hc, hbd, _, _, _, _, _⟩ := cov
  obtain ⟨L, ⟨_, u, v, hv, he⟩, hzL, hLU⟩ := hbd z hz
  obtain ⟨t₀, ht₀⟩ : ∃ t : ℝ, klein z = u + t • v := by
    rw [he] at hzL
    exact hzL
  let path : ℝ → Plane := fun t => klein z + t • v
  have hpath : Continuous path := continuous_const.add (continuous_id.smul continuous_const)
  have hp0 : (0 : ℝ) ∈ path ⁻¹' kleinDisk := by simpa [path] using klein_mem_disk z
  obtain ⟨ε, hε, hεball⟩ := Metric.isOpen_iff.mp (open_kleinDisk.preimage hpath) 0 hp0
  have hζ : klein z ∉ interior (klein '' U) := by
    rw [← klein_image_interior]
    rintro ⟨q, hq, hqz⟩
    exact hz.2 (klein_injective hqz ▸ hq)
  have hseg (t : ℝ) (ht : |t| < ε) : klein z + t • v ∈ klein '' U := by
    have hd : path t ∈ kleinDisk := hεball (by simpa [Metric.mem_ball, Real.dist_eq] using ht)
    let q := kleinInv ⟨path t, hd⟩
    have hq : klein q = path t := klein_kleinInv _
    refine ⟨q, ?_, hq⟩
    have hqL : q ∈ L := by
      rw [he]
      refine ⟨t₀ + t, ?_⟩
      rw [hq, add_smul]
      dsimp [path]
      rw [ht₀, add_assoc]
    exact hclosed.closure_eq ▸ frontier_subset_closure (hLU hqL)
  have hin : (interior (klein '' U)).Nonempty := by
    rw [← klein_image_interior]
    exact hu.image _
  obtain ⟨f, W, hf, hWo, hWz, hsu, hW⟩ := local_flat_frontier hc hin hζ hv hε hseg
  refine ⟨W, {y | f y = f (klein z)}, hWo, hWz,
    ⟨f, f (klein z), hf, rfl, fun y hy => hsu y (subset_closure hy)⟩, ?_⟩
  rintro _ ⟨hyW, y, hy, rfl⟩
  apply hW
  refine ⟨hyW, subset_closure (mem_image_of_mem _ (hclosed.closure_eq ▸ frontier_subset_closure hy)), ?_⟩
  rw [← klein_image_interior]
  rintro ⟨q, hq, hqy⟩
  exact hy.2 (klein_injective hqy ▸ hq)

private lemma cell_frontier_finite_lines {U : Set ℍ} {Γ : Subgroup (ℍ ≃ᵢ ℍ)} {p : ℍ}
    (cov : IsCompactHyperbolicSurfaceCover U Γ) (hp : p ∈ U) :
    ∃ S : Finset (Set Plane), (∀ M ∈ S, SupportingLine (klein '' cell U Γ p) M) ∧
      ∀ z ∈ frontier (klein '' cell U Γ p), ∃ M ∈ S, z ∈ M := by
  classical
  let D := cell U Γ p
  let C := klein '' D
  let K := D ∩ frontier U
  have hc := compact_cell (p := p) cov
  have hKC : IsCompact (klein '' K) :=
    (hc.inter_right isClosed_frontier).image openEmbedding_klein.continuous
  have hlocal (x : klein '' K) :
      ∃ W M : Set Plane, IsOpen W ∧ (x : Plane) ∈ W ∧
        SupportingLine (klein '' U) M ∧ W ∩ (klein '' frontier U) ⊆ M := by
    obtain ⟨z, hz, he⟩ := x.2
    rw [← he]
    exact local_cover_frontier cov hz.2
  choose W M hWo hWx hM hW using hlocal
  obtain ⟨S₀, hS₀⟩ := hKC.elim_nhds_subcover' (fun x hx => W ⟨x, hx⟩)
    (fun x hx => (hWo ⟨x, hx⟩).mem_nhds (hWx ⟨x, hx⟩))
  obtain ⟨r, hr⟩ := hc.isBounded.subset_closedBall p
  let T : Set Γ := {g | g ≠ 1 ∧ ∃ x ∈ D, dist x p = dist x (deck g p)}
  have hT : T.Finite := (orbit_finite_in_ball cov hp p (2*r)).subset (by
    rintro g ⟨_, x, hx, he⟩
    have hd := Metric.mem_closedBall.mp (hr hx)
    have ht := dist_triangle p x (deck g p)
    rw [dist_comm p x, ← he] at ht
    exact ht.trans (by linarith))
  let F (g : Γ) : Plane →L[ℝ] ℝ :=
    (row p (deck g p)).1 • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (row p (deck g p)).2.1 • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hF (g : Γ) (y : Plane) :
      F g y = (row p (deck g p)).1 * y.1 + (row p (deck g p)).2.1 * y.2 := rfl
  let N (g : Γ) : Set Plane := {y | F g y = (row p (deck g p)).2.2}
  have hN (g : Γ) (hg : g ∈ T) : SupportingLine C (N g) := by
    obtain ⟨hg, z, _, hz⟩ := hg
    refine ⟨F g, _, ?_, rfl, ?_⟩
    · intro he
      have h₁ : (row p (deck g p)).1 = 0 := by
        simpa [hF] using congrArg (fun f : Plane →L[ℝ] ℝ => f (1, 0)) he
      have h₂ : (row p (deck g p)).2.1 = 0 := by
        simpa [hF] using congrArg (fun f : Plane →L[ℝ] ℝ => f (0, 1)) he
      have h₃ : (row p (deck g p)).2.2 = 0 := by
        have ht := tied_linear (x := p) (y := deck g p) (p := z)
          (by simpa only [dist_comm] using hz)
        simpa [h₁, h₂] using ht.symm
      have hpg : p ≠ deck g p := fun h =>
        hg (deck_free_orbit cov hp (h.symm.trans (deck_one p).symm))
      exact row_ne_zero hpg (Prod.ext h₁ (Prod.ext h₂ h₃))
    · rintro y ⟨z, hz, rfl⟩
      rw [hF]
      exact dist_le_iff_linear.mp (hz.2 g)
  refine ⟨S₀.image M ∪ hT.toFinset.image N, ?_, ?_⟩
  · intro A hA
    rcases Finset.mem_union.mp hA with hA | hA
    · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hA
      obtain ⟨f, c, hf, he, hs⟩ := hM x
      exact ⟨f, c, hf, he, fun y hy => hs y (image_mono (fun _ hz => hz.1) hy)⟩
    · obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hA
      exact hN g (hT.mem_toFinset.mp hg)
  · intro y hy
    rw [← klein_frontier_eq D (closed_cell cov) (hc.image openEmbedding_klein.continuous).isClosed] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    have hzD : z ∈ D := by
      change z ∈ cell U Γ p
      rw [← hc.isClosed.closure_eq]
      exact frontier_subset_closure hz
    by_cases hzi : z ∈ interior U
    · obtain ⟨g, hg, ht⟩ := interior_frontier_cell_has_tie cov hp hz hzi
      refine ⟨N g, Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨g, hT.mem_toFinset.mpr ⟨hg, z, hzD, ht⟩, rfl⟩), ?_⟩
      change F g (klein z) = _
      rw [hF]
      exact tied_linear (by simpa only [dist_comm] using ht)
    · have hzU : z ∈ frontier U := ⟨subset_closure hzD.1, hzi⟩
      have hzK : klein z ∈ klein '' K := mem_image_of_mem _ ⟨hzD, hzU⟩
      obtain ⟨x, hx⟩ := mem_iUnion.mp (hS₀ hzK)
      obtain ⟨hxS, hxW⟩ := mem_iUnion.mp hx
      exact ⟨M x, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x, hxS, rfl⟩),
        hW x ⟨hxW, mem_image_of_mem _ hzU⟩⟩

private lemma plane_functional_coordinates (f : Plane →L[ℝ] ℝ) (y : Plane) :
    f y = f (1, 0) * y.1 + f (0, 1) * y.2 := by
  have he : y = y.1 • ((1, 0) : Plane) + y.2 • ((0, 1) : Plane) := by
    ext <;> simp [smul_eq_mul]
  conv_lhs => rw [he, map_add, map_smul, map_smul]
  simp only [smul_eq_mul]
  ring

private lemma level_eq_line (f : Plane →L[ℝ] ℝ) (hf : f ≠ 0) (x : Plane) :
    ∃ v : Plane, v ≠ 0 ∧ {y | f y = f x} = affineLine x v := by
  let a := f (1, 0)
  let b := f (0, 1)
  let v : Plane := (-b, a)
  have hv : v ≠ 0 := by
    intro h
    have ha : a = 0 := congrArg Prod.snd h
    have hb : b = 0 := neg_eq_zero.mp (congrArg Prod.fst h)
    apply hf
    apply ContinuousLinearMap.ext
    intro y
    rw [plane_functional_coordinates]
    change a * y.1 + b * y.2 = 0
    simp [ha, hb]
  have hfv : f v = 0 := by
    rw [plane_functional_coordinates]
    change a * -b + b * a = 0
    ring
  refine ⟨v, hv, ?_⟩
  ext y
  constructor
  · intro hy
    change f y = f x at hy
    rw [plane_functional_coordinates f y, plane_functional_coordinates f x] at hy
    change a * y.1 + b * y.2 = a * x.1 + b * x.2 at hy
    by_cases ha : a = 0
    · have hb : b ≠ 0 := fun h => hv (Prod.ext (by simp [v, h]) ha)
      refine ⟨(y.1 - x.1) / (-b), Prod.ext ?_ ?_⟩
      · change y.1 = x.1 + (y.1 - x.1) / (-b) * (-b)
        field_simp
        ring
      · change y.2 = x.2 + (y.1 - x.1) / (-b) * a
        simp only [ha, mul_zero, add_zero]
        apply mul_left_cancel₀ hb
        simpa [ha] using hy
    · refine ⟨(y.2 - x.2) / a, Prod.ext ?_ ?_⟩
      · change y.1 = x.1 + (y.2 - x.2) / a * (-b)
        field_simp
        linear_combination hy
      · change y.2 = x.2 + (y.2 - x.2) / a * a
        field_simp
        ring
  · rintro ⟨t, rfl⟩
    change f (x + t • v) = f x
    simp [hfv]

private lemma affineLine_rebase {u v a b : Plane} (ha : a ∈ affineLine u v)
    (hb : b ∈ affineLine u v) (hab : a ≠ b) :
    affineLine u v = affineLine a (b - a) := by
  obtain ⟨s, hs⟩ := ha
  obtain ⟨t, ht⟩ := hb
  have hst : t - s ≠ 0 := by
    intro he
    exact hab (by rw [hs, ht, sub_eq_zero.mp he])
  have hba : b - a = (t - s) • v := by rw [hs, ht, sub_smul]; abel
  ext y
  constructor
  · rintro ⟨r, rfl⟩
    refine ⟨(r - s) / (t - s), ?_⟩
    rw [hba, smul_smul, div_mul_cancel₀ _ hst, hs, sub_smul]
    abel
  · rintro ⟨r, rfl⟩
    refine ⟨s + r * (t - s), ?_⟩
    rw [hba, hs, smul_smul, add_smul]
    abel

private lemma supporting_intersection_subsingleton {C M N : Set Plane}
    (hM : SupportingLine C M) (hN : SupportingLine C N) (hne : M ≠ N) :
    (M ∩ N).Subsingleton := by
  intro a ha b hb
  by_contra hab
  obtain ⟨f, c, hf, hMf, _⟩ := hM
  obtain ⟨g, d, hg, hNg, _⟩ := hN
  have haM : f a = c := by
    change a ∈ {y | f y = c}
    rw [← hMf]
    exact ha.1
  have haN : g a = d := by
    change a ∈ {y | g y = d}
    rw [← hNg]
    exact ha.2
  obtain ⟨u, _, hu⟩ := level_eq_line f hf a
  obtain ⟨v, _, hv⟩ := level_eq_line g hg a
  have hMu : M = affineLine a u := by rw [hMf, ← haM, hu]
  have hNv : N = affineLine a v := by rw [hNg, ← haN, hv]
  have heM := affineLine_rebase (hMu ▸ ha.1) (hMu ▸ hb.1) hab
  have heN := affineLine_rebase (hNv ▸ ha.2) (hNv ▸ hb.2) hab
  exact hne (hMu.trans (heM.trans (heN.symm.trans hNv.symm)))

private lemma supporting_intersection_extreme {C M N : Set Plane} {x y z : Plane}
    (hM : SupportingLine C M) (hN : SupportingLine C N) (hne : M ≠ N) (hx : x ∈ M ∩ N)
    (hy : y ∈ C) (hz : z ∈ C) (hm : (2⁻¹ : ℝ) • y + (2⁻¹ : ℝ) • z = x) : y = z := by
  have each {T : Set Plane} (hT : SupportingLine C T) (hxT : x ∈ T) : y ∈ T ∧ z ∈ T := by
    obtain ⟨f, c, _, rfl, hle⟩ := hT
    change f x = c at hxT
    have he := congrArg f hm
    simp only [map_add, map_smul, smul_eq_mul, hxT] at he
    constructor <;> change _ = c <;> linarith [hle y hy, hle z hz]
  exact supporting_intersection_subsingleton hM hN hne
    ⟨(each hM hx.1).1, (each hN hx.2).1⟩ ⟨(each hM hx.1).2, (each hN hx.2).2⟩

private lemma supporting_closed {C M : Set Plane} (h : SupportingLine C M) : IsClosed M := by
  obtain ⟨f, c, _, rfl, _⟩ := h
  exact isClosed_eq f.continuous continuous_const

private lemma preconnected_finite_cover {α ι : Type*} [TopologicalSpace α] [Finite ι]
    {A : Set α} (hA : IsPreconnected A) (hne : A.Nonempty) {M : ι → Set α}
    (hc : ∀ i, IsClosed (M i)) (hcov : A ⊆ ⋃ i, M i)
    (hdisj : ∀ i j, i ≠ j → A ∩ M i ∩ M j = ∅) :
    ∃ i, A ⊆ M i := by
  classical
  obtain ⟨a, ha⟩ := hne
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov ha)
  let B := ⋃ j : {j : ι // j ≠ i}, M j.1
  have hB : IsClosed B := isClosed_iUnion_of_finite fun _ => hc _
  have hAB : A ⊆ M i ∪ B := by
    intro x hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hcov hx)
    by_cases he : j = i
    · exact Or.inl (he ▸ hj)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨j, he⟩, hj⟩)
  have hcross : A ∩ (M i ∩ B) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro x ⟨hx, hxi, hxB⟩
    obtain ⟨j, hxj⟩ := mem_iUnion.mp hxB
    have hx' : x ∈ A ∩ M i ∩ M j := ⟨⟨hx, hxi⟩, hxj⟩
    exact Set.notMem_empty x (hdisj i j j.2.symm ▸ hx')
  refine ⟨i, ?_⟩
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp hA (M i) B (hc i) hB hAB hcross with h | h
  · exact h
  · have h' : a ∈ A ∩ (M i ∩ B) := ⟨ha, hi, h ha⟩
    exact (Set.notMem_empty a (hcross ▸ h')).elim

private def planarCorners (C : Set Plane) (S : Finset (Set Plane)) : Set Plane :=
  {z ∈ frontier C | ∃ M ∈ S, ∃ N ∈ S, M ≠ N ∧ z ∈ M ∩ N}

private lemma planarCorners_finite {C : Set Plane} {S : Finset (Set Plane)}
    (hs : ∀ M ∈ S, SupportingLine C M) : (planarCorners C S).Finite := by
  let P := {q : (↥S) × (↥S) // q.1 ≠ q.2}
  have hsub (q : P) : (q.1.1.val ∩ q.1.2.val).Subsingleton :=
    supporting_intersection_subsingleton (hs _ q.1.1.2) (hs _ q.1.2.2)
      (fun e => q.2 (Subtype.ext e))
  apply (Set.finite_iUnion fun q : P => (hsub q).finite).subset
  rintro z ⟨_, M, hM, N, hN, hMN, hz⟩
  exact mem_iUnion.mpr ⟨⟨(⟨M, hM⟩, ⟨N, hN⟩), fun e => hMN (congrArg Subtype.val e)⟩, hz⟩

private lemma frontier_arc_line {C : Set Plane} {S : Finset (Set Plane)}
    (hs : ∀ M ∈ S, SupportingLine C M)
    (hcov : ∀ z ∈ frontier C, ∃ M ∈ S, z ∈ M)
    {γ : ℝ → Plane} (hγ : Continuous γ) {a b : ℝ} (hab : a < b)
    (hfront : γ '' Ioo a b ⊆ frontier C) (havoid : Disjoint (γ '' Ioo a b) (planarCorners C S)) :
    ∃ M ∈ S, γ '' Icc a b ⊆ M := by
  have hcon := (isPreconnected_Ioo : IsPreconnected (Ioo a b)).image γ hγ.continuousOn
  have hne := (nonempty_Ioo.mpr hab).image γ
  obtain ⟨M, hM⟩ :=
    preconnected_finite_cover (ι := ↥S) hcon hne (M := fun i => i.val)
      (fun i => supporting_closed (hs _ i.2)) (by
        intro z hz
        obtain ⟨N, hN, hzN⟩ := hcov z (hfront hz)
        exact mem_iUnion.mpr ⟨⟨N, hN⟩, hzN⟩) (by
        intro i j hij
        apply eq_empty_iff_forall_notMem.mpr
        rintro z ⟨⟨hz, hzi⟩, hzj⟩
        exact Set.disjoint_left.mp havoid hz
          ⟨hfront hz, i, i.2, j, j.2, fun e => hij (Subtype.ext e), hzi, hzj⟩)
  refine ⟨M, M.2, ?_⟩
  rw [← closure_Ioo hab.ne]
  exact (image_closure_subset_closure_image hγ).trans
    (closure_minimal hM (supporting_closed (hs _ M.2)))

private lemma frontier_circle_parameter {C : Set Plane} (hc : Convex ℝ C)
    (hC : IsCompact C) (hi : (interior C).Nonempty) :
    ∃ γ : ℝ → Plane, Continuous γ ∧ Function.Periodic γ 1 ∧
      ∀ a : ℝ, (Ico a (a + 1)).InjOn γ ∧ γ '' Ico a (a + 1) = frontier C := by
  let e := Complex.equivRealProdCLM.symm
  let D := e '' C
  have hDe : (interior D).Nonempty := by
    change (interior (e.toHomeomorph '' C)).Nonempty
    rw [← e.toHomeomorph.image_interior]
    exact hi.image _
  have hDc : IsCompact D := hC.image e.continuous
  have hDv : Convex ℝ D := hc.linear_image e.toLinearMap
  obtain ⟨F, _, _, hF⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall hDv hDe hDc.isBounded
  let h := e.toHomeomorph.trans F
  have hh : h '' frontier C = Metric.sphere 0 1 := by
    calc
      h '' frontier C = F '' (e.toHomeomorph '' frontier C) :=
        (image_image (F : ℂ → ℂ) (e.toHomeomorph : Plane → ℂ) (frontier C)).symm
      _ = _ := by rw [e.toHomeomorph.image_frontier]; exact hF
  let B := AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero
  let γ : ℝ → Plane := fun t => h.symm (B (t : AddCircle (1 : ℝ)) : ℂ)
  have hγ : Continuous γ := h.symm.continuous.comp
    (continuous_subtype_val.comp (B.continuous.comp (AddCircle.continuous_mk' (1 : ℝ))))
  refine ⟨γ, hγ, fun t => ?_, fun a => ⟨?_, ?_⟩⟩
  · change h.symm (B ((t + 1 : ℝ) : AddCircle (1 : ℝ)) : ℂ) = _
    rw [AddCircle.coe_add_period]
  · intro s hs t ht hst
    exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) hs ht).mp
      (B.injective (Circle.coe_injective (h.symm.injective hst)))
  · ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      have hm : (B (t : AddCircle (1 : ℝ)) : ℂ) ∈ h '' frontier C := by
        rw [hh]
        exact (B (t : AddCircle (1 : ℝ))).2
      obtain ⟨y, hy, he⟩ := hm
      change h.symm _ ∈ frontier C
      rw [← he, h.symm_apply_apply]
      exact hy
    · intro hx
      have hm : h x ∈ Metric.sphere 0 1 := hh ▸ mem_image_of_mem _ hx
      let z : Circle := ⟨h x, hm⟩
      have hmem : B.symm z ∈ ((↑) : ℝ → AddCircle (1 : ℝ)) '' Ico a (a + 1) := by
        rw [AddCircle.coe_image_Ico_eq]
        trivial
      obtain ⟨t, ht, he⟩ := hmem
      refine ⟨t, ht, ?_⟩
      change h.symm (B (t : AddCircle (1 : ℝ)) : ℂ) = x
      rw [he, B.apply_symm_apply]
      exact h.symm_apply_apply x


private lemma supporting_ne_frontier_cover {C M : Set Plane} (hC : IsCompact C)
    (hi : (interior C).Nonempty) (hM : SupportingLine C M) : ¬ frontier C ⊆ M := by
  obtain ⟨f, c, hf, rfl, hle⟩ := hM
  have hex : ∃ v : Plane, 0 < f v := by
    by_contra! hn
    apply hf
    apply ContinuousLinearMap.ext
    intro v
    have hneg := hn (-v)
    rw [map_neg, neg_nonpos] at hneg
    exact le_antisymm (hn v) hneg
  obtain ⟨v, hv⟩ := hex
  have hgreater (x : Plane) (hx : x ∈ interior C) : ∃ y ∈ C, f x < f y := by
    let g : ℝ → Plane := fun t => x + t • v
    have hg : Continuous g := continuous_const.add (continuous_id.smul continuous_const)
    have hxg : (0 : ℝ) ∈ g ⁻¹' interior C := by simpa [g] using hx
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp (isOpen_interior.preimage hg) 0 hxg
    have hball : r / 2 ∈ Metric.ball (0 : ℝ) r := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
      linarith
    refine ⟨g (r / 2), interior_subset (hsub hball), ?_⟩
    change f x < f (x + (r / 2) • v)
    simp only [map_add, map_smul, smul_eq_mul, lt_add_iff_pos_right]
    positivity
  obtain ⟨x, hx⟩ := hi
  obtain ⟨z, hz, hmax⟩ := hC.exists_isMaxOn ⟨x, interior_subset hx⟩ f.continuous.continuousOn
  have hzi : z ∉ interior C := by
    intro h
    obtain ⟨y, hy, hxy⟩ := hgreater z h
    exact (not_lt_of_ge (hmax hy)) hxy
  have hzF : z ∈ frontier C := ⟨subset_closure hz, hzi⟩
  obtain ⟨y, hy, hxy⟩ := hgreater x hx
  have hcz : c < f z := ((hle x (interior_subset hx)).trans_lt hxy).trans_le (hmax hy)
  exact fun h => hcz.ne' (h hzF)


private lemma line_arc_segments {γ : ℝ → Plane} (hγ : Continuous γ)
    {a b : ℝ} (hab : a < b) (hinj : (Icc a b).InjOn γ)
    (hline : γ '' Icc a b ⊆ affineLine (γ a) (γ b - γ a)) :
    γ '' Icc a b = segment ℝ (γ a) (γ b) ∧
    γ '' Ioo a b = openSegment ℝ (γ a) (γ b) := by
  let x := γ a
  let y := γ b
  have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have hb : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  have hxy : y - x ≠ 0 := sub_ne_zero.mpr (fun e => hab.ne (hinj hb ha e).symm)
  obtain ⟨f, hf⟩ : ∃ f : Plane →L[ℝ] ℝ, f (y - x) ≠ 0 := by
    by_cases h : (y - x).1 = 0
    · refine ⟨ContinuousLinearMap.snd ℝ ℝ ℝ, ?_⟩
      exact fun h' => hxy (Prod.ext h h')
    · exact ⟨ContinuousLinearMap.fst ℝ ℝ ℝ, h⟩
  let q : ℝ → ℝ := fun t => (f (γ t) - f x) / f (y - x)
  have hq : Continuous q := (f.continuous.comp hγ).sub continuous_const |>.div_const _
  have hqa : q a = 0 := by simp [q, x]
  have hqb : q b = 1 := by
    change (f y - f x) / f (y - x) = 1
    rw [← map_sub, div_self hf]
  have hform (t) (ht : t ∈ Icc a b) : γ t = x + q t • (y - x) := by
    obtain ⟨r, hr⟩ := hline (mem_image_of_mem γ ht)
    have hqr : q t = r := by
      dsimp [q]
      rw [hr, map_add, map_smul, smul_eq_mul, add_sub_cancel_left,
        mul_div_cancel_right₀ _ hf]
    rw [hqr]
    exact hr
  have hqi : (Icc a b).InjOn q := by
    intro t ht u hu he
    apply hinj ht hu
    rw [hform t ht, hform u hu, he]
  have hmono := ContinuousOn.strictMonoOn_of_injOn_Icc hab.le
    (show q a ≤ q b by rw [hqa, hqb]; norm_num) hq.continuousOn hqi
  have hc : q '' Icc a b = Icc 0 1 := by
    apply Subset.antisymm
    · rintro _ ⟨t, ht, rfl⟩
      rw [← hqa, ← hqb]
      exact ⟨hmono.monotoneOn ha ht ht.1, hmono.monotoneOn ht hb ht.2⟩
    · rw [← hqa, ← hqb]
      exact intermediate_value_Icc hab.le hq.continuousOn
  have ho : q '' Ioo a b = Ioo 0 1 := by
    apply Subset.antisymm
    · rintro _ ⟨t, ht, rfl⟩
      rw [← hqa, ← hqb]
      have ht' := Ioo_subset_Icc_self ht
      exact ⟨hmono ha ht' ht.1, hmono ht' hb ht.2⟩
    · rw [← hqa, ← hqb]
      exact intermediate_value_Ioo hab.le hq.continuousOn
  constructor
  · rw [segment_eq_image', ← hc, image_image]
    exact image_congr hform
  · rw [openSegment_eq_image', ← ho, image_image]
    exact image_congr fun t ht => hform t (Ioo_subset_Icc_self ht)

private lemma adjacent_intervals_cover {n : ℕ} (hn : 0 < n)
    {f : Fin (n + 1) → ℝ} {t : ℝ}
    (ht : t ∈ Icc (f 0) (f (Fin.last n))) :
    ∃ i : Fin n, t ∈ Icc (f i.castSucc) (f i.succ) := by
  classical
  let B := Finset.univ.filter (fun i : Fin n => t ≤ f i.succ)
  have hB : B.Nonempty := by
    let i : Fin n := ⟨n - 1, by omega⟩
    have he : i.succ = Fin.last n := by apply Fin.ext; simp [i]; omega
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he ▸ ht.2⟩⟩
  let i := B.min' hB
  have hi := (Finset.mem_filter.mp (B.min'_mem hB)).2
  refine ⟨i, ⟨?_, hi⟩⟩
  by_cases hzero : i.val = 0
  · have he : i.castSucc = 0 := by apply Fin.ext; exact hzero
    exact he ▸ ht.1
  · by_contra! hlt
    let j : Fin n := ⟨i.val - 1, by have := i.isLt; omega⟩
    have he : j.succ = i.castSucc := by apply Fin.ext; simp [j]; omega
    have hj : j ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, he ▸ hlt.le⟩
    have hji : j < i := by change i.val - 1 < i.val; omega
    exact hji.not_ge (B.min'_le _ hj)

private lemma sort_breakpoints {T : Finset ℝ} {a b : ℝ} (ha : a ∈ T)
    (hT : (T : Set ℝ) ⊆ Ico a b) :
    ∃ (n : ℕ) (f : Fin (n + 1) → ℝ), 0 < n ∧ StrictMono f ∧
      f 0 = a ∧ f (Fin.last n) = b ∧
      Set.range (fun i : Fin n => f i.castSucc) = T := by
  classical
  let n := T.card
  have hab : a < b := (hT ha).2
  have hb : b ∉ T := fun h => (hT h).2.false
  let F := insert b T
  have hcard : F.card = n + 1 := Finset.card_insert_of_notMem hb
  let f := F.orderEmbOfFin hcard
  have hmem (i) : f i ∈ F := Finset.orderEmbOfFin_mem _ _ _
  have hrange : Set.range f = F := Finset.range_orderEmbOfFin _ _
  have hget (x : ℝ) (hx : x ∈ F) : ∃ i, f i = x := by
    exact Set.mem_range.mp (hrange.symm ▸ (show x ∈ (F : Set ℝ) from hx))
  have hlo (i) : a ≤ f i := by
    rcases Finset.mem_insert.mp (hmem i) with h | h
    · exact h ▸ hab.le
    · exact (hT h).1
  have hhi (i) : f i ≤ b := by
    rcases Finset.mem_insert.mp (hmem i) with h | h
    · exact h ▸ le_rfl
    · exact (hT h).2.le
  have h0 : f 0 = a := by
    obtain ⟨i, hi⟩ := hget a (Finset.mem_insert_of_mem ha)
    exact (hi ▸ f.monotone (Fin.zero_le i)).antisymm (hlo _)
  have hlast : f (Fin.last n) = b := by
    obtain ⟨i, hi⟩ := hget b (Finset.mem_insert_self _ _)
    exact (hhi _).antisymm (hi ▸ f.monotone (Fin.le_last i))
  refine ⟨n, f, Finset.card_pos.mpr ⟨a, ha⟩, f.strictMono, h0, hlast, ?_⟩
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    exact (Finset.mem_insert.mp (hmem i.castSucc)).resolve_left
      ((f.strictMono i.castSucc_lt_last).trans_eq hlast).ne
  · intro hx
    obtain ⟨i, rfl⟩ := hget x (Finset.mem_insert_of_mem hx)
    have hi : i ≠ Fin.last n := fun e => hb (by
      change b ∈ (T : Set ℝ)
      simpa only [e, hlast] using hx)
    refine ⟨i.castPred hi, ?_⟩
    change f (i.castPred hi).castSucc = f i
    rw [Fin.castSucc_castPred]

private lemma supporting_lines_polygon {C : Set Plane} (hc : Convex ℝ C) (hC : IsCompact C)
    (hi : (interior C).Nonempty) (S : Finset (Set Plane))
    (hs : ∀ M ∈ S, SupportingLine C M)
    (hcov : ∀ z ∈ frontier C, ∃ M ∈ S, z ∈ M) :
    ∃ (k : ℕ) (v : Fin (k + 3) → Plane), Function.Injective v ∧
      (∀ i, v i ∈ frontier C) ∧
      frontier C = ⋃ i, segment ℝ (v i) (v (i + 1)) ∧
      (Pairwise fun i j => Disjoint (openSegment ℝ (v i) (v (i + 1)))
        (openSegment ℝ (v j) (v (j + 1)))) ∧
      (∀ i j, v i ∉ openSegment ℝ (v j) (v (j + 1))) ∧
      ∀ i, ∀ y ∈ C, ∀ z ∈ C, (2⁻¹ : ℝ) • y + (2⁻¹ : ℝ) • z = v i → y = z := by
  classical
  obtain ⟨γ, hγ, hper, hγwin⟩ := frontier_circle_parameter hc hC hi
  have hnef {M : Set Plane} (hM : M ∈ S) : ¬ frontier C ⊆ M :=
    supporting_ne_frontier_cover hC hi (hs _ hM)
  have hclosedFront (a : ℝ) : γ '' Icc a (a + 1) ⊆ frontier C := by
    rintro z ⟨t, ht, rfl⟩
    have he := (hγwin a).2
    by_cases hlt : t < a + 1
    · exact he ▸ mem_image_of_mem γ (show t ∈ Ico a (a + 1) from ⟨ht.1, hlt⟩)
    · have ht' : t = a + 1 := ht.2.antisymm (le_of_not_gt hlt)
      rw [ht', hper a]
      exact he ▸ mem_image_of_mem γ (show a ∈ Ico a (a + 1) from ⟨le_rfl, by linarith⟩)
  have hcorner : (planarCorners C S).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    obtain ⟨M, hM, hsub⟩ := frontier_arc_line hs hcov hγ
      (show (0 : ℝ) < 0 + 1 by norm_num)
      (fun _ hz => hclosedFront 0 (image_mono Ioo_subset_Icc_self hz))
      (by rw [h]; simp)
    apply hnef hM
    rw [← (hγwin 0).2]
    exact (image_mono Ico_subset_Icc_self).trans hsub
  -- Cut the periodic parametrization at a corner.
  obtain ⟨x, hx⟩ := hcorner
  have hx' : x ∈ γ '' Ico 0 (0 + 1) := (hγwin 0).2.symm ▸ hx.1
  obtain ⟨a, _, ha⟩ := hx'
  let B : Set ℝ := Ico a (a + 1) ∩ γ ⁻¹' planarCorners C S
  have hB : B.Finite :=
    Set.Finite.of_injOn (f := γ) (s := B) (t := planarCorners C S)
      (fun _ ht => ht.2) ((hγwin a).1.mono inter_subset_left)
      (planarCorners_finite hs)
  let T := hB.toFinset
  have hT (t : ℝ) : t ∈ T ↔ t ∈ Ico a (a + 1) ∧ γ t ∈ planarCorners C S := by
    change t ∈ hB.toFinset ↔ t ∈ B
    exact hB.mem_toFinset
  have haT : a ∈ T := (hT _).2 ⟨⟨le_rfl, by linarith⟩, ha.symm ▸ hx⟩
  obtain ⟨n, f, hn, hf, hf0, hflast, hfrange⟩ :=
    sort_breakpoints haT (fun t ht => ((hT t).mp ht).1)
  have hwin (i : Fin n) :
      f i.castSucc ∈ Ico a (a + 1) ∧ γ (f i.castSucc) ∈ planarCorners C S :=
    (hT _).mp (by
      change f i.castSucc ∈ (T : Set ℝ)
      rw [← hfrange]
      exact ⟨i, rfl⟩)
  have hinc (i : Fin n) : f i.castSucc < f i.succ := hf i.castSucc_lt_succ
  have hIcc (i : Fin n) : Icc (f i.castSucc) (f i.succ) ⊆ Icc a (a + 1) :=
    Icc_subset_Icc (hwin i).1.1 (hflast ▸ hf.monotone (Fin.le_last i.succ))
  have hIoo (i : Fin n) : Ioo (f i.castSucc) (f i.succ) ⊆ Ico a (a + 1) :=
    fun _ ht => ⟨(hwin i).1.1.trans ht.1.le,
      ht.2.trans_le (hflast ▸ hf.monotone (Fin.le_last i.succ))⟩
  have hsep (i : Fin n) (j : Fin (n + 1)) :
      f j ∉ Ioo (f i.castSucc) (f i.succ) := by
    intro hj
    rcases j.succ_le_or_le_castSucc i with h | h
    · exact hj.2.not_ge (hf.monotone h)
    · exact hj.1.not_ge (hf.monotone h)
  have havoid (i : Fin n) :
      Disjoint (γ '' Ioo (f i.castSucc) (f i.succ)) (planarCorners C S) := by
    rw [Set.disjoint_left]
    rintro _ ⟨t, ht, rfl⟩ htC
    have htT := (hT _).2 ⟨hIoo i ht, htC⟩
    obtain ⟨j, rfl⟩ := Set.mem_range.mp (hfrange.symm ▸ (show t ∈ (T : Set ℝ) from htT))
    exact hsep i j.castSucc ht
  have hex (i : Fin n) : ∃ M ∈ S, γ '' Icc (f i.castSucc) (f i.succ) ⊆ M :=
    frontier_arc_line hs hcov hγ (hinc i)
      (fun _ hz => hclosedFront a (image_mono ((Ioo_subset_Icc_self).trans (hIcc i)) hz)) (havoid i)
  choose M hM hMArc using hex
  have hArcCover (z : Plane) (hz : z ∈ frontier C) :
      ∃ i : Fin n, z ∈ γ '' Icc (f i.castSucc) (f i.succ) := by
    have hz' : z ∈ γ '' Ico a (a + 1) := (hγwin a).2.symm ▸ hz
    obtain ⟨t, ht, rfl⟩ := hz'
    have ht' : t ∈ Icc (f 0) (f (Fin.last n)) :=
      hf0.symm ▸ hflast.symm ▸ Ico_subset_Icc_self ht
    obtain ⟨i, hi⟩ := adjacent_intervals_cover hn ht'
    exact ⟨i, mem_image_of_mem γ hi⟩
  -- With at most two corners, the arcs would all lie in one supporting line.
  have hn3 : 3 ≤ n := by
    by_contra! hnsmall
    let i₀ : Fin n := ⟨0, hn⟩
    have hsame (i : Fin n) : M i = M i₀ := by
      by_cases h : i = i₀
      · exact congrArg M h
      have hi0 : i.val ≠ 0 := fun e => h (Fin.ext e)
      have hiN := i.isLt
      have hi1 : i.val = 1 := by omega
      have he₁ : i₀.succ = i.castSucc := by apply Fin.ext; simp [i₀, hi1]
      have he₂ : i.succ = Fin.last n := by apply Fin.ext; simp only [Fin.val_succ, Fin.val_last]; omega
      have hwrap : γ (f i.succ) = γ (f i₀.castSucc) := by
        rw [he₂, hflast, hper a]
        change γ a = γ (f 0)
        rw [hf0]
      by_contra hne
      have hA (j : Fin n) : γ (f j.castSucc) ∈ M j :=
        hMArc j (mem_image_of_mem γ ⟨le_rfl, (hinc j).le⟩)
      have hZ (j : Fin n) : γ (f j.succ) ∈ M j :=
        hMArc j (mem_image_of_mem γ ⟨(hinc j).le, le_rfl⟩)
      have heq := supporting_intersection_subsingleton (hs _ (hM i)) (hs _ (hM i₀)) hne
        (show γ (f i.castSucc) ∈ M i ∩ M i₀ from
          ⟨hA i, by rw [← he₁]; exact hZ i₀⟩)
        (show γ (f i₀.castSucc) ∈ M i ∩ M i₀ from
          ⟨hwrap ▸ hZ i, hA i₀⟩)
      have he := (hγwin a).1 (hwin i).1 (hwin i₀).1 heq
      exact h (Fin.castSucc_injective _ (hf.injective he))
    apply hnef (hM i₀)
    intro z hz
    obtain ⟨i, hi⟩ := hArcCover z hz
    exact hsame i ▸ hMArc i hi
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 3 := ⟨n - 3, by omega⟩
  let v : Fin (k + 3) → Plane := fun i => γ (f i.castSucc)
  have hv : Function.Injective v := by
    intro i j hij
    have he := (hγwin a).1 (hwin i).1 (hwin j).1 hij
    exact Fin.castSucc_injective _ (hf.injective he)
  -- The right endpoint of the final interval returns to the first vertex.
  have hwrap (i : Fin (k + 3)) : γ (f i.succ) = v (i + 1) := by
    by_cases hlt : i.val + 1 < k + 3
    · have he : (i + 1).castSucc = i.succ := by
        apply Fin.ext
        simp [Fin.val_add, Fin.val_one, Nat.mod_eq_of_lt hlt]
      change γ (f i.succ) = γ (f ((i + 1).castSucc))
      rw [he]
    · have hval := i.isLt
      have hn' : i.val + 1 = k + 3 := by omega
      have he : i + 1 = 0 := by
        apply Fin.ext
        simp [Fin.val_add, Fin.val_one, hn']
      have he' : i.succ = Fin.last (k + 3) := by
        apply Fin.ext
        simpa using hn'
      rw [he', hflast, hper a, he]
      change γ a = γ (f 0)
      rw [hf0]
  have harc (i : Fin (k + 3)) :
      γ '' Icc (f i.castSucc) (f i.succ) = segment ℝ (v i) (v (i + 1)) ∧
      γ '' Ioo (f i.castSucc) (f i.succ) = openSegment ℝ (v i) (v (i + 1)) := by
    have hlen : f i.succ < f i.castSucc + 1 := by
      by_cases h : i.val = 0
      · have hle : i.succ < Fin.last (k + 3) := by
          change i.val + 1 < k + 3
          omega
        have he : i.castSucc = 0 := by apply Fin.ext; exact h
        rw [he, hf0, ← hflast]
        exact hf hle
      · have hlt : 0 < i.castSucc := by change 0 < i.val; omega
        have hlo := hf hlt
        rw [hf0] at hlo
        have hhi := hf.monotone (Fin.le_last i.succ)
        rw [hflast] at hhi
        linarith
    have hsub : Icc (f i.castSucc) (f i.succ) ⊆
        Ico (f i.castSucc) (f i.castSucc + 1) :=
      fun _ ht => ⟨ht.1, ht.2.trans_lt hlen⟩
    have hinj := (hγwin (f i.castSucc)).1.mono hsub
    have hleft : γ (f i.castSucc) ∈ M i :=
      hMArc i (mem_image_of_mem γ ⟨le_rfl, (hinc i).le⟩)
    have hright : γ (f i.succ) ∈ M i :=
      hMArc i (mem_image_of_mem γ ⟨(hinc i).le, le_rfl⟩)
    have hne : γ (f i.castSucc) ≠ γ (f i.succ) :=
      fun he => (hinc i).ne (hinj ⟨le_rfl, (hinc i).le⟩ ⟨(hinc i).le, le_rfl⟩ he)
    have hline : M i = affineLine (γ (f i.castSucc)) (γ (f i.succ) - γ (f i.castSucc)) := by
      obtain ⟨g, c, hg, he, _⟩ := hs _ (hM i)
      have he' : g (γ (f i.castSucc)) = c := by
        change γ (f i.castSucc) ∈ {y | g y = c}
        exact he ▸ hleft
      obtain ⟨w, _, hw⟩ := level_eq_line g hg (γ (f i.castSucc))
      have hM' : M i = affineLine (γ (f i.castSucc)) w := by rw [he, ← he', hw]
      exact hM'.trans (affineLine_rebase (hM' ▸ hleft) (hM' ▸ hright) hne)
    have he := line_arc_segments hγ (hinc i) hinj (hline ▸ hMArc i)
    change _ = segment ℝ (γ (f i.castSucc)) _ ∧
      _ = openSegment ℝ (γ (f i.castSucc)) _
    rwa [hwrap i] at he
  refine ⟨k, v, hv, fun i => (hwin i).2.1, ?_, ?_, ?_, ?_⟩
  · ext z
    constructor
    · intro hz
      obtain ⟨i, hi⟩ := hArcCover z hz
      exact mem_iUnion.mpr ⟨i, (harc i).1 ▸ hi⟩
    · intro hz
      obtain ⟨i, hi⟩ := mem_iUnion.mp hz
      exact hclosedFront a (image_mono (hIcc i) ((harc i).1.symm ▸ hi))
  · intro i j hij
    rw [← (harc i).2, ← (harc j).2, Set.disjoint_left]
    rintro _ ⟨s, hsi, rfl⟩ ⟨t, htj, he⟩
    have hst := (hγwin a).1 (hIoo j htj) (hIoo i hsi) he
    subst t
    rcases lt_or_gt_of_ne hij with h | h
    · exact hsi.2.not_ge ((hf.monotone (Fin.succ_le_castSucc_iff.mpr h)).trans htj.1.le)
    · exact htj.2.not_ge ((hf.monotone (Fin.succ_le_castSucc_iff.mpr h)).trans hsi.1.le)
  · intro i j
    rw [← (harc j).2]
    exact fun h => Set.disjoint_left.mp (havoid j) h (hwin i).2
  · intro i y hy z hz he
    obtain ⟨_, A, hA, D, hD, hAD, hmem⟩ := (hwin i).2
    exact supporting_intersection_extreme (hs _ hA) (hs _ hD) hAD hmem hy hz he

private lemma cell_polygon {U : Set ℍ} {Γ : Subgroup (ℍ ≃ᵢ ℍ)} {p : ℍ}
    (cov : IsCompactHyperbolicSurfaceCover U Γ) (hp : p ∈ interior U) :
    ∃ R : GeodesicPolygon, R.carrier = cell U Γ p ∧
      ∀ i, R.vertex i ∈ interior U → ∃ g h : Γ, g ≠ 1 ∧ h ≠ 1 ∧ g ≠ h ∧
        dist (R.vertex i) p = dist (R.vertex i) (deck g p) ∧
        dist (R.vertex i) p = dist (R.vertex i) (deck h p) := by
  let D := cell U Γ p
  let C := klein '' D
  have hD : IsCompact D := compact_cell cov
  have hC : IsCompact C := hD.image openEmbedding_klein.continuous
  have hb : klein '' frontier D = frontier C := klein_frontier_eq D hD.isClosed hC.isClosed
  have hDi : (interior D).Nonempty := ⟨p, center_in_interior_cell cov hp⟩
  have hCi : (interior C).Nonempty := by
    rw [← klein_image_interior]
    exact hDi.image _
  obtain ⟨S, hs, hcov⟩ := cell_frontier_finite_lines cov (interior_subset hp)
  obtain ⟨k, v, hv, hvb, hbound, hdj, hav, hext⟩ :=
    supporting_lines_polygon (convex_klein_cell p cov) hC hCi S hs hcov
  have hvpre (i : Fin (k+3)) : ∃ x ∈ frontier D, klein x = v i := by
    have hi := hvb i
    rwa [← hb] at hi
  choose w hwb hw using hvpre
  let R : GeodesicPolygon :=
    { carrier := D
      extraSides := k
      vertex := w
      vertex_injective := fun i j he => hv ((hw i).symm.trans ((congrArg klein he).trans (hw j)))
      compact := hD
      interior_nonempty := hDi
      frontier_eq := by
        simp only [hw, ← preimage_iUnion, ← hbound]
        change frontier D = klein ⁻¹' frontier C
        rw [← hb, preimage_image_eq _ klein_injective]
      openSides_disjoint := by simpa only [hw] using hdj
      vertices_avoid_openSides := by simpa only [hw] using hav }
  refine ⟨R, rfl, fun i hi => double_tie_of_extreme cov (interior_subset hp) ?_ hi ?_⟩
  · change w i ∈ D
    rw [← hD.isClosed.closure_eq]
    exact frontier_subset_closure (hwb i)
  · simpa only [R, hw] using hext i

private lemma three_cells (U : Set ℍ) (Γ : Subgroup (ℍ ≃ᵢ ℍ))
    (cov : IsCompactHyperbolicSurfaceCover U Γ) :
    ∃ R : Fin 3 → GeodesicPolygon,
      (∀ i, IsFundamentalRegion U Γ (R i)) ∧
      Function.Injective (fun i => (R i).carrier) ∧
      ∀ L : Set ℍ, IsSimpleCompleteGeodesic U Γ L → ∃ i, IsNonexceptional Γ L (R i) := by
  classical
  obtain ⟨V, hVo, hVne, hVU, hVcell⟩ := center_window cov
  have construct (p : ℍ) (hp : p ∈ V) :
      ∃ R : GeodesicPolygon, IsFundamentalRegion U Γ R ∧ R.carrier ⊆ U ∧
        R.carrier = cell U Γ p ∧
        ∃ w ∈ frontier R.carrier ∩ interior U,
          ∀ i, R.vertex i ∈ interior U → ∃ g h : Γ, g ≠ 1 ∧ h ≠ 1 ∧ g ≠ h ∧
            dist (R.vertex i) p = dist (R.vertex i) (deck g p) ∧
            dist (R.vertex i) p = dist (R.vertex i) (deck h p) := by
    have hpi := hVU hp
    have hpU := interior_subset hpi
    obtain ⟨R, hR, htie⟩ := cell_polygon cov hpi
    refine ⟨R, ?_, ?_, hR, ?_⟩
    · rw [IsFundamentalRegion, hR]
      exact ⟨hVcell p hp, cells_cover cov hpU, disjoint_cell_interiors cov hpU⟩
    · rw [hR]
      exact fun _ h => h.1
    · obtain ⟨w, hw⟩ := cell_has_internal_frontier cov hpi
      exact ⟨w, by simpa only [hR] using hw, htie⟩
  have ⟨p₀, hp₀⟩ := hVne
  obtain ⟨R₀, hfund₀, hsub₀, _, w₀, hw₀, _⟩ := construct p₀ hp₀
  let A := orbitVertices Γ R₀
  have hA := orbitVertices_countable cov R₀
  have hAU := orbitVertices_stays cov hsub₀
  obtain ⟨p₁, hp₁, _, havoid₁⟩ :=
    generic_centers cov (F := ∅) countable_empty (by simp)
      (hA.insert w₀) (insert_subset (interior_subset hw₀.2) hAU) hVo hVne
  obtain ⟨R₁, hfund₁, hsub₁, hcar₁, w₁, hw₁, htie₁⟩ := construct p₁ hp₁
  have different {R R' : GeodesicPolygon} {p w : ℍ} (hp : p ∈ V)
      (hcar : R'.carrier = cell U Γ p)
      (hw : w ∈ frontier R.carrier ∩ interior U)
      (ha : ∀ g : Γ, g ≠ 1 → dist w p ≠ dist w (deck g p)) :
      R.carrier ≠ R'.carrier := by
    intro he
    obtain ⟨g, hg, ht⟩ := interior_frontier_cell_has_tie cov (interior_subset (hVU hp))
      (by rw [← hcar, ← he]; exact hw.1) hw.2
    exact ha g hg ht
  have h01 : R₀.carrier ≠ R₁.carrier := different hp₁ hcar₁ hw₀
    (havoid₁ w₀ (mem_insert _ _))
  let B := orbitVertices Γ R₁
  have hB := orbitVertices_countable cov R₁
  have hab {x : ℍ} (hx : x ∈ interior U) (hxa : x ∈ A) (hxb : x ∈ B) : False := by
    obtain ⟨i, g, rfl⟩ := hxb
    have hiA := orbitVertices_deck g⁻¹ hxa
    have hiU := deck_stays_interior cov g⁻¹ hx
    rw [deck_inv] at hiA hiU
    obtain ⟨k, _, hk, _, _, htk⟩ := htie₁ i hiU
    exact havoid₁ _ (mem_insert_of_mem _ hiA) k hk htk.1
  obtain ⟨p₂, hp₂, havoidLines, havoid₂⟩ :=
    generic_centers cov (joinLines_countable hA hB) (fun _ => joinLines_geodesic)
      ((countable_singleton w₁).insert w₀)
      (insert_subset (interior_subset hw₀.2) (singleton_subset_iff.mpr (interior_subset hw₁.2)))
      hVo hVne
  obtain ⟨R₂, hfund₂, _, hcar₂, _, _, htie₂⟩ := construct p₂ hp₂
  have h02 : R₀.carrier ≠ R₂.carrier := different hp₂ hcar₂ hw₀
    (havoid₂ w₀ (mem_insert _ _))
  have h12 : R₁.carrier ≠ R₂.carrier := different hp₂ hcar₂ hw₁
    (havoid₂ w₁ (mem_insert_of_mem _ (mem_singleton _)))
  let R : Fin 3 → GeodesicPolygon := ![R₀, R₁, R₂]
  refine ⟨R, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact hfund₀
    · exact hfund₁
    · exact hfund₂
  · intro i j he
    fin_cases i <;> fin_cases j
    · rfl
    · exact (h01 he).elim
    · exact (h02 he).elim
    · exact (h01 he.symm).elim
    · rfl
    · exact (h12 he).elim
    · exact (h02 he.symm).elim
    · exact (h12 he.symm).elim
    · rfl
  intro L hL
  by_contra! hn
  simp only [IsNonexceptional, not_forall, not_not] at hn
  obtain ⟨i₀, g₀, hx₀⟩ := hn 0
  obtain ⟨i₁, g₁, hx₁⟩ := hn 1
  obtain ⟨i₂, g₂, hx₂⟩ := hn 2
  change deck g₀ (R₀.vertex i₀) ∈ L at hx₀
  change deck g₁ (R₁.vertex i₁) ∈ L at hx₁
  change deck g₂ (R₂.vertex i₂) ∈ L at hx₂
  let x₀ := deck g₀ (R₀.vertex i₀)
  let x₁ := deck g₁ (R₁.vertex i₁)
  have hxA : x₀ ∈ A := ⟨i₀, g₀, rfl⟩
  have hxB : x₁ ∈ B := ⟨i₁, g₁, rfl⟩
  have hne : x₀ ≠ x₁ := by
    intro e
    apply hab (x := x₀) (hL.2.1 hx₀) hxA
    rwa [e]
  have ht := line_subset_chord hL.1 hx₀ hx₁ hne hx₂
  have ht' := iso_mem_chord (g₂⁻¹ : Γ) ht
  change deck g₂⁻¹ (deck g₂ (R₂.vertex i₂)) ∈ chord (deck g₂⁻¹ x₀) (deck g₂⁻¹ x₁) at ht'
  rw [deck_inv] at ht'
  have hiU := deck_stays_interior cov g₂⁻¹ (hL.2.1 hx₂)
  rw [deck_inv] at hiU
  have hj : chord (deck g₂⁻¹ x₀) (deck g₂⁻¹ x₁) ∈ joinLines A B :=
    ⟨_, orbitVertices_deck _ hxA, _, orbitVertices_deck _ hxB,
      fun e => hne (((g₂⁻¹ : Γ) : ℍ ≃ᵢ ℍ).injective e), rfl⟩
  obtain ⟨g, h, hg, hh, hgh, htg, hth⟩ := htie₂ i₂ hiU
  exact havoidLines _ hj _ ⟨ht', interior_subset hiU⟩ g h hg hh hgh ⟨htg, hth⟩

end Mo446330
end OMA

theorem OMA.solution : type_of% @OMA.S_mo_446330.main := by
  exact OMA.Mo446330.three_cells
