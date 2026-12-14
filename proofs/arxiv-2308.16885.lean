import OMAStatements.S_arxiv_2308_16885

-- Problem: arxiv-2308.16885
-- Credit: @apullin
-- The exact target is Davies, Chromatic number of spacetime, Conjecture 6.

namespace Spacetime
open Filter
open scoped BigOperators Topology

abbrev ZPlane := ℤ × ℤ
abbrev QPlane := ℚ × ℚ

noncomputable def box (R : ℕ) : Finset ZPlane :=
  (Finset.Icc (-(R : ℤ)) (R : ℤ)).product (Finset.Icc (-(R : ℤ)) (R : ℤ))

@[simp] theorem mem_box (p : ZPlane) (R : ℕ) :
    p ∈ box R ↔ -(R : ℤ) ≤ p.1 ∧ p.1 ≤ R ∧ -(R : ℤ) ≤ p.2 ∧ p.2 ≤ R := by
  simp [box, and_assoc]

theorem card_box (R : ℕ) : (box R).card = (2 * R + 1)^2 := by
  simp only [box, Finset.product_eq_sprod, Finset.card_product, Int.card_Icc, pow_two]
  congr 1 <;> omega

noncomputable def points (A : Set ZPlane) (R : ℕ) : Finset ZPlane :=
  open Classical in (box R).filter (fun p => p ∈ A)

@[simp] theorem mem_points (A : Set ZPlane) (R : ℕ) (p : ZPlane) :
    p ∈ points A R ↔ p ∈ box R ∧ p ∈ A := by
  classical
  simp [points, mem_box]

noncomputable def fraction (A : Set ZPlane) (R : ℕ) : ℝ :=
  ((points A R).card : ℝ) / (2 * (R : ℝ) + 1)^2

theorem upperDensity_eq (A : Set ZPlane) :
    OMA.S_arxiv_2308_16885.upperDensity A = limsup (fraction A) atTop := by
  classical
  unfold OMA.S_arxiv_2308_16885.upperDensity
  congr 1
  funext R
  change ((A ∩ (box R : Set ZPlane)).ncard : ℝ) / _ = fraction A R
  have h : (points A R : Set ZPlane) = A ∩ (box R : Set ZPlane) := by
    ext p
    simp [and_comm]
  rw [← h, Set.ncard_coe_finset, fraction]

private theorem frac_growth (B : ℕ) (δ : ℝ) :
    Tendsto (fun R : ℕ => δ * ((2 * (R : ℝ) + 1 + 2 * (B : ℝ)) /
      (2 * (R : ℝ) + 1)) ^ 2) atTop (𝓝 δ) := by
  have htop : Tendsto (fun R : ℕ => 2 * (R : ℝ) + 1) atTop atTop := by
    apply tendsto_atTop_mono _ (tendsto_natCast_atTop_atTop (R := ℝ))
    intro R
    have hR : (0 : ℝ) ≤ R := by positivity
    linarith
  have h := tendsto_const_nhds.div_atTop (a := (2 * (B : ℝ))) htop
  have h' := tendsto_const_nhds.add h (a := (1 : ℝ))
  convert (tendsto_const_nhds (x := δ)).mul (h'.pow 2) using 1
  · ext R
    congr 2
    have hne : (2 * (R : ℝ) + 1) ≠ 0 := by positivity
    field_simp
  · simp

-- Averaging the number of points of A in translates of one finite window.
open Classical in
theorem exists_dense_translate {A : Set ZPlane} {δ : ℝ}
    (hA : δ < OMA.S_arxiv_2308_16885.upperDensity A)
    (S : Finset ZPlane) (hS : S.Nonempty) :
    ∃ t : ZPlane, δ * (S.card : ℝ) < ((S.filter (fun s => t + s ∈ A)).card : ℝ) := by
  classical
  by_contra! h
  let B := S.sup (fun s => max s.1.natAbs s.2.natAbs)
  have hB (s : ZPlane) (hs : s ∈ S) : s ∈ box B := by
    have h₁ : s.1.natAbs ≤ B := (le_max_left _ _).trans (Finset.le_sup (f := fun s => max s.1.natAbs s.2.natAbs) hs)
    have h₂ : s.2.natAbs ≤ B := (le_max_right _ _).trans (Finset.le_sup (f := fun s => max s.1.natAbs s.2.natAbs) hs)
    rw [mem_box]
    omega
  let f : ZPlane × ZPlane → ZPlane := fun p => p.1 - p.2
  have count_le (R : ℕ) : ((points A R).card : ℝ) ≤ δ * ((box (R + B)).card : ℝ) := by
    have hmaps : Set.MapsTo f (↑((points A R).product S)) ↑(box (R + B)) := by
      intro p hp
      have hp' := Finset.mem_product.mp (Finset.mem_coe.mp hp)
      have hp₁ := (mem_box _ _).mp ((mem_points _ _ _).mp hp'.1).1
      have hp₂ := (mem_box _ _).mp (hB _ hp'.2)
      change f p ∈ box (R + B)
      rw [mem_box]
      dsimp [f]
      omega
    have hfib (t : ZPlane) :
        (((points A R).product S).filter (fun p => f p = t)).card ≤
          (S.filter (fun s => t + s ∈ A)).card := by
      apply Finset.card_le_card_of_injOn Prod.snd
      · intro p hp
        rcases Finset.mem_filter.mp (Finset.mem_coe.mp hp) with ⟨hs, he⟩
        rcases Finset.mem_product.mp hs with ⟨h₁, h₂⟩
        have he' : t + p.2 = p.1 := by rw [← he]; exact sub_add_cancel _ _
        exact Finset.mem_filter.mpr ⟨h₂, he' ▸ (mem_points _ _ _).mp h₁ |>.2⟩
      · intro p hp q hq he
        have h₁ := (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2
        have h₂ := (Finset.mem_filter.mp (Finset.mem_coe.mp hq)).2
        change p.1 - p.2 = t at h₁
        change q.1 - q.2 = t at h₂
        have heq : p.1 - q.2 = q.1 - q.2 := by simpa only [he] using h₁.trans h₂.symm
        exact Prod.ext (sub_left_inj.mp heq) he
    have hh : (((points A R).card : ℝ) * (S.card : ℝ)) ≤
        ((box (R+B)).card : ℝ) * (δ * (S.card : ℝ)) := by
      calc
        _ = ∑ t ∈ box (R+B), ((((points A R).product S).filter (fun p => f p = t)).card : ℝ) := by
          exact_mod_cast (Finset.card_product (points A R) S).symm.trans (Finset.card_eq_sum_card_fiberwise hmaps)
        _ ≤ ∑ _t ∈ box (R+B), δ * (S.card : ℝ) := by
          exact Finset.sum_le_sum (fun t _ => (Nat.cast_le.mpr (hfib t)).trans (h t))
        _ = _ := by simp
    have hs : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
    apply le_of_mul_le_mul_right _ hs
    simpa only [mul_comm δ ((box (R+B)).card : ℝ), ← mul_assoc] using hh
  rw [upperDensity_eq] at hA
  apply hA.not_ge
  have hbound (R : ℕ) : fraction A R ≤ δ *
      ((2 * (R : ℝ) + 1 + 2 * (B : ℝ)) / (2 * (R : ℝ) + 1)) ^ 2 := by
    have hc := count_le R
    rw [card_box] at hc
    push_cast at hc
    have hh : (0 : ℝ) < (2 * (R : ℝ) + 1)^2 := by positivity
    rw [fraction, div_le_iff₀ hh]
    rw [div_pow, mul_assoc, div_mul_cancel₀ _ hh.ne']
    have heq : 2 * ((R : ℝ) + B) + 1 = 2 * (R : ℝ) + 1 + 2 * (B : ℝ) := by ring
    simpa only [heq] using hc
  have hlim := frac_growth B δ
  rw [← hlim.limsup_eq]
  refine limsup_le_limsup (Eventually.of_forall hbound) ?_ ?_
  · apply IsCoboundedUnder.of_frequently_ge (a := 0)
    exact (Eventually.of_forall (fun R => by unfold fraction; positivity)).frequently
  · exact hlim.isBoundedUnder_le

-- A single denominator makes every point of a finite configuration integral.
theorem clear_denominators (S : Finset QPlane) :
    ∃ D : ℕ, 0 < D ∧ ∃ e : QPlane → ZPlane,
      Set.InjOn e (S : Set QPlane) ∧
      ∀ p ∈ S, (e p).1 = (D : ℚ) * (p.1 + p.2) ∧
               (e p).2 = (D : ℚ) * (p.1 - p.2) := by
  classical
  let D := ∏ p ∈ S, p.1.den * p.2.den
  have hD : 0 < D := by
    apply Finset.prod_pos
    intro p _
    exact Nat.mul_pos p.1.den_pos p.2.den_pos
  let f (r : ℚ) : ℤ := (D / r.den : ℕ) * r.num
  have hf {r : ℚ} (h : r.den ∣ D) : (f r : ℚ) = (D : ℚ) * r := by
    obtain ⟨k, hk⟩ := h
    have hdiv : D / r.den = k := by
      rw [hk, Nat.mul_comm, Nat.mul_div_cancel _ r.den_pos]
    have hk' : (D : ℚ) = (r.den : ℚ) * (k : ℚ) := by exact_mod_cast hk
    have hr : (r.den : ℚ) ≠ 0 := by exact_mod_cast r.den_nz
    change (((((D / r.den : ℕ) : ℤ) * r.num : ℤ) : ℚ)) = (D : ℚ) * r
    rw [hdiv, Int.cast_mul, Int.cast_natCast, hk']
    calc
      (k : ℚ) * (r.num : ℚ) = ((r.den : ℚ) * k) * ((r.num : ℚ) / r.den) := by
        field_simp
      _ = _ := by rw [Rat.num_div_den]
  let e (p : QPlane) : ZPlane := (f p.1 + f p.2, f p.1 - f p.2)
  have he (p : QPlane) (hp : p ∈ S) :
      ((e p).1 : ℚ) = (D : ℚ) * (p.1 + p.2) ∧
      ((e p).2 : ℚ) = (D : ℚ) * (p.1 - p.2) := by
    have hd : p.1.den * p.2.den ∣ D := Finset.dvd_prod_of_mem (fun p : QPlane => p.1.den * p.2.den) hp
    have ha := hf ((dvd_mul_right _ _).trans hd)
    have hb := hf ((dvd_mul_left _ _).trans hd)
    change ((f p.1 + f p.2 : ℤ) : ℚ) = _ ∧ ((f p.1 - f p.2 : ℤ) : ℚ) = _
    push_cast
    constructor <;> rw [ha, hb] <;> ring
  refine ⟨D, hD, e, ?_, he⟩
  intro p hp q hq hepq
  rcases he p hp with ⟨hpa, hpb⟩
  rcases he q hq with ⟨hqa, hqb⟩
  rw [hepq, hqa] at hpa
  rw [hepq, hqb] at hpb
  have hD' : (0 : ℚ) < D := by exact_mod_cast hD
  have h₁ : p.1 + p.2 = q.1 + q.2 := mul_left_cancel₀ hD'.ne' hpa.symm
  have h₂ : p.1 - p.2 = q.1 - q.2 := mul_left_cancel₀ hD'.ne' hpb.symm
  exact Prod.ext (by linarith) (by linarith)

-- Any finite rational product-one configuration with a small independence ratio
-- gives a square integer distance, by denominator clearing and translation averaging.
theorem integer_distance_of_rational_window {δ : ℝ} (S : Finset QPlane) (hS : S.Nonempty)
    (h : ∀ T : Finset QPlane, T ⊆ S → δ * (S.card : ℝ) < T.card →
      ∃ p ∈ T, ∃ q ∈ T, (p.1 - q.1) * (p.2 - q.2) = 1) :
    ∃ d : ℕ, 0 < d ∧ ∀ A : Set ZPlane, δ < OMA.S_arxiv_2308_16885.upperDensity A →
      ∃ p ∈ A, ∃ q ∈ A, (p.1 - q.1)^2 - (p.2 - q.2)^2 = (d : ℤ)^2 := by
  classical
  obtain ⟨D, hD, e, he_inj, he⟩ := clear_denominators S
  refine ⟨2 * D, by positivity, ?_⟩
  intro A hA
  obtain ⟨t, ht⟩ := exists_dense_translate hA (S.image e) (hS.image e)
  let T := S.filter (fun p => t + e p ∈ A)
  have hsub : T ⊆ S := Finset.filter_subset _ _
  have hcard : T.card = ((S.image e).filter (fun p => t + p ∈ A)).card := by
    have ht' : T.image e = (S.image e).filter (fun p => t + p ∈ A) := by
      ext p
      simp only [T, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨p, ⟨hp, hA'⟩, rfl⟩
        exact ⟨⟨p, hp, rfl⟩, hA'⟩
      · rintro ⟨⟨p, hp, rfl⟩, hA'⟩
        exact ⟨p, ⟨hp, hA'⟩, rfl⟩
    have hTinj : Set.InjOn e (T : Set QPlane) := fun _ ha _ hb => he_inj (hsub ha) (hsub hb)
    rw [← ht', Finset.card_image_of_injOn hTinj]
  have ht' : δ * (S.card : ℝ) < T.card := by
    rw [hcard, ← Finset.card_image_of_injOn he_inj]
    exact ht
  obtain ⟨p, hp, q, hq, hpq⟩ := h T hsub ht'
  refine ⟨t + e p, (Finset.mem_filter.mp hp).2, t + e q, (Finset.mem_filter.mp hq).2, ?_⟩
  rcases he p (hsub hp) with ⟨ha, hb⟩
  rcases he q (hsub hq) with ⟨hc, hd⟩
  have hh₁ : (((t + e p).1 - (t + e q).1 : ℤ) : ℚ) = (D : ℚ) * (p.1+p.2) - (D : ℚ) * (q.1+q.2) := by
    simp only [Prod.fst_add, add_sub_add_left_eq_sub, Int.cast_sub, ha, hc]
  have hh₂ : (((t + e p).2 - (t + e q).2 : ℤ) : ℚ) = (D : ℚ) * (p.1-p.2) - (D : ℚ) * (q.1-q.2) := by
    simp only [Prod.snd_add, add_sub_add_left_eq_sub, Int.cast_sub, hb, hd]
  apply (Int.cast_injective (α := ℚ))
  simp only [Int.cast_sub, Int.cast_pow, hh₁, hh₂, Int.natCast_mul, Int.cast_mul, Int.cast_natCast, Nat.cast_ofNat]
  linear_combination 4 * (D : ℚ)^2 * hpq

end Spacetime

namespace Spacetime
open Filter Set
open scoped BigOperators Topology

def PosKernel (f : QPlane → ℝ) : Prop :=
  ∀ (s : Finset QPlane) (w : QPlane → ℝ),
    0 ≤ ∑ x ∈ s, ∑ y ∈ s, w x * w y * f (x - y)

def scale (r : ℚˣ) (p : QPlane) : QPlane := ((r : ℚ) * p.1, (↑r⁻¹ : ℚ) * p.2)

set_option maxHeartbeats 1200000 in
private theorem gram_exists (f : QPlane → ℝ) (hf : PosKernel f) (hs : ∀ p, f (-p) = f p) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (v : QPlane → H), ∀ p q, inner ℝ (v p) (v q) = f (p - q) := by
  classical
  let K : Matrix QPlane QPlane (ℝ →L[ℝ] ℝ) := Matrix.of fun p q => f (q - p) • ContinuousLinearMap.id ℝ ℝ
  have hk : K.PosSemidef := by
    apply ((RKHS.posSemidef_tfae (K := K)).out 0 2).mpr
    refine ⟨?_, fun w => ?_⟩
    · ext x y
      have h : f (y - x) = f (x - y) := by rw [← neg_sub, hs]
      simp [K, Matrix.conjTranspose_apply, h, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_id]
    · simpa [K, Finsupp.sum, mul_left_comm, mul_comm, mul_assoc] using hf w.support w
  let inst : Fact K.PosSemidef := ⟨hk⟩
  let H := RKHS.OfKernel K
  let v (p : QPlane) : H := RKHS.kerFun H p (1 : ℝ)
  refine ⟨H, inferInstance, inferInstance, inferInstance, v, fun p q => ?_⟩
  rw [show inner ℝ (v p) (v q) = inner ℝ (RKHS.kernel H q p (1 : ℝ)) (1 : ℝ) from
    (RKHS.kernel_inner H q p 1 1).symm, RKHS.OfKernel.kernel_ofKernel]
  simp [K]

private noncomputable def weakVec {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (u : H) : WeakDual ℝ H := StrongDual.toWeakDual (InnerProductSpace.toDual ℝ H u)

private theorem weakVec_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (u w : H) : weakVec u w = inner ℝ u w := rfl

private theorem weakVec_surj {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] : Function.Surjective (weakVec (H := H)) :=
  StrongDual.toWeakDual.surjective.comp (InnerProductSpace.toDual ℝ H).surjective

private theorem weak_mem_ball {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {R : ℝ} {u : H} (hu : ‖u‖ ≤ R) :
    weakVec u ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ H) R := by
  simpa [weakVec, Metric.mem_closedBall, dist_zero_right] using hu

private theorem weak_cluster {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (v : ι → H) (l : Filter ι) [NeBot l] (R : ℝ) (hv : ∀ i, ‖v i‖ ≤ R) :
    ∃ u : H, MapClusterPt (weakVec u) l (weakVec ∘ v) := by
  obtain ⟨u, -, hu⟩ := (WeakDual.isCompact_closedBall (0 : StrongDual ℝ H) R).exists_mapClusterPt
    (u := weakVec ∘ v) (f := l)
    (le_principal_iff.mpr (Filter.mem_map.mpr (Eventually.of_forall (fun i => weak_mem_ball (hv i)))))
  obtain ⟨w, rfl⟩ := weakVec_surj u
  exact ⟨w, hu⟩

private theorem inner_of_cluster {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {v : ι → H} {l : Filter ι} {u w : H} {a : ℝ}
    (hu : MapClusterPt (weakVec u) l (weakVec ∘ v))
    (ha : Tendsto (fun i => inner ℝ (v i) w) l (𝓝 a)) : inner ℝ u w = a := by
  have hh := hu.tendsto_comp (WeakDual.eval_continuous (𝕜 := ℝ) w).continuousAt
  simp only [Function.comp_def, weakVec_apply] at hh
  let inst : NeBot (𝓝 (inner ℝ u w) ⊓ map (fun i => inner ℝ (v i) w) l) := hh
  exact tendsto_nhds_unique (f := id) inf_le_left (inf_le_right.trans ha)

private theorem eq_of_same_gram {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {u w : H} {a : ℝ} (hu : inner ℝ u u = a) (hw : inner ℝ w w = a)
    (huw : inner ℝ u w = a) : u = w := by
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  have hwu := (real_inner_comm u w).trans huw
  rw [inner_sub_left, inner_sub_right, inner_sub_right, hu, hw, huw, hwu]
  ring

private theorem weak_limit_of_const_off_diag {ι H : Type*} [Infinite ι]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (v : ι → H) (R c : ℝ) (hv : ∀ i, ‖v i‖ ≤ R)
    (hc : ∀ i j, i ≠ j → inner ℝ (v i) (v j) = c) :
    ∃ u : H, Tendsto (weakVec ∘ v) cofinite (𝓝 (weakVec u)) := by
  obtain ⟨u, hu⟩ := weak_cluster v cofinite R hv
  have hr (j : ι) : Tendsto (fun i => inner ℝ (v i) (v j)) cofinite (𝓝 c) :=
    tendsto_const_nhds.congr' ((eventually_cofinite_ne j).mono fun i hi => (hc i j hi).symm)
  have he {w : H} (hw : MapClusterPt (weakVec w) cofinite (weakVec ∘ v)) (i : ι) :
      inner ℝ (v i) w = c := (real_inner_comm _ _).trans (inner_of_cluster hw (hr i))
  refine ⟨u, (WeakDual.isCompact_closedBall (0 : StrongDual ℝ H) R).tendsto_nhds_of_unique_mapClusterPt
    (Eventually.of_forall fun i => weak_mem_ball (hv i)) ?_⟩
  intro x _ hx
  obtain ⟨w, rfl⟩ := weakVec_surj x
  have hi {y z : H} (hy : MapClusterPt (weakVec y) cofinite (weakVec ∘ v))
      (hz : MapClusterPt (weakVec z) cofinite (weakVec ∘ v)) : inner ℝ y z = c :=
    inner_of_cluster hy (tendsto_const_nhds.congr' (Eventually.of_forall fun i => (he hz i).symm))
  rw [eq_of_same_gram (hi hx hx) (hi hu hu) (hi hx hu)]

private theorem proper_prod_diag (u v : ℚ) :
    Tendsto (fun a : ℚ => (a - u) * (a - v)) cofinite cofinite := by
  apply le_cofinite_iff_eventually_ne.mpr
  intro t
  change ∀ᶠ a : ℚ in cofinite, (a - u) * (a - v) ≠ t
  let P : Polynomial ℚ := (Polynomial.X - Polynomial.C u) * (Polynomial.X - Polynomial.C v) - Polynomial.C t
  have hP : P ≠ 0 := by
    intro h
    have h' := congrArg (fun p : Polynomial ℚ => p.coeff 2) h
    have P' : P = Polynomial.X ^ 2 - Polynomial.C (u+v) * Polynomial.X + Polynomial.C (u*v-t) := by
      simp only [P, Polynomial.C_add, Polynomial.C_sub, Polynomial.C_mul]
      ring
    simp [P', Polynomial.coeff_X_pow] at h'
  have h := (Polynomial.finite_setOfPred_isRoot hP).eventually_cofinite_notMem
  simpa [P, Polynomial.IsRoot, sub_eq_zero] using h

private theorem proper_prod_inv (u v : ℚ) (hv : v ≠ 0) :
    Tendsto (fun a : ℚ => (a - u) * (a⁻¹ - v)) cofinite cofinite := by
  apply le_cofinite_iff_eventually_ne.mpr
  intro t
  change ∀ᶠ a : ℚ in cofinite, (a - u) * (a⁻¹ - v) ≠ t
  let P : Polynomial ℚ := Polynomial.C v * Polynomial.X ^ 2 + Polynomial.C (t - 1 - u*v) * Polynomial.X + Polynomial.C u
  have hP : P ≠ 0 := by
    intro h
    apply hv
    simpa [P, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_one]
      using congrArg (fun p : Polynomial ℚ => p.coeff 2) h
  filter_upwards [eventually_cofinite_ne (0 : ℚ), (Polynomial.finite_setOfPred_isRoot hP).eventually_cofinite_notMem]
    with a ha hn ht
  apply hn
  change P.eval a = 0
  simp [P]
  field_simp [ha] at ht
  nlinarith


private theorem col_mul_eq (f : QPlane → ℝ) (hi : ∀ r p, f (scale r p) = f p)
    (p : QPlane) (hp : p.1 ≠ 0) : f p = f (1, p.1*p.2) := by
  rw [← hi (Units.mk0 p.1 hp) (1, p.1*p.2)]
  congr 1
  ext <;> simp [scale, hp]

private theorem axis_eq (f : QPlane → ℝ) (hi : ∀ r p, f (scale r p) = f p)
    (t : ℚ) (ht : t ≠ 0) : f (0,t) = f (0,1) := by
  rw [← hi (Units.mk0 t ht)⁻¹ (0,1)]
  simp [scale]

-- The reciprocal scaling approach is motivated by Goswami–Liu, arXiv:2609.06782.
-- Equicorrelation on a coordinate line and weak Hilbert limits suffice for the sign.
theorem invariant_kernel_nonneg (f : QPlane → ℝ) (hf : PosKernel f) (hs : ∀ p, f (-p) = f p)
    (hi : ∀ r p, f (scale r p) = f p) : 0 ≤ f (1,1) := by
  obtain ⟨H, hH, hI, hC, v, hv⟩ := gram_exists f hf hs
  let instH := hH
  let instI := hI
  let instC := hC
  have hb (p : QPlane) : ‖v p‖ ≤ Real.sqrt (f 0) := by
    have h := hv p p
    rw [real_inner_self_eq_norm_sq, sub_self] at h
    rw [← h, Real.sqrt_sq (norm_nonneg _)]
  obtain ⟨u, hu⟩ := weak_limit_of_const_off_diag (fun t : ℚ => v (0,t)) _ _
    (fun t => hb (0,t)) (fun i j hij => by simpa [hv] using axis_eq f hi (i-j) (sub_ne_zero.mpr hij))
  let L := inner ℝ u (v (-1,0))
  have hL : Tendsto (fun t : ℚ => f (1,t)) cofinite (𝓝 L) := by
    have ht := (WeakDual.eval_continuous (𝕜 := ℝ) (v (-1,0))).continuousAt.tendsto.comp hu
    simpa [Function.comp_def, weakVec_apply, hv, L] using ht
  let g (a : ℚ) : QPlane := (a,a)
  let k (a : ℚ) : QPlane := (a,a⁻¹)
  have limit_inner (M : ℚ → QPlane) (p : QPlane)
      (h₁ : ∀ᶠ a in cofinite, (M a).1 ≠ p.1)
      (hm : Tendsto (fun a => ((M a).1 - p.1)*((M a).2 - p.2)) cofinite cofinite) :
      Tendsto (fun a => inner ℝ (v (M a)) (v p)) cofinite (𝓝 L) := by
    apply (hL.comp hm).congr'
    filter_upwards [h₁] with a ha
    exact (hv (M a) p).trans (col_mul_eq f hi (M a - p) (sub_ne_zero.mpr ha)) |>.symm
  have hg (p : QPlane) : Tendsto (fun a => inner ℝ (v (g a)) (v p)) cofinite (𝓝 L) :=
    limit_inner g p (eventually_cofinite_ne p.1) (proper_prod_diag p.1 p.2)
  have hk (p : QPlane) (hp : p.2 ≠ 0) : Tendsto (fun a => inner ℝ (v (k a)) (v p)) cofinite (𝓝 L) :=
    limit_inner k p (eventually_cofinite_ne p.1) (proper_prod_inv p.1 p.2 hp)
  obtain ⟨U, hU⟩ := weak_cluster (v ∘ k) cofinite _ (fun a => hb (k a))
  obtain ⟨V, hV⟩ := weak_cluster (v ∘ g) cofinite _ (fun a => hb (g a))
  have hinV (p : QPlane) : inner ℝ (v p) V = L := (real_inner_comm _ _).trans (inner_of_cluster hV (hg p))
  have hVV : inner ℝ V V = L := inner_of_cluster hV
    (tendsto_const_nhds.congr' (Eventually.of_forall fun a => (hinV (g a)).symm))
  have hUV : inner ℝ U V = L := inner_of_cluster hU
    (tendsto_const_nhds.congr' (Eventually.of_forall fun a => (hinV (k a)).symm))
  have hUU : inner ℝ U U = L := by
    apply inner_of_cluster hU
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_cofinite_ne (0 : ℚ)] with a ha
    exact ((real_inner_comm _ _).trans (inner_of_cluster hU (hk (k a) (inv_ne_zero ha)))).symm
  have hUk : inner ℝ U (v 0) = f (1,1) := by
    apply inner_of_cluster hU
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_cofinite_ne (0 : ℚ)] with a ha
    simp [hv, k, col_mul_eq f hi (a,a⁻¹) ha, ha]
  rw [← hUk, eq_of_same_gram hUU hVV hUV, inner_of_cluster hV (hg 0), ← hVV]
  exact real_inner_self_nonneg

end Spacetime

namespace Spacetime
open Filter Set
open scoped BigOperators Topology

private theorem cluster_eq_of_tendsto {X Y ι : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] {u : ι → X} {l : Filter ι} {x : X} {y : Y} {g : X → Y}
    (h : MapClusterPt x l u) (hg : Continuous g) (ht : Tendsto (g ∘ u) l (𝓝 y)) : g x = y := by
  let inst : NeBot (𝓝 (g x) ⊓ map (g ∘ u) l) := h.tendsto_comp hg.continuousAt
  exact tendsto_nhds_unique (f := id) inf_le_left (inf_le_right.trans ht)

private theorem fixed_coordinate {ι : Type*} (K : Set (ι → ℝ)) (hK : IsCompact K)
    (hc : Convex ℝ K) (f : ι → ℝ) (hf : f ∈ K) (a : ι → ι)
    (hm : MapsTo (fun g => g ∘ a) K K) (hb : ∀ g ∈ K, ∀ p, |g p| ≤ 1) :
    ∃ g ∈ K, ∀ p, g (a p) = g p := by
  let av (n : ℕ) : ι → ℝ := ∑ i ∈ Finset.range (n+1), ((n : ℝ) + 1)⁻¹ • (f ∘ a^[i])
  have hiter (n : ℕ) : f ∘ a^[n] ∈ K := by
    induction n with
    | zero => simpa
    | succ n hn => simpa [Function.iterate_succ, Function.comp_assoc] using hm hn
  have hav (n : ℕ) : av n ∈ K := by
    apply hc.sum_mem (fun _ _ => by positivity) _ (fun i _ => hiter i)
    simp [show (n : ℝ) + 1 ≠ 0 by positivity]
  obtain ⟨g, hg, hcluster⟩ := hK.exists_mapClusterPt (u := av) (f := atTop)
    (le_principal_iff.mpr (Filter.mem_map.mpr (Eventually.of_forall hav)))
  refine ⟨g, hg, fun p => sub_eq_zero.mp ?_⟩
  apply cluster_eq_of_tendsto hcluster ((continuous_apply (a p)).sub (continuous_apply p))
  have htop : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop := by
    apply tendsto_atTop_mono _ (tendsto_natCast_atTop_atTop (R := ℝ))
    intro n
    linarith
  have hN (n : ℕ) : |f (a^[n+1] p) - f p| ≤ 2 := by
    calc
      _ ≤ |f (a^[n+1] p)| + |f p| := abs_sub _ _
      _ ≤ _ := by linarith [hb f hf (a^[n+1] p), hb f hf p]
  have ht := tendsto_bdd_div_atTop_nhds_zero
    (Eventually.of_forall fun n => (abs_le.mp (hN n)).1)
    (Eventually.of_forall fun n => (abs_le.mp (hN n)).2) htop
  apply ht.congr'
  filter_upwards with n
  change _ = av n (a p) - av n p
  simp only [av, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply, ← Finset.mul_sum]
  rw [← mul_sub, div_eq_inv_mul]
  congr 1
  simp_rw [← Function.iterate_succ_apply]
  rw [← Finset.sum_sub_distrib]
  simpa only [Function.iterate_zero_apply] using
    (Finset.sum_range_sub (fun i => f (a^[i] p)) (n+1)).symm

private theorem fixed_coordinate_family {ι κ : Type*} (K : Set (ι → ℝ)) (hK : IsCompact K)
    (hcl : IsClosed K) (hc : Convex ℝ K) (h0 : K.Nonempty) (σ : κ → ι → ι)
    (hcom : ∀ r s, Function.Commute (σ r) (σ s))
    (hm : ∀ r, MapsTo (fun g => g ∘ σ r) K K) (hb : ∀ g ∈ K, ∀ p, |g p| ≤ 1) :
    ∃ g ∈ K, ∀ r p, g (σ r p) = g p := by
  classical
  let C (s : Finset κ) : Set (ι → ℝ) := K ∩ {g | ∀ r ∈ s, ∀ p, g (σ r p) = g p}
  have hC (s : Finset κ) : IsClosed (C s) := by
    apply hcl.inter
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun r => isClosed_iInter fun _ => isClosed_iInter fun p =>
      isClosed_eq (continuous_apply (σ r p)) (continuous_apply p)
  have hCa (s : Finset κ) : Convex ℝ (C s) := by
    intro f hf g hg a b ha hbb hab
    refine ⟨hc hf.1 hg.1 ha hbb hab, fun r hr p => ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, hf.2 r hr p, hg.2 r hr p]
  have hCm (s : Finset κ) (r : κ) : MapsTo (fun g => g ∘ σ r) (C s) (C s) := by
    intro f hf
    refine ⟨hm r hf.1, fun t ht p => ?_⟩
    change f (σ r (σ t p)) = f (σ r p)
    rw [hcom r t p, hf.2 t ht]
  have hCc (s : Finset κ) : IsCompact (C s) := hK.of_isClosed_subset (hC s) inter_subset_left
  have hCn (s : Finset κ) : (C s).Nonempty := by
    induction s using Finset.induction_on with
    | empty => simpa [C] using h0
    | insert r s _ ih =>
      obtain ⟨f, hf⟩ := ih
      obtain ⟨g, hg, hgr⟩ := fixed_coordinate (C s) (hCc s) (hCa s) f hf (σ r)
        (hCm s r) (fun g hg => hb g hg.1)
      refine ⟨g, hg.1, fun t ht => ?_⟩
      rcases Finset.mem_insert.mp ht with rfl | ht
      · exact hgr
      · exact hg.2 t ht
  have hd : Directed (· ⊇ ·) C := fun s t => ⟨s ∪ t,
    fun _ hg => ⟨hg.1, fun r hr => hg.2 r (Finset.mem_union_left _ hr)⟩,
    fun _ hg => ⟨hg.1, fun r hr => hg.2 r (Finset.mem_union_right _ hr)⟩⟩
  obtain ⟨g, hg⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed C hd hCn hCc hC
  exact ⟨g, (mem_iInter.mp hg ∅).1, fun r p => (mem_iInter.mp hg {r}).2 r (by simp) p⟩

end Spacetime

namespace Spacetime
open Filter Set
open scoped BigOperators Topology

private def ind (T : Finset QPlane) (q : QPlane) : ℝ := if q ∈ T then 1 else 0

private def corr (T : Finset QPlane) (q : QPlane) : ℝ := ∑ p ∈ T, ind T (p + q)

private theorem sum_shift_ind (T U : Finset QPlane) (x : QPlane)
    (hx : ∀ p ∈ T, p + x ∈ U) (F : QPlane → ℝ) :
    ∑ z ∈ U, ind T (z - x) * F z = ∑ p ∈ T, F (p + x) := by
  have hi : T.image (fun p => p + x) ⊆ U := by
    intro r hr
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hr
    exact hx p hp
  rw [← Finset.sum_subset hi, Finset.sum_image (fun p _ q _ h => add_right_cancel h)]
  · exact Finset.sum_congr rfl (fun p hp => by simp [ind, hp])
  · intro z _ hz
    have hn : z - x ∉ T := fun h => hz (Finset.mem_image.mpr ⟨z-x, h, sub_add_cancel z x⟩)
    simp [ind, hn]

private theorem sum_ind_mul (T U : Finset QPlane) (x y : QPlane) (hx : ∀ p ∈ T, p + x ∈ U) :
    ∑ z ∈ U, ind T (z-x) * ind T (z-y) = corr T (x-y) := by
  rw [sum_shift_ind T U x hx]
  simp only [corr, add_sub_assoc]

private theorem corr_symm (T : Finset QPlane) (x : QPlane) : corr T (-x) = corr T x := by
  let U := T ∪ T.image (fun p => p + x)
  have h₁ (p : QPlane) (hp : p ∈ T) : p + x ∈ U :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp)
  have h₀ (p : QPlane) (hp : p ∈ T) : p + 0 ∈ U := by
    rw [add_zero]
    exact Finset.mem_union_left (T.image (fun p => p + x)) hp
  calc
    _ = ∑ z ∈ U, ind T (z-0) * ind T (z-x) := by rw [sum_ind_mul T U 0 x h₀, zero_sub]
    _ = ∑ z ∈ U, ind T (z-x) * ind T (z-0) := by simp only [mul_comm]
    _ = _ := by rw [sum_ind_mul T U x 0 h₁, sub_zero]

private theorem corr_bounds (T : Finset QPlane) (x : QPlane) : 0 ≤ corr T x ∧ corr T x ≤ T.card := by
  refine ⟨Finset.sum_nonneg (fun i _ => by unfold ind; split <;> norm_num), ?_⟩
  calc
    _ ≤ ∑ _i ∈ T, (1 : ℝ) := Finset.sum_le_sum (by intro i _; unfold ind; split <;> norm_num)
    _ = _ := by simp

private theorem corr_zero (T : Finset QPlane)
    (h : ∀ p ∈ T, ∀ q ∈ T, (p.1-q.1)*(p.2-q.2) ≠ 1) {x : QPlane} (hx : x.1*x.2 = 1) : corr T x = 0 := by
  apply Finset.sum_eq_zero
  intro p hp
  have hn : p+x ∉ T := by
    intro hm
    exact h (p+x) hm p hp (by simpa using hx)
  simp [ind, hn]

private theorem corr_pos (W T U s : Finset QPlane) {δ : ℝ}
    (hW : W.Nonempty) (hδ : 0 ≤ δ) (hd : δ * (W.card : ℝ) ≤ T.card)
    (hU : U.card ≤ 4 * W.card) (ht : ∀ x ∈ s, ∀ p ∈ T, p + x ∈ U) (w : QPlane → ℝ) :
    0 ≤ ∑ x ∈ s, ∑ y ∈ s, w x * w y * (corr T (x-y) / (W.card : ℝ) - δ^2/4) := by
  let F (z : QPlane) : ℝ := ∑ x ∈ s, w x * ind T (z-x)
  let A : ℝ := ∑ x ∈ s, w x
  let E : ℝ := ∑ z ∈ U, F z ^ 2
  have hp : (0 : ℝ) < W.card := by exact_mod_cast hW.card_pos
  have hsum (x : QPlane) (hx : x ∈ s) : ∑ z ∈ U, ind T (z-x) = T.card := by
    simpa using sum_shift_ind T U x (ht x hx) (fun _ => 1)
  have hA : ∑ z ∈ U, F z = (T.card : ℝ)*A := by
    simp only [F, A]
    rw [Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x hx => by rw [← Finset.mul_sum, hsum _ hx, mul_comm]
  have hE : E = ∑ x ∈ s, ∑ y ∈ s, w x * w y * corr T (x-y) := by
    simp only [E, F, pow_two, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm (s := U) (t := s)]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.sum_comm (s := U) (t := s)]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← sum_ind_mul T U x y (ht x hx), Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  have hC := sq_sum_le_card_mul_sum_sq (s := U) (f := F)
  rw [hA, mul_pow] at hC
  have hEu : 0 ≤ E := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hh : (δ * (W.card : ℝ))^2 * A^2 ≤ 4 * (W.card : ℝ) * E := by
    calc
      _ ≤ (T.card : ℝ)^2 * A^2 := mul_le_mul_of_nonneg_right
        ((sq_le_sq₀ (by positivity) (by positivity)).mpr hd) (sq_nonneg _)
      _ ≤ (U.card : ℝ)*E := hC
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hU) hEu
  have hD : δ^2/4 * A^2 ≤ E / (W.card : ℝ) := by
    apply (le_div_iff₀ hp).2
    apply le_of_mul_le_mul_left (a := 4*(W.card : ℝ)) _ (by positivity)
    calc
      _ = (δ * (W.card : ℝ))^2 * A^2 := by ring
      _ ≤ 4 * (W.card : ℝ) * E := hh
  have hconst : ∑ x ∈ s, ∑ y ∈ s, w x*w y*δ^2 = δ^2 * A^2 := by
    simp only [A, pow_two, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  simp_rw [mul_sub, Finset.sum_sub_distrib, ← mul_div_assoc, ← Finset.sum_div]
  rw [← hE, hconst]
  exact sub_nonneg.mpr (by convert hD using 1; ring)


private def intGrid (D : ℕ) : ZPlane →+ QPlane where
  toFun z := (((z.1 : ℚ)+(z.2 : ℚ))/(2*(D:ℚ)), ((z.1 : ℚ)-(z.2 : ℚ))/(2*(D:ℚ)))
  map_zero' := by simp
  map_add' a b := by
    ext <;> simp [div_eq_mul_inv] <;> ring

private theorem intGrid_inj {D : ℕ} (hD : 0 < D) : Function.Injective (intGrid D) := by
  have hD' : (2 * (D : ℚ)) ≠ 0 := by positivity
  intro a b h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  change ((a.1 : ℚ)+(a.2 : ℚ))/(2*(D:ℚ)) = ((b.1 : ℚ)+(b.2 : ℚ))/(2*(D:ℚ)) at h₁
  change ((a.1 : ℚ)-(a.2 : ℚ))/(2*(D:ℚ)) = ((b.1 : ℚ)-(b.2 : ℚ))/(2*(D:ℚ)) at h₂
  have h₁' := (div_left_inj' hD').mp h₁
  have h₂' := (div_left_inj' hD').mp h₂
  exact Prod.ext (by exact_mod_cast (show (a.1 : ℚ) = (b.1 : ℚ) by linarith))
    (by exact_mod_cast (show (a.2 : ℚ) = (b.2 : ℚ) by linarith))

private theorem exists_window (P : Finset QPlane) :
    ∃ W U : Finset QPlane, W.Nonempty ∧ U.card ≤ 4 * W.card ∧ ∀ x ∈ P, ∀ t ∈ W, t+x ∈ U := by
  obtain ⟨D, hD, e, _, he⟩ := clear_denominators P
  have hD' : (D : ℚ) ≠ 0 := by positivity
  have hg (p : QPlane) (hp : p ∈ P) : intGrid D (e p) = p := by
    rcases he p hp with ⟨h₁, h₂⟩
    apply Prod.ext
    · change (((e p).1 : ℚ)+((e p).2 : ℚ))/(2*(D:ℚ)) = p.1
      rw [h₁, h₂]
      field_simp
      ring
    · change (((e p).1 : ℚ)-((e p).2 : ℚ))/(2*(D:ℚ)) = p.2
      rw [h₁, h₂]
      field_simp
      ring
  let B := (P.image e).sup fun x => max x.1.natAbs x.2.natAbs
  have hB (x : QPlane) (hx : x ∈ P) : e x ∈ box B := by
    have hmax : max (e x).1.natAbs (e x).2.natAbs ≤ B := Finset.le_sup (f := fun p => max p.1.natAbs p.2.natAbs) (Finset.mem_image_of_mem e hx)
    have h₁ := (le_max_left _ _).trans hmax
    have h₂ := (le_max_right _ _).trans hmax
    rw [mem_box]
    omega
  refine ⟨(box B).image (intGrid D), (box (B+B)).image (intGrid D), ?_, ?_, ?_⟩
  · exact (show (box B).Nonempty from ⟨0, by simp⟩).image _
  · simp only [Finset.card_image_of_injective _ (intGrid_inj hD), card_box]
    calc
      _ ≤ (2 * (2 * B + 1))^2 := Nat.pow_le_pow_left (by omega) _
      _ = _ := by ring
  · intro x hx t ht
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp ht
    rw [← hg x hx, ← map_add]
    apply Finset.mem_image_of_mem
    have h₁ := (mem_box _ _).mp hz
    have h₂ := (mem_box _ _).mp (hB x hx)
    rw [mem_box]
    simp only [Prod.fst_add, Prod.snd_add, Nat.cast_add]
    omega

private def kernelBase (c : ℝ) : Set (QPlane → ℝ) :=
  {f | (∀ p, f p ∈ Icc (-1) 1) ∧ (∀ p, f (-p) = f p) ∧ (∀ p, p.1*p.2 = 1 → f p = -c)}

private noncomputable def qform (s : Finset QPlane) (w : QPlane → ℝ) : (QPlane → ℝ) →L[ℝ] ℝ :=
  ∑ x ∈ s, ∑ y ∈ s, (w x*w y) • ContinuousLinearMap.proj (x-y)

@[simp] private theorem qform_apply (s : Finset QPlane) (w f : QPlane → ℝ) :
    qform s w f = ∑ x ∈ s, ∑ y ∈ s, w x*w y*f (x-y) := by
  simp [qform]

private def kernelSet (c : ℝ) : Set (QPlane → ℝ) := kernelBase c ∩ {f | PosKernel f}

private def kernelPart (c : ℝ) (P : Finset QPlane) : Set (QPlane → ℝ) :=
  kernelBase c ∩ {f | ∀ s ⊆ P, ∀ w, 0 ≤ qform s w f}

private theorem kernelSet_eq (c : ℝ) : kernelSet c = ⋂ P, kernelPart c P := by
  ext f
  simp only [mem_iInter]
  exact ⟨fun hf P => ⟨hf.1, fun s _ w => by simpa using hf.2 s w⟩,
    fun hf => ⟨(hf ∅).1, fun s w => by simpa using (hf s).2 s (Finset.Subset.refl s) w⟩⟩

private theorem part_closed (c : ℝ) (P : Finset QPlane) : IsClosed (kernelPart c P) := by
  apply IsClosed.inter
  · unfold kernelBase
    simp only [Set.ofPred_and, Set.ofPred_forall]
    refine (isClosed_iInter fun p => isClosed_Icc.preimage (continuous_apply p)).inter ?_
    exact (isClosed_iInter fun p => isClosed_eq (continuous_apply (-p)) (continuous_apply p)).inter
      (isClosed_iInter fun p => isClosed_iInter fun _ => isClosed_eq (continuous_apply p) continuous_const)
  · simp only [Set.ofPred_forall]
    exact isClosed_iInter fun s => isClosed_iInter fun _ => isClosed_iInter fun w =>
      isClosed_le continuous_const (qform s w).continuous

private theorem part_compact (c : ℝ) (P : Finset QPlane) : IsCompact (kernelPart c P) :=
  (isCompact_univ_pi fun _ : QPlane => isCompact_Icc (α := ℝ) (a := -1) (b := 1)).of_isClosed_subset
    (part_closed c P) (fun _ hf => mem_pi.mpr fun p _ => hf.1.1 p)

private theorem kernel_convex (c : ℝ) : Convex ℝ (kernelSet c) := by
  intro f hf g hg a b ha hb hab
  refine ⟨⟨fun p => ?_, fun p => ?_, fun p hp => ?_⟩, fun s w => ?_⟩
  · exact convex_Icc (-1 : ℝ) 1 (hf.1.1 p) (hg.1.1 p) ha hb hab
  · simp only [Pi.add_apply, Pi.smul_apply, hf.1.2.1 p, hg.1.2.1 p]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hf.1.2.2 p hp, hg.1.2.2 p hp, ← add_mul, hab, one_mul]
  · have h₁ : 0 ≤ qform s w f := by simpa using hf.2 s w
    have h₂ : 0 ≤ qform s w g := by simpa using hg.2 s w
    rw [← qform_apply, map_add, map_smul, map_smul]
    exact add_nonneg (mul_nonneg ha h₁) (mul_nonneg hb h₂)

private theorem scale_comm (r s : ℚˣ) : Function.Commute (scale r) (scale s) := by
  intro p
  ext <;> dsimp [scale] <;> ring

private theorem scale_inv_scale (r : ℚˣ) (p : QPlane) : scale r⁻¹ (scale r p) = p := by
  ext <;> simp only [scale, inv_inv, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, mul_inv_cancel, Units.val_one, one_mul]

private theorem scale_inj (r : ℚˣ) : Function.Injective (scale r) :=
  (show Function.LeftInverse (scale r⁻¹) (scale r) from scale_inv_scale r).injective

private theorem scale_sub (r : ℚˣ) (p q : QPlane) : scale r (p-q) = scale r p-scale r q := by
  ext <;> simp [scale, mul_sub]

private theorem scale_neg (r : ℚˣ) (p : QPlane) : scale r (-p) = -scale r p := by
  ext <;> simp [scale]

private theorem scale_prod (r : ℚˣ) (p : QPlane) : (scale r p).1*(scale r p).2 = p.1*p.2 := by
  calc
    _ = ((r : ℚ)*(↑r⁻¹ : ℚ))*(p.1*p.2) := by dsimp [scale]; ring
    _ = _ := by simp only [← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]

private theorem kernel_maps (c : ℝ) (r : ℚˣ) : MapsTo (fun f => f ∘ scale r) (kernelSet c) (kernelSet c) := by
  intro f hf
  refine ⟨⟨fun p => hf.1.1 (scale r p), fun p => ?_, fun p hp => ?_⟩, fun s w => ?_⟩
  · simpa only [Function.comp_apply, scale_neg] using hf.1.2.1 (scale r p)
  · exact hf.1.2.2 (scale r p) ((scale_prod r p).trans hp)
  · have h := hf.2 (s.image (scale r)) (w ∘ scale r⁻¹)
    simpa only [Finset.sum_image (scale_inj r).injOn, Function.comp_apply, scale_inv_scale, ← scale_sub] using h

private theorem kernel_nonempty {δ : ℝ} (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (h : ∀ W : Finset QPlane, W.Nonempty → ∃ T ⊆ W, δ * (W.card : ℝ) < T.card ∧
      ∀ x ∈ T, ∀ y ∈ T, (x.1-y.1)*(x.2-y.2) ≠ 1) :
    (kernelSet (δ^2/4)).Nonempty := by
  let c := δ^2/4
  rw [kernelSet_eq]
  have hd : Directed (· ⊇ ·) (kernelPart c) := fun P Q => ⟨P ∪ Q,
    fun _ hf => ⟨hf.1, fun s hs => hf.2 s (hs.trans Finset.subset_union_left)⟩,
    fun _ hf => ⟨hf.1, fun s hs => hf.2 s (hs.trans Finset.subset_union_right)⟩⟩
  apply IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed (kernelPart c) hd
    _ (part_compact c) (part_closed c)
  intro P
  obtain ⟨W, U, hW, hU, hsub⟩ := exists_window P
  obtain ⟨T, hT, hTd, hTi⟩ := h W hW
  let f : QPlane → ℝ := fun p => corr T p / (W.card : ℝ) - c
  have hp : (0 : ℝ) < W.card := by exact_mod_cast hW.card_pos
  refine ⟨f, ⟨fun p => ?_, fun p => by simp only [f, corr_symm], fun p hp' => by simp [f, corr_zero T hTi hp']⟩,
    fun s hs w => ?_⟩
  · have hc₀ : 0 ≤ c := by positivity
    have hc₁ : c ≤ 1 := by dsimp [c]; nlinarith [mul_nonneg hδ (sub_nonneg.mpr hδ₁)]
    obtain ⟨h₀, h₁⟩ := corr_bounds T p
    have hle : (T.card : ℝ) ≤ (W.card : ℝ) := by exact_mod_cast Finset.card_le_card hT
    have hdiv : corr T p / (W.card : ℝ) ≤ 1 := (div_le_one hp).mpr (h₁.trans hle)
    have hdiv₀ := div_nonneg h₀ hp.le
    exact ⟨by dsimp [f]; linarith, by dsimp [f]; linarith⟩
  · simpa only [qform_apply] using corr_pos W T U s hW hδ hTd.le hU
      (fun x hx y hy => hsub x (hs hx) y (hT hy)) w

-- A finite rational window of arbitrarily small independence ratio.
theorem product_one_window (δ : ℝ) (hδ : 0 < δ) :
    ∃ W : Finset QPlane, W.Nonempty ∧ ∀ T : Finset QPlane, T ⊆ W → δ * (W.card : ℝ) < T.card →
      ∃ x ∈ T, ∃ y ∈ T, (x.1-y.1)*(x.2-y.2) = 1 := by
  classical
  by_contra! h
  have hδ₁ : δ ≤ 1 := by
    obtain ⟨T, hT, hTd, _⟩ := h {0} (by simp)
    have hle := Finset.card_le_card hT
    simp only [Finset.card_singleton, Nat.cast_one, mul_one] at hTd hle
    have hle' : (T.card : ℝ) ≤ 1 := by exact_mod_cast hle
    linarith
  let c := δ^2/4
  have hK₀ : (kernelSet c).Nonempty := kernel_nonempty hδ.le hδ₁ h
  have hcl : IsClosed (kernelSet c) := by
    rw [kernelSet_eq]
    exact isClosed_iInter (part_closed c)
  have hcp : IsCompact (kernelSet c) := (part_compact c ∅).of_isClosed_subset hcl
    (fun _ hf => ⟨hf.1, fun s _ w => by simpa using hf.2 s w⟩)
  obtain ⟨f, hf, hfi⟩ := fixed_coordinate_family _ hcp hcl (kernel_convex c) hK₀ scale
    scale_comm (kernel_maps c) (fun f hf p => abs_le.mpr (hf.1.1 p))
  have hn := invariant_kernel_nonneg f hf.2 hf.1.2.1 hfi
  rw [hf.1.2.2 (1,1) (by norm_num)] at hn
  have hc : 0 < c := by dsimp [c]; positivity
  linarith

end Spacetime

theorem OMA.solution : type_of% @OMA.S_arxiv_2308_16885.main := by
  intro ε hε
  obtain ⟨W, hW, hpair⟩ := Spacetime.product_one_window ε hε
  exact Spacetime.integer_distance_of_rational_window W hW hpair
