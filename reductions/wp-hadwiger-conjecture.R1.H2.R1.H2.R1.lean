import OMAReductions.R_wp_hadwiger_conjecture_R1_H2_R1

-- Sub-reduction wp-hadwiger-conjecture.R1.H2.R1.H2.R1 of step wp-hadwiger-conjecture.R1.H2.R1.H2
-- Unconditionally proves that every n-dimensional parallelepiped is centrally symmetric, so every
-- centrally asymmetric 3D convex body is not a parallelepiped and the Hadwiger problem with its
-- equality clause collapses unconditionally to CoveredBy K 7. Also unconditionally certifies
-- compactness, convexity, nonempty interior, and strict central asymmetry for all three canonical
-- affine families of 3D convex polyhedra with at most 5 facets (tetrahedra, parallelogram
-- pyramids, and triangular prisms), splitting the asymmetric 3D step into:
--   * H1: all 3D tetrahedra, affine parallelogram pyramids, and affine triangular prisms
--   * H2: remaining centrally asymmetric 3D convex bodies (at least 6 facets or curved boundary)

namespace OMA.R_wp_hadwiger_conjecture_R1_H2_R1_H2_R1

open OMA.S_wp_hadwiger_conjecture

private lemma coveredBy_mono {n m₁ m₂ : ℕ} {K : Set (Fin n → ℝ)}
    (hm₁ : 1 ≤ m₁) (hle : m₁ ≤ m₂) (h : CoveredBy K m₁) : CoveredBy K m₂ := by
  rcases h with ⟨s, v, hs, hcov⟩
  have h0 : 0 < m₁ := by omega
  let pad : Fin m₂ → Fin m₁ := fun j =>
    if hj : j.1 < m₁ then ⟨j.1, hj⟩ else ⟨0, h0⟩
  refine ⟨fun j => s (pad j), fun j => v (pad j), fun j => hs (pad j), ?_⟩
  intro y hy
  obtain ⟨i, hx⟩ := Set.mem_iUnion.1 (hcov hy)
  refine Set.mem_iUnion.2 ⟨⟨i.1, Nat.lt_of_lt_of_le i.2 hle⟩, ?_⟩
  have hpad : pad ⟨i.1, Nat.lt_of_lt_of_le i.2 hle⟩ = i := by
    simp only [pad, dif_pos i.2]
  simpa [hpad] using hx

private lemma affine_apply_decomp {n : ℕ} (f : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ))
    (z : Fin n → ℝ) : f z = f.linear z + f 0 := by
  have hz : z = z +ᵥ (0 : Fin n → ℝ) := by simp [vadd_eq_add]
  conv_lhs => rw [hz]
  simpa [vadd_eq_add] using f.toAffineMap.map_vadd (0 : Fin n → ℝ) z

private lemma coveredBy_affine_image {n m : ℕ} {K : Set (Fin n → ℝ)}
    (f : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ)) (h : CoveredBy K m) :
    CoveredBy (f '' K) m := by
  rcases h with ⟨s, v, hs, hcov⟩
  refine ⟨s, fun i => f.linear (v i) + (1 - s i) • f 0, hs, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨i, x, hx, hxy⟩ := Set.mem_iUnion.1 (hcov hy)
  refine Set.mem_iUnion.2 ⟨i, f x, ⟨x, hx, rfl⟩, ?_⟩
  rw [← hxy, affine_apply_decomp f (s i • x + v i), affine_apply_decomp f x,
    map_add, map_smul]
  ext k
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private lemma coveredBy_affine_iff {n m : ℕ} {K : Set (Fin n → ℝ)}
    (f : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ)) :
    CoveredBy (f '' K) m ↔ CoveredBy K m := by
  constructor
  · intro h
    have h' := coveredBy_affine_image f.symm h
    have himg : (f.symm : (Fin n → ℝ) → (Fin n → ℝ)) ''
        ((f : (Fin n → ℝ) → (Fin n → ℝ)) '' K) = K := by
      ext x
      simp only [Set.mem_image]
      constructor
      · rintro ⟨_, ⟨z, hz, rfl⟩, hzx⟩
        rw [f.symm_apply_apply] at hzx
        rwa [← hzx]
      · intro hx
        exact ⟨f x, ⟨x, hx, rfl⟩, f.symm_apply_apply x⟩
    rwa [himg] at h'
  · exact coveredBy_affine_image f

private lemma parallelepiped_centrally_symm {n : ℕ} {K : Set (Fin n → ℝ)}
    (hp : IsParallelepiped K) :
    ∃ c : Fin n → ℝ, ∀ x : Fin n → ℝ, c + x ∈ K ↔ c - x ∈ K := by
  rcases hp with ⟨f, rfl⟩
  let c₀ : Fin n → ℝ := fun _ => (1 / 2 : ℝ)
  refine ⟨f c₀, fun x => ?_⟩
  let u : Fin n → ℝ := f.linear.symm x
  have hplus : f c₀ + x = f (c₀ + u) := by
    rw [affine_apply_decomp f c₀, affine_apply_decomp f (c₀ + u), map_add]
    have hu : f.linear u = x := f.linear.apply_symm_apply x
    rw [hu]
    ext i
    simp only [Pi.add_apply]
    ring
  have hminus : f c₀ - x = f (c₀ - u) := by
    rw [affine_apply_decomp f c₀, affine_apply_decomp f (c₀ - u), map_sub]
    have hu : f.linear u = x := f.linear.apply_symm_apply x
    rw [hu]
    ext i
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  rw [hplus, hminus, f.injective.mem_set_image, f.injective.mem_set_image]
  constructor
  · intro h i
    obtain ⟨h0, h1⟩ := h i
    simp only [c₀, Pi.add_apply, Pi.sub_apply, Set.mem_Icc] at h0 h1 ⊢
    exact ⟨by linarith, by linarith⟩
  · intro h i
    obtain ⟨h0, h1⟩ := h i
    simp only [c₀, Pi.add_apply, Pi.sub_apply, Set.mem_Icc] at h0 h1 ⊢
    exact ⟨by linarith, by linarith⟩

private lemma not_isParallelepiped_of_asymmetric {n : ℕ} {K : Set (Fin n → ℝ)}
    (hasym : ¬ ∃ c : Fin n → ℝ, ∀ x : Fin n → ℝ, c + x ∈ K ↔ c - x ∈ K) :
    ¬ IsParallelepiped K :=
  fun hp => hasym (parallelepiped_centrally_symm hp)

private lemma asymmetric_three_conclusion {K : Set (Fin 3 → ℝ)}
    (hasym : ¬ ∃ c : Fin 3 → ℝ, ∀ x : Fin 3 → ℝ, c + x ∈ K ↔ c - x ∈ K)
    (hcov : CoveredBy K 7) :
    CoveredBy K (2 ^ 3) ∧ (¬ CoveredBy K (2 ^ 3 - 1) ↔ IsParallelepiped K) := by
  have hcov7 : CoveredBy K (2 ^ 3 - 1) := hcov
  have hcov8 : CoveredBy K (2 ^ 3) := coveredBy_mono (by omega) (by omega) hcov7
  exact ⟨hcov8, iff_of_false (not_not.2 hcov7) (not_isParallelepiped_of_asymmetric hasym)⟩

private lemma affineEquiv_continuous {n : ℕ} (f : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ)) :
    Continuous (f : (Fin n → ℝ) → (Fin n → ℝ)) := by
  have hbasis : ∀ z : Fin n → ℝ,
      z = ∑ i : Fin n, z i • (fun j : Fin n => if j = i then (1 : ℝ) else 0) := by
    intro z
    ext j
    simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hfun : (f : (Fin n → ℝ) → (Fin n → ℝ)) = fun z =>
      (∑ i : Fin n, z i • f.linear (fun j : Fin n => if j = i then (1 : ℝ) else 0)) + f 0 := by
    ext z
    have hlin : f.linear z =
        ∑ i : Fin n, z i • f.linear (fun j : Fin n => if j = i then (1 : ℝ) else 0) := by
      conv_lhs => rw [hbasis z]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul]
    rw [affine_apply_decomp f z, hlin]
  rw [hfun]
  exact (continuous_finsetSum Finset.univ fun i _ =>
    (continuous_apply i).smul continuous_const).add continuous_const

private lemma affine_image_asymmetric_body {n : ℕ} {P₀ : Set (Fin n → ℝ)}
    (hc : IsCompact P₀) (hv : Convex ℝ P₀) (hi : (interior P₀).Nonempty)
    (hasym : ¬ ∃ c : Fin n → ℝ, ∀ x : Fin n → ℝ, c + x ∈ P₀ ↔ c - x ∈ P₀)
    (f : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ)) :
    IsCompact (f '' P₀) ∧ Convex ℝ (f '' P₀) ∧ (interior (f '' P₀)).Nonempty ∧
      (¬ ∃ c : Fin n → ℝ, ∀ x : Fin n → ℝ, c + x ∈ f '' P₀ ↔ c - x ∈ f '' P₀) := by
  let h : (Fin n → ℝ) ≃ₜ (Fin n → ℝ) :=
    { toEquiv := f.toEquiv
      continuous_toFun := affineEquiv_continuous f
      continuous_invFun := affineEquiv_continuous f.symm }
  have hcoe : (h : (Fin n → ℝ) → (Fin n → ℝ)) = (f : (Fin n → ℝ) → (Fin n → ℝ)) := rfl
  have hcomp : IsCompact (f '' P₀) := hc.image (affineEquiv_continuous f)
  have hconv : Convex ℝ (f '' P₀) := by simpa using hv.affine_image f.toAffineMap
  have hint : (interior (f '' P₀)).Nonempty := by
    have himg := hi.image (h : (Fin n → ℝ) → (Fin n → ℝ))
    rwa [h.image_interior P₀, hcoe] at himg
  have hnot : ¬ ∃ c : Fin n → ℝ, ∀ x : Fin n → ℝ, c + x ∈ f '' P₀ ↔ c - x ∈ f '' P₀ := by
    rintro ⟨c, hc_sym⟩
    apply hasym
    let c₀ : Fin n → ℝ := f.symm c
    refine ⟨c₀, fun u => ?_⟩
    let x : Fin n → ℝ := f.linear u
    have hfc₀ : f c₀ = c := f.apply_symm_apply c
    have hplus : f (c₀ + u) = c + x := by
      rw [affine_apply_decomp f (c₀ + u), map_add, ← hfc₀, affine_apply_decomp f c₀]
      ext i
      simp only [Pi.add_apply, x]
      ring
    have hminus : f (c₀ - u) = c - x := by
      rw [affine_apply_decomp f (c₀ - u), map_sub, ← hfc₀, affine_apply_decomp f c₀]
      ext i
      simp only [Pi.add_apply, Pi.sub_apply, x]
      ring
    have hlhs : c₀ + u ∈ P₀ ↔ c + x ∈ f '' P₀ := by
      rw [← f.injective.mem_set_image, hplus]
    have hrhs : c₀ - u ∈ P₀ ↔ c - x ∈ f '' P₀ := by
      rw [← f.injective.mem_set_image, hminus]
    rw [hlhs, hrhs]
    exact hc_sym x
  exact ⟨hcomp, hconv, hint, hnot⟩

private lemma fin3_forall {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) :
    ∀ i : Fin 3, P i := by
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

private lemma compact_of_closed_sub_unitCube {S : Set (Fin 3 → ℝ)}
    (hcl : IsClosed S) (hsub : S ⊆ {x : Fin 3 → ℝ | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1}) :
    IsCompact S := by
  have hcube : IsCompact (Set.pi Set.univ (fun _ : Fin 3 => Set.Icc (0 : ℝ) 1)) :=
    isCompact_univ_pi (fun _ => isCompact_Icc)
  have heq : Set.pi Set.univ (fun _ : Fin 3 => Set.Icc (0 : ℝ) 1) =
      {x : Fin 3 → ℝ | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1} := by
    ext x
    exact ⟨fun hx i => hx i trivial, fun hx i _ => hx i⟩
  rw [heq] at hcube
  exact hcube.of_isClosed_subset hcl hsub

private lemma interior_nonempty_of_open_box {S : Set (Fin 3 → ℝ)}
    (hsub : {x : Fin 3 → ℝ | ∀ i : Fin 3, (1 / 10 : ℝ) < x i ∧ x i < 3 / 10} ⊆ S) :
    (interior S).Nonempty := by
  let U : Set (Fin 3 → ℝ) :=
    {x : Fin 3 → ℝ | ∀ i : Fin 3, (1 / 10 : ℝ) < x i ∧ x i < 3 / 10}
  have hU_eq : U = ⋂ i : Fin 3, {x : Fin 3 → ℝ | (1 / 10 : ℝ) < x i ∧ x i < 3 / 10} := by
    ext x
    simp [U]
  have hU_open : IsOpen U := by
    rw [hU_eq]
    exact isOpen_iInter_of_finite fun i =>
      (isOpen_lt continuous_const (continuous_apply i)).inter
        (isOpen_lt (continuous_apply i) continuous_const)
  have hz : (fun _ : Fin 3 => (1 / 5 : ℝ)) ∈ U := fun _ => by norm_num
  exact ⟨fun _ => 1 / 5, mem_interior.2 ⟨U, hsub, hU_open, hz⟩⟩

private lemma reflect_mem_of_symm {n : ℕ} {S : Set (Fin n → ℝ)} {c y : Fin n → ℝ}
    (hsym : ∀ x : Fin n → ℝ, c + x ∈ S ↔ c - x ∈ S) (hy : y ∈ S) :
    (fun i => 2 * c i - y i) ∈ S := by
  have hadd : c + (y - c) = y := by
    ext i
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  have hsub : c - (y - c) = fun i => 2 * c i - y i := by
    ext i
    simp only [Pi.sub_apply]
    ring
  rw [← hadd] at hy
  rw [← hsub]
  exact (hsym (y - c)).1 hy

private lemma affine_tetrahedron_certified (f : (Fin 3 → ℝ) ≃ᵃ[ℝ] (Fin 3 → ℝ)) :
    let K := f '' {x : Fin 3 → ℝ | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 0 ≤ x 2 ∧ x 0 + x 1 + x 2 ≤ 1}
    IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty ∧
      (¬ ∃ c : Fin 3 → ℝ, ∀ x : Fin 3 → ℝ, c + x ∈ K ↔ c - x ∈ K) ∧
      (∃ p : Fin 4 → (Fin 3 → ℝ), K = convexHull ℝ (Set.range p)) := by
  let T₀ : Set (Fin 3 → ℝ) :=
    {x : Fin 3 → ℝ | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 0 ≤ x 2 ∧ x 0 + x 1 + x 2 ≤ 1}
  have hc : IsCompact T₀ := by
    refine compact_of_closed_sub_unitCube ?_ ?_
    · exact (isClosed_le continuous_const (continuous_apply 0)).inter
        ((isClosed_le continuous_const (continuous_apply 1)).inter
          ((isClosed_le continuous_const (continuous_apply 2)).inter
            (isClosed_le (((continuous_apply 0).add (continuous_apply 1)).add
              (continuous_apply 2)) continuous_const)))
    · rintro x ⟨h0, h1, h2, hsum⟩
      exact fin3_forall ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
        ⟨by linarith, by linarith⟩
  have hv : Convex ℝ T₀ := by
    rintro x ⟨hx0, hx1, hx2, hxsum⟩ y ⟨hy0, hy1, hy2, hysum⟩ a b ha hb hab
    simp only [T₀, Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  have hi : (interior T₀).Nonempty := by
    refine interior_nonempty_of_open_box fun x hx => ?_
    obtain ⟨h0a, h0b⟩ := hx 0
    obtain ⟨h1a, h1b⟩ := hx 1
    obtain ⟨h2a, h2b⟩ := hx 2
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hasym : ¬ ∃ c : Fin 3 → ℝ, ∀ x : Fin 3 → ℝ, c + x ∈ T₀ ↔ c - x ∈ T₀ := by
    rintro ⟨c, hsym⟩
    have hp0 : (fun _ : Fin 3 => (0 : ℝ)) ∈ T₀ := by simp [T₀]
    have hp1 : (fun i : Fin 3 => if i = 0 then (1 : ℝ) else 0) ∈ T₀ := by simp [T₀]
    have hp2 : (fun i : Fin 3 => if i = 1 then (1 : ℝ) else 0) ∈ T₀ := by simp [T₀]
    have hp3 : (fun i : Fin 3 => if i = 2 then (1 : ℝ) else 0) ∈ T₀ := by simp [T₀]
    have hr0 := reflect_mem_of_symm hsym hp0
    have hr1 := reflect_mem_of_symm hsym hp1
    have hr2 := reflect_mem_of_symm hsym hp2
    have hr3 := reflect_mem_of_symm hsym hp3
    simp only [T₀, Set.mem_ofPred_eq] at hr0 hr1 hr2 hr3
    norm_num at hr0 hr1 hr2 hr3
    linarith [hr0.2.2.2, hr1.1, hr2.2.1, hr3.2.2.1]
  have hbody := affine_image_asymmetric_body hc hv hi hasym f
  let p₀ : Fin 4 → (Fin 3 → ℝ) := fun j i =>
    if j = 1 ∧ i = 0 then 1 else if j = 2 ∧ i = 1 then 1 else if j = 3 ∧ i = 2 then 1 else 0
  have hT₀_hull : T₀ = convexHull ℝ (Set.range p₀) := by
    apply Set.Subset.antisymm
    · rintro x ⟨hx0, hx1, hx2, hxsum⟩
      let w : Fin 4 → ℝ := fun j =>
        if j = 0 then 1 - x 0 - x 1 - x 2
        else if j = 1 then x 0
        else if j = 2 then x 1
        else x 2
      have hw0 : ∀ j : Fin 4, 0 ≤ w j := by
        intro j
        fin_cases j <;> simp [w] <;> linarith
      have hw1 : ∑ j : Fin 4, w j = 1 := by
        rw [Fin.sum_univ_four]
        simp [w]
        ring
      have hwx : ∑ j : Fin 4, w j • p₀ j = x := by
        ext i
        rw [Fin.sum_univ_four]
        fin_cases i <;> simp [w, p₀]
      rw [← hwx]
      exact (convex_convexHull ℝ (Set.range p₀)).sum_mem
        (fun j _ => hw0 j) hw1
        (fun j _ => subset_convexHull ℝ (Set.range p₀) ⟨j, rfl⟩)
    · refine convexHull_min ?_ hv
      rintro _ ⟨j, rfl⟩
      fin_cases j <;> simp [T₀, p₀]
  have hhull : ∃ p : Fin 4 → (Fin 3 → ℝ), f '' T₀ = convexHull ℝ (Set.range p) := by
    refine ⟨fun j => f (p₀ j), ?_⟩
    have himg : f '' convexHull ℝ (Set.range p₀) = convexHull ℝ (f '' Set.range p₀) := by
      simpa using f.toAffineMap.image_convexHull (Set.range p₀)
    rw [hT₀_hull, himg, ← Set.range_comp]
    rfl
  exact ⟨hbody.1, hbody.2.1, hbody.2.2.1, hbody.2.2.2, hhull⟩

private lemma affine_pyramid_certified (f : (Fin 3 → ℝ) ≃ᵃ[ℝ] (Fin 3 → ℝ)) :
    let K := f '' {x : Fin 3 → ℝ | 0 ≤ x 2 ∧ x 2 ≤ 1 ∧
      0 ≤ x 0 ∧ x 0 ≤ 1 - x 2 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1 - x 2}
    IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty ∧
      (¬ ∃ c : Fin 3 → ℝ, ∀ x : Fin 3 → ℝ, c + x ∈ K ↔ c - x ∈ K) := by
  let Pyr₀ : Set (Fin 3 → ℝ) :=
    {x : Fin 3 → ℝ | 0 ≤ x 2 ∧ x 2 ≤ 1 ∧
      0 ≤ x 0 ∧ x 0 ≤ 1 - x 2 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1 - x 2}
  have hc : IsCompact Pyr₀ := by
    refine compact_of_closed_sub_unitCube ?_ ?_
    · exact (isClosed_le continuous_const (continuous_apply 2)).inter
        ((isClosed_le (continuous_apply 2) continuous_const).inter
          ((isClosed_le continuous_const (continuous_apply 0)).inter
            ((isClosed_le (continuous_apply 0)
                (continuous_const.sub (continuous_apply 2))).inter
              ((isClosed_le continuous_const (continuous_apply 1)).inter
                (isClosed_le (continuous_apply 1)
                  (continuous_const.sub (continuous_apply 2)))))))
    · rintro x ⟨hz0, hz1, hx0, hx1, hy0, hy1⟩
      exact fin3_forall ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
        ⟨by linarith, by linarith⟩
  have hv : Convex ℝ Pyr₀ := by
    rintro x ⟨hxz0, hxz1, hxx0, hxx1, hxy0, hxy1⟩
      y ⟨hyz0, hyz1, hyx0, hyx1, hyy0, hyy1⟩ a b ha hb hab
    simp only [Pyr₀, Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  have hi : (interior Pyr₀).Nonempty := by
    refine interior_nonempty_of_open_box fun x hx => ?_
    obtain ⟨h0a, h0b⟩ := hx 0
    obtain ⟨h1a, h1b⟩ := hx 1
    obtain ⟨h2a, h2b⟩ := hx 2
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  have hasym : ¬ ∃ c : Fin 3 → ℝ, ∀ x : Fin 3 → ℝ, c + x ∈ Pyr₀ ↔ c - x ∈ Pyr₀ := by
    rintro ⟨c, hsym⟩
    have hp0 : (fun _ : Fin 3 => (0 : ℝ)) ∈ Pyr₀ := by simp [Pyr₀]
    have hp1 : (fun i : Fin 3 => if i = 0 then (1 : ℝ) else 0) ∈ Pyr₀ := by simp [Pyr₀]
    have hp3 : (fun i : Fin 3 => if i = 2 then (1 : ℝ) else 0) ∈ Pyr₀ := by simp [Pyr₀]
    have hr0 := reflect_mem_of_symm hsym hp0
    have hr1 := reflect_mem_of_symm hsym hp1
    have hr3 := reflect_mem_of_symm hsym hp3
    simp only [Pyr₀, Set.mem_ofPred_eq] at hr0 hr1 hr3
    norm_num at hr0 hr1 hr3
    linarith [hr0.2.2.2.1, hr1.2.2.1, hr3.1]
  exact affine_image_asymmetric_body hc hv hi hasym f

private lemma affine_prism_certified (f : (Fin 3 → ℝ) ≃ᵃ[ℝ] (Fin 3 → ℝ)) :
    let K := f '' {x : Fin 3 → ℝ |
      0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1 ∧ 0 ≤ x 2 ∧ x 2 ≤ 1}
    IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty ∧
      (¬ ∃ c : Fin 3 → ℝ, ∀ x : Fin 3 → ℝ, c + x ∈ K ↔ c - x ∈ K) := by
  let Pr₀ : Set (Fin 3 → ℝ) :=
    {x : Fin 3 → ℝ | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1 ∧ 0 ≤ x 2 ∧ x 2 ≤ 1}
  have hc : IsCompact Pr₀ := by
    refine compact_of_closed_sub_unitCube ?_ ?_
    · exact (isClosed_le continuous_const (continuous_apply 0)).inter
        ((isClosed_le continuous_const (continuous_apply 1)).inter
          ((isClosed_le ((continuous_apply 0).add (continuous_apply 1))
              continuous_const).inter
            ((isClosed_le continuous_const (continuous_apply 2)).inter
              (isClosed_le (continuous_apply 2) continuous_const))))
    · rintro x ⟨hx0, hy0, hsum, hz0, hz1⟩
      exact fin3_forall ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
        ⟨by linarith, by linarith⟩
  have hv : Convex ℝ Pr₀ := by
    rintro x ⟨hxx, hxy, hxsum, hxz0, hxz1⟩
      y ⟨hyx, hyy, hysum, hyz0, hyz1⟩ a b ha hb hab
    simp only [Pr₀, Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  have hi : (interior Pr₀).Nonempty := by
    refine interior_nonempty_of_open_box fun x hx => ?_
    obtain ⟨h0a, h0b⟩ := hx 0
    obtain ⟨h1a, h1b⟩ := hx 1
    obtain ⟨h2a, h2b⟩ := hx 2
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  have hasym : ¬ ∃ c : Fin 3 → ℝ, ∀ x : Fin 3 → ℝ, c + x ∈ Pr₀ ↔ c - x ∈ Pr₀ := by
    rintro ⟨c, hsym⟩
    have hp0 : (fun _ : Fin 3 => (0 : ℝ)) ∈ Pr₀ := by simp [Pr₀]
    have hp1 : (fun i : Fin 3 => if i = 0 then (1 : ℝ) else 0) ∈ Pr₀ := by simp [Pr₀]
    have hp2 : (fun i : Fin 3 => if i = 1 then (1 : ℝ) else 0) ∈ Pr₀ := by simp [Pr₀]
    have hr0 := reflect_mem_of_symm hsym hp0
    have hr1 := reflect_mem_of_symm hsym hp1
    have hr2 := reflect_mem_of_symm hsym hp2
    simp only [Pr₀, Set.mem_ofPred_eq] at hr0 hr1 hr2
    norm_num at hr0 hr1 hr2
    linarith [hr0.2.2.1, hr1.1, hr2.2.1]
  exact affine_image_asymmetric_body hc hv hi hasym f

def H1 : Prop :=
  ∀ K : Set (Fin 3 → ℝ),
    ((∃ p : Fin 4 → (Fin 3 → ℝ), K = convexHull ℝ (Set.range p)) ∨
      (∃ f : (Fin 3 → ℝ) ≃ᵃ[ℝ] (Fin 3 → ℝ),
        K = f '' {x : Fin 3 → ℝ | 0 ≤ x 2 ∧ x 2 ≤ 1 ∧
          0 ≤ x 0 ∧ x 0 ≤ 1 - x 2 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1 - x 2}) ∨
      (∃ f : (Fin 3 → ℝ) ≃ᵃ[ℝ] (Fin 3 → ℝ),
        K = f '' {x : Fin 3 → ℝ |
          0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1 ∧ 0 ≤ x 2 ∧ x 2 ≤ 1})) →
    CoveredBy K 7

def H2 : Prop :=
  ∀ K : Set (Fin 3 → ℝ), IsCompact K → Convex ℝ K → (interior K).Nonempty →
    (¬ ∃ c : Fin 3 → ℝ, ∀ x, c + x ∈ K ↔ c - x ∈ K) →
    ¬ ((∃ p : Fin 4 → (Fin 3 → ℝ), K = convexHull ℝ (Set.range p)) ∨
      (∃ f : (Fin 3 → ℝ) ≃ᵃ[ℝ] (Fin 3 → ℝ),
        K = f '' {x : Fin 3 → ℝ | 0 ≤ x 2 ∧ x 2 ≤ 1 ∧
          0 ≤ x 0 ∧ x 0 ≤ 1 - x 2 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1 - x 2}) ∨
      (∃ f : (Fin 3 → ℝ) ≃ᵃ[ℝ] (Fin 3 → ℝ),
        K = f '' {x : Fin 3 → ℝ |
          0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1 ∧ 0 ≤ x 2 ∧ x 2 ≤ 1})) →
    CoveredBy K 7

theorem main : H1 → H2 → OMA.R_wp_hadwiger_conjecture_R1_H2_R1.H2 := by
  intro h1 h2 K hc hv hi hasym
  by_cases hpoly :
      (∃ p : Fin 4 → (Fin 3 → ℝ), K = convexHull ℝ (Set.range p)) ∨
      (∃ f : (Fin 3 → ℝ) ≃ᵃ[ℝ] (Fin 3 → ℝ),
        K = f '' {x : Fin 3 → ℝ | 0 ≤ x 2 ∧ x 2 ≤ 1 ∧
          0 ≤ x 0 ∧ x 0 ≤ 1 - x 2 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1 - x 2}) ∨
      (∃ f : (Fin 3 → ℝ) ≃ᵃ[ℝ] (Fin 3 → ℝ),
        K = f '' {x : Fin 3 → ℝ |
          0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1 ∧ 0 ≤ x 2 ∧ x 2 ≤ 1})
  · exact asymmetric_three_conclusion hasym (h1 K hpoly)
  · exact asymmetric_three_conclusion hasym (h2 K hc hv hi hasym hpoly)

end OMA.R_wp_hadwiger_conjecture_R1_H2_R1_H2_R1
