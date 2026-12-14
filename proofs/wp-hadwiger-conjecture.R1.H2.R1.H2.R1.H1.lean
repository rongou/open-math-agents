import OMAReductions.R_wp_hadwiger_conjecture_R1_H2_R1_H2_R1

-- Proof of step wp-hadwiger-conjecture.R1.H2.R1.H2.R1.H1
-- Proves sharp explicit positive homothetic coverings at uniform scale 3 / 4 (and hence CoveredBy K 7)
-- for every 3D convex polyhedron with at most 5 facets:
--   1. All 3D tetrahedra K = convexHull R (range p): covered by 4 homothets via barycentric
--      pigeonhole with scale 3 / 4 and translations (1 / 4) • p_j.
--   2. All 3D affine parallelogram pyramids: reduced by affine invariance to the reference
--      square pyramid and covered by 5 homothets of scale 3 / 4 (1 apex shift + 4 base shifts).
--   3. All 3D affine triangular prisms: reduced by affine invariance to the reference
--      triangular prism and covered by 6 homothets of scale 3 / 4 (3 bottom + 3 top shifts).

namespace OMA.PolyhedraLeFiveHadwiger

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

private lemma mem_convexHull_range_weights {n m : ℕ} (p : Fin m → (Fin n → ℝ))
    {x : Fin n → ℝ} (hx : x ∈ convexHull ℝ (Set.range p)) :
    ∃ w : Fin m → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i : Fin m, w i = 1) ∧
      ∑ i : Fin m, w i • p i = x := by
  let S : Set (Fin n → ℝ) :=
    {z | ∃ w : Fin m → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i : Fin m, w i = 1) ∧
      ∑ i : Fin m, w i • p i = z}
  have hsub : Set.range p ⊆ S := by
    rintro _ ⟨j, rfl⟩
    refine ⟨fun i => if i = j then (1 : ℝ) else 0, ?_, ?_, ?_⟩
    · intro i
      dsimp only
      split_ifs <;> norm_num
    · simp
    · simp [ite_smul]
  have hconv : Convex ℝ S := by
    rintro x₁ ⟨w₁, hw₁0, hw₁1, rfl⟩ x₂ ⟨w₂, hw₂0, hw₂1, rfl⟩ a b ha hb hab
    refine ⟨fun i => a * w₁ i + b * w₂ i, ?_, ?_, ?_⟩
    · intro i
      have h1 := hw₁0 i
      have h2 := hw₂0 i
      positivity
    · simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hw₁1, hw₂1, mul_one, hab]
    · simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]
  exact convexHull_min hsub hconv hx

private lemma tetrahedron_coveredBy_four (p : Fin 4 → (Fin 3 → ℝ)) :
    CoveredBy (convexHull ℝ (Set.range p)) 4 := by
  refine ⟨fun _ => 3 / 4, fun j => (1 / 4 : ℝ) • p j, fun _ => by norm_num, ?_⟩
  intro x hx
  obtain ⟨w, hw0, hw1, hwx⟩ := mem_convexHull_range_weights p hx
  have ⟨j, hj⟩ : ∃ j : Fin 4, (1 / 4 : ℝ) ≤ w j := by
    by_contra hlt
    have hlt' : ∀ j : Fin 4, w j < 1 / 4 :=
      fun j => lt_of_not_ge fun hge => hlt ⟨j, hge⟩
    have hsum_lt : ∑ j : Fin 4, w j < ∑ _j : Fin 4, (1 / 4 : ℝ) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun j _ => hlt' j)
    have hconst : (∑ _j : Fin 4, (1 / 4 : ℝ)) = 1 := by norm_num
    linarith
  let δ : Fin 4 → ℝ := fun i => if i = j then 1 / 4 else 0
  let w' : Fin 4 → ℝ := fun i => (w i - δ i) * (4 / 3)
  have hw'0 : ∀ i : Fin 4, 0 ≤ w' i := by
    intro i
    dsimp [w', δ]
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl]
      linarith
    · rw [if_neg hij]
      linarith [hw0 i]
  have hδ_sum : ∑ i : Fin 4, δ i = 1 / 4 := by simp [δ]
  have hw'1 : ∑ i : Fin 4, w' i = 1 := by
    dsimp [w']
    rw [← Finset.sum_mul, Finset.sum_sub_distrib, hw1, hδ_sum]
    norm_num
  let y : Fin 3 → ℝ := ∑ i : Fin 4, w' i • p i
  have hy_mem : y ∈ convexHull ℝ (Set.range p) :=
    (convex_convexHull ℝ (Set.range p)).sum_mem
      (fun i _ => hw'0 i) hw'1
      (fun i _ => subset_convexHull ℝ (Set.range p) ⟨i, rfl⟩)
  refine Set.mem_iUnion.2 ⟨j, y, hy_mem, ?_⟩
  have hδ_vec : ∑ i : Fin 4, δ i • p i = (1 / 4 : ℝ) • p j := by
    simp [δ, ite_smul]
  calc
    (3 / 4 : ℝ) • y + (1 / 4 : ℝ) • p j
        = ∑ i : Fin 4, ((3 / 4 : ℝ) * w' i) • p i + ∑ i : Fin 4, δ i • p i := by
          rw [← hδ_vec, Finset.smul_sum]
          simp only [smul_smul]
    _ = ∑ i : Fin 4, (((3 / 4 : ℝ) * w' i) + δ i) • p i := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [add_smul]
    _ = ∑ i : Fin 4, w i • p i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          congr 1
          dsimp [w']
          ring
    _ = x := hwx

private lemma coveredBy_three_quarters {m : ℕ} {S : Set (Fin 3 → ℝ)}
      (v : Fin m → (Fin 3 → ℝ))
      (hcov : ∀ x ∈ S, ∃ j : Fin m, (fun i : Fin 3 => (4 / 3 : ℝ) * (x i - v j i)) ∈ S) :
      CoveredBy S m := by
  refine ⟨fun _ => 3 / 4, v, fun _ => by norm_num, ?_⟩
  intro x hx
  obtain ⟨j, hj⟩ := hcov x hx
  refine Set.mem_iUnion.2 ⟨j, fun i => (4 / 3 : ℝ) * (x i - v j i), hj, ?_⟩
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private lemma refPyramid_coveredBy_five :
    CoveredBy {x : Fin 3 → ℝ | 0 ≤ x 2 ∧ x 2 ≤ 1 ∧
      0 ≤ x 0 ∧ x 0 ≤ 1 - x 2 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1 - x 2} 5 := by
  let v : Fin 5 → (Fin 3 → ℝ) := fun j i =>
    if j = 0 then (if i = 2 then 1 / 4 else 0)
    else if j = 1 then 0
    else if j = 2 then (if i = 0 then 1 / 4 else 0)
    else if j = 3 then (if i = 1 then 1 / 4 else 0)
    else (if i = 0 ∨ i = 1 then 1 / 4 else 0)
  refine coveredBy_three_quarters v ?_
  rintro x ⟨hz0, hz1, hx0, hx1, hy0, hy1⟩
  by_cases hz : (1 / 4 : ℝ) ≤ x 2
  · refine ⟨0, ?_⟩
    simp [v]
    norm_num
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · by_cases hx : x 0 ≤ 1 / 2
    · by_cases hy : x 1 ≤ 1 / 2
      · refine ⟨1, ?_⟩
        simp [v]
        norm_num
        exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
      · refine ⟨3, ?_⟩
        simp [v]
        norm_num
        exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
    · by_cases hy : x 1 ≤ 1 / 2
      · refine ⟨2, ?_⟩
        simp [v]
        norm_num
        exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
      · refine ⟨4, ?_⟩
        simp [v]
        norm_num
        exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

private lemma refPrism_coveredBy_six :
    CoveredBy {x : Fin 3 → ℝ |
      0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1 ∧ 0 ≤ x 2 ∧ x 2 ≤ 1} 6 := by
  let v : Fin 6 → (Fin 3 → ℝ) := fun j i =>
    if j = 0 then 0
    else if j = 1 then (if i = 0 then 1 / 4 else 0)
    else if j = 2 then (if i = 1 then 1 / 4 else 0)
    else if j = 3 then (if i = 2 then 1 / 4 else 0)
    else if j = 4 then (if i = 0 ∨ i = 2 then 1 / 4 else 0)
    else (if i = 1 ∨ i = 2 then 1 / 4 else 0)
  refine coveredBy_three_quarters v ?_
  rintro x ⟨hx0, hy0, hsum, hz0, hz1⟩
  by_cases hz : x 2 ≤ 3 / 4
  · by_cases hx : (1 / 4 : ℝ) ≤ x 0
    · refine ⟨1, ?_⟩
      simp [v]
      norm_num
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
    · by_cases hy : (1 / 4 : ℝ) ≤ x 1
      · refine ⟨2, ?_⟩
        simp [v]
        norm_num
        exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
      · refine ⟨0, ?_⟩
        simp [v]
        norm_num
        exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · by_cases hx : (1 / 4 : ℝ) ≤ x 0
    · refine ⟨4, ?_⟩
      simp [v]
      norm_num
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
    · by_cases hy : (1 / 4 : ℝ) ≤ x 1
      · refine ⟨5, ?_⟩
        simp [v]
        norm_num
        exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
      · refine ⟨3, ?_⟩
        simp [v]
        norm_num
        exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

theorem main : OMA.R_wp_hadwiger_conjecture_R1_H2_R1_H2_R1.H1 := by
  intro K hpoly
  rcases hpoly with ⟨p, rfl⟩ | ⟨f, rfl⟩ | ⟨f, rfl⟩
  · exact coveredBy_mono (by omega) (by omega) (tetrahedron_coveredBy_four p)
  · exact coveredBy_mono (by omega) (by omega)
      (coveredBy_affine_image f refPyramid_coveredBy_five)
  · exact coveredBy_mono (by omega) (by omega)
      (coveredBy_affine_image f refPrism_coveredBy_six)

end OMA.PolyhedraLeFiveHadwiger

theorem OMA.solution : OMA.R_wp_hadwiger_conjecture_R1_H2_R1_H2_R1.H1 :=
  OMA.PolyhedraLeFiveHadwiger.main
