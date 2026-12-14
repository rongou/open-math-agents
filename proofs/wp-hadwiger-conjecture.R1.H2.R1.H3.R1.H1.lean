import OMAReductions.R_wp_hadwiger_conjecture_R1_H2_R1_H3_R1

-- Proof of step wp-hadwiger-conjecture.R1.H2.R1.H3.R1.H1
-- Proves that in every dimension n >= 4, every n-dimensional simplex and every n-dimensional
-- ellipsoid can be covered by n + 1 (and hence 2^n - 1) smaller positive homothetic copies.
--   1. Simplices K = convexHull R (range p): barycentric pigeonhole with scale n / (n + 1)
--      and translations (1 / (n + 1)) • p_j.
--   2. Ellipsoids K = f '' B (where B is the Euclidean unit ball): affine invariance reduces
--      to B, which is covered explicitly by n + 1 smaller balls with scale
--      1 - 1 / (128 * n^3) and centers (1 / (8 * n^2)) • d_j along the n standard basis
--      vectors and (-1, ..., -1).

namespace OMA.SimplexEllipsoidHadwiger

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
  rw [ ← hxy, affine_apply_decomp f (s i • x + v i), affine_apply_decomp f x,
    map_add, map_smul ]
  ext k
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private lemma n_add_one_le_two_pow_sub_one {n : ℕ} (hn : 4 ≤ n) : n + 1 ≤ 2 ^ n - 1 := by
  induction n, hn using Nat.le_induction with
  | base => omega
  | succ k hk ih =>
    have hpos : 2 ^ 4 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
    rw [Nat.pow_succ]
    omega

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

private lemma simplex_coveredBy_succ {n : ℕ} (hn : 1 ≤ n)
    (p : Fin (n + 1) → (Fin n → ℝ)) :
    CoveredBy (convexHull ℝ (Set.range p)) (n + 1) := by
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  refine ⟨fun _ => (n : ℝ) / ((n : ℝ) + 1),
    fun j => (1 / ((n : ℝ) + 1)) • p j,
    fun _ => ⟨by positivity, by rw [div_lt_one hn1]; linarith⟩, ?_⟩
  intro x hx
  obtain ⟨w, hw0, hw1, hwx⟩ := mem_convexHull_range_weights p hx
  have ⟨j, hj⟩ : ∃ j : Fin (n + 1), 1 / ((n : ℝ) + 1) ≤ w j := by
    by_contra hlt
    have hlt' : ∀ j : Fin (n + 1), w j < 1 / ((n : ℝ) + 1) :=
      fun j => lt_of_not_ge fun hge => hlt ⟨j, hge⟩
    have hsum_lt : ∑ j : Fin (n + 1), w j < ∑ _j : Fin (n + 1), (1 / ((n : ℝ) + 1)) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun j _ => hlt' j)
    have hconst : (∑ _j : Fin (n + 1), (1 / ((n : ℝ) + 1))) = 1 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      field_simp
    linarith
  let δ : Fin (n + 1) → ℝ := fun i => if i = j then 1 / ((n : ℝ) + 1) else 0
  let w' : Fin (n + 1) → ℝ := fun i => (w i - δ i) * (((n : ℝ) + 1) / (n : ℝ))
  have hw'0 : ∀ i : Fin (n + 1), 0 ≤ w' i := by
    intro i
    have hsub0 : 0 ≤ w i - δ i := by
      dsimp [δ]
      by_cases hij : i = j
      · subst hij
        rw [if_pos rfl]
        linarith
      · rw [if_neg hij]
        linarith [hw0 i]
    have hfac : (0 : ℝ) ≤ ((n : ℝ) + 1) / (n : ℝ) := by positivity
    exact mul_nonneg hsub0 hfac
  have hδ_sum : ∑ i : Fin (n + 1), δ i = 1 / ((n : ℝ) + 1) := by
    simp [δ]
  have hw'1 : ∑ i : Fin (n + 1), w' i = 1 := by
    dsimp [w']
    rw [← Finset.sum_mul, Finset.sum_sub_distrib, hw1, hδ_sum]
    field_simp
    ring
  let y : Fin n → ℝ := ∑ i : Fin (n + 1), w' i • p i
  have hy_mem : y ∈ convexHull ℝ (Set.range p) :=
    (convex_convexHull ℝ (Set.range p)).sum_mem
      (fun i _ => hw'0 i) hw'1
      (fun i _ => subset_convexHull ℝ (Set.range p) ⟨i, rfl⟩)
  refine Set.mem_iUnion.2 ⟨j, y, hy_mem, ?_⟩
  have hδ_vec : ∑ i : Fin (n + 1), δ i • p i = (1 / ((n : ℝ) + 1)) • p j := by
    simp [δ, ite_smul]
  calc
    ((n : ℝ) / ((n : ℝ) + 1)) • y + (1 / ((n : ℝ) + 1)) • p j
        = ∑ i : Fin (n + 1), (((n : ℝ) / ((n : ℝ) + 1)) * w' i) • p i +
            ∑ i : Fin (n + 1), δ i • p i := by
          rw [← hδ_vec, Finset.smul_sum]
          simp only [smul_smul]
    _ = ∑ i : Fin (n + 1), ((((n : ℝ) / ((n : ℝ) + 1)) * w' i) + δ i) • p i := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [add_smul]
    _ = ∑ i : Fin (n + 1), w i • p i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          congr 1
          dsimp [w']
          field_simp
          ring
    _ = x := hwx

private lemma sum_sq_le_sq_sum_of_nonneg {ι : Type*} (s : Finset ι) (u : ι → ℝ)
    (hu : ∀ k ∈ s, 0 ≤ u k) :
    (∑ k ∈ s, (u k) ^ 2) ≤ (∑ k ∈ s, u k) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => norm_num
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hua : 0 ≤ u a := hu a (Finset.mem_insert_self a s)
    have hus : ∀ k ∈ s, 0 ≤ u k := fun k hk => hu k (Finset.mem_insert_of_mem hk)
    have hsum_nonneg : 0 ≤ ∑ k ∈ s, u k := Finset.sum_nonneg hus
    have hih := ih hus
    nlinarith

private lemma unitBall_coveredBy_succ {n : ℕ} (hn : 4 ≤ n) :
    CoveredBy {x : Fin n → ℝ | ∑ i : Fin n, (x i) ^ 2 ≤ 1} (n + 1) := by
  let N : ℝ := (n : ℝ)
  have hN4 : (4 : ℝ) ≤ N := by
    dsimp [N]
    exact_mod_cast hn
  have hN0 : (0 : ℝ) < N := by linarith
  let ε : ℝ := 1 / (8 * N ^ 2)
  let σ : ℝ := 1 - 1 / (128 * N ^ 3)
  have hε0 : 0 < ε := by dsimp [ε]; positivity
  have hN2_ge : (16 : ℝ) ≤ N ^ 2 := by nlinarith
  have hN3_ge : (64 : ℝ) ≤ N ^ 3 := by
    have hcube : N ^ 3 = N * N ^ 2 := by ring
    rw [hcube]
    nlinarith
  have hσ_ge : (7 / 8 : ℝ) ≤ σ := by
    dsimp [σ]
    have hdiv : 1 / (128 * N ^ 3) ≤ (1 / 8 : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith
  have hσ0 : 0 < σ := by linarith
  have hσ1 : σ < 1 := by
    dsimp [σ]
    have hpos : 0 < 1 / (128 * N ^ 3) := by positivity
    linarith
  let d : Fin (n + 1) → (Fin n → ℝ) := fun j i =>
    if j.1 < n then (if i.1 = j.1 then (1 : ℝ) else 0) else (-1 : ℝ)
  refine ⟨fun _ => σ, fun j i => ε * d j i, fun _ => ⟨hσ0, hσ1⟩, ?_⟩
  intro y hy
  have hd_cast_dot : ∀ k : Fin n, ∑ i : Fin n, y i * d k.castSucc i = y k := by
    intro k
    have heq : ∀ i : Fin n, y i * d k.castSucc i = if i = k then y i else 0 := by
      intro i
      dsimp [d]
      rw [if_pos k.2]
      by_cases hik : i = k
      · subst hik
        simp
      · have hval : i.1 ≠ k.1 := fun hv => hik (Fin.ext hv)
        simp [hik, hval]
    simp [heq]
  have hd_cast_norm : ∀ k : Fin n, ∑ i : Fin n, (d k.castSucc i) ^ 2 = 1 := by
    intro k
    have heq : ∀ i : Fin n, (d k.castSucc i) ^ 2 = if i = k then (1 : ℝ) else 0 := by
      intro i
      dsimp [d]
      rw [if_pos k.2]
      by_cases hik : i = k
      · subst hik
        simp
      · have hval : i.1 ≠ k.1 := fun hv => hik (Fin.ext hv)
        simp [hik, hval]
    simp [heq]
  have hd_last_dot : ∑ i : Fin n, y i * d (Fin.last n) i = - ∑ i : Fin n, y i := by
    have heq : ∀ i : Fin n, y i * d (Fin.last n) i = - y i := by
      intro i
      dsimp [d]
      simp
    simp [heq, Finset.sum_neg_distrib]
  have hd_last_norm : ∑ i : Fin n, (d (Fin.last n) i) ^ 2 = N := by
    have heq : ∀ i : Fin n, (d (Fin.last n) i) ^ 2 = 1 := by
      intro i
      dsimp [d]
      simp
    simp [heq, N]
  have hquad : ∀ j : Fin (n + 1),
      ∑ i : Fin n, (y i - ε * d j i) ^ 2 =
        (∑ i : Fin n, (y i) ^ 2) - 2 * ε * (∑ i : Fin n, y i * d j i) +
          ε ^ 2 * (∑ i : Fin n, (d j i) ^ 2) := by
    intro j
    have hexp : ∀ i : Fin n,
        (y i - ε * d j i) ^ 2 =
          (y i) ^ 2 - 2 * ε * (y i * d j i) + ε ^ 2 * (d j i) ^ 2 := by
      intro i
      ring
    simp only [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  suffices hchoose : ∃ j : Fin (n + 1), ∑ i : Fin n, (y i - ε * d j i) ^ 2 ≤ σ ^ 2 by
    obtain ⟨j, hj⟩ := hchoose
    let x : Fin n → ℝ := fun i => (y i - ε * d j i) / σ
    refine Set.mem_iUnion.2 ⟨j, x, ?_, ?_⟩
    · change ∑ i : Fin n, ((y i - ε * d j i) / σ) ^ 2 ≤ 1
      have hdiv : (∑ i : Fin n, ((y i - ε * d j i) / σ) ^ 2) =
          (∑ i : Fin n, (y i - ε * d j i) ^ 2) / σ ^ 2 := by
        simp only [div_pow, Finset.sum_div]
      rw [hdiv, div_le_one (sq_pos_of_pos hσ0)]
      exact hj
    · ext i
      change σ * ((y i - ε * d j i) / σ) + ε * d j i = y i
      have hσ_ne : σ ≠ 0 := ne_of_gt hσ0
      field_simp
      ring
  by_cases hhalf : ∑ i : Fin n, (y i) ^ 2 ≤ (1 / 2 : ℝ)
  · let k₀ : Fin n := ⟨0, by omega⟩
    refine ⟨k₀.castSucc, ?_⟩
    rw [hquad, hd_cast_dot, hd_cast_norm]
    have hyk_sq : (y k₀) ^ 2 ≤ ∑ i : Fin n, (y i) ^ 2 :=
      Finset.single_le_sum (fun i _ => sq_nonneg (y i)) (Finset.mem_univ k₀)
    have hyk_ge : (-1 : ℝ) ≤ y k₀ := by nlinarith
    have hε_le : ε ≤ (1 / 128 : ℝ) := by
      dsimp [ε]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    nlinarith
  · have hgt_half : (1 / 2 : ℝ) < ∑ i : Fin n, (y i) ^ 2 := lt_of_not_ge hhalf
    have ⟨j, hdot, hnorm⟩ : ∃ j : Fin (n + 1),
        1 / (4 * N) ≤ ∑ i : Fin n, y i * d j i ∧
          ∑ i : Fin n, (d j i) ^ 2 ≤ N := by
      by_cases hex : ∃ k : Fin n, 1 / (4 * N) ≤ y k
      · obtain ⟨k, hk⟩ := hex
        exact ⟨k.castSucc, by rwa [hd_cast_dot], by rw [hd_cast_norm]; linarith⟩
      · refine ⟨Fin.last n, ?_, by rw [hd_last_norm]⟩
        rw [hd_last_dot]
        let α : ℝ := 1 / (4 * N)
        have hα0 : 0 < α := by dsimp [α]; positivity
        have hall : ∀ k : Fin n, y k ≤ α :=
          fun k => le_of_not_ge fun hge => hex ⟨k, hge⟩
        let u : Fin n → ℝ := fun k => α - y k
        have hu0 : ∀ k : Fin n, 0 ≤ u k := fun k => sub_nonneg.2 (hall k)
        have hsq_bound : ∀ k : Fin n, (y k) ^ 2 ≤ α ^ 2 + (u k) ^ 2 := by
          intro k
          have hk0 := hu0 k
          dsimp [u] at hk0 ⊢
          nlinarith
        have hsum_sq : ∑ k : Fin n, (y k) ^ 2 ≤ N * α ^ 2 + (∑ k : Fin n, u k) ^ 2 := by
          calc
            ∑ k : Fin n, (y k) ^ 2
                ≤ ∑ k : Fin n, (α ^ 2 + (u k) ^ 2) :=
                  Finset.sum_le_sum (fun k _ => hsq_bound k)
            _ = N * α ^ 2 + ∑ k : Fin n, (u k) ^ 2 := by
                  simp [Finset.sum_add_distrib, N]
            _ ≤ N * α ^ 2 + (∑ k : Fin n, u k) ^ 2 := by
                  linarith [sum_sq_le_sq_sum_of_nonneg Finset.univ u (fun k _ => hu0 k)]
        have hNα2 : N * α ^ 2 ≤ (1 / 64 : ℝ) := by
          have heq : N * α ^ 2 = 1 / (16 * N) := by
            dsimp [α]
            field_simp
            ring
          rw [heq, div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith
        have hu_sum_nonneg : 0 ≤ ∑ k : Fin n, u k := Finset.sum_nonneg (fun k _ => hu0 k)
        have hu_sum_ge : (1 / 2 : ℝ) ≤ ∑ k : Fin n, u k := by nlinarith
        have hu_sum_eq : ∑ k : Fin n, u k = (1 / 4 : ℝ) - ∑ k : Fin n, y k := by
          dsimp [u]
          rw [Finset.sum_sub_distrib]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hNα : N * α = (1 / 4 : ℝ) := by
            dsimp [α]
            field_simp
          dsimp [N] at hNα
          linarith
        have hα_le : α ≤ (1 / 4 : ℝ) := by
          dsimp [α]
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith
        change α ≤ - ∑ i : Fin n, y i
        linarith
    refine ⟨j, ?_⟩
    rw [hquad]
    have hstep1 :
        (∑ i : Fin n, (y i) ^ 2) - 2 * ε * (∑ i : Fin n, y i * d j i) +
            ε ^ 2 * (∑ i : Fin n, (d j i) ^ 2) ≤
          1 - 2 * ε * (1 / (4 * N)) + ε ^ 2 * N := by
      have hy1 : ∑ i : Fin n, (y i) ^ 2 ≤ 1 := hy
      nlinarith
    have hgap :
        σ ^ 2 - (1 - 2 * ε * (1 / (4 * N)) + ε ^ 2 * N) =
          1 / (32 * N ^ 3) + 1 / (16384 * N ^ 6) := by
      dsimp [ε, σ]
      field_simp
      ring
    have hgap_nonneg : 0 ≤ σ ^ 2 - (1 - 2 * ε * (1 / (4 * N)) + ε ^ 2 * N) := by
      rw [hgap]
      positivity
    linarith

theorem main : OMA.R_wp_hadwiger_conjecture_R1_H2_R1_H3_R1.H1 := by
  intro n hn K _hc _hv _hi hse
  have hle : n + 1 ≤ 2 ^ n - 1 := n_add_one_le_two_pow_sub_one hn
  have h1le : 1 ≤ n + 1 := by omega
  rcases hse with ⟨p, rfl⟩ | ⟨f, rfl⟩
  · exact coveredBy_mono h1le hle (simplex_coveredBy_succ (by omega) p)
  · exact coveredBy_mono h1le hle (coveredBy_affine_image f (unitBall_coveredBy_succ hn))

end OMA.SimplexEllipsoidHadwiger

theorem OMA.solution : OMA.R_wp_hadwiger_conjecture_R1_H2_R1_H3_R1.H1 :=
  OMA.SimplexEllipsoidHadwiger.main
