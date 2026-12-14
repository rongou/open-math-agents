import OMAReductions.R_wp_hadwiger_conjecture_R1_H2_R1

-- Sub-reduction wp-hadwiger-conjecture.R1.H2.R1.H3.R1 of step wp-hadwiger-conjecture.R1.H2.R1.H3
-- Unconditionally resolves all high-dimensional parallelepipeds (both the 2^n upper bound and the
-- 2^n - 1 obstruction via vertex pigeonhole), proves affine invariance and monotonicity of
-- CoveredBy, and reduces the remaining non-parallelepiped case in dimensions n >= 4 to:
--   * H1: all n-dimensional simplices and n-dimensional ellipsoids across n >= 4
--   * H2: remaining high-dimensional non-parallelepiped convex bodies across n >= 4

namespace OMA.R_wp_hadwiger_conjecture_R1_H2_R1_H3_R1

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

private lemma unitCube_coveredBy_two_pow {n : ℕ} :
    CoveredBy {x : Fin n → ℝ | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1} (2 ^ n) := by
  classical
  have hcard : Fintype.card (Fin n → Bool) = Fintype.card (Fin (2 ^ n)) := by simp
  let e : (Fin n → Bool) ≃ Fin (2 ^ n) := Fintype.equivOfCardEq hcard
  refine ⟨fun _ => 3 / 4,
    fun j i => if e.symm j i then (1 / 4 : ℝ) else 0,
    fun _ => by norm_num, ?_⟩
  intro y hy
  let b : Fin n → Bool := fun i => if (1 / 2 : ℝ) ≤ y i then true else false
  let x : Fin n → ℝ := fun i =>
    if (1 / 2 : ℝ) ≤ y i then (4 * y i - 1) / 3 else 4 * y i / 3
  refine Set.mem_iUnion.2 ⟨e b, x, ?_, ?_⟩
  · intro i
    obtain ⟨hy0, hy1⟩ := hy i
    dsimp [x]
    split_ifs with h
    · exact ⟨by linarith, by linarith⟩
    · exact ⟨by linarith, by linarith⟩
  · ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, e.symm_apply_apply, x, b]
    by_cases h : (1 / 2 : ℝ) ≤ y i
    · rw [if_pos h, if_pos h]
      simp only [ite_true]
      ring
    · rw [if_neg h, if_neg h]
      simp only [Bool.false_eq_true, ite_false]
      ring

private lemma unitCube_not_coveredBy_two_pow_sub_one {n : ℕ} :
    ¬ CoveredBy {x : Fin n → ℝ | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1} (2 ^ n - 1) := by
  rintro ⟨s, v, hs, hcov⟩
  let Q : Set (Fin n → ℝ) := {x : Fin n → ℝ | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1}
  let c : (Fin n → Bool) → (Fin n → ℝ) := fun b i => if b i then (1 : ℝ) else 0
  have hcQ : ∀ b : Fin n → Bool, c b ∈ Q := by
    intro b i
    dsimp [c]
    cases b i <;> simp
  have hex : ∀ b : Fin n → Bool,
      ∃ j : Fin (2 ^ n - 1), ∃ x : Fin n → ℝ, x ∈ Q ∧ s j • x + v j = c b := by
    intro b
    obtain ⟨j, x, hx, hEq⟩ := Set.mem_iUnion.1 (hcov (hcQ b))
    exact ⟨j, x, hx, hEq⟩
  choose idx x hx hEq using hex
  have hlt : Fintype.card (Fin (2 ^ n - 1)) < Fintype.card (Fin n → Bool) := by
    simp only [Fintype.card_fin, Fintype.card_fun, Fintype.card_bool]
    have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
    omega
  obtain ⟨b₁, b₂, hb, hidx⟩ := Fintype.exists_ne_map_eq_of_card_lt idx hlt
  have ⟨i, hi⟩ : ∃ i : Fin n, b₁ i ≠ b₂ i := by
    by_contra h
    exact hb (funext fun i => Classical.not_not.1 fun hne => h ⟨i, hne⟩)
  let j : Fin (2 ^ n - 1) := idx b₁
  have h1 : s j * x b₁ i + v j i = c b₁ i := by
    simpa [j] using congrFun (hEq b₁) i
  have h2 : s j * x b₂ i + v j i = c b₂ i := by
    have hEq2 := congrFun (hEq b₂) i
    rw [← hidx] at hEq2
    simpa [j] using hEq2
  obtain ⟨hs0, hs1⟩ := hs j
  obtain ⟨hx10, hx11⟩ := hx b₁ i
  obtain ⟨hx20, hx21⟩ := hx b₂ i
  dsimp [c] at h1 h2
  cases hb1 : b₁ i <;> cases hb2 : b₂ i
  · exact hi (hb1.trans hb2.symm)
  · simp only [hb1, hb2] at h1 h2
    norm_num at h1 h2
    nlinarith
  · simp only [hb1, hb2] at h1 h2
    norm_num at h1 h2
    nlinarith
  · exact hi (hb1.trans hb2.symm)

private lemma parallelepiped_hadwiger {n : ℕ} {K : Set (Fin n → ℝ)}
    (hp : IsParallelepiped K) :
    CoveredBy K (2 ^ n) ∧ (¬ CoveredBy K (2 ^ n - 1) ↔ IsParallelepiped K) := by
  have hcov : CoveredBy K (2 ^ n) := by
    rcases hp with ⟨f, rfl⟩
    exact (coveredBy_affine_iff f).2 unitCube_coveredBy_two_pow
  have hnot : ¬ CoveredBy K (2 ^ n - 1) := by
    rcases hp with ⟨f, rfl⟩
    rw [coveredBy_affine_iff f]
    exact unitCube_not_coveredBy_two_pow_sub_one
  exact ⟨hcov, iff_of_true hnot hp⟩

private lemma n_add_one_le_two_pow_sub_one {n : ℕ} (hn : 4 ≤ n) : n + 1 ≤ 2 ^ n - 1 := by
  induction n, hn using Nat.le_induction with
  | base => omega
  | succ k hk ih =>
    have hpos : 2 ^ 4 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
    rw [Nat.pow_succ]
    omega

private lemma one_le_two_pow_sub_one {n : ℕ} (hn : 4 ≤ n) : 1 ≤ 2 ^ n - 1 := by
  have h := n_add_one_le_two_pow_sub_one hn
  omega

private lemma non_parallelepiped_conclusion {n : ℕ} {K : Set (Fin n → ℝ)}
    (hn : 4 ≤ n) (hnp : ¬ IsParallelepiped K) (hcov : CoveredBy K (2 ^ n - 1)) :
    CoveredBy K (2 ^ n) ∧ (¬ CoveredBy K (2 ^ n - 1) ↔ IsParallelepiped K) :=
  ⟨coveredBy_mono (one_le_two_pow_sub_one hn) (Nat.sub_le _ _) hcov,
    iff_of_false (not_not.2 hcov) hnp⟩

def H1 : Prop :=
  ∀ n : ℕ, 4 ≤ n → ∀ K : Set (Fin n → ℝ), IsCompact K → Convex ℝ K →
    (interior K).Nonempty →
    ((∃ p : Fin (n + 1) → (Fin n → ℝ), K = convexHull ℝ (Set.range p)) ∨
      (∃ f : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ),
        K = f '' {x : Fin n → ℝ | ∑ i : Fin n, (x i) ^ 2 ≤ 1})) →
    CoveredBy K (2 ^ n - 1)

def H2 : Prop :=
  ∀ n : ℕ, 4 ≤ n → ∀ K : Set (Fin n → ℝ), IsCompact K → Convex ℝ K →
    (interior K).Nonempty →
    ¬ IsParallelepiped K →
    ¬ ((∃ p : Fin (n + 1) → (Fin n → ℝ), K = convexHull ℝ (Set.range p)) ∨
      (∃ f : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ),
        K = f '' {x : Fin n → ℝ | ∑ i : Fin n, (x i) ^ 2 ≤ 1})) →
    CoveredBy K (2 ^ n - 1)

theorem main : H1 → H2 → OMA.R_wp_hadwiger_conjecture_R1_H2_R1.H3 := by
  intro h1 h2 n hn K hc hv hi
  by_cases hp : IsParallelepiped K
  · exact parallelepiped_hadwiger hp
  · by_cases hse :
        (∃ p : Fin (n + 1) → (Fin n → ℝ), K = convexHull ℝ (Set.range p)) ∨
        (∃ f : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ),
          K = f '' {x : Fin n → ℝ | ∑ i : Fin n, (x i) ^ 2 ≤ 1})
    · exact non_parallelepiped_conclusion hn hp (h1 n hn K hc hv hi hse)
    · exact non_parallelepiped_conclusion hn hp (h2 n hn K hc hv hi hp hse)

end OMA.R_wp_hadwiger_conjecture_R1_H2_R1_H3_R1
