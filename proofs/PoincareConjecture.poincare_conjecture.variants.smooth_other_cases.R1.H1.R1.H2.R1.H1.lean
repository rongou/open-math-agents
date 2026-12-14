import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_smooth_other_cases_R1_H1_R1_H2_R1

-- Proof of PoincareConjecture.poincare_conjecture.variants.smooth_other_cases.R1.H1.R1.H2.R1.H1
-- Credit: @Oceanswave

/-!
# Proof of `PoincareConjecture.poincare_conjecture.variants.smooth_other_cases.R1.H1.R1.H2.R1.H1`

Establishes the arithmetic Browder/Hill-Hopkins-Ravenel dichotomy for `n > 4` with `n % 4 = 1`
outside Kervaire dimensions `{6, 14, 30, 62, 126}`, and transfers any non-diffeomorphic pair of
smooth homotopy spheres to an exotic sphere.
-/

open scoped Manifold ContDiff EuclideanGeometry ContinuousMap

private lemma exists_odd_prime_dvd_or_eq_two_pow :
    ∀ m : ℕ, 0 < m → (∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ∣ m) ∨ ∃ r : ℕ, m = 2 ^ r := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm
    by_cases h1 : m = 1
    · exact Or.inr ⟨0, by simp [h1]⟩
    · by_cases h2 : 2 ∣ m
      · obtain ⟨q, hq⟩ := h2
        have hq_pos : 0 < q := by omega
        have hq_lt : q < m := by omega
        rcases ih q hq_lt hq_pos with ⟨p, hp, hp2, hpq⟩ | ⟨r, hr⟩
        · exact Or.inl ⟨p, hp, hp2, dvd_trans hpq ⟨2, by rw [mul_comm]; exact hq⟩⟩
        · exact Or.inr ⟨r + 1, by rw [hq, hr, pow_succ]; ring⟩
      · refine Or.inl ⟨m.minFac, Nat.minFac_prime h1, ?_, Nat.minFac_dvd m⟩
        intro heq
        exact h2 (heq ▸ Nat.minFac_dvd m)

private lemma browder_hhr_dichotomy (n : ℕ) (hn : 4 < n) (hmod : n % 4 = 1)
    (h6 : n + 1 ≠ 6) (h14 : n + 1 ≠ 14) (h30 : n + 1 ≠ 30)
    (h62 : n + 1 ≠ 62) (h126 : n + 1 ≠ 126) :
    (∃ k : ℕ, 2 ≤ k ∧ n = 4 * k + 1 ∧ ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ∣ k + 1) ∨
    (∃ j : ℕ, 8 ≤ j ∧ n = 2 ^ j - 3) := by
  set k := n / 4
  have hnk : n = 4 * k + 1 := by omega
  have hk2 : 2 ≤ k := by omega
  rcases exists_odd_prime_dvd_or_eq_two_pow (k + 1) (by omega) with
    ⟨p, hp, hp2, hpk⟩ | ⟨r, hr⟩
  · exact Or.inl ⟨k, hk2, hnk, p, hp, hp2, hpk⟩
  · by_cases hr6 : 6 ≤ r
    · refine Or.inr ⟨r + 2, by omega, ?_⟩
      have hpow : 2 ^ (r + 2) = 4 * (k + 1) := by
        rw [pow_add, ← hr]
        ring
      omega
    · have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by omega
      rcases hr_cases with rfl | rfl | rfl | rfl | rfl | rfl <;>
        (norm_num at hr; omega)

private lemma pair_to_exotic_sphere (n : ℕ)
    (hpair : ∃ (M₀ M₁ : Type) (_ : TopologicalSpace M₀) (_ : TopologicalSpace M₁)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) M₀)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) M₁)
      (_ : IsManifold (𝓡 n) ∞ M₀) (_ : IsManifold (𝓡 n) ∞ M₁),
      Nonempty (M₀ ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) ∧
      Nonempty (M₁ ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) ∧
      IsEmpty (M₀ ≃ₘ⟮𝓡 n, 𝓡 n⟯ M₁)) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) M)
      (_ : IsManifold (𝓡 n) ∞ M)
      (_ : M ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1),
      IsEmpty (M ≃ₘ⟮𝓡 n, 𝓡 n⟯ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := by
  obtain ⟨M₀, M₁, t₀, t₁, c₀, c₁, s₀, s₁, ⟨e₀⟩, ⟨e₁⟩, hne⟩ := hpair
  let _ : TopologicalSpace M₀ := t₀
  let _ : TopologicalSpace M₁ := t₁
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin n)) M₀ := c₀
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin n)) M₁ := c₁
  by_cases h0 : Nonempty (M₀ ≃ₘ⟮𝓡 n, 𝓡 n⟯ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
  · obtain ⟨d₀⟩ := h0
    exact ⟨M₁, t₁, c₁, s₁, e₁, ⟨fun d₁ => hne.false (d₀.trans d₁.symm)⟩⟩
  · exact ⟨M₀, t₀, c₀, s₀, e₀, ⟨fun d₀ => h0 ⟨d₀⟩⟩⟩

theorem OMA.solution :
    OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_other_cases_R1_H1_R1_H2_R1.H1 :=
  ⟨browder_hhr_dichotomy, pair_to_exotic_sphere⟩
