import FormalConjectures.ErdosProblems.«189»

/-! Direct 9-coloring of ℝ² by half-unit grid cells modulo 3 in each coordinate:
two points of the same color at distance 1 must share the same half-unit cell in
both coordinates, forcing squared distance < 1/4 + 1/4 = 1/2 < 1. -/

theorem OMA.solution : type_of% @Erdos189.erdos_189.variants.square := by
  intro h
  obtain ⟨_, hk⟩ := h 9 (by decide) fun x =>
    ⟨((⌊2 * x 0⌋ % 3) * 3 + ⌊2 * x 1⌋ % 3).toNat, by omega⟩
  obtain ⟨a, b, c, d, mono, _, area, shape⟩ := hk 1 zero_lt_one
  have hc := congrArg Fin.val ((mono (by simp : a ∈ ({a, b, c, d} : Set _))).trans
    (mono (by simp : b ∈ ({a, b, c, d} : Set _))).symm)
  change ((⌊2 * a 0⌋ % 3) * 3 + ⌊2 * a 1⌋ % 3).toNat =
    ((⌊2 * b 0⌋ % 3) * 3 + ⌊2 * b 1⌋ % 3).toNat at hc
  change dist a b * dist b c = 1 at area
  rw [← shape.2.2.2, ← sq, EuclideanSpace.dist_sq_eq] at area
  simp only [Fin.sum_univ_two, Real.dist_eq, sq_abs] at area
  have bound : ∀ i : Fin 2, ⌊2 * a i⌋ % 3 = ⌊2 * b i⌋ % 3 → (a i - b i) ^ 2 ≤ 1 →
      (a i - b i) ^ 2 < 1 / 4 := fun i hm hu => by
    have h1 := Int.floor_le (2 * a i); have h2 := Int.lt_floor_add_one (2 * a i)
    have h3 := Int.floor_le (2 * b i); have h4 := Int.lt_floor_add_one (2 * b i)
    have hlo : (⌊2 * b i⌋ : ℤ) < ⌊2 * a i⌋ + 3 := by exact_mod_cast (by nlinarith : (⌊2 * b i⌋ : ℝ) < ⌊2 * a i⌋ + 3)
    have hhi : (⌊2 * a i⌋ : ℤ) < ⌊2 * b i⌋ + 3 := by exact_mod_cast (by nlinarith : (⌊2 * a i⌋ : ℝ) < ⌊2 * b i⌋ + 3)
    have heq : ⌊2 * a i⌋ = ⌊2 * b i⌋ := by omega
    rw [heq] at h1 h2; nlinarith
  linarith [bound 0 (by omega) (by nlinarith [sq_nonneg (a 1 - b 1)]),
    bound 1 (by omega) (by nlinarith [sq_nonneg (a 0 - b 0)])]
