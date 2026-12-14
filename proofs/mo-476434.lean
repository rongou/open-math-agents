import OMAStatements.S_mo_476434
import Mathlib

/-- Chaining along a segment: a bound `B` at scale `δ` gives `|f x - f y| ≤ (‖y - x‖/δ + 2) B`. -/
theorem OMA.mo_476434_chain {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {s : Set X}
    {f : X → ℝ} (hs : Convex ℝ s) {δ B : ℝ} (hδ : 0 < δ) (hB : 0 ≤ B)
    (hb : OMA.S_mo_476434.scaleBound s f δ B) {x y : X} (hx : x ∈ s) (hy : y ∈ s) :
    dist (f x) (f y) ≤ (‖y - x‖ / δ + 2) * B := by
  set N : ℕ := ⌈‖y - x‖ / δ⌉₊ + 1 with hNdef
  have hN : (0 : ℝ) < N := by positivity
  have hNle : (N : ℝ) ≤ ‖y - x‖ / δ + 2 := by
    have := Nat.ceil_lt_add_one (div_nonneg (norm_nonneg (y - x)) hδ.le)
    rw [hNdef]
    push_cast
    linarith
  have hNge : ‖y - x‖ ≤ δ * N := by
    have h1 : ‖y - x‖ / δ ≤ ⌈‖y - x‖ / δ⌉₊ := Nat.le_ceil _
    have h2 : (⌈‖y - x‖ / δ⌉₊ : ℝ) ≤ N := by rw [hNdef]; push_cast; linarith
    rw [div_le_iff₀ hδ] at h1
    nlinarith
  let p : ℕ → X := fun i => x + ((i : ℝ) / N) • (y - x)
  have hp0 : p 0 = x := by simp [p]
  have hpN : p N = y := by
    simp only [p]
    rw [div_self hN.ne', one_smul, add_sub_cancel]
  have hmem : ∀ i ≤ N, p i ∈ s := fun i hi =>
    hs.add_smul_sub_mem hx hy ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hi) hN.le⟩
  have hstep : ∀ i < N, dist (p i) (p (i + 1)) ≤ δ := by
    intro i _
    rw [dist_eq_norm]
    have : p i - p (i + 1) = -((1 / (N : ℝ)) • (y - x)) := by
      simp only [p]
      push_cast
      rw [add_div, add_smul]
      module
    rw [this, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    rw [one_div, inv_mul_le_iff₀ hN]
    linarith
  have htel : f x - f y = ∑ i ∈ Finset.range N, (f (p i) - f (p (i + 1))) := by
    rw [Finset.sum_range_sub' (fun i => f (p i)) N, hp0, hpN]
  rw [Real.dist_eq, htel]
  calc |∑ i ∈ Finset.range N, (f (p i) - f (p (i + 1)))|
      ≤ ∑ i ∈ Finset.range N, |f (p i) - f (p (i + 1))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ Finset.range N, B := by
        apply Finset.sum_le_sum
        intro i hi
        rw [Finset.mem_range] at hi
        rw [← Real.dist_eq]
        exact hb _ (hmem i hi.le) _ (hmem (i + 1) hi) (hstep i hi)
    _ = N * B := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ (‖y - x‖ / δ + 2) * B := mul_le_mul_of_nonneg_right hNle hB

/-- If arbitrarily small scales `δ` satisfy the bound `K δ`, then `f` is `K`-Lipschitz on `s`. -/
theorem OMA.mo_476434_lip {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {s : Set X}
    {f : X → ℝ} (hs : Convex ℝ s) {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ ε > (0 : ℝ), ∃ δ, 0 < δ ∧ δ < ε ∧ OMA.S_mo_476434.scaleBound s f δ (K * δ))
    {x y : X} (hx : x ∈ s) (hy : y ∈ s) :
    dist (f x) (f y) ≤ K * dist x y := by
  rw [dist_comm x y, dist_eq_norm y x]
  apply le_of_forall_pos_le_add
  intro e he
  obtain ⟨δ, hδ, hδe, hb⟩ := h (e / (2 * K + 1)) (by positivity)
  have := OMA.mo_476434_chain hs hδ (by positivity) hb hx hy
  have h1 : (‖y - x‖ / δ + 2) * (K * δ) = K * ‖y - x‖ + 2 * K * δ := by
    field_simp
  rw [h1] at this
  have h2 : 2 * K * δ ≤ e := by
    have h3 : δ * (2 * K + 1) < e := by
      rw [lt_div_iff₀ (by positivity)] at hδe
      exact hδe
    nlinarith
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_476434.main := by
  intro X _ _ s f hs
  constructor
  · constructor
    · intro h x hx y hy
      have hall : ∀ K > (0 : ℝ), dist (f x) (f y) ≤ K * dist x y := by
        intro K hK
        apply OMA.mo_476434_lip hs hK.le _ hx hy
        intro ε hε
        obtain ⟨ε₀, hε₀, hb⟩ := h K hK
        refine ⟨min ε ε₀ / 2, by positivity, ?_, hb _ (by positivity) ?_⟩
        · have := min_le_left ε ε₀
          linarith
        · have := min_le_right ε ε₀
          have := lt_min hε hε₀
          linarith
      have h0 : dist (f x) (f y) ≤ 0 := by
        apply le_of_forall_pos_le_add
        intro e he
        by_cases hxy : dist x y = 0
        · have := hall 1 one_pos
          rw [hxy] at this
          linarith
        · have hpos : 0 < dist x y := lt_of_le_of_ne dist_nonneg (Ne.symm hxy)
          have := hall (e / dist x y) (by positivity)
          rw [div_mul_cancel₀ _ hxy] at this
          linarith
      exact dist_le_zero.mp h0
    · intro h K hK
      refine ⟨1, one_pos, fun δ hδ _ => ?_⟩
      unfold OMA.S_mo_476434.scaleBound
      intro x hx y hy _
      rw [h x hx y hy, dist_self]
      positivity
  · constructor
    · rintro h ⟨K0, hK0⟩
      obtain ⟨ε, hε, hb⟩ := h ((K0 : ℝ) + 1) (by positivity)
      apply hb (ε / 2) (by positivity) (by linarith)
      unfold OMA.S_mo_476434.scaleBound
      intro x hx y hy hxy
      have := hK0.dist_le_mul x hx y hy
      have hK0' : (0 : ℝ) ≤ K0 := K0.2
      nlinarith [dist_nonneg (x := x) (y := y)]
    · intro hnot K hK
      by_contra hne
      push Not at hne
      apply hnot
      refine ⟨⟨K, hK.le⟩, LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_⟩
      exact OMA.mo_476434_lip hs hK.le (fun ε hε => by
        obtain ⟨δ, hδ, hδε, hb⟩ := hne ε hε
        exact ⟨δ, hδ, hδε, hb⟩) hx hy
