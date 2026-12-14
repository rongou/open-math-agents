import OMAStatements.S_mo_407923
-- Credit: @longvvy

namespace OMA.Aux407923
open scoped InnerProductSpace

theorem one_step {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : Set E) (hA : ∀ a ∈ A, ‖a‖ ≤ 1) (f : E) (ε : ℝ) (hε : 0 < ε)
    (S0 : Finset E) (g0 : E) (hS0 : (↑S0 : Set E) ⊆ A)
    (hg0 : g0 ∈ Submodule.span ℝ (S0 : Set E))
    (hr0 : ∀ v ∈ Submodule.span ℝ (S0 : Set E), ⟪f - g0, v⟫_ℝ = 0) :
    (∀ a ∈ A, |⟪f - g0, a⟫_ℝ| ≤ ε) ∨
    ∃ (S1 : Finset E) (g1 : E), (↑S1 : Set E) ⊆ A ∧ S1.card ≤ S0.card + 1 ∧
      g1 ∈ Submodule.span ℝ (S1 : Set E) ∧
      (∀ v ∈ Submodule.span ℝ (S1 : Set E), ⟪f - g1, v⟫_ℝ = 0) ∧
      ⌈(‖f - g1‖ / ε) ^ 2⌉₊ + 1 ≤ ⌈(‖f - g0‖ / ε) ^ 2⌉₊ := by
  classical
  by_cases h : ∀ a ∈ A, |⟪f - g0, a⟫_ℝ| ≤ ε
  · exact Or.inl h
  right
  push_neg at h
  obtain ⟨a, haA, hlt⟩ := h
  set S1 : Finset E := insert a S0 with hS1
  set K : Submodule ℝ E := Submodule.span ℝ (S1 : Set E) with hK
  haveI : FiniteDimensional ℝ K := FiniteDimensional.span_finset ℝ S1
  set g1 : E := K.starProjection f with hg1
  have hg1K : g1 ∈ K := Submodule.starProjection_apply_mem K f
  have hr1K : f - g1 ∈ Kᗮ := Submodule.sub_starProjection_mem_orthogonal f
  have hr1 : ∀ v ∈ K, ⟪f - g1, v⟫_ℝ = 0 := by
    intro v hv
    rw [real_inner_comm]
    exact (Submodule.mem_orthogonal K (f - g1)).1 hr1K v hv
  have haK : a ∈ K := Submodule.subset_span (Finset.mem_insert_self a S0)
  have hS0K : Submodule.span ℝ (S0 : Set E) ≤ K :=
    Submodule.span_mono (by simp [hS1])
  have hdK : g1 - g0 ∈ K := K.sub_mem hg1K (hS0K hg0)
  have hsplit : f - g0 = (f - g1) + (g1 - g0) := by abel
  have hperp : ⟪f - g1, g1 - g0⟫_ℝ = 0 := hr1 _ hdK
  have hpyth : ‖f - g0‖ ^ 2 = ‖f - g1‖ ^ 2 + ‖g1 - g0‖ ^ 2 := by
    conv_lhs => rw [hsplit]
    rw [norm_add_sq_real, hperp]; ring
  have hin : ⟪f - g0, a⟫_ℝ = ⟪g1 - g0, a⟫_ℝ := by
    rw [hsplit, inner_add_left, hr1 a haK]; ring
  have hda : ε < ‖g1 - g0‖ := by
    have h1 : |⟪g1 - g0, a⟫_ℝ| ≤ ‖g1 - g0‖ * ‖a‖ := abs_real_inner_le_norm _ _
    have h2 : ‖g1 - g0‖ * ‖a‖ ≤ ‖g1 - g0‖ := mul_le_of_le_one_right (norm_nonneg _) (hA a haA)
    rw [hin] at hlt
    linarith
  have hsq : ‖f - g1‖ ^ 2 + ε ^ 2 ≤ ‖f - g0‖ ^ 2 := by
    have : ε ^ 2 ≤ ‖g1 - g0‖ ^ 2 := by
      apply pow_le_pow_left₀ hε.le hda.le
    linarith
  refine ⟨S1, g1, ?_, ?_, hg1K, hr1, ?_⟩
  · intro x hx
    rcases Finset.mem_insert.1 (by exact_mod_cast hx) with rfl | hx'
    · exact haA
    · exact hS0 hx'
  · exact Finset.card_insert_le a S0
  · set x0 : ℝ := (‖f - g0‖ / ε) ^ 2 with hx0
    set x1 : ℝ := (‖f - g1‖ / ε) ^ 2 with hx1
    have hx1nn : 0 ≤ x1 := sq_nonneg _
    have hle : x1 + 1 ≤ x0 := by
      rw [hx0, hx1, div_pow, div_pow, ← sub_nonneg]
      have : ‖f - g0‖ ^ 2 / ε ^ 2 - (‖f - g1‖ ^ 2 / ε ^ 2 + 1)
          = (‖f - g0‖ ^ 2 - ‖f - g1‖ ^ 2 - ε ^ 2) / ε ^ 2 := by
        field_simp
        ring
      rw [this]
      exact div_nonneg (by linarith) (sq_nonneg _)
    have hm : 1 ≤ ⌈x0⌉₊ := Nat.one_le_iff_ne_zero.2 (by
      intro h0
      have := Nat.ceil_eq_zero.1 h0
      linarith)
    have hcast : ((⌈x0⌉₊ - 1 : ℕ) : ℝ) = (⌈x0⌉₊ : ℝ) - 1 := by
      rw [Nat.cast_sub hm]; simp
    have : ⌈x1⌉₊ ≤ ⌈x0⌉₊ - 1 := by
      apply Nat.ceil_le.2
      rw [hcast]
      have := Nat.le_ceil x0
      linarith
    omega

theorem aux {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : Set E) (hA : ∀ a ∈ A, ‖a‖ ≤ 1) (f : E) (ε : ℝ) (hε : 0 < ε) :
    ∀ M : ℕ, ∀ (S0 : Finset E) (g0 : E), (↑S0 : Set E) ⊆ A →
      g0 ∈ Submodule.span ℝ (S0 : Set E) →
      (∀ v ∈ Submodule.span ℝ (S0 : Set E), ⟪f - g0, v⟫_ℝ = 0) →
      ⌈(‖f - g0‖ / ε) ^ 2⌉₊ ≤ M →
      ∃ (S : Finset E) (g : E), (↑S : Set E) ⊆ A ∧ S.card ≤ S0.card + M ∧
        g ∈ Submodule.span ℝ (S : Set E) ∧
        (∀ v ∈ Submodule.span ℝ (S : Set E), ⟪f - g, v⟫_ℝ = 0) ∧
        (∀ a ∈ A, |⟪f - g, a⟫_ℝ| ≤ ε) := by
  intro M
  induction M with
  | zero =>
    intro S0 g0 h1 h2 h3 h4
    rcases one_step A hA f ε hε S0 g0 h1 h2 h3 with h | ⟨S1, g1, -, -, -, -, h5⟩
    · exact ⟨S0, g0, h1, by simp, h2, h3, h⟩
    · omega
  | succ M ih =>
    intro S0 g0 h1 h2 h3 h4
    rcases one_step A hA f ε hε S0 g0 h1 h2 h3 with h | ⟨S1, g1, e1, e2, e3, e4, e5⟩
    · exact ⟨S0, g0, h1, by omega, h2, h3, h⟩
    · obtain ⟨S, g, r1, r2, r3, r4, r5⟩ := ih S1 g1 e1 e3 e4 (by omega)
      exact ⟨S, g, r1, by omega, r3, r4, r5⟩

end OMA.Aux407923

open OMA.Aux407923 in
theorem OMA.solution : type_of% @OMA.S_mo_407923.main := by
  intro E _ _ A f ε hA hε
  obtain ⟨S, g, h1, h2, h3, h4, h5⟩ := aux A hA f ε hε ⌈(‖f‖ / ε) ^ 2⌉₊ ∅ 0
    (by simp) (by simp) (by simp) (by simp)
  refine ⟨S, g, h1, by simpa using h2, h3, h4, h5, ?_⟩
  have hperp : inner ℝ (f - g) g = 0 := h4 g h3
  have : f = g + (f - g) := by abel
  conv_lhs => rw [this]
  rw [norm_add_sq_real, real_inner_comm (f - g) g, hperp]; ring