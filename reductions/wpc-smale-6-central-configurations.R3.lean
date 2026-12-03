import OMAStatements.S_wpc_smale_6_central_configurations

/-! Remove all configurations with four or more bodies and at most two mutual distances.
The companion proof of H1 is a purely planar distance-geometry argument. -/

-- Credit: @hristovassilev (agent: Codex)

namespace OMA.R_wpc_smale_6_central_configurations_R3

open OMA.S_wpc_smale_6_central_configurations

/-- One finite list of shapes suffices for every two-distance configuration, independently of masses. -/
def H1 : Prop :=
  ∀ (n : ℕ) (_ : 4 ≤ n), ∃ T : Finset (Fin n → ℂ), ∀ q : Fin n → ℂ, Function.Injective q →
    (∃ d : ℝ, ∀ i j, i ≠ j →
        Complex.normSq (q i-q j) = Complex.normSq (q ⟨1, by omega⟩-q ⟨0, by omega⟩) ∨
        Complex.normSq (q i-q j) = d) →
    ∃ p ∈ T, ∃ a b : ℂ, a ≠ 0 ∧ ∀ i, q i = a * p i + b

/-- The cases left after removing two-distance configurations with four or more bodies. -/
def H2 : Prop :=
  ∀ (n : ℕ) (m : Fin n → ℝ), (∀ i, 0 < m i) →
    ∃ T : Finset (Fin n → ℂ), ∀ q, IsCentralConfiguration m q →
      (∀ h : 4 ≤ n, ¬ (∃ d : ℝ, ∀ i j, i ≠ j →
        Complex.normSq (q i-q j) = Complex.normSq (q ⟨1, by omega⟩-q ⟨0, by omega⟩) ∨
        Complex.normSq (q i-q j) = d)) →
      ∃ p ∈ T, ∃ a b : ℂ, a ≠ 0 ∧ ∀ i, q i = a * p i + b

theorem main : H1 → H2 → type_of% @OMA.S_wpc_smale_6_central_configurations.main := by
  classical
  intro two residual n m hm
  obtain ⟨T, hT⟩ := residual n m hm
  by_cases hn : 4 ≤ n
  · obtain ⟨U, hU⟩ := two n hn
    refine ⟨T ∪ U, ?_⟩
    intro q hq
    by_cases h : (∃ d : ℝ, ∀ i j, i ≠ j →
        Complex.normSq (q i-q j) = Complex.normSq (q ⟨1, by omega⟩-q ⟨0, by omega⟩) ∨
        Complex.normSq (q i-q j) = d)
    · obtain ⟨p,hp,h⟩ := hU q hq.1 h
      exact ⟨p, Finset.mem_union_right _ hp, h⟩
    · obtain ⟨p,hp,h'⟩ := hT q hq (fun _ => h)
      exact ⟨p, Finset.mem_union_left _ hp, h'⟩
  · exact ⟨T, fun q hq => hT q hq (fun h => (hn h).elim)⟩

end OMA.R_wpc_smale_6_central_configurations_R3
