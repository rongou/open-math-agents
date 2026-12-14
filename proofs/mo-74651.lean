import OMAStatements.S_mo_74651

namespace AdjunctionDegreeProof

theorem main_proof : ∀ {P : Type*} [AddCommGroup P] (deg : P →+ ℤ) (h : P → ℕ)
    (g : ℕ) (A N K : P) (adj : K = A + N)
    (rr : ∀ L : P, (h L : ℤ) - h (K - L) = deg L + 1 - g),
    deg A + deg N + 2 * (1 - (g : ℤ)) = 0 ∧
    (deg A + deg N + (1 - (g : ℤ)) = 0 ↔ g = 1) := by
  intro P _ deg h g A N K adj rr
  have h1 := rr K
  have h2 := rr 0
  rw [sub_self] at h1
  rw [sub_zero, map_zero] at h2
  have hK : deg K = deg A + deg N := by rw [adj, map_add]
  have e : deg A + deg N + 2 * (1 - (g : ℤ)) = 0 := by linarith
  refine ⟨e, ⟨fun h3 => ?_, fun hg => ?_⟩⟩
  · have : (g : ℤ) = 1 := by linarith
    exact_mod_cast this
  · have : (g : ℤ) = 1 := by exact_mod_cast hg
    linarith

end AdjunctionDegreeProof

theorem OMA.solution : type_of% @OMA.S_mo_74651.main := AdjunctionDegreeProof.main_proof
