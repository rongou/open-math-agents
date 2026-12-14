import OMAStatements.S_mo_489897

open OMA.S_mo_489897

namespace OMA.P_mo_489897

theorem mem_graph {R : Type*} [CommRing R] (s : R) (v : R × R) :
    v ∈ graph s ↔ v.2 = s * v.1 := Iff.rfl

theorem sat_graph {R : Type*} [CommRing R] [IsDomain R] (s : R) : Saturated (graph s) := by
  intro c hc v hv
  rw [mem_graph] at hv ⊢
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hv
  have h : c * (v.2 - s * v.1) = 0 := by rw [mul_sub, hv]; ring
  rcases mul_eq_zero.mp h with h | h
  · exact absurd h hc
  · exact sub_eq_zero.mp h

theorem inf_graph {R : Type*} [CommRing R] [IsDomain R] (s : R) (hs : s ≠ 0) :
    graph (0 : R) ⊓ graph s = ⊥ := by
  rw [eq_bot_iff]
  intro v hv
  rw [Submodule.mem_inf, mem_graph, mem_graph] at hv
  rw [Submodule.mem_bot]
  obtain ⟨h1, h2⟩ := hv
  rw [zero_mul] at h1
  rw [h1] at h2
  have : v.1 = 0 := by
    rcases mul_eq_zero.mp h2.symm with h | h
    · exact absurd h hs
    · exact h
  exact Prod.ext this h1

theorem sc_ne (i : Fin 3) : sectionCoeff i ≠ 0 := by
  unfold sectionCoeff
  split
  · exact one_ne_zero
  · exact MvPolynomial.X_ne_zero _

end OMA.P_mo_489897

open OMA.P_mo_489897 in
theorem OMA.solution : type_of% @OMA.S_mo_489897.main := by
  refine ⟨fun i => ⟨sat_graph _, sat_graph _, inf_graph _ (sc_ne i)⟩, ?_⟩
  intro hsat
  have h01 : ¬ ((0 : Fin 3) = 1) := by decide
  have hsc : sectionCoeff 1 = MvPolynomial.X ⟨0, h01⟩ := by
    unfold sectionCoeff
    rw [dif_neg h01]
  have hmem : (MvPolynomial.X ⟨0, h01⟩ : Chart 1) • ((0 : Chart 1), (1 : Chart 1)) ∈
      graph (0 : Chart 1) ⊔ graph (sectionCoeff 1) := by
    rw [Submodule.mem_sup]
    refine ⟨((-1 : Chart 1), (0 : Chart 1)), ?_, ((1 : Chart 1), MvPolynomial.X ⟨0, h01⟩), ?_, ?_⟩
    · rw [mem_graph]; simp
    · rw [mem_graph, hsc]; simp
    · simp
  have := hsat _ (MvPolynomial.X_ne_zero _) _ hmem
  rw [Submodule.mem_sup] at this
  obtain ⟨y, hy, z, hz, hyz⟩ := this
  rw [mem_graph] at hy hz
  rw [hsc] at hz
  have h2 : y.2 + z.2 = 1 := congrArg Prod.snd hyz
  rw [hy, zero_mul, zero_add, hz] at h2
  have h3 := congrArg MvPolynomial.constantCoeff h2
  simp at h3
