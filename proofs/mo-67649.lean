import OMAStatements.S_mo_67649

open OMA.S_mo_67649

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_67649.main) := by
  intro h
  let Q : Submodule ℚ ℝ := Submodule.span ℚ ({1} : Set ℝ)
  obtain ⟨V, hc⟩ := Q.exists_isCompl
  have hQ : (Q : Set ℝ) = Set.range (Rat.cast : ℚ → ℝ) := by
    ext x
    change (x ∈ Q) ↔ _
    exact Submodule.mem_span_singleton.trans (by simp only [Rat.smul_one_eq_cast, Set.mem_range])
  have hdis := Submodule.disjoint_def.mp hc.disjoint
  have hV : IsVitali (V : Set ℝ) := by
    use Q.toAddSubgroup
    refine ⟨?_, ?_, fun x => ?_⟩
    · change (Q : Set ℝ).Countable
      rw [hQ]
      exact Set.countable_range _
    · change Dense (Q : Set ℝ)
      rw [hQ]
      exact Rat.denseRange_cast
    · have hx : x ∈ Q ⊔ V := by rw [hc.sup_eq_top]; exact Submodule.mem_top
      obtain ⟨g, hg, v, hv, heq⟩ := Submodule.mem_sup.mp hx
      have hd : x - v ∈ Q := by rwa [show x - v = g by linarith]
      refine ⟨v, ⟨hv, hd⟩, fun w hw => ?_⟩
      have hmem : w - v ∈ Q :=
        (show x - v - (x - w) = w - v by ring) ▸ Q.sub_mem hd hw.2
      have hz := hdis (w - v) hmem (V.sub_mem hw.1 hv)
      linarith
  obtain ⟨Γ, _, _, uniq⟩ := h (V : Set ℝ) 1 hV
  let U : Set ℝ := (V : Set ℝ) ∪ (fun x : ℝ => x + 1) '' (V : Set ℝ)
  have hspecial (x : ℝ) : ∃! v : ℝ, v ∈ U ∧ x - v ∈ Γ := uniq x
  have r_not_mem : (1 : ℝ) ∉ V :=
    fun hr => one_ne_zero (hdis 1 (Submodule.subset_span (by simp)) hr)
  have r_in_U : (1 : ℝ) ∈ U := Or.inr ⟨0, V.zero_mem, by simp⟩
  have forbidden : ¬ ∃ v ∈ V, (1 : ℝ) - v ∈ Γ := by
    rintro ⟨v, hv, hvΓ⟩
    obtain ⟨u, hu, hu'⟩ := hspecial 1
    have e1 := hu' 1 ⟨r_in_U, by simp⟩
    have e2 := hu' v ⟨Or.inl hv, hvΓ⟩
    exact r_not_mem (by rwa [e1, ← e2])
  apply forbidden
  obtain ⟨u, hu, _⟩ := hspecial (1/2)
  have hd := Γ.add_mem hu.2 hu.2
  rcases hu.1 with hv | ⟨v, hv, heq⟩
  · refine ⟨u + u, V.add_mem hv hv, ?_⟩
    rwa [show (1/2 : ℝ) - u + (1/2 - u) = 1 - (u+u) by ring] at hd
  · refine ⟨-(v + v), V.neg_mem (V.add_mem hv hv), ?_⟩
    have hh := Γ.neg_mem hd
    rwa [show -((1/2 : ℝ) - u + (1/2 - u)) = 1 - (-(v+v)) by linarith] at hh

