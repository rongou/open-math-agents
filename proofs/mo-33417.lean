import OMAStatements.S_mo_33417

open OMA.S_mo_33417

namespace OMA.P_mo_33417
open PowerSeries

lemma X_mem : (X : P) ∈ conv := by
  apply Subring.subset_closure
  refine ⟨1, one_pos, ?_⟩
  apply summable_of_ne_finset_zero (s := {1})
  intro n hn
  have : n ≠ 1 := by simpa using hn
  simp [coeff_X, this]

lemma xmem : ((X : P), (0 : P)) ∈ node := ⟨X_mem, conv.zero_mem, by simp⟩
lemma ymem : ((0 : P), (X : P)) ∈ node := ⟨conv.zero_mem, X_mem, by simp⟩

end OMA.P_mo_33417

open OMA.P_mo_33417 PowerSeries

theorem OMA.solution : type_of% @OMA.S_mo_33417.main := by
  let x : A := ⟨((X : P), (0 : P)), xmem⟩
  let y : A := ⟨((0 : P), (X : P)), ymem⟩
  have hX : (X : P) ≠ 0 := X_ne_zero
  refine ⟨x, y, rfl, rfl, x + y, ?_, Submodule.Quotient.mk ((0 : A), x), ?_, ?_⟩
  · intro b hb
    have h := congrArg Subtype.val hb
    have h1 : (X : P) * b.val.1 = 0 := by
      have := congrArg Prod.fst h
      simpa [x, y] using this
    have h2 : (X : P) * b.val.2 = 0 := by
      have := congrArg Prod.snd h
      simpa [x, y] using this
    apply Subtype.ext
    apply Prod.ext
    · simpa [hX] using h1
    · simpa [hX] using h2
  · intro h
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_span_singleton] at h
    obtain ⟨c, hc⟩ := h
    have h1 := congrArg (fun p : A × A => p.1.val.2) hc
    have h2 := congrArg (fun p : A × A => p.2.val.1) hc
    simp [x, y, hX] at h1 h2
    have hcc := c.prop.2.2
    rw [h1, h2] at hcc
    simp at hcc
  · rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero,
      Submodule.mem_span_singleton]
    refine ⟨x, ?_⟩
    ext <;> simp [x, y]
