import OMAStatements.S_mo_282134
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_282134.main := by
  intro C _ ι A B degree h
  refine ⟨⟨1, rfl, ?_⟩, ?_⟩
  · intro i l hl
    obtain ⟨f, hf⟩ := h i l hl
    have e : (degree f).factorization l = 0 := Nat.factorization_eq_zero_of_not_dvd hf
    have e3 : l ^ (degree f).factorization l = 1 := by
      rw [e, pow_zero]
    refine ⟨f, ?_, e3.dvd⟩
    rw [e, Nat.factorization_eq_zero_of_not_dvd hl.not_dvd_one]
  · intro B' hmul m hm q hq
    refine ⟨m, rfl, ?_⟩
    intro i l hl
    obtain ⟨f, hf⟩ := h i l hl
    have hf0 : degree f ≠ 0 := by
      intro h0
      apply hf
      rw [h0]
      exact dvd_zero l
    have e : (degree f).factorization l = 0 := Nat.factorization_eq_zero_of_not_dvd hf
    have hm0 : m ≠ 0 := hm.ne'
    have e2 : (degree (CategoryTheory.CategoryStruct.comp f (q i))).factorization l =
        m.factorization l := by
      rw [hmul, hq, Nat.factorization_mul hf0 hm0, Finsupp.add_apply, e, zero_add]
    refine ⟨CategoryTheory.CategoryStruct.comp f (q i), e2, ?_⟩
    rw [e2]
    exact (Nat.Prime.pow_dvd_iff_le_factorization hl hm0).mpr le_rfl
