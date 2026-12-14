import OMAStatements.S_mo_214990
import Mathlib.Data.List.TakeDrop

open OMA.S_mo_214990

namespace OMA.P_mo_214990

theorem impossible (A : GradedDGA) : False := by
  have h := A.deg_d A.zero
  rw [A.d_zero] at h
  omega

theorem mem_deconcat {α : Type} (w u v : List α) :
    (u, v) ∈ deconcat w ↔ u ++ v = w := by
  unfold deconcat
  constructor
  · intro h
    obtain ⟨i, hi, he⟩ := List.mem_map.mp h
    cases he
    exact List.take_append_drop i w
  · intro h
    subst w
    apply List.mem_map.mpr
    refine ⟨u.length, ?_, ?_⟩
    · simp only [List.mem_range, List.length_append]
      omega
    · simp

theorem mem_pos {α : Type} (w u v : List α) :
    (u, v) ∈ deconcatPos w ↔ u ≠ [] ∧ v ≠ [] ∧ u ++ v = w := by
  unfold deconcatPos
  constructor
  · intro h
    obtain ⟨i, hi, he⟩ := List.mem_map.mp h
    have hi' := List.mem_range.mp hi
    cases he
    refine ⟨?_, ?_, List.take_append_drop (i+1) w⟩
    · intro hnil
      have h := List.take_eq_nil_iff.mp hnil
      rcases h with h | h
      · omega
      · subst w
        simp at hi'
    · intro hnil
      have := List.drop_eq_nil_iff.mp hnil
      omega
  · rintro ⟨hu, hv, rfl⟩
    have hu' : u.length > 0 := by cases u <;> simp_all
    have hv' : v.length > 0 := by cases v <;> simp_all
    apply List.mem_map.mpr
    refine ⟨u.length - 1, ?_, ?_⟩
    · simp only [List.mem_range, List.length_append]
      omega
    · have he : u.length - 1 + 1 = u.length := by omega
      rw [he]
      simp

theorem coassoc {α : Type} (w u v z : List α) :
    (u, (v, z)) ∈ (deconcat w).flatMap (fun p =>
      (deconcat p.1).map (fun q => (q.1, (q.2, p.2)))) ↔
    (u, (v, z)) ∈ (deconcat w).flatMap (fun p =>
      (deconcat p.2).map (fun q => (p.1, (q.1, q.2)))) := by
  constructor
  · intro h
    obtain ⟨⟨a,b⟩, hp, hq⟩ := List.mem_flatMap.mp h
    obtain ⟨⟨c,d⟩, hcd, he⟩ := List.mem_map.mp hq
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    have ha := (mem_deconcat _ _ _).mp hcd
    have hw := (mem_deconcat _ _ _).mp hp
    apply List.mem_flatMap.mpr
    refine ⟨(c,d ++ b), (mem_deconcat _ _ _).mpr ?_, ?_⟩
    · rw [← List.append_assoc, ha, hw]
    · exact List.mem_map.mpr ⟨(d,b), (mem_deconcat _ _ _).mpr rfl, rfl⟩
  · intro h
    obtain ⟨⟨a,b⟩, hp, hq⟩ := List.mem_flatMap.mp h
    obtain ⟨⟨c,d⟩, hcd, he⟩ := List.mem_map.mp hq
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    have hb := (mem_deconcat _ _ _).mp hcd
    have hw := (mem_deconcat _ _ _).mp hp
    apply List.mem_flatMap.mpr
    refine ⟨(a ++ c,d), (mem_deconcat _ _ _).mpr ?_, ?_⟩
    · rw [List.append_assoc, hb, hw]
    · exact List.mem_map.mpr ⟨(a,c), (mem_deconcat _ _ _).mpr rfl, rfl⟩

end OMA.P_mo_214990

open OMA.P_mo_214990

theorem OMA.solution : type_of% @OMA.S_mo_214990.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A
    exact (impossible A).elim
  · intro A
    exact (impossible A).elim
  · intro α w
    refine ⟨?_, ?_, mem_deconcat w, mem_pos w, coassoc w⟩
    · simp [deconcat, counit, List.head?_range]
    · simp [deconcat, counit, List.getLast?_range]
  · intro A
    exact (impossible A).elim
