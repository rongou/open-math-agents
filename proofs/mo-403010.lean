import OMAStatements.S_mo_403010
import Mathlib

open OMA.S_mo_403010 in
theorem OMA.solution : type_of% @OMA.S_mo_403010.main := by
  intro U₀
  let U : Machine := fun p y =>
    match p with
    | [] =>
      if y = [false] then some [true, false]
      else if y = [true, false] then some [false]
      else none
    | [false] => if y = [] then some [true, false] else none
    | [true, false] => if y = [] then some [false] else none
    | true :: true :: rest => U₀ rest y
    | _ => none
  refine ⟨U, ?_, [false], [true, false], ?_⟩
  · refine ⟨2, fun p => ⟨true :: true :: p, by simp, fun y => rfl⟩⟩
  · have hKnm : condK U [true, false] [false] = 0 := by
      apply le_antisymm _ (Nat.zero_le _)
      exact Nat.sInf_le ⟨[], rfl, rfl⟩
    have hKmn : condK U [false] [true, false] = 0 := by
      apply le_antisymm _ (Nat.zero_le _)
      exact Nat.sInf_le ⟨[], rfl, rfl⟩
    have hKn : plainK U [true, false] = 1 := by
      unfold plainK condK
      apply le_antisymm
      · exact Nat.sInf_le ⟨[false], rfl, rfl⟩
      · refine le_csInf ⟨1, [false], rfl, rfl⟩ ?_
        rintro n ⟨p, rfl, hp⟩
        cases p with
        | nil => simp [U] at hp
        | cons _ _ => simp
    have hKm : plainK U [false] = 2 := by
      unfold plainK condK
      apply le_antisymm
      · exact Nat.sInf_le ⟨[true, false], rfl, rfl⟩
      · refine le_csInf ⟨2, [true, false], rfl, rfl⟩ ?_
        rintro n ⟨p, rfl, hp⟩
        cases p with
        | nil => simp [U] at hp
        | cons b rest =>
          cases rest with
          | nil =>
            cases b <;> simp [U] at hp
          | cons _ _ => simp
    rw [hKm, hKn, hKnm, hKmn]
    norm_num
