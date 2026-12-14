import OMAStatements.S_mo_320080

open OMA.S_mo_320080

-- Witness: the fourth tensor power of the first unit vector e, with c = 3; every condition is
-- discharged by simp on the indicator e, then split_ifs, ring or positivity.
theorem OMA.solution : type_of% @OMA.S_mo_320080.main := by
  rintro (_|_|m) h; omega; omega
  let e : Fin (m+2) → ℝ := fun i => if i = 0 then 1 else 0
  refine ⟨fun i j k l => e i * e j * e k * e l, 3, fun _ _ _ _ => by split_ands <;> ring, fun h => by simpa [e] using congr($h 0 0 0 0), fun i j k l => by simp [e]; split_ifs <;> norm_num, fun x => by simp [quartic, e]; ring_nf; positivity, Pi.single 1 1, by simp, by simp [quartic, e]⟩
