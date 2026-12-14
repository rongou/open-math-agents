import OMAStatements.S_mo_331136
open OMA.S_mo_331136

lemma mo331136_double (a : ZMod 2) : a + a = 0 := by
  rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]

def mo331136_rotate : V ≃ₗ[ZMod 2] V where
  toFun x := ![x 1, x 0 + x 1]
  invFun x := ![x 0 + x 1, x 0]
  left_inv x := by
    funext i
    fin_cases i
    · change x 1 + (x 0 + x 1) = x 0
      rw [← add_assoc, add_comm (x 1) (x 0), add_assoc, mo331136_double, add_zero]
    · rfl
  right_inv x := by
    funext i
    fin_cases i
    · rfl
    · change x 0 + x 1 + x 0 = x 1
      rw [add_comm (x 0) (x 1), add_assoc, mo331136_double, add_zero]
  map_add' x y := by
    funext i
    fin_cases i
    · rfl
    · change (x 0 + y 0) + (x 1 + y 1) = (x 0 + x 1) + (y 0 + y 1)
      ac_rfl
  map_smul' c x := by
    funext i
    fin_cases i
    · rfl
    · change c * x 0 + c * x 1 = c * (x 0 + x 1)
      rw [mul_add]

def mo331136_cycle : Equiv.Perm (Fin 3) :=
  (Equiv.swap 0 1).trans (Equiv.swap 0 2)

lemma mo331136_action (i : Fin 3) :
    mo331136_rotate (point i) = point (mo331136_cycle i) := by
  funext j
  fin_cases i <;> fin_cases j <;> decide

lemma mo331136_mem (f : Fin 3 → ℚ) :
    f ∈ St ↔ f 0 + f 1 + f 2 = 0 := by
  simp [St, Fin.sum_univ_three, add_assoc]

lemma mo331136_rel (d : St) : d ∈ rel := by
  let a := (2 * d.val 0 + d.val 1) / 3
  let b := (d.val 1 - d.val 0) / 3
  let c := (-d.val 0 - 2 * d.val 1) / 3
  let u : St := ⟨![a,b,c], (mo331136_mem _).2 (by
    change a + b + c = 0
    dsimp [a,b,c]
    ring)⟩
  let v : St := ⟨![b,c,a], (mo331136_mem _).2 (by
    change b + c + a = 0
    dsimp [a,b,c]
    ring)⟩
  apply Submodule.subset_span
  refine ⟨mo331136_rotate, mo331136_cycle, u, v, mo331136_action, ?_, ?_⟩
  · intro i
    fin_cases i <;> rfl
  · apply Subtype.ext
    funext i
    have hd := (mo331136_mem d.val).1 d.property
    fin_cases i
    · change d.val 0 = a - b
      dsimp [a,b]
      ring
    · change d.val 1 = b - c
      dsimp [b,c]
      ring
    · change d.val 2 = c - a
      dsimp [c,a]
      linarith

theorem OMA.solution : type_of% @OMA.S_mo_331136.main := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · change ∀ i j : Fin 3, point i = point j → i = j
    decide
  · decide
  · rintro ⟨f⟩
    obtain ⟨d, hd⟩ := Submodule.Quotient.mk_surjective rel (f.symm 1)
    have hz : Submodule.Quotient.mk d = (0 : St ⧸ rel) := by
      simpa using mo331136_rel d
    rw [hz] at hd
    have hh := congrArg f hd
    simp at hh
