import OMAStatements.S_mo_332441

-- Credit: @Alexa-Lin
-- MathOverflow 332441, the trivial quotient question.
namespace ToroidalShifts

open OMA.S_mo_332441

abbrev Axis := Fin 5
abbrev Point := Axis → ZMod 2

-- The complement of the moving layer is the set of control coordinates.
def gate (i : Axis) (C : Finset Axis) (y : Point) := shift Cᶜ i y

lemma gate_apply {i : Axis} {C : Finset Axis} (hi : i ∉ C) (x y : Point) :
    gate i C y x = if ∀ j ∈ C, x j = y j then Function.update x i (x i + 1) else x := by
  have iff' : OnLayer Cᶜ i y x ↔ ∀ j ∈ C, x j = y j := by
    constructor
    · intro h j hj
      exact h j (by simpa using hj) (by rintro rfl; exact hi hj)
    · intro h j hj _
      exact h j (by simpa using hj)
  simp [gate, shift, iff']

lemma member {i : Axis} {C : Finset Axis} (y : Point) (hi : i ∉ C) {k : ℕ}
    (hk : Cᶜ.card = k) : gate i C y ∈ G 2 5 k :=
  Subgroup.subset_closure ⟨Cᶜ, i, Finset.mem_compl.mpr hi, y, hk, rfl⟩

lemma bit (z : ZMod 2) : z = 0 ∨ z = 1 :=
  (by decide : ∀ t : Fin 2, t = 0 ∨ t = 1) z

-- Use h as temporary storage. The first gate flips h on controls a,b.
-- The second flips i on controls h,c. Alternating them restores h.
set_option maxHeartbeats 3000000 in
lemma simulate (i h a b c : Axis) (y : Point)
    (ih : i ≠ h) (ia : i ≠ a) (ib : i ≠ b) (ic : i ≠ c)
    (ha : h ≠ a) (hb : h ≠ b) (hc : h ≠ c) :
    let A := gate h {a,b} y
    let B := gate i {h,c} (Function.update y h 1)
    gate i {a,b,c} y = B * A * B * A := by
  dsimp only
  have hA : h ∉ ({a,b} : Finset Axis) := by simp [ha,hb]
  have hB : i ∉ ({h,c} : Finset Axis) := by simp [ih,ic]
  have hT : i ∉ ({a,b,c} : Finset Axis) := by simp [ia,ib,ic]
  have two : (1 + 1 : ZMod 2) = 0 := by decide
  ext x j
  simp only [Equiv.Perm.mul_apply, gate_apply hT, gate_apply hA, gate_apply hB,
    Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
  by_cases xa : x a = y a <;> by_cases xb : x b = y b <;> by_cases xc : x c = y c <;>
    rcases bit (x h) with xh | xh <;> by_cases ji : j = i <;> by_cases jh : j = h <;>
    simp [xa, xb, xc, xh, ji, jh, ih, ia, ib, ic, ha, hb, hc,
      Ne.symm ih, Ne.symm ia, Ne.symm ib, Ne.symm ic, Ne.symm ha, Ne.symm hb, Ne.symm hc,
      add_assoc, two] at *

lemma layouts : ∀ (S : Finset Axis) (i : Axis), i ∈ S → S.card = 2 →
    ∃ h a b c : Axis, i ≠ h ∧ i ≠ a ∧ i ≠ b ∧ i ≠ c ∧ h ≠ a ∧ h ≠ b ∧ h ≠ c ∧
      a ≠ b ∧ Sᶜ = {a,b,c} := by decide

lemma splits : ∀ (S : Finset Axis) (i : Axis), i ∈ S → S.card = 3 →
    ∃ a b c : Axis, i ≠ a ∧ i ≠ b ∧ i ≠ c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      Sᶜ = {a,b} := by decide

lemma splitGate (i a b c : Axis) (y : Point) (ia : i ≠ a) (ib : i ≠ b)
    (ic : i ≠ c) (ac : a ≠ c) (bc : b ≠ c) :
    gate i {a,b} y = gate i {a,b,c} (Function.update y c 0) *
      gate i {a,b,c} (Function.update y c 1) := by
  have hA : i ∉ ({a,b} : Finset Axis) := by simp [ia,ib]
  have hB : i ∉ ({a,b,c} : Finset Axis) := by simp [ia,ib,ic]
  ext x j
  simp only [Equiv.Perm.mul_apply, gate_apply hA, gate_apply hB,
    Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
  by_cases xa : x a = y a <;> by_cases xb : x b = y b <;>
    rcases bit (x c) with xc | xc <;>
    simp [Function.update_apply, xa, xb, xc, ac, bc,
      Ne.symm ia, Ne.symm ib, Ne.symm ic]

end ToroidalShifts

open ToroidalShifts OMA.S_mo_332441 in
theorem OMA.solution : type_of% @OMA.S_mo_332441.main := by
  refine ⟨2, 5, 2, by decide, by decide, by decide, le_antisymm ?_ ?_⟩
  · apply (Subgroup.closure_le _).mpr
    rintro _ ⟨S, i, hi, y, hs, rfl⟩
    obtain ⟨h,a,b,c,ih,ia,ib,ic,ha,hb,hc,ab,hS⟩ := layouts S i hi hs
    have hA : gate h {a,b} y ∈ G 2 5 3 :=
      member y (by simp [ha,hb]) (by simp [Finset.card_compl, ab])
    have hB : gate i {h,c} (Function.update y h 1) ∈ G 2 5 3 :=
      member _ (by simp [ih,ic]) (by simp [Finset.card_compl, hc])
    change shift S i y ∈ G 2 5 3
    rw [← compl_compl S, hS]
    change gate i {a,b,c} y ∈ G 2 5 3
    rw [simulate i h a b c y ih ia ib ic ha hb hc]
    exact (G 2 5 3).mul_mem ((G 2 5 3).mul_mem ((G 2 5 3).mul_mem hB hA) hB) hA
  · apply (Subgroup.closure_le _).mpr
    rintro _ ⟨S, i, hi, y, hs, rfl⟩
    obtain ⟨a,b,c,ia,ib,ic,ab,ac,bc,hS⟩ := splits S i hi hs
    have hm (t : ZMod 2) : gate i {a,b,c} (Function.update y c t) ∈ G 2 5 2 :=
      member _ (by simp [ia,ib,ic]) (by simp [Finset.card_compl,ab,ac,bc])
    rw [← compl_compl S, hS]
    change gate i {a,b} y ∈ G 2 5 2
    rw [splitGate i a b c y ia ib ic ac bc]
    exact (G 2 5 2).mul_mem (hm 0) (hm 1)
