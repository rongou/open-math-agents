import OMAStatements.S_mo_323413
import Mathlib
-- Credit: @pankajarm

theorem OMA.x202_key (n m a b : ℕ) (hm : 0 < m) :
    ((m * a : ℕ) : ZMod (n * m)) = ((m * b : ℕ) : ZMod (n * m)) ↔ (a : ZMod n) = (b : ZMod n) := by
  rw [ZMod.natCast_eq_natCast_iff, ZMod.natCast_eq_natCast_iff, mul_comm n m]
  exact Nat.ModEq.mul_left_cancel_iff' hm.ne'

theorem OMA.solution : type_of% @OMA.S_mo_323413.main := by
  intro n m hn hm
  have : NeZero n := ⟨hn.ne'⟩
  have : NeZero (n * m) := ⟨(Nat.mul_pos hn hm).ne'⟩
  let ι : ZMod n →+ ZMod (n * m) :=
    { toFun := fun x => ((m * x.val : ℕ) : ZMod (n * m))
      map_zero' := by simp
      map_add' := fun x y => by
        rw [← Nat.cast_add, ← mul_add]
        rw [OMA.x202_key n m _ _ hm]
        push_cast
        simp }
  have hι : ∀ k : ℕ, ι (k : ZMod n) = ((m * k : ℕ) : ZMod (n * m)) := fun k => by
    show ((m * (k : ZMod n).val : ℕ) : ZMod (n * m)) = _
    rw [OMA.x202_key n m _ _ hm]
    simp
  refine ⟨ι, hι, ?_, ZMod.ringHom_surjective _, ?_⟩
  · intro x y h
    have h' : ((m * x.val : ℕ) : ZMod (n * m)) = ((m * y.val : ℕ) : ZMod (n * m)) := h
    rw [OMA.x202_key n m _ _ hm] at h'
    simpa using h'
  · ext x
    simp only [Set.mem_range, Set.mem_setOf_eq]
    constructor
    · rintro ⟨y, rfl⟩
      show ZMod.castHom _ (ZMod m) ((m * y.val : ℕ) : ZMod (n * m)) = 0
      rw [map_natCast]
      simp
    · intro hx
      have hx' : ZMod.castHom (dvd_mul_left m n) (ZMod m) ((x.val : ℕ) : ZMod (n * m)) = 0 := by
        simpa using hx
      rw [map_natCast, ZMod.natCast_eq_zero_iff] at hx'
      obtain ⟨j, hj⟩ := hx'
      refine ⟨(j : ZMod n), ?_⟩
      rw [hι, ← hj]
      simp
