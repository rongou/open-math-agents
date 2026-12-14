import OMAStatements.S_mo_235581
import Mathlib.Tactic.Ring

open OMA.S_mo_235581

theorem OMA.solution : type_of% @OMA.S_mo_235581.main := by
  constructor
  · intro u v hu hv huv
    simp only [wedge, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    constructor
    · ring
    · have h :
          (u 0 * v 1 - u 1 * v 0) ^ 2 + (u 0 * v 2 - u 2 * v 0) ^ 2 +
          (u 0 * v 3 - u 3 * v 0) ^ 2 + (u 1 * v 2 - u 2 * v 1) ^ 2 +
          (u 1 * v 3 - u 3 * v 1) ^ 2 + (u 2 * v 3 - u 3 * v 2) ^ 2 =
          (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2) *
            (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) -
          (u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3) ^ 2 := by ring
      rw [h, hu, hv, huv]
      ring
  · refine ⟨{
      toFun := fun p =>
        (Subtype.mk (p.1 0 + p.1 5, p.1 1 - p.1 4, p.1 2 + p.1 3) (by
          have h1 := p.2.1
          have h2 := p.2.2
          have hid : (p.1 0 + p.1 5) ^ 2 + (p.1 1 - p.1 4) ^ 2 + (p.1 2 + p.1 3) ^ 2 =
            (p.1 0 ^ 2 + p.1 1 ^ 2 + p.1 2 ^ 2 + p.1 3 ^ 2 + p.1 4 ^ 2 + p.1 5 ^ 2) +
            2 * (p.1 0 * p.1 5 - p.1 1 * p.1 4 + p.1 2 * p.1 3) := by ring
          rw [hid, h2, h1]; ring),
         Subtype.mk (p.1 0 - p.1 5, p.1 1 + p.1 4, p.1 2 - p.1 3) (by
          have h1 := p.2.1
          have h2 := p.2.2
          have hid : (p.1 0 - p.1 5) ^ 2 + (p.1 1 + p.1 4) ^ 2 + (p.1 2 - p.1 3) ^ 2 =
            (p.1 0 ^ 2 + p.1 1 ^ 2 + p.1 2 ^ 2 + p.1 3 ^ 2 + p.1 4 ^ 2 + p.1 5 ^ 2) -
            2 * (p.1 0 * p.1 5 - p.1 1 * p.1 4 + p.1 2 * p.1 3) := by ring
          rw [hid, h2, h1]; ring))
      invFun := fun ⟨a, b⟩ =>
        Subtype.mk ![(a.1.1 + b.1.1) / 2, (a.1.2.1 + b.1.2.1) / 2, (a.1.2.2 + b.1.2.2) / 2,
           (a.1.2.2 - b.1.2.2) / 2, (b.1.2.1 - a.1.2.1) / 2, (a.1.1 - b.1.1) / 2] (by
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          have ha := a.2
          have hb := b.2
          constructor
          · have hid : (a.1.1 + b.1.1) / 2 * ((a.1.1 - b.1.1) / 2) -
              (a.1.2.1 + b.1.2.1) / 2 * ((b.1.2.1 - a.1.2.1) / 2) +
              (a.1.2.2 + b.1.2.2) / 2 * ((a.1.2.2 - b.1.2.2) / 2) =
              ((a.1.1 ^ 2 + a.1.2.1 ^ 2 + a.1.2.2 ^ 2) -
               (b.1.1 ^ 2 + b.1.2.1 ^ 2 + b.1.2.2 ^ 2)) / 4 := by ring
            rw [hid, ha, hb]; ring
          · have hid : ((a.1.1 + b.1.1) / 2) ^ 2 + ((a.1.2.1 + b.1.2.1) / 2) ^ 2 +
              ((a.1.2.2 + b.1.2.2) / 2) ^ 2 + ((a.1.2.2 - b.1.2.2) / 2) ^ 2 +
              ((b.1.2.1 - a.1.2.1) / 2) ^ 2 + ((a.1.1 - b.1.1) / 2) ^ 2 =
              ((a.1.1 ^ 2 + a.1.2.1 ^ 2 + a.1.2.2 ^ 2) +
               (b.1.1 ^ 2 + b.1.2.1 ^ 2 + b.1.2.2 ^ 2)) / 2 := by ring
            rw [hid, ha, hb]; ring)
      left_inv := fun p => by
        apply Subtype.ext
        funext i
        match i with
        | 0 | 1 | 2 | 3 | 4 | 5 => simp
      right_inv := fun ⟨a, b⟩ => by
        apply Prod.ext <;> apply Subtype.ext <;> apply Prod.ext
        · simp; ring
        · apply Prod.ext <;> simp <;> ring
        · simp; ring
        · apply Prod.ext <;> simp <;> ring
    }⟩
