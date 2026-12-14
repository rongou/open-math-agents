import OMAReductions.R_oeis_a284025_R1

/-! A transverse boundary for the Rule 782 core. Once the three cells
in column three are dark, symmetry prescribes the evolution of the three
cells in column two, independently of the state in column one. -/
-- Credit: @mrcoven94
namespace OMA.R_oeis_a284025_R1_H1_R1

open OMA.S_oeis_a284025

def H1 : Prop := ∀ t : ℕ, 26 ≤ t → cell 782 t 3 0 = false
def H2 : Prop := ∀ t : ℕ, 26 ≤ t → cell 782 t 3 1 = false
def H3 : Prop := ∀ t : ℕ, 26 ≤ t → cell 782 t 3 2 = false

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/56a54b64f89352837096b995fc2e5df79a67444d/reductions/oeis-a284025.R1.lean#L10-L18 (via LTS Wiki)
theorem reflectY (t : ℕ) (x y : ℤ) :
    cell 782 t x (-y) = cell 782 t x y := by
  induction t generalizing x y with
  | zero => simp [cell]
  | succ t ih =>
    simp only [cell, show -y + 1 = -(y - 1) by ring,
      show -y - 1 = -(y + 1) by ring, ih]
    congr 1
    ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/56a54b64f89352837096b995fc2e5df79a67444d/reductions/oeis-a284025.R1.lean#L20-L28 (via LTS Wiki)
theorem swapCoordinates (t : ℕ) (x y : ℤ) :
    cell 782 t y x = cell 782 t x y := by
  induction t generalizing x y with
  | zero => simp [cell, and_comm]
  | succ t ih =>
    simp only [cell, ih y x, ih y (x + 1), ih y (x - 1),
      ih (y + 1) x, ih (y - 1) x]
    congr 1
    ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem transient :
    (∀ t : ℕ, 22 ≤ t → t < 26 → cell 782 t 2 1 = true) ∧
    cell 782 26 2 0 = false ∧ cell 782 26 2 1 = true ∧ cell 782 26 2 2 = false := by
  let rows : Array (Array ℕ) := #[
    #[1],
    #[3, 1],
    #[7, 1, 1],
    #[13, 4, 3, 1],
    #[25, 4, 2, 1, 1],
    #[59, 21, 2, 1, 3, 1],
    #[127, 23, 19, 1, 7, 1, 1],
    #[215, 67, 57, 20, 13, 4, 3, 1],
    #[407, 73, 41, 30, 9, 4, 2, 1, 1],
    #[957, 328, 33, 27, 9, 5, 2, 1, 3, 1],
    #[2029, 328, 289, 19, 8, 5, 3, 1, 7, 1, 1],
    #[3429, 1112, 937, 278, 10, 5, 3, 4, 13, 4, 3, 1],
    #[6437, 1136, 697, 284, 270, 7, 2, 4, 25, 4, 2, 1, 1],
    #[15245, 5476, 659, 265, 900, 258, 2, 21, 59, 21, 2, 1, 3, 1],
    #[32665, 6116, 5010, 265, 1989, 258, 274, 23, 127, 23, 19, 1, 7, 1, 1],
    #[55067, 17317, 14610, 5193, 3429, 1106, 952, 322, 215, 67, 57, 20, 13, 4, 3, 1],
    #[103967, 18855, 10579, 7881, 2341, 1138, 748, 458, 150, 73, 41, 30, 9, 4, 2, 1, 1],
    #[245271, 84131, 8657, 7048, 2341, 1330, 580, 398, 188, 73, 33, 27, 9, 5, 2, 1, 3, 1],
    #[518935, 84641, 73937, 4904, 2149, 1434, 596, 294, 169, 75, 32, 19, 8, 5, 3, 1, 7, 1, 1],
    #[876821, 285348, 239731, 71464, 2629, 1422, 596, 290, 169, 90, 40, 22, 10, 5, 3, 4, 13, 4, 3, 1],
    #[1646865, 291500, 178546, 73130, 69189, 1934, 596, 298, 173, 114, 56, 28, 14, 7, 2, 4, 25, 4, 2, 1, 1],
    #[3899667, 1402813, 168434, 67818, 230471, 66190, 604, 302, 135, 98, 18, 8, 4, 2, 2, 21, 59, 21, 2, 1, 3, 1],
    #[8355843, 1568023, 1283234, 67656, 508994, 66180, 67160, 292, 130, 96, 86, 10, 4, 2, 18, 23, 127, 23, 19, 1, 7, 1, 1],
    #[14090241, 4434198, 3743402, 1329244, 877674, 279188, 232536, 66852, 130, 36, 212, 78, 4, 18, 56, 66, 215, 67, 57, 20, 13, 4, 3, 1],
    #[26607617, 4827412, 2710206, 2017916, 603198, 281244, 170312, 66852, 66754, 44, 400, 110, 84, 18, 44, 74, 406, 73, 41, 30, 9, 4, 2, 1, 1],
    #[62783491, 21540117, 2216598, 1805176, 605342, 346760, 176456, 70964, 233162, 66860, 914, 314, 212, 82, 36, 334, 956, 329, 33, 27, 9, 5, 2, 1, 3, 1],
    #[132841475, 21671223, 18928514, 1255888, 535690, 346754, 238920, 70972, 511950, 67364, 66514, 314, 132, 90, 292, 326, 2025, 331, 288, 19, 8, 5, 3, 1, 7, 1, 1]]
  let v (t x y : ℕ) : Bool := ((rows[t]?.getD #[])[x]?.getD 0).testBit y
  have rule : ∀ t : Fin 26, ∀ x y : Fin 29,
      t.val + x.val < 28 → t.val + y.val < 28 →
      v (t.val+1) x y =
        (782 : ℕ).testBit ((v t x y).toNat + 2 * ((v t (x.val+1) y).toNat +
          (v t (if x.val=0 then 1 else x.val-1) y).toNat + (v t x (y.val+1)).toNat +
          (v t x (if y.val=0 then 1 else y.val-1)).toNat)) := by decide
  have negX (t : ℕ) (x y : ℤ) : cell 782 t (-x) y = cell 782 t x y := by
    rw [swapCoordinates t y (-x), reflectY, swapCoordinates t x y]
  have cert (t : ℕ) (ht : t ≤ 26) (x y : ℕ) (hx : t+x ≤ 28) (hy : t+y ≤ 28) :
      cell 782 t x y = v t x y := by
    induction t generalizing x y with
    | zero =>
      change decide ((x : ℤ) = 0 ∧ (y : ℤ) = 0) = v 0 x y
      have base : ∀ i j : Fin 29, decide (i.val=0 ∧ j.val=0) = v 0 i j := by decide
      simpa using base ⟨x, by omega⟩ ⟨y, by omega⟩
    | succ t ih =>
      have left : cell 782 t ((x:ℤ)-1) y = v t (if x=0 then 1 else x-1) y := by
        cases x with
        | zero => simpa using (negX t 1 y).trans (ih (by omega) 1 y (by omega) (by omega))
        | succ a => simpa using ih (by omega) a y (by omega) (by omega)
      have down : cell 782 t x ((y:ℤ)-1) = v t x (if y=0 then 1 else y-1) := by
        cases y with
        | zero => simpa using (reflectY t x 1).trans (ih (by omega) x 1 (by omega) (by omega))
        | succ b => simpa using ih (by omega) x b (by omega) (by omega)
      simp only [cell]
      rw [left, down, ih (by omega) x y (by omega) (by omega)]
      have east := ih (by omega) (x+1) y (by omega) (by omega)
      have north := ih (by omega) x (y+1) (by omega) (by omega)
      push_cast at east north
      rw [east, north]
      exact (rule ⟨t, by omega⟩ ⟨x, by omega⟩ ⟨y, by omega⟩ (show t + x < 28 by omega) (show t + y < 28 by omega)).symm
  constructor
  · intro t hlo hhi
    apply (cert t (by omega) 2 1 (by omega) (by omega)).trans
    interval_cases t <;> decide
  · exact ⟨(cert 26 (by decide) 2 0 (by decide) (by decide)).trans (by decide),
           (cert 26 (by decide) 2 1 (by decide) (by decide)).trans (by decide),
           (cert 26 (by decide) 2 2 (by decide) (by decide)).trans (by decide)⟩

theorem main : H1 → H2 → H3 → OMA.R_oeis_a284025_R1.H1 := by
  intro ha hb hc t ht
  obtain ⟨early, start⟩ := transient
  by_cases bound : t < 26
  · exact early t ht bound
  have ht26 : 26 ≤ t := by omega
  suffices state : cell 782 t 2 0 = false ∧ cell 782 t 2 1 = true ∧ cell 782 t 2 2 = false from state.2.1
  clear early bound ht
  induction t, ht26 using Nat.le_induction with
  | base => exact start
  | succ t ht ih =>
    obtain ⟨a,b,c⟩ := ih
    have sym1 := reflectY t 2 1
    have sym2 := swapCoordinates t 2 1
    have sym3 := swapCoordinates t 3 2
    let update (center east west north south : Bool) :=
      (782 : ℕ).testBit (center.toNat + 2*(east.toNat+west.toNat+north.toNat+south.toNat))
    change update (cell 782 t 2 0) (cell 782 t 3 0) (cell 782 t 1 0)
        (cell 782 t 2 1) (cell 782 t 2 (-1)) = false ∧
      update (cell 782 t 2 1) (cell 782 t 3 1) (cell 782 t 1 1)
        (cell 782 t 2 2) (cell 782 t 2 0) = true ∧
      update (cell 782 t 2 2) (cell 782 t 3 2) (cell 782 t 1 2)
        (cell 782 t 2 3) (cell 782 t 2 1) = false
    rw [sym1, sym2, sym3, a, b, c, ha t ht, hb t ht, hc t ht]
    cases cell 782 t 1 0 <;> cases cell 782 t 1 1 <;> decide

end OMA.R_oeis_a284025_R1_H1_R1
