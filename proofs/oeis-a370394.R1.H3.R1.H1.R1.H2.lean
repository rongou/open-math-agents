import OMAReductions.R_oeis_a370394_R1_H3_R1_H1_R1

namespace A370394Descent

open OMA.S_oeis_a370394

private structure Affine where
  slope : ℕ
  offset : ℕ

private def Affine.value (p : Affine) (q : ℕ) : ℕ := p.slope * q + p.offset

private def Affine.residue (p : Affine) (r : ℕ) : Affine := ⟨3 * p.slope, p.value r⟩

private def Affine.grow (p : Affine) : Affine := ⟨5 * p.slope, 5 * p.offset + 1⟩

private def Affine.divide (p : Affine) : Affine := ⟨p.slope / 3, p.offset / 3⟩

private def Affine.divideResidue (p : Affine) (r : ℕ) : Affine := ⟨p.slope, p.value r / 3⟩

private def smaller (limit : ℕ) (start current : Affine) : Bool :=
  decide (limit = 0 ∨
    current.offset < start.offset ∧ current.value (limit - 1) < start.value (limit - 1))

private theorem smaller_sound {limit q : ℕ} {start current : Affine}
    (h : smaller limit start current = true) (hq : q < limit) :
    current.value q < start.value q := by
  change decide (limit = 0 ∨ current.offset < start.offset ∧
    current.value (limit - 1) < start.value (limit - 1)) = true at h
  rcases of_decide_eq_true h with hzero | ⟨hbase, hlast⟩
  · omega
  rcases start with ⟨a, b⟩
  rcases current with ⟨c, d⟩
  change d < b at hbase
  change c * (limit - 1) + d < a * (limit - 1) + b at hlast
  change c * q + d < a * q + b
  by_cases hsc : c ≤ a
  · have hmul := Nat.mul_le_mul_right q hsc
    omega
  · obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (show a ≤ c by omega)
    rw [he, Nat.add_mul] at hlast ⊢
    have hmul := Nat.mul_le_mul_left e (show q ≤ limit - 1 by omega)
    omega

/-- Verify descent on a complete progression, refining only the divisions
that depend on the progression parameter modulo three. -/
private def certify : ℕ → ℕ → Affine → Affine → Bool
  | 0, limit, start, current => smaller limit start current
  | fuel + 1, limit, start, current =>
    if smaller limit start current then true
    else if current.offset % 2 = 1 then certify fuel limit start current.grow
    else if current.slope % 3 = 0 then certify fuel limit start current.divide
    else (List.range 3).all fun r =>
      certify fuel ((limit + 2 - r) / 3) (start.residue r) (current.divideResidue r)

private theorem parity (p : Affine) (q : ℕ) (he : p.slope % 2 = 0) :
    p.value q % 2 = p.offset % 2 := by
  rw [Affine.value, Nat.add_mod, Nat.mul_mod, he]
  simp

private theorem grow_value (p : Affine) (q : ℕ) (he : p.slope % 2 = 0)
    (ho : p.offset % 2 = 1) : f (p.value q) = p.grow.value q := by
  rw [f, parity p q he, if_pos ho]
  simp only [Affine.grow, Affine.value]
  ring

private theorem divide_value (p : Affine) (q : ℕ) (he : p.slope % 2 = 0)
    (ho : p.offset % 2 ≠ 1) (hd : p.slope % 3 = 0) :
    f (p.value q) = p.divide.value q := by
  have hm : p.slope * q = 3 * (p.slope / 3 * q) := by
    rw [← Nat.mul_assoc, show 3 * (p.slope / 3) = p.slope by omega]
  rw [f, parity p q he, if_neg ho, Affine.value, hm]
  exact Nat.mul_add_div (by decide) _ _

private theorem residue_value (p : Affine) (q : ℕ) :
    (p.residue (q % 3)).value (q / 3) = p.value q := by
  dsimp only [Affine.residue, Affine.value]
  calc
    _ = p.slope * (q % 3 + 3 * (q / 3)) + p.offset := by ring
    _ = _ := by rw [Nat.mod_add_div]

private theorem divideResidue_value (p : Affine) (q : ℕ) (he : p.slope % 2 = 0)
    (ho : p.offset % 2 ≠ 1) :
    f (p.value q) = (p.divideResidue (q % 3)).value (q / 3) := by
  have hr : (p.residue (q % 3)).value (q / 3) =
      3 * (p.slope * (q / 3)) + p.value (q % 3) := by
    simp [Affine.residue, Affine.value, Nat.mul_assoc]
  rw [f, parity p q he, if_neg ho, ← residue_value p q, hr]
  exact Nat.mul_add_div (by decide) _ _

private theorem liftStep {fuel x z : ℕ}
    (h : ∃ k ≤ fuel, f^[k] (f x) < z) : ∃ k ≤ fuel + 1, f^[k] x < z := by
  obtain ⟨k, hk, hlt⟩ := h
  exact ⟨k + 1, Nat.succ_le_succ hk, by simpa only [Function.iterate_succ_apply] using hlt⟩

private theorem certify_sound (fuel limit : ℕ) (start current : Affine)
    (h : certify fuel limit start current = true) (he : current.slope % 2 = 0)
    (q : ℕ) (hq : q < limit) :
    ∃ k ≤ fuel, f^[k] (current.value q) < start.value q := by
  induction fuel generalizing limit start current q with
  | zero =>
    exact ⟨0, le_rfl, smaller_sound h hq⟩
  | succ fuel ih =>
    by_cases hs : smaller limit start current = true
    · exact ⟨0, Nat.zero_le _, smaller_sound hs hq⟩
    rw [certify, if_neg hs] at h
    apply liftStep
    by_cases ho : current.offset % 2 = 1
    · rw [if_pos ho] at h
      rw [grow_value current q he ho]
      apply ih limit start current.grow h _ q hq
      change (5 * current.slope) % 2 = 0
      omega
    rw [if_neg ho] at h
    by_cases hd : current.slope % 3 = 0
    · rw [if_pos hd] at h
      rw [divide_value current q he ho hd]
      apply ih limit start current.divide h _ q hq
      change current.slope / 3 % 2 = 0
      omega
    rw [if_neg hd, List.all_eq_true] at h
    have hr : q % 3 ∈ List.range 3 := List.mem_range.mpr (Nat.mod_lt _ (by decide))
    have hq' : q / 3 < (limit + 2 - q % 3) / 3 := by omega
    rw [divideResidue_value current q he ho, ← residue_value start q]
    exact ih _ _ _ (h _ hr) he _ hq'

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem check531 :
    certify 82 1048576 ⟨4374, 531⟩ ⟨4374, 531⟩ = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem check1503 :
    certify 79 1048576 ⟨4374, 1503⟩ ⟨4374, 1503⟩ = true := by decide +kernel

theorem finiteDescent (q : ℕ) (hq : q < 1048576) :
    (∃ k ≤ 82, f^[k] (4374 * q + 531) < 4374 * q + 531) ∧
    (∃ k ≤ 79, f^[k] (4374 * q + 1503) < 4374 * q + 1503) :=
  ⟨certify_sound _ _ _ _ check531 (by decide) q hq,
   certify_sound _ _ _ _ check1503 (by decide) q hq⟩

end A370394Descent

theorem OMA.solution : OMA.R_oeis_a370394_R1_H3_R1_H1_R1.H2 := A370394Descent.finiteDescent
