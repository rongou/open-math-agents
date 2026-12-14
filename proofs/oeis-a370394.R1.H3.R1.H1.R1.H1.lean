import OMAReductions.R_oeis_a370394_R1_H3_R1_H1_R1

namespace A370394Short

open Function

private def step (x : ℕ) : ℕ := if x % 3 = 2 then 5 * (x / 3) + 3 else x / 3

private def multiplier (x : ℕ) : ℕ := if x % 3 = 2 then 5 else 1

private def rises (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => rises x j + if (step^[j] x) % 3 = 2 then 1 else 0

private theorem stepBounds (x : ℕ) :
    3 * step x ≤ multiplier x * x ∧ multiplier x * x ≤ 3 * step x + 1 := by
  by_cases hx : x % 3 = 2
  · simp only [step, multiplier, if_pos hx]
    omega
  · simp only [step, multiplier, if_neg hx, one_mul]
    omega

private theorem mult_pos (x : ℕ) : 0 < multiplier x := by
  unfold multiplier
  split <;> decide

private theorem risePower (x j : ℕ) :
    (5 : ℕ) ^ rises x (j + 1) = 5 ^ rises x j * multiplier (step^[j] x) := by
  rw [rises, pow_add]
  unfold multiplier
  split <;> simp_all

private theorem upper (x j : ℕ) : 3 ^ j * (step^[j] x) ≤ 5 ^ rises x j * x := by
  induction j with
  | zero => simp [rises]
  | succ j ih =>
    let y := step^[j] x
    rw [iterate_succ_apply', pow_succ 3, risePower]
    calc
      3 ^ j * 3 * step y = 3 ^ j * (3 * step y) := by ring
      _ ≤ 3 ^ j * (multiplier y * y) := Nat.mul_le_mul_left _ (stepBounds y).1
      _ = multiplier y * (3 ^ j * y) := by ring
      _ ≤ multiplier y * (5 ^ rises x j * x) := Nat.mul_le_mul_left _ ih
      _ = _ := by ring

/-- At the least point of an orbit, each rounding error costs at most
one further copy of the product of the multipliers. -/
private theorem lower (K x j : ℕ) (hx : 0 < x) (hK : K ≤ x)
    (hmin : ∀ i, x ≤ step^[i] x) :
    (K - j) * (5 ^ rises x j) * x ≤ K * 3 ^ j * (step^[j] x) := by
  induction j with
  | zero => simp [rises]
  | succ j ih =>
    rw [iterate_succ_apply', pow_succ 3, risePower]
    by_cases hj : j < K
    · let y := step^[j] x
      let M := 5 ^ rises x j
      let m := multiplier y
      have hM : 3 ^ j ≤ M := Nat.le_of_mul_le_mul_right
        ((Nat.mul_le_mul_left (3 ^ j) (hmin j)).trans (upper x j)) hx
      have hm : 1 ≤ m := mult_pos y
      have hend : K * 3 ^ j ≤ M * m * x := calc
        _ ≤ M * x := by
          calc
            K * 3 ^ j ≤ x * M := Nat.mul_le_mul hK hM
            _ = _ := Nat.mul_comm _ _
        _ ≤ _ := by
          simpa only [Nat.mul_one] using Nat.mul_le_mul_right x (Nat.mul_le_mul_left M hm)
      have hsub : K - j = (K - (j + 1)) + 1 := by omega
      have hbound : (K - (j + 1)) * (M * m) * x + K * 3 ^ j ≤
          K * (3 ^ j * 3) * step y + K * 3 ^ j := calc
        _ ≤ (K - (j + 1)) * (M * m) * x + M * m * x :=
          Nat.add_le_add_left hend _
        _ = m * ((K - j) * M * x) := by rw [hsub]; ring
        _ ≤ m * (K * 3 ^ j * y) := Nat.mul_le_mul_left _ ih
        _ = K * 3 ^ j * (m * y) := by ring
        _ ≤ K * 3 ^ j * (3 * step y + 1) := Nat.mul_le_mul_left _ (stepBounds y).2
        _ = _ := by ring
      exact Nat.le_of_add_le_add_right hbound
    · have hzero : K - (j + 1) = 0 := by omega
      simp [hzero]

private theorem leastInCycle {x t : ℕ} (hx : 0 < x) (ht : 0 < t)
    (hp : IsPeriodicPt step t x) :
    ∃ y, 0 < y ∧ IsPeriodicPt step t y ∧ ∀ j, y ≤ step^[j] y := by
  classical
  have he : ∃ z : ℕ, ∃ i : ℕ, step^[i] x = z := ⟨x, 0, rfl⟩
  let y := Nat.find he
  obtain ⟨i, hi⟩ : ∃ i, step^[i] x = y := Nat.find_spec he
  have hymin (j : ℕ) : y ≤ step^[j] y :=
    Nat.find_min' he ⟨j + i, by rw [iterate_add_apply, hi]⟩
  have hypos : 0 < y := by
    by_contra! hn
    have hz : y = 0 := by omega
    have hiBound : i ≤ t * (i + 1) := by
      have hb := Nat.mul_le_mul_right (i + 1) ht
      omega
    have hfix0 : IsFixedPt step 0 := by decide
    have hreturn := (hp.mul_const (i + 1)).eq
    rw [show t * (i + 1) = (t * (i + 1) - i) + i by omega,
      iterate_add_apply, hi, hz, (hfix0.iterate _).eq] at hreturn
    omega
  exact ⟨y, hypos, hi ▸ hp.apply_iterate i, hymin⟩

private def cutoff : ℕ := 248879

private def margin (t : ℕ) : Bool :=
  decide (cutoff * 3 ^ t < (cutoff - t) * 5 ^ (Nat.log 5 (3 ^ t) + 1))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem margins : (List.range 1001).all margin = true := by decide +kernel

private theorem margin_sound {t r : ℕ} (ht : t ≤ 1000) (hr : 3 ^ t < 5 ^ r) :
    cutoff * 3 ^ t < (cutoff - t) * 5 ^ r := by
  have htmem : t ∈ List.range 1001 := List.mem_range.mpr (by omega)
  have hbase := List.all_eq_true.mp margins t htmem
  have hlt : Nat.log 5 (3 ^ t) < r := Nat.log_lt_of_lt_pow (by positivity) hr
  have hm : (5 : ℕ) ^ (Nat.log 5 (3 ^ t) + 1) ≤ 5 ^ r :=
    Nat.pow_le_pow_right (by decide) (by omega)
  exact (of_decide_eq_true hbase).trans_le (Nat.mul_le_mul_left _ hm)

private theorem leastBelowCutoff {x t : ℕ} (hx : 0 < x) (ht : 0 < t) (htop : t ≤ 1000)
    (hp : IsPeriodicPt step t x) (hmin : ∀ j, x ≤ step^[j] x) : x < cutoff := by
  by_contra! hK
  have hu := upper x t
  rw [hp.eq] at hu
  have hle := Nat.le_of_mul_le_mul_right hu hx
  have hne : (3 : ℕ) ^ t ≠ 5 ^ rises x t := by
    intro heq
    have hd : 3 ∣ (3 : ℕ) ^ t := dvd_pow_self 3 (by omega)
    rw [heq] at hd
    exact (by decide : ¬ (3 : ℕ) ∣ 5) (Nat.Prime.dvd_of_dvd_pow (by decide) hd)
  have hm := margin_sound htop (lt_of_le_of_ne hle hne)
  have hl := lower cutoff x t hx hK hmin
  rw [hp.eq] at hl
  exact (not_lt_of_ge (Nat.le_of_mul_le_mul_right hl hx)) hm


private structure Affine where
  slope : ℕ
  offset : ℕ

private def Affine.value (p : Affine) (q : ℕ) : ℕ := p.slope * q + p.offset

private def Affine.residue (p : Affine) (r : ℕ) : Affine := ⟨3 * p.slope, p.value r⟩

private def Affine.after (p : Affine) : Affine :=
  ⟨multiplier p.offset * (p.slope / 3), step p.offset⟩

private theorem after_value (p : Affine) (q : ℕ) (hd : p.slope % 3 = 0) :
    step (p.value q) = p.after.value q := by
  have hpoint : p.value q = 3 * (p.slope / 3 * q) + p.offset := by
    simp only [Affine.value, ← Nat.mul_assoc, show 3 * (p.slope / 3) = p.slope by omega]
  have hmod : p.value q % 3 = p.offset % 3 := by rw [hpoint, Nat.mul_add_mod]
  have hdiv : p.value q / 3 = p.slope / 3 * q + p.offset / 3 := by
    rw [hpoint, Nat.mul_add_div (by decide : 0 < (3 : ℕ))]
  rw [step, hmod, hdiv]
  simp only [step, multiplier, Affine.after, Affine.value]
  split <;> ring

private theorem residue_value (p : Affine) (q : ℕ) :
    (p.residue (q % 3)).value (q / 3) = p.value q := by
  dsimp only [Affine.residue, Affine.value]
  calc
    _ = p.slope * (q % 3 + 3 * (q / 3)) + p.offset := by ring
    _ = _ := by rw [Nat.mod_add_div]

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

private def certify : ℕ → ℕ → Affine → Affine → Bool
  | 0, limit, start, current => smaller limit start current
  | fuel + 1, limit, start, current =>
    if smaller limit start current then true
    else if current.slope % 3 = 0 then certify fuel limit start current.after
    else (List.range 3).all fun r =>
      certify fuel ((limit + 2 - r) / 3) (start.residue r) (current.residue r).after

private theorem liftStep {fuel x z : ℕ}
    (h : ∃ k ≤ fuel, step^[k] (step x) < z) : ∃ k ≤ fuel + 1, step^[k] x < z := by
  obtain ⟨k, hk, hlt⟩ := h
  exact ⟨k + 1, Nat.succ_le_succ hk, by simpa only [iterate_succ_apply] using hlt⟩

private theorem certify_sound (fuel limit : ℕ) (start current : Affine)
    (h : certify fuel limit start current = true) (q : ℕ) (hq : q < limit) :
    ∃ k ≤ fuel, step^[k] (current.value q) < start.value q := by
  induction fuel generalizing limit start current q with
  | zero =>
    exact ⟨0, le_rfl, smaller_sound h hq⟩
  | succ fuel ih =>
    by_cases hs : smaller limit start current = true
    · exact ⟨0, Nat.zero_le _, smaller_sound hs hq⟩
    rw [certify, if_neg hs] at h
    apply liftStep
    by_cases hd : current.slope % 3 = 0
    · rw [if_pos hd] at h
      rw [after_value current q hd]
      exact ih limit start current.after h q hq
    rw [if_neg hd, List.all_eq_true] at h
    have hr : q % 3 ∈ List.range 3 := List.mem_range.mpr (Nat.mod_lt _ (by decide))
    have hq' : q / 3 < (limit + 2 - q % 3) / 3 := by omega
    have hv := after_value (current.residue (q % 3)) (q / 3) (by simp [Affine.residue])
    rw [residue_value] at hv
    rw [hv, ← residue_value start q]
    exact ih _ _ _ (h _ hr) _ hq'

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem smallChecked : certify 33 (cutoff - 1) ⟨1, 1⟩ ⟨1, 1⟩ = true := by decide +kernel

private theorem smallDescent {x : ℕ} (hx : 0 < x) (hbound : x < cutoff) :
    ∃ k, step^[k] x < x := by
  let q := x - 1
  have hq : q < cutoff - 1 := by dsimp [q]; omega
  have hv : Affine.value ⟨1, 1⟩ q = x := by dsimp [Affine.value, q]; omega
  obtain ⟨k, _, hk⟩ := certify_sound _ _ _ _ smallChecked q hq
  rw [hv] at hk
  exact ⟨k, hk⟩

theorem noShortCycles (x t : ℕ) (hx : 0 < x) (ht : 0 < t) (htop : t ≤ 1000) :
    step^[t] x ≠ x := by
  intro h
  obtain ⟨y, hy, hperiod, hmin⟩ := leastInCycle hx ht h
  obtain ⟨k, hk⟩ := smallDescent hy (leastBelowCutoff hy ht htop hperiod hmin)
  exact (not_lt_of_ge (hmin k)) hk

end A370394Short

theorem OMA.solution : OMA.R_oeis_a370394_R1_H3_R1_H1_R1.H1 := A370394Short.noShortCycles
