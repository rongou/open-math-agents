import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R3_H3_R1_H2_R1

-- Proof of CollatzConjecture.collatz_conjecture.R1.H2.R1.H3.R3.H3.R1.H2.R1.H1
-- Credit: @Twalways

open CollatzConjecture

private def advance : ℕ → ℕ → ℕ → Option (ℕ × ℕ)
  | 0, a, b => some (a, b)
  | k + 1, a, b => if a % 2 = 0 then
      if b % 2 = 0 then advance k (a / 2) (b / 2)
      else advance k (3 * a) (3 * b + 1)
    else none

private theorem step (a b q : ℕ) (ha : a % 2 = 0) :
    collatzStep (a * q + b) =
      if b % 2 = 0 then a / 2 * q + b / 2 else (3 * a) * q + (3 * b + 1) := by
  have ha' : a = 2 * (a / 2) := by omega
  have hsum : a * q + b = 2 * (a / 2 * q) + b := by
    conv_lhs => rw [ha']
    ring
  have hpar : (a * q + b) % 2 = b % 2 := by omega
  simp only [collatzStep, Nat.even_iff, hpar]
  split
  · omega
  · ring

private theorem sound (q : ℕ) :
    ∀ k a b A B, advance k a b = some (A, B) →
      collatzStep^[k] (a * q + b) = A * q + B
  | 0, a, b, A, B, h => by
    simpa [advance] using congrArg (Option.map (fun p : ℕ × ℕ => p.1 * q + p.2)) h
  | k + 1, a, b, A, B, h => by
    by_cases ha : a % 2 = 0
    · rw [Function.iterate_succ_apply, step a b q ha]
      by_cases hb : b % 2 = 0
      · rw [if_pos hb]
        exact sound q k _ _ A B (by simpa [advance, ha, hb] using h)
      · rw [if_neg hb]
        exact sound q k _ _ A B (by simpa [advance, ha, hb] using h)
    · simp [advance, ha] at h

private def certifies (r : ℕ) (k : Fin 22) : Bool :=
  match advance k 8192 r with
  | some (a, b) => decide (a ≤ 8192 ∧ b < r)
  | none => false

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem cert : ([191, 207, 231, 255, 303, 383, 463, 539, 543, 615, 623, 679, 719, 799, 879, 935, 1019, 1071, 1087, 1135, 1191, 1215, 1231, 1247, 1327, 1435, 1563, 1567, 1647, 1703, 1727, 1787, 1823, 1855, 1983, 2015, 2031, 2075, 2079, 2095, 2203, 2239, 2271, 2331, 2351, 2431, 2587, 2591, 2607, 2663, 2907, 2975, 3039, 3067, 3119, 3135, 3143, 3295, 3455, 3483, 3551, 3559, 3675, 3687, 3835, 3903, 3911, 3967, 4063, 4079, 4091, 4159, 4199, 4223, 4251, 4327, 4455, 4479, 4507, 4559, 4711, 4859, 4927, 4955, 4975, 5023, 5031, 5103, 5115, 5183, 5191, 5275, 5327, 5371, 5439, 5531, 5607, 5615, 5723, 5743, 5787, 5799, 5871, 5883, 5919, 5951, 5959, 5979, 6047, 6127, 6215, 6299, 6335, 6375, 6447, 6559, 6607, 6631, 6683, 6687, 6747, 6815, 6983, 7003, 7023, 7071, 7079, 7215, 7239, 7259, 7375, 7391, 7399, 7495, 7631, 7655, 7771, 7791, 7847, 7911, 7967, 8007, 8047, 8103, 8159] : List ℕ).Forall
    (fun r => ∃ k : Fin 22, certifies r k = true) := by
  decide +kernel

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R3_H3_R1_H2_R1.H1 := by
  intro n _ hrs
  obtain ⟨k, hk⟩ := List.forall_iff_forall_mem.mp cert _ hrs
  unfold certifies at hk
  split at hk
  next a b h =>
    have hle : a ≤ 8192 ∧ b < n % 8192 := of_decide_eq_true hk
    have hstep := sound (n / 8192) k 8192 (n % 8192) a b h
    rw [Nat.div_add_mod] at hstep
    refine ⟨k, ?_⟩
    calc
      _ = a * (n / 8192) + b := hstep
      _ < 8192 * (n / 8192) + n % 8192 :=
        Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right _ hle.1) hle.2
      _ = n := Nat.div_add_mod n 8192
  next => contradiction
