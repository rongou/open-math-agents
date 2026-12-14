import OMAReductions.R_oeis_a095811_R1

/-! Count sorted three-square representations by recovering the third root from the first two. -/

-- Credit: @sashaMSU

open Finset OMA.S_oeis_a095811

private theorem odd_coordinates {m a b c : ℕ} (hm : m % 8 = 3)
    (hs : a ^ 2 + b ^ 2 + c ^ 2 = m) : a % 2 = 1 ∧ b % 2 = 1 ∧ c % 2 = 1 := by
  have table : ∀ i j k : Fin 8, (i.val ^ 2 + j.val ^ 2 + k.val ^ 2) % 8 = 3 →
      i.val % 2 = 1 ∧ j.val % 2 = 1 ∧ k.val % 2 = 1 := by decide
  have h := (((Nat.mod_modEq a 8).pow 2).add ((Nat.mod_modEq b 8).pow 2)).add
    ((Nat.mod_modEq c 8).pow 2)
  rw [Nat.ModEq, hs, hm] at h
  simpa only [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 8)] using
    table ⟨a % 8, Nat.mod_lt _ (by decide)⟩ ⟨b % 8, Nat.mod_lt _ (by decide)⟩
      ⟨c % 8, Nat.mod_lt _ (by decide)⟩ h

private def oddValue (i : ℕ) : ℕ := 2 * i + 1

private def boundA (m : ℕ) : ℕ := ((m / 3).sqrt + 1) / 2

private def boundB (m i : ℕ) : ℕ := (((m - oddValue i ^ 2) / 2).sqrt + 1) / 2

private def remaining (m i j : ℕ) : ℕ := m - oddValue i ^ 2 - oddValue j ^ 2

/-- Bit sets of the square residues modulo 63 and 65. -/
private def possibleSquare (n : ℕ) : Bool :=
  (288872697407275667 : ℕ).testBit (n % 63) && (20863489977805260307 : ℕ).testBit (n % 65)

private theorem possibleSquare_sq (c : ℕ) : possibleSquare (c ^ 2) = true := by
  have h63 : ∀ u : Fin 63, (288872697407275667 : ℕ).testBit (u.val ^ 2 % 63) = true := by decide
  have h65 : ∀ u : Fin 65, (20863489977805260307 : ℕ).testBit (u.val ^ 2 % 65) = true := by decide
  simp only [possibleSquare, Bool.and_eq_true]
  exact ⟨by rw [Nat.pow_mod]; exact h63 ⟨c % 63, Nat.mod_lt _ (by decide)⟩,
    by rw [Nat.pow_mod]; exact h65 ⟨c % 65, Nat.mod_lt _ (by decide)⟩⟩

private def checkPair (m i j : ℕ) : Bool :=
  let t := remaining m i j
  decide (i ≤ j) && possibleSquare t && decide (t.sqrt ^ 2 = t)

private def pairSet (m : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (range (boundA m)).sigma fun i => (range (boundB m i)).filter fun j => checkPair m i j = true

private def countFast (m : ℕ) : ℕ :=
  ∑ i ∈ range (boundA m), Nat.count (fun j => checkPair m i j = true) (boundB m i)

private theorem countFast_eq_card (m : ℕ) : countFast m = (pairSet m).card := by
  simp only [countFast, pairSet, card_sigma, Nat.count_eq_card_filter_range]

private theorem encode_mem {m a b c : ℕ} (hm : m % 8 = 3) (hab : a ≤ b) (hbc : b ≤ c)
    (hs : a ^ 2 + b ^ 2 + c ^ 2 = m) : (Sigma.mk (a / 2) (b / 2) : Σ _ : ℕ, ℕ) ∈ pairSet m := by
  obtain ⟨haodd, hbodd, _⟩ := odd_coordinates hm hs
  have ha : oddValue (a / 2) = a := by unfold oddValue; omega
  have hb : oddValue (b / 2) = b := by unfold oddValue; omega
  have hab2 := Nat.pow_le_pow_left hab 2
  have hbc2 := Nat.pow_le_pow_left hbc 2
  have ha2 : a ≤ (m / 3).sqrt := Nat.le_sqrt'.mpr (by omega)
  have hb2 : b ≤ ((m - a ^ 2) / 2).sqrt := Nat.le_sqrt'.mpr (by omega)
  have hrem : remaining m (a / 2) (b / 2) = c ^ 2 := by unfold remaining; rw [ha, hb]; omega
  simp only [pairSet, mem_sigma, mem_range, mem_filter, boundA, boundB, ha]
  refine ⟨by omega, by omega, ?_⟩
  simp [checkPair, hrem, possibleSquare_sq, Nat.sqrt_eq', Nat.div_le_div_right hab]

private def decode (m : ℕ) (p : Σ _ : ℕ, ℕ) : ℕ × ℕ × ℕ :=
  (oddValue p.1, oddValue p.2, (remaining m p.1 p.2).sqrt)

private theorem decode_valid {m : ℕ} {p : Σ _ : ℕ, ℕ} (hp : p ∈ pairSet m) :
    (decode m p).1 ≤ (decode m p).2.1 ∧ (decode m p).2.1 ≤ (decode m p).2.2 ∧
    (decode m p).1 ^ 2 + (decode m p).2.1 ^ 2 + (decode m p).2.2 ^ 2 = m := by
  simp only [pairSet, mem_sigma, mem_range, mem_filter] at hp
  obtain ⟨hA, hB, hpair⟩ := hp
  have ha : oddValue p.1 ^ 2 ≤ m / 3 := Nat.le_sqrt'.mp (by
    unfold boundA at hA
    unfold oddValue
    omega)
  have hb : oddValue p.2 ^ 2 ≤ (m - oddValue p.1 ^ 2) / 2 :=
    Nat.le_sqrt'.mp (by
      unfold boundB at hB
      change 2 * p.2 + 1 ≤ ((m - oddValue p.1 ^ 2) / 2).sqrt
      omega)
  simp only [checkPair, Bool.and_eq_true, decide_eq_true_eq] at hpair
  obtain ⟨⟨hle, _⟩, hsq⟩ := hpair
  have hab : oddValue p.1 ≤ oddValue p.2 := by unfold oddValue; omega
  have hbc : oddValue p.2 ≤ (remaining m p.1 p.2).sqrt :=
    Nat.le_sqrt'.mpr (by unfold remaining; omega)
  refine ⟨hab, hbc, ?_⟩
  change oddValue p.1 ^ 2 + oddValue p.2 ^ 2 + (remaining m p.1 p.2).sqrt ^ 2 = m
  rw [hsq]
  unfold remaining
  omega

private theorem count_eq_fast {m : ℕ} (hm : m % 8 = 3) : r m = countFast m := by
  rw [countFast_eq_card]
  unfold r
  refine card_bij' (fun (t : ℕ × ℕ × ℕ) _ => (⟨t.1 / 2, t.2.1 / 2⟩ : Σ _ : ℕ, ℕ))
    (fun p _ => decode m p) ?_ ?_ ?_ ?_
  · intro t ht
    simp only [mem_filter] at ht
    exact encode_mem hm ht.2.1 ht.2.2.1 ht.2.2.2
  · intro p hp
    obtain ⟨hab, hbc, hs⟩ := decode_valid hp
    have root_bound (z : ℕ) (hz : z ^ 2 ≤ m) : z < m + 1 :=
      Nat.lt_succ_of_le ((Nat.le_sqrt'.mpr hz).trans (Nat.sqrt_le_self _))
    simp only [mem_filter, mem_product, mem_range]
    exact ⟨⟨root_bound _ (by omega), root_bound _ (by omega), root_bound _ (by omega)⟩,
      hab, hbc, hs⟩
  · rintro ⟨a, b, c⟩ ht
    simp only [mem_filter] at ht
    have hs := ht.2.2.2
    obtain ⟨haodd, hbodd, _⟩ := odd_coordinates hm hs
    have ha : oddValue (a / 2) = a := by unfold oddValue; omega
    have hb : oddValue (b / 2) = b := by unfold oddValue; omega
    have hrem : remaining m (a / 2) (b / 2) = c ^ 2 := by unfold remaining; rw [ha, hb]; omega
    simp [decode, ha, hb, hrem, Nat.sqrt_eq']
  · rintro ⟨i, j⟩ _
    have h (k : ℕ) : oddValue k / 2 = k := by unfold oddValue; omega
    simp [decode, h]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem certificate : ∀ i : Fin 30,
    let m := vals.getD i.val 0
    m % 8 = 3 ∧ countFast m = i.val + 1 := by
  intro i
  fin_cases i <;> decide +kernel

theorem OMA.solution : OMA.R_oeis_a095811_R1.H1 := by
  intro n hlo hhi
  have h := certificate ⟨n - 1, by omega⟩
  change (vals.getD (n - 1) 0) % 8 = 3 ∧ countFast (vals.getD (n - 1) 0) = n - 1 + 1 at h
  refine ⟨?_, ?_⟩
  · rw [Nat.dvd_iff_mod_eq_zero]
    omega
  · rw [count_eq_fast h.1, h.2]
    omega
