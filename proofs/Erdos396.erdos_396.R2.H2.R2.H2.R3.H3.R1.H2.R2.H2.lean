import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R3_H3_R1_H2_R2

open Finset

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R3_H3_R1_H2_R2.H2 := by
  intro p M T i hp hpM hiM
  have key : ∀ t : ℕ, p ∣ M * (t + 1) - 1 - i → M * (t + 1) ≡ i + 1 [MOD p] := by
    intro t hd
    have hMle : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos t)
    have hge : i + 1 ≤ M * (t + 1) := by omega
    have heq : M * (t + 1) - 1 - i = M * (t + 1) - (i + 1) := by omega
    rw [heq] at hd
    exact ((Nat.modEq_iff_dvd' hge).mpr hd).symm
  have hcard := Finset.card_le_card_of_injOn (fun t => t / p)
    (s := (range T).filter (fun t => p ∣ M * (t + 1) - 1 - i)) (t := range (T / p + 1)) ?_ ?_
  · simpa using hcard
  · intro t ht
    have ht' : t ∈ (range T).filter (fun t => p ∣ M * (t + 1) - 1 - i) := ht
    rw [Finset.mem_filter, Finset.mem_range] at ht'
    have hdiv : t / p ≤ T / p := Nat.div_le_div_right ht'.1.le
    show t / p ∈ range (T / p + 1)
    rw [Finset.mem_range]
    omega
  · intro a ha b hb hab
    have ha' : a ∈ (range T).filter (fun t => p ∣ M * (t + 1) - 1 - i) := ha
    have hb' : b ∈ (range T).filter (fun t => p ∣ M * (t + 1) - 1 - i) := hb
    rw [Finset.mem_filter] at ha' hb'
    have hab' : a / p = b / p := hab
    have h1 := key a ha'.2
    have h2 := key b hb'.2
    have h3 : M * (a + 1) ≡ M * (b + 1) [MOD p] := h1.trans h2.symm
    have h4 : a + 1 ≡ b + 1 [MOD p] := Nat.ModEq.cancel_left_of_coprime hpM h3
    have h5 : a ≡ b [MOD p] := Nat.ModEq.add_right_cancel' 1 h4
    have h6 : a % p = b % p := h5
    calc a = p * (a / p) + a % p := (Nat.div_add_mod a p).symm
      _ = p * (b / p) + b % p := by rw [hab', h6]
      _ = b := Nat.div_add_mod b p
