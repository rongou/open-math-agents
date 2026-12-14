import OMAReductions.R_Erdos366_erdos_366_R3

-- Cameron-Lyons gave a valuation proof in desk note #1070357.

/-! A direct divisibility proof of the fullness implication. -/

theorem OMA.solution : OMA.R_Erdos366_erdos_366_R3.H1 := by
  intro A B X Y _ hB _ hY hfull
  constructor
  · intro p hp
    obtain ⟨hprime, hdvd, _⟩ := Nat.mem_primeFactors.mp hp
    rcases hprime.dvd_mul.mp hdvd with ha | hx
    · exact dvd_mul_of_dvd_left
        (pow_dvd_pow_of_dvd_of_le (hprime.dvd_of_dvd_pow ha) (by decide : 2 ≤ 3)) _
    · exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (hprime.dvd_of_dvd_pow hx) 2) _
  · intro p hp
    obtain ⟨hprime, hdvd, _⟩ := Nat.mem_primeFactors.mp hp
    by_cases hb : p ∣ B
    · exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hb 3) _
    · have hy : p ∣ Y :=
        hprime.dvd_of_dvd_pow ((hprime.dvd_mul.mp hdvd).resolve_left
          (fun h => hb (hprime.dvd_of_dvd_pow h)))
      have hmem : p ∈ (B ^ 2 * Y).primeFactors :=
        hprime.mem_primeFactors (dvd_mul_of_dvd_right hy _) (by positivity)
      have hcop : (p ^ 2).Coprime (B ^ 2) :=
        ((hprime.coprime_iff_not_dvd.mpr hb).pow_left 2).pow_right 2
      have hy2 : p ^ 2 ∣ Y := hcop.dvd_of_dvd_mul_left (hfull p hmem)
      apply dvd_mul_of_dvd_right
      calc
        p ^ 3 ∣ p ^ 4 := pow_dvd_pow p (by decide)
        _ = (p ^ 2) ^ 2 := by rw [← pow_mul]
        _ ∣ Y ^ 2 := pow_dvd_pow_of_dvd hy2 2
