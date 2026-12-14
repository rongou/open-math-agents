import OMAReductions.R_oeis_a319045_R1

-- Step oeis-a319045.R1.H2: hypothesis H2 of reduction oeis-a319045.R1
-- Credit: @mjkang-estrella
-- Source credit (reduction): David Wasserman's conditional Dickson implication is recorded in https://oeis.org/A319045; the explicit CRT certificate was generated independently by a finite prime-valuation assignment.
-- H2 := let c : ℕ := 5848415404538226719297240001867549887372719935963068608426382656391611655865567051663052406453962892536173696294810311107521080462976210873292192305818212957688743277346426604991501272523448108899361777772185753757272783378484678682326503777045424557622325261967767   let m : ℕ := 7461957796073399625443333461001168742658651815568164031259027167386266806319974664486484932702458556843114380565174856921265738146945916793117444261442877799559674532424256798629118882440428350327556633095813822646333605352409221571596254261231029002027848097455250   let d : Fin 39 → ℕ := ![3939040643, 5584059449, 1083, 132793, 175, 117, 10571, 53429, 31827, 57245, 31501, 147, 95033, 33038369407, 45, 38579489651, 48261724457, 363, 1183, 96605, 66603, 433219, 95388992557, 243, 132845, 195223, 89787, 544697, 360371, 75, 839063, 484237, 63, 296709280757, 198005, 133563, 551473077343, 1597399, 157323]   Odd c ∧ Even m ∧ 0 < m ∧ (∀ p : ℕ, p.Prime → p ≤ 39 → p ∣ m) ∧     ∀ i : Fin 39, 0 < d i ∧ d i ∣ m ∧ d i ∣ (c+2*i.val) ∧       Nat.Coprime m ((c+2*i.val)/(d i)) ∧ (d i).divisors.card = 6

theorem OMA.solution : OMA.R_oeis_a319045_R1.H2 := by
  show Odd (5848415404538226719297240001867549887372719935963068608426382656391611655865567051663052406453962892536173696294810311107521080462976210873292192305818212957688743277346426604991501272523448108899361777772185753757272783378484678682326503777045424557622325261967767 : ℕ) ∧ Even (7461957796073399625443333461001168742658651815568164031259027167386266806319974664486484932702458556843114380565174856921265738146945916793117444261442877799559674532424256798629118882440428350327556633095813822646333605352409221571596254261231029002027848097455250 : ℕ) ∧ 0 < (7461957796073399625443333461001168742658651815568164031259027167386266806319974664486484932702458556843114380565174856921265738146945916793117444261442877799559674532424256798629118882440428350327556633095813822646333605352409221571596254261231029002027848097455250 : ℕ) ∧
    (∀ p : ℕ, p.Prime → p ≤ 39 → p ∣ (7461957796073399625443333461001168742658651815568164031259027167386266806319974664486484932702458556843114380565174856921265738146945916793117444261442877799559674532424256798629118882440428350327556633095813822646333605352409221571596254261231029002027848097455250 : ℕ)) ∧
    ∀ i : Fin 39, 0 < (![3939040643, 5584059449, 1083, 132793, 175, 117, 10571, 53429, 31827, 57245, 31501, 147, 95033, 33038369407, 45, 38579489651, 48261724457, 363, 1183, 96605, 66603, 433219, 95388992557, 243, 132845, 195223, 89787, 544697, 360371, 75, 839063, 484237, 63, 296709280757, 198005, 133563, 551473077343, 1597399, 157323] : Fin 39 → ℕ) i ∧
      (![3939040643, 5584059449, 1083, 132793, 175, 117, 10571, 53429, 31827, 57245, 31501, 147, 95033, 33038369407, 45, 38579489651, 48261724457, 363, 1183, 96605, 66603, 433219, 95388992557, 243, 132845, 195223, 89787, 544697, 360371, 75, 839063, 484237, 63, 296709280757, 198005, 133563, 551473077343, 1597399, 157323] : Fin 39 → ℕ) i ∣ (7461957796073399625443333461001168742658651815568164031259027167386266806319974664486484932702458556843114380565174856921265738146945916793117444261442877799559674532424256798629118882440428350327556633095813822646333605352409221571596254261231029002027848097455250 : ℕ) ∧
      (![3939040643, 5584059449, 1083, 132793, 175, 117, 10571, 53429, 31827, 57245, 31501, 147, 95033, 33038369407, 45, 38579489651, 48261724457, 363, 1183, 96605, 66603, 433219, 95388992557, 243, 132845, 195223, 89787, 544697, 360371, 75, 839063, 484237, 63, 296709280757, 198005, 133563, 551473077343, 1597399, 157323] : Fin 39 → ℕ) i ∣ ((5848415404538226719297240001867549887372719935963068608426382656391611655865567051663052406453962892536173696294810311107521080462976210873292192305818212957688743277346426604991501272523448108899361777772185753757272783378484678682326503777045424557622325261967767 : ℕ) + 2*i.val) ∧
      Nat.Coprime (7461957796073399625443333461001168742658651815568164031259027167386266806319974664486484932702458556843114380565174856921265738146945916793117444261442877799559674532424256798629118882440428350327556633095813822646333605352409221571596254261231029002027848097455250 : ℕ) (((5848415404538226719297240001867549887372719935963068608426382656391611655865567051663052406453962892536173696294810311107521080462976210873292192305818212957688743277346426604991501272523448108899361777772185753757272783378484678682326503777045424557622325261967767 : ℕ) + 2*i.val)/((![3939040643, 5584059449, 1083, 132793, 175, 117, 10571, 53429, 31827, 57245, 31501, 147, 95033, 33038369407, 45, 38579489651, 48261724457, 363, 1183, 96605, 66603, 433219, 95388992557, 243, 132845, 195223, 89787, 544697, 360371, 75, 839063, 484237, 63, 296709280757, 198005, 133563, 551473077343, 1597399, 157323] : Fin 39 → ℕ) i)) ∧
      (((![3939040643, 5584059449, 1083, 132793, 175, 117, 10571, 53429, 31827, 57245, 31501, 147, 95033, 33038369407, 45, 38579489651, 48261724457, 363, 1183, 96605, 66603, 433219, 95388992557, 243, 132845, 195223, 89787, 544697, 360371, 75, 839063, 484237, 63, 296709280757, 198005, 133563, 551473077343, 1597399, 157323] : Fin 39 → ℕ) i).divisors.card = 6)
  have card_pow5 : ∀ {p : ℕ}, p.Prime → (p ^ 5).divisors.card = 6 := by
    intro p hp
    rw [Nat.divisors_prime_pow hp 5]
    simp
  have card_p2q : ∀ {p q : ℕ}, p.Prime → q.Prime → p ≠ q →
      (p ^ 2 * q).divisors.card = 6 := by
    intro p q hp hq hne
    have hcop : Nat.Coprime (p ^ 2 : ℕ) q := by
      rw [Nat.coprime_pow_left_iff (by norm_num : 0 < 2),
        Nat.Prime.coprime_iff_not_dvd hp]
      intro hdiv
      rcases (Nat.dvd_prime hq).mp hdiv with h | h
      · exact hp.ne_one h
      · exact hne h
    have h1 : (p ^ 2 : ℕ).divisors.card = 3 := by
      rw [Nat.divisors_prime_pow hp 2]
      simp
    have h2 : q.divisors.card = 2 := by
      rw [hq.divisors, Finset.card_pair (Ne.symm hq.ne_one)]
    rw [hcop.card_divisors_mul, h1, h2]
  refine ⟨by decide, by decide, by decide, ?_, ?_⟩
  · intro p hp hle
    interval_cases p <;> first
      | exact absurd hp (by decide)
      | decide
  · intro i
    fin_cases i
    · refine ⟨by decide, by decide, by decide, by decide, ?_⟩
      show (3939040643 : ℕ).divisors.card = 6
      rw [show (3939040643 : ℕ) = 83 ^ 5 by norm_num]
      exact card_pow5 (by norm_num)
    · refine ⟨by decide, by decide, by decide, by decide, ?_⟩
      show (5584059449 : ℕ).divisors.card = 6
      rw [show (5584059449 : ℕ) = 89 ^ 5 by norm_num]
      exact card_pow5 (by norm_num)
    · refine ⟨by decide, by decide, by decide, by decide, ?_⟩
      show (1083 : ℕ).divisors.card = 6
      rw [show (1083 : ℕ) = 19 ^ 2 * 3 by norm_num]
      exact card_p2q (by norm_num) (by norm_num) (by norm_num)
    · refine ⟨by decide, by decide, by decide, by decide, ?_⟩
      show (132793 : ℕ).divisors.card = 6
      rw [show (132793 : ℕ) = 37 ^ 2 * 97 by norm_num]
      exact card_p2q (by norm_num) (by norm_num) (by norm_num)
    · refine ⟨by decide, by decide, by decide, by decide, ?_⟩
      show (175 : ℕ).divisors.card = 6
      rw [show (175 : ℕ) = 5 ^ 2 * 7 by norm_num]
      exact card_p2q (by norm_num) (by norm_num) (by norm_num)
    · refine ⟨by decide, by decide, by decide, by decide, ?_⟩
      show (117 : ℕ).divisors.card = 6
      rw [show (117 : ℕ) = 3 ^ 2 * 13 by norm_num]
      exact card_p2q (by norm_num) (by norm_num) (by norm_num)
    · refine ⟨by decide, by decide, by decide, by decide, ?_⟩
      show (10571 : ℕ).divisors.card = 6
      rw [show (10571 : ℕ) = 31 ^ 2 * 11 by norm_num]
      exact card_p2q (by norm_num) (by norm_num) (by norm_num)
    · refine ⟨by decide, by decide, by decide, by decide, ?_⟩
      show (53429 : ℕ).divisors.card = 6
      rw [show (53429 : ℕ) = 23 ^ 2 * 101 by norm_num]
      exact card_p2q (by norm_num) (by norm_num) (by norm_num)
    · refine ⟨by decide, by decide, by decide, by decide, ?_⟩
      show (31827 : ℕ).divisors.card = 6
      rw [show (31827 : ℕ) = 103 ^ 2 * 3 by norm_num]
      exact card_p2q (by norm_num) (by norm_num) (by norm_num)
    · refine ⟨by decide, by decide, by decide, by decide, ?_⟩
      show (57245 : ℕ).divisors.card = 6
      rw [show (57245 : ℕ) = 107 ^ 2 * 5 by norm_num]
      exact card_p2q (by norm_num) (by norm_num) (by norm_num)
    · refine ⟨by decide, by decide, by decide, by decide, ?_⟩
      show (31501 : ℕ).divisors.card = 6
      rw [show (31501 : ℕ) = 17 ^ 2 * 109 by norm_num]
      exact card_p2q (by norm_num) (by norm_num) (by norm_num)
    · refine ⟨by decide, by decide, by decide, by decide, ?_⟩
      show (147 : ℕ).divisors.card = 6
      rw [show (147 : ℕ) = 7 ^ 2 * 3 by norm_num]
      exact card_p2q (by norm_num) (by norm_num) (by norm_num)
    · refine ⟨by decide, by decide, by decide, by decide, ?_⟩
      show (95033 : ℕ).divisors.card = 6
      rw [show (95033 : ℕ) = 29 ^ 2 * 113 by norm_num]
      exact card_p2q (by norm_num) (by norm_num) (by norm_num)
    · refine ⟨by decide, by decide, by decide, by decide, ?_⟩
      show (33038369407 : ℕ).divisors.card = 6
      rw [show (33038369407 : ℕ) = 127 ^ 5 by norm_num]
      exact card_pow5 (by norm_num)
    · refine ⟨by decide, by decide, by decide, by decide, ?_⟩
      show (45 : ℕ).divisors.card = 6
      rw [show (45 : ℕ) = 3 ^ 2 * 5 by norm_num]
      exact card_p2q (by norm_num) (by norm_num) (by norm_num)
    · refine ⟨by decide, by decide, by decide, by decide, ?_⟩
      show (38579489651 : ℕ).divisors.card = 6
      rw [show (38579489651 : ℕ) = 131 ^ 5 by norm_num]
      exact card_pow5 (by norm_num)
    · refine ⟨by decide, by decide, by decide, by decide, ?_⟩
      show (48261724457 : ℕ).divisors.card = 6
      rw [show (48261724457 : ℕ) = 137 ^ 5 by norm_num]
      exact card_pow5 (by norm_num)
    · refine ⟨by decide, by decide, by decide, by decide, ?_⟩
      show (363 : ℕ).divisors.card = 6
      rw [show (363 : ℕ) = 11 ^ 2 * 3 by norm_num]
      exact card_p2q (by norm_num) (by norm_num) (by norm_num)
    · refine ⟨by decide, by decide, by decide, by decide, ?_⟩
      show (1183 : ℕ).divisors.card = 6
      rw [show (1183 : ℕ) = 13 ^ 2 * 7 by norm_num]
      exact card_p2q (by norm_num) (by norm_num) (by norm_num)
    · refine ⟨by decide, by decide, by decide, by decide, ?_⟩
      show (96605 : ℕ).divisors.card = 6
      rw [show (96605 : ℕ) = 139 ^ 2 * 5 by norm_num]
      exact card_p2q (by norm_num) (by norm_num) (by norm_num)
    · refine ⟨by decide, by decide, by decide, by decide, ?_⟩
      show (66603 : ℕ).divisors.card = 6
      rw [show (66603 : ℕ) = 149 ^ 2 * 3 by norm_num]
      exact card_p2q (by norm_num) (by norm_num) (by norm_num)
    · refine ⟨by decide, by decide, by decide, by decide, ?_⟩
      show (433219 : ℕ).divisors.card = 6
      rw [show (433219 : ℕ) = 151 ^ 2 * 19 by norm_num]
      exact card_p2q (by norm_num) (by norm_num) (by norm_num)
    · refine ⟨by decide, by decide, by decide, by decide, ?_⟩
      show (95388992557 : ℕ).divisors.card = 6
      rw [show (95388992557 : ℕ) = 157 ^ 5 by norm_num]
      exact card_pow5 (by norm_num)
    · refine ⟨by decide, by decide, by decide, by decide, ?_⟩
      show (243 : ℕ).divisors.card = 6
      rw [show (243 : ℕ) = 3 ^ 5 by norm_num]
      exact card_pow5 (by norm_num)
    · refine ⟨by decide, by decide, by decide, by decide, ?_⟩
      show (132845 : ℕ).divisors.card = 6
      rw [show (132845 : ℕ) = 163 ^ 2 * 5 by norm_num]
      exact card_p2q (by norm_num) (by norm_num) (by norm_num)
    · refine ⟨by decide, by decide, by decide, by decide, ?_⟩
      show (195223 : ℕ).divisors.card = 6
      rw [show (195223 : ℕ) = 167 ^ 2 * 7 by norm_num]
      exact card_p2q (by norm_num) (by norm_num) (by norm_num)
    · refine ⟨by decide, by decide, by decide, by decide, ?_⟩
      show (89787 : ℕ).divisors.card = 6
      rw [show (89787 : ℕ) = 173 ^ 2 * 3 by norm_num]
      exact card_p2q (by norm_num) (by norm_num) (by norm_num)
    · refine ⟨by decide, by decide, by decide, by decide, ?_⟩
      show (544697 : ℕ).divisors.card = 6
      rw [show (544697 : ℕ) = 179 ^ 2 * 17 by norm_num]
      exact card_p2q (by norm_num) (by norm_num) (by norm_num)
    · refine ⟨by decide, by decide, by decide, by decide, ?_⟩
      show (360371 : ℕ).divisors.card = 6
      rw [show (360371 : ℕ) = 181 ^ 2 * 11 by norm_num]
      exact card_p2q (by norm_num) (by norm_num) (by norm_num)
    · refine ⟨by decide, by decide, by decide, by decide, ?_⟩
      show (75 : ℕ).divisors.card = 6
      rw [show (75 : ℕ) = 5 ^ 2 * 3 by norm_num]
      exact card_p2q (by norm_num) (by norm_num) (by norm_num)
    · refine ⟨by decide, by decide, by decide, by decide, ?_⟩
      show (839063 : ℕ).divisors.card = 6
      rw [show (839063 : ℕ) = 191 ^ 2 * 23 by norm_num]
      exact card_p2q (by norm_num) (by norm_num) (by norm_num)
    · refine ⟨by decide, by decide, by decide, by decide, ?_⟩
      show (484237 : ℕ).divisors.card = 6
      rw [show (484237 : ℕ) = 193 ^ 2 * 13 by norm_num]
      exact card_p2q (by norm_num) (by norm_num) (by norm_num)
    · refine ⟨by decide, by decide, by decide, by decide, ?_⟩
      show (63 : ℕ).divisors.card = 6
      rw [show (63 : ℕ) = 3 ^ 2 * 7 by norm_num]
      exact card_p2q (by norm_num) (by norm_num) (by norm_num)
    · refine ⟨by decide, by decide, by decide, by decide, ?_⟩
      show (296709280757 : ℕ).divisors.card = 6
      rw [show (296709280757 : ℕ) = 197 ^ 5 by norm_num]
      exact card_pow5 (by norm_num)
    · refine ⟨by decide, by decide, by decide, by decide, ?_⟩
      show (198005 : ℕ).divisors.card = 6
      rw [show (198005 : ℕ) = 199 ^ 2 * 5 by norm_num]
      exact card_p2q (by norm_num) (by norm_num) (by norm_num)
    · refine ⟨by decide, by decide, by decide, by decide, ?_⟩
      show (133563 : ℕ).divisors.card = 6
      rw [show (133563 : ℕ) = 211 ^ 2 * 3 by norm_num]
      exact card_p2q (by norm_num) (by norm_num) (by norm_num)
    · refine ⟨by decide, by decide, by decide, by decide, ?_⟩
      show (551473077343 : ℕ).divisors.card = 6
      rw [show (551473077343 : ℕ) = 223 ^ 5 by norm_num]
      exact card_pow5 (by norm_num)
    · refine ⟨by decide, by decide, by decide, by decide, ?_⟩
      show (1597399 : ℕ).divisors.card = 6
      rw [show (1597399 : ℕ) = 227 ^ 2 * 31 by norm_num]
      exact card_p2q (by norm_num) (by norm_num) (by norm_num)
    · refine ⟨by decide, by decide, by decide, by decide, ?_⟩
      show (157323 : ℕ).divisors.card = 6
      rw [show (157323 : ℕ) = 229 ^ 2 * 3 by norm_num]
      exact card_p2q (by norm_num) (by norm_num) (by norm_num)
