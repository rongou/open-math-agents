import OMAReductions.R_oeis_a393460_R1_H1_R1

namespace OMA.Sol_oeis_a393460_R1_H1_R1_H1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C101 : ∀ n : ℕ, 101 ≤ n → n ≤ 600 → Even n → 
    ∃ p, OMA.S_oeis_a393460.IsWitness n p := by
  intro n h1 h2 x0
  interval_cases n
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (102 - 5) = 79 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (104 - 3) = 101 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (106 - 2) = 401 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (108 - 2) = 601 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (110 - 3) = 701 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (112 - 5) = 701 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (114 - 2) = 211 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (116 - 3) = 311 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (118 - 5) = 311 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (120 - 2) = 811 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (122 - 3) = 911 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (124 - 5) = 911 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (126 - 2) = 421 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (128 - 3) = 521 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (130 - 2) = 821 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (132 - 7) = 521 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (134 - 3) = 131 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (136 - 2) = 431 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (138 - 2) = 631 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (140 - 7) = 331 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (142 - 11) = 131 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (144 - 2) = 241 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (146 - 13) = 331 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (148 - 2) = 641 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (150 - 5) = 541 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (152 - 3) = 941 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (154 - 2) = 251 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (156 - 5) = 151 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (158 - 7) = 151 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (160 - 3) = 751 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (162 - 5) = 751 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (164 - 7) = 751 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (166 - 2) = 461 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (168 - 2) = 661 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (170 - 3) = 761 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (172 - 5) = 761 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (174 - 2) = 271 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (176 - 19) = 751 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (178 - 3) = 571 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (180 - 5) = 571 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (182 - 3) = 971 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (184 - 2) = 281 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (186 - 5) = 181 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (188 - 7) = 181 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (190 - 2) = 881 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (192 - 11) = 181 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (194 - 3) = 191 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (196 - 2) = 491 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (198 - 2) = 691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (200 - 19) = 181 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (202 - 3) = 991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (204 - 5) = 991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (206 - 7) = 991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (208 - 17) = 191 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (210 - 11) = 991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (212 - 13) = 991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (214 - 23) = 191 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (216 - 17) = 991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (218 - 19) = 991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (220 - 29) = 191 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (222 - 23) = 991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨43, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (224 - 43) = 181 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨47, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (226 - 47) = 971 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (228 - 29) = 991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (230 - 31) = 991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (232 - 41) = 191 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨43, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (234 - 43) = 191 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (236 - 37) = 991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨47, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (238 - 47) = 191 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (240 - 41) = 991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨43, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (242 - 43) = 991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨53, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (244 - 53) = 191 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨47, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (246 - 47) = 991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨67, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (248 - 67) = 181 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨59, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (250 - 59) = 191 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨53, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (252 - 53) = 991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨73, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (254 - 73) = 181 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨89, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (256 - 89) = 761 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨59, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (258 - 59) = 991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨61, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (260 - 61) = 991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨71, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (262 - 71) = 191 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨73, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (264 - 73) = 191 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨67, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (266 - 67) = 991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨89, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (268 - 89) = 971 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨71, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (270 - 71) = 991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨73, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (272 - 73) = 991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨83, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (274 - 83) = 191 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨97, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (276 - 97) = 971 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨79, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (278 - 79) = 991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨89, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (280 - 89) = 191 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨83, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (282 - 83) = 991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨103, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (284 - 103) = 181 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨107, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (286 - 107) = 971 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨89, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (288 - 89) = 991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨109, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (290 - 109) = 181 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨101, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (292 - 101) = 191 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨103, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (294 - 103) = 191 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨97, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (296 - 97) = 991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨107, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (298 - 107) = 191 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨101, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (300 - 101) = 991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨103, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (302 - 103) = 991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (304 - 3) = 103 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (306 - 5) = 103 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (308 - 3) = 503 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (310 - 5) = 503 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (312 - 7) = 503 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (314 - 3) = 113 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (316 - 3) = 313 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (318 - 2) = 613 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (320 - 7) = 313 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (322 - 11) = 113 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (324 - 2) = 223 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (326 - 13) = 313 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (328 - 3) = 523 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (330 - 2) = 823 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (332 - 7) = 523 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (334 - 2) = 233 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (336 - 2) = 433 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (338 - 13) = 523 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (340 - 3) = 733 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (342 - 5) = 733 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (344 - 7) = 733 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (346 - 2) = 443 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (348 - 2) = 643 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (350 - 3) = 743 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (352 - 5) = 743 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (354 - 7) = 743 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (356 - 3) = 353 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (358 - 2) = 653 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (360 - 2) = 853 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (362 - 3) = 953 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (364 - 2) = 263 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (366 - 2) = 463 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (368 - 3) = 563 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (370 - 2) = 863 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (372 - 7) = 563 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (374 - 3) = 173 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (376 - 3) = 373 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (378 - 2) = 673 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (380 - 3) = 773 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (382 - 5) = 773 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (384 - 2) = 283 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (386 - 3) = 383 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (388 - 2) = 683 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (390 - 2) = 883 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (392 - 3) = 983 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (394 - 2) = 293 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (396 - 5) = 193 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (398 - 3) = 593 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (400 - 5) = 593 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (402 - 7) = 593 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (404 - 13) = 193 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (406 - 11) = 593 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (408 - 13) = 593 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (410 - 19) = 193 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (412 - 17) = 593 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (414 - 19) = 593 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨43, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (416 - 43) = 373 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (418 - 23) = 593 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (420 - 29) = 193 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (422 - 31) = 193 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (424 - 29) = 593 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (426 - 31) = 593 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (428 - 37) = 193 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (430 - 41) = 983 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (432 - 37) = 593 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨43, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (434 - 43) = 193 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (436 - 41) = 593 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨43, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (438 - 43) = 593 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨67, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (440 - 67) = 373 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨47, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (442 - 47) = 593 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨53, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (444 - 53) = 193 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨73, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (446 - 73) = 373 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨53, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (448 - 53) = 593 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨59, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (450 - 59) = 193 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨61, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (452 - 61) = 193 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨59, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (454 - 59) = 593 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨61, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (456 - 61) = 593 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨67, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (458 - 67) = 193 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨71, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (460 - 71) = 983 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨67, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (462 - 67) = 593 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨73, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (464 - 73) = 193 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨71, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (466 - 71) = 593 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨73, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (468 - 73) = 593 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨79, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (470 - 79) = 193 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨83, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (472 - 83) = 983 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨79, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (474 - 79) = 593 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨103, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (476 - 103) = 373 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨83, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (478 - 83) = 593 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨89, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (480 - 89) = 193 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨109, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (482 - 109) = 373 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨89, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (484 - 89) = 593 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨97, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (486 - 97) = 983 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨97, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (488 - 97) = 193 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨101, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (490 - 101) = 983 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨97, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (492 - 97) = 593 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨103, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (494 - 103) = 193 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨101, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (496 - 101) = 593 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨103, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (498 - 103) = 593 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨109, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (500 - 109) = 193 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨107, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (502 - 107) = 593 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨109, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (504 - 109) = 593 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨181, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (506 - 181) = 523 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨113, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (508 - 113) = 593 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨127, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (510 - 127) = 383 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨139, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (512 - 139) = 373 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨131, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (514 - 131) = 383 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨127, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (516 - 127) = 983 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨127, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (518 - 127) = 193 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨131, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (520 - 131) = 983 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨127, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (522 - 127) = 593 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨151, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (524 - 151) = 373 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨131, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (526 - 131) = 593 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨137, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (528 - 137) = 193 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨139, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (530 - 139) = 193 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨137, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (532 - 137) = 593 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨139, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (534 - 139) = 593 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨163, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (536 - 163) = 373 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨149, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (538 - 149) = 983 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨149, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (540 - 149) = 193 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨151, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (542 - 151) = 193 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨149, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (544 - 149) = 593 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨151, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (546 - 151) = 593 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨157, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (548 - 157) = 193 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨167, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (550 - 167) = 383 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨157, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (552 - 157) = 593 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨163, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (554 - 163) = 193 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨167, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (556 - 167) = 983 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨163, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (558 - 163) = 593 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨199, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (560 - 199) = 163 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨167, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (562 - 167) = 593 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨173, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (564 - 173) = 193 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨193, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (566 - 193) = 373 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨173, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (568 - 173) = 593 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨179, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (570 - 179) = 193 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨181, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (572 - 181) = 193 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨179, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (574 - 179) = 593 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨181, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (576 - 181) = 593 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨241, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (578 - 241) = 733 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨191, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (580 - 191) = 983 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨191, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (582 - 191) = 193 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨193, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (584 - 193) = 193 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨191, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (586 - 191) = 593 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨193, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (588 - 193) = 593 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨199, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (590 - 199) = 193 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨197, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (592 - 197) = 593 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨199, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (594 - 199) = 593 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨223, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (596 - 223) = 373 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨227, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (598 - 227) = 173 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨211, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (600 - 211) = 983 by decide]; norm_num⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C601 : ∀ n : ℕ, 601 ≤ n → n ≤ 1100 → Even n → 
    ∃ p, OMA.S_oeis_a393460.IsWitness n p := by
  intro n h1 h2 x0
  interval_cases n
  · exact absurd x0 (by decide)
  · exact ⟨211, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (602 - 211) = 193 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨227, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (604 - 227) = 773 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨211, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (606 - 211) = 593 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨271, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (608 - 271) = 733 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨227, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (610 - 227) = 383 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨223, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (612 - 223) = 983 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨223, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (614 - 223) = 193 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨227, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (616 - 227) = 983 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨223, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (618 - 223) = 593 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨229, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (620 - 229) = 193 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨227, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (622 - 227) = 593 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨229, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (624 - 229) = 593 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨313, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (626 - 313) = 313 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨233, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (628 - 233) = 593 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨239, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (630 - 239) = 193 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨241, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (632 - 241) = 193 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨239, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (634 - 239) = 593 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨241, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (636 - 241) = 593 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨277, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (638 - 277) = 163 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨251, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (640 - 251) = 983 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨251, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (642 - 251) = 193 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨271, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (644 - 271) = 373 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨251, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (646 - 251) = 593 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨257, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (648 - 257) = 193 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨277, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (650 - 277) = 373 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨257, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (652 - 257) = 593 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨263, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (654 - 263) = 193 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨283, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (656 - 283) = 373 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨263, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (658 - 263) = 593 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨269, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (660 - 269) = 193 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨271, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (662 - 271) = 193 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨269, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (664 - 269) = 593 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨271, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (666 - 271) = 593 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨277, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (668 - 277) = 193 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨281, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (670 - 281) = 983 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨277, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (672 - 277) = 593 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨283, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (674 - 283) = 193 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨281, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (676 - 281) = 593 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨283, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (678 - 283) = 593 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨307, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (680 - 307) = 373 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨293, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (682 - 293) = 983 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨293, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (684 - 293) = 193 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨313, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (686 - 313) = 373 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨293, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (688 - 293) = 593 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨307, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (690 - 307) = 383 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨331, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (692 - 331) = 163 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨311, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (694 - 311) = 383 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨307, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (696 - 307) = 983 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨307, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (698 - 307) = 193 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨311, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (700 - 311) = 983 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨307, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (702 - 307) = 593 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (704 - 3) = 107 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (706 - 3) = 307 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (708 - 2) = 607 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (710 - 7) = 307 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (712 - 3) = 907 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (714 - 5) = 907 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (716 - 3) = 317 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (718 - 2) = 617 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (720 - 7) = 317 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (722 - 13) = 907 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (724 - 2) = 227 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (726 - 5) = 127 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (728 - 7) = 127 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (730 - 2) = 827 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (732 - 5) = 727 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (734 - 3) = 137 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (736 - 3) = 337 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (738 - 5) = 337 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (740 - 7) = 337 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (742 - 3) = 937 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (744 - 5) = 937 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (746 - 3) = 347 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (748 - 2) = 647 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (750 - 5) = 547 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (752 - 3) = 947 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (754 - 2) = 257 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (756 - 2) = 457 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (758 - 3) = 557 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (760 - 2) = 857 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (762 - 5) = 757 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (764 - 3) = 167 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (766 - 2) = 467 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (768 - 5) = 367 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (770 - 7) = 367 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (772 - 3) = 967 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (774 - 2) = 277 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (776 - 7) = 967 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (778 - 2) = 677 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (780 - 2) = 877 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (782 - 3) = 977 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (784 - 5) = 977 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (786 - 2) = 487 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (788 - 3) = 587 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (790 - 2) = 887 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (792 - 5) = 787 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (794 - 3) = 197 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (796 - 3) = 397 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (798 - 5) = 397 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (800 - 3) = 797 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (802 - 3) = 997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (804 - 5) = 997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (806 - 7) = 997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (808 - 11) = 797 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (810 - 11) = 997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (812 - 13) = 997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (814 - 17) = 797 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (816 - 17) = 997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (818 - 19) = 997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (820 - 23) = 797 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (822 - 23) = 997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (824 - 31) = 397 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (826 - 29) = 797 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (828 - 29) = 997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (830 - 31) = 997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (832 - 41) = 197 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (834 - 37) = 797 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (836 - 37) = 997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (838 - 41) = 797 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (840 - 41) = 997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨43, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (842 - 43) = 997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨47, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (844 - 47) = 797 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨47, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (846 - 47) = 997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨61, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (848 - 61) = 787 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨53, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (850 - 53) = 797 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨53, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (852 - 53) = 997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨61, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (854 - 61) = 397 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨59, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (856 - 59) = 797 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨59, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (858 - 59) = 997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨61, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (860 - 61) = 997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨71, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (862 - 71) = 197 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨67, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (864 - 67) = 797 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨67, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (866 - 67) = 997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨71, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (868 - 71) = 797 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨71, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (870 - 71) = 997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨73, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (872 - 73) = 997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨83, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (874 - 83) = 197 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨79, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (876 - 79) = 797 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨79, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (878 - 79) = 997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨83, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (880 - 83) = 797 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨83, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (882 - 83) = 997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨97, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (884 - 97) = 787 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨89, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (886 - 89) = 797 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨89, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (888 - 89) = 997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨97, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (890 - 97) = 397 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨101, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (892 - 101) = 197 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨97, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (894 - 97) = 797 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨97, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (896 - 97) = 997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨101, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (898 - 101) = 797 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨101, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (900 - 101) = 997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨103, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (902 - 103) = 997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (904 - 3) = 109 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (906 - 2) = 409 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (908 - 3) = 509 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (910 - 2) = 809 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (912 - 5) = 709 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (914 - 7) = 709 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (916 - 2) = 419 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (918 - 2) = 619 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (920 - 3) = 719 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (922 - 3) = 919 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (924 - 2) = 229 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (926 - 7) = 919 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (928 - 11) = 719 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (930 - 2) = 829 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (932 - 3) = 929 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (934 - 2) = 239 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (936 - 2) = 439 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (938 - 7) = 139 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (940 - 2) = 839 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (942 - 5) = 739 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (944 - 3) = 149 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (946 - 2) = 449 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (948 - 5) = 349 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (950 - 7) = 349 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (952 - 11) = 149 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (954 - 11) = 349 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (956 - 3) = 359 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (958 - 2) = 659 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (960 - 2) = 859 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (962 - 19) = 349 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (964 - 2) = 269 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (966 - 13) = 359 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (968 - 3) = 569 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (970 - 3) = 769 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (972 - 5) = 769 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (974 - 3) = 179 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (976 - 2) = 479 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (978 - 5) = 379 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (980 - 7) = 379 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (982 - 11) = 179 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (984 - 11) = 379 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (986 - 3) = 389 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (988 - 5) = 389 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (990 - 7) = 389 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (992 - 19) = 379 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (994 - 3) = 199 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (996 - 2) = 499 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (998 - 3) = 599 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1000 - 5) = 599 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1002 - 7) = 599 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1004 - 13) = 199 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1006 - 2) = 4001 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1008 - 5) = 3001 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1010 - 3) = 7001 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1012 - 3) = 9001 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1014 - 5) = 9001 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1016 - 7) = 9001 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1018 - 2) = 6101 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1020 - 2) = 8101 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1022 - 7) = 5101 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1024 - 3) = 1201 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1026 - 2) = 4201 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1028 - 7) = 1201 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1030 - 23) = 7001 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1032 - 11) = 1201 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1034 - 3) = 1301 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1036 - 3) = 3301 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1038 - 2) = 6301 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1040 - 7) = 3301 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1042 - 11) = 1301 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1044 - 11) = 3301 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1046 - 13) = 3301 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1048 - 17) = 1301 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1050 - 17) = 3301 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1052 - 19) = 3301 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1054 - 23) = 1301 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1056 - 23) = 3301 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1058 - 3) = 5501 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1060 - 2) = 8501 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1062 - 7) = 5501 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1064 - 3) = 1601 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1066 - 5) = 1601 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1068 - 7) = 1601 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1070 - 37) = 3301 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1072 - 3) = 9601 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1074 - 5) = 9601 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1076 - 3) = 3701 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1078 - 2) = 6701 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1080 - 5) = 5701 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1082 - 7) = 5701 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1084 - 2) = 2801 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1086 - 2) = 4801 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1088 - 3) = 5801 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1090 - 5) = 5801 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1092 - 7) = 5801 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1094 - 3) = 1901 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1096 - 5) = 1901 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1098 - 7) = 1901 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1100 - 3) = 7901 by decide]; norm_num⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C1101 : ∀ n : ℕ, 1101 ≤ n → n ≤ 1600 → Even n → 
    ∃ p, OMA.S_oeis_a393460.IsWitness n p := by
  intro n h1 h2 x0
  interval_cases n
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1102 - 3) = 9901 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1104 - 2) = 2011 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1106 - 3) = 3011 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1108 - 2) = 6011 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1110 - 2) = 8011 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1112 - 3) = 9011 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1114 - 2) = 2111 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1116 - 2) = 4111 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1118 - 13) = 5011 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1120 - 2) = 8111 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1122 - 13) = 9011 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1124 - 19) = 5011 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1126 - 2) = 4211 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1128 - 2) = 6211 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1130 - 3) = 7211 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1132 - 5) = 7211 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1134 - 2) = 2311 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1136 - 31) = 5011 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1138 - 2) = 6311 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1140 - 2) = 8311 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1142 - 3) = 9311 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1144 - 2) = 2411 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1146 - 7) = 9311 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨43, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1148 - 43) = 5011 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1150 - 3) = 7411 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1152 - 5) = 7411 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1154 - 3) = 1511 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1156 - 3) = 3511 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1158 - 5) = 3511 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1160 - 7) = 3511 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1162 - 3) = 9511 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1164 - 5) = 9511 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1166 - 7) = 9511 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1168 - 17) = 1511 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1170 - 11) = 9511 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1172 - 13) = 9511 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1174 - 2) = 2711 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1176 - 17) = 9511 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1178 - 3) = 5711 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1180 - 5) = 5711 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1182 - 7) = 5711 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1184 - 3) = 1811 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1186 - 5) = 1811 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1188 - 7) = 1811 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1190 - 31) = 9511 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1192 - 3) = 9811 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1194 - 5) = 9811 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1196 - 3) = 3911 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1198 - 2) = 6911 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1200 - 7) = 3911 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1202 - 13) = 9811 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1204 - 3) = 1021 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1206 - 2) = 4021 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1208 - 3) = 5021 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1210 - 5) = 5021 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1212 - 7) = 5021 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1214 - 13) = 1021 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1216 - 3) = 3121 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1218 - 2) = 6121 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1220 - 3) = 7121 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1222 - 5) = 7121 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1224 - 2) = 2221 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1226 - 3) = 3221 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1228 - 2) = 6221 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1230 - 2) = 8221 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1232 - 3) = 9221 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1234 - 3) = 1321 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1236 - 5) = 1321 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1238 - 7) = 1321 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1240 - 3) = 7321 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1242 - 5) = 7321 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1244 - 7) = 7321 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1246 - 2) = 4421 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1248 - 2) = 6421 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1250 - 13) = 7321 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1252 - 3) = 9421 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1254 - 2) = 2521 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1256 - 7) = 9421 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1258 - 2) = 6521 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1260 - 2) = 8521 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1262 - 3) = 9521 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1264 - 2) = 2621 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1266 - 2) = 4621 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1268 - 7) = 1621 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1270 - 3) = 7621 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1272 - 5) = 7621 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1274 - 3) = 1721 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1276 - 2) = 4721 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1278 - 7) = 1721 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1280 - 13) = 7621 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1282 - 3) = 9721 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1284 - 5) = 9721 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1286 - 3) = 3821 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1288 - 3) = 5821 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1290 - 2) = 8821 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1292 - 7) = 5821 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1294 - 11) = 3821 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1296 - 11) = 5821 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1298 - 13) = 5821 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1300 - 17) = 3821 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1302 - 17) = 5821 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1304 - 3) = 1031 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1306 - 5) = 1031 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1308 - 7) = 1031 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1310 - 31) = 9721 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1312 - 11) = 1031 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1314 - 2) = 2131 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1316 - 31) = 5821 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1318 - 2) = 6131 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1320 - 19) = 1031 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1322 - 37) = 5821 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1324 - 3) = 1231 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1326 - 2) = 4231 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1328 - 3) = 5231 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1330 - 2) = 8231 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1332 - 7) = 5231 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1334 - 13) = 1231 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1336 - 3) = 3331 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1338 - 5) = 3331 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1340 - 3) = 7331 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1342 - 5) = 7331 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1344 - 7) = 7331 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1346 - 13) = 3331 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1348 - 3) = 5431 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1350 - 2) = 8431 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1352 - 3) = 9431 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1354 - 2) = 2531 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1356 - 5) = 1531 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1358 - 3) = 5531 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1360 - 5) = 5531 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1362 - 7) = 5531 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1364 - 13) = 1531 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1366 - 3) = 3631 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1368 - 5) = 3631 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1370 - 7) = 3631 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1372 - 3) = 9631 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1374 - 2) = 2731 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1376 - 7) = 9631 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1378 - 23) = 5531 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1380 - 2) = 8731 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1382 - 13) = 9631 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1384 - 3) = 1831 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1386 - 2) = 4831 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1388 - 7) = 1831 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1390 - 2) = 8831 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1392 - 11) = 1831 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1394 - 3) = 1931 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1396 - 2) = 4931 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1398 - 5) = 3931 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1400 - 7) = 3931 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1402 - 3) = 9931 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1404 - 5) = 9931 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1406 - 3) = 3041 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1408 - 5) = 3041 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1410 - 7) = 3041 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1412 - 3) = 9041 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1414 - 2) = 2141 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1416 - 7) = 9041 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1418 - 19) = 9931 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1420 - 11) = 9041 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1422 - 13) = 9041 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1424 - 31) = 3931 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1426 - 2) = 4241 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1428 - 19) = 9041 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1430 - 31) = 9931 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1432 - 3) = 9241 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1434 - 2) = 2341 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1436 - 7) = 9241 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1438 - 29) = 9041 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1440 - 11) = 9241 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1442 - 3) = 9341 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1444 - 2) = 2441 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1446 - 2) = 4441 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1448 - 3) = 5441 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1450 - 5) = 5441 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1452 - 7) = 5441 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨61, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1454 - 61) = 3931 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1456 - 3) = 3541 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1458 - 5) = 3541 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1460 - 3) = 7541 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1462 - 5) = 7541 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1464 - 7) = 7541 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1466 - 13) = 3541 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1468 - 3) = 5641 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1470 - 2) = 8641 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1472 - 7) = 5641 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1474 - 2) = 2741 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1476 - 5) = 1741 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1478 - 3) = 5741 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1480 - 2) = 8741 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1482 - 5) = 7741 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1484 - 7) = 7741 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1486 - 11) = 5741 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1488 - 2) = 6841 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1490 - 3) = 7841 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1492 - 5) = 7841 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1494 - 7) = 7841 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1496 - 19) = 7741 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1498 - 11) = 7841 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1500 - 2) = 8941 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1502 - 3) = 9941 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1504 - 3) = 1051 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1506 - 2) = 4051 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1508 - 3) = 5051 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1510 - 5) = 5051 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1512 - 7) = 5051 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1514 - 3) = 1151 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1516 - 5) = 1151 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1518 - 2) = 6151 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1520 - 3) = 7151 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1522 - 3) = 9151 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1524 - 2) = 2251 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1526 - 3) = 3251 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1528 - 5) = 3251 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1530 - 7) = 3251 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1532 - 13) = 9151 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1534 - 2) = 2351 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1536 - 13) = 3251 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1538 - 3) = 5351 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1540 - 3) = 7351 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1542 - 5) = 7351 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1544 - 3) = 1451 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1546 - 2) = 4451 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1548 - 2) = 6451 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1550 - 3) = 7451 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1552 - 5) = 7451 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1554 - 2) = 2551 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1556 - 19) = 7351 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1558 - 2) = 6551 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1560 - 13) = 7451 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1562 - 3) = 9551 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1564 - 5) = 9551 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1566 - 2) = 4651 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1568 - 3) = 5651 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1570 - 5) = 5651 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1572 - 7) = 5651 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1574 - 37) = 7351 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1576 - 2) = 4751 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1578 - 13) = 5651 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨43, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1580 - 43) = 7351 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1582 - 17) = 5651 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1584 - 2) = 2851 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1586 - 3) = 3851 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1588 - 3) = 5851 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1590 - 5) = 5851 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1592 - 3) = 9851 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1594 - 3) = 1951 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1596 - 2) = 4951 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1598 - 7) = 1951 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1600 - 2) = 8951 by decide]; norm_num⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C1601 : ∀ n : ℕ, 1601 ≤ n → n ≤ 2100 → Even n → 
    ∃ p, OMA.S_oeis_a393460.IsWitness n p := by
  intro n h1 h2 x0
  interval_cases n
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1602 - 5) = 7951 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1604 - 3) = 1061 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1606 - 3) = 3061 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1608 - 5) = 3061 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1610 - 7) = 3061 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1612 - 11) = 1061 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1614 - 2) = 2161 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1616 - 13) = 3061 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1618 - 17) = 1061 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1620 - 2) = 8161 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1622 - 3) = 9161 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1624 - 5) = 9161 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1626 - 2) = 4261 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1628 - 3) = 5261 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1630 - 5) = 5261 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1632 - 7) = 5261 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1634 - 3) = 1361 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1636 - 3) = 3361 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1638 - 2) = 6361 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1640 - 7) = 3361 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1642 - 11) = 1361 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1644 - 11) = 3361 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1646 - 3) = 3461 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1648 - 5) = 3461 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1650 - 2) = 8461 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1652 - 3) = 9461 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1654 - 5) = 9461 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1656 - 2) = 4561 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨61, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1658 - 61) = 7951 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1660 - 3) = 7561 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1662 - 5) = 7561 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1664 - 7) = 7561 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1666 - 17) = 9461 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1668 - 2) = 6661 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1670 - 13) = 7561 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1672 - 3) = 9661 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1674 - 5) = 9661 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1676 - 3) = 3761 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1678 - 2) = 6761 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1680 - 2) = 8761 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1682 - 13) = 9661 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1684 - 2) = 2861 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1686 - 2) = 4861 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1688 - 3) = 5861 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1690 - 2) = 8861 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1692 - 7) = 5861 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1694 - 13) = 1861 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1696 - 11) = 5861 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1698 - 2) = 6961 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1700 - 19) = 1861 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1702 - 17) = 5861 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1704 - 19) = 5861 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1706 - 37) = 9661 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1708 - 23) = 5861 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1710 - 29) = 1861 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1712 - 31) = 1861 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1714 - 3) = 1171 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1716 - 5) = 1171 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1718 - 3) = 5171 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1720 - 2) = 8171 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1722 - 7) = 5171 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1724 - 13) = 1171 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1726 - 2) = 4271 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1728 - 2) = 6271 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1730 - 7) = 3271 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1732 - 17) = 5171 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1734 - 2) = 2371 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1736 - 3) = 3371 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1738 - 5) = 3371 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1740 - 7) = 3371 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1742 - 3) = 9371 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1744 - 3) = 1471 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1746 - 5) = 1471 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1748 - 3) = 5471 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1750 - 5) = 5471 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1752 - 7) = 5471 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1754 - 3) = 1571 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1756 - 3) = 3571 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1758 - 2) = 6571 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1760 - 7) = 3571 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1762 - 11) = 1571 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1764 - 2) = 2671 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1766 - 3) = 3671 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1768 - 5) = 3671 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1770 - 7) = 3671 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1772 - 19) = 3571 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1774 - 11) = 3671 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1776 - 13) = 3671 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1778 - 37) = 1471 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1780 - 17) = 3671 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1782 - 19) = 3671 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1784 - 3) = 1871 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1786 - 2) = 4871 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1788 - 2) = 6871 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1790 - 37) = 3571 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1792 - 3) = 9871 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1794 - 2) = 2971 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1796 - 7) = 9871 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1798 - 2) = 6971 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1800 - 2) = 8971 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1802 - 13) = 9871 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1804 - 2) = 2081 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1806 - 17) = 9871 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1808 - 3) = 5081 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1810 - 2) = 8081 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1812 - 7) = 5081 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1814 - 3) = 1181 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1816 - 3) = 3181 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1818 - 5) = 3181 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1820 - 7) = 3181 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1822 - 3) = 9181 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1824 - 2) = 2281 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1826 - 7) = 9181 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1828 - 3) = 5281 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1830 - 5) = 5281 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1832 - 3) = 9281 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1834 - 2) = 2381 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1836 - 5) = 1381 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1838 - 3) = 5381 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1840 - 5) = 5381 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1842 - 7) = 5381 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1844 - 3) = 1481 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1846 - 2) = 4481 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1848 - 2) = 6481 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1850 - 3) = 7481 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1852 - 5) = 7481 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1854 - 7) = 7481 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1856 - 3) = 3581 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1858 - 2) = 6581 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1860 - 2) = 8581 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1862 - 7) = 5581 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1864 - 11) = 3581 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1866 - 11) = 5581 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1868 - 13) = 5581 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1870 - 2) = 8681 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1872 - 5) = 7681 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1874 - 7) = 7681 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1876 - 23) = 3581 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1878 - 2) = 6781 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1880 - 13) = 7681 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1882 - 3) = 9781 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1884 - 5) = 9781 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1886 - 3) = 3881 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1888 - 3) = 5881 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1890 - 5) = 5881 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1892 - 7) = 5881 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1894 - 11) = 3881 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1896 - 11) = 5881 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1898 - 3) = 5981 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1900 - 5) = 5981 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1902 - 7) = 5981 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1904 - 3) = 1091 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1906 - 2) = 4091 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1908 - 2) = 6091 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1910 - 31) = 9781 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1912 - 3) = 9091 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1914 - 5) = 9091 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1916 - 3) = 3191 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1918 - 5) = 3191 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1920 - 2) = 8191 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1922 - 13) = 9091 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1924 - 3) = 1291 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1926 - 5) = 1291 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1928 - 7) = 1291 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1930 - 2) = 8291 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1932 - 11) = 1291 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1934 - 13) = 1291 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1936 - 2) = 4391 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1938 - 5) = 3391 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1940 - 7) = 3391 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1942 - 3) = 9391 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1944 - 5) = 9391 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1946 - 3) = 3491 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1948 - 2) = 6491 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1950 - 7) = 3491 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1952 - 3) = 9491 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1954 - 2) = 2591 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1956 - 2) = 4591 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1958 - 3) = 5591 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1960 - 3) = 7591 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1962 - 5) = 7591 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1964 - 7) = 7591 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1966 - 2) = 4691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1968 - 2) = 6691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1970 - 3) = 7691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1972 - 5) = 7691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1974 - 2) = 2791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1976 - 13) = 3691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1978 - 2) = 6791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1980 - 5) = 5791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1982 - 3) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1984 - 5) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1986 - 7) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1988 - 13) = 5791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1990 - 11) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1992 - 13) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1994 - 19) = 5791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1996 - 17) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1998 - 2) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2000 - 37) = 3691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2002 - 23) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2004 - 29) = 5791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2006 - 31) = 5791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2008 - 29) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2010 - 31) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2012 - 37) = 5791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨47, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2014 - 47) = 7691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2016 - 37) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨43, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2018 - 43) = 5791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2020 - 41) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨43, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2022 - 43) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨61, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2024 - 61) = 3691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨47, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2026 - 47) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨53, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2028 - 53) = 5791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨67, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2030 - 67) = 3691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨53, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2032 - 53) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨59, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2034 - 59) = 5791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨61, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2036 - 61) = 5791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨59, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2038 - 59) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨61, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2040 - 61) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨67, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2042 - 67) = 5791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨89, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2044 - 89) = 5591 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨67, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2046 - 67) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨73, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2048 - 73) = 5791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨71, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2050 - 71) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨73, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2052 - 73) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨79, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2054 - 79) = 5791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨89, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2056 - 89) = 7691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨79, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2058 - 79) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨97, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2060 - 97) = 3691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨83, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2062 - 83) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨89, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2064 - 89) = 5791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨103, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2066 - 103) = 3691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨89, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2068 - 89) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨103, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2070 - 103) = 7691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨97, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2072 - 97) = 5791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨107, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2074 - 107) = 7691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨97, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2076 - 97) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨103, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2078 - 103) = 5791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨101, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2080 - 101) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨103, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2082 - 103) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨109, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2084 - 109) = 5791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨107, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2086 - 107) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨109, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2088 - 109) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨127, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2090 - 127) = 3691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨113, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2092 - 113) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨127, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2094 - 127) = 7691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨139, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2096 - 139) = 7591 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨131, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2098 - 131) = 7691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨137, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2100 - 137) = 3691 by decide]; norm_num⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C2101 : ∀ n : ℕ, 2101 ≤ n → n ≤ 2600 → Even n → 
    ∃ p, OMA.S_oeis_a393460.IsWitness n p := by
  intro n h1 h2 x0
  interval_cases n
  · exact absurd x0 (by decide)
  · exact ⟨127, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2102 - 127) = 5791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨137, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2104 - 137) = 7691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨127, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2106 - 127) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨151, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2108 - 151) = 7591 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨131, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2110 - 131) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨137, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2112 - 137) = 5791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨139, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2114 - 139) = 5791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨137, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2116 - 137) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨139, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2118 - 139) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨157, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2120 - 157) = 3691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨167, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2122 - 167) = 5591 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨149, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2124 - 149) = 5791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨151, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2126 - 151) = 5791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨149, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2128 - 149) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨151, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2130 - 151) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨157, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2132 - 157) = 5791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨167, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2134 - 167) = 7691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨157, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2136 - 157) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨163, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2138 - 163) = 5791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨173, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2140 - 173) = 7691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨163, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2142 - 163) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨181, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2144 - 181) = 3691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨167, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2146 - 167) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨173, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2148 - 173) = 5791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨193, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2150 - 193) = 7591 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨173, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2152 - 173) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨179, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2154 - 179) = 5791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨181, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2156 - 181) = 5791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨179, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2158 - 179) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨181, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2160 - 181) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨199, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2162 - 199) = 3691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨197, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2164 - 197) = 7691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨191, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2166 - 191) = 5791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨193, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2168 - 193) = 5791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨191, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2170 - 191) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨193, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2172 - 193) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨199, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2174 - 199) = 5791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨197, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2176 - 197) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨199, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2178 - 199) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨223, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2180 - 223) = 7591 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨227, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2182 - 227) = 5591 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨227, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2184 - 227) = 7591 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨211, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2186 - 211) = 5791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨233, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2188 - 233) = 5591 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨211, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2190 - 211) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨229, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2192 - 229) = 3691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨227, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2194 - 227) = 7691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨229, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2196 - 229) = 7691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨223, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2198 - 223) = 5791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨233, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2200 - 233) = 7691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨223, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2202 - 223) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨229, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2204 - 229) = 5791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨227, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2206 - 227) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨229, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2208 - 229) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨271, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2210 - 271) = 9391 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨233, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2212 - 233) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨239, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2214 - 239) = 5791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨241, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2216 - 241) = 5791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨239, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2218 - 239) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨241, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2220 - 241) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨283, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2222 - 283) = 9391 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨257, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2224 - 257) = 7691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨251, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2226 - 251) = 5791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨271, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2228 - 271) = 7591 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨251, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2230 - 251) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨257, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2232 - 257) = 5791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨271, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2234 - 271) = 3691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨257, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2236 - 257) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨263, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2238 - 263) = 5791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨277, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2240 - 277) = 3691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨263, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2242 - 263) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨269, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2244 - 269) = 5791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨271, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2246 - 271) = 5791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨269, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2248 - 269) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨271, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2250 - 271) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨277, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2252 - 277) = 5791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨311, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2254 - 311) = 3491 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨277, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2256 - 277) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨283, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2258 - 283) = 5791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨281, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2260 - 281) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨283, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2262 - 283) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨307, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2264 - 307) = 7591 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨311, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2266 - 311) = 5591 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨293, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2268 - 293) = 5791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨307, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2270 - 307) = 3691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨293, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2272 - 293) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨307, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2274 - 307) = 7691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨313, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2276 - 313) = 3691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨311, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2278 - 311) = 7691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨313, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2280 - 313) = 7691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨307, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2282 - 307) = 5791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨317, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2284 - 317) = 7691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨307, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2286 - 307) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨313, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2288 - 313) = 5791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨311, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2290 - 311) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨313, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2292 - 313) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨331, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2294 - 331) = 3691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨317, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2296 - 317) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨331, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2298 - 331) = 7691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨337, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2300 - 337) = 3691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨347, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2302 - 347) = 5591 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨337, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2304 - 337) = 7691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨331, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2306 - 331) = 5791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨353, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2308 - 353) = 5591 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨331, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2310 - 331) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨337, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2312 - 337) = 5791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨347, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2314 - 347) = 7691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨337, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2316 - 337) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨379, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2318 - 379) = 9391 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨353, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2320 - 353) = 7691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨347, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2322 - 347) = 5791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨349, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2324 - 349) = 5791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨347, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2326 - 347) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨349, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2328 - 349) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨367, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2330 - 367) = 3691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨353, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2332 - 353) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨359, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2334 - 359) = 5791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨373, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2336 - 373) = 3691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨359, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2338 - 359) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨373, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2340 - 373) = 7691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨367, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2342 - 367) = 5791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨389, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2344 - 389) = 5591 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨367, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2346 - 367) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨373, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2348 - 373) = 5791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨383, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2350 - 383) = 7691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨373, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2352 - 373) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨379, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2354 - 379) = 5791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨389, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2356 - 389) = 7691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨379, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2358 - 379) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨397, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2360 - 397) = 3691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨383, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2362 - 383) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨389, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2364 - 389) = 5791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨409, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2366 - 409) = 7591 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨389, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2368 - 389) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨421, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2370 - 421) = 9491 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨397, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2372 - 397) = 5791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨419, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2374 - 419) = 5591 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨397, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2376 - 397) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨421, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2378 - 421) = 7591 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨401, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2380 - 401) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨419, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2382 - 419) = 3691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨409, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2384 - 409) = 5791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨419, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2386 - 419) = 7691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨409, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2388 - 409) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨433, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2390 - 433) = 7591 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨443, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2392 - 443) = 9491 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨419, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2394 - 419) = 5791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨421, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2396 - 421) = 5791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨419, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2398 - 419) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨421, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2400 - 421) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨439, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2402 - 439) = 3691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨449, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2404 - 449) = 5591 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨431, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2406 - 431) = 5791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨433, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2408 - 433) = 5791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨431, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2410 - 431) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨433, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2412 - 433) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨439, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2414 - 439) = 5791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨449, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2416 - 449) = 7691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨439, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2418 - 439) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨457, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2420 - 457) = 3691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨443, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2422 - 443) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨449, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2424 - 449) = 5791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨463, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2426 - 463) = 3691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨449, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2428 - 449) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨463, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2430 - 463) = 7691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨457, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2432 - 457) = 5791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨467, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2434 - 467) = 7691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨457, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2436 - 457) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨463, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2438 - 463) = 5791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨461, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2440 - 461) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨463, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2442 - 463) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨487, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2444 - 487) = 7591 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨467, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2446 - 467) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨491, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2448 - 491) = 7591 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨487, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2450 - 487) = 3691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨503, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2452 - 503) = 9491 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨479, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2454 - 479) = 5791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨499, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2456 - 499) = 7591 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨479, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2458 - 479) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨503, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2460 - 503) = 7591 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨487, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2462 - 487) = 5791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨509, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2464 - 509) = 5591 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨487, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2466 - 487) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨547, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2468 - 547) = 1291 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨491, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2470 - 491) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨509, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2472 - 509) = 3691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨499, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2474 - 499) = 5791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨509, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2476 - 509) = 7691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨499, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2478 - 499) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨523, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2480 - 523) = 7591 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨503, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2482 - 503) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨509, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2484 - 509) = 5791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨523, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2486 - 523) = 3691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨509, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2488 - 509) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨523, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2490 - 523) = 7691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨571, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2492 - 571) = 1291 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨593, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2494 - 593) = 1091 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨521, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2496 - 521) = 5791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨523, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2498 - 523) = 5791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨521, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2500 - 521) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨523, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2502 - 523) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨541, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2504 - 541) = 3691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨557, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2506 - 557) = 9491 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨541, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2508 - 541) = 7691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨547, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2510 - 547) = 3691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨557, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2512 - 557) = 5591 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨547, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2514 - 547) = 7691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨541, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2516 - 541) = 5791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨563, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2518 - 563) = 5591 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨541, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2520 - 541) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨547, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2522 - 547) = 5791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨557, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2524 - 557) = 7691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨547, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2526 - 547) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨571, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2528 - 571) = 7591 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨563, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2530 - 563) = 7691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨557, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2532 - 557) = 5791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨571, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2534 - 571) = 3691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨557, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2536 - 557) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨563, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2538 - 563) = 5791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨577, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2540 - 577) = 3691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨563, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2542 - 563) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨569, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2544 - 569) = 5791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨571, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2546 - 571) = 5791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨569, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2548 - 569) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨571, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2550 - 571) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨577, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2552 - 577) = 5791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨587, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2554 - 587) = 7691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨577, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2556 - 577) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨601, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2558 - 601) = 7591 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨593, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2560 - 593) = 7691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨587, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2562 - 587) = 5791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨601, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2564 - 601) = 3691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨587, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2566 - 587) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨593, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2568 - 593) = 5791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨607, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2570 - 607) = 3691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨593, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2572 - 593) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨599, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2574 - 599) = 5791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨601, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2576 - 601) = 5791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨599, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2578 - 599) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨601, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2580 - 601) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨607, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2582 - 607) = 5791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨617, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2584 - 617) = 7691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨607, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2586 - 607) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨613, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2588 - 613) = 5791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨641, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2590 - 641) = 9491 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨613, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2592 - 613) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨619, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2594 - 619) = 5791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨617, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2596 - 617) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨619, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2598 - 619) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨643, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2600 - 643) = 7591 by decide]; norm_num⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C2601 : ∀ n : ℕ, 2601 ≤ n → n ≤ 3000 → Even n → 
    ∃ p, OMA.S_oeis_a393460.IsWitness n p := by
  intro n h1 h2 x0
  interval_cases n
  · exact absurd x0 (by decide)
  · exact ⟨647, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2602 - 647) = 5591 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨641, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2604 - 641) = 3691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨631, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2606 - 631) = 5791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨641, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2608 - 641) = 7691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨631, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2610 - 631) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨673, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2612 - 673) = 9391 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨647, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2614 - 647) = 7691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨641, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2616 - 641) = 5791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨643, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2618 - 643) = 5791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨641, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2620 - 641) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨643, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2622 - 643) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨661, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2624 - 661) = 3691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨647, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2626 - 647) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨653, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2628 - 653) = 5791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨673, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2630 - 673) = 7591 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨653, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2632 - 653) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨659, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2634 - 659) = 5791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨661, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2636 - 661) = 5791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨659, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2638 - 659) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨661, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2640 - 661) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨709, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2642 - 709) = 3391 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨677, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2644 - 677) = 7691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨683, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2646 - 683) = 3691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨673, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2648 - 673) = 5791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨683, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2650 - 683) = 7691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨673, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2652 - 673) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨691, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2654 - 691) = 3691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨677, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2656 - 677) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨683, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2658 - 683) = 5791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨727, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2660 - 727) = 3391 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨683, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2662 - 683) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨701, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2664 - 701) = 3691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨691, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2666 - 691) = 5791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨701, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2668 - 701) = 7691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨691, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2670 - 691) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨709, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2672 - 709) = 3691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨719, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2674 - 719) = 5591 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨701, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2676 - 701) = 5791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨739, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2678 - 739) = 9391 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨701, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2680 - 701) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨719, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2682 - 719) = 3691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨709, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2684 - 709) = 5791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨719, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2686 - 719) = 7691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨709, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2688 - 709) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨727, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2690 - 727) = 3691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨743, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2692 - 743) = 9491 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨719, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2694 - 719) = 5791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨733, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2696 - 733) = 3691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨719, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2698 - 719) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨733, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2700 - 733) = 7691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨727, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2702 - 727) = 5791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨761, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2704 - 761) = 3491 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨727, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2706 - 727) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨733, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2708 - 733) = 5791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨743, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2710 - 743) = 7691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨733, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2712 - 733) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨739, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2714 - 739) = 5791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨761, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2716 - 761) = 5591 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨739, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2718 - 739) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨757, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2720 - 757) = 3691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨743, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2722 - 743) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨757, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2724 - 757) = 7691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨751, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2726 - 751) = 5791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨761, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2728 - 761) = 7691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨751, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2730 - 751) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨757, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2732 - 757) = 5791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨821, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2734 - 821) = 3191 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨757, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2736 - 757) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨829, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2738 - 829) = 9091 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨761, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2740 - 761) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨787, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2742 - 787) = 5591 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨769, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2744 - 769) = 5791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨797, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2746 - 797) = 9491 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨769, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2748 - 769) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨787, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2750 - 787) = 3691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨773, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2752 - 773) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨787, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2754 - 787) = 7691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨823, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2756 - 823) = 3391 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨809, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2758 - 809) = 9491 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨797, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2760 - 797) = 3691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨787, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2762 - 787) = 5791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨797, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2764 - 797) = 7691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨787, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2766 - 787) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨811, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2768 - 811) = 7591 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨821, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2770 - 821) = 9491 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨797, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2772 - 797) = 5791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨811, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2774 - 811) = 3691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨797, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2776 - 797) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨811, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2778 - 811) = 7691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨823, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2780 - 823) = 7591 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨827, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2782 - 827) = 5591 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨809, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2784 - 809) = 5791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨811, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2786 - 811) = 5791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨809, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2788 - 809) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨811, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2790 - 811) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨829, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2792 - 829) = 3691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨827, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2794 - 827) = 7691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨821, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2796 - 821) = 5791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨823, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2798 - 823) = 5791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨821, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2800 - 821) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨823, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2802 - 823) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨829, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2804 - 829) = 5791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨827, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2806 - 827) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨829, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2808 - 829) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨853, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2810 - 853) = 7591 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨857, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2812 - 857) = 5591 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨839, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2814 - 839) = 5791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨853, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2816 - 853) = 3691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨839, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2818 - 839) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨853, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2820 - 853) = 7691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨859, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2822 - 859) = 3691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨857, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2824 - 857) = 7691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨859, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2826 - 859) = 7691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨853, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2828 - 853) = 5791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨863, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2830 - 863) = 7691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨853, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2832 - 853) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨859, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2834 - 859) = 5791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨857, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2836 - 857) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨859, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2838 - 859) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨877, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2840 - 877) = 3691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨863, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2842 - 863) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨877, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2844 - 877) = 7691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨883, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2846 - 883) = 3691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨881, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2848 - 881) = 7691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨883, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2850 - 883) = 7691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨877, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2852 - 877) = 5791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨887, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2854 - 887) = 7691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨877, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2856 - 877) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨883, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2858 - 883) = 5791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨881, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2860 - 881) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨883, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2862 - 883) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨907, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2864 - 907) = 7591 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨887, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2866 - 887) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨911, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2868 - 911) = 7591 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨907, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2870 - 907) = 3691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨929, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2872 - 929) = 3491 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨907, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2874 - 907) = 7691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨919, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2876 - 919) = 7591 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨911, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2878 - 911) = 7691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨937, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2880 - 937) = 3491 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨907, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2882 - 907) = 5791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨929, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2884 - 929) = 5591 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨907, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2886 - 907) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨967, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2888 - 967) = 1291 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨911, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2890 - 911) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨929, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2892 - 929) = 3691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨919, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2894 - 919) = 5791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨929, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2896 - 929) = 7691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨919, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2898 - 919) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨937, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2900 - 937) = 3691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨947, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2902 - 947) = 5591 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨929, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2904 - 929) = 5791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨967, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2906 - 967) = 9391 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨929, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2908 - 929) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨947, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2910 - 947) = 3691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨937, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2912 - 937) = 5791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨947, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2914 - 947) = 7691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨937, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2916 - 937) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨997, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2918 - 997) = 1291 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨941, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2920 - 941) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨947, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2922 - 947) = 5791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨967, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2924 - 967) = 7591 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨947, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2926 - 947) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨953, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2928 - 953) = 5791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨967, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2930 - 967) = 3691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨953, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2932 - 953) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨967, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2934 - 967) = 7691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨997, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2936 - 997) = 9391 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨971, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2938 - 971) = 7691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨977, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2940 - 977) = 3691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨967, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2942 - 967) = 5791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨977, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2944 - 977) = 7691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨967, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2946 - 967) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨991, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2948 - 991) = 7591 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨971, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2950 - 971) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨977, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2952 - 977) = 5791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨991, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2954 - 991) = 3691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨977, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2956 - 977) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨983, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2958 - 983) = 5791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨997, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2960 - 997) = 3691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨983, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2962 - 983) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨997, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2964 - 997) = 7691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨991, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2966 - 991) = 5791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1013, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2968 - 1013) = 5591 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨991, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2970 - 991) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨997, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2972 - 997) = 5791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1019, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2974 - 1019) = 5591 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨997, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2976 - 997) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1021, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2978 - 1021) = 7591 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1013, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2980 - 1013) = 7691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1019, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2982 - 1019) = 3691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1009, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2984 - 1009) = 5791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1019, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2986 - 1019) = 7691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1009, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2988 - 1009) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1033, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2990 - 1033) = 7591 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1013, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2992 - 1013) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1019, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2994 - 1019) = 5791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1021, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2996 - 1021) = 5791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1019, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2998 - 1019) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1021, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3000 - 1021) = 9791 by decide]; norm_num⟩⟩

end OMA.Sol_oeis_a393460_R1_H1_R1_H1

open OMA.Sol_oeis_a393460_R1_H1_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a393460_R1_H1_R1.H1 := by
  intro n h1 h2 x0
  by_cases c101 : n ≤ 600
  · exact C101 n (by omega) c101 x0
  by_cases c601 : n ≤ 1100
  · exact C601 n (by omega) c601 x0
  by_cases c1101 : n ≤ 1600
  · exact C1101 n (by omega) c1101 x0
  by_cases c1601 : n ≤ 2100
  · exact C1601 n (by omega) c1601 x0
  by_cases c2101 : n ≤ 2600
  · exact C2101 n (by omega) c2101 x0
  exact C2601 n (by omega) h2 x0
