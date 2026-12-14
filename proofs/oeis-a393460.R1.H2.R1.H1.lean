import OMAReductions.R_oeis_a393460_R1_H2_R1
import Mathlib

namespace OMA.Sol_oeis_a393460_R1_H2_R1_H1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C101 : ∀ n : ℕ, 101 ≤ n → n ≤ 600 → Odd n → 
    ∃ p, OMA.S_oeis_a393460.IsWitness n p := by
  intro n h1 h2 x0
  interval_cases n
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (101 - 3) = 89 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (103 - 2) = 101 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (105 - 7) = 89 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (107 - 3) = 401 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (109 - 2) = 701 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (111 - 5) = 601 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (113 - 7) = 601 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (115 - 2) = 311 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (117 - 5) = 211 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (119 - 7) = 211 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (121 - 2) = 911 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (123 - 5) = 811 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (125 - 7) = 811 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (127 - 2) = 521 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (129 - 5) = 421 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (131 - 3) = 821 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (133 - 2) = 131 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (135 - 2) = 331 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (137 - 3) = 431 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (139 - 3) = 631 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (141 - 5) = 631 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (143 - 7) = 631 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (145 - 3) = 241 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (147 - 2) = 541 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (149 - 3) = 641 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (151 - 2) = 941 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (153 - 2) = 151 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (155 - 3) = 251 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (157 - 5) = 251 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (159 - 2) = 751 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (161 - 19) = 241 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (163 - 11) = 251 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (165 - 13) = 251 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (167 - 3) = 461 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (169 - 2) = 761 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (171 - 5) = 661 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (173 - 7) = 661 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (175 - 3) = 271 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (177 - 2) = 571 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (179 - 7) = 271 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (181 - 2) = 971 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (183 - 2) = 181 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (185 - 3) = 281 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (187 - 5) = 281 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (189 - 7) = 281 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (191 - 3) = 881 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (193 - 2) = 191 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (195 - 7) = 881 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (197 - 3) = 491 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (199 - 3) = 691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (201 - 2) = 991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (203 - 7) = 691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (205 - 11) = 491 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (207 - 11) = 691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (209 - 13) = 691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (211 - 17) = 491 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (213 - 17) = 691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (215 - 19) = 691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (217 - 23) = 491 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (219 - 23) = 691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨79, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (221 - 79) = 241 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (223 - 29) = 491 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (225 - 29) = 691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (227 - 31) = 691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (229 - 41) = 881 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (231 - 37) = 491 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (233 - 37) = 691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (235 - 41) = 491 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (237 - 41) = 691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨43, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (239 - 43) = 691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨47, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (241 - 47) = 491 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨47, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (243 - 47) = 691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨73, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (245 - 73) = 271 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨53, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (247 - 53) = 491 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨53, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (249 - 53) = 691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨79, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (251 - 79) = 271 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨59, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (253 - 59) = 491 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨59, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (255 - 59) = 691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨61, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (257 - 61) = 691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨71, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (259 - 71) = 881 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨67, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (261 - 67) = 491 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨67, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (263 - 67) = 691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨71, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (265 - 71) = 491 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨71, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (267 - 71) = 691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨73, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (269 - 73) = 691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨83, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (271 - 83) = 881 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨79, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (273 - 79) = 491 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨79, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (275 - 79) = 691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨83, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (277 - 83) = 491 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨83, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (279 - 83) = 691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨109, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (281 - 109) = 271 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨89, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (283 - 89) = 491 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨89, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (285 - 89) = 691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨151, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (287 - 151) = 631 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨101, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (289 - 101) = 881 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨97, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (291 - 97) = 491 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨97, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (293 - 97) = 691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨101, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (295 - 101) = 491 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨101, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (297 - 101) = 691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨103, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (299 - 103) = 691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨107, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (301 - 107) = 491 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (303 - 2) = 103 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨109, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (305 - 109) = 691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (307 - 2) = 503 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨113, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (309 - 113) = 691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨139, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (311 - 139) = 271 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (313 - 2) = 113 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (315 - 2) = 313 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨151, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (317 - 151) = 661 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (319 - 3) = 613 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (321 - 5) = 613 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (323 - 7) = 613 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (325 - 3) = 223 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (327 - 2) = 523 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (329 - 7) = 223 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (331 - 3) = 823 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (333 - 5) = 823 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (335 - 3) = 233 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (337 - 3) = 433 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (339 - 2) = 733 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (341 - 7) = 433 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (343 - 11) = 233 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (345 - 11) = 433 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (347 - 3) = 443 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (349 - 2) = 743 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (351 - 5) = 643 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (353 - 7) = 643 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (355 - 2) = 353 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (357 - 11) = 643 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (359 - 3) = 653 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (361 - 2) = 953 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (363 - 2) = 163 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (365 - 3) = 263 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (367 - 2) = 563 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (369 - 5) = 463 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (371 - 3) = 863 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (373 - 2) = 173 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (375 - 2) = 373 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (377 - 13) = 463 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (379 - 2) = 773 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (381 - 5) = 673 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (383 - 7) = 673 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (385 - 2) = 383 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (387 - 5) = 283 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (389 - 3) = 683 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (391 - 2) = 983 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (393 - 2) = 193 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (395 - 3) = 293 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (397 - 2) = 593 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (399 - 7) = 293 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (401 - 13) = 883 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (403 - 11) = 293 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (405 - 13) = 293 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (407 - 19) = 883 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (409 - 17) = 293 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (411 - 19) = 293 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (413 - 31) = 283 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (415 - 23) = 293 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (417 - 29) = 883 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (419 - 31) = 883 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (421 - 29) = 293 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (423 - 31) = 293 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (425 - 37) = 883 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (427 - 41) = 683 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (429 - 37) = 293 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨43, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (431 - 43) = 883 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (433 - 41) = 293 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨43, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (435 - 43) = 293 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨61, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (437 - 61) = 673 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨47, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (439 - 47) = 293 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨53, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (441 - 53) = 883 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨61, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (443 - 61) = 283 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨53, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (445 - 53) = 293 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨59, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (447 - 59) = 883 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨61, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (449 - 61) = 883 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨59, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (451 - 59) = 293 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨61, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (453 - 61) = 293 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨67, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (455 - 67) = 883 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨71, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (457 - 71) = 683 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨67, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (459 - 67) = 293 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨73, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (461 - 73) = 883 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨71, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (463 - 71) = 293 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨73, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (465 - 73) = 293 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨79, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (467 - 79) = 883 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨83, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (469 - 83) = 683 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨79, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (471 - 79) = 293 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨97, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (473 - 97) = 673 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨83, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (475 - 83) = 293 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨89, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (477 - 89) = 883 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨97, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (479 - 97) = 283 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨89, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (481 - 89) = 293 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨97, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (483 - 97) = 683 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨97, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (485 - 97) = 883 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨101, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (487 - 101) = 683 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨97, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (489 - 97) = 293 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨103, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (491 - 103) = 883 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨101, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (493 - 101) = 293 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨103, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (495 - 103) = 293 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨109, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (497 - 109) = 883 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨107, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (499 - 107) = 293 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨109, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (501 - 109) = 293 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨127, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (503 - 127) = 673 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨113, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (505 - 113) = 293 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨131, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (507 - 131) = 673 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨127, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (509 - 127) = 283 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨149, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (511 - 149) = 263 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨127, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (513 - 127) = 683 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨127, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (515 - 127) = 883 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨131, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (517 - 131) = 683 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨127, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (519 - 127) = 293 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨139, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (521 - 139) = 283 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨131, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (523 - 131) = 293 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨137, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (525 - 137) = 883 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨139, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (527 - 139) = 883 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨137, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (529 - 137) = 293 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨139, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (531 - 139) = 293 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨151, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (533 - 151) = 283 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨149, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (535 - 149) = 683 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨149, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (537 - 149) = 883 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨151, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (539 - 151) = 883 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨149, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (541 - 149) = 293 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨151, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (543 - 151) = 293 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨157, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (545 - 157) = 883 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨179, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (547 - 179) = 863 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨157, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (549 - 157) = 293 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨163, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (551 - 163) = 883 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨167, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (553 - 167) = 683 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨163, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (555 - 163) = 293 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨181, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (557 - 181) = 673 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨167, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (559 - 167) = 293 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨173, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (561 - 173) = 883 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨181, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (563 - 181) = 283 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨173, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (565 - 173) = 293 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨179, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (567 - 179) = 883 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨181, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (569 - 181) = 883 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨179, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (571 - 179) = 293 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨181, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (573 - 181) = 293 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨193, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (575 - 193) = 283 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨191, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (577 - 191) = 683 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨191, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (579 - 191) = 883 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨193, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (581 - 193) = 883 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨191, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (583 - 191) = 293 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨193, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (585 - 193) = 293 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨199, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (587 - 199) = 883 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨197, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (589 - 197) = 293 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨199, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (591 - 199) = 293 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨211, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (593 - 211) = 283 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨227, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (595 - 227) = 863 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨211, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (597 - 211) = 683 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨211, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (599 - 211) = 883 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C601 : ∀ n : ℕ, 601 ≤ n → n ≤ 1100 → Odd n → 
    ∃ p, OMA.S_oeis_a393460.IsWitness n p := by
  intro n h1 h2 x0
  interval_cases n
  · exact ⟨233, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (601 - 233) = 863 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨211, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (603 - 211) = 293 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨223, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (605 - 223) = 283 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨239, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (607 - 239) = 863 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨223, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (609 - 223) = 683 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨223, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (611 - 223) = 883 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨227, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (613 - 227) = 683 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨223, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (615 - 223) = 293 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨229, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (617 - 229) = 883 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨227, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (619 - 227) = 293 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨229, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (621 - 229) = 293 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨241, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (623 - 241) = 283 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨233, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (625 - 233) = 293 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨239, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (627 - 239) = 883 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨241, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (629 - 241) = 883 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨239, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (631 - 239) = 293 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨241, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (633 - 241) = 293 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨271, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (635 - 271) = 463 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨251, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (637 - 251) = 683 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨251, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (639 - 251) = 883 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨277, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (641 - 277) = 463 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨251, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (643 - 251) = 293 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨257, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (645 - 257) = 883 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨271, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (647 - 271) = 673 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨257, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (649 - 257) = 293 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨263, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (651 - 263) = 883 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨271, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (653 - 271) = 283 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨263, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (655 - 263) = 293 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨269, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (657 - 269) = 883 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨271, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (659 - 271) = 883 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨269, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (661 - 269) = 293 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨271, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (663 - 271) = 293 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨277, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (665 - 277) = 883 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨281, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (667 - 281) = 683 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨277, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (669 - 277) = 293 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨283, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (671 - 283) = 883 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨281, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (673 - 281) = 293 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨283, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (675 - 283) = 293 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨313, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (677 - 313) = 463 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨293, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (679 - 293) = 683 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨293, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (681 - 293) = 883 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨307, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (683 - 307) = 673 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨293, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (685 - 293) = 293 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨311, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (687 - 311) = 673 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨307, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (689 - 307) = 283 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨347, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (691 - 347) = 443 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨307, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (693 - 307) = 683 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨307, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (695 - 307) = 883 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨311, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (697 - 311) = 683 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨307, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (699 - 307) = 293 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨313, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (701 - 313) = 883 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (703 - 2) = 107 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (705 - 2) = 307 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨331, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (707 - 331) = 673 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (709 - 3) = 607 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (711 - 2) = 907 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (713 - 7) = 607 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (715 - 2) = 317 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (717 - 11) = 607 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (719 - 3) = 617 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (721 - 5) = 617 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (723 - 2) = 127 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (725 - 3) = 227 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (727 - 5) = 227 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (729 - 2) = 727 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (731 - 3) = 827 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (733 - 2) = 137 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (735 - 2) = 337 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (737 - 31) = 607 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (739 - 11) = 827 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (741 - 2) = 937 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (743 - 37) = 607 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (745 - 2) = 347 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (747 - 2) = 547 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (749 - 3) = 647 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (751 - 2) = 947 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (753 - 2) = 157 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (755 - 3) = 257 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (757 - 2) = 557 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (759 - 2) = 757 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (761 - 3) = 857 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (763 - 2) = 167 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (765 - 2) = 367 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (767 - 3) = 467 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (769 - 5) = 467 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (771 - 2) = 967 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (773 - 19) = 457 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (775 - 3) = 277 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (777 - 2) = 577 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (779 - 3) = 677 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (781 - 2) = 977 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (783 - 5) = 877 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (785 - 7) = 877 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (787 - 2) = 587 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (789 - 2) = 787 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (791 - 3) = 887 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (793 - 2) = 197 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (795 - 2) = 397 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (797 - 13) = 487 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (799 - 2) = 797 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (801 - 2) = 997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (803 - 19) = 487 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (805 - 17) = 887 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (807 - 19) = 887 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (809 - 31) = 877 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (811 - 23) = 887 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (813 - 29) = 487 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (815 - 31) = 487 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (817 - 29) = 887 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (819 - 31) = 887 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (821 - 37) = 487 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨47, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (823 - 47) = 677 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (825 - 37) = 887 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨43, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (827 - 43) = 487 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (829 - 41) = 887 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨43, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (831 - 43) = 887 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨61, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (833 - 61) = 277 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨47, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (835 - 47) = 887 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨53, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (837 - 53) = 487 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨61, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (839 - 61) = 877 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨53, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (841 - 53) = 887 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨59, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (843 - 59) = 487 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨61, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (845 - 61) = 487 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨59, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (847 - 59) = 887 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨61, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (849 - 61) = 887 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨67, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (851 - 67) = 487 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨89, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (853 - 89) = 467 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨67, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (855 - 67) = 887 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨73, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (857 - 73) = 487 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨71, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (859 - 71) = 887 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨73, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (861 - 73) = 887 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨79, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (863 - 79) = 487 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨89, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (865 - 89) = 677 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨79, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (867 - 79) = 887 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨97, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (869 - 97) = 277 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨83, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (871 - 83) = 887 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨89, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (873 - 89) = 487 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨97, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (875 - 97) = 877 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨89, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (877 - 89) = 887 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨101, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (879 - 101) = 877 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨97, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (881 - 97) = 487 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨107, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (883 - 107) = 677 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨97, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (885 - 97) = 887 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨103, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (887 - 103) = 487 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨101, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (889 - 101) = 887 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨103, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (891 - 103) = 887 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨109, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (893 - 109) = 487 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨107, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (895 - 107) = 887 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨109, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (897 - 109) = 887 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨127, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (899 - 127) = 277 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨113, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (901 - 113) = 887 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (903 - 2) = 109 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨127, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (905 - 127) = 877 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (907 - 2) = 509 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (909 - 2) = 709 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (911 - 3) = 809 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (913 - 5) = 809 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (915 - 7) = 809 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (917 - 3) = 419 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (919 - 2) = 719 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (921 - 2) = 919 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (923 - 7) = 619 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (925 - 3) = 229 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (927 - 5) = 229 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (929 - 7) = 229 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (931 - 2) = 929 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (933 - 2) = 139 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (935 - 3) = 239 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (937 - 3) = 439 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (939 - 2) = 739 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (941 - 3) = 839 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (943 - 2) = 149 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (945 - 2) = 349 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (947 - 3) = 449 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (949 - 5) = 449 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (951 - 7) = 449 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (953 - 19) = 439 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (955 - 2) = 359 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (957 - 13) = 449 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (959 - 3) = 659 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (961 - 3) = 859 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (963 - 5) = 859 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (965 - 3) = 269 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (967 - 2) = 569 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (969 - 2) = 769 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (971 - 13) = 859 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (973 - 2) = 179 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (975 - 2) = 379 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (977 - 3) = 479 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (979 - 5) = 479 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (981 - 7) = 479 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨61, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (983 - 61) = 229 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (985 - 2) = 389 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (987 - 13) = 479 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (989 - 31) = 859 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (991 - 17) = 479 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (993 - 2) = 199 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (995 - 37) = 859 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (997 - 2) = 599 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (999 - 5) = 499 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1001 - 7) = 499 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1003 - 29) = 479 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1005 - 2) = 3001 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1007 - 3) = 4001 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1009 - 2) = 7001 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1011 - 2) = 9001 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1013 - 19) = 499 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1015 - 11) = 4001 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1017 - 2) = 5101 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1019 - 3) = 6101 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1021 - 3) = 8101 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1023 - 2) = 1201 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1025 - 7) = 8101 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1027 - 3) = 4201 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1029 - 5) = 4201 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1031 - 7) = 4201 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1033 - 2) = 1301 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1035 - 2) = 3301 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1037 - 13) = 4201 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1039 - 3) = 6301 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1041 - 5) = 6301 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1043 - 7) = 6301 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1045 - 29) = 6101 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1047 - 11) = 6301 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1049 - 13) = 6301 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨47, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1051 - 47) = 4001 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1053 - 17) = 6301 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1055 - 19) = 6301 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1057 - 2) = 5501 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1059 - 23) = 6301 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1061 - 3) = 8501 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1063 - 2) = 1601 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1065 - 7) = 8501 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1067 - 31) = 6301 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1069 - 11) = 8501 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1071 - 2) = 9601 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1073 - 37) = 6301 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1075 - 2) = 3701 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1077 - 2) = 5701 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1079 - 3) = 6701 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1081 - 5) = 6701 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1083 - 2) = 1801 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1085 - 3) = 2801 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1087 - 2) = 5801 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1089 - 5) = 4801 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1091 - 7) = 4801 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1093 - 2) = 1901 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1095 - 11) = 4801 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1097 - 13) = 4801 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1099 - 2) = 7901 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C1101 : ∀ n : ℕ, 1101 ≤ n → n ≤ 1600 → Odd n → 
    ∃ p, OMA.S_oeis_a393460.IsWitness n p := by
  intro n h1 h2 x0
  interval_cases n
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1101 - 2) = 9901 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1103 - 19) = 4801 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1105 - 2) = 3011 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1107 - 2) = 5011 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1109 - 3) = 6011 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1111 - 2) = 9011 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1113 - 5) = 8011 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1115 - 3) = 2111 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1117 - 3) = 4111 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1119 - 5) = 4111 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1121 - 3) = 8111 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1123 - 5) = 8111 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1125 - 7) = 8111 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1127 - 3) = 4211 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1129 - 2) = 7211 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1131 - 5) = 6211 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1133 - 7) = 6211 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1135 - 3) = 2311 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1137 - 5) = 2311 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1139 - 3) = 6311 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1141 - 2) = 9311 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1143 - 5) = 8311 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1145 - 3) = 2411 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1147 - 5) = 2411 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1149 - 2) = 7411 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1151 - 13) = 8311 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1153 - 2) = 1511 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1155 - 2) = 3511 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1157 - 19) = 8311 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1159 - 17) = 2411 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1161 - 2) = 9511 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1163 - 31) = 2311 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1165 - 23) = 2411 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1167 - 29) = 8311 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1169 - 31) = 8311 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1171 - 29) = 2411 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1173 - 31) = 2411 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1175 - 3) = 2711 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1177 - 2) = 5711 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1179 - 7) = 2711 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨43, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1181 - 43) = 8311 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1183 - 2) = 1811 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1185 - 13) = 2711 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨61, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1187 - 61) = 6211 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1189 - 17) = 2711 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1191 - 2) = 9811 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨61, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1193 - 61) = 2311 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1195 - 2) = 3911 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨59, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1197 - 59) = 8311 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1199 - 3) = 6911 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1201 - 5) = 6911 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1203 - 2) = 1021 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨67, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1205 - 67) = 8311 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1207 - 2) = 5021 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1209 - 5) = 4021 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1211 - 7) = 4021 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1213 - 17) = 6911 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1215 - 2) = 3121 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1217 - 13) = 4021 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1219 - 2) = 7121 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1221 - 5) = 6121 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1223 - 7) = 6121 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1225 - 2) = 3221 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1227 - 5) = 2221 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1229 - 3) = 6221 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1231 - 2) = 9221 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1233 - 2) = 1321 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1235 - 7) = 8221 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1237 - 11) = 6221 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1239 - 2) = 7321 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1241 - 13) = 8221 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1243 - 17) = 6221 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1245 - 17) = 8221 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1247 - 3) = 4421 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1249 - 3) = 6421 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1251 - 2) = 9421 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1253 - 7) = 6421 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1255 - 3) = 2521 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1257 - 2) = 5521 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1259 - 3) = 6521 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1261 - 2) = 9521 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1263 - 2) = 1621 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1265 - 3) = 2621 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1267 - 3) = 4621 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1269 - 2) = 7621 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1271 - 7) = 4621 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1273 - 2) = 1721 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1275 - 11) = 4621 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1277 - 3) = 4721 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1279 - 5) = 4721 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1281 - 2) = 9721 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1283 - 19) = 4621 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1285 - 2) = 3821 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1287 - 2) = 5821 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1289 - 31) = 8521 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1291 - 3) = 8821 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1293 - 5) = 8821 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1295 - 7) = 8821 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1297 - 23) = 4721 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1299 - 11) = 8821 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1301 - 13) = 8821 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1303 - 2) = 1031 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1305 - 17) = 8821 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1307 - 19) = 8821 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨47, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1309 - 47) = 2621 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1311 - 23) = 8821 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨61, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1313 - 61) = 2521 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1315 - 3) = 2131 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1317 - 5) = 2131 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1319 - 3) = 6131 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1321 - 5) = 6131 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1323 - 2) = 1231 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1325 - 13) = 2131 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1327 - 2) = 5231 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1329 - 5) = 4231 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1331 - 3) = 8231 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1333 - 5) = 8231 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1335 - 2) = 3331 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1337 - 13) = 4231 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1339 - 2) = 7331 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1341 - 13) = 8231 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1343 - 19) = 4231 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1345 - 17) = 8231 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1347 - 2) = 5431 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1349 - 37) = 2131 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1351 - 2) = 9431 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1353 - 2) = 1531 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1355 - 3) = 2531 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1357 - 2) = 5531 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1359 - 7) = 2531 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1361 - 13) = 8431 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1363 - 11) = 2531 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1365 - 2) = 3631 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1367 - 19) = 8431 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1369 - 17) = 2531 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1371 - 2) = 9631 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨61, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1373 - 61) = 2131 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1375 - 3) = 2731 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1377 - 5) = 2731 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1379 - 7) = 2731 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1381 - 3) = 8731 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1383 - 2) = 1831 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1385 - 7) = 8731 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1387 - 3) = 4831 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1389 - 5) = 4831 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1391 - 3) = 8831 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1393 - 2) = 1931 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1395 - 2) = 3931 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1397 - 3) = 4931 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1399 - 5) = 4931 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1401 - 2) = 9931 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1403 - 19) = 4831 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1405 - 2) = 3041 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1407 - 13) = 4931 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1409 - 31) = 8731 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1411 - 2) = 9041 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1413 - 19) = 4931 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1415 - 3) = 2141 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1417 - 5) = 2141 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1419 - 7) = 2141 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1421 - 37) = 4831 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1423 - 11) = 2141 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1425 - 13) = 2141 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1427 - 3) = 4241 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1429 - 5) = 4241 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1431 - 2) = 9241 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨61, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1433 - 61) = 2731 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1435 - 3) = 2341 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1437 - 5) = 2341 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1439 - 7) = 2341 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1441 - 2) = 9341 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1443 - 11) = 2341 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1445 - 3) = 2441 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1447 - 2) = 5441 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1449 - 5) = 4441 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1451 - 7) = 4441 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1453 - 11) = 2441 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1455 - 2) = 3541 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1457 - 13) = 4441 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1459 - 2) = 7541 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1461 - 17) = 4441 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1463 - 19) = 4441 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1465 - 23) = 2441 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1467 - 2) = 5641 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1469 - 37) = 2341 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1471 - 3) = 8641 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1473 - 2) = 1741 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1475 - 3) = 2741 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1477 - 2) = 5741 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1479 - 2) = 7741 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1481 - 3) = 8741 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1483 - 5) = 8741 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1485 - 7) = 8741 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1487 - 19) = 8641 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1489 - 2) = 7841 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1491 - 5) = 6841 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1493 - 7) = 6841 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1495 - 17) = 8741 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1497 - 11) = 6841 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1499 - 13) = 6841 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1501 - 2) = 9941 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1503 - 2) = 1051 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1505 - 7) = 8941 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1507 - 2) = 5051 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1509 - 5) = 4051 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1511 - 7) = 4051 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1513 - 2) = 1151 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1515 - 11) = 4051 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1517 - 13) = 4051 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1519 - 2) = 7151 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1521 - 2) = 9151 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1523 - 7) = 6151 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1525 - 2) = 3251 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1527 - 5) = 2251 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1529 - 7) = 2251 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨53, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1531 - 53) = 8741 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1533 - 11) = 2251 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1535 - 3) = 2351 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1537 - 2) = 5351 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1539 - 2) = 7351 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1541 - 19) = 2251 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1543 - 2) = 1451 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1545 - 13) = 2351 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1547 - 3) = 4451 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1549 - 2) = 7451 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1551 - 5) = 6451 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1553 - 7) = 6451 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1555 - 3) = 2551 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1557 - 5) = 2551 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1559 - 3) = 6551 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1561 - 2) = 9551 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1563 - 7) = 6551 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1565 - 13) = 2551 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1567 - 2) = 5651 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1569 - 5) = 4651 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1571 - 7) = 4651 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1573 - 17) = 6551 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1575 - 11) = 4651 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1577 - 3) = 4751 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1579 - 5) = 4751 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1581 - 7) = 4751 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1583 - 19) = 4651 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1585 - 2) = 3851 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1587 - 2) = 5851 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1589 - 7) = 2851 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1591 - 2) = 9851 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1593 - 2) = 1951 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1595 - 13) = 2851 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1597 - 3) = 4951 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1599 - 2) = 7951 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C1601 : ∀ n : ℕ, 1601 ≤ n → n ≤ 2100 → Odd n → 
    ∃ p, OMA.S_oeis_a393460.IsWitness n p := by
  intro n h1 h2 x0
  interval_cases n
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1601 - 3) = 8951 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1603 - 2) = 1061 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1605 - 2) = 3061 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1607 - 13) = 4951 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1609 - 11) = 8951 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1611 - 13) = 8951 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1613 - 19) = 4951 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1615 - 3) = 2161 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1617 - 5) = 2161 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1619 - 7) = 2161 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1621 - 2) = 9161 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1623 - 5) = 8161 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1625 - 7) = 8161 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1627 - 2) = 5261 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1629 - 5) = 4261 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1631 - 7) = 4261 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1633 - 2) = 1361 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1635 - 2) = 3361 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1637 - 13) = 4261 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1639 - 3) = 6361 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1641 - 5) = 6361 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1643 - 7) = 6361 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1645 - 2) = 3461 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1647 - 11) = 6361 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1649 - 13) = 6361 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1651 - 2) = 9461 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1653 - 5) = 8461 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1655 - 7) = 8461 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1657 - 3) = 4561 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1659 - 2) = 7561 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1661 - 7) = 4561 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨89, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1663 - 89) = 4751 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1665 - 11) = 4561 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1667 - 13) = 4561 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1669 - 3) = 6661 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1671 - 2) = 9661 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1673 - 7) = 6661 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1675 - 2) = 3761 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1677 - 11) = 6661 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1679 - 3) = 6761 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1681 - 3) = 8761 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1683 - 2) = 1861 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1685 - 3) = 2861 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1687 - 2) = 5861 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1689 - 5) = 4861 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1691 - 3) = 8861 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1693 - 5) = 8861 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1695 - 7) = 8861 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1697 - 13) = 4861 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1699 - 3) = 6961 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1701 - 5) = 6961 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1703 - 7) = 6961 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1705 - 17) = 8861 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1707 - 11) = 6961 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1709 - 13) = 6961 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1711 - 23) = 8861 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1713 - 2) = 1171 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1715 - 19) = 6961 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1717 - 2) = 5171 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1719 - 23) = 6961 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1721 - 3) = 8171 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1723 - 5) = 8171 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1725 - 2) = 3271 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1727 - 3) = 4271 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1729 - 3) = 6271 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1731 - 5) = 6271 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1733 - 7) = 6271 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1735 - 2) = 3371 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1737 - 5) = 2371 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1739 - 7) = 2371 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1741 - 2) = 9371 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1743 - 2) = 1471 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1745 - 13) = 2371 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1747 - 2) = 5471 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1749 - 17) = 2371 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1751 - 19) = 2371 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1753 - 2) = 1571 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1755 - 2) = 3571 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1757 - 31) = 6271 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1759 - 3) = 6571 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1761 - 5) = 6571 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1763 - 7) = 6571 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1765 - 2) = 3671 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1767 - 5) = 2671 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1769 - 7) = 2671 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨47, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1771 - 47) = 4271 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1773 - 11) = 2671 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1775 - 13) = 2671 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨53, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1777 - 53) = 4271 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1779 - 17) = 2671 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1781 - 19) = 2671 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1783 - 2) = 1871 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1785 - 23) = 2671 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1787 - 3) = 4871 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1789 - 3) = 6871 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1791 - 2) = 9871 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1793 - 7) = 6871 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1795 - 3) = 2971 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1797 - 5) = 2971 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1799 - 3) = 6971 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1801 - 3) = 8971 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1803 - 5) = 8971 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1805 - 3) = 2081 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1807 - 2) = 5081 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1809 - 7) = 2081 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1811 - 3) = 8081 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1813 - 2) = 1181 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1815 - 2) = 3181 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1817 - 19) = 8971 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1819 - 11) = 8081 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1821 - 2) = 9181 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1823 - 31) = 2971 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1825 - 3) = 2281 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1827 - 2) = 5281 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1829 - 7) = 2281 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1831 - 2) = 9281 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1833 - 2) = 1381 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1835 - 3) = 2381 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1837 - 2) = 5381 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1839 - 7) = 2381 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1841 - 19) = 2281 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1843 - 2) = 1481 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1845 - 13) = 2381 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1847 - 3) = 4481 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1849 - 2) = 7481 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1851 - 5) = 6481 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1853 - 7) = 6481 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1855 - 2) = 3581 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1857 - 2) = 5581 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1859 - 3) = 6581 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1861 - 3) = 8581 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1863 - 5) = 8581 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1865 - 7) = 8581 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1867 - 11) = 6581 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1869 - 2) = 7681 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1871 - 3) = 8681 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1873 - 5) = 8681 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1875 - 7) = 8681 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1877 - 19) = 8581 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1879 - 3) = 6781 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1881 - 2) = 9781 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1883 - 7) = 6781 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1885 - 2) = 3881 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1887 - 2) = 5881 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1889 - 13) = 6781 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1891 - 23) = 8681 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1893 - 17) = 6781 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1895 - 19) = 6781 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1897 - 2) = 5981 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1899 - 23) = 6781 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨43, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1901 - 43) = 8581 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1903 - 2) = 1091 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1905 - 29) = 6781 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1907 - 3) = 4091 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1909 - 3) = 6091 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1911 - 2) = 9091 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1913 - 7) = 6091 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1915 - 2) = 3191 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1917 - 11) = 6091 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1919 - 13) = 6091 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1921 - 3) = 8191 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1923 - 2) = 1291 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1925 - 7) = 8191 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1927 - 23) = 4091 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1929 - 11) = 8191 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1931 - 3) = 8291 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1933 - 5) = 8291 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1935 - 2) = 3391 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1937 - 3) = 4391 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1939 - 5) = 4391 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1941 - 2) = 9391 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1943 - 37) = 6091 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1945 - 2) = 3491 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1947 - 13) = 4391 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1949 - 3) = 6491 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1951 - 2) = 9491 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1953 - 7) = 6491 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1955 - 3) = 2591 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1957 - 2) = 5591 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1959 - 2) = 7591 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1961 - 7) = 4591 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1963 - 11) = 2591 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1965 - 2) = 3691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1967 - 3) = 4691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1969 - 2) = 7691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1971 - 5) = 6691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1973 - 7) = 6691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1975 - 3) = 2791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1977 - 2) = 5791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1979 - 3) = 6791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1981 - 2) = 9791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1983 - 7) = 6791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1985 - 13) = 2791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1987 - 11) = 6791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1989 - 13) = 6791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1991 - 19) = 2791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1993 - 17) = 6791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1995 - 19) = 6791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1997 - 31) = 6691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (1999 - 3) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2001 - 5) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2003 - 7) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2005 - 29) = 6791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2007 - 11) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2009 - 13) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨47, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2011 - 47) = 4691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2013 - 17) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2015 - 19) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2017 - 41) = 6791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2019 - 23) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨67, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2021 - 67) = 4591 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨47, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2023 - 47) = 6791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2025 - 29) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2027 - 31) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨53, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2029 - 53) = 6791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨59, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2031 - 59) = 2791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2033 - 37) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨59, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2035 - 59) = 6791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2037 - 41) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨43, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2039 - 43) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨89, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2041 - 89) = 2591 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨47, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2043 - 47) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨73, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2045 - 73) = 2791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨71, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2047 - 71) = 6791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨53, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2049 - 53) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨79, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2051 - 79) = 2791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨89, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2053 - 89) = 4691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨59, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2055 - 59) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨61, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2057 - 61) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨83, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2059 - 83) = 6791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨89, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2061 - 89) = 2791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨67, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2063 - 67) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨89, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2065 - 89) = 6791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨71, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2067 - 71) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨73, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2069 - 73) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨107, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2071 - 107) = 4691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨97, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2073 - 97) = 6791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨79, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2075 - 79) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨101, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2077 - 101) = 6791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨83, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2079 - 83) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨109, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2081 - 109) = 2791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨107, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2083 - 107) = 6791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨89, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2085 - 89) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨181, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2087 - 181) = 6091 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨113, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2089 - 113) = 6791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨127, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2091 - 127) = 4691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨97, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2093 - 97) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨131, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2095 - 131) = 4691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨101, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2097 - 101) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨103, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2099 - 103) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C2101 : ∀ n : ℕ, 2101 ≤ n → n ≤ 2600 → Odd n → 
    ∃ p, OMA.S_oeis_a393460.IsWitness n p := by
  intro n h1 h2 x0
  interval_cases n
  · exact ⟨137, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2101 - 137) = 4691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨107, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2103 - 107) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨109, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2105 - 109) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨131, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2107 - 131) = 6791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨113, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2109 - 113) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨139, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2111 - 139) = 2791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨137, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2113 - 137) = 6791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨139, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2115 - 139) = 6791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨151, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2117 - 151) = 6691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨167, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2119 - 167) = 2591 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨149, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2121 - 149) = 2791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨127, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2123 - 127) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨149, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2125 - 149) = 6791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨131, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2127 - 131) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨157, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2129 - 157) = 2791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨167, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2131 - 167) = 4691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨137, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2133 - 137) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨139, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2135 - 139) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨173, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2137 - 173) = 4691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨163, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2139 - 163) = 6791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨223, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2141 - 223) = 8191 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨167, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2143 - 167) = 6791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨149, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2145 - 149) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨151, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2147 - 151) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨173, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2149 - 173) = 6791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨179, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2151 - 179) = 2791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨157, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2153 - 157) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨179, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2155 - 179) = 6791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨181, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2157 - 181) = 6791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨163, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2159 - 163) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨197, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2161 - 197) = 4691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨167, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2163 - 167) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨193, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2165 - 193) = 2791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨191, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2167 - 191) = 6791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨173, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2169 - 173) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨199, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2171 - 199) = 2791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨197, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2173 - 197) = 6791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨179, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2175 - 179) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨181, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2177 - 181) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨227, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2179 - 227) = 2591 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨227, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2181 - 227) = 4591 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨211, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2183 - 211) = 2791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨233, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2185 - 233) = 2591 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨191, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2187 - 191) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨193, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2189 - 193) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨227, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2191 - 227) = 4691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨197, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2193 - 197) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨199, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2195 - 199) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨233, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2197 - 233) = 4691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨223, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2199 - 223) = 6791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨229, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2201 - 229) = 2791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨227, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2203 - 227) = 6791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨229, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2205 - 229) = 6791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨211, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2207 - 211) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨233, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2209 - 233) = 6791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨239, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2211 - 239) = 2791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨241, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2213 - 241) = 2791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨239, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2215 - 239) = 6791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨241, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2217 - 241) = 6791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨223, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2219 - 223) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨257, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2221 - 257) = 4691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨227, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2223 - 227) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨229, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2225 - 229) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨251, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2227 - 251) = 6791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨233, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2229 - 233) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨277, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2231 - 277) = 4591 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨257, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2233 - 257) = 6791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨239, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2235 - 239) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨241, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2237 - 241) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨263, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2239 - 263) = 6791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨269, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2241 - 269) = 2791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨271, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2243 - 271) = 2791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨269, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2245 - 269) = 6791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨251, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2247 - 251) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨277, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2249 - 277) = 2791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨317, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2251 - 317) = 4391 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨257, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2253 - 257) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨283, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2255 - 283) = 2791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨281, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2257 - 281) = 6791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨263, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2259 - 263) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨307, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2261 - 307) = 4591 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨311, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2263 - 311) = 2591 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨269, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2265 - 269) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨271, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2267 - 271) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨293, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2269 - 293) = 6791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨307, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2271 - 307) = 4691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨277, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2273 - 277) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨311, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2275 - 311) = 4691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨281, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2277 - 281) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨283, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2279 - 283) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨317, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2281 - 317) = 4691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨307, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2283 - 307) = 6791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨313, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2285 - 313) = 2791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨311, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2287 - 311) = 6791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨293, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2289 - 293) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨337, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2291 - 337) = 4591 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨317, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2293 - 317) = 6791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨331, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2295 - 331) = 4691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨331, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2297 - 331) = 6691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨347, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2299 - 347) = 2591 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨337, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2301 - 337) = 4691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨307, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2303 - 307) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨353, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2305 - 353) = 2591 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨311, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2307 - 311) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨313, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2309 - 313) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨347, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2311 - 347) = 4691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨317, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2313 - 317) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨349, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2315 - 349) = 6691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨353, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2317 - 353) = 4691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨347, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2319 - 347) = 2791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨349, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2321 - 349) = 2791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨347, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2323 - 347) = 6791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨349, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2325 - 349) = 6791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨331, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2327 - 331) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨353, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2329 - 353) = 6791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨359, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2331 - 359) = 2791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨337, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2333 - 337) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨359, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2335 - 359) = 6791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨373, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2337 - 373) = 4691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨367, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2339 - 367) = 2791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨389, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2341 - 389) = 2591 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨347, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2343 - 347) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨349, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2345 - 349) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨383, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2347 - 383) = 4691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨353, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2349 - 353) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨379, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2351 - 379) = 2791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨389, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2353 - 389) = 4691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨359, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2355 - 359) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨439, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2357 - 439) = 8191 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨383, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2359 - 383) = 6791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨389, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2361 - 389) = 2791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨367, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2363 - 367) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨389, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2365 - 389) = 6791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨401, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2367 - 401) = 6691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨373, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2369 - 373) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨419, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2371 - 419) = 2591 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨397, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2373 - 397) = 6791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨379, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2375 - 379) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨401, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2377 - 401) = 6791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨383, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2379 - 383) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨409, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2381 - 409) = 2791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨419, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2383 - 419) = 4691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨389, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2385 - 389) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨421, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2387 - 421) = 6691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨443, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2389 - 443) = 6491 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨419, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2391 - 419) = 2791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨397, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2393 - 397) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨419, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2395 - 419) = 6791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨401, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2397 - 401) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨433, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2399 - 433) = 6691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨449, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2401 - 449) = 2591 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨431, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2403 - 431) = 2791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨409, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2405 - 409) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨431, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2407 - 431) = 6791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨433, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2409 - 433) = 6791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨439, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2411 - 439) = 2791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨449, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2413 - 449) = 4691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨419, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2415 - 419) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨421, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2417 - 421) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨443, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2419 - 443) = 6791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨449, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2421 - 449) = 2791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨457, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2423 - 457) = 6691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨449, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2425 - 449) = 6791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨431, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2427 - 431) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨433, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2429 - 433) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨467, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2431 - 467) = 4691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨457, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2433 - 457) = 6791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨439, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2435 - 439) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨461, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2437 - 461) = 6791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨443, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2439 - 443) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨487, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2441 - 487) = 4591 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨467, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2443 - 467) = 6791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨449, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2445 - 449) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨541, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2447 - 541) = 6091 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨503, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2449 - 503) = 6491 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨479, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2451 - 479) = 2791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨457, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2453 - 457) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨479, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2455 - 479) = 6791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨461, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2457 - 461) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨463, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2459 - 463) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨509, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2461 - 509) = 2591 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨467, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2463 - 467) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨499, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2465 - 499) = 6691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨491, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2467 - 491) = 6791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨503, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2469 - 503) = 6691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨499, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2471 - 499) = 2791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨509, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2473 - 509) = 4691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨479, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2475 - 479) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨523, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2477 - 523) = 4591 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨503, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2479 - 503) = 6791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨509, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2481 - 509) = 2791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨487, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2483 - 487) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨509, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2485 - 509) = 6791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨491, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2487 - 491) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨523, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2489 - 523) = 6691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨557, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2491 - 557) = 4391 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨521, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2493 - 521) = 2791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨499, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2495 - 499) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨521, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2497 - 521) = 6791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨503, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2499 - 503) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨547, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2501 - 547) = 4591 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨557, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2503 - 557) = 6491 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨509, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2505 - 509) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨541, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2507 - 541) = 6691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨557, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2509 - 557) = 2591 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨547, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2511 - 547) = 4691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨541, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2513 - 541) = 2791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨563, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2515 - 563) = 2591 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨521, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2517 - 521) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨523, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2519 - 523) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨557, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2521 - 557) = 4691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨547, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2523 - 547) = 6791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨571, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2525 - 571) = 4591 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨563, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2527 - 563) = 4691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨557, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2529 - 557) = 2791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨577, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2531 - 577) = 4591 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨557, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2533 - 557) = 6791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨563, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2535 - 563) = 2791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨541, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2537 - 541) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨563, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2539 - 563) = 6791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨569, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2541 - 569) = 2791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨547, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2543 - 547) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨569, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2545 - 569) = 6791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨571, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2547 - 571) = 6791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨577, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2549 - 577) = 2791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨587, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2551 - 587) = 4691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨557, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2553 - 557) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨601, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2555 - 601) = 4591 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨593, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2557 - 593) = 4691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨563, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2559 - 563) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨607, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2561 - 607) = 4591 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨587, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2563 - 587) = 6791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨569, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2565 - 569) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨571, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2567 - 571) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨593, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2569 - 593) = 6791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨599, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2571 - 599) = 2791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨577, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2573 - 577) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨599, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2575 - 599) = 6791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨601, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2577 - 601) = 6791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨607, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2579 - 607) = 2791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨617, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2581 - 617) = 4691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨587, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2583 - 587) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨613, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2585 - 613) = 2791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨641, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2587 - 641) = 6491 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨593, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2589 - 593) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨619, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2591 - 619) = 2791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨617, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2593 - 617) = 6791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨599, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2595 - 599) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨601, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2597 - 601) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨647, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2599 - 647) = 2591 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C2601 : ∀ n : ℕ, 2601 ≤ n → n ≤ 3000 → Odd n → 
    ∃ p, OMA.S_oeis_a393460.IsWitness n p := by
  intro n h1 h2 x0
  interval_cases n
  · exact ⟨647, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2601 - 647) = 4591 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨607, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2603 - 607) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨641, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2605 - 641) = 4691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨631, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2607 - 631) = 6791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨613, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2609 - 613) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨647, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2611 - 647) = 4691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨617, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2613 - 617) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨619, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2615 - 619) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨641, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2617 - 641) = 6791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨643, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2619 - 643) = 6791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨823, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2621 - 823) = 8971 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨647, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2623 - 647) = 6791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨653, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2625 - 653) = 2791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨631, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2627 - 631) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨653, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2629 - 653) = 6791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨659, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2631 - 659) = 2791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨661, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2633 - 661) = 2791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨659, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2635 - 659) = 6791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨641, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2637 - 641) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨643, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2639 - 643) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨677, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2641 - 677) = 4691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨647, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2643 - 647) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨673, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2645 - 673) = 2791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨683, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2647 - 683) = 4691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨653, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2649 - 653) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨733, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2651 - 733) = 8191 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨677, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2653 - 677) = 6791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨659, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2655 - 659) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨661, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2657 - 661) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨683, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2659 - 683) = 6791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨709, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2661 - 709) = 2591 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨691, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2663 - 691) = 2791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨701, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2665 - 701) = 4691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨691, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2667 - 691) = 6791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨673, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2669 - 673) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨719, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2671 - 719) = 2591 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨677, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2673 - 677) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨709, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2675 - 709) = 6691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨701, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2677 - 701) = 6791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨683, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2679 - 683) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨709, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2681 - 709) = 2791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨719, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2683 - 719) = 4691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨709, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2685 - 709) = 6791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨691, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2687 - 691) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨743, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2689 - 743) = 6491 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨719, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2691 - 719) = 2791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨727, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2693 - 727) = 6691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨719, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2695 - 719) = 6791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨701, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2697 - 701) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨727, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2699 - 727) = 2791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨773, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2701 - 773) = 8291 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨727, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2703 - 727) = 6791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨709, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2705 - 709) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨743, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2707 - 743) = 4691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨733, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2709 - 733) = 6791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨739, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2711 - 739) = 2791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨761, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2713 - 761) = 2591 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨719, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2715 - 719) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨751, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2717 - 751) = 6691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨743, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2719 - 743) = 6791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨757, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2721 - 757) = 4691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨727, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2723 - 727) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨761, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2725 - 761) = 4691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨751, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2727 - 751) = 6791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨733, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2729 - 733) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨797, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2731 - 797) = 4391 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨757, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2733 - 757) = 6791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨739, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2735 - 739) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨761, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2737 - 761) = 6791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨743, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2739 - 743) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨769, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2741 - 769) = 2791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨797, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2743 - 797) = 6491 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨769, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2745 - 769) = 6791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨751, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2747 - 751) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨773, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2749 - 773) = 6791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨787, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2751 - 787) = 4691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨757, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2753 - 757) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨809, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2755 - 809) = 6491 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨761, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2757 - 761) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨787, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2759 - 787) = 2791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨797, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2761 - 797) = 4691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨787, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2763 - 787) = 6791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨769, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2765 - 769) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨821, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2767 - 821) = 6491 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨773, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2769 - 773) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨853, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2771 - 853) = 8191 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨797, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2773 - 797) = 6791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨809, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2775 - 809) = 6691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨811, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2777 - 811) = 6691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨827, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2779 - 827) = 2591 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨809, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2781 - 809) = 2791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨787, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2783 - 787) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨809, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2785 - 809) = 6791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨811, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2787 - 811) = 6791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨823, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2789 - 823) = 6691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨827, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2791 - 827) = 4691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨797, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2793 - 797) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨823, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2795 - 823) = 2791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨821, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2797 - 821) = 6791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨823, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2799 - 823) = 6791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨829, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2801 - 829) = 2791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨827, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2803 - 827) = 6791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨809, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2805 - 809) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨811, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2807 - 811) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨857, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2809 - 857) = 2591 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨839, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2811 - 839) = 2791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨859, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2813 - 859) = 4591 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨839, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2815 - 839) = 6791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨821, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2817 - 821) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨823, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2819 - 823) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨857, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2821 - 857) = 4691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨827, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2823 - 827) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨829, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2825 - 829) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨863, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2827 - 863) = 4691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨853, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2829 - 853) = 6791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨859, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2831 - 859) = 2791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨857, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2833 - 857) = 6791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨839, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2835 - 839) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨883, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2837 - 883) = 4591 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨863, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2839 - 863) = 6791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨877, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2841 - 877) = 4691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨877, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2843 - 877) = 6691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨881, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2845 - 881) = 4691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨881, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2847 - 881) = 6691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨853, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2849 - 853) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨887, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2851 - 887) = 4691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨857, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2853 - 857) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨859, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2855 - 859) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨881, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2857 - 881) = 6791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨863, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2859 - 863) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨907, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2861 - 907) = 4591 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨887, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2863 - 887) = 6791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨911, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2865 - 911) = 4591 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨991, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2867 - 991) = 6781 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨941, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2869 - 941) = 8291 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨907, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2871 - 907) = 4691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨877, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2873 - 877) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨911, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2875 - 911) = 4691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨881, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2877 - 881) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨883, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2879 - 883) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨929, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2881 - 929) = 2591 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨887, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2883 - 887) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨919, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2885 - 919) = 6691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨911, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2887 - 911) = 6791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨937, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2889 - 937) = 2591 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨919, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2891 - 919) = 2791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨929, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2893 - 929) = 4691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨919, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2895 - 919) = 6791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨991, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2897 - 991) = 6091 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨947, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2899 - 947) = 2591 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨929, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2901 - 929) = 2791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨907, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2903 - 907) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨929, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2905 - 929) = 6791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨911, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2907 - 911) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨937, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2909 - 937) = 2791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨947, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2911 - 947) = 4691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨937, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2913 - 937) = 6791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨919, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2915 - 919) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨941, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2917 - 941) = 6791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨947, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2919 - 947) = 2791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨967, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2921 - 967) = 4591 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨947, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2923 - 947) = 6791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨929, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2925 - 929) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1009, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2927 - 1009) = 8191 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨953, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2929 - 953) = 6791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨967, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2931 - 967) = 4691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨937, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2933 - 937) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨971, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2935 - 971) = 4691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨941, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2937 - 941) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨967, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2939 - 967) = 2791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨977, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2941 - 977) = 4691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨947, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2943 - 947) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨991, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2945 - 991) = 4591 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨971, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2947 - 971) = 6791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨953, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2949 - 953) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨997, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2951 - 997) = 4591 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨977, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2953 - 977) = 6791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨983, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2955 - 983) = 2791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨991, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2957 - 991) = 6691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨983, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2959 - 983) = 6791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨997, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2961 - 997) = 4691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨967, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2963 - 967) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1013, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2965 - 1013) = 2591 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨971, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2967 - 971) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨997, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2969 - 997) = 2791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1019, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2971 - 1019) = 2591 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨977, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2973 - 977) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1009, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2975 - 1009) = 6691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1013, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2977 - 1013) = 4691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨983, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2979 - 983) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1009, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2981 - 1009) = 2791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1019, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2983 - 1019) = 4691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1009, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2985 - 1009) = 6791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨991, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2987 - 991) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1013, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2989 - 1013) = 6791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1019, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2991 - 1019) = 2791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨997, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2993 - 997) = 6991 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1019, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2995 - 1019) = 6791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1021, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2997 - 1021) = 6791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1033, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (2999 - 1033) = 6691 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)

end OMA.Sol_oeis_a393460_R1_H2_R1_H1

open OMA.Sol_oeis_a393460_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a393460_R1_H2_R1.H1 := by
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
