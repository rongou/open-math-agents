import OMAReductions.R_oeis_a393460_R1_H2_R1
import Mathlib

namespace OMA.Sol_oeis_a393460_R1_H2_R1_H2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C3001 : ∀ n : ℕ, 3001 ≤ n → n ≤ 3500 → Odd n → 
    ∃ p, OMA.S_oeis_a393460.IsWitness n p := by
  intro n h1 h2 x0
  interval_cases n
  · exact ⟨1049, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3001 - 1049) = 2591 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1031, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3003 - 1031) = 2791 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3005 - 3) = 2003 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3007 - 2) = 5003 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3009 - 5) = 4003 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3011 - 7) = 4003 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3013 - 2) = 1103 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3015 - 11) = 4003 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3017 - 13) = 4003 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3019 - 2) = 7103 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3021 - 2) = 9103 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3023 - 19) = 4003 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3025 - 2) = 3203 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3027 - 5) = 2203 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3029 - 3) = 6203 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3031 - 2) = 9203 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3033 - 2) = 1303 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3035 - 13) = 2203 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3037 - 2) = 5303 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3039 - 13) = 6203 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3041 - 19) = 2203 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3043 - 17) = 6203 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3045 - 19) = 6203 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨43, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3047 - 43) = 4003 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3049 - 23) = 6203 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3051 - 2) = 9403 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3053 - 31) = 2203 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3055 - 3) = 2503 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3057 - 2) = 5503 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3059 - 7) = 2503 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨59, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3061 - 59) = 2003 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3063 - 11) = 2503 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3065 - 13) = 2503 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3067 - 3) = 4603 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3069 - 2) = 7603 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3071 - 7) = 4603 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨47, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3073 - 47) = 6203 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3075 - 11) = 4603 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3077 - 3) = 4703 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3079 - 2) = 7703 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3081 - 5) = 6703 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3083 - 7) = 6703 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3085 - 2) = 3803 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3087 - 5) = 2803 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3089 - 3) = 6803 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3091 - 2) = 9803 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3093 - 5) = 8803 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3095 - 3) = 2903 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3097 - 2) = 5903 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3099 - 5) = 4903 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3101 - 7) = 4903 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3103 - 2) = 1013 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3105 - 11) = 4903 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3107 - 3) = 4013 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3109 - 2) = 7013 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3111 - 2) = 9013 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3113 - 19) = 4903 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3115 - 3) = 2113 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3117 - 2) = 5113 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3119 - 3) = 6113 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3121 - 5) = 6113 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3123 - 2) = 1213 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3125 - 3) = 2213 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3127 - 5) = 2213 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3129 - 2) = 7213 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3131 - 19) = 2113 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3133 - 11) = 2213 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3135 - 2) = 3313 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨43, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3137 - 43) = 4903 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3139 - 17) = 2213 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3141 - 19) = 2213 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3143 - 31) = 2113 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3145 - 2) = 3413 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3147 - 2) = 5413 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3149 - 37) = 2113 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3151 - 2) = 9413 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3153 - 31) = 2213 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨43, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3155 - 43) = 2113 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3157 - 3) = 4513 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3159 - 5) = 4513 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3161 - 3) = 8513 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3163 - 2) = 1613 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3165 - 2) = 3613 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3167 - 13) = 4513 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3169 - 11) = 8513 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3171 - 2) = 9613 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3173 - 19) = 4513 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3175 - 3) = 2713 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3177 - 5) = 2713 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3179 - 7) = 2713 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3181 - 3) = 8713 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3183 - 5) = 8713 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3185 - 7) = 8713 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3187 - 2) = 5813 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3189 - 5) = 4813 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3191 - 7) = 4813 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3193 - 2) = 1913 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3195 - 11) = 4813 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3197 - 13) = 4813 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3199 - 41) = 8513 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3201 - 17) = 4813 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3203 - 19) = 4813 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3205 - 2) = 3023 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3207 - 2) = 5023 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3209 - 31) = 8713 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨53, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3211 - 53) = 8513 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3213 - 2) = 1123 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3215 - 31) = 4813 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨59, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3217 - 59) = 8513 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3219 - 41) = 8713 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3221 - 3) = 8123 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3223 - 2) = 1223 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3225 - 7) = 8123 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨43, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3227 - 43) = 4813 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3229 - 11) = 8123 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3231 - 13) = 8123 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨61, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3233 - 61) = 2713 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3235 - 2) = 3323 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3237 - 2) = 5323 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3239 - 3) = 6323 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3241 - 2) = 9323 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3243 - 2) = 1423 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3245 - 3) = 2423 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3247 - 3) = 4423 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3249 - 5) = 4423 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3251 - 3) = 8423 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3253 - 2) = 1523 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3255 - 7) = 8423 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3257 - 3) = 4523 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3259 - 2) = 7523 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3261 - 7) = 4523 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3263 - 19) = 4423 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3265 - 2) = 3623 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3267 - 2) = 5623 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨97, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3269 - 97) = 2713 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3271 - 2) = 9623 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3273 - 2) = 1723 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3275 - 7) = 8623 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3277 - 3) = 4723 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3279 - 2) = 7723 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3281 - 7) = 4723 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3283 - 2) = 1823 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3285 - 2) = 3823 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3287 - 13) = 4723 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3289 - 2) = 7823 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3291 - 5) = 6823 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3293 - 7) = 6823 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3295 - 2) = 3923 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3297 - 2) = 5923 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3299 - 13) = 6823 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3301 - 2) = 9923 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3303 - 2) = 1033 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3305 - 7) = 8923 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨53, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3307 - 53) = 4523 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3309 - 11) = 8923 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3311 - 13) = 8923 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨59, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3313 - 59) = 4523 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3315 - 17) = 8923 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3317 - 3) = 4133 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3319 - 3) = 6133 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3321 - 2) = 9133 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3323 - 7) = 6133 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3325 - 11) = 4133 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3327 - 2) = 5233 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3329 - 13) = 6133 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3331 - 3) = 8233 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3333 - 5) = 8233 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3335 - 3) = 2333 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3337 - 2) = 5333 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3339 - 2) = 7333 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3341 - 13) = 8233 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3343 - 2) = 1433 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3345 - 2) = 3433 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3347 - 19) = 8233 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3349 - 2) = 7433 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3351 - 2) = 9433 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3353 - 37) = 6133 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3355 - 2) = 3533 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3357 - 29) = 8233 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3359 - 31) = 8233 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3361 - 2) = 9533 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3363 - 31) = 2333 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3365 - 3) = 2633 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3367 - 5) = 2633 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3369 - 7) = 2633 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨43, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3371 - 43) = 8233 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3373 - 2) = 1733 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3375 - 2) = 3733 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3377 - 3) = 4733 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3379 - 3) = 6733 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3381 - 2) = 9733 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3383 - 7) = 6733 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3385 - 2) = 3833 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3387 - 5) = 2833 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3389 - 3) = 6833 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3391 - 2) = 9833 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3393 - 2) = 1933 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3395 - 13) = 2833 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3397 - 3) = 4933 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3399 - 2) = 7933 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3401 - 3) = 8933 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3403 - 5) = 8933 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3405 - 7) = 8933 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3407 - 13) = 4933 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3409 - 2) = 7043 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3411 - 2) = 9043 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3413 - 7) = 6043 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3415 - 3) = 2143 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3417 - 5) = 2143 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3419 - 3) = 6143 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3421 - 5) = 6143 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3423 - 7) = 6143 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3425 - 3) = 2243 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3427 - 3) = 4243 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3429 - 2) = 7243 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3431 - 3) = 8243 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3433 - 5) = 8243 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3435 - 2) = 3343 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3437 - 13) = 4243 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3439 - 3) = 6343 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3441 - 2) = 9343 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3443 - 7) = 6343 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3445 - 17) = 8243 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3447 - 2) = 5443 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3449 - 13) = 6343 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3451 - 3) = 8443 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3453 - 2) = 1543 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3455 - 3) = 2543 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3457 - 5) = 2543 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3459 - 7) = 2543 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3461 - 3) = 8543 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3463 - 5) = 8543 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3465 - 2) = 3643 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3467 - 3) = 4643 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3469 - 2) = 7643 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3471 - 2) = 9643 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3473 - 37) = 6343 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3475 - 11) = 4643 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3477 - 2) = 5743 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3479 - 31) = 8443 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3481 - 2) = 9743 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3483 - 19) = 4643 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3485 - 3) = 2843 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3487 - 2) = 5843 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3489 - 7) = 2843 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨43, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3491 - 43) = 8443 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3493 - 11) = 2843 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3495 - 2) = 3943 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3497 - 3) = 4943 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3499 - 5) = 4943 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C3501 : ∀ n : ℕ, 3501 ≤ n → n ≤ 4000 → Odd n → 
    ∃ p, OMA.S_oeis_a393460.IsWitness n p := by
  intro n h1 h2 x0
  interval_cases n
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3501 - 7) = 4943 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨67, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3503 - 67) = 6343 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3505 - 3) = 2053 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3507 - 5) = 2053 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3509 - 3) = 6053 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3511 - 3) = 8053 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3513 - 2) = 1153 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3515 - 3) = 2153 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3517 - 2) = 5153 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3519 - 5) = 4153 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3521 - 7) = 4153 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3523 - 11) = 2153 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3525 - 2) = 3253 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3527 - 3) = 4253 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3529 - 2) = 7253 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3531 - 7) = 4253 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3533 - 19) = 4153 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3535 - 11) = 4253 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3537 - 13) = 4253 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3539 - 3) = 6353 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3541 - 3) = 8353 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3543 - 2) = 1453 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3545 - 7) = 8353 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3547 - 11) = 6353 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3549 - 11) = 8353 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3551 - 13) = 8353 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3553 - 2) = 1553 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3555 - 17) = 8353 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3557 - 19) = 8353 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3559 - 3) = 6553 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3561 - 5) = 6553 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3563 - 7) = 6553 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3565 - 29) = 6353 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3567 - 2) = 5653 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3569 - 3) = 6653 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3571 - 5) = 6653 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3573 - 2) = 1753 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3575 - 3) = 2753 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3577 - 5) = 2753 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3579 - 2) = 7753 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3581 - 3) = 8753 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3583 - 5) = 8753 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3585 - 2) = 3853 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3587 - 31) = 6553 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3589 - 2) = 7853 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3591 - 13) = 8753 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3593 - 37) = 6553 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3595 - 3) = 2953 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3597 - 2) = 5953 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3599 - 7) = 2953 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3601 - 23) = 8753 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3603 - 2) = 1063 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3605 - 3) = 2063 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3607 - 5) = 2063 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3609 - 7) = 2063 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3611 - 19) = 2953 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3613 - 2) = 1163 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3615 - 2) = 3163 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨61, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3617 - 61) = 6553 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3619 - 3) = 6163 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3621 - 5) = 6163 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3623 - 7) = 6163 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3625 - 23) = 2063 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3627 - 11) = 6163 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3629 - 3) = 6263 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3631 - 3) = 8263 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3633 - 5) = 8263 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3635 - 7) = 8263 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3637 - 3) = 4363 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3639 - 5) = 4363 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3641 - 3) = 8363 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3643 - 5) = 8363 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3645 - 2) = 3463 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3647 - 3) = 4463 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3649 - 5) = 4463 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3651 - 2) = 9463 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3653 - 19) = 4363 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3655 - 11) = 4463 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3657 - 2) = 5563 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3659 - 3) = 6563 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3661 - 3) = 8563 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3663 - 2) = 1663 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3665 - 3) = 2663 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3667 - 3) = 4663 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3669 - 5) = 4663 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3671 - 3) = 8663 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3673 - 5) = 8663 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3675 - 7) = 8663 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3677 - 13) = 4663 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3679 - 3) = 6763 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3681 - 5) = 6763 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3683 - 7) = 6763 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3685 - 2) = 3863 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3687 - 11) = 6763 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3689 - 3) = 6863 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3691 - 3) = 8863 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3693 - 5) = 8863 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3695 - 3) = 2963 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3697 - 5) = 2963 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3699 - 2) = 7963 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3701 - 3) = 8963 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3703 - 5) = 8963 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3705 - 7) = 8963 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3707 - 3) = 4073 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3709 - 3) = 6073 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3711 - 5) = 6073 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3713 - 7) = 6073 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3715 - 11) = 4073 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3717 - 11) = 6073 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3719 - 3) = 6173 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3721 - 2) = 9173 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3723 - 7) = 6173 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3725 - 3) = 2273 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3727 - 2) = 5273 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3729 - 5) = 4273 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3731 - 3) = 8273 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3733 - 2) = 1373 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3735 - 2) = 3373 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3737 - 3) = 4373 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3739 - 3) = 6373 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3741 - 5) = 6373 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3743 - 7) = 6373 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3745 - 3) = 2473 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3747 - 5) = 2473 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3749 - 3) = 6473 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3751 - 2) = 9473 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3753 - 7) = 6473 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3755 - 13) = 2473 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3757 - 2) = 5573 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3759 - 2) = 7573 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3761 - 3) = 8573 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3763 - 5) = 8573 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3765 - 2) = 3673 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3767 - 3) = 4673 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3769 - 2) = 7673 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3771 - 5) = 6673 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3773 - 7) = 6673 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3775 - 11) = 4673 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3777 - 11) = 6673 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3779 - 13) = 6673 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3781 - 17) = 4673 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3783 - 2) = 1873 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3785 - 19) = 6673 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3787 - 23) = 4673 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3789 - 2) = 7873 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨67, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3791 - 67) = 4273 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3793 - 2) = 1973 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3795 - 29) = 6673 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3797 - 3) = 4973 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3799 - 5) = 4973 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3801 - 2) = 9973 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3803 - 37) = 6673 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3805 - 2) = 3083 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3807 - 5) = 2083 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3809 - 7) = 2083 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3811 - 17) = 4973 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3813 - 11) = 2083 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3815 - 13) = 2083 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3817 - 23) = 4973 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3819 - 17) = 2083 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3821 - 19) = 2083 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3823 - 2) = 1283 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3825 - 23) = 2083 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3827 - 3) = 4283 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3829 - 2) = 7283 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3831 - 2) = 9283 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3833 - 31) = 2083 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3835 - 3) = 2383 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3837 - 5) = 2383 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3839 - 7) = 2383 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3841 - 17) = 4283 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3843 - 2) = 1483 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3845 - 13) = 2383 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3847 - 2) = 5483 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3849 - 5) = 4483 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3851 - 7) = 4483 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3853 - 2) = 1583 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3855 - 2) = 3583 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3857 - 3) = 4583 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3859 - 2) = 7583 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3861 - 7) = 4583 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3863 - 19) = 4483 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3865 - 3) = 2683 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3867 - 2) = 5683 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3869 - 7) = 2683 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3871 - 17) = 4583 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3873 - 2) = 1783 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3875 - 13) = 2683 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3877 - 2) = 5783 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3879 - 5) = 4783 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3881 - 3) = 8783 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3883 - 5) = 8783 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3885 - 7) = 8783 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3887 - 13) = 4783 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3889 - 2) = 7883 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3891 - 2) = 9883 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3893 - 7) = 6883 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3895 - 17) = 8783 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3897 - 11) = 6883 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3899 - 3) = 6983 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3901 - 5) = 6983 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3903 - 2) = 1093 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3905 - 19) = 6883 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3907 - 3) = 4093 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3909 - 5) = 4093 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3911 - 3) = 8093 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3913 - 2) = 1193 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3915 - 7) = 8093 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3917 - 13) = 4093 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3919 - 2) = 7193 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3921 - 13) = 8093 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3923 - 19) = 4093 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3925 - 3) = 2293 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3927 - 5) = 2293 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3929 - 7) = 2293 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3931 - 2) = 9293 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3933 - 5) = 8293 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3935 - 3) = 2393 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3937 - 2) = 5393 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3939 - 2) = 7393 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3941 - 13) = 8293 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3943 - 2) = 1493 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3945 - 13) = 2393 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3947 - 3) = 4493 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3949 - 5) = 4493 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3951 - 7) = 4493 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3953 - 31) = 2293 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3955 - 2) = 3593 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3957 - 5) = 2593 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3959 - 7) = 2593 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3961 - 17) = 4493 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3963 - 2) = 1693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3965 - 3) = 2693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3967 - 2) = 5693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3969 - 7) = 2693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3971 - 3) = 8693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3973 - 5) = 8693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3975 - 2) = 3793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3977 - 3) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3979 - 2) = 7793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3981 - 5) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3983 - 7) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3985 - 11) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3987 - 11) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3989 - 13) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3991 - 3) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3993 - 2) = 1993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3995 - 7) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3997 - 3) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (3999 - 2) = 7993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C4001 : ∀ n : ℕ, 4001 ≤ n → n ≤ 4500 → Odd n → 
    ∃ p, OMA.S_oeis_a393460.IsWitness n p := by
  intro n h1 h2 x0
  interval_cases n
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4001 - 7) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4003 - 29) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4005 - 11) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4007 - 13) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4009 - 41) = 8693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4011 - 17) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4013 - 19) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4015 - 41) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4017 - 23) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4019 - 31) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨47, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4021 - 47) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4023 - 29) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4025 - 31) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨53, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4027 - 53) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4029 - 41) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4031 - 37) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨59, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4033 - 59) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4035 - 41) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨43, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4037 - 43) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨71, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4039 - 71) = 8693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨47, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4041 - 47) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨67, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4043 - 67) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨71, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4045 - 71) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨53, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4047 - 53) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨61, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4049 - 61) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨83, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4051 - 83) = 8693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨59, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4053 - 59) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨61, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4055 - 61) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨83, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4057 - 83) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨71, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4059 - 71) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨67, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4061 - 67) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨89, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4063 - 89) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨71, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4065 - 71) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨73, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4067 - 73) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨101, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4069 - 101) = 8693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨83, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4071 - 83) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨79, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4073 - 79) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨101, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4075 - 101) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨83, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4077 - 83) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨103, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4079 - 103) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨107, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4081 - 107) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨89, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4083 - 89) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨97, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4085 - 97) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨113, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4087 - 113) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨101, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4089 - 101) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨97, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4091 - 97) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨131, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4093 - 131) = 2693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨101, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4095 - 101) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨103, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4097 - 103) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨131, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4099 - 131) = 8693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨107, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4101 - 107) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨109, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4103 - 109) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨131, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4105 - 131) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨113, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4107 - 113) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨157, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4109 - 157) = 2593 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨137, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4111 - 137) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨137, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4113 - 137) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨127, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4115 - 127) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨149, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4117 - 149) = 8693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨131, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4119 - 131) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨127, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4121 - 127) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨149, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4123 - 149) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨131, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4125 - 131) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨139, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4127 - 139) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨167, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4129 - 167) = 2693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨137, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4131 - 137) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨139, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4133 - 139) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨167, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4135 - 167) = 8693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨149, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4137 - 149) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨151, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4139 - 151) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨167, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4141 - 167) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨149, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4143 - 149) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨151, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4145 - 151) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨173, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4147 - 173) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨173, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4149 - 173) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨157, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4151 - 157) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨179, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4153 - 179) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨167, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4155 - 167) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨163, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4157 - 163) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨191, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4159 - 191) = 8693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨167, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4161 - 167) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨211, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4163 - 211) = 2593 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨191, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4165 - 191) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨173, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4167 - 173) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨181, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4169 - 181) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨197, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4171 - 197) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨179, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4173 - 179) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨181, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4175 - 181) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨233, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4177 - 233) = 4493 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨191, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4179 - 191) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨193, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4181 - 193) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨239, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4183 - 239) = 4493 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨191, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4185 - 191) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨193, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4187 - 193) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨227, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4189 - 227) = 2693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨197, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4191 - 197) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨199, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4193 - 199) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨227, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4195 - 227) = 8693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨223, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4197 - 223) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨211, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4199 - 211) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨227, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4201 - 227) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨227, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4203 - 227) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨211, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4205 - 211) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨233, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4207 - 233) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨233, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4209 - 233) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨223, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4211 - 223) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨239, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4213 - 239) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨227, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4215 - 227) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨223, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4217 - 223) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨251, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4219 - 251) = 8693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨227, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4221 - 227) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨229, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4223 - 229) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨251, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4225 - 251) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨233, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4227 - 233) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨241, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4229 - 241) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨257, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4231 - 257) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨239, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4233 - 239) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨241, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4235 - 241) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨263, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4237 - 263) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨251, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4239 - 251) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨313, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4241 - 313) = 8293 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨269, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4243 - 269) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨251, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4245 - 251) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨271, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4247 - 271) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨281, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4249 - 281) = 8693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨257, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4251 - 257) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨277, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4253 - 277) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨281, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4255 - 281) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨263, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4257 - 263) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨271, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4259 - 271) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨293, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4261 - 293) = 8693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨269, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4263 - 269) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨271, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4265 - 271) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨293, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4267 - 293) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨281, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4269 - 281) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨277, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4271 - 277) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨311, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4273 - 311) = 2693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨281, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4275 - 281) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨283, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4277 - 283) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨311, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4279 - 311) = 8693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨293, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4281 - 293) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨307, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4283 - 307) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨311, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4285 - 311) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨293, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4287 - 293) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨313, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4289 - 313) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨317, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4291 - 317) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨317, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4293 - 317) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨307, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4295 - 307) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨353, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4297 - 353) = 4493 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨311, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4299 - 311) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨307, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4301 - 307) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨359, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4303 - 359) = 4493 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨311, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4305 - 311) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨313, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4307 - 313) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨347, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4309 - 347) = 2693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨317, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4311 - 317) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨337, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4313 - 337) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨347, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4315 - 347) = 8693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨349, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4317 - 349) = 8693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨331, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4319 - 331) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨347, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4321 - 347) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨347, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4323 - 347) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨331, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4325 - 331) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨353, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4327 - 353) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨353, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4329 - 353) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨337, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4331 - 337) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨359, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4333 - 359) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨347, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4335 - 347) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨349, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4337 - 349) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨431, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4339 - 431) = 8093 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨347, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4341 - 347) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨349, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4343 - 349) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨383, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4345 - 383) = 2693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨353, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4347 - 353) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨373, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4349 - 373) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨383, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4351 - 383) = 8693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨359, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4353 - 359) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨367, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4355 - 367) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨383, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4357 - 383) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨383, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4359 - 383) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨367, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4361 - 367) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨389, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4363 - 389) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨389, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4365 - 389) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨373, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4367 - 373) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨401, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4369 - 401) = 8693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨383, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4371 - 383) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨379, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4373 - 379) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨401, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4375 - 401) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨383, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4377 - 383) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨457, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4379 - 457) = 2293 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨419, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4381 - 419) = 2693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨389, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4383 - 389) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨397, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4385 - 397) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨419, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4387 - 419) = 8693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨401, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4389 - 401) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨397, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4391 - 397) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨419, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4393 - 419) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨401, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4395 - 401) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨409, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4397 - 409) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨431, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4399 - 431) = 8693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨433, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4401 - 433) = 8693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨409, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4403 - 409) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨431, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4405 - 431) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨419, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4407 - 419) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨421, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4409 - 421) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨443, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4411 - 443) = 8693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨419, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4413 - 419) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨421, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4415 - 421) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨443, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4417 - 443) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨431, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4419 - 431) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨433, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4421 - 433) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨449, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4423 - 449) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨431, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4425 - 431) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨433, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4427 - 433) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨461, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4429 - 461) = 8693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨443, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4431 - 443) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨439, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4433 - 439) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨461, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4435 - 461) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨443, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4437 - 443) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨463, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4439 - 463) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨467, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4441 - 467) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨449, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4443 - 449) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨457, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4445 - 457) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨479, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4447 - 479) = 8693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨461, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4449 - 461) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨457, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4451 - 457) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨479, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4453 - 479) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨461, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4455 - 461) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨463, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4457 - 463) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨491, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4459 - 491) = 8693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨467, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4461 - 467) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨487, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4463 - 487) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨491, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4465 - 491) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨479, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4467 - 479) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨541, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4469 - 541) = 8293 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨503, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4471 - 503) = 8693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨479, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4473 - 479) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨487, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4475 - 487) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨503, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4477 - 503) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨491, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4479 - 491) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨487, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4481 - 487) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨509, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4483 - 509) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨491, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4485 - 491) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨499, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4487 - 499) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨521, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4489 - 521) = 8693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨503, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4491 - 503) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨499, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4493 - 499) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨521, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4495 - 521) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨503, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4497 - 503) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨523, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4499 - 523) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C4501 : ∀ n : ℕ, 4501 ≤ n → n ≤ 5000 → Odd n → 
    ∃ p, OMA.S_oeis_a393460.IsWitness n p := by
  intro n h1 h2 x0
  interval_cases n
  · exact ⟨557, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4501 - 557) = 4493 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨509, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4503 - 509) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨577, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4505 - 577) = 8293 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨563, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4507 - 563) = 4493 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨521, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4509 - 521) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨523, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4511 - 523) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨569, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4513 - 569) = 4493 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨521, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4515 - 521) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨523, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4517 - 523) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨557, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4519 - 557) = 2693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨547, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4521 - 547) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨547, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4523 - 547) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨557, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4525 - 557) = 8693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨599, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4527 - 599) = 8293 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨541, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4529 - 541) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨557, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4531 - 557) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨557, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4533 - 557) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨541, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4535 - 541) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨563, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4537 - 563) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨563, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4539 - 563) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨547, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4541 - 547) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨569, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4543 - 569) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨557, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4545 - 557) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨571, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4547 - 571) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨587, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4549 - 587) = 2693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨557, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4551 - 557) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨577, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4553 - 577) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨587, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4555 - 587) = 8693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨563, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4557 - 563) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨571, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4559 - 571) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨587, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4561 - 587) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨569, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4563 - 569) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨571, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4565 - 571) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨593, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4567 - 593) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨593, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4569 - 593) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨577, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4571 - 577) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨599, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4573 - 599) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨587, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4575 - 587) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨601, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4577 - 601) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨617, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4579 - 617) = 2693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨587, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4581 - 587) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨607, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4583 - 607) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨617, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4585 - 617) = 8693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨593, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4587 - 593) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨601, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4589 - 601) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨617, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4591 - 617) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨599, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4593 - 599) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨601, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4595 - 601) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨653, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4597 - 653) = 4493 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨631, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4599 - 631) = 8693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨607, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4601 - 607) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨641, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4603 - 641) = 2693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨617, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4605 - 617) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨613, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4607 - 613) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨641, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4609 - 641) = 8693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨617, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4611 - 617) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨619, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4613 - 619) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨641, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4615 - 641) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨641, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4617 - 641) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨631, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4619 - 631) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨647, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4621 - 647) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨647, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4623 - 647) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨631, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4625 - 631) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨653, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4627 - 653) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨641, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4629 - 641) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨643, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4631 - 643) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨659, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4633 - 659) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨641, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4635 - 641) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨643, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4637 - 643) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨677, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4639 - 677) = 2693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨647, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4641 - 647) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨691, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4643 - 691) = 2593 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨677, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4645 - 677) = 8693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨653, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4647 - 653) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨661, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4649 - 661) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨677, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4651 - 677) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨659, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4653 - 659) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨661, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4655 - 661) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨683, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4657 - 683) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨683, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4659 - 683) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨673, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4661 - 673) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨701, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4663 - 701) = 2693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨677, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4665 - 677) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨673, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4667 - 673) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨701, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4669 - 701) = 8693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨677, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4671 - 677) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨751, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4673 - 751) = 2293 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨701, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4675 - 701) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨683, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4677 - 683) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨691, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4679 - 691) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨719, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4681 - 719) = 2693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨709, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4683 - 709) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨691, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4685 - 691) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨719, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4687 - 719) = 8693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨701, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4689 - 701) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨739, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4691 - 739) = 2593 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨719, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4693 - 719) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨701, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4695 - 701) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨709, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4697 - 709) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨821, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4699 - 821) = 8783 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨727, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4701 - 727) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨709, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4703 - 709) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨743, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4705 - 743) = 2693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨719, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4707 - 719) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨733, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4709 - 733) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨743, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4711 - 743) = 8693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨719, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4713 - 719) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨727, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4715 - 727) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨743, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4717 - 743) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨743, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4719 - 743) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨727, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4721 - 727) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨761, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4723 - 761) = 2693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨751, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4725 - 751) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨733, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4727 - 733) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨761, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4729 - 761) = 8693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨743, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4731 - 743) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨739, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4733 - 739) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨761, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4735 - 761) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨743, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4737 - 743) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨751, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4739 - 751) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨773, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4741 - 773) = 8693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨769, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4743 - 769) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨751, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4745 - 751) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨773, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4747 - 773) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨761, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4749 - 761) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨757, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4751 - 757) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨809, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4753 - 809) = 4493 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨761, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4755 - 761) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨769, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4757 - 769) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨797, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4759 - 797) = 2693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨773, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4761 - 773) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨769, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4763 - 769) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨797, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4765 - 797) = 8693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨773, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4767 - 773) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨883, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4769 - 883) = 6883 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨797, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4771 - 797) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨797, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4773 - 797) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨787, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4775 - 787) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨809, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4777 - 809) = 8693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨811, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4779 - 811) = 8693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨787, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4781 - 787) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨809, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4783 - 809) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨797, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4785 - 797) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨811, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4787 - 811) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨821, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4789 - 821) = 8693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨797, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4791 - 797) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨907, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4793 - 907) = 6883 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨821, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4795 - 821) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨809, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4797 - 809) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨811, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4799 - 811) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨827, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4801 - 827) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨809, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4803 - 809) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨811, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4805 - 811) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨839, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4807 - 839) = 8693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨821, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4809 - 821) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨823, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4811 - 823) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨839, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4813 - 839) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨821, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4815 - 821) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨823, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4817 - 823) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨857, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4819 - 857) = 2693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨827, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4821 - 827) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨829, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4823 - 829) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨857, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4825 - 857) = 8693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨839, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4827 - 839) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨853, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4829 - 853) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨857, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4831 - 857) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨839, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4833 - 839) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨859, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4835 - 859) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨863, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4837 - 863) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨863, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4839 - 863) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨853, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4841 - 853) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨881, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4843 - 881) = 2693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨857, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4845 - 857) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨853, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4847 - 853) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨881, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4849 - 881) = 8693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨857, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4851 - 857) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨859, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4853 - 859) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨881, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4855 - 881) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨863, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4857 - 863) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨883, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4859 - 883) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨887, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4861 - 887) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨887, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4863 - 887) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨877, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4865 - 877) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨971, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4867 - 971) = 6983 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨881, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4869 - 881) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨877, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4871 - 877) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨911, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4873 - 911) = 2693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨881, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4875 - 881) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨883, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4877 - 883) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨911, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4879 - 911) = 8693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨887, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4881 - 887) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨907, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4883 - 907) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨911, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4885 - 911) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨911, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4887 - 911) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨937, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4889 - 937) = 2593 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨929, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4891 - 929) = 2693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨919, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4893 - 919) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨907, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4895 - 907) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨929, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4897 - 929) = 8693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨911, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4899 - 911) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨907, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4901 - 907) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨929, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4903 - 929) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨911, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4905 - 911) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨919, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4907 - 919) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨941, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4909 - 941) = 8693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨937, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4911 - 937) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨919, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4913 - 919) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨941, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4915 - 941) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨929, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4917 - 929) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨967, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4919 - 967) = 2593 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨947, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4921 - 947) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨929, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4923 - 929) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨937, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4925 - 937) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨953, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4927 - 953) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨941, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4929 - 941) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨937, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4931 - 937) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨971, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4933 - 971) = 2693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨941, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4935 - 941) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1009, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4937 - 1009) = 8293 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨971, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4939 - 971) = 8693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨947, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4941 - 947) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨967, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4943 - 967) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨971, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4945 - 971) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨953, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4947 - 953) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨997, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4949 - 997) = 2593 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨977, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4951 - 977) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨977, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4953 - 977) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨967, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4955 - 967) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨983, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4957 - 983) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨971, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4959 - 971) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨967, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4961 - 967) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1019, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4963 - 1019) = 4493 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨971, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4965 - 971) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨991, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4967 - 991) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1061, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4969 - 1061) = 8093 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨977, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4971 - 977) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨997, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4973 - 997) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1013, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4975 - 1013) = 2693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨983, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4977 - 983) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨991, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4979 - 991) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1013, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4981 - 1013) = 8693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1009, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4983 - 1009) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨991, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4985 - 991) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1013, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4987 - 1013) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1013, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4989 - 1013) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨997, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4991 - 997) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1019, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4993 - 1019) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1019, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4995 - 1019) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1009, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4997 - 1009) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1031, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (4999 - 1031) = 8693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C5001 : ∀ n : ℕ, 5001 ≤ n → n ≤ 5500 → Odd n → 
    ∃ p, OMA.S_oeis_a393460.IsWitness n p := by
  intro n h1 h2 x0
  interval_cases n
  · exact ⟨1013, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5001 - 1013) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1009, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5003 - 1009) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1031, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5005 - 1031) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1013, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5007 - 1013) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1021, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5009 - 1021) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1049, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5011 - 1049) = 2693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1019, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5013 - 1019) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1021, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5015 - 1021) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1049, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5017 - 1049) = 8693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1031, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5019 - 1031) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1033, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5021 - 1033) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1049, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5023 - 1049) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1031, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5025 - 1031) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1033, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5027 - 1033) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1061, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5029 - 1061) = 8693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1063, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5031 - 1063) = 8693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1039, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5033 - 1039) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1061, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5035 - 1061) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1049, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5037 - 1049) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1051, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5039 - 1051) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1097, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5041 - 1097) = 4493 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1049, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5043 - 1049) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1051, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5045 - 1051) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1103, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5047 - 1103) = 4493 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1061, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5049 - 1061) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1063, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5051 - 1063) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1091, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5053 - 1091) = 2693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1061, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5055 - 1061) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1063, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5057 - 1063) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1091, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5059 - 1091) = 8693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1087, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5061 - 1087) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1069, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5063 - 1069) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1091, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5065 - 1091) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1091, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5067 - 1091) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1093, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5069 - 1093) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1097, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5071 - 1097) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1097, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5073 - 1097) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1087, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5075 - 1087) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1103, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5077 - 1103) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1091, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5079 - 1091) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1087, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5081 - 1087) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1109, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5083 - 1109) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1091, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5085 - 1091) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1093, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5087 - 1093) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1181, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5089 - 1181) = 8093 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1097, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5091 - 1097) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1117, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5093 - 1117) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1151, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5095 - 1151) = 4493 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1103, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5097 - 1103) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1123, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5099 - 1123) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1193, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5101 - 1193) = 8093 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1109, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5103 - 1109) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1117, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5105 - 1117) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1163, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5107 - 1163) = 4493 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1181, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5109 - 1181) = 8293 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1117, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5111 - 1117) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1151, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5113 - 1151) = 2693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1153, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5115 - 1153) = 2693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1123, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5117 - 1123) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1151, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5119 - 1151) = 8693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1153, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5121 - 1153) = 8693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1129, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5123 - 1129) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1151, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5125 - 1151) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1151, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5127 - 1151) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1153, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5129 - 1153) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1163, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5131 - 1163) = 8693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1171, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5133 - 1171) = 2693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1213, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5135 - 1213) = 2293 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1163, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5137 - 1163) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1151, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5139 - 1151) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1153, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5141 - 1153) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1181, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5143 - 1181) = 2693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1151, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5145 - 1151) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1153, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5147 - 1153) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1181, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5149 - 1181) = 8693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1163, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5151 - 1163) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1201, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5153 - 1201) = 2593 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1181, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5155 - 1181) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1163, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5157 - 1163) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1171, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5159 - 1171) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1187, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5161 - 1187) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1187, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5163 - 1187) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1171, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5165 - 1171) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1193, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5167 - 1193) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1181, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5169 - 1181) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1249, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5171 - 1249) = 2293 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1229, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5173 - 1229) = 4493 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1181, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5175 - 1181) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1201, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5177 - 1201) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1217, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5179 - 1217) = 2693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1187, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5181 - 1187) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1231, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5183 - 1231) = 2593 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1217, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5185 - 1217) = 8693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1193, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5187 - 1193) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1201, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5189 - 1201) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1217, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5191 - 1217) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1217, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5193 - 1217) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1201, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5195 - 1201) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1223, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5197 - 1223) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1223, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5199 - 1223) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1213, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5201 - 1213) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1229, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5203 - 1229) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1217, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5205 - 1217) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1213, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5207 - 1213) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1277, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5209 - 1277) = 2393 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1217, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5211 - 1217) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1237, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5213 - 1237) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1283, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5215 - 1283) = 2393 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1223, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5217 - 1223) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1231, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5219 - 1231) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1259, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5221 - 1259) = 2693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1229, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5223 - 1229) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1231, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5225 - 1231) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1259, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5227 - 1259) = 8693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1277, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5229 - 1277) = 2593 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1237, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5231 - 1237) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1259, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5233 - 1259) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1259, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5235 - 1259) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1249, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5237 - 1249) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1277, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5239 - 1277) = 2693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1279, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5241 - 1279) = 2693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1249, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5243 - 1249) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1277, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5245 - 1277) = 8693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1259, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5247 - 1259) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1297, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5249 - 1297) = 2593 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1277, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5251 - 1277) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1259, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5253 - 1259) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1279, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5255 - 1279) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1283, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5257 - 1283) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1283, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5259 - 1283) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1399, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5261 - 1399) = 2683 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1289, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5263 - 1289) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1277, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5265 - 1277) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1279, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5267 - 1279) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1301, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5269 - 1301) = 8693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1277, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5271 - 1277) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1279, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5273 - 1279) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1301, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5275 - 1301) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1283, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5277 - 1283) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1291, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5279 - 1291) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1307, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5281 - 1307) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1289, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5283 - 1289) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1291, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5285 - 1291) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1319, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5287 - 1319) = 8693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1301, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5289 - 1301) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1297, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5291 - 1297) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1319, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5293 - 1319) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1301, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5295 - 1301) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1303, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5297 - 1303) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1367, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5299 - 1367) = 2393 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1307, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5301 - 1307) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1327, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5303 - 1327) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1361, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5305 - 1361) = 4493 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1319, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5307 - 1319) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1321, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5309 - 1321) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1367, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5311 - 1367) = 4493 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1319, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5313 - 1319) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1321, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5315 - 1321) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1373, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5317 - 1373) = 4493 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1367, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5319 - 1367) = 2593 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1327, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5321 - 1327) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1361, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5323 - 1361) = 2693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1373, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5325 - 1373) = 2593 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1399, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5327 - 1399) = 8293 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1361, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5329 - 1361) = 8693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1399, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5331 - 1399) = 2393 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1381, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5333 - 1381) = 2593 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1361, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5335 - 1361) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1361, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5337 - 1361) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1453, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5339 - 1453) = 6883 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1367, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5341 - 1367) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1367, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5343 - 1367) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1423, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5345 - 1423) = 2293 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1373, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5347 - 1373) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1361, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5349 - 1361) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1399, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5351 - 1399) = 2593 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1409, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5353 - 1409) = 4493 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1361, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5355 - 1361) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1381, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5357 - 1381) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1427, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5359 - 1427) = 2393 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1367, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5361 - 1367) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1459, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5363 - 1459) = 4093 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1433, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5365 - 1433) = 2393 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1373, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5367 - 1373) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1381, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5369 - 1381) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1409, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5371 - 1409) = 2693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1399, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5373 - 1399) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1381, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5375 - 1381) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1409, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5377 - 1409) = 8693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1427, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5379 - 1427) = 2593 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1429, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5381 - 1429) = 2593 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1409, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5383 - 1409) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1409, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5385 - 1409) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1399, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5387 - 1399) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1427, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5389 - 1427) = 2693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1423, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5391 - 1423) = 8693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1399, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5393 - 1399) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1427, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5395 - 1427) = 8693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1409, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5397 - 1409) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1423, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5399 - 1423) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1427, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5401 - 1427) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1409, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5403 - 1409) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1429, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5405 - 1429) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1433, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5407 - 1433) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1433, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5409 - 1433) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1423, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5411 - 1423) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1439, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5413 - 1439) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1427, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5415 - 1427) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1423, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5417 - 1423) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1451, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5419 - 1451) = 8693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1427, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5421 - 1427) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1429, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5423 - 1429) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1451, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5425 - 1451) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1433, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5427 - 1433) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1453, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5429 - 1453) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1487, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5431 - 1487) = 4493 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1439, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5433 - 1439) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1447, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5435 - 1447) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1493, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5437 - 1493) = 4493 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1451, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5439 - 1451) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1447, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5441 - 1447) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1481, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5443 - 1481) = 2693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1451, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5445 - 1451) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1453, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5447 - 1453) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1481, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5449 - 1481) = 8693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1483, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5451 - 1483) = 8693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1459, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5453 - 1459) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1481, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5455 - 1481) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1481, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5457 - 1481) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1471, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5459 - 1471) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1487, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5461 - 1487) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1487, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5463 - 1487) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1471, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5465 - 1471) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1493, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5467 - 1493) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1481, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5469 - 1481) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1483, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5471 - 1483) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1499, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5473 - 1499) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1481, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5475 - 1481) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1483, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5477 - 1483) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1511, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5479 - 1511) = 8693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1487, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5481 - 1487) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1489, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5483 - 1489) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1511, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5485 - 1511) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1493, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5487 - 1493) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1567, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5489 - 1567) = 2293 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1523, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5491 - 1523) = 8693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1499, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5493 - 1499) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1543, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5495 - 1543) = 2593 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1523, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5497 - 1523) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1511, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5499 - 1511) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C5501 : ∀ n : ℕ, 5501 ≤ n → n ≤ 6000 → Odd n → 
    ∃ p, OMA.S_oeis_a393460.IsWitness n p := by
  intro n h1 h2 x0
  interval_cases n
  · exact ⟨1549, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5501 - 1549) = 2593 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1559, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5503 - 1559) = 4493 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1511, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5505 - 1511) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1531, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5507 - 1531) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1601, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5509 - 1601) = 8093 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1523, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5511 - 1523) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1609, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5513 - 1609) = 4093 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1553, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5515 - 1553) = 2693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1523, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5517 - 1523) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1531, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5519 - 1531) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1553, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5521 - 1553) = 8693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1549, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5523 - 1549) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1531, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5525 - 1531) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1553, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5527 - 1553) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1553, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5529 - 1553) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1543, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5531 - 1543) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1559, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5533 - 1559) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1559, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5535 - 1559) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1543, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5537 - 1543) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1571, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5539 - 1571) = 8693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1553, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5541 - 1553) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1549, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5543 - 1549) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1571, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5545 - 1571) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1553, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5547 - 1553) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1597, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5549 - 1597) = 2593 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1583, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5551 - 1583) = 8693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1559, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5553 - 1559) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1567, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5555 - 1567) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1583, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5557 - 1583) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1571, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5559 - 1571) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1567, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5561 - 1567) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1601, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5563 - 1601) = 2693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1571, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5565 - 1571) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1579, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5567 - 1579) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1601, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5569 - 1601) = 8693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1583, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5571 - 1583) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1579, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5573 - 1579) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1601, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5575 - 1601) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1583, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5577 - 1583) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1627, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5579 - 1627) = 2593 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1607, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5581 - 1607) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1607, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5583 - 1607) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1597, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5585 - 1597) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1613, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5587 - 1613) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1601, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5589 - 1601) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1597, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5591 - 1597) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1619, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5593 - 1619) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1601, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5595 - 1601) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1609, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5597 - 1609) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1637, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5599 - 1637) = 2693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1607, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5601 - 1607) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1609, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5603 - 1609) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1637, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5605 - 1637) = 8693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1613, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5607 - 1613) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1621, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5609 - 1621) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1637, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5611 - 1637) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1619, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5613 - 1619) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1621, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5615 - 1621) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1709, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5617 - 1709) = 8093 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1657, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5619 - 1657) = 2693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1627, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5621 - 1627) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1877, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5623 - 1877) = 6473 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1637, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5625 - 1637) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1699, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5627 - 1699) = 8293 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1667, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5629 - 1667) = 2693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1637, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5631 - 1637) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1657, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5633 - 1657) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1667, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5635 - 1667) = 8693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1663, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5637 - 1663) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1663, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5639 - 1663) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1667, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5641 - 1667) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1667, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5643 - 1667) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1657, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5645 - 1657) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1823, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5647 - 1823) = 4283 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1697, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5649 - 1697) = 2593 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1657, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5651 - 1657) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1709, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5653 - 1709) = 4493 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1667, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5655 - 1667) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1663, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5657 - 1663) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1697, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5659 - 1697) = 2693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1667, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5661 - 1667) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1669, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5663 - 1669) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1697, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5665 - 1697) = 8693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1693, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5667 - 1693) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1693, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5669 - 1693) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1697, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5671 - 1697) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1697, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5673 - 1697) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1699, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5675 - 1699) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1709, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5677 - 1709) = 8693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1747, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5679 - 1747) = 2393 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1693, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5681 - 1693) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1709, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5683 - 1709) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1697, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5685 - 1697) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1693, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5687 - 1693) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1721, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5689 - 1721) = 8693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1697, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5691 - 1697) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1699, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5693 - 1699) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1721, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5695 - 1721) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1709, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5697 - 1709) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1723, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5699 - 1723) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1733, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5701 - 1733) = 8693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1709, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5703 - 1709) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1753, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5705 - 1753) = 2593 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1733, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5707 - 1733) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1721, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5709 - 1721) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1723, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5711 - 1723) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1889, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5713 - 1889) = 4283 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1721, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5715 - 1721) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1723, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5717 - 1723) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1787, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5719 - 1787) = 2393 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1733, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5721 - 1733) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1747, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5723 - 1747) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1847, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5725 - 1847) = 8783 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1733, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5727 - 1733) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1741, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5729 - 1741) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1787, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5731 - 1787) = 4493 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1759, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5733 - 1759) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1741, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5735 - 1741) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1913, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5737 - 1913) = 4283 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1777, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5739 - 1777) = 2693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1747, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5741 - 1747) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1811, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5743 - 1811) = 2393 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1777, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5745 - 1777) = 8693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1753, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5747 - 1753) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1787, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5749 - 1787) = 2693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1777, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5751 - 1777) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1759, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5753 - 1759) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1787, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5755 - 1787) = 8693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1783, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5757 - 1783) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1783, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5759 - 1783) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1787, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5761 - 1787) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1787, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5763 - 1787) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1777, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5765 - 1777) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1823, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5767 - 1823) = 4493 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1801, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5769 - 1801) = 8693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1777, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5771 - 1777) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1811, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5773 - 1811) = 2693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1787, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5775 - 1787) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1783, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5777 - 1783) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1811, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5779 - 1811) = 8693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1787, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5781 - 1787) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1789, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5783 - 1789) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1811, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5785 - 1811) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1811, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5787 - 1811) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1801, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5789 - 1801) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1823, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5791 - 1823) = 8693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1831, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5793 - 1831) = 2693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1801, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5795 - 1801) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1823, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5797 - 1823) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1811, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5799 - 1811) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1873, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5801 - 1873) = 8293 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1871, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5803 - 1871) = 2393 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1811, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5805 - 1811) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1831, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5807 - 1831) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1847, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5809 - 1847) = 2693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1823, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5811 - 1823) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1861, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5813 - 1861) = 2593 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1847, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5815 - 1847) = 8693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1823, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5817 - 1823) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1831, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5819 - 1831) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1847, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5821 - 1847) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1847, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5823 - 1847) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1831, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5825 - 1831) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1931, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5827 - 1931) = 6983 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1861, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5829 - 1861) = 8693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1879, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5831 - 1879) = 2593 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1871, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5833 - 1871) = 2693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1847, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5835 - 1847) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1861, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5837 - 1861) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1871, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5839 - 1871) = 8693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1847, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5841 - 1847) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1867, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5843 - 1867) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1871, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5845 - 1871) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1871, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5847 - 1871) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1861, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5849 - 1861) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1877, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5851 - 1877) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1877, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5853 - 1877) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1861, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5855 - 1861) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1889, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5857 - 1889) = 8693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1871, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5859 - 1871) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1867, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5861 - 1867) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1889, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5863 - 1889) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1871, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5865 - 1871) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1873, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5867 - 1873) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1901, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5869 - 1901) = 8693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1877, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5871 - 1877) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1879, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5873 - 1879) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1901, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5875 - 1901) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1889, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5877 - 1889) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1951, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5879 - 1951) = 8293 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1907, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5881 - 1907) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1889, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5883 - 1889) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1933, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5885 - 1933) = 2593 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1913, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5887 - 1913) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1901, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5889 - 1901) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1987, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5891 - 1987) = 4093 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1931, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5893 - 1931) = 2693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1901, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5895 - 1901) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1993, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5897 - 1993) = 4093 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1931, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5899 - 1931) = 8693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1907, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5901 - 1907) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1951, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5903 - 1951) = 2593 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1931, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5905 - 1931) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1913, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5907 - 1913) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1933, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5909 - 1933) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1949, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5911 - 1949) = 2693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1951, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5913 - 1951) = 2693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1987, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5915 - 1987) = 8293 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1949, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5917 - 1949) = 8693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1931, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5919 - 1931) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1933, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5921 - 1933) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1949, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5923 - 1949) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1931, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5925 - 1931) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1933, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5927 - 1933) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1997, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5929 - 1997) = 2393 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1979, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5931 - 1979) = 2593 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2011, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5933 - 2011) = 2293 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1973, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5935 - 1973) = 2693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1949, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5937 - 1949) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1951, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5939 - 1951) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1973, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5941 - 1973) = 8693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1949, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5943 - 1949) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1951, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5945 - 1951) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1973, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5947 - 1973) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1973, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5949 - 1973) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1999, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5951 - 1999) = 2593 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1979, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5953 - 1979) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1979, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5955 - 1979) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2029, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5957 - 2029) = 8293 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1997, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5959 - 1997) = 2693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1973, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5961 - 1973) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1987, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5963 - 1987) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1997, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5965 - 1997) = 8693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1973, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5967 - 1973) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1993, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5969 - 1993) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1997, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5971 - 1997) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1979, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5973 - 1979) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1987, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5975 - 1987) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2003, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5977 - 2003) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2003, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5979 - 2003) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1987, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5981 - 1987) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2039, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5983 - 2039) = 4493 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1997, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5985 - 1997) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1993, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5987 - 1993) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2027, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5989 - 2027) = 2693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1997, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5991 - 1997) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1999, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5993 - 1999) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2027, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5995 - 2027) = 8693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2003, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5997 - 2003) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2011, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (5999 - 2011) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)

end OMA.Sol_oeis_a393460_R1_H2_R1_H2

open OMA.Sol_oeis_a393460_R1_H2_R1_H2 in
theorem OMA.solution : OMA.R_oeis_a393460_R1_H2_R1.H2 := by
  intro n h1 h2 x0
  by_cases c3001 : n ≤ 3500
  · exact C3001 n (by omega) c3001 x0
  by_cases c3501 : n ≤ 4000
  · exact C3501 n (by omega) c3501 x0
  by_cases c4001 : n ≤ 4500
  · exact C4001 n (by omega) c4001 x0
  by_cases c4501 : n ≤ 5000
  · exact C4501 n (by omega) c4501 x0
  by_cases c5001 : n ≤ 5500
  · exact C5001 n (by omega) c5001 x0
  exact C5501 n (by omega) h2 x0
