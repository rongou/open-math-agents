import OMAReductions.R_oeis_a393460_R1_H1_R1

namespace OMA.Sol_oeis_a393460_R1_H1_R1_H3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C6001 : ∀ n : ℕ, 6001 ≤ n → n ≤ 6500 → Even n → 
    ∃ p, OMA.S_oeis_a393460.IsWitness n p := by
  intro n h1 h2 x0
  interval_cases n
  · exact absurd x0 (by decide)
  · exact ⟨2011, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6002 - 2011) = 1993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2027, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6004 - 2027) = 7793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2029, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6006 - 2029) = 7793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2011, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6008 - 2011) = 7993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2069, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6010 - 2069) = 1493 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2039, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6012 - 2039) = 3793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2017, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6014 - 2017) = 7993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2039, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6016 - 2039) = 7793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2027, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6018 - 2027) = 1993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2029, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6020 - 2029) = 1993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2069, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6022 - 2069) = 3593 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2027, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6024 - 2027) = 7993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2029, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6026 - 2029) = 7993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2063, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6028 - 2063) = 5693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2039, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6030 - 2039) = 1993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2131, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6032 - 2131) = 1093 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2069, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6034 - 2069) = 5693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2039, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6036 - 2039) = 7993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2137, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6038 - 2137) = 1093 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2063, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6040 - 2063) = 7793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2069, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6042 - 2069) = 3793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2053, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6044 - 2053) = 1993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2069, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6046 - 2069) = 7793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2083, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6048 - 2083) = 5693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2053, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6050 - 2053) = 7993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2087, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6052 - 2087) = 5693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2063, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6054 - 2063) = 1993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2083, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6056 - 2083) = 3793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2081, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6058 - 2081) = 7793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2063, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6060 - 2063) = 7993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2089, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6062 - 2089) = 3793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2087, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6064 - 2087) = 7793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2069, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6066 - 2069) = 7993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2131, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6068 - 2131) = 7393 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2129, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6070 - 2129) = 1493 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2081, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6072 - 2081) = 1993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2083, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6074 - 2083) = 1993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2099, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6076 - 2099) = 7793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2081, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6078 - 2081) = 7993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2083, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6080 - 2083) = 7993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2129, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6082 - 2129) = 3593 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2087, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6084 - 2087) = 7993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2089, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6086 - 2089) = 7993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2111, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6088 - 2111) = 7793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2099, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6090 - 2099) = 1993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2131, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6092 - 2131) = 1693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2129, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6094 - 2129) = 5693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2099, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6096 - 2099) = 7993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2137, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6098 - 2137) = 1693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2213, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6100 - 2213) = 7883 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2111, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6102 - 2111) = 1993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2113, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6104 - 2113) = 1993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2129, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6106 - 2129) = 7793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2111, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6108 - 2111) = 7993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2113, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6110 - 2113) = 7993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2237, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6112 - 2237) = 5783 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2137, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6114 - 2137) = 7793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2143, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6116 - 2143) = 3793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2141, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6118 - 2141) = 7793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2129, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6120 - 2129) = 1993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2131, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6122 - 2131) = 1993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2207, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6124 - 2207) = 7193 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2129, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6126 - 2129) = 7993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2131, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6128 - 2131) = 7993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2153, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6130 - 2153) = 7793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2141, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6132 - 2141) = 1993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2137, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6134 - 2137) = 7993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2207, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6136 - 2207) = 9293 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2141, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6138 - 2141) = 7993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2143, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6140 - 2143) = 7993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2207, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6142 - 2207) = 5393 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2153, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6144 - 2153) = 1993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2281, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6146 - 2281) = 5683 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2207, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6148 - 2207) = 1493 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2153, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6150 - 2153) = 7993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2161, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6152 - 2161) = 1993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2213, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6154 - 2213) = 1493 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2179, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6156 - 2179) = 7793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2161, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6158 - 2161) = 7993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2207, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6160 - 2207) = 3593 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2221, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6162 - 2221) = 1493 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2203, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6164 - 2203) = 1693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2213, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6166 - 2213) = 3593 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2203, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6168 - 2203) = 5693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2179, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6170 - 2179) = 1993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2207, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6172 - 2207) = 5693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2213, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6174 - 2213) = 1693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2179, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6176 - 2179) = 7993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2213, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6178 - 2213) = 5693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2203, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6180 - 2203) = 7793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2221, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6182 - 2221) = 1693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2207, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6184 - 2207) = 7793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2213, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6186 - 2213) = 3793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2251, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6188 - 2251) = 7393 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2213, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6190 - 2213) = 7793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2239, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6192 - 2239) = 3593 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2203, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6194 - 2203) = 1993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2243, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6196 - 2243) = 3593 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2207, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6198 - 2207) = 1993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2203, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6200 - 2203) = 7993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2237, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6202 - 2237) = 5693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2207, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6204 - 2207) = 7993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2269, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6206 - 2269) = 7393 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2243, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6208 - 2243) = 5693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2213, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6210 - 2213) = 7993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2221, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6212 - 2221) = 1993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2237, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6214 - 2237) = 7793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2239, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6216 - 2239) = 7793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2221, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6218 - 2221) = 7993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2243, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6220 - 2243) = 7793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2269, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6222 - 2269) = 3593 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2251, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6224 - 2251) = 3793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2273, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6226 - 2273) = 3593 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2237, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6228 - 2237) = 1993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2239, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6230 - 2239) = 1993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2267, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6232 - 2267) = 5693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2237, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6234 - 2237) = 7993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2239, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6236 - 2239) = 7993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2273, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6238 - 2273) = 5693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2243, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6240 - 2243) = 7993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2251, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6242 - 2251) = 1993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2267, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6244 - 2267) = 7793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2269, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6246 - 2269) = 7793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2251, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6248 - 2251) = 7993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2273, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6250 - 2273) = 7793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2287, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6252 - 2287) = 5693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2281, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6254 - 2281) = 3793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2339, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6256 - 2339) = 7193 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2267, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6258 - 2267) = 1993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2269, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6260 - 2269) = 1993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2297, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6262 - 2297) = 5693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2267, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6264 - 2267) = 7993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2269, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6266 - 2269) = 7993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2333, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6268 - 2333) = 5393 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2273, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6270 - 2273) = 7993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2281, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6272 - 2281) = 1993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2297, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6274 - 2297) = 7793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2311, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6276 - 2311) = 5693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2281, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6278 - 2281) = 7993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2339, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6280 - 2339) = 1493 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2309, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6282 - 2309) = 3793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2287, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6284 - 2287) = 7993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2309, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6286 - 2309) = 7793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2297, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6288 - 2297) = 1993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2293, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6290 - 2293) = 7993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2339, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6292 - 2339) = 3593 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2297, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6294 - 2297) = 7993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2467, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6296 - 2467) = 9283 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2333, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6298 - 2333) = 5693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2309, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6300 - 2309) = 1993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2311, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6302 - 2311) = 1993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2339, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6304 - 2339) = 5693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2309, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6306 - 2309) = 7993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2311, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6308 - 2311) = 7993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2333, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6310 - 2333) = 7793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2339, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6312 - 2339) = 3793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2341, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6314 - 2341) = 3793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2339, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6316 - 2339) = 7793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2341, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6318 - 2341) = 7793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2347, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6320 - 2347) = 3793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2357, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6322 - 2357) = 5693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2333, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6324 - 2333) = 1993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2389, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6326 - 2389) = 7393 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2351, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6328 - 2351) = 7793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2333, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6330 - 2333) = 7993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2341, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6332 - 2341) = 1993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2357, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6334 - 2357) = 7793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2339, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6336 - 2339) = 7993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2341, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6338 - 2341) = 7993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2399, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6340 - 2399) = 1493 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2351, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6342 - 2351) = 1993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2347, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6344 - 2347) = 7993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2381, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6346 - 2381) = 5693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2351, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6348 - 2351) = 7993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2377, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6350 - 2377) = 3793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2399, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6352 - 2399) = 3593 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2357, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6354 - 2357) = 7993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2383, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6356 - 2383) = 3793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2381, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6358 - 2381) = 7793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2383, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6360 - 2383) = 7793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2371, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6362 - 2371) = 1993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2399, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6364 - 2399) = 5693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2389, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6366 - 2389) = 7793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2371, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6368 - 2371) = 7993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2393, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6370 - 2393) = 7793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2381, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6372 - 2381) = 1993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2377, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6374 - 2377) = 7993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2399, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6376 - 2399) = 7793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2381, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6378 - 2381) = 7993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2383, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6380 - 2383) = 7993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2417, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6382 - 2417) = 5693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2393, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6384 - 2393) = 1993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2389, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6386 - 2389) = 7993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2411, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6388 - 2411) = 7793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2393, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6390 - 2393) = 7993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2503, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6392 - 2503) = 9883 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2417, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6394 - 2417) = 7793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2399, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6396 - 2399) = 7993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2437, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6398 - 2437) = 1693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2423, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6400 - 2423) = 7793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2411, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6402 - 2411) = 1993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2467, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6404 - 2467) = 7393 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2441, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6406 - 2441) = 5693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2411, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6408 - 2411) = 7993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2437, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6410 - 2437) = 3793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2447, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6412 - 2447) = 5693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2417, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6414 - 2417) = 7993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2551, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6416 - 2551) = 5683 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2441, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6418 - 2441) = 7793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2423, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6420 - 2423) = 7993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2521, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6422 - 2521) = 1093 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2447, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6424 - 2447) = 7793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2473, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6426 - 2473) = 3593 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2437, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6428 - 2437) = 1993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2477, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6430 - 2477) = 3593 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2441, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6432 - 2441) = 1993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2437, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6434 - 2437) = 7993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2459, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6436 - 2459) = 7793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2441, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6438 - 2441) = 7993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2467, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6440 - 2467) = 3793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2477, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6442 - 2477) = 5693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2447, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6444 - 2447) = 7993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2473, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6446 - 2473) = 3793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2531, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6448 - 2531) = 7193 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2459, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6450 - 2459) = 1993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2551, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6452 - 2551) = 1093 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2477, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6454 - 2477) = 7793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2459, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6456 - 2459) = 7993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2467, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6458 - 2467) = 1993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2531, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6460 - 2531) = 9293 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2521, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6462 - 2521) = 1493 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2467, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6464 - 2467) = 7993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2531, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6466 - 2531) = 5393 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2477, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6468 - 2477) = 1993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2473, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6470 - 2473) = 7993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2531, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6472 - 2531) = 1493 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2477, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6474 - 2477) = 7993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2503, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6476 - 2503) = 3793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2543, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6478 - 2543) = 5393 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2503, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6480 - 2503) = 7793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2521, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6482 - 2521) = 1693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2531, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6484 - 2531) = 3593 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2521, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6486 - 2521) = 5693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2551, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6488 - 2551) = 7393 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2549, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6490 - 2549) = 1493 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2531, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6492 - 2531) = 1693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2503, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6494 - 2503) = 1993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2531, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6496 - 2531) = 5693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2521, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6498 - 2521) = 7793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2503, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6500 - 2503) = 7993 by decide]; norm_num⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C6501 : ∀ n : ℕ, 6501 ≤ n → n ≤ 7000 → Even n → 
    ∃ p, OMA.S_oeis_a393460.IsWitness n p := by
  intro n h1 h2 x0
  interval_cases n
  · exact absurd x0 (by decide)
  · exact ⟨2549, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6502 - 2549) = 3593 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2531, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6504 - 2531) = 3793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2617, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6506 - 2617) = 9883 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2531, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6508 - 2531) = 7793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2549, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6510 - 2549) = 1693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2521, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6512 - 2521) = 1993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2549, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6514 - 2549) = 5693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2539, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6516 - 2539) = 7793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2521, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6518 - 2521) = 7993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2543, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6520 - 2543) = 7793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2531, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6522 - 2531) = 1993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2551, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6524 - 2551) = 3793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2549, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6526 - 2549) = 7793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2531, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6528 - 2531) = 7993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2539, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6530 - 2539) = 1993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2579, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6532 - 2579) = 3593 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2543, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6534 - 2543) = 1993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2539, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6536 - 2539) = 7993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2609, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6538 - 2609) = 9293 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2543, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6540 - 2543) = 7993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2551, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6542 - 2551) = 1993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2579, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6544 - 2579) = 5693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2549, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6546 - 2549) = 7993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2551, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6548 - 2551) = 7993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2609, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6550 - 2609) = 1493 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2579, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6552 - 2579) = 3793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2557, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6554 - 2557) = 7993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2579, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6556 - 2579) = 7793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2593, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6558 - 2593) = 5693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2659, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6560 - 2659) = 1093 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2609, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6562 - 2609) = 3593 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2591, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6564 - 2591) = 3793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2593, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6566 - 2593) = 3793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2591, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6568 - 2591) = 7793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2579, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6570 - 2579) = 1993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2671, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6572 - 2671) = 1093 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2609, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6574 - 2609) = 5693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2579, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6576 - 2579) = 7993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2617, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6578 - 2617) = 1693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2663, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6580 - 2663) = 7193 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2591, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6582 - 2591) = 1993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2593, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6584 - 2593) = 1993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2609, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6586 - 2609) = 7793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2591, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6588 - 2591) = 7993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2593, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6590 - 2593) = 7993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2657, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6592 - 2657) = 5393 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2617, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6594 - 2617) = 7793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2659, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6596 - 2659) = 7393 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2621, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6598 - 2621) = 7793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2609, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6600 - 2609) = 1993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2713, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6602 - 2713) = 9883 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2663, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6604 - 2663) = 1493 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2609, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6606 - 2609) = 7993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2617, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6608 - 2617) = 1993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2633, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6610 - 2633) = 7793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2621, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6612 - 2621) = 1993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2617, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6614 - 2617) = 7993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2663, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6616 - 2663) = 3593 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2621, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6618 - 2621) = 7993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2647, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6620 - 2647) = 3793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2657, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6622 - 2657) = 5693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2633, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6624 - 2633) = 1993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2689, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6626 - 2689) = 7393 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2663, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6628 - 2663) = 5693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2633, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6630 - 2633) = 7993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2659, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6632 - 2659) = 3793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2657, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6634 - 2657) = 7793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2659, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6636 - 2659) = 7793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2647, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6638 - 2647) = 1993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2663, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6640 - 2663) = 7793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2677, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6642 - 2677) = 5693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2647, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6644 - 2647) = 7993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2693, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6646 - 2693) = 3593 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2657, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6648 - 2657) = 1993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2659, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6650 - 2659) = 1993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2687, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6652 - 2687) = 5693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2657, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6654 - 2657) = 7993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2659, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6656 - 2659) = 7993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2693, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6658 - 2693) = 5693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2663, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6660 - 2663) = 7993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2671, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6662 - 2671) = 1993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2687, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6664 - 2687) = 7793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2689, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6666 - 2689) = 7793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2671, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6668 - 2671) = 7993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2693, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6670 - 2693) = 7793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2699, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6672 - 2699) = 3793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2677, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6674 - 2677) = 7993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2699, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6676 - 2699) = 7793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2687, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6678 - 2687) = 1993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2683, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6680 - 2683) = 7993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2729, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6682 - 2729) = 3593 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2687, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6684 - 2687) = 7993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2689, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6686 - 2689) = 7993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2711, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6688 - 2711) = 7793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2693, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6690 - 2693) = 7993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2719, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6692 - 2719) = 3793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2729, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6694 - 2729) = 5693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2699, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6696 - 2699) = 7993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2707, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6698 - 2707) = 1993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2789, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6700 - 2789) = 1193 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2711, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6702 - 2711) = 1993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2707, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6704 - 2707) = 7993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2729, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6706 - 2729) = 7793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2711, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6708 - 2711) = 7993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2713, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6710 - 2713) = 7993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2777, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6712 - 2777) = 5393 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2741, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6714 - 2741) = 3793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2719, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6716 - 2719) = 7993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2741, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6718 - 2741) = 7793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2729, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6720 - 2729) = 1993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2731, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6722 - 2731) = 1993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2789, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6724 - 2789) = 5393 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2729, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6726 - 2729) = 7993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2731, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6728 - 2731) = 7993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2753, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6730 - 2753) = 7793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2741, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6732 - 2741) = 1993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2797, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6734 - 2797) = 7393 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2801, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6736 - 2801) = 5393 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2741, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6738 - 2741) = 7993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2749, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6740 - 2749) = 1993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2777, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6742 - 2777) = 5693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2753, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6744 - 2753) = 1993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2749, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6746 - 2749) = 7993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2819, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6748 - 2819) = 9293 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2753, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6750 - 2753) = 7993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2791, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6752 - 2791) = 1693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2777, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6754 - 2777) = 7793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2791, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6756 - 2791) = 5693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2767, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6758 - 2767) = 1993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2819, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6760 - 2819) = 1493 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2789, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6762 - 2789) = 3793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2767, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6764 - 2767) = 7993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2789, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6766 - 2789) = 7793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2777, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6768 - 2777) = 1993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2797, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6770 - 2797) = 3793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2819, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6772 - 2819) = 3593 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2777, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6774 - 2777) = 7993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2803, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6776 - 2803) = 3793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2801, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6778 - 2801) = 7793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2789, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6780 - 2789) = 1993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2791, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6782 - 2791) = 1993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2819, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6784 - 2819) = 5693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2789, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6786 - 2789) = 7993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2791, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6788 - 2791) = 7993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2837, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6790 - 2837) = 3593 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2801, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6792 - 2801) = 1993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2797, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6794 - 2797) = 7993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2819, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6796 - 2819) = 7793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2801, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6798 - 2801) = 7993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2803, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6800 - 2803) = 7993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2837, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6802 - 2837) = 5693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2843, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6804 - 2843) = 1693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2833, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6806 - 2833) = 3793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2843, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6808 - 2843) = 5693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2819, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6810 - 2819) = 1993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2851, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6812 - 2851) = 1693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2837, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6814 - 2837) = 7793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2819, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6816 - 2819) = 7993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2857, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6818 - 2857) = 1693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2843, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6820 - 2843) = 7793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2857, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6822 - 2857) = 5693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2833, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6824 - 2833) = 1993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2861, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6826 - 2861) = 5693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2837, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6828 - 2837) = 1993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2833, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6830 - 2833) = 7993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2879, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6832 - 2879) = 3593 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2837, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6834 - 2837) = 7993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2971, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6836 - 2971) = 5683 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2861, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6838 - 2861) = 7793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2843, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6840 - 2843) = 7993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2851, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6842 - 2851) = 1993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2879, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6844 - 2879) = 5693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2909, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6846 - 2909) = 7393 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2851, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6848 - 2851) = 7993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2897, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6850 - 2897) = 3593 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2861, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6852 - 2861) = 1993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2857, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6854 - 2857) = 7993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2879, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6856 - 2879) = 7793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2861, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6858 - 2861) = 7993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2887, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6860 - 2887) = 3793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2897, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6862 - 2897) = 5693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2887, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6864 - 2887) = 7793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3001, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6866 - 3001) = 5683 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2903, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6868 - 2903) = 5693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2879, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6870 - 2879) = 1993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2971, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6872 - 2971) = 1093 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2897, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6874 - 2897) = 7793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2879, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6876 - 2879) = 7993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2887, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6878 - 2887) = 1993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2903, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6880 - 2903) = 7793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2909, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6882 - 2909) = 3793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2887, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6884 - 2887) = 7993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2909, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6886 - 2909) = 7793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2897, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6888 - 2897) = 1993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2917, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6890 - 2917) = 3793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2927, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6892 - 2927) = 5693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2897, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6894 - 2897) = 7993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3067, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6896 - 3067) = 9283 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2957, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6898 - 2957) = 1493 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2903, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6900 - 2903) = 7993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3001, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6902 - 3001) = 1093 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2927, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6904 - 2927) = 7793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2909, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6906 - 2909) = 7993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2917, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6908 - 2917) = 1993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2957, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6910 - 2957) = 3593 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2939, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6912 - 2939) = 3793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2917, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6914 - 2917) = 7993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2939, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6916 - 2939) = 7793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2927, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6918 - 2927) = 1993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3019, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6920 - 3019) = 1093 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2957, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6922 - 2957) = 5693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2927, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6924 - 2927) = 7993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2953, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6926 - 2953) = 3793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2963, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6928 - 2963) = 5693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2939, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6930 - 2939) = 1993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2971, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6932 - 2971) = 1693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2957, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6934 - 2957) = 7793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2939, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6936 - 2939) = 7993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3001, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6938 - 3001) = 7393 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2963, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6940 - 2963) = 7793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2969, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6942 - 2969) = 3793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2953, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6944 - 2953) = 1993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2969, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6946 - 2969) = 7793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2957, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6948 - 2957) = 1993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2953, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6950 - 2953) = 7993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2999, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6952 - 2999) = 3593 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2957, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6954 - 2957) = 7993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3019, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6956 - 3019) = 7393 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3023, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6958 - 3023) = 5393 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2963, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6960 - 2963) = 7993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2971, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6962 - 2971) = 1993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2999, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6964 - 2999) = 5693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2969, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6966 - 2969) = 7993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2971, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6968 - 2971) = 7993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3041, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6970 - 3041) = 9293 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2999, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6972 - 2999) = 3793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3001, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6974 - 3001) = 3793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2999, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6976 - 2999) = 7793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3001, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6978 - 3001) = 7793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3019, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6980 - 3019) = 1693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3041, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6982 - 3041) = 1493 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3011, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6984 - 3011) = 3793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3049, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6986 - 3049) = 7393 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3011, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6988 - 3011) = 7793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2999, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6990 - 2999) = 1993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3001, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6992 - 3001) = 1993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3041, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6994 - 3041) = 3593 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2999, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6996 - 2999) = 7993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3001, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6998 - 3001) = 7993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3023, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7000 - 3023) = 7793 by decide]; norm_num⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C7001 : ∀ n : ℕ, 7001 ≤ n → n ≤ 7500 → Even n → 
    ∃ p, OMA.S_oeis_a393460.IsWitness n p := by
  intro n h1 h2 x0
  interval_cases n
  · exact absurd x0 (by decide)
  · exact ⟨3011, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7002 - 3011) = 1993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3067, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7004 - 3067) = 7393 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7006 - 2) = 4007 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7008 - 2) = 6007 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3019, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7010 - 3019) = 1993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7012 - 3) = 9007 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7014 - 5) = 9007 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7016 - 7) = 9007 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7018 - 3) = 5107 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7020 - 5) = 5107 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7022 - 7) = 5107 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7024 - 2) = 2207 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7026 - 11) = 5107 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7028 - 13) = 5107 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7030 - 3) = 7207 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7032 - 5) = 7207 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7034 - 3) = 1307 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7036 - 3) = 3307 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7038 - 5) = 3307 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7040 - 3) = 7307 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7042 - 5) = 7307 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7044 - 7) = 7307 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7046 - 3) = 3407 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7048 - 3) = 5407 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7050 - 5) = 5407 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7052 - 7) = 5407 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7054 - 11) = 3407 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7056 - 2) = 4507 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7058 - 3) = 5507 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7060 - 3) = 7507 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7062 - 5) = 7507 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7064 - 3) = 1607 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7066 - 3) = 3607 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7068 - 2) = 6607 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7070 - 3) = 7607 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7072 - 5) = 7607 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7074 - 2) = 2707 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7076 - 13) = 3607 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7078 - 11) = 7607 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7080 - 2) = 8707 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7082 - 19) = 3607 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7084 - 17) = 7607 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7086 - 19) = 7607 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7088 - 3) = 5807 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7090 - 2) = 8807 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7092 - 7) = 5807 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7094 - 3) = 1907 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7096 - 3) = 3907 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7098 - 2) = 6907 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7100 - 3) = 7907 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7102 - 3) = 9907 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7104 - 2) = 2017 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7106 - 7) = 9907 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7108 - 11) = 7907 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7110 - 2) = 8017 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7112 - 13) = 9907 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7114 - 3) = 1117 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7116 - 5) = 1117 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7118 - 7) = 1117 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7120 - 2) = 8117 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7122 - 11) = 1117 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7124 - 3) = 1217 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7126 - 2) = 4217 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7128 - 2) = 6217 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7130 - 7) = 3217 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7132 - 11) = 1217 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7134 - 11) = 3217 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7136 - 13) = 3217 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7138 - 2) = 6317 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7140 - 2) = 8317 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7142 - 19) = 3217 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7144 - 2) = 2417 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7146 - 23) = 3217 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7148 - 3) = 5417 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7150 - 3) = 7417 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7152 - 5) = 7417 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7154 - 7) = 7417 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7156 - 2) = 4517 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7158 - 5) = 3517 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7160 - 3) = 7517 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7162 - 5) = 7517 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7164 - 2) = 2617 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7166 - 3) = 3617 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7168 - 5) = 3617 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7170 - 7) = 3617 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7172 - 19) = 3517 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7174 - 11) = 3617 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7176 - 13) = 3617 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7178 - 3) = 5717 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7180 - 3) = 7717 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7182 - 5) = 7717 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7184 - 7) = 7717 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7186 - 2) = 4817 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7188 - 11) = 7717 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7190 - 3) = 7817 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7192 - 3) = 9817 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7194 - 2) = 2917 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7196 - 3) = 3917 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7198 - 2) = 6917 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7200 - 7) = 3917 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7202 - 13) = 9817 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7204 - 2) = 2027 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7206 - 2) = 4027 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7208 - 19) = 9817 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7210 - 3) = 7027 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7212 - 5) = 7027 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7214 - 7) = 7027 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7216 - 2) = 4127 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7218 - 11) = 7027 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7220 - 3) = 7127 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7222 - 3) = 9127 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7224 - 5) = 9127 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7226 - 7) = 9127 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7228 - 3) = 5227 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7230 - 5) = 5227 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7232 - 3) = 9227 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7234 - 3) = 1327 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7236 - 2) = 4327 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7238 - 7) = 1327 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7240 - 11) = 9227 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7242 - 11) = 1327 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7244 - 3) = 1427 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7246 - 5) = 1427 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7248 - 2) = 6427 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7250 - 19) = 1327 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7252 - 11) = 1427 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7254 - 13) = 1427 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7256 - 3) = 3527 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7258 - 3) = 5527 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7260 - 2) = 8527 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7262 - 7) = 5527 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7264 - 3) = 1627 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7266 - 5) = 1627 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7268 - 7) = 1627 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7270 - 2) = 8627 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7272 - 11) = 1627 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7274 - 13) = 1627 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7276 - 3) = 3727 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7278 - 5) = 3727 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7280 - 3) = 7727 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7282 - 5) = 7727 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7284 - 7) = 7727 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7286 - 13) = 3727 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7288 - 2) = 6827 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7290 - 5) = 5827 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7292 - 7) = 5827 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7294 - 2) = 2927 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7296 - 11) = 5827 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7298 - 3) = 5927 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7300 - 3) = 7927 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7302 - 5) = 7927 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7304 - 7) = 7927 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7306 - 3) = 3037 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7308 - 2) = 6037 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7310 - 7) = 3037 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7312 - 17) = 5927 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7314 - 2) = 2137 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7316 - 3) = 3137 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7318 - 5) = 3137 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7320 - 7) = 3137 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7322 - 3) = 9137 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7324 - 2) = 2237 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7326 - 5) = 1237 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7328 - 3) = 5237 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7330 - 2) = 8237 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7332 - 5) = 7237 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7334 - 7) = 7237 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7336 - 2) = 4337 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7338 - 2) = 6337 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7340 - 13) = 7237 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7342 - 3) = 9337 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7344 - 2) = 2437 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7346 - 7) = 9337 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7348 - 3) = 5437 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7350 - 5) = 5437 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7352 - 3) = 9437 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7354 - 5) = 9437 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7356 - 7) = 9437 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7358 - 13) = 5437 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7360 - 2) = 8537 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7362 - 5) = 7537 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7364 - 3) = 1637 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7366 - 2) = 4637 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7368 - 2) = 6637 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7370 - 7) = 3637 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7372 - 11) = 1637 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7374 - 11) = 3637 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7376 - 13) = 3637 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7378 - 2) = 6737 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7380 - 2) = 8737 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7382 - 7) = 5737 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7384 - 2) = 2837 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7386 - 11) = 5737 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7388 - 13) = 5737 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7390 - 2) = 8837 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7392 - 17) = 5737 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7394 - 19) = 5737 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7396 - 2) = 4937 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7398 - 23) = 5737 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7400 - 3) = 7937 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7402 - 5) = 7937 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7404 - 7) = 7937 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7406 - 31) = 5737 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7408 - 2) = 6047 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7410 - 13) = 7937 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7412 - 37) = 5737 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7414 - 17) = 7937 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7416 - 19) = 7937 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7418 - 3) = 5147 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7420 - 2) = 8147 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7422 - 7) = 5147 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨61, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7424 - 61) = 3637 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7426 - 11) = 5147 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7428 - 2) = 6247 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7430 - 3) = 7247 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7432 - 5) = 7247 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7434 - 2) = 2347 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7436 - 3) = 3347 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7438 - 3) = 5347 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7440 - 5) = 5347 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7442 - 7) = 5347 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7444 - 2) = 2447 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7446 - 2) = 4447 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7448 - 7) = 1447 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7450 - 2) = 8447 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7452 - 11) = 1447 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7454 - 13) = 1447 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7456 - 2) = 4547 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7458 - 2) = 6547 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7460 - 3) = 7547 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7462 - 3) = 9547 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7464 - 2) = 2647 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7466 - 7) = 9547 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7468 - 3) = 5647 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7470 - 2) = 8647 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7472 - 7) = 5647 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7474 - 3) = 1747 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7476 - 5) = 1747 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7478 - 7) = 1747 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7480 - 2) = 8747 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7482 - 11) = 1747 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7484 - 3) = 1847 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7486 - 3) = 3847 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7488 - 5) = 3847 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7490 - 7) = 3847 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7492 - 11) = 1847 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7494 - 11) = 3847 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7496 - 3) = 3947 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7498 - 2) = 6947 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7500 - 7) = 3947 by decide]; norm_num⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C7501 : ∀ n : ℕ, 7501 ≤ n → n ≤ 8000 → Even n → 
    ∃ p, OMA.S_oeis_a393460.IsWitness n p := by
  intro n h1 h2 x0
  interval_cases n
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7502 - 19) = 3847 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7504 - 11) = 3947 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7506 - 2) = 4057 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7508 - 37) = 1747 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7510 - 3) = 7057 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7512 - 5) = 7057 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7514 - 7) = 7057 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7516 - 2) = 4157 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7518 - 11) = 7057 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7520 - 13) = 7057 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7522 - 3) = 9157 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7524 - 5) = 9157 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7526 - 3) = 3257 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7528 - 2) = 6257 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7530 - 7) = 3257 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7532 - 3) = 9257 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7534 - 2) = 2357 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7536 - 2) = 4357 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7538 - 19) = 9157 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7540 - 11) = 9257 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7542 - 13) = 9257 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7544 - 37) = 7057 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7546 - 2) = 4457 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7548 - 5) = 3457 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7550 - 3) = 7457 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7552 - 5) = 7457 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7554 - 2) = 2557 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7556 - 3) = 3557 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7558 - 3) = 5557 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7560 - 5) = 5557 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7562 - 7) = 5557 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7564 - 2) = 2657 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7566 - 2) = 4657 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7568 - 3) = 5657 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7570 - 5) = 5657 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7572 - 7) = 5657 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7574 - 13) = 1657 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7576 - 11) = 5657 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7578 - 13) = 5657 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7580 - 3) = 7757 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7582 - 5) = 7757 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7584 - 2) = 2857 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7586 - 31) = 5557 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7588 - 2) = 6857 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7590 - 5) = 5857 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7592 - 3) = 9857 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7594 - 2) = 2957 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7596 - 2) = 4957 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7598 - 13) = 5857 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7600 - 11) = 9857 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7602 - 13) = 9857 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7604 - 19) = 5857 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7606 - 3) = 3067 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7608 - 2) = 6067 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7610 - 7) = 3067 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7612 - 3) = 9067 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7614 - 5) = 9067 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7616 - 3) = 3167 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7618 - 3) = 5167 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7620 - 2) = 8167 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7622 - 7) = 5167 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7624 - 2) = 2267 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7626 - 11) = 5167 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7628 - 13) = 5167 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7630 - 17) = 3167 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7632 - 17) = 5167 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7634 - 3) = 1367 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7636 - 5) = 1367 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7638 - 2) = 6367 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7640 - 31) = 9067 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7642 - 11) = 1367 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7644 - 2) = 2467 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7646 - 3) = 3467 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7648 - 5) = 3467 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7650 - 2) = 8467 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7652 - 3) = 9467 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7654 - 3) = 1567 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7656 - 2) = 4567 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7658 - 7) = 1567 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7660 - 11) = 9467 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7662 - 11) = 1567 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7664 - 3) = 1667 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7666 - 5) = 1667 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7668 - 7) = 1667 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7670 - 19) = 1567 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7672 - 11) = 1667 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7674 - 2) = 2767 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7676 - 3) = 3767 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7678 - 5) = 3767 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7680 - 7) = 3767 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7682 - 3) = 9767 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7684 - 3) = 1867 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7686 - 5) = 1867 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7688 - 3) = 5867 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7690 - 2) = 8867 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7692 - 5) = 7867 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7694 - 7) = 7867 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7696 - 2) = 4967 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7698 - 2) = 6967 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7700 - 7) = 3967 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7702 - 3) = 9967 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7704 - 5) = 9967 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7706 - 7) = 9967 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7708 - 3) = 5077 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7710 - 5) = 5077 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7712 - 7) = 5077 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7714 - 29) = 5867 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7716 - 2) = 4177 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7718 - 13) = 5077 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7720 - 3) = 7177 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7722 - 5) = 7177 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7724 - 3) = 1277 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7726 - 5) = 1277 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7728 - 2) = 6277 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7730 - 13) = 7177 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7732 - 3) = 9277 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7734 - 2) = 2377 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7736 - 7) = 9277 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7738 - 17) = 1277 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7740 - 2) = 8377 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7742 - 3) = 9377 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7744 - 2) = 2477 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7746 - 7) = 9377 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7748 - 3) = 5477 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7750 - 3) = 7477 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7752 - 5) = 7477 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7754 - 7) = 7477 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7756 - 11) = 5477 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7758 - 2) = 6577 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7760 - 3) = 7577 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7762 - 5) = 7577 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7764 - 2) = 2677 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7766 - 3) = 3677 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7768 - 5) = 3677 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7770 - 2) = 8677 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7772 - 3) = 9677 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7774 - 2) = 2777 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7776 - 5) = 1777 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7778 - 7) = 1777 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7780 - 11) = 9677 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7782 - 11) = 1777 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7784 - 3) = 1877 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7786 - 2) = 4877 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7788 - 5) = 3877 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7790 - 3) = 7877 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7792 - 5) = 7877 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7794 - 7) = 7877 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7796 - 13) = 3877 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7798 - 2) = 6977 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7800 - 13) = 7877 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7802 - 19) = 3877 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7804 - 2) = 2087 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7806 - 5) = 1087 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7808 - 3) = 5087 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7810 - 2) = 8087 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7812 - 7) = 5087 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7814 - 3) = 1187 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7816 - 3) = 3187 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7818 - 5) = 3187 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7820 - 3) = 7187 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7822 - 3) = 9187 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7824 - 2) = 2287 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7826 - 7) = 9187 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7828 - 2) = 6287 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7830 - 2) = 8287 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7832 - 13) = 9187 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7834 - 17) = 7187 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7836 - 17) = 9187 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7838 - 3) = 5387 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7840 - 2) = 8387 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7842 - 7) = 5387 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7844 - 3) = 1487 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7846 - 5) = 1487 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7848 - 7) = 1487 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7850 - 3) = 7487 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7852 - 5) = 7487 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7854 - 7) = 7487 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7856 - 37) = 9187 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7858 - 11) = 7487 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7860 - 13) = 7487 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7862 - 3) = 9587 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7864 - 2) = 2687 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7866 - 7) = 9587 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨67, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7868 - 67) = 1087 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7870 - 3) = 7687 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7872 - 5) = 7687 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7874 - 3) = 1787 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7876 - 2) = 4787 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7878 - 7) = 1787 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7880 - 13) = 7687 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7882 - 3) = 9787 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7884 - 2) = 2887 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7886 - 7) = 9787 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7888 - 17) = 1787 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7890 - 2) = 8887 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7892 - 3) = 9887 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7894 - 3) = 1987 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7896 - 2) = 4987 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7898 - 3) = 5987 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7900 - 5) = 5987 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7902 - 7) = 5987 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7904 - 3) = 1097 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7906 - 5) = 1097 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7908 - 7) = 1097 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7910 - 19) = 1987 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7912 - 11) = 1097 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7914 - 13) = 1097 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7916 - 37) = 9787 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7918 - 2) = 6197 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7920 - 5) = 5197 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7922 - 7) = 5197 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7924 - 2) = 2297 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7926 - 2) = 4297 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7928 - 3) = 5297 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7930 - 2) = 8297 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7932 - 5) = 7297 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7934 - 7) = 7297 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7936 - 2) = 4397 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7938 - 2) = 6397 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7940 - 13) = 7297 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7942 - 3) = 9397 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7944 - 5) = 9397 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7946 - 7) = 9397 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7948 - 23) = 5297 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7950 - 11) = 9397 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7952 - 3) = 9497 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7954 - 3) = 1597 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7956 - 2) = 4597 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7958 - 7) = 1597 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7960 - 2) = 8597 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7962 - 11) = 1597 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7964 - 3) = 1697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7966 - 3) = 3697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7968 - 5) = 3697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7970 - 7) = 3697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7972 - 3) = 9697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7974 - 2) = 2797 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7976 - 3) = 3797 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7978 - 5) = 3797 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7980 - 7) = 3797 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7982 - 13) = 9697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7984 - 2) = 2897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7986 - 13) = 3797 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7988 - 3) = 5897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7990 - 5) = 5897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7992 - 7) = 5897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7994 - 3) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7996 - 5) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7998 - 2) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8000 - 31) = 9697 by decide]; norm_num⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C8001 : ∀ n : ℕ, 8001 ≤ n → n ≤ 8500 → Even n → 
    ∃ p, OMA.S_oeis_a393460.IsWitness n p := by
  intro n h1 h2 x0
  interval_cases n
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8002 - 11) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8004 - 13) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8006 - 37) = 9697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8008 - 17) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8010 - 19) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨43, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8012 - 43) = 9697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8014 - 23) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8016 - 31) = 5897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨67, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8018 - 67) = 1597 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8020 - 29) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8022 - 31) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨61, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8024 - 61) = 3697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8026 - 41) = 5897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8028 - 37) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨61, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8030 - 61) = 9697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8032 - 41) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨43, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8034 - 43) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨67, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8036 - 67) = 9697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨47, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8038 - 47) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨67, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8040 - 67) = 3797 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨73, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8042 - 73) = 9697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨53, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8044 - 53) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨61, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8046 - 61) = 5897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨79, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8048 - 79) = 9697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨59, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8050 - 59) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨61, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8052 - 61) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨103, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8054 - 103) = 1597 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨71, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8056 - 71) = 5897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨67, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8058 - 67) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨97, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8060 - 97) = 3697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨71, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8062 - 71) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨73, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8064 - 73) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨97, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8066 - 97) = 9697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨83, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8068 - 83) = 5897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨79, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8070 - 79) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨103, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8072 - 103) = 9697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨83, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8074 - 83) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨103, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8076 - 103) = 3797 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨109, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8078 - 109) = 9697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨89, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8080 - 89) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨97, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8082 - 97) = 5897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨157, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8084 - 157) = 7297 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨101, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8086 - 101) = 5897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨97, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8088 - 97) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨127, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8090 - 127) = 3697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨101, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8092 - 101) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨103, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8094 - 103) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨127, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8096 - 127) = 9697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨107, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8098 - 107) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨109, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8100 - 109) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨139, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8102 - 139) = 3697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨113, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8104 - 113) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨137, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8106 - 137) = 9697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨139, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8108 - 139) = 9697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨137, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8110 - 137) = 3797 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨127, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8112 - 127) = 5897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨151, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8114 - 151) = 3697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨131, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8116 - 131) = 5897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨127, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8118 - 127) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨151, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8120 - 151) = 9697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨131, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8122 - 131) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨139, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8124 - 139) = 5897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨157, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8126 - 157) = 9697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨137, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8128 - 137) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨139, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8130 - 139) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨163, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8132 - 163) = 9697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨149, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8134 - 149) = 5897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨151, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8136 - 151) = 5897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨199, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8138 - 199) = 9397 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨149, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8140 - 149) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨151, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8142 - 151) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨181, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8144 - 181) = 3697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨173, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8146 - 173) = 3797 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨157, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8148 - 157) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨181, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8150 - 181) = 9697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨167, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8152 - 167) = 5897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨163, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8154 - 163) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨193, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8156 - 193) = 3697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨167, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8158 - 167) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨191, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8160 - 191) = 9697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨193, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8162 - 193) = 9697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨173, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8164 - 173) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨181, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8166 - 181) = 5897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨199, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8168 - 199) = 9697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨179, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8170 - 179) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨181, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8172 - 181) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨211, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8174 - 211) = 3697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨191, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8176 - 191) = 5897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨193, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8178 - 193) = 5897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨211, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8180 - 211) = 9697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨191, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8182 - 191) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨193, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8184 - 193) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨223, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8186 - 223) = 3697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨197, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8188 - 197) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨199, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8190 - 199) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨223, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8192 - 223) = 9697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨233, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8194 - 233) = 1697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨211, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8196 - 211) = 5897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨229, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8198 - 229) = 9697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨227, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8200 - 227) = 3797 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨211, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8202 - 211) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨241, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8204 - 241) = 3697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨233, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8206 - 233) = 3797 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨223, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8208 - 223) = 5897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨241, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8210 - 241) = 9697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨227, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8212 - 227) = 5897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨223, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8214 - 223) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨277, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8216 - 277) = 9397 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨227, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8218 - 227) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨229, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8220 - 229) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨271, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8222 - 271) = 1597 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨233, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8224 - 233) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨241, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8226 - 241) = 5897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨277, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8228 - 277) = 1597 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨239, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8230 - 239) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨241, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8232 - 241) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨271, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8234 - 271) = 3697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨251, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8236 - 251) = 5897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨269, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8238 - 269) = 9697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨271, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8240 - 271) = 9697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨251, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8242 - 251) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨271, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8244 - 271) = 3797 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨277, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8246 - 277) = 9697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨257, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8248 - 257) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨277, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8250 - 277) = 3797 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨283, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8252 - 283) = 9697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨263, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8254 - 263) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨271, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8256 - 271) = 5897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨307, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8258 - 307) = 1597 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨269, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8260 - 269) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨271, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8262 - 271) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨313, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8264 - 313) = 1597 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨281, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8266 - 281) = 5897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨277, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8268 - 277) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨307, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8270 - 307) = 3697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨281, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8272 - 281) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨283, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8274 - 283) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨307, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8276 - 307) = 9697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨293, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8278 - 293) = 5897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨307, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8280 - 307) = 3797 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨313, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8282 - 313) = 9697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨293, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8284 - 293) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨313, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8286 - 313) = 3797 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨337, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8288 - 337) = 1597 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨317, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8290 - 317) = 3797 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨307, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8292 - 307) = 5897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨331, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8294 - 331) = 3697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨311, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8296 - 311) = 5897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨307, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8298 - 307) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨331, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8300 - 331) = 9697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨311, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8302 - 311) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨313, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8304 - 313) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨337, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8306 - 337) = 9697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨317, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8308 - 317) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨337, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8310 - 337) = 3797 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨349, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8312 - 349) = 3697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨353, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8314 - 353) = 1697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨331, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8316 - 331) = 5897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨349, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8318 - 349) = 9697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨347, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8320 - 347) = 3797 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨331, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8322 - 331) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨373, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8324 - 373) = 1597 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨353, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8326 - 353) = 3797 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨337, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8328 - 337) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨367, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8330 - 367) = 3697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨347, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8332 - 347) = 5897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨349, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8334 - 349) = 5897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨367, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8336 - 367) = 9697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨347, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8338 - 347) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨349, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8340 - 349) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨373, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8342 - 373) = 9697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨353, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8344 - 353) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨373, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8346 - 373) = 3797 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨379, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8348 - 379) = 9697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨359, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8350 - 359) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨367, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8352 - 367) = 5897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨433, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8354 - 433) = 1297 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨383, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8356 - 383) = 3797 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨367, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8358 - 367) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨397, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8360 - 397) = 3697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨389, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8362 - 389) = 3797 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨373, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8364 - 373) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨397, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8366 - 397) = 9697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨383, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8368 - 383) = 5897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨379, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8370 - 379) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨409, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8372 - 409) = 3697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨383, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8374 - 383) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨449, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8376 - 449) = 7297 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨409, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8378 - 409) = 9697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨389, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8380 - 389) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨397, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8382 - 397) = 5897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨421, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8384 - 421) = 3697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨401, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8386 - 401) = 5897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨397, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8388 - 397) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨421, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8390 - 421) = 9697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨401, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8392 - 401) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨409, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8394 - 409) = 5897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨433, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8396 - 433) = 3697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨449, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8398 - 449) = 9497 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨409, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8400 - 409) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨433, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8402 - 433) = 9697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨419, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8404 - 419) = 5897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨421, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8406 - 421) = 5897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨439, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8408 - 439) = 9697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨419, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8410 - 419) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨421, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8412 - 421) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨463, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8414 - 463) = 1597 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨431, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8416 - 431) = 5897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨433, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8418 - 433) = 5897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨457, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8420 - 457) = 3697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨431, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8422 - 431) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨433, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8424 - 433) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨457, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8426 - 457) = 9697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨443, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8428 - 443) = 5897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨439, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8430 - 439) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨463, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8432 - 463) = 9697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨443, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8434 - 443) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨463, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8436 - 463) = 3797 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨487, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8438 - 487) = 1597 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨449, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8440 - 449) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨457, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8442 - 457) = 5897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨523, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8444 - 523) = 1297 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨461, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8446 - 461) = 5897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨457, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8448 - 457) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨487, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8450 - 487) = 3697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨461, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8452 - 461) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨463, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8454 - 463) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨487, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8456 - 487) = 9697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨467, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8458 - 467) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨487, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8460 - 487) = 3797 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨499, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8462 - 499) = 3697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨479, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8464 - 479) = 5897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨503, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8466 - 503) = 3697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨499, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8468 - 499) = 9697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨479, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8470 - 479) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨487, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8472 - 487) = 5897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨523, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8474 - 523) = 1597 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨491, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8476 - 491) = 5897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨487, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8478 - 487) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨541, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8480 - 541) = 9397 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨491, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8482 - 491) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨499, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8484 - 499) = 5897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨523, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8486 - 523) = 3697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨503, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8488 - 503) = 5897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨499, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8490 - 499) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨523, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8492 - 523) = 9697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨503, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8494 - 503) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨523, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8496 - 523) = 3797 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨547, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8498 - 547) = 1597 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨509, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8500 - 509) = 1997 by decide]; norm_num⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C8501 : ∀ n : ℕ, 8501 ≤ n → n ≤ 9000 → Even n → 
    ∃ p, OMA.S_oeis_a393460.IsWitness n p := by
  intro n h1 h2 x0
  interval_cases n
  · exact absurd x0 (by decide)
  · exact ⟨541, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8502 - 541) = 1697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨541, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8504 - 541) = 3697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨521, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8506 - 521) = 5897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨523, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8508 - 523) = 5897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨541, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8510 - 541) = 9697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨521, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8512 - 521) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨523, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8514 - 523) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨547, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8516 - 547) = 9697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨557, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8518 - 557) = 1697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨547, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8520 - 547) = 3797 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨571, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8522 - 571) = 1597 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨563, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8524 - 563) = 1697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨541, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8526 - 541) = 5897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨577, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8528 - 577) = 1597 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨557, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8530 - 557) = 3797 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨541, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8532 - 541) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨571, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8534 - 571) = 3697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨563, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8536 - 563) = 3797 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨547, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8538 - 547) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨571, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8540 - 571) = 9697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨557, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8542 - 557) = 5897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨571, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8544 - 571) = 3797 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨577, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8546 - 577) = 9697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨557, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8548 - 557) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨577, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8550 - 577) = 3797 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨601, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8552 - 601) = 1597 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨563, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8554 - 563) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨571, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8556 - 571) = 5897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨607, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8558 - 607) = 1597 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨569, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8560 - 569) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨571, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8562 - 571) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨601, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8564 - 601) = 3697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨593, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8566 - 593) = 3797 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨577, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8568 - 577) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨601, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8570 - 601) = 9697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨587, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8572 - 587) = 5897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨601, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8574 - 601) = 3797 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨607, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8576 - 607) = 9697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨587, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8578 - 587) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨607, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8580 - 607) = 3797 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨613, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8582 - 613) = 9697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨593, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8584 - 593) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨601, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8586 - 601) = 5897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨619, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8588 - 619) = 9697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨599, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8590 - 599) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨601, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8592 - 601) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨631, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8594 - 631) = 3697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨647, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8596 - 647) = 9497 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨607, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8598 - 607) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨631, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8600 - 631) = 9697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨617, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8602 - 617) = 5897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨613, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8604 - 613) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨643, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8606 - 643) = 3697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨617, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8608 - 617) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨619, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8610 - 619) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨643, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8612 - 643) = 9697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨641, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8614 - 641) = 3797 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨631, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8616 - 631) = 5897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨691, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8618 - 691) = 7297 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨647, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8620 - 647) = 3797 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨631, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8622 - 631) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨661, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8624 - 661) = 3697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨641, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8626 - 641) = 5897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨643, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8628 - 643) = 5897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨661, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8630 - 661) = 9697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨641, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8632 - 641) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨643, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8634 - 643) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨673, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8636 - 673) = 3697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨647, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8638 - 647) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨677, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8640 - 677) = 3697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨673, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8642 - 673) = 9697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨653, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8644 - 653) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨661, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8646 - 661) = 5897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨709, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8648 - 709) = 9397 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨659, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8650 - 659) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨661, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8652 - 661) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨691, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8654 - 691) = 3697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨683, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8656 - 683) = 3797 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨673, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8658 - 673) = 5897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨691, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8660 - 691) = 9697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨677, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8662 - 677) = 5897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨673, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8664 - 673) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨727, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8666 - 727) = 9397 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨677, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8668 - 677) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨701, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8670 - 701) = 9697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨709, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8672 - 709) = 3697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨683, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8674 - 683) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨691, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8676 - 691) = 5897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨709, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8678 - 709) = 9697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨719, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8680 - 719) = 1697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨691, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8682 - 691) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨733, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8684 - 733) = 1597 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨701, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8686 - 701) = 5897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨719, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8688 - 719) = 9697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨727, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8690 - 727) = 3697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨701, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8692 - 701) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨709, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8694 - 709) = 5897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨727, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8696 - 727) = 9697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨773, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8698 - 773) = 5297 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨709, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8700 - 709) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨733, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8702 - 733) = 9697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨719, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8704 - 719) = 5897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨733, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8706 - 733) = 3797 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨739, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8708 - 739) = 9697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨719, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8710 - 719) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨727, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8712 - 727) = 5897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨751, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8714 - 751) = 3697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨743, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8716 - 743) = 3797 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨727, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8718 - 727) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨751, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8720 - 751) = 9697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨761, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8722 - 761) = 1697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨733, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8724 - 733) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨757, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8726 - 757) = 9697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨743, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8728 - 743) = 5897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨739, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8730 - 739) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨769, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8732 - 769) = 3697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨743, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8734 - 743) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨751, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8736 - 751) = 5897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨769, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8738 - 769) = 9697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨839, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8740 - 839) = 1097 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨751, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8742 - 751) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨823, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8744 - 823) = 1297 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨761, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8746 - 761) = 5897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨757, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8748 - 757) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨787, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8750 - 787) = 3697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨761, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8752 - 761) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨769, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8754 - 769) = 5897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨787, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8756 - 787) = 9697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨773, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8758 - 773) = 5897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨769, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8760 - 769) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨811, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8762 - 811) = 1597 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨773, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8764 - 773) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨797, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8766 - 797) = 9697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨829, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8768 - 829) = 9397 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨797, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8770 - 797) = 3797 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨787, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8772 - 787) = 5897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨811, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8774 - 811) = 3697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨827, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8776 - 827) = 9497 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨787, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8778 - 787) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨811, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8780 - 811) = 9697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨797, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8782 - 797) = 5897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨811, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8784 - 811) = 3797 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨823, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8786 - 823) = 3697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨797, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8788 - 797) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨821, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8790 - 821) = 9697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨823, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8792 - 823) = 9697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨809, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8794 - 809) = 5897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨811, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8796 - 811) = 5897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨829, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8798 - 829) = 9697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨809, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8800 - 809) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨811, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8802 - 811) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨853, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8804 - 853) = 1597 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨821, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8806 - 821) = 5897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨823, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8808 - 823) = 5897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨859, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8810 - 859) = 1597 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨821, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8812 - 821) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨823, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8814 - 823) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨853, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8816 - 853) = 3697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨827, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8818 - 827) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨829, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8820 - 829) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨853, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8822 - 853) = 9697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨839, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8824 - 839) = 5897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨853, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8826 - 853) = 3797 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨859, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8828 - 859) = 9697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨839, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8830 - 839) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨859, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8832 - 859) = 3797 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨883, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8834 - 883) = 1597 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨863, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8836 - 863) = 3797 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨853, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8838 - 853) = 5897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨877, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8840 - 877) = 3697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨857, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8842 - 857) = 5897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨853, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8844 - 853) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨877, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8846 - 877) = 9697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨857, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8848 - 857) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨859, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8850 - 859) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨883, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8852 - 883) = 9697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨863, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8854 - 863) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨883, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8856 - 883) = 3797 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨907, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8858 - 907) = 1597 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨887, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8860 - 887) = 3797 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨877, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8862 - 877) = 5897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨937, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8864 - 937) = 7297 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨881, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8866 - 881) = 5897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨877, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8868 - 877) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨907, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8870 - 907) = 3697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨881, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8872 - 881) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨883, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8874 - 883) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨907, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8876 - 907) = 9697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨887, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8878 - 887) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨907, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8880 - 907) = 3797 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨919, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8882 - 919) = 3697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨911, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8884 - 911) = 3797 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨937, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8886 - 937) = 9497 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨919, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8888 - 919) = 9697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨929, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8890 - 929) = 1697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨907, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8892 - 907) = 5897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨967, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8894 - 967) = 7297 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨911, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8896 - 911) = 5897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨907, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8898 - 907) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨937, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8900 - 937) = 3697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨911, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8902 - 911) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨919, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8904 - 919) = 5897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨937, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8906 - 937) = 9697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨947, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8908 - 947) = 1697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨919, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8910 - 919) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨991, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8912 - 991) = 1297 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨929, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8914 - 929) = 5897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨947, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8916 - 947) = 9697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨967, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8918 - 967) = 1597 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨929, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8920 - 929) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨937, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8922 - 937) = 5897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨997, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8924 - 997) = 7297 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨941, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8926 - 941) = 5897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨937, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8928 - 937) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨967, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8930 - 967) = 3697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨941, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8932 - 941) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨971, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8934 - 971) = 3697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨967, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8936 - 967) = 9697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨947, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8938 - 947) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨967, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8940 - 967) = 3797 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨991, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8942 - 991) = 1597 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨953, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8944 - 953) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨977, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8946 - 977) = 9697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨997, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8948 - 997) = 1597 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨977, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8950 - 977) = 3797 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨967, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8952 - 967) = 5897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨991, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8954 - 991) = 3697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨971, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8956 - 971) = 5897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨967, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8958 - 967) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨991, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8960 - 991) = 9697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨971, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8962 - 971) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨991, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8964 - 991) = 3797 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨997, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8966 - 997) = 9697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨977, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8968 - 977) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨997, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8970 - 997) = 3797 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1009, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8972 - 1009) = 3697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨983, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8974 - 983) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨991, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8976 - 991) = 5897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1009, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8978 - 1009) = 9697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1019, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8980 - 1019) = 1697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨991, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8982 - 991) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1021, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8984 - 1021) = 3697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1013, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8986 - 1013) = 3797 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨997, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8988 - 997) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1021, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8990 - 1021) = 9697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1019, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8992 - 1019) = 3797 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1009, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8994 - 1009) = 5897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1033, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8996 - 1033) = 3697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1013, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8998 - 1013) = 5897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1009, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (9000 - 1009) = 1997 by decide]; norm_num⟩⟩

end OMA.Sol_oeis_a393460_R1_H1_R1_H3

open OMA.Sol_oeis_a393460_R1_H1_R1_H3 in
theorem OMA.solution : OMA.R_oeis_a393460_R1_H1_R1.H3 := by
  intro n h1 h2 x0
  by_cases c6001 : n ≤ 6500
  · exact C6001 n (by omega) c6001 x0
  by_cases c6501 : n ≤ 7000
  · exact C6501 n (by omega) c6501 x0
  by_cases c7001 : n ≤ 7500
  · exact C7001 n (by omega) c7001 x0
  by_cases c7501 : n ≤ 8000
  · exact C7501 n (by omega) c7501 x0
  by_cases c8001 : n ≤ 8500
  · exact C8001 n (by omega) c8001 x0
  exact C8501 n (by omega) h2 x0
