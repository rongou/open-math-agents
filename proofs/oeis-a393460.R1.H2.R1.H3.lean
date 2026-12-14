import OMAReductions.R_oeis_a393460_R1_H2_R1
import Mathlib

namespace OMA.Sol_oeis_a393460_R1_H2_R1_H3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C6001 : ∀ n : ℕ, 6001 ≤ n → n ≤ 6500 → Odd n → 
    ∃ p, OMA.S_oeis_a393460.IsWitness n p := by
  intro n h1 h2 x0
  interval_cases n
  · exact ⟨2027, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6001 - 2027) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2027, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6003 - 2027) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2011, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6005 - 2011) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2039, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6007 - 2039) = 8693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2081, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6009 - 2081) = 8293 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2017, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6011 - 2017) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2039, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6013 - 2039) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2027, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6015 - 2027) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2029, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6017 - 2029) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2087, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6019 - 2087) = 2393 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2027, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6021 - 2027) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2029, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6023 - 2029) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2063, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6025 - 2063) = 2693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2039, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6027 - 2039) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2053, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6029 - 2053) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2063, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6031 - 2063) = 8693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2039, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6033 - 2039) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2083, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6035 - 2083) = 2593 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2063, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6037 - 2063) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2063, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6039 - 2063) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2053, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6041 - 2053) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2069, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6043 - 2069) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2069, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6045 - 2069) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2053, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6047 - 2053) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2081, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6049 - 2081) = 8693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2063, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6051 - 2063) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2131, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6053 - 2131) = 2293 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2081, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6055 - 2081) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2063, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6057 - 2063) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2083, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6059 - 2083) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2087, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6061 - 2087) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2069, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6063 - 2069) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2089, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6065 - 2089) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2099, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6067 - 2099) = 8693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2081, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6069 - 2081) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2083, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6071 - 2083) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2099, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6073 - 2099) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2081, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6075 - 2081) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2083, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6077 - 2083) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2111, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6079 - 2111) = 8693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2087, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6081 - 2087) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2089, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6083 - 2089) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2111, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6085 - 2111) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2099, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6087 - 2099) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2113, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6089 - 2113) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2129, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6091 - 2129) = 2693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2099, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6093 - 2099) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2143, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6095 - 2143) = 2593 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2129, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6097 - 2129) = 8693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2111, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6099 - 2111) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2113, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6101 - 2113) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2129, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6103 - 2129) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2111, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6105 - 2111) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2113, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6107 - 2113) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2141, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6109 - 2141) = 8693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2137, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6111 - 2137) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2137, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6113 - 2137) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2141, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6115 - 2141) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2129, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6117 - 2129) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2131, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6119 - 2131) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2153, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6121 - 2153) = 8693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2129, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6123 - 2129) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2131, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6125 - 2131) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2153, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6127 - 2153) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2141, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6129 - 2141) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2137, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6131 - 2137) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2237, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6133 - 2237) = 6983 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2141, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6135 - 2141) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2143, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6137 - 2143) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2207, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6139 - 2207) = 2393 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2153, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6141 - 2153) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2221, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6143 - 2221) = 2293 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2213, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6145 - 2213) = 2393 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2153, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6147 - 2153) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2161, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6149 - 2161) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2207, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6151 - 2207) = 4493 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2179, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6153 - 2179) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2161, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6155 - 2161) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2213, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6157 - 2213) = 4493 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2207, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6159 - 2207) = 2593 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2239, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6161 - 2239) = 2293 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2267, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6163 - 2267) = 6983 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2203, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6165 - 2203) = 2693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2179, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6167 - 2179) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2207, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6169 - 2207) = 2693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2203, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6171 - 2203) = 8693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2179, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6173 - 2179) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2207, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6175 - 2207) = 8693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2203, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6177 - 2203) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2203, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6179 - 2203) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2207, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6181 - 2207) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2207, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6183 - 2207) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2281, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6185 - 2281) = 4093 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2213, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6187 - 2213) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2213, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6189 - 2213) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2203, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6191 - 2203) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2297, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6193 - 2297) = 6983 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2207, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6195 - 2207) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2203, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6197 - 2203) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2237, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6199 - 2237) = 2693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2207, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6201 - 2207) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2251, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6203 - 2251) = 2593 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2237, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6205 - 2237) = 8693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2213, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6207 - 2213) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2221, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6209 - 2221) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2237, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6211 - 2237) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2237, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6213 - 2237) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2221, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6215 - 2221) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2243, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6217 - 2243) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2243, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6219 - 2243) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2269, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6221 - 2269) = 2593 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2399, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6223 - 2399) = 4283 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2237, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6225 - 2237) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2239, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6227 - 2239) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2267, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6229 - 2267) = 2693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2237, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6231 - 2237) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2239, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6233 - 2239) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2267, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6235 - 2267) = 8693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2243, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6237 - 2243) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2251, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6239 - 2251) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2267, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6241 - 2267) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2267, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6243 - 2267) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2251, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6245 - 2251) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2273, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6247 - 2273) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2273, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6249 - 2273) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2347, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6251 - 2347) = 4093 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2309, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6253 - 2309) = 4493 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2267, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6255 - 2267) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2269, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6257 - 2269) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2297, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6259 - 2297) = 2693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2267, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6261 - 2267) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2269, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6263 - 2269) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2297, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6265 - 2297) = 8693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2273, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6267 - 2273) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2281, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6269 - 2281) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2297, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6271 - 2297) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2297, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6273 - 2297) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2281, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6275 - 2281) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2309, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6277 - 2309) = 8693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2311, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6279 - 2311) = 8693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2287, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6281 - 2287) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2309, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6283 - 2309) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2297, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6285 - 2297) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2293, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6287 - 2293) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2357, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6289 - 2357) = 2393 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2297, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6291 - 2297) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2341, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6293 - 2341) = 2593 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2333, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6295 - 2333) = 2693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2309, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6297 - 2309) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2311, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6299 - 2311) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2333, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6301 - 2333) = 8693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2309, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6303 - 2309) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2311, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6305 - 2311) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2333, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6307 - 2333) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2333, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6309 - 2333) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2383, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6311 - 2383) = 8293 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2339, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6313 - 2339) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2339, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6315 - 2339) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2341, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6317 - 2341) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2351, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6319 - 2351) = 8693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2333, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6321 - 2333) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2347, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6323 - 2347) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2351, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6325 - 2351) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2333, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6327 - 2333) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2341, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6329 - 2341) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2357, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6331 - 2357) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2339, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6333 - 2339) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2341, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6335 - 2341) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2393, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6337 - 2393) = 4493 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2351, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6339 - 2351) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2347, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6341 - 2347) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2381, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6343 - 2381) = 2693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2351, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6345 - 2351) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2371, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6347 - 2371) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2381, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6349 - 2381) = 8693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2357, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6351 - 2357) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2377, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6353 - 2377) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2381, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6355 - 2381) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2381, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6357 - 2381) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2371, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6359 - 2371) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2393, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6361 - 2393) = 8693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2389, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6363 - 2389) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2371, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6365 - 2371) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2393, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6367 - 2393) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2381, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6369 - 2381) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2377, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6371 - 2377) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2399, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6373 - 2399) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2381, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6375 - 2381) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2383, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6377 - 2383) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2411, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6379 - 2411) = 8693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2393, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6381 - 2393) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2389, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6383 - 2389) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2411, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6385 - 2411) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2393, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6387 - 2393) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2437, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6389 - 2437) = 2593 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2417, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6391 - 2417) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2399, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6393 - 2399) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2467, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6395 - 2467) = 8293 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2423, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6397 - 2423) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2411, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6399 - 2411) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2473, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6401 - 2473) = 8293 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2441, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6403 - 2441) = 2693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2411, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6405 - 2411) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2503, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6407 - 2503) = 4093 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2441, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6409 - 2441) = 8693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2417, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6411 - 2417) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2437, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6413 - 2437) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2441, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6415 - 2441) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2423, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6417 - 2423) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2467, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6419 - 2467) = 2593 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2447, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6421 - 2447) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2447, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6423 - 2447) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2437, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6425 - 2437) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2459, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6427 - 2459) = 8693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2441, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6429 - 2441) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2437, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6431 - 2437) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2459, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6433 - 2459) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2441, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6435 - 2441) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2551, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6437 - 2551) = 6883 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2477, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6439 - 2477) = 2693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2447, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6441 - 2447) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2467, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6443 - 2467) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2477, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6445 - 2477) = 8693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2459, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6447 - 2459) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2473, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6449 - 2473) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2477, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6451 - 2477) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2459, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6453 - 2459) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2467, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6455 - 2467) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2549, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6457 - 2549) = 8093 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2531, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6459 - 2531) = 8293 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2467, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6461 - 2467) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2531, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6463 - 2531) = 2393 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2477, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6465 - 2477) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2473, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6467 - 2473) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2591, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6469 - 2591) = 8783 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2477, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6471 - 2477) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2521, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6473 - 2521) = 2593 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2531, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6475 - 2531) = 4493 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2503, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6477 - 2503) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2503, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6479 - 2503) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2549, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6481 - 2549) = 2393 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2521, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6483 - 2521) = 2693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2557, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6485 - 2557) = 8293 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2543, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6487 - 2543) = 4493 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2521, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6489 - 2521) = 8693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2503, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6491 - 2503) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2531, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6493 - 2531) = 2693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2521, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6495 - 2521) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2503, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6497 - 2503) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2531, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6499 - 2531) = 8693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C6501 : ∀ n : ℕ, 6501 ≤ n → n ≤ 7000 → Odd n → 
    ∃ p, OMA.S_oeis_a393460.IsWitness n p := by
  intro n h1 h2 x0
  interval_cases n
  · exact ⟨2539, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6501 - 2539) = 2693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2551, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6503 - 2551) = 2593 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2531, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6505 - 2531) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2531, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6507 - 2531) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2521, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6509 - 2521) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2543, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6511 - 2543) = 8693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2539, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6513 - 2539) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2521, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6515 - 2521) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2543, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6517 - 2543) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2531, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6519 - 2531) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2593, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6521 - 2593) = 8293 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2549, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6523 - 2549) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2531, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6525 - 2531) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2539, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6527 - 2539) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2621, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6529 - 2621) = 8093 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2543, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6531 - 2543) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2539, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6533 - 2539) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2591, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6535 - 2591) = 4493 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2543, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6537 - 2543) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2551, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6539 - 2551) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2579, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6541 - 2579) = 2693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2549, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6543 - 2549) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2551, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6545 - 2551) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2579, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6547 - 2579) = 8693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2617, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6549 - 2617) = 2393 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2557, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6551 - 2557) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2579, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6553 - 2579) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2579, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6555 - 2579) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2671, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6557 - 2671) = 6883 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2591, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6559 - 2591) = 8693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2593, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6561 - 2593) = 8693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2659, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6563 - 2659) = 4093 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2591, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6565 - 2591) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2579, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6567 - 2579) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2593, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6569 - 2593) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2609, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6571 - 2609) = 2693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2579, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6573 - 2579) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2647, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6575 - 2647) = 8293 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2609, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6577 - 2609) = 8693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2591, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6579 - 2591) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2593, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6581 - 2593) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2609, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6583 - 2609) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2591, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6585 - 2591) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2593, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6587 - 2593) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2621, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6589 - 2621) = 8693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2617, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6591 - 2617) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2617, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6593 - 2617) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2621, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6595 - 2621) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2609, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6597 - 2609) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2647, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6599 - 2647) = 2593 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2633, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6601 - 2633) = 8693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2609, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6603 - 2609) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2617, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6605 - 2617) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2633, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6607 - 2633) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2621, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6609 - 2621) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2617, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6611 - 2617) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2789, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6613 - 2789) = 4283 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2621, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6615 - 2621) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2689, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6617 - 2689) = 8293 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2657, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6619 - 2657) = 2693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2633, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6621 - 2633) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2647, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6623 - 2647) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2657, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6625 - 2657) = 8693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2633, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6627 - 2633) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2677, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6629 - 2677) = 2593 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2657, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6631 - 2657) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2657, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6633 - 2657) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2647, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6635 - 2647) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2663, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6637 - 2663) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2663, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6639 - 2663) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2647, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6641 - 2647) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2699, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6643 - 2699) = 4493 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2657, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6645 - 2657) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2659, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6647 - 2659) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2687, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6649 - 2687) = 2693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2657, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6651 - 2657) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2659, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6653 - 2659) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2687, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6655 - 2687) = 8693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2663, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6657 - 2663) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2671, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6659 - 2671) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2687, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6661 - 2687) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2687, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6663 - 2687) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2671, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6665 - 2671) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2693, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6667 - 2693) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2693, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6669 - 2693) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2677, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6671 - 2677) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2699, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6673 - 2699) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2687, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6675 - 2687) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2683, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6677 - 2683) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2711, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6679 - 2711) = 8693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2687, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6681 - 2687) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2689, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6683 - 2689) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2711, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6685 - 2711) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2693, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6687 - 2693) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2713, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6689 - 2713) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2729, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6691 - 2729) = 2693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2699, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6693 - 2699) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2707, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6695 - 2707) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2729, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6697 - 2729) = 8693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2711, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6699 - 2711) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2707, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6701 - 2707) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2729, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6703 - 2729) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2711, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6705 - 2711) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2713, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6707 - 2713) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2741, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6709 - 2741) = 8693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2749, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6711 - 2749) = 2693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2719, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6713 - 2719) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2741, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6715 - 2741) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2729, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6717 - 2729) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2731, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6719 - 2731) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2753, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6721 - 2753) = 8693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2729, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6723 - 2729) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2731, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6725 - 2731) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2753, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6727 - 2753) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2741, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6729 - 2741) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2803, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6731 - 2803) = 8293 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2789, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6733 - 2789) = 4493 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2741, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6735 - 2741) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2749, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6737 - 2749) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2777, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6739 - 2777) = 2693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2753, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6741 - 2753) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2749, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6743 - 2749) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2777, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6745 - 2777) = 8693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2753, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6747 - 2753) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2797, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6749 - 2797) = 2593 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2777, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6751 - 2777) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2777, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6753 - 2777) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2767, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6755 - 2767) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2789, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6757 - 2789) = 8693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2791, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6759 - 2791) = 8693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2767, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6761 - 2767) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2789, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6763 - 2789) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2777, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6765 - 2777) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2791, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6767 - 2791) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2801, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6769 - 2801) = 8693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2777, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6771 - 2777) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2797, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6773 - 2797) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2801, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6775 - 2801) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2789, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6777 - 2789) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2791, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6779 - 2791) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2819, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6781 - 2819) = 2693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2789, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6783 - 2789) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2791, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6785 - 2791) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2819, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6787 - 2819) = 8693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2801, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6789 - 2801) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2797, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6791 - 2797) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2819, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6793 - 2819) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2801, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6795 - 2801) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2803, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6797 - 2803) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2837, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6799 - 2837) = 2693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2833, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6801 - 2833) = 8693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2851, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6803 - 2851) = 2593 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2837, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6805 - 2837) = 8693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2819, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6807 - 2819) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2833, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6809 - 2833) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2837, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6811 - 2837) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2819, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6813 - 2819) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2887, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6815 - 2887) = 8293 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2843, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6817 - 2843) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2843, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6819 - 2843) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2833, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6821 - 2833) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2861, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6823 - 2861) = 2693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2837, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6825 - 2837) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2833, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6827 - 2833) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2861, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6829 - 2861) = 8693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2837, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6831 - 2837) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2857, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6833 - 2857) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2861, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6835 - 2861) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2843, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6837 - 2843) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2851, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6839 - 2851) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2879, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6841 - 2879) = 2693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2939, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6843 - 2939) = 4093 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2851, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6845 - 2851) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2879, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6847 - 2879) = 8693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2861, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6849 - 2861) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2857, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6851 - 2857) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2879, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6853 - 2879) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2861, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6855 - 2861) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2953, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6857 - 2953) = 4093 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2897, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6859 - 2897) = 2693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2887, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6861 - 2887) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2887, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6863 - 2887) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2897, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6865 - 2897) = 8693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2879, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6867 - 2879) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2917, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6869 - 2917) = 2593 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2897, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6871 - 2897) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2879, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6873 - 2879) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2887, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6875 - 2887) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2903, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6877 - 2903) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2903, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6879 - 2903) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2887, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6881 - 2887) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2909, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6883 - 2909) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2897, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6885 - 2897) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3001, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6887 - 3001) = 6883 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2927, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6889 - 2927) = 2693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2897, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6891 - 2897) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2917, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6893 - 2917) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2927, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6895 - 2927) = 8693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2903, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6897 - 2903) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2971, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6899 - 2971) = 8293 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2927, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6901 - 2927) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2909, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6903 - 2909) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2917, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6905 - 2917) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2939, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6907 - 2939) = 8693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2957, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6909 - 2957) = 2593 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2917, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6911 - 2917) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2939, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6913 - 2939) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2927, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6915 - 2927) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3181, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6917 - 3181) = 6373 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2957, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6919 - 2957) = 2693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2927, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6921 - 2927) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2971, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6923 - 2971) = 2593 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2957, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6925 - 2957) = 8693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2939, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6927 - 2939) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2953, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6929 - 2953) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2957, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6931 - 2957) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2939, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6933 - 2939) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3049, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6935 - 3049) = 6883 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2963, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6937 - 2963) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2963, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6939 - 2963) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2953, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6941 - 2953) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2969, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6943 - 2969) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2957, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6945 - 2957) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2953, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6947 - 2953) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3041, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6949 - 3041) = 8093 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2957, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6951 - 2957) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3001, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6953 - 3001) = 2593 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3011, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6955 - 3011) = 4493 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2963, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6957 - 2963) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2971, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6959 - 2971) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2999, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6961 - 2999) = 2693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2969, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6963 - 2969) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2971, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6965 - 2971) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2999, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6967 - 2999) = 8693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3001, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6969 - 3001) = 8693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3019, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6971 - 3019) = 2593 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2999, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6973 - 2999) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2999, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6975 - 2999) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3001, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6977 - 3001) = 6793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3011, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6979 - 3011) = 8693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3019, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6981 - 3019) = 2693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3061, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6983 - 3061) = 2293 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3011, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6985 - 3011) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2999, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6987 - 2999) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3001, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6989 - 3001) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3023, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6991 - 3023) = 8693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2999, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6993 - 2999) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3001, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6995 - 3001) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3023, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6997 - 3023) = 4793 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3011, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (6999 - 3011) = 8893 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C7001 : ∀ n : ℕ, 7001 ≤ n → n ≤ 7500 → Odd n → 
    ∃ p, OMA.S_oeis_a393460.IsWitness n p := by
  intro n h1 h2 x0
  interval_cases n
  · exact ⟨3049, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7001 - 3049) = 2593 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3041, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7003 - 3041) = 2693 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3011, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7005 - 3011) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7007 - 3) = 4007 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7009 - 3) = 6007 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7011 - 2) = 9007 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7013 - 7) = 6007 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7015 - 11) = 4007 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7017 - 2) = 5107 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7019 - 13) = 6007 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7021 - 17) = 4007 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7023 - 17) = 6007 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7025 - 3) = 2207 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7027 - 5) = 2207 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7029 - 2) = 7207 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3037, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7031 - 3037) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7033 - 2) = 1307 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7035 - 2) = 3307 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7037 - 31) = 6007 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7039 - 2) = 7307 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7041 - 19) = 2207 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7043 - 37) = 6007 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7045 - 2) = 3407 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7047 - 2) = 5407 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨43, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7049 - 43) = 6007 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7051 - 29) = 2207 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7053 - 31) = 2207 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3061, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7055 - 3061) = 4993 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7057 - 2) = 5507 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7059 - 2) = 7507 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7061 - 7) = 4507 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7063 - 2) = 1607 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7065 - 2) = 3607 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7067 - 13) = 4507 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7069 - 2) = 7607 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7071 - 5) = 6607 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7073 - 7) = 6607 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7075 - 3) = 2707 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7077 - 5) = 2707 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7079 - 7) = 2707 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7081 - 3) = 8707 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7083 - 5) = 8707 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7085 - 7) = 8707 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7087 - 2) = 5807 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7089 - 11) = 8707 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7091 - 3) = 8807 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7093 - 2) = 1907 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7095 - 2) = 3907 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7097 - 19) = 8707 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7099 - 2) = 7907 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7101 - 2) = 9907 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7103 - 7) = 6907 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7105 - 3) = 2017 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7107 - 5) = 2017 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7109 - 7) = 2017 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7111 - 3) = 8017 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7113 - 2) = 1117 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7115 - 7) = 8017 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7117 - 29) = 8807 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7119 - 11) = 8017 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7121 - 3) = 8117 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7123 - 2) = 1217 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7125 - 2) = 3217 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7127 - 3) = 4217 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7129 - 3) = 6217 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7131 - 5) = 6217 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7133 - 7) = 6217 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7135 - 11) = 4217 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7137 - 11) = 6217 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7139 - 3) = 6317 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7141 - 3) = 8317 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7143 - 5) = 8317 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7145 - 3) = 2417 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7147 - 2) = 5417 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7149 - 2) = 7417 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7151 - 13) = 8317 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7153 - 11) = 2417 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7155 - 2) = 3517 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7157 - 3) = 4517 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7159 - 2) = 7517 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7161 - 7) = 4517 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7163 - 37) = 6217 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7165 - 2) = 3617 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7167 - 5) = 2617 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7169 - 7) = 2617 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7171 - 17) = 4517 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7173 - 11) = 2617 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7175 - 13) = 2617 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7177 - 2) = 5717 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7179 - 2) = 7717 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7181 - 19) = 2617 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7183 - 29) = 4517 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7185 - 23) = 2617 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7187 - 3) = 4817 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7189 - 2) = 7817 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7191 - 2) = 9817 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7193 - 31) = 2617 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7195 - 2) = 3917 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7197 - 5) = 2917 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7199 - 3) = 6917 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7201 - 5) = 6917 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7203 - 7) = 6917 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7205 - 3) = 2027 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7207 - 3) = 4027 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7209 - 2) = 7027 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7211 - 7) = 4027 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7213 - 11) = 2027 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7215 - 11) = 4027 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7217 - 3) = 4127 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7219 - 2) = 7127 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7221 - 2) = 9127 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7223 - 19) = 4027 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7225 - 11) = 4127 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7227 - 2) = 5227 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7229 - 37) = 2917 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7231 - 2) = 9227 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7233 - 2) = 1327 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7235 - 31) = 4027 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7237 - 3) = 4327 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7239 - 5) = 4327 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7241 - 7) = 4327 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7243 - 2) = 1427 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7245 - 11) = 4327 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7247 - 13) = 4327 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7249 - 3) = 6427 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7251 - 5) = 6427 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7253 - 7) = 6427 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7255 - 2) = 3527 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7257 - 2) = 5527 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7259 - 13) = 6427 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7261 - 3) = 8527 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7263 - 2) = 1627 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7265 - 7) = 8527 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨53, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7267 - 53) = 4127 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7269 - 11) = 8527 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7271 - 3) = 8627 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7273 - 5) = 8627 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7275 - 2) = 3727 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7277 - 19) = 8527 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7279 - 2) = 7727 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7281 - 13) = 8627 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7283 - 37) = 6427 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7285 - 17) = 8627 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7287 - 2) = 5827 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7289 - 3) = 6827 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7291 - 5) = 6827 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7293 - 7) = 6827 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7295 - 3) = 2927 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7297 - 2) = 5927 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7299 - 2) = 7927 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨43, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7301 - 43) = 8527 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7303 - 11) = 2927 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7305 - 2) = 3037 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨61, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7307 - 61) = 6427 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7309 - 3) = 6037 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7311 - 5) = 6037 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7313 - 7) = 6037 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7315 - 2) = 3137 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7317 - 5) = 2137 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7319 - 7) = 2137 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7321 - 2) = 9137 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7323 - 2) = 1237 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7325 - 3) = 2237 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7327 - 2) = 5237 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7329 - 2) = 7237 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7331 - 3) = 8237 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7333 - 5) = 8237 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7335 - 7) = 8237 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7337 - 3) = 4337 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7339 - 3) = 6337 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7341 - 2) = 9337 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7343 - 7) = 6337 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7345 - 3) = 2437 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7347 - 2) = 5437 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7349 - 7) = 2437 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7351 - 2) = 9437 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7353 - 11) = 2437 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7355 - 13) = 2437 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7357 - 23) = 4337 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7359 - 2) = 7537 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7361 - 3) = 8537 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7363 - 2) = 1637 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7365 - 2) = 3637 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7367 - 3) = 4637 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7369 - 3) = 6637 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7371 - 5) = 6637 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7373 - 7) = 6637 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7375 - 11) = 4637 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7377 - 2) = 5737 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7379 - 3) = 6737 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7381 - 3) = 8737 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7383 - 5) = 8737 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7385 - 3) = 2837 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7387 - 5) = 2837 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7389 - 7) = 2837 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7391 - 3) = 8837 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7393 - 5) = 8837 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7395 - 7) = 8837 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7397 - 3) = 4937 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7399 - 2) = 7937 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7401 - 7) = 4937 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7403 - 37) = 6637 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7405 - 11) = 4937 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7407 - 13) = 4937 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7409 - 3) = 6047 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7411 - 5) = 6047 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7413 - 7) = 6047 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7415 - 37) = 8737 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7417 - 2) = 5147 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7419 - 13) = 6047 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7421 - 3) = 8147 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7423 - 5) = 8147 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7425 - 7) = 8147 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨61, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7427 - 61) = 6637 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7429 - 2) = 7247 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7431 - 5) = 6247 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7433 - 7) = 6247 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7435 - 2) = 3347 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7437 - 2) = 5347 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7439 - 7) = 2347 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7441 - 23) = 8147 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7443 - 2) = 1447 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7445 - 3) = 2447 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7447 - 3) = 4447 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7449 - 5) = 4447 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7451 - 3) = 8447 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7453 - 5) = 8447 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7455 - 2) = 3547 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7457 - 3) = 4547 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7459 - 2) = 7547 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7461 - 2) = 9547 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7463 - 7) = 6547 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7465 - 3) = 2647 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7467 - 2) = 5647 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7469 - 7) = 2647 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7471 - 3) = 8647 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7473 - 2) = 1747 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7475 - 7) = 8647 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7477 - 23) = 4547 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7479 - 11) = 8647 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7481 - 3) = 8747 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7483 - 2) = 1847 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7485 - 2) = 3847 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7487 - 19) = 8647 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7489 - 11) = 8747 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7491 - 13) = 8747 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7493 - 31) = 2647 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7495 - 2) = 3947 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7497 - 19) = 8747 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7499 - 3) = 6947 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C7501 : ∀ n : ℕ, 7501 ≤ n → n ≤ 8000 → Odd n → 
    ∃ p, OMA.S_oeis_a393460.IsWitness n p := by
  intro n h1 h2 x0
  interval_cases n
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7501 - 5) = 6947 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7503 - 7) = 6947 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7505 - 37) = 8647 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7507 - 3) = 4057 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7509 - 2) = 7057 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7511 - 7) = 4057 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7513 - 17) = 6947 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7515 - 11) = 4057 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7517 - 3) = 4157 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7519 - 5) = 4157 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7521 - 2) = 9157 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7523 - 19) = 4057 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7525 - 2) = 3257 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7527 - 13) = 4157 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7529 - 3) = 6257 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7531 - 2) = 9257 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7533 - 7) = 6257 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7535 - 3) = 2357 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7537 - 3) = 4357 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7539 - 5) = 4357 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7541 - 7) = 4357 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7543 - 11) = 2357 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7545 - 2) = 3457 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7547 - 3) = 4457 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7549 - 2) = 7457 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7551 - 7) = 4457 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7553 - 19) = 4357 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7555 - 2) = 3557 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7557 - 2) = 5557 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7559 - 7) = 2557 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7561 - 17) = 4457 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7563 - 2) = 1657 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7565 - 3) = 2657 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7567 - 2) = 5657 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7569 - 5) = 4657 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7571 - 7) = 4657 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7573 - 11) = 2657 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7575 - 11) = 4657 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7577 - 13) = 4657 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7579 - 2) = 7757 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7581 - 17) = 4657 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7583 - 19) = 4657 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7585 - 3) = 2857 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7587 - 2) = 5857 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7589 - 3) = 6857 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7591 - 2) = 9857 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7593 - 7) = 6857 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7595 - 3) = 2957 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7597 - 3) = 4957 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7599 - 5) = 4957 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7601 - 7) = 4957 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7603 - 11) = 2957 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7605 - 2) = 3067 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7607 - 13) = 4957 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7609 - 3) = 6067 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7611 - 2) = 9067 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7613 - 7) = 6067 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7615 - 2) = 3167 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7617 - 2) = 5167 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7619 - 13) = 6067 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7621 - 3) = 8167 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7623 - 5) = 8167 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7625 - 3) = 2267 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7627 - 5) = 2267 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7629 - 7) = 2267 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7631 - 13) = 8167 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7633 - 2) = 1367 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7635 - 13) = 2267 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7637 - 19) = 8167 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7639 - 3) = 6367 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7641 - 5) = 6367 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7643 - 7) = 6367 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7645 - 2) = 3467 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7647 - 5) = 2467 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7649 - 7) = 2467 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7651 - 2) = 9467 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7653 - 2) = 1567 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7655 - 7) = 8467 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7657 - 3) = 4567 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7659 - 5) = 4567 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7661 - 7) = 4567 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7663 - 2) = 1667 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7665 - 11) = 4567 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7667 - 13) = 4567 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨47, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7669 - 47) = 2267 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7671 - 17) = 4567 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7673 - 19) = 4567 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7675 - 2) = 3767 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7677 - 5) = 2767 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7679 - 7) = 2767 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7681 - 2) = 9767 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7683 - 2) = 1867 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7685 - 13) = 2767 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7687 - 2) = 5867 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7689 - 2) = 7867 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7691 - 3) = 8867 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7693 - 5) = 8867 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7695 - 2) = 3967 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7697 - 3) = 4967 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7699 - 3) = 6967 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7701 - 2) = 9967 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7703 - 7) = 6967 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7705 - 11) = 4967 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7707 - 2) = 5077 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7709 - 13) = 6967 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7711 - 17) = 4967 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7713 - 17) = 6967 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7715 - 19) = 6967 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7717 - 3) = 4177 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7719 - 2) = 7177 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7721 - 7) = 4177 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7723 - 2) = 1277 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7725 - 11) = 4177 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7727 - 13) = 4177 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7729 - 3) = 6277 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7731 - 2) = 9277 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7733 - 7) = 6277 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7735 - 3) = 2377 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7737 - 5) = 2377 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7739 - 7) = 2377 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7741 - 2) = 9377 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7743 - 5) = 8377 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7745 - 3) = 2477 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7747 - 2) = 5477 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7749 - 2) = 7477 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7751 - 13) = 8377 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7753 - 11) = 2477 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7755 - 13) = 2477 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7757 - 19) = 8377 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7759 - 2) = 7577 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7761 - 5) = 6577 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7763 - 7) = 6577 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7765 - 2) = 3677 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7767 - 5) = 2677 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7769 - 7) = 2677 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7771 - 2) = 9677 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7773 - 2) = 1777 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7775 - 3) = 2777 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7777 - 5) = 2777 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7779 - 7) = 2777 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7781 - 13) = 8677 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7783 - 2) = 1877 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7785 - 2) = 3877 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7787 - 3) = 4877 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7789 - 2) = 7877 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7791 - 7) = 4877 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7793 - 31) = 2677 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7795 - 11) = 4877 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7797 - 13) = 4877 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7799 - 3) = 6977 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7801 - 5) = 6977 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7803 - 2) = 1087 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7805 - 3) = 2087 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7807 - 2) = 5087 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7809 - 7) = 2087 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7811 - 3) = 8087 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7813 - 2) = 1187 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7815 - 2) = 3187 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨61, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7817 - 61) = 6577 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7819 - 2) = 7187 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7821 - 2) = 9187 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨61, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7823 - 61) = 2677 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7825 - 3) = 2287 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7827 - 5) = 2287 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7829 - 3) = 6287 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7831 - 3) = 8287 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7833 - 5) = 8287 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7835 - 7) = 8287 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7837 - 2) = 5387 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7839 - 11) = 8287 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7841 - 3) = 8387 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7843 - 2) = 1487 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7845 - 7) = 8387 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7847 - 19) = 8287 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7849 - 2) = 7487 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7851 - 13) = 8387 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7853 - 31) = 2287 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7855 - 17) = 8387 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7857 - 19) = 8387 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7859 - 31) = 8287 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7861 - 2) = 9587 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7863 - 37) = 6287 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7865 - 3) = 2687 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7867 - 5) = 2687 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7869 - 2) = 7687 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨43, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7871 - 43) = 8287 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7873 - 2) = 1787 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7875 - 13) = 2687 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7877 - 3) = 4787 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7879 - 5) = 4787 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7881 - 2) = 9787 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨61, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7883 - 61) = 2287 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7885 - 3) = 2887 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7887 - 5) = 2887 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7889 - 7) = 2887 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7891 - 2) = 9887 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7893 - 2) = 1987 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7895 - 7) = 8887 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7897 - 2) = 5987 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7899 - 5) = 4987 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7901 - 7) = 4987 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7903 - 2) = 1097 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7905 - 11) = 4987 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7907 - 13) = 4987 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨47, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7909 - 47) = 2687 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7911 - 17) = 4987 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7913 - 19) = 4987 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7915 - 41) = 4787 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7917 - 2) = 5197 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7919 - 3) = 6197 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7921 - 5) = 6197 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7923 - 2) = 1297 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7925 - 3) = 2297 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7927 - 2) = 5297 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7929 - 2) = 7297 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7931 - 3) = 8297 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7933 - 5) = 8297 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7935 - 7) = 8297 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7937 - 3) = 4397 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7939 - 3) = 6397 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7941 - 2) = 9397 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7943 - 7) = 6397 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7945 - 11) = 4397 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7947 - 11) = 6397 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7949 - 13) = 6397 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7951 - 2) = 9497 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7953 - 2) = 1597 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7955 - 19) = 6397 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7957 - 3) = 4597 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7959 - 5) = 4597 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7961 - 3) = 8597 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7963 - 2) = 1697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7965 - 2) = 3697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7967 - 13) = 4597 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7969 - 11) = 8597 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7971 - 2) = 9697 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7973 - 19) = 4597 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7975 - 2) = 3797 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7977 - 5) = 2797 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7979 - 7) = 2797 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7981 - 23) = 8597 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7983 - 11) = 2797 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7985 - 3) = 2897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7987 - 2) = 5897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7989 - 7) = 2897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7991 - 19) = 2797 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7993 - 2) = 1997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7995 - 13) = 2897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨43, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7997 - 43) = 4597 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (7999 - 3) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C8001 : ∀ n : ℕ, 8001 ≤ n → n ≤ 8500 → Odd n → 
    ∃ p, OMA.S_oeis_a393460.IsWitness n p := by
  intro n h1 h2 x0
  interval_cases n
  · exact ⟨5, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8001 - 5) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8003 - 7) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8005 - 23) = 2897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8007 - 11) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8009 - 13) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8011 - 29) = 2897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8013 - 17) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8015 - 19) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨59, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8017 - 59) = 8597 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8019 - 23) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨67, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8021 - 67) = 4597 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8023 - 41) = 2897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8025 - 29) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8027 - 31) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨47, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8029 - 47) = 2897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨59, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8031 - 59) = 2797 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8033 - 37) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨53, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8035 - 53) = 2897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8037 - 41) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨43, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8039 - 43) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨59, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8041 - 59) = 2897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨47, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8043 - 47) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨73, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8045 - 73) = 2797 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨89, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8047 - 89) = 8597 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨53, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8049 - 53) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨79, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8051 - 79) = 2797 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨71, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8053 - 71) = 2897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨59, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8055 - 59) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨61, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8057 - 61) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨101, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8059 - 101) = 8597 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨79, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8061 - 79) = 2897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨67, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8063 - 67) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨83, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8065 - 83) = 2897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨71, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8067 - 71) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨73, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8069 - 73) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨89, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8071 - 89) = 2897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨101, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8073 - 101) = 2797 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨79, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8075 - 79) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨149, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8077 - 149) = 8297 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨83, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8079 - 83) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨109, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8081 - 109) = 2797 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨101, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8083 - 101) = 2897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨89, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8085 - 89) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨151, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8087 - 151) = 6397 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨107, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8089 - 107) = 2897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨109, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8091 - 109) = 2897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨97, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8093 - 97) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨113, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8095 - 113) = 2897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨101, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8097 - 101) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨103, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8099 - 103) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨167, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8101 - 167) = 4397 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨107, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8103 - 107) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨109, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8105 - 109) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨149, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8107 - 149) = 8597 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨113, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8109 - 113) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨139, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8111 - 139) = 2797 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨131, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8113 - 131) = 2897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨157, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8115 - 157) = 8597 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨163, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8117 - 163) = 4597 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨137, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8119 - 137) = 2897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨139, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8121 - 139) = 2897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨127, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8123 - 127) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨167, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8125 - 167) = 8597 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨131, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8127 - 131) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨157, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8129 - 157) = 2797 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨149, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8131 - 149) = 2897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨137, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8133 - 137) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨139, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8135 - 139) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨179, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8137 - 179) = 8597 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨157, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8139 - 157) = 2897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨313, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8141 - 313) = 8287 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨227, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8143 - 227) = 6197 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨149, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8145 - 149) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨151, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8147 - 151) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨167, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8149 - 167) = 2897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨179, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8151 - 179) = 2797 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨157, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8153 - 157) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨173, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8155 - 173) = 2897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨199, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8157 - 199) = 8597 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨163, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8159 - 163) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨179, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8161 - 179) = 2897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨167, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8163 - 167) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨193, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8165 - 193) = 2797 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨233, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8167 - 233) = 4397 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨173, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8169 - 173) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨199, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8171 - 199) = 2797 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨191, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8173 - 191) = 2897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨179, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8175 - 179) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨181, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8177 - 181) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨197, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8179 - 197) = 2897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨199, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8181 - 199) = 2897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨211, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8183 - 211) = 2797 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨227, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8185 - 227) = 8597 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨191, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8187 - 191) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨193, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8189 - 193) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨233, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8191 - 233) = 8597 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨197, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8193 - 197) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨199, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8195 - 199) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨239, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8197 - 239) = 8597 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨227, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8199 - 227) = 2797 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨229, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8201 - 229) = 2797 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨269, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8203 - 269) = 4397 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨223, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8205 - 223) = 2897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨211, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8207 - 211) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨227, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8209 - 227) = 2897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨229, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8211 - 229) = 2897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨241, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8213 - 241) = 2797 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨233, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8215 - 233) = 2897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨263, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8217 - 263) = 4597 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨223, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8219 - 223) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨239, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8221 - 239) = 2897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨227, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8223 - 227) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨229, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8225 - 229) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨269, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8227 - 269) = 8597 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨233, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8229 - 233) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨277, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8231 - 277) = 4597 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨251, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8233 - 251) = 2897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨239, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8235 - 239) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨241, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8237 - 241) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨257, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8239 - 257) = 2897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨269, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8241 - 269) = 2797 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨271, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8243 - 271) = 2797 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨263, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8245 - 263) = 2897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨251, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8247 - 251) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨277, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8249 - 277) = 2797 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨269, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8251 - 269) = 2897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨257, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8253 - 257) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨283, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8255 - 283) = 2797 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨383, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8257 - 383) = 4787 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨263, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8259 - 263) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨307, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8261 - 307) = 4597 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨281, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8263 - 281) = 2897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨269, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8265 - 269) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨271, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8267 - 271) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨311, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8269 - 311) = 8597 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨313, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8271 - 313) = 8597 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨277, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8273 - 277) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨293, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8275 - 293) = 2897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨281, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8277 - 281) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨283, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8279 - 283) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨347, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8281 - 347) = 4397 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨311, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8283 - 311) = 2797 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨313, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8285 - 313) = 2797 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨353, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8287 - 353) = 4397 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨293, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8289 - 293) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨337, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8291 - 337) = 4597 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨311, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8293 - 311) = 2897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨313, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8295 - 313) = 2897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨373, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8297 - 373) = 4297 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨317, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8299 - 317) = 2897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨347, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8301 - 347) = 4597 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨307, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8303 - 307) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨347, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8305 - 347) = 8597 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨311, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8307 - 311) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨313, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8309 - 313) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨353, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8311 - 353) = 8597 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨317, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8313 - 317) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨379, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8315 - 379) = 6397 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨359, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8317 - 359) = 8597 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨337, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8319 - 337) = 2897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨349, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8321 - 349) = 2797 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨389, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8323 - 389) = 4397 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨353, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8325 - 353) = 2797 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨331, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8327 - 331) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨347, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8329 - 347) = 2897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨349, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8331 - 349) = 2897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨337, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8333 - 337) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨353, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8335 - 353) = 2897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨379, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8337 - 379) = 8597 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨367, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8339 - 367) = 2797 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨359, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8341 - 359) = 2897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨347, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8343 - 347) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨349, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8345 - 349) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨389, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8347 - 389) = 8597 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨353, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8349 - 353) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨379, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8351 - 379) = 2797 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨419, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8353 - 419) = 4397 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨359, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8355 - 359) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨421, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8357 - 421) = 6397 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨401, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8359 - 401) = 8597 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨379, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8361 - 379) = 2897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨367, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8363 - 367) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨383, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8365 - 383) = 2897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨409, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8367 - 409) = 8597 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨373, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8369 - 373) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨389, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8371 - 389) = 2897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨401, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8373 - 401) = 2797 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨379, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8375 - 379) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨419, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8377 - 419) = 8597 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨383, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8379 - 383) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨409, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8381 - 409) = 2797 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨401, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8383 - 401) = 2897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨389, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8385 - 389) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨433, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8387 - 433) = 4597 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨431, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8389 - 431) = 8597 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨409, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8391 - 409) = 2897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨397, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8393 - 397) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨461, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8395 - 461) = 4397 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨401, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8397 - 401) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨463, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8399 - 463) = 6397 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨419, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8401 - 419) = 2897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨421, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8403 - 421) = 2897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨409, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8405 - 409) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨449, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8407 - 449) = 8597 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨487, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8409 - 487) = 2297 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨439, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8411 - 439) = 2797 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨431, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8413 - 431) = 2897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨419, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8415 - 419) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨421, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8417 - 421) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨461, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8419 - 461) = 8597 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨439, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8421 - 439) = 2897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨487, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8423 - 487) = 6397 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨443, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8425 - 443) = 2897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨431, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8427 - 431) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨433, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8429 - 433) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨449, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8431 - 449) = 2897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨461, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8433 - 461) = 2797 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨439, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8435 - 439) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨479, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8437 - 479) = 8597 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨443, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8439 - 443) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨487, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8441 - 487) = 4597 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨461, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8443 - 461) = 2897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨449, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8445 - 449) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨523, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8447 - 523) = 4297 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨467, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8449 - 467) = 2897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨479, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8451 - 479) = 2797 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨457, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8453 - 457) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨521, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8455 - 521) = 4397 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨461, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8457 - 461) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨463, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8459 - 463) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨479, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8461 - 479) = 2897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨467, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8463 - 467) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨541, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8465 - 541) = 4297 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨509, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8467 - 509) = 8597 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨487, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8469 - 487) = 2897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨499, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8471 - 499) = 2797 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨491, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8473 - 491) = 2897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨479, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8475 - 479) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨523, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8477 - 523) = 4597 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨521, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8479 - 521) = 8597 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨499, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8481 - 499) = 2897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨487, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8483 - 487) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨503, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8485 - 503) = 2897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨491, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8487 - 491) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨601, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8489 - 601) = 8887 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨509, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8491 - 509) = 2897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨521, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8493 - 521) = 2797 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨499, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8495 - 499) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨563, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8497 - 563) = 4397 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨503, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8499 - 503) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C8501 : ∀ n : ℕ, 8501 ≤ n → n ≤ 9000 → Odd n → 
    ∃ p, OMA.S_oeis_a393460.IsWitness n p := by
  intro n h1 h2 x0
  interval_cases n
  · exact ⟨547, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8501 - 547) = 4597 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨521, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8503 - 521) = 2897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨509, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8505 - 509) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨571, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8507 - 571) = 6397 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨587, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8509 - 587) = 2297 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨557, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8511 - 557) = 4597 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨541, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8513 - 541) = 2797 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨557, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8515 - 557) = 8597 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨521, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8517 - 521) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨523, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8519 - 523) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨563, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8521 - 563) = 8597 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨541, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8523 - 541) = 2897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨571, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8525 - 571) = 4597 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨569, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8527 - 569) = 8597 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨547, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8529 - 547) = 2897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨577, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8531 - 577) = 4597 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨599, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8533 - 599) = 4397 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨563, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8535 - 563) = 2797 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨541, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8537 - 541) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨557, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8539 - 557) = 2897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨569, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8541 - 569) = 2797 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨547, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8543 - 547) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨563, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8545 - 563) = 2897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨593, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8547 - 593) = 4597 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨577, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8549 - 577) = 2797 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨569, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8551 - 569) = 2897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨557, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8553 - 557) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨601, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8555 - 601) = 4597 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨599, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8557 - 599) = 8597 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨563, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8559 - 563) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨607, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8561 - 607) = 4597 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨641, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8563 - 641) = 2297 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨569, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8565 - 569) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨571, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8567 - 571) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨587, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8569 - 587) = 2897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨599, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8571 - 599) = 2797 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨577, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8573 - 577) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨593, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8575 - 593) = 2897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨619, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8577 - 619) = 8597 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨607, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8579 - 607) = 2797 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨599, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8581 - 599) = 2897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨587, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8583 - 587) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨613, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8585 - 613) = 2797 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨653, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8587 - 653) = 4397 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨593, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8589 - 593) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨619, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8591 - 619) = 2797 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨659, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8593 - 659) = 4397 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨599, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8595 - 599) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨601, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8597 - 601) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨617, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8599 - 617) = 2897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨619, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8601 - 619) = 2897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨607, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8603 - 607) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨647, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8605 - 647) = 8597 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨653, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8607 - 653) = 4597 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨613, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8609 - 613) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨653, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8611 - 653) = 8597 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨617, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8613 - 617) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨619, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8615 - 619) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨659, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8617 - 659) = 8597 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨647, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8619 - 647) = 2797 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨727, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8621 - 727) = 4987 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨641, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8623 - 641) = 2897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨643, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8625 - 643) = 2897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨631, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8627 - 631) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨647, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8629 - 647) = 2897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨659, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8631 - 659) = 2797 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨661, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8633 - 661) = 2797 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨653, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8635 - 653) = 2897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨641, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8637 - 641) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨643, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8639 - 643) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨659, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8641 - 659) = 2897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨647, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8643 - 647) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨673, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8645 - 673) = 2797 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨719, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8647 - 719) = 8297 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨653, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8649 - 653) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨727, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8651 - 727) = 4297 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨719, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8653 - 719) = 4397 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨659, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8655 - 659) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨661, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8657 - 661) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨677, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8659 - 677) = 2897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨727, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8661 - 727) = 4397 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨691, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8663 - 691) = 2797 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨683, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8665 - 683) = 2897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨709, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8667 - 709) = 8597 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨673, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8669 - 673) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨743, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8671 - 743) = 8297 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨677, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8673 - 677) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨739, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8675 - 739) = 6397 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨719, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8677 - 719) = 8597 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨683, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8679 - 683) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨709, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8681 - 709) = 2797 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨701, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8683 - 701) = 2897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨727, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8685 - 727) = 8597 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨691, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8687 - 691) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨761, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8689 - 761) = 8297 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨709, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8691 - 709) = 2897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨739, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8693 - 739) = 4597 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨761, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8695 - 761) = 4397 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨701, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8697 - 701) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨727, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8699 - 727) = 2797 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨719, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8701 - 719) = 2897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨769, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8703 - 769) = 4397 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨709, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8705 - 709) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨773, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8707 - 773) = 4397 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨727, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8709 - 727) = 2897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨739, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8711 - 739) = 2797 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨797, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8713 - 797) = 6197 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨719, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8715 - 719) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨823, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8717 - 823) = 4987 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨761, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8719 - 761) = 8597 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨739, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8721 - 739) = 2897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨727, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8723 - 727) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨743, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8725 - 743) = 2897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨769, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8727 - 769) = 8597 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨733, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8729 - 733) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨773, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8731 - 773) = 8597 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨751, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8733 - 751) = 2897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨739, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8735 - 739) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨809, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8737 - 809) = 8297 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨743, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8739 - 743) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨769, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8741 - 769) = 2797 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨761, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8743 - 761) = 2897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨773, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8745 - 773) = 2797 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨751, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8747 - 751) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨821, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8749 - 821) = 8297 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨769, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8751 - 769) = 2897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨757, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8753 - 757) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨773, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8755 - 773) = 2897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨761, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8757 - 761) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨787, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8759 - 787) = 2797 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨827, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8761 - 827) = 4397 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨809, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8763 - 809) = 4597 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨769, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8765 - 769) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨809, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8767 - 809) = 8597 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨773, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8769 - 773) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨877, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8771 - 877) = 4987 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨839, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8773 - 839) = 4397 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨821, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8775 - 821) = 4597 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨823, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8777 - 823) = 4597 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨797, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8779 - 797) = 2897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨809, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8781 - 809) = 2797 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨787, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8783 - 787) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨827, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8785 - 827) = 8597 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨829, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8787 - 829) = 8597 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨853, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8789 - 853) = 6397 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨809, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8791 - 809) = 2897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨797, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8793 - 797) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨823, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8795 - 823) = 2797 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨839, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8797 - 839) = 8597 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨827, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8799 - 827) = 2797 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨829, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8801 - 829) = 2797 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨821, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8803 - 821) = 2897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨809, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8805 - 809) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨811, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8807 - 811) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨827, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8809 - 827) = 2897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨829, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8811 - 829) = 2897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨859, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8813 - 859) = 4597 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨857, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8815 - 857) = 8597 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨821, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8817 - 821) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨823, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8819 - 823) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨839, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8821 - 839) = 2897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨827, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8823 - 827) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨829, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8825 - 829) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨911, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8827 - 911) = 6197 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨857, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8829 - 857) = 2797 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨859, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8831 - 859) = 2797 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨911, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8833 - 911) = 2297 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨839, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8835 - 839) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨883, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8837 - 883) = 4597 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨857, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8839 - 857) = 2897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨859, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8841 - 859) = 2897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨907, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8843 - 907) = 6397 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨863, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8845 - 863) = 2897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨911, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8847 - 911) = 6397 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨853, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8849 - 853) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨929, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8851 - 929) = 2297 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨857, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8853 - 857) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨859, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8855 - 859) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨929, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8857 - 929) = 8297 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨863, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8859 - 863) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨907, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8861 - 907) = 4597 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨881, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8863 - 881) = 2897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨883, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8865 - 883) = 2897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1039, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8867 - 1039) = 8287 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨887, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8869 - 887) = 2897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨937, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8871 - 937) = 4397 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨877, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8873 - 877) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨941, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8875 - 941) = 4397 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨881, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8877 - 881) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨883, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8879 - 883) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨947, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8881 - 947) = 4397 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨887, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8883 - 887) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨991, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8885 - 991) = 4987 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨929, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8887 - 929) = 8597 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨907, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8889 - 907) = 2897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨919, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8891 - 919) = 2797 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨911, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8893 - 911) = 2897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨937, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8895 - 937) = 8597 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1009, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8897 - 1009) = 8887 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨941, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8899 - 941) = 8597 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨919, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8901 - 919) = 2897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨907, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8903 - 907) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨947, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8905 - 947) = 8597 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨911, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8907 - 911) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨937, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8909 - 937) = 2797 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨929, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8911 - 929) = 2897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨941, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8913 - 941) = 2797 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨919, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8915 - 919) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨983, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8917 - 983) = 4397 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨937, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8919 - 937) = 2897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨967, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8921 - 967) = 4597 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨941, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8923 - 941) = 2897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨929, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8925 - 929) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨991, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8927 - 991) = 6397 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨947, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8929 - 947) = 2897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨977, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8931 - 977) = 4597 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨937, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8933 - 937) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨953, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8935 - 953) = 2897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨941, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8937 - 941) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨967, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8939 - 967) = 2797 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨983, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8941 - 983) = 8597 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨947, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8943 - 947) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨991, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8945 - 991) = 4597 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1013, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8947 - 1013) = 4397 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨953, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8949 - 953) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨997, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8951 - 997) = 4597 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨971, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8953 - 971) = 2897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨983, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8955 - 983) = 2797 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1021, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8957 - 1021) = 6397 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨977, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8959 - 977) = 2897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1033, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8961 - 1033) = 8297 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨967, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8963 - 967) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨983, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8965 - 983) = 2897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨971, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8967 - 971) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨997, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8969 - 997) = 2797 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1013, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8971 - 1013) = 8597 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨977, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8973 - 977) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1021, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8975 - 1021) = 4597 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1019, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8977 - 1019) = 8597 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨983, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8979 - 983) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1009, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8981 - 1009) = 2797 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1049, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8983 - 1049) = 4397 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1013, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8985 - 1013) = 2797 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨991, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8987 - 991) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1031, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8989 - 1031) = 8597 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1009, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8991 - 1009) = 2897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨997, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8993 - 997) = 6997 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1013, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8995 - 1013) = 2897 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1039, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8997 - 1039) = 8597 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨1063, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨by norm_num, by norm_num, by norm_num, by rw [show OMA.S_oeis_a393460.reverseDigits (8999 - 1063) = 6397 by decide]; norm_num⟩⟩
  · exact absurd x0 (by decide)

end OMA.Sol_oeis_a393460_R1_H2_R1_H3

open OMA.Sol_oeis_a393460_R1_H2_R1_H3 in
theorem OMA.solution : OMA.R_oeis_a393460_R1_H2_R1.H3 := by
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
