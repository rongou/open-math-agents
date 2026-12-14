import OMAReductions.R_oeis_a330775_R2
import Mathlib

/-
  Every prime p with 5000 < p ≤ 5150 has an even m with 0 < m ≤ p and mp + 1 prime.
  The leftover is every prime p > 5150.
-/

namespace OMA.R_oeis_a330775_R2_H2_R1

private theorem exists_5001 (hp : Nat.Prime 5001) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5001 ∧ Nat.Prime (m * 5001 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5002 (hp : Nat.Prime 5002) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5002 ∧ Nat.Prime (m * 5002 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5003 (hp : Nat.Prime 5003) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5003 ∧ Nat.Prime (m * 5003 + 1) :=
  ⟨2, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5004 (hp : Nat.Prime 5004) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5004 ∧ Nat.Prime (m * 5004 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5005 (hp : Nat.Prime 5005) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5005 ∧ Nat.Prime (m * 5005 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5006 (hp : Nat.Prime 5006) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5006 ∧ Nat.Prime (m * 5006 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5007 (hp : Nat.Prime 5007) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5007 ∧ Nat.Prime (m * 5007 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5008 (hp : Nat.Prime 5008) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5008 ∧ Nat.Prime (m * 5008 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5009 (hp : Nat.Prime 5009) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5009 ∧ Nat.Prime (m * 5009 + 1) :=
  ⟨18, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5010 (hp : Nat.Prime 5010) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5010 ∧ Nat.Prime (m * 5010 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5011 (hp : Nat.Prime 5011) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5011 ∧ Nat.Prime (m * 5011 + 1) :=
  ⟨10, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5012 (hp : Nat.Prime 5012) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5012 ∧ Nat.Prime (m * 5012 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5013 (hp : Nat.Prime 5013) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5013 ∧ Nat.Prime (m * 5013 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5014 (hp : Nat.Prime 5014) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5014 ∧ Nat.Prime (m * 5014 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5015 (hp : Nat.Prime 5015) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5015 ∧ Nat.Prime (m * 5015 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5016 (hp : Nat.Prime 5016) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5016 ∧ Nat.Prime (m * 5016 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5017 (hp : Nat.Prime 5017) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5017 ∧ Nat.Prime (m * 5017 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5018 (hp : Nat.Prime 5018) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5018 ∧ Nat.Prime (m * 5018 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5019 (hp : Nat.Prime 5019) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5019 ∧ Nat.Prime (m * 5019 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5020 (hp : Nat.Prime 5020) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5020 ∧ Nat.Prime (m * 5020 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5021 (hp : Nat.Prime 5021) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5021 ∧ Nat.Prime (m * 5021 + 1) :=
  ⟨8, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5022 (hp : Nat.Prime 5022) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5022 ∧ Nat.Prime (m * 5022 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5023 (hp : Nat.Prime 5023) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5023 ∧ Nat.Prime (m * 5023 + 1) :=
  ⟨6, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5024 (hp : Nat.Prime 5024) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5024 ∧ Nat.Prime (m * 5024 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5025 (hp : Nat.Prime 5025) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5025 ∧ Nat.Prime (m * 5025 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5026 (hp : Nat.Prime 5026) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5026 ∧ Nat.Prime (m * 5026 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5027 (hp : Nat.Prime 5027) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5027 ∧ Nat.Prime (m * 5027 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5028 (hp : Nat.Prime 5028) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5028 ∧ Nat.Prime (m * 5028 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5029 (hp : Nat.Prime 5029) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5029 ∧ Nat.Prime (m * 5029 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5030 (hp : Nat.Prime 5030) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5030 ∧ Nat.Prime (m * 5030 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5031 (hp : Nat.Prime 5031) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5031 ∧ Nat.Prime (m * 5031 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5032 (hp : Nat.Prime 5032) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5032 ∧ Nat.Prime (m * 5032 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5033 (hp : Nat.Prime 5033) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5033 ∧ Nat.Prime (m * 5033 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5034 (hp : Nat.Prime 5034) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5034 ∧ Nat.Prime (m * 5034 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5035 (hp : Nat.Prime 5035) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5035 ∧ Nat.Prime (m * 5035 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5036 (hp : Nat.Prime 5036) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5036 ∧ Nat.Prime (m * 5036 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5037 (hp : Nat.Prime 5037) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5037 ∧ Nat.Prime (m * 5037 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5038 (hp : Nat.Prime 5038) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5038 ∧ Nat.Prime (m * 5038 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5039 (hp : Nat.Prime 5039) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5039 ∧ Nat.Prime (m * 5039 + 1) :=
  ⟨2, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5040 (hp : Nat.Prime 5040) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5040 ∧ Nat.Prime (m * 5040 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5041 (hp : Nat.Prime 5041) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5041 ∧ Nat.Prime (m * 5041 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5042 (hp : Nat.Prime 5042) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5042 ∧ Nat.Prime (m * 5042 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5043 (hp : Nat.Prime 5043) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5043 ∧ Nat.Prime (m * 5043 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5044 (hp : Nat.Prime 5044) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5044 ∧ Nat.Prime (m * 5044 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5045 (hp : Nat.Prime 5045) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5045 ∧ Nat.Prime (m * 5045 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5046 (hp : Nat.Prime 5046) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5046 ∧ Nat.Prime (m * 5046 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5047 (hp : Nat.Prime 5047) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5047 ∧ Nat.Prime (m * 5047 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5048 (hp : Nat.Prime 5048) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5048 ∧ Nat.Prime (m * 5048 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5049 (hp : Nat.Prime 5049) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5049 ∧ Nat.Prime (m * 5049 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5050 (hp : Nat.Prime 5050) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5050 ∧ Nat.Prime (m * 5050 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5051 (hp : Nat.Prime 5051) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5051 ∧ Nat.Prime (m * 5051 + 1) :=
  ⟨2, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5052 (hp : Nat.Prime 5052) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5052 ∧ Nat.Prime (m * 5052 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5053 (hp : Nat.Prime 5053) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5053 ∧ Nat.Prime (m * 5053 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5054 (hp : Nat.Prime 5054) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5054 ∧ Nat.Prime (m * 5054 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5055 (hp : Nat.Prime 5055) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5055 ∧ Nat.Prime (m * 5055 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5056 (hp : Nat.Prime 5056) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5056 ∧ Nat.Prime (m * 5056 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5057 (hp : Nat.Prime 5057) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5057 ∧ Nat.Prime (m * 5057 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5058 (hp : Nat.Prime 5058) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5058 ∧ Nat.Prime (m * 5058 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5059 (hp : Nat.Prime 5059) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5059 ∧ Nat.Prime (m * 5059 + 1) :=
  ⟨10, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5060 (hp : Nat.Prime 5060) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5060 ∧ Nat.Prime (m * 5060 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5061 (hp : Nat.Prime 5061) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5061 ∧ Nat.Prime (m * 5061 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5062 (hp : Nat.Prime 5062) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5062 ∧ Nat.Prime (m * 5062 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5063 (hp : Nat.Prime 5063) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5063 ∧ Nat.Prime (m * 5063 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5064 (hp : Nat.Prime 5064) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5064 ∧ Nat.Prime (m * 5064 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5065 (hp : Nat.Prime 5065) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5065 ∧ Nat.Prime (m * 5065 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5066 (hp : Nat.Prime 5066) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5066 ∧ Nat.Prime (m * 5066 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5067 (hp : Nat.Prime 5067) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5067 ∧ Nat.Prime (m * 5067 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5068 (hp : Nat.Prime 5068) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5068 ∧ Nat.Prime (m * 5068 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5069 (hp : Nat.Prime 5069) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5069 ∧ Nat.Prime (m * 5069 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5070 (hp : Nat.Prime 5070) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5070 ∧ Nat.Prime (m * 5070 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5071 (hp : Nat.Prime 5071) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5071 ∧ Nat.Prime (m * 5071 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5072 (hp : Nat.Prime 5072) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5072 ∧ Nat.Prime (m * 5072 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5073 (hp : Nat.Prime 5073) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5073 ∧ Nat.Prime (m * 5073 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5074 (hp : Nat.Prime 5074) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5074 ∧ Nat.Prime (m * 5074 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5075 (hp : Nat.Prime 5075) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5075 ∧ Nat.Prime (m * 5075 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5076 (hp : Nat.Prime 5076) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5076 ∧ Nat.Prime (m * 5076 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5077 (hp : Nat.Prime 5077) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5077 ∧ Nat.Prime (m * 5077 + 1) :=
  ⟨16, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5078 (hp : Nat.Prime 5078) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5078 ∧ Nat.Prime (m * 5078 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5079 (hp : Nat.Prime 5079) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5079 ∧ Nat.Prime (m * 5079 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5080 (hp : Nat.Prime 5080) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5080 ∧ Nat.Prime (m * 5080 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5081 (hp : Nat.Prime 5081) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5081 ∧ Nat.Prime (m * 5081 + 1) :=
  ⟨2, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5082 (hp : Nat.Prime 5082) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5082 ∧ Nat.Prime (m * 5082 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5083 (hp : Nat.Prime 5083) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5083 ∧ Nat.Prime (m * 5083 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5084 (hp : Nat.Prime 5084) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5084 ∧ Nat.Prime (m * 5084 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5085 (hp : Nat.Prime 5085) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5085 ∧ Nat.Prime (m * 5085 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5086 (hp : Nat.Prime 5086) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5086 ∧ Nat.Prime (m * 5086 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5087 (hp : Nat.Prime 5087) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5087 ∧ Nat.Prime (m * 5087 + 1) :=
  ⟨8, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5088 (hp : Nat.Prime 5088) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5088 ∧ Nat.Prime (m * 5088 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5089 (hp : Nat.Prime 5089) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5089 ∧ Nat.Prime (m * 5089 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5090 (hp : Nat.Prime 5090) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5090 ∧ Nat.Prime (m * 5090 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5091 (hp : Nat.Prime 5091) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5091 ∧ Nat.Prime (m * 5091 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5092 (hp : Nat.Prime 5092) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5092 ∧ Nat.Prime (m * 5092 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5093 (hp : Nat.Prime 5093) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5093 ∧ Nat.Prime (m * 5093 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5094 (hp : Nat.Prime 5094) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5094 ∧ Nat.Prime (m * 5094 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5095 (hp : Nat.Prime 5095) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5095 ∧ Nat.Prime (m * 5095 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5096 (hp : Nat.Prime 5096) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5096 ∧ Nat.Prime (m * 5096 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5097 (hp : Nat.Prime 5097) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5097 ∧ Nat.Prime (m * 5097 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5098 (hp : Nat.Prime 5098) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5098 ∧ Nat.Prime (m * 5098 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5099 (hp : Nat.Prime 5099) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5099 ∧ Nat.Prime (m * 5099 + 1) :=
  ⟨14, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5100 (hp : Nat.Prime 5100) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5100 ∧ Nat.Prime (m * 5100 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5101 (hp : Nat.Prime 5101) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5101 ∧ Nat.Prime (m * 5101 + 1) :=
  ⟨22, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5102 (hp : Nat.Prime 5102) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5102 ∧ Nat.Prime (m * 5102 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5103 (hp : Nat.Prime 5103) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5103 ∧ Nat.Prime (m * 5103 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5104 (hp : Nat.Prime 5104) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5104 ∧ Nat.Prime (m * 5104 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5105 (hp : Nat.Prime 5105) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5105 ∧ Nat.Prime (m * 5105 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5106 (hp : Nat.Prime 5106) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5106 ∧ Nat.Prime (m * 5106 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5107 (hp : Nat.Prime 5107) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5107 ∧ Nat.Prime (m * 5107 + 1) :=
  ⟨6, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5108 (hp : Nat.Prime 5108) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5108 ∧ Nat.Prime (m * 5108 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5109 (hp : Nat.Prime 5109) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5109 ∧ Nat.Prime (m * 5109 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5110 (hp : Nat.Prime 5110) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5110 ∧ Nat.Prime (m * 5110 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5111 (hp : Nat.Prime 5111) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5111 ∧ Nat.Prime (m * 5111 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5112 (hp : Nat.Prime 5112) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5112 ∧ Nat.Prime (m * 5112 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5113 (hp : Nat.Prime 5113) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5113 ∧ Nat.Prime (m * 5113 + 1) :=
  ⟨10, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5114 (hp : Nat.Prime 5114) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5114 ∧ Nat.Prime (m * 5114 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5115 (hp : Nat.Prime 5115) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5115 ∧ Nat.Prime (m * 5115 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5116 (hp : Nat.Prime 5116) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5116 ∧ Nat.Prime (m * 5116 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5117 (hp : Nat.Prime 5117) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5117 ∧ Nat.Prime (m * 5117 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5118 (hp : Nat.Prime 5118) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5118 ∧ Nat.Prime (m * 5118 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5119 (hp : Nat.Prime 5119) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5119 ∧ Nat.Prime (m * 5119 + 1) :=
  ⟨4, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5120 (hp : Nat.Prime 5120) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5120 ∧ Nat.Prime (m * 5120 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5121 (hp : Nat.Prime 5121) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5121 ∧ Nat.Prime (m * 5121 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5122 (hp : Nat.Prime 5122) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5122 ∧ Nat.Prime (m * 5122 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5123 (hp : Nat.Prime 5123) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5123 ∧ Nat.Prime (m * 5123 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5124 (hp : Nat.Prime 5124) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5124 ∧ Nat.Prime (m * 5124 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5125 (hp : Nat.Prime 5125) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5125 ∧ Nat.Prime (m * 5125 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5126 (hp : Nat.Prime 5126) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5126 ∧ Nat.Prime (m * 5126 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5127 (hp : Nat.Prime 5127) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5127 ∧ Nat.Prime (m * 5127 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5128 (hp : Nat.Prime 5128) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5128 ∧ Nat.Prime (m * 5128 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5129 (hp : Nat.Prime 5129) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5129 ∧ Nat.Prime (m * 5129 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5130 (hp : Nat.Prime 5130) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5130 ∧ Nat.Prime (m * 5130 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5131 (hp : Nat.Prime 5131) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5131 ∧ Nat.Prime (m * 5131 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5132 (hp : Nat.Prime 5132) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5132 ∧ Nat.Prime (m * 5132 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5133 (hp : Nat.Prime 5133) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5133 ∧ Nat.Prime (m * 5133 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5134 (hp : Nat.Prime 5134) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5134 ∧ Nat.Prime (m * 5134 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5135 (hp : Nat.Prime 5135) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5135 ∧ Nat.Prime (m * 5135 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5136 (hp : Nat.Prime 5136) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5136 ∧ Nat.Prime (m * 5136 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5137 (hp : Nat.Prime 5137) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5137 ∧ Nat.Prime (m * 5137 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5138 (hp : Nat.Prime 5138) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5138 ∧ Nat.Prime (m * 5138 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5139 (hp : Nat.Prime 5139) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5139 ∧ Nat.Prime (m * 5139 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5140 (hp : Nat.Prime 5140) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5140 ∧ Nat.Prime (m * 5140 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5141 (hp : Nat.Prime 5141) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5141 ∧ Nat.Prime (m * 5141 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5142 (hp : Nat.Prime 5142) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5142 ∧ Nat.Prime (m * 5142 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5143 (hp : Nat.Prime 5143) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5143 ∧ Nat.Prime (m * 5143 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5144 (hp : Nat.Prime 5144) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5144 ∧ Nat.Prime (m * 5144 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5145 (hp : Nat.Prime 5145) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5145 ∧ Nat.Prime (m * 5145 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5146 (hp : Nat.Prime 5146) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5146 ∧ Nat.Prime (m * 5146 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5147 (hp : Nat.Prime 5147) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5147 ∧ Nat.Prime (m * 5147 + 1) :=
  ⟨8, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5148 (hp : Nat.Prime 5148) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5148 ∧ Nat.Prime (m * 5148 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5149 (hp : Nat.Prime 5149) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5149 ∧ Nat.Prime (m * 5149 + 1) :=
  absurd hp (by norm_num)
private theorem exists_5150 (hp : Nat.Prime 5150) : ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ 5150 ∧ Nat.Prime (m * 5150 + 1) :=
  absurd hp (by norm_num)
private theorem exists_block_5001_5020 (p : ℕ) (hlo : 5001 ≤ p) (hhi : p ≤ 5020) (hp : Nat.Prime p) :
    ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ p ∧ Nat.Prime (m * p + 1) := by
  interval_cases p
  · exact exists_5001 hp
  · exact exists_5002 hp
  · exact exists_5003 hp
  · exact exists_5004 hp
  · exact exists_5005 hp
  · exact exists_5006 hp
  · exact exists_5007 hp
  · exact exists_5008 hp
  · exact exists_5009 hp
  · exact exists_5010 hp
  · exact exists_5011 hp
  · exact exists_5012 hp
  · exact exists_5013 hp
  · exact exists_5014 hp
  · exact exists_5015 hp
  · exact exists_5016 hp
  · exact exists_5017 hp
  · exact exists_5018 hp
  · exact exists_5019 hp
  · exact exists_5020 hp
private theorem exists_block_5021_5040 (p : ℕ) (hlo : 5021 ≤ p) (hhi : p ≤ 5040) (hp : Nat.Prime p) :
    ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ p ∧ Nat.Prime (m * p + 1) := by
  interval_cases p
  · exact exists_5021 hp
  · exact exists_5022 hp
  · exact exists_5023 hp
  · exact exists_5024 hp
  · exact exists_5025 hp
  · exact exists_5026 hp
  · exact exists_5027 hp
  · exact exists_5028 hp
  · exact exists_5029 hp
  · exact exists_5030 hp
  · exact exists_5031 hp
  · exact exists_5032 hp
  · exact exists_5033 hp
  · exact exists_5034 hp
  · exact exists_5035 hp
  · exact exists_5036 hp
  · exact exists_5037 hp
  · exact exists_5038 hp
  · exact exists_5039 hp
  · exact exists_5040 hp
private theorem exists_block_5041_5060 (p : ℕ) (hlo : 5041 ≤ p) (hhi : p ≤ 5060) (hp : Nat.Prime p) :
    ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ p ∧ Nat.Prime (m * p + 1) := by
  interval_cases p
  · exact exists_5041 hp
  · exact exists_5042 hp
  · exact exists_5043 hp
  · exact exists_5044 hp
  · exact exists_5045 hp
  · exact exists_5046 hp
  · exact exists_5047 hp
  · exact exists_5048 hp
  · exact exists_5049 hp
  · exact exists_5050 hp
  · exact exists_5051 hp
  · exact exists_5052 hp
  · exact exists_5053 hp
  · exact exists_5054 hp
  · exact exists_5055 hp
  · exact exists_5056 hp
  · exact exists_5057 hp
  · exact exists_5058 hp
  · exact exists_5059 hp
  · exact exists_5060 hp
private theorem exists_block_5061_5080 (p : ℕ) (hlo : 5061 ≤ p) (hhi : p ≤ 5080) (hp : Nat.Prime p) :
    ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ p ∧ Nat.Prime (m * p + 1) := by
  interval_cases p
  · exact exists_5061 hp
  · exact exists_5062 hp
  · exact exists_5063 hp
  · exact exists_5064 hp
  · exact exists_5065 hp
  · exact exists_5066 hp
  · exact exists_5067 hp
  · exact exists_5068 hp
  · exact exists_5069 hp
  · exact exists_5070 hp
  · exact exists_5071 hp
  · exact exists_5072 hp
  · exact exists_5073 hp
  · exact exists_5074 hp
  · exact exists_5075 hp
  · exact exists_5076 hp
  · exact exists_5077 hp
  · exact exists_5078 hp
  · exact exists_5079 hp
  · exact exists_5080 hp
private theorem exists_block_5081_5100 (p : ℕ) (hlo : 5081 ≤ p) (hhi : p ≤ 5100) (hp : Nat.Prime p) :
    ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ p ∧ Nat.Prime (m * p + 1) := by
  interval_cases p
  · exact exists_5081 hp
  · exact exists_5082 hp
  · exact exists_5083 hp
  · exact exists_5084 hp
  · exact exists_5085 hp
  · exact exists_5086 hp
  · exact exists_5087 hp
  · exact exists_5088 hp
  · exact exists_5089 hp
  · exact exists_5090 hp
  · exact exists_5091 hp
  · exact exists_5092 hp
  · exact exists_5093 hp
  · exact exists_5094 hp
  · exact exists_5095 hp
  · exact exists_5096 hp
  · exact exists_5097 hp
  · exact exists_5098 hp
  · exact exists_5099 hp
  · exact exists_5100 hp
private theorem exists_block_5101_5120 (p : ℕ) (hlo : 5101 ≤ p) (hhi : p ≤ 5120) (hp : Nat.Prime p) :
    ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ p ∧ Nat.Prime (m * p + 1) := by
  interval_cases p
  · exact exists_5101 hp
  · exact exists_5102 hp
  · exact exists_5103 hp
  · exact exists_5104 hp
  · exact exists_5105 hp
  · exact exists_5106 hp
  · exact exists_5107 hp
  · exact exists_5108 hp
  · exact exists_5109 hp
  · exact exists_5110 hp
  · exact exists_5111 hp
  · exact exists_5112 hp
  · exact exists_5113 hp
  · exact exists_5114 hp
  · exact exists_5115 hp
  · exact exists_5116 hp
  · exact exists_5117 hp
  · exact exists_5118 hp
  · exact exists_5119 hp
  · exact exists_5120 hp
private theorem exists_block_5121_5140 (p : ℕ) (hlo : 5121 ≤ p) (hhi : p ≤ 5140) (hp : Nat.Prime p) :
    ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ p ∧ Nat.Prime (m * p + 1) := by
  interval_cases p
  · exact exists_5121 hp
  · exact exists_5122 hp
  · exact exists_5123 hp
  · exact exists_5124 hp
  · exact exists_5125 hp
  · exact exists_5126 hp
  · exact exists_5127 hp
  · exact exists_5128 hp
  · exact exists_5129 hp
  · exact exists_5130 hp
  · exact exists_5131 hp
  · exact exists_5132 hp
  · exact exists_5133 hp
  · exact exists_5134 hp
  · exact exists_5135 hp
  · exact exists_5136 hp
  · exact exists_5137 hp
  · exact exists_5138 hp
  · exact exists_5139 hp
  · exact exists_5140 hp
private theorem exists_block_5141_5150 (p : ℕ) (hlo : 5141 ≤ p) (hhi : p ≤ 5150) (hp : Nat.Prime p) :
    ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ p ∧ Nat.Prime (m * p + 1) := by
  interval_cases p
  · exact exists_5141 hp
  · exact exists_5142 hp
  · exact exists_5143 hp
  · exact exists_5144 hp
  · exact exists_5145 hp
  · exact exists_5146 hp
  · exact exists_5147 hp
  · exact exists_5148 hp
  · exact exists_5149 hp
  · exact exists_5150 hp

private theorem exists_of_range (p : ℕ) (hn : 5000 < p) (hN : p ≤ 5150) (hp : Nat.Prime p) :
    ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ p ∧ Nat.Prime (m * p + 1) := by
  rcases Nat.lt_or_ge p 5021 with h5021 | h5021
  · exact exists_block_5001_5020 p (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h5021) hp
  rcases Nat.lt_or_ge p 5041 with h5041 | h5041
  · exact exists_block_5021_5040 p h5021 (Nat.lt_succ_iff.mp h5041) hp
  rcases Nat.lt_or_ge p 5061 with h5061 | h5061
  · exact exists_block_5041_5060 p h5041 (Nat.lt_succ_iff.mp h5061) hp
  rcases Nat.lt_or_ge p 5081 with h5081 | h5081
  · exact exists_block_5061_5080 p h5061 (Nat.lt_succ_iff.mp h5081) hp
  rcases Nat.lt_or_ge p 5101 with h5101 | h5101
  · exact exists_block_5081_5100 p h5081 (Nat.lt_succ_iff.mp h5101) hp
  rcases Nat.lt_or_ge p 5121 with h5121 | h5121
  · exact exists_block_5101_5120 p h5101 (Nat.lt_succ_iff.mp h5121) hp
  rcases Nat.lt_or_ge p 5141 with h5141 | h5141
  · exact exists_block_5121_5140 p h5121 (Nat.lt_succ_iff.mp h5141) hp
  exact exists_block_5141_5150 p h5141 hN hp

def H1 : Prop :=
  ∀ p : ℕ, 5000 < p → p ≤ 5150 → Nat.Prime p → ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ p ∧ Nat.Prime (m * p + 1)

def H2 : Prop :=
  ∀ p : ℕ, 5150 < p → Nat.Prime p → ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ p ∧ Nat.Prime (m * p + 1)

theorem H1_holds : H1 := by
  intro p hn hN hp
  exact exists_of_range p hn hN hp

theorem main : H1 → H2 → OMA.R_oeis_a330775_R2.H2 := by
  intro h1 h2 p hl hp
  rcases Nat.lt_or_ge 5150 p with h | h
  · exact h2 p h hp
  · exact h1 p hl h hp

end OMA.R_oeis_a330775_R2_H2_R1
