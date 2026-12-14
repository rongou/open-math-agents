import OMAReductions.R_oeis_a219966_R1_H2_R1
import Mathlib

/-
  Every n with 5000 < n ≤ 5150 has primes p, q with p + q + (n % 2) q = n, 2q ≤ n and q + 6 prime.
  The leftover is every n > 5150.
-/

namespace OMA.R_oeis_a219966_R1_H2_R1_H2_R1

private theorem exists_5001 : ∃ p q : ℕ, p + q + (5001 % 2) * q = 5001 ∧ 2 * q ≤ 5001 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) :=
  ⟨4987, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5002 : ∃ p q : ℕ, p + q + (5002 % 2) * q = 5002 ∧ 2 * q ≤ 5002 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) :=
  ⟨4919, 83, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5003 : ∃ p q : ℕ, p + q + (5003 % 2) * q = 5003 ∧ 2 * q ≤ 5003 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) :=
  ⟨4993, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5004 : ∃ p q : ℕ, p + q + (5004 % 2) * q = 5004 ∧ 2 * q ≤ 5004 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) :=
  ⟨4999, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5005 : ∃ p q : ℕ, p + q + (5005 % 2) * q = 5005 ∧ 2 * q ≤ 5005 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) :=
  ⟨4943, 31, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5006 : ∃ p q : ℕ, p + q + (5006 % 2) * q = 5006 ∧ 2 * q ≤ 5006 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) :=
  ⟨4999, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5007 : ∃ p q : ℕ, p + q + (5007 % 2) * q = 5007 ∧ 2 * q ≤ 5007 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) :=
  ⟨4993, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5008 : ∃ p q : ℕ, p + q + (5008 % 2) * q = 5008 ∧ 2 * q ≤ 5008 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) :=
  ⟨5003, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5009 : ∃ p q : ℕ, p + q + (5009 % 2) * q = 5009 ∧ 2 * q ≤ 5009 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) :=
  ⟨4999, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5010 : ∃ p q : ℕ, p + q + (5010 % 2) * q = 5010 ∧ 2 * q ≤ 5010 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) :=
  ⟨5003, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5011 : ∃ p q : ℕ, p + q + (5011 % 2) * q = 5011 ∧ 2 * q ≤ 5011 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) :=
  ⟨4937, 37, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5012 : ∃ p q : ℕ, p + q + (5012 % 2) * q = 5012 ∧ 2 * q ≤ 5012 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) :=
  ⟨4999, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5013 : ∃ p q : ℕ, p + q + (5013 % 2) * q = 5013 ∧ 2 * q ≤ 5013 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) :=
  ⟨5003, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5014 : ∃ p q : ℕ, p + q + (5014 % 2) * q = 5014 ∧ 2 * q ≤ 5014 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) :=
  ⟨5009, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5015 : ∃ p q : ℕ, p + q + (5015 % 2) * q = 5015 ∧ 2 * q ≤ 5015 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) :=
  ⟨4993, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5016 : ∃ p q : ℕ, p + q + (5016 % 2) * q = 5016 ∧ 2 * q ≤ 5016 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) :=
  ⟨5011, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5017 : ∃ p q : ℕ, p + q + (5017 % 2) * q = 5017 ∧ 2 * q ≤ 5017 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) :=
  ⟨5003, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5018 : ∃ p q : ℕ, p + q + (5018 % 2) * q = 5018 ∧ 2 * q ≤ 5018 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) :=
  ⟨5011, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5019 : ∃ p q : ℕ, p + q + (5019 % 2) * q = 5019 ∧ 2 * q ≤ 5019 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) :=
  ⟨5009, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5020 : ∃ p q : ℕ, p + q + (5020 % 2) * q = 5020 ∧ 2 * q ≤ 5020 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) :=
  ⟨5009, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5021 : ∃ p q : ℕ, p + q + (5021 % 2) * q = 5021 ∧ 2 * q ≤ 5021 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) :=
  ⟨5011, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5022 : ∃ p q : ℕ, p + q + (5022 % 2) * q = 5022 ∧ 2 * q ≤ 5022 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) :=
  ⟨5011, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5023 : ∃ p q : ℕ, p + q + (5023 % 2) * q = 5023 ∧ 2 * q ≤ 5023 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) :=
  ⟨5009, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5024 : ∃ p q : ℕ, p + q + (5024 % 2) * q = 5024 ∧ 2 * q ≤ 5024 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) :=
  ⟨5011, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5025 : ∃ p q : ℕ, p + q + (5025 % 2) * q = 5025 ∧ 2 * q ≤ 5025 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) :=
  ⟨5011, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5026 : ∃ p q : ℕ, p + q + (5026 % 2) * q = 5026 ∧ 2 * q ≤ 5026 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) :=
  ⟨5021, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5027 : ∃ p q : ℕ, p + q + (5027 % 2) * q = 5027 ∧ 2 * q ≤ 5027 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) :=
  ⟨4993, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5028 : ∃ p q : ℕ, p + q + (5028 % 2) * q = 5028 ∧ 2 * q ≤ 5028 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) :=
  ⟨5023, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5029 : ∃ p q : ℕ, p + q + (5029 % 2) * q = 5029 ∧ 2 * q ≤ 5029 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) :=
  ⟨5003, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5030 : ∃ p q : ℕ, p + q + (5030 % 2) * q = 5030 ∧ 2 * q ≤ 5030 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) :=
  ⟨5023, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5031 : ∃ p q : ℕ, p + q + (5031 % 2) * q = 5031 ∧ 2 * q ≤ 5031 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) :=
  ⟨5021, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5032 : ∃ p q : ℕ, p + q + (5032 % 2) * q = 5032 ∧ 2 * q ≤ 5032 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) :=
  ⟨5021, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5033 : ∃ p q : ℕ, p + q + (5033 % 2) * q = 5033 ∧ 2 * q ≤ 5033 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) :=
  ⟨5023, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5034 : ∃ p q : ℕ, p + q + (5034 % 2) * q = 5034 ∧ 2 * q ≤ 5034 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) :=
  ⟨5023, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5035 : ∃ p q : ℕ, p + q + (5035 % 2) * q = 5035 ∧ 2 * q ≤ 5035 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) :=
  ⟨5021, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5036 : ∃ p q : ℕ, p + q + (5036 % 2) * q = 5036 ∧ 2 * q ≤ 5036 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) :=
  ⟨5023, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5037 : ∃ p q : ℕ, p + q + (5037 % 2) * q = 5037 ∧ 2 * q ≤ 5037 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) :=
  ⟨5023, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5038 : ∃ p q : ℕ, p + q + (5038 % 2) * q = 5038 ∧ 2 * q ≤ 5038 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) :=
  ⟨5021, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5039 : ∃ p q : ℕ, p + q + (5039 % 2) * q = 5039 ∧ 2 * q ≤ 5039 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) :=
  ⟨4993, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5040 : ∃ p q : ℕ, p + q + (5040 % 2) * q = 5040 ∧ 2 * q ≤ 5040 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) :=
  ⟨5023, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5041 : ∃ p q : ℕ, p + q + (5041 % 2) * q = 5041 ∧ 2 * q ≤ 5041 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) :=
  ⟨4967, 37, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5042 : ∃ p q : ℕ, p + q + (5042 % 2) * q = 5042 ∧ 2 * q ≤ 5042 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) :=
  ⟨5011, 31, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5043 : ∃ p q : ℕ, p + q + (5043 % 2) * q = 5043 ∧ 2 * q ≤ 5043 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) :=
  ⟨5021, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5044 : ∃ p q : ℕ, p + q + (5044 % 2) * q = 5044 ∧ 2 * q ≤ 5044 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) :=
  ⟨5039, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5045 : ∃ p q : ℕ, p + q + (5045 % 2) * q = 5045 ∧ 2 * q ≤ 5045 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) :=
  ⟨5023, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5046 : ∃ p q : ℕ, p + q + (5046 % 2) * q = 5046 ∧ 2 * q ≤ 5046 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) :=
  ⟨5039, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5047 : ∃ p q : ℕ, p + q + (5047 % 2) * q = 5047 ∧ 2 * q ≤ 5047 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) :=
  ⟨5021, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5048 : ∃ p q : ℕ, p + q + (5048 % 2) * q = 5048 ∧ 2 * q ≤ 5048 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) :=
  ⟨5011, 37, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5049 : ∃ p q : ℕ, p + q + (5049 % 2) * q = 5049 ∧ 2 * q ≤ 5049 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) :=
  ⟨5039, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5050 : ∃ p q : ℕ, p + q + (5050 % 2) * q = 5050 ∧ 2 * q ≤ 5050 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) :=
  ⟨5039, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5051 : ∃ p q : ℕ, p + q + (5051 % 2) * q = 5051 ∧ 2 * q ≤ 5051 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) :=
  ⟨4969, 41, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5052 : ∃ p q : ℕ, p + q + (5052 % 2) * q = 5052 ∧ 2 * q ≤ 5052 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) :=
  ⟨5039, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5053 : ∃ p q : ℕ, p + q + (5053 % 2) * q = 5053 ∧ 2 * q ≤ 5053 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) :=
  ⟨5039, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5054 : ∃ p q : ℕ, p + q + (5054 % 2) * q = 5054 ∧ 2 * q ≤ 5054 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) :=
  ⟨5023, 31, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5055 : ∃ p q : ℕ, p + q + (5055 % 2) * q = 5055 ∧ 2 * q ≤ 5055 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) :=
  ⟨5021, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5056 : ∃ p q : ℕ, p + q + (5056 % 2) * q = 5056 ∧ 2 * q ≤ 5056 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) :=
  ⟨5051, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5057 : ∃ p q : ℕ, p + q + (5057 % 2) * q = 5057 ∧ 2 * q ≤ 5057 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) :=
  ⟨5023, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5058 : ∃ p q : ℕ, p + q + (5058 % 2) * q = 5058 ∧ 2 * q ≤ 5058 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) :=
  ⟨5051, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5059 : ∃ p q : ℕ, p + q + (5059 % 2) * q = 5059 ∧ 2 * q ≤ 5059 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) :=
  ⟨4937, 61, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5060 : ∃ p q : ℕ, p + q + (5060 % 2) * q = 5060 ∧ 2 * q ≤ 5060 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) :=
  ⟨5023, 37, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5061 : ∃ p q : ℕ, p + q + (5061 % 2) * q = 5061 ∧ 2 * q ≤ 5061 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) :=
  ⟨5051, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5062 : ∃ p q : ℕ, p + q + (5062 % 2) * q = 5062 ∧ 2 * q ≤ 5062 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) :=
  ⟨5051, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5063 : ∃ p q : ℕ, p + q + (5063 % 2) * q = 5063 ∧ 2 * q ≤ 5063 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) :=
  ⟨4969, 47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5064 : ∃ p q : ℕ, p + q + (5064 % 2) * q = 5064 ∧ 2 * q ≤ 5064 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) :=
  ⟨5059, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5065 : ∃ p q : ℕ, p + q + (5065 % 2) * q = 5065 ∧ 2 * q ≤ 5065 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) :=
  ⟨5051, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5066 : ∃ p q : ℕ, p + q + (5066 % 2) * q = 5066 ∧ 2 * q ≤ 5066 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) :=
  ⟨5059, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5067 : ∃ p q : ℕ, p + q + (5067 % 2) * q = 5067 ∧ 2 * q ≤ 5067 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) :=
  ⟨5021, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5068 : ∃ p q : ℕ, p + q + (5068 % 2) * q = 5068 ∧ 2 * q ≤ 5068 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) :=
  ⟨5051, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5069 : ∃ p q : ℕ, p + q + (5069 % 2) * q = 5069 ∧ 2 * q ≤ 5069 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) :=
  ⟨5059, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5070 : ∃ p q : ℕ, p + q + (5070 % 2) * q = 5070 ∧ 2 * q ≤ 5070 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) :=
  ⟨5059, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5071 : ∃ p q : ℕ, p + q + (5071 % 2) * q = 5071 ∧ 2 * q ≤ 5071 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) :=
  ⟨5009, 31, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5072 : ∃ p q : ℕ, p + q + (5072 % 2) * q = 5072 ∧ 2 * q ≤ 5072 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) :=
  ⟨5059, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5073 : ∃ p q : ℕ, p + q + (5073 % 2) * q = 5073 ∧ 2 * q ≤ 5073 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) :=
  ⟨5059, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5074 : ∃ p q : ℕ, p + q + (5074 % 2) * q = 5074 ∧ 2 * q ≤ 5074 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) :=
  ⟨5051, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5075 : ∃ p q : ℕ, p + q + (5075 % 2) * q = 5075 ∧ 2 * q ≤ 5075 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) :=
  ⟨4993, 41, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5076 : ∃ p q : ℕ, p + q + (5076 % 2) * q = 5076 ∧ 2 * q ≤ 5076 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) :=
  ⟨5059, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5077 : ∃ p q : ℕ, p + q + (5077 % 2) * q = 5077 ∧ 2 * q ≤ 5077 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) :=
  ⟨5051, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5078 : ∃ p q : ℕ, p + q + (5078 % 2) * q = 5078 ∧ 2 * q ≤ 5078 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) :=
  ⟨5011, 67, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5079 : ∃ p q : ℕ, p + q + (5079 % 2) * q = 5079 ∧ 2 * q ≤ 5079 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) :=
  ⟨4973, 53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5080 : ∃ p q : ℕ, p + q + (5080 % 2) * q = 5080 ∧ 2 * q ≤ 5080 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) :=
  ⟨5039, 41, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5081 : ∃ p q : ℕ, p + q + (5081 % 2) * q = 5081 ∧ 2 * q ≤ 5081 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) :=
  ⟨5059, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5082 : ∃ p q : ℕ, p + q + (5082 % 2) * q = 5082 ∧ 2 * q ≤ 5082 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) :=
  ⟨5077, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5083 : ∃ p q : ℕ, p + q + (5083 % 2) * q = 5083 ∧ 2 * q ≤ 5083 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) :=
  ⟨5021, 31, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5084 : ∃ p q : ℕ, p + q + (5084 % 2) * q = 5084 ∧ 2 * q ≤ 5084 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) :=
  ⟨5077, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5085 : ∃ p q : ℕ, p + q + (5085 % 2) * q = 5085 ∧ 2 * q ≤ 5085 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) :=
  ⟨5059, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5086 : ∃ p q : ℕ, p + q + (5086 % 2) * q = 5086 ∧ 2 * q ≤ 5086 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) :=
  ⟨5081, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5087 : ∃ p q : ℕ, p + q + (5087 % 2) * q = 5087 ∧ 2 * q ≤ 5087 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) :=
  ⟨5077, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5088 : ∃ p q : ℕ, p + q + (5088 % 2) * q = 5088 ∧ 2 * q ≤ 5088 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) :=
  ⟨5081, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5089 : ∃ p q : ℕ, p + q + (5089 % 2) * q = 5089 ∧ 2 * q ≤ 5089 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) :=
  ⟨4967, 61, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5090 : ∃ p q : ℕ, p + q + (5090 % 2) * q = 5090 ∧ 2 * q ≤ 5090 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) :=
  ⟨5077, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5091 : ∃ p q : ℕ, p + q + (5091 % 2) * q = 5091 ∧ 2 * q ≤ 5091 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) :=
  ⟨5081, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5092 : ∃ p q : ℕ, p + q + (5092 % 2) * q = 5092 ∧ 2 * q ≤ 5092 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) :=
  ⟨5087, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5093 : ∃ p q : ℕ, p + q + (5093 % 2) * q = 5093 ∧ 2 * q ≤ 5093 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) :=
  ⟨5059, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5094 : ∃ p q : ℕ, p + q + (5094 % 2) * q = 5094 ∧ 2 * q ≤ 5094 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) :=
  ⟨5087, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5095 : ∃ p q : ℕ, p + q + (5095 % 2) * q = 5095 ∧ 2 * q ≤ 5095 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) :=
  ⟨5081, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5096 : ∃ p q : ℕ, p + q + (5096 % 2) * q = 5096 ∧ 2 * q ≤ 5096 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) :=
  ⟨5059, 37, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5097 : ∃ p q : ℕ, p + q + (5097 % 2) * q = 5097 ∧ 2 * q ≤ 5097 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) :=
  ⟨5087, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5098 : ∃ p q : ℕ, p + q + (5098 % 2) * q = 5098 ∧ 2 * q ≤ 5098 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) :=
  ⟨5087, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5099 : ∃ p q : ℕ, p + q + (5099 % 2) * q = 5099 ∧ 2 * q ≤ 5099 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) :=
  ⟨5077, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5100 : ∃ p q : ℕ, p + q + (5100 % 2) * q = 5100 ∧ 2 * q ≤ 5100 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) :=
  ⟨5087, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5101 : ∃ p q : ℕ, p + q + (5101 % 2) * q = 5101 ∧ 2 * q ≤ 5101 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) :=
  ⟨5087, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5102 : ∃ p q : ℕ, p + q + (5102 % 2) * q = 5102 ∧ 2 * q ≤ 5102 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) :=
  ⟨4999, 103, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5103 : ∃ p q : ℕ, p + q + (5103 % 2) * q = 5103 ∧ 2 * q ≤ 5103 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) :=
  ⟨5081, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5104 : ∃ p q : ℕ, p + q + (5104 % 2) * q = 5104 ∧ 2 * q ≤ 5104 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) :=
  ⟨5099, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5105 : ∃ p q : ℕ, p + q + (5105 % 2) * q = 5105 ∧ 2 * q ≤ 5105 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) :=
  ⟨5059, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5106 : ∃ p q : ℕ, p + q + (5106 % 2) * q = 5106 ∧ 2 * q ≤ 5106 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) :=
  ⟨5101, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5107 : ∃ p q : ℕ, p + q + (5107 % 2) * q = 5107 ∧ 2 * q ≤ 5107 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) :=
  ⟨5081, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5108 : ∃ p q : ℕ, p + q + (5108 % 2) * q = 5108 ∧ 2 * q ≤ 5108 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) :=
  ⟨5101, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5109 : ∃ p q : ℕ, p + q + (5109 % 2) * q = 5109 ∧ 2 * q ≤ 5109 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) :=
  ⟨5099, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5110 : ∃ p q : ℕ, p + q + (5110 % 2) * q = 5110 ∧ 2 * q ≤ 5110 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) :=
  ⟨5099, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5111 : ∃ p q : ℕ, p + q + (5111 % 2) * q = 5111 ∧ 2 * q ≤ 5111 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) :=
  ⟨5101, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5112 : ∃ p q : ℕ, p + q + (5112 % 2) * q = 5112 ∧ 2 * q ≤ 5112 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) :=
  ⟨5107, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5113 : ∃ p q : ℕ, p + q + (5113 % 2) * q = 5113 ∧ 2 * q ≤ 5113 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) :=
  ⟨5099, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5114 : ∃ p q : ℕ, p + q + (5114 % 2) * q = 5114 ∧ 2 * q ≤ 5114 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) :=
  ⟨5107, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5115 : ∃ p q : ℕ, p + q + (5115 % 2) * q = 5115 ∧ 2 * q ≤ 5115 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) :=
  ⟨5101, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5116 : ∃ p q : ℕ, p + q + (5116 % 2) * q = 5116 ∧ 2 * q ≤ 5116 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) :=
  ⟨5099, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5117 : ∃ p q : ℕ, p + q + (5117 % 2) * q = 5117 ∧ 2 * q ≤ 5117 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) :=
  ⟨5107, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5118 : ∃ p q : ℕ, p + q + (5118 % 2) * q = 5118 ∧ 2 * q ≤ 5118 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) :=
  ⟨5113, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5119 : ∃ p q : ℕ, p + q + (5119 % 2) * q = 5119 ∧ 2 * q ≤ 5119 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) :=
  ⟨4973, 73, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5120 : ∃ p q : ℕ, p + q + (5120 % 2) * q = 5120 ∧ 2 * q ≤ 5120 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) :=
  ⟨5113, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5121 : ∃ p q : ℕ, p + q + (5121 % 2) * q = 5121 ∧ 2 * q ≤ 5121 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) :=
  ⟨5107, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5122 : ∃ p q : ℕ, p + q + (5122 % 2) * q = 5122 ∧ 2 * q ≤ 5122 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) :=
  ⟨5099, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5123 : ∃ p q : ℕ, p + q + (5123 % 2) * q = 5123 ∧ 2 * q ≤ 5123 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) :=
  ⟨5113, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5124 : ∃ p q : ℕ, p + q + (5124 % 2) * q = 5124 ∧ 2 * q ≤ 5124 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) :=
  ⟨5119, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5125 : ∃ p q : ℕ, p + q + (5125 % 2) * q = 5125 ∧ 2 * q ≤ 5125 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) :=
  ⟨5099, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5126 : ∃ p q : ℕ, p + q + (5126 % 2) * q = 5126 ∧ 2 * q ≤ 5126 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) :=
  ⟨5119, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5127 : ∃ p q : ℕ, p + q + (5127 % 2) * q = 5127 ∧ 2 * q ≤ 5127 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) :=
  ⟨5113, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5128 : ∃ p q : ℕ, p + q + (5128 % 2) * q = 5128 ∧ 2 * q ≤ 5128 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) :=
  ⟨5087, 41, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5129 : ∃ p q : ℕ, p + q + (5129 % 2) * q = 5129 ∧ 2 * q ≤ 5129 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) :=
  ⟨5119, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5130 : ∃ p q : ℕ, p + q + (5130 % 2) * q = 5130 ∧ 2 * q ≤ 5130 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) :=
  ⟨5119, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5131 : ∃ p q : ℕ, p + q + (5131 % 2) * q = 5131 ∧ 2 * q ≤ 5131 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) :=
  ⟨5009, 61, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5132 : ∃ p q : ℕ, p + q + (5132 % 2) * q = 5132 ∧ 2 * q ≤ 5132 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) :=
  ⟨5119, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5133 : ∃ p q : ℕ, p + q + (5133 % 2) * q = 5133 ∧ 2 * q ≤ 5133 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) :=
  ⟨5119, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5134 : ∃ p q : ℕ, p + q + (5134 % 2) * q = 5134 ∧ 2 * q ≤ 5134 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) :=
  ⟨5087, 47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5135 : ∃ p q : ℕ, p + q + (5135 % 2) * q = 5135 ∧ 2 * q ≤ 5135 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) :=
  ⟨5113, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5136 : ∃ p q : ℕ, p + q + (5136 % 2) * q = 5136 ∧ 2 * q ≤ 5136 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) :=
  ⟨5119, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5137 : ∃ p q : ℕ, p + q + (5137 % 2) * q = 5137 ∧ 2 * q ≤ 5137 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) :=
  ⟨5003, 67, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5138 : ∃ p q : ℕ, p + q + (5138 % 2) * q = 5138 ∧ 2 * q ≤ 5138 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) :=
  ⟨5107, 31, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5139 : ∃ p q : ℕ, p + q + (5139 % 2) * q = 5139 ∧ 2 * q ≤ 5139 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) :=
  ⟨5113, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5140 : ∃ p q : ℕ, p + q + (5140 % 2) * q = 5140 ∧ 2 * q ≤ 5140 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) :=
  ⟨5099, 41, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5141 : ∃ p q : ℕ, p + q + (5141 % 2) * q = 5141 ∧ 2 * q ≤ 5141 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) :=
  ⟨5119, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5142 : ∃ p q : ℕ, p + q + (5142 % 2) * q = 5142 ∧ 2 * q ≤ 5142 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) :=
  ⟨5119, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5143 : ∃ p q : ℕ, p + q + (5143 % 2) * q = 5143 ∧ 2 * q ≤ 5143 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) :=
  ⟨5081, 31, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5144 : ∃ p q : ℕ, p + q + (5144 % 2) * q = 5144 ∧ 2 * q ≤ 5144 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) :=
  ⟨5113, 31, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5145 : ∃ p q : ℕ, p + q + (5145 % 2) * q = 5145 ∧ 2 * q ≤ 5145 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) :=
  ⟨5119, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5146 : ∃ p q : ℕ, p + q + (5146 % 2) * q = 5146 ∧ 2 * q ≤ 5146 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) :=
  ⟨5099, 47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5147 : ∃ p q : ℕ, p + q + (5147 % 2) * q = 5147 ∧ 2 * q ≤ 5147 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) :=
  ⟨5113, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5148 : ∃ p q : ℕ, p + q + (5148 % 2) * q = 5148 ∧ 2 * q ≤ 5148 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) :=
  ⟨5107, 41, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5149 : ∃ p q : ℕ, p + q + (5149 % 2) * q = 5149 ∧ 2 * q ≤ 5149 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) :=
  ⟨5087, 31, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5150 : ∃ p q : ℕ, p + q + (5150 % 2) * q = 5150 ∧ 2 * q ≤ 5150 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) :=
  ⟨5119, 31, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_5001_5020 (n : ℕ) (hlo : 5001 ≤ n) (hhi : n ≤ 5020) :
    ∃ p q : ℕ, p + q + (n % 2) * q = n ∧ 2 * q ≤ n ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) := by
  interval_cases n
  · exact exists_5001
  · exact exists_5002
  · exact exists_5003
  · exact exists_5004
  · exact exists_5005
  · exact exists_5006
  · exact exists_5007
  · exact exists_5008
  · exact exists_5009
  · exact exists_5010
  · exact exists_5011
  · exact exists_5012
  · exact exists_5013
  · exact exists_5014
  · exact exists_5015
  · exact exists_5016
  · exact exists_5017
  · exact exists_5018
  · exact exists_5019
  · exact exists_5020
private theorem exists_block_5021_5040 (n : ℕ) (hlo : 5021 ≤ n) (hhi : n ≤ 5040) :
    ∃ p q : ℕ, p + q + (n % 2) * q = n ∧ 2 * q ≤ n ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) := by
  interval_cases n
  · exact exists_5021
  · exact exists_5022
  · exact exists_5023
  · exact exists_5024
  · exact exists_5025
  · exact exists_5026
  · exact exists_5027
  · exact exists_5028
  · exact exists_5029
  · exact exists_5030
  · exact exists_5031
  · exact exists_5032
  · exact exists_5033
  · exact exists_5034
  · exact exists_5035
  · exact exists_5036
  · exact exists_5037
  · exact exists_5038
  · exact exists_5039
  · exact exists_5040
private theorem exists_block_5041_5060 (n : ℕ) (hlo : 5041 ≤ n) (hhi : n ≤ 5060) :
    ∃ p q : ℕ, p + q + (n % 2) * q = n ∧ 2 * q ≤ n ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) := by
  interval_cases n
  · exact exists_5041
  · exact exists_5042
  · exact exists_5043
  · exact exists_5044
  · exact exists_5045
  · exact exists_5046
  · exact exists_5047
  · exact exists_5048
  · exact exists_5049
  · exact exists_5050
  · exact exists_5051
  · exact exists_5052
  · exact exists_5053
  · exact exists_5054
  · exact exists_5055
  · exact exists_5056
  · exact exists_5057
  · exact exists_5058
  · exact exists_5059
  · exact exists_5060
private theorem exists_block_5061_5080 (n : ℕ) (hlo : 5061 ≤ n) (hhi : n ≤ 5080) :
    ∃ p q : ℕ, p + q + (n % 2) * q = n ∧ 2 * q ≤ n ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) := by
  interval_cases n
  · exact exists_5061
  · exact exists_5062
  · exact exists_5063
  · exact exists_5064
  · exact exists_5065
  · exact exists_5066
  · exact exists_5067
  · exact exists_5068
  · exact exists_5069
  · exact exists_5070
  · exact exists_5071
  · exact exists_5072
  · exact exists_5073
  · exact exists_5074
  · exact exists_5075
  · exact exists_5076
  · exact exists_5077
  · exact exists_5078
  · exact exists_5079
  · exact exists_5080
private theorem exists_block_5081_5100 (n : ℕ) (hlo : 5081 ≤ n) (hhi : n ≤ 5100) :
    ∃ p q : ℕ, p + q + (n % 2) * q = n ∧ 2 * q ≤ n ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) := by
  interval_cases n
  · exact exists_5081
  · exact exists_5082
  · exact exists_5083
  · exact exists_5084
  · exact exists_5085
  · exact exists_5086
  · exact exists_5087
  · exact exists_5088
  · exact exists_5089
  · exact exists_5090
  · exact exists_5091
  · exact exists_5092
  · exact exists_5093
  · exact exists_5094
  · exact exists_5095
  · exact exists_5096
  · exact exists_5097
  · exact exists_5098
  · exact exists_5099
  · exact exists_5100
private theorem exists_block_5101_5120 (n : ℕ) (hlo : 5101 ≤ n) (hhi : n ≤ 5120) :
    ∃ p q : ℕ, p + q + (n % 2) * q = n ∧ 2 * q ≤ n ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) := by
  interval_cases n
  · exact exists_5101
  · exact exists_5102
  · exact exists_5103
  · exact exists_5104
  · exact exists_5105
  · exact exists_5106
  · exact exists_5107
  · exact exists_5108
  · exact exists_5109
  · exact exists_5110
  · exact exists_5111
  · exact exists_5112
  · exact exists_5113
  · exact exists_5114
  · exact exists_5115
  · exact exists_5116
  · exact exists_5117
  · exact exists_5118
  · exact exists_5119
  · exact exists_5120
private theorem exists_block_5121_5140 (n : ℕ) (hlo : 5121 ≤ n) (hhi : n ≤ 5140) :
    ∃ p q : ℕ, p + q + (n % 2) * q = n ∧ 2 * q ≤ n ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) := by
  interval_cases n
  · exact exists_5121
  · exact exists_5122
  · exact exists_5123
  · exact exists_5124
  · exact exists_5125
  · exact exists_5126
  · exact exists_5127
  · exact exists_5128
  · exact exists_5129
  · exact exists_5130
  · exact exists_5131
  · exact exists_5132
  · exact exists_5133
  · exact exists_5134
  · exact exists_5135
  · exact exists_5136
  · exact exists_5137
  · exact exists_5138
  · exact exists_5139
  · exact exists_5140
private theorem exists_block_5141_5150 (n : ℕ) (hlo : 5141 ≤ n) (hhi : n ≤ 5150) :
    ∃ p q : ℕ, p + q + (n % 2) * q = n ∧ 2 * q ≤ n ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) := by
  interval_cases n
  · exact exists_5141
  · exact exists_5142
  · exact exists_5143
  · exact exists_5144
  · exact exists_5145
  · exact exists_5146
  · exact exists_5147
  · exact exists_5148
  · exact exists_5149
  · exact exists_5150

private theorem exists_of_range (n : ℕ) (hn : 5000 < n) (hN : n ≤ 5150) :
    ∃ p q : ℕ, p + q + (n % 2) * q = n ∧ 2 * q ≤ n ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) := by
  rcases Nat.lt_or_ge n 5021 with h5021 | h5021
  · exact exists_block_5001_5020 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h5021)
  rcases Nat.lt_or_ge n 5041 with h5041 | h5041
  · exact exists_block_5021_5040 n h5021 (Nat.lt_succ_iff.mp h5041)
  rcases Nat.lt_or_ge n 5061 with h5061 | h5061
  · exact exists_block_5041_5060 n h5041 (Nat.lt_succ_iff.mp h5061)
  rcases Nat.lt_or_ge n 5081 with h5081 | h5081
  · exact exists_block_5061_5080 n h5061 (Nat.lt_succ_iff.mp h5081)
  rcases Nat.lt_or_ge n 5101 with h5101 | h5101
  · exact exists_block_5081_5100 n h5081 (Nat.lt_succ_iff.mp h5101)
  rcases Nat.lt_or_ge n 5121 with h5121 | h5121
  · exact exists_block_5101_5120 n h5101 (Nat.lt_succ_iff.mp h5121)
  rcases Nat.lt_or_ge n 5141 with h5141 | h5141
  · exact exists_block_5121_5140 n h5121 (Nat.lt_succ_iff.mp h5141)
  exact exists_block_5141_5150 n h5141 hN

def H1 : Prop :=
  ∀ n : ℕ, 5000 < n → n ≤ 5150 → ∃ p q : ℕ, p + q + (n % 2) * q = n ∧ 2 * q ≤ n ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6)

def H2 : Prop :=
  ∀ n : ℕ, 5150 < n → 11 < n → ∃ p q : ℕ, p + q + (n % 2) * q = n ∧ 2 * q ≤ n ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6)

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a219966_R1_H2_R1.H2 := by
  intro h1 h2 n h11 hl
  rcases Nat.lt_or_ge 5150 n with h | h
  · exact h2 n h h11
  · exact h1 n hl h

end OMA.R_oeis_a219966_R1_H2_R1_H2_R1
