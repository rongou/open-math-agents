import OMAReductions.R_oeis_a111151_R1
import Mathlib

/-
  Every n with 300000 < n ≤ 300150 is a^2 + b^3 + c^4 + d^5.
  The leftover is every n > 300150.
-/

namespace OMA.R_oeis_a111151_R1_H2_R1

private theorem exists_300001 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300001 :=
  ⟨538, 21, 6, 0, by norm_num⟩
private theorem exists_300002 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300002 :=
  ⟨109, 66, 5, 0, by norm_num⟩
private theorem exists_300003 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300003 :=
  ⟨521, 1, 13, 0, by norm_num⟩
private theorem exists_300004 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300004 :=
  ⟨521, 1, 13, 1, by norm_num⟩
private theorem exists_300005 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300005 :=
  ⟨507, 35, 3, 0, by norm_num⟩
private theorem exists_300006 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300006 :=
  ⟨462, 33, 15, 0, by norm_num⟩
private theorem exists_300007 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300007 :=
  ⟨336, 55, 12, 0, by norm_num⟩
private theorem exists_300008 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300008 :=
  ⟨484, 6, 16, 0, by norm_num⟩
private theorem exists_300009 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300009 :=
  ⟨461, 28, 16, 0, by norm_num⟩
private theorem exists_300010 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300010 :=
  ⟨521, 2, 13, 0, by norm_num⟩
private theorem exists_300011 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300011 :=
  ⟨521, 2, 13, 1, by norm_num⟩
private theorem exists_300012 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300012 :=
  ⟨418, 50, 4, 2, by norm_num⟩
private theorem exists_300013 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300013 :=
  ⟨409, 51, 3, 0, by norm_num⟩
private theorem exists_300014 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300014 :=
  ⟨525, 29, 0, 0, by norm_num⟩
private theorem exists_300015 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300015 :=
  ⟨525, 29, 1, 0, by norm_num⟩
private theorem exists_300016 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300016 :=
  ⟨469, 39, 12, 0, by norm_num⟩
private theorem exists_300017 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300017 :=
  ⟨469, 39, 12, 1, by norm_num⟩
private theorem exists_300018 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300018 :=
  ⟨543, 17, 4, 0, by norm_num⟩
private theorem exists_300019 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300019 :=
  ⟨547, 9, 3, 0, by norm_num⟩
private theorem exists_300020 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300020 :=
  ⟨362, 40, 18, 0, by norm_num⟩
private theorem exists_300021 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300021 :=
  ⟨362, 40, 18, 1, by norm_num⟩
private theorem exists_300022 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300022 :=
  ⟨457, 45, 2, 2, by norm_num⟩
private theorem exists_300023 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300023 :=
  ⟨246, 43, 20, 0, by norm_num⟩
private theorem exists_300024 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300024 :=
  ⟨240, 62, 8, 0, by norm_num⟩
private theorem exists_300025 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300025 :=
  ⟨545, 14, 4, 0, by norm_num⟩
private theorem exists_300026 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300026 :=
  ⟨233, 58, 15, 0, by norm_num⟩
private theorem exists_300027 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300027 :=
  ⟨233, 58, 15, 1, by norm_num⟩
private theorem exists_300028 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300028 :=
  ⟨106, 66, 6, 0, by norm_num⟩
private theorem exists_300029 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300029 :=
  ⟨510, 34, 5, 0, by norm_num⟩
private theorem exists_300030 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300030 :=
  ⟨525, 29, 2, 0, by norm_num⟩
private theorem exists_300031 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300031 :=
  ⟨537, 21, 7, 0, by norm_num⟩
private theorem exists_300032 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300032 :=
  ⟨544, 16, 0, 0, by norm_num⟩
private theorem exists_300033 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300033 :=
  ⟨544, 16, 1, 0, by norm_num⟩
private theorem exists_300034 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300034 :=
  ⟨177, 64, 9, 0, by norm_num⟩
private theorem exists_300035 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300035 :=
  ⟨177, 64, 9, 1, by norm_num⟩
private theorem exists_300036 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300036 :=
  ⟨194, 64, 4, 0, by norm_num⟩
private theorem exists_300037 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300037 :=
  ⟨146, 65, 8, 0, by norm_num⟩
private theorem exists_300038 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300038 :=
  ⟨539, 21, 4, 0, by norm_num⟩
private theorem exists_300039 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300039 :=
  ⟨539, 21, 4, 1, by norm_num⟩
private theorem exists_300040 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300040 :=
  ⟨112, 66, 0, 0, by norm_num⟩
private theorem exists_300041 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300041 :=
  ⟨112, 66, 1, 0, by norm_num⟩
private theorem exists_300042 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300042 :=
  ⟨112, 66, 1, 1, by norm_num⟩
private theorem exists_300043 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300043 :=
  ⟨363, 49, 15, 0, by norm_num⟩
private theorem exists_300044 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300044 :=
  ⟨490, 39, 5, 0, by norm_num⟩
private theorem exists_300045 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300045 :=
  ⟨490, 39, 5, 1, by norm_num⟩
private theorem exists_300046 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300046 :=
  ⟨388, 53, 5, 0, by norm_num⟩
private theorem exists_300047 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300047 :=
  ⟨200, 63, 10, 0, by norm_num⟩
private theorem exists_300048 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300048 :=
  ⟨544, 16, 2, 0, by norm_num⟩
private theorem exists_300049 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300049 :=
  ⟨535, 24, 0, 0, by norm_num⟩
private theorem exists_300050 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300050 :=
  ⟨535, 24, 1, 0, by norm_num⟩
private theorem exists_300051 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300051 :=
  ⟨535, 24, 1, 1, by norm_num⟩
private theorem exists_300052 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300052 :=
  ⟨447, 43, 12, 0, by norm_num⟩
private theorem exists_300053 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300053 :=
  ⟨23, 27, 23, 0, by norm_num⟩
private theorem exists_300054 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300054 :=
  ⟨299, 37, 20, 0, by norm_num⟩
private theorem exists_300055 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300055 :=
  ⟨457, 45, 3, 0, by norm_num⟩
private theorem exists_300056 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300056 :=
  ⟨112, 66, 2, 0, by norm_num⟩
private theorem exists_300057 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300057 :=
  ⟨517, 32, 0, 0, by norm_num⟩
private theorem exists_300058 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300058 :=
  ⟨517, 32, 1, 0, by norm_num⟩
private theorem exists_300059 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300059 :=
  ⟨427, 49, 3, 0, by norm_num⟩
private theorem exists_300060 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300060 :=
  ⟨474, 42, 6, 0, by norm_num⟩
private theorem exists_300061 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300061 :=
  ⟨533, 11, 11, 0, by norm_num⟩
private theorem exists_300062 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300062 :=
  ⟨338, 57, 5, 0, by norm_num⟩
private theorem exists_300063 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300063 :=
  ⟨497, 37, 7, 0, by norm_num⟩
private theorem exists_300064 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300064 :=
  ⟨228, 24, 22, 0, by norm_num⟩
private theorem exists_300065 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300065 :=
  ⟨535, 24, 2, 0, by norm_num⟩
private theorem exists_300066 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300066 :=
  ⟨323, 58, 5, 0, by norm_num⟩
private theorem exists_300067 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300067 :=
  ⟨323, 58, 5, 1, by norm_num⟩
private theorem exists_300068 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300068 :=
  ⟨42, 47, 21, 0, by norm_num⟩
private theorem exists_300069 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300069 :=
  ⟨534, 17, 10, 0, by norm_num⟩
private theorem exists_300070 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300070 :=
  ⟨406, 17, 19, 0, by norm_num⟩
private theorem exists_300071 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300071 :=
  ⟨360, 55, 8, 0, by norm_num⟩
private theorem exists_300072 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300072 :=
  ⟨443, 47, 0, 0, by norm_num⟩
private theorem exists_300073 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300073 :=
  ⟨443, 47, 1, 0, by norm_num⟩
private theorem exists_300074 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300074 :=
  ⟨443, 47, 1, 1, by norm_num⟩
private theorem exists_300075 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300075 :=
  ⟨363, 49, 15, 2, by norm_num⟩
private theorem exists_300076 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300076 :=
  ⟨301, 59, 8, 0, by norm_num⟩
private theorem exists_300077 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300077 :=
  ⟨301, 59, 8, 1, by norm_num⟩
private theorem exists_300078 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300078 :=
  ⟨215, 53, 18, 0, by norm_num⟩
private theorem exists_300079 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300079 :=
  ⟨522, 19, 12, 0, by norm_num⟩
private theorem exists_300080 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300080 :=
  ⟨522, 19, 12, 1, by norm_num⟩
private theorem exists_300081 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300081 :=
  ⟨535, 24, 0, 2, by norm_num⟩
private theorem exists_300082 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300082 :=
  ⟨104, 65, 11, 0, by norm_num⟩
private theorem exists_300083 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300083 :=
  ⟨520, 27, 10, 0, by norm_num⟩
private theorem exists_300084 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300084 :=
  ⟨365, 19, 20, 0, by norm_num⟩
private theorem exists_300085 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300085 :=
  ⟨365, 19, 20, 1, by norm_num⟩
private theorem exists_300086 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300086 :=
  ⟨87, 61, 16, 0, by norm_num⟩
private theorem exists_300087 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300087 :=
  ⟨463, 13, 17, 0, by norm_num⟩
private theorem exists_300088 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300088 :=
  ⟨324, 58, 0, 0, by norm_num⟩
private theorem exists_300089 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300089 :=
  ⟨324, 58, 1, 0, by norm_num⟩
private theorem exists_300090 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300090 :=
  ⟨68, 25, 23, 0, by norm_num⟩
private theorem exists_300091 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300091 :=
  ⟨68, 25, 23, 1, by norm_num⟩
private theorem exists_300092 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300092 :=
  ⟨538, 22, 0, 0, by norm_num⟩
private theorem exists_300093 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300093 :=
  ⟨538, 22, 1, 0, by norm_num⟩
private theorem exists_300094 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300094 :=
  ⟨538, 22, 1, 1, by norm_num⟩
private theorem exists_300095 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300095 :=
  ⟨525, 29, 3, 0, by norm_num⟩
private theorem exists_300096 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300096 :=
  ⟨544, 4, 8, 0, by norm_num⟩
private theorem exists_300097 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300097 :=
  ⟨537, 12, 10, 0, by norm_num⟩
private theorem exists_300098 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300098 :=
  ⟨101, 66, 7, 0, by norm_num⟩
private theorem exists_300099 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300099 :=
  ⟨272, 59, 12, 0, by norm_num⟩
private theorem exists_300100 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300100 :=
  ⟨290, 60, 0, 0, by norm_num⟩
private theorem exists_300101 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300101 :=
  ⟨290, 60, 1, 0, by norm_num⟩
private theorem exists_300102 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300102 :=
  ⟨290, 60, 1, 1, by norm_num⟩
private theorem exists_300103 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300103 :=
  ⟨254, 11, 22, 0, by norm_num⟩
private theorem exists_300104 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300104 :=
  ⟨324, 58, 2, 0, by norm_num⟩
private theorem exists_300105 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300105 :=
  ⟨413, 40, 16, 0, by norm_num⟩
private theorem exists_300106 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300106 :=
  ⟨461, 44, 7, 0, by norm_num⟩
private theorem exists_300107 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300107 :=
  ⟨325, 1, 21, 0, by norm_num⟩
private theorem exists_300108 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300108 :=
  ⟨538, 22, 2, 0, by norm_num⟩
private theorem exists_300109 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300109 :=
  ⟨522, 30, 5, 0, by norm_num⟩
private theorem exists_300110 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300110 :=
  ⟨413, 45, 14, 0, by norm_num⟩
private theorem exists_300111 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300111 :=
  ⟨413, 45, 14, 1, by norm_num⟩
private theorem exists_300112 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300112 :=
  ⟨476, 20, 16, 0, by norm_num⟩
private theorem exists_300113 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300113 :=
  ⟨544, 16, 3, 0, by norm_num⟩
private theorem exists_300114 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300114 :=
  ⟨339, 57, 0, 0, by norm_num⟩
private theorem exists_300115 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300115 :=
  ⟨339, 57, 1, 0, by norm_num⟩
private theorem exists_300116 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300116 :=
  ⟨290, 60, 2, 0, by norm_num⟩
private theorem exists_300117 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300117 :=
  ⟨290, 60, 2, 1, by norm_num⟩
private theorem exists_300118 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300118 :=
  ⟨87, 61, 16, 2, by norm_num⟩
private theorem exists_300119 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300119 :=
  ⟨519, 13, 13, 0, by norm_num⟩
private theorem exists_300120 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300120 :=
  ⟨419, 47, 12, 0, by norm_num⟩
private theorem exists_300121 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300121 :=
  ⟨112, 66, 3, 0, by norm_num⟩
private theorem exists_300122 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300122 :=
  ⟨69, 65, 12, 0, by norm_num⟩
private theorem exists_300123 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300123 :=
  ⟨69, 65, 12, 1, by norm_num⟩
private theorem exists_300124 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300124 :=
  ⟨6, 58, 18, 0, by norm_num⟩
private theorem exists_300125 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300125 :=
  ⟨6, 58, 18, 1, by norm_num⟩
private theorem exists_300126 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300126 :=
  ⟨532, 19, 10, 3, by norm_num⟩
private theorem exists_300127 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300127 :=
  ⟨521, 5, 13, 0, by norm_num⟩
private theorem exists_300128 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300128 :=
  ⟨348, 52, 14, 0, by norm_num⟩
private theorem exists_300129 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300129 :=
  ⟨412, 4, 19, 0, by norm_num⟩
private theorem exists_300130 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300130 :=
  ⟨339, 57, 2, 0, by norm_num⟩
private theorem exists_300131 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300131 :=
  ⟨250, 15, 22, 0, by norm_num⟩
private theorem exists_300132 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300132 :=
  ⟨250, 15, 22, 1, by norm_num⟩
private theorem exists_300133 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300133 :=
  ⟨514, 33, 0, 0, by norm_num⟩
private theorem exists_300134 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300134 :=
  ⟨514, 33, 1, 0, by norm_num⟩
private theorem exists_300135 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300135 :=
  ⟨484, 7, 16, 0, by norm_num⟩
private theorem exists_300136 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300136 :=
  ⟨376, 54, 6, 0, by norm_num⟩
private theorem exists_300137 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300137 :=
  ⟨270, 61, 4, 0, by norm_num⟩
private theorem exists_300138 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300138 :=
  ⟨517, 32, 3, 0, by norm_num⟩
private theorem exists_300139 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300139 :=
  ⟨517, 32, 3, 1, by norm_num⟩
private theorem exists_300140 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300140 :=
  ⟨246, 62, 6, 0, by norm_num⟩
private theorem exists_300141 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300141 :=
  ⟨546, 9, 6, 0, by norm_num⟩
private theorem exists_300142 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300142 :=
  ⟨546, 9, 6, 1, by norm_num⟩
private theorem exists_300143 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300143 :=
  ⟨516, 31, 8, 0, by norm_num⟩
private theorem exists_300144 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300144 :=
  ⟨458, 19, 17, 0, by norm_num⟩
private theorem exists_300145 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300145 :=
  ⟨352, 56, 5, 0, by norm_num⟩
private theorem exists_300146 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300146 :=
  ⟨289, 60, 5, 0, by norm_num⟩
private theorem exists_300147 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300147 :=
  ⟨190, 31, 22, 0, by norm_num⟩
private theorem exists_300148 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300148 :=
  ⟨464, 11, 17, 0, by norm_num⟩
private theorem exists_300149 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300149 :=
  ⟨514, 33, 2, 0, by norm_num⟩
private theorem exists_300150 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300150 :=
  ⟨505, 29, 12, 0, by norm_num⟩
private theorem exists_block_300001_300020 (n : ℕ) (hlo : 300001 ≤ n) (hhi : n ≤ 300020) :
    ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = n := by
  interval_cases n
  · exact exists_300001
  · exact exists_300002
  · exact exists_300003
  · exact exists_300004
  · exact exists_300005
  · exact exists_300006
  · exact exists_300007
  · exact exists_300008
  · exact exists_300009
  · exact exists_300010
  · exact exists_300011
  · exact exists_300012
  · exact exists_300013
  · exact exists_300014
  · exact exists_300015
  · exact exists_300016
  · exact exists_300017
  · exact exists_300018
  · exact exists_300019
  · exact exists_300020
private theorem exists_block_300021_300040 (n : ℕ) (hlo : 300021 ≤ n) (hhi : n ≤ 300040) :
    ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = n := by
  interval_cases n
  · exact exists_300021
  · exact exists_300022
  · exact exists_300023
  · exact exists_300024
  · exact exists_300025
  · exact exists_300026
  · exact exists_300027
  · exact exists_300028
  · exact exists_300029
  · exact exists_300030
  · exact exists_300031
  · exact exists_300032
  · exact exists_300033
  · exact exists_300034
  · exact exists_300035
  · exact exists_300036
  · exact exists_300037
  · exact exists_300038
  · exact exists_300039
  · exact exists_300040
private theorem exists_block_300041_300060 (n : ℕ) (hlo : 300041 ≤ n) (hhi : n ≤ 300060) :
    ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = n := by
  interval_cases n
  · exact exists_300041
  · exact exists_300042
  · exact exists_300043
  · exact exists_300044
  · exact exists_300045
  · exact exists_300046
  · exact exists_300047
  · exact exists_300048
  · exact exists_300049
  · exact exists_300050
  · exact exists_300051
  · exact exists_300052
  · exact exists_300053
  · exact exists_300054
  · exact exists_300055
  · exact exists_300056
  · exact exists_300057
  · exact exists_300058
  · exact exists_300059
  · exact exists_300060
private theorem exists_block_300061_300080 (n : ℕ) (hlo : 300061 ≤ n) (hhi : n ≤ 300080) :
    ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = n := by
  interval_cases n
  · exact exists_300061
  · exact exists_300062
  · exact exists_300063
  · exact exists_300064
  · exact exists_300065
  · exact exists_300066
  · exact exists_300067
  · exact exists_300068
  · exact exists_300069
  · exact exists_300070
  · exact exists_300071
  · exact exists_300072
  · exact exists_300073
  · exact exists_300074
  · exact exists_300075
  · exact exists_300076
  · exact exists_300077
  · exact exists_300078
  · exact exists_300079
  · exact exists_300080
private theorem exists_block_300081_300100 (n : ℕ) (hlo : 300081 ≤ n) (hhi : n ≤ 300100) :
    ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = n := by
  interval_cases n
  · exact exists_300081
  · exact exists_300082
  · exact exists_300083
  · exact exists_300084
  · exact exists_300085
  · exact exists_300086
  · exact exists_300087
  · exact exists_300088
  · exact exists_300089
  · exact exists_300090
  · exact exists_300091
  · exact exists_300092
  · exact exists_300093
  · exact exists_300094
  · exact exists_300095
  · exact exists_300096
  · exact exists_300097
  · exact exists_300098
  · exact exists_300099
  · exact exists_300100
private theorem exists_block_300101_300120 (n : ℕ) (hlo : 300101 ≤ n) (hhi : n ≤ 300120) :
    ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = n := by
  interval_cases n
  · exact exists_300101
  · exact exists_300102
  · exact exists_300103
  · exact exists_300104
  · exact exists_300105
  · exact exists_300106
  · exact exists_300107
  · exact exists_300108
  · exact exists_300109
  · exact exists_300110
  · exact exists_300111
  · exact exists_300112
  · exact exists_300113
  · exact exists_300114
  · exact exists_300115
  · exact exists_300116
  · exact exists_300117
  · exact exists_300118
  · exact exists_300119
  · exact exists_300120
private theorem exists_block_300121_300140 (n : ℕ) (hlo : 300121 ≤ n) (hhi : n ≤ 300140) :
    ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = n := by
  interval_cases n
  · exact exists_300121
  · exact exists_300122
  · exact exists_300123
  · exact exists_300124
  · exact exists_300125
  · exact exists_300126
  · exact exists_300127
  · exact exists_300128
  · exact exists_300129
  · exact exists_300130
  · exact exists_300131
  · exact exists_300132
  · exact exists_300133
  · exact exists_300134
  · exact exists_300135
  · exact exists_300136
  · exact exists_300137
  · exact exists_300138
  · exact exists_300139
  · exact exists_300140
private theorem exists_block_300141_300150 (n : ℕ) (hlo : 300141 ≤ n) (hhi : n ≤ 300150) :
    ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = n := by
  interval_cases n
  · exact exists_300141
  · exact exists_300142
  · exact exists_300143
  · exact exists_300144
  · exact exists_300145
  · exact exists_300146
  · exact exists_300147
  · exact exists_300148
  · exact exists_300149
  · exact exists_300150

private theorem exists_of_range (n : ℕ) (hn : 300000 < n) (hN : n ≤ 300150) :
    ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = n := by
  rcases Nat.lt_or_ge n 300021 with h300021 | h300021
  · exact exists_block_300001_300020 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h300021)
  rcases Nat.lt_or_ge n 300041 with h300041 | h300041
  · exact exists_block_300021_300040 n h300021 (Nat.lt_succ_iff.mp h300041)
  rcases Nat.lt_or_ge n 300061 with h300061 | h300061
  · exact exists_block_300041_300060 n h300041 (Nat.lt_succ_iff.mp h300061)
  rcases Nat.lt_or_ge n 300081 with h300081 | h300081
  · exact exists_block_300061_300080 n h300061 (Nat.lt_succ_iff.mp h300081)
  rcases Nat.lt_or_ge n 300101 with h300101 | h300101
  · exact exists_block_300081_300100 n h300081 (Nat.lt_succ_iff.mp h300101)
  rcases Nat.lt_or_ge n 300121 with h300121 | h300121
  · exact exists_block_300101_300120 n h300101 (Nat.lt_succ_iff.mp h300121)
  rcases Nat.lt_or_ge n 300141 with h300141 | h300141
  · exact exists_block_300121_300140 n h300121 (Nat.lt_succ_iff.mp h300141)
  exact exists_block_300141_300150 n h300141 hN

def H1 : Prop :=
  ∀ n : ℕ, 300000 < n → n ≤ 300150 → ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = n

def H2 : Prop :=
  ∀ n : ℕ, 300150 < n → ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = n

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a111151_R1.H2 := by
  intro h1 h2 n hl
  rcases Nat.lt_or_ge 300150 n with h | h
  · exact h2 n h
  · exact h1 n hl h

end OMA.R_oeis_a111151_R1_H2_R1
