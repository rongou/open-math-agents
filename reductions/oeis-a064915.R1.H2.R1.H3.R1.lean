import OMAReductions.R_oeis_a064915_R1_H2_R1
import Mathlib

/-
  Every m with 42 < m ≤ 192 and ¬ 7 ∣ m has a prime q with 30m - 49q prime.
  The leftover is every such m > 192.
-/

namespace OMA.R_oeis_a064915_R1_H2_R1_H3_R1

private theorem exists_43 (hd : (¬ 7 ∣ 43)) : ∃ q : ℕ, q.Prime ∧ (30 * 43 - q * 49).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_44 (hd : (¬ 7 ∣ 44)) : ∃ q : ℕ, q.Prime ∧ (30 * 44 - q * 49).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_45 (hd : (¬ 7 ∣ 45)) : ∃ q : ℕ, q.Prime ∧ (30 * 45 - q * 49).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_46 (hd : (¬ 7 ∣ 46)) : ∃ q : ℕ, q.Prime ∧ (30 * 46 - q * 49).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_47 (hd : (¬ 7 ∣ 47)) : ∃ q : ℕ, q.Prime ∧ (30 * 47 - q * 49).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_48 (hd : (¬ 7 ∣ 48)) : ∃ q : ℕ, q.Prime ∧ (30 * 48 - q * 49).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_49 (hd : (¬ 7 ∣ 49)) : ∃ q : ℕ, q.Prime ∧ (30 * 49 - q * 49).Prime :=
  absurd hd (by norm_num)
private theorem exists_50 (hd : (¬ 7 ∣ 50)) : ∃ q : ℕ, q.Prime ∧ (30 * 50 - q * 49).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_51 (hd : (¬ 7 ∣ 51)) : ∃ q : ℕ, q.Prime ∧ (30 * 51 - q * 49).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_52 (hd : (¬ 7 ∣ 52)) : ∃ q : ℕ, q.Prime ∧ (30 * 52 - q * 49).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_53 (hd : (¬ 7 ∣ 53)) : ∃ q : ℕ, q.Prime ∧ (30 * 53 - q * 49).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_54 (hd : (¬ 7 ∣ 54)) : ∃ q : ℕ, q.Prime ∧ (30 * 54 - q * 49).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_55 (hd : (¬ 7 ∣ 55)) : ∃ q : ℕ, q.Prime ∧ (30 * 55 - q * 49).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_56 (hd : (¬ 7 ∣ 56)) : ∃ q : ℕ, q.Prime ∧ (30 * 56 - q * 49).Prime :=
  absurd hd (by norm_num)
private theorem exists_57 (hd : (¬ 7 ∣ 57)) : ∃ q : ℕ, q.Prime ∧ (30 * 57 - q * 49).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_58 (hd : (¬ 7 ∣ 58)) : ∃ q : ℕ, q.Prime ∧ (30 * 58 - q * 49).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_59 (hd : (¬ 7 ∣ 59)) : ∃ q : ℕ, q.Prime ∧ (30 * 59 - q * 49).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_60 (hd : (¬ 7 ∣ 60)) : ∃ q : ℕ, q.Prime ∧ (30 * 60 - q * 49).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_61 (hd : (¬ 7 ∣ 61)) : ∃ q : ℕ, q.Prime ∧ (30 * 61 - q * 49).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_62 (hd : (¬ 7 ∣ 62)) : ∃ q : ℕ, q.Prime ∧ (30 * 62 - q * 49).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_63 (hd : (¬ 7 ∣ 63)) : ∃ q : ℕ, q.Prime ∧ (30 * 63 - q * 49).Prime :=
  absurd hd (by norm_num)
private theorem exists_64 (hd : (¬ 7 ∣ 64)) : ∃ q : ℕ, q.Prime ∧ (30 * 64 - q * 49).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_65 (hd : (¬ 7 ∣ 65)) : ∃ q : ℕ, q.Prime ∧ (30 * 65 - q * 49).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_66 (hd : (¬ 7 ∣ 66)) : ∃ q : ℕ, q.Prime ∧ (30 * 66 - q * 49).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_67 (hd : (¬ 7 ∣ 67)) : ∃ q : ℕ, q.Prime ∧ (30 * 67 - q * 49).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_68 (hd : (¬ 7 ∣ 68)) : ∃ q : ℕ, q.Prime ∧ (30 * 68 - q * 49).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_69 (hd : (¬ 7 ∣ 69)) : ∃ q : ℕ, q.Prime ∧ (30 * 69 - q * 49).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_70 (hd : (¬ 7 ∣ 70)) : ∃ q : ℕ, q.Prime ∧ (30 * 70 - q * 49).Prime :=
  absurd hd (by norm_num)
private theorem exists_71 (hd : (¬ 7 ∣ 71)) : ∃ q : ℕ, q.Prime ∧ (30 * 71 - q * 49).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_72 (hd : (¬ 7 ∣ 72)) : ∃ q : ℕ, q.Prime ∧ (30 * 72 - q * 49).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_73 (hd : (¬ 7 ∣ 73)) : ∃ q : ℕ, q.Prime ∧ (30 * 73 - q * 49).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_74 (hd : (¬ 7 ∣ 74)) : ∃ q : ℕ, q.Prime ∧ (30 * 74 - q * 49).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_75 (hd : (¬ 7 ∣ 75)) : ∃ q : ℕ, q.Prime ∧ (30 * 75 - q * 49).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_76 (hd : (¬ 7 ∣ 76)) : ∃ q : ℕ, q.Prime ∧ (30 * 76 - q * 49).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_77 (hd : (¬ 7 ∣ 77)) : ∃ q : ℕ, q.Prime ∧ (30 * 77 - q * 49).Prime :=
  absurd hd (by norm_num)
private theorem exists_78 (hd : (¬ 7 ∣ 78)) : ∃ q : ℕ, q.Prime ∧ (30 * 78 - q * 49).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_79 (hd : (¬ 7 ∣ 79)) : ∃ q : ℕ, q.Prime ∧ (30 * 79 - q * 49).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_80 (hd : (¬ 7 ∣ 80)) : ∃ q : ℕ, q.Prime ∧ (30 * 80 - q * 49).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_81 (hd : (¬ 7 ∣ 81)) : ∃ q : ℕ, q.Prime ∧ (30 * 81 - q * 49).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_82 (hd : (¬ 7 ∣ 82)) : ∃ q : ℕ, q.Prime ∧ (30 * 82 - q * 49).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_83 (hd : (¬ 7 ∣ 83)) : ∃ q : ℕ, q.Prime ∧ (30 * 83 - q * 49).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_84 (hd : (¬ 7 ∣ 84)) : ∃ q : ℕ, q.Prime ∧ (30 * 84 - q * 49).Prime :=
  absurd hd (by norm_num)
private theorem exists_85 (hd : (¬ 7 ∣ 85)) : ∃ q : ℕ, q.Prime ∧ (30 * 85 - q * 49).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_86 (hd : (¬ 7 ∣ 86)) : ∃ q : ℕ, q.Prime ∧ (30 * 86 - q * 49).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_87 (hd : (¬ 7 ∣ 87)) : ∃ q : ℕ, q.Prime ∧ (30 * 87 - q * 49).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_88 (hd : (¬ 7 ∣ 88)) : ∃ q : ℕ, q.Prime ∧ (30 * 88 - q * 49).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_89 (hd : (¬ 7 ∣ 89)) : ∃ q : ℕ, q.Prime ∧ (30 * 89 - q * 49).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_90 (hd : (¬ 7 ∣ 90)) : ∃ q : ℕ, q.Prime ∧ (30 * 90 - q * 49).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_91 (hd : (¬ 7 ∣ 91)) : ∃ q : ℕ, q.Prime ∧ (30 * 91 - q * 49).Prime :=
  absurd hd (by norm_num)
private theorem exists_92 (hd : (¬ 7 ∣ 92)) : ∃ q : ℕ, q.Prime ∧ (30 * 92 - q * 49).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_93 (hd : (¬ 7 ∣ 93)) : ∃ q : ℕ, q.Prime ∧ (30 * 93 - q * 49).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_94 (hd : (¬ 7 ∣ 94)) : ∃ q : ℕ, q.Prime ∧ (30 * 94 - q * 49).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_95 (hd : (¬ 7 ∣ 95)) : ∃ q : ℕ, q.Prime ∧ (30 * 95 - q * 49).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_96 (hd : (¬ 7 ∣ 96)) : ∃ q : ℕ, q.Prime ∧ (30 * 96 - q * 49).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_97 (hd : (¬ 7 ∣ 97)) : ∃ q : ℕ, q.Prime ∧ (30 * 97 - q * 49).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_98 (hd : (¬ 7 ∣ 98)) : ∃ q : ℕ, q.Prime ∧ (30 * 98 - q * 49).Prime :=
  absurd hd (by norm_num)
private theorem exists_99 (hd : (¬ 7 ∣ 99)) : ∃ q : ℕ, q.Prime ∧ (30 * 99 - q * 49).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_100 (hd : (¬ 7 ∣ 100)) : ∃ q : ℕ, q.Prime ∧ (30 * 100 - q * 49).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_101 (hd : (¬ 7 ∣ 101)) : ∃ q : ℕ, q.Prime ∧ (30 * 101 - q * 49).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_102 (hd : (¬ 7 ∣ 102)) : ∃ q : ℕ, q.Prime ∧ (30 * 102 - q * 49).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_103 (hd : (¬ 7 ∣ 103)) : ∃ q : ℕ, q.Prime ∧ (30 * 103 - q * 49).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_104 (hd : (¬ 7 ∣ 104)) : ∃ q : ℕ, q.Prime ∧ (30 * 104 - q * 49).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_105 (hd : (¬ 7 ∣ 105)) : ∃ q : ℕ, q.Prime ∧ (30 * 105 - q * 49).Prime :=
  absurd hd (by norm_num)
private theorem exists_106 (hd : (¬ 7 ∣ 106)) : ∃ q : ℕ, q.Prime ∧ (30 * 106 - q * 49).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_107 (hd : (¬ 7 ∣ 107)) : ∃ q : ℕ, q.Prime ∧ (30 * 107 - q * 49).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_108 (hd : (¬ 7 ∣ 108)) : ∃ q : ℕ, q.Prime ∧ (30 * 108 - q * 49).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_109 (hd : (¬ 7 ∣ 109)) : ∃ q : ℕ, q.Prime ∧ (30 * 109 - q * 49).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_110 (hd : (¬ 7 ∣ 110)) : ∃ q : ℕ, q.Prime ∧ (30 * 110 - q * 49).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_111 (hd : (¬ 7 ∣ 111)) : ∃ q : ℕ, q.Prime ∧ (30 * 111 - q * 49).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_112 (hd : (¬ 7 ∣ 112)) : ∃ q : ℕ, q.Prime ∧ (30 * 112 - q * 49).Prime :=
  absurd hd (by norm_num)
private theorem exists_113 (hd : (¬ 7 ∣ 113)) : ∃ q : ℕ, q.Prime ∧ (30 * 113 - q * 49).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_114 (hd : (¬ 7 ∣ 114)) : ∃ q : ℕ, q.Prime ∧ (30 * 114 - q * 49).Prime :=
  ⟨23, by norm_num, by norm_num⟩
private theorem exists_115 (hd : (¬ 7 ∣ 115)) : ∃ q : ℕ, q.Prime ∧ (30 * 115 - q * 49).Prime :=
  ⟨17, by norm_num, by norm_num⟩
private theorem exists_116 (hd : (¬ 7 ∣ 116)) : ∃ q : ℕ, q.Prime ∧ (30 * 116 - q * 49).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_117 (hd : (¬ 7 ∣ 117)) : ∃ q : ℕ, q.Prime ∧ (30 * 117 - q * 49).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_118 (hd : (¬ 7 ∣ 118)) : ∃ q : ℕ, q.Prime ∧ (30 * 118 - q * 49).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_119 (hd : (¬ 7 ∣ 119)) : ∃ q : ℕ, q.Prime ∧ (30 * 119 - q * 49).Prime :=
  absurd hd (by norm_num)
private theorem exists_120 (hd : (¬ 7 ∣ 120)) : ∃ q : ℕ, q.Prime ∧ (30 * 120 - q * 49).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_121 (hd : (¬ 7 ∣ 121)) : ∃ q : ℕ, q.Prime ∧ (30 * 121 - q * 49).Prime :=
  ⟨17, by norm_num, by norm_num⟩
private theorem exists_122 (hd : (¬ 7 ∣ 122)) : ∃ q : ℕ, q.Prime ∧ (30 * 122 - q * 49).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_123 (hd : (¬ 7 ∣ 123)) : ∃ q : ℕ, q.Prime ∧ (30 * 123 - q * 49).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_124 (hd : (¬ 7 ∣ 124)) : ∃ q : ℕ, q.Prime ∧ (30 * 124 - q * 49).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_125 (hd : (¬ 7 ∣ 125)) : ∃ q : ℕ, q.Prime ∧ (30 * 125 - q * 49).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_126 (hd : (¬ 7 ∣ 126)) : ∃ q : ℕ, q.Prime ∧ (30 * 126 - q * 49).Prime :=
  absurd hd (by norm_num)
private theorem exists_127 (hd : (¬ 7 ∣ 127)) : ∃ q : ℕ, q.Prime ∧ (30 * 127 - q * 49).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_128 (hd : (¬ 7 ∣ 128)) : ∃ q : ℕ, q.Prime ∧ (30 * 128 - q * 49).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_129 (hd : (¬ 7 ∣ 129)) : ∃ q : ℕ, q.Prime ∧ (30 * 129 - q * 49).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_130 (hd : (¬ 7 ∣ 130)) : ∃ q : ℕ, q.Prime ∧ (30 * 130 - q * 49).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_131 (hd : (¬ 7 ∣ 131)) : ∃ q : ℕ, q.Prime ∧ (30 * 131 - q * 49).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_132 (hd : (¬ 7 ∣ 132)) : ∃ q : ℕ, q.Prime ∧ (30 * 132 - q * 49).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_133 (hd : (¬ 7 ∣ 133)) : ∃ q : ℕ, q.Prime ∧ (30 * 133 - q * 49).Prime :=
  absurd hd (by norm_num)
private theorem exists_134 (hd : (¬ 7 ∣ 134)) : ∃ q : ℕ, q.Prime ∧ (30 * 134 - q * 49).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_135 (hd : (¬ 7 ∣ 135)) : ∃ q : ℕ, q.Prime ∧ (30 * 135 - q * 49).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_136 (hd : (¬ 7 ∣ 136)) : ∃ q : ℕ, q.Prime ∧ (30 * 136 - q * 49).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_137 (hd : (¬ 7 ∣ 137)) : ∃ q : ℕ, q.Prime ∧ (30 * 137 - q * 49).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_138 (hd : (¬ 7 ∣ 138)) : ∃ q : ℕ, q.Prime ∧ (30 * 138 - q * 49).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_139 (hd : (¬ 7 ∣ 139)) : ∃ q : ℕ, q.Prime ∧ (30 * 139 - q * 49).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_140 (hd : (¬ 7 ∣ 140)) : ∃ q : ℕ, q.Prime ∧ (30 * 140 - q * 49).Prime :=
  absurd hd (by norm_num)
private theorem exists_141 (hd : (¬ 7 ∣ 141)) : ∃ q : ℕ, q.Prime ∧ (30 * 141 - q * 49).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_142 (hd : (¬ 7 ∣ 142)) : ∃ q : ℕ, q.Prime ∧ (30 * 142 - q * 49).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_143 (hd : (¬ 7 ∣ 143)) : ∃ q : ℕ, q.Prime ∧ (30 * 143 - q * 49).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_144 (hd : (¬ 7 ∣ 144)) : ∃ q : ℕ, q.Prime ∧ (30 * 144 - q * 49).Prime :=
  ⟨19, by norm_num, by norm_num⟩
private theorem exists_145 (hd : (¬ 7 ∣ 145)) : ∃ q : ℕ, q.Prime ∧ (30 * 145 - q * 49).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_146 (hd : (¬ 7 ∣ 146)) : ∃ q : ℕ, q.Prime ∧ (30 * 146 - q * 49).Prime :=
  ⟨17, by norm_num, by norm_num⟩
private theorem exists_147 (hd : (¬ 7 ∣ 147)) : ∃ q : ℕ, q.Prime ∧ (30 * 147 - q * 49).Prime :=
  absurd hd (by norm_num)
private theorem exists_148 (hd : (¬ 7 ∣ 148)) : ∃ q : ℕ, q.Prime ∧ (30 * 148 - q * 49).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_149 (hd : (¬ 7 ∣ 149)) : ∃ q : ℕ, q.Prime ∧ (30 * 149 - q * 49).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_150 (hd : (¬ 7 ∣ 150)) : ∃ q : ℕ, q.Prime ∧ (30 * 150 - q * 49).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_151 (hd : (¬ 7 ∣ 151)) : ∃ q : ℕ, q.Prime ∧ (30 * 151 - q * 49).Prime :=
  ⟨17, by norm_num, by norm_num⟩
private theorem exists_152 (hd : (¬ 7 ∣ 152)) : ∃ q : ℕ, q.Prime ∧ (30 * 152 - q * 49).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_153 (hd : (¬ 7 ∣ 153)) : ∃ q : ℕ, q.Prime ∧ (30 * 153 - q * 49).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_154 (hd : (¬ 7 ∣ 154)) : ∃ q : ℕ, q.Prime ∧ (30 * 154 - q * 49).Prime :=
  absurd hd (by norm_num)
private theorem exists_155 (hd : (¬ 7 ∣ 155)) : ∃ q : ℕ, q.Prime ∧ (30 * 155 - q * 49).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_156 (hd : (¬ 7 ∣ 156)) : ∃ q : ℕ, q.Prime ∧ (30 * 156 - q * 49).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_157 (hd : (¬ 7 ∣ 157)) : ∃ q : ℕ, q.Prime ∧ (30 * 157 - q * 49).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_158 (hd : (¬ 7 ∣ 158)) : ∃ q : ℕ, q.Prime ∧ (30 * 158 - q * 49).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_159 (hd : (¬ 7 ∣ 159)) : ∃ q : ℕ, q.Prime ∧ (30 * 159 - q * 49).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_160 (hd : (¬ 7 ∣ 160)) : ∃ q : ℕ, q.Prime ∧ (30 * 160 - q * 49).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_161 (hd : (¬ 7 ∣ 161)) : ∃ q : ℕ, q.Prime ∧ (30 * 161 - q * 49).Prime :=
  absurd hd (by norm_num)
private theorem exists_162 (hd : (¬ 7 ∣ 162)) : ∃ q : ℕ, q.Prime ∧ (30 * 162 - q * 49).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_163 (hd : (¬ 7 ∣ 163)) : ∃ q : ℕ, q.Prime ∧ (30 * 163 - q * 49).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_164 (hd : (¬ 7 ∣ 164)) : ∃ q : ℕ, q.Prime ∧ (30 * 164 - q * 49).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_165 (hd : (¬ 7 ∣ 165)) : ∃ q : ℕ, q.Prime ∧ (30 * 165 - q * 49).Prime :=
  ⟨19, by norm_num, by norm_num⟩
private theorem exists_166 (hd : (¬ 7 ∣ 166)) : ∃ q : ℕ, q.Prime ∧ (30 * 166 - q * 49).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_167 (hd : (¬ 7 ∣ 167)) : ∃ q : ℕ, q.Prime ∧ (30 * 167 - q * 49).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_168 (hd : (¬ 7 ∣ 168)) : ∃ q : ℕ, q.Prime ∧ (30 * 168 - q * 49).Prime :=
  absurd hd (by norm_num)
private theorem exists_169 (hd : (¬ 7 ∣ 169)) : ∃ q : ℕ, q.Prime ∧ (30 * 169 - q * 49).Prime :=
  ⟨19, by norm_num, by norm_num⟩
private theorem exists_170 (hd : (¬ 7 ∣ 170)) : ∃ q : ℕ, q.Prime ∧ (30 * 170 - q * 49).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_171 (hd : (¬ 7 ∣ 171)) : ∃ q : ℕ, q.Prime ∧ (30 * 171 - q * 49).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_172 (hd : (¬ 7 ∣ 172)) : ∃ q : ℕ, q.Prime ∧ (30 * 172 - q * 49).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_173 (hd : (¬ 7 ∣ 173)) : ∃ q : ℕ, q.Prime ∧ (30 * 173 - q * 49).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_174 (hd : (¬ 7 ∣ 174)) : ∃ q : ℕ, q.Prime ∧ (30 * 174 - q * 49).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_175 (hd : (¬ 7 ∣ 175)) : ∃ q : ℕ, q.Prime ∧ (30 * 175 - q * 49).Prime :=
  absurd hd (by norm_num)
private theorem exists_176 (hd : (¬ 7 ∣ 176)) : ∃ q : ℕ, q.Prime ∧ (30 * 176 - q * 49).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_177 (hd : (¬ 7 ∣ 177)) : ∃ q : ℕ, q.Prime ∧ (30 * 177 - q * 49).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_178 (hd : (¬ 7 ∣ 178)) : ∃ q : ℕ, q.Prime ∧ (30 * 178 - q * 49).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_179 (hd : (¬ 7 ∣ 179)) : ∃ q : ℕ, q.Prime ∧ (30 * 179 - q * 49).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_180 (hd : (¬ 7 ∣ 180)) : ∃ q : ℕ, q.Prime ∧ (30 * 180 - q * 49).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_181 (hd : (¬ 7 ∣ 181)) : ∃ q : ℕ, q.Prime ∧ (30 * 181 - q * 49).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_182 (hd : (¬ 7 ∣ 182)) : ∃ q : ℕ, q.Prime ∧ (30 * 182 - q * 49).Prime :=
  absurd hd (by norm_num)
private theorem exists_183 (hd : (¬ 7 ∣ 183)) : ∃ q : ℕ, q.Prime ∧ (30 * 183 - q * 49).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_184 (hd : (¬ 7 ∣ 184)) : ∃ q : ℕ, q.Prime ∧ (30 * 184 - q * 49).Prime :=
  ⟨29, by norm_num, by norm_num⟩
private theorem exists_185 (hd : (¬ 7 ∣ 185)) : ∃ q : ℕ, q.Prime ∧ (30 * 185 - q * 49).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_186 (hd : (¬ 7 ∣ 186)) : ∃ q : ℕ, q.Prime ∧ (30 * 186 - q * 49).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_187 (hd : (¬ 7 ∣ 187)) : ∃ q : ℕ, q.Prime ∧ (30 * 187 - q * 49).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_188 (hd : (¬ 7 ∣ 188)) : ∃ q : ℕ, q.Prime ∧ (30 * 188 - q * 49).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_189 (hd : (¬ 7 ∣ 189)) : ∃ q : ℕ, q.Prime ∧ (30 * 189 - q * 49).Prime :=
  absurd hd (by norm_num)
private theorem exists_190 (hd : (¬ 7 ∣ 190)) : ∃ q : ℕ, q.Prime ∧ (30 * 190 - q * 49).Prime :=
  ⟨41, by norm_num, by norm_num⟩
private theorem exists_191 (hd : (¬ 7 ∣ 191)) : ∃ q : ℕ, q.Prime ∧ (30 * 191 - q * 49).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_192 (hd : (¬ 7 ∣ 192)) : ∃ q : ℕ, q.Prime ∧ (30 * 192 - q * 49).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_block_43_62 (m : ℕ) (hlo : 43 ≤ m) (hhi : m ≤ 62) (hd : (¬ 7 ∣ m)) :
    ∃ q : ℕ, q.Prime ∧ (30 * m - q * 49).Prime := by
  interval_cases m
  · exact exists_43 hd
  · exact exists_44 hd
  · exact exists_45 hd
  · exact exists_46 hd
  · exact exists_47 hd
  · exact exists_48 hd
  · exact exists_49 hd
  · exact exists_50 hd
  · exact exists_51 hd
  · exact exists_52 hd
  · exact exists_53 hd
  · exact exists_54 hd
  · exact exists_55 hd
  · exact exists_56 hd
  · exact exists_57 hd
  · exact exists_58 hd
  · exact exists_59 hd
  · exact exists_60 hd
  · exact exists_61 hd
  · exact exists_62 hd
private theorem exists_block_63_82 (m : ℕ) (hlo : 63 ≤ m) (hhi : m ≤ 82) (hd : (¬ 7 ∣ m)) :
    ∃ q : ℕ, q.Prime ∧ (30 * m - q * 49).Prime := by
  interval_cases m
  · exact exists_63 hd
  · exact exists_64 hd
  · exact exists_65 hd
  · exact exists_66 hd
  · exact exists_67 hd
  · exact exists_68 hd
  · exact exists_69 hd
  · exact exists_70 hd
  · exact exists_71 hd
  · exact exists_72 hd
  · exact exists_73 hd
  · exact exists_74 hd
  · exact exists_75 hd
  · exact exists_76 hd
  · exact exists_77 hd
  · exact exists_78 hd
  · exact exists_79 hd
  · exact exists_80 hd
  · exact exists_81 hd
  · exact exists_82 hd
private theorem exists_block_83_102 (m : ℕ) (hlo : 83 ≤ m) (hhi : m ≤ 102) (hd : (¬ 7 ∣ m)) :
    ∃ q : ℕ, q.Prime ∧ (30 * m - q * 49).Prime := by
  interval_cases m
  · exact exists_83 hd
  · exact exists_84 hd
  · exact exists_85 hd
  · exact exists_86 hd
  · exact exists_87 hd
  · exact exists_88 hd
  · exact exists_89 hd
  · exact exists_90 hd
  · exact exists_91 hd
  · exact exists_92 hd
  · exact exists_93 hd
  · exact exists_94 hd
  · exact exists_95 hd
  · exact exists_96 hd
  · exact exists_97 hd
  · exact exists_98 hd
  · exact exists_99 hd
  · exact exists_100 hd
  · exact exists_101 hd
  · exact exists_102 hd
private theorem exists_block_103_122 (m : ℕ) (hlo : 103 ≤ m) (hhi : m ≤ 122) (hd : (¬ 7 ∣ m)) :
    ∃ q : ℕ, q.Prime ∧ (30 * m - q * 49).Prime := by
  interval_cases m
  · exact exists_103 hd
  · exact exists_104 hd
  · exact exists_105 hd
  · exact exists_106 hd
  · exact exists_107 hd
  · exact exists_108 hd
  · exact exists_109 hd
  · exact exists_110 hd
  · exact exists_111 hd
  · exact exists_112 hd
  · exact exists_113 hd
  · exact exists_114 hd
  · exact exists_115 hd
  · exact exists_116 hd
  · exact exists_117 hd
  · exact exists_118 hd
  · exact exists_119 hd
  · exact exists_120 hd
  · exact exists_121 hd
  · exact exists_122 hd
private theorem exists_block_123_142 (m : ℕ) (hlo : 123 ≤ m) (hhi : m ≤ 142) (hd : (¬ 7 ∣ m)) :
    ∃ q : ℕ, q.Prime ∧ (30 * m - q * 49).Prime := by
  interval_cases m
  · exact exists_123 hd
  · exact exists_124 hd
  · exact exists_125 hd
  · exact exists_126 hd
  · exact exists_127 hd
  · exact exists_128 hd
  · exact exists_129 hd
  · exact exists_130 hd
  · exact exists_131 hd
  · exact exists_132 hd
  · exact exists_133 hd
  · exact exists_134 hd
  · exact exists_135 hd
  · exact exists_136 hd
  · exact exists_137 hd
  · exact exists_138 hd
  · exact exists_139 hd
  · exact exists_140 hd
  · exact exists_141 hd
  · exact exists_142 hd
private theorem exists_block_143_162 (m : ℕ) (hlo : 143 ≤ m) (hhi : m ≤ 162) (hd : (¬ 7 ∣ m)) :
    ∃ q : ℕ, q.Prime ∧ (30 * m - q * 49).Prime := by
  interval_cases m
  · exact exists_143 hd
  · exact exists_144 hd
  · exact exists_145 hd
  · exact exists_146 hd
  · exact exists_147 hd
  · exact exists_148 hd
  · exact exists_149 hd
  · exact exists_150 hd
  · exact exists_151 hd
  · exact exists_152 hd
  · exact exists_153 hd
  · exact exists_154 hd
  · exact exists_155 hd
  · exact exists_156 hd
  · exact exists_157 hd
  · exact exists_158 hd
  · exact exists_159 hd
  · exact exists_160 hd
  · exact exists_161 hd
  · exact exists_162 hd
private theorem exists_block_163_182 (m : ℕ) (hlo : 163 ≤ m) (hhi : m ≤ 182) (hd : (¬ 7 ∣ m)) :
    ∃ q : ℕ, q.Prime ∧ (30 * m - q * 49).Prime := by
  interval_cases m
  · exact exists_163 hd
  · exact exists_164 hd
  · exact exists_165 hd
  · exact exists_166 hd
  · exact exists_167 hd
  · exact exists_168 hd
  · exact exists_169 hd
  · exact exists_170 hd
  · exact exists_171 hd
  · exact exists_172 hd
  · exact exists_173 hd
  · exact exists_174 hd
  · exact exists_175 hd
  · exact exists_176 hd
  · exact exists_177 hd
  · exact exists_178 hd
  · exact exists_179 hd
  · exact exists_180 hd
  · exact exists_181 hd
  · exact exists_182 hd
private theorem exists_block_183_192 (m : ℕ) (hlo : 183 ≤ m) (hhi : m ≤ 192) (hd : (¬ 7 ∣ m)) :
    ∃ q : ℕ, q.Prime ∧ (30 * m - q * 49).Prime := by
  interval_cases m
  · exact exists_183 hd
  · exact exists_184 hd
  · exact exists_185 hd
  · exact exists_186 hd
  · exact exists_187 hd
  · exact exists_188 hd
  · exact exists_189 hd
  · exact exists_190 hd
  · exact exists_191 hd
  · exact exists_192 hd

private theorem exists_of_range (m : ℕ) (hn : 42 < m) (hN : m ≤ 192) (hd : (¬ 7 ∣ m)) :
    ∃ q : ℕ, q.Prime ∧ (30 * m - q * 49).Prime := by
  rcases Nat.lt_or_ge m 63 with h63 | h63
  · exact exists_block_43_62 m (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h63) hd
  rcases Nat.lt_or_ge m 83 with h83 | h83
  · exact exists_block_63_82 m h63 (Nat.lt_succ_iff.mp h83) hd
  rcases Nat.lt_or_ge m 103 with h103 | h103
  · exact exists_block_83_102 m h83 (Nat.lt_succ_iff.mp h103) hd
  rcases Nat.lt_or_ge m 123 with h123 | h123
  · exact exists_block_103_122 m h103 (Nat.lt_succ_iff.mp h123) hd
  rcases Nat.lt_or_ge m 143 with h143 | h143
  · exact exists_block_123_142 m h123 (Nat.lt_succ_iff.mp h143) hd
  rcases Nat.lt_or_ge m 163 with h163 | h163
  · exact exists_block_143_162 m h143 (Nat.lt_succ_iff.mp h163) hd
  rcases Nat.lt_or_ge m 183 with h183 | h183
  · exact exists_block_163_182 m h163 (Nat.lt_succ_iff.mp h183) hd
  exact exists_block_183_192 m h183 hN hd

def H1 : Prop :=
  ∀ m : ℕ, 42 < m → m ≤ 192 → (¬ 7 ∣ m) → ∃ q : ℕ, q.Prime ∧ (30 * m - q * 49).Prime

def H2 : Prop :=
  ∀ m : ℕ, 192 < m → (¬ 7 ∣ m) → ∃ q : ℕ, q.Prime ∧ (30 * m - q * 49).Prime

theorem H1_holds : H1 := by
  intro m hn hN hd
  exact exists_of_range m hn hN hd

theorem main : H1 → H2 → OMA.R_oeis_a064915_R1_H2_R1.H3 := by
  intro h1 h2 m hm hd
  rcases Nat.lt_or_ge 192 m with h | h
  · exact h2 m h hd
  · exact h1 m hm h hd

end OMA.R_oeis_a064915_R1_H2_R1_H3_R1
