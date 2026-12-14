import OMAReductions.R_oeis_a219252_R1
import Mathlib

/-
Every odd m with 9 < m <= 400, except 77, is a prime plus four times a prime.
The leftover tail is every odd m > 400.
-/

namespace OMA.R_oeis_a219252_R1_H1_R1

private theorem at_11 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 11 = p + 4 * q := by
  exact ⟨3, 2, by norm_num, by norm_num, by norm_num⟩

private theorem at_13 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 13 = p + 4 * q := by
  exact ⟨5, 2, by norm_num, by norm_num, by norm_num⟩

private theorem at_15 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 15 = p + 4 * q := by
  exact ⟨7, 2, by norm_num, by norm_num, by norm_num⟩

private theorem at_17 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 17 = p + 4 * q := by
  exact ⟨5, 3, by norm_num, by norm_num, by norm_num⟩

private theorem at_19 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 19 = p + 4 * q := by
  exact ⟨11, 2, by norm_num, by norm_num, by norm_num⟩

private theorem at_21 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 21 = p + 4 * q := by
  exact ⟨13, 2, by norm_num, by norm_num, by norm_num⟩

private theorem at_23 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 23 = p + 4 * q := by
  exact ⟨11, 3, by norm_num, by norm_num, by norm_num⟩

private theorem at_25 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 25 = p + 4 * q := by
  exact ⟨17, 2, by norm_num, by norm_num, by norm_num⟩

private theorem at_27 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 27 = p + 4 * q := by
  exact ⟨19, 2, by norm_num, by norm_num, by norm_num⟩

private theorem at_29 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 29 = p + 4 * q := by
  exact ⟨17, 3, by norm_num, by norm_num, by norm_num⟩

private theorem at_31 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 31 = p + 4 * q := by
  exact ⟨23, 2, by norm_num, by norm_num, by norm_num⟩

private theorem at_33 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 33 = p + 4 * q := by
  exact ⟨13, 5, by norm_num, by norm_num, by norm_num⟩

private theorem at_35 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 35 = p + 4 * q := by
  exact ⟨23, 3, by norm_num, by norm_num, by norm_num⟩

private theorem at_37 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 37 = p + 4 * q := by
  exact ⟨29, 2, by norm_num, by norm_num, by norm_num⟩

private theorem at_39 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 39 = p + 4 * q := by
  exact ⟨31, 2, by norm_num, by norm_num, by norm_num⟩

private theorem at_41 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 41 = p + 4 * q := by
  exact ⟨29, 3, by norm_num, by norm_num, by norm_num⟩

private theorem at_43 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 = p + 4 * q := by
  exact ⟨31, 3, by norm_num, by norm_num, by norm_num⟩

private theorem at_45 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 45 = p + 4 * q := by
  exact ⟨37, 2, by norm_num, by norm_num, by norm_num⟩

private theorem at_47 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 47 = p + 4 * q := by
  exact ⟨19, 7, by norm_num, by norm_num, by norm_num⟩

private theorem at_49 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 49 = p + 4 * q := by
  exact ⟨41, 2, by norm_num, by norm_num, by norm_num⟩

private theorem at_51 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 51 = p + 4 * q := by
  exact ⟨43, 2, by norm_num, by norm_num, by norm_num⟩

private theorem at_53 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 53 = p + 4 * q := by
  exact ⟨41, 3, by norm_num, by norm_num, by norm_num⟩

private theorem at_55 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 55 = p + 4 * q := by
  exact ⟨47, 2, by norm_num, by norm_num, by norm_num⟩

private theorem at_57 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 57 = p + 4 * q := by
  exact ⟨37, 5, by norm_num, by norm_num, by norm_num⟩

private theorem at_59 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 59 = p + 4 * q := by
  exact ⟨47, 3, by norm_num, by norm_num, by norm_num⟩

private theorem at_61 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 61 = p + 4 * q := by
  exact ⟨53, 2, by norm_num, by norm_num, by norm_num⟩

private theorem at_63 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 63 = p + 4 * q := by
  exact ⟨43, 5, by norm_num, by norm_num, by norm_num⟩

private theorem at_65 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 65 = p + 4 * q := by
  exact ⟨53, 3, by norm_num, by norm_num, by norm_num⟩

private theorem at_67 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 67 = p + 4 * q := by
  exact ⟨59, 2, by norm_num, by norm_num, by norm_num⟩

private theorem at_69 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 69 = p + 4 * q := by
  exact ⟨61, 2, by norm_num, by norm_num, by norm_num⟩

private theorem at_71 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 71 = p + 4 * q := by
  exact ⟨59, 3, by norm_num, by norm_num, by norm_num⟩

private theorem at_73 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 73 = p + 4 * q := by
  exact ⟨61, 3, by norm_num, by norm_num, by norm_num⟩

private theorem at_75 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 75 = p + 4 * q := by
  exact ⟨67, 2, by norm_num, by norm_num, by norm_num⟩

private theorem at_79 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 79 = p + 4 * q := by
  exact ⟨71, 2, by norm_num, by norm_num, by norm_num⟩

private theorem at_81 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 81 = p + 4 * q := by
  exact ⟨73, 2, by norm_num, by norm_num, by norm_num⟩

private theorem at_83 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 83 = p + 4 * q := by
  exact ⟨71, 3, by norm_num, by norm_num, by norm_num⟩

private theorem at_85 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 85 = p + 4 * q := by
  exact ⟨73, 3, by norm_num, by norm_num, by norm_num⟩

private theorem at_87 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 87 = p + 4 * q := by
  exact ⟨79, 2, by norm_num, by norm_num, by norm_num⟩

private theorem at_89 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 89 = p + 4 * q := by
  exact ⟨61, 7, by norm_num, by norm_num, by norm_num⟩

private theorem at_91 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 91 = p + 4 * q := by
  exact ⟨83, 2, by norm_num, by norm_num, by norm_num⟩

private theorem at_93 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 93 = p + 4 * q := by
  exact ⟨73, 5, by norm_num, by norm_num, by norm_num⟩

private theorem at_95 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 95 = p + 4 * q := by
  exact ⟨83, 3, by norm_num, by norm_num, by norm_num⟩

private theorem at_97 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 97 = p + 4 * q := by
  exact ⟨89, 2, by norm_num, by norm_num, by norm_num⟩

private theorem at_99 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 99 = p + 4 * q := by
  exact ⟨79, 5, by norm_num, by norm_num, by norm_num⟩

private theorem at_101 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 101 = p + 4 * q := by
  exact ⟨89, 3, by norm_num, by norm_num, by norm_num⟩

private theorem at_103 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 103 = p + 4 * q := by
  exact ⟨83, 5, by norm_num, by norm_num, by norm_num⟩

private theorem at_105 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 105 = p + 4 * q := by
  exact ⟨97, 2, by norm_num, by norm_num, by norm_num⟩

private theorem at_107 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 107 = p + 4 * q := by
  exact ⟨79, 7, by norm_num, by norm_num, by norm_num⟩

private theorem at_109 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 109 = p + 4 * q := by
  exact ⟨101, 2, by norm_num, by norm_num, by norm_num⟩

private theorem at_111 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 111 = p + 4 * q := by
  exact ⟨103, 2, by norm_num, by norm_num, by norm_num⟩

private theorem at_113 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 113 = p + 4 * q := by
  exact ⟨101, 3, by norm_num, by norm_num, by norm_num⟩

private theorem at_115 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 115 = p + 4 * q := by
  exact ⟨107, 2, by norm_num, by norm_num, by norm_num⟩

private theorem at_117 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 117 = p + 4 * q := by
  exact ⟨109, 2, by norm_num, by norm_num, by norm_num⟩

private theorem at_119 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 119 = p + 4 * q := by
  exact ⟨107, 3, by norm_num, by norm_num, by norm_num⟩

private theorem at_121 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 121 = p + 4 * q := by
  exact ⟨113, 2, by norm_num, by norm_num, by norm_num⟩

private theorem at_123 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 123 = p + 4 * q := by
  exact ⟨103, 5, by norm_num, by norm_num, by norm_num⟩

private theorem at_125 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 125 = p + 4 * q := by
  exact ⟨113, 3, by norm_num, by norm_num, by norm_num⟩

private theorem at_127 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 127 = p + 4 * q := by
  exact ⟨107, 5, by norm_num, by norm_num, by norm_num⟩

private theorem at_129 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 129 = p + 4 * q := by
  exact ⟨109, 5, by norm_num, by norm_num, by norm_num⟩

private theorem at_131 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 131 = p + 4 * q := by
  exact ⟨103, 7, by norm_num, by norm_num, by norm_num⟩

private theorem at_133 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 133 = p + 4 * q := by
  exact ⟨113, 5, by norm_num, by norm_num, by norm_num⟩

private theorem at_135 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 135 = p + 4 * q := by
  exact ⟨127, 2, by norm_num, by norm_num, by norm_num⟩

private theorem at_137 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 137 = p + 4 * q := by
  exact ⟨109, 7, by norm_num, by norm_num, by norm_num⟩

private theorem at_139 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 139 = p + 4 * q := by
  exact ⟨131, 2, by norm_num, by norm_num, by norm_num⟩

private theorem at_141 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 141 = p + 4 * q := by
  exact ⟨113, 7, by norm_num, by norm_num, by norm_num⟩

private theorem at_143 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 143 = p + 4 * q := by
  exact ⟨131, 3, by norm_num, by norm_num, by norm_num⟩

private theorem at_145 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 145 = p + 4 * q := by
  exact ⟨137, 2, by norm_num, by norm_num, by norm_num⟩

private theorem at_147 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 147 = p + 4 * q := by
  exact ⟨139, 2, by norm_num, by norm_num, by norm_num⟩

private theorem at_149 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 149 = p + 4 * q := by
  exact ⟨137, 3, by norm_num, by norm_num, by norm_num⟩

private theorem at_151 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 151 = p + 4 * q := by
  exact ⟨139, 3, by norm_num, by norm_num, by norm_num⟩

private theorem at_153 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 153 = p + 4 * q := by
  exact ⟨109, 11, by norm_num, by norm_num, by norm_num⟩

private theorem at_155 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 155 = p + 4 * q := by
  exact ⟨127, 7, by norm_num, by norm_num, by norm_num⟩

private theorem at_157 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 157 = p + 4 * q := by
  exact ⟨149, 2, by norm_num, by norm_num, by norm_num⟩

private theorem at_159 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 159 = p + 4 * q := by
  exact ⟨151, 2, by norm_num, by norm_num, by norm_num⟩

private theorem at_161 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 161 = p + 4 * q := by
  exact ⟨149, 3, by norm_num, by norm_num, by norm_num⟩

private theorem at_163 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 163 = p + 4 * q := by
  exact ⟨151, 3, by norm_num, by norm_num, by norm_num⟩

private theorem at_165 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 165 = p + 4 * q := by
  exact ⟨157, 2, by norm_num, by norm_num, by norm_num⟩

private theorem at_167 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 167 = p + 4 * q := by
  exact ⟨139, 7, by norm_num, by norm_num, by norm_num⟩

private theorem at_169 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 169 = p + 4 * q := by
  exact ⟨157, 3, by norm_num, by norm_num, by norm_num⟩

private theorem at_171 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 171 = p + 4 * q := by
  exact ⟨163, 2, by norm_num, by norm_num, by norm_num⟩

private theorem at_173 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 173 = p + 4 * q := by
  exact ⟨97, 19, by norm_num, by norm_num, by norm_num⟩

private theorem at_175 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 175 = p + 4 * q := by
  exact ⟨167, 2, by norm_num, by norm_num, by norm_num⟩

private theorem at_177 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 177 = p + 4 * q := by
  exact ⟨157, 5, by norm_num, by norm_num, by norm_num⟩

private theorem at_179 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 179 = p + 4 * q := by
  exact ⟨167, 3, by norm_num, by norm_num, by norm_num⟩

private theorem at_181 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 181 = p + 4 * q := by
  exact ⟨173, 2, by norm_num, by norm_num, by norm_num⟩

private theorem at_183 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 183 = p + 4 * q := by
  exact ⟨163, 5, by norm_num, by norm_num, by norm_num⟩

private theorem at_185 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 185 = p + 4 * q := by
  exact ⟨173, 3, by norm_num, by norm_num, by norm_num⟩

private theorem at_187 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 187 = p + 4 * q := by
  exact ⟨179, 2, by norm_num, by norm_num, by norm_num⟩

private theorem at_189 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 189 = p + 4 * q := by
  exact ⟨181, 2, by norm_num, by norm_num, by norm_num⟩

private theorem at_191 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 191 = p + 4 * q := by
  exact ⟨179, 3, by norm_num, by norm_num, by norm_num⟩

private theorem at_193 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 193 = p + 4 * q := by
  exact ⟨181, 3, by norm_num, by norm_num, by norm_num⟩

private theorem at_195 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 195 = p + 4 * q := by
  exact ⟨167, 7, by norm_num, by norm_num, by norm_num⟩

private theorem at_197 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 197 = p + 4 * q := by
  exact ⟨73, 31, by norm_num, by norm_num, by norm_num⟩

private theorem at_199 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 199 = p + 4 * q := by
  exact ⟨191, 2, by norm_num, by norm_num, by norm_num⟩

private theorem at_201 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 201 = p + 4 * q := by
  exact ⟨193, 2, by norm_num, by norm_num, by norm_num⟩

private theorem at_203 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 203 = p + 4 * q := by
  exact ⟨191, 3, by norm_num, by norm_num, by norm_num⟩

private theorem at_205 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 205 = p + 4 * q := by
  exact ⟨197, 2, by norm_num, by norm_num, by norm_num⟩

private theorem at_207 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 207 = p + 4 * q := by
  exact ⟨199, 2, by norm_num, by norm_num, by norm_num⟩

private theorem at_209 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 209 = p + 4 * q := by
  exact ⟨197, 3, by norm_num, by norm_num, by norm_num⟩

private theorem at_211 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 211 = p + 4 * q := by
  exact ⟨199, 3, by norm_num, by norm_num, by norm_num⟩

private theorem at_213 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 213 = p + 4 * q := by
  exact ⟨193, 5, by norm_num, by norm_num, by norm_num⟩

private theorem at_215 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 215 = p + 4 * q := by
  exact ⟨163, 13, by norm_num, by norm_num, by norm_num⟩

private theorem at_217 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 217 = p + 4 * q := by
  exact ⟨197, 5, by norm_num, by norm_num, by norm_num⟩

private theorem at_219 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 219 = p + 4 * q := by
  exact ⟨211, 2, by norm_num, by norm_num, by norm_num⟩

private theorem at_221 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 221 = p + 4 * q := by
  exact ⟨193, 7, by norm_num, by norm_num, by norm_num⟩

private theorem at_223 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 223 = p + 4 * q := by
  exact ⟨211, 3, by norm_num, by norm_num, by norm_num⟩

private theorem at_225 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 225 = p + 4 * q := by
  exact ⟨197, 7, by norm_num, by norm_num, by norm_num⟩

private theorem at_227 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 227 = p + 4 * q := by
  exact ⟨199, 7, by norm_num, by norm_num, by norm_num⟩

private theorem at_229 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 229 = p + 4 * q := by
  exact ⟨137, 23, by norm_num, by norm_num, by norm_num⟩

private theorem at_231 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 231 = p + 4 * q := by
  exact ⟨223, 2, by norm_num, by norm_num, by norm_num⟩

private theorem at_233 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 233 = p + 4 * q := by
  exact ⟨181, 13, by norm_num, by norm_num, by norm_num⟩

private theorem at_235 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 235 = p + 4 * q := by
  exact ⟨227, 2, by norm_num, by norm_num, by norm_num⟩

private theorem at_237 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 237 = p + 4 * q := by
  exact ⟨229, 2, by norm_num, by norm_num, by norm_num⟩

private theorem at_239 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 239 = p + 4 * q := by
  exact ⟨227, 3, by norm_num, by norm_num, by norm_num⟩

private theorem at_241 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 241 = p + 4 * q := by
  exact ⟨233, 2, by norm_num, by norm_num, by norm_num⟩

private theorem at_243 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 243 = p + 4 * q := by
  exact ⟨223, 5, by norm_num, by norm_num, by norm_num⟩

private theorem at_245 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 245 = p + 4 * q := by
  exact ⟨233, 3, by norm_num, by norm_num, by norm_num⟩

private theorem at_247 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 247 = p + 4 * q := by
  exact ⟨239, 2, by norm_num, by norm_num, by norm_num⟩

private theorem at_249 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 249 = p + 4 * q := by
  exact ⟨241, 2, by norm_num, by norm_num, by norm_num⟩

private theorem at_251 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 251 = p + 4 * q := by
  exact ⟨239, 3, by norm_num, by norm_num, by norm_num⟩

private theorem at_253 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 253 = p + 4 * q := by
  exact ⟨241, 3, by norm_num, by norm_num, by norm_num⟩

private theorem at_255 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 255 = p + 4 * q := by
  exact ⟨227, 7, by norm_num, by norm_num, by norm_num⟩

private theorem at_257 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 257 = p + 4 * q := by
  exact ⟨229, 7, by norm_num, by norm_num, by norm_num⟩

private theorem at_259 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 259 = p + 4 * q := by
  exact ⟨251, 2, by norm_num, by norm_num, by norm_num⟩

private theorem at_261 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 261 = p + 4 * q := by
  exact ⟨241, 5, by norm_num, by norm_num, by norm_num⟩

private theorem at_263 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 263 = p + 4 * q := by
  exact ⟨251, 3, by norm_num, by norm_num, by norm_num⟩

private theorem at_265 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 265 = p + 4 * q := by
  exact ⟨257, 2, by norm_num, by norm_num, by norm_num⟩

private theorem at_267 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 267 = p + 4 * q := by
  exact ⟨239, 7, by norm_num, by norm_num, by norm_num⟩

private theorem at_269 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 269 = p + 4 * q := by
  exact ⟨257, 3, by norm_num, by norm_num, by norm_num⟩

private theorem at_271 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 271 = p + 4 * q := by
  exact ⟨263, 2, by norm_num, by norm_num, by norm_num⟩

private theorem at_273 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 273 = p + 4 * q := by
  exact ⟨229, 11, by norm_num, by norm_num, by norm_num⟩

private theorem at_275 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 275 = p + 4 * q := by
  exact ⟨263, 3, by norm_num, by norm_num, by norm_num⟩

private theorem at_277 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 277 = p + 4 * q := by
  exact ⟨269, 2, by norm_num, by norm_num, by norm_num⟩

private theorem at_279 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 279 = p + 4 * q := by
  exact ⟨271, 2, by norm_num, by norm_num, by norm_num⟩

private theorem at_281 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 281 = p + 4 * q := by
  exact ⟨269, 3, by norm_num, by norm_num, by norm_num⟩

private theorem at_283 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 283 = p + 4 * q := by
  exact ⟨271, 3, by norm_num, by norm_num, by norm_num⟩

private theorem at_285 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 285 = p + 4 * q := by
  exact ⟨277, 2, by norm_num, by norm_num, by norm_num⟩

private theorem at_287 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 287 = p + 4 * q := by
  exact ⟨211, 19, by norm_num, by norm_num, by norm_num⟩

private theorem at_289 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 289 = p + 4 * q := by
  exact ⟨281, 2, by norm_num, by norm_num, by norm_num⟩

private theorem at_291 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 291 = p + 4 * q := by
  exact ⟨283, 2, by norm_num, by norm_num, by norm_num⟩

private theorem at_293 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 293 = p + 4 * q := by
  exact ⟨281, 3, by norm_num, by norm_num, by norm_num⟩

private theorem at_295 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 295 = p + 4 * q := by
  exact ⟨283, 3, by norm_num, by norm_num, by norm_num⟩

private theorem at_297 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 297 = p + 4 * q := by
  exact ⟨277, 5, by norm_num, by norm_num, by norm_num⟩

private theorem at_299 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 299 = p + 4 * q := by
  exact ⟨271, 7, by norm_num, by norm_num, by norm_num⟩

private theorem at_301 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 301 = p + 4 * q := by
  exact ⟨293, 2, by norm_num, by norm_num, by norm_num⟩

private theorem at_303 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 303 = p + 4 * q := by
  exact ⟨283, 5, by norm_num, by norm_num, by norm_num⟩

private theorem at_305 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 305 = p + 4 * q := by
  exact ⟨293, 3, by norm_num, by norm_num, by norm_num⟩

private theorem at_307 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 307 = p + 4 * q := by
  exact ⟨263, 11, by norm_num, by norm_num, by norm_num⟩

private theorem at_309 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 309 = p + 4 * q := by
  exact ⟨281, 7, by norm_num, by norm_num, by norm_num⟩

private theorem at_311 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 311 = p + 4 * q := by
  exact ⟨283, 7, by norm_num, by norm_num, by norm_num⟩

private theorem at_313 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 313 = p + 4 * q := by
  exact ⟨293, 5, by norm_num, by norm_num, by norm_num⟩

private theorem at_315 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 315 = p + 4 * q := by
  exact ⟨307, 2, by norm_num, by norm_num, by norm_num⟩

private theorem at_317 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 317 = p + 4 * q := by
  exact ⟨241, 19, by norm_num, by norm_num, by norm_num⟩

private theorem at_319 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 319 = p + 4 * q := by
  exact ⟨311, 2, by norm_num, by norm_num, by norm_num⟩

private theorem at_321 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 321 = p + 4 * q := by
  exact ⟨313, 2, by norm_num, by norm_num, by norm_num⟩

private theorem at_323 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 323 = p + 4 * q := by
  exact ⟨311, 3, by norm_num, by norm_num, by norm_num⟩

private theorem at_325 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 325 = p + 4 * q := by
  exact ⟨317, 2, by norm_num, by norm_num, by norm_num⟩

private theorem at_327 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 327 = p + 4 * q := by
  exact ⟨307, 5, by norm_num, by norm_num, by norm_num⟩

private theorem at_329 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 329 = p + 4 * q := by
  exact ⟨317, 3, by norm_num, by norm_num, by norm_num⟩

private theorem at_331 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 331 = p + 4 * q := by
  exact ⟨311, 5, by norm_num, by norm_num, by norm_num⟩

private theorem at_333 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 333 = p + 4 * q := by
  exact ⟨313, 5, by norm_num, by norm_num, by norm_num⟩

private theorem at_335 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 335 = p + 4 * q := by
  exact ⟨307, 7, by norm_num, by norm_num, by norm_num⟩

private theorem at_337 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 337 = p + 4 * q := by
  exact ⟨317, 5, by norm_num, by norm_num, by norm_num⟩

private theorem at_339 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 339 = p + 4 * q := by
  exact ⟨331, 2, by norm_num, by norm_num, by norm_num⟩

private theorem at_341 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 341 = p + 4 * q := by
  exact ⟨313, 7, by norm_num, by norm_num, by norm_num⟩

private theorem at_343 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 343 = p + 4 * q := by
  exact ⟨331, 3, by norm_num, by norm_num, by norm_num⟩

private theorem at_345 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 345 = p + 4 * q := by
  exact ⟨337, 2, by norm_num, by norm_num, by norm_num⟩

private theorem at_347 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 347 = p + 4 * q := by
  exact ⟨271, 19, by norm_num, by norm_num, by norm_num⟩

private theorem at_349 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 349 = p + 4 * q := by
  exact ⟨337, 3, by norm_num, by norm_num, by norm_num⟩

private theorem at_351 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 351 = p + 4 * q := by
  exact ⟨331, 5, by norm_num, by norm_num, by norm_num⟩

private theorem at_353 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 353 = p + 4 * q := by
  exact ⟨277, 19, by norm_num, by norm_num, by norm_num⟩

private theorem at_355 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 355 = p + 4 * q := by
  exact ⟨347, 2, by norm_num, by norm_num, by norm_num⟩

private theorem at_357 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 357 = p + 4 * q := by
  exact ⟨349, 2, by norm_num, by norm_num, by norm_num⟩

private theorem at_359 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 359 = p + 4 * q := by
  exact ⟨347, 3, by norm_num, by norm_num, by norm_num⟩

private theorem at_361 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 361 = p + 4 * q := by
  exact ⟨353, 2, by norm_num, by norm_num, by norm_num⟩

private theorem at_363 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 363 = p + 4 * q := by
  exact ⟨311, 13, by norm_num, by norm_num, by norm_num⟩

private theorem at_365 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 365 = p + 4 * q := by
  exact ⟨353, 3, by norm_num, by norm_num, by norm_num⟩

private theorem at_367 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 367 = p + 4 * q := by
  exact ⟨359, 2, by norm_num, by norm_num, by norm_num⟩

private theorem at_369 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 369 = p + 4 * q := by
  exact ⟨349, 5, by norm_num, by norm_num, by norm_num⟩

private theorem at_371 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 371 = p + 4 * q := by
  exact ⟨359, 3, by norm_num, by norm_num, by norm_num⟩

private theorem at_373 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 373 = p + 4 * q := by
  exact ⟨353, 5, by norm_num, by norm_num, by norm_num⟩

private theorem at_375 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 375 = p + 4 * q := by
  exact ⟨367, 2, by norm_num, by norm_num, by norm_num⟩

private theorem at_377 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 377 = p + 4 * q := by
  exact ⟨349, 7, by norm_num, by norm_num, by norm_num⟩

private theorem at_379 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 379 = p + 4 * q := by
  exact ⟨367, 3, by norm_num, by norm_num, by norm_num⟩

private theorem at_381 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 381 = p + 4 * q := by
  exact ⟨373, 2, by norm_num, by norm_num, by norm_num⟩

private theorem at_383 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 383 = p + 4 * q := by
  exact ⟨331, 13, by norm_num, by norm_num, by norm_num⟩

private theorem at_385 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 385 = p + 4 * q := by
  exact ⟨373, 3, by norm_num, by norm_num, by norm_num⟩

private theorem at_387 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 387 = p + 4 * q := by
  exact ⟨379, 2, by norm_num, by norm_num, by norm_num⟩

private theorem at_389 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 389 = p + 4 * q := by
  exact ⟨337, 13, by norm_num, by norm_num, by norm_num⟩

private theorem at_391 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 391 = p + 4 * q := by
  exact ⟨383, 2, by norm_num, by norm_num, by norm_num⟩

private theorem at_393 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 393 = p + 4 * q := by
  exact ⟨373, 5, by norm_num, by norm_num, by norm_num⟩

private theorem at_395 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 395 = p + 4 * q := by
  exact ⟨383, 3, by norm_num, by norm_num, by norm_num⟩

private theorem at_397 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 397 = p + 4 * q := by
  exact ⟨389, 2, by norm_num, by norm_num, by norm_num⟩

private theorem at_399 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 399 = p + 4 * q := by
  exact ⟨379, 5, by norm_num, by norm_num, by norm_num⟩

private theorem block_10_29 (m : ℕ) (hlo : 10 ≤ m) (hhi : m ≤ 29)
    (hodd : Odd m) (hne : m ≠ 77) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 4 * q := by
  interval_cases m
  · exact ((by decide : ¬ Odd (10 : ℕ)) hodd).elim
  · exact at_11
  · exact ((by decide : ¬ Odd (12 : ℕ)) hodd).elim
  · exact at_13
  · exact ((by decide : ¬ Odd (14 : ℕ)) hodd).elim
  · exact at_15
  · exact ((by decide : ¬ Odd (16 : ℕ)) hodd).elim
  · exact at_17
  · exact ((by decide : ¬ Odd (18 : ℕ)) hodd).elim
  · exact at_19
  · exact ((by decide : ¬ Odd (20 : ℕ)) hodd).elim
  · exact at_21
  · exact ((by decide : ¬ Odd (22 : ℕ)) hodd).elim
  · exact at_23
  · exact ((by decide : ¬ Odd (24 : ℕ)) hodd).elim
  · exact at_25
  · exact ((by decide : ¬ Odd (26 : ℕ)) hodd).elim
  · exact at_27
  · exact ((by decide : ¬ Odd (28 : ℕ)) hodd).elim
  · exact at_29

private theorem block_30_49 (m : ℕ) (hlo : 30 ≤ m) (hhi : m ≤ 49)
    (hodd : Odd m) (hne : m ≠ 77) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 4 * q := by
  interval_cases m
  · exact ((by decide : ¬ Odd (30 : ℕ)) hodd).elim
  · exact at_31
  · exact ((by decide : ¬ Odd (32 : ℕ)) hodd).elim
  · exact at_33
  · exact ((by decide : ¬ Odd (34 : ℕ)) hodd).elim
  · exact at_35
  · exact ((by decide : ¬ Odd (36 : ℕ)) hodd).elim
  · exact at_37
  · exact ((by decide : ¬ Odd (38 : ℕ)) hodd).elim
  · exact at_39
  · exact ((by decide : ¬ Odd (40 : ℕ)) hodd).elim
  · exact at_41
  · exact ((by decide : ¬ Odd (42 : ℕ)) hodd).elim
  · exact at_43
  · exact ((by decide : ¬ Odd (44 : ℕ)) hodd).elim
  · exact at_45
  · exact ((by decide : ¬ Odd (46 : ℕ)) hodd).elim
  · exact at_47
  · exact ((by decide : ¬ Odd (48 : ℕ)) hodd).elim
  · exact at_49

private theorem block_50_69 (m : ℕ) (hlo : 50 ≤ m) (hhi : m ≤ 69)
    (hodd : Odd m) (hne : m ≠ 77) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 4 * q := by
  interval_cases m
  · exact ((by decide : ¬ Odd (50 : ℕ)) hodd).elim
  · exact at_51
  · exact ((by decide : ¬ Odd (52 : ℕ)) hodd).elim
  · exact at_53
  · exact ((by decide : ¬ Odd (54 : ℕ)) hodd).elim
  · exact at_55
  · exact ((by decide : ¬ Odd (56 : ℕ)) hodd).elim
  · exact at_57
  · exact ((by decide : ¬ Odd (58 : ℕ)) hodd).elim
  · exact at_59
  · exact ((by decide : ¬ Odd (60 : ℕ)) hodd).elim
  · exact at_61
  · exact ((by decide : ¬ Odd (62 : ℕ)) hodd).elim
  · exact at_63
  · exact ((by decide : ¬ Odd (64 : ℕ)) hodd).elim
  · exact at_65
  · exact ((by decide : ¬ Odd (66 : ℕ)) hodd).elim
  · exact at_67
  · exact ((by decide : ¬ Odd (68 : ℕ)) hodd).elim
  · exact at_69

private theorem block_70_89 (m : ℕ) (hlo : 70 ≤ m) (hhi : m ≤ 89)
    (hodd : Odd m) (hne : m ≠ 77) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 4 * q := by
  interval_cases m
  · exact ((by decide : ¬ Odd (70 : ℕ)) hodd).elim
  · exact at_71
  · exact ((by decide : ¬ Odd (72 : ℕ)) hodd).elim
  · exact at_73
  · exact ((by decide : ¬ Odd (74 : ℕ)) hodd).elim
  · exact at_75
  · exact ((by decide : ¬ Odd (76 : ℕ)) hodd).elim
  · exact (hne rfl).elim
  · exact ((by decide : ¬ Odd (78 : ℕ)) hodd).elim
  · exact at_79
  · exact ((by decide : ¬ Odd (80 : ℕ)) hodd).elim
  · exact at_81
  · exact ((by decide : ¬ Odd (82 : ℕ)) hodd).elim
  · exact at_83
  · exact ((by decide : ¬ Odd (84 : ℕ)) hodd).elim
  · exact at_85
  · exact ((by decide : ¬ Odd (86 : ℕ)) hodd).elim
  · exact at_87
  · exact ((by decide : ¬ Odd (88 : ℕ)) hodd).elim
  · exact at_89

private theorem block_90_109 (m : ℕ) (hlo : 90 ≤ m) (hhi : m ≤ 109)
    (hodd : Odd m) (hne : m ≠ 77) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 4 * q := by
  interval_cases m
  · exact ((by decide : ¬ Odd (90 : ℕ)) hodd).elim
  · exact at_91
  · exact ((by decide : ¬ Odd (92 : ℕ)) hodd).elim
  · exact at_93
  · exact ((by decide : ¬ Odd (94 : ℕ)) hodd).elim
  · exact at_95
  · exact ((by decide : ¬ Odd (96 : ℕ)) hodd).elim
  · exact at_97
  · exact ((by decide : ¬ Odd (98 : ℕ)) hodd).elim
  · exact at_99
  · exact ((by decide : ¬ Odd (100 : ℕ)) hodd).elim
  · exact at_101
  · exact ((by decide : ¬ Odd (102 : ℕ)) hodd).elim
  · exact at_103
  · exact ((by decide : ¬ Odd (104 : ℕ)) hodd).elim
  · exact at_105
  · exact ((by decide : ¬ Odd (106 : ℕ)) hodd).elim
  · exact at_107
  · exact ((by decide : ¬ Odd (108 : ℕ)) hodd).elim
  · exact at_109

private theorem block_110_129 (m : ℕ) (hlo : 110 ≤ m) (hhi : m ≤ 129)
    (hodd : Odd m) (hne : m ≠ 77) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 4 * q := by
  interval_cases m
  · exact ((by decide : ¬ Odd (110 : ℕ)) hodd).elim
  · exact at_111
  · exact ((by decide : ¬ Odd (112 : ℕ)) hodd).elim
  · exact at_113
  · exact ((by decide : ¬ Odd (114 : ℕ)) hodd).elim
  · exact at_115
  · exact ((by decide : ¬ Odd (116 : ℕ)) hodd).elim
  · exact at_117
  · exact ((by decide : ¬ Odd (118 : ℕ)) hodd).elim
  · exact at_119
  · exact ((by decide : ¬ Odd (120 : ℕ)) hodd).elim
  · exact at_121
  · exact ((by decide : ¬ Odd (122 : ℕ)) hodd).elim
  · exact at_123
  · exact ((by decide : ¬ Odd (124 : ℕ)) hodd).elim
  · exact at_125
  · exact ((by decide : ¬ Odd (126 : ℕ)) hodd).elim
  · exact at_127
  · exact ((by decide : ¬ Odd (128 : ℕ)) hodd).elim
  · exact at_129

private theorem block_130_149 (m : ℕ) (hlo : 130 ≤ m) (hhi : m ≤ 149)
    (hodd : Odd m) (hne : m ≠ 77) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 4 * q := by
  interval_cases m
  · exact ((by decide : ¬ Odd (130 : ℕ)) hodd).elim
  · exact at_131
  · exact ((by decide : ¬ Odd (132 : ℕ)) hodd).elim
  · exact at_133
  · exact ((by decide : ¬ Odd (134 : ℕ)) hodd).elim
  · exact at_135
  · exact ((by decide : ¬ Odd (136 : ℕ)) hodd).elim
  · exact at_137
  · exact ((by decide : ¬ Odd (138 : ℕ)) hodd).elim
  · exact at_139
  · exact ((by decide : ¬ Odd (140 : ℕ)) hodd).elim
  · exact at_141
  · exact ((by decide : ¬ Odd (142 : ℕ)) hodd).elim
  · exact at_143
  · exact ((by decide : ¬ Odd (144 : ℕ)) hodd).elim
  · exact at_145
  · exact ((by decide : ¬ Odd (146 : ℕ)) hodd).elim
  · exact at_147
  · exact ((by decide : ¬ Odd (148 : ℕ)) hodd).elim
  · exact at_149

private theorem block_150_169 (m : ℕ) (hlo : 150 ≤ m) (hhi : m ≤ 169)
    (hodd : Odd m) (hne : m ≠ 77) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 4 * q := by
  interval_cases m
  · exact ((by decide : ¬ Odd (150 : ℕ)) hodd).elim
  · exact at_151
  · exact ((by decide : ¬ Odd (152 : ℕ)) hodd).elim
  · exact at_153
  · exact ((by decide : ¬ Odd (154 : ℕ)) hodd).elim
  · exact at_155
  · exact ((by decide : ¬ Odd (156 : ℕ)) hodd).elim
  · exact at_157
  · exact ((by decide : ¬ Odd (158 : ℕ)) hodd).elim
  · exact at_159
  · exact ((by decide : ¬ Odd (160 : ℕ)) hodd).elim
  · exact at_161
  · exact ((by decide : ¬ Odd (162 : ℕ)) hodd).elim
  · exact at_163
  · exact ((by decide : ¬ Odd (164 : ℕ)) hodd).elim
  · exact at_165
  · exact ((by decide : ¬ Odd (166 : ℕ)) hodd).elim
  · exact at_167
  · exact ((by decide : ¬ Odd (168 : ℕ)) hodd).elim
  · exact at_169

private theorem block_170_189 (m : ℕ) (hlo : 170 ≤ m) (hhi : m ≤ 189)
    (hodd : Odd m) (hne : m ≠ 77) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 4 * q := by
  interval_cases m
  · exact ((by decide : ¬ Odd (170 : ℕ)) hodd).elim
  · exact at_171
  · exact ((by decide : ¬ Odd (172 : ℕ)) hodd).elim
  · exact at_173
  · exact ((by decide : ¬ Odd (174 : ℕ)) hodd).elim
  · exact at_175
  · exact ((by decide : ¬ Odd (176 : ℕ)) hodd).elim
  · exact at_177
  · exact ((by decide : ¬ Odd (178 : ℕ)) hodd).elim
  · exact at_179
  · exact ((by decide : ¬ Odd (180 : ℕ)) hodd).elim
  · exact at_181
  · exact ((by decide : ¬ Odd (182 : ℕ)) hodd).elim
  · exact at_183
  · exact ((by decide : ¬ Odd (184 : ℕ)) hodd).elim
  · exact at_185
  · exact ((by decide : ¬ Odd (186 : ℕ)) hodd).elim
  · exact at_187
  · exact ((by decide : ¬ Odd (188 : ℕ)) hodd).elim
  · exact at_189

private theorem block_190_209 (m : ℕ) (hlo : 190 ≤ m) (hhi : m ≤ 209)
    (hodd : Odd m) (hne : m ≠ 77) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 4 * q := by
  interval_cases m
  · exact ((by decide : ¬ Odd (190 : ℕ)) hodd).elim
  · exact at_191
  · exact ((by decide : ¬ Odd (192 : ℕ)) hodd).elim
  · exact at_193
  · exact ((by decide : ¬ Odd (194 : ℕ)) hodd).elim
  · exact at_195
  · exact ((by decide : ¬ Odd (196 : ℕ)) hodd).elim
  · exact at_197
  · exact ((by decide : ¬ Odd (198 : ℕ)) hodd).elim
  · exact at_199
  · exact ((by decide : ¬ Odd (200 : ℕ)) hodd).elim
  · exact at_201
  · exact ((by decide : ¬ Odd (202 : ℕ)) hodd).elim
  · exact at_203
  · exact ((by decide : ¬ Odd (204 : ℕ)) hodd).elim
  · exact at_205
  · exact ((by decide : ¬ Odd (206 : ℕ)) hodd).elim
  · exact at_207
  · exact ((by decide : ¬ Odd (208 : ℕ)) hodd).elim
  · exact at_209

private theorem block_210_229 (m : ℕ) (hlo : 210 ≤ m) (hhi : m ≤ 229)
    (hodd : Odd m) (hne : m ≠ 77) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 4 * q := by
  interval_cases m
  · exact ((by decide : ¬ Odd (210 : ℕ)) hodd).elim
  · exact at_211
  · exact ((by decide : ¬ Odd (212 : ℕ)) hodd).elim
  · exact at_213
  · exact ((by decide : ¬ Odd (214 : ℕ)) hodd).elim
  · exact at_215
  · exact ((by decide : ¬ Odd (216 : ℕ)) hodd).elim
  · exact at_217
  · exact ((by decide : ¬ Odd (218 : ℕ)) hodd).elim
  · exact at_219
  · exact ((by decide : ¬ Odd (220 : ℕ)) hodd).elim
  · exact at_221
  · exact ((by decide : ¬ Odd (222 : ℕ)) hodd).elim
  · exact at_223
  · exact ((by decide : ¬ Odd (224 : ℕ)) hodd).elim
  · exact at_225
  · exact ((by decide : ¬ Odd (226 : ℕ)) hodd).elim
  · exact at_227
  · exact ((by decide : ¬ Odd (228 : ℕ)) hodd).elim
  · exact at_229

private theorem block_230_249 (m : ℕ) (hlo : 230 ≤ m) (hhi : m ≤ 249)
    (hodd : Odd m) (hne : m ≠ 77) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 4 * q := by
  interval_cases m
  · exact ((by decide : ¬ Odd (230 : ℕ)) hodd).elim
  · exact at_231
  · exact ((by decide : ¬ Odd (232 : ℕ)) hodd).elim
  · exact at_233
  · exact ((by decide : ¬ Odd (234 : ℕ)) hodd).elim
  · exact at_235
  · exact ((by decide : ¬ Odd (236 : ℕ)) hodd).elim
  · exact at_237
  · exact ((by decide : ¬ Odd (238 : ℕ)) hodd).elim
  · exact at_239
  · exact ((by decide : ¬ Odd (240 : ℕ)) hodd).elim
  · exact at_241
  · exact ((by decide : ¬ Odd (242 : ℕ)) hodd).elim
  · exact at_243
  · exact ((by decide : ¬ Odd (244 : ℕ)) hodd).elim
  · exact at_245
  · exact ((by decide : ¬ Odd (246 : ℕ)) hodd).elim
  · exact at_247
  · exact ((by decide : ¬ Odd (248 : ℕ)) hodd).elim
  · exact at_249

private theorem block_250_269 (m : ℕ) (hlo : 250 ≤ m) (hhi : m ≤ 269)
    (hodd : Odd m) (hne : m ≠ 77) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 4 * q := by
  interval_cases m
  · exact ((by decide : ¬ Odd (250 : ℕ)) hodd).elim
  · exact at_251
  · exact ((by decide : ¬ Odd (252 : ℕ)) hodd).elim
  · exact at_253
  · exact ((by decide : ¬ Odd (254 : ℕ)) hodd).elim
  · exact at_255
  · exact ((by decide : ¬ Odd (256 : ℕ)) hodd).elim
  · exact at_257
  · exact ((by decide : ¬ Odd (258 : ℕ)) hodd).elim
  · exact at_259
  · exact ((by decide : ¬ Odd (260 : ℕ)) hodd).elim
  · exact at_261
  · exact ((by decide : ¬ Odd (262 : ℕ)) hodd).elim
  · exact at_263
  · exact ((by decide : ¬ Odd (264 : ℕ)) hodd).elim
  · exact at_265
  · exact ((by decide : ¬ Odd (266 : ℕ)) hodd).elim
  · exact at_267
  · exact ((by decide : ¬ Odd (268 : ℕ)) hodd).elim
  · exact at_269

private theorem block_270_289 (m : ℕ) (hlo : 270 ≤ m) (hhi : m ≤ 289)
    (hodd : Odd m) (hne : m ≠ 77) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 4 * q := by
  interval_cases m
  · exact ((by decide : ¬ Odd (270 : ℕ)) hodd).elim
  · exact at_271
  · exact ((by decide : ¬ Odd (272 : ℕ)) hodd).elim
  · exact at_273
  · exact ((by decide : ¬ Odd (274 : ℕ)) hodd).elim
  · exact at_275
  · exact ((by decide : ¬ Odd (276 : ℕ)) hodd).elim
  · exact at_277
  · exact ((by decide : ¬ Odd (278 : ℕ)) hodd).elim
  · exact at_279
  · exact ((by decide : ¬ Odd (280 : ℕ)) hodd).elim
  · exact at_281
  · exact ((by decide : ¬ Odd (282 : ℕ)) hodd).elim
  · exact at_283
  · exact ((by decide : ¬ Odd (284 : ℕ)) hodd).elim
  · exact at_285
  · exact ((by decide : ¬ Odd (286 : ℕ)) hodd).elim
  · exact at_287
  · exact ((by decide : ¬ Odd (288 : ℕ)) hodd).elim
  · exact at_289

private theorem block_290_309 (m : ℕ) (hlo : 290 ≤ m) (hhi : m ≤ 309)
    (hodd : Odd m) (hne : m ≠ 77) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 4 * q := by
  interval_cases m
  · exact ((by decide : ¬ Odd (290 : ℕ)) hodd).elim
  · exact at_291
  · exact ((by decide : ¬ Odd (292 : ℕ)) hodd).elim
  · exact at_293
  · exact ((by decide : ¬ Odd (294 : ℕ)) hodd).elim
  · exact at_295
  · exact ((by decide : ¬ Odd (296 : ℕ)) hodd).elim
  · exact at_297
  · exact ((by decide : ¬ Odd (298 : ℕ)) hodd).elim
  · exact at_299
  · exact ((by decide : ¬ Odd (300 : ℕ)) hodd).elim
  · exact at_301
  · exact ((by decide : ¬ Odd (302 : ℕ)) hodd).elim
  · exact at_303
  · exact ((by decide : ¬ Odd (304 : ℕ)) hodd).elim
  · exact at_305
  · exact ((by decide : ¬ Odd (306 : ℕ)) hodd).elim
  · exact at_307
  · exact ((by decide : ¬ Odd (308 : ℕ)) hodd).elim
  · exact at_309

private theorem block_310_329 (m : ℕ) (hlo : 310 ≤ m) (hhi : m ≤ 329)
    (hodd : Odd m) (hne : m ≠ 77) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 4 * q := by
  interval_cases m
  · exact ((by decide : ¬ Odd (310 : ℕ)) hodd).elim
  · exact at_311
  · exact ((by decide : ¬ Odd (312 : ℕ)) hodd).elim
  · exact at_313
  · exact ((by decide : ¬ Odd (314 : ℕ)) hodd).elim
  · exact at_315
  · exact ((by decide : ¬ Odd (316 : ℕ)) hodd).elim
  · exact at_317
  · exact ((by decide : ¬ Odd (318 : ℕ)) hodd).elim
  · exact at_319
  · exact ((by decide : ¬ Odd (320 : ℕ)) hodd).elim
  · exact at_321
  · exact ((by decide : ¬ Odd (322 : ℕ)) hodd).elim
  · exact at_323
  · exact ((by decide : ¬ Odd (324 : ℕ)) hodd).elim
  · exact at_325
  · exact ((by decide : ¬ Odd (326 : ℕ)) hodd).elim
  · exact at_327
  · exact ((by decide : ¬ Odd (328 : ℕ)) hodd).elim
  · exact at_329

private theorem block_330_349 (m : ℕ) (hlo : 330 ≤ m) (hhi : m ≤ 349)
    (hodd : Odd m) (hne : m ≠ 77) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 4 * q := by
  interval_cases m
  · exact ((by decide : ¬ Odd (330 : ℕ)) hodd).elim
  · exact at_331
  · exact ((by decide : ¬ Odd (332 : ℕ)) hodd).elim
  · exact at_333
  · exact ((by decide : ¬ Odd (334 : ℕ)) hodd).elim
  · exact at_335
  · exact ((by decide : ¬ Odd (336 : ℕ)) hodd).elim
  · exact at_337
  · exact ((by decide : ¬ Odd (338 : ℕ)) hodd).elim
  · exact at_339
  · exact ((by decide : ¬ Odd (340 : ℕ)) hodd).elim
  · exact at_341
  · exact ((by decide : ¬ Odd (342 : ℕ)) hodd).elim
  · exact at_343
  · exact ((by decide : ¬ Odd (344 : ℕ)) hodd).elim
  · exact at_345
  · exact ((by decide : ¬ Odd (346 : ℕ)) hodd).elim
  · exact at_347
  · exact ((by decide : ¬ Odd (348 : ℕ)) hodd).elim
  · exact at_349

private theorem block_350_369 (m : ℕ) (hlo : 350 ≤ m) (hhi : m ≤ 369)
    (hodd : Odd m) (hne : m ≠ 77) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 4 * q := by
  interval_cases m
  · exact ((by decide : ¬ Odd (350 : ℕ)) hodd).elim
  · exact at_351
  · exact ((by decide : ¬ Odd (352 : ℕ)) hodd).elim
  · exact at_353
  · exact ((by decide : ¬ Odd (354 : ℕ)) hodd).elim
  · exact at_355
  · exact ((by decide : ¬ Odd (356 : ℕ)) hodd).elim
  · exact at_357
  · exact ((by decide : ¬ Odd (358 : ℕ)) hodd).elim
  · exact at_359
  · exact ((by decide : ¬ Odd (360 : ℕ)) hodd).elim
  · exact at_361
  · exact ((by decide : ¬ Odd (362 : ℕ)) hodd).elim
  · exact at_363
  · exact ((by decide : ¬ Odd (364 : ℕ)) hodd).elim
  · exact at_365
  · exact ((by decide : ¬ Odd (366 : ℕ)) hodd).elim
  · exact at_367
  · exact ((by decide : ¬ Odd (368 : ℕ)) hodd).elim
  · exact at_369

private theorem block_370_389 (m : ℕ) (hlo : 370 ≤ m) (hhi : m ≤ 389)
    (hodd : Odd m) (hne : m ≠ 77) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 4 * q := by
  interval_cases m
  · exact ((by decide : ¬ Odd (370 : ℕ)) hodd).elim
  · exact at_371
  · exact ((by decide : ¬ Odd (372 : ℕ)) hodd).elim
  · exact at_373
  · exact ((by decide : ¬ Odd (374 : ℕ)) hodd).elim
  · exact at_375
  · exact ((by decide : ¬ Odd (376 : ℕ)) hodd).elim
  · exact at_377
  · exact ((by decide : ¬ Odd (378 : ℕ)) hodd).elim
  · exact at_379
  · exact ((by decide : ¬ Odd (380 : ℕ)) hodd).elim
  · exact at_381
  · exact ((by decide : ¬ Odd (382 : ℕ)) hodd).elim
  · exact at_383
  · exact ((by decide : ¬ Odd (384 : ℕ)) hodd).elim
  · exact at_385
  · exact ((by decide : ¬ Odd (386 : ℕ)) hodd).elim
  · exact at_387
  · exact ((by decide : ¬ Odd (388 : ℕ)) hodd).elim
  · exact at_389

private theorem block_390_400 (m : ℕ) (hlo : 390 ≤ m) (hhi : m ≤ 400)
    (hodd : Odd m) (hne : m ≠ 77) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 4 * q := by
  interval_cases m
  · exact ((by decide : ¬ Odd (390 : ℕ)) hodd).elim
  · exact at_391
  · exact ((by decide : ¬ Odd (392 : ℕ)) hodd).elim
  · exact at_393
  · exact ((by decide : ¬ Odd (394 : ℕ)) hodd).elim
  · exact at_395
  · exact ((by decide : ¬ Odd (396 : ℕ)) hodd).elim
  · exact at_397
  · exact ((by decide : ¬ Odd (398 : ℕ)) hodd).elim
  · exact at_399
  · exact ((by decide : ¬ Odd (400 : ℕ)) hodd).elim

private theorem band (m : ℕ) (hgt : 9 < m) (hle : m ≤ 400) (hodd : Odd m) (hne : m ≠ 77) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 4 * q := by
  have h10 : 10 ≤ m := Nat.succ_le_of_lt hgt
  rcases Nat.lt_or_ge m 30 with h30 | h30
  · exact block_10_29 m h10 (Nat.lt_succ_iff.mp h30) hodd hne
  rcases Nat.lt_or_ge m 50 with h50 | h50
  · exact block_30_49 m h30 (Nat.lt_succ_iff.mp h50) hodd hne
  rcases Nat.lt_or_ge m 70 with h70 | h70
  · exact block_50_69 m h50 (Nat.lt_succ_iff.mp h70) hodd hne
  rcases Nat.lt_or_ge m 90 with h90 | h90
  · exact block_70_89 m h70 (Nat.lt_succ_iff.mp h90) hodd hne
  rcases Nat.lt_or_ge m 110 with h110 | h110
  · exact block_90_109 m h90 (Nat.lt_succ_iff.mp h110) hodd hne
  rcases Nat.lt_or_ge m 130 with h130 | h130
  · exact block_110_129 m h110 (Nat.lt_succ_iff.mp h130) hodd hne
  rcases Nat.lt_or_ge m 150 with h150 | h150
  · exact block_130_149 m h130 (Nat.lt_succ_iff.mp h150) hodd hne
  rcases Nat.lt_or_ge m 170 with h170 | h170
  · exact block_150_169 m h150 (Nat.lt_succ_iff.mp h170) hodd hne
  rcases Nat.lt_or_ge m 190 with h190 | h190
  · exact block_170_189 m h170 (Nat.lt_succ_iff.mp h190) hodd hne
  rcases Nat.lt_or_ge m 210 with h210 | h210
  · exact block_190_209 m h190 (Nat.lt_succ_iff.mp h210) hodd hne
  rcases Nat.lt_or_ge m 230 with h230 | h230
  · exact block_210_229 m h210 (Nat.lt_succ_iff.mp h230) hodd hne
  rcases Nat.lt_or_ge m 250 with h250 | h250
  · exact block_230_249 m h230 (Nat.lt_succ_iff.mp h250) hodd hne
  rcases Nat.lt_or_ge m 270 with h270 | h270
  · exact block_250_269 m h250 (Nat.lt_succ_iff.mp h270) hodd hne
  rcases Nat.lt_or_ge m 290 with h290 | h290
  · exact block_270_289 m h270 (Nat.lt_succ_iff.mp h290) hodd hne
  rcases Nat.lt_or_ge m 310 with h310 | h310
  · exact block_290_309 m h290 (Nat.lt_succ_iff.mp h310) hodd hne
  rcases Nat.lt_or_ge m 330 with h330 | h330
  · exact block_310_329 m h310 (Nat.lt_succ_iff.mp h330) hodd hne
  rcases Nat.lt_or_ge m 350 with h350 | h350
  · exact block_330_349 m h330 (Nat.lt_succ_iff.mp h350) hodd hne
  rcases Nat.lt_or_ge m 370 with h370 | h370
  · exact block_350_369 m h350 (Nat.lt_succ_iff.mp h370) hodd hne
  rcases Nat.lt_or_ge m 390 with h390 | h390
  · exact block_370_389 m h370 (Nat.lt_succ_iff.mp h390) hodd hne
  exact block_390_400 m h390 hle hodd hne

def H1 : Prop :=
  ∀ m : ℕ, Odd m → 9 < m → m ≤ 400 → m ≠ 77 →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 4 * q

def H2 : Prop :=
  ∀ m : ℕ, Odd m → 400 < m →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 4 * q

theorem H1_holds : H1 := by
  intro m hodd hgt hle hne
  exact band m hgt hle hodd hne

theorem main : H1 → H2 → OMA.R_oeis_a219252_R1.H1 := by
  intro h1 h2 m hm
  rcases hm with ⟨hodd, hgt, hno⟩
  by_cases hle : m ≤ 400
  · by_cases h77 : m = 77
    · exact h77
    · exact False.elim (hno (h1 m hodd hgt hle h77))
  · exact False.elim (hno (h2 m hodd (Nat.lt_of_not_ge hle)))

end OMA.R_oeis_a219252_R1_H1_R1
