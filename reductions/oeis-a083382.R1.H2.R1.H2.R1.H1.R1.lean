import OMAReductions.R_oeis_a083382_R1_H2_R1_H2_R1
import Mathlib

/-
  Every m with 60 < m ≤ 210 has a prime strictly between (m-1)m and m*m.
  The leftover is every m > 210.
-/

namespace OMA.R_oeis_a083382_R1_H2_R1_H2_R1_H1_R1

private theorem exists_61 : ∃ p : ℕ, p.Prime ∧ (61 - 1) * 61 < p ∧ p < 61 * 61 :=
  ⟨3671, by norm_num, by norm_num, by norm_num⟩
private theorem exists_62 : ∃ p : ℕ, p.Prime ∧ (62 - 1) * 62 < p ∧ p < 62 * 62 :=
  ⟨3793, by norm_num, by norm_num, by norm_num⟩
private theorem exists_63 : ∃ p : ℕ, p.Prime ∧ (63 - 1) * 63 < p ∧ p < 63 * 63 :=
  ⟨3907, by norm_num, by norm_num, by norm_num⟩
private theorem exists_64 : ∃ p : ℕ, p.Prime ∧ (64 - 1) * 64 < p ∧ p < 64 * 64 :=
  ⟨4049, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65 : ∃ p : ℕ, p.Prime ∧ (65 - 1) * 65 < p ∧ p < 65 * 65 :=
  ⟨4177, by norm_num, by norm_num, by norm_num⟩
private theorem exists_66 : ∃ p : ℕ, p.Prime ∧ (66 - 1) * 66 < p ∧ p < 66 * 66 :=
  ⟨4297, by norm_num, by norm_num, by norm_num⟩
private theorem exists_67 : ∃ p : ℕ, p.Prime ∧ (67 - 1) * 67 < p ∧ p < 67 * 67 :=
  ⟨4423, by norm_num, by norm_num, by norm_num⟩
private theorem exists_68 : ∃ p : ℕ, p.Prime ∧ (68 - 1) * 68 < p ∧ p < 68 * 68 :=
  ⟨4561, by norm_num, by norm_num, by norm_num⟩
private theorem exists_69 : ∃ p : ℕ, p.Prime ∧ (69 - 1) * 69 < p ∧ p < 69 * 69 :=
  ⟨4703, by norm_num, by norm_num, by norm_num⟩
private theorem exists_70 : ∃ p : ℕ, p.Prime ∧ (70 - 1) * 70 < p ∧ p < 70 * 70 :=
  ⟨4831, by norm_num, by norm_num, by norm_num⟩
private theorem exists_71 : ∃ p : ℕ, p.Prime ∧ (71 - 1) * 71 < p ∧ p < 71 * 71 :=
  ⟨4973, by norm_num, by norm_num, by norm_num⟩
private theorem exists_72 : ∃ p : ℕ, p.Prime ∧ (72 - 1) * 72 < p ∧ p < 72 * 72 :=
  ⟨5113, by norm_num, by norm_num, by norm_num⟩
private theorem exists_73 : ∃ p : ℕ, p.Prime ∧ (73 - 1) * 73 < p ∧ p < 73 * 73 :=
  ⟨5261, by norm_num, by norm_num, by norm_num⟩
private theorem exists_74 : ∃ p : ℕ, p.Prime ∧ (74 - 1) * 74 < p ∧ p < 74 * 74 :=
  ⟨5407, by norm_num, by norm_num, by norm_num⟩
private theorem exists_75 : ∃ p : ℕ, p.Prime ∧ (75 - 1) * 75 < p ∧ p < 75 * 75 :=
  ⟨5557, by norm_num, by norm_num, by norm_num⟩
private theorem exists_76 : ∃ p : ℕ, p.Prime ∧ (76 - 1) * 76 < p ∧ p < 76 * 76 :=
  ⟨5701, by norm_num, by norm_num, by norm_num⟩
private theorem exists_77 : ∃ p : ℕ, p.Prime ∧ (77 - 1) * 77 < p ∧ p < 77 * 77 :=
  ⟨5857, by norm_num, by norm_num, by norm_num⟩
private theorem exists_78 : ∃ p : ℕ, p.Prime ∧ (78 - 1) * 78 < p ∧ p < 78 * 78 :=
  ⟨6007, by norm_num, by norm_num, by norm_num⟩
private theorem exists_79 : ∃ p : ℕ, p.Prime ∧ (79 - 1) * 79 < p ∧ p < 79 * 79 :=
  ⟨6163, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80 : ∃ p : ℕ, p.Prime ∧ (80 - 1) * 80 < p ∧ p < 80 * 80 :=
  ⟨6323, by norm_num, by norm_num, by norm_num⟩
private theorem exists_81 : ∃ p : ℕ, p.Prime ∧ (81 - 1) * 81 < p ∧ p < 81 * 81 :=
  ⟨6481, by norm_num, by norm_num, by norm_num⟩
private theorem exists_82 : ∃ p : ℕ, p.Prime ∧ (82 - 1) * 82 < p ∧ p < 82 * 82 :=
  ⟨6653, by norm_num, by norm_num, by norm_num⟩
private theorem exists_83 : ∃ p : ℕ, p.Prime ∧ (83 - 1) * 83 < p ∧ p < 83 * 83 :=
  ⟨6823, by norm_num, by norm_num, by norm_num⟩
private theorem exists_84 : ∃ p : ℕ, p.Prime ∧ (84 - 1) * 84 < p ∧ p < 84 * 84 :=
  ⟨6977, by norm_num, by norm_num, by norm_num⟩
private theorem exists_85 : ∃ p : ℕ, p.Prime ∧ (85 - 1) * 85 < p ∧ p < 85 * 85 :=
  ⟨7151, by norm_num, by norm_num, by norm_num⟩
private theorem exists_86 : ∃ p : ℕ, p.Prime ∧ (86 - 1) * 86 < p ∧ p < 86 * 86 :=
  ⟨7321, by norm_num, by norm_num, by norm_num⟩
private theorem exists_87 : ∃ p : ℕ, p.Prime ∧ (87 - 1) * 87 < p ∧ p < 87 * 87 :=
  ⟨7487, by norm_num, by norm_num, by norm_num⟩
private theorem exists_88 : ∃ p : ℕ, p.Prime ∧ (88 - 1) * 88 < p ∧ p < 88 * 88 :=
  ⟨7669, by norm_num, by norm_num, by norm_num⟩
private theorem exists_89 : ∃ p : ℕ, p.Prime ∧ (89 - 1) * 89 < p ∧ p < 89 * 89 :=
  ⟨7841, by norm_num, by norm_num, by norm_num⟩
private theorem exists_90 : ∃ p : ℕ, p.Prime ∧ (90 - 1) * 90 < p ∧ p < 90 * 90 :=
  ⟨8011, by norm_num, by norm_num, by norm_num⟩
private theorem exists_91 : ∃ p : ℕ, p.Prime ∧ (91 - 1) * 91 < p ∧ p < 91 * 91 :=
  ⟨8191, by norm_num, by norm_num, by norm_num⟩
private theorem exists_92 : ∃ p : ℕ, p.Prime ∧ (92 - 1) * 92 < p ∧ p < 92 * 92 :=
  ⟨8377, by norm_num, by norm_num, by norm_num⟩
private theorem exists_93 : ∃ p : ℕ, p.Prime ∧ (93 - 1) * 93 < p ∧ p < 93 * 93 :=
  ⟨8563, by norm_num, by norm_num, by norm_num⟩
private theorem exists_94 : ∃ p : ℕ, p.Prime ∧ (94 - 1) * 94 < p ∧ p < 94 * 94 :=
  ⟨8747, by norm_num, by norm_num, by norm_num⟩
private theorem exists_95 : ∃ p : ℕ, p.Prime ∧ (95 - 1) * 95 < p ∧ p < 95 * 95 :=
  ⟨8933, by norm_num, by norm_num, by norm_num⟩
private theorem exists_96 : ∃ p : ℕ, p.Prime ∧ (96 - 1) * 96 < p ∧ p < 96 * 96 :=
  ⟨9127, by norm_num, by norm_num, by norm_num⟩
private theorem exists_97 : ∃ p : ℕ, p.Prime ∧ (97 - 1) * 97 < p ∧ p < 97 * 97 :=
  ⟨9319, by norm_num, by norm_num, by norm_num⟩
private theorem exists_98 : ∃ p : ℕ, p.Prime ∧ (98 - 1) * 98 < p ∧ p < 98 * 98 :=
  ⟨9511, by norm_num, by norm_num, by norm_num⟩
private theorem exists_99 : ∃ p : ℕ, p.Prime ∧ (99 - 1) * 99 < p ∧ p < 99 * 99 :=
  ⟨9719, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100 : ∃ p : ℕ, p.Prime ∧ (100 - 1) * 100 < p ∧ p < 100 * 100 :=
  ⟨9901, by norm_num, by norm_num, by norm_num⟩
private theorem exists_101 : ∃ p : ℕ, p.Prime ∧ (101 - 1) * 101 < p ∧ p < 101 * 101 :=
  ⟨10103, by norm_num, by norm_num, by norm_num⟩
private theorem exists_102 : ∃ p : ℕ, p.Prime ∧ (102 - 1) * 102 < p ∧ p < 102 * 102 :=
  ⟨10303, by norm_num, by norm_num, by norm_num⟩
private theorem exists_103 : ∃ p : ℕ, p.Prime ∧ (103 - 1) * 103 < p ∧ p < 103 * 103 :=
  ⟨10513, by norm_num, by norm_num, by norm_num⟩
private theorem exists_104 : ∃ p : ℕ, p.Prime ∧ (104 - 1) * 104 < p ∧ p < 104 * 104 :=
  ⟨10723, by norm_num, by norm_num, by norm_num⟩
private theorem exists_105 : ∃ p : ℕ, p.Prime ∧ (105 - 1) * 105 < p ∧ p < 105 * 105 :=
  ⟨10937, by norm_num, by norm_num, by norm_num⟩
private theorem exists_106 : ∃ p : ℕ, p.Prime ∧ (106 - 1) * 106 < p ∧ p < 106 * 106 :=
  ⟨11131, by norm_num, by norm_num, by norm_num⟩
private theorem exists_107 : ∃ p : ℕ, p.Prime ∧ (107 - 1) * 107 < p ∧ p < 107 * 107 :=
  ⟨11351, by norm_num, by norm_num, by norm_num⟩
private theorem exists_108 : ∃ p : ℕ, p.Prime ∧ (108 - 1) * 108 < p ∧ p < 108 * 108 :=
  ⟨11579, by norm_num, by norm_num, by norm_num⟩
private theorem exists_109 : ∃ p : ℕ, p.Prime ∧ (109 - 1) * 109 < p ∧ p < 109 * 109 :=
  ⟨11777, by norm_num, by norm_num, by norm_num⟩
private theorem exists_110 : ∃ p : ℕ, p.Prime ∧ (110 - 1) * 110 < p ∧ p < 110 * 110 :=
  ⟨12007, by norm_num, by norm_num, by norm_num⟩
private theorem exists_111 : ∃ p : ℕ, p.Prime ∧ (111 - 1) * 111 < p ∧ p < 111 * 111 :=
  ⟨12211, by norm_num, by norm_num, by norm_num⟩
private theorem exists_112 : ∃ p : ℕ, p.Prime ∧ (112 - 1) * 112 < p ∧ p < 112 * 112 :=
  ⟨12433, by norm_num, by norm_num, by norm_num⟩
private theorem exists_113 : ∃ p : ℕ, p.Prime ∧ (113 - 1) * 113 < p ∧ p < 113 * 113 :=
  ⟨12659, by norm_num, by norm_num, by norm_num⟩
private theorem exists_114 : ∃ p : ℕ, p.Prime ∧ (114 - 1) * 114 < p ∧ p < 114 * 114 :=
  ⟨12889, by norm_num, by norm_num, by norm_num⟩
private theorem exists_115 : ∃ p : ℕ, p.Prime ∧ (115 - 1) * 115 < p ∧ p < 115 * 115 :=
  ⟨13121, by norm_num, by norm_num, by norm_num⟩
private theorem exists_116 : ∃ p : ℕ, p.Prime ∧ (116 - 1) * 116 < p ∧ p < 116 * 116 :=
  ⟨13367, by norm_num, by norm_num, by norm_num⟩
private theorem exists_117 : ∃ p : ℕ, p.Prime ∧ (117 - 1) * 117 < p ∧ p < 117 * 117 :=
  ⟨13577, by norm_num, by norm_num, by norm_num⟩
private theorem exists_118 : ∃ p : ℕ, p.Prime ∧ (118 - 1) * 118 < p ∧ p < 118 * 118 :=
  ⟨13807, by norm_num, by norm_num, by norm_num⟩
private theorem exists_119 : ∃ p : ℕ, p.Prime ∧ (119 - 1) * 119 < p ∧ p < 119 * 119 :=
  ⟨14051, by norm_num, by norm_num, by norm_num⟩
private theorem exists_120 : ∃ p : ℕ, p.Prime ∧ (120 - 1) * 120 < p ∧ p < 120 * 120 :=
  ⟨14281, by norm_num, by norm_num, by norm_num⟩
private theorem exists_121 : ∃ p : ℕ, p.Prime ∧ (121 - 1) * 121 < p ∧ p < 121 * 121 :=
  ⟨14533, by norm_num, by norm_num, by norm_num⟩
private theorem exists_122 : ∃ p : ℕ, p.Prime ∧ (122 - 1) * 122 < p ∧ p < 122 * 122 :=
  ⟨14767, by norm_num, by norm_num, by norm_num⟩
private theorem exists_123 : ∃ p : ℕ, p.Prime ∧ (123 - 1) * 123 < p ∧ p < 123 * 123 :=
  ⟨15013, by norm_num, by norm_num, by norm_num⟩
private theorem exists_124 : ∃ p : ℕ, p.Prime ∧ (124 - 1) * 124 < p ∧ p < 124 * 124 :=
  ⟨15259, by norm_num, by norm_num, by norm_num⟩
private theorem exists_125 : ∃ p : ℕ, p.Prime ∧ (125 - 1) * 125 < p ∧ p < 125 * 125 :=
  ⟨15511, by norm_num, by norm_num, by norm_num⟩
private theorem exists_126 : ∃ p : ℕ, p.Prime ∧ (126 - 1) * 126 < p ∧ p < 126 * 126 :=
  ⟨15761, by norm_num, by norm_num, by norm_num⟩
private theorem exists_127 : ∃ p : ℕ, p.Prime ∧ (127 - 1) * 127 < p ∧ p < 127 * 127 :=
  ⟨16007, by norm_num, by norm_num, by norm_num⟩
private theorem exists_128 : ∃ p : ℕ, p.Prime ∧ (128 - 1) * 128 < p ∧ p < 128 * 128 :=
  ⟨16267, by norm_num, by norm_num, by norm_num⟩
private theorem exists_129 : ∃ p : ℕ, p.Prime ∧ (129 - 1) * 129 < p ∧ p < 129 * 129 :=
  ⟨16519, by norm_num, by norm_num, by norm_num⟩
private theorem exists_130 : ∃ p : ℕ, p.Prime ∧ (130 - 1) * 130 < p ∧ p < 130 * 130 :=
  ⟨16787, by norm_num, by norm_num, by norm_num⟩
private theorem exists_131 : ∃ p : ℕ, p.Prime ∧ (131 - 1) * 131 < p ∧ p < 131 * 131 :=
  ⟨17033, by norm_num, by norm_num, by norm_num⟩
private theorem exists_132 : ∃ p : ℕ, p.Prime ∧ (132 - 1) * 132 < p ∧ p < 132 * 132 :=
  ⟨17293, by norm_num, by norm_num, by norm_num⟩
private theorem exists_133 : ∃ p : ℕ, p.Prime ∧ (133 - 1) * 133 < p ∧ p < 133 * 133 :=
  ⟨17569, by norm_num, by norm_num, by norm_num⟩
private theorem exists_134 : ∃ p : ℕ, p.Prime ∧ (134 - 1) * 134 < p ∧ p < 134 * 134 :=
  ⟨17827, by norm_num, by norm_num, by norm_num⟩
private theorem exists_135 : ∃ p : ℕ, p.Prime ∧ (135 - 1) * 135 < p ∧ p < 135 * 135 :=
  ⟨18097, by norm_num, by norm_num, by norm_num⟩
private theorem exists_136 : ∃ p : ℕ, p.Prime ∧ (136 - 1) * 136 < p ∧ p < 136 * 136 :=
  ⟨18367, by norm_num, by norm_num, by norm_num⟩
private theorem exists_137 : ∃ p : ℕ, p.Prime ∧ (137 - 1) * 137 < p ∧ p < 137 * 137 :=
  ⟨18637, by norm_num, by norm_num, by norm_num⟩
private theorem exists_138 : ∃ p : ℕ, p.Prime ∧ (138 - 1) * 138 < p ∧ p < 138 * 138 :=
  ⟨18911, by norm_num, by norm_num, by norm_num⟩
private theorem exists_139 : ∃ p : ℕ, p.Prime ∧ (139 - 1) * 139 < p ∧ p < 139 * 139 :=
  ⟨19183, by norm_num, by norm_num, by norm_num⟩
private theorem exists_140 : ∃ p : ℕ, p.Prime ∧ (140 - 1) * 140 < p ∧ p < 140 * 140 :=
  ⟨19463, by norm_num, by norm_num, by norm_num⟩
private theorem exists_141 : ∃ p : ℕ, p.Prime ∧ (141 - 1) * 141 < p ∧ p < 141 * 141 :=
  ⟨19751, by norm_num, by norm_num, by norm_num⟩
private theorem exists_142 : ∃ p : ℕ, p.Prime ∧ (142 - 1) * 142 < p ∧ p < 142 * 142 :=
  ⟨20023, by norm_num, by norm_num, by norm_num⟩
private theorem exists_143 : ∃ p : ℕ, p.Prime ∧ (143 - 1) * 143 < p ∧ p < 143 * 143 :=
  ⟨20323, by norm_num, by norm_num, by norm_num⟩
private theorem exists_144 : ∃ p : ℕ, p.Prime ∧ (144 - 1) * 144 < p ∧ p < 144 * 144 :=
  ⟨20593, by norm_num, by norm_num, by norm_num⟩
private theorem exists_145 : ∃ p : ℕ, p.Prime ∧ (145 - 1) * 145 < p ∧ p < 145 * 145 :=
  ⟨20887, by norm_num, by norm_num, by norm_num⟩
private theorem exists_146 : ∃ p : ℕ, p.Prime ∧ (146 - 1) * 146 < p ∧ p < 146 * 146 :=
  ⟨21179, by norm_num, by norm_num, by norm_num⟩
private theorem exists_147 : ∃ p : ℕ, p.Prime ∧ (147 - 1) * 147 < p ∧ p < 147 * 147 :=
  ⟨21467, by norm_num, by norm_num, by norm_num⟩
private theorem exists_148 : ∃ p : ℕ, p.Prime ∧ (148 - 1) * 148 < p ∧ p < 148 * 148 :=
  ⟨21757, by norm_num, by norm_num, by norm_num⟩
private theorem exists_149 : ∃ p : ℕ, p.Prime ∧ (149 - 1) * 149 < p ∧ p < 149 * 149 :=
  ⟨22063, by norm_num, by norm_num, by norm_num⟩
private theorem exists_150 : ∃ p : ℕ, p.Prime ∧ (150 - 1) * 150 < p ∧ p < 150 * 150 :=
  ⟨22367, by norm_num, by norm_num, by norm_num⟩
private theorem exists_151 : ∃ p : ℕ, p.Prime ∧ (151 - 1) * 151 < p ∧ p < 151 * 151 :=
  ⟨22651, by norm_num, by norm_num, by norm_num⟩
private theorem exists_152 : ∃ p : ℕ, p.Prime ∧ (152 - 1) * 152 < p ∧ p < 152 * 152 :=
  ⟨22961, by norm_num, by norm_num, by norm_num⟩
private theorem exists_153 : ∃ p : ℕ, p.Prime ∧ (153 - 1) * 153 < p ∧ p < 153 * 153 :=
  ⟨23269, by norm_num, by norm_num, by norm_num⟩
private theorem exists_154 : ∃ p : ℕ, p.Prime ∧ (154 - 1) * 154 < p ∧ p < 154 * 154 :=
  ⟨23563, by norm_num, by norm_num, by norm_num⟩
private theorem exists_155 : ∃ p : ℕ, p.Prime ∧ (155 - 1) * 155 < p ∧ p < 155 * 155 :=
  ⟨23873, by norm_num, by norm_num, by norm_num⟩
private theorem exists_156 : ∃ p : ℕ, p.Prime ∧ (156 - 1) * 156 < p ∧ p < 156 * 156 :=
  ⟨24181, by norm_num, by norm_num, by norm_num⟩
private theorem exists_157 : ∃ p : ℕ, p.Prime ∧ (157 - 1) * 157 < p ∧ p < 157 * 157 :=
  ⟨24499, by norm_num, by norm_num, by norm_num⟩
private theorem exists_158 : ∃ p : ℕ, p.Prime ∧ (158 - 1) * 158 < p ∧ p < 158 * 158 :=
  ⟨24809, by norm_num, by norm_num, by norm_num⟩
private theorem exists_159 : ∃ p : ℕ, p.Prime ∧ (159 - 1) * 159 < p ∧ p < 159 * 159 :=
  ⟨25127, by norm_num, by norm_num, by norm_num⟩
private theorem exists_160 : ∃ p : ℕ, p.Prime ∧ (160 - 1) * 160 < p ∧ p < 160 * 160 :=
  ⟨25447, by norm_num, by norm_num, by norm_num⟩
private theorem exists_161 : ∃ p : ℕ, p.Prime ∧ (161 - 1) * 161 < p ∧ p < 161 * 161 :=
  ⟨25763, by norm_num, by norm_num, by norm_num⟩
private theorem exists_162 : ∃ p : ℕ, p.Prime ∧ (162 - 1) * 162 < p ∧ p < 162 * 162 :=
  ⟨26083, by norm_num, by norm_num, by norm_num⟩
private theorem exists_163 : ∃ p : ℕ, p.Prime ∧ (163 - 1) * 163 < p ∧ p < 163 * 163 :=
  ⟨26407, by norm_num, by norm_num, by norm_num⟩
private theorem exists_164 : ∃ p : ℕ, p.Prime ∧ (164 - 1) * 164 < p ∧ p < 164 * 164 :=
  ⟨26737, by norm_num, by norm_num, by norm_num⟩
private theorem exists_165 : ∃ p : ℕ, p.Prime ∧ (165 - 1) * 165 < p ∧ p < 165 * 165 :=
  ⟨27061, by norm_num, by norm_num, by norm_num⟩
private theorem exists_166 : ∃ p : ℕ, p.Prime ∧ (166 - 1) * 166 < p ∧ p < 166 * 166 :=
  ⟨27397, by norm_num, by norm_num, by norm_num⟩
private theorem exists_167 : ∃ p : ℕ, p.Prime ∧ (167 - 1) * 167 < p ∧ p < 167 * 167 :=
  ⟨27733, by norm_num, by norm_num, by norm_num⟩
private theorem exists_168 : ∃ p : ℕ, p.Prime ∧ (168 - 1) * 168 < p ∧ p < 168 * 168 :=
  ⟨28057, by norm_num, by norm_num, by norm_num⟩
private theorem exists_169 : ∃ p : ℕ, p.Prime ∧ (169 - 1) * 169 < p ∧ p < 169 * 169 :=
  ⟨28393, by norm_num, by norm_num, by norm_num⟩
private theorem exists_170 : ∃ p : ℕ, p.Prime ∧ (170 - 1) * 170 < p ∧ p < 170 * 170 :=
  ⟨28751, by norm_num, by norm_num, by norm_num⟩
private theorem exists_171 : ∃ p : ℕ, p.Prime ∧ (171 - 1) * 171 < p ∧ p < 171 * 171 :=
  ⟨29077, by norm_num, by norm_num, by norm_num⟩
private theorem exists_172 : ∃ p : ℕ, p.Prime ∧ (172 - 1) * 172 < p ∧ p < 172 * 172 :=
  ⟨29423, by norm_num, by norm_num, by norm_num⟩
private theorem exists_173 : ∃ p : ℕ, p.Prime ∧ (173 - 1) * 173 < p ∧ p < 173 * 173 :=
  ⟨29759, by norm_num, by norm_num, by norm_num⟩
private theorem exists_174 : ∃ p : ℕ, p.Prime ∧ (174 - 1) * 174 < p ∧ p < 174 * 174 :=
  ⟨30103, by norm_num, by norm_num, by norm_num⟩
private theorem exists_175 : ∃ p : ℕ, p.Prime ∧ (175 - 1) * 175 < p ∧ p < 175 * 175 :=
  ⟨30467, by norm_num, by norm_num, by norm_num⟩
private theorem exists_176 : ∃ p : ℕ, p.Prime ∧ (176 - 1) * 176 < p ∧ p < 176 * 176 :=
  ⟨30803, by norm_num, by norm_num, by norm_num⟩
private theorem exists_177 : ∃ p : ℕ, p.Prime ∧ (177 - 1) * 177 < p ∧ p < 177 * 177 :=
  ⟨31153, by norm_num, by norm_num, by norm_num⟩
private theorem exists_178 : ∃ p : ℕ, p.Prime ∧ (178 - 1) * 178 < p ∧ p < 178 * 178 :=
  ⟨31511, by norm_num, by norm_num, by norm_num⟩
private theorem exists_179 : ∃ p : ℕ, p.Prime ∧ (179 - 1) * 179 < p ∧ p < 179 * 179 :=
  ⟨31873, by norm_num, by norm_num, by norm_num⟩
private theorem exists_180 : ∃ p : ℕ, p.Prime ∧ (180 - 1) * 180 < p ∧ p < 180 * 180 :=
  ⟨32233, by norm_num, by norm_num, by norm_num⟩
private theorem exists_181 : ∃ p : ℕ, p.Prime ∧ (181 - 1) * 181 < p ∧ p < 181 * 181 :=
  ⟨32587, by norm_num, by norm_num, by norm_num⟩
private theorem exists_182 : ∃ p : ℕ, p.Prime ∧ (182 - 1) * 182 < p ∧ p < 182 * 182 :=
  ⟨32957, by norm_num, by norm_num, by norm_num⟩
private theorem exists_183 : ∃ p : ℕ, p.Prime ∧ (183 - 1) * 183 < p ∧ p < 183 * 183 :=
  ⟨33311, by norm_num, by norm_num, by norm_num⟩
private theorem exists_184 : ∃ p : ℕ, p.Prime ∧ (184 - 1) * 184 < p ∧ p < 184 * 184 :=
  ⟨33679, by norm_num, by norm_num, by norm_num⟩
private theorem exists_185 : ∃ p : ℕ, p.Prime ∧ (185 - 1) * 185 < p ∧ p < 185 * 185 :=
  ⟨34057, by norm_num, by norm_num, by norm_num⟩
private theorem exists_186 : ∃ p : ℕ, p.Prime ∧ (186 - 1) * 186 < p ∧ p < 186 * 186 :=
  ⟨34421, by norm_num, by norm_num, by norm_num⟩
private theorem exists_187 : ∃ p : ℕ, p.Prime ∧ (187 - 1) * 187 < p ∧ p < 187 * 187 :=
  ⟨34807, by norm_num, by norm_num, by norm_num⟩
private theorem exists_188 : ∃ p : ℕ, p.Prime ∧ (188 - 1) * 188 < p ∧ p < 188 * 188 :=
  ⟨35159, by norm_num, by norm_num, by norm_num⟩
private theorem exists_189 : ∃ p : ℕ, p.Prime ∧ (189 - 1) * 189 < p ∧ p < 189 * 189 :=
  ⟨35533, by norm_num, by norm_num, by norm_num⟩
private theorem exists_190 : ∃ p : ℕ, p.Prime ∧ (190 - 1) * 190 < p ∧ p < 190 * 190 :=
  ⟨35911, by norm_num, by norm_num, by norm_num⟩
private theorem exists_191 : ∃ p : ℕ, p.Prime ∧ (191 - 1) * 191 < p ∧ p < 191 * 191 :=
  ⟨36293, by norm_num, by norm_num, by norm_num⟩
private theorem exists_192 : ∃ p : ℕ, p.Prime ∧ (192 - 1) * 192 < p ∧ p < 192 * 192 :=
  ⟨36677, by norm_num, by norm_num, by norm_num⟩
private theorem exists_193 : ∃ p : ℕ, p.Prime ∧ (193 - 1) * 193 < p ∧ p < 193 * 193 :=
  ⟨37057, by norm_num, by norm_num, by norm_num⟩
private theorem exists_194 : ∃ p : ℕ, p.Prime ∧ (194 - 1) * 194 < p ∧ p < 194 * 194 :=
  ⟨37447, by norm_num, by norm_num, by norm_num⟩
private theorem exists_195 : ∃ p : ℕ, p.Prime ∧ (195 - 1) * 195 < p ∧ p < 195 * 195 :=
  ⟨37831, by norm_num, by norm_num, by norm_num⟩
private theorem exists_196 : ∃ p : ℕ, p.Prime ∧ (196 - 1) * 196 < p ∧ p < 196 * 196 :=
  ⟨38231, by norm_num, by norm_num, by norm_num⟩
private theorem exists_197 : ∃ p : ℕ, p.Prime ∧ (197 - 1) * 197 < p ∧ p < 197 * 197 :=
  ⟨38629, by norm_num, by norm_num, by norm_num⟩
private theorem exists_198 : ∃ p : ℕ, p.Prime ∧ (198 - 1) * 198 < p ∧ p < 198 * 198 :=
  ⟨39019, by norm_num, by norm_num, by norm_num⟩
private theorem exists_199 : ∃ p : ℕ, p.Prime ∧ (199 - 1) * 199 < p ∧ p < 199 * 199 :=
  ⟨39409, by norm_num, by norm_num, by norm_num⟩
private theorem exists_200 : ∃ p : ℕ, p.Prime ∧ (200 - 1) * 200 < p ∧ p < 200 * 200 :=
  ⟨39821, by norm_num, by norm_num, by norm_num⟩
private theorem exists_201 : ∃ p : ℕ, p.Prime ∧ (201 - 1) * 201 < p ∧ p < 201 * 201 :=
  ⟨40213, by norm_num, by norm_num, by norm_num⟩
private theorem exists_202 : ∃ p : ℕ, p.Prime ∧ (202 - 1) * 202 < p ∧ p < 202 * 202 :=
  ⟨40609, by norm_num, by norm_num, by norm_num⟩
private theorem exists_203 : ∃ p : ℕ, p.Prime ∧ (203 - 1) * 203 < p ∧ p < 203 * 203 :=
  ⟨41011, by norm_num, by norm_num, by norm_num⟩
private theorem exists_204 : ∃ p : ℕ, p.Prime ∧ (204 - 1) * 204 < p ∧ p < 204 * 204 :=
  ⟨41413, by norm_num, by norm_num, by norm_num⟩
private theorem exists_205 : ∃ p : ℕ, p.Prime ∧ (205 - 1) * 205 < p ∧ p < 205 * 205 :=
  ⟨41843, by norm_num, by norm_num, by norm_num⟩
private theorem exists_206 : ∃ p : ℕ, p.Prime ∧ (206 - 1) * 206 < p ∧ p < 206 * 206 :=
  ⟨42239, by norm_num, by norm_num, by norm_num⟩
private theorem exists_207 : ∃ p : ℕ, p.Prime ∧ (207 - 1) * 207 < p ∧ p < 207 * 207 :=
  ⟨42643, by norm_num, by norm_num, by norm_num⟩
private theorem exists_208 : ∃ p : ℕ, p.Prime ∧ (208 - 1) * 208 < p ∧ p < 208 * 208 :=
  ⟨43063, by norm_num, by norm_num, by norm_num⟩
private theorem exists_209 : ∃ p : ℕ, p.Prime ∧ (209 - 1) * 209 < p ∧ p < 209 * 209 :=
  ⟨43481, by norm_num, by norm_num, by norm_num⟩
private theorem exists_210 : ∃ p : ℕ, p.Prime ∧ (210 - 1) * 210 < p ∧ p < 210 * 210 :=
  ⟨43891, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_61_80 (m : ℕ) (hlo : 61 ≤ m) (hhi : m ≤ 80) :
    ∃ p : ℕ, p.Prime ∧ (m - 1) * m < p ∧ p < m * m := by
  interval_cases m
  · exact exists_61
  · exact exists_62
  · exact exists_63
  · exact exists_64
  · exact exists_65
  · exact exists_66
  · exact exists_67
  · exact exists_68
  · exact exists_69
  · exact exists_70
  · exact exists_71
  · exact exists_72
  · exact exists_73
  · exact exists_74
  · exact exists_75
  · exact exists_76
  · exact exists_77
  · exact exists_78
  · exact exists_79
  · exact exists_80
private theorem exists_block_81_100 (m : ℕ) (hlo : 81 ≤ m) (hhi : m ≤ 100) :
    ∃ p : ℕ, p.Prime ∧ (m - 1) * m < p ∧ p < m * m := by
  interval_cases m
  · exact exists_81
  · exact exists_82
  · exact exists_83
  · exact exists_84
  · exact exists_85
  · exact exists_86
  · exact exists_87
  · exact exists_88
  · exact exists_89
  · exact exists_90
  · exact exists_91
  · exact exists_92
  · exact exists_93
  · exact exists_94
  · exact exists_95
  · exact exists_96
  · exact exists_97
  · exact exists_98
  · exact exists_99
  · exact exists_100
private theorem exists_block_101_120 (m : ℕ) (hlo : 101 ≤ m) (hhi : m ≤ 120) :
    ∃ p : ℕ, p.Prime ∧ (m - 1) * m < p ∧ p < m * m := by
  interval_cases m
  · exact exists_101
  · exact exists_102
  · exact exists_103
  · exact exists_104
  · exact exists_105
  · exact exists_106
  · exact exists_107
  · exact exists_108
  · exact exists_109
  · exact exists_110
  · exact exists_111
  · exact exists_112
  · exact exists_113
  · exact exists_114
  · exact exists_115
  · exact exists_116
  · exact exists_117
  · exact exists_118
  · exact exists_119
  · exact exists_120
private theorem exists_block_121_140 (m : ℕ) (hlo : 121 ≤ m) (hhi : m ≤ 140) :
    ∃ p : ℕ, p.Prime ∧ (m - 1) * m < p ∧ p < m * m := by
  interval_cases m
  · exact exists_121
  · exact exists_122
  · exact exists_123
  · exact exists_124
  · exact exists_125
  · exact exists_126
  · exact exists_127
  · exact exists_128
  · exact exists_129
  · exact exists_130
  · exact exists_131
  · exact exists_132
  · exact exists_133
  · exact exists_134
  · exact exists_135
  · exact exists_136
  · exact exists_137
  · exact exists_138
  · exact exists_139
  · exact exists_140
private theorem exists_block_141_160 (m : ℕ) (hlo : 141 ≤ m) (hhi : m ≤ 160) :
    ∃ p : ℕ, p.Prime ∧ (m - 1) * m < p ∧ p < m * m := by
  interval_cases m
  · exact exists_141
  · exact exists_142
  · exact exists_143
  · exact exists_144
  · exact exists_145
  · exact exists_146
  · exact exists_147
  · exact exists_148
  · exact exists_149
  · exact exists_150
  · exact exists_151
  · exact exists_152
  · exact exists_153
  · exact exists_154
  · exact exists_155
  · exact exists_156
  · exact exists_157
  · exact exists_158
  · exact exists_159
  · exact exists_160
private theorem exists_block_161_180 (m : ℕ) (hlo : 161 ≤ m) (hhi : m ≤ 180) :
    ∃ p : ℕ, p.Prime ∧ (m - 1) * m < p ∧ p < m * m := by
  interval_cases m
  · exact exists_161
  · exact exists_162
  · exact exists_163
  · exact exists_164
  · exact exists_165
  · exact exists_166
  · exact exists_167
  · exact exists_168
  · exact exists_169
  · exact exists_170
  · exact exists_171
  · exact exists_172
  · exact exists_173
  · exact exists_174
  · exact exists_175
  · exact exists_176
  · exact exists_177
  · exact exists_178
  · exact exists_179
  · exact exists_180
private theorem exists_block_181_200 (m : ℕ) (hlo : 181 ≤ m) (hhi : m ≤ 200) :
    ∃ p : ℕ, p.Prime ∧ (m - 1) * m < p ∧ p < m * m := by
  interval_cases m
  · exact exists_181
  · exact exists_182
  · exact exists_183
  · exact exists_184
  · exact exists_185
  · exact exists_186
  · exact exists_187
  · exact exists_188
  · exact exists_189
  · exact exists_190
  · exact exists_191
  · exact exists_192
  · exact exists_193
  · exact exists_194
  · exact exists_195
  · exact exists_196
  · exact exists_197
  · exact exists_198
  · exact exists_199
  · exact exists_200
private theorem exists_block_201_210 (m : ℕ) (hlo : 201 ≤ m) (hhi : m ≤ 210) :
    ∃ p : ℕ, p.Prime ∧ (m - 1) * m < p ∧ p < m * m := by
  interval_cases m
  · exact exists_201
  · exact exists_202
  · exact exists_203
  · exact exists_204
  · exact exists_205
  · exact exists_206
  · exact exists_207
  · exact exists_208
  · exact exists_209
  · exact exists_210

private theorem exists_of_range (m : ℕ) (hn : 60 < m) (hN : m ≤ 210) :
    ∃ p : ℕ, p.Prime ∧ (m - 1) * m < p ∧ p < m * m := by
  rcases Nat.lt_or_ge m 81 with h81 | h81
  · exact exists_block_61_80 m (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h81)
  rcases Nat.lt_or_ge m 101 with h101 | h101
  · exact exists_block_81_100 m h81 (Nat.lt_succ_iff.mp h101)
  rcases Nat.lt_or_ge m 121 with h121 | h121
  · exact exists_block_101_120 m h101 (Nat.lt_succ_iff.mp h121)
  rcases Nat.lt_or_ge m 141 with h141 | h141
  · exact exists_block_121_140 m h121 (Nat.lt_succ_iff.mp h141)
  rcases Nat.lt_or_ge m 161 with h161 | h161
  · exact exists_block_141_160 m h141 (Nat.lt_succ_iff.mp h161)
  rcases Nat.lt_or_ge m 181 with h181 | h181
  · exact exists_block_161_180 m h161 (Nat.lt_succ_iff.mp h181)
  rcases Nat.lt_or_ge m 201 with h201 | h201
  · exact exists_block_181_200 m h181 (Nat.lt_succ_iff.mp h201)
  exact exists_block_201_210 m h201 hN

def H1 : Prop :=
  ∀ m : ℕ, 60 < m → m ≤ 210 → ∃ p : ℕ, p.Prime ∧ (m - 1) * m < p ∧ p < m * m

def H2 : Prop :=
  ∀ m : ℕ, 210 < m → ∃ p : ℕ, p.Prime ∧ (m - 1) * m < p ∧ p < m * m

theorem H1_holds : H1 := by
  intro m hn hN
  exact exists_of_range m hn hN

theorem main : H1 → H2 → OMA.R_oeis_a083382_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 m hm
  rcases Nat.lt_or_ge 210 m with h | h
  · exact h2 m h
  · exact h1 m hm h

end OMA.R_oeis_a083382_R1_H2_R1_H2_R1_H1_R1
