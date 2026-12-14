import OMAReductions.R_oeis_a082467_R1_H2_R1_H2_R1
import Mathlib

/-
Every prime n with 1153 < n <= 1250 and 2n - 3 composite has n plus or minus 6t prime.
The leftover is every such prime n > 1250.
-/

namespace OMA.R_oeis_a082467_R1_H2_R1_H2_R1_H2_R1

private theorem at_1154 (hp : Nat.Prime 1154) (hq : ¬ Nat.Prime (2 * 1154 - 3)) :
    ∃ t : ℕ, 0 < t ∧ 6 * t < 1154 ∧ Nat.Prime (1154 - 6 * t) ∧ Nat.Prime (1154 + 6 * t) :=
  absurd hp (by norm_num)

private theorem at_1155 (hp : Nat.Prime 1155) (hq : ¬ Nat.Prime (2 * 1155 - 3)) :
    ∃ t : ℕ, 0 < t ∧ 6 * t < 1155 ∧ Nat.Prime (1155 - 6 * t) ∧ Nat.Prime (1155 + 6 * t) :=
  absurd hp (by norm_num)

private theorem at_1156 (hp : Nat.Prime 1156) (hq : ¬ Nat.Prime (2 * 1156 - 3)) :
    ∃ t : ℕ, 0 < t ∧ 6 * t < 1156 ∧ Nat.Prime (1156 - 6 * t) ∧ Nat.Prime (1156 + 6 * t) :=
  absurd hp (by norm_num)

private theorem at_1157 (hp : Nat.Prime 1157) (hq : ¬ Nat.Prime (2 * 1157 - 3)) :
    ∃ t : ℕ, 0 < t ∧ 6 * t < 1157 ∧ Nat.Prime (1157 - 6 * t) ∧ Nat.Prime (1157 + 6 * t) :=
  absurd hp (by norm_num)

private theorem at_1158 (hp : Nat.Prime 1158) (hq : ¬ Nat.Prime (2 * 1158 - 3)) :
    ∃ t : ℕ, 0 < t ∧ 6 * t < 1158 ∧ Nat.Prime (1158 - 6 * t) ∧ Nat.Prime (1158 + 6 * t) :=
  absurd hp (by norm_num)

private theorem at_1159 (hp : Nat.Prime 1159) (hq : ¬ Nat.Prime (2 * 1159 - 3)) :
    ∃ t : ℕ, 0 < t ∧ 6 * t < 1159 ∧ Nat.Prime (1159 - 6 * t) ∧ Nat.Prime (1159 + 6 * t) :=
  absurd hp (by norm_num)

private theorem at_1160 (hp : Nat.Prime 1160) (hq : ¬ Nat.Prime (2 * 1160 - 3)) :
    ∃ t : ℕ, 0 < t ∧ 6 * t < 1160 ∧ Nat.Prime (1160 - 6 * t) ∧ Nat.Prime (1160 + 6 * t) :=
  absurd hp (by norm_num)

private theorem at_1161 (hp : Nat.Prime 1161) (hq : ¬ Nat.Prime (2 * 1161 - 3)) :
    ∃ t : ℕ, 0 < t ∧ 6 * t < 1161 ∧ Nat.Prime (1161 - 6 * t) ∧ Nat.Prime (1161 + 6 * t) :=
  absurd hp (by norm_num)

private theorem at_1162 (hp : Nat.Prime 1162) (hq : ¬ Nat.Prime (2 * 1162 - 3)) :
    ∃ t : ℕ, 0 < t ∧ 6 * t < 1162 ∧ Nat.Prime (1162 - 6 * t) ∧ Nat.Prime (1162 + 6 * t) :=
  absurd hp (by norm_num)

private theorem at_1163 (_hp : Nat.Prime 1163) (_hq : ¬ Nat.Prime (2 * 1163 - 3)) :
    ∃ t : ℕ, 0 < t ∧ 6 * t < 1163 ∧ Nat.Prime (1163 - 6 * t) ∧ Nat.Prime (1163 + 6 * t) :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_1164 (hp : Nat.Prime 1164) (hq : ¬ Nat.Prime (2 * 1164 - 3)) :
    ∃ t : ℕ, 0 < t ∧ 6 * t < 1164 ∧ Nat.Prime (1164 - 6 * t) ∧ Nat.Prime (1164 + 6 * t) :=
  absurd hp (by norm_num)

private theorem at_1165 (hp : Nat.Prime 1165) (hq : ¬ Nat.Prime (2 * 1165 - 3)) :
    ∃ t : ℕ, 0 < t ∧ 6 * t < 1165 ∧ Nat.Prime (1165 - 6 * t) ∧ Nat.Prime (1165 + 6 * t) :=
  absurd hp (by norm_num)

private theorem at_1166 (hp : Nat.Prime 1166) (hq : ¬ Nat.Prime (2 * 1166 - 3)) :
    ∃ t : ℕ, 0 < t ∧ 6 * t < 1166 ∧ Nat.Prime (1166 - 6 * t) ∧ Nat.Prime (1166 + 6 * t) :=
  absurd hp (by norm_num)

private theorem at_1167 (hp : Nat.Prime 1167) (hq : ¬ Nat.Prime (2 * 1167 - 3)) :
    ∃ t : ℕ, 0 < t ∧ 6 * t < 1167 ∧ Nat.Prime (1167 - 6 * t) ∧ Nat.Prime (1167 + 6 * t) :=
  absurd hp (by norm_num)

private theorem at_1168 (hp : Nat.Prime 1168) (hq : ¬ Nat.Prime (2 * 1168 - 3)) :
    ∃ t : ℕ, 0 < t ∧ 6 * t < 1168 ∧ Nat.Prime (1168 - 6 * t) ∧ Nat.Prime (1168 + 6 * t) :=
  absurd hp (by norm_num)

private theorem at_1169 (hp : Nat.Prime 1169) (hq : ¬ Nat.Prime (2 * 1169 - 3)) :
    ∃ t : ℕ, 0 < t ∧ 6 * t < 1169 ∧ Nat.Prime (1169 - 6 * t) ∧ Nat.Prime (1169 + 6 * t) :=
  absurd hp (by norm_num)

private theorem at_1170 (hp : Nat.Prime 1170) (hq : ¬ Nat.Prime (2 * 1170 - 3)) :
    ∃ t : ℕ, 0 < t ∧ 6 * t < 1170 ∧ Nat.Prime (1170 - 6 * t) ∧ Nat.Prime (1170 + 6 * t) :=
  absurd hp (by norm_num)

private theorem at_1171 (hp : Nat.Prime 1171) (hq : ¬ Nat.Prime (2 * 1171 - 3)) :
    ∃ t : ℕ, 0 < t ∧ 6 * t < 1171 ∧ Nat.Prime (1171 - 6 * t) ∧ Nat.Prime (1171 + 6 * t) :=
  absurd hq (by norm_num)

private theorem at_1172 (hp : Nat.Prime 1172) (hq : ¬ Nat.Prime (2 * 1172 - 3)) :
    ∃ t : ℕ, 0 < t ∧ 6 * t < 1172 ∧ Nat.Prime (1172 - 6 * t) ∧ Nat.Prime (1172 + 6 * t) :=
  absurd hp (by norm_num)

private theorem at_1173 (hp : Nat.Prime 1173) (hq : ¬ Nat.Prime (2 * 1173 - 3)) :
    ∃ t : ℕ, 0 < t ∧ 6 * t < 1173 ∧ Nat.Prime (1173 - 6 * t) ∧ Nat.Prime (1173 + 6 * t) :=
  absurd hp (by norm_num)

private theorem at_1174 (hp : Nat.Prime 1174) (hq : ¬ Nat.Prime (2 * 1174 - 3)) :
    ∃ t : ℕ, 0 < t ∧ 6 * t < 1174 ∧ Nat.Prime (1174 - 6 * t) ∧ Nat.Prime (1174 + 6 * t) :=
  absurd hp (by norm_num)

private theorem at_1175 (hp : Nat.Prime 1175) (hq : ¬ Nat.Prime (2 * 1175 - 3)) :
    ∃ t : ℕ, 0 < t ∧ 6 * t < 1175 ∧ Nat.Prime (1175 - 6 * t) ∧ Nat.Prime (1175 + 6 * t) :=
  absurd hp (by norm_num)

private theorem at_1176 (hp : Nat.Prime 1176) (hq : ¬ Nat.Prime (2 * 1176 - 3)) :
    ∃ t : ℕ, 0 < t ∧ 6 * t < 1176 ∧ Nat.Prime (1176 - 6 * t) ∧ Nat.Prime (1176 + 6 * t) :=
  absurd hp (by norm_num)

private theorem at_1177 (hp : Nat.Prime 1177) (hq : ¬ Nat.Prime (2 * 1177 - 3)) :
    ∃ t : ℕ, 0 < t ∧ 6 * t < 1177 ∧ Nat.Prime (1177 - 6 * t) ∧ Nat.Prime (1177 + 6 * t) :=
  absurd hp (by norm_num)

private theorem at_1178 (hp : Nat.Prime 1178) (hq : ¬ Nat.Prime (2 * 1178 - 3)) :
    ∃ t : ℕ, 0 < t ∧ 6 * t < 1178 ∧ Nat.Prime (1178 - 6 * t) ∧ Nat.Prime (1178 + 6 * t) :=
  absurd hp (by norm_num)

private theorem at_1179 (hp : Nat.Prime 1179) (hq : ¬ Nat.Prime (2 * 1179 - 3)) :
    ∃ t : ℕ, 0 < t ∧ 6 * t < 1179 ∧ Nat.Prime (1179 - 6 * t) ∧ Nat.Prime (1179 + 6 * t) :=
  absurd hp (by norm_num)

private theorem at_1180 (hp : Nat.Prime 1180) (hq : ¬ Nat.Prime (2 * 1180 - 3)) :
    ∃ t : ℕ, 0 < t ∧ 6 * t < 1180 ∧ Nat.Prime (1180 - 6 * t) ∧ Nat.Prime (1180 + 6 * t) :=
  absurd hp (by norm_num)

private theorem at_1181 (_hp : Nat.Prime 1181) (_hq : ¬ Nat.Prime (2 * 1181 - 3)) :
    ∃ t : ℕ, 0 < t ∧ 6 * t < 1181 ∧ Nat.Prime (1181 - 6 * t) ∧ Nat.Prime (1181 + 6 * t) :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_1182 (hp : Nat.Prime 1182) (hq : ¬ Nat.Prime (2 * 1182 - 3)) :
    ∃ t : ℕ, 0 < t ∧ 6 * t < 1182 ∧ Nat.Prime (1182 - 6 * t) ∧ Nat.Prime (1182 + 6 * t) :=
  absurd hp (by norm_num)

private theorem at_1183 (hp : Nat.Prime 1183) (hq : ¬ Nat.Prime (2 * 1183 - 3)) :
    ∃ t : ℕ, 0 < t ∧ 6 * t < 1183 ∧ Nat.Prime (1183 - 6 * t) ∧ Nat.Prime (1183 + 6 * t) :=
  absurd hp (by norm_num)

private theorem at_1184 (hp : Nat.Prime 1184) (hq : ¬ Nat.Prime (2 * 1184 - 3)) :
    ∃ t : ℕ, 0 < t ∧ 6 * t < 1184 ∧ Nat.Prime (1184 - 6 * t) ∧ Nat.Prime (1184 + 6 * t) :=
  absurd hp (by norm_num)

private theorem at_1185 (hp : Nat.Prime 1185) (hq : ¬ Nat.Prime (2 * 1185 - 3)) :
    ∃ t : ℕ, 0 < t ∧ 6 * t < 1185 ∧ Nat.Prime (1185 - 6 * t) ∧ Nat.Prime (1185 + 6 * t) :=
  absurd hp (by norm_num)

private theorem at_1186 (hp : Nat.Prime 1186) (hq : ¬ Nat.Prime (2 * 1186 - 3)) :
    ∃ t : ℕ, 0 < t ∧ 6 * t < 1186 ∧ Nat.Prime (1186 - 6 * t) ∧ Nat.Prime (1186 + 6 * t) :=
  absurd hp (by norm_num)

private theorem at_1187 (hp : Nat.Prime 1187) (hq : ¬ Nat.Prime (2 * 1187 - 3)) :
    ∃ t : ℕ, 0 < t ∧ 6 * t < 1187 ∧ Nat.Prime (1187 - 6 * t) ∧ Nat.Prime (1187 + 6 * t) :=
  absurd hq (by norm_num)

private theorem at_1188 (hp : Nat.Prime 1188) (hq : ¬ Nat.Prime (2 * 1188 - 3)) :
    ∃ t : ℕ, 0 < t ∧ 6 * t < 1188 ∧ Nat.Prime (1188 - 6 * t) ∧ Nat.Prime (1188 + 6 * t) :=
  absurd hp (by norm_num)

private theorem at_1189 (hp : Nat.Prime 1189) (hq : ¬ Nat.Prime (2 * 1189 - 3)) :
    ∃ t : ℕ, 0 < t ∧ 6 * t < 1189 ∧ Nat.Prime (1189 - 6 * t) ∧ Nat.Prime (1189 + 6 * t) :=
  absurd hp (by norm_num)

private theorem at_1190 (hp : Nat.Prime 1190) (hq : ¬ Nat.Prime (2 * 1190 - 3)) :
    ∃ t : ℕ, 0 < t ∧ 6 * t < 1190 ∧ Nat.Prime (1190 - 6 * t) ∧ Nat.Prime (1190 + 6 * t) :=
  absurd hp (by norm_num)

private theorem at_1191 (hp : Nat.Prime 1191) (hq : ¬ Nat.Prime (2 * 1191 - 3)) :
    ∃ t : ℕ, 0 < t ∧ 6 * t < 1191 ∧ Nat.Prime (1191 - 6 * t) ∧ Nat.Prime (1191 + 6 * t) :=
  absurd hp (by norm_num)

private theorem at_1192 (hp : Nat.Prime 1192) (hq : ¬ Nat.Prime (2 * 1192 - 3)) :
    ∃ t : ℕ, 0 < t ∧ 6 * t < 1192 ∧ Nat.Prime (1192 - 6 * t) ∧ Nat.Prime (1192 + 6 * t) :=
  absurd hp (by norm_num)

private theorem at_1193 (hp : Nat.Prime 1193) (hq : ¬ Nat.Prime (2 * 1193 - 3)) :
    ∃ t : ℕ, 0 < t ∧ 6 * t < 1193 ∧ Nat.Prime (1193 - 6 * t) ∧ Nat.Prime (1193 + 6 * t) :=
  absurd hq (by norm_num)

private theorem at_1194 (hp : Nat.Prime 1194) (hq : ¬ Nat.Prime (2 * 1194 - 3)) :
    ∃ t : ℕ, 0 < t ∧ 6 * t < 1194 ∧ Nat.Prime (1194 - 6 * t) ∧ Nat.Prime (1194 + 6 * t) :=
  absurd hp (by norm_num)

private theorem at_1195 (hp : Nat.Prime 1195) (hq : ¬ Nat.Prime (2 * 1195 - 3)) :
    ∃ t : ℕ, 0 < t ∧ 6 * t < 1195 ∧ Nat.Prime (1195 - 6 * t) ∧ Nat.Prime (1195 + 6 * t) :=
  absurd hp (by norm_num)

private theorem at_1196 (hp : Nat.Prime 1196) (hq : ¬ Nat.Prime (2 * 1196 - 3)) :
    ∃ t : ℕ, 0 < t ∧ 6 * t < 1196 ∧ Nat.Prime (1196 - 6 * t) ∧ Nat.Prime (1196 + 6 * t) :=
  absurd hp (by norm_num)

private theorem at_1197 (hp : Nat.Prime 1197) (hq : ¬ Nat.Prime (2 * 1197 - 3)) :
    ∃ t : ℕ, 0 < t ∧ 6 * t < 1197 ∧ Nat.Prime (1197 - 6 * t) ∧ Nat.Prime (1197 + 6 * t) :=
  absurd hp (by norm_num)

private theorem at_1198 (hp : Nat.Prime 1198) (hq : ¬ Nat.Prime (2 * 1198 - 3)) :
    ∃ t : ℕ, 0 < t ∧ 6 * t < 1198 ∧ Nat.Prime (1198 - 6 * t) ∧ Nat.Prime (1198 + 6 * t) :=
  absurd hp (by norm_num)

private theorem at_1199 (hp : Nat.Prime 1199) (hq : ¬ Nat.Prime (2 * 1199 - 3)) :
    ∃ t : ℕ, 0 < t ∧ 6 * t < 1199 ∧ Nat.Prime (1199 - 6 * t) ∧ Nat.Prime (1199 + 6 * t) :=
  absurd hp (by norm_num)

private theorem at_1200 (hp : Nat.Prime 1200) (hq : ¬ Nat.Prime (2 * 1200 - 3)) :
    ∃ t : ℕ, 0 < t ∧ 6 * t < 1200 ∧ Nat.Prime (1200 - 6 * t) ∧ Nat.Prime (1200 + 6 * t) :=
  absurd hp (by norm_num)

private theorem at_1201 (hp : Nat.Prime 1201) (hq : ¬ Nat.Prime (2 * 1201 - 3)) :
    ∃ t : ℕ, 0 < t ∧ 6 * t < 1201 ∧ Nat.Prime (1201 - 6 * t) ∧ Nat.Prime (1201 + 6 * t) :=
  absurd hq (by norm_num)

private theorem at_1202 (hp : Nat.Prime 1202) (hq : ¬ Nat.Prime (2 * 1202 - 3)) :
    ∃ t : ℕ, 0 < t ∧ 6 * t < 1202 ∧ Nat.Prime (1202 - 6 * t) ∧ Nat.Prime (1202 + 6 * t) :=
  absurd hp (by norm_num)

private theorem at_1203 (hp : Nat.Prime 1203) (hq : ¬ Nat.Prime (2 * 1203 - 3)) :
    ∃ t : ℕ, 0 < t ∧ 6 * t < 1203 ∧ Nat.Prime (1203 - 6 * t) ∧ Nat.Prime (1203 + 6 * t) :=
  absurd hp (by norm_num)

private theorem at_1204 (hp : Nat.Prime 1204) (hq : ¬ Nat.Prime (2 * 1204 - 3)) :
    ∃ t : ℕ, 0 < t ∧ 6 * t < 1204 ∧ Nat.Prime (1204 - 6 * t) ∧ Nat.Prime (1204 + 6 * t) :=
  absurd hp (by norm_num)

private theorem at_1205 (hp : Nat.Prime 1205) (hq : ¬ Nat.Prime (2 * 1205 - 3)) :
    ∃ t : ℕ, 0 < t ∧ 6 * t < 1205 ∧ Nat.Prime (1205 - 6 * t) ∧ Nat.Prime (1205 + 6 * t) :=
  absurd hp (by norm_num)

private theorem at_1206 (hp : Nat.Prime 1206) (hq : ¬ Nat.Prime (2 * 1206 - 3)) :
    ∃ t : ℕ, 0 < t ∧ 6 * t < 1206 ∧ Nat.Prime (1206 - 6 * t) ∧ Nat.Prime (1206 + 6 * t) :=
  absurd hp (by norm_num)

private theorem at_1207 (hp : Nat.Prime 1207) (hq : ¬ Nat.Prime (2 * 1207 - 3)) :
    ∃ t : ℕ, 0 < t ∧ 6 * t < 1207 ∧ Nat.Prime (1207 - 6 * t) ∧ Nat.Prime (1207 + 6 * t) :=
  absurd hp (by norm_num)

private theorem at_1208 (hp : Nat.Prime 1208) (hq : ¬ Nat.Prime (2 * 1208 - 3)) :
    ∃ t : ℕ, 0 < t ∧ 6 * t < 1208 ∧ Nat.Prime (1208 - 6 * t) ∧ Nat.Prime (1208 + 6 * t) :=
  absurd hp (by norm_num)

private theorem at_1209 (hp : Nat.Prime 1209) (hq : ¬ Nat.Prime (2 * 1209 - 3)) :
    ∃ t : ℕ, 0 < t ∧ 6 * t < 1209 ∧ Nat.Prime (1209 - 6 * t) ∧ Nat.Prime (1209 + 6 * t) :=
  absurd hp (by norm_num)

private theorem at_1210 (hp : Nat.Prime 1210) (hq : ¬ Nat.Prime (2 * 1210 - 3)) :
    ∃ t : ℕ, 0 < t ∧ 6 * t < 1210 ∧ Nat.Prime (1210 - 6 * t) ∧ Nat.Prime (1210 + 6 * t) :=
  absurd hp (by norm_num)

private theorem at_1211 (hp : Nat.Prime 1211) (hq : ¬ Nat.Prime (2 * 1211 - 3)) :
    ∃ t : ℕ, 0 < t ∧ 6 * t < 1211 ∧ Nat.Prime (1211 - 6 * t) ∧ Nat.Prime (1211 + 6 * t) :=
  absurd hp (by norm_num)

private theorem at_1212 (hp : Nat.Prime 1212) (hq : ¬ Nat.Prime (2 * 1212 - 3)) :
    ∃ t : ℕ, 0 < t ∧ 6 * t < 1212 ∧ Nat.Prime (1212 - 6 * t) ∧ Nat.Prime (1212 + 6 * t) :=
  absurd hp (by norm_num)

private theorem at_1213 (hp : Nat.Prime 1213) (hq : ¬ Nat.Prime (2 * 1213 - 3)) :
    ∃ t : ℕ, 0 < t ∧ 6 * t < 1213 ∧ Nat.Prime (1213 - 6 * t) ∧ Nat.Prime (1213 + 6 * t) :=
  absurd hq (by norm_num)

private theorem at_1214 (hp : Nat.Prime 1214) (hq : ¬ Nat.Prime (2 * 1214 - 3)) :
    ∃ t : ℕ, 0 < t ∧ 6 * t < 1214 ∧ Nat.Prime (1214 - 6 * t) ∧ Nat.Prime (1214 + 6 * t) :=
  absurd hp (by norm_num)

private theorem at_1215 (hp : Nat.Prime 1215) (hq : ¬ Nat.Prime (2 * 1215 - 3)) :
    ∃ t : ℕ, 0 < t ∧ 6 * t < 1215 ∧ Nat.Prime (1215 - 6 * t) ∧ Nat.Prime (1215 + 6 * t) :=
  absurd hp (by norm_num)

private theorem at_1216 (hp : Nat.Prime 1216) (hq : ¬ Nat.Prime (2 * 1216 - 3)) :
    ∃ t : ℕ, 0 < t ∧ 6 * t < 1216 ∧ Nat.Prime (1216 - 6 * t) ∧ Nat.Prime (1216 + 6 * t) :=
  absurd hp (by norm_num)

private theorem at_1217 (_hp : Nat.Prime 1217) (_hq : ¬ Nat.Prime (2 * 1217 - 3)) :
    ∃ t : ℕ, 0 < t ∧ 6 * t < 1217 ∧ Nat.Prime (1217 - 6 * t) ∧ Nat.Prime (1217 + 6 * t) :=
  ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_1218 (hp : Nat.Prime 1218) (hq : ¬ Nat.Prime (2 * 1218 - 3)) :
    ∃ t : ℕ, 0 < t ∧ 6 * t < 1218 ∧ Nat.Prime (1218 - 6 * t) ∧ Nat.Prime (1218 + 6 * t) :=
  absurd hp (by norm_num)

private theorem at_1219 (hp : Nat.Prime 1219) (hq : ¬ Nat.Prime (2 * 1219 - 3)) :
    ∃ t : ℕ, 0 < t ∧ 6 * t < 1219 ∧ Nat.Prime (1219 - 6 * t) ∧ Nat.Prime (1219 + 6 * t) :=
  absurd hp (by norm_num)

private theorem at_1220 (hp : Nat.Prime 1220) (hq : ¬ Nat.Prime (2 * 1220 - 3)) :
    ∃ t : ℕ, 0 < t ∧ 6 * t < 1220 ∧ Nat.Prime (1220 - 6 * t) ∧ Nat.Prime (1220 + 6 * t) :=
  absurd hp (by norm_num)

private theorem at_1221 (hp : Nat.Prime 1221) (hq : ¬ Nat.Prime (2 * 1221 - 3)) :
    ∃ t : ℕ, 0 < t ∧ 6 * t < 1221 ∧ Nat.Prime (1221 - 6 * t) ∧ Nat.Prime (1221 + 6 * t) :=
  absurd hp (by norm_num)

private theorem at_1222 (hp : Nat.Prime 1222) (hq : ¬ Nat.Prime (2 * 1222 - 3)) :
    ∃ t : ℕ, 0 < t ∧ 6 * t < 1222 ∧ Nat.Prime (1222 - 6 * t) ∧ Nat.Prime (1222 + 6 * t) :=
  absurd hp (by norm_num)

private theorem at_1223 (_hp : Nat.Prime 1223) (_hq : ¬ Nat.Prime (2 * 1223 - 3)) :
    ∃ t : ℕ, 0 < t ∧ 6 * t < 1223 ∧ Nat.Prime (1223 - 6 * t) ∧ Nat.Prime (1223 + 6 * t) :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_1224 (hp : Nat.Prime 1224) (hq : ¬ Nat.Prime (2 * 1224 - 3)) :
    ∃ t : ℕ, 0 < t ∧ 6 * t < 1224 ∧ Nat.Prime (1224 - 6 * t) ∧ Nat.Prime (1224 + 6 * t) :=
  absurd hp (by norm_num)

private theorem at_1225 (hp : Nat.Prime 1225) (hq : ¬ Nat.Prime (2 * 1225 - 3)) :
    ∃ t : ℕ, 0 < t ∧ 6 * t < 1225 ∧ Nat.Prime (1225 - 6 * t) ∧ Nat.Prime (1225 + 6 * t) :=
  absurd hp (by norm_num)

private theorem at_1226 (hp : Nat.Prime 1226) (hq : ¬ Nat.Prime (2 * 1226 - 3)) :
    ∃ t : ℕ, 0 < t ∧ 6 * t < 1226 ∧ Nat.Prime (1226 - 6 * t) ∧ Nat.Prime (1226 + 6 * t) :=
  absurd hp (by norm_num)

private theorem at_1227 (hp : Nat.Prime 1227) (hq : ¬ Nat.Prime (2 * 1227 - 3)) :
    ∃ t : ℕ, 0 < t ∧ 6 * t < 1227 ∧ Nat.Prime (1227 - 6 * t) ∧ Nat.Prime (1227 + 6 * t) :=
  absurd hp (by norm_num)

private theorem at_1228 (hp : Nat.Prime 1228) (hq : ¬ Nat.Prime (2 * 1228 - 3)) :
    ∃ t : ℕ, 0 < t ∧ 6 * t < 1228 ∧ Nat.Prime (1228 - 6 * t) ∧ Nat.Prime (1228 + 6 * t) :=
  absurd hp (by norm_num)

private theorem at_1229 (_hp : Nat.Prime 1229) (_hq : ¬ Nat.Prime (2 * 1229 - 3)) :
    ∃ t : ℕ, 0 < t ∧ 6 * t < 1229 ∧ Nat.Prime (1229 - 6 * t) ∧ Nat.Prime (1229 + 6 * t) :=
  ⟨8, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_1230 (hp : Nat.Prime 1230) (hq : ¬ Nat.Prime (2 * 1230 - 3)) :
    ∃ t : ℕ, 0 < t ∧ 6 * t < 1230 ∧ Nat.Prime (1230 - 6 * t) ∧ Nat.Prime (1230 + 6 * t) :=
  absurd hp (by norm_num)

private theorem at_1231 (hp : Nat.Prime 1231) (hq : ¬ Nat.Prime (2 * 1231 - 3)) :
    ∃ t : ℕ, 0 < t ∧ 6 * t < 1231 ∧ Nat.Prime (1231 - 6 * t) ∧ Nat.Prime (1231 + 6 * t) :=
  absurd hq (by norm_num)

private theorem at_1232 (hp : Nat.Prime 1232) (hq : ¬ Nat.Prime (2 * 1232 - 3)) :
    ∃ t : ℕ, 0 < t ∧ 6 * t < 1232 ∧ Nat.Prime (1232 - 6 * t) ∧ Nat.Prime (1232 + 6 * t) :=
  absurd hp (by norm_num)

private theorem at_1233 (hp : Nat.Prime 1233) (hq : ¬ Nat.Prime (2 * 1233 - 3)) :
    ∃ t : ℕ, 0 < t ∧ 6 * t < 1233 ∧ Nat.Prime (1233 - 6 * t) ∧ Nat.Prime (1233 + 6 * t) :=
  absurd hp (by norm_num)

private theorem at_1234 (hp : Nat.Prime 1234) (hq : ¬ Nat.Prime (2 * 1234 - 3)) :
    ∃ t : ℕ, 0 < t ∧ 6 * t < 1234 ∧ Nat.Prime (1234 - 6 * t) ∧ Nat.Prime (1234 + 6 * t) :=
  absurd hp (by norm_num)

private theorem at_1235 (hp : Nat.Prime 1235) (hq : ¬ Nat.Prime (2 * 1235 - 3)) :
    ∃ t : ℕ, 0 < t ∧ 6 * t < 1235 ∧ Nat.Prime (1235 - 6 * t) ∧ Nat.Prime (1235 + 6 * t) :=
  absurd hp (by norm_num)

private theorem at_1236 (hp : Nat.Prime 1236) (hq : ¬ Nat.Prime (2 * 1236 - 3)) :
    ∃ t : ℕ, 0 < t ∧ 6 * t < 1236 ∧ Nat.Prime (1236 - 6 * t) ∧ Nat.Prime (1236 + 6 * t) :=
  absurd hp (by norm_num)

private theorem at_1237 (_hp : Nat.Prime 1237) (_hq : ¬ Nat.Prime (2 * 1237 - 3)) :
    ∃ t : ℕ, 0 < t ∧ 6 * t < 1237 ∧ Nat.Prime (1237 - 6 * t) ∧ Nat.Prime (1237 + 6 * t) :=
  ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_1238 (hp : Nat.Prime 1238) (hq : ¬ Nat.Prime (2 * 1238 - 3)) :
    ∃ t : ℕ, 0 < t ∧ 6 * t < 1238 ∧ Nat.Prime (1238 - 6 * t) ∧ Nat.Prime (1238 + 6 * t) :=
  absurd hp (by norm_num)

private theorem at_1239 (hp : Nat.Prime 1239) (hq : ¬ Nat.Prime (2 * 1239 - 3)) :
    ∃ t : ℕ, 0 < t ∧ 6 * t < 1239 ∧ Nat.Prime (1239 - 6 * t) ∧ Nat.Prime (1239 + 6 * t) :=
  absurd hp (by norm_num)

private theorem at_1240 (hp : Nat.Prime 1240) (hq : ¬ Nat.Prime (2 * 1240 - 3)) :
    ∃ t : ℕ, 0 < t ∧ 6 * t < 1240 ∧ Nat.Prime (1240 - 6 * t) ∧ Nat.Prime (1240 + 6 * t) :=
  absurd hp (by norm_num)

private theorem at_1241 (hp : Nat.Prime 1241) (hq : ¬ Nat.Prime (2 * 1241 - 3)) :
    ∃ t : ℕ, 0 < t ∧ 6 * t < 1241 ∧ Nat.Prime (1241 - 6 * t) ∧ Nat.Prime (1241 + 6 * t) :=
  absurd hp (by norm_num)

private theorem at_1242 (hp : Nat.Prime 1242) (hq : ¬ Nat.Prime (2 * 1242 - 3)) :
    ∃ t : ℕ, 0 < t ∧ 6 * t < 1242 ∧ Nat.Prime (1242 - 6 * t) ∧ Nat.Prime (1242 + 6 * t) :=
  absurd hp (by norm_num)

private theorem at_1243 (hp : Nat.Prime 1243) (hq : ¬ Nat.Prime (2 * 1243 - 3)) :
    ∃ t : ℕ, 0 < t ∧ 6 * t < 1243 ∧ Nat.Prime (1243 - 6 * t) ∧ Nat.Prime (1243 + 6 * t) :=
  absurd hp (by norm_num)

private theorem at_1244 (hp : Nat.Prime 1244) (hq : ¬ Nat.Prime (2 * 1244 - 3)) :
    ∃ t : ℕ, 0 < t ∧ 6 * t < 1244 ∧ Nat.Prime (1244 - 6 * t) ∧ Nat.Prime (1244 + 6 * t) :=
  absurd hp (by norm_num)

private theorem at_1245 (hp : Nat.Prime 1245) (hq : ¬ Nat.Prime (2 * 1245 - 3)) :
    ∃ t : ℕ, 0 < t ∧ 6 * t < 1245 ∧ Nat.Prime (1245 - 6 * t) ∧ Nat.Prime (1245 + 6 * t) :=
  absurd hp (by norm_num)

private theorem at_1246 (hp : Nat.Prime 1246) (hq : ¬ Nat.Prime (2 * 1246 - 3)) :
    ∃ t : ℕ, 0 < t ∧ 6 * t < 1246 ∧ Nat.Prime (1246 - 6 * t) ∧ Nat.Prime (1246 + 6 * t) :=
  absurd hp (by norm_num)

private theorem at_1247 (hp : Nat.Prime 1247) (hq : ¬ Nat.Prime (2 * 1247 - 3)) :
    ∃ t : ℕ, 0 < t ∧ 6 * t < 1247 ∧ Nat.Prime (1247 - 6 * t) ∧ Nat.Prime (1247 + 6 * t) :=
  absurd hp (by norm_num)

private theorem at_1248 (hp : Nat.Prime 1248) (hq : ¬ Nat.Prime (2 * 1248 - 3)) :
    ∃ t : ℕ, 0 < t ∧ 6 * t < 1248 ∧ Nat.Prime (1248 - 6 * t) ∧ Nat.Prime (1248 + 6 * t) :=
  absurd hp (by norm_num)

private theorem at_1249 (_hp : Nat.Prime 1249) (_hq : ¬ Nat.Prime (2 * 1249 - 3)) :
    ∃ t : ℕ, 0 < t ∧ 6 * t < 1249 ∧ Nat.Prime (1249 - 6 * t) ∧ Nat.Prime (1249 + 6 * t) :=
  ⟨8, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_1250 (hp : Nat.Prime 1250) (hq : ¬ Nat.Prime (2 * 1250 - 3)) :
    ∃ t : ℕ, 0 < t ∧ 6 * t < 1250 ∧ Nat.Prime (1250 - 6 * t) ∧ Nat.Prime (1250 + 6 * t) :=
  absurd hp (by norm_num)

private theorem block_1154_1173 (n : ℕ) (hlo : 1154 ≤ n) (hhi : n ≤ 1173)
    (hp : Nat.Prime n) (hq : ¬ Nat.Prime (2 * n - 3)) :
    ∃ t : ℕ, 0 < t ∧ 6 * t < n ∧ Nat.Prime (n - 6 * t) ∧ Nat.Prime (n + 6 * t) := by
  interval_cases n
  · exact at_1154 hp hq
  · exact at_1155 hp hq
  · exact at_1156 hp hq
  · exact at_1157 hp hq
  · exact at_1158 hp hq
  · exact at_1159 hp hq
  · exact at_1160 hp hq
  · exact at_1161 hp hq
  · exact at_1162 hp hq
  · exact at_1163 hp hq
  · exact at_1164 hp hq
  · exact at_1165 hp hq
  · exact at_1166 hp hq
  · exact at_1167 hp hq
  · exact at_1168 hp hq
  · exact at_1169 hp hq
  · exact at_1170 hp hq
  · exact at_1171 hp hq
  · exact at_1172 hp hq
  · exact at_1173 hp hq

private theorem block_1174_1193 (n : ℕ) (hlo : 1174 ≤ n) (hhi : n ≤ 1193)
    (hp : Nat.Prime n) (hq : ¬ Nat.Prime (2 * n - 3)) :
    ∃ t : ℕ, 0 < t ∧ 6 * t < n ∧ Nat.Prime (n - 6 * t) ∧ Nat.Prime (n + 6 * t) := by
  interval_cases n
  · exact at_1174 hp hq
  · exact at_1175 hp hq
  · exact at_1176 hp hq
  · exact at_1177 hp hq
  · exact at_1178 hp hq
  · exact at_1179 hp hq
  · exact at_1180 hp hq
  · exact at_1181 hp hq
  · exact at_1182 hp hq
  · exact at_1183 hp hq
  · exact at_1184 hp hq
  · exact at_1185 hp hq
  · exact at_1186 hp hq
  · exact at_1187 hp hq
  · exact at_1188 hp hq
  · exact at_1189 hp hq
  · exact at_1190 hp hq
  · exact at_1191 hp hq
  · exact at_1192 hp hq
  · exact at_1193 hp hq

private theorem block_1194_1213 (n : ℕ) (hlo : 1194 ≤ n) (hhi : n ≤ 1213)
    (hp : Nat.Prime n) (hq : ¬ Nat.Prime (2 * n - 3)) :
    ∃ t : ℕ, 0 < t ∧ 6 * t < n ∧ Nat.Prime (n - 6 * t) ∧ Nat.Prime (n + 6 * t) := by
  interval_cases n
  · exact at_1194 hp hq
  · exact at_1195 hp hq
  · exact at_1196 hp hq
  · exact at_1197 hp hq
  · exact at_1198 hp hq
  · exact at_1199 hp hq
  · exact at_1200 hp hq
  · exact at_1201 hp hq
  · exact at_1202 hp hq
  · exact at_1203 hp hq
  · exact at_1204 hp hq
  · exact at_1205 hp hq
  · exact at_1206 hp hq
  · exact at_1207 hp hq
  · exact at_1208 hp hq
  · exact at_1209 hp hq
  · exact at_1210 hp hq
  · exact at_1211 hp hq
  · exact at_1212 hp hq
  · exact at_1213 hp hq

private theorem block_1214_1233 (n : ℕ) (hlo : 1214 ≤ n) (hhi : n ≤ 1233)
    (hp : Nat.Prime n) (hq : ¬ Nat.Prime (2 * n - 3)) :
    ∃ t : ℕ, 0 < t ∧ 6 * t < n ∧ Nat.Prime (n - 6 * t) ∧ Nat.Prime (n + 6 * t) := by
  interval_cases n
  · exact at_1214 hp hq
  · exact at_1215 hp hq
  · exact at_1216 hp hq
  · exact at_1217 hp hq
  · exact at_1218 hp hq
  · exact at_1219 hp hq
  · exact at_1220 hp hq
  · exact at_1221 hp hq
  · exact at_1222 hp hq
  · exact at_1223 hp hq
  · exact at_1224 hp hq
  · exact at_1225 hp hq
  · exact at_1226 hp hq
  · exact at_1227 hp hq
  · exact at_1228 hp hq
  · exact at_1229 hp hq
  · exact at_1230 hp hq
  · exact at_1231 hp hq
  · exact at_1232 hp hq
  · exact at_1233 hp hq

private theorem block_1234_1250 (n : ℕ) (hlo : 1234 ≤ n) (hhi : n ≤ 1250)
    (hp : Nat.Prime n) (hq : ¬ Nat.Prime (2 * n - 3)) :
    ∃ t : ℕ, 0 < t ∧ 6 * t < n ∧ Nat.Prime (n - 6 * t) ∧ Nat.Prime (n + 6 * t) := by
  interval_cases n
  · exact at_1234 hp hq
  · exact at_1235 hp hq
  · exact at_1236 hp hq
  · exact at_1237 hp hq
  · exact at_1238 hp hq
  · exact at_1239 hp hq
  · exact at_1240 hp hq
  · exact at_1241 hp hq
  · exact at_1242 hp hq
  · exact at_1243 hp hq
  · exact at_1244 hp hq
  · exact at_1245 hp hq
  · exact at_1246 hp hq
  · exact at_1247 hp hq
  · exact at_1248 hp hq
  · exact at_1249 hp hq
  · exact at_1250 hp hq

private theorem band (n : ℕ) (hgt : 1153 < n) (hle : n ≤ 1250)
    (hp : Nat.Prime n) (hq : ¬ Nat.Prime (2 * n - 3)) :
    ∃ t : ℕ, 0 < t ∧ 6 * t < n ∧ Nat.Prime (n - 6 * t) ∧ Nat.Prime (n + 6 * t) := by
  have h0 : 1154 ≤ n := Nat.succ_le_of_lt hgt
  rcases Nat.lt_or_ge n 1174 with h1174 | h1174
  · exact block_1154_1173 n h0 (Nat.lt_succ_iff.mp h1174) hp hq
  rcases Nat.lt_or_ge n 1194 with h1194 | h1194
  · exact block_1174_1193 n h1174 (Nat.lt_succ_iff.mp h1194) hp hq
  rcases Nat.lt_or_ge n 1214 with h1214 | h1214
  · exact block_1194_1213 n h1194 (Nat.lt_succ_iff.mp h1214) hp hq
  rcases Nat.lt_or_ge n 1234 with h1234 | h1234
  · exact block_1214_1233 n h1214 (Nat.lt_succ_iff.mp h1234) hp hq
  exact block_1234_1250 n h1234 hle hp hq

def H1 : Prop :=
  ∀ n : ℕ, 1153 < n → n ≤ 1250 → Nat.Prime n → ¬ Nat.Prime (2 * n - 3) →
    ∃ t : ℕ, 0 < t ∧ 6 * t < n ∧ Nat.Prime (n - 6 * t) ∧ Nat.Prime (n + 6 * t)

def H2 : Prop :=
  ∀ n : ℕ, 1250 < n → Nat.Prime n → ¬ Nat.Prime (2 * n - 3) →
    ∃ t : ℕ, 0 < t ∧ 6 * t < n ∧ Nat.Prime (n - 6 * t) ∧ Nat.Prime (n + 6 * t)

theorem H1_holds : H1 := by
  intro n hgt hle hp hq
  exact band n hgt hle hp hq

theorem main : H1 → H2 → OMA.R_oeis_a082467_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hgt hp hq
  by_cases hle : n ≤ 1250
  · exact h1 n hgt hle hp hq
  · exact h2 n (Nat.lt_of_not_ge hle) hp hq

end OMA.R_oeis_a082467_R1_H2_R1_H2_R1_H2_R1
