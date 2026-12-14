import OMAReductions.R_oeis_a220272_R1_H2_R1
import Mathlib

/-
  Every n with 1150 < n ≤ 1300 is x^2 + y with x, y > 0 and 2xy - 1 prime.
  The leftover is every n > 1300.
-/

namespace OMA.R_oeis_a220272_R1_H2_R1_H2_R1

private theorem exists_1151 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1151 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨7, 1102, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1152 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1152 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨2, 1148, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1153 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1153 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨3, 1144, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1154 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1154 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨3, 1145, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1155 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1155 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨2, 1151, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1156 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1156 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨1, 1155, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1157 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1157 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨1, 1156, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1158 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1158 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨5, 1133, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1159 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1159 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨3, 1150, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1160 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1160 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨4, 1144, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1161 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1161 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨3, 1152, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1162 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1162 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨3, 1153, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1163 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1163 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨6, 1127, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1164 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1164 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨2, 1160, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1165 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1165 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨2, 1161, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1166 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1166 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨4, 1150, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1167 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1167 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨2, 1163, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1168 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1168 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨1, 1167, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1169 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1169 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨3, 1160, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1170 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1170 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨2, 1166, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1171 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1171 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨1, 1170, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1172 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1172 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨1, 1171, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1173 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1173 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨3, 1164, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1174 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1174 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨2, 1170, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1175 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1175 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨1, 1174, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1176 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1176 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨3, 1167, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1177 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1177 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨1, 1176, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1178 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1178 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨3, 1169, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1179 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1179 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨3, 1170, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1180 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1180 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨1, 1179, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1181 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1181 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨4, 1165, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1182 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1182 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨6, 1146, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1183 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1183 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨3, 1174, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1184 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1184 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨4, 1168, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1185 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1185 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨2, 1181, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1186 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1186 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨6, 1150, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1187 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1187 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨1, 1186, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1188 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1188 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨11, 1067, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1189 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1189 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨3, 1180, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1190 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1190 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨1, 1189, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1191 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1191 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨6, 1155, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1192 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1192 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨1, 1191, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1193 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1193 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨1, 1192, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1194 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1194 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨2, 1190, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1195 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1195 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨4, 1179, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1196 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1196 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨1, 1195, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1197 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1197 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨3, 1188, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1198 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1198 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨1, 1197, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1199 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1199 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨4, 1183, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1200 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1200 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨2, 1196, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1201 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1201 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨1, 1200, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1202 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1202 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨7, 1153, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1203 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1203 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨5, 1178, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1204 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1204 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨2, 1200, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1205 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1205 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨4, 1189, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1206 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1206 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨9, 1125, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1207 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1207 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨1, 1206, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1208 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1208 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨3, 1199, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1209 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1209 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨5, 1184, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1210 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1210 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨1, 1209, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1211 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1211 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨3, 1202, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1212 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1212 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨2, 1208, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1213 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1213 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨1, 1212, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1214 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1214 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨3, 1205, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1215 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1215 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨9, 1134, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1216 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1216 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨5, 1191, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1217 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1217 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨3, 1208, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1218 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1218 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨3, 1209, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1219 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1219 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨4, 1203, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1220 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1220 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨1, 1219, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1221 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1221 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨5, 1196, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1222 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1222 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨1, 1221, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1223 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1223 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨3, 1214, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1224 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1224 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨12, 1080, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1225 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1225 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨1, 1224, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1226 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1226 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨4, 1210, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1227 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1227 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨3, 1218, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1228 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1228 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨6, 1192, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1229 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1229 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨7, 1180, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1230 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1230 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨2, 1226, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1231 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1231 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨1, 1230, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1232 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1232 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨7, 1183, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1233 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1233 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨30, 333, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1234 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1234 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨2, 1230, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1235 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1235 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨1, 1234, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1236 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1236 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨5, 1211, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1237 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1237 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨2, 1233, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1238 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1238 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨1, 1237, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1239 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1239 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨17, 950, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1240 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1240 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨1, 1239, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1241 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1241 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨9, 1160, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1242 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1242 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨2, 1238, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1243 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1243 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨10, 1143, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1244 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1244 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨7, 1195, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1245 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1245 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨12, 1101, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1246 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1246 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨2, 1242, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1247 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1247 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨13, 1078, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1248 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1248 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨3, 1239, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1249 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1249 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨5, 1224, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1250 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1250 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨4, 1234, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1251 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1251 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨2, 1247, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1252 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1252 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨3, 1243, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1253 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1253 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨1, 1252, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1254 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1254 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨2, 1250, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1255 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1255 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨2, 1251, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1256 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1256 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨3, 1247, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1257 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1257 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨2, 1253, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1258 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1258 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨5, 1233, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1259 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1259 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨3, 1250, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1260 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1260 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨2, 1256, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1261 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1261 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨6, 1225, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1262 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1262 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨1, 1261, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1263 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1263 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨3, 1254, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1264 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1264 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨2, 1260, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1265 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1265 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨6, 1229, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1266 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1266 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨3, 1257, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1267 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1267 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨1, 1266, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1268 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1268 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨6, 1232, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1269 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1269 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨2, 1265, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1270 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1270 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨7, 1221, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1271 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1271 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨1, 1270, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1272 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1272 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨3, 1263, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1273 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1273 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨1, 1272, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1274 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1274 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨3, 1265, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1275 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1275 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨6, 1239, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1276 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1276 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨1, 1275, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1277 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1277 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨1, 1276, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1278 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1278 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨8, 1214, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1279 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1279 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨2, 1275, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1280 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1280 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨1, 1279, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1281 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1281 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨2, 1277, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1282 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1282 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨5, 1257, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1283 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1283 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨3, 1274, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1284 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1284 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨2, 1280, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1285 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1285 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨4, 1269, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1286 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1286 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨4, 1270, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1287 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1287 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨5, 1262, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1288 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1288 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨3, 1279, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1289 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1289 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨7, 1240, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1290 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1290 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨11, 1169, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1291 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1291 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨1, 1290, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1292 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1292 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨7, 1243, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1293 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1293 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨3, 1284, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1294 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1294 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨4, 1278, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1295 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1295 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨6, 1259, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1296 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1296 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨2, 1292, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1297 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1297 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨1, 1296, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1298 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1298 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨1, 1297, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1299 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1299 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨2, 1295, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1300 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1300 = x ^ 2 + y ∧ (2 * x * y - 1).Prime :=
  ⟨4, 1284, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_1151_1170 (n : ℕ) (hlo : 1151 ≤ n) (hhi : n ≤ 1170) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  interval_cases n
  · exact exists_1151
  · exact exists_1152
  · exact exists_1153
  · exact exists_1154
  · exact exists_1155
  · exact exists_1156
  · exact exists_1157
  · exact exists_1158
  · exact exists_1159
  · exact exists_1160
  · exact exists_1161
  · exact exists_1162
  · exact exists_1163
  · exact exists_1164
  · exact exists_1165
  · exact exists_1166
  · exact exists_1167
  · exact exists_1168
  · exact exists_1169
  · exact exists_1170
private theorem exists_block_1171_1190 (n : ℕ) (hlo : 1171 ≤ n) (hhi : n ≤ 1190) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  interval_cases n
  · exact exists_1171
  · exact exists_1172
  · exact exists_1173
  · exact exists_1174
  · exact exists_1175
  · exact exists_1176
  · exact exists_1177
  · exact exists_1178
  · exact exists_1179
  · exact exists_1180
  · exact exists_1181
  · exact exists_1182
  · exact exists_1183
  · exact exists_1184
  · exact exists_1185
  · exact exists_1186
  · exact exists_1187
  · exact exists_1188
  · exact exists_1189
  · exact exists_1190
private theorem exists_block_1191_1210 (n : ℕ) (hlo : 1191 ≤ n) (hhi : n ≤ 1210) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  interval_cases n
  · exact exists_1191
  · exact exists_1192
  · exact exists_1193
  · exact exists_1194
  · exact exists_1195
  · exact exists_1196
  · exact exists_1197
  · exact exists_1198
  · exact exists_1199
  · exact exists_1200
  · exact exists_1201
  · exact exists_1202
  · exact exists_1203
  · exact exists_1204
  · exact exists_1205
  · exact exists_1206
  · exact exists_1207
  · exact exists_1208
  · exact exists_1209
  · exact exists_1210
private theorem exists_block_1211_1230 (n : ℕ) (hlo : 1211 ≤ n) (hhi : n ≤ 1230) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  interval_cases n
  · exact exists_1211
  · exact exists_1212
  · exact exists_1213
  · exact exists_1214
  · exact exists_1215
  · exact exists_1216
  · exact exists_1217
  · exact exists_1218
  · exact exists_1219
  · exact exists_1220
  · exact exists_1221
  · exact exists_1222
  · exact exists_1223
  · exact exists_1224
  · exact exists_1225
  · exact exists_1226
  · exact exists_1227
  · exact exists_1228
  · exact exists_1229
  · exact exists_1230
private theorem exists_block_1231_1250 (n : ℕ) (hlo : 1231 ≤ n) (hhi : n ≤ 1250) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  interval_cases n
  · exact exists_1231
  · exact exists_1232
  · exact exists_1233
  · exact exists_1234
  · exact exists_1235
  · exact exists_1236
  · exact exists_1237
  · exact exists_1238
  · exact exists_1239
  · exact exists_1240
  · exact exists_1241
  · exact exists_1242
  · exact exists_1243
  · exact exists_1244
  · exact exists_1245
  · exact exists_1246
  · exact exists_1247
  · exact exists_1248
  · exact exists_1249
  · exact exists_1250
private theorem exists_block_1251_1270 (n : ℕ) (hlo : 1251 ≤ n) (hhi : n ≤ 1270) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  interval_cases n
  · exact exists_1251
  · exact exists_1252
  · exact exists_1253
  · exact exists_1254
  · exact exists_1255
  · exact exists_1256
  · exact exists_1257
  · exact exists_1258
  · exact exists_1259
  · exact exists_1260
  · exact exists_1261
  · exact exists_1262
  · exact exists_1263
  · exact exists_1264
  · exact exists_1265
  · exact exists_1266
  · exact exists_1267
  · exact exists_1268
  · exact exists_1269
  · exact exists_1270
private theorem exists_block_1271_1290 (n : ℕ) (hlo : 1271 ≤ n) (hhi : n ≤ 1290) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  interval_cases n
  · exact exists_1271
  · exact exists_1272
  · exact exists_1273
  · exact exists_1274
  · exact exists_1275
  · exact exists_1276
  · exact exists_1277
  · exact exists_1278
  · exact exists_1279
  · exact exists_1280
  · exact exists_1281
  · exact exists_1282
  · exact exists_1283
  · exact exists_1284
  · exact exists_1285
  · exact exists_1286
  · exact exists_1287
  · exact exists_1288
  · exact exists_1289
  · exact exists_1290
private theorem exists_block_1291_1300 (n : ℕ) (hlo : 1291 ≤ n) (hhi : n ≤ 1300) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  interval_cases n
  · exact exists_1291
  · exact exists_1292
  · exact exists_1293
  · exact exists_1294
  · exact exists_1295
  · exact exists_1296
  · exact exists_1297
  · exact exists_1298
  · exact exists_1299
  · exact exists_1300

private theorem exists_of_range (n : ℕ) (hn : 1150 < n) (hN : n ≤ 1300) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x ^ 2 + y ∧ (2 * x * y - 1).Prime := by
  rcases Nat.lt_or_ge n 1171 with h1171 | h1171
  · exact exists_block_1151_1170 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h1171)
  rcases Nat.lt_or_ge n 1191 with h1191 | h1191
  · exact exists_block_1171_1190 n h1171 (Nat.lt_succ_iff.mp h1191)
  rcases Nat.lt_or_ge n 1211 with h1211 | h1211
  · exact exists_block_1191_1210 n h1191 (Nat.lt_succ_iff.mp h1211)
  rcases Nat.lt_or_ge n 1231 with h1231 | h1231
  · exact exists_block_1211_1230 n h1211 (Nat.lt_succ_iff.mp h1231)
  rcases Nat.lt_or_ge n 1251 with h1251 | h1251
  · exact exists_block_1231_1250 n h1231 (Nat.lt_succ_iff.mp h1251)
  rcases Nat.lt_or_ge n 1271 with h1271 | h1271
  · exact exists_block_1251_1270 n h1251 (Nat.lt_succ_iff.mp h1271)
  rcases Nat.lt_or_ge n 1291 with h1291 | h1291
  · exact exists_block_1271_1290 n h1271 (Nat.lt_succ_iff.mp h1291)
  exact exists_block_1291_1300 n h1291 hN

def H1 : Prop :=
  ∀ n : ℕ, 1150 < n → n ≤ 1300 → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x ^ 2 + y ∧ (2 * x * y - 1).Prime

def H2 : Prop :=
  ∀ n : ℕ, 1300 < n → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x ^ 2 + y ∧ (2 * x * y - 1).Prime

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a220272_R1_H2_R1.H2 := by
  intro h1 h2 n hl
  rcases Nat.lt_or_ge 1300 n with h | h
  · exact h2 n h
  · exact h1 n hl h

end OMA.R_oeis_a220272_R1_H2_R1_H2_R1
