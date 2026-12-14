import OMAReductions.R_oeis_a000954_R1_H2_R1
import Mathlib

/-
  Every even n with 1152 < n ≤ 1302 is a sum of two primes.
  The leftover is every even n > 1302.
-/

namespace OMA.R_oeis_a000954_R1_H2_R1_H2_R1

private theorem exists_1153 (he : Even 1153) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1153 :=
  absurd he (by decide)
private theorem exists_1154 (he : Even 1154) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1154 :=
  ⟨3, 1151, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1155 (he : Even 1155) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1155 :=
  absurd he (by decide)
private theorem exists_1156 (he : Even 1156) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1156 :=
  ⟨3, 1153, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1157 (he : Even 1157) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1157 :=
  absurd he (by decide)
private theorem exists_1158 (he : Even 1158) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1158 :=
  ⟨5, 1153, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1159 (he : Even 1159) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1159 :=
  absurd he (by decide)
private theorem exists_1160 (he : Even 1160) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1160 :=
  ⟨7, 1153, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1161 (he : Even 1161) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1161 :=
  absurd he (by decide)
private theorem exists_1162 (he : Even 1162) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1162 :=
  ⟨11, 1151, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1163 (he : Even 1163) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1163 :=
  absurd he (by decide)
private theorem exists_1164 (he : Even 1164) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1164 :=
  ⟨11, 1153, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1165 (he : Even 1165) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1165 :=
  absurd he (by decide)
private theorem exists_1166 (he : Even 1166) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1166 :=
  ⟨3, 1163, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1167 (he : Even 1167) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1167 :=
  absurd he (by decide)
private theorem exists_1168 (he : Even 1168) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1168 :=
  ⟨5, 1163, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1169 (he : Even 1169) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1169 :=
  absurd he (by decide)
private theorem exists_1170 (he : Even 1170) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1170 :=
  ⟨7, 1163, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1171 (he : Even 1171) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1171 :=
  absurd he (by decide)
private theorem exists_1172 (he : Even 1172) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1172 :=
  ⟨19, 1153, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1173 (he : Even 1173) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1173 :=
  absurd he (by decide)
private theorem exists_1174 (he : Even 1174) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1174 :=
  ⟨3, 1171, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1175 (he : Even 1175) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1175 :=
  absurd he (by decide)
private theorem exists_1176 (he : Even 1176) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1176 :=
  ⟨5, 1171, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1177 (he : Even 1177) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1177 :=
  absurd he (by decide)
private theorem exists_1178 (he : Even 1178) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1178 :=
  ⟨7, 1171, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1179 (he : Even 1179) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1179 :=
  absurd he (by decide)
private theorem exists_1180 (he : Even 1180) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1180 :=
  ⟨17, 1163, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1181 (he : Even 1181) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1181 :=
  absurd he (by decide)
private theorem exists_1182 (he : Even 1182) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1182 :=
  ⟨11, 1171, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1183 (he : Even 1183) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1183 :=
  absurd he (by decide)
private theorem exists_1184 (he : Even 1184) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1184 :=
  ⟨3, 1181, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1185 (he : Even 1185) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1185 :=
  absurd he (by decide)
private theorem exists_1186 (he : Even 1186) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1186 :=
  ⟨5, 1181, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1187 (he : Even 1187) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1187 :=
  absurd he (by decide)
private theorem exists_1188 (he : Even 1188) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1188 :=
  ⟨7, 1181, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1189 (he : Even 1189) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1189 :=
  absurd he (by decide)
private theorem exists_1190 (he : Even 1190) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1190 :=
  ⟨3, 1187, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1191 (he : Even 1191) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1191 :=
  absurd he (by decide)
private theorem exists_1192 (he : Even 1192) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1192 :=
  ⟨5, 1187, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1193 (he : Even 1193) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1193 :=
  absurd he (by decide)
private theorem exists_1194 (he : Even 1194) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1194 :=
  ⟨7, 1187, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1195 (he : Even 1195) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1195 :=
  absurd he (by decide)
private theorem exists_1196 (he : Even 1196) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1196 :=
  ⟨3, 1193, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1197 (he : Even 1197) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1197 :=
  absurd he (by decide)
private theorem exists_1198 (he : Even 1198) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1198 :=
  ⟨5, 1193, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1199 (he : Even 1199) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1199 :=
  absurd he (by decide)
private theorem exists_1200 (he : Even 1200) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1200 :=
  ⟨7, 1193, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1201 (he : Even 1201) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1201 :=
  absurd he (by decide)
private theorem exists_1202 (he : Even 1202) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1202 :=
  ⟨31, 1171, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1203 (he : Even 1203) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1203 :=
  absurd he (by decide)
private theorem exists_1204 (he : Even 1204) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1204 :=
  ⟨3, 1201, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1205 (he : Even 1205) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1205 :=
  absurd he (by decide)
private theorem exists_1206 (he : Even 1206) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1206 :=
  ⟨5, 1201, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1207 (he : Even 1207) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1207 :=
  absurd he (by decide)
private theorem exists_1208 (he : Even 1208) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1208 :=
  ⟨7, 1201, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1209 (he : Even 1209) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1209 :=
  absurd he (by decide)
private theorem exists_1210 (he : Even 1210) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1210 :=
  ⟨17, 1193, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1211 (he : Even 1211) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1211 :=
  absurd he (by decide)
private theorem exists_1212 (he : Even 1212) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1212 :=
  ⟨11, 1201, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1213 (he : Even 1213) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1213 :=
  absurd he (by decide)
private theorem exists_1214 (he : Even 1214) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1214 :=
  ⟨13, 1201, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1215 (he : Even 1215) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1215 :=
  absurd he (by decide)
private theorem exists_1216 (he : Even 1216) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1216 :=
  ⟨3, 1213, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1217 (he : Even 1217) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1217 :=
  absurd he (by decide)
private theorem exists_1218 (he : Even 1218) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1218 :=
  ⟨5, 1213, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1219 (he : Even 1219) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1219 :=
  absurd he (by decide)
private theorem exists_1220 (he : Even 1220) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1220 :=
  ⟨3, 1217, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1221 (he : Even 1221) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1221 :=
  absurd he (by decide)
private theorem exists_1222 (he : Even 1222) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1222 :=
  ⟨5, 1217, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1223 (he : Even 1223) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1223 :=
  absurd he (by decide)
private theorem exists_1224 (he : Even 1224) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1224 :=
  ⟨7, 1217, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1225 (he : Even 1225) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1225 :=
  absurd he (by decide)
private theorem exists_1226 (he : Even 1226) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1226 :=
  ⟨3, 1223, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1227 (he : Even 1227) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1227 :=
  absurd he (by decide)
private theorem exists_1228 (he : Even 1228) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1228 :=
  ⟨5, 1223, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1229 (he : Even 1229) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1229 :=
  absurd he (by decide)
private theorem exists_1230 (he : Even 1230) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1230 :=
  ⟨7, 1223, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1231 (he : Even 1231) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1231 :=
  absurd he (by decide)
private theorem exists_1232 (he : Even 1232) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1232 :=
  ⟨3, 1229, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1233 (he : Even 1233) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1233 :=
  absurd he (by decide)
private theorem exists_1234 (he : Even 1234) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1234 :=
  ⟨3, 1231, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1235 (he : Even 1235) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1235 :=
  absurd he (by decide)
private theorem exists_1236 (he : Even 1236) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1236 :=
  ⟨5, 1231, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1237 (he : Even 1237) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1237 :=
  absurd he (by decide)
private theorem exists_1238 (he : Even 1238) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1238 :=
  ⟨7, 1231, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1239 (he : Even 1239) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1239 :=
  absurd he (by decide)
private theorem exists_1240 (he : Even 1240) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1240 :=
  ⟨3, 1237, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1241 (he : Even 1241) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1241 :=
  absurd he (by decide)
private theorem exists_1242 (he : Even 1242) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1242 :=
  ⟨5, 1237, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1243 (he : Even 1243) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1243 :=
  absurd he (by decide)
private theorem exists_1244 (he : Even 1244) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1244 :=
  ⟨7, 1237, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1245 (he : Even 1245) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1245 :=
  absurd he (by decide)
private theorem exists_1246 (he : Even 1246) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1246 :=
  ⟨17, 1229, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1247 (he : Even 1247) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1247 :=
  absurd he (by decide)
private theorem exists_1248 (he : Even 1248) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1248 :=
  ⟨11, 1237, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1249 (he : Even 1249) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1249 :=
  absurd he (by decide)
private theorem exists_1250 (he : Even 1250) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1250 :=
  ⟨13, 1237, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1251 (he : Even 1251) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1251 :=
  absurd he (by decide)
private theorem exists_1252 (he : Even 1252) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1252 :=
  ⟨3, 1249, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1253 (he : Even 1253) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1253 :=
  absurd he (by decide)
private theorem exists_1254 (he : Even 1254) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1254 :=
  ⟨5, 1249, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1255 (he : Even 1255) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1255 :=
  absurd he (by decide)
private theorem exists_1256 (he : Even 1256) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1256 :=
  ⟨7, 1249, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1257 (he : Even 1257) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1257 :=
  absurd he (by decide)
private theorem exists_1258 (he : Even 1258) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1258 :=
  ⟨29, 1229, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1259 (he : Even 1259) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1259 :=
  absurd he (by decide)
private theorem exists_1260 (he : Even 1260) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1260 :=
  ⟨11, 1249, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1261 (he : Even 1261) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1261 :=
  absurd he (by decide)
private theorem exists_1262 (he : Even 1262) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1262 :=
  ⟨3, 1259, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1263 (he : Even 1263) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1263 :=
  absurd he (by decide)
private theorem exists_1264 (he : Even 1264) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1264 :=
  ⟨5, 1259, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1265 (he : Even 1265) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1265 :=
  absurd he (by decide)
private theorem exists_1266 (he : Even 1266) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1266 :=
  ⟨7, 1259, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1267 (he : Even 1267) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1267 :=
  absurd he (by decide)
private theorem exists_1268 (he : Even 1268) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1268 :=
  ⟨19, 1249, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1269 (he : Even 1269) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1269 :=
  absurd he (by decide)
private theorem exists_1270 (he : Even 1270) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1270 :=
  ⟨11, 1259, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1271 (he : Even 1271) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1271 :=
  absurd he (by decide)
private theorem exists_1272 (he : Even 1272) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1272 :=
  ⟨13, 1259, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1273 (he : Even 1273) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1273 :=
  absurd he (by decide)
private theorem exists_1274 (he : Even 1274) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1274 :=
  ⟨37, 1237, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1275 (he : Even 1275) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1275 :=
  absurd he (by decide)
private theorem exists_1276 (he : Even 1276) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1276 :=
  ⟨17, 1259, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1277 (he : Even 1277) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1277 :=
  absurd he (by decide)
private theorem exists_1278 (he : Even 1278) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1278 :=
  ⟨19, 1259, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1279 (he : Even 1279) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1279 :=
  absurd he (by decide)
private theorem exists_1280 (he : Even 1280) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1280 :=
  ⟨3, 1277, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1281 (he : Even 1281) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1281 :=
  absurd he (by decide)
private theorem exists_1282 (he : Even 1282) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1282 :=
  ⟨3, 1279, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1283 (he : Even 1283) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1283 :=
  absurd he (by decide)
private theorem exists_1284 (he : Even 1284) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1284 :=
  ⟨5, 1279, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1285 (he : Even 1285) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1285 :=
  absurd he (by decide)
private theorem exists_1286 (he : Even 1286) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1286 :=
  ⟨3, 1283, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1287 (he : Even 1287) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1287 :=
  absurd he (by decide)
private theorem exists_1288 (he : Even 1288) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1288 :=
  ⟨5, 1283, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1289 (he : Even 1289) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1289 :=
  absurd he (by decide)
private theorem exists_1290 (he : Even 1290) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1290 :=
  ⟨7, 1283, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1291 (he : Even 1291) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1291 :=
  absurd he (by decide)
private theorem exists_1292 (he : Even 1292) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1292 :=
  ⟨3, 1289, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1293 (he : Even 1293) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1293 :=
  absurd he (by decide)
private theorem exists_1294 (he : Even 1294) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1294 :=
  ⟨3, 1291, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1295 (he : Even 1295) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1295 :=
  absurd he (by decide)
private theorem exists_1296 (he : Even 1296) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1296 :=
  ⟨5, 1291, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1297 (he : Even 1297) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1297 :=
  absurd he (by decide)
private theorem exists_1298 (he : Even 1298) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1298 :=
  ⟨7, 1291, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1299 (he : Even 1299) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1299 :=
  absurd he (by decide)
private theorem exists_1300 (he : Even 1300) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1300 :=
  ⟨3, 1297, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1301 (he : Even 1301) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1301 :=
  absurd he (by decide)
private theorem exists_1302 (he : Even 1302) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1302 :=
  ⟨5, 1297, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_1153_1172 (n : ℕ) (hlo : 1153 ≤ n) (hhi : n ≤ 1172) (he : Even n) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n := by
  interval_cases n
  · exact exists_1153 he
  · exact exists_1154 he
  · exact exists_1155 he
  · exact exists_1156 he
  · exact exists_1157 he
  · exact exists_1158 he
  · exact exists_1159 he
  · exact exists_1160 he
  · exact exists_1161 he
  · exact exists_1162 he
  · exact exists_1163 he
  · exact exists_1164 he
  · exact exists_1165 he
  · exact exists_1166 he
  · exact exists_1167 he
  · exact exists_1168 he
  · exact exists_1169 he
  · exact exists_1170 he
  · exact exists_1171 he
  · exact exists_1172 he
private theorem exists_block_1173_1192 (n : ℕ) (hlo : 1173 ≤ n) (hhi : n ≤ 1192) (he : Even n) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n := by
  interval_cases n
  · exact exists_1173 he
  · exact exists_1174 he
  · exact exists_1175 he
  · exact exists_1176 he
  · exact exists_1177 he
  · exact exists_1178 he
  · exact exists_1179 he
  · exact exists_1180 he
  · exact exists_1181 he
  · exact exists_1182 he
  · exact exists_1183 he
  · exact exists_1184 he
  · exact exists_1185 he
  · exact exists_1186 he
  · exact exists_1187 he
  · exact exists_1188 he
  · exact exists_1189 he
  · exact exists_1190 he
  · exact exists_1191 he
  · exact exists_1192 he
private theorem exists_block_1193_1212 (n : ℕ) (hlo : 1193 ≤ n) (hhi : n ≤ 1212) (he : Even n) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n := by
  interval_cases n
  · exact exists_1193 he
  · exact exists_1194 he
  · exact exists_1195 he
  · exact exists_1196 he
  · exact exists_1197 he
  · exact exists_1198 he
  · exact exists_1199 he
  · exact exists_1200 he
  · exact exists_1201 he
  · exact exists_1202 he
  · exact exists_1203 he
  · exact exists_1204 he
  · exact exists_1205 he
  · exact exists_1206 he
  · exact exists_1207 he
  · exact exists_1208 he
  · exact exists_1209 he
  · exact exists_1210 he
  · exact exists_1211 he
  · exact exists_1212 he
private theorem exists_block_1213_1232 (n : ℕ) (hlo : 1213 ≤ n) (hhi : n ≤ 1232) (he : Even n) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n := by
  interval_cases n
  · exact exists_1213 he
  · exact exists_1214 he
  · exact exists_1215 he
  · exact exists_1216 he
  · exact exists_1217 he
  · exact exists_1218 he
  · exact exists_1219 he
  · exact exists_1220 he
  · exact exists_1221 he
  · exact exists_1222 he
  · exact exists_1223 he
  · exact exists_1224 he
  · exact exists_1225 he
  · exact exists_1226 he
  · exact exists_1227 he
  · exact exists_1228 he
  · exact exists_1229 he
  · exact exists_1230 he
  · exact exists_1231 he
  · exact exists_1232 he
private theorem exists_block_1233_1252 (n : ℕ) (hlo : 1233 ≤ n) (hhi : n ≤ 1252) (he : Even n) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n := by
  interval_cases n
  · exact exists_1233 he
  · exact exists_1234 he
  · exact exists_1235 he
  · exact exists_1236 he
  · exact exists_1237 he
  · exact exists_1238 he
  · exact exists_1239 he
  · exact exists_1240 he
  · exact exists_1241 he
  · exact exists_1242 he
  · exact exists_1243 he
  · exact exists_1244 he
  · exact exists_1245 he
  · exact exists_1246 he
  · exact exists_1247 he
  · exact exists_1248 he
  · exact exists_1249 he
  · exact exists_1250 he
  · exact exists_1251 he
  · exact exists_1252 he
private theorem exists_block_1253_1272 (n : ℕ) (hlo : 1253 ≤ n) (hhi : n ≤ 1272) (he : Even n) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n := by
  interval_cases n
  · exact exists_1253 he
  · exact exists_1254 he
  · exact exists_1255 he
  · exact exists_1256 he
  · exact exists_1257 he
  · exact exists_1258 he
  · exact exists_1259 he
  · exact exists_1260 he
  · exact exists_1261 he
  · exact exists_1262 he
  · exact exists_1263 he
  · exact exists_1264 he
  · exact exists_1265 he
  · exact exists_1266 he
  · exact exists_1267 he
  · exact exists_1268 he
  · exact exists_1269 he
  · exact exists_1270 he
  · exact exists_1271 he
  · exact exists_1272 he
private theorem exists_block_1273_1292 (n : ℕ) (hlo : 1273 ≤ n) (hhi : n ≤ 1292) (he : Even n) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n := by
  interval_cases n
  · exact exists_1273 he
  · exact exists_1274 he
  · exact exists_1275 he
  · exact exists_1276 he
  · exact exists_1277 he
  · exact exists_1278 he
  · exact exists_1279 he
  · exact exists_1280 he
  · exact exists_1281 he
  · exact exists_1282 he
  · exact exists_1283 he
  · exact exists_1284 he
  · exact exists_1285 he
  · exact exists_1286 he
  · exact exists_1287 he
  · exact exists_1288 he
  · exact exists_1289 he
  · exact exists_1290 he
  · exact exists_1291 he
  · exact exists_1292 he
private theorem exists_block_1293_1302 (n : ℕ) (hlo : 1293 ≤ n) (hhi : n ≤ 1302) (he : Even n) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n := by
  interval_cases n
  · exact exists_1293 he
  · exact exists_1294 he
  · exact exists_1295 he
  · exact exists_1296 he
  · exact exists_1297 he
  · exact exists_1298 he
  · exact exists_1299 he
  · exact exists_1300 he
  · exact exists_1301 he
  · exact exists_1302 he

private theorem exists_of_range (n : ℕ) (hn : 1152 < n) (hN : n ≤ 1302) (he : Even n) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n := by
  rcases Nat.lt_or_ge n 1173 with h1173 | h1173
  · exact exists_block_1153_1172 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h1173) he
  rcases Nat.lt_or_ge n 1193 with h1193 | h1193
  · exact exists_block_1173_1192 n h1173 (Nat.lt_succ_iff.mp h1193) he
  rcases Nat.lt_or_ge n 1213 with h1213 | h1213
  · exact exists_block_1193_1212 n h1193 (Nat.lt_succ_iff.mp h1213) he
  rcases Nat.lt_or_ge n 1233 with h1233 | h1233
  · exact exists_block_1213_1232 n h1213 (Nat.lt_succ_iff.mp h1233) he
  rcases Nat.lt_or_ge n 1253 with h1253 | h1253
  · exact exists_block_1233_1252 n h1233 (Nat.lt_succ_iff.mp h1253) he
  rcases Nat.lt_or_ge n 1273 with h1273 | h1273
  · exact exists_block_1253_1272 n h1253 (Nat.lt_succ_iff.mp h1273) he
  rcases Nat.lt_or_ge n 1293 with h1293 | h1293
  · exact exists_block_1273_1292 n h1273 (Nat.lt_succ_iff.mp h1293) he
  exact exists_block_1293_1302 n h1293 hN he

def H1 : Prop :=
  ∀ n : ℕ, 1152 < n → n ≤ 1302 → Even n → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n

def H2 : Prop :=
  ∀ n : ℕ, 1302 < n → 2 < n → Even n → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n

theorem H1_holds : H1 := by
  intro n hn hN he
  exact exists_of_range n hn hN he

theorem main : H1 → H2 → OMA.R_oeis_a000954_R1_H2_R1.H2 := by
  intro h1 h2 n ht he hn
  rcases Nat.lt_or_ge 1302 n with h | h
  · exact h2 n h ht he
  · exact h1 n hn h he

end OMA.R_oeis_a000954_R1_H2_R1_H2_R1
