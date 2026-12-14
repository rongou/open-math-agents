import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1

/-!
Step proof for Erdos19.erdos_19.R2.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H2.R1.H3 (n = 13, |⋃ L₃| = 11, ∃ b, 6 ≤ |b|).
-/

open Finset
open scoped Classical

namespace E19Cert13_H3_w11_b6

def encode13 (A : Finset (Fin 13)) : Nat :=
  A.fold (· ||| ·) 0 (fun i => 2 ^ i.val)

def decode13 (mask : Nat) : Finset (Fin 13) :=
  univ.filter (fun i => mask.testBit i.val)

def count13 (mask : Nat) : Nat := mask.bitIndices.length

theorem testBit_encode13_nat (A : Finset (Fin 13)) (j : Nat) :
    (encode13 A).testBit j = true ↔ ∃ i ∈ A, i.val = j := by
  induction A using Finset.induction_on with
  | empty => simp [encode13]
  | @insert a A ha ih =>
    rw [show encode13 (insert a A) = 2 ^ a.val ||| encode13 A from fold_insert ha,
      Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq, ih]
    simp

theorem testBit_encode13 (A : Finset (Fin 13)) (i : Fin 13) :
    (encode13 A).testBit i.val = true ↔ i ∈ A := by
  rw [testBit_encode13_nat]
  exact ⟨fun ⟨j, hj, e⟩ => (Fin.ext e : j = i) ▸ hj, fun hi => ⟨i, hi, rfl⟩⟩

theorem encode13_lt_of_dom {A : Finset (Fin 13)} (hdom : ∀ x ∈ A, x.val < 11) :
    encode13 A < 2048 := by
  change encode13 A < 2 ^ 11
  induction A using Finset.induction_on with
  | empty => simp [encode13]
  | @insert a A ha ih =>
    rw [show encode13 (insert a A) = 2 ^ a.val ||| encode13 A from fold_insert ha]
    exact Nat.or_lt_two_pow
      (Nat.pow_lt_pow_right (by decide : 1 < 2) (hdom a (mem_insert_self _ _)))
      (ih (fun x hx => hdom x (mem_insert_of_mem hx)))

theorem decode13_dom {mask : Nat} (hlt : mask < 2048) :
    ∀ x ∈ decode13 mask, x.val < 11 := by
  intro x hx
  have ht : mask.testBit x.val = true := (mem_filter.mp hx).2
  by_contra hge
  have := Nat.testBit_lt_two_pow
    (hlt.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 11 ≤ x.val)))
  rw [this] at ht; contradiction

theorem decode13_encode13 (A : Finset (Fin 13)) : decode13 (encode13 A) = A := by
  ext i; simp [decode13, testBit_encode13]

theorem encode13_injective : Function.Injective encode13 := by
  intro A B eq; simpa only [decode13_encode13] using congrArg decode13 eq

theorem encode13_decode13 {mask : Nat} (lt : mask < 8192) : encode13 (decode13 mask) = mask := by
  apply Nat.eq_of_testBit_eq; intro j; apply Bool.eq_iff_iff.mpr; rw [testBit_encode13_nat]
  by_cases hj : j < 13
  · constructor
    · rintro ⟨i, hi, rfl⟩; exact (mem_filter.mp hi).2
    · intro hb; exact ⟨⟨j, hj⟩, mem_filter.mpr ⟨mem_univ _, hb⟩, rfl⟩
  · have h := Nat.testBit_lt_two_pow (lt.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 13 ≤ j)))
    rw [h]; simp only [Bool.false_eq_true, iff_false, not_exists]
    rintro i ⟨_, he⟩; have := i.isLt; omega

theorem encode13_inter (A B : Finset (Fin 13)) : encode13 (A ∩ B) = encode13 A &&& encode13 B := by
  apply Nat.eq_of_testBit_eq; intro j; apply Bool.eq_iff_iff.mpr
  rw [Nat.testBit_and, Bool.and_eq_true, testBit_encode13_nat, testBit_encode13_nat, testBit_encode13_nat]
  constructor
  · rintro ⟨i, hi, e⟩; exact ⟨⟨i, (mem_inter.mp hi).1, e⟩, ⟨i, (mem_inter.mp hi).2, e⟩⟩
  · rintro ⟨⟨i, hi, e⟩, ⟨k, hk, f⟩⟩; exact ⟨i, mem_inter.mpr ⟨hi, (Fin.ext (e.trans f.symm) : i = k) ▸ hk⟩, e⟩

theorem count13_encode13 (A : Finset (Fin 13)) : count13 (encode13 A) = A.card := by
  have eq : (encode13 A).bitIndices.toFinset = A.image Fin.val := by
    ext j; simp only [List.mem_toFinset, Nat.mem_bitIndices, testBit_encode13_nat, mem_image]
  have h := congrArg Finset.card eq
  simpa only [count13, List.card_toFinset, List.dedup_eq_self.mpr Nat.bitIndices_nodup,
    card_image_of_injective _ Fin.val_injective] using h

theorem encode13_eq_zero (A : Finset (Fin 13)) : encode13 A = 0 ↔ A = ∅ := by
  have zero : encode13 (∅ : Finset (Fin 13)) = 0 := rfl
  rw [← zero, encode13_injective.eq_iff]

theorem inter13_nonzero_iff (A B : Finset (Fin 13)) :
    (encode13 A &&& encode13 B) ≠ 0 ↔ (A ∩ B).Nonempty := by
  rw [← encode13_inter, ne_eq, encode13_eq_zero, nonempty_iff_ne_empty]

theorem encode13_pair (i j : Fin 13) (hne : i ≠ j) : encode13 {i, j} = 2 ^ i.val ||| 2 ^ j.val := by
  simp [encode13, fold_insert, hne]

theorem pair13_mask_iff (A : Finset (Fin 13)) :
    A.card = 2 ↔ ∃ i j : Fin 13, i < j ∧ encode13 A = 2 ^ i.val ||| 2 ^ j.val := by
  constructor
  · intro h; obtain ⟨i, j, hn, rfl⟩ := card_eq_two.mp h
    rcases lt_or_gt_of_ne hn with lo | hi
    · exact ⟨i, j, lo, encode13_pair i j hn⟩
    · exact ⟨j, i, hi, (encode13_pair i j hn).trans (Nat.or_comm _ _)⟩
  · rintro ⟨i, j, lo, e⟩
    have eq : A = {i, j} := encode13_injective (e.trans (encode13_pair i j lo.ne).symm)
    rw [eq, card_pair lo.ne]

def clearBit (x : Nat) : Nat := x &&& (x - 1)

theorem count13_clear (x : Nat) : count13 (clearBit x) = count13 x - 1 := by
  induction x using Nat.binaryRec with
  | zero => simp [count13, clearBit]
  | bit b x ih =>
    cases b
    · by_cases h : x = 0
      · subst x; simp [count13, clearBit]
      have pred : Nat.bit false x - 1 = Nat.bit true (x - 1) := by change 2 * x - 1 = 2 * (x - 1) + 1; omega
      have eq : clearBit (Nat.bit false x) = Nat.bit false (clearBit x) := by
        simp only [clearBit, pred, Nat.land_bit, Bool.false_and]
      simpa only [eq, count13, Nat.bitIndices_bit_false, List.length_map] using ih
    · have pred : Nat.bit true x - 1 = Nat.bit false x := by change 2 * x + 1 - 1 = 2 * x; omega
      have eq : clearBit (Nat.bit true x) = Nat.bit false x := by
        simp only [clearBit, pred, Nat.land_bit, Bool.true_and, Nat.and_self]
      rw [eq]; simp only [count13, Nat.bitIndices_bit_true, Nat.bitIndices_bit_false,
        List.length_cons, List.length_map, Nat.add_sub_cancel]

theorem count13_zero_iff (x : Nat) : count13 x = 0 ↔ x = 0 := by
  constructor
  · intro h; have empty : x.bitIndices = [] := List.length_eq_zero_iff.mp h
    have s := Nat.sum_map_two_pow_bitIndices x
    simpa only [empty, List.map_nil, List.sum_nil] using s.symm
  · rintro rfl; simp [count13]

theorem clearBit_zero_iff (x : Nat) : (clearBit x == 0) = true ↔ count13 x ≤ 1 := by
  rw [beq_iff_eq, ← count13_zero_iff, count13_clear]; omega

def eligible13 (F : Finset (Finset (Fin 13))) (A : Finset (Fin 13)) : Prop :=
  A ∈ F ∨ (A.card = 2 ∧ ∀ U ∈ F, (A ∩ U).card ≤ 1)

def stateOf13 (blocks : List Nat) : Finset (Finset (Fin 13)) :=
  blocks.toFinset.image decode13

def quickFits (blocks : List Nat) (b : Nat) : Bool :=
  blocks.all (fun u => clearBit (b &&& u) == 0)

def allPairs13 : List Nat := [3,5,9,17,33,65,129,257,513,1025,2049,4097,6,10,18,34,66,130,258,514,1026,2050,4098,12,20,36,68,132,260,516,1028,2052,4100,24,40,72,136,264,520,1032,2056,4104,48,80,144,272,528,1040,2064,4112,96,160,288,544,1056,2080,4128,192,320,576,1088,2112,4160,384,640,1152,2176,4224,768,1280,2304,4352,1536,2560,4608,3072,5120,6144]

theorem mem_allPairs13 (i j : Fin 13) (hij : i < j) :
    (2 ^ i.val ||| 2 ^ j.val) ∈ allPairs13 := by
  revert i j hij; decide

def popM (x : Nat) : Nat :=
  (x &&& 1) + ((x >>> 1) &&& 1) + ((x >>> 2) &&& 1) + ((x >>> 3) &&& 1) + ((x >>> 4) &&& 1) + ((x >>> 5) &&& 1) + ((x >>> 6) &&& 1) + ((x >>> 7) &&& 1) + ((x >>> 8) &&& 1) + ((x >>> 9) &&& 1) + ((x >>> 10) &&& 1)

set_option maxHeartbeats 16000000 in
theorem popM_eq_count13 (x : Nat) (hx : x < 2048) : popM x = count13 x := by
  have hall : (List.range 2048).all (fun t => popM t == count13 t) = true := by
    decide +kernel
  exact beq_iff_eq.mp (List.all_eq_true.mp hall x (List.mem_range.mpr hx))

def candOfSize : Nat → List Nat
  | 3 => [7,11,13,14,19,21,22,25,26,28,35,37,38,41,42,44,49,50,52,56,67,69,70,73,74,76,81,82,84,88,97,98,100,104,112,131,133,134,137,138,140,145,146,148,152,161,162,164,168,176,193,194,196,200,208,224,259,261,262,265,266,268,273,274,276,280,289,290,292,296,304,321,322,324,328,336,352,385,386,388,392,400,416,448,515,517,518,521,522,524,529,530,532,536,545,546,548,552,560,577,578,580,584,592,608,641,642,644,648,656,672,704,769,770,772,776,784,800,832,896,1027,1029,1030,1033,1034,1036,1041,1042,1044,1048,1057,1058,1060,1064,1072,1089,1090,1092,1096,1104,1120,1153,1154,1156,1160,1168,1184,1216,1281,1282,1284,1288,1296,1312,1344,1408,1537,1538,1540,1544,1552,1568,1600,1664,1792]
  | 4 => [15,23,27,29,30,39,43,45,46,51,53,54,57,58,60,71,75,77,78,83,85,86,89,90,92,99,101,102,105,106,108,113,114,116,120,135,139,141,142,147,149,150,153,154,156,163,165,166,169,170,172,177,178,180,184,195,197,198,201,202,204,209,210,212,216,225,226,228,232,240,263,267,269,270,275,277,278,281,282,284,291,293,294,297,298,300,305,306,308,312,323,325,326,329,330,332,337,338,340,344,353,354,356,360,368,387,389,390,393,394,396,401,402,404,408,417,418,420,424,432,449,450,452,456,464,480,519,523,525,526,531,533,534,537,538,540,547,549,550,553,554,556,561,562,564,568,579,581,582,585,586,588,593,594,596,600,609,610,612,616,624,643,645,646,649,650,652,657,658,660,664,673,674,676,680,688,705,706,708,712,720,736,771,773,774,777,778,780,785,786,788,792,801,802,804,808,816,833,834,836,840,848,864,897,898,900,904,912,928,960,1031,1035,1037,1038,1043,1045,1046,1049,1050,1052,1059,1061,1062,1065,1066,1068,1073,1074,1076,1080,1091,1093,1094,1097,1098,1100,1105,1106,1108,1112,1121,1122,1124,1128,1136,1155,1157,1158,1161,1162,1164,1169,1170,1172,1176,1185,1186,1188,1192,1200,1217,1218,1220,1224,1232,1248,1283,1285,1286,1289,1290,1292,1297,1298,1300,1304,1313,1314,1316,1320,1328,1345,1346,1348,1352,1360,1376,1409,1410,1412,1416,1424,1440,1472,1539,1541,1542,1545,1546,1548,1553,1554,1556,1560,1569,1570,1572,1576,1584,1601,1602,1604,1608,1616,1632,1665,1666,1668,1672,1680,1696,1728,1793,1794,1796,1800,1808,1824,1856,1920]
  | 5 => [31,47,55,59,61,62,79,87,91,93,94,103,107,109,110,115,117,118,121,122,124,143,151,155,157,158,167,171,173,174,179,181,182,185,186,188,199,203,205,206,211,213,214,217,218,220,227,229,230,233,234,236,241,242,244,248,271,279,283,285,286,295,299,301,302,307,309,310,313,314,316,327,331,333,334,339,341,342,345,346,348,355,357,358,361,362,364,369,370,372,376,391,395,397,398,403,405,406,409,410,412,419,421,422,425,426,428,433,434,436,440,451,453,454,457,458,460,465,466,468,472,481,482,484,488,496,527,535,539,541,542,551,555,557,558,563,565,566,569,570,572,583,587,589,590,595,597,598,601,602,604,611,613,614,617,618,620,625,626,628,632,647,651,653,654,659,661,662,665,666,668,675,677,678,681,682,684,689,690,692,696,707,709,710,713,714,716,721,722,724,728,737,738,740,744,752,775,779,781,782,787,789,790,793,794,796,803,805,806,809,810,812,817,818,820,824,835,837,838,841,842,844,849,850,852,856,865,866,868,872,880,899,901,902,905,906,908,913,914,916,920,929,930,932,936,944,961,962,964,968,976,992,1039,1047,1051,1053,1054,1063,1067,1069,1070,1075,1077,1078,1081,1082,1084,1095,1099,1101,1102,1107,1109,1110,1113,1114,1116,1123,1125,1126,1129,1130,1132,1137,1138,1140,1144,1159,1163,1165,1166,1171,1173,1174,1177,1178,1180,1187,1189,1190,1193,1194,1196,1201,1202,1204,1208,1219,1221,1222,1225,1226,1228,1233,1234,1236,1240,1249,1250,1252,1256,1264,1287,1291,1293,1294,1299,1301,1302,1305,1306,1308,1315,1317,1318,1321,1322,1324,1329,1330,1332,1336,1347,1349,1350,1353,1354,1356,1361,1362,1364,1368,1377,1378,1380,1384,1392,1411,1413,1414,1417,1418,1420,1425,1426,1428,1432,1441,1442,1444,1448,1456,1473,1474,1476,1480,1488,1504,1543,1547,1549,1550,1555,1557,1558,1561,1562,1564,1571,1573,1574,1577,1578,1580,1585,1586,1588,1592,1603,1605,1606,1609,1610,1612,1617,1618,1620,1624,1633,1634,1636,1640,1648,1667,1669,1670,1673,1674,1676,1681,1682,1684,1688,1697,1698,1700,1704,1712,1729,1730,1732,1736,1744,1760,1795,1797,1798,1801,1802,1804,1809,1810,1812,1816,1825,1826,1828,1832,1840,1857,1858,1860,1864,1872,1888,1921,1922,1924,1928,1936,1952,1984]
  | 6 => [63,95,111,119,123,125,126,159,175,183,187,189,190,207,215,219,221,222,231,235,237,238,243,245,246,249,250,252,287,303,311,315,317,318,335,343,347,349,350,359,363,365,366,371,373,374,377,378,380,399,407,411,413,414,423,427,429,430,435,437,438,441,442,444,455,459,461,462,467,469,470,473,474,476,483,485,486,489,490,492,497,498,500,504,543,559,567,571,573,574,591,599,603,605,606,615,619,621,622,627,629,630,633,634,636,655,663,667,669,670,679,683,685,686,691,693,694,697,698,700,711,715,717,718,723,725,726,729,730,732,739,741,742,745,746,748,753,754,756,760,783,791,795,797,798,807,811,813,814,819,821,822,825,826,828,839,843,845,846,851,853,854,857,858,860,867,869,870,873,874,876,881,882,884,888,903,907,909,910,915,917,918,921,922,924,931,933,934,937,938,940,945,946,948,952,963,965,966,969,970,972,977,978,980,984,993,994,996,1000,1008,1055,1071,1079,1083,1085,1086,1103,1111,1115,1117,1118,1127,1131,1133,1134,1139,1141,1142,1145,1146,1148,1167,1175,1179,1181,1182,1191,1195,1197,1198,1203,1205,1206,1209,1210,1212,1223,1227,1229,1230,1235,1237,1238,1241,1242,1244,1251,1253,1254,1257,1258,1260,1265,1266,1268,1272,1295,1303,1307,1309,1310,1319,1323,1325,1326,1331,1333,1334,1337,1338,1340,1351,1355,1357,1358,1363,1365,1366,1369,1370,1372,1379,1381,1382,1385,1386,1388,1393,1394,1396,1400,1415,1419,1421,1422,1427,1429,1430,1433,1434,1436,1443,1445,1446,1449,1450,1452,1457,1458,1460,1464,1475,1477,1478,1481,1482,1484,1489,1490,1492,1496,1505,1506,1508,1512,1520,1551,1559,1563,1565,1566,1575,1579,1581,1582,1587,1589,1590,1593,1594,1596,1607,1611,1613,1614,1619,1621,1622,1625,1626,1628,1635,1637,1638,1641,1642,1644,1649,1650,1652,1656,1671,1675,1677,1678,1683,1685,1686,1689,1690,1692,1699,1701,1702,1705,1706,1708,1713,1714,1716,1720,1731,1733,1734,1737,1738,1740,1745,1746,1748,1752,1761,1762,1764,1768,1776,1799,1803,1805,1806,1811,1813,1814,1817,1818,1820,1827,1829,1830,1833,1834,1836,1841,1842,1844,1848,1859,1861,1862,1865,1866,1868,1873,1874,1876,1880,1889,1890,1892,1896,1904,1923,1925,1926,1929,1930,1932,1937,1938,1940,1944,1953,1954,1956,1960,1968,1985,1986,1988,1992,2000,2016]
  | _ => []

def candsLe (ms : Nat) : List Nat :=
  (if 6 ≤ ms then candOfSize 6 else []) ++
  (if 5 ≤ ms then candOfSize 5 else []) ++
  (if 4 ≤ ms then candOfSize 4 else []) ++
  (if 3 ≤ ms then candOfSize 3 else [])

def checkSizeList (k : Nat) : Nat → Nat → List Nat → Bool
  | _, 0, _ => true
  | cur, rem + 1, xs =>
      if popM cur == k then
        match xs with
        | y :: ys => (y == cur) && checkSizeList k (cur + 1) rem ys
        | [] => false
      else
        checkSizeList k (cur + 1) rem xs

theorem checkSizeList_mem (k start len : Nat) (xs : List Nat)
    (h : checkSizeList k start len xs = true) (x : Nat)
    (hlo : start ≤ x) (hhi : x < start + len) (hk : popM x = k) : x ∈ xs := by
  induction len generalizing start xs with
  | zero => omega
  | succ n ih =>
    unfold checkSizeList at h
    by_cases hcur : popM start = k
    · rw [if_pos (beq_iff_eq.mpr hcur)] at h
      cases xs with
      | nil => simp at h
      | cons y ys =>
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        by_cases hxs : x = start
        · subst hxs; rw [h.1]; exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (ih (start + 1) ys h.2 (by omega) (by omega))
    · rw [if_neg (mt beq_iff_eq.mp hcur)] at h
      by_cases hxs : x = start
      · subst hxs; exact absurd hk hcur
      · exact ih (start + 1) xs h (by omega) (by omega)

set_option maxHeartbeats 8000000 in
private theorem check_cand_3 : checkSizeList 3 0 2048 (candOfSize 3) = true := by decide +kernel
set_option maxHeartbeats 8000000 in
private theorem check_cand_4 : checkSizeList 4 0 2048 (candOfSize 4) = true := by decide +kernel
set_option maxHeartbeats 8000000 in
private theorem check_cand_5 : checkSizeList 5 0 2048 (candOfSize 5) = true := by decide +kernel
set_option maxHeartbeats 8000000 in
private theorem check_cand_6 : checkSizeList 6 0 2048 (candOfSize 6) = true := by decide +kernel

theorem mem_candOfSize (x : Nat) (hlt : x < 2048) (h3 : 3 ≤ popM x) (hmax : popM x ≤ 6) :
    x ∈ candOfSize (popM x) := by
  generalize hk : popM x = k at h3 hmax ⊢
  interval_cases k
  · exact checkSizeList_mem 3 0 2048 (candOfSize 3) check_cand_3 x (Nat.zero_le _) hlt hk
  · exact checkSizeList_mem 4 0 2048 (candOfSize 4) check_cand_4 x (Nat.zero_le _) hlt hk
  · exact checkSizeList_mem 5 0 2048 (candOfSize 5) check_cand_5 x (Nat.zero_le _) hlt hk
  · exact checkSizeList_mem 6 0 2048 (candOfSize 6) check_cand_6 x (Nat.zero_le _) hlt hk

theorem mem_candsLe (x ms : Nat) (hlt : x < 2048)
    (h3 : 3 ≤ popM x) (hle : popM x ≤ ms) (hmax : popM x ≤ 6) :
    x ∈ candsLe ms := by
  have hm := mem_candOfSize x hlt h3 hmax
  generalize hk : popM x = k at h3 hle hmax hm
  interval_cases k <;> simp [candsLe, hle, hm]

/- Relabeling Helpers on Fin 13 -/

theorem card_prefix_eq (k : Nat) (hk : k ≤ 13) :
    (Finset.univ.filter (fun i : Fin 13 => i.val < k)).card = k := by
  interval_cases k <;> decide

theorem card_le_of_dom {A : Finset (Fin 13)} (hdom : ∀ x ∈ A, x.val < 11) :
    A.card ≤ 11 := by
  have hsub : A ⊆ Finset.univ.filter (fun i : Fin 13 => i.val < 11) :=
    fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdom x hx⟩
  calc A.card ≤ (Finset.univ.filter (fun i : Fin 13 => i.val < 11)).card := Finset.card_le_card hsub
    _ = 11 := card_prefix_eq 11 (by decide)

theorem card_sdiff_sub {s t : Finset (Fin 13)} (h : s ⊆ t) :
    (t \ s).card = t.card - s.card := by
  rw [Finset.card_sdiff, Finset.inter_eq_left.mpr h]

theorem relabel_support_lt (W : Finset (Fin 13)) (hW : W.card ≤ 11) :
    ∃ e : Fin 13 ≃ Fin 13, ∀ x ∈ W, (e x).val < 11 := by
  let S : Finset (Fin 13) := Finset.univ.filter (fun i : Fin 13 => i.val < 11)
  have hS : S.card = 11 := card_prefix_eq 11 (by decide)
  obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq (hW.trans_eq hS.symm)
  have hcomp_card : (Finset.univ \ W).card = (Finset.univ \ T).card := by
    rw [card_sdiff_sub (Finset.subset_univ W), card_sdiff_sub (Finset.subset_univ T), hTcard]
  have e1 : {x : Fin 13 // x ∈ W} ≃ {x : Fin 13 // x ∈ T} :=
    Fintype.equivOfCardEq (by simp [hTcard])
  have e2 : {x : Fin 13 // x ∉ W} ≃ {x : Fin 13 // x ∉ T} := by
    refine Fintype.equivOfCardEq ?_
    have hcW : Fintype.card {x : Fin 13 // x ∉ W} = (Finset.univ \ W).card := by
      rw [Fintype.card_subtype]; congr 1; ext x; simp
    have hcT : Fintype.card {x : Fin 13 // x ∉ T} = (Finset.univ \ T).card := by
      rw [Fintype.card_subtype]; congr 1; ext x; simp
    rw [hcW, hcT, hcomp_card]
  let e : Fin 13 ≃ Fin 13 :=
    (Equiv.sumCompl (· ∈ W)).symm.trans ((Equiv.sumCongr e1 e2).trans (Equiv.sumCompl (· ∈ T)))
  refine ⟨e, ?_⟩
  intro x hx
  have hmem : e x ∈ T := by
    simp only [e, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_pos hx, Equiv.sumCongr_apply,
      Sum.map_inl, Equiv.sumCompl_apply_inl]
    exact (e1 ⟨x, hx⟩).property
  exact (Finset.mem_filter.mp (hTS hmem)).2

theorem relabel_support_and_block (W b : Finset (Fin 13)) (hbW : b ⊆ W) (hW : W.card ≤ 11) :
    ∃ e : Fin 13 ≃ Fin 13, (∀ x ∈ W, (e x).val < 11) ∧ (∀ x ∈ b, (e x).val < b.card) := by
  have hb_le : b.card ≤ 13 := le_trans (Finset.card_le_card (Finset.subset_univ b)) (by decide)
  have hb_le_W : b.card ≤ W.card := Finset.card_le_card hbW
  let P1 : Finset (Fin 13) := Finset.univ.filter (fun i : Fin 13 => i.val < b.card)
  let P2 : Finset (Fin 13) := Finset.univ.filter (fun i : Fin 13 => b.card ≤ i.val ∧ i.val < W.card)
  let P3 : Finset (Fin 13) := Finset.univ.filter (fun i : Fin 13 => W.card ≤ i.val)
  have hP1 : P1.card = b.card := card_prefix_eq b.card hb_le
  have hP12_union : P1 ∪ P2 = Finset.univ.filter (fun i : Fin 13 => i.val < W.card) := by
    ext i; simp only [P1, P2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  have hP12_disj : Disjoint P1 P2 := by
    rw [Finset.disjoint_left]; intro i hi1 hi2
    simp only [P1, P2, Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2; omega
  have hP2 : P2.card = (W \ b).card := by
    have hu := Finset.card_union_of_disjoint hP12_disj
    rw [hP12_union, card_prefix_eq W.card (by omega), hP1] at hu
    rw [card_sdiff_sub hbW]; omega
  have hP3 : P3.card = (Finset.univ \ W).card := by
    have hP3eq : P3 = Finset.univ \ (P1 ∪ P2) := by
      ext i; rw [hP12_union]; simp only [P3, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [hP3eq, card_sdiff_sub (Finset.subset_univ _), hP12_union,
      card_prefix_eq W.card (by omega), card_sdiff_sub (Finset.subset_univ W)]
  have e1 : ↥b ≃ ↥P1 := Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hP1])
  have e2 : ↥(W \ b) ≃ ↥P2 := Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hP2])
  have e3 : ↥(Finset.univ \ W) ≃ ↥P3 := Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hP3])
  let f : Fin 13 → Fin 13 := fun x =>
    if h1 : x ∈ b then (e1 ⟨x, h1⟩).val
    else if h2 : x ∈ W then (e2 ⟨x, Finset.mem_sdiff.mpr ⟨h2, h1⟩⟩).val
    else (e3 ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h2⟩⟩).val
  have hf_inj : Function.Injective f := by
    intro x y hxy
    by_cases hx1 : x ∈ b <;> by_cases hy1 : y ∈ b
    · simp only [f, dif_pos hx1, dif_pos hy1] at hxy
      exact congrArg Subtype.val (e1.injective (Subtype.ext hxy))
    · by_cases hy2 : y ∈ W
      · simp only [f, dif_pos hx1, dif_neg hy1, dif_pos hy2] at hxy
        have h1 := (Finset.mem_filter.mp (e1 ⟨x, hx1⟩).property).2
        have h2 := (Finset.mem_filter.mp (e2 ⟨y, Finset.mem_sdiff.mpr ⟨hy2, hy1⟩⟩).property).2
        rw [hxy] at h1; omega
      · simp only [f, dif_pos hx1, dif_neg hy1, dif_neg hy2] at hxy
        have h1 := (Finset.mem_filter.mp (e1 ⟨x, hx1⟩).property).2
        have h3 := (Finset.mem_filter.mp (e3 ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy2⟩⟩).property).2
        rw [hxy] at h1; omega
    · by_cases hx2 : x ∈ W
      · simp only [f, dif_neg hx1, dif_pos hx2, dif_pos hy1] at hxy
        have h2 := (Finset.mem_filter.mp (e2 ⟨x, Finset.mem_sdiff.mpr ⟨hx2, hx1⟩⟩).property).2
        have h1 := (Finset.mem_filter.mp (e1 ⟨y, hy1⟩).property).2
        rw [hxy] at h2; omega
      · simp only [f, dif_neg hx1, dif_neg hx2, dif_pos hy1] at hxy
        have h3 := (Finset.mem_filter.mp (e3 ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx2⟩⟩).property).2
        have h1 := (Finset.mem_filter.mp (e1 ⟨y, hy1⟩).property).2
        rw [hxy] at h3; omega
    · by_cases hx2 : x ∈ W <;> by_cases hy2 : y ∈ W
      · simp only [f, dif_neg hx1, dif_pos hx2, dif_neg hy1, dif_pos hy2] at hxy
        exact congrArg Subtype.val (e2.injective (Subtype.ext hxy))
      · simp only [f, dif_neg hx1, dif_pos hx2, dif_neg hy1, dif_neg hy2] at hxy
        have h2 := (Finset.mem_filter.mp (e2 ⟨x, Finset.mem_sdiff.mpr ⟨hx2, hx1⟩⟩).property).2
        have h3 := (Finset.mem_filter.mp (e3 ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy2⟩⟩).property).2
        rw [hxy] at h2; omega
      · simp only [f, dif_neg hx1, dif_neg hx2, dif_neg hy1, dif_pos hy2] at hxy
        have h3 := (Finset.mem_filter.mp (e3 ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx2⟩⟩).property).2
        have h2 := (Finset.mem_filter.mp (e2 ⟨y, Finset.mem_sdiff.mpr ⟨hy2, hy1⟩⟩).property).2
        rw [hxy] at h3; omega
      · simp only [f, dif_neg hx1, dif_neg hx2, dif_neg hy1, dif_neg hy2] at hxy
        exact congrArg Subtype.val (e3.injective (Subtype.ext hxy))
  let e : Fin 13 ≃ Fin 13 := Equiv.ofBijective f ⟨hf_inj, Finite.injective_iff_surjective.mp hf_inj⟩
  have he_eq : ∀ x, e x = f x := fun _ => rfl
  refine ⟨e, ?_, ?_⟩
  · intro x hx
    rw [he_eq]
    by_cases h1 : x ∈ b
    · simp only [f, dif_pos h1]
      have := (Finset.mem_filter.mp (e1 ⟨x, h1⟩).property).2; omega
    · simp only [f, dif_neg h1, dif_pos hx]
      have := (Finset.mem_filter.mp (e2 ⟨x, Finset.mem_sdiff.mpr ⟨hx, h1⟩⟩).property).2; omega
  · intro x hx
    rw [he_eq]; simp only [f, dif_pos hx]
    exact (Finset.mem_filter.mp (e1 ⟨x, hx⟩).property).2

/- Balanced Binary Tree for O(log N) State Lookup -/

inductive BTree (α : Type) where
  | nil : BTree α
  | leaf : α → BTree α
  | node : BTree α → BTree α → BTree α

def BTree.get? {α : Type} : BTree α → Nat → Option α
  | .nil, _ => none
  | .leaf a, 0 => some a
  | .leaf _, _ => none
  | .node l r, idx =>
      if (idx &&& 1) == 0 then l.get? (idx >>> 1) else r.get? (idx >>> 1)

/- Permutations on Fin 11 extended to Fin 13 -/

def posM (w i : Nat) : Nat := (w >>> (4 * i)) &&& 15

def permuteM (pos : Nat → Nat) (mask : Nat) : Nat :=
  (decode13 mask).fold (· ||| ·) 0 (fun i => 2 ^ pos i.val)

def permuteMBits (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 x : Nat) : Nat :=
  (if (x &&& 1) != 0 then b0 else 0) |||
  (if (x &&& 2) != 0 then b1 else 0) |||
  (if (x &&& 4) != 0 then b2 else 0) |||
  (if (x &&& 8) != 0 then b3 else 0) |||
  (if (x &&& 16) != 0 then b4 else 0) |||
  (if (x &&& 32) != 0 then b5 else 0) |||
  (if (x &&& 64) != 0 then b6 else 0) |||
  (if (x &&& 128) != 0 then b7 else 0) |||
  (if (x &&& 256) != 0 then b8 else 0) |||
  (if (x &&& 512) != 0 then b9 else 0) |||
  (if (x &&& 1024) != 0 then b10 else 0)

private theorem and_two_pow_ne_zero (x i : Nat) :
    ((x &&& (1 <<< i)) != 0) = x.testBit i := by
  rw [Nat.shiftLeft_eq, one_mul]
  apply Bool.eq_iff_iff.mpr; rw [bne_iff_ne, ne_eq]
  constructor
  · intro hne; by_contra hf; apply hne; apply Nat.eq_of_testBit_eq; intro k
    rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
    by_cases hik : i = k
    · subst hik; simp [Bool.eq_false_iff.mpr hf]
    · simp [hik]
  · intro ht h0; have := congrArg (fun t => t.testBit i) h0
    simp [Nat.testBit_and, ht] at this

private theorem ite_mask_testBit (x i k d j : Nat) (hk : k = 1 <<< i) :
    ((if (x &&& k) != 0 then 1 <<< d else 0)).testBit j = true ↔ x.testBit i = true ∧ d = j := by
  subst hk; rw [and_two_pow_ne_zero]
  cases x.testBit i <;> simp [Nat.shiftLeft_eq, Nat.testBit_two_pow]

theorem testBit_permuteM (pos : Nat → Nat) (x j : Nat) (hx : x < 2048) :
    (permuteM pos x).testBit j = true ↔ ∃ i < 11, x.testBit i = true ∧ pos i = j := by
  have bits (A : Finset (Fin 13)) :
      (A.fold (fun a b : Nat => a ||| b) 0 (fun i : Fin 13 => 2 ^ pos i.val)).testBit j = true ↔
        ∃ i ∈ A, pos i.val = j := by
    induction A using Finset.induction_on with
    | empty => simp
    | @insert a A ha ih =>
      rw [fold_insert ha, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq, ih]
      simp
  rw [permuteM, bits]
  constructor
  · rintro ⟨i, hi, h2⟩
    have ht : x.testBit i.val = true := (mem_filter.mp hi).2
    have hlt : i.val < 11 := by
      by_contra hge
      have := Nat.testBit_lt_two_pow (hx.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 11 ≤ i.val)))
      rw [this] at ht; contradiction
    exact ⟨i.val, hlt, ht, h2⟩
  · rintro ⟨i, hi, h1, h2⟩
    exact ⟨⟨i, by omega⟩, mem_filter.mpr ⟨mem_univ _, h1⟩, h2⟩

theorem permuteMBits_eq (w x : Nat) (hx : x < 2048) :
    permuteMBits (1 <<< posM w 0) (1 <<< posM w 1) (1 <<< posM w 2) (1 <<< posM w 3) (1 <<< posM w 4) (1 <<< posM w 5) (1 <<< posM w 6) (1 <<< posM w 7) (1 <<< posM w 8) (1 <<< posM w 9) (1 <<< posM w 10) x = permuteM (posM w) x := by
  apply Nat.eq_of_testBit_eq; intro j; apply Bool.eq_iff_iff.mpr
  rw [testBit_permuteM _ _ _ hx]
  simp only [permuteMBits, Nat.testBit_or, Bool.or_eq_true,
    ite_mask_testBit x 0 1 _ j rfl,
    ite_mask_testBit x 1 2 _ j rfl,
    ite_mask_testBit x 2 4 _ j rfl,
    ite_mask_testBit x 3 8 _ j rfl,
    ite_mask_testBit x 4 16 _ j rfl,
    ite_mask_testBit x 5 32 _ j rfl,
    ite_mask_testBit x 6 64 _ j rfl,
    ite_mask_testBit x 7 128 _ j rfl,
    ite_mask_testBit x 8 256 _ j rfl,
    ite_mask_testBit x 9 512 _ j rfl,
    ite_mask_testBit x 10 1024 _ j rfl]
  constructor
  · intro h; rcases h with ((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h)
    · exact ⟨0, by decide, h⟩
    · exact ⟨1, by decide, h⟩
    · exact ⟨2, by decide, h⟩
    · exact ⟨3, by decide, h⟩
    · exact ⟨4, by decide, h⟩
    · exact ⟨5, by decide, h⟩
    · exact ⟨6, by decide, h⟩
    · exact ⟨7, by decide, h⟩
    · exact ⟨8, by decide, h⟩
    · exact ⟨9, by decide, h⟩
    · exact ⟨10, by decide, h⟩
  · rintro ⟨i, hi, h1, h2⟩; interval_cases i <;> simp [h1, h2]

theorem witness_equiv13 (w : Nat)
    (h : ((1 <<< posM w 0) ||| (1 <<< posM w 1) ||| (1 <<< posM w 2) ||| (1 <<< posM w 3) ||| (1 <<< posM w 4) ||| (1 <<< posM w 5) ||| (1 <<< posM w 6) ||| (1 <<< posM w 7) ||| (1 <<< posM w 8) ||| (1 <<< posM w 9) ||| (1 <<< posM w 10)) = 2047) :
    ∃ e : Fin 13 ≃ Fin 13,
      (∀ i : Fin 13, i.val < 11 → (e i).val = posM w i.val) ∧
      (∀ i : Fin 13, i.val < 11 → (e i).val < 11) := by
  have hlt_m : ∀ k < 11, posM w k < 11 := by
    intro k hk
    by_contra hge
    have hbit : (2047 : Nat).testBit (posM w k) = false :=
      Nat.testBit_lt_two_pow (by
        have h1 : 2 ^ 11 ≤ 2 ^ posM w k := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
        omega)
    have hbit2 : ((1 <<< posM w 0) ||| (1 <<< posM w 1) ||| (1 <<< posM w 2) ||| (1 <<< posM w 3) ||| (1 <<< posM w 4) ||| (1 <<< posM w 5) ||| (1 <<< posM w 6) ||| (1 <<< posM w 7) ||| (1 <<< posM w 8) ||| (1 <<< posM w 9) ||| (1 <<< posM w 10)).testBit (posM w k) = true := by
      simp only [Nat.testBit_or, Bool.or_eq_true, Nat.shiftLeft_eq, one_mul,
        Nat.testBit_two_pow, decide_eq_true_eq]
      interval_cases k <;> simp
    rw [h] at hbit2; rw [hbit] at hbit2; contradiction
  let f : Fin 11 → Fin 11 := fun i => ⟨posM w i.val, hlt_m i.val i.isLt⟩
  have hsurj : Function.Surjective f := by
    intro j
    have hj : (2047 : Nat).testBit j.val = true := by fin_cases j <;> rfl
    rw [← h] at hj
    simp only [Nat.testBit_or, Bool.or_eq_true, Nat.shiftLeft_eq, one_mul,
      Nat.testBit_two_pow, decide_eq_true_eq] at hj
    rcases hj with ((((((((((hk | hk) | hk) | hk) | hk) | hk) | hk) | hk) | hk) | hk) | hk)
    · exact ⟨⟨0, by decide⟩, Fin.ext hk⟩
    · exact ⟨⟨1, by decide⟩, Fin.ext hk⟩
    · exact ⟨⟨2, by decide⟩, Fin.ext hk⟩
    · exact ⟨⟨3, by decide⟩, Fin.ext hk⟩
    · exact ⟨⟨4, by decide⟩, Fin.ext hk⟩
    · exact ⟨⟨5, by decide⟩, Fin.ext hk⟩
    · exact ⟨⟨6, by decide⟩, Fin.ext hk⟩
    · exact ⟨⟨7, by decide⟩, Fin.ext hk⟩
    · exact ⟨⟨8, by decide⟩, Fin.ext hk⟩
    · exact ⟨⟨9, by decide⟩, Fin.ext hk⟩
    · exact ⟨⟨10, by decide⟩, Fin.ext hk⟩
  let em : Fin 11 ≃ Fin 11 := Equiv.ofBijective f ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩
  have hem_eq : ∀ i : Fin 11, em i = f i := fun _ => rfl
  let g13 : Fin 13 → Fin 13 := fun i =>
    if hi : i.val < 11 then ⟨(em ⟨i.val, hi⟩).val, by have := (em ⟨i.val, hi⟩).isLt; omega⟩ else i
  have hg_inj : Function.Injective g13 := by
    intro a b hab
    by_cases ha : a.val < 11 <;> by_cases hb : b.val < 11
    · simp only [g13, dif_pos ha, dif_pos hb] at hab
      have hval : (em ⟨a.val, ha⟩).val = (em ⟨b.val, hb⟩).val := congrArg (fun x : Fin 13 => x.val) hab
      have hfin : (⟨a.val, ha⟩ : Fin 11) = ⟨b.val, hb⟩ := em.injective (Fin.ext hval)
      exact Fin.ext (congrArg (fun x : Fin 11 => x.val) hfin)
    · simp only [g13, dif_pos ha, dif_neg hb] at hab
      have hlt := (em ⟨a.val, ha⟩).isLt; have hv := congrArg (fun x : Fin 13 => x.val) hab; simp at hv; omega
    · simp only [g13, dif_neg ha, dif_pos hb] at hab
      have hlt := (em ⟨b.val, hb⟩).isLt; have hv := congrArg (fun x : Fin 13 => x.val) hab; simp at hv; omega
    · simp only [g13, dif_neg ha, dif_neg hb] at hab; exact hab
  let e13 : Fin 13 ≃ Fin 13 := Equiv.ofBijective g13 ⟨hg_inj, Finite.injective_iff_surjective.mp hg_inj⟩
  have he13_eq : ∀ i, e13 i = g13 i := fun _ => rfl
  refine ⟨e13, ?_, ?_⟩
  · intro i hi; rw [he13_eq]; simp only [g13, dif_pos hi, hem_eq, f]
  · intro i hi; rw [he13_eq]; simp only [g13, dif_pos hi]; exact (em ⟨i.val, hi⟩).isLt

theorem encode13_map_dom (A : Finset (Fin 13)) (e : Fin 13 ≃ Fin 13) (pos : Nat → Nat)
    (hdom : ∀ i ∈ A, i.val < 11)
    (hp : ∀ i : Fin 13, i.val < 11 → (e i).val = pos i.val) :
    encode13 (A.map e.toEmbedding) = permuteM pos (encode13 A) := by
  rw [encode13, fold_map, permuteM, decode13_encode13]
  apply fold_congr; intro i hi; simp [hp i (hdom i hi)]

/- 13-Color Linear Bitmask Verifier (4-bit Hex Packed) -/

def checkColorGo13 : List Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | [], _, _, _, _, _, _, _, _, _, _, _, _, _, _ => true
  | x :: xs, code, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12 =>
      let d := code &&& 15
      let next := code >>> 4
      match d with
      | 0  => (c0  &&& x) == 0 && checkColorGo13 xs next (c0  ||| x) c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12
      | 1  => (c1  &&& x) == 0 && checkColorGo13 xs next c0 (c1  ||| x) c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12
      | 2  => (c2  &&& x) == 0 && checkColorGo13 xs next c0 c1 (c2  ||| x) c3 c4 c5 c6 c7 c8 c9 c10 c11 c12
      | 3  => (c3  &&& x) == 0 && checkColorGo13 xs next c0 c1 c2 (c3  ||| x) c4 c5 c6 c7 c8 c9 c10 c11 c12
      | 4  => (c4  &&& x) == 0 && checkColorGo13 xs next c0 c1 c2 c3 (c4  ||| x) c5 c6 c7 c8 c9 c10 c11 c12
      | 5  => (c5  &&& x) == 0 && checkColorGo13 xs next c0 c1 c2 c3 c4 (c5  ||| x) c6 c7 c8 c9 c10 c11 c12
      | 6  => (c6  &&& x) == 0 && checkColorGo13 xs next c0 c1 c2 c3 c4 c5 (c6  ||| x) c7 c8 c9 c10 c11 c12
      | 7  => (c7  &&& x) == 0 && checkColorGo13 xs next c0 c1 c2 c3 c4 c5 c6 (c7  ||| x) c8 c9 c10 c11 c12
      | 8  => (c8  &&& x) == 0 && checkColorGo13 xs next c0 c1 c2 c3 c4 c5 c6 c7 (c8  ||| x) c9 c10 c11 c12
      | 9  => (c9  &&& x) == 0 && checkColorGo13 xs next c0 c1 c2 c3 c4 c5 c6 c7 c8 (c9  ||| x) c10 c11 c12
      | 10 => (c10 &&& x) == 0 && checkColorGo13 xs next c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 (c10 ||| x) c11 c12
      | 11 => (c11 &&& x) == 0 && checkColorGo13 xs next c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 (c11 ||| x) c12
      | _  => (c12 &&& x) == 0 && checkColorGo13 xs next c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 (c12 ||| x)

def checkColor13 (blocks : List Nat) (col : Nat) : Bool :=
  checkColorGo13 (blocks ++ allPairs13.filter (quickFits blocks)) col 0 0 0 0 0 0 0 0 0 0 0 0 0

def getAcc13 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 : Nat) (k : Fin 13) : Nat :=
  if k.val = 0 then c0 else if k.val = 1 then c1 else if k.val = 2 then c2 else if k.val = 3 then c3 else if k.val = 4 then c4 else if k.val = 5 then c5 else if k.val = 6 then c6 else if k.val = 7 then c7 else if k.val = 8 then c8 else if k.val = 9 then c9 else if k.val = 10 then c10 else if k.val = 11 then c11 else c12

private theorem getAcc13_upd0 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 x : Nat) (k : Fin 13) :
    getAcc13 (c0 ||| x) c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 k =
      if k = ⟨0, by decide⟩ then getAcc13 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 ⟨0, by decide⟩ ||| x
      else getAcc13 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 k := by
  fin_cases k <;> simp [getAcc13]
private theorem getAcc13_upd1 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 x : Nat) (k : Fin 13) :
    getAcc13 c0 (c1 ||| x) c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 k =
      if k = ⟨1, by decide⟩ then getAcc13 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 ⟨1, by decide⟩ ||| x
      else getAcc13 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 k := by
  fin_cases k <;> simp [getAcc13]
private theorem getAcc13_upd2 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 x : Nat) (k : Fin 13) :
    getAcc13 c0 c1 (c2 ||| x) c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 k =
      if k = ⟨2, by decide⟩ then getAcc13 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 ⟨2, by decide⟩ ||| x
      else getAcc13 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 k := by
  fin_cases k <;> simp [getAcc13]
private theorem getAcc13_upd3 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 x : Nat) (k : Fin 13) :
    getAcc13 c0 c1 c2 (c3 ||| x) c4 c5 c6 c7 c8 c9 c10 c11 c12 k =
      if k = ⟨3, by decide⟩ then getAcc13 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 ⟨3, by decide⟩ ||| x
      else getAcc13 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 k := by
  fin_cases k <;> simp [getAcc13]
private theorem getAcc13_upd4 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 x : Nat) (k : Fin 13) :
    getAcc13 c0 c1 c2 c3 (c4 ||| x) c5 c6 c7 c8 c9 c10 c11 c12 k =
      if k = ⟨4, by decide⟩ then getAcc13 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 ⟨4, by decide⟩ ||| x
      else getAcc13 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 k := by
  fin_cases k <;> simp [getAcc13]
private theorem getAcc13_upd5 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 x : Nat) (k : Fin 13) :
    getAcc13 c0 c1 c2 c3 c4 (c5 ||| x) c6 c7 c8 c9 c10 c11 c12 k =
      if k = ⟨5, by decide⟩ then getAcc13 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 ⟨5, by decide⟩ ||| x
      else getAcc13 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 k := by
  fin_cases k <;> simp [getAcc13]
private theorem getAcc13_upd6 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 x : Nat) (k : Fin 13) :
    getAcc13 c0 c1 c2 c3 c4 c5 (c6 ||| x) c7 c8 c9 c10 c11 c12 k =
      if k = ⟨6, by decide⟩ then getAcc13 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 ⟨6, by decide⟩ ||| x
      else getAcc13 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 k := by
  fin_cases k <;> simp [getAcc13]
private theorem getAcc13_upd7 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 x : Nat) (k : Fin 13) :
    getAcc13 c0 c1 c2 c3 c4 c5 c6 (c7 ||| x) c8 c9 c10 c11 c12 k =
      if k = ⟨7, by decide⟩ then getAcc13 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 ⟨7, by decide⟩ ||| x
      else getAcc13 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 k := by
  fin_cases k <;> simp [getAcc13]
private theorem getAcc13_upd8 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 x : Nat) (k : Fin 13) :
    getAcc13 c0 c1 c2 c3 c4 c5 c6 c7 (c8 ||| x) c9 c10 c11 c12 k =
      if k = ⟨8, by decide⟩ then getAcc13 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 ⟨8, by decide⟩ ||| x
      else getAcc13 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 k := by
  fin_cases k <;> simp [getAcc13]
private theorem getAcc13_upd9 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 x : Nat) (k : Fin 13) :
    getAcc13 c0 c1 c2 c3 c4 c5 c6 c7 c8 (c9 ||| x) c10 c11 c12 k =
      if k = ⟨9, by decide⟩ then getAcc13 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 ⟨9, by decide⟩ ||| x
      else getAcc13 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 k := by
  fin_cases k <;> simp [getAcc13]
private theorem getAcc13_upd10 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 x : Nat) (k : Fin 13) :
    getAcc13 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 (c10 ||| x) c11 c12 k =
      if k = ⟨10, by decide⟩ then getAcc13 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 ⟨10, by decide⟩ ||| x
      else getAcc13 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 k := by
  fin_cases k <;> simp [getAcc13]
private theorem getAcc13_upd11 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 x : Nat) (k : Fin 13) :
    getAcc13 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 (c11 ||| x) c12 k =
      if k = ⟨11, by decide⟩ then getAcc13 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 ⟨11, by decide⟩ ||| x
      else getAcc13 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 k := by
  fin_cases k <;> simp [getAcc13]
private theorem getAcc13_upd12 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 x : Nat) (k : Fin 13) :
    getAcc13 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 (c12 ||| x) k =
      if k = ⟨12, by decide⟩ then getAcc13 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 ⟨12, by decide⟩ ||| x
      else getAcc13 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 k := by
  fin_cases k <;> simp [getAcc13]

def colorOf13 (code i : Nat) : Fin 13 :=
  ⟨min 12 ((code >>> (4 * i)) &&& 15), by omega⟩

private theorem colorOf13_succ (code i : Nat) :
    colorOf13 code (i + 1) = colorOf13 (code >>> 4) i := by
  apply Fin.ext
  simp only [colorOf13]
  rw [show 4 * (i + 1) = 4 + 4 * i by omega, Nat.shiftRight_add]

private theorem land_or_zero_left {a b x : Nat} (h : ((a ||| b) &&& x) = 0) : (a &&& x) = 0 := by
  apply Nat.eq_of_testBit_eq; intro k
  have hk := congrArg (fun t => t.testBit k) h
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit] at hk ⊢
  cases ha : a.testBit k <;> cases hb : b.testBit k <;> cases hx : x.testBit k <;> simp_all

private theorem land_or_zero_right {a b x : Nat} (h : ((a ||| b) &&& x) = 0) : (b &&& x) = 0 := by
  rw [Nat.or_comm] at h; exact land_or_zero_left h

private theorem checkColorGo13_step {xs : List Nat} {x next c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 : Nat}
    {d : Fin 13}
    (hhead : (getAcc13 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 d &&& x) = 0)
    (h1 : ∀ (i : Nat) (hi : i < xs.length),
      ((if colorOf13 next i = d then getAcc13 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 d ||| x
        else getAcc13 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 (colorOf13 next i)) &&& xs[i]) = 0)
    (h2 : ∀ (i j : Nat) (hi : i < xs.length) (hj : j < xs.length),
      i < j → colorOf13 next i = colorOf13 next j → (xs[i] &&& xs[j]) = 0) :
    (∀ (i : Nat) (hi : i < (x :: xs).length),
      (getAcc13 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12
        (if i = 0 then d else colorOf13 next (i - 1)) &&& (x :: xs)[i]) = 0) ∧
    (∀ (i j : Nat) (hi : i < (x :: xs).length) (hj : j < (x :: xs).length),
      i < j → (if i = 0 then d else colorOf13 next (i - 1)) = (if j = 0 then d else colorOf13 next (j - 1)) →
      ((x :: xs)[i] &&& (x :: xs)[j]) = 0) := by
  constructor
  · intro i hi
    cases i with
    | zero => simpa using hhead
    | succ i' =>
      have hi' : i' < xs.length := Nat.lt_of_succ_lt_succ hi
      have hspec := h1 i' hi'
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, List.getElem_cons_succ]
      split_ifs at hspec with heq
      · rw [heq]; exact land_or_zero_left hspec
      · exact hspec
  · intro i j hi hj hij hcol
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ j' =>
        have hj' : j' < xs.length := Nat.lt_of_succ_lt_succ hj
        simp only [↓reduceIte, Nat.succ_ne_zero, Nat.add_sub_cancel] at hcol
        have hspec := h1 j' hj'
        rw [if_pos hcol.symm] at hspec
        simpa [List.getElem_cons_zero, List.getElem_cons_succ] using land_or_zero_right hspec
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        have hi' : i' < xs.length := Nat.lt_of_succ_lt_succ hi
        have hj' : j' < xs.length := Nat.lt_of_succ_lt_succ hj
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hcol
        simpa [List.getElem_cons_succ] using h2 i' j' hi' hj' (Nat.lt_of_succ_lt_succ hij) hcol

theorem checkColorGo13_spec (xs : List Nat) (code c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 : Nat)
    (h : checkColorGo13 xs code c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 = true) :
    (∀ (i : Nat) (hi : i < xs.length),
      (getAcc13 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 (colorOf13 code i) &&& xs[i]) = 0) ∧
    (∀ (i j : Nat) (hi : i < xs.length) (hj : j < xs.length),
      i < j → colorOf13 code i = colorOf13 code j → (xs[i] &&& xs[j]) = 0) := by
  induction xs generalizing code c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 with
  | nil => exact ⟨fun _ hi => by simp at hi, fun _ _ hi => by simp at hi⟩
  | cons x xs ih =>
    have hcol_eq : ∀ i, colorOf13 code i =
        if i = 0 then ⟨min 12 (code &&& 15), by omega⟩ else colorOf13 (code >>> 4) (i - 1) := by
      intro i; cases i with
      | zero => simp [colorOf13]
      | succ k => simp [colorOf13_succ]
    simp only [hcol_eq]
    simp only [checkColorGo13] at h
    split at h
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      have ⟨h1, h2⟩ := ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ h.2
      have hd : (⟨min 12 (code &&& 15), by omega⟩ : Fin 13) = ⟨0, by decide⟩ := by apply Fin.ext; simp_all
      rw [hd]; apply checkColorGo13_step h.1 _ h2
      intro i hi; rw [← getAcc13_upd0]; exact h1 i hi
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      have ⟨h1, h2⟩ := ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ h.2
      have hd : (⟨min 12 (code &&& 15), by omega⟩ : Fin 13) = ⟨1, by decide⟩ := by apply Fin.ext; simp_all
      rw [hd]; apply checkColorGo13_step h.1 _ h2
      intro i hi; rw [← getAcc13_upd1]; exact h1 i hi
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      have ⟨h1, h2⟩ := ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ h.2
      have hd : (⟨min 12 (code &&& 15), by omega⟩ : Fin 13) = ⟨2, by decide⟩ := by apply Fin.ext; simp_all
      rw [hd]; apply checkColorGo13_step h.1 _ h2
      intro i hi; rw [← getAcc13_upd2]; exact h1 i hi
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      have ⟨h1, h2⟩ := ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ h.2
      have hd : (⟨min 12 (code &&& 15), by omega⟩ : Fin 13) = ⟨3, by decide⟩ := by apply Fin.ext; simp_all
      rw [hd]; apply checkColorGo13_step h.1 _ h2
      intro i hi; rw [← getAcc13_upd3]; exact h1 i hi
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      have ⟨h1, h2⟩ := ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ h.2
      have hd : (⟨min 12 (code &&& 15), by omega⟩ : Fin 13) = ⟨4, by decide⟩ := by apply Fin.ext; simp_all
      rw [hd]; apply checkColorGo13_step h.1 _ h2
      intro i hi; rw [← getAcc13_upd4]; exact h1 i hi
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      have ⟨h1, h2⟩ := ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ h.2
      have hd : (⟨min 12 (code &&& 15), by omega⟩ : Fin 13) = ⟨5, by decide⟩ := by apply Fin.ext; simp_all
      rw [hd]; apply checkColorGo13_step h.1 _ h2
      intro i hi; rw [← getAcc13_upd5]; exact h1 i hi
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      have ⟨h1, h2⟩ := ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ h.2
      have hd : (⟨min 12 (code &&& 15), by omega⟩ : Fin 13) = ⟨6, by decide⟩ := by apply Fin.ext; simp_all
      rw [hd]; apply checkColorGo13_step h.1 _ h2
      intro i hi; rw [← getAcc13_upd6]; exact h1 i hi
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      have ⟨h1, h2⟩ := ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ h.2
      have hd : (⟨min 12 (code &&& 15), by omega⟩ : Fin 13) = ⟨7, by decide⟩ := by apply Fin.ext; simp_all
      rw [hd]; apply checkColorGo13_step h.1 _ h2
      intro i hi; rw [← getAcc13_upd7]; exact h1 i hi
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      have ⟨h1, h2⟩ := ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ h.2
      have hd : (⟨min 12 (code &&& 15), by omega⟩ : Fin 13) = ⟨8, by decide⟩ := by apply Fin.ext; simp_all
      rw [hd]; apply checkColorGo13_step h.1 _ h2
      intro i hi; rw [← getAcc13_upd8]; exact h1 i hi
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      have ⟨h1, h2⟩ := ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ h.2
      have hd : (⟨min 12 (code &&& 15), by omega⟩ : Fin 13) = ⟨9, by decide⟩ := by apply Fin.ext; simp_all
      rw [hd]; apply checkColorGo13_step h.1 _ h2
      intro i hi; rw [← getAcc13_upd9]; exact h1 i hi
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      have ⟨h1, h2⟩ := ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ h.2
      have hd : (⟨min 12 (code &&& 15), by omega⟩ : Fin 13) = ⟨10, by decide⟩ := by apply Fin.ext; simp_all
      rw [hd]; apply checkColorGo13_step h.1 _ h2
      intro i hi; rw [← getAcc13_upd10]; exact h1 i hi
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      have ⟨h1, h2⟩ := ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ h.2
      have hd : (⟨min 12 (code &&& 15), by omega⟩ : Fin 13) = ⟨11, by decide⟩ := by apply Fin.ext; simp_all
      rw [hd]; apply checkColorGo13_step h.1 _ h2
      intro i hi; rw [← getAcc13_upd11]; exact h1 i hi
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      have ⟨h1, h2⟩ := ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ h.2
      have hd12 : 12 ≤ code &&& 15 := by
        have haux : ∀ n : Nat, (n = 0 → False) → (n = 1 → False) → (n = 2 → False) → (n = 3 → False) →
            (n = 4 → False) → (n = 5 → False) → (n = 6 → False) → (n = 7 → False) → (n = 8 → False) →
            (n = 9 → False) → (n = 10 → False) → (n = 11 → False) → 12 ≤ n := by
          intro n h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
          by_contra hlt; have : n < 12 := by omega
          interval_cases n <;> simp_all
        exact haux (code &&& 15) ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›
      have hd : (⟨min 12 (code &&& 15), by omega⟩ : Fin 13) = ⟨12, by decide⟩ := by
        apply Fin.ext; exact Nat.min_eq_left hd12
      rw [hd]; apply checkColorGo13_step h.1 _ h2
      intro i hi; rw [← getAcc13_upd12]; exact h1 i hi

theorem coloring_of_checkColor13 (blocks : List Nat) (col : Nat)
    (hlt : ∀ x ∈ blocks, x < 8192)
    (hchk : checkColor13 blocks col = true) :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      eligible13 (stateOf13 blocks) A → eligible13 (stateOf13 blocks) B →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B := by
  let ms := blocks ++ allPairs13.filter (quickFits blocks)
  have hspec := (checkColorGo13_spec ms col 0 0 0 0 0 0 0 0 0 0 0 0 0 hchk).2
  have hmem : ∀ A, eligible13 (stateOf13 blocks) A → encode13 A ∈ ms := by
    intro A hA
    rcases hA with hF | ⟨hA2, hfit⟩
    · simp only [stateOf13, Finset.mem_image, List.mem_toFinset] at hF
      obtain ⟨x, hx, rfl⟩ := hF
      rw [encode13_decode13 (hlt x hx)]
      exact List.mem_append_left _ hx
    · obtain ⟨i, j, hij, heq⟩ := (pair13_mask_iff A).mp hA2
      refine List.mem_append_right _ (List.mem_filter.mpr ⟨heq ▸ mem_allPairs13 i j hij, ?_⟩)
      rw [quickFits, List.all_eq_true]
      intro u hu
      rw [clearBit_zero_iff, ← encode13_decode13 (hlt u hu), ← encode13_inter, count13_encode13]
      exact hfit (decode13 u) (Finset.mem_image.mpr ⟨u, List.mem_toFinset.mpr hu, rfl⟩)
  let c : Finset (Fin 13) → Fin 13 := fun A => colorOf13 col (ms.idxOf (encode13 A))
  refine ⟨c, ?_⟩
  intro A B hA hB hne hmeet heq
  have hmA : encode13 A ∈ ms := hmem A hA
  have hmB : encode13 B ∈ ms := hmem B hB
  let i := ms.idxOf (encode13 A)
  let j := ms.idxOf (encode13 B)
  have hi : i < ms.length := List.idxOf_lt_length_iff.mpr hmA
  have hj : j < ms.length := List.idxOf_lt_length_iff.mpr hmB
  have hgi : ms[i] = encode13 A := List.getElem_idxOf hi
  have hgj : ms[j] = encode13 B := List.getElem_idxOf hj
  have hij : i ≠ j := by
    intro h
    apply hne
    apply encode13_injective
    have hms : ms[i] = ms[j] := by congr
    exact hgi.symm.trans (hms.trans hgj)
  have hdisj : (encode13 A &&& encode13 B) = 0 := by
    rcases lt_or_gt_of_ne hij with hltij | hgtij
    · rw [← hgi, ← hgj]; exact hspec i j hi hj hltij heq
    · rw [Nat.and_comm, ← hgi, ← hgj]; exact hspec j i hj hi hgtij heq.symm
  exact (inter13_nonzero_iff A B).mpr hmeet hdisj

/- Row & Transition Verification (polymorphic in tree for zero unfolding!) -/

structure Row where
  blocks : List Nat
  col : Nat
  exts : List Nat

def minBlockSize (blocks : List Nat) : Nat :=
  blocks.foldl (fun acc b => min acc (popM b)) 6

theorem le_minBlockSize (blocks : List Nat) (k : Nat) (hk : k ≤ 6)
    (hall : ∀ x ∈ blocks, k ≤ popM x) : k ≤ minBlockSize blocks := by
  have hgen : ∀ (l : List Nat) (init : Nat), k ≤ init →
      (∀ y ∈ l, k ≤ popM y) → k ≤ l.foldl (fun acc b => min acc (popM b)) init := by
    intro l
    induction l with
    | nil => intro init hi _; exact hi
    | cons a l ih =>
      intro init hi ha
      exact ih (min init (popM a)) (le_min hi (ha a (List.mem_cons_self ..)))
        (fun y hy => ha y (List.mem_cons_of_mem _ hy))
  exact hgen blocks 6 hk hall

def rowCands (blocks : List Nat) : List Nat :=
  (candsLe (minBlockSize blocks)).filter (quickFits blocks)

def rowsCount : Nat := 383

def checkOneExt (tree : BTree Row) (blocks : List Nat) (b code : Nat) : Bool :=
  let dest := code >>> 44
  if dest < rowsCount then
    match tree.get? dest with
    | none => false
    | some dst =>
        let w := code
        if ((1 <<< posM w 0) ||| (1 <<< posM w 1) ||| (1 <<< posM w 2) ||| (1 <<< posM w 3) ||| (1 <<< posM w 4) ||| (1 <<< posM w 5) ||| (1 <<< posM w 6) ||| (1 <<< posM w 7) ||| (1 <<< posM w 8) ||| (1 <<< posM w 9) ||| (1 <<< posM w 10)) == 2047 then
          let img := (b :: blocks).map (permuteMBits (1 <<< posM w 0) (1 <<< posM w 1) (1 <<< posM w 2) (1 <<< posM w 3) (1 <<< posM w 4) (1 <<< posM w 5) (1 <<< posM w 6) (1 <<< posM w 7) (1 <<< posM w 8) (1 <<< posM w 9) (1 <<< posM w 10))
          img.all (fun x => dst.blocks.contains x) && dst.blocks.all (fun x => img.contains x)
        else false
  else false

def checkExts (tree : BTree Row) (blocks : List Nat) : List Nat → List Nat → Bool
  | [], [] => true
  | b :: bs, code :: cs => checkOneExt tree blocks b code && checkExts tree blocks bs cs
  | _, _ => false

theorem checkExts_mem (tree : BTree Row) (blocks : List Nat) (bs cs : List Nat)
    (h : checkExts tree blocks bs cs = true) (b : Nat) (hb : b ∈ bs) :
    ∃ code, checkOneExt tree blocks b code = true := by
  induction bs generalizing cs with
  | nil => simp at hb
  | cons x xs ih =>
    cases cs with
    | nil => simp [checkExts] at h
    | cons c cs' =>
      simp only [checkExts, Bool.and_eq_true] at h
      rcases List.mem_cons.mp hb with rfl | hmem
      · exact ⟨c, h.1⟩
      · exact ih cs' h.2 hmem

def checkRow (tree : BTree Row) (r : Row) : Bool :=
  r.blocks.all (fun x => x < 2048) &&
  checkColor13 r.blocks r.col &&
  checkExts tree r.blocks (rowCands r.blocks) r.exts

def checkIdx (tree : BTree Row) (idx : Nat) : Bool :=
  match tree.get? idx with
  | none => false
  | some r => checkRow tree r

def checkRange (tree : BTree Row) : Nat → Nat → Bool
  | _, 0 => true
  | start, n + 1 => checkIdx tree start && checkRange tree (start + 1) n

theorem checkRange_mem {tree : BTree Row} {start len idx : Nat}
    (h : checkRange tree start len = true) (hlo : start ≤ idx) (hhi : idx < start + len) :
    checkIdx tree idx = true := by
  induction len generalizing start with
  | zero => omega
  | succ k ih =>
    simp only [checkRange, Bool.and_eq_true] at h
    by_cases heq : idx = start
    · subst heq; exact h.1
    · exact ih h.2 (by omega) (by omega)

/- Generic Soundness & Descending Induction (abstract over `tree`, fast elaboration!) -/

private theorem get?_some_of_lt {tree : BTree Row} (hall : ∀ idx < rowsCount, checkIdx tree idx = true)
    {idx : Nat} (hidx : idx < rowsCount) : ∃ row, tree.get? idx = some row := by
  have h := hall idx hidx
  unfold checkIdx at h
  cases hget : tree.get? idx with
  | none => simp [hget] at h
  | some r => exact ⟨r, rfl⟩

private theorem row_colored {tree : BTree Row} (hall : ∀ idx < rowsCount, checkIdx tree idx = true)
    {idx : Nat} (hidx : idx < rowsCount) {row : Row} (hget : tree.get? idx = some row) :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      eligible13 (stateOf13 row.blocks) A → eligible13 (stateOf13 row.blocks) B →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B := by
  have h := hall idx hidx
  simp only [checkIdx, hget, checkRow, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact coloring_of_checkColor13 row.blocks row.col
    (fun x hx => lt_trans (h.1.1 x hx) (by decide : 2048 < 8192)) h.1.2

private theorem step_of_checked {tree : BTree Row} (hall : ∀ idx < rowsCount, checkIdx tree idx = true)
    {idx : Nat} (hidx : idx < rowsCount) {row : Row} (hget : tree.get? idx = some row)
    (B : Finset (Fin 13)) (hB3 : 3 ≤ B.card) (hBmax : B.card ≤ 6)
    (hBdom : ∀ x ∈ B, x.val < 11)
    (hBmin : ∀ U ∈ stateOf13 row.blocks, B.card ≤ U.card)
    (hBfit : ∀ U ∈ stateOf13 row.blocks, (B ∩ U).card ≤ 1) :
    ∃ (dest : Nat) (_ : dest < rowsCount) (dst : Row) (_ : tree.get? dest = some dst)
      (e : Fin 13 ≃ Fin 13),
      (∀ x : Fin 13, x.val < 11 → (e x).val < 11) ∧
      stateOf13 dst.blocks = (insert B (stateOf13 row.blocks)).image (Finset.map e.toEmbedding) := by
  have hrow := hall idx hidx
  simp only [checkIdx, hget, checkRow, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hrow
  have hblks_lt : ∀ x ∈ row.blocks, x < 2048 := hrow.1.1
  have hbm_lt : encode13 B < 2048 := encode13_lt_of_dom hBdom
  have hb_pop : popM (encode13 B) = B.card := (popM_eq_count13 _ hbm_lt).trans (count13_encode13 B)
  have hb_le_min : popM (encode13 B) ≤ minBlockSize row.blocks := by
    rw [hb_pop]
    apply le_minBlockSize row.blocks B.card hBmax
    intro u hu
    have hu_lt_m := hblks_lt u hu
    have hu_lt := lt_trans hu_lt_m (by decide : 2048 < 8192)
    have hmemU : decode13 u ∈ stateOf13 row.blocks :=
      Finset.mem_image.mpr ⟨u, List.mem_toFinset.mpr hu, rfl⟩
    have hc := hBmin (decode13 u) hmemU
    rw [← count13_encode13 (decode13 u), encode13_decode13 hu_lt, ← popM_eq_count13 u hu_lt_m] at hc
    exact hc
  have hb_in_cand : encode13 B ∈ candsLe (minBlockSize row.blocks) :=
    mem_candsLe (encode13 B) (minBlockSize row.blocks) hbm_lt (hb_pop ▸ hB3) hb_le_min (hb_pop ▸ hBmax)
  have hb_qfits : quickFits row.blocks (encode13 B) = true := by
    rw [quickFits, List.all_eq_true]
    intro u hu
    have hu_lt := lt_trans (hblks_lt u hu) (by decide : 2048 < 8192)
    rw [clearBit_zero_iff, ← encode13_decode13 hu_lt, ← encode13_inter, count13_encode13]
    exact hBfit (decode13 u) (Finset.mem_image.mpr ⟨u, List.mem_toFinset.mpr hu, rfl⟩)
  have hb_rc : encode13 B ∈ rowCands row.blocks :=
    List.mem_filter.mpr ⟨hb_in_cand, hb_qfits⟩
  obtain ⟨code, hcode⟩ := checkExts_mem tree row.blocks (rowCands row.blocks) row.exts hrow.2 (encode13 B) hb_rc
  unfold checkOneExt at hcode
  dsimp only at hcode
  split at hcode
  · rename_i hdest_lt
    cases hgd : tree.get? (code >>> 44) with
    | none => simp [hgd] at hcode
    | some dst =>
      simp only [hgd] at hcode
      split at hcode
      · rename_i hmask_eq
        rw [beq_iff_eq] at hmask_eq
        simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at hcode
        obtain ⟨e, he_pos, he_dom⟩ := witness_equiv13 code hmask_eq
        have hdst_row := hall (code >>> 44) hdest_lt
        simp only [checkIdx, hgd, checkRow, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hdst_row
        have hdst_lt : ∀ x ∈ dst.blocks, x < 2048 := hdst_row.1.1
        refine ⟨code >>> 44, hdest_lt, dst, hgd, e, he_dom, ?_⟩
        ext X
        simp only [stateOf13, Finset.mem_image, List.mem_toFinset, Finset.mem_insert]
        constructor
        · rintro ⟨y, hy_dst, rfl⟩
          have hy_img := hcode.2 y hy_dst
          obtain ⟨u, hu_cons, huy⟩ := List.mem_map.mp hy_img
          rcases List.mem_cons.mp hu_cons with rfl | hu_row
          · refine ⟨B, Or.inl rfl, ?_⟩
            apply encode13_injective
            rw [encode13_map_dom B e (posM code) hBdom he_pos,
              ← permuteMBits_eq code (encode13 B) hbm_lt, huy,
              encode13_decode13 (lt_trans (hdst_lt y hy_dst) (by decide : 2048 < 8192))]
          · have hu_lt := hblks_lt u hu_row
            refine ⟨decode13 u, Or.inr ⟨u, hu_row, rfl⟩, ?_⟩
            apply encode13_injective
            rw [encode13_map_dom (decode13 u) e (posM code) (decode13_dom hu_lt) he_pos,
              encode13_decode13 (lt_trans hu_lt (by decide : 2048 < 8192)),
              ← permuteMBits_eq code u hu_lt, huy,
              encode13_decode13 (lt_trans (hdst_lt y hy_dst) (by decide : 2048 < 8192))]
        · rintro ⟨A, hAB | ⟨u, hu_row, rfl⟩, rfl⟩
          · subst A
            have hm : permuteMBits (1 <<< posM code 0) (1 <<< posM code 1) (1 <<< posM code 2) (1 <<< posM code 3) (1 <<< posM code 4) (1 <<< posM code 5) (1 <<< posM code 6) (1 <<< posM code 7) (1 <<< posM code 8) (1 <<< posM code 9) (1 <<< posM code 10) (encode13 B) ∈ dst.blocks :=
              hcode.1 _ (List.mem_map_of_mem (List.mem_cons_self ..))
            refine ⟨permuteMBits (1 <<< posM code 0) (1 <<< posM code 1) (1 <<< posM code 2) (1 <<< posM code 3) (1 <<< posM code 4) (1 <<< posM code 5) (1 <<< posM code 6) (1 <<< posM code 7) (1 <<< posM code 8) (1 <<< posM code 9) (1 <<< posM code 10) (encode13 B), hm, ?_⟩
            apply encode13_injective
            rw [encode13_decode13 (lt_trans (hdst_lt _ hm) (by decide : 2048 < 8192)),
              permuteMBits_eq code (encode13 B) hbm_lt,
              encode13_map_dom B e (posM code) hBdom he_pos]
          · have hu_lt := hblks_lt u hu_row
            have hm : permuteMBits (1 <<< posM code 0) (1 <<< posM code 1) (1 <<< posM code 2) (1 <<< posM code 3) (1 <<< posM code 4) (1 <<< posM code 5) (1 <<< posM code 6) (1 <<< posM code 7) (1 <<< posM code 8) (1 <<< posM code 9) (1 <<< posM code 10) u ∈ dst.blocks :=
              hcode.1 _ (List.mem_map_of_mem (List.mem_cons_of_mem _ hu_row))
            refine ⟨permuteMBits (1 <<< posM code 0) (1 <<< posM code 1) (1 <<< posM code 2) (1 <<< posM code 3) (1 <<< posM code 4) (1 <<< posM code 5) (1 <<< posM code 6) (1 <<< posM code 7) (1 <<< posM code 8) (1 <<< posM code 9) (1 <<< posM code 10) u, hm, ?_⟩
            apply encode13_injective
            rw [encode13_decode13 (lt_trans (hdst_lt _ hm) (by decide : 2048 < 8192)),
              permuteMBits_eq code u hu_lt,
              encode13_map_dom (decode13 u) e (posM code) (decode13_dom hu_lt) he_pos,
              encode13_decode13 (lt_trans hu_lt (by decide : 2048 < 8192))]
      · contradiction
  · contradiction

private theorem reaches_descending_from_seed {tree : BTree Row}
    {initIdx : Nat} (hinit_lt : initIdx < rowsCount)
    {seedBlocks : List Nat} (hinit_get : (tree.get? initIdx).map Row.blocks = some seedBlocks)
    (hall : ∀ idx < rowsCount, checkIdx tree idx = true)
    (J : Finset (Finset (Fin 13))) (J0 : Finset (Finset (Fin 13)))
    (hJ0_sub : J0 ⊆ J)
    (hseed_eq : stateOf13 seedBlocks = J0)
    (hJ0_ge : ∀ B ∈ J \ J0, ∀ U ∈ J0, B.card ≤ U.card)
    (hlarge : ∀ B ∈ J, 3 ≤ B.card)
    (hmax : ∀ B ∈ J \ J0, B.card ≤ 6)
    (hdom : ∀ B ∈ J, ∀ x ∈ B, x.val < 11)
    (hlin : ∀ A ∈ J, ∀ B ∈ J, A ≠ B → (A ∩ B).card ≤ 1) :
    ∃ (idx : Nat) (_ : idx < rowsCount) (row : Row) (_ : tree.get? idx = some row)
      (g : Fin 13 ≃ Fin 13),
      (∀ x : Fin 13, x.val < 11 → (g x).val < 11) ∧
      stateOf13 row.blocks = J.image (Finset.map g.toEmbedding) := by
  suffices h : ∀ k (J : Finset (Finset (Fin 13))),
      (J \ J0).card = k → J0 ⊆ J →
      (∀ B ∈ J \ J0, ∀ U ∈ J0, B.card ≤ U.card) →
      (∀ B ∈ J, 3 ≤ B.card) →
      (∀ B ∈ J \ J0, B.card ≤ 6) →
      (∀ B ∈ J, ∀ x ∈ B, x.val < 11) →
      (∀ A ∈ J, ∀ B ∈ J, A ≠ B → (A ∩ B).card ≤ 1) →
      ∃ (idx : Nat) (_ : idx < rowsCount) (row : Row) (_ : tree.get? idx = some row)
        (g : Fin 13 ≃ Fin 13),
        (∀ x : Fin 13, x.val < 11 → (g x).val < 11) ∧
        stateOf13 row.blocks = J.image (Finset.map g.toEmbedding) from
    h (J \ J0).card J rfl hJ0_sub hJ0_ge hlarge hmax hdom hlin
  intro k
  induction k with
  | zero =>
    intro J hk hsub _ _ _ _ _
    have hJe : J = J0 := by
      apply Finset.Subset.antisymm _ hsub
      intro x hx; by_contra hx0
      have : 0 < (J \ J0).card := Finset.card_pos.mpr ⟨x, Finset.mem_sdiff.mpr ⟨hx, hx0⟩⟩
      omega
    obtain ⟨r0, hr0⟩ := get?_some_of_lt hall hinit_lt
    have hr0b : r0.blocks = seedBlocks := by
      simp only [hr0, Option.map_some, Option.some.injEq] at hinit_get; exact hinit_get
    refine ⟨initIdx, hinit_lt, r0, hr0, Equiv.refl _, fun _ hx => hx, ?_⟩
    rw [hr0b, hseed_eq, hJe]
    ext X; simp
  | succ k ih =>
    intro J hk hsub hge hlarge hmax hdom hlin
    have hne : (J \ J0).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨B, hB_sd, hB_min_sd⟩ := Finset.exists_min_image (J \ J0) Finset.card hne
    have hBJ : B ∈ J := (Finset.mem_sdiff.mp hB_sd).1
    have hBJ0 : B ∉ J0 := (Finset.mem_sdiff.mp hB_sd).2
    let J' := J.erase B
    have hJ0_sub' : J0 ⊆ J' := fun x hx => Finset.mem_erase.mpr ⟨fun heq => hBJ0 (heq ▸ hx), hsub hx⟩
    have hsd_eq : J' \ J0 = (J \ J0).erase B := by
      ext x; simp only [J', Finset.mem_sdiff, Finset.mem_erase]; tauto
    have hk' : (J' \ J0).card = k := by
      rw [hsd_eq, Finset.card_erase_of_mem hB_sd, hk]; rfl
    have hJ'_sub : J' ⊆ J := Finset.erase_subset B J
    obtain ⟨idx, hidx, row, hget, g, hg_dom, hstate⟩ :=
      ih J' hk' hJ0_sub'
        (fun X hX U hU => hge X (by rw [hsd_eq] at hX; exact Finset.mem_of_mem_erase hX) U hU)
        (fun X hX => hlarge X (hJ'_sub hX))
        (fun X hX => hmax X (by rw [hsd_eq] at hX; exact Finset.mem_of_mem_erase hX))
        (fun X hX => hdom X (hJ'_sub hX))
        (fun A hA C hC => hlin A (hJ'_sub hA) C (hJ'_sub hC))
    let Bg := B.map g.toEmbedding
    have hBg3 : 3 ≤ Bg.card := by simp only [Bg, Finset.card_map]; exact hlarge B hBJ
    have hBg_max : Bg.card ≤ 6 := by simp only [Bg, Finset.card_map]; exact hmax B hB_sd
    have hBg_dom : ∀ x ∈ Bg, x.val < 11 := by
      intro x hx; obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx; exact hg_dom y (hdom B hBJ y hy)
    have hBg_min : ∀ U ∈ stateOf13 row.blocks, Bg.card ≤ U.card := by
      intro U hU; rw [hstate] at hU
      obtain ⟨V, hV, rfl⟩ := Finset.mem_image.mp hU
      simp only [Bg, Finset.card_map]
      by_cases hV0 : V ∈ J0
      · exact hge B hB_sd V hV0
      · exact hB_min_sd V (Finset.mem_sdiff.mpr ⟨hJ'_sub hV, hV0⟩)
    have hBg_fit : ∀ U ∈ stateOf13 row.blocks, (Bg ∩ U).card ≤ 1 := by
      intro U hU; rw [hstate] at hU
      obtain ⟨V, hV, rfl⟩ := Finset.mem_image.mp hU
      have hBV : B ≠ V := (Finset.ne_of_mem_erase hV).symm
      rw [show Bg ∩ V.map g.toEmbedding = (B ∩ V).map g.toEmbedding from (Finset.map_inter B V).symm,
        Finset.card_map]
      exact hlin B hBJ V (hJ'_sub hV) hBV
    obtain ⟨dest, hdest, dst, hgdst, e, he_dom, hdest_state⟩ :=
      step_of_checked hall hidx hget Bg hBg3 hBg_max hBg_dom hBg_min hBg_fit
    refine ⟨dest, hdest, dst, hgdst, g.trans e, fun x hx => he_dom (g x) (hg_dom x hx), ?_⟩
    rw [hdest_state, hstate, ← Finset.image_insert, Finset.image_image]
    have hJeq : insert B J' = J := Finset.insert_erase hBJ
    rw [← hJeq, Finset.image_insert, Finset.image_insert]
    have htrans : g.toEmbedding.trans e.toEmbedding = (g.trans e).toEmbedding := rfl
    simp only [Function.comp_def, Finset.map_map, htrans]

/- Certified Data Tree -/

private def subTree_0 : BTree Row :=
  .node (.node (.node (.node (.node (.leaf ⟨[63],0xc0420c51241253cba98769876345ab3567445ba98376ab8928967ba16789ab0c,[0x3a9876543210,0x3a9876543201,0x3a9876543021,0x3a9876540321,0x3a9876504321,0x3a9876054321,0x4a4321987650,0x4a4321987605,0x4a4321987065,0x4a4321980765,0x4a4321908765,0x4a4321098765,0x44a321987650,0x44a321987605,0x44a321987065,0x44a321980765,0x44a321908765,0x44a321098765,0x443a21987650,0x443a21987605,0x443a21987065,0x443a21980765,0x443a21908765,0x443a21098765,0x4432a1987650,0x4432a1987605,0x4432a1987065,0x4432a1980765,0x4432a1908765,0x4432a1098765,0x44321a987650,0x44321a987605,0x44321a987065,0x44321a980765,0x44321a908765,0x44321a098765,0x543210a98765,0x6a9321876540,0x6a9321876504,0x6a9321876054,0x6a9321870654,0x6a9321807654,0x6a9321087654,0x6a3921876540,0x6a3921876504,0x6a3921876054,0x6a3921870654,0x6a3921807654,0x6a3921087654,0x6a3291876540,0x6a3291876504,0x6a3291876054,0x6a3291870654,0x6a3291807654,0x6a3291087654,0x6a3219876540,0x6a3219876504,0x6a3219876054,0x6a3219870654,0x6a3219807654,0x6a3219087654,0x7a3210987654,0x63a921876540,0x63a921876504,0x63a921876054,0x63a921870654,0x63a921807654,0x63a921087654,0x63a291876540,0x63a291876504,0x63a291876054,0x63a291870654,0x63a291807654,0x63a291087654,0x63a219876540,0x63a219876504,0x63a219876054,0x63a219870654,0x63a219807654,0x63a219087654,0x73a210987654,0x632a91876540,0x632a91876504,0x632a91876054,0x632a91870654,0x632a91807654,0x632a91087654,0x632a19876540,0x632a19876504,0x632a19876054,0x632a19870654,0x632a19807654,0x632a19087654,0x732a10987654,0x6321a9876540,0x6321a9876504,0x6321a9876054,0x6321a9870654,0x6321a9807654,0x6321a9087654,0x7321a0987654,0x73210a987654,0x8a9821765430,0x8a9821765403,0x8a9821765043,0x8a9821760543,0x8a9821706543,0x8a9821076543,0x8a9281765430,0x8a9281765403,0x8a9281765043,0x8a9281760543,0x8a9281706543,0x8a9281076543,0x8a9218765430,0x8a9218765403,0x8a9218765043,0x8a9218760543,0x8a9218706543,0x8a9218076543,0x9a9210876543,0x8a2981765430,0x8a2981765403,0x8a2981765043,0x8a2981760543,0x8a2981706543,0x8a2981076543,0x8a2918765430,0x8a2918765403,0x8a2918765043,0x8a2918760543,0x8a2918706543,0x8a2918076543,0x9a2910876543,0x8a2198765430,0x8a2198765403,0x8a2198765043,0x8a2198760543,0x8a2198706543,0x8a2198076543,0x9a2190876543,0x9a2109876543,0x82a981765430,0x82a981765403,0x82a981765043,0x82a981760543,0x82a981706543,0x82a981076543,0x82a918765430,0x82a918765403,0x82a918765043,0x82a918760543,0x82a918706543,0x82a918076543,0x92a910876543,0x82a198765430,0x82a198765403,0x82a198765043,0x82a198760543,0x82a198706543,0x82a198076543,0x92a190876543,0x92a109876543,0x821a98765430,0x821a98765403,0x821a98765043,0x821a98760543,0x821a98706543,0x821a98076543,0x921a90876543,0x921a09876543,0x9210a9876543]⟩) (.leaf ⟨[35,69,134,265,530,1048,2016],0xb1aa93897c67584635a23567b4236c9786157895067894cbaabc,[0x13ba9786453120,0x13ba7968435102,0x139a8973651402,0x139a9837615420,0x146a8467915023,0x146a4876951032]⟩)) (.leaf ⟨[21,26,38,41,195,1868],0xb8ac9081754a46352b46c243569a8a3c92b5196c706ab789abc,[0xc7a9876105432,0xc8a9867105432,0xc9a9687105432,0xbea9768504321,0xbea9768053421,0xc9a6987105432,0xbea7968504321,0xbea7968053421,0xc96a987105432,0xbe7a968504321,0xbe7a968053421]⟩)) (.node (.node (.leaf ⟨[7,41,82,1948],0xb5a09a8c726345a158234774c83c928a3178459a6045789a6bbc,[0x76a9874265031,0x74a9847256301,0x74a9842765310,0x78a9873265410,0x74a9487256301,0x74a9482765310,0x78a9783265410,0x74a4987256301,0x74a4982765310,0x78a7983265410,0x744a987256301,0x744a982765310,0x787a983265410]⟩) (.leaf ⟨[25,42,67,133,289,518,1044,1992],0xb1a39a8c78675364c24736ba9342678a516798607859c9babc,[0x163a9874365120,0x15da9785326410,0x162a8947625310,0x16b9a768315240,0x15ca9587624310,0x170a6798215430]⟩)) (.leaf ⟨[22,25,37,106,131,321,1932],0xb8a4918a736485752b4c243579a8c392b517ab60976c89abc,[0x112a9847316520,0x116a9843716520,0x116a9587216430,0x119a9876215430,0x11aa9873615420,0x1199a876215430,0x11a9a873615420]⟩))) (.node (.node (.node (.leaf ⟨[11,21,998],0x1ba369538927c964856748235c2534687ba7c298b19a4057689abc,[0x3ca9876521430,0x3ca9875621430,0x3ca9857621430,0x3ca9587621430,0x3ca5987621430,0x3d5a987642031,0x3d5a987624301,0x3e5a987621430,0x3f6a987354210,0x406a987451320,0x406a987415230,0x3f6a983754210,0x406a984751320,0x406a984715230,0x3f6a938754210,0x406a948751320,0x406a948715230,0x3f6a398754210,0x406a498751320,0x406a498715230,0x3f63a98754210,0x4064a98751320,0x4064a98715230]⟩) (.leaf ⟨[19,28,37,42,70,137,321,1776],0xb1ac938242759685ca46435a7c72659c5176ab60973b889abc,[0x154a9867543210,0x154a9867453120,0x155a9786543201,0x155a9786453021,0x156a9786541320,0x1559a786543201,0x1559a786453021,0x1569a786541320]⟩)) (.leaf ⟨[11,21,38,321,642,1272],0xb8a0911823c7426845c6a45c73ab324675c85169789057689baabc,[0xe4a9487653210,0xe3a9378625401,0xf3a9438567012,0xe4a4978563201,0xe3a3987265410,0xf3a4983657021,0xfba4398657021,0xfca5498762310,0xfda5497826310,0xfda4579286301,0xf46a379584201,0xf58a397645120,0xf463a97854210,0xf583a79465102,0x100a4398765210]⟩)) (.node (.node (.leaf ⟨[13,22,49,74,1923],0xb8a190837261034750426894231576342519042356091513c05baa87,[0xa8a9876543021,0x94a9856710432,0x96a9867534021,0xa5a9867450321,0x96a9865743012,0xa5a9864705312,0xaba9876543210,0x94a9586710432,0x96a9687534021,0xa5a9687450321,0x96a9685743012,0xa5a9684705312,0xaba9786543210,0x94a5986710432,0x96a6987534021,0xa5a6987450321,0x96a6985743012,0xa5a6984705312,0xaba7986543210,0x945a986710432,0x966a987534021,0xa56a987450321,0x966a985743012,0xa56a984705312,0xab7a986543210]⟩) (.leaf ⟨[21,26,41,70,162,193,259,524,1904],0xb3aa9c817234566594a23956c42569b81657086789bcaabc,[0x173a9536874210,0x173a9538672401,0x17a9a836754021,0x17aa9847560321]⟩)) (.leaf ⟨[13,19,42,70,161,276,1752],0xb0ac91892a7536c25634774c93b42756b51476c80567a8a99abc,[0x123a9685734120,0x12ca9786354201,0x12da9758634201,0x128a7986354021,0x12ea8679534210,0x12fa8697534201,0x130a9687354210,0x1287a986354021,0x12e8a679534210,0x12f8a697534201,0x1309a687354210]⟩)))) (.node (.node (.node (.node (.leaf ⟨[7,1017],0x5bac497984178762353646c390213546780213465789180ab,[0x244a987652301,0x244a987652031,0x244a987625301,0x244a987625031,0x244a987265301,0x244a987265031,0x244a982765301,0x244a982765031,0x244a928765301,0x244a928765031,0x244a298765301,0x244a298765031,0x2442a98765301,0x2442a98765031]⟩) (.leaf ⟨[19,28,37,73,134,266,2032],0xb8a190837267594631450423675516743a04352b2071a8,[]⟩)) (.leaf ⟨[35,69,138,276,537,2016],0xb0a1928c796a554387b8365c732756894157689a608794acbbc,[0xc2a9786351042,0xc2a9873615402,0xd3a3987654102,0xd75a987643102,0xc66a795842031,0xc66a978524301]⟩)) (.node (.node (.leaf ⟨[7,42,84,153,1889],0xb0ac9a8172bc36565984623c53864c423856a9714568a9907abbc,[0x87a9847156032,0x87a9841765302,0x88a9586741032,0x88a9587614302,0x89a9748653201,0x89a9746835021,0x88a5986741032,0x88a5987614302,0x89a7948653201,0x89a7946835021,0x885a986741032,0x885a987614302,0x897a948653201,0x897a946835021]⟩) (.leaf ⟨[37,50,70,73,131,156,273,522,2016],0xb1aa928c736859456c7369a4297b518760784ca89babc,[]⟩)) (.leaf ⟨[13,26,67,134,289,564,1992],0xb1a3948c7962534884736ca397286b61487c5067895ab9abc,[0x113a9857634210,0x11b7a896534210,0x11c8a976354201]⟩))) (.node (.node (.node (.leaf ⟨[14,19,37,969],0x6baa297388975163b5621a95416230183c7402713c8041396782c049ab,[0x5da9876531420,0x58a9875634021,0x58a9875364201,0x5ea9876435210,0x58a9857634021,0x58a9857364201,0x5ea9867435210,0x58a9587634021,0x58a9587364201,0x5ea9687435210,0x58a5987634021,0x58a5987364201,0x5ea6987435210,0x5f6a987534021,0x606a987531420,0x5f6a987354201,0x606a987351240,0x616a987435210,0x626a984753201,0x626a984573021,0x637a985624310,0x637a985264130,0x626a948753201,0x626a948573021,0x637a958624310,0x637a958264130,0x626a498753201,0x626a498573021,0x637a598624310,0x637a598264130,0x6264a98753201,0x6264a98573021,0x6375a98624310,0x6375a98264130]⟩) (.leaf ⟨[21,26,35,100,134,265,584,1968],0xb8a092837160527594763204421305513274a04653c81698ab,[0x15ba9873564120,0x168a9683572401,0x1637a986541032,0x16a8a794563210,0x16b8a974562301]⟩)) (.leaf ⟨[13,19,38,74,385,1776],0xb0a19289b97a63654845738465ba325876b94176c8506789ca9abc,[0x106a9578634210,0x106a9576832410,0x10aa9586370421,0x10aa9583674021,0xfaa8497653201,0x10ba8479653120,0x10ba8476951320,0xfa8a497653201,0x10b8a479653120,0x10b8a476951320]⟩)) (.node (.node (.leaf ⟨[7,25,42,52,1985],0xb0ac9388796752bc341463ac7237496c42376ba8514679b8a0859abc,[0xa7a9876541032,0xa7a9876514302,0xa7a9867541032,0xa7a9867514302,0xa7a9687541032,0xa7a9687514302,0xa7a6987541032,0xa7a6987514302,0xa76a987541032,0xa76a987514302]⟩) (.leaf ⟨[35,44,70,88,133,265,529,1042,2016],0xb1aa928c736857465a932564267c85167b8607849ba9cabc,[0x1759a857641302,0x179a9587613042,0x178958a7641302]⟩)) (.leaf ⟨[13,22,67,138,289,560,1988],0xb8a0938a7c66524914376823486b7a92a4176c85067895cb9abc,[0x127a9874631502,0x130a9874361520,0x126a9837615420,0x137a9578610423,0x13a7a896524310,0x13b89a67521403,0x1407a986245301,0x1419a876351420]⟩))))

private def subTree_1 : BTree Row :=
  .node (.node (.node (.node (.node (.leaf ⟨[127],0x8a77cbcb89ba9871523066104252061340215434630523452615346107,[0xa4321a987650,0xa4321a987605,0xa4321a987065,0xa4321a980765,0xa4321a908765,0xa4321a098765,0xa43210a98765,0xba3219876540,0xba3219876504,0xba3219876054,0xba3219870654,0xba3219807654,0xba3219087654,0xba3210987654,0xb3a219876540,0xb3a219876504,0xb3a219876054,0xb3a219870654,0xb3a219807654,0xb3a219087654,0xb3a210987654,0xb32a19876540,0xb32a19876504,0xb32a19876054,0xb32a19870654,0xb32a19807654,0xb32a19087654,0xb32a10987654,0xb321a9876540,0xb321a9876504,0xb321a9876054,0xb321a9870654,0xb321a9807654,0xb321a9087654,0xb321a0987654,0xc3210a987654,0xda9218765430,0xda9218765403,0xda9218765043,0xda9218760543,0xda9218706543,0xda9218076543,0xda9210876543,0xda2918765430,0xda2918765403,0xda2918765043,0xda2918760543,0xda2918706543,0xda2918076543,0xda2910876543,0xda2198765430,0xda2198765403,0xda2198765043,0xda2198760543,0xda2198706543,0xda2198076543,0xda2190876543,0xea2109876543,0xd2a918765430,0xd2a918765403,0xd2a918765043,0xd2a918760543,0xd2a918706543,0xd2a918076543,0xd2a910876543,0xd2a198765430,0xd2a198765403,0xd2a198765043,0xd2a198760543,0xd2a198706543,0xd2a198076543,0xd2a190876543,0xe2a109876543,0xd21a98765430,0xd21a98765403,0xd21a98765043,0xd21a98760543,0xd21a98706543,0xd21a98076543,0xd21a90876543,0xe21a09876543,0xe210a9876543]⟩) (.leaf ⟨[19,28,37,42,70,73,1968],0xb7ac9a837263b5985c94a132ac842957c5147ba60589b6789abc,[]⟩)) (.leaf ⟨[22,25,37,67,170,1868],0xb4a09183794a865653b4c248356a9c392b516ab70586c789abc,[0xc7a9874316520,0xcaa9873615420,0xcba9786215430,0xc0a9867543210,0xcca9867504321,0xcba7986215430,0xc0a8967543210,0xcca8967504321,0xcb7a986215430,0xc08a967543210,0xcc8a967504321]⟩)) (.node (.node (.leaf ⟨[11,21,38,2040],0xb8a190837267594634270563151632407a0523146c8b9,[]⟩) (.leaf ⟨[19,52,69,134,265,522,1064,2000],0xb1a899837c67536a4a4236794276c86147b85067895cab9abc,[0x15da8976254301,0x15da9867254310,0x16fa7689253401,0x16fa6798253410]⟩)) (.leaf ⟨[14,21,67,137,289,562,1988],0xb0a19a8c7463564974936c234678ba92a5179b608758c9abc,[0x113a9874631520,0x117a9874361520,0x117a9578621430,0x11b9a867521430,0x11c9a867351420]⟩))) (.node (.node (.node (.leaf ⟨[7,25,2017],0xbca5978978625345b210963b1527c024a15c6784102a65789103ab,[0x3da9876352410,0x3da9876352140,0x3da9876325410,0x3da9876325140,0x3da9873652410,0x3da9873652140,0x3da9873625410,0x3da9873625140,0x3da9837652410,0x3da9837652140,0x3da9837625410,0x3da9837625140,0x3da9387652410,0x3da9387652140,0x3da9387625410,0x3da9387625140,0x3da3987652410,0x3da3987652140,0x3da3987625410,0x3da3987625140,0x3d3a987652410,0x3d3a987652140,0x3d3a987625410,0x3d3a987625140]⟩) (.leaf ⟨[19,28,37,42,73,262,641,1520],0xb0a392c8417a6585c94a2357ac42869c5168ab60793b789abc,[0x155a7896542310,0x155a7896452130,0x156a7698450321,0x157a6897543210,0x157a6897453120,0x15896a87541320]⟩)) (.leaf ⟨[19,37,73,134,776,1520],0xb7a09318674568c5aa4b23856742675c893145678b9056789caabc,[0xe4a9876531042,0xe4a9876351402,0xf0a4978625130,0xf0a4978265310,0xf9a4982763510,0xf9a4982673150,0xeea2918765430,0xf56a985742310,0xf56a985472130,0xff84a97653210,0x10094a78653210,0x10094a78563120]⟩)) (.node (.node (.leaf ⟨[11,21,38,88,1953],0xb8a190837263041758941235063245014205167851432896a05baac7,[0x95a9857641032,0x95a9857614302,0xaca9874652301,0xaca9874625031,0x95a9587641032,0x95a9587614302,0xaca9784652301,0xaca9784625031,0x95a5987641032,0x95a5987614302,0xaca7984652301,0xaca7984625031,0x955a987641032,0x955a987614302,0xac7a984652301,0xac7a984625031]⟩) (.leaf ⟨[19,28,37,98,137,262,522,1089,1968],0xb1a39a8c7265344594a83257c72485c5178607b68a99babc,[0x1789a874563120,0x179a8694752301,0x17a978a3654210]⟩)) (.leaf ⟨[21,26,38,67,161,265,1740],0xb0ac93842a7956c153467247356a973c92b41567c80678ab9abc,[0x120a9874326510,0x12aa9687315420,0x123a9683715420,0x12da9783265410,0x131a9738654210,0x12da9658714320,0x128a8976315420,0x132a9587643210,0x12fa9587614320,0x133a9687254310,0x1288a976315420,0x1329a587643210,0x12f9a587614320,0x1339a687254310]⟩)))) (.node (.node (.node (.node (.leaf ⟨[7,2040],0xb6a89c84706a5542312364b8c70319478c6b5704c53b9861a,[]⟩) (.leaf ⟨[19,37,73,134,266,524,2032],0xb7a09188796c5a42396784286796157895068793cbaabc,[]⟩)) (.leaf ⟨[30,35,69,137,273,2016],0xb1a2998374665a49b65873254ba82765b951876a9c068c79abc,[]⟩)) (.node (.node (.leaf ⟨[11,21,38,120,1985],0xb9ac9182786356bc4742a6c6374ab423796c8514679b8a0859abc,[0x82a9867541032,0x82a9867514302,0x82a9687541032,0x82a9687514302,0x82a6987541032,0x82a6987514302,0x826a987541032,0x826a987514302]⟩) (.leaf ⟨[37,50,70,73,131,273,522,1052,2016],0xb0aa918c726953456c7358a8276b5187607849ca9babc,[]⟩)) (.leaf ⟨[19,41,74,116,133,262,1944],0xb1ac938875623cb2534aca4937248c4175986057986ba9abc,[0x116a9847265301,0x116a9482765310,0x11aa7896254301,0x11aa7982654310,0x11a7a896254301,0x11a7a982654310]⟩))) (.node (.node (.node (.leaf ⟨[11,21,38,984],0xba239cb89c75961256347864c783b672845c9451768b9a4057689aabc,[0x64a9876354210,0x64a9867354210,0x64a9687354210,0x64a6987354210,0x5f5a987641032,0x5f5a987614302,0x656a987354210,0x666a987350412,0x666a987305142,0x676a985743210,0x687a984653201,0x687a984635021,0x697a986254103,0x676a958743210,0x687a948653201,0x687a948635021,0x697a968254103,0x676a598743210,0x687a498653201,0x687a498635021,0x697a698254103,0x6765a98743210,0x6874a98653201,0x6874a98635021,0x6976a98254103]⟩) (.leaf ⟨[37,50,70,73,138,145,259,1820],0xb0aa9c847923162345253468964c83a92b5186706879acbabc,[0x164a9834267510,0x154a9483276510,0x154a9428357610,0x154a9432865710,0x160a9873265410,0x160a9827346510,0x160a9832754610,0x1609a873265410,0x1609a827346510,0x1609a832754610]⟩)) (.leaf ⟨[13,22,35,81,138,2016],0xb0a1998a726357412368638547ba427658a9c1576850687bc99abc,[0x104a9876413520,0x10ca9876531420,0x10ca8976531420,0x10c8a976531420]⟩)) (.node (.node (.leaf ⟨[11,21,38,88,2016],0xb0a19a82796356475238738245bc2385679514768b940567a89caabc,[0xb1a9857631042,0xb1a9857613402,0xb1a9587631042,0xb1a9587613402,0xb1a5987631042,0xb1a5987613402,0xb15a987631042,0xb15a987613402]⟩) (.leaf ⟨[38,56,74,84,131,261,521,1041,2016],0xb9a791887c6a534a6c23579427b68516897607948cab9abc,[0x176a9857641032,0x1769a587614302,0x17695a86713402,0x176598a6731042]⟩)) (.leaf ⟨[19,37,73,134,266,524,1008],0x7ba019908127c468c5ab42936784826796517895608793cbaabc,[0x13fa7968543021,0x13fa7695840321,0x13fa9768453201,0x13fa6795480231,0x13fa9674852301,0x13fa6974582031,0x13fa9847653210,0x13fa6547980213,0x13fa9486752310,0x13fa6459782013,0x13fa4986572130,0x13fa4659872103]⟩))))

private def subTree_2 : BTree Row :=
  .node (.node (.node (.node (.node (.leaf ⟨[255],0xc1001cba982653772456673455376445673ab89298ba189ab0c,[0xf321a9876540,0xf321a9876504,0xf321a9876054,0xf321a9870654,0xf321a9807654,0xf321a9087654,0xf321a0987654,0xf3210a987654,0x10a2198765430,0x10a2198765403,0x10a2198765043,0x10a2198760543,0x10a2198706543,0x10a2198076543,0x10a2190876543,0x10a2109876543,0x102a198765430,0x102a198765403,0x102a198765043,0x102a198760543,0x102a198706543,0x102a198076543,0x102a190876543,0x102a109876543,0x1021a98765430,0x1021a98765403,0x1021a98765043,0x1021a98760543,0x1021a98706543,0x1021a98076543,0x1021a90876543,0x1021a09876543,0x11210a9876543]⟩) (.leaf ⟨[11,21,38,76,82,161,1944],0xb1ac92837463bc585234794ca3b72845c51479b60587a6989abc,[0x122a9783654210,0x147a9874265103,0x122a7983654210,0x147a8974265103,0x1227a983654210,0x1478a974265103]⟩)) (.leaf ⟨[14,21,41,67,178,1988],0xb0ac9189786354bc77436ac238746b9a29617ab50687c589abc,[0xc8a9874631520,0xcda9786521430,0xcda7986521430,0xcd7a986521430]⟩)) (.node (.node (.leaf ⟨[19,37,73,398,1776],0xb1a29a8bcc73656549467354cb4276ca5167ba80957689abc,[0x79a8497653210,0x798a497653210]⟩) (.leaf ⟨[22,35,69,137,273,522,1036,2016],0xb0a1928a736c574365ba93657882756951678960784ba9cabc,[0x166a8769531420,0x1668a765931240]⟩)) (.leaf ⟨[11,28,69,161,274,550,1992],0xb0a1948a7c635469243768c93a7269c6179b50867958ababc,[0x118a9875416230,0x119a5987614320,0x11b6a987514320,0x11d9a786415320]⟩))) (.node (.node (.node (.leaf ⟨[7,25,2018],0xb7a0938c7a695546823c72347658c12345678a9819a4056789abbc,[0x3ea9876452031,0x3ea9876425031,0x3ea9874652031,0x3ea9874625031,0x3ea9847652031,0x3ea9847625031,0x3ea9487652031,0x3ea9487625031,0x3ea4987652031,0x3ea4987625031,0x3e4a987652031,0x3e4a987625031]⟩) (.leaf ⟨[19,28,37,42,70,137,321,1968],0xb0a8938a716239c5794a534a7c72549c4175ab60976b889abc,[0x159a9874651320,0x1599a874651320]⟩)) (.leaf ⟨[21,26,38,41,67,1932],0xb0ac91887369245253bc47542379a8a3c92b41759c6057ab689abc,[0x101a9876215430,0xdaa9867105432,0x102a9875604321,0x102a9875063421,0xdaa9687105432,0x102a9785604321,0x102a9785063421,0xdaa6987105432,0x102a7985604321,0x102a7985063421,0xda6a987105432,0x1027a985604321,0x1027a985063421]⟩)) (.node (.node (.leaf ⟨[13,35,81,134,1818],0xbca59a8072bc2634951582347846c638ba3246589b91c7058697aabc,[0x94a9876435120,0xa9a9874365120,0x96a9875361420,0xa3a9857362410,0xa5a9857326410,0xa5a9854761320,0xaca9854276310,0x98a9578364120,0x9ba9683754120,0x9da9784265310,0x97a9538764210,0xa6a9748265310,0xada9743865210,0x98a5978364120,0x9ba6983754120,0x9da7984265310,0x97a5938764210,0xa6a7948265310,0xada7943865210,0x985a978364120,0x9b6a983754120,0x9d7a984265310,0x975a938764210,0xa67a948265310,0xad7a943865210]⟩) (.leaf ⟨[22,25,37,98,131,266,577,1036,1968],0xb0aa918c7364958594a23587c4275b85178608769ca9babc,[0x174a8953674102,0x178a9854762310,0x1789a783654012]⟩)) (.leaf ⟨[11,44,49,69,134,274,1752],0xb0ac9189237ca65257346c7493a52476c41657980567b8ba9abc,[0x120a9875264301,0x12ca9785264130,0x12da9648753210,0x134a9768354120,0x128a6978254301,0x135a8697543210,0x136a9687543021,0x137a9687154230,0x1286a978254301,0x1358a697543210,0x1369a687543021,0x1379a687154230]⟩)))) (.node (.node (.node (.node (.leaf ⟨[11,117,1926],0xb9a094887564ca9253ac434857c13245b789c2a7189a60789a6bc,[0x25a9847620531,0x25a9847260531,0x25a9842760531,0x25a9487620531,0x25a9487260531,0x25a9482760531,0x25a4987620531,0x25a4987260531,0x25a4982760531,0x254a987620531,0x254a987260531,0x254a982760531]⟩) (.leaf ⟨[21,26,38,41,67,204,385,1904],0xb1a2958673436c5894aa348c829b641569c706a7b589abc,[0x14ca9847653210,0x14c9a847653210]⟩)) (.leaf ⟨[21,26,38,41,67,972],0x1ba829c482873967354b6c654379a8ac39b247169c5607ab589abc,[0xd8a9876215430,0xd9a9876325410,0xd9a9786325410,0xd9a7986325410,0xda7a986325410,0xdb7a985624310,0xdb7a985263410,0xdc8a976543210,0xdc8a976453201,0xdd8a976504321,0xdd8a976053421,0xdc8a796543210,0xdc8a796453201,0xdd8a796504321,0xdd8a796053421,0xdc87a96543210,0xdc87a96453201,0xdd87a96504321,0xdd87a96053421]⟩)) (.node (.node (.leaf ⟨[11,21,38,216,1889],0xb0ac918275bc3695484623c53864b423856c9714568b9a097aabc,[0x84a9587641032,0x84a9587614302,0x8ba9748653201,0x8ba9748635021,0x84a5987641032,0x84a5987614302,0x8ba7948653201,0x8ba7948635021,0x845a987641032,0x845a987614302,0x8b7a948653201,0x8b7a948635021]⟩) (.leaf ⟨[37,42,67,92,137,262,529,1042,2016],0xb0a192837c6958456aa367c428ab518960794cb789abc,[]⟩)) (.leaf ⟨[19,37,73,134,266,540,1520],0xb1a293c8437c86b65aa47346c5276c41657890567898baabc,[0x11aa6879453201,0x11aa6784952301,0x11aa6948753210,0x11aa6497852310,0x11e85a97643210,0x11e8576a943201]⟩))) (.node (.node (.node (.leaf ⟨[19,37,73,910],0xbac395984b7326a796152480874b2513763ca1425c2514ba801320b76,[0x58a9876321540,0x58a9873625140,0x58a9873265410,0x64a9873216540,0x59a9867215430,0x59a9862714530,0x59a9862174350,0x59a9687215430,0x59a9682714530,0x59a9682174350,0x59a6987215430,0x59a6982714530,0x59a6982174350,0x627a986524130,0x627a985621430,0x627a986254310,0x627a985261340,0x677a986215430,0x627a982653410,0x627a982563140,0x677a982614530,0x677a982164350,0x6a8a947653210,0x6b8a957614320,0x6b8a957164230,0x6b8a951762430,0x6a8a497653210,0x6b8a597614320,0x6b8a597164230,0x6b8a591762430,0x6a84a97653210,0x6b85a97614320,0x6b85a97164230,0x6b85a91762430]⟩) (.leaf ⟨[21,26,41,70,131,321,546,1932],0xb4a09a8c71694535248724375a8983c92b518760786cb9aabc,[0x165a9874326510,0x155a8947325610,0x155a9843726501,0x15fa9843275610,0x15ea9687324510,0x15ea6983725401,0x162a8976324510,0x162a9873625401,0x16ca9873264510]⟩)) (.leaf ⟨[13,22,42,81,161,1986],0xb0a19a83796652347748536c237658b942576a8981506879cbaabc,[0x105a9873165042,0x105a9837610542,0x10aa9687520431,0x10aa9678254031,0xf6a9687105432,0x10aa6987520431,0x10aa6978254031,0xf6a6987105432,0x10a6a987520431,0x10a6a978254031,0xf66a987105432]⟩)) (.node (.node (.leaf ⟨[19,37,73,142,2032],0xb0a19a8c726459483765cb72856ca61587ba50679839abc,[]⟩) (.leaf ⟨[35,44,69,74,134,137,273,530,1044,2016],0xb0a192897c68534579a375c8527961b770984cab689abc,[]⟩)) (.leaf ⟨[19,37,73,134,266,524,1520],0xb0a792583674168c5aa4b2385673276584165789056789cbaabc,[0x13ca5869473102,0x13ca5684971302,0x13ca5948673120,0x13ca5496871320,0x14284a96572130,0x1428465a972103]⟩))))

private def subTree_3 : BTree Row :=
  .node (.node (.node (.node (.node (.leaf ⟨[63,1985],0xb0a193827c69576234645a9877395a6842876a9516879aa0bc,[]⟩) (.leaf ⟨[21,26,38,41,193,322,1932],0xb9aa9182736187532bc454239a78c3a829417596057a86cb9abc,[0x147a9872106543,0x124a9867105432,0x124a9687104523,0x125a7986543210,0x127a7986105432,0x143a7983605421,0x143a7983064521,0x1257a986543210,0x1277a986105432,0x1437a983605421,0x1437a983064521]⟩)) (.leaf ⟨[11,21,50,76,225,1926],0xb5aa9c8470634575234148735c234578b982c91b6078a69aabc,[0xcaa9856710432,0xcea9785610432,0xbfa9786250431,0xbfa9782605341,0xcea7985610432,0xbfa7986250431,0xbfa7982605341,0xce7a985610432,0xbf7a986250431,0xbf7a982605341]⟩)) (.node (.node (.leaf ⟨[11,21,102,184,1985],0xb1ac9288796354bc743a6c6374ab42967c851679b8a0859abc,[0x7aa9587631042,0x7aa9587613402,0x7aa5987631042,0x7aa5987613402,0x7a5a987631042,0x7a5a987613402]⟩) (.leaf ⟨[19,37,84,98,137,266,524,1968],0xb9a09a837263b5cc58413278952479417a586057986cba9abc,[0x15aa9847653102,0x15ba9681754320,0x15ba6981574230,0x15c798a6543102,0x15d7a983654210,0x171a9874650321]⟩)) (.leaf ⟨[26,41,67,133,276,550,1992],0xb0a19c8a74635469c243768a937269a6179b50867958bcabc,[0x114a9875316420,0x118a9867215340,0x11aa5987614320,0x11c6a987514320,0x11d7a986215430]⟩))) (.node (.node (.node (.leaf ⟨[13,50,1987],0xb9a09a817c665723a42436597432765ab832457698b719a809abcc,[0x40a9872615043,0x40a9872610543,0x40a9872165043,0x40a9872160543,0x40a9827615043,0x40a9827610543,0x40a9827165043,0x40a9827160543,0x40a9287615043,0x40a9287610543,0x40a9287165043,0x40a9287160543,0x40a2987615043,0x40a2987610543,0x40a2987165043,0x40a2987160543,0x402a987615043,0x402a987610543,0x402a987165043,0x402a987160543]⟩) (.leaf ⟨[13,19,38,74,97,148,385,1848],0xb0a59981743263a45c5684ca3b62845b41586c70967a989abc,[0x154a9782564130,0x155a8973564120,0x15aa9837645210,0x15ba9843765210,0x1558a973564120,0x15a9a837645210,0x15b9a843765210]⟩)) (.leaf ⟨[11,21,44,50,193,1862],0xb0ac9384718586156bc345423a6c234569b892ca1b7056987a9abc,[0xdba9875610432,0x102a9857621430,0xdda9687521430,0xdca9687154320,0xf7a9867541320,0xf7a9867514230,0x103a9867154320,0xdda6987521430,0xdca6987154320,0xf7a8967541320,0xf7a8967514230,0x103a8967154320,0xdd6a987521430,0xdc6a987154320,0xf78a967541320,0xf78a967514230,0x1038a967154320]⟩)) (.node (.node (.leaf ⟨[7,26,73,164,1841],0xb0ac9a8172ac5612b3654945c235846c423658a97145689a8097babc,[0xa3a9874625031,0x96a9873265401,0xaaa9843765201,0xaba9863712540,0x98a9487651032,0x99a9684753201,0xa6a9583674021,0x9da9648753201,0xada9638750421,0xaea9854762310,0x98a4987651032,0x99a6984753201,0xa6a5983674021,0x9da6948753201,0xada6938750421,0xaea8954762310,0x984a987651032,0x996a984753201,0xa65a983674021,0x9d6a948753201,0xad6a938750421,0xae8a954762310]⟩) (.leaf ⟨[21,26,44,97,131,265,518,1090,1968],0xb3a19a88726345c594a7345c84275b9517960876c89ababc,[0x178a8963754120,0x17aa9854762301,0x176a9684753120,0x179a7894650312]⟩)) (.leaf ⟨[13,22,35,81,266,641,1508],0xb0a19238cc7a63856743865c437568ba92a51678c60874b99abc,[0x121a9876432510,0x128a9856721430,0x12ba5986721430,0x12ea6987352410,0x12fa6987325410,0x132a6982745310,0x135a6984751320,0x136a6498725310,0x1299a876531420,0x138a5897643210,0x139a5987641320,0x13aa5987624310]⟩)))) (.node (.node (.node (.node (.leaf ⟨[27,101,1926],0xb0a49a8973652c475234c1437b5a823457b89c29a819a60789a6bc,[0x26a9827160543,0x26a9827106543,0x26a9821760543,0x26a9821706543,0x26a9287160543,0x26a9287106543,0x26a9281760543,0x26a9281706543,0x26a2987160543,0x26a2987106543,0x26a2981760543,0x26a2981706543,0x262a987160543,0x262a987106543,0x262a981760543,0x262a981706543]⟩) (.leaf ⟨[21,26,38,41,131,321,588,1968],0xb8a1938a72639c5794a734ac5297b41579c607a68b89abc,[0x14d9a874653210]⟩)) (.leaf ⟨[13,22,35,81,138,996],0x4ba629908ac7c86165254861a7130c98b5728317ba3b0c183279ca,[0xd9a9876512430,0xdea9876531420,0xdea8976531420,0xdf8a976532410,0xe08a967452310,0xe08a976425301,0xe18a973645201,0xe28a974651320,0xe18a937654210,0xe28a947615302,0xe39a786543210,0xe39a768534201,0xe49a867541320,0xe49a876514302,0xe397a86543210,0xe397a68534201,0xe498a67541320,0xe498a76514302]⟩)) (.node (.node (.leaf ⟨[14,19,37,201,1904],0xb9a19a8273ab5635464583764ba728456b9415768a9c0687c9abc,[0x82a9847625031,0x82a9847265301,0x8aa9648753201,0x8aa9648573021,0x8aa6948753201,0x8aa6948573021,0x8a6a948753201,0x8a6a948573021]⟩) (.leaf ⟨[19,28,37,42,70,73,385,642,1904],0xb7a1928374965c56849a356c842679c51b760983ab789abc,[0x172a9847653210,0x172a9846752310]⟩)) (.leaf ⟨[11,60,69,134,273,546,1992],0xb9ac91827863526c97436aca34278c6147b85067b85a99abc,[0x119a8974625301,0x119a9847265310,0x11e78a69534201,0x11e7a896354210]⟩))) (.node (.node (.node (.leaf ⟨[7,41,82,924],0xcba529958207016a74195b48376406432482563b160527a70326851cc9,[0x5ea9874265031,0x59a9847256301,0x59a9842765310,0x6ca9873265410,0x59a9487256301,0x59a9482765310,0x6ca9783265410,0x59a4987256301,0x59a4982765310,0x6ca7983265410,0x625a986741302,0x625a987614320,0x686a987245301,0x636a987354021,0x6d7a986205413,0x686a982754310,0x636a983745012,0x6d7a982650431,0x6e7a983265410,0x6b7a948653210,0x6b7a946835201,0x6f8a967254310,0x6f8a962745301,0x6b7a498653210,0x6b7a496835201,0x6f8a697254310,0x6f8a692745301,0x6b74a98653210,0x6b74a96835201,0x6f86a97254310,0x6f86a92745301]⟩) (.leaf ⟨[14,41,50,81,131,261,580,1944],0xb1a59c8a73625425347c98493a7245894157b860786ba9cabc,[0x156a9847365120,0x15ba9853176420,0x160a9483756210,0x168a9682175340,0x1639a786254130,0x16c9a872645310,0x16b9a872165430]⟩)) (.leaf ⟨[22,35,69,137,280,2016],0xb8a190837267594326506314024203618551203498a04521b7976a,[0xe9a9876351042,0xe9a9873651402,0xfba6978542301,0xfba6975842031,0xfaa5987614320,0xfb6a978542301,0xfb6a975842031,0xfa5a987614320]⟩)) (.node (.node (.leaf ⟨[14,21,41,67,1970],0xb0a491897267534c5884c738245b9324758a9a160587c69abc,[0xb8a9874631520,0xb8a9874365120,0xb9a9873654120,0xb9a9873561420,0xb9a9783654120,0xb9a9783561420,0xb9a7983654120,0xb9a7983561420,0xb97a983654120,0xb97a983561420]⟩) (.leaf ⟨[35,44,70,73,133,146,266,273,532,2016],0xb8a193897c6a524379435ac872695198607b4ca7b89abc,[0x17c9a876542310]⟩)) (.leaf ⟨[25,35,69,134,276,522,1512],0xb8a190087372264756943517263421305512430c04815ca68a9b,[0x128a9874615302,0x136a5978364012,0x143a6987425310,0x13ea6894725130,0x133a5938764210,0x144a6957824130,0x13da5498763210,0x13f6a978524301,0x14085a97643210,0x14595876a43021,0x146a5896714230]⟩))))

private def subTree_4 : BTree Row :=
  .node (.node (.node (.node (.node (.leaf ⟨[31,993],0x8ba719028137c463c56543a98726359a78472856a95b16789aa90bc,[0x123a987165402,0x123a987165042,0x123a987160542,0x123a987106542,0x123a981765402,0x123a981765042,0x123a981760542,0x123a981706542,0x123a918765402,0x123a918765042,0x123a918760542,0x123a918706542,0x123a198765402,0x123a198765042,0x123a198760542,0x123a198706542,0x1231a98765402,0x1231a98765042,0x1231a98760542,0x1231a98706542]⟩) (.leaf ⟨[21,26,38,41,67,140,2000],0xb8ac9183796253bc67a48734a6c62947b41769c5067ab5889abc,[]⟩)) (.leaf ⟨[14,21,35,73,402,1764],0xb1ac9384b47a6c75664357c237456ba92a5167b80567c899abc,[0xc9a9876431520,0xcea9687351420,0xcfa7985621430,0xc1a8597643210,0xd0a8596740321,0xcf7a985621430,0xc18a597643210,0xd08a596740321]⟩)) (.node (.node (.leaf ⟨[11,21,166,353,1752],0xb0ac9183b97c263564a45c73ab52476c941567b9807a689abc,[0x7aa9487652130,0x7aa9487625310,0x7ba6398754210,0x7ba6398745120,0x7b6a398754210,0x7b6a398745120]⟩) (.leaf ⟨[21,42,88,100,131,265,518,1968],0xb1a39c8a726345c859473258427b5951479a60578968ababcc,[0x15fa8947651032,0x169a9682571403,0x169a6982754130,0x16c789a6541032,0x1707a892653140,0x17078a92561304]⟩)) (.leaf ⟨[13,54,67,145,289,522,1988],0xb1a29c83796456ca884376c73246b9aa25179c608b5879abc,[0x119a9874631520,0x119a9784361520,0x11aa9748261530,0x11aa9478621530,0x11ea9876531420,0x11ea9786351420]⟩))) (.node (.node (.node (.leaf ⟨[11,21,2022],0xb7a590837a6852438657c1327568b9c2a91a4056789a4bc,[0x41a9876521430,0x41a9875621430,0x41a9857621430,0x41a9587621430,0x41a5987621430,0x415a987621430]⟩) (.leaf ⟨[21,26,38,41,67,196,392,1904],0xb0a8938271396c56a486324a426598514c697056ba7cb89abc,[0x156a8976541032,0x15ba8946753210,0x15ba8946573201,0x1568a976541032,0x15b8a946753210,0x15b8a946573201]⟩)) (.leaf ⟨[13,22,49,74,131,1892],0xb0ac9a8173bc365654841236c236548b992a41865c70586b79aabc,[0x104a9857612430,0x105a9857461320,0x105a9854716302,0xdfa9586710432,0x106a9846751320,0x106a9847615302,0xdfa5986710432,0x106a8946751320,0x106a8947615302,0xdf5a986710432,0x1068a946751320,0x1068a947615302]⟩)) (.node (.node (.leaf ⟨[14,19,37,73,1008],0x7ba8195b8a97426645054963012c7302764c8231c45781c0576389ab,[0xa97a986524130,0xa97a985621430,0xa97a986254310,0xa97a985261340,0xa97a982653410,0xa97a982563140,0xaf8a976543210,0xb08a976543201,0xb08a976453021,0xb08a974650321,0xaf8a796543210,0xb08a796543201,0xb08a796453021,0xb08a794650321,0xaf87a96543210,0xb087a96543201,0xb087a96453021,0xb087a94650321]⟩) (.leaf ⟨[28,37,50,70,73,138,145,259,2016],0xb9a09a81736c524635b73256982567a518760784c9ba9abc,[]⟩)) (.leaf ⟨[11,28,37,70,145,770,1512],0xb0a192c8875a6c653743658c93a32876c41768a50687b4b99abc,[0x121a9786524301,0x130a6978524031,0x12fa5984763210,0x137a6985734012,0x133a6948753021,0x1296a795834201,0x13985a79643210,0x13a85a97643021,0x13ba5978634120]⟩)))) (.node (.node (.node (.node (.leaf ⟨[11,53,966],0x9ba1890b8367276705b2148c4370151304986a452cc4132a30218ca9b,[0x27a9874620531,0x27a9874260531,0x27a9847620531,0x27a9847260531,0x27a9487620531,0x27a9487260531,0x27a4987620531,0x27a4987260531,0x284a987651032,0x295a987624301,0x2a5a987620431,0x295a987264301,0x2a5a987260431,0x2b5a982764310,0x2c5a983760421,0x2d6a983715420,0x2d6a983175420,0x2b5a928764310,0x2c5a938760421,0x2d6a938715420,0x2d6a938175420,0x2b5a298764310,0x2c5a398760421,0x2d6a398715420,0x2d6a398175420,0x2b52a98764310,0x2c53a98760421,0x2d63a98715420,0x2d63a98175420]⟩) (.leaf ⟨[37,42,70,73,145,274,540,2016],0xb1a296837c6859437aa357c729b6417695067a848cb9abc,[0x14ca7986543210,0x14d7a986543210]⟩)) (.leaf ⟨[21,26,35,73,134,1836],0xb8a190837124263018756494235071635425510439c04529caab86,[0xdba9876314520,0xdba9867315402,0xe5a9865704321,0xe6a9876254310,0xe1a9785642301,0xe0a9785603421,0xe1a9758643210,0xe0a9758604312,0xe7a9865743210,0xe1a7985642301,0xe0a7985603421,0xe1a7958643210,0xe0a7958604312,0xe7a8965743210,0xe17a985642301,0xe07a985603421,0xe17a958643210,0xe07a958604312,0xe78a965743210]⟩)) (.node (.node (.leaf ⟨[7,41,82,156,2016],0xb0a19a8279665741238c385675267b89317856a9405678a9cabbc,[0x8aa9586741302,0x8aa9587614320,0x8aa5986741302,0x8aa5987614320,0x8a5a986741302,0x8a5a987614320]⟩) (.leaf ⟨[19,28,37,42,73,134,322,385,1776],0xb1ac93845279685ca464357ac52967c716a607b39b889abc,[0x173a9478653201,0x173a9487652310,0x1739a478653201,0x1739a487652310]⟩)) (.leaf ⟨[19,37,73,134,266,540,2016],0xb8a190837267594312066310242031512073a04321b54689b,[]⟩))) (.node (.node (.node (.leaf ⟨[11,21,97,1926],0xb8a0928371602347513409431058263245178a4259051967a04512bb6c,[0x5fa9876352140,0x5fa9876325410,0x65a9876321540,0x5fa9873652140,0x5fa9873625410,0x65a9873621540,0x5aa9857621430,0x68a9856271430,0x68a9856217340,0x68a9852671430,0x68a9852617340,0x5aa9587621430,0x68a9586271430,0x68a9586217340,0x68a9582671430,0x68a9582617340,0x5aa5987621430,0x68a5986271430,0x68a5986217340,0x68a5982671430,0x68a5982617340,0x5a5a987621430,0x685a986271430,0x685a986217340,0x685a982671430,0x685a982617340]⟩) (.leaf ⟨[21,26,41,70,164,200,259,1904],0xb1aa9c827934366594a8364542856951486c70568b79cbaabc,[0x154a9486751032,0x160a8975641032,0x16da8937652140,0x16da9845762103,0x1608a975641032,0x16d8a937652140,0x16d9a845762103]⟩)) (.leaf ⟨[21,41,70,138,259,1776],0xb7a091825973c6445ca4b63129573264759a5146798057698acbbc,[0x10ca9487653210,0x10aa9478632510,0x10aa9487365210,0x10aa9463782501,0x10aa9436875201,0xf2a4986751032,0x10ba9386754210,0x10ba9368572410,0xf24a986751032,0x10b9a386754210,0x10b9a368572410]⟩)) (.node (.node (.leaf ⟨[11,21,70,161,1912],0xb8a190837685260759426344275316051064923c03214cb8a7,[0xb9a9847652130,0xb9a9847625310,0xbaa9837654210,0xbaa9837645120,0xbaa8937654210,0xbaa8937645120,0xba8a937654210,0xba8a937645120]⟩) (.leaf ⟨[37,42,70,73,131,148,268,529,1042,2016],0xb0a192897c68534679a356c842985179607b4ca7b89abc,[]⟩)) (.leaf ⟨[19,37,73,262,522,1008,1153],0xb3a79108217c6485ca4b23695784256879c517689608793baabc,[0x129a9876543210,0x13fa9846572130,0x1424a986572130,0x1394a978635210,0x13949a76832510,0x1384a879265310,0x14059a86371420,0x13848a72963510,0x1405a983674120,0x1455a397862410,0x14553a98764210]⟩))))

private def subTree_5 : BTree Row :=
  .node (.node (.node (.node (.node (.leaf ⟨[31,2016],0xb8a09283716759431025663124509420351785124308aa0451623bb,[]⟩) (.leaf ⟨[11,37,50,76,81,134,1944],0xb9a09a8c7261435152348c6473982765c41876b50687ab99aabc,[0x148a9874165230,0x12aa9782654301,0x149a9873265140,0x12aa7982654301,0x149a8973265140,0x12a7a982654301,0x1498a973265140]⟩)) (.leaf ⟨[13,22,49,74,387,1764],0xb1aa938bcc7465654742365c234576b992a5176c8067b89aabc,[0xcba9856710432,0xcda9586710432,0xbfa9687450321,0xbfa9684705312,0xcfa5986710432,0xc2a7596840321,0xc2a7598604312,0xcf5a986710432,0xc27a596840321,0xc27a598604312]⟩)) (.node (.node (.leaf ⟨[19,44,197,330,1968],0xb1aa928c7463c95834983725b72845a51478b960587a96abcc,[0x7ba4897653102,0x7ba4987651320,0x7b4a897653102,0x7b4a987651320]⟩) (.leaf ⟨[26,44,67,133,273,545,1030,1992],0xb8a19c8379675346c2463b79a34276a851678a6079598acbbc,[0x1638a974625031,0x170a8795326410,0x16389a47265301,0x170a7859236140,0x16e894a7265301,0x16e8497a625031,0x1716a897425310]⟩)) (.leaf ⟨[35,69,137,273,518,1050,2016],0xb8a0918c7a6253475ca9356787235698c5178960784ba9abc,[0x11ba9876453120,0x11ba9786435120,0x11ca9746825130,0x11ca9476852130]⟩))) (.node (.node (.node (.leaf ⟨[11,21,230,1848],0xb1a296897bc436549c5845ca38b4286c95168b97045a6897abc,[0x42a9683754210,0x42a9638754210,0x42a6983754210,0x42a6938754210,0x426a983754210,0x426a938754210]⟩) (.leaf ⟨[21,26,38,41,131,321,578,1932],0xb4a59a8973685153b7c424935a78c3a8297159607a6cb89abc,[0x159a9874326510,0x153a9847326510,0x15aa9843726510,0x15aa9843275610,0x156a9687325410,0x156a6987324501,0x158a9876325410,0x15ca9873625410,0x15ca9873264510]⟩)) (.leaf ⟨[11,44,50,81,133,1862],0xbca49a83712c569056324c148536234658a982c91b7058697ababc,[0x105a9857620431,0xe6a9854761320,0x107a9873165420,0xe2a9687520431,0xe1a9687154320,0xeba9748561320,0xf8a9847615320,0x108a9857164320,0xe2a6987520431,0xe1a6987154320,0xeba7948561320,0xf8a8947615320,0x108a8957164320,0xe26a987520431,0xe16a987154320,0xeb7a948561320,0xf88a947615320,0x1088a957164320]⟩)) (.node (.node (.leaf ⟨[14,19,37,73,1968],0xb2a1998a7561243657748836524ba328765b9417856a9c05678c9abc,[0xa7a9874625130,0xa7a9874265310,0xb1a9873652410,0xb1a9873562140,0xb1a9783652410,0xb1a9783562140,0xb1a7983652410,0xb1a7983562140,0xb17a983652410,0xb17a983562140]⟩) (.leaf ⟨[28,37,50,70,73,131,273,522,2016],0xb0a19a89736c524356b73658982576a518760784b9ca9abc,[]⟩)) (.leaf ⟨[11,21,50,76,97,134,1944],0xb3a29a8c706432515243874c93b82754c41875b60587a699aabc,[0x12aa9876345021,0x12aa9873654201,0x12aa8976345021,0x12aa8973654201,0x12a8a976345021,0x12a8a973654201]⟩)))) (.node (.node (.node (.node (.leaf ⟨[7,57,1985],0xb8ac90837964516c9a64283c7236748c12436b87a9513476b89aa05bc,[0x28a9873652410,0x28a9873652140,0x28a9873625410,0x28a9873625140,0x28a9873265410,0x28a9873265140,0x28a9837652410,0x28a9837652140,0x28a9837625410,0x28a9837625140,0x28a9837265410,0x28a9837265140,0x28a9387652410,0x28a9387652140,0x28a9387625410,0x28a9387625140,0x28a9387265410,0x28a9387265140,0x28a3987652410,0x28a3987652140,0x28a3987625410,0x28a3987625140,0x28a3987265410,0x28a3987265140,0x283a987652410,0x283a987652140,0x283a987625410,0x283a987625140,0x283a987265410,0x283a987265140]⟩) (.leaf ⟨[37,50,70,73,138,145,284,2016],0xb1aa9c82736956453c7325a8276b4187650687949acbabc,[0x14ea9876543210,0x14fa8976543210,0x14f8a976543210]⟩)) (.leaf ⟨[14,21,35,73,146,1892],0xb0a39a81734bc65856641238c236548ba92a41865b70586c799abc,[0xdaa9876431520,0xe5a9867352401,0xdfa9785621430,0xe8a9857634210,0xe9a9857641302,0xdfa7985621430,0xe8a8957634210,0xe9a8957641302,0xdf7a985621430,0xe88a957634210,0xe98a957641302]⟩)) (.node (.node (.leaf ⟨[11,21,38,449,1656],0xb0ac9184b27959665c4743ca36b327456c9415678b9806798aabc,[0x84a9847652031,0x84a9847625301,0x84a9487652031,0x84a9487625301,0x8da6938574201,0x8da6938547021,0x8da6398574201,0x8da6398547021,0x8d6a938574201,0x8d6a938547021,0x8d6a398574201,0x8d6a398547021]⟩) (.leaf ⟨[19,28,38,41,69,194,266,641,1904],0xb0a1928374596c56849a3568c42679c5198607b3a7b89abc,[0x173a9847563012,0x174a9847653120,0x175a9847652310]⟩)) (.leaf ⟨[25,42,67,133,262,564,1992],0xb1a3928c79685364c74836ba3427896147895068795acbabc,[0x117a9847625301,0x117a9487265310,0x11c7a896524301,0x11c7a986254310]⟩))) (.node (.node (.node (.leaf ⟨[11,49,70,1925],0xb8a0928371632457514320942150863051478a4263951430697a09cab2,[0x60a9876542130,0x60a9876452130,0x66a9874631520,0x66a9874361520,0x62a9836725401,0x63a9847631520,0x62a9836275401,0x63a9847361520,0x5ba9853762410,0x6da9853726410,0x6da9853276410,0x62a9386725401,0x63a9487631520,0x62a9386275401,0x63a9487361520,0x5ba9583762410,0x6da9583726410,0x6da9583276410,0x62a3986725401,0x63a4987631520,0x62a3986275401,0x63a4987361520,0x5ba5983762410,0x6da5983726410,0x6da5983276410,0x623a986725401,0x634a987631520,0x623a986275401,0x634a987361520,0x5b5a983762410,0x6d5a983726410,0x6d5a983276410]⟩) (.leaf ⟨[11,44,49,82,133,321,518,1944],0xb0a59a8c736945152834c8493a72548c417589608b6a79babc,[0x155a8957264310,0x168a9874156230,0x15aa9687254310,0x16da7893265410,0x16189a76254310,0x16ea9873654120,0x16fa9783265410]⟩)) (.leaf ⟨[7,41,81,138,276,2016],0xb8a092837167594310263124054203156851240736a04512c798bc,[0x106a9876315402,0x106a9783651042,0x10ba6897542130,0x10ba6985724310,0xfba7986521430,0x10b6a897542130,0x10b6a985724310,0xfb7a986521430]⟩)) (.node (.node (.leaf ⟨[13,22,42,49,1987],0xb8a1908372675632049425360630245714230685151c0b897a,[0xb8a9876510432,0xb8a9876154032,0xb8a9867510432,0xb8a9867154032,0xb8a9687510432,0xb8a9687154032,0xb8a6987510432,0xb8a6987154032,0xb86a987510432,0xb86a987154032]⟩) (.leaf ⟨[35,44,69,74,137,146,262,529,1044,2016],0xb8a19083726759450363041242505120a042b166857389,[0x17ca9785641302]⟩)) (.leaf ⟨[19,37,70,137,266,1008,1540],0xb3a09982179c67458a4b23468c7725689615789506879c3baabc,[0x129a7986541032,0x1415a769842310,0x13a498a6375102,0x1465a978463120,0x13a49a83675120,0x1465a794863102,0x1404a837965201,0x1404a389765210]⟩))))

private def subTree_6 : BTree Row :=
  .node (.node (.node (.node (.node (.leaf ⟨[15,497],0x948ba90b3831b72376602585a41653724a0c76250a315c01a48b2a210c9,[0x1365a98724301,0x1365a98724031,0x1365a98720431,0x1365a98274301,0x1365a98274031,0x1365a98270431,0x1365a92874301,0x1365a92874031,0x1365a92870431,0x1365a29874301,0x1365a29874031,0x1365a29870431,0x13652a9874301,0x13652a9874031,0x13652a9870431,0x14a3987615402,0x14a3987615042,0x14a3987610542,0x14a3987165402,0x14a3987165042,0x14a3987160542,0x14a3981765402,0x14a3981765042,0x14a3981760542,0x14a3918765402,0x14a3918765042,0x14a3918760542,0x14a3198765402,0x14a3198765042,0x14a3198760542,0x143a987615402,0x143a987615042,0x143a987610542,0x143a987165402,0x143a987165042,0x143a987160542,0x143a981765402,0x143a981765042,0x143a981760542,0x143a918765402,0x143a918765042,0x143a918760542,0x143a198765402,0x143a198765042,0x143a198760542,0x1521a98765430,0x1632a98765401,0x1632a98765041,0x1632a98760541,0x1732a98706541,0x1732a98076541,0x1732a90876541,0x1732a09876541,0x17320a9876541]⟩) (.leaf ⟨[11,21,44,70,161,274,1992],0xb0a4998a7c6153647247368c83972856c61578b50687aba99abc,[0x149a9876425031,0x12ba7896354201,0x14aa9867425130,0x12b7a896354201,0x14a9a867425130]⟩)) (.leaf ⟨[7,26,73,164,305,1986],0xb1a39a8c7468564724873c732846c524678a991a607b859babc,[0xbea9874625031,0xcca9487651032,0xd0a6987541032,0xc2a6978524031,0xc3a7986250431,0xd06a987541032,0xc26a978524031,0xc37a986250431]⟩)) (.node (.node (.leaf ⟨[19,37,73,142,1008],0x3ba019cb8ac742694529487365cb78256ca65187ba56079839abc,[0x7c8a976524130,0x7c8a975621430,0x7c8a976254310,0x7c8a975261340,0x7c8a972653410,0x7c8a972563140,0x7d8a917654320,0x7e9a786543210,0x7f9a786543210,0x7f9a786453120,0x7f9a784651320,0x7e97a86543210,0x7f97a86543210,0x7f97a86453120,0x7f97a84651320]⟩) (.leaf ⟨[19,56,69,137,262,524,1058,2000],0xb7a0928c78635a46ca413279624879416b7850679859caabbc,[0x161a9784651302,0x170a7958162043,0x16a9a687254310,0x16b95a78163420]⟩)) (.leaf ⟨[35,69,145,266,524,1046,2016],0xb0a1928c736957456cba3125788256a6178a50687949cbabc,[0x11da9768531420,0x11da7965831240,0x11e4a987651320]⟩))) (.node (.node (.node (.leaf ⟨[7,89,170,1844],0xb1ac9985723626345935ca4c6348c82ba94165b897056a897abc,[0x43a9842765031,0x44a9482675301,0x44a9428765310,0x45a9532876410,0x44a4982675301,0x44a4928765310,0x45a5932876410,0x444a982675301,0x444a928765310,0x455a932876410]⟩) (.leaf ⟨[11,22,44,49,133,321,578,1944],0xb9a0958173625253b4c7c4883942759c614798a0576ab89abc,[0x153a9857364210,0x15ba9864257130,0x155a9687254301,0x1578a976254310,0x15c9a873654120,0x15da9874265310]⟩)) (.leaf ⟨[7,26,41,148,321,1762],0xb0ac9581427ca6759647235c432675c324567b991a8057698baabc,[0xe0a9874651032,0x106a9478652031,0xeba9487365021,0x108a9687214530,0xf8a9438750621,0xe4a5978642031,0xe3a5987614320,0xfca7396854120,0xf9a8597641320,0x109a9578614320,0xe45a978642031,0xe35a987614320,0xfc7a396854120,0xf98a597641320,0x1099a578614320]⟩)) (.node (.node (.leaf ⟨[7,26,52,73,1953],0xb9a39a8c7163549657748235c237856c524768b941567a89809baabc,[0xa8a9874265301,0xa9a9857641032,0xaaa9865743201,0xaca9863745021,0xb2a9875603421,0xa9a9587641032,0xaaa9685743201,0xaca9683745021,0xb2a9785603421,0xa9a5987641032,0xaaa6985743201,0xaca6983745021,0xb2a7985603421,0xa95a987641032,0xaa6a985743201,0xac6a983745021,0xb27a985603421]⟩) (.leaf ⟨[28,37,42,67,137,262,529,1042,2016],0xb1a3928a796c574358983256b42786a517860874ba99cabc,[]⟩)) (.leaf ⟨[7,41,50,81,138,196,1820],0xb0ac998172354635a3564c8764c83ca295146b870586a7b99abc,[0x12da9872645301,0x12ca9873145620,0x12da9827654310,0x12ca9837154602,0x12da8972645301,0x12ca8973145620,0x12da8927654310,0x12ca8937154602,0x12d8a972645301,0x12c8a973145620,0x12d8a927654310,0x12c8a937154602]⟩)))) (.node (.node (.node (.node (.leaf ⟨[13,51,1986],0xb9a09a8172665134a9c45638743256b87a324756b89819a506879acbc,[0x2aa9873615042,0x2aa9873610542,0x2aa9873165042,0x2aa9873160542,0x2aa9837615042,0x2aa9837610542,0x2aa9837165042,0x2aa9837160542,0x2aa9387615042,0x2aa9387610542,0x2aa9387165042,0x2aa9387160542,0x2aa3987615042,0x2aa3987610542,0x2aa3987165042,0x2aa3987160542,0x2a3a987615042,0x2a3a987610542,0x2a3a987165042,0x2a3a987160542]⟩) (.leaf ⟨[21,26,38,67,161,204,265,1904],0xb1aa93827439c66584a9354c5296b41856c70687a8b9abc,[0x14ea9738654210,0x150a9837654210,0x1509a837654210]⟩)) (.leaf ⟨[13,19,42,97,148,1862],0xb0aa9483791bc65658234143568c234856b982b91c7056a87a9abc,[0xdba9874621530,0xe6a9873561240,0xe0a9687521430,0xe2a9786215430,0xeaa9867534210,0xeba9867450231,0xeca9867154320,0xe0a6987521430,0xe2a7986215430,0xeaa8967534210,0xeba8967450231,0xeca8967154320,0xe06a987521430,0xe27a986215430,0xea8a967534210,0xeb8a967450231,0xec8a967154320]⟩)) (.node (.node (.leaf ⟨[19,37,74,396,1776],0xb7a09182397265c5aa4b5394673256794137659a8045769a8cbbc,[0x8ba9387164502,0x8ba9381765420,0x8da4986753102,0x8da4987651320,0x8ea7398654210,0x8ea7396852401,0x8d4a986753102,0x8d4a987651320,0x8e7a398654210,0x8e7a396852401]⟩) (.leaf ⟨[21,26,38,41,76,193,259,642,1904],0xb1a2998374576c56a485376ca4257b98169608a3c7b89abc,[0x173a9748653120,0x173a9748561320,0x1759a847653021,0x1759a847560321]⟩)) (.leaf ⟨[19,37,73,134,266,1008,1548],0xb7a09182274469c58a4b9367882679615789506879c3baabc,[0x11c5a879463201,0x11c5a784962301,0x11c5a948763210,0x11c5a497862310]⟩))) (.node (.node (.node (.leaf ⟨[7,25,98,1932],0xb7a8998a7c6140b453021340b1256637c0298721c74389102374895aab,[0x61a9876425031,0x61a9874625031,0x5aa9847625301,0x67a9847265310,0x6ea9867314520,0x67a9842765310,0x6ea9863714520,0x5aa9487625301,0x67a9487265310,0x6ea9687314520,0x67a9482765310,0x6ea9683714520,0x5aa4987625301,0x67a4987265310,0x6ea6987314520,0x67a4982765310,0x6ea6983714520,0x5a4a987625301,0x674a987265310,0x6e6a987314520,0x674a982765310,0x6e6a983714520]⟩) (.leaf ⟨[14,41,50,84,131,261,577,1944],0xb8a1958a73629525384c7c493a7245894157b860786ca9babc,[0x156a9857364021,0x169a9854276310,0x15ea9483765201,0x16da9584276130,0x15ea5897264031,0x1638a796354021,0x16e8a973654201,0x170a9874165320]⟩)) (.leaf ⟨[19,37,138,268,577,1520],0xb8a190087375267569426324017421307851382406c04128ca599b,[0xefa9873654102,0x10ba3879654102,0xf0a3897625041,0x109a4976821530,0xf0a3987265401,0x109a4796281350,0xfda3728694051,0xfda3278964501,0xf54a879653102,0xf44a987651320,0x10072a96854310,0x100729a6584130,0x10da4987651320]⟩)) (.node (.node (.leaf ⟨[11,21,38,88,2017],0xb8a1908372675941652363541024205713851372480c0b76a9,[0xb9a9857631042,0xb9a9857613402,0xb9a9587631042,0xb9a9587613402,0xb9a5987631042,0xb9a5987613402,0xb95a987631042,0xb95a987613402]⟩) (.leaf ⟨[35,44,73,82,138,145,261,518,1044,2016],0xb1a2938a7c6859456a4368c772685187607b4ca989babc,[0x17c9a865721430,0x17c98a56721403]⟩)) (.leaf ⟨[25,42,52,67,133,262,1992],0xb3a1928c796852364c748236ba34276896147895068795cbaabc,[0x12aa9847615302,0x12aa9487165320,0x13ca6897514302,0x13ca6987154320,0x13c6a897514302,0x13c6a987154320]⟩))))

private def subTree_7 : BTree Row :=
  .node (.node (.node (.node (.node (.leaf ⟨[15,1008],0xcbaa899b810701632523476354ba9867245ab895417698ba4506789abcc,[0x182a987615430,0x182a987615403,0x182a987615043,0x182a987610543,0x182a987165430,0x182a987165403,0x182a987165043,0x182a987160543,0x182a981765430,0x182a981765403,0x182a981765043,0x182a981760543,0x182a918765430,0x182a918765403,0x182a918765043,0x182a918760543,0x182a198765430,0x182a198765403,0x182a198765043,0x182a198760543,0x1821a98765430,0x1821a98765403,0x1821a98765043,0x1821a98760543]⟩) (.leaf ⟨[37,50,70,73,138,145,1820],0xb0aa9c837429162435256348964c83a92b418657058697acbabc,[0x148a9812067543,0x131a9876543210,0x134a9871056432,0x134a9817046523,0x134a9810764532,0x131a8976543210,0x134a8971056432,0x134a8917046523,0x134a8910764532,0x1318a976543210,0x1348a971056432,0x1348a917046523,0x1348a910764532]⟩)) (.leaf ⟨[13,19,74,116,161,1926],0xb0ac918873624cb753845473ac234579b8a291c6057986a9abc,[0xcaa9847621530,0xcca9785621430,0xd1a9876251430,0xc0a9781654320,0xcca7985621430,0xd1a8976251430,0xc0a7981654320,0xcc7a985621430,0xd18a976251430,0xc07a981654320]⟩)) (.node (.node (.leaf ⟨[14,21,67,169,1842],0xb5aa908273ca162345c58846c43865ba3245689a91b7068c79abc,[0x80a9874631520,0x81a9874365021,0x82a9853764021,0x83a9863725410,0x84a9683754021,0x85a9683751420,0x7ca9648753021,0x86a9752864310,0x84a6983754021,0x85a6983751420,0x7ca6948753021,0x86a7952864310,0x846a983754021,0x856a983751420,0x7c6a948753021,0x867a952864310]⟩) (.leaf ⟨[7,41,50,74,81,140,276,2016],0xb0a199827a6357493683756c42867961587b5067a9cba89abc,[0x159a7986510432,0x1597a986510432]⟩)) (.leaf ⟨[21,26,38,41,67,204,1904],0xb0a395817346a6c5894a238ac6298b41659c7056ab7589abc,[0x112a9876543210,0x112a9876453201,0x112a8976543210,0x112a8976453201,0x1128a976543210,0x1128a976453201]⟩))) (.node (.node (.node (.leaf ⟨[11,21,102,952],0x9ba219cb83471264397c5834ca53b58274c967185b946057a896abc,[0x46a9863754210,0x46a9683754210,0x46a6983754210,0x476a987541032,0x476a987514302,0x486a987154320,0x497a983654210,0x4a7a983650421,0x4a7a983605241,0x4b7a958643210,0x4c7a948653201,0x4c7a948635021,0x4d8a963754210,0x4b7a598643210,0x4c7a498653201,0x4c7a498635021,0x4d8a693754210,0x4b75a98643210,0x4c74a98653201,0x4c74a98635021,0x4d86a93754210]⟩) (.leaf ⟨[21,26,38,41,131,324,584,1968],0xb1a8998372635c57a487325a4275985147c9605b7a6cb89abc,[0x153a9847651032,0x158798a6541032,0x15d8a974652130,0x15d8a974562103]⟩)) (.leaf ⟨[13,22,42,49,67,1988],0xb0ac9288796354bc6774136ac632479b8a2841769c5067ab589abc,[0x101a9875631420,0x104a9876532410,0x104a9786532410,0x104a7986532410,0x1047a986532410]⟩)) (.node (.node (.leaf ⟨[11,21,97,134,1848],0xbca5998a70cb861ba2354743c235462b13508012347c8103458699ab,[0x95a9873652140,0x95a9873625410,0xaca9853671420,0xaca9853617240,0x9ca9782564310,0x9ca9782546130,0xafa9638754210,0xb3a9843765210,0x9ca7982564310,0x9ca7982546130,0xafa6938754210,0xb3a8943765210,0x9c7a982564310,0x9c7a982546130,0xaf6a938754210,0xb38a943765210]⟩) (.leaf ⟨[35,56,69,74,134,145,265,276,2016],0xb3a19a887c695241394325c7256a85167b860784c9a9abbc,[0x177a9675832140,0x177a9867524310,0x1779a675832140,0x1779a867524310]⟩)) (.leaf ⟨[21,26,41,70,131,352,1932],0xb0a19a887263457513454273a89c3992b417c5860587b6c9aabc,[0x124a9847315620,0x124a9843716502,0x133a8976253401,0x130a8976304521,0x133a8972654310,0x130a8973605412,0x1338a976253401,0x1308a976304521,0x1338a972654310,0x1308a973605412]⟩)))) (.node (.node (.node (.node (.leaf ⟨[13,114,1923],0xb8a190837261034750426942315634251780423560817519aa0536bcc,[0x2ca9827615043,0x2ca9827610543,0x2ca9827165043,0x2ca9827160543,0x2ca9821765043,0x2ca9821760543,0x2ca9287615043,0x2ca9287610543,0x2ca9287165043,0x2ca9287160543,0x2ca9281765043,0x2ca9281760543,0x2ca2987615043,0x2ca2987610543,0x2ca2987165043,0x2ca2987160543,0x2ca2981765043,0x2ca2981760543,0x2c2a987615043,0x2c2a987610543,0x2c2a987165043,0x2c2a987160543,0x2c2a981765043,0x2c2a981760543]⟩) (.leaf ⟨[21,26,38,97,131,265,588,1968],0xb1aa938c7263544594a7395c5279b81457c608768a9babc,[0x14fa9783654210,0x1519a873654210]⟩)) (.leaf ⟨[14,21,41,131,321,1650],0xb0a593892173a4965c56b74ac237456b9425678a9a1b80678c9abc,[0xdca9847631520,0xdca9847365120,0xe1a9843765120,0xe1a9843671520,0xe1a9587621430,0xe1a9587264130,0xe8a9538764120,0xe8a9538671420,0xeaa9638725410,0xeaa9638274510,0xe3a8937654120,0xe3a8937561420,0xeda8497653120,0xeda8497561320,0xeea9528764310,0xe38a937654120,0xe38a937561420,0xed8a497653120,0xed8a497561320,0xee9a528764310]⟩)) (.node (.node (.leaf ⟨[19,37,73,142,1904],0xb1ac928a73bc46535494683654cb62845ca51486ba70569879abc,[0x91a9847653210,0x91a8947653210,0x918a947653210]⟩) (.leaf ⟨[19,28,37,42,137,262,577,1090,1968],0xb8a19083726717549406347154203585124a053c3b6201a8,[0x175a9874563120,0x1759a784561302]⟩)) (.leaf ⟨[35,69,134,265,530,1052,2016],0xb2aa90897c63514235a83567b728696157895067894cbaabc,[0x11ba8974652301,0x11ba9847625310]⟩))) (.node (.node (.node (.leaf ⟨[19,37,200,1806],0xb8a0928371241634075213899403568a63024257151024c04519a8cbb7,[0x5ba9876210543,0x63a9872615043,0x63a9872165403,0x69a9872106543,0x63a9827615043,0x63a9827165403,0x69a9827106543,0x5ca9587216430,0x6ba9281765430,0x6fa9482706531,0x6fa9482076351,0x6ba9218765430,0x6fa9428706531,0x6fa9428076351,0x5ca5987216430,0x6ba2981765430,0x6fa4982706531,0x6fa4982076351,0x6ba2918765430,0x6fa4928706531,0x6fa4928076351,0x5c5a987216430,0x6b2a981765430,0x6f4a982706531,0x6f4a982076351,0x6b2a918765430,0x6f4a928706531,0x6f4a928076351]⟩) (.leaf ⟨[22,25,35,104,133,268,578,1968],0xb1aa928c7362948594a7384542387b5147896057c86ba9cabc,[0x155a9847651302,0x168a9782651430,0x162798a6541302,0x16f89a74562310,0x1709a874653012]⟩)) (.leaf ⟨[35,69,138,276,536,2016],0xb0a8918c796a564257b2365c732756985137689a40567a894acbbc,[0xfca7698231054,0xfca7962813504,0xfca9726815340,0xfca9278651430,0xfca2987654103,0x1005a987643102,0x10059a78641320,0x10057698a21043,0x100597a6814230,0x1005796a812403]⟩)) (.node (.node (.leaf ⟨[14,19,37,73,2032],0xb1a2998a7566574836524ba328765b9417856a9c05678c9abc,[]⟩) (.leaf ⟨[35,52,69,74,137,146,268,273,518,2016],0xb1a29a8c736859456c4367a872965179608b487ca9babc,[0x17da9867532410,0x17ea9876543210]⟩)) (.leaf ⟨[7,25,42,52,193,322,1932],0xb1ac9288736917532cb45423ac793ca284175986057986ba9abc,[0x123a9847615302,0x123a9487165320,0x126a7896524301,0x126a7986254310,0x143a9873625410,0x143a9783265401,0x1267a896524301,0x1267a986254310,0x1439a873625410,0x1439a783265401]⟩))))

private def subTree_8 : BTree Row :=
  .node (.node (.node (.node (.node (.leaf ⟨[7,249],0x6ab921ba98c4037735060c37535764416c3108a2546c7892b16c40557c4023,[0x19a9487652301,0x19a9487652031,0x19a9487625301,0x19a9487625031,0x19a9487265301,0x19a9487265031,0x19a9482765301,0x19a9482765031,0x19a9428765301,0x19a9428765031,0x19a4987652301,0x19a4987652031,0x19a4987625301,0x19a4987625031,0x19a4987265301,0x19a4987265031,0x19a4982765301,0x19a4982765031,0x19a4928765301,0x19a4928765031,0x1aa4398765210,0x1ba4398765201,0x1ba4398765021,0x1ca5498761320,0x1ca5498716320,0x1ca5498176320,0x1ca5491876320,0x1ca5419876320,0x194a987652301,0x194a987652031,0x194a987625301,0x194a987625031,0x194a987265301,0x194a987265031,0x194a982765301,0x194a982765031,0x194a928765301,0x194a928765031,0x1a4a398765210,0x1b4a398765201,0x1b4a398765021,0x1c5a498761320,0x1c5a498716320,0x1c5a498176320,0x1c5a491876320,0x1c5a419876320,0x1a43a98765210,0x1b43a98765201,0x1b43a98765021,0x1c54a98761320,0x1c54a98716320,0x1c54a98176320,0x1c54a91876320,0x1c54a19876320,0x1d543a9876210]⟩) (.leaf ⟨[21,26,41,70,193,290,1932],0xb0a19a8c74635935824724735a8983c92b514786058796cbaabc,[0x149a9782105643,0x12ca9857104632,0x12ca9581706423,0x132a7986543210,0x137a7896204531,0x137a7982605413,0x144a7891064532,0x1327a986543210,0x1377a896204531,0x1377a982605413,0x1447a891064532]⟩)) (.leaf ⟨[13,35,81,138,278,1764],0xb8a190834376261752940213631054874251230a04572ba986c,[0xcba9876431520,0xcca9578361420,0xd1a9683751420,0xc0a9528764310,0xd2a8976531420,0xc4a8597643210,0xd3a9578641320,0xd28a976531420,0xc48a597643210,0xd39a578641320]⟩)) (.node (.node (.leaf ⟨[21,41,67,142,1842],0xb0aa9384762a16234595c884b963845ca52486bac170569879abc,[0x81a9874621530,0x81a9874265130,0x87a9863715420,0x87a9863174520,0x88a9783654120,0x88a9783561420,0x7da9748653210,0x89a9852764310,0x88a7983654120,0x88a7983561420,0x7da7948653210,0x89a8952764310,0x887a983654120,0x887a983561420,0x7d7a948653210,0x898a952764310]⟩) (.leaf ⟨[7,41,52,74,81,140,146,2016],0xb9a09a81726356452373254c82765b41876950687acb99aabc,[0x164a9876510432,0x164a8976510432,0x1648a976510432]⟩)) (.leaf ⟨[21,26,38,41,67,204,1968],0xb1ac958a7364b785c94a238ac7298b41759c6057ab6589abc,[]⟩))) (.node (.node (.node (.leaf ⟨[14,19,101,1929],0xb2a09a8975634bc3587241452387c839ba42785b961457a89c06abc,[0x4ea9876530421,0x4ea9875630421,0x4fa9857634021,0x48a9857364201,0x50a9867425310,0x48a9853764201,0x50a9864725310,0x4fa9587634021,0x48a9587364201,0x50a9687425310,0x48a9583764201,0x50a9684725310,0x4fa5987634021,0x48a5987364201,0x50a6987425310,0x48a5983764201,0x50a6984725310,0x4f5a987634021,0x485a987364201,0x506a987425310,0x485a983764201,0x506a984725310]⟩) (.leaf ⟨[19,28,38,69,137,266,545,1520],0xb1a392c84275a6c8594a73568c42786c51678b60873b9a9abc,[0x15aa7985643210,0x15ea7985641230,0x15fa7958642310,0x160a7958643120,0x15ea7698543021,0x161a6798543201,0x16296a87543021,0x163a6978541320]⟩)) (.leaf ⟨[11,21,50,76,97,1926],0xb3a49a8c7062543157324748235c234758b982c91b60587a69aabc,[0xe5a9875621430,0x105a9875261430,0x105a9872516340,0xe5a9785621430,0x105a9785261430,0x105a9782516340,0xe5a7985621430,0x105a7985261430,0x105a7982516340,0xe57a985621430,0x1057a985261430,0x1057a982516340]⟩)) (.node (.node (.leaf ⟨[11,38,69,145,1848],0xb8a092837124163458750294063594201365751230976c04513cbab8,[0xa9a9873625401,0xa4a9847652130,0xb1a9842765310,0xaaa9853761420,0xb2a9853176240,0xb0a9683574210,0x9ca9528674301,0xb4a9738654120,0xb5a9842765130,0xb0a6983574210,0x9ca5928674301,0xb4a7938654120,0xb5a8942765130,0xb06a983574210,0x9c5a928674301,0xb47a938654120,0xb58a942765130]⟩) (.leaf ⟨[35,56,70,73,133,146,273,524,2016],0xb1a29a8c786953496c435287265a8517869608b4c7a9abbc,[0x173a9687532410,0x1788a976542310,0x1799a857624130]⟩)) (.leaf ⟨[13,22,42,67,145,289,1988],0xb1a394897c6853467746238c234768b9a2951867c60785ba9abc,[0x122a9874632510,0x12aa9874326510,0x12aa9578621430,0x12ba9876531420,0x13ca9876325410,0x12b9a876531420,0x13c9a876325410]⟩)))) (.node (.node (.node (.node (.leaf ⟨[7,57,1986],0xb9ac9a807366543ca924863c7435768c12345687a97189a506879abbc,[0x2ea9874652031,0x2ea9874625031,0x2ea9874265031,0x2ea9847652031,0x2ea9847625031,0x2ea9847265031,0x2ea9487652031,0x2ea9487625031,0x2ea9487265031,0x2ea4987652031,0x2ea4987625031,0x2ea4987265031,0x2e4a987652031,0x2e4a987625031,0x2e4a987265031]⟩) (.leaf ⟨[37,50,70,73,145,266,540,2016],0xb1a29a8c786953496c7359a6279b4167850867948cababc,[0x150a7986543210,0x1517a986543210]⟩)) (.leaf ⟨[13,19,42,134,321,1652],0xb4ac90893173a496565cb746c237456b9a2b81567c5067898a9abc,[0xdda9857632410,0xdca9857364210,0xe2a9854670321,0xe0a9587631420,0xe9a9548670321,0xeba9658724310,0xeca9658374201,0xe3a6947853210,0xe4a7948560321,0xeda7498653201,0xefa8497651320,0xf0a9548763210,0xe36a947853210,0xe47a948560321,0xed7a498653201,0xef8a497651320,0xf09a548763210]⟩)) (.node (.node (.leaf ⟨[14,21,41,67,946],0xbac399183971265344c58874c783245b9642758a9ab156087c69abc,[0x92a9874631520,0x92a9874365120,0x93a9873654120,0x93a9873561420,0x93a9783654120,0x93a9783561420,0x93a7983654120,0x93a7983561420,0x947a986521430,0x947a986254130,0x957a984653120,0x957a984561320,0x967a984625310,0x967a984263510,0x978a967543210,0x988a967543021,0x988a967450321,0x998a972654310,0x978a697543210,0x988a697543021,0x988a697450321,0x998a792654310,0x9786a97543210,0x9886a97543021,0x9886a97450321,0x9987a92654310]⟩) (.leaf ⟨[21,26,38,41,131,321,578,1036,1968],0xb0a8918973645c57a482375ca4257b97159607a68cb89abc,[0x1748a974653210,0x1748a974562310]⟩)) (.leaf ⟨[19,28,37,42,70,73,1008],0x7ba109018927cb68c5a84243ac849267c6517ba56089b3789abc,[0x11f8a976543210,0x11f8a975643201,0x11f8a975463021,0x11f8a974560321,0x11f8a796543210,0x11f8a795643201,0x11f8a795463021,0x11f8a794560321,0x11f87a96543210,0x11f87a95643201,0x11f87a95463021,0x11f87a94560321]⟩))) (.node (.node (.node (.leaf ⟨[11,21,38,1985],0xb3a29c887a675163a2946521305301629c742b713c80123a67810849ab,[0x70a9876542310,0x5fa9874652031,0x5fa9874625301,0x61a9875621430,0x66a9875462310,0x66a9875426130,0x5fa9847652031,0x5fa9847625301,0x61a9857621430,0x66a9857462310,0x66a9857426130,0x5fa9487652031,0x5fa9487625301,0x61a9587621430,0x66a9587462310,0x66a9587426130,0x5fa4987652031,0x5fa4987625301,0x61a5987621430,0x66a5987462310,0x66a5987426130,0x5f4a987652031,0x5f4a987625301,0x615a987621430,0x665a987462310,0x665a987426130]⟩) (.leaf ⟨[13,22,67,145,266,545,1058,1988],0xb4a39a8c7860534914386c723746b8a92a517860875cb99abc,[0x166a9876432510,0x157a9874632510,0x161978a4362510,0x16179a84326501,0x16ea8957362410,0x16e8a597326401,0x163a5987632410,0x1635a897623401]⟩)) (.leaf ⟨[21,26,38,41,67,1996],0xb1a8928a7367534b6c642379a8c39241769c5067ab589abc,[0x10ea9876215430,0x10fa9876325410,0x10fa9786325410,0x10fa7986325410,0x10f7a986325410]⟩)) (.node (.node (.leaf ⟨[19,37,74,140,2032],0xb8a09189776c5a4236597852476893178569a4056789a3cbbc,[0xbaa9486753102,0xbaa9487651320,0xbaa4986753102,0xbaa4987651320,0xba4a986753102,0xba4a987651320]⟩) (.leaf ⟨[35,52,69,74,137,146,262,529,1036,2016],0xb0a19a8c726953495c8356a772685187607b4c89a9babc,[0x17ea9867523401]⟩)) (.leaf ⟨[25,37,70,104,131,274,1932],0xb1aa9c84736245b75324c24735898392a5147896058796baacbc,[0x12ca9847215630,0x134a9843716502,0x12da9381675420,0x136a7985164302,0x13ea8976214530,0x133a7981564320,0x144a9782615403,0x1367a985164302,0x13e8a976214530,0x1337a981564320,0x1449a782615403]⟩))))

private def subTree_9 : BTree Row :=
  .node (.node (.node (.node (.node (.leaf ⟨[7,504],0x8c0ba99148ab2725b602a569347683176254ab8943716598ba34507689abcc,[0x1ba2987651430,0x1ba2987651403,0x1ba2987651043,0x1ba2987615430,0x1ba2987615403,0x1ba2987615043,0x1ba2987165430,0x1ba2987165403,0x1ba2987165043,0x1ba2981765430,0x1ba2981765403,0x1ba2981765043,0x1ba2918765430,0x1ba2918765403,0x1ba2918765043,0x1ba2198765430,0x1ba2198765403,0x1ba2198765043,0x1b2a987651430,0x1b2a987651403,0x1b2a987651043,0x1b2a987615430,0x1b2a987615403,0x1b2a987615043,0x1b2a987165430,0x1b2a987165403,0x1b2a987165043,0x1b2a981765430,0x1b2a981765403,0x1b2a981765043,0x1b2a918765430,0x1b2a918765403,0x1b2a918765043,0x1b2a198765430,0x1b2a198765403,0x1b2a198765043,0x1e43a98765210,0x1e43a98765201,0x1e43a98765021,0x1d21a98760543,0x1d21a98706543,0x1d21a98076543,0x1d21a90876543,0x1d21a09876543,0x1d210a9876543]⟩) (.leaf ⟨[13,22,81,138,289,546,1988],0xb8a09a837c64536914283c723746b8992a614785067895cbaabc,[0x14aa9867210543,0x13ea9874160532,0x13ea8947106523,0x130a9587610432,0x130a5978601423,0x1386a987543210,0x13b6a978510432,0x1466987a250431,0x146689a7205413]⟩)) (.leaf ⟨[7,58,73,145,292,1986],0xb9a09c82786152c49743a6c63487c32746b89a15067b85a9abc,[0xcca9873625041,0xcca9837652041,0xd3a7986542130,0xd3a7968524130,0xc4a6987154320,0xd37a986542130,0xd37a968524130,0xc46a987154320]⟩)) (.node (.node (.leaf ⟨[19,37,78,137,1904],0xb2a199847123c65a5834a83654cb62845c951486b97056a879abc,[0x82a9837625140,0x82a9837265410,0x8aa9728653410,0x8aa9728563140,0x8aa7928653410,0x8aa7928563140,0x8a7a928653410,0x8a7a928563140]⟩) (.leaf ⟨[7,42,49,73,84,146,268,2016],0xb0a1998a726657423583456c32768941876a50687bca9b9abc,[0x165a7895610432,0x1657a895610432]⟩)) (.leaf ⟨[21,26,38,41,67,396,1776],0xb0ac9384b1796585ca47238ac7298b41769c5067ab3689abc,[0x113a8697543210,0x113a8697453201,0x1138a697543210,0x1138a697453201]⟩))) (.node (.node (.node (.leaf ⟨[19,37,78,1929],0xb8a190837263415752340894025176631a42153685140289c09bca3,[0x4ea9876321540,0x51a9875216430,0x47a9847625031,0x47a9847265301,0x52a9857216430,0x4aa9854716320,0x4aa9854176230,0x47a9487625031,0x47a9487265301,0x52a9587216430,0x4aa9584716320,0x4aa9584176230,0x47a4987625031,0x47a4987265301,0x52a5987216430,0x4aa5984716320,0x4aa5984176230,0x474a987625031,0x474a987265301,0x525a987216430,0x4a5a984716320,0x4a5a984176230]⟩) (.leaf ⟨[19,28,37,73,262,522,1008,1153],0xb3a09218cc7265954a4973865c42678c51768b6087b3a99abc,[0x161698a7543210,0x16268a97541230,0x161689a5742310,0x1626a895742130,0x163685a7940231,0x163658a9742031]⟩)) (.leaf ⟨[13,26,35,81,134,1892],0xb9ac9a8173ac365654742536c237658a982a41876c50687bb99abc,[0x102a9867352410,0x105a9867325401,0x105a9864750321,0xe8a9748653210,0x106a9758640321,0x10aa9857614302,0xe8a7948653210,0x106a7958640321,0x10aa8957614302,0xe87a948653210,0x1067a958640321,0x10a8a957614302]⟩)) (.node (.node (.leaf ⟨[7,25,42,196,1904],0xb8a0928370211675494663140524231560751234807a0453971ca9bc,[0xaaa9827615403,0xaaa9827165430,0xb0a9487651032,0xb5a9648753210,0xb5a9648573201,0xb3a9738650421,0xb0a4987651032,0xb5a6948753210,0xb5a6948573201,0xb3a7938650421,0xb04a987651032,0xb56a948753210,0xb56a948573201,0xb37a938650421]⟩) (.leaf ⟨[35,52,69,74,134,152,265,529,2016],0xb0a1928a7c695345697325a4267c851867a607b489c9babc,[0x177a9687523401,0x177a6985732041,0x1798a965742031,0x17989a67524301]⟩)) (.leaf ⟨[11,28,49,69,134,290,1992],0xb3a1998c746852367247638ca3972846c61478950687b5ba9abc,[0x122a9875624301,0x12ba6879524301,0x13ca8976354021,0x12b6a879524301,0x13c8a976354021]⟩)))) (.node (.node (.node (.node (.leaf ⟨[11,21,486],0x31ba95908cb279c4663751684235c2453687ba87c2978b1945a07689abc,[0x2fa9876521430,0x2fa9875621430,0x2fa9857621430,0x2fa9587621430,0x30a5987642031,0x30a5987624301,0x31a5987621430,0x32a6987354210,0x33a6987451320,0x33a6987415230,0x32a6983754210,0x33a6984751320,0x33a6984715230,0x32a6938754210,0x33a6948751320,0x33a6948715230,0x32a6398754210,0x33a6498751320,0x33a6498715230,0x305a987642031,0x305a987624301,0x315a987621430,0x326a987354210,0x336a987451320,0x336a987415230,0x326a983754210,0x336a984751320,0x336a984715230,0x326a938754210,0x336a948751320,0x336a948715230,0x326a398754210,0x336a498751320,0x336a498715230,0x3465a98743210,0x3554a98763201,0x3554a98736021,0x3665a98741320,0x3665a98714230,0x3776a98354210,0x3776a93854210,0x3776a39854210,0x37763a9854210]⟩) (.leaf ⟨[21,26,35,108,137,321,518,1968],0xb0a1928a736845c594a734ac527ab41579c609768b89abc,[0x150a9854762310,0x152a8974653210]⟩)) (.leaf ⟨[7,26,41,81,388,1762],0xb0a59183cc7a64259647253c432765c324657a991a805b768b9abc,[0xdda9876425031,0xdda9874652031,0xe7a9687214530,0xe7a9682741530,0xe4a6987542130,0xe4a6985724130,0xeea8597643210,0xf0a8597630421,0xf0a8596703421,0xe46a987542130,0xe46a985724130,0xee8a597643210,0xf08a597630421,0xf08a596703421]⟩)) (.node (.node (.leaf ⟨[11,21,70,161,888],0xba129cb8237494c65695854ca63b382546c9741658b95708697aabc,[0x93a9847652130,0x93a9847625310,0x9aa9837654210,0x9aa9837645120,0x9aa8937654210,0x9aa8937645120,0x987a985642130,0x987a985624310,0x9b8a976254310,0x9b8a976245130,0x977a981654320,0x9c8a937654210,0x9c8a937645120,0x9d8a937561420,0x9d8a937516240,0x9e8a941765320,0x9f9a687543210,0xa09a785643210,0xa09a785634120,0xa19a837654210,0x9f96a87543210,0xa097a85643210,0xa097a85634120,0xa198a37654210]⟩) (.leaf ⟨[28,37,42,70,73,131,273,530,2016],0xb0a192897a6c534687973569b42786a518760974bac89abc,[]⟩)) (.leaf ⟨[21,26,38,41,67,140,1008],0x3ba219cb81279468c5a84753a6c69257b47169c5607ab3889abc,[0x1208a976543021,0x1208a976450321,0x1208a967542130,0x1208a967452103,0x1219a786542130,0x1219a786452103,0x1219a768543021,0x1219a768450321,0x12197a86542130,0x12197a86452103,0x12197a68543021,0x12197a68450321]⟩))) (.node (.node (.node (.leaf ⟨[11,21,38,1992],0xb9a69a8c78675b30145460123c4367127b43c8012734a82034967859ab,[0x70a9876430521,0x65a9875624301,0x65a9875264310,0x71a9876435021,0x65a9857624301,0x65a9857264310,0x71a9867435021,0x65a9587624301,0x65a9587264310,0x71a9687435021,0x65a5987624301,0x65a5987264310,0x71a6987435021,0x655a987624301,0x655a987264310,0x716a987435021]⟩) (.leaf ⟨[11,28,69,145,289,518,1058,1992],0xb1a29a8c7864563774236c893a32794c5176ba6087598b9abc,[0x157a8975634210,0x16ba9875436120,0x16ca9857364120,0x161a7589624301,0x170a6987435210]⟩)) (.leaf ⟨[13,22,35,81,138,2020],0xb8a190837267594605136374150242510324a01234b876a9,[0x10fa9876512430,0x110a9876531420,0x110a8976531420,0x1108a976531420]⟩)) (.node (.node (.leaf ⟨[35,69,137,273,542,2016],0xb0a19c8273685a4c6577365cb9276ca5197ba6087489abc,[]⟩) (.leaf ⟨[35,44,73,84,138,145,261,518,1042,2016],0xb0a19a8c726359456a8356c77268517b607848a9b9cabc,[0x17ca9675831240,0x17ea8975640231]⟩)) (.leaf ⟨[13,22,67,161,290,536,1988],0xb0a39a8c7864536914863c723746b892a6147895068795acbabc,[0x137a9874261530,0x137a9784216503,0x12fa9837651402,0x12fa9387615420,0x13a698a7541302,0x13a69a87514320,0x1468a967251430,0x1468a697215403]⟩))))

private def subTree_10 : BTree Row :=
  .node (.node (.node (.node (.node (.leaf ⟨[31,2017],0xb9a79081756c56423a98723659a78327856a94156789aa0bc,[]⟩) (.leaf ⟨[19,28,41,69,134,290,1992],0xb0a19a89746253467347658a98372856c61578950687bcba9abc,[0x147a9875416320,0x149a9867305421,0x13ca7986254031,0x14aa7896315420,0x13c7a986254031,0x14a7a896315420]⟩)) (.leaf ⟨[13,35,81,134,282,2016],0xb0a19a837966574236823768ba4285679bc1578506879c9aabc,[0xcda9876435120,0xd4a8976534120,0xd48a976534120]⟩)) (.node (.node (.leaf ⟨[7,50,92,137,1889],0xb3a199857234c6985664823c23685c4256b8971456a89a097babc,[0x83a9847265031,0x87a9832756401,0x7ca9587641302,0x8ba9628745301,0x86a9638754021,0x8ca9738605421,0x7ca5987641302,0x8ba6928745301,0x86a6938754021,0x8ca7938605421,0x7c5a987641302,0x8b6a928745301,0x866a938754021,0x8c7a938605421]⟩) (.leaf ⟨[7,41,50,81,138,268,532,2016],0xb0a199827a6657435883567c32768941876b50687acba99abc,[0x1666a978510432]⟩)) (.leaf ⟨[13,22,35,81,138,228,1848],0xb1a399827643563a4c584ca3b6295a41865c70586b7899abc,[0x116a9873645201,0x116a9837654210,0x116a8973645201,0x116a8937654210,0x1168a973645201,0x1168a937654210]⟩))) (.node (.node (.node (.leaf ⟨[11,37,86,1944],0xb9ac9a8372635c9158236474c837a62785c9514768940567a89babc,[0x51a9874260531,0x53a9857264301,0x49a9852764310,0x54a9864175230,0x53a9587264301,0x49a9582764310,0x54a9684175230,0x53a5987264301,0x49a5982764310,0x54a6984175230,0x535a987264301,0x495a982764310,0x546a984175230]⟩) (.leaf ⟨[19,28,38,74,97,133,265,1968],0xb0aa928c71623453594a73548c82475c41857b60786a9b9abc,[0x164a9783654120,0x165a9873654120,0x1659a873654120]⟩)) (.leaf ⟨[7,25,42,97,148,1986],0xb0a1998c7a6751234348567c237856c425678b98195067a8ba9abc,[0x102a9874652031,0x106a9687542130,0xe9a9786254130,0x10aa9786214530,0x106a6987542130,0xe9a7986254130,0x10aa7986214530,0x1066a987542130,0xe97a986254130,0x10a7a986214530]⟩)) (.node (.node (.leaf ⟨[35,69,137,273,1566],0xb5a49a8bc379521672342536489c4657635cb726ca917ba806789abc,[0x97a9873261540,0x97a9783216540,0x97a9837265140,0x97a9738215640,0x97a9832765410,0x97a9732815460,0xafa9832176540,0x97a9387256140,0x97a9378251640,0x97a9382756410,0x97a9372851460,0xafa9382167540,0x97a9328754610,0x97a9327854160,0xafa9328165740,0xafa9321865470,0x9fa7982165430,0x9fa7928164530,0x9fa7921864350,0x9fa7298146530,0x9fa7291846350,0x9fa7219843650,0x9f7a982165430,0x9f7a928164530,0x9f7a921864350,0x9f7a298146530,0x9f7a291846350,0x9f7a219843650]⟩) (.leaf ⟨[35,52,69,74,137,273,518,1048,2016],0xb1a7928a7c695345898365a4296c751796a608b4c879babc,[0x178a9867523401,0x178a9685732041]⟩)) (.leaf ⟨[11,21,50,76,161,321,1926],0xb5a49a8c736954752348147835c234758b982c91b608a679aabc,[0x123a9857612430,0x12da9842617350,0x123a9586721340,0x12da9486271530,0x12ea9785621430,0x135a9876251430,0x135a9782615340,0x13da9872156430,0x12e9a785621430,0x1359a876251430,0x1359a782615340,0x13d9a872156430]⟩)))) (.node (.node (.node (.node (.leaf ⟨[7,25,993],0x2ba4599181b7c76865304ba6910c3145ba782cba1059591034abc2a30276,[0x30a9876352410,0x30a9876352140,0x30a9876325410,0x30a9876325140,0x30a9873652410,0x30a9873652140,0x30a9873625410,0x30a9873625140,0x30a9837652410,0x30a9837652140,0x30a9837625410,0x30a9837625140,0x30a9387652410,0x30a9387652140,0x30a9387625410,0x30a9387625140,0x30a3987652410,0x30a3987652140,0x30a3987625410,0x30a3987625140,0x385a987642310,0x385a987642130,0x385a987624310,0x385a987624130,0x356a987254310,0x356a987254130,0x356a987231540,0x356a987213540,0x356a982754310,0x356a982754130,0x356a982731540,0x356a982713540,0x356a928754310,0x356a928754130,0x356a928731540,0x356a928713540,0x356a298754310,0x356a298754130,0x356a298731540,0x356a298713540,0x3562a98754310,0x3562a98754130,0x3562a98731540,0x3562a98713540]⟩) (.leaf ⟨[22,35,81,108,133,265,522,1968],0xb0a891827364b5cc5947385ba275b41579860976ac89abc,[0x14ca9853764210,0x150a9682753410,0x1528a972654310]⟩)) (.leaf ⟨[19,37,73,134,266,1008],0x7ba019908127c468c5ab429346784825679c6517895608793baabc,[0xdea9876543210,0xf1a9876543210,0xf29a876543210,0xef9a867534210,0xef9a685732410,0xed9a768254301,0xf39a785361420,0xed9a672853401,0xf39a873564120,0xed9a827654310,0xf39a537861402,0xed9a286753410,0xf39a358764102,0xf4a7986543210,0xf4a7659843201,0xf5a9867543210,0xf5a9685742310]⟩)) (.node (.node (.leaf ⟨[11,21,38,193,1848],0xb6a49285792106239c53484c5a3b8128546c9314658b97058697aabc,[0x95a9874652031,0x95a9874625301,0x95a9847652031,0x95a9847625301,0x9ca9683574201,0x9ca9683547021,0x9ca9638574201,0x9ca9638547021,0x9ca6983574201,0x9ca6983547021,0x9ca6938574201,0x9ca6938547021,0x9c6a983574201,0x9c6a983547021,0x9c6a938574201,0x9c6a938547021]⟩) (.leaf ⟨[19,28,37,70,162,193,265,522,1904],0xb1a29a837954c64594a83265c62485c5186706b7a98b9abc,[0x173a9836574120,0x173a8935674102,0x1748a936574210,0x176a9847652310]⟩)) (.leaf ⟨[21,26,38,41,67,140,1904],0xb0a893817234a69c5694a634a5c52946b41659c7056ab7889abc,[0x122a9867542130,0x122a9867452103,0x122a8967542130,0x122a8967452103,0x1228a967542130,0x1228a967452103]⟩))) (.node (.node (.node (.leaf ⟨[19,37,74,1932],0xb8a19083726301475142089402517363984256512346a0a0453291cbbc,[0x66a9876210534,0x66a9872615043,0x71a9874206531,0x68a9837164502,0x69a9857316420,0x68a9831765420,0x69a9853714602,0x6ea9841076532,0x68a9387164502,0x69a9587316420,0x68a9381765420,0x69a9583714602,0x6ea9481076532,0x68a3987164502,0x69a5987316420,0x68a3981765420,0x69a5983714602,0x6ea4981076532,0x683a987164502,0x695a987316420,0x683a981765420,0x695a983714602,0x6e4a981076532]⟩) (.leaf ⟨[14,25,67,133,289,530,1060,1992],0xb4a09a8c7163568424396c793a72468a5167b960875b8c9abc,[0x1589a874635120,0x16aa9875426310,0x162a9847365201,0x16f9a857426130,0x1629a578624031]⟩)) (.leaf ⟨[19,37,73,134,266,2032],0xb7a09188796c5a423946784285679c6157895068793baabc,[0x110a9876543210,0x111a9876543210,0x1119a876543210]⟩)) (.node (.node (.leaf ⟨[13,22,35,209,330,1956],0xb4a19c8a756bc75834875c23548ba92a8195c6078b679abc,[0xbba9876512430,0xbca6987532410,0xbc6a987532410]⟩) (.leaf ⟨[35,52,69,74,140,146,262,521,1041,2016],0xb0aa9c81736752435c9356a782765187607b4989acbabc,[0x17c9a567823104]⟩)) (.leaf ⟨[14,35,69,137,273,530,2016],0xb1a3998a786c524935773256ba84287569b51678960784ac9abc,[0x12ba9786435210,0x12ba9768432510,0x13ca9764821530,0x13ca9746825130,0x142a9786534210,0x142a9768532410]⟩))))

private def subTree_11 : BTree Row :=
  .node (.node (.node (.node (.node (.leaf ⟨[15,1009],0x6ba879018527936c857c4243659a783524687a94b157689aa90bc,[0x1f3a987615402,0x1f3a987615042,0x1f3a987610542,0x1f3a987165402,0x1f3a987165042,0x1f3a987160542,0x1f3a981765402,0x1f3a981765042,0x1f3a981760542,0x1f3a918765402,0x1f3a918765042,0x1f3a918760542,0x1f3a198765402,0x1f3a198765042,0x1f3a198760542,0x1f31a98765402,0x1f31a98765042,0x1f31a98760542]⟩) (.leaf ⟨[11,37,70,145,274,524,2016],0xb9a09a817862564357873456ba932769c416789508679c8baabc,[0x14aa7968541320,0x14aa7695841302,0x14278a96534021,0x14ba7986542310]⟩)) (.leaf ⟨[11,38,69,145,312,1986],0xb0a1948c79685234c2476873846b324768c9a195068795ababc,[0xcea9847652130,0xd0a7986452130,0xd5a8976524130,0xc1a6987154320,0xd07a986452130,0xd58a976524130,0xc16a987154320]⟩)) (.node (.node (.leaf ⟨[11,21,161,326,1656],0xb0a1938bc27934c65659745ca36b42756c951678b98056798aabc,[0x84a9837652140,0x84a9837625410,0x8ba9528671430,0x8ba9528617340,0x8da7928564310,0x8da7928546130,0x7ea6398754210,0x8ea8419576320,0x8d7a928564310,0x8d7a928546130,0x7e6a398754210,0x8e8a419576320]⟩) (.leaf ⟨[7,41,74,140,273,530,1044,2016],0xb0a1928a736459435763785c7256ba815769506789c8ba9abc,[]⟩)) (.leaf ⟨[21,26,35,73,134,300,1776],0xb1a3928bc673764c594aa345c526ab41765c80576b8799abc,[0x116a9785642301,0x116a9758643210,0x119a8697543210,0x119a8679542301,0x1198a697543210,0x1198a679542301]⟩))) (.node (.node (.node (.leaf ⟨[19,37,201,1806],0xb4ac9a8075bc2695435826471423568963cb928ca819ba706897abc,[0x4fa9876321540,0x47a9873625140,0x47a9873265410,0x53a9873216540,0x47a9837625140,0x47a9837265410,0x53a9837216540,0x55a9587216430,0x4ca9582716430,0x4ca9582176340,0x4ca9528716430,0x4ca9528176340,0x55a5987216430,0x4ca5982716430,0x4ca5982176340,0x4ca5928716430,0x4ca5928176340,0x555a987216430,0x4c5a982716430,0x4c5a982176340,0x4c5a928716430,0x4c5a928176340]⟩) (.leaf ⟨[19,28,38,69,137,289,522,2000],0xb9a193847c6752368a4923497c82746c51679b608758ba9abc,[0x165a9875461230,0x166a8967451320]⟩)) (.leaf ⟨[13,22,49,74,224,1923],0xb0a89a83716543753242473c58432758b962457a98c1990b6caabc,[0xe6a9826710543,0xe7a9785610432,0xeca9786145032,0xf8a9784160532,0xeca9781654023,0xf8a9781406523,0xe7a7985610432,0xeca7986145032,0xf8a7984160532,0xeca7981654023,0xf8a7981406523,0xe77a985610432,0xec7a986145032,0xf87a984160532,0xec7a981654023,0xf87a981406523]⟩)) (.node (.node (.leaf ⟨[7,73,145,290,1596],0xb8a190832371042604787561946563524215351239a04c04592cbab7,[0x98a9873625401,0x98a9837652401,0xb0a9832765401,0x99a9843765120,0x9ea9832165740,0xa6a9483765120,0xada9482715630,0xa6a9438756120,0xada9428751630,0xb3a9421865730,0xa0a5982764310,0xa0a5928746310,0xa1a7921854630,0x9fa4298765310,0xb6a8392765410,0xb6a8329756410,0xa05a982764310,0xa05a928746310,0xa17a921854630,0x9f4a298765310,0xb68a392765410,0xb68a329756410]⟩) (.leaf ⟨[35,56,69,74,137,273,518,1044,2016],0xb1a2938a7c695743588356c4296a75167b960874c8a9abbc,[0x175a9867523401,0x17a9a685732041]⟩)) (.leaf ⟨[7,25,42,100,146,321,1932],0xb8a190837263047514609402573635421512348a04592c169a8b,[0x123a9837265410,0x134a9687214503,0x12fa7896254310,0x137a8976324501,0x135a7982564301,0x13ea9783614520,0x12f7a896254310,0x1378a976324501,0x1357a982564301,0x13e9a783614520]⟩)))) (.node (.node (.node (.node (.leaf ⟨[7,25,994],0xba129c189c7a36695564823c72437658c3b245678a97819a4506789abbc,[0x31a9876452031,0x31a9876425031,0x31a9874652031,0x31a9874625031,0x31a9847652031,0x31a9847625031,0x31a9487652031,0x31a9487625031,0x31a4987652031,0x31a4987625031,0x384a987652301,0x395a987642130,0x384a987625301,0x395a987624130,0x344a987265310,0x364a987365021,0x3a6a987341520,0x3a6a987314520,0x344a982765310,0x364a983765021,0x3a6a983741520,0x3a6a983714520,0x344a928765310,0x364a938765021,0x3a6a938741520,0x3a6a938714520,0x344a298765310,0x364a398765021,0x3a6a398741520,0x3a6a398714520,0x3442a98765310,0x3643a98765021,0x3a63a98741520,0x3a63a98714520]⟩) (.leaf ⟨[21,26,67,137,289,518,1068,2000],0xb0aa918c7462548934a836ac926ab71496c6087578b9abc,[0x151a9857462310]⟩)) (.leaf ⟨[19,41,74,133,262,1652],0xb8a190832370462671754294156310582427512390c04593cab4a6,[0xe2a9857632410,0xe1a9847265301,0xe2a9586732401,0xe1a9482765310,0xf6a9548762310,0xf7a9548726310,0xf8a9658374210,0xf8a9563874201,0xeda6937854201,0xf3a8947652310,0xeda6398754210,0xf3a8496752301,0xf9a9438765210,0xed6a937854201,0xf38a947652310,0xed6a398754210,0xf38a496752301,0xf99a438765210]⟩)) (.node (.node (.leaf ⟨[7,26,44,193,1841],0xb0a69584792a16239c53484c5236845c3254b689714568a9a097babc,[0x96a9874615032,0x96a9874165302,0x96a9847615032,0x96a9847165302,0x9da9583764201,0x9da9583674021,0x9ea9784650321,0x9da9538764201,0x9da9538674021,0x9ea9748650321,0x9da5983764201,0x9da5983674021,0x9ea7984650321,0x9da5938764201,0x9da5938674021,0x9ea7948650321,0x9d5a983764201,0x9d5a983674021,0x9e7a984650321,0x9d5a938764201,0x9d5a938674021,0x9e7a948650321]⟩) (.leaf ⟨[37,42,67,84,134,137,273,536,2016],0xb8a1938a7c6952436a7326942587a5167c8607b4c989babc,[0x173a9768542031,0x1758a967542130,0x1769a875624310]⟩)) (.leaf ⟨[13,22,35,74,81,164,1848],0xb9aa938073241623b545cc4683a62845a51486c70569b7989abc,[0x120a9783654021,0x123a9876453210,0x123a9876435201,0x124a9873654210,0x120a7983654021,0x123a8976453210,0x123a8976435201,0x124a8973654210,0x1207a983654021,0x1238a976453210,0x1238a976435201,0x1248a973654210]⟩))) (.node (.node (.node (.leaf ⟨[11,21,102,1976],0xb1a299837765439c584ca3b52874c941785b960457a896abc,[0x72a9863754210,0x72a9683754210,0x72a6983754210,0x726a983754210]⟩) (.leaf ⟨[21,26,67,137,262,548,1064,2000],0xb1a3978a7c62534994a8346742768a6148c75067b85cb99abc,[0x157a9784651032,0x16b9a867251403,0x16ba9687254130]⟩)) (.leaf ⟨[21,26,38,41,195,332,1968],0xb1ac92847364b75c84aa385c9258b5197c607ab6789abc,[]⟩)) (.node (.node (.leaf ⟨[19,37,74,393,646,1904],0xb1aa928375c6495c84b63458942965ac5169a7086978abbc,[0xbca9876543120,0xbd7a986541320]⟩) (.leaf ⟨[41,52,74,81,140,146,259,517,1030,2016],0xb0aa9c817563524375638579926c816a706b4789caabbc,[0x17c9a586710423,0x17ca5978610342,0x17c59a67810234]⟩)) (.leaf ⟨[25,35,69,134,266,532,2016],0xb8a190837267594362516312570420138512380a04521c7469bc,[0x12ba8976451032,0x12ba9874615302,0x14268a75942031,0x1426a879524301]⟩))))

private def subTree_12 : BTree Row :=
  .node (.node (.node (.node (.node (.leaf ⟨[15,2032],0xb9a89a80716253473654ba9862745ab895147698ba4056789abcc,[]⟩) (.leaf ⟨[19,28,37,73,134,266,2016],0xb0a1998a73645743658a9237468c2856761578b50687bca99abc,[]⟩)) (.leaf ⟨[22,42,69,137,305,1986],0xb0a19c8379685346c2483b743276895246789aa1607895acbbc,[0xbfa9873610542,0xbfa9837165042,0xd1a9487651032,0xd5a6987541032,0xc3a6978510432,0xc3a6987154032,0xd56a987541032,0xc36a978510432,0xc36a987154032]⟩)) (.node (.node (.leaf ⟨[11,38,145,325,1656],0xb0a19583c27934c65a56c64973ba32756c94156789a806798abbc,[0x85a9847652130,0x88a9832675401,0x7ca9387625401,0x8aa9328675401,0x86a9438761520,0x8ca9538176420,0x8da5928674301,0x8fa7938654120,0x7fa6398574201,0x90a8429765310,0x8d5a928674301,0x8f7a938654120,0x7f6a398574201,0x908a429765310]⟩) (.leaf ⟨[37,42,70,73,131,156,273,530,2016],0xb0a192857c6359438aa358c829b77169607a4cb689abc,[]⟩)) (.leaf ⟨[13,19,42,116,134,321,1944],0xb8a1958a736285253b7cc493b724ab41759c6057986a89abc,[0x112a9857364210,0x119a7896354210,0x11aa8973654201,0x1197a896354210,0x11a8a973654201]⟩))) (.node (.node (.node (.leaf ⟨[7,41,210,1820],0xb0ac918573ac3654a258634784c936c6298a416859a7045689a7bbc,[0x52a9874265031,0x52a9847265031,0x55a9487265301,0x4ba9482765310,0x56a9683174520,0x4ba9428765310,0x56a9638174520,0x55a4987265301,0x4ba4982765310,0x56a6983174520,0x4ba4928765310,0x56a6938174520,0x554a987265301,0x4b4a982765310,0x566a983174520,0x4b4a928765310,0x566a938174520]⟩) (.leaf ⟨[22,25,35,69,164,200,266,1904],0xb8a190837026267594563140423015512340a04521c78976b8,[0x167a9748562310,0x15ea8975641032,0x168a8945763120,0x169a9847563201,0x15e8a975641032,0x1688a945763120,0x1699a847563201]⟩)) (.leaf ⟨[7,42,52,73,145,1986],0xb0a4918c796851324c247638738246c324768b9a195068795baabc,[0xe5a9847652031,0xe9a9687452031,0xf6a9876521430,0xe8a9687154320,0xe9a6987452031,0xf6a8976521430,0xe8a6987154320,0xe96a987452031,0xf68a976521430,0xe86a987154320]⟩)) (.node (.node (.leaf ⟨[19,37,74,140,1008],0x8ba469138c075263759c474319c2012c578651bc923ab0861c5ab097,[0x9aa9486753102,0x9aa9487651320,0x9aa4986753102,0x9aa4987651320,0xb48a975643102,0xb48a976541320,0xad8a967513042,0xad8a965710324,0xad8a976153402,0xad8a956170234,0xad8a971654320,0xad8a951672043,0xad8a917564230,0xad8a915762403,0xb69a687543210,0xb69a685742301,0xb69a658472031,0xb69a654870213,0xb696a87543210,0xb696a85742301,0xb696a58472031,0xb696a54870213]⟩) (.leaf ⟨[21,42,82,97,131,265,518,1036,1968],0xb1a29c8a736549c859443587a72458b5187607869ab9abcc,[0x175a8953764210,0x175a9853672401,0x179a9783654120,0x179a7983561402]⟩)) (.leaf ⟨[22,25,37,104,131,322,1932],0xb0a19a8c73614575324b542378a99382941758a6057c86b9cabc,[0x124a9857216430,0x12ca9843706512,0x12ca9687205431,0x136a8976254301,0x130a7986215430,0x13da8972654310,0x13ea7983605412,0x1368a976254301,0x1307a986215430,0x13d8a972654310,0x13e7a983605412]⟩)))) (.node (.node (.node (.node (.leaf ⟨[13,50,963],0x2ba1697086870b6c45b9a88347b1a5c381072945206913ca71689107620a,[0x33a9872615043,0x33a9872610543,0x33a9872165043,0x33a9872160543,0x33a9827615043,0x33a9827610543,0x33a9827165043,0x33a9827160543,0x33a9287615043,0x33a9287610543,0x33a9287165043,0x33a9287160543,0x33a2987615043,0x33a2987610543,0x33a2987165043,0x33a2987160543,0x353a987546102,0x353a987541602,0x353a987615420,0x3a4a987615032,0x3a4a987610532,0x353a987165420,0x3a4a987165032,0x3a4a987160532,0x375a982764031,0x375a982760431,0x375a982407613,0x375a982047613,0x375a928764031,0x375a928760431,0x375a928407613,0x375a928047613,0x375a298764031,0x375a298760431,0x375a298407613,0x375a298047613,0x3752a98764031,0x3752a98760431,0x3752a98407613,0x3752a98047613]⟩) (.leaf ⟨[22,49,67,133,265,522,1068,2000],0xb1aa928c7863546ac947369a427ab516789607858bc9abc,[0x14da9857364210,0x151a9687253410]⟩)) (.leaf ⟨[19,37,73,134,266,1776],0xb7a095823174c69a5c64a23945673247659c4165798056798baabc,[0xdfa9876543120,0xe9a9468735201,0xf6a9583674120,0xe8a9328765410,0xf2a8976453120,0xfaa7396852410,0xfba9468753201,0xf28a976453120,0xfa7a396852410,0xfb9a468753201]⟩)) (.node (.node (.leaf ⟨[11,21,38,448,1656],0xb8a1908343712267528947063544203158751206943a0459631baac8,[0x99a9827651043,0x99a9827615403,0x99a9827165430,0x99a9287651043,0x99a9287615403,0x99a9287165430,0xa1a6938754210,0xa1a6938574201,0xa1a6938547021,0xa1a6398754210,0xa1a6398574201,0xa1a6398547021,0xa16a938754210,0xa16a938574201,0xa16a938547021,0xa16a398754210,0xa16a398574201,0xa16a398547021]⟩) (.leaf ⟨[21,38,82,97,131,265,522,1036,1968],0xb0a89a817364b5cc5942357a84257a87159607a69cb89abc,[0x172a9853764210,0x176a9853672410,0x1759a783654021,0x17597a83564012]⟩)) (.leaf ⟨[21,26,38,41,67,385,1740],0xbca19081287463253b46c742369a8a3c92751679c607a5b89abc,[0x11fa9874326510,0x120a9867215430,0x122a9687215430,0x123a9784625310,0x123a9784263510,0x121a8976215430,0x125a9687543210,0x126a9687514320,0x126a9687153420,0x1218a976215430,0x1259a687543210,0x1269a687514320,0x1269a687153420]⟩))) (.node (.node (.node (.leaf ⟨[11,21,38,1016],0x2ba519038947796c658c4ab3182765c9371856b9450678a92abc,[0x736a987541032,0x736a987514302,0x736a987154320,0x747a985643210,0x747a985463201,0x747a985436021,0x747a958643210,0x747a958463201,0x747a958436021,0x747a598643210,0x747a598463201,0x747a598436021,0x7475a98643210,0x7475a98463201,0x7475a98436021]⟩) (.leaf ⟨[22,42,49,67,133,265,524,2000],0xb1a3998c7a6253746c8443687972468951867a60785acb9abc,[0x159a9875364120,0x165a9678253140,0x1668a967254130]⟩)) (.leaf ⟨[21,26,35,76,393,646,1904],0xb1aa9c827c36545664a8345c9265b5196c7086b789aabc,[]⟩)) (.node (.node (.leaf ⟨[13,35,81,154,262,1764],0xb1ac9283ba7c36565474236c43657ba92b5176c8057968a9abc,[0xbea9587362410,0xbfa9587326410,0xbfa9584761320,0xc0a9438765210,0xc1a7398654210,0xc2a8497651320,0xc3a8497625310,0xc17a398654210,0xc28a497651320,0xc38a497625310]⟩) (.leaf ⟨[35,44,69,74,137,146,262,273,532,1048,2016],0xb0a192837c695548aa36c8259618a706b47c97b89abc,[]⟩)) (.leaf ⟨[7,52,73,138,273,546,1988],0xb8a190837267532419406156314502427512403a04326c8798ab,[0x12ea8974625301,0x12ea9847265310,0x144a8579361402,0x144a5897631420,0x1396798a425301,0x1469a786532410,0x139697a8245310,0x14697a68352401]⟩))))

private def subTree_13 : BTree Row :=
  .node (.node (.node (.node (.node (.leaf ⟨[7,505],0x251ba967b836074b86094590a4a8631c32457680c521043867837019,[0x20a4987652301,0x20a4987652031,0x20a4987625301,0x20a4987625031,0x20a4987265301,0x20a4987265031,0x20a4982765301,0x20a4982765031,0x20a4928765301,0x20a4928765031,0x20a4298765301,0x20a4298765031,0x204a987652301,0x204a987652031,0x204a987625301,0x204a987625031,0x204a987265301,0x204a987265031,0x204a982765301,0x204a982765031,0x204a928765301,0x204a928765031,0x204a298765301,0x204a298765031,0x2143a98765210,0x2243a98765201,0x2243a98765021,0x2354a98761320,0x2354a98716320,0x2354a98176320,0x2354a91876320,0x2354a19876320,0x23541a9876320]⟩) (.leaf ⟨[37,73,145,262,522,1042,2016],0xb0a1978c7a6856435cb23568973276598a4167a50679849cbabc,[0x14ba9876521043,0x14198a76410532,0x1419a874615032,0x141a9847651032,0x14176498a10523,0x1417469a815023,0x141476a9851023]⟩)) (.leaf ⟨[19,37,73,134,778,1520],0xb7a09318274c68a5c64a4385673247658c516789056789baabc,[0xcfa9876543120,0xd0a4978635120,0xd5a5983674120,0xc1a4928765310,0xd68a976453120,0xc584a97653210,0xd794a78563120]⟩)) (.node (.node (.leaf ⟨[19,37,142,328,1776],0xb0aa9189327b96c5474a53267b326c57941576b9804576a98cabc,[0x86a9287615043,0x86a9287165403,0x89a9218765430,0x7fa4987651320,0x8ea5198764320,0x90a6298754301,0x90a6298574031,0x7f4a987651320,0x8e5a198764320,0x906a298754301,0x906a298574031]⟩) (.leaf ⟨[37,42,70,73,131,273,530,1052,2016],0xb0a1928a7c6853497a537ac9267b7169607a48cb89abc,[]⟩)) (.leaf ⟨[21,26,35,73,134,300,2000],0xb9a19c8273645bc68749a346c826ab61874c50786b5799abc,[]⟩))) (.node (.node (.node (.leaf ⟨[37,74,147,1820],0xb6a09a85734c26453a1523467c48a938b829b418659a705869a7bcc,[0x50a9872106543,0x4aa9827160534,0x4aa9821765043,0x54a9821076543,0x4ca9387164502,0x4ca9381765420,0x56a9481076532,0x4da9528076431,0x4da9520874613,0x4ca3987164502,0x4ca3981765420,0x56a4981076532,0x4da5928076431,0x4da5920874613,0x4c3a987164502,0x4c3a981765420,0x564a981076532,0x4d5a928076431,0x4d5a920874613]⟩) (.leaf ⟨[11,22,81,98,140,161,261,1848],0xb0ac958179362634c5a584c93b62458c4156a8706879ba9abc,[0x154a9538674210,0x167a9842765310,0x15ea9873645120,0x15fa9827564310,0x168a9832675410,0x15e9a873645120,0x15f9a827564310,0x1689a832675410]⟩)) (.leaf ⟨[22,37,73,152,259,1762],0xb8a190832374267756940351263241042109635517a04516cb898a,[0x10aa9487651032,0xeca9487261530,0x103a9487316520,0xe7a9483765120,0x108a9483715620,0xeca9438756021,0xf3a6987542031,0xeda5987614320,0xf0a7398645120,0xfda8396751420,0x109a7398615420,0xf36a987542031,0xed5a987614320,0xf07a398645120,0xfd8a396751420,0x1097a398615420]⟩)) (.node (.node (.leaf ⟨[26,44,67,133,1841],0xb8a09283712416345875099460632105742051a3514369a7a04bc28c,[0xa5a9873614052,0xa5a9837164502,0xb2a9832760541,0xaba9842716530,0xaba9824176350,0x9ba9487653102,0xada9582673041,0x9ea9683750421,0xada9528763401,0x9ea9638570241,0xaea9621875430,0x9ba4987653102,0xada5982673041,0x9ea6983750421,0xada5928763401,0x9ea6938570241,0xaea6921875430,0x9b4a987653102,0xad5a982673041,0x9e6a983750421,0xad5a928763401,0x9e6a938570241,0xae6a921875430]⟩) (.leaf ⟨[35,52,69,74,140,146,265,529,2016],0xb1aa9c82776953495c4365a782576518679607b489acbabc,[0x173a9586743102,0x173a5987634012,0x17a8a976543210,0x17ba9876521430]⟩)) (.leaf ⟨[14,35,73,145,274,517,1508],0xb0a19358487ac6b65c34865723756b89a2b415768906798acabc,[0x128a9876432510,0x13ca5986731420,0x126a5987362410,0x135a5978326410,0x125a4983765210,0x13da6984725310,0x132a4938756210,0x133a5947861320,0x136a5497861320,0x13f9a876532410,0x13883a97654210,0x13a94a86751320,0x140a4978625310]⟩)))) (.node (.node (.node (.node (.leaf ⟨[7,56,1985],0xb8a09283716753142094130526324517420516387a51423086a9a0968bbc,[0x36a9872651403,0x36a9872651043,0x36a9872615403,0x36a9872615043,0x36a9872165403,0x36a9872165043,0x36a9827651403,0x36a9827651043,0x36a9827615403,0x36a9827615043,0x36a9827165403,0x36a9827165043,0x36a9287651403,0x36a9287651043,0x36a9287615403,0x36a9287615043,0x36a9287165403,0x36a9287165043,0x36a2987651403,0x36a2987651043,0x36a2987615403,0x36a2987615043,0x36a2987165403,0x36a2987165043,0x362a987651403,0x362a987651043,0x362a987615403,0x362a987615043,0x362a987165403,0x362a987165043]⟩) (.leaf ⟨[37,42,73,134,273,530,1052,2016],0xb0a19a827c6953467a8365c7286b6157850678949cbaabc,[0x1526a987543210]⟩)) (.leaf ⟨[7,41,81,148,266,1762],0xb8a190832374267756940312632410542105837517c04592ca6a8b,[0xe0a9873652041,0xf7a9587364120,0xf8a9687215430,0xeba9573846120,0xeaa9428765310,0xefa6987542130,0xf3a7986521430,0xeea7498653210,0xfca9576834120,0xfda9586714320,0xef6a987542130,0xf37a986521430,0xee7a498653210,0xfc9a576834120,0xfd9a586714320]⟩)) (.node (.node (.leaf ⟨[13,22,42,49,963],0x1ba429248c57a06785304183401259731502b6925314b5613c0b6a78,[0x92a9876510432,0x92a9876154032,0x92a9867510432,0x92a9867154032,0x92a9687510432,0x92a9687154032,0x92a6987510432,0x92a6987154032,0xa26a987510432,0xa26a987154032,0xa37a986543021,0xa37a986450321,0xa37a986305421,0xa37a986034521,0xa37a968543021,0xa37a968450321,0xa37a968305421,0xa37a968034521,0xa37a698543021,0xa37a698450321,0xa37a698305421,0xa37a698034521,0xa376a98543021,0xa376a98450321,0xa376a98305421,0xa376a98034521]⟩) (.leaf ⟨[35,44,69,74,137,273,530,1044,2016],0xb0a199827c68534689a356c7725695167b860974cab89abc,[0x172a9876543210,0x174a9786543102]⟩)) (.leaf ⟨[11,21,44,50,70,385,1752],0xbca39081287263753b46ca4c93b42769c614a7b5067985a89abc,[0x11fa9876354210,0x124a9786245103,0x121a6978354210,0x126a8697543201,0x126a8697534021,0x127a9687354102,0x1216a978354210,0x1268a697543201,0x1268a697534021,0x1279a687354102]⟩))) (.node (.node (.node (.leaf ⟨[14,19,37,1993],0xb8a0928371675486039407362163284236718551634279a05cb0,[0x75a9876531420,0x73a9875634021,0x73a9875364201,0x76a9876435210,0x73a9857634021,0x73a9857364201,0x76a9867435210,0x73a9587634021,0x73a9587364201,0x76a9687435210,0x73a5987634021,0x73a5987364201,0x76a6987435210,0x735a987634021,0x735a987364201,0x766a987435210]⟩) (.leaf ⟨[42,49,73,84,131,261,518,1944],0xb1a29a8c756374b752834994833258a941758a608c6b79cabc,[0x15ea9847256130,0x15ba9872165430,0x15ea9482765310,0x15ba9781256340,0x169a7982156430,0x16e9a786245130,0x16e9a872654310,0x16a9a872156430]⟩)) (.leaf ⟨[21,41,70,138,771,1292,1776],0xb1a2938a74c6595c74b4367a6275a516798076989acbbc,[]⟩)) (.node (.node (.leaf ⟨[30,37,73,145,259,1762],0xb0a39189b572c6465c74253ba23765b942576a9a1806c879abc,[0xc0a9487261530,0xc0a9478216530,0xc0a9482765130,0xc0a9472815630,0xc0a9428756130,0xc0a9427851630,0xc4a9387654120,0xc4a9386751420,0xc4a9368715420,0xc49a387654120,0xc49a386751420,0xc49a368715420]⟩) (.leaf ⟨[35,56,69,74,134,145,265,276,524,530,2016],0xb1a29a837c6955439435c627a816b7086478c9a9abbc,[]⟩)) (.leaf ⟨[13,52,67,145,266,546,1988],0xb8a3908c79675234a14376c2346b789a24176895068795caabbc,[0x130a9874620531,0x137a8794360521,0x143a9758260431,0x135a9387165420,0x13ea5789620431,0x145798a6524301,0x1417a968521430,0x14069a87154320,0x146796a8350421]⟩))))

private def subTree_14 : BTree Row :=
  .node (.node (.node (.node (.node (.leaf ⟨[7,1016],0xcba8092189275b6a65694783172654ab8943176598ba34057689abcc,[0x222a987651430,0x222a987651403,0x222a987651043,0x222a987615430,0x222a987615403,0x222a987615043,0x222a987165430,0x222a987165403,0x222a987165043,0x222a981765430,0x222a981765403,0x222a981765043,0x222a918765430,0x222a918765403,0x222a918765043,0x222a198765430,0x222a198765403,0x222a198765043,0x2221a98765430,0x2221a98765403,0x2221a98765043]⟩) (.leaf ⟨[19,28,37,42,70,73,2032],0xb8a190837267594634512426075512764a03246b7301a8,[]⟩)) (.leaf ⟨[35,69,137,274,540,2016],0xb1a29a897c67584235a63857b3276894157689a5068794cbabc,[0xd0a9873652401,0xd0a9837654201,0xd77a986543210,0xd77a968542310,0xc55a987614320]⟩)) (.node (.node (.leaf ⟨[14,21,41,114,1923],0xb8ac918273612587534cb5473ac432795b8624579a8a190c69abc,[0x81a9867510432,0x81a9867154032,0x87a9875643021,0x87a9875460321,0x81a9687510432,0x81a9687154032,0x87a9785643021,0x87a9785460321,0x81a6987510432,0x81a6987154032,0x87a7985643021,0x87a7985460321,0x816a987510432,0x816a987154032,0x877a985643021,0x877a985460321]⟩) (.leaf ⟨[37,50,70,73,138,145,259,284,2016],0xb0aa9c81736752453c9365a8296b51876078479acbabc,[]⟩)) (.leaf ⟨[13,22,49,74,131,356,1944],0xb0aa938c7164352534874c93b8275a41875c60587b699aabc,[0x117a8976345201,0x117a8973654210,0x1178a976345201,0x1178a973654210]⟩))) (.node (.node (.node (.leaf ⟨[11,21,102,1944],0xb1ac99837263bc9752438845ca37b52874c941785b960457a896abc,[0x57a9867354210,0x57a9863754210,0x57a9687354210,0x57a9683754210,0x57a6987354210,0x57a6983754210,0x576a987354210,0x576a983754210]⟩) (.leaf ⟨[11,21,50,76,161,321,518,1944],0xb5a39a8c71645325374884c93b72954c41795b608a6879aabc,[0x15fa9863754210,0x15fa9687345120,0x169a7984365210,0x16198a76345120,0x161987a3654210,0x16aa9874365210]⟩)) (.leaf ⟨[11,21,70,168,304,1985],0xb8a0938a7c665149246387132678a42386c795147b68990a5cbabc,[0xf7a9872610543,0xeba9827605413,0xeba9287650143,0xf0a6987540132,0xf0a6897504312,0xf9a6879510432,0xfda6987153402,0xfda6897135042,0xf06a987540132,0xf06a897504312,0xf96a879510432,0xfd6a987153402,0xfd6a897135042]⟩)) (.node (.node (.leaf ⟨[19,37,74,140,1904],0xb8a19083702126575494663142054230517512348a6c04539a7ca98b,[0xaca9827164503,0xaca9821765430,0x9ca9486753102,0x9ca9487651320,0xb3a9628574130,0xb3a9625871403,0x9ca4986753102,0x9ca4987651320,0xb3a6928574130,0xb3a6925871403,0x9c4a986753102,0x9c4a987651320,0xb36a928574130,0xb36a925871403]⟩) (.leaf ⟨[21,44,82,97,131,265,518,1034,1968],0xb1a3928a746573cc58493458a5274897158608b6ca79abbc,[0x175a8963754120,0x1799a853672410,0x176a9783654120,0x17ba7894651320,0x17968a93754021]⟩)) (.leaf ⟨[7,26,73,145,289,548,1986],0xb8a0918c796356482436ac7432768c52476b89a1960785ab9abc,[0x126a9874625130,0x133a9873215640,0x126a9847652130,0x133a9837251640,0x12fa9487562130,0x12fa9478526130,0x1399a876542130,0x1399a867524130,0x1409a786251430,0x1409a768215430]⟩)))) (.node (.node (.node (.node (.leaf ⟨[7,25,2016],0xb7a49a887361564c01293536c0124921345c678012a34578920457689bab,[0x39a9876351402,0x39a9876351042,0x39a9876315402,0x39a9876315042,0x39a9873651402,0x39a9873651042,0x39a9873615402,0x39a9873615042,0x39a9837651402,0x39a9837651042,0x39a9837615402,0x39a9837615042,0x39a9387651402,0x39a9387651042,0x39a9387615402,0x39a9387615042,0x39a3987651402,0x39a3987651042,0x39a3987615402,0x39a3987615042,0x393a987651402,0x393a987651042,0x393a987615402,0x393a987615042]⟩) (.leaf ⟨[19,60,69,137,289,518,1034,2000],0xb0a19c82736456c89a4836ac7296c5196ba608b57879abc,[0x152a8795364210,0x1528a759362410]⟩)) (.leaf ⟨[14,37,73,145,274,1762],0xb7a09189227ac6495c54137643256b793247569aa18056798bcabc,[0xe2a9876310542,0xe2a9873615042,0xeca9587260431,0xeca9582764031,0xf8a9528764031,0xf8a9527860431,0xf3a5978614032,0xf3a5976810432,0xfea9587643210,0xfda7498653021,0xfda7496850321,0xf35a978614032,0xf35a976810432,0xfe9a587643210,0xfd7a498653021,0xfd7a496850321]⟩)) (.node (.node (.leaf ⟨[11,21,38,88,993],0x1ba0895786b7796a058346ba94235687c42a09b1351790829601065a,[0x93a9857631042,0x93a9857613402,0x93a9587631042,0x93a9587613402,0x93a5987631042,0x93a5987613402,0xa47a986531042,0xa47a986513402,0xa57a986240531,0xa57a986204351,0xa57a982653401,0xa57a982635041,0xa68a967542301,0xa68a967524031,0xa68a965730421,0xa68a965703241,0xa68a697542301,0xa68a697524031,0xa68a695730421,0xa68a695703241,0xa686a97542301,0xa686a97524031,0xa686a95730421,0xa686a95703241]⟩) (.leaf ⟨[22,25,37,76,162,193,259,522,1904],0xb1a29c837954a68594a43856c5246b8615870687a9cb9abc,[0x173a9638574021,0x177a9548762310,0x177a8947563021,0x1789a847563021,0x179a9847651320]⟩)) (.leaf ⟨[19,28,37,73,134,266,1008],0x3ba019c281c72b6945a9447368c78256c65178b56087b3a99abc,[0x1289a768543201,0x1289a786540132,0x1289a675842301,0x1289a875641032,0x1289a857643210,0x1289a657840123,0x1289a586742310,0x1289a568741023,0x129a7986543210,0x129a7659843201,0x129a7968541032,0x129a7695840132]⟩))) (.node (.node (.node (.leaf ⟨[11,21,38,2008],0xb6ac9789786a53601404c13742b16308510734c82053467829ab,[0x77a9876354210,0x77a9867354210,0x77a9687354210,0x77a6987354210,0x776a987354210]⟩) (.leaf ⟨[19,37,84,104,137,262,522,1968],0xb1aa9c83726354b9584732595247c841758a6058796b9acabc,[0x16da8962753401,0x15ba9582674130,0x168a5981764230,0x16e7a896451032,0x16b7a983564120,0x170897a3654201]⟩)) (.leaf ⟨[11,21,44,50,193,326,1944],0xb0ac938178635257bc34a4c93b4298c518ab60579867a9abc,[0x112a9687154320,0x113a7986154320,0x114a8974165320,0x1137a986154320,0x1148a974165320]⟩)) (.node (.node (.leaf ⟨[19,37,73,270,641,1520],0xb1a39ba8cc746125494273654cb82765ca51876ba6097389abc,[0xc1a3978625140,0xc1a3976821540,0xc1a3978265410,0xc1a3976281450,0xc1a3972864510,0xc1a3972684150,0xc592a68754310,0xc592a68574130,0xc592a65871430]⟩) (.leaf ⟨[35,52,69,74,137,146,268,273,518,1048,2016],0xb0a19a8c72635946c537a72966179806b4887ca9babc,[]⟩)) (.leaf ⟨[14,50,69,137,273,545,1986],0xbca79483796053a4c1483672364b8795246789aa1607958cabbc,[0x136a9873621540,0x136a8973261540,0x136a9837625140,0x136a8937265140,0x136a7398156240,0x136a7389152640,0x136a3798516240,0x136a3789512640,0x145a9786524130,0x145a9768521430,0x145a7986254130,0x145a7968251430]⟩))))

private def subTree_15 : BTree Row :=
  .node (.node (.node (.node (.node (.leaf ⟨[15,2033],0xb6a7928579685c4432659a781254687a931457689aa0bc,[]⟩) (.leaf ⟨[21,26,38,41,67,140,2032],0xb0a89182796c5a4735a6c62957b41769c5067ab3889abc,[]⟩)) (.leaf ⟨[21,41,70,138,771,1520],0xb0a19528874c6765ca4b43286573246758a51678907689acbbc,[0xd2a9486751032,0xd4a4986751032,0xc3a5978630421,0xc3a5987364021,0xc3a5963780412,0xc3a5936874012,0xd64a986751032,0xc674a96853021,0xc674a69580321]⟩)) (.node (.node (.leaf ⟨[14,21,41,195,1842],0xb0ac9985732b1653465c884ac238456b9324568a9a17068c79abc,[0x81a9875620431,0x81a9875264031,0x81a9857620431,0x81a9857264031,0x88a9684753021,0x88a9684570321,0x88a9648753021,0x88a9648570321,0x88a6984753021,0x88a6984570321,0x88a6948753021,0x88a6948570321,0x886a984753021,0x886a984570321,0x886a948753021,0x886a948570321]⟩) (.leaf ⟨[37,50,70,73,138,145,259,540,2016],0xb0aa9c81726357465c9356a5297b81766087489acbabc,[]⟩)) (.leaf ⟨[21,26,35,73,134,780,1520],0xb0a392c817c26b954a467358c6278b41876c50687b3a99abc,[0x117a6985742301,0x117a6958743210,0x11b85a97643210,0x11b85a79642301]⟩))) (.node (.node (.node (.leaf ⟨[11,21,38,504],0x821ba91238cba753866c4575c4a6b3376254c8947165b8495076a89abc,[0x58a6987541032,0x58a6987514302,0x58a6987154320,0x59a7985643210,0x59a7985463201,0x59a7985436021,0x59a7958643210,0x59a7958463201,0x59a7958436021,0x59a7598643210,0x59a7598463201,0x59a7598436021,0x586a987541032,0x586a987514302,0x586a987154320,0x597a985643210,0x597a985463201,0x597a985436021,0x597a958643210,0x597a958463201,0x597a958436021,0x597a598643210,0x597a598463201,0x597a598436021,0x5a76a98543210,0x5a76a98453201,0x5a76a98435021,0x5b76a98540321,0x5b76a98504231,0x5b76a98054213,0x5c87a96543210,0x5c87a69543210,0x5c876a9543210]⟩) (.leaf ⟨[11,22,49,76,133,321,546,1944],0xb0a19a8c73645825394774c93b82745c4157a9608768b9aabc,[0x155a9853764201,0x168a9854367120,0x160a9687245130,0x1628a976345120,0x1617a983654201,0x16ba9874265310]⟩)) (.leaf ⟨[14,19,37,73,385,1776],0xb8a19083437267752941631250474203681551209438a045cb896a,[0xe8a9478625130,0xe8a9476821530,0xe8a9478265310,0xe8a9476281350,0xe8a9472863510,0xe8a9472683150,0xfaa9487653210,0xfaa9487563120,0xfaa9485761320,0xfa9a487653210,0xfa9a487563120,0xfa9a485761320]⟩)) (.node (.node (.leaf ⟨[11,21,162,324,1656],0xb0a19381227934a65c5964ac73ba52346798145679a4056789a8cbbc,[0xa6a9826751043,0x9da9821756340,0xa6a9287615403,0x9da9287165430,0xb5a9218765430,0xaea9428670513,0xaea9246807153,0xa0a3987654102,0xa1a5928764310,0xb6a5926847031,0xa1a5297846130,0xb6a5298674301,0xb7a9438765210,0xa03a987654102,0xa15a928764310,0xb65a926847031,0xa15a297846130,0xb65a298674301,0xb79a438765210]⟩) (.leaf ⟨[35,52,69,74,137,273,530,1036,2016],0xb1a29a8c786953495c4372a872856517689608b4ca79babc,[0x1748a965743210,0x174a8697534120]⟩)) (.leaf ⟨[11,37,70,145,274,524,1512],0xb6a19238a874c6b75c248356a3742765c51476890567898baabc,[0x126a5897463201,0x13ea6978534210,0x126a5984763210,0x13ea6795834201,0x135a5847963201,0x135a5489763210,0x13f7a986534021,0x13974a89653210,0x139748a6953201,0x141a5987634210]⟩)))) (.node (.node (.node (.node (.leaf ⟨[11,53,1990],0xb8a09283716751642394613506378145024295187c023514cab,[0x3ba9874620531,0x3ba9874260531,0x3ba9847620531,0x3ba9847260531,0x3ba9487620531,0x3ba9487260531,0x3ba4987620531,0x3ba4987260531,0x3b4a987620531,0x3b4a987260531]⟩) (.leaf ⟨[19,28,37,42,70,73,385,1776],0xb8a09382417a65c5694a234ac842579c516b7a60983b789abc,[0x153a9786543210,0x153a9786453120,0x153a9784651320,0x1539a786543210,0x1539a786453120,0x1539a784651320]⟩)) (.leaf ⟨[11,21,134,289,577,1272],0xb1a59b683227c5c64853a47c73ab326475c8415697b8907698aabc,[0xe3a9487652130,0xe3a9487625310,0xeda9382675410,0xeda9382657140,0xe3a4986752130,0xe3a4986725310,0xeda3986275410,0xeda3986257140,0xfaa3297685410,0xfaa3297658140,0xeea4397681520,0xeea4397618250,0xfea5419876320,0xf49a387654210,0xf49a387645120,0xf493a86754210,0xf493a86745120,0xffa4398765210]⟩)) (.node (.node (.leaf ⟨[14,21,35,73,1938],0xb0ac928a74615c38521347548c738245ba324758a991b60587c69abc,[0xa2a9876431520,0xa7a9875364120,0xa8a9876325410,0x95a9867354021,0xa4a9867351420,0xa9a9864753021,0xaaa9874263510,0x95a9687354021,0xa4a9687351420,0xa9a9684753021,0xaaa9784263510,0x95a6987354021,0xa4a6987351420,0xa9a6984753021,0xaaa7984263510,0x956a987354021,0xa46a987351420,0xa96a984753021,0xaa7a984263510]⟩) (.leaf ⟨[19,28,37,74,162,193,265,518,1904],0xb1ac9a83745c264584a93568c72956c5179608b3879baabc,[0x177a9837654210,0x177a8936752401,0x178a8937654210,0x178a9836752401]⟩)) (.leaf ⟨[21,26,35,73,134,268,1776],0xb5a69c82197046ba5484903125c320a5621456710745637889ab,[0x12aa9685741302,0x12aa9658743120,0x12ba8596742130,0x12ba8569741203,0x12b8a596742130,0x12b8a569741203]⟩))) (.node (.node (.node (.leaf ⟨[19,37,73,1934],0xb4aa958c706359425134871427358973cb82ca91ba6058796abc,[0x73a9876321540,0x73a9873625140,0x73a9873265410,0x77a9873216540,0x74a9867215430,0x74a9862714530,0x74a9862174350,0x74a9687215430,0x74a9682714530,0x74a9682174350,0x74a6987215430,0x74a6982714530,0x74a6982174350,0x746a987215430,0x746a982714530,0x746a982174350]⟩) (.leaf ⟨[22,35,69,137,266,524,1008,1041],0xb3a291182475c6b85ca4934578728569516789608793bacabc,[0x15c69a87453120,0x16e6a978451320,0x15c6a984753210,0x16e69a74851230,0x16c6a948752310,0x16c69a47852130,0x16e685a7943021,0x16e658a9743201]⟩)) (.leaf ⟨[11,44,50,81,133,326,1944],0xb4a09a8c726345152348c7493a8275c5187b60587969ababc,[0x115a9873165420,0x116a9687154320,0x117a7986154320,0x118a8973165420,0x1177a986154320,0x1188a973165420]⟩)) (.node (.leaf ⟨[19,37,73,270,642,1520],0xb2a391a8cc716285494673856cb42578ca6178a5068793b9abc,[0xc2a4987635210,0xc2a4986732510,0xc3a4986371520,0xc3a4983675120,0xc4a3298765410,0xc562a98754310,0xc693a87654210,0xc693a86752410]⟩) (.leaf ⟨[35,69,137,273,518,1048,2016],0xb8a793897c6a51435ab2365875236c8794157698b60784ca9abc,[0x13aa9876352140,0x13aa9786325140,0x13aa9873652410,0x13aa9783625410,0x13a9a638714520,0x13a9a637814250,0x13a9a368741520,0x13a9a367841250]⟩))))

def rowsTree : BTree Row :=
  .node (.node (.node (.node (subTree_0) (subTree_8)) (.node (subTree_4) (subTree_12))) (.node (.node (subTree_2) (subTree_10)) (.node (subTree_6) (subTree_14)))) (.node (.node (.node (subTree_1) (subTree_9)) (.node (subTree_5) (subTree_13))) (.node (.node (subTree_3) (subTree_11)) (.node (subTree_7) (subTree_15))))




private theorem checkRange_add {tree : BTree Row} {s s2 a b c : Nat}
    (hs : s + a = s2) (hc : a + b = c)
    (ha : checkRange tree s a = true) (hb : checkRange tree s2 b = true) :
    checkRange tree s c = true := by
  subst hs; subst hc
  induction a generalizing s with
  | zero => rw [Nat.zero_add]; simpa using hb
  | succ a ih =>
    rw [Nat.succ_add]; simp only [checkRange, Bool.and_eq_true] at ha ⊢
    exact ⟨ha.1, ih ha.2 (by rwa [show s + 1 + a = s + (a + 1) by omega])⟩

set_option maxHeartbeats 128000000 in
private def all_rows_checked_wrap : PLift (∀ idx < rowsCount, checkIdx rowsTree idx = true) := PLift.up (by
  have checked_part_0_a : checkRange rowsTree 0 8 = true := by decide +kernel
  have checked_part_0_b : checkRange rowsTree 8 8 = true := by decide +kernel
  have checked_part_0 : checkRange rowsTree 0 16 = true := checkRange_add rfl rfl checked_part_0_a checked_part_0_b
  have checked_part_1_a : checkRange rowsTree 16 8 = true := by decide +kernel
  have checked_part_1_b : checkRange rowsTree 24 8 = true := by decide +kernel
  have checked_part_1 : checkRange rowsTree 16 16 = true := checkRange_add rfl rfl checked_part_1_a checked_part_1_b
  have checked_part_2_a : checkRange rowsTree 32 8 = true := by decide +kernel
  have checked_part_2_b : checkRange rowsTree 40 8 = true := by decide +kernel
  have checked_part_2 : checkRange rowsTree 32 16 = true := checkRange_add rfl rfl checked_part_2_a checked_part_2_b
  have checked_part_3_a : checkRange rowsTree 48 8 = true := by decide +kernel
  have checked_part_3_b : checkRange rowsTree 56 8 = true := by decide +kernel
  have checked_part_3 : checkRange rowsTree 48 16 = true := checkRange_add rfl rfl checked_part_3_a checked_part_3_b
  have checked_part_4 : checkRange rowsTree 64 16 = true := by decide +kernel
  have checked_part_5 : checkRange rowsTree 80 16 = true := by decide +kernel
  have checked_part_6 : checkRange rowsTree 96 16 = true := by decide +kernel
  have checked_part_7 : checkRange rowsTree 112 16 = true := by decide +kernel
  have checked_part_8 : checkRange rowsTree 128 16 = true := by decide +kernel
  have checked_part_9 : checkRange rowsTree 144 16 = true := by decide +kernel
  have checked_part_10 : checkRange rowsTree 160 16 = true := by decide +kernel
  have checked_part_11 : checkRange rowsTree 176 16 = true := by decide +kernel
  have checked_part_12 : checkRange rowsTree 192 16 = true := by decide +kernel
  have checked_part_13 : checkRange rowsTree 208 16 = true := by decide +kernel
  have checked_part_14 : checkRange rowsTree 224 16 = true := by decide +kernel
  have checked_part_15 : checkRange rowsTree 240 16 = true := by decide +kernel
  have checked_part_16 : checkRange rowsTree 256 16 = true := by decide +kernel
  have checked_part_17 : checkRange rowsTree 272 16 = true := by decide +kernel
  have checked_part_18 : checkRange rowsTree 288 16 = true := by decide +kernel
  have checked_part_19 : checkRange rowsTree 304 16 = true := by decide +kernel
  have checked_part_20 : checkRange rowsTree 320 16 = true := by decide +kernel
  have checked_part_21 : checkRange rowsTree 336 16 = true := by decide +kernel
  have checked_part_22 : checkRange rowsTree 352 16 = true := by decide +kernel
  have checked_part_23 : checkRange rowsTree 368 15 = true := by decide +kernel
  intro idx hidx
  change idx < 383 at hidx
  by_cases h_0_12 : idx < 192
  ·
    by_cases h_0_6 : idx < 96
    ·
      by_cases h_0_3 : idx < 48
      ·
        by_cases h_0_1 : idx < 16
        ·
          exact checkRange_mem checked_part_0 (by omega) (by omega)
        ·
          by_cases h_1_2 : idx < 32
          ·
            exact checkRange_mem checked_part_1 (by omega) (by omega)
          ·
            exact checkRange_mem checked_part_2 (by omega) (by omega)
      ·
        by_cases h_3_4 : idx < 64
        ·
          exact checkRange_mem checked_part_3 (by omega) (by omega)
        ·
          by_cases h_4_5 : idx < 80
          ·
            exact checkRange_mem checked_part_4 (by omega) (by omega)
          ·
            exact checkRange_mem checked_part_5 (by omega) (by omega)
    ·
      by_cases h_6_9 : idx < 144
      ·
        by_cases h_6_7 : idx < 112
        ·
          exact checkRange_mem checked_part_6 (by omega) (by omega)
        ·
          by_cases h_7_8 : idx < 128
          ·
            exact checkRange_mem checked_part_7 (by omega) (by omega)
          ·
            exact checkRange_mem checked_part_8 (by omega) (by omega)
      ·
        by_cases h_9_10 : idx < 160
        ·
          exact checkRange_mem checked_part_9 (by omega) (by omega)
        ·
          by_cases h_10_11 : idx < 176
          ·
            exact checkRange_mem checked_part_10 (by omega) (by omega)
          ·
            exact checkRange_mem checked_part_11 (by omega) (by omega)
  ·
    by_cases h_12_18 : idx < 288
    ·
      by_cases h_12_15 : idx < 240
      ·
        by_cases h_12_13 : idx < 208
        ·
          exact checkRange_mem checked_part_12 (by omega) (by omega)
        ·
          by_cases h_13_14 : idx < 224
          ·
            exact checkRange_mem checked_part_13 (by omega) (by omega)
          ·
            exact checkRange_mem checked_part_14 (by omega) (by omega)
      ·
        by_cases h_15_16 : idx < 256
        ·
          exact checkRange_mem checked_part_15 (by omega) (by omega)
        ·
          by_cases h_16_17 : idx < 272
          ·
            exact checkRange_mem checked_part_16 (by omega) (by omega)
          ·
            exact checkRange_mem checked_part_17 (by omega) (by omega)
    ·
      by_cases h_18_21 : idx < 336
      ·
        by_cases h_18_19 : idx < 304
        ·
          exact checkRange_mem checked_part_18 (by omega) (by omega)
        ·
          by_cases h_19_20 : idx < 320
          ·
            exact checkRange_mem checked_part_19 (by omega) (by omega)
          ·
            exact checkRange_mem checked_part_20 (by omega) (by omega)
      ·
        by_cases h_21_22 : idx < 352
        ·
          exact checkRange_mem checked_part_21 (by omega) (by omega)
        ·
          by_cases h_22_23 : idx < 368
          ·
            exact checkRange_mem checked_part_22 (by omega) (by omega)
          ·
            exact checkRange_mem checked_part_23 (by omega) (by omega)
)
private theorem all_rows_checked : ∀ idx < rowsCount, checkIdx rowsTree idx = true := all_rows_checked_wrap.down


private theorem init_row_6 : (rowsTree.get? 0).map Row.blocks = some [63] := by decide
private theorem init_row_7 : (rowsTree.get? 1).map Row.blocks = some [127] := by decide
private theorem init_row_8 : (rowsTree.get? 2).map Row.blocks = some [255] := by decide

private theorem no_nine_block_w11 (L : Finset (Finset (Fin 13)))
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hL3 : 3 ≤ (L.filter fun b => 3 ≤ b.card).card)
    (hw11 : ((L.filter fun b => 3 ≤ b.card).biUnion id).card = 11)
    (b0 : Finset (Fin 13)) (hb0 : b0 ∈ L) (hb0_card : b0.card = 9) : False := by
  let L3 := L.filter (fun b => 3 ≤ b.card)
  let W := L3.biUnion id
  have hL3_card : 3 ≤ L3.card := hL3
  have hW_card : W.card = 11 := hw11
  have hb0_L3 : b0 ∈ L3 := Finset.mem_filter.mpr ⟨hb0, by omega⟩
  have hb0_sub : b0 ⊆ W := Finset.subset_biUnion_of_mem id hb0_L3
  have hrest_card : (W \ b0).card = 2 := by
    rw [card_sdiff_sub hb0_sub, hW_card, hb0_card]
  have h2 : 2 ≤ (L3.erase b0).card := by
    rw [Finset.card_erase_of_mem hb0_L3]; omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (L3.erase b0).card)
  have haL3 : a ∈ L3 := Finset.mem_of_mem_erase ha
  have hbL3 : b ∈ L3 := Finset.mem_of_mem_erase hb
  have ha_ne : a ≠ b0 := Finset.ne_of_mem_erase ha
  have hb_ne : b ≠ b0 := Finset.ne_of_mem_erase hb
  have ha_sub : a \ b0 ⊆ W \ b0 := Finset.sdiff_subset_sdiff (Finset.subset_biUnion_of_mem id haL3) Finset.Subset.rfl
  have hb_sub : b \ b0 ⊆ W \ b0 := Finset.sdiff_subset_sdiff (Finset.subset_biUnion_of_mem id hbL3) Finset.Subset.rfl
  have ha_sdiff : 2 ≤ (a \ b0).card := by
    have h1 := Finset.card_sdiff_add_card_inter a b0
    have h2' := hlin a (Finset.mem_filter.mp haL3).1 b0 hb0 ha_ne
    have h3' := (Finset.mem_filter.mp haL3).2
    omega
  have hb_sdiff : 2 ≤ (b \ b0).card := by
    have h1 := Finset.card_sdiff_add_card_inter b b0
    have h2' := hlin b (Finset.mem_filter.mp hbL3).1 b0 hb0 hb_ne
    have h3' := (Finset.mem_filter.mp hbL3).2
    omega
  have ha_eq : a \ b0 = W \ b0 := Finset.eq_of_subset_of_card_le ha_sub (by omega)
  have hb_eq : b \ b0 = W \ b0 := Finset.eq_of_subset_of_card_le hb_sub (by omega)
  have hsub_ab : W \ b0 ⊆ a ∩ b := by
    intro x hx
    have hxa : x ∈ a \ b0 := ha_eq.symm ▸ hx
    have hxb : x ∈ b \ b0 := hb_eq.symm ▸ hx
    exact Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hxa).1, (Finset.mem_sdiff.mp hxb).1⟩
  have hle : 2 ≤ (a ∩ b).card := hrest_card ▸ Finset.card_le_card hsub_ab
  have hlin_ab := hlin a (Finset.mem_filter.mp haL3).1 b (Finset.mem_filter.mp hbL3).1 hab
  omega

private theorem other_block_le_six (W b0 a : Finset (Fin 13))
    (hW : W.card = 11) (hb0W : b0 ⊆ W) (haW : a ⊆ W)
    (hb06 : 6 ≤ b0.card) (hinter : (a ∩ b0).card ≤ 1) : a.card ≤ 6 := by
  have hsub : a \ b0 ⊆ W \ b0 := Finset.sdiff_subset_sdiff haW Finset.Subset.rfl
  have h1 : (a \ b0).card ≤ (W \ b0).card := Finset.card_le_card hsub
  have h2 : (W \ b0).card = 11 - b0.card := by rw [card_sdiff_sub hb0W, hW]
  have h3 := Finset.card_sdiff_add_card_inter a b0
  omega

theorem solve_H3 : OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H3 := by
  intro L hsize hlin _hcov _hcore _h14 hL3 hle9 _h3meet hw11 h6
  let L3 := L.filter (fun b => 3 ≤ b.card)
  let W := L3.biUnion id
  have hL3_card : 3 ≤ L3.card := hL3
  have hW_card : W.card = 11 := hw11
  have hL3_ne : L3.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨bmax, hbmax_L3, hbmax_ge⟩ := Finset.exists_max_image L3 Finset.card hL3_ne
  have hbmax_L : bmax ∈ L := (Finset.mem_filter.mp hbmax_L3).1
  obtain ⟨b6, hb6_L, hb6_card⟩ := h6
  have hb6_L3 : b6 ∈ L3 := Finset.mem_filter.mpr ⟨hb6_L, by omega⟩
  have h6_le : 6 ≤ bmax.card := le_trans hb6_card (hbmax_ge b6 hb6_L3)
  have hle_9 : bmax.card ≤ 9 := hle9 bmax hbmax_L
  have hne_9 : bmax.card ≠ 9 := fun h9 => no_nine_block_w11 L hlin hL3 hw11 bmax hbmax_L h9
  have hmax_all : ∀ b ∈ L3, b.card ≤ bmax.card := fun b hb => hbmax_ge b hb
  have hbmax_sub : bmax ⊆ W := Finset.subset_biUnion_of_mem id hbmax_L3
  obtain ⟨e, heW, heb⟩ := relabel_support_and_block W bmax hbmax_sub (by omega : W.card ≤ 11)
  refine OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H1_R1.pullback_coloring L e ?_
  let L' := L.image (Finset.map e.toEmbedding)
  let J := L'.filter (fun b => 3 ≤ b.card)
  let b0 := bmax.map e.toEmbedding
  have hb0_J : b0 ∈ J := Finset.mem_filter.mpr
    ⟨Finset.mem_image.mpr ⟨bmax, hbmax_L, rfl⟩, by simp only [b0, Finset.card_map]; omega⟩
  have hb0_card : b0.card = bmax.card := Finset.card_map _
  have hL'_lin : ∀ a ∈ L', ∀ b ∈ L', a ≠ b → (a ∩ b).card ≤ 1 := by
    intro a ha b hb hne
    obtain ⟨a₀, ha₀, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨b₀, hb₀, rfl⟩ := Finset.mem_image.mp hb
    have hne₀ : a₀ ≠ b₀ := fun h => hne (by subst h; rfl)
    rw [← Finset.map_inter, Finset.card_map]
    exact hlin a₀ ha₀ b₀ hb₀ hne₀
  have hL'_size : ∀ a ∈ L', 2 ≤ a.card := by
    intro a ha
    obtain ⟨a₀, ha₀, rfl⟩ := Finset.mem_image.mp ha
    simpa using hsize a₀ ha₀
  have hJ_large : ∀ b ∈ J, 3 ≤ b.card := fun b hb => (Finset.mem_filter.mp hb).2
  have hJ_lin : ∀ a ∈ J, ∀ b ∈ J, a ≠ b → (a ∩ b).card ≤ 1 :=
    fun a ha b hb hne => hL'_lin a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1 hne
  have hJ_dom : ∀ b ∈ J, ∀ x ∈ b, x.val < 11 := by
    intro b hb x hx
    obtain ⟨hbL', hb3⟩ := Finset.mem_filter.mp hb
    obtain ⟨b₀, hb₀, rfl⟩ := Finset.mem_image.mp hbL'
    obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_map.mp hx
    have hb₀3 : 3 ≤ b₀.card := by simpa using hb3
    have hx₀W : x₀ ∈ W := Finset.mem_biUnion.mpr ⟨b₀, Finset.mem_filter.mpr ⟨hb₀, hb₀3⟩, hx₀⟩
    exact heW x₀ hx₀W
  have hJ_ge : ∀ B ∈ J \ {b0}, ∀ U ∈ ({b0} : Finset (Finset (Fin 13))), B.card ≤ U.card := by
    intro B hB U hU
    rw [Finset.mem_singleton.mp hU, hb0_card]
    obtain ⟨hBL', hB3⟩ := Finset.mem_filter.mp (Finset.mem_sdiff.mp hB).1
    obtain ⟨B₀, hB₀, rfl⟩ := Finset.mem_image.mp hBL'
    rw [Finset.card_map]
    exact hmax_all B₀ (Finset.mem_filter.mpr ⟨hB₀, by simpa using hB3⟩)
  have hJ_max6 : ∀ B ∈ J \ {b0}, B.card ≤ 6 := by
    intro B hB
    have hBJ : B ∈ J := (Finset.mem_sdiff.mp hB).1
    have hBne : B ≠ b0 := by simpa using (Finset.mem_sdiff.mp hB).2
    obtain ⟨hBL', hB3⟩ := Finset.mem_filter.mp hBJ
    obtain ⟨B₀, hB₀, rfl⟩ := Finset.mem_image.mp hBL'
    have hB₀_L3 : B₀ ∈ L3 := Finset.mem_filter.mpr ⟨hB₀, by simpa using hB3⟩
    have hB₀_ne : B₀ ≠ bmax := fun h => hBne (by subst h; rfl)
    rw [Finset.card_map]
    exact other_block_le_six W bmax B₀ hw11 hbmax_sub (Finset.subset_biUnion_of_mem id hB₀_L3)
      h6_le (hlin B₀ hB₀ bmax hbmax_L hB₀_ne)
  have hb0_eq_prefix : b0 = Finset.univ.filter (fun x : Fin 13 => x.val < bmax.card) := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_map.mp hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, heb x₀ hx₀⟩
    · rw [hb0_card, card_prefix_eq bmax.card (by omega)]
  have hreach : ∃ (idx : Nat) (_ : idx < rowsCount) (row : Row) (_ : rowsTree.get? idx = some row)
      (g : Fin 13 ≃ Fin 13), stateOf13 row.blocks = J.image (Finset.map g.toEmbedding) := by
    have hcase : bmax.card = 6 ∨ bmax.card = 7 ∨ bmax.card = 8 := by omega
    rcases hcase with h6c | h7c | h8c
    · have hst : stateOf13 [63] = {b0} := by
        have hd : decode13 63 = b0 := by
          rw [hb0_eq_prefix, h6c]; ext x
          simp only [decode13, Finset.mem_filter, Finset.mem_univ, true_and]; fin_cases x <;> decide
        simp [stateOf13, hd]
      obtain ⟨idx, hidx, row, hget, g, _, hsg⟩ :=
        reaches_descending_from_seed (by decide : 0 < rowsCount) init_row_6 all_rows_checked
          J {b0} (Finset.singleton_subset_iff.mpr hb0_J) hst hJ_ge hJ_large hJ_max6 hJ_dom hJ_lin
      exact ⟨idx, hidx, row, hget, g, hsg⟩
    · have hst : stateOf13 [127] = {b0} := by
        have hd : decode13 127 = b0 := by
          rw [hb0_eq_prefix, h7c]; ext x
          simp only [decode13, Finset.mem_filter, Finset.mem_univ, true_and]; fin_cases x <;> decide
        simp [stateOf13, hd]
      obtain ⟨idx, hidx, row, hget, g, _, hsg⟩ :=
        reaches_descending_from_seed (by decide : 1 < rowsCount) init_row_7 all_rows_checked
          J {b0} (Finset.singleton_subset_iff.mpr hb0_J) hst hJ_ge hJ_large hJ_max6 hJ_dom hJ_lin
      exact ⟨idx, hidx, row, hget, g, hsg⟩
    · have hst : stateOf13 [255] = {b0} := by
        have hd : decode13 255 = b0 := by
          rw [hb0_eq_prefix, h8c]; ext x
          simp only [decode13, Finset.mem_filter, Finset.mem_univ, true_and]; fin_cases x <;> decide
        simp [stateOf13, hd]
      obtain ⟨idx, hidx, row, hget, g, _, hsg⟩ :=
        reaches_descending_from_seed (by decide : 2 < rowsCount) init_row_8 all_rows_checked
          J {b0} (Finset.singleton_subset_iff.mpr hb0_J) hst hJ_ge hJ_large hJ_max6 hJ_dom hJ_lin
      exact ⟨idx, hidx, row, hget, g, hsg⟩
  obtain ⟨idx, hidx, row, hget, g, hstate⟩ := hreach
  obtain ⟨c, hc⟩ := row_colored all_rows_checked hidx hget
  refine ⟨fun A => c (A.val.map g.toEmbedding), ?_⟩
  intro A B hne hmeet
  have hA_elig : eligible13 (stateOf13 row.blocks) (A.val.map g.toEmbedding) := by
    rw [hstate]
    by_cases hA3 : 3 ≤ A.val.card
    · exact Or.inl (Finset.mem_image.mpr ⟨A.val, Finset.mem_filter.mpr ⟨A.property, hA3⟩, rfl⟩)
    · have hA2 : A.val.card = 2 := by have := hL'_size A.val A.property; omega
      refine Or.inr ⟨by simpa using hA2, ?_⟩
      intro U hU
      obtain ⟨V, hV, rfl⟩ := Finset.mem_image.mp hU
      have hVL' : V ∈ L' := (Finset.mem_filter.mp hV).1
      have hV3 : 3 ≤ V.card := (Finset.mem_filter.mp hV).2
      have hAV : A.val ≠ V := fun h => by rw [h] at hA2; omega
      rw [← Finset.map_inter, Finset.card_map]
      exact hL'_lin A.val A.property V hVL' hAV
  have hB_elig : eligible13 (stateOf13 row.blocks) (B.val.map g.toEmbedding) := by
    rw [hstate]
    by_cases hB3 : 3 ≤ B.val.card
    · exact Or.inl (Finset.mem_image.mpr ⟨B.val, Finset.mem_filter.mpr ⟨B.property, hB3⟩, rfl⟩)
    · have hB2 : B.val.card = 2 := by have := hL'_size B.val B.property; omega
      refine Or.inr ⟨by simpa using hB2, ?_⟩
      intro U hU
      obtain ⟨V, hV, rfl⟩ := Finset.mem_image.mp hU
      have hVL' : V ∈ L' := (Finset.mem_filter.mp hV).1
      have hV3 : 3 ≤ V.card := (Finset.mem_filter.mp hV).2
      have hBV : B.val ≠ V := fun h => by rw [h] at hB2; omega
      rw [← Finset.map_inter, Finset.card_map]
      exact hL'_lin B.val B.property V hVL' hBV
  have hne_map : A.val.map g.toEmbedding ≠ B.val.map g.toEmbedding := fun h =>
    hne (Subtype.ext (Finset.map_injective g.toEmbedding h))
  have hmeet_map : (A.val.map g.toEmbedding ∩ B.val.map g.toEmbedding).Nonempty := by
    rw [← Finset.map_inter]; exact hmeet.map
  exact hc _ _ hA_elig hB_elig hne_map hmeet_map


end E19Cert13_H3_w11_b6

open E19Cert13_H3_w11_b6 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H3 := solve_H3
