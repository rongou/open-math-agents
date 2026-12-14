import OMAReductions.R_arxiv_2607_23004_R1_H4_R1
import Mathlib

/-!
# Proof of `arxiv-2607.23004.R1.H4.R1.H1`

For every arithmetic-progression-intersecting family `A` of subsets of `{1, ..., 13}`
whose members all have cardinality at least `4`, we have `A.card ≤ 79`.

The proof combines:
1. A pairwise-disjoint non-AP triple claim map (`240` weighted non-AP triples):
   every crooked member claims all its non-AP triples whose minimal AP hull is not contained
   in it, while every AP member of size `≥ 4` claims the non-AP triples whose minimal AP hull
   equals it.
2. `338` small independent sets of the AP-intersection compatibility graph (each of size `≤ 12`,
   packed as base-16 `Nat` words).
3. An exact integer dual LP certificate with denominator `D = 60` and total weight `4796 ≤ 4799`,
   verified by a depth-13 pruned binary tree over all `2^13 = 8192` subsets via `decide +kernel`.
-/

namespace OMA.P_arxiv_2607_23004_R1_H4_R1_H1

open Finset OMA.S_arxiv_2607_23004

/-! ## Part 1: Kernel-computable certificate and verifier (GMP-native arithmetic) -/

private def pow2Small : Nat → Nat
  | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 8 | 4 => 16 | 5 => 32 | 6 => 64
  | 7 => 128 | 8 => 256 | 9 => 512 | 10 => 1024 | 11 => 2048 | 12 => 4096 | _ => 8192

private def hasBit (m i : Nat) : Bool :=
  (m / pow2Small i) % 2 == 1

private def interIsAPGo : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _, state, _, _ => state != 0
  | k + 1, i, u, v, state, last, d =>
    if u == 0 || v == 0 then state != 0
    else if u % 2 == 1 && v % 2 == 1 then
      if state == 0 then interIsAPGo k (i + 1) (u / 2) (v / 2) 1 i 0
      else if state == 1 then interIsAPGo k (i + 1) (u / 2) (v / 2) 2 i (i - last)
      else if i - last == d then interIsAPGo k (i + 1) (u / 2) (v / 2) 2 i d
      else false
    else interIsAPGo k (i + 1) (u / 2) (v / 2) state last d

private def interIsAP (u v : Nat) : Bool := interIsAPGo 13 0 u v 0 0 0

private def isAPMask (m : Nat) : Bool := interIsAP m m

private def allHullInGo : Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _, _ => true
  | fuel + 1, m, x, c, d =>
    if x > c then true
    else if hasBit m x then allHullInGo fuel m (x + d) c d
    else false

private def triplesC_0 : List Nat := []
private def triplesC_1 : List Nat := []
private def triplesC_2 : List Nat := []
private def triplesC_3 : List Nat := []
private def triplesC_4 : List Nat := [0x3001f1410, 0x2601f1430, 0x1c01e1431, 0x801e1421]
private def triplesC_5 : List Nat := [0x2803e1541, 0x2003f1540, 0x1e03f1510, 0x1e03f1520, 0x1c03f1530, 0x1c03c1532, 0x1803e1521]
private def triplesC_6 : List Nat := [0x2807c1652, 0x2607f1610, 0x2607e1641, 0x2407e1621, 0x1e07c1632, 0x1c07f1650, 0x1c07e1631, 0x1c0781653, 0x1a0552640, 0x1a0781643, 0x120552620, 0x1207e1651]
private def triplesC_7 : List Nat := [0x300fe1721, 0x2c0f81763, 0x2a0fc1742, 0x240f81743, 0x240f01754, 0x1e0ff1740, 0x1e0fe1761, 0x1e0fc1762, 0x1c0aa2751, 0x1a0ff1730, 0x180ff1750, 0x180ff1760, 0x180fc1752, 0x120fc1732, 0x100ff1710, 0x100aa2731, 0xc0ff1720, 0x40f01764]
private def triplesC_8 : List Nat := [0x301f01874, 0x2e1f01854, 0x281552860, 0x261fc1872, 0x261f81873, 0x261e01875, 0x241f81863, 0x201552820, 0x201fe1871, 0x201fc1832, 0x1e1542842, 0x1c1ff1830, 0x1c1ff1870, 0x1a1fe1821, 0x1a1f81853, 0x1a1e01865, 0x181ff1850, 0x161ff1810, 0x161fe1831, 0x141f81843, 0x121fe1851, 0x101fe1861, 0x101542862, 0x81fe1841]
private def triplesC_9 : List Nat := [0x363e01985, 0x303f81983, 0x2e3f01984, 0x2a3f01954, 0x263fc1952, 0x243ff1970, 0x242aa2931, 0x223ff1910, 0x223fe1921, 0x203e01965, 0x1e3ff1920, 0x1e3fe1941, 0x1e3f81943, 0x1a2aa2971, 0x183fe1981, 0x183fc1932, 0x182a82953, 0x163ff1950, 0x162a82973, 0x143f01964, 0x122493960, 0x123ff1980, 0x123fe1961, 0x123fc1982, 0x123f01974, 0x103fc1972, 0xe3fc1942, 0xc3ff1940, 0xc3fc1962, 0xa2493930, 0x83c01986]
private def triplesC_10_0 : List Nat := [0x307c01a96, 0x2e5542a82, 0x2a7c01a76, 0x287e01a85, 0x265542a42, 0x267f81a93, 0x267f01a54, 0x1e7fc1a92, 0x1e7f81a83, 0x1e7f01a94, 0x1e7e01a65, 0x1e7e01a75, 0x1c5552a60, 0x1c5552a80, 0x1c7fe1a91, 0x1c7fc1a52, 0x1c7f81a43, 0x1c7f81a63, 0x1a7ff1a30, 0x1a7fe1a21, 0x1a7fe1a51, 0x1a7fc1a72, 0x1a7f81a73, 0x187ff1a70, 0x187fe1a61, 0x165552a20, 0x165552a40, 0x167ff1a90, 0x165502a84, 0x147fe1a31]
private def triplesC_10_1 : List Nat := [0xa7fe1a81, 0xa5502a64, 0xa7e01a95, 0xa7801a87, 0x87fc1a32, 0x67f81a53, 0x24923a41, 0x24923a71]
private def triplesC_10 : List Nat := triplesC_10_0 ++ triplesC_10_1
private def triplesC_11_0 : List Nat := [0x2afe01ba5, 0x2af801b87, 0x26ff01b64, 0x24fff1b50, 0x24aaa2b51, 0x24fe01b65, 0x24fc01b76, 0x22fff1b20, 0x22ff81ba3, 0x22ff01b84, 0x22fc01b86, 0x20ffc1ba2, 0x20aa82b53, 0x1eaaa2b71, 0x1eaaa2b91, 0x1eff81b43, 0x1eff01b74, 0x1ef801ba7, 0x1cfff1b30, 0x1cfff1b80, 0x1cffc1b42, 0x1affc1b62, 0x1afc01ba6, 0x18fff1b10, 0x18aaa2b31, 0x18ff81b63, 0x18ff81b83, 0x18fc01b96, 0x16fff1b60, 0x16ffe1b21]
private def triplesC_11_1 : List Nat := [0x16ffc1b92, 0x16ff01b54, 0x16ff01b94, 0x14fff1b70, 0x14fff1ba0, 0x14ffe1b41, 0x14ffc1b32, 0x14aa82b93, 0x12fff1b90, 0x12f001b98, 0x10fff1b40, 0x10ffe1b81, 0x10aa02b95, 0xeffe1ba1, 0xeffc1b72, 0xeff01ba4, 0xa9243b52, 0xaaa02b75, 0x2f001ba8]
private def triplesC_11 : List Nat := triplesC_11_0 ++ triplesC_11_1
private def triplesC_12_0 : List Nat := [0x2ffc01c76, 0x2bf801c97, 0x2bf001c98, 0x275552c20, 0x255552ca0, 0x255542c42, 0x25ff81c43, 0x25fc01cb6, 0x232493c30, 0x23ffe1c81, 0x235542ca2, 0x23ff01c74, 0x23f801c87, 0x21ffe1c21, 0x21ffe1c61, 0x215502c64, 0x1fffc1c32, 0x1f5542c82, 0x1fff81cb3, 0x1ffe01c75, 0x1ff001cb8, 0x1dffc1cb2, 0x1dff01c54, 0x1dfe01c95, 0x1dfe01cb5, 0x1bffc1c92, 0x1bfe01c85, 0x1bfe01ca5, 0x1bf801ca7, 0x191114c40]
private def triplesC_12_1 : List Nat := [0x19ff81c83, 0x19ff81ca3, 0x172493c90, 0x17ffe1c31, 0x17ff01c94, 0x17fe01c65, 0x151114c80, 0x15ffe1c51, 0x15ffe1c71, 0x15ffe1c91, 0x155542c62, 0x155502ca4, 0x15ff01cb4, 0x13fff1c50, 0x13ffe1ca1, 0x13ffc1c52, 0x11ffe1cb1, 0xffff1c10, 0xfff81c53, 0xfff81c73, 0xf5402ca6, 0xdfff1c70, 0xde001ca9, 0xb5402c86, 0xbf801cb7, 0x7ffe1c41, 0x3e001cb9]
private def triplesC_12 : List Nat := triplesC_12_0 ++ triplesC_12_1

private def triplesAt : Nat → List Nat
  | 0 => triplesC_0
  | 1 => triplesC_1
  | 2 => triplesC_2
  | 3 => triplesC_3
  | 4 => triplesC_4
  | 5 => triplesC_5
  | 6 => triplesC_6
  | 7 => triplesC_7
  | 8 => triplesC_8
  | 9 => triplesC_9
  | 10 => triplesC_10
  | 11 => triplesC_11
  | 12 => triplesC_12
  | _ => []

private def triplesBefore : Nat → List Nat
  | 0 => []
  | i + 1 => triplesBefore i ++ triplesAt i

private def isetsData_0 : List Nat := [0x55028a1150550003c1, 0x550154001e00d805c1, 0x2250a903480fe05a029109604a8a, 0x4445888c064230aa06, 0xa81502a214aa028501548, 0xc90641304912424909251, 0x492241304949212491, 0x490641292424909252, 0xfe05c0118203c01b00b81, 0xe205901fc0e400d4005c1, 0xe806c01e000fe074005c7, 0x11145441a2055028a0aa84547, 0x3a01b00cc03e000ac03e01b005c1, 0x7c02e81700b205882c10095049821cc, 0x3e01740b80590015803c01700b49, 0x70830434211e000787, 0xe00e00e806c031e000f0c, 0x854428a11502a70085501, 0x2290a902a40fe05602920a605243, 0x1fffb80222510680b04581d01, 0x15106881550a222aa14508a85, 0xf00f00740360170087401f00d806a03483, 0x202cea07401e00d4005600f805c8, 0x807403601700755015401, 0x622301908c2a8088c4]
private def isetsData_1 : List Nat := [0x924248920c82624884989, 0x30510388151f00d805c026213042, 0xe01087043221510687806, 0x2230a243fe18905482260ac04644, 0x8073841822a1130887801, 0x5412288a303fe151056023811908c43, 0x24889283fe19104a81a809504a41, 0x4a124889283fe14a058813809504a46, 0x41890c4462131046421a0e203f8074d, 0x1fffe026812c08e040e080e83, 0x7ffea414245602941490a4252094901, 0x52429054128492c112889244862414b, 0x3fff025524232109442509280d48, 0x3fff242521109458424a09280d45, 0x9a04c41ff0c2825512a085842a2148d402, 0x1fffc422a1114888c4429548a845122290548a, 0x3fff842921450a08649805c02709, 0x7ffe407103821c08e00ec8860c12606, 0xffff807803a01c40e10702212c09504383, 0x7fff501a04c42142489242920c902c3, 0x7fff809904c42601b00a27012c08e06, 0xfffd40a82511244494485120c905482341, 0x1580416207101c80d3e017001, 0x7fff025212889424a06444922290350, 0x4a0950454122891145542a214505541]
private def isetsData_2 : List Nat := [0x1190406903441a1f00e8003c3, 0x540a82511255023811508a44509448f, 0x7ffe1150868072844c2231112888c43, 0x1fc0b40581290894234200e42, 0xffff012c09484a225090234113085806c1, 0x7ffcba05c0270134041c20d105881c2, 0x155554122888a841c20a8a886, 0x2b00d803c01700b0403901680744, 0x3ff9a04982491240c4b021c10c41, 0x830a43121490623089843fe10e07081c4c, 0x24c0a6020d10588263e0170007c7, 0x1841424a10cf006a03481a113, 0x1d007803501a4008d00e803d1, 0x430610a9222910c883fe13209503144, 0x16027011c08c060f005c02d04, 0x126060330158064071fc0bc05d02e013809a02, 0x7fff901888a440c1848c22610b081c5, 0x15409a0450a28289841c20703, 0x211888c24609882c40fe04681c87, 0x700720350168089481fc0d203901583, 0x40a604700b7401f00d8069034200ac7, 0xf407202d00f8074001fc0ba05c02701349, 0x3c01b00b8003f81c807403301944, 0x1fffc06423111872031118844, 0x1fff92229109444a12418d50688254126028ca]
private def isetsData_3 : List Nat := [0x211888c2b00a303f81700b102348, 0xfffc08d1a08c444a215084622309180ac3, 0x49262910688264125920c8260922492, 0x7ffe148c48620b0250922a40d202d01, 0xfffc88a443203811b1112888c442a21304, 0x3ff929084a4245a809604a425082, 0x6407043121490905842c09602b00783, 0x7ffe418d01610a48451824c10e0838b, 0x1ffc93043820e1064830b421a04c0a4851428a, 0xfffe407043121490985092845420e10581, 0xfffe0c20e103881a40c4e046822c10e088, 0xffe50a1680b024a112a087042c2148d088, 0x2c11448924240c306123089841c9, 0x1608a244921228911482a0543, 0x1fff921488a0c49884c0a4241, 0x2a04d022c109600f005d02e01646, 0x24288c22610ff84382150e103886, 0x7ffea411308944492242ac04610b086, 0x3e01b00b804c101f00d806881641, 0x2a03141888aaa1450a2250520a82, 0xffff04342161070807041c20c9062830c9, 0x20d0f805c02c1130807803501a42, 0x2504a822a811505542a21450a0c1, 0x1482a40d00e10683424188d02e813403e01d0a, 0x1e00d40690022c03e01b005c2]
private def isetsData_4 : List Nat := [0x3c01a80d20049807c036017009d3, 0x22c0fe07403221908c810b805881, 0x1882a41421a1062580ac01e02, 0x3480fe05222908b404b025412847, 0x40d1068702341160870407c03a00d4c, 0x101a7403600f0003e01d006c1, 0xfffe443203811488983091844c2161038a, 0x2818a813ff913083840e1c08a84b, 0x700b0854421c080f06, 0xfffc24a123083809b120c9054823411303, 0x2aa14608b041c011c08d045821c1, 0x3fffc01c20b10460c22610b08381, 0xa845062230a423ff9460584262123090c6, 0x38038416208a283140aa04d02386, 0x7ffe48892845420a8c8825512a0914a, 0xc4162070070834419940aa047022c1150e, 0x3fffc80ac0524290824a115082c5, 0x7ffe11908a490948464216109882381, 0x113049811304981fc09881383, 0x2504a823410a882aa11c08a84343, 0x44c12607f034105d02e013809a04c42, 0x1884542221910a55023811601, 0x15106881640aa020b015803ca, 0x24a0d203f81680a5052429089481, 0x3fff884c226090e023111848c0c1]
private def isetsData_5 : List Nat := [0xd023ff9c08a845122850294143085812c2, 0x7011ffce04682303180a0e206901c83, 0xd083ff9c20a905182850294143085812c4, 0x1520a114489ffca142910a504aa25410e08543, 0x2851422a053ff942842a1aa0c5052825512a08543, 0x1d0078034101f00e803501a4f, 0x20d0e01680ac04e020f807401a82, 0xfffc2a20d103881540a5c08d045821c104, 0x1fffd01610a4844a124482a41, 0x3fe10a881c3900e8064432119042, 0x3fe10a881c3901a80c4462131046, 0xfffc30518243821910a88342c10e083143, 0x10457c02e01640055026811cd, 0x3fff218621150888c29811c08643, 0x7ffe9412a0854429214295048921484, 0x3fff2a08544292142d0262115086, 0xfffc86242920c80e2508a841c20b1050c5, 0x3fff28462821c10b08521c20a141, 0x12c0560103c81c40d205901c7c02f01700b40b, 0x210c8862430ff84e026811c021c1, 0x7ffe10ad02621150850a0a504a82345, 0x108a4451c406a03110550238c, 0x8523805806a0330187f03480e405a02b07, 0x20710348164071f80d0258126092841, 0x28c1421830a05842c11604b00785]
private def isetsData_6 : List Nat := [0xffff021910c2860630286a034118889441, 0xffff0070434211aa0d405a025812a09484, 0x94449224512189063409a02c03481940c4, 0x10a24a215105441550a282a81, 0xfffc311430a11504a0649882190e203905, 0x3fff484491131092848519104a81, 0x3411848924140c906423209901d2, 0x4546282aa851418a04541550a885143, 0x1083821c04e00ef0069034201, 0x3841a20b1038802a811c08b04545, 0xfffc90a41504a608a44512283140a89287, 0x3881540a2251045542a21490a295, 0x700b1054826410c502a813408e04544, 0xd00ca06493241908c824a4450621304982, 0x3403241520906823409a01d0078e, 0x7ffe50922468825412309124888a902, 0x70232115086840b401e00d406903444, 0x9c0211886241903f80e42, 0x1c08d0464230120f006a03483, 0xfffc429520a11448942852214a09504383, 0x1ffff00f005c02c81610b04429814a0a304381, 0xe040c1860a30310383c04, 0x481a40b203803a580ac01f00b805a02, 0x2c40e203f818a0c446210e80350e, 0x406a02cfe07503880e406a031080785]
private def isetsData_7 : List Nat := [0x55562a31412a08aa051422a0a885146, 0x2aab5048a22aa141454414508a81, 0xe40621190825112488644, 0x1e00b8058081f805d02e01344, 0x7fff028a1448a215102c48921482a42, 0x2aa145092845420a8889054822d2, 0x4a22450c422a915088a44462218aa08, 0x3440aa051115042aa1510a485146, 0x3f818a0c4862131027401a40d089, 0x3fff442a01c10d6404431d00c901, 0x1211888c14602a88a24502a8b, 0x3fff1c08704311c20c1860930441, 0xfffe0c186087041c20d0702303141860c3, 0x6443205812489182451224911488348, 0x7fff120a9044c224912256029211902, 0x12c060a304980c81620b0f005d02e01640b045, 0xfffca1150844a221902c7082a414a012c9, 0xfffc6061830a1844c215c20c125091848a, 0x3fff902c114489244605142895449a24510a88347, 0x2e81340412a05500e7401e00d204, 0xe086046822c111e00ba05c02c81620b08a, 0x924c905a04c22491148858225512889144, 0x1406550268115044620b101c5, 0x405931092820b0ff842c1a802b005c3, 0x223110c80e3881540a6051128843]
private def isetsData_8 : List Nat := [0x3fff9208984488c0a48522290341, 0x20b0e01640aa04d0215803c01706, 0x7ffe148942489129054815205602947, 0x3805a02b0138083f81d00c883448, 0x3fff1848a23808c4461230187103, 0x7ffe309144611188886442a21187106, 0x3fff1187013088c4415808e04641, 0xfffc461c02c815409a042b013808e04686, 0xd106807043221510960898449224512184, 0x1c0860630247201f00e806485, 0xffff041c20c9062830c021c10d085841c2, 0x2510aa85441550a8850614485183, 0x2d01580432213108c8453c001fc5, 0x560103881a40b2038f005c02d016049, 0x81640aa04d00e6c01e00ba05c02c816049, 0xe01680ac04e020f805d02e01680b205843, 0x1a04d01601a40ca062e813403e01d006c03441, 0x48a244520a8153140aa04d022a1144d, 0x1422911428a0549140aa04542, 0x1a02911482a40655026811501, 0x1601940c90640682c09600f02, 0xfffd0a1608a844c211a087042a2148e10c, 0x432119023411908583900fe06480d81, 0x2845222891428a05485142281542, 0xfffe12301504a4251844a224912189054b]
private def isetsData_9 : List Nat := [0x9844c0641310946813406120f006a03483, 0x3141888c1442a0e085542a20d109, 0x54415807f02890ba05c02c81620b049, 0xa24510a81504a512249114883441291282, 0x3e01700b405812c0407103480e42, 0x1f00b805a02c0207401e00d81, 0x55026811c08b0454101c80d405a01ce, 0x1fffc44423211456023811841, 0x108544292144d018504381e09, 0x201680b2058b4056010b078003c7, 0x622310380984495106881640aa0518c, 0x10587802e01604b0103c01707, 0x842b809a04b0238101e01, 0x1fffd08680b025212509148434216109484941, 0x7f03141890c44620b1027403220d102, 0xaa85141418a09502a0349a047022908341, 0x7fff408e04512283140a1c20c905485, 0x3821550a88344055022c11508a48, 0x1550a28510a8250525542a21450a0c50491486, 0x3c01a20d0468134021c20c905486, 0x10a28451c04aaa34118282a87, 0xfffe84262125090c48489484a124282944, 0x14607f02e0131047023211844, 0x208a8452228e806441a202a81344, 0xfc07a03900e806c0324190806a031812c4]
private def isetsData_10 : List Nat := [0x822ae0134044502a81344, 0x5806a033014581c041e00b805a02c88, 0x2891249864416209292448320988, 0x2303111848a8a0c5026811608a84, 0xc0360170070073841620a9052828c0fe03, 0x45460a2ea07401a80d0415102c81548, 0xc0360170070072e813405a01d007803601, 0x32035558a0c40cc2849421a10703, 0x3fff21150892a89504a224510a862225512888547, 0xaaac1c1510506281841c1, 0x640660314188892a89504a224510a81, 0x44462070137042aa1510a4851428306, 0x30895558624130e02521288940c4, 0x8a244519106a834412a895048a24485505, 0x3c01a80d0168042e816403e01d03, 0x3fff28854411908684262128e205, 0x6821c10aa8544292145011608a841c8, 0x3c01a80d0168042e813403a00f06, 0x8682c21602a0948493406120f006a03486, 0xfffd42291118852821c10a885242896205, 0x100d4d010347401e000e803c7, 0x102956010a47802c401c80ac2, 0x1a40c21610485812c05600f03, 0x8292148ffe62830490a445215206901581, 0x101a5a01d0078034101d00788]
private def isetsData_11 : List Nat := [0x448541484a3ff94844941a109884943, 0x80740360170073f01b00ba05c027013404, 0x3805803a01b00c7f03541a80bc05a027012c09504, 0xfffd422911448a145029428a11502a0543, 0x860a304ffe70230914486240e106483143, 0x211888c3ff9c086843221890c0c3, 0x3022c11508a0550261e00d405a05, 0x2488c033ff940c8462c412a09302, 0x3c01a10b08042c11604b015803c9, 0x55022a31508a145055508a845220b05, 0x108c4461ffcc0642311182703, 0xfe045822a31508a2450a282e806441a202, 0xfffe407043121490981890c44620b10381, 0xfffc982451068409904c4d0113049805c2, 0x2510a883440b20550116089805c1, 0x3140ca05502381150116089805c4, 0x7ffe2890c47009884c2260930187102, 0x4912188ffe481940c588123089842c1, 0x444a2070135441a205902a8146044c2, 0x2224ffe7023211888c24606044c2, 0x3fff09151124890c482a24882541, 0x7ffe10d016700ac05482a2150482583, 0x5209640b04512130892448a2418c902, 0x20590266c02e0138098101f00b81, 0x20590267401f00d8068101f00b85]
private def isetsData_12 : List Nat := [0x3051822c0520a8aaa1c10a883441, 0x2a20ff852429054128492c814482, 0x15018a0c4455048a24450aa82, 0xba04d010708344162070e803c01a10d047, 0x7ffe4488c1444a124c4832411a08983, 0xfffd4828c1424a115085520a1844c0a605, 0x22c0ff84b01a20d026092448a242e81700b205881, 0x2243111818b901580a4852229082, 0x700b01540a60509442aa15106881c43, 0x244294448a188454222911185508, 0xfffc90a407043606143091842c20e090c2, 0x1d007803409a020b403a00f03, 0x3a01b00780032815409a047022c1, 0x2026fe02e016809c001f00d805c3, 0x542289114855028c1448a2251095204, 0x100b4b0102c4161e00b8003c7, 0x1c04b0254128880aa051822c1, 0x700b0254127ff304870834416207102, 0x66032809c0213089807c036017009c1, 0x7ffe08a93048c20e088a245062811c1, 0x5211ffc93048c20e0d084c424312143, 0x7f03280d405a0270128403c01a80b44, 0xd10680b0452222aa944492245120c90543, 0x1fffe085442921430a09093449824510681342, 0x2c81540a22510a8828b044c02e03]
private def isetsData_13 : List Nat := [0x1c10c0c604b0223a00f006902, 0x3fff510a4850c140c846407201c2, 0x2a20d102aa1460542283111828c1, 0x1111884b809504a4251128184, 0x42311187102a802b011c1, 0x7fc2d01580a44521290287043120c81, 0xa445212818ffe52825410e085242892302, 0x4d01848c0541290947803501a40d082, 0x14847ff2c09602a0348193109484942460c0c2, 0x7ffea0284c4231c04b0252128881382, 0x302955584a4070e02541290940c2, 0x3fff482941421a10687042c20e01, 0x7ffea028c44432118e0252128894241]
private def isetsData : List Nat := isetsData_0 ++ isetsData_1 ++ isetsData_2 ++ isetsData_3 ++ isetsData_4 ++ isetsData_5 ++ isetsData_6 ++ isetsData_7 ++ isetsData_8 ++ isetsData_9 ++ isetsData_10 ++ isetsData_11 ++ isetsData_12 ++ isetsData_13

private def tripleWeightSumGo : List Nat → Nat → Nat
  | [], acc => acc
  | x :: xs, acc => tripleWeightSumGo xs (acc + x / 536870912)

private def isetWeightSumGo : List Nat → Nat → Nat
  | [], acc => acc
  | p :: ps, acc => isetWeightSumGo ps (acc + p % 64)

private def flattenOneGo : Nat → Nat → Nat → List Nat → List Nat
  | 0, _, _, acc => acc
  | fuel + 1, y, rest, acc =>
    if rest == 0 then acc
    else flattenOneGo fuel y (rest / 8192) ((rest % 8192 * 64 + y) :: acc)

private def flattenISGo : List Nat → List Nat → List Nat
  | [], acc => acc
  | p :: ps, acc => flattenISGo ps (flattenOneGo 12 (p % 64) (p / 64) acc)

private def splitBitGo (p2 : Nat) : List Nat → List Nat → List Nat → List Nat × List Nat
  | [], lo, hi => (lo, hi)
  | e :: es, lo, hi =>
    if (e / (64 * p2)) % 2 == 0 then splitBitGo p2 es (e :: lo) hi
    else splitBitGo p2 es lo (e :: hi)

private def sumEntryWeightsGo : List Nat → Nat → Nat
  | [], acc => acc
  | e :: es, acc => sumEntryWeightsGo es (acc + e % 64)

private def addCrookAt (m : Nat) : List Nat → Nat → Nat
  | [], acc => acc
  | x :: xs, acc =>
    if acc >= 60 then acc
    else
      let a := x % 16
      let b := (x / 16) % 16
      let hit :=
        if hasBit m a && hasBit m b then
          let c := (x / 256) % 16
          let d := (x / 4096) % 16
          !(allHullInGo 13 m (a + d) c d)
        else false
      addCrookAt m xs (if hit then acc + x / 536870912 else acc)

private def apClaimSumGo (m : Nat) : List Nat → Nat → Nat
  | [], acc => acc
  | x :: xs, acc =>
    let h := (x / 65536) % 8192
    apClaimSumGo m xs (if h == m then acc + x / 536870912 else acc)

private def checkTreeGo : Nat → Nat → Nat → Nat → Nat → List Nat → Bool
  | 0, _, m, cnt, acc, entries =>
    if cnt < 4 then true
    else if acc >= 60 then true
    else
      let iw := sumEntryWeightsGo entries 0
      if acc + iw >= 60 then true
      else if isAPMask m then
        apClaimSumGo m (triplesBefore 13) 0 + iw >= 60
      else false
  | rem + 1, i, m, cnt, acc, entries =>
    if acc >= 60 then true
    else if cnt + rem + 1 < 4 then true
    else
      let p2 := pow2Small i
      match splitBitGo p2 entries [] [] with
      | (lo, hi) =>
        if checkTreeGo rem (i + 1) m cnt acc lo then
          let m2 := m + p2
          let acc2 := if cnt >= 2 then addCrookAt m2 (triplesAt i) acc else acc
          checkTreeGo rem (i + 1) m2 (cnt + 1) acc2 hi
        else false

private def checkISPairGo : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | fuel + 1, u, rest =>
    if rest == 0 then true
    else
      let v := rest % 8192
      if u >= v || interIsAP u v then false
      else checkISPairGo fuel u (rest / 8192)

private def checkISGo : Nat → Nat → Bool
  | 0, rest => rest == 0
  | fuel + 1, rest =>
    if rest == 0 then true
    else
      let u := rest % 8192
      let next := rest / 8192
      if checkISPairGo fuel u next then checkISGo fuel next else false

private def checkAllIS : List Nat → Bool
  | [] => true
  | p :: ps => if checkISGo 12 (p / 64) then checkAllIS ps else false

private def checkTripleValidAt (c0 : Nat) (x : Nat) : Bool :=
  let a := x % 16
  let b := (x / 16) % 16
  let c := (x / 256) % 16
  let d := (x / 4096) % 16
  let h := (x / 65536) % 8192
  a < b && b < c && c == c0 && c < 13 &&
  d == Nat.gcd (b - a) (c - b) && d > 0 &&
  hasBit h a && hasBit h b && hasBit h c

private def checkTriplesAt : Nat → List Nat → Bool
  | _, [] => true
  | c0, x :: xs => if checkTripleValidAt c0 x then checkTriplesAt c0 xs else false

private def checkAllTriplesGo : Nat → Bool
  | 0 => true
  | i + 1 => if checkTriplesAt i (triplesAt i) then checkAllTriplesGo i else false

private theorem cert_budget :
    tripleWeightSumGo (triplesBefore 13) 0 + isetWeightSumGo isetsData 0 ≤ 4799 := by decide +kernel

private theorem cert_triples : checkAllTriplesGo 13 = true := by decide +kernel

private theorem cert_isets : checkAllIS isetsData = true := by decide +kernel

private theorem cert_tree : checkTreeGo 13 0 0 0 0 (flattenISGo isetsData []) = true := by decide +kernel

/-! ## Part 2: Bitmask representation of subsets of `{1, ..., 13}` -/

private lemma pow2Small_eq {i : ℕ} (hi : i < 13) : pow2Small i = 2 ^ i := by
  interval_cases i <;> rfl

private def toMask (S : Finset ℕ) : ℕ :=
  ∑ i ∈ Finset.range 13, if (i + 1) ∈ S then 2 ^ i else 0

private lemma sum_pow2_lt (k : ℕ) : ∑ j ∈ Finset.range k, 2 ^ j < 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ']
    omega

private lemma toMask_lt (S : Finset ℕ) : toMask S < 8192 := by
  calc
    toMask S ≤ ∑ i ∈ Finset.range 13, 2 ^ i :=
      Finset.sum_le_sum fun i _ => by split_ifs <;> simp
    _ < 2 ^ 13 := sum_pow2_lt 13

private lemma sum_bits_div_mod (f : ℕ → Bool) {i : ℕ} (hi : i < 13) :
    ((∑ j ∈ Finset.range 13, if f j then 2 ^ j else 0) / 2 ^ i) % 2 =
      if f i then 1 else 0 := by
  have hpart : Finset.range 13 = Finset.range i ∪ (insert i (Finset.Ico (i + 1) 13)) := by
    ext j
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert, Finset.mem_Ico]
    omega
  have hd1 : Disjoint (Finset.range i) (insert i (Finset.Ico (i + 1) 13)) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico] at hj1 hj2
    omega
  have hi_not : i ∉ Finset.Ico (i + 1) 13 := by simp
  rw [hpart, Finset.sum_union hd1, Finset.sum_insert hi_not]
  let lo := ∑ j ∈ Finset.range i, if f j then 2 ^ j else 0
  let hi_s := ∑ j ∈ Finset.Ico (i + 1) 13, if f j then 2 ^ j else 0
  have hlo_lt : lo < 2 ^ i :=
    lt_of_le_of_lt (Finset.sum_le_sum fun j _ => by split_ifs <;> simp) (sum_pow2_lt i)
  have hhi_dvd : 2 ^ (i + 1) ∣ hi_s := by
    refine Finset.dvd_sum fun j hj => ?_
    rw [Finset.mem_Ico] at hj
    split_ifs
    · exact Nat.pow_dvd_pow 2 hj.1
    · exact dvd_zero _
  obtain ⟨q, hq⟩ := hhi_dvd
  have h2i_pos : 0 < 2 ^ i := Nat.two_pow_pos i
  have hsum_eq : lo + ((if f i then 2 ^ i else 0) + hi_s) =
      lo + 2 ^ i * ((if f i then 1 else 0) + 2 * q) := by
    rw [hq, pow_succ]
    split_ifs <;> ring
  change (lo + ((if f i then 2 ^ i else 0) + hi_s)) / 2 ^ i % 2 = if f i then 1 else 0
  rw [hsum_eq, Nat.add_mul_div_left _ _ h2i_pos, Nat.div_eq_of_lt hlo_lt, zero_add]
  split_ifs <;> omega

private lemma hasBit_toMask (S : Finset ℕ) {i : ℕ} (hi : i < 13) :
    hasBit (toMask S) i = true ↔ (i + 1) ∈ S := by
  unfold hasBit toMask
  rw [pow2Small_eq hi]
  have h := sum_bits_div_mod (fun j => decide ((j + 1) ∈ S)) hi
  simp only [decide_eq_true_eq] at h
  rw [h]
  split_ifs with hm <;> simp [hm]

private lemma toMask_inj {S₁ S₂ : Finset ℕ}
    (h1 : S₁ ⊆ Finset.Icc 1 13) (h2 : S₂ ⊆ Finset.Icc 1 13) (heq : toMask S₁ = toMask S₂) :
    S₁ = S₂ := by
  ext x
  constructor <;> intro hx
  · have hmem := Finset.mem_Icc.mp (h1 hx)
    have hlt : x - 1 < 13 := by omega
    have hb : hasBit (toMask S₁) (x - 1) = true :=
      (hasBit_toMask S₁ hlt).mpr (by rwa [show x - 1 + 1 = x by omega])
    rw [heq, hasBit_toMask S₂ hlt, show x - 1 + 1 = x by omega] at hb
    exact hb
  · have hmem := Finset.mem_Icc.mp (h2 hx)
    have hlt : x - 1 < 13 := by omega
    have hb : hasBit (toMask S₂) (x - 1) = true :=
      (hasBit_toMask S₂ hlt).mpr (by rwa [show x - 1 + 1 = x by omega])
    rw [← heq, hasBit_toMask S₁ hlt, show x - 1 + 1 = x by omega] at hb
    exact hb

private lemma card_eq_bit_filter {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 13) :
    S.card = ((Finset.range 13).filter fun i => hasBit (toMask S) i = true).card := by
  refine Finset.card_bij (fun x _ => x - 1) ?_ ?_ ?_
  · intro x hx
    have hmem := Finset.mem_Icc.mp (hS hx)
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
    rw [hasBit_toMask S (by omega), show x - 1 + 1 = x by omega]
    exact hx
  · intro x₁ h₁ x₂ h₂ heq
    have hm1 := Finset.mem_Icc.mp (hS h₁)
    have hm2 := Finset.mem_Icc.mp (hS h₂)
    omega
  · intro i hi
    rw [Finset.mem_filter, Finset.mem_range] at hi
    exact ⟨i + 1, (hasBit_toMask S hi.1).mp hi.2, by omega⟩

private lemma hasBit_of_mod_eq {m₁ m₂ i j : ℕ} (hj : j < i) (hi : i ≤ 13)
    (hmod : m₁ % 2 ^ i = m₂) : hasBit m₂ j = hasBit m₁ j := by
  unfold hasBit
  rw [pow2Small_eq (by omega)]
  have h1 : m₂ / 2 ^ j % 2 = m₁ / 2 ^ j % 2 := by
    rw [← hmod]
    have hpow : 2 ^ i = 2 ^ j * 2 ^ (i - j) := by rw [← pow_add, Nat.add_sub_cancel' (by omega)]
    have h2 : 2 ∣ 2 ^ (i - j) := by
      have : 2 ^ (i - j) = 2 * 2 ^ (i - j - 1) := by
        rw [← pow_succ', show i - j - 1 + 1 = i - j by omega]
      exact ⟨2 ^ (i - j - 1), this⟩
    obtain ⟨t, ht⟩ := h2
    have hdecomp : m₁ = m₁ % 2 ^ i + 2 ^ j * (2 * (t * (m₁ / 2 ^ i))) := by
      calc
        m₁ = m₁ % 2 ^ i + 2 ^ i * (m₁ / 2 ^ i) := (Nat.mod_add_div m₁ (2 ^ i)).symm
        _ = m₁ % 2 ^ i + 2 ^ j * (2 * (t * (m₁ / 2 ^ i))) := by rw [hpow, ht]; ring
    have hpos : 0 < 2 ^ j := Nat.two_pow_pos j
    conv_rhs => rw [hdecomp]
    rw [Nat.add_mul_div_left _ _ hpos]
    omega
  simp [h1]

private lemma mod_pow2_succ (m i : ℕ) :
    m % 2 ^ (i + 1) = m % 2 ^ i + (m / 2 ^ i) % 2 * 2 ^ i := by
  rw [pow_succ, Nat.mod_mul]
  ring

/-! ## Part 3: Soundness of `interIsAP` and `isAPMask` -/

private lemma bit_div_pow2 (m i : ℕ) (hi : i < 13) :
    ((m / 2 ^ i) % 2 == 1) = hasBit m i := by
  unfold hasBit; rw [pow2Small_eq hi]

private lemma div_pow2_div2 (m i : ℕ) : (m / 2 ^ i) / 2 = m / 2 ^ (i + 1) := by
  rw [Nat.div_div_eq_div_mul, ← pow_succ]

private lemma interIsAPGo_comm : ∀ k i u v state last d,
    interIsAPGo k i u v state last d = interIsAPGo k i v u state last d := by
  intro k
  induction k with
  | zero => intro _ _ _ _ _ _; rfl
  | succ k ih =>
    intro i u v state last d
    simp only [interIsAPGo]
    rw [Bool.or_comm (u == 0) (v == 0), Bool.and_comm (u % 2 == 1) (v % 2 == 1)]
    by_cases h0 : ((v == 0) || (u == 0)) = true
    · rw [if_pos h0, if_pos h0]
    · rw [if_neg h0, if_neg h0]
      by_cases h1 : ((v % 2 == 1) && (u % 2 == 1)) = true
      · rw [if_pos h1, if_pos h1]
        by_cases hs0 : (state == 0) = true
        · rw [if_pos hs0, if_pos hs0]; exact ih _ _ _ _ _ _
        · rw [if_neg hs0, if_neg hs0]
          by_cases hs1 : (state == 1) = true
          · rw [if_pos hs1, if_pos hs1]; exact ih _ _ _ _ _ _
          · rw [if_neg hs1, if_neg hs1]
            by_cases hd : (i - last == d) = true
            · rw [if_pos hd, if_pos hd]; exact ih _ _ _ _ _ _
            · rw [if_neg hd, if_neg hd]
      · rw [if_neg h1, if_neg h1]; exact ih _ _ _ _ _ _

private lemma interIsAP_comm (u v : ℕ) : interIsAP u v = interIsAP v u :=
  interIsAPGo_comm 13 0 u v 0 0 0

private lemma interIsAPGo_of_isAP {m₁ m₂ a₀ d₀ len : ℕ}
    (hlen : 0 < len) (hd0 : 0 < d₀)
    (hspec : ∀ j < 13, (hasBit m₁ j = true ∧ hasBit m₂ j = true) ↔
      ∃ t < len, j = a₀ + t * d₀)
    (hbound : ∀ t < len, a₀ + t * d₀ < 13) :
    ∀ k i state last d, i + k = 13 →
      ((state = 0 ∧ ∀ t < len, i ≤ a₀ + t * d₀) ∨
       (state = 1 ∧ last = a₀ ∧ a₀ < i ∧ ∀ t < len, 1 ≤ t → i ≤ a₀ + t * d₀) ∨
       (state = 2 ∧ d = d₀ ∧ ∃ t0 < len, 1 ≤ t0 ∧ last = a₀ + t0 * d₀ ∧ last < i ∧
          ∀ t < len, t0 < t → i ≤ a₀ + t * d₀)) →
      interIsAPGo k i (m₁ / 2 ^ i) (m₂ / 2 ^ i) state last d = true := by
  intro k
  induction k with
  | zero =>
    intro i state last d hik hinv
    have hi13 : i = 13 := by omega
    subst hi13
    simp only [interIsAPGo]
    rcases hinv with ⟨rfl, hall⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
    · have h0 := hall 0 hlen
      have hb0 := hbound 0 hlen
      omega
    · rfl
    · rfl
  | succ k ih =>
    intro i state last d hik hinv
    have hi13 : i < 13 := by omega
    simp only [interIsAPGo]
    by_cases hzero : ((m₁ / 2 ^ i == 0) || (m₂ / 2 ^ i == 0)) = true
    · rw [if_pos hzero]
      rcases hinv with ⟨rfl, hall⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exfalso
        have h0 := hall 0 hlen
        have hb0 := hbound 0 hlen
        simp only [zero_mul, add_zero] at h0 hb0
        have hcb : hasBit m₁ a₀ = true ∧ hasBit m₂ a₀ = true :=
          (hspec a₀ hb0).mpr ⟨0, hlen, by simp⟩
        unfold hasBit at hcb
        rw [pow2Small_eq hb0] at hcb
        simp only [beq_iff_eq] at hcb
        have h1 : m₁ ≥ 2 ^ a₀ := by
          by_contra! hlt; rw [Nat.div_eq_of_lt hlt] at hcb; omega
        have h2 : m₂ ≥ 2 ^ a₀ := by
          by_contra! hlt; rw [Nat.div_eq_of_lt hlt] at hcb; omega
        have hpow : 2 ^ i ≤ 2 ^ a₀ := Nat.pow_le_pow_right (by omega) h0
        simp only [Bool.or_eq_true, beq_iff_eq] at hzero
        rcases hzero with hz | hz
        · have : m₁ < 2 ^ i := (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos i)).mp hz
          omega
        · have : m₂ < 2 ^ i := (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos i)).mp hz
          omega
      · rfl
      · rfl
    · rw [if_neg hzero, div_pow2_div2, div_pow2_div2]
      by_cases hboth : (m₁ / 2 ^ i) % 2 == 1 ∧ (m₂ / 2 ^ i) % 2 == 1
      · have hcond : (((m₁ / 2 ^ i) % 2 == 1) && ((m₂ / 2 ^ i) % 2 == 1)) = true := by
          simp [hboth.1, hboth.2]
        rw [if_pos hcond]
        have hcb : hasBit m₁ i = true ∧ hasBit m₂ i = true := by
          rw [← bit_div_pow2 m₁ i hi13, ← bit_div_pow2 m₂ i hi13]; exact hboth
        obtain ⟨t, ht, hit⟩ := (hspec i hi13).mp hcb
        rcases hinv with ⟨rfl, hall⟩ | ⟨rfl, hlast, hlt, hall⟩ | ⟨rfl, hd_eq, t0, ht0, ht01, hlast, hlt, hall⟩
        · simp only [beq_self_eq_true, ↓reduceIte]
          have ht0 : t = 0 := by
            by_contra hne
            have h0 := hall 0 hlen
            have ht1 : 1 ≤ t := Nat.pos_of_ne_zero hne
            have : a₀ < a₀ + t * d₀ := by nlinarith only [ht1, hd0]
            omega
          subst ht0
          have ha0 : a₀ = i := by omega
          refine ih (i + 1) 1 i 0 (by omega)
            (Or.inr (Or.inl ⟨rfl, ha0.symm, by omega, fun t' ht' h1 => ?_⟩))
          have : 1 * d₀ ≤ t' * d₀ := Nat.mul_le_mul_right d₀ h1
          omega
        · simp only [show (1 == 0) = false from rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
          have ht1 : t = 1 := by
            by_contra hne
            have hge1 : 1 ≤ t := by
              by_contra! hlt1
              have ht0 : t = 0 := by omega
              subst ht0
              simp only [zero_mul, add_zero] at hit
              omega
            have hge2 : 2 ≤ t := by omega
            have h1 := hall 1 (by omega) le_rfl
            have : a₀ + 1 * d₀ < a₀ + t * d₀ := by nlinarith only [hge2, hd0]
            omega
          subst ht1
          have hd_eq : i - last = d₀ := by omega
          refine ih (i + 1) 2 i (i - last) (by omega)
            (Or.inr (Or.inr ⟨rfl, hd_eq, 1, ht, le_rfl, by omega, by omega, fun t' ht' hgt => ?_⟩))
          have : 2 * d₀ ≤ t' * d₀ := Nat.mul_le_mul_right d₀ (by omega)
          omega
        · simp only [show (2 == 0) = false from rfl, show (2 == 1) = false from rfl,
            Bool.false_eq_true, ↓reduceIte]
          have htsucc : t = t0 + 1 := by
            have hgt : t0 < t := by
              by_contra! hle
              have : a₀ + t * d₀ ≤ a₀ + t0 * d₀ := by nlinarith only [hle, hd0]
              omega
            by_contra hne
            have hge : t0 + 2 ≤ t := by omega
            have hnext := hall (t0 + 1) (by omega) (by omega)
            have : a₀ + (t0 + 1) * d₀ < a₀ + t * d₀ := by nlinarith only [hge, hd0]
            omega
          subst htsucc
          have hdiff : (i - last == d) = true := by
            simp only [beq_iff_eq]; rw [hd_eq, hit, hlast, Nat.add_mul, one_mul]; omega
          rw [if_pos hdiff]
          refine ih (i + 1) 2 i d (by omega)
            (Or.inr (Or.inr ⟨rfl, hd_eq, t0 + 1, ht, by omega, hit, by omega, fun t' ht' hgt => ?_⟩))
          have : (t0 + 1) * d₀ + d₀ ≤ t' * d₀ := by nlinarith only [hgt, hd0]
          omega
      · have hcond : (((m₁ / 2 ^ i) % 2 == 1) && ((m₂ / 2 ^ i) % 2 == 1)) = false := by
          cases h1 : ((m₁ / 2 ^ i) % 2 == 1) <;> cases h2 : ((m₂ / 2 ^ i) % 2 == 1)
          · rfl
          · rfl
          · rfl
          · exact absurd ⟨h1, h2⟩ hboth
        rw [hcond, if_neg Bool.false_ne_true]
        have hnot_i : ∀ t < len, a₀ + t * d₀ ≠ i := by
          intro t ht heq
          have hcb := (hspec i hi13).mpr ⟨t, ht, heq.symm⟩
          rw [← bit_div_pow2 m₁ i hi13, ← bit_div_pow2 m₂ i hi13] at hcb
          exact hboth hcb
        refine ih (i + 1) state last d (by omega) ?_
        rcases hinv with ⟨rfl, hall⟩ | ⟨rfl, hlast, hlt, hall⟩ | ⟨rfl, rfl, t0, ht0, ht01, hlast, hlt, hall⟩
        · exact Or.inl ⟨rfl, fun t ht => by have := hall t ht; have := hnot_i t ht; omega⟩
        · exact Or.inr (Or.inl ⟨rfl, hlast, by omega,
            fun t ht h1 => by have := hall t ht h1; have := hnot_i t ht; omega⟩)
        · exact Or.inr (Or.inr ⟨rfl, rfl, t0, ht0, ht01, hlast, by omega,
            fun t ht hgt => by have := hall t ht hgt; have := hnot_i t ht; omega⟩)

private lemma interIsAP_of_isAP {S₁ S₂ : Finset ℕ}
    (h1 : S₁ ⊆ Finset.Icc 1 13) (_h2 : S₂ ⊆ Finset.Icc 1 13) (hap : IsAP (S₁ ∩ S₂)) :
    interIsAP (toMask S₁) (toMask S₂) = true := by
  obtain ⟨a, d, len, hlen, hd, hEq⟩ := hap
  have ha_mem : a ∈ S₁ ∩ S₂ := by
    rw [hEq, Finset.mem_image]; exact ⟨0, Finset.mem_range.mpr hlen, by simp⟩
  have ha_ge1 : 1 ≤ a := (Finset.mem_Icc.mp (h1 (Finset.mem_inter.mp ha_mem).1)).1
  have hbound : ∀ t < len, (a - 1) + t * d < 13 := by
    intro t ht
    have hm : a + t * d ∈ S₁ ∩ S₂ := by
      rw [hEq, Finset.mem_image]; exact ⟨t, Finset.mem_range.mpr ht, rfl⟩
    have hle13 := (Finset.mem_Icc.mp (h1 (Finset.mem_inter.mp hm).1)).2
    omega
  have hspec : ∀ j < 13, (hasBit (toMask S₁) j = true ∧ hasBit (toMask S₂) j = true) ↔
      ∃ t < len, j = (a - 1) + t * d := by
    intro j hj
    rw [hasBit_toMask S₁ hj, hasBit_toMask S₂ hj, ← Finset.mem_inter, hEq, Finset.mem_image]
    constructor
    · rintro ⟨t, ht, hjeq⟩; exact ⟨t, Finset.mem_range.mp ht, by omega⟩
    · rintro ⟨t, ht, hjeq⟩; exact ⟨t, Finset.mem_range.mpr ht, by omega⟩
  have h := interIsAPGo_of_isAP hlen hd hspec hbound
    13 0 0 0 0 rfl (Or.inl ⟨rfl, fun _ _ => Nat.zero_le _⟩)
  rw [pow_zero, Nat.div_one, Nat.div_one] at h
  exact h

private lemma interIsAPGo_self_step {m : ℕ} :
    ∀ k i state last d, i + k = 13 →
      interIsAPGo k i (m / 2 ^ i) (m / 2 ^ i) state last d = true →
      (state = 0 → ∀ j < i, hasBit m j = false) →
      (state = 1 → last < i ∧ hasBit m last = true ∧ ∀ j < i, hasBit m j = true → j = last) →
      (state = 2 → 0 < d ∧ last < i ∧ hasBit m last = true ∧
        (∀ x < i, hasBit m x = true → x ≤ last ∧ d ∣ (last - x)) ∧
        (∀ x y w, x ≤ w → w ≤ y → y < i → hasBit m x = true → hasBit m y = true → d ∣ (w - x) → hasBit m w = true)) →
      (state = 0 ∨ state = 1 ∨ state = 2) →
      ∃ q > 0,
        (∀ x y, x < y → y < 13 → hasBit m x = true → hasBit m y = true → q ∣ (y - x)) ∧
        (∀ x y w, x ≤ w → w ≤ y → y < 13 → hasBit m x = true → hasBit m y = true → q ∣ (w - x) → hasBit m w = true) := by
  intro k
  induction k with
  | zero =>
    intro i state last d hik hres h0 h1 h2 hst
    have hi13 : i = 13 := by omega
    subst hi13
    simp only [interIsAPGo] at hres
    rcases hst with rfl | rfl | rfl
    · simp at hres
    · obtain ⟨_, _, huniq⟩ := h1 rfl
      refine ⟨1, by omega, fun _ _ _ _ _ _ => one_dvd _, fun x y w hxw hwy hy hx hyb _ => ?_⟩
      have hx' := huniq x (by omega) hx
      have hy' := huniq y hy hyb
      have hwx : w = x := by omega
      rw [hwx]; exact hx
    · obtain ⟨hd, _, _, hdvd, hfill⟩ := h2 rfl
      refine ⟨d, hd, fun x y hxy hy hx hyb => ?_,
        fun x y w hxw hwy hy hx hyb hdw => hfill x y w hxw hwy hy hx hyb hdw⟩
      have hx' := hdvd x (by omega) hx
      have hy' := hdvd y hy hyb
      rw [show y - x = (last - x) - (last - y) by omega]
      exact Nat.dvd_sub hx'.2 hy'.2
  | succ k ih =>
    intro i state last d hik hres h0 h1 h2 hst
    have hi13 : i < 13 := by omega
    simp only [interIsAPGo] at hres
    by_cases hzero : ((m / 2 ^ i == 0) || (m / 2 ^ i == 0)) = true
    · rw [if_pos hzero] at hres
      have hno : ∀ j, i ≤ j → j < 13 → hasBit m j = false := by
        intro j hji hj13
        simp only [Bool.or_self, beq_iff_eq] at hzero
        have hmlt : m < 2 ^ i := (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos i)).mp hzero
        have hmlt' : m < 2 ^ j := lt_of_lt_of_le hmlt (Nat.pow_le_pow_right (by omega) hji)
        unfold hasBit; rw [pow2Small_eq hj13, Nat.div_eq_of_lt hmlt']; rfl
      rcases hst with rfl | rfl | rfl
      · simp at hres
      · obtain ⟨_, _, huniq⟩ := h1 rfl
        refine ⟨1, by omega, fun _ _ _ _ _ _ => one_dvd _, fun x y w hxw hwy hy hx hyb _ => ?_⟩
        have hxi : x < i := by by_contra! hge; exact Bool.false_ne_true ((hno x hge (by omega)).symm.trans hx)
        have hyi : y < i := by by_contra! hge; exact Bool.false_ne_true ((hno y hge hy).symm.trans hyb)
        have hx' := huniq x hxi hx
        have hy' := huniq y hyi hyb
        have hwx : w = x := by omega
        rw [hwx]; exact hx
      · obtain ⟨hd, _, _, hdvd, hfill⟩ := h2 rfl
        refine ⟨d, hd, fun x y hxy hy hx hyb => ?_, fun x y w hxw hwy hy hx hyb hdw => ?_⟩
        · have hxi : x < i := by by_contra! hge; exact Bool.false_ne_true ((hno x hge (by omega)).symm.trans hx)
          have hyi : y < i := by by_contra! hge; exact Bool.false_ne_true ((hno y hge hy).symm.trans hyb)
          have hx' := hdvd x hxi hx; have hy' := hdvd y hyi hyb
          rw [show y - x = (last - x) - (last - y) by omega]
          exact Nat.dvd_sub hx'.2 hy'.2
        · have hyi : y < i := by by_contra! hge; exact Bool.false_ne_true ((hno y hge hy).symm.trans hyb)
          exact hfill x y w hxw hwy hyi hx hyb hdw
    · rw [if_neg hzero, div_pow2_div2] at hres
      by_cases hb : (m / 2 ^ i) % 2 == 1
      · have hbit : hasBit m i = true := by rw [← bit_div_pow2 m i hi13]; exact hb
        have hcond : (((m / 2 ^ i) % 2 == 1) && ((m / 2 ^ i) % 2 == 1)) = true := by simp [hb]
        rw [if_pos hcond] at hres
        rcases hst with rfl | rfl | rfl
        · simp only [beq_self_eq_true, ↓reduceIte] at hres
          refine ih (i + 1) 1 i 0 (by omega) hres (fun h => by omega) ?_ (fun h => by omega) (Or.inr (Or.inl rfl))
          intro _
          refine ⟨by omega, hbit, fun j hj hjb => ?_⟩
          by_cases hji : j < i
          · exact absurd ((h0 rfl j hji).symm.trans hjb) Bool.false_ne_true
          · omega
        · simp only [show (1 == 0) = false from rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at hres
          obtain ⟨hlast_lt, hlast_b, huniq⟩ := h1 rfl
          refine ih (i + 1) 2 i (i - last) (by omega) hres (fun h => by omega) (fun h => by omega) ?_ (Or.inr (Or.inr rfl))
          intro _
          refine ⟨by omega, by omega, hbit, fun x hx hxb => ?_, fun x y w hxw hwy hy hx hyb hdw => ?_⟩
          · by_cases hxi : x < i
            · have hxl := huniq x hxi hxb
              subst hxl
              exact ⟨by omega, dvd_refl _⟩
            · have hxe : x = i := by omega
              subst hxe
              exact ⟨le_rfl, by simp⟩
          · have hx_cases : x = last ∨ x = i := by
              by_cases hxi : x < i
              · exact Or.inl (huniq x hxi hx)
              · exact Or.inr (by omega)
            have hy_cases : y = last ∨ y = i := by
              by_cases hyi : y < i
              · exact Or.inl (huniq y hyi hyb)
              · exact Or.inr (by omega)
            rcases hx_cases with hxl | hxi <;> rcases hy_cases with hyl | hyi
            · rw [show w = last by omega]; exact hlast_b
            · obtain ⟨t, ht⟩ := hdw
              have hle1 : t ≤ 1 := by
                by_contra! hgt
                have : (i - last) * 2 ≤ (i - last) * t := Nat.mul_le_mul_left (i - last) hgt
                omega
              have h01 : t = 0 ∨ t = 1 := by omega
              rcases h01 with rfl | rfl
              · rw [show w = last by omega]; exact hlast_b
              · rw [show w = i by omega]; exact hbit
            · omega
            · rw [show w = i by omega]; exact hbit
        · simp only [show (2 == 0) = false from rfl, show (2 == 1) = false from rfl,
            Bool.false_eq_true, ↓reduceIte] at hres
          by_cases hdiff : (i - last == d) = true
          · rw [if_pos hdiff] at hres
            simp only [beq_iff_eq] at hdiff
            obtain ⟨hd, hlast_lt, hlast_b, hdvd, hfill⟩ := h2 rfl
            refine ih (i + 1) 2 i d (by omega) hres (fun h => by omega) (fun h => by omega) ?_ (Or.inr (Or.inr rfl))
            intro _
            refine ⟨hd, by omega, hbit, fun x hx hxb => ?_, fun x y w hxw hwy hy hx hyb hdw => ?_⟩
            · by_cases hxi : x < i
              · have hx' := hdvd x hxi hxb
                refine ⟨by omega, ?_⟩
                rw [show i - x = (i - last) + (last - x) by omega, hdiff]
                exact dvd_add (dvd_refl d) hx'.2
              · have hxe : x = i := by omega
                subst hxe
                exact ⟨le_rfl, by simp⟩
            · by_cases hyi : y < i
              · exact hfill x y w hxw hwy hyi hx hyb hdw
              · have hy_eq : y = i := by omega
                subst y
                by_cases hwi : w = i
                · subst hwi; exact hbit
                · by_cases hxi : x < i
                  · have hx' := hdvd x hxi hx
                    have hw_le_last : w ≤ last := by
                      obtain ⟨t, ht⟩ := hdw
                      obtain ⟨s, hs⟩ := hx'.2
                      have hix : d * (s + 1) = i - x := by
                        rw [mul_add, mul_one, ← hs]; omega
                      have hts : t ≤ s := by
                        by_contra! hgt
                        have : d * (s + 1) ≤ d * t := Nat.mul_le_mul_left d hgt
                        omega
                      have : d * t ≤ d * s := Nat.mul_le_mul_left d hts
                      omega
                    exact hfill x last w hxw hw_le_last hlast_lt hx hlast_b hdw
                  · omega
          · rw [if_neg hdiff] at hres; simp at hres
      · have hbf : ((m / 2 ^ i) % 2 == 1) = false := Bool.eq_false_iff.mpr hb
        have hbit : hasBit m i = false := by rw [← bit_div_pow2 m i hi13]; exact hbf
        have hcond : (((m / 2 ^ i) % 2 == 1) && ((m / 2 ^ i) % 2 == 1)) = false := by rw [hbf]; rfl
        rw [hcond, if_neg Bool.false_ne_true] at hres
        refine ih (i + 1) state last d (by omega) hres ?_ ?_ ?_ hst
        · intro hs j hj
          by_cases hji : j < i
          · exact h0 hs j hji
          · have hje : j = i := by omega
            subst hje
            exact hbit
        · intro hs
          obtain ⟨hlast_lt, hlast_b, huniq⟩ := h1 hs
          refine ⟨by omega, hlast_b, fun j hj hjb => ?_⟩
          by_cases hji : j < i
          · exact huniq j hji hjb
          · have heq : j = i := by omega
            subst heq
            exact absurd (hbit.symm.trans hjb) Bool.false_ne_true
        · intro hs
          obtain ⟨hd, hlast_lt, hlast_b, hdvd, hfill⟩ := h2 hs
          refine ⟨hd, by omega, hlast_b, fun x hx hxb => ?_, fun x y w hxw hwy hy hx hyb hdw => ?_⟩
          · by_cases hxi : x < i
            · exact hdvd x hxi hxb
            · have heq : x = i := by omega
              subst heq
              exact absurd (hbit.symm.trans hxb) Bool.false_ne_true
          · have hyi : y < i := by
              by_contra! hge
              have heq : y = i := by omega
              subst heq
              exact Bool.false_ne_true (hbit.symm.trans hyb)
            exact hfill x y w hxw hwy hyi hx hyb hdw

private lemma allHullInGo_true_of_mem {m c d : ℕ} (hd : 0 < d) :
    ∀ fuel x, c < x + fuel * d →
      (∀ w, x ≤ w → w ≤ c → d ∣ (w - x) → hasBit m w = true) →
      allHullInGo fuel m x c d = true := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _; simp [allHullInGo]
  | succ fuel ih =>
    intro x hx hall
    simp only [allHullInGo]
    by_cases hgt : x > c
    · rw [if_pos hgt]
    · rw [if_neg hgt]
      have hbx : hasBit m x = true := hall x le_rfl (by omega) (by simp)
      rw [if_pos hbx]
      refine ih (x + d) (by nlinarith only [hx, hd]) fun w hwx hwc hdw => ?_
      refine hall w (by omega) hwc ?_
      rw [show w - x = (w - (x + d)) + d by omega]
      exact dvd_add hdw (dvd_refl d)

private lemma allHullInGo_congr {m₁ m₂ c d : ℕ}
    (hagree : ∀ j ≤ c, hasBit m₁ j = hasBit m₂ j) :
    ∀ fuel x, allHullInGo fuel m₁ x c d = allHullInGo fuel m₂ x c d := by
  intro fuel
  induction fuel with
  | zero => intro _; rfl
  | succ fuel ih =>
    intro x
    simp only [allHullInGo]
    by_cases hgt : x > c
    · rw [if_pos hgt, if_pos hgt]
    · rw [if_neg hgt, if_neg hgt, hagree x (by omega)]
      by_cases hb : hasBit m₂ x = true
      · rw [if_pos hb, if_pos hb]; exact ih (x + d)
      · rw [if_neg hb, if_neg hb]

private lemma isAPMask_allHullIn {m a b c d : ℕ}
    (hap : isAPMask m = true)
    (hab : a < b) (hbc : b < c) (hc : c < 13)
    (hd : d = Nat.gcd (b - a) (c - b)) (hd0 : 0 < d)
    (ha : hasBit m a = true) (hb : hasBit m b = true) (hc_b : hasBit m c = true) :
    allHullInGo 13 m (a + d) c d = true := by
  have hap' : interIsAPGo 13 0 (m / 2 ^ 0) (m / 2 ^ 0) 0 0 0 = true := by
    rw [pow_zero, Nat.div_one]; exact hap
  obtain ⟨q, hq, hdvd, hfill⟩ := interIsAPGo_self_step 13 0 0 0 0 rfl hap'
    (fun _ _ hj => by omega) (fun h => by omega) (fun h => by omega) (Or.inl rfl)
  have hq1 : q ∣ (b - a) := hdvd a b hab (by omega) ha hb
  have hq2 : q ∣ (c - b) := hdvd b c hbc hc hb hc_b
  have hqd : q ∣ d := hd ▸ Nat.dvd_gcd hq1 hq2
  refine allHullInGo_true_of_mem hd0 13 (a + d) (by nlinarith only [hc, hd0]) fun w hwx hwc hdw => ?_
  have hqwa : q ∣ (w - a) := by
    rw [show w - a = (w - (a + d)) + d by omega]
    exact dvd_add (dvd_trans hqd hdw) hqd
  exact hfill a c w (by omega) hwc hc ha hc_b hqwa

/-! ## Part 4: Triple claim disjointness -/

private def tripleHit (m x : ℕ) : Bool :=
  if isAPMask m then
    (x / 65536) % 8192 == m
  else
    let a := x % 16
    let b := (x / 16) % 16
    let c := (x / 256) % 16
    let d := (x / 4096) % 16
    hasBit m a && hasBit m b && hasBit m c && !(allHullInGo 13 m (a + d) c d)

private def tripleWeightList (m : ℕ) (L : List ℕ) : ℕ :=
  (L.map fun x => if tripleHit m x then x / 536870912 else 0).sum

private lemma tripleWeightList_append (m : ℕ) (L₁ L₂ : List ℕ) :
    tripleWeightList m (L₁ ++ L₂) = tripleWeightList m L₁ + tripleWeightList m L₂ := by
  simp [tripleWeightList]

private lemma tripleWeightList_le_triplesAll (m : ℕ) :
    ∀ i ≤ 13, tripleWeightList m (triplesBefore i) ≤ tripleWeightList m (triplesBefore 13) := by
  intro i hi
  have haux : ∀ k, i + k ≤ 13 →
      tripleWeightList m (triplesBefore i) ≤ tripleWeightList m (triplesBefore (i + k)) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [show i + (k + 1) = (i + k) + 1 by omega, triplesBefore, tripleWeightList_append]
      exact (ih (by omega)).trans (Nat.le_add_right _ _)
  have := haux (13 - i) (by omega)
  rwa [show i + (13 - i) = 13 by omega] at this

private lemma tripleWeightSumGo_eq (L : List ℕ) (acc : ℕ) :
    tripleWeightSumGo L acc = acc + (L.map fun x => x / 536870912).sum := by
  induction L generalizing acc with
  | nil => simp [tripleWeightSumGo]
  | cons x xs ih =>
    simp only [tripleWeightSumGo, List.map_cons, List.sum_cons, ih]
    omega

private lemma tripleValid_of_mem_triplesAt {c0 x : ℕ}
    (hc : checkTriplesAt c0 (triplesAt c0) = true) (hx : x ∈ triplesAt c0) :
    checkTripleValidAt c0 x = true := by
  have haux : ∀ L : List ℕ, checkTriplesAt c0 L = true → ∀ y ∈ L, checkTripleValidAt c0 y = true := by
    intro L
    induction L with
    | nil => intro _ y hy; cases hy
    | cons hd tl ih =>
      intro h y hy
      simp only [checkTriplesAt] at h
      by_cases hhd : checkTripleValidAt c0 hd = true
      · rw [if_pos hhd] at h
        rcases List.mem_cons.mp hy with rfl | htl
        · exact hhd
        · exact ih h y htl
      · rw [if_neg hhd] at h; simp at h
  exact haux (triplesAt c0) hc x hx

private lemma checkTriplesAt_of_cert {i : ℕ} (hi : i < 13) :
    checkTriplesAt i (triplesAt i) = true := by
  have haux : ∀ n, checkAllTriplesGo n = true → ∀ j < n, checkTriplesAt j (triplesAt j) = true := by
    intro n
    induction n with
    | zero => intro _ j hj; omega
    | succ n ih =>
      intro h j hj
      simp only [checkAllTriplesGo] at h
      by_cases hn : checkTriplesAt n (triplesAt n) = true
      · rw [if_pos hn] at h
        by_cases hje : j = n
        · subst hje; exact hn
        · exact ih h j (by omega)
      · rw [if_neg hn] at h; simp at h
  exact haux 13 cert_triples i hi

private lemma tripleValid_of_mem_triplesAll {x : ℕ} (hx : x ∈ triplesBefore 13) :
    ∃ c0 < 13, checkTripleValidAt c0 x = true := by
  have haux : ∀ n, n ≤ 13 → ∀ y ∈ triplesBefore n, ∃ c0 < n, checkTripleValidAt c0 y = true := by
    intro n
    induction n with
    | zero => intro _ y hy; cases hy
    | succ n ih =>
      intro hn y hy
      simp only [triplesBefore, List.mem_append] at hy
      rcases hy with h1 | h2
      · obtain ⟨c0, hc0, hv⟩ := ih (by omega) y h1
        exact ⟨c0, by omega, hv⟩
      · exact ⟨n, by omega, tripleValid_of_mem_triplesAt (checkTriplesAt_of_cert (by omega)) h2⟩
  exact haux 13 le_rfl x hx

private lemma allHullIn_of_isAP_inter {S₁ S₂ : Finset ℕ}
    (hap : IsAP (S₁ ∩ S₂))
    {a b c d : ℕ} (hab : a < b) (hbc : b < c) (hc : c < 13)
    (hd : d = Nat.gcd (b - a) (c - b)) (hd0 : 0 < d)
    (ha1 : hasBit (toMask S₁) a = true) (hb1 : hasBit (toMask S₁) b = true) (hc1 : hasBit (toMask S₁) c = true)
    (ha2 : hasBit (toMask S₂) a = true) (hb2 : hasBit (toMask S₂) b = true) (hc2 : hasBit (toMask S₂) c = true) :
    allHullInGo 13 (toMask S₁) (a + d) c d = true := by
  obtain ⟨p, q, len, _, hq, hEq⟩ := hap
  have hmemI : ∀ j < 13, hasBit (toMask S₁) j = true → hasBit (toMask S₂) j = true →
      ∃ t < len, j + 1 = p + t * q := by
    intro j hj h1j h2j
    have hm : j + 1 ∈ S₁ ∩ S₂ :=
      Finset.mem_inter.mpr ⟨(hasBit_toMask S₁ hj).mp h1j, (hasBit_toMask S₂ hj).mp h2j⟩
    rw [hEq, Finset.mem_image] at hm
    obtain ⟨t, ht, heq⟩ := hm
    exact ⟨t, Finset.mem_range.mp ht, heq.symm⟩
  obtain ⟨ta, _, ha_eq⟩ := hmemI a (by omega) ha1 ha2
  obtain ⟨tb, _, hb_eq⟩ := hmemI b (by omega) hb1 hb2
  obtain ⟨tc, htc, hc_eq⟩ := hmemI c hc hc1 hc2
  have hta_lt_tb : ta < tb := by nlinarith only [ha_eq, hb_eq, hab, hq]
  have htb_lt_tc : tb < tc := by nlinarith only [hb_eq, hc_eq, hbc, hq]
  have hq1 : q ∣ (b - a) := ⟨tb - ta, by rw [mul_comm, Nat.mul_sub_right_distrib]; omega⟩
  have hq2 : q ∣ (c - b) := ⟨tc - tb, by rw [mul_comm, Nat.mul_sub_right_distrib]; omega⟩
  have hqd : q ∣ d := hd ▸ Nat.dvd_gcd hq1 hq2
  refine allHullInGo_true_of_mem hd0 13 (a + d) (by nlinarith only [hc, hd0]) fun w hwx hwc hdw => ?_
  have hqwa : q ∣ (w - a) := by
    rw [show w - a = (w - (a + d)) + d by omega]
    exact dvd_add (dvd_trans hqd hdw) hqd
  obtain ⟨r, hr⟩ := hqwa
  have hwa : w = a + q * r := by omega
  have htr_lt : ta + r < len := by
    have : (ta + r) * q ≤ tc * q := by nlinarith only [ha_eq, hc_eq, hwa, hwc]
    have : ta + r ≤ tc := Nat.le_of_mul_le_mul_right this hq
    omega
  have hw_mem : w + 1 ∈ S₁ ∩ S₂ := by
    rw [hEq, Finset.mem_image]
    exact ⟨ta + r, Finset.mem_range.mpr htr_lt, by nlinarith only [ha_eq, hwa]⟩
  exact (hasBit_toMask S₁ (by omega)).mpr (Finset.mem_inter.mp hw_mem).1

private lemma tripleHit_disjoint {S₁ S₂ : Finset ℕ}
    (h1 : S₁ ⊆ Finset.Icc 1 13) (h2 : S₂ ⊆ Finset.Icc 1 13)
    (hne : S₁ ≠ S₂) (hap : IsAP (S₁ ∩ S₂))
    {x : ℕ} (hx : x ∈ triplesBefore 13)
    (hh1 : tripleHit (toMask S₁) x = true) (hh2 : tripleHit (toMask S₂) x = true) : False := by
  obtain ⟨_, _, hval⟩ := tripleValid_of_mem_triplesAll hx
  unfold checkTripleValidAt at hval
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hval
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hab, hbc⟩, _⟩, hc13⟩, hd⟩, hd0⟩, hha⟩, hhb⟩, hhc⟩ := hval
  unfold tripleHit at hh1 hh2
  cases hap1 : isAPMask (toMask S₁) <;> cases hap2 : isAPMask (toMask S₂)
  · simp only [hap1, hap2, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at hh1 hh2
    have hcontra := allHullIn_of_isAP_inter hap hab hbc hc13 hd hd0
      hh1.1.1.1 hh1.1.1.2 hh1.1.2 hh2.1.1.1 hh2.1.1.2 hh2.1.2
    rw [hcontra] at hh1; simp at hh1
  · simp only [hap1, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at hh1
    simp only [hap2, ↓reduceIte, beq_iff_eq] at hh2
    rw [hh2] at hha hhb hhc
    have hcontra := allHullIn_of_isAP_inter hap hab hbc hc13 hd hd0
      hh1.1.1.1 hh1.1.1.2 hh1.1.2 hha hhb hhc
    rw [hcontra] at hh1; simp at hh1
  · simp only [hap1, ↓reduceIte, beq_iff_eq] at hh1
    simp only [hap2, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at hh2
    rw [hh1] at hha hhb hhc
    have hap' : IsAP (S₂ ∩ S₁) := by rwa [Finset.inter_comm]
    have hcontra := allHullIn_of_isAP_inter hap' hab hbc hc13 hd hd0
      hh2.1.1.1 hh2.1.1.2 hh2.1.2 hha hhb hhc
    rw [hcontra] at hh2; simp at hh2
  · simp only [hap1, hap2, ↓reduceIte, beq_iff_eq] at hh1 hh2
    exact hne (toMask_inj h1 h2 (hh1.symm.trans hh2))

/-! ## Part 5: Independent set unpacking, flattening, and soundness -/

private def unpackISGo : ℕ → ℕ → List ℕ
  | 0, _ => []
  | fuel + 1, rest =>
    if rest == 0 then []
    else (rest % 8192) :: unpackISGo fuel (rest / 8192)

private lemma checkISPairGo_spec : ∀ fuel u rest,
    checkISPairGo fuel u rest = true →
    ∀ v ∈ unpackISGo fuel rest, u < v ∧ interIsAP u v = false := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ v hv; cases hv
  | succ fuel ih =>
    intro u rest hchk v hv
    simp only [checkISPairGo] at hchk
    simp only [unpackISGo] at hv
    by_cases hz : (rest == 0) = true
    · rw [if_pos hz] at hv; cases hv
    · rw [if_neg hz] at hchk hv
      rcases List.mem_cons.mp hv with rfl | htl
      · by_cases hbad : (decide (u ≥ rest % 8192) || interIsAP u (rest % 8192)) = true
        · rw [if_pos hbad] at hchk; simp at hchk
        · simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le, Bool.not_eq_true] at hbad
          exact hbad
      · by_cases hbad : (decide (u ≥ rest % 8192) || interIsAP u (rest % 8192)) = true
        · rw [if_pos hbad] at hchk; simp at hchk
        · rw [if_neg hbad] at hchk
          exact ih u (rest / 8192) hchk v htl

private lemma checkISGo_spec : ∀ fuel rest,
    checkISGo fuel rest = true →
    (unpackISGo fuel rest).Nodup ∧
    ∀ u ∈ unpackISGo fuel rest, ∀ v ∈ unpackISGo fuel rest, u ≠ v → interIsAP u v = false := by
  intro fuel
  induction fuel with
  | zero =>
    intro rest _; exact ⟨List.nodup_nil, fun _ hu => by cases hu⟩
  | succ fuel ih =>
    intro rest hchk
    simp only [checkISGo] at hchk
    simp only [unpackISGo]
    by_cases hz : (rest == 0) = true
    · rw [if_pos hz]; exact ⟨List.nodup_nil, fun _ hu => by cases hu⟩
    · rw [if_neg hz] at hchk ⊢
      by_cases hpair : checkISPairGo fuel (rest % 8192) (rest / 8192) = true
      · rw [if_pos hpair] at hchk
        obtain ⟨hnod, hall⟩ := ih (rest / 8192) hchk
        have hp := checkISPairGo_spec fuel (rest % 8192) (rest / 8192) hpair
        have hnotmem : rest % 8192 ∉ unpackISGo fuel (rest / 8192) := fun hm =>
          Nat.lt_irrefl _ (hp _ hm).1
        refine ⟨List.nodup_cons.mpr ⟨hnotmem, hnod⟩, fun u hu v hv hne => ?_⟩
        rcases List.mem_cons.mp hu with rfl | hu' <;> rcases List.mem_cons.mp hv with rfl | hv'
        · exact absurd rfl hne
        · exact (hp v hv').2
        · rw [interIsAP_comm]; exact (hp u hu').2
        · exact hall u hu' v hv' hne
      · rw [if_neg hpair] at hchk; simp at hchk

private lemma checkAllIS_spec : ∀ L, checkAllIS L = true →
    ∀ p ∈ L, (unpackISGo 12 (p / 64)).Nodup ∧
      ∀ u ∈ unpackISGo 12 (p / 64), ∀ v ∈ unpackISGo 12 (p / 64), u ≠ v → interIsAP u v = false := by
  intro L
  induction L with
  | nil => intro _ p hp; cases hp
  | cons hd tl ih =>
    intro h p hp
    simp only [checkAllIS] at h
    by_cases hhd : checkISGo 12 (hd / 64) = true
    · rw [if_pos hhd] at h
      rcases List.mem_cons.mp hp with rfl | htl
      · exact checkISGo_spec 12 (p / 64) hhd
      · exact ih h p htl
    · rw [if_neg hhd] at h; simp at h

private def isetWeightList (m : ℕ) (L : List ℕ) : ℕ :=
  (L.map fun p => if m ∈ unpackISGo 12 (p / 64) then p % 64 else 0).sum

private lemma isetWeightSumGo_eq (L : List ℕ) (acc : ℕ) :
    isetWeightSumGo L acc = acc + (L.map fun p => p % 64).sum := by
  induction L generalizing acc with
  | nil => simp [isetWeightSumGo]
  | cons p ps ih =>
    simp only [isetWeightSumGo, List.map_cons, List.sum_cons, ih]
    omega

private lemma sumEntryWeightsGo_eq (es : List ℕ) (acc : ℕ) :
    sumEntryWeightsGo es acc = acc + (es.map (· % 64)).sum := by
  induction es generalizing acc with
  | nil => simp [sumEntryWeightsGo]
  | cons e es ih =>
    simp only [sumEntryWeightsGo, List.map_cons, List.sum_cons, ih]
    omega

private lemma flattenOneGo_lt : ∀ fuel y rest acc,
    y < 64 → (∀ e ∈ acc, e / 64 < 8192) →
    ∀ e ∈ flattenOneGo fuel y rest acc, e / 64 < 8192 := by
  intro fuel
  induction fuel with
  | zero => intro _ _ acc _ hacc e he; exact hacc e he
  | succ fuel ih =>
    intro y rest acc hy hacc e he
    simp only [flattenOneGo] at he
    split_ifs at he with hz
    · exact hacc e he
    · refine ih y (rest / 8192) _ hy ?_ e he
      intro e' he'
      rcases List.mem_cons.mp he' with rfl | htl
      · omega
      · exact hacc e' htl

private lemma flattenOneGo_filter : ∀ fuel y rest acc,
    y < 64 → (unpackISGo fuel rest).Nodup → ∀ m,
    (((flattenOneGo fuel y rest acc).filter fun e => e / 64 == m).map (· % 64)).sum =
      (if m ∈ unpackISGo fuel rest then y else 0) +
      ((acc.filter fun e => e / 64 == m).map (· % 64)).sum := by
  intro fuel
  induction fuel with
  | zero =>
    intro y rest acc _ _ m
    simp [flattenOneGo, unpackISGo]
  | succ fuel ih =>
    intro y rest acc hy hnod m
    by_cases hz : (rest == 0) = true
    · simp [flattenOneGo, unpackISGo, hz]
    · simp only [flattenOneGo, unpackISGo, hz, Bool.false_eq_true, ↓reduceIte]
      simp only [unpackISGo, hz, Bool.false_eq_true, ↓reduceIte, List.nodup_cons] at hnod
      rw [ih y (rest / 8192) _ hy hnod.2 m]
      have hdiv : (rest % 8192 * 64 + y) / 64 = rest % 8192 := by omega
      have hmod : (rest % 8192 * 64 + y) % 64 = y := by omega
      simp only [List.filter_cons, hdiv]
      by_cases hm : rest % 8192 = m
      · subst hm
        simp only [beq_self_eq_true, ↓reduceIte, List.map_cons, List.sum_cons, hmod,
          List.mem_cons, true_or, hnod.1]
        omega
      · have hne : (rest % 8192 == m) = false := beq_false_of_ne hm
        have hm' : m ≠ rest % 8192 := Ne.symm hm
        simp only [hne, Bool.false_eq_true, ↓reduceIte, List.mem_cons, hm', false_or]

private lemma flattenISGo_spec : ∀ ps acc,
    checkAllIS ps = true →
    (∀ e ∈ acc, e / 64 < 8192) →
    (∀ e ∈ flattenISGo ps acc, e / 64 < 8192) ∧
    ∀ m, (((flattenISGo ps acc).filter fun e => e / 64 == m).map (· % 64)).sum =
      isetWeightList m ps + ((acc.filter fun e => e / 64 == m).map (· % 64)).sum := by
  intro ps
  induction ps with
  | nil =>
    intro acc _ hacc
    exact ⟨hacc, fun _ => by simp [flattenISGo, isetWeightList]⟩
  | cons p ps ih =>
    intro acc hchk hacc
    simp only [checkAllIS] at hchk
    by_cases hp : checkISGo 12 (p / 64) = true
    · rw [if_pos hp] at hchk
      have hp_nod : (unpackISGo 12 (p / 64)).Nodup := (checkISGo_spec 12 (p / 64) hp).1
      have hlt1 : ∀ e ∈ flattenOneGo 12 (p % 64) (p / 64) acc, e / 64 < 8192 :=
        flattenOneGo_lt 12 (p % 64) (p / 64) acc (Nat.mod_lt _ (by omega)) hacc
      obtain ⟨hlt2, hsum⟩ := ih (flattenOneGo 12 (p % 64) (p / 64) acc) hchk hlt1
      refine ⟨hlt2, fun m => ?_⟩
      simp only [flattenISGo, isetWeightList, List.map_cons, List.sum_cons]
      rw [hsum m, flattenOneGo_filter 12 (p % 64) (p / 64) acc (Nat.mod_lt _ (by omega)) hp_nod m]
      unfold isetWeightList
      omega
    · rw [if_neg hp] at hchk; simp at hchk

/-! ## Part 6: Depth-13 pruned tree soundness -/

private lemma splitBitGo_spec (p2 : ℕ) : ∀ es lo hi,
    (∀ e ∈ lo, (e / (64 * p2)) % 2 = 0) →
    (∀ e ∈ hi, (e / (64 * p2)) % 2 = 1) →
    (∀ e ∈ (splitBitGo p2 es lo hi).1, (e / (64 * p2)) % 2 = 0 ∧ (e ∈ es ∨ e ∈ lo)) ∧
    (∀ e ∈ (splitBitGo p2 es lo hi).2, (e / (64 * p2)) % 2 = 1 ∧ (e ∈ es ∨ e ∈ hi)) ∧
    (∀ m, (m / p2) % 2 = 0 →
      (((splitBitGo p2 es lo hi).1.filter fun e => e / 64 == m).map (· % 64)).sum =
        ((es.filter fun e => e / 64 == m).map (· % 64)).sum +
        ((lo.filter fun e => e / 64 == m).map (· % 64)).sum) ∧
    (∀ m, (m / p2) % 2 = 1 →
      (((splitBitGo p2 es lo hi).2.filter fun e => e / 64 == m).map (· % 64)).sum =
        ((es.filter fun e => e / 64 == m).map (· % 64)).sum +
        ((hi.filter fun e => e / 64 == m).map (· % 64)).sum) := by
  intro es
  induction es with
  | nil =>
    intro lo hi hlo hhi
    exact ⟨fun e he => ⟨hlo e he, Or.inr he⟩, fun e he => ⟨hhi e he, Or.inr he⟩,
      fun _ _ => by simp [splitBitGo], fun _ _ => by simp [splitBitGo]⟩
  | cons e es ih =>
    intro lo hi hlo hhi
    simp only [splitBitGo]
    split_ifs with hb
    · simp only [beq_iff_eq] at hb
      have hlo' : ∀ x ∈ e :: lo, (x / (64 * p2)) % 2 = 0 := fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hb
        · exact hlo x hx'
      obtain ⟨h1, h2, h3, h4⟩ := ih (e :: lo) hi hlo' hhi
      refine ⟨fun x hx => ?_, fun x hx => ?_, fun m hm => ?_, fun m hm => ?_⟩
      · obtain ⟨ha, hb'⟩ := h1 x hx
        refine ⟨ha, ?_⟩
        rcases hb' with hes | hcons
        · exact Or.inl (List.mem_cons_of_mem _ hes)
        · rcases List.mem_cons.mp hcons with rfl | hlo_m
          · exact Or.inl List.mem_cons_self
          · exact Or.inr hlo_m
      · obtain ⟨ha, hb'⟩ := h2 x hx
        exact ⟨ha, hb'.imp (List.mem_cons_of_mem _) id⟩
      · rw [h3 m hm]
        simp only [List.filter_cons]
        by_cases he : e / 64 = m
        · simp [he]; omega
        · simp [he]
      · rw [h4 m hm]
        simp only [List.filter_cons]
        have hne : (e / 64 == m) = false := by
          apply beq_false_of_ne; intro heq
          have hdiv : e / (64 * p2) = m / p2 := by rw [← Nat.div_div_eq_div_mul, heq]
          rw [hdiv] at hb; omega
        simp [hne]
    · have hb1 : (e / (64 * p2)) % 2 = 1 := by
        have hlt := Nat.mod_lt (e / (64 * p2)) (by omega : 0 < 2)
        have hne : (e / (64 * p2)) % 2 ≠ 0 := by intro hz; exact hb (by simp [hz])
        omega
      have hhi' : ∀ x ∈ e :: hi, (x / (64 * p2)) % 2 = 1 := fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hb1
        · exact hhi x hx'
      obtain ⟨h1, h2, h3, h4⟩ := ih lo (e :: hi) hlo hhi'
      refine ⟨fun x hx => ?_, fun x hx => ?_, fun m hm => ?_, fun m hm => ?_⟩
      · obtain ⟨ha, hb'⟩ := h1 x hx
        exact ⟨ha, hb'.imp (List.mem_cons_of_mem _) id⟩
      · obtain ⟨ha, hb'⟩ := h2 x hx
        refine ⟨ha, ?_⟩
        rcases hb' with hes | hcons
        · exact Or.inl (List.mem_cons_of_mem _ hes)
        · rcases List.mem_cons.mp hcons with rfl | hhi_m
          · exact Or.inl List.mem_cons_self
          · exact Or.inr hhi_m
      · rw [h3 m hm]
        simp only [List.filter_cons]
        have hne : (e / 64 == m) = false := by
          apply beq_false_of_ne; intro heq
          have hdiv : e / (64 * p2) = m / p2 := by rw [← Nat.div_div_eq_div_mul, heq]
          rw [hdiv] at hb1; omega
        simp [hne]
      · rw [h4 m hm]
        simp only [List.filter_cons]
        by_cases he : e / 64 = m
        · simp [he]; omega
        · simp [he]

private lemma addCrookAt_spec {m m2 i : ℕ} (_hi : i < 13)
    (hmod : m % 2 ^ (i + 1) = m2) (hbi : hasBit m i = true) :
    ∀ L acc,
      (∀ x ∈ L, checkTripleValidAt i x = true) →
      (acc = 0 ∨ isAPMask m = false) →
      (addCrookAt m2 L acc = 0 ∨ (isAPMask m = false ∧ addCrookAt m2 L acc ≤ acc + tripleWeightList m L)) := by
  intro L
  induction L with
  | nil =>
    intro acc _ hacc
    simp only [addCrookAt, tripleWeightList, List.map_nil, List.sum_nil, add_zero]
    rcases hacc with rfl | hap
    · exact Or.inl rfl
    · exact Or.inr ⟨hap, le_rfl⟩
  | cons x xs ih =>
    intro acc hval hacc
    simp only [addCrookAt, tripleWeightList, List.map_cons, List.sum_cons]
    by_cases hge : acc ≥ 60
    · rw [if_pos hge]
      rcases hacc with rfl | hap
      · omega
      · exact Or.inr ⟨hap, by omega⟩
    · rw [if_neg hge]
      have hxval := hval x List.mem_cons_self
      have hxsval : ∀ y ∈ xs, checkTripleValidAt i y = true := fun y hy => hval y (List.mem_cons_of_mem _ hy)
      have hval' := hxval
      unfold checkTripleValidAt at hval'
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hval'
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨hab, hbc⟩, hc_eq⟩, hc13⟩, hd⟩, hd0⟩, _⟩, _⟩, _⟩ := hval'
      have hagree : ∀ j ≤ i, hasBit m2 j = hasBit m j := fun j hj =>
        hasBit_of_mod_eq (by omega) (by omega) hmod
      let hit :=
        if hasBit m2 (x % 16) && hasBit m2 ((x / 16) % 16) then
          !(allHullInGo 13 m2 ((x % 16) + ((x / 4096) % 16)) ((x / 256) % 16) ((x / 4096) % 16))
        else false
      have hhit_m : hit = true →
          isAPMask m = false ∧ tripleHit m x = true := by
        intro hh
        dsimp only [hit] at hh
        by_cases hab_m2 : (hasBit m2 (x % 16) && hasBit m2 ((x / 16) % 16)) = true
        · rw [if_pos hab_m2] at hh
          simp only [Bool.and_eq_true] at hab_m2
          have ha_m : hasBit m (x % 16) = true := by rw [← hagree _ (by omega)]; exact hab_m2.1
          have hb_m : hasBit m ((x / 16) % 16) = true := by rw [← hagree _ (by omega)]; exact hab_m2.2
          have hc_m : hasBit m ((x / 256) % 16) = true := by rw [hc_eq]; exact hbi
          have hhull_eq : allHullInGo 13 m2 ((x % 16) + ((x / 4096) % 16)) ((x / 256) % 16) ((x / 4096) % 16) =
              allHullInGo 13 m ((x % 16) + ((x / 4096) % 16)) ((x / 256) % 16) ((x / 4096) % 16) :=
            allHullInGo_congr (fun j hj => hagree j (by omega)) 13 _
          rw [hhull_eq, Bool.not_eq_true'] at hh
          have hap_f : isAPMask m = false := by
            cases hap : isAPMask m
            · rfl
            · exfalso
              have htrue := isAPMask_allHullIn hap hab hbc hc13 hd hd0 ha_m hb_m hc_m
              rw [htrue] at hh; simp at hh
          refine ⟨hap_f, ?_⟩
          unfold tripleHit
          simp only [hap_f, Bool.false_eq_true, ↓reduceIte, ha_m, hb_m, hc_m, hh, Bool.and_true, Bool.not_false]
        · rw [if_neg hab_m2] at hh; simp at hh
      change (addCrookAt m2 xs (if hit then acc + x / 536870912 else acc) = 0 ∨
        isAPMask m = false ∧
          addCrookAt m2 xs (if hit then acc + x / 536870912 else acc) ≤
            acc + ((if tripleHit m x = true then x / 536870912 else 0) +
              (xs.map fun y => if tripleHit m y = true then y / 536870912 else 0).sum))
      by_cases hh : hit = true
      · obtain ⟨hap_f, hth⟩ := hhit_m hh
        rw [if_pos hh, if_pos hth]
        rcases ih (acc + x / 536870912) hxsval (Or.inr hap_f) with h0 | ⟨_, hle⟩
        · exact Or.inl h0
        · exact Or.inr ⟨hap_f, by unfold tripleWeightList at hle; omega⟩
      · have hhf : hit = false := Bool.eq_false_iff.mpr hh
        rw [if_neg (by simp [hhf])]
        rcases ih acc hxsval hacc with h0 | ⟨hap_f, hle⟩
        · exact Or.inl h0
        · exact Or.inr ⟨hap_f, by unfold tripleWeightList at hle; split_ifs <;> omega⟩

private lemma apClaimSumGo_eq {m : ℕ} (hap : isAPMask m = true) (L : List ℕ) (acc : ℕ) :
    apClaimSumGo m L acc = acc + tripleWeightList m L := by
  induction L generalizing acc with
  | nil => simp [apClaimSumGo, tripleWeightList]
  | cons x xs ih =>
    simp only [apClaimSumGo, tripleWeightList, List.map_cons, List.sum_cons, ih, tripleHit, hap, ↓reduceIte]
    split_ifs <;> omega

private lemma bit_filter_card_step (m i : ℕ) :
    ((Finset.range (i + 1)).filter fun j => hasBit m j = true).card =
      ((Finset.range i).filter fun j => hasBit m j = true).card +
        if hasBit m i = true then 1 else 0 := by
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · simp

private lemma bit_filter_card_le (m i rem : ℕ) (hir : i + rem = 13) :
    ((Finset.range 13).filter fun j => hasBit m j = true).card ≤
      ((Finset.range i).filter fun j => hasBit m j = true).card + rem := by
  have hpart : Finset.range 13 = Finset.range i ∪ Finset.Ico i 13 := by
    ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hd : Disjoint (Finset.range i) (Finset.Ico i 13) := by
    rw [Finset.disjoint_left]; intro j h1 h2; simp at h1 h2; omega
  rw [hpart, Finset.filter_union, Finset.card_union_of_disjoint
    (Finset.disjoint_filter_filter hd)]
  have h2 : ((Finset.Ico i 13).filter fun j => hasBit m j = true).card ≤ rem :=
    (Finset.card_filter_le _ _).trans (by rw [Nat.card_Ico]; omega)
  omega

private lemma checkTreeGo_spec :
    ∀ rem i m_pref cnt acc entries, i + rem = 13 →
      checkTreeGo rem i m_pref cnt acc entries = true →
      ∀ m < 8192,
        4 ≤ ((Finset.range 13).filter fun j => hasBit m j = true).card →
        m % 2 ^ i = m_pref →
        cnt = ((Finset.range i).filter fun j => hasBit m j = true).card →
        (acc = 0 ∨ (isAPMask m = false ∧ acc ≤ tripleWeightList m (triplesBefore i))) →
        (∀ e ∈ entries, e / 64 < 8192 ∧ (e / 64) % 2 ^ i = m_pref) →
        ((entries.filter fun e => e / 64 == m).map (· % 64)).sum = isetWeightList m isetsData →
        60 ≤ tripleWeightList m (triplesBefore 13) + isetWeightList m isetsData := by
  intro rem
  induction rem with
  | zero =>
    intro i m_pref cnt acc entries hir hchk m hm hcard hmod hcnt hacc hent his
    have hi13 : i = 13 := by omega
    subst hi13
    have hmpref : m_pref = m := by
      rw [← hmod, show (2 : ℕ) ^ 13 = 8192 from rfl, Nat.mod_eq_of_lt hm]
    clear hmod
    subst m_pref
    have hcnt4 : ¬ cnt < 4 := by omega
    simp only [checkTreeGo, hcnt4, ↓reduceIte] at hchk
    have hall_eq : entries.filter (fun e => e / 64 == m) = entries := by
      refine List.filter_eq_self.mpr fun e he => ?_
      obtain ⟨hlt, hme⟩ := hent e he
      rw [show (2 : ℕ) ^ 13 = 8192 from rfl, Nat.mod_eq_of_lt hlt] at hme
      simp [hme]
    have hiw : sumEntryWeightsGo entries 0 = isetWeightList m isetsData := by
      rw [sumEntryWeightsGo_eq, zero_add, ← hall_eq, his]
    by_cases hge60 : acc ≥ 60
    · rcases hacc with rfl | ⟨_, hle⟩
      · omega
      · exact (by omega : 60 ≤ acc).trans (hle.trans (Nat.le_add_right _ _))
    · rw [if_neg hge60] at hchk
      by_cases hge_iw : acc + sumEntryWeightsGo entries 0 ≥ 60
      · rw [hiw] at hge_iw
        rcases hacc with rfl | ⟨_, hle⟩
        · omega
        · omega
      · rw [if_neg hge_iw] at hchk
        by_cases hap : isAPMask m = true
        · rw [if_pos hap, hiw, apClaimSumGo_eq hap, zero_add] at hchk
          exact decide_eq_true_iff.mp hchk
        · rw [if_neg hap] at hchk; simp at hchk
  | succ rem ih =>
    intro i m_pref cnt acc entries hir hchk m hm hcard hmod hcnt hacc hent his
    have hi13 : i < 13 := by omega
    simp only [checkTreeGo] at hchk
    by_cases hge60 : acc ≥ 60
    · rcases hacc with rfl | ⟨_, hle⟩
      · omega
      · exact (by omega : 60 ≤ acc).trans
          ((hle.trans (tripleWeightList_le_triplesAll m i (by omega))).trans (Nat.le_add_right _ _))
    · rw [if_neg hge60] at hchk
      by_cases hlt4 : cnt + rem + 1 < 4
      · exfalso
        have := bit_filter_card_le m i (rem + 1) hir
        omega
      · rw [if_neg hlt4] at hchk
        have hp2 : pow2Small i = 2 ^ i := pow2Small_eq hi13
        obtain ⟨hsp1, hsp2, hsum0, hsum1⟩ :=
          splitBitGo_spec (pow2Small i) entries [] [] (fun _ h => by cases h) (fun _ h => by cases h)
        cases hsplit : splitBitGo (pow2Small i) entries [] [] with
        | mk lo hi_l =>
          rw [hsplit] at hchk hsp1 hsp2 hsum0 hsum1
          dsimp only at hchk hsp1 hsp2 hsum0 hsum1
          by_cases hleft : checkTreeGo rem (i + 1) m_pref cnt acc lo = true
          · rw [if_pos hleft] at hchk
            by_cases hbit : hasBit m i = true
            · -- Bit i is 1: use right branch `hi_l`
              have hbit1 : (m / 2 ^ i) % 2 = 1 := by
                unfold hasBit at hbit; rw [hp2] at hbit; exact beq_iff_eq.mp hbit
              have hmod_next : m % 2 ^ (i + 1) = m_pref + pow2Small i := by
                rw [mod_pow2_succ, hmod, hbit1, one_mul, hp2]
              have hcnt_next : cnt + 1 = ((Finset.range (i + 1)).filter fun j => hasBit m j = true).card := by
                rw [bit_filter_card_step, if_pos hbit, hcnt]
              have hacc_next :
                  (if cnt ≥ 2 then addCrookAt (m_pref + pow2Small i) (triplesAt i) acc else acc) = 0 ∨
                  (isAPMask m = false ∧
                    (if cnt ≥ 2 then addCrookAt (m_pref + pow2Small i) (triplesAt i) acc else acc) ≤
                      tripleWeightList m (triplesBefore (i + 1))) := by
                split_ifs with hcnt2
                · have hacc_pre : acc = 0 ∨ isAPMask m = false := hacc.imp id And.left
                  have htr_val : ∀ x ∈ triplesAt i, checkTripleValidAt i x = true := fun x hx =>
                    tripleValid_of_mem_triplesAt (checkTriplesAt_of_cert hi13) hx
                  rcases addCrookAt_spec hi13 hmod_next hbit (triplesAt i) acc htr_val hacc_pre with h0 | ⟨hap_f, hle⟩
                  · exact Or.inl h0
                  · refine Or.inr ⟨hap_f, ?_⟩
                    rw [triplesBefore, tripleWeightList_append]
                    rcases hacc with rfl | ⟨_, hacc_le⟩
                    · omega
                    · omega
                · rcases hacc with rfl | ⟨hap_f, hacc_le⟩
                  · exact Or.inl rfl
                  · rw [triplesBefore, tripleWeightList_append]
                    exact Or.inr ⟨hap_f, hacc_le.trans (Nat.le_add_right _ _)⟩
              have hent_next : ∀ e ∈ hi_l, e / 64 < 8192 ∧ (e / 64) % 2 ^ (i + 1) = m_pref + pow2Small i := by
                intro e he
                obtain ⟨hb1, hor⟩ := hsp2 e he
                have he_in : e ∈ entries := hor.resolve_right (by simp)
                obtain ⟨helt, he_mod⟩ := hent e he_in
                refine ⟨helt, ?_⟩
                rw [mod_pow2_succ, he_mod, hp2]
                have hdiv : ((e / 64) / 2 ^ i) % 2 = 1 := by
                  rw [Nat.div_div_eq_div_mul, ← hp2]; exact hb1
                rw [hdiv, one_mul]
              have his_next : ((hi_l.filter fun e => e / 64 == m).map (· % 64)).sum = isetWeightList m isetsData := by
                rw [hsum1 m (by rw [hp2]; exact hbit1)]
                simp [his]
              exact ih (i + 1) (m_pref + pow2Small i) (cnt + 1)
                (if cnt ≥ 2 then addCrookAt (m_pref + pow2Small i) (triplesAt i) acc else acc)
                hi_l (by omega) hchk m hm hcard hmod_next hcnt_next hacc_next hent_next his_next
            · -- Bit i is 0: use left branch `lo`
              have hbit0 : (m / 2 ^ i) % 2 = 0 := by
                have hlt := Nat.mod_lt (m / 2 ^ i) (by omega : 0 < 2)
                have hne : (m / 2 ^ i) % 2 ≠ 1 := by
                  intro h1; apply hbit; unfold hasBit; rw [hp2]; exact beq_iff_eq.mpr h1
                omega
              have hmod_next : m % 2 ^ (i + 1) = m_pref := by
                rw [mod_pow2_succ, hmod, hbit0, zero_mul, add_zero]
              have hcnt_next : cnt = ((Finset.range (i + 1)).filter fun j => hasBit m j = true).card := by
                rw [bit_filter_card_step, if_neg hbit, add_zero, hcnt]
              have hacc_next : acc = 0 ∨ (isAPMask m = false ∧ acc ≤ tripleWeightList m (triplesBefore (i + 1))) := by
                rcases hacc with rfl | ⟨hap_f, hacc_le⟩
                · exact Or.inl rfl
                · rw [triplesBefore, tripleWeightList_append]
                  exact Or.inr ⟨hap_f, hacc_le.trans (Nat.le_add_right _ _)⟩
              have hent_next : ∀ e ∈ lo, e / 64 < 8192 ∧ (e / 64) % 2 ^ (i + 1) = m_pref := by
                intro e he
                obtain ⟨hb0, hor⟩ := hsp1 e he
                have he_in : e ∈ entries := hor.resolve_right (by simp)
                obtain ⟨helt, he_mod⟩ := hent e he_in
                refine ⟨helt, ?_⟩
                rw [mod_pow2_succ, he_mod]
                have hdiv : ((e / 64) / 2 ^ i) % 2 = 0 := by
                  rw [Nat.div_div_eq_div_mul, ← hp2]; exact hb0
                rw [hdiv, zero_mul, add_zero]
              have his_next : ((lo.filter fun e => e / 64 == m).map (· % 64)).sum = isetWeightList m isetsData := by
                rw [hsum0 m (by rw [hp2]; exact hbit0)]
                simp [his]
              exact ih (i + 1) m_pref cnt acc lo (by omega) hleft m hm hcard hmod_next hcnt_next
                hacc_next hent_next his_next
          · rw [if_neg hleft] at hchk; simp at hchk

/-! ## Part 7: Double counting and main theorem -/

private lemma sum_tripleWeightList_le (A : Finset (Finset ℕ)) (hA : IsArithInterFamily 13 A) :
    ∀ L : List ℕ, (∀ x ∈ L, x ∈ triplesBefore 13) →
      ∑ S ∈ A, tripleWeightList (toMask S) L ≤ (L.map fun x => x / 536870912).sum := by
  intro L
  induction L with
  | nil => intro _; simp [tripleWeightList]
  | cons x xs ih =>
    intro hL
    have hx : x ∈ triplesBefore 13 := hL x List.mem_cons_self
    have hxs : ∀ y ∈ xs, y ∈ triplesBefore 13 := fun y hy => hL y (List.mem_cons_of_mem _ hy)
    simp only [tripleWeightList, List.map_cons, List.sum_cons]
    rw [Finset.sum_add_distrib]
    have hfirst : (∑ S ∈ A, if tripleHit (toMask S) x = true then x / 536870912 else 0) ≤ x / 536870912 := by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
      have hcard1 : (A.filter fun S => tripleHit (toMask S) x = true).card ≤ 1 := by
        refine Finset.card_le_one.mpr fun S₁ hS₁ S₂ hS₂ => ?_
        by_contra hne
        rw [Finset.mem_filter] at hS₁ hS₂
        have h1 : S₁ ⊆ Finset.Icc 1 13 := Finset.mem_powerset.mp (hA.1 hS₁.1)
        have h2 : S₂ ⊆ Finset.Icc 1 13 := Finset.mem_powerset.mp (hA.1 hS₂.1)
        exact tripleHit_disjoint h1 h2 hne (hA.2 S₁ hS₁.1 S₂ hS₂.1 hne) hx hS₁.2 hS₂.2
      calc
        (A.filter fun S => tripleHit (toMask S) x = true).card * (x / 536870912)
          ≤ 1 * (x / 536870912) := Nat.mul_le_mul_right _ hcard1
        _ = x / 536870912 := one_mul _
    have hrest := ih hxs
    unfold tripleWeightList at hrest
    omega

private lemma sum_isetWeightList_le (A : Finset (Finset ℕ)) (hA : IsArithInterFamily 13 A) :
    ∀ L : List ℕ, checkAllIS L = true →
      ∑ S ∈ A, isetWeightList (toMask S) L ≤ (L.map fun p => p % 64).sum := by
  intro L
  induction L with
  | nil => intro _; simp [isetWeightList]
  | cons p ps ih =>
    intro hchk
    simp only [checkAllIS] at hchk
    by_cases hp : checkISGo 12 (p / 64) = true
    · rw [if_pos hp] at hchk
      simp only [isetWeightList, List.map_cons, List.sum_cons]
      rw [Finset.sum_add_distrib]
      have hfirst : (∑ S ∈ A, if toMask S ∈ unpackISGo 12 (p / 64) then p % 64 else 0) ≤ p % 64 := by
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
        have hcard1 : (A.filter fun S => toMask S ∈ unpackISGo 12 (p / 64)).card ≤ 1 := by
          refine Finset.card_le_one.mpr fun S₁ hS₁ S₂ hS₂ => ?_
          by_contra hne
          rw [Finset.mem_filter] at hS₁ hS₂
          have h1 : S₁ ⊆ Finset.Icc 1 13 := Finset.mem_powerset.mp (hA.1 hS₁.1)
          have h2 : S₂ ⊆ Finset.Icc 1 13 := Finset.mem_powerset.mp (hA.1 hS₂.1)
          have hmne : toMask S₁ ≠ toMask S₂ := fun he => hne (toMask_inj h1 h2 he)
          have hfalse := (checkISGo_spec 12 (p / 64) hp).2 (toMask S₁) hS₁.2 (toMask S₂) hS₂.2 hmne
          have htrue := interIsAP_of_isAP h1 h2 (hA.2 S₁ hS₁.1 S₂ hS₂.1 hne)
          rw [htrue] at hfalse; simp at hfalse
        calc
          (A.filter fun S => toMask S ∈ unpackISGo 12 (p / 64)).card * (p % 64)
            ≤ 1 * (p % 64) := Nat.mul_le_mul_right _ hcard1
          _ = p % 64 := one_mul _
      have hrest := ih hchk
      unfold isetWeightList at hrest
      omega
    · rw [if_neg hp] at hchk; simp at hchk

theorem main_proof : OMA.R_arxiv_2607_23004_R1_H4_R1.H1 := by
  intro A hA hcard4
  obtain ⟨hflat_lt, hflat_sum⟩ := flattenISGo_spec isetsData [] cert_isets (fun _ h => by cases h)
  have hcov : ∀ S ∈ A, 60 ≤ tripleWeightList (toMask S) (triplesBefore 13) + isetWeightList (toMask S) isetsData := by
    intro S hS
    have hSsub : S ⊆ Finset.Icc 1 13 := Finset.mem_powerset.mp (hA.1 hS)
    have hbits : 4 ≤ ((Finset.range 13).filter fun j => hasBit (toMask S) j = true).card := by
      rw [← card_eq_bit_filter hSsub]; exact hcard4 S hS
    have hfs : (((flattenISGo isetsData []).filter fun e => e / 64 == toMask S).map (· % 64)).sum =
        isetWeightList (toMask S) isetsData := by
      have h1 := hflat_sum (toMask S)
      simp only [List.filter_nil, List.map_nil, List.sum_nil, add_zero] at h1
      exact h1
    exact checkTreeGo_spec 13 0 0 0 0 (flattenISGo isetsData []) rfl cert_tree (toMask S) (toMask_lt S) hbits
      (by rw [pow_zero, Nat.mod_one]) (by simp) (Or.inl rfl)
      (fun e he => ⟨hflat_lt e he, by rw [pow_zero, Nat.mod_one]⟩) hfs
  have hlb : 60 * A.card ≤
      ∑ S ∈ A, (tripleWeightList (toMask S) (triplesBefore 13) + isetWeightList (toMask S) isetsData) := by
    calc
      60 * A.card = ∑ _S ∈ A, 60 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ S ∈ A, (tripleWeightList (toMask S) (triplesBefore 13) + isetWeightList (toMask S) isetsData) :=
        Finset.sum_le_sum hcov
  rw [Finset.sum_add_distrib] at hlb
  have hub1 : ∑ S ∈ A, tripleWeightList (toMask S) (triplesBefore 13) ≤ tripleWeightSumGo (triplesBefore 13) 0 := by
    rw [tripleWeightSumGo_eq, zero_add]
    exact sum_tripleWeightList_le A hA (triplesBefore 13) (fun _ h => h)
  have hub2 : ∑ S ∈ A, isetWeightList (toMask S) isetsData ≤ isetWeightSumGo isetsData 0 := by
    rw [isetWeightSumGo_eq, zero_add]
    exact sum_isetWeightList_le A hA isetsData cert_isets
  have hbud := cert_budget
  omega

end OMA.P_arxiv_2607_23004_R1_H4_R1_H1

theorem OMA.solution : OMA.R_arxiv_2607_23004_R1_H4_R1.H1 :=
  OMA.P_arxiv_2607_23004_R1_H4_R1_H1.main_proof
