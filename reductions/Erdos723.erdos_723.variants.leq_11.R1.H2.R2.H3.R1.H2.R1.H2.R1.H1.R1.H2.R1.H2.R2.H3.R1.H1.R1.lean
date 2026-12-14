import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1
import Mathlib

/-! Quotient first-star cases by the coordinate symmetries and reuse the three neighboring exclusions for every shared orbit. -/
namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1

/- Finite catalog and permutation witnesses for the second-star branch. -/
namespace SecondStar
private abbrev Block := Finset Nat
private abbrev Catalog := Finset Block
private def label0 : Array (Block) := #[{34,132,1808,10305,53256}]
private def label1 : Array (Block) := #[{17,72,6432,17026,41988}]
private def label2 : Array (Block) := #[{15,240,4608,8448,17408,34816},{15,240,5120,8448,18432,33280},{15,240,5120,8704,16640,34816},{15,240,3072,12288,16640,33280},{15,240,2560,5120,24576,33024},{15,240,2560,12288,17408,33024},{15,240,3072,4608,24576,33024},{15,240,5120,8704,18432,33024}]
private def label3 : Array (Block) := #[{15,1808,4160,8224,18432,32896},{15,1808,4224,8224,16448,34816},{15,1808,4224,8224,18432,32832},{15,1808,4160,8320,16416,34816},{15,1808,2176,12288,16416,32832},{15,1808,2176,4160,24576,32800},{15,1808,4160,8320,18432,32800},{15,1808,2176,12288,16448,32800}]
private def label4 : Array (Block) := #[{15,576,6432,8208,17408,32896},{15,1152,6432,8208,16448,33280},{15,1088,6432,8320,16400,33280},{15,1088,6432,8704,16400,32896},{15,1152,6432,8704,16400,32832},{15,576,1152,6432,24576,32784},{15,576,6432,8320,17408,32784},{15,1152,6432,8704,16448,32784}]
private def label5 : Array (Block) := #[{240,257,520,4098,18432,41988},{240,264,513,4098,18432,41988},{240,513,2056,4098,16640,41988},{240,258,520,4097,18432,41988},{240,520,2050,4097,16640,41988},{240,258,2056,4608,16385,41988},{240,264,2050,4608,16385,41988},{240,264,2560,4098,16385,41988}]
private def label6 : Array (Block) := #[{240,257,1026,2052,8704,53256},{240,257,516,3072,8194,53256},{240,513,1026,2052,8448,53256},{240,260,513,3072,8194,53256},{240,258,1025,2052,8704,53256},{240,260,1025,2050,8704,53256},{240,516,1025,2050,8448,53256},{240,260,1025,2560,8194,53256}]
private def label7 : Array (Block) := #[{20,40,5120,10305,17026,33024},{20,264,5120,10305,17026,32800},{24,36,5120,10305,17026,33024},{36,264,5120,10305,17026,32784},{36,1032,4112,10305,17026,33024},{24,260,5120,10305,17026,32800},{40,260,5120,10305,17026,32784},{260,1032,4112,10305,17026,32800},{24,1056,4100,10305,17026,33024},{264,1056,4100,10305,17026,32784}]
private def seedPrefix : Array (Block) := #[{34,132,1808,10305,53256},{17,72,6432,17026,41988},{15,240,5120,8704,18432,33024},{15,1808,4224,8224,16448,34816},{15,1088,6432,8320,16400,33280}]
private def label (i j : Nat) : Block := ((#[label0,label1,label2,label3,label4,label5,label6,label7])[i]!).getD j ∅
private def prefixOK5 (j : Nat) : Bool := decide (∀ t ∈ seedPrefix.toList, ((label5[j]!) ∩ t).card ≤ 1)
private def fixed5 : Array (Bool) := #[false,false,true,false,true,true,true,true]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
theorem fixedCheck5 : ∀ x : Fin 8, prefixOK5 x = fixed5[x.val]! := by decide +kernel
private def prefixOK6 (j : Nat) : Bool := decide (∀ t ∈ seedPrefix.toList, ((label6[j]!) ∩ t).card ≤ 1)
private def fixed6 : Array (Bool) := #[false,true,true,true,false,false,true,true]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
theorem fixedCheck6 : ∀ x : Fin 8, prefixOK6 x = fixed6[x.val]! := by decide +kernel
private def prefixOK7 (j : Nat) : Bool := decide (∀ t ∈ seedPrefix.toList, ((label7[j]!) ∩ t).card ≤ 1)
private def fixed7 : Array (Bool) := #[false,true,false,true,true,true,true,true,true,true]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
theorem fixedCheck7 : ∀ x : Fin 10, prefixOK7 x = fixed7[x.val]! := by decide +kernel
private def pair56 : Array (Array Bool) := #[#[false,false,true,true,true,true,true,true],#[true,true,false,false,true,true,true,true],#[true,true,false,false,true,true,true,true],#[true,true,true,true,false,true,true,true],#[true,true,true,true,true,false,false,true],#[true,true,true,true,false,true,true,true],#[true,true,true,true,true,false,false,true],#[true,true,true,true,true,true,true,false]]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
theorem pair56Check : ∀ a : Fin 8, ∀ b : Fin 8, decide (((label5[a.val]!) ∩ (label6[b.val]!)).card ≤ 1) = (pair56[a.val]!)[b.val]! := by decide +kernel
private def pair57 : Array (Array Bool) := #[#[true,true,true,true,true,true,true,true,true,true],#[true,true,true,true,true,true,true,true,true,true],#[true,true,true,true,true,true,true,true,true,true],#[true,true,true,true,true,true,true,true,true,true],#[true,true,true,true,true,true,true,true,true,true],#[true,true,true,true,true,true,true,true,true,true],#[true,true,true,true,true,true,true,true,true,true],#[true,true,true,true,true,true,true,true,true,true]]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
theorem pair57Check : ∀ a : Fin 8, ∀ b : Fin 10, decide (((label5[a.val]!) ∩ (label7[b.val]!)).card ≤ 1) = (pair57[a.val]!)[b.val]! := by decide +kernel
private def pair67 : Array (Array Bool) := #[#[true,true,true,true,true,true,true,true,true,true],#[true,true,true,true,true,true,true,true,true,true],#[true,true,true,true,true,true,true,true,true,true],#[true,true,true,true,true,true,true,true,true,true],#[true,true,true,true,true,true,true,true,true,true],#[true,true,true,true,true,true,true,true,true,true],#[true,true,true,true,true,true,true,true,true,true],#[true,true,true,true,true,true,true,true,true,true]]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
theorem pair67Check : ∀ a : Fin 8, ∀ b : Fin 10, decide (((label6[a.val]!) ∩ (label7[b.val]!)).card ≤ 1) = (pair67[a.val]!)[b.val]! := by decide +kernel
private def admissible (a b c : Nat) := fixed5[a]! && fixed6[b]! && fixed7[c]! && (pair56[a]!)[b]! && (pair57[a]!)[c]! && (pair67[b]!)[c]! && !(a == 2 && b == 1)
private def witnesses : Array (Nat) := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,193,226,258,0,0,0,0,113,20,146,178,0,0,0,0,129,209,273,306,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,65,0,0,50,0,98,0,0,81,0,161,241,289,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,15,197,222,254,0,0,0,0,117,8,142,174,0,0,0,0,133,213,277,302,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,69,0,0,46,0,94,0,0,85,0,165,245,293,0,0,0,0,0,0,0,0,0,0,0,0,0,27,201,234,266,0,0,0,0,121,12,154,186,0,0,0,0,137,217,281,314,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,73,0,0,58,0,106,0,0,89,0,169,249,297,0,0,0,0,0,0,0,0,0,0,0,0,0,7,198,214,246,0,0,0,0,118,16,134,166,0,0,0,0,141,221,278,294,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,70,0,0,38,0,86,0,0,93,0,173,253,301,0,0,0,0,0,0,0,0,0,0,0,0,0,19,194,210,242,0,0,0,0,114,4,130,162,0,0,0,0,145,225,274,290,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,66,0,0,34,0,82,0,0,97,0,177,257,305,0,0,0,0,0,0,0,0,0,0,0,0,0,31,205,238,270,0,0,0,0,125,24,158,190,0,0,0,0,149,229,285,318,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,77,0,0,62,0,110,0,0,101,0,181,261,309,0,0,0,0,0,0,0,0,0,0,0,0,0,11,202,218,250,0,0,0,0,122,28,138,170,0,0,0,0,153,233,282,298,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,74,0,0,42,0,90,0,0,105,0,185,265,313,0,0,0,0,0,0,0,0,0,0,0,0,0,23,206,230,262,0,0,0,0,126,32,150,182,0,0,0,0,157,237,286,310,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,78,0,0,54,0,102,0,0,109,0,189,269,317,0]
private def witness (a b c : Nat) := witnesses[a+8*b+64*c]!
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
theorem coverage : ∀ a : Fin 8, ∀ b : Fin 8, ∀ c : Fin 10, admissible a b c = (witness a b c != 0) := by decide +kernel
private def repCode (r : Nat) : Nat := (#[306190080,843060992,1111496448,1379931904,1648367360,1916802816,2185238272,2453673728,287446784,824317696,1092753152,1361188608,1629624064,1898059520,2166494976,2434930432,371332864,908203776,1176639232,1981945600,388110080,924980992,1193416448,1461851904,1730287360,1998722816,2267158272,2535593728,306321152,843192064,1111627520,1916933888,323098368,859969280,1128404736,1396840192,1665275648,1933711104,2202146560,2470582016,390207232,927078144,1195513600,1463949056,1732384512,2000819968,2269255424,2537690880,290592512,827463424,1095898880,1901205248,324146944,861017856,1129453312,1397888768,1666324224,1934759680,2203195136,2471630592,391255808,928126720,1196562176,1464997632,1733433088,2001868544,2270304000,2538739456,325195520,862066432,1130501888,1935808256,392304384,929175296,1197610752,1466046208,1734481664,2002917120,2271352576,2539788032])[r]!
private def inputCode (a b c : Nat) := 136960 + a*16^5 + b*16^6 + c*16^7
private def catalog (n : Nat) : Catalog := ((List.range 8).map fun i => label i (n / 16^i % 16)).toFinset
private def coord (p i : Nat) : Nat := ((#[#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15],#[1,0,3,2,5,4,7,6,8,11,12,9,10,14,13,15],#[7,6,4,5,2,3,1,0,15,13,10,14,12,9,11,8],#[6,7,5,4,3,2,0,1,15,14,12,13,10,11,9,8]])[p]! )[i]!
private def relabel (p n : Nat) : Nat := ((List.range 16).map fun i => if n.testBit i then 2^(coord p i) else 0).sum
private def move (p : Nat) (k : Catalog) : Catalog := k.image (fun b => b.image (relabel p))
end SecondStar
namespace SecondStar
private def dest0 : Array (Nat) := #[0,1,2,3,4,5,6,7]
private def idx0 : Array (Array Nat) := #[#[0],#[0],#[0,1,2,3,4,5,6,7],#[0,1,2,3,4,5,6,7],#[0,1,2,3,4,5,6,7],#[0,1,2,3,4,5,6,7],#[0,1,2,3,4,5,6,7],#[0,1,2,3,4,5,6,7,8,9]]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
theorem action0x0 : ∀ j : Fin 1, (label 0 j).image (relabel 0) = label 0 ((idx0[0]!)[j.val]!) := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
theorem action0x1 : ∀ j : Fin 1, (label 1 j).image (relabel 0) = label 1 ((idx0[1]!)[j.val]!) := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
theorem action0x2 : ∀ j : Fin 8, (label 2 j).image (relabel 0) = label 2 ((idx0[2]!)[j.val]!) := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
theorem action0x3 : ∀ j : Fin 8, (label 3 j).image (relabel 0) = label 3 ((idx0[3]!)[j.val]!) := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
theorem action0x4 : ∀ j : Fin 8, (label 4 j).image (relabel 0) = label 4 ((idx0[4]!)[j.val]!) := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
theorem action0x5 : ∀ j : Fin 8, (label 5 j).image (relabel 0) = label 5 ((idx0[5]!)[j.val]!) := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
theorem action0x6 : ∀ j : Fin 8, (label 6 j).image (relabel 0) = label 6 ((idx0[6]!)[j.val]!) := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
theorem action0x7 : ∀ j : Fin 10, (label 7 j).image (relabel 0) = label 7 ((idx0[7]!)[j.val]!) := by decide +kernel
private def dest1 : Array (Nat) := #[1,0,2,4,3,6,5,7]
private def idx1 : Array (Array Nat) := #[#[0],#[0],#[3,2,1,0,4,5,6,7],#[4,2,3,1,0,5,7,6],#[4,3,1,2,0,5,7,6],#[4,5,6,0,2,1,3,7],#[3,5,4,6,0,1,2,7],#[0,6,2,5,8,3,1,9,4,7]]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
theorem action1x0 : ∀ j : Fin 1, (label 0 j).image (relabel 1) = label 1 ((idx1[0]!)[j.val]!) := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
theorem action1x1 : ∀ j : Fin 1, (label 1 j).image (relabel 1) = label 0 ((idx1[1]!)[j.val]!) := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
theorem action1x2 : ∀ j : Fin 8, (label 2 j).image (relabel 1) = label 2 ((idx1[2]!)[j.val]!) := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
theorem action1x3 : ∀ j : Fin 8, (label 3 j).image (relabel 1) = label 4 ((idx1[3]!)[j.val]!) := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
theorem action1x4 : ∀ j : Fin 8, (label 4 j).image (relabel 1) = label 3 ((idx1[4]!)[j.val]!) := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
theorem action1x5 : ∀ j : Fin 8, (label 5 j).image (relabel 1) = label 6 ((idx1[5]!)[j.val]!) := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
theorem action1x6 : ∀ j : Fin 8, (label 6 j).image (relabel 1) = label 5 ((idx1[6]!)[j.val]!) := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
theorem action1x7 : ∀ j : Fin 10, (label 7 j).image (relabel 1) = label 7 ((idx1[7]!)[j.val]!) := by decide +kernel
private def dest2 : Array (Nat) := #[1,0,2,5,6,3,4,7]
private def idx2 : Array (Array Nat) := #[#[0],#[0],#[3,1,2,0,4,6,5,7],#[0,4,3,2,5,7,1,6],#[1,6,2,0,4,7,3,5],#[0,6,3,2,1,4,7,5],#[3,0,2,6,4,7,1,5],#[0,1,2,5,8,3,6,9,4,7]]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
theorem action2x0 : ∀ j : Fin 1, (label 0 j).image (relabel 2) = label 1 ((idx2[0]!)[j.val]!) := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
theorem action2x1 : ∀ j : Fin 1, (label 1 j).image (relabel 2) = label 0 ((idx2[1]!)[j.val]!) := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
theorem action2x2 : ∀ j : Fin 8, (label 2 j).image (relabel 2) = label 2 ((idx2[2]!)[j.val]!) := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
theorem action2x3 : ∀ j : Fin 8, (label 3 j).image (relabel 2) = label 5 ((idx2[3]!)[j.val]!) := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
theorem action2x4 : ∀ j : Fin 8, (label 4 j).image (relabel 2) = label 6 ((idx2[4]!)[j.val]!) := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
theorem action2x5 : ∀ j : Fin 8, (label 5 j).image (relabel 2) = label 3 ((idx2[5]!)[j.val]!) := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
theorem action2x6 : ∀ j : Fin 8, (label 6 j).image (relabel 2) = label 4 ((idx2[6]!)[j.val]!) := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
theorem action2x7 : ∀ j : Fin 10, (label 7 j).image (relabel 2) = label 7 ((idx2[7]!)[j.val]!) := by decide +kernel
private def dest3 : Array (Nat) := #[0,1,2,6,5,4,3,7]
private def idx3 : Array (Array Nat) := #[#[0],#[0],#[0,2,1,3,4,6,5,7],#[4,2,0,6,1,7,5,3],#[5,2,4,3,0,7,6,1],#[4,7,1,3,2,0,6,5],#[2,4,1,7,0,6,3,5],#[0,6,2,3,4,5,1,7,8,9]]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
theorem action3x0 : ∀ j : Fin 1, (label 0 j).image (relabel 3) = label 0 ((idx3[0]!)[j.val]!) := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
theorem action3x1 : ∀ j : Fin 1, (label 1 j).image (relabel 3) = label 1 ((idx3[1]!)[j.val]!) := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
theorem action3x2 : ∀ j : Fin 8, (label 2 j).image (relabel 3) = label 2 ((idx3[2]!)[j.val]!) := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
theorem action3x3 : ∀ j : Fin 8, (label 3 j).image (relabel 3) = label 6 ((idx3[3]!)[j.val]!) := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
theorem action3x4 : ∀ j : Fin 8, (label 4 j).image (relabel 3) = label 5 ((idx3[4]!)[j.val]!) := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
theorem action3x5 : ∀ j : Fin 8, (label 5 j).image (relabel 3) = label 4 ((idx3[5]!)[j.val]!) := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
theorem action3x6 : ∀ j : Fin 8, (label 6 j).image (relabel 3) = label 3 ((idx3[6]!)[j.val]!) := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
theorem action3x7 : ∀ j : Fin 10, (label 7 j).image (relabel 3) = label 7 ((idx3[7]!)[j.val]!) := by decide +kernel
private def destination (p i : Nat) := ((#[dest0,dest1,dest2,dest3])[p]!)[i]!
private def indexImage (p i j : Nat) := (((#[idx0,idx1,idx2,idx3])[p]!)[i]!)[j]!
private def mapCode (p n : Nat) : Nat := ((List.range 8).map fun i => indexImage p i (n / 16^i % 16) * 16^(destination p i)).sum
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
theorem orbitCoverage : ∀ a : Fin 8, ∀ b : Fin 8, ∀ c : Fin 10, let w := witness a b c; w = 0 ∨ mapCode ((w-1)%4) (inputCode a b c) = repCode ((w-1)/4) := by decide +kernel
end SecondStar
namespace SecondStarGeometry
private def stars : Finset (Finset (Fin 16)) := {{0,1,2,3}, {4,5,6,7}, {4,8,9,10}, {5,8,11,12}, {0,6,11,13}, {1,7,9,14}, {2,10,13,15}, {3,12,14,15}}
private def rows : Finset (Finset (Fin 16)) := (Finset.univ.powersetCard 2).filter fun r : Finset (Fin 16) =>
    ∀ s ∈ stars, (r ∩ s).card ≤ 1
private def V : Finset (Finset (Fin 16)) := stars ∪ rows
private def seed : Finset (Finset Nat) := {{34,132,1808,10305,53256},
    {17,72,6432,17026,41988},
    {15,240,5120,8704,18432,33024},
    {15,1808,4224,8224,16448,34816},
    {15,1088,6432,8320,16400,33280},
    {240,513,2056,4098,16640,41988},
    {240,257,516,3072,8194,53256},
    {20,264,5120,10305,17026,32800}}

private def mask (v : Finset (Fin 16)) : Nat := ∑ i ∈ v, 2 ^ i.val

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
theorem mask_injective : Function.Injective mask := by
  let f : Fin 16 ↪ Nat := ⟨Fin.val, Fin.val_injective⟩
  intro x y eq
  apply Finset.map_injective f
  apply Finset.geomSum_injective (n := 2) (by decide)
  simpa [f,mask] using eq

private def codes (k : Finset ↥V) := k.image (fun v => mask v.val)

private def ValidPairs (P : Finset (Fin 111)) (K : Fin 111 → Finset ↥V) :=
  ∀ x y : ↥V, x ≠ y →
    (Disjoint x.val y.val ↔ ∃! p, p ∈ P ∧ x ∈ K p ∧ y ∈ K p) ∧
    (∀ p ∈ P, x ∈ K p → y ∈ K p → Disjoint x.val y.val)

private def A : Finset (Fin 16) := {0,6,11,13}
private def B : Finset (Fin 16) := {1,7,9,14}

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem options {v : ↥V} (hit : 8 ∈ v.val)
    (da : Disjoint v.val A) (db : Disjoint v.val B) :
    v.val = {8,2} ∨ v.val = {8,3} ∨ v.val = {8,15} := by
  rcases Finset.mem_union.mp v.property with hs | hr
  · have rule : ∀ s ∈ stars, 8 ∈ s → Disjoint s A → Disjoint s B → False := by
      intro s hs
      simp only [stars, Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
    exact (rule _ hs hit da db).elim
  · obtain ⟨hc,legal⟩ := Finset.mem_filter.mp hr
    obtain ⟨i,j,ne,eq⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hc).2
    have shape : ∃ t : Fin 16, t ≠ 8 ∧ v.val = {8,t} := by
      rw [eq, Finset.mem_insert, Finset.mem_singleton] at hit
      rcases hit with rfl|rfl
      · exact ⟨j,Ne.symm ne,eq⟩
      · exact ⟨i,ne,eq.trans (Finset.pair_comm ..)⟩
    obtain ⟨t,ne,shape⟩ := shape
    rw [shape] at da db legal ⊢
    have rule : ∀ t : Fin 16, t ≠ 8 → Disjoint {8,t} A → Disjoint {8,t} B →
        ((({8,t} : Finset _) ∩ {4,8,9,10}).card ≤ 1) →
        ((({8,t} : Finset _) ∩ {5,8,11,12}).card ≤ 1) →
        t = 2 ∨ t = 3 ∨ t = 15 := by decide +kernel
    rcases rule t ne da db (legal _ (by decide +kernel)) (legal _ (by decide +kernel)) with rfl|rfl|rfl <;> simp

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
theorem saturates {P K} (pairs : ValidPairs P K) {p} (hp : p ∈ P)
    (weight : (K p).card + ((K p).filter fun x => x.val ∈ stars).card = 8) :
    (K p).biUnion Subtype.val = Finset.univ := by
  have sc : ∀ s ∈ stars, s.card = 4  := by
    intro s hs
    simp only [stars, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  have sizes (v : ↥V) : v.val.card = 2 + (if v.val ∈ stars then 2 else 0) := by
    split_ifs with h
    · exact sc _ h
    · have hr := (Finset.mem_union.mp v.property).resolve_left h
      exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hr).1).2
  apply Finset.eq_univ_of_card
  rw [Finset.card_biUnion (fun a ha b hb ne => (pairs a b ne).2 p hp ha hb)]
  simp_rw [sizes]
  rw [Finset.sum_add_distrib, ← Finset.sum_filter]
  simp only [Finset.sum_const, smul_eq_mul, Fintype.card_fin]
  omega

/- The unique block through the two anchor stars uses one of three rows at 8. -/
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
theorem anchor_rows {P K} (pairs : ValidPairs P K)
    (weight : ∀ p ∈ P, (K p).card + ((K p).filter fun x => x.val ∈ stars).card = 8) :
    ∃ p ∈ P, 10305 ∈ codes (K p) ∧ 17026 ∈ codes (K p) ∧
      (260 ∈ codes (K p) ∨ 264 ∈ codes (K p) ∨ 33024 ∈ codes (K p)) := by
  let a : ↥V := ⟨A, Finset.mem_union_left _ (by decide +kernel : A ∈ stars)⟩
  let b : ↥V := ⟨B, Finset.mem_union_left _ (by decide +kernel : B ∈ stars)⟩
  have ne : a ≠ b := fun h => (by decide : A ≠ B) (congrArg Subtype.val h)
  obtain ⟨p,⟨hp,ha,hb⟩,_⟩ := (pairs a b ne).1.mp (by decide +kernel : Disjoint A B)
  have all := saturates pairs hp (weight p hp)
  obtain ⟨v,hv,hit⟩ := Finset.mem_biUnion.mp
    (show (8 : Fin 16) ∈ (K p).biUnion Subtype.val by rw [all]; exact Finset.mem_univ _)
  have va : v ≠ a := fun h => (by decide : (8 : Fin 16) ∉ A) (by simpa only [h] using hit)
  have vb : v ≠ b := fun h => (by decide : (8 : Fin 16) ∉ B) (by simpa only [h] using hit)
  have mem (z : ↥V) (hz : z ∈ K p) : mask z.val ∈ codes (K p) := Finset.mem_image_of_mem _ hz
  refine ⟨p,hp,?_,?_,?_⟩
  · exact (by decide +kernel : mask A = 10305) ▸ mem a ha
  · exact (by decide +kernel : mask B = 17026) ▸ mem b hb
  · have m := mem v hv
    rcases options hit ((pairs v a va).2 p hp hv ha) ((pairs v b vb).2 p hp hv hb) with h|h|h
    · exact Or.inl (by simpa only [h,show mask {8,2} = 260 by decide +kernel] using m)
    · exact Or.inr (Or.inl (by simpa only [h,show mask {8,3} = 264 by decide +kernel] using m))
    · exact Or.inr (Or.inr (by simpa only [h,show mask {8,15} = 33024 by decide +kernel] using m))

private def supportRemainder (fixed : Finset (Finset (Fin 16))) := (fixed.biUnion id)ᶜ

private def completionPool (fixed : Finset (Finset (Fin 16))) := (supportRemainder fixed).powerset.filter fun s =>
  s ∈ stars ∨ (s.card = 2 ∧ (stars.filter fun t => 1 < (s ∩ t).card) = ∅)

private def completions (candidates : Finset (Finset (Fin 16))) :
    Nat → Finset (Fin 16) → Finset (Finset (Finset (Fin 16)))
  | 0, _ => {∅}
  | n+1, remaining =>
    if h : remaining.Nonempty then
      (candidates.filter fun t => remaining.min' h ∈ t ∧ t ⊆ remaining).biUnion fun t =>
        (completions candidates n (remaining \ t)).image (insert t)
    else {∅}

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem enumerates {pool a : Finset (Finset (Fin 16))} (sub : a ⊆ pool)
    (nonempty : ∀ s ∈ a, s.Nonempty)
    (dist : ∀ s ∈ a, ∀ t ∈ a, s ≠ t → Disjoint s t) (n : Nat) (bound : a.card ≤ n) :
    a ∈ completions pool n (a.biUnion id) := by
  induction n generalizing a with
  | zero =>
    have eq : a = ∅ := Finset.card_eq_zero.mp (by omega)
    simp [eq,completions]
  | succ n ih =>
    by_cases h : (a.biUnion id).Nonempty
    · simp only [completions,dif_pos h,Finset.mem_biUnion]
      obtain ⟨t,ht,hit⟩ := Finset.mem_biUnion.mp (Finset.min'_mem _ h)
      refine ⟨t,Finset.mem_filter.mpr ⟨sub ht,hit,fun i hi =>
        Finset.mem_biUnion.mpr ⟨t,ht,hi⟩⟩,Finset.mem_image.mpr ⟨a.erase t,?_,Finset.insert_erase ht⟩⟩
      have eq : (a.erase t).biUnion id = a.biUnion id \ t := by
        ext i
        simp only [Finset.mem_biUnion,Finset.mem_sdiff,Finset.mem_erase,id_eq]
        constructor
        · rintro ⟨s,⟨ne,hs⟩,hi⟩
          exact ⟨⟨s,hs,hi⟩,Finset.disjoint_left.mp (dist s hs t ht ne) hi⟩
        · rintro ⟨⟨s,hs,hi⟩,out⟩
          exact ⟨s,⟨fun e => out (e ▸ hi),hs⟩,hi⟩
      rw [← eq]
      apply ih (fun s hs => sub (Finset.mem_erase.mp hs).2)
        (fun s hs => nonempty s (Finset.mem_erase.mp hs).2)
        (fun s hs t ht => dist s (Finset.mem_erase.mp hs).2 t (Finset.mem_erase.mp ht).2)
      rw [Finset.card_erase_of_mem ht]
      omega
    · have eq : a = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro s hs
        obtain ⟨i,hi⟩ := nonempty s hs
        exact h ⟨i,Finset.mem_biUnion.mpr ⟨s,hs,hi⟩⟩
      simp [eq,completions]

private def blockDomain (base : Finset (Finset (Fin 16))) : Finset (Finset Nat) :=
  (completions (completionPool base) (completionPool base).card (supportRemainder base)).image
    fun r => (base ∪ r).image mask

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
theorem mem_blockDomain {P K} (pairs : ValidPairs P K) {p} (hp : p ∈ P)
    (w : (K p).card + ((K p).filter fun x => x.val ∈ stars).card = 8)
    (base : Finset (Finset (Fin 16)))
    (hits : ∀ s ∈ base, mask s ∈ codes (K p)) :
    codes (K p) ∈ blockDomain base := by
  classical
  let F := (K p).image Subtype.val
  have incl : base ⊆ F := by
    intro s hs
    obtain ⟨v,hv,eq⟩ := Finset.mem_image.mp (hits s hs)
    exact Finset.mem_image.mpr ⟨v,hv,mask_injective eq⟩
  let R := F \ base
  have sub : R ⊆ completionPool base := by
    intro s hs
    obtain ⟨sf,ns⟩ := Finset.mem_sdiff.mp hs
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp sf
    apply Finset.mem_filter.mpr
    constructor
    · apply Finset.mem_powerset.mpr
      intro i hi
      apply Finset.mem_compl.mpr
      intro bad
      obtain ⟨t,ht,hit⟩ := Finset.mem_biUnion.mp bad
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp (incl ht)
      exact Finset.disjoint_left.mp ((pairs v u (fun e => ns (e ▸ ht))).2 p hp hv hu) hi hit
    · rcases Finset.mem_union.mp v.property with h|h
      · exact Or.inl h
      · obtain ⟨a,b⟩ := Finset.mem_filter.mp h
        refine Or.inr ⟨(Finset.mem_powersetCard.mp a).2,Finset.eq_empty_iff_forall_notMem.mpr ?_⟩
        intro t ht
        obtain ⟨ht,bad⟩ := Finset.mem_filter.mp ht
        exact (Nat.not_lt_of_ge (b t ht)) bad
  have distinct : ∀ s ∈ R, ∀ t ∈ R, s ≠ t → Disjoint s t := by
    intro s hs t ht ne
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp hs).1
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp ht).1
    exact (pairs v u (fun e => ne (congrArg Subtype.val e))).2 p hp hv hu
  have cover : supportRemainder base ⊆ R.biUnion id := by
    intro i hi
    obtain ⟨v,hv,hit⟩ := Finset.mem_biUnion.mp
      (show i ∈ (K p).biUnion Subtype.val by rw [saturates pairs hp w]; exact Finset.mem_univ _)
    apply Finset.mem_biUnion.mpr
    exact ⟨v.val,Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem _ hv,
      fun h => Finset.mem_compl.mp hi (Finset.mem_biUnion.mpr ⟨v.val,h,hit⟩)⟩,hit⟩
  have eq : codes (K p) = (base ∪ R).image mask := by
    have e : base ∪ R = F := by dsimp [R]; grind
    rw [e]
    simp [codes,F,Finset.image_image, Function.comp_def]
  rw [eq]
  have unionEq : R.biUnion id = supportRemainder base := by
    apply Finset.Subset.antisymm _ cover
    intro i hi
    obtain ⟨s,hs,hit⟩ := Finset.mem_biUnion.mp hi
    exact Finset.mem_powerset.mp (Finset.mem_filter.mp (sub hs)).1 hit
  have neR : ∀ s ∈ R, s.Nonempty := by
    intro s hs
    rcases (Finset.mem_filter.mp (sub hs)).2 with h|h
    · have ne : ∅ ∉ stars := by decide +kernel
      exact Finset.nonempty_iff_ne_empty.mpr (fun e => ne (e ▸ h))
    · exact Finset.card_pos.mp (by omega)
  have cert := enumerates sub neR distinct (completionPool base).card (Finset.card_le_card sub)
  rw [unionEq] at cert
  exact Finset.mem_image_of_mem _ cert

private def pairLeft : Fin 5 → Finset (Fin 16) :=
  ![{0,1,2,3},
    {0,1,2,3},
    {0,1,2,3},
    {4,5,6,7},
    {4,5,6,7}]

private def pairRight : Fin 5 → Finset (Fin 16) :=
  ![{4,5,6,7},
    {4,8,9,10},
    {5,8,11,12},
    {2,10,13,15},
    {3,12,14,15}]

private def pairBase (i : Fin 5) : Finset (Finset (Fin 16)) := {pairLeft i, pairRight i}

private def pairBlocks : Fin 5 → Finset (Finset Nat) :=
  ![{{15,240,8448,4608,17408,34816},
     {15,240,8448,33280,5120,18432},
     {15,240,16640,8704,5120,34816},
     {15,240,16640,33280,3072,12288},
     {15,240,33024,2560,5120,24576},
     {15,240,33024,2560,17408,12288},
     {15,240,33024,4608,3072,24576},
     {15,240,33024,8704,5120,18432}},
    {{15,1808,8224,4160,32896,18432},
     {15,1808,8224,16448,4224,34816},
     {15,1808,8224,32832,4224,18432},
     {15,1808,16416,4160,8320,34816},
     {15,1808,16416,32832,2176,12288},
     {15,1808,32800,4160,2176,24576},
     {15,1808,32800,4160,8320,18432},
     {15,1808,32800,16448,2176,12288}},
    {{15,6432,8208,576,32896,17408},
     {15,6432,8208,16448,1152,33280},
     {15,6432,16400,1088,8320,33280},
     {15,6432,16400,1088,32896,8704},
     {15,6432,16400,32832,1152,8704},
     {15,6432,32784,576,1152,24576},
     {15,6432,32784,576,8320,17408},
     {15,6432,32784,16448,1152,8704}},
    {{240,41988,257,4098,520,18432},
     {240,41988,513,4098,264,18432},
     {240,41988,513,4098,2056,16640},
     {240,41988,4097,258,520,18432},
     {240,41988,4097,2050,520,16640},
     {240,41988,16385,258,2056,4608},
     {240,41988,16385,2050,264,4608},
     {240,41988,16385,4098,264,2560}},
    {{240,53256,257,1026,2052,8704},
     {240,53256,257,8194,516,3072},
     {240,53256,513,1026,2052,8448},
     {240,53256,513,8194,260,3072},
     {240,53256,1025,258,2052,8704},
     {240,53256,1025,2050,260,8704},
     {240,53256,1025,2050,516,8448},
     {240,53256,1025,8194,260,2560}}]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
theorem pair_domain (i : Fin 5) : blockDomain (pairBase i) = pairBlocks i := by
  fin_cases i
  · change blockDomain (pairBase 0) = pairBlocks 0
    unfold blockDomain
    rw [show supportRemainder (pairBase 0) = {8,9,10,11,12,13,14,15} by decide +kernel,
        show completionPool (pairBase 0) = {{8,13},{8,14},{8,15},{9,11},{9,12},{9,13},{9,15},{10,11},{10,12},{10,14},{11,14},{11,15},{12,13},{13,14}} by decide +kernel]
    decide +kernel
  · change blockDomain (pairBase 1) = pairBlocks 1
    unfold blockDomain
    rw [show supportRemainder (pairBase 1) = {5,6,7,11,12,13,14,15} by decide +kernel,
        show completionPool (pairBase 1) = {{5,13},{5,14},{5,15},{6,12},{6,14},{6,15},{7,11},{7,12},{7,13},{7,15},{11,14},{11,15},{12,13},{13,14}} by decide +kernel]
    decide +kernel
  · change blockDomain (pairBase 2) = pairBlocks 2
    unfold blockDomain
    rw [show supportRemainder (pairBase 2) = {4,6,7,9,10,13,14,15} by decide +kernel,
        show completionPool (pairBase 2) = {{4,13},{4,14},{4,15},{6,9},{6,10},{6,14},{6,15},{7,10},{7,13},{7,15},{9,13},{9,15},{10,14},{13,14}} by decide +kernel]
    decide +kernel
  · change blockDomain (pairBase 3) = pairBlocks 3
    unfold blockDomain
    rw [show supportRemainder (pairBase 3) = {0,1,3,8,9,11,12,14} by decide +kernel,
        show completionPool (pairBase 3) = {{0,8},{0,9},{0,12},{0,14},{1,8},{1,11},{1,12},{3,8},{3,9},{3,11},{8,14},{9,11},{9,12},{11,14}} by decide +kernel]
    decide +kernel
  · change blockDomain (pairBase 4) = pairBlocks 4
    unfold blockDomain
    rw [show supportRemainder (pairBase 4) = {0,1,2,8,9,10,11,13} by decide +kernel,
        show completionPool (pairBase 4) = {{0,8},{0,9},{0,10},{1,8},{1,10},{1,11},{1,13},{2,8},{2,9},{2,11},{8,13},{9,11},{9,13},{10,11}} by decide +kernel]
    decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
theorem code_inter {P K} (pairs : ValidPairs P K) {p q}
    (hp : p ∈ P) (hq : q ∈ P) (ne : p ≠ q) :
    (codes (K p) ∩ codes (K q)).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro i hi j hj
  by_contra diff
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hi).1
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hj).1
  have back {v : ↥V} (h : mask v.val ∈ codes (K q)) : v ∈ K q := by
    obtain ⟨u,hu,e⟩ := Finset.mem_image.mp h
    exact (show u = v from Subtype.ext (mask_injective e)) ▸ hu
  have xy : x ≠ y := fun e => diff (congrArg (fun v : ↥V => mask v.val) e)
  have uniq := (pairs x y xy).1.mp ((pairs x y xy).2 p hp hx hy)
  exact ne (uniq.unique ⟨hp,hx,hy⟩ ⟨hq,back (Finset.mem_inter.mp hi).2,
    back (Finset.mem_inter.mp hj).2⟩)
private def anchorBase : Finset (Finset (Fin 16)) := {{0,6,11,13},{1,7,9,14}}

private def Cover (P : Finset (Fin 111)) (K : Fin 111 → Finset ↥V) : Prop :=
  P.card = 95 ∧ (Finset.univ.filter fun p => p ∈ P ∧ ((K p).filter fun v => v.val ∈ stars).card = 3).card = 2 ∧
  (∀ p ∈ P, (K p).card + ((K p).filter fun v => v.val ∈ stars).card = 8) ∧ ValidPairs P K
private def Realized (P : Finset (Fin 111)) (K : Fin 111 → Finset ↥V) (b : Finset Nat) : Prop :=
  ∃ p ∈ P, codes (K p) = b

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
theorem pair_exists {P K} (pairs : ValidPairs P K) (weight : ∀ p ∈ P, (K p).card + ((K p).filter fun x => x.val ∈ stars).card = 8) (i : Fin 5) : ∃ q ∈ P, codes (K q) ∈ pairBlocks i := by
  have sl : ∀ j, pairLeft j ∈ stars := by decide +kernel
  have sr : ∀ j, pairRight j ∈ stars := by decide +kernel
  let x : ↥V := ⟨pairLeft i,Finset.mem_union_left _ (sl i)⟩
  let y : ↥V := ⟨pairRight i,Finset.mem_union_left _ (sr i)⟩
  have nd : ∀ j, pairLeft j ≠ pairRight j ∧ Disjoint (pairLeft j) (pairRight j) := by decide +kernel
  obtain ⟨q,⟨hq,hx,hy⟩,_⟩ := (pairs x y (fun e => (nd i).1 (congrArg Subtype.val e))).1.mp (nd i).2
  refine ⟨q,hq,pair_domain i ▸ mem_blockDomain pairs hq (weight q hq) _ ?_⟩
  intro s hs
  rcases Finset.mem_insert.mp hs with rfl|h
  · exact Finset.mem_image_of_mem (fun v : ↥V => mask v.val) hx
  · rw [Finset.mem_singleton.mp h]
    exact Finset.mem_image_of_mem (fun v : ↥V => mask v.val) hy

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
theorem anchor_exists {P K} (pairs : ValidPairs P K) (weight : ∀ p ∈ P, (K p).card + ((K p).filter fun x => x.val ∈ stars).card = 8) :
    ∃ p ∈ P, codes (K p) ∈ blockDomain anchorBase := by
  obtain ⟨p,hp,ha,hb,_⟩ := anchor_rows pairs weight
  refine ⟨p,hp,mem_blockDomain pairs hp (weight p hp) _ ?_⟩
  intro v hv
  simp only [anchorBase,Finset.mem_insert,Finset.mem_singleton] at hv
  rcases hv with rfl|rfl
  · exact (by decide +kernel : mask {0,6,11,13} = 10305) ▸ ha
  · exact (by decide +kernel : mask {1,7,9,14} = 17026) ▸ hb
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
theorem anchor_table : blockDomain anchorBase = SecondStar.label7.toList.toFinset := by
  unfold blockDomain
  rw [show supportRemainder anchorBase = {2,3,4,5,8,10,12,15} by decide +kernel,
      show completionPool anchorBase = {{2,4},{2,5},{2,8},{2,12},{3,4},{3,5},{3,8},{3,10},{4,12},{4,15},{5,10},{5,15},{8,15},{10,12}} by decide +kernel]
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
theorem labelIndex5 (b : Finset Nat) (mem : b ∈ pairBlocks 3) : ∃ i : Fin 8, b = SecondStar.label5[i.val]! := by
  have hs : pairBlocks 3 = Finset.univ.image (fun i : Fin 8 => SecondStar.label5[i.val]!) := by decide +kernel
  rw [hs] at mem
  obtain ⟨i,_,e⟩ := Finset.mem_image.mp mem
  exact ⟨i,e.symm⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
theorem labelIndex6 (b : Finset Nat) (mem : b ∈ pairBlocks 4) : ∃ i : Fin 8, b = SecondStar.label6[i.val]! := by
  have hs : pairBlocks 4 = Finset.univ.image (fun i : Fin 8 => SecondStar.label6[i.val]!) := by decide +kernel
  rw [hs] at mem
  obtain ⟨i,_,e⟩ := Finset.mem_image.mp mem
  exact ⟨i,e.symm⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
theorem labelIndex7 (b : Finset Nat) (mem : b ∈ SecondStar.label7.toList.toFinset) : ∃ i : Fin 10, b = SecondStar.label7[i.val]! := by
  have hs : SecondStar.label7.toList.toFinset = Finset.univ.image (fun i : Fin 10 => SecondStar.label7[i.val]!) := by decide +kernel
  rw [hs] at mem
  obtain ⟨i,_,e⟩ := Finset.mem_image.mp mem
  exact ⟨i,e.symm⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
theorem distinct_bound {P K} (pairs : ValidPairs P K) {a b} (ha : Realized P K a)
    (hb : Realized P K b) (ne : a ≠ b) : (a ∩ b).card ≤ 1 := by
  obtain ⟨p,hp,ep⟩ := ha
  obtain ⟨q,hq,eq⟩ := hb
  have diff : p ≠ q := by rintro rfl; exact ne (ep.symm.trans eq)
  simpa only [ep,eq] using code_inter pairs hp hq diff
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
theorem separatePrefix5 : ∀ j : Fin 8, ∀ t ∈ SecondStar.seedPrefix.toList, SecondStar.label5[j.val]! ≠ t := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
theorem separatePrefix6 : ∀ j : Fin 8, ∀ t ∈ SecondStar.seedPrefix.toList, SecondStar.label6[j.val]! ≠ t := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
theorem separatePrefix7 : ∀ j : Fin 10, ∀ t ∈ SecondStar.seedPrefix.toList, SecondStar.label7[j.val]! ≠ t := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
theorem separate56 : ∀ j : Fin 8, ∀ k : Fin 8, SecondStar.label5[j.val]! ≠ SecondStar.label6[k.val]! := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
theorem separate57 : ∀ j : Fin 8, ∀ k : Fin 10, SecondStar.label5[j.val]! ≠ SecondStar.label7[k.val]! := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
theorem separate67 : ∀ j : Fin 8, ∀ k : Fin 10, SecondStar.label6[j.val]! ≠ SecondStar.label7[k.val]! := by decide +kernel

end SecondStarGeometry
namespace SecondStarGeometry
open SecondStar
private def knownCodes : Finset Nat := {15,17,18,20,24,33,34,36,40,66,68,72,129,132,136,240,257,258,260,264,320,384,513,516,520,544,576,1025,1026,1032,1056,1088,1152,1808,2050,2052,2056,2064,2176,2560,3072,4097,4098,4100,4112,4160,4224,4608,5120,6432,8194,8200,8208,8224,8320,8448,8704,10305,12288,16385,16388,16400,16416,16448,16640,17026,17408,18432,24576,32769,32770,32784,32800,32832,32896,33024,33280,34816,41988,53256}
private def decodeCode (n : Nat) : Finset (Fin 16) := Finset.univ.filter fun i => n.testBit i.val
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
theorem knownCatalog (n : Nat) : ∀ b ∈ catalog n, ∀ t ∈ b, t ∈ knownCodes := by
  have table : ∀ i : Fin 8, ∀ j : Fin 16, ∀ t ∈ label i j, t ∈ knownCodes := by decide +kernel
  intro b hb t ht
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hb)
  exact table ⟨i,List.mem_range.mp hi⟩ ⟨_,Nat.mod_lt _ (by decide)⟩ t ht
end SecondStarGeometry
namespace SecondStarGeometry
open SecondStar
namespace P0
private def perm (i : Fin 16) : Fin 16 :=
  ![0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15] i

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem invol : Function.Involutive perm := by
  unfold Function.Involutive
  decide +kernel
private def e := invol.toPerm perm
private def flip (s : Finset (Fin 16)) := s.map e.toEmbedding
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem twice (s) : flip (flip s) = s := by
  ext i
  simp [flip,e,Function.Involutive.toPerm,Finset.mem_map_equiv, invol i]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem star_image : stars.image flip = stars := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem star_iff (s) : flip s ∈ stars ↔ s ∈ stars := by
  have forward (a) (ha : a ∈ stars) : flip a ∈ stars :=
    star_image ▸ Finset.mem_image_of_mem flip ha
  exact ⟨fun h => twice s ▸ forward _ h, forward _⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem preserves {s} (hs : s ∈ V) : flip s ∈ V := by
  rcases Finset.mem_union.mp hs with h|h
  · exact Finset.mem_union_left _ ((star_iff _).2 h)
  apply Finset.mem_union_right
  obtain ⟨hcard,hinter⟩ := Finset.mem_filter.mp h
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, ?_⟩
  · simpa [flip] using (Finset.mem_powersetCard.mp hcard).2
  · intro t ht
    have bound := hinter (flip t) ((star_iff _).2 ht)
    have eq : flip (s ∩ flip t) = flip s ∩ t := by
      rw [flip, Finset.map_inter]
      change flip s ∩ flip (flip t) = flip s ∩ t
      rw [twice]
    rw [← eq]
    simpa [flip] using bound

private def swap (x : ↥V) : ↥V := ⟨flip x.val, preserves x.property⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem swap_twice (x) : swap (swap x) = x := Subtype.ext (twice x.val)
private def vPerm := (show Function.Involutive swap from swap_twice).toPerm swap
private def reflect (k : Finset ↥V) := k.map vPerm.toEmbedding
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem mem_reflect (x) (k) : swap x ∈ reflect k ↔ x ∈ k :=
  Finset.mem_map' vPerm.toEmbedding
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem star_count (k : Finset ↥V) :
    ((reflect k).filter fun x => x.val ∈ stars).card =
    (k.filter fun x => x.val ∈ stars).card := by
  rw [reflect, Finset.filter_map]
  simp only [Finset.card_map]
  congr 1
  apply Finset.filter_congr
  intro x _
  exact star_iff _

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem disj (x y : ↥V) :
    Disjoint (swap x).val (swap y).val ↔ Disjoint x.val y.val := by
  change Disjoint (x.val.map e.toEmbedding) (y.val.map e.toEmbedding) ↔ _
  simp

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem reflect_pairs {P K} (h : ValidPairs P K) :
    ValidPairs P (fun p => reflect (K p)) := by
  intro x y ne
  obtain ⟨a,rfl⟩ := (show Function.Surjective swap from fun x => ⟨swap x,swap_twice x⟩) x
  obtain ⟨b,rfl⟩ := (show Function.Surjective swap from fun x => ⟨swap x,swap_twice x⟩) y
  simpa only [disj,mem_reflect] using h a b (fun e => ne (congrArg swap e))


set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem codeTable : ∀ n ∈ knownCodes, mask (decodeCode n) = n ∧ mask (flip (decodeCode n)) = relabel 0 n := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
theorem preserves_catalog {P K} (cover : Cover P K) (catalog : Finset (Finset Nat))
    (known : ∀ b ∈ catalog, ∀ n ∈ b, n ∈ knownCodes) (realized : ∀ b ∈ catalog, Realized P K b) :
    ∃ L, Cover P L ∧ ∀ b ∈ move 0 catalog, Realized P L b := by
  let L := fun p => reflect (K p)
  refine ⟨L,⟨cover.1,?_,?_,reflect_pairs cover.2.2.2⟩,?_⟩
  · simpa only [L,star_count] using cover.2.1
  · intro p hp
    change (reflect (K p)).card + ((reflect (K p)).filter _).card = 8
    rw [star_count,reflect,Finset.card_map]
    exact cover.2.2.1 p hp
  · intro b hb
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨p,hp,eq⟩ := realized t ht
    refine ⟨p,hp,?_⟩
    rw [←eq]
    change codes (reflect (K p)) = _
    simp only [codes,reflect,Finset.map_eq_image,Finset.image_image]
    apply Finset.image_congr
    intro x hx
    have h := codeTable (mask x.val) (known t ht (mask x.val) (eq ▸ Finset.mem_image_of_mem _ hx))
    have same : decodeCode (mask x.val) = x.val := mask_injective h.1
    change mask (flip x.val) = relabel 0 (mask x.val)
    simpa only [same] using h.2
end P0
end SecondStarGeometry
namespace SecondStarGeometry
open SecondStar
namespace P1
private def perm (i : Fin 16) : Fin 16 :=
  ![1,0,3,2,5,4,7,6,8,11,12,9,10,14,13,15] i

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem invol : Function.Involutive perm := by
  unfold Function.Involutive
  decide +kernel
private def e := invol.toPerm perm
private def flip (s : Finset (Fin 16)) := s.map e.toEmbedding
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem twice (s) : flip (flip s) = s := by
  ext i
  simp [flip,e,Function.Involutive.toPerm,Finset.mem_map_equiv, invol i]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem star_image : stars.image flip = stars := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem star_iff (s) : flip s ∈ stars ↔ s ∈ stars := by
  have forward (a) (ha : a ∈ stars) : flip a ∈ stars :=
    star_image ▸ Finset.mem_image_of_mem flip ha
  exact ⟨fun h => twice s ▸ forward _ h, forward _⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem preserves {s} (hs : s ∈ V) : flip s ∈ V := by
  rcases Finset.mem_union.mp hs with h|h
  · exact Finset.mem_union_left _ ((star_iff _).2 h)
  apply Finset.mem_union_right
  obtain ⟨hcard,hinter⟩ := Finset.mem_filter.mp h
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, ?_⟩
  · simpa [flip] using (Finset.mem_powersetCard.mp hcard).2
  · intro t ht
    have bound := hinter (flip t) ((star_iff _).2 ht)
    have eq : flip (s ∩ flip t) = flip s ∩ t := by
      rw [flip, Finset.map_inter]
      change flip s ∩ flip (flip t) = flip s ∩ t
      rw [twice]
    rw [← eq]
    simpa [flip] using bound

private def swap (x : ↥V) : ↥V := ⟨flip x.val, preserves x.property⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem swap_twice (x) : swap (swap x) = x := Subtype.ext (twice x.val)
private def vPerm := (show Function.Involutive swap from swap_twice).toPerm swap
private def reflect (k : Finset ↥V) := k.map vPerm.toEmbedding
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem mem_reflect (x) (k) : swap x ∈ reflect k ↔ x ∈ k :=
  Finset.mem_map' vPerm.toEmbedding
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem star_count (k : Finset ↥V) :
    ((reflect k).filter fun x => x.val ∈ stars).card =
    (k.filter fun x => x.val ∈ stars).card := by
  rw [reflect, Finset.filter_map]
  simp only [Finset.card_map]
  congr 1
  apply Finset.filter_congr
  intro x _
  exact star_iff _

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem disj (x y : ↥V) :
    Disjoint (swap x).val (swap y).val ↔ Disjoint x.val y.val := by
  change Disjoint (x.val.map e.toEmbedding) (y.val.map e.toEmbedding) ↔ _
  simp

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem reflect_pairs {P K} (h : ValidPairs P K) :
    ValidPairs P (fun p => reflect (K p)) := by
  intro x y ne
  obtain ⟨a,rfl⟩ := (show Function.Surjective swap from fun x => ⟨swap x,swap_twice x⟩) x
  obtain ⟨b,rfl⟩ := (show Function.Surjective swap from fun x => ⟨swap x,swap_twice x⟩) y
  simpa only [disj,mem_reflect] using h a b (fun e => ne (congrArg swap e))


set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem codeTable : ∀ n ∈ knownCodes, mask (decodeCode n) = n ∧ mask (flip (decodeCode n)) = relabel 1 n := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
theorem preserves_catalog {P K} (cover : Cover P K) (catalog : Finset (Finset Nat))
    (known : ∀ b ∈ catalog, ∀ n ∈ b, n ∈ knownCodes) (realized : ∀ b ∈ catalog, Realized P K b) :
    ∃ L, Cover P L ∧ ∀ b ∈ move 1 catalog, Realized P L b := by
  let L := fun p => reflect (K p)
  refine ⟨L,⟨cover.1,?_,?_,reflect_pairs cover.2.2.2⟩,?_⟩
  · simpa only [L,star_count] using cover.2.1
  · intro p hp
    change (reflect (K p)).card + ((reflect (K p)).filter _).card = 8
    rw [star_count,reflect,Finset.card_map]
    exact cover.2.2.1 p hp
  · intro b hb
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨p,hp,eq⟩ := realized t ht
    refine ⟨p,hp,?_⟩
    rw [←eq]
    change codes (reflect (K p)) = _
    simp only [codes,reflect,Finset.map_eq_image,Finset.image_image]
    apply Finset.image_congr
    intro x hx
    have h := codeTable (mask x.val) (known t ht (mask x.val) (eq ▸ Finset.mem_image_of_mem _ hx))
    have same : decodeCode (mask x.val) = x.val := mask_injective h.1
    change mask (flip x.val) = relabel 1 (mask x.val)
    simpa only [same] using h.2
end P1
end SecondStarGeometry
namespace SecondStarGeometry
open SecondStar
namespace P2
private def perm (i : Fin 16) : Fin 16 :=
  ![7,6,4,5,2,3,1,0,15,13,10,14,12,9,11,8] i

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem invol : Function.Involutive perm := by
  unfold Function.Involutive
  decide +kernel
private def e := invol.toPerm perm
private def flip (s : Finset (Fin 16)) := s.map e.toEmbedding
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem twice (s) : flip (flip s) = s := by
  ext i
  simp [flip,e,Function.Involutive.toPerm,Finset.mem_map_equiv, invol i]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem star_image : stars.image flip = stars := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem star_iff (s) : flip s ∈ stars ↔ s ∈ stars := by
  have forward (a) (ha : a ∈ stars) : flip a ∈ stars :=
    star_image ▸ Finset.mem_image_of_mem flip ha
  exact ⟨fun h => twice s ▸ forward _ h, forward _⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem preserves {s} (hs : s ∈ V) : flip s ∈ V := by
  rcases Finset.mem_union.mp hs with h|h
  · exact Finset.mem_union_left _ ((star_iff _).2 h)
  apply Finset.mem_union_right
  obtain ⟨hcard,hinter⟩ := Finset.mem_filter.mp h
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, ?_⟩
  · simpa [flip] using (Finset.mem_powersetCard.mp hcard).2
  · intro t ht
    have bound := hinter (flip t) ((star_iff _).2 ht)
    have eq : flip (s ∩ flip t) = flip s ∩ t := by
      rw [flip, Finset.map_inter]
      change flip s ∩ flip (flip t) = flip s ∩ t
      rw [twice]
    rw [← eq]
    simpa [flip] using bound

private def swap (x : ↥V) : ↥V := ⟨flip x.val, preserves x.property⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem swap_twice (x) : swap (swap x) = x := Subtype.ext (twice x.val)
private def vPerm := (show Function.Involutive swap from swap_twice).toPerm swap
private def reflect (k : Finset ↥V) := k.map vPerm.toEmbedding
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem mem_reflect (x) (k) : swap x ∈ reflect k ↔ x ∈ k :=
  Finset.mem_map' vPerm.toEmbedding
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem star_count (k : Finset ↥V) :
    ((reflect k).filter fun x => x.val ∈ stars).card =
    (k.filter fun x => x.val ∈ stars).card := by
  rw [reflect, Finset.filter_map]
  simp only [Finset.card_map]
  congr 1
  apply Finset.filter_congr
  intro x _
  exact star_iff _

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem disj (x y : ↥V) :
    Disjoint (swap x).val (swap y).val ↔ Disjoint x.val y.val := by
  change Disjoint (x.val.map e.toEmbedding) (y.val.map e.toEmbedding) ↔ _
  simp

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem reflect_pairs {P K} (h : ValidPairs P K) :
    ValidPairs P (fun p => reflect (K p)) := by
  intro x y ne
  obtain ⟨a,rfl⟩ := (show Function.Surjective swap from fun x => ⟨swap x,swap_twice x⟩) x
  obtain ⟨b,rfl⟩ := (show Function.Surjective swap from fun x => ⟨swap x,swap_twice x⟩) y
  simpa only [disj,mem_reflect] using h a b (fun e => ne (congrArg swap e))


set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem codeTable : ∀ n ∈ knownCodes, mask (decodeCode n) = n ∧ mask (flip (decodeCode n)) = relabel 2 n := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
theorem preserves_catalog {P K} (cover : Cover P K) (catalog : Finset (Finset Nat))
    (known : ∀ b ∈ catalog, ∀ n ∈ b, n ∈ knownCodes) (realized : ∀ b ∈ catalog, Realized P K b) :
    ∃ L, Cover P L ∧ ∀ b ∈ move 2 catalog, Realized P L b := by
  let L := fun p => reflect (K p)
  refine ⟨L,⟨cover.1,?_,?_,reflect_pairs cover.2.2.2⟩,?_⟩
  · simpa only [L,star_count] using cover.2.1
  · intro p hp
    change (reflect (K p)).card + ((reflect (K p)).filter _).card = 8
    rw [star_count,reflect,Finset.card_map]
    exact cover.2.2.1 p hp
  · intro b hb
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨p,hp,eq⟩ := realized t ht
    refine ⟨p,hp,?_⟩
    rw [←eq]
    change codes (reflect (K p)) = _
    simp only [codes,reflect,Finset.map_eq_image,Finset.image_image]
    apply Finset.image_congr
    intro x hx
    have h := codeTable (mask x.val) (known t ht (mask x.val) (eq ▸ Finset.mem_image_of_mem _ hx))
    have same : decodeCode (mask x.val) = x.val := mask_injective h.1
    change mask (flip x.val) = relabel 2 (mask x.val)
    simpa only [same] using h.2
end P2
end SecondStarGeometry
namespace SecondStarGeometry
open SecondStar
namespace P3
private def perm (i : Fin 16) : Fin 16 :=
  ![6,7,5,4,3,2,0,1,15,14,12,13,10,11,9,8] i

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem invol : Function.Involutive perm := by
  unfold Function.Involutive
  decide +kernel
private def e := invol.toPerm perm
private def flip (s : Finset (Fin 16)) := s.map e.toEmbedding
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem twice (s) : flip (flip s) = s := by
  ext i
  simp [flip,e,Function.Involutive.toPerm,Finset.mem_map_equiv, invol i]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem star_image : stars.image flip = stars := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem star_iff (s) : flip s ∈ stars ↔ s ∈ stars := by
  have forward (a) (ha : a ∈ stars) : flip a ∈ stars :=
    star_image ▸ Finset.mem_image_of_mem flip ha
  exact ⟨fun h => twice s ▸ forward _ h, forward _⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem preserves {s} (hs : s ∈ V) : flip s ∈ V := by
  rcases Finset.mem_union.mp hs with h|h
  · exact Finset.mem_union_left _ ((star_iff _).2 h)
  apply Finset.mem_union_right
  obtain ⟨hcard,hinter⟩ := Finset.mem_filter.mp h
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, ?_⟩
  · simpa [flip] using (Finset.mem_powersetCard.mp hcard).2
  · intro t ht
    have bound := hinter (flip t) ((star_iff _).2 ht)
    have eq : flip (s ∩ flip t) = flip s ∩ t := by
      rw [flip, Finset.map_inter]
      change flip s ∩ flip (flip t) = flip s ∩ t
      rw [twice]
    rw [← eq]
    simpa [flip] using bound

private def swap (x : ↥V) : ↥V := ⟨flip x.val, preserves x.property⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem swap_twice (x) : swap (swap x) = x := Subtype.ext (twice x.val)
private def vPerm := (show Function.Involutive swap from swap_twice).toPerm swap
private def reflect (k : Finset ↥V) := k.map vPerm.toEmbedding
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem mem_reflect (x) (k) : swap x ∈ reflect k ↔ x ∈ k :=
  Finset.mem_map' vPerm.toEmbedding
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem star_count (k : Finset ↥V) :
    ((reflect k).filter fun x => x.val ∈ stars).card =
    (k.filter fun x => x.val ∈ stars).card := by
  rw [reflect, Finset.filter_map]
  simp only [Finset.card_map]
  congr 1
  apply Finset.filter_congr
  intro x _
  exact star_iff _

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem disj (x y : ↥V) :
    Disjoint (swap x).val (swap y).val ↔ Disjoint x.val y.val := by
  change Disjoint (x.val.map e.toEmbedding) (y.val.map e.toEmbedding) ↔ _
  simp

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem reflect_pairs {P K} (h : ValidPairs P K) :
    ValidPairs P (fun p => reflect (K p)) := by
  intro x y ne
  obtain ⟨a,rfl⟩ := (show Function.Surjective swap from fun x => ⟨swap x,swap_twice x⟩) x
  obtain ⟨b,rfl⟩ := (show Function.Surjective swap from fun x => ⟨swap x,swap_twice x⟩) y
  simpa only [disj,mem_reflect] using h a b (fun e => ne (congrArg swap e))


set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem codeTable : ∀ n ∈ knownCodes, mask (decodeCode n) = n ∧ mask (flip (decodeCode n)) = relabel 3 n := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
theorem preserves_catalog {P K} (cover : Cover P K) (catalog : Finset (Finset Nat))
    (known : ∀ b ∈ catalog, ∀ n ∈ b, n ∈ knownCodes) (realized : ∀ b ∈ catalog, Realized P K b) :
    ∃ L, Cover P L ∧ ∀ b ∈ move 3 catalog, Realized P L b := by
  let L := fun p => reflect (K p)
  refine ⟨L,⟨cover.1,?_,?_,reflect_pairs cover.2.2.2⟩,?_⟩
  · simpa only [L,star_count] using cover.2.1
  · intro p hp
    change (reflect (K p)).card + ((reflect (K p)).filter _).card = 8
    rw [star_count,reflect,Finset.card_map]
    exact cover.2.2.1 p hp
  · intro b hb
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨p,hp,eq⟩ := realized t ht
    refine ⟨p,hp,?_⟩
    rw [←eq]
    change codes (reflect (K p)) = _
    simp only [codes,reflect,Finset.map_eq_image,Finset.image_image]
    apply Finset.image_congr
    intro x hx
    have h := codeTable (mask x.val) (known t ht (mask x.val) (eq ▸ Finset.mem_image_of_mem _ hx))
    have same : decodeCode (mask x.val) = x.val := mask_injective h.1
    change mask (flip x.val) = relabel 3 (mask x.val)
    simpa only [same] using h.2
end P3
end SecondStarGeometry
namespace SecondStarGeometry
open SecondStar
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
theorem preserves_catalog (j : Fin 4) {P K} (cover : Cover P K) (catalog : Finset (Finset Nat)) (known : ∀ b ∈ catalog, ∀ n ∈ b, n ∈ knownCodes) (h : ∀ b ∈ catalog, Realized P K b) : ∃ L, Cover P L ∧ ∀ b ∈ move j catalog, Realized P L b := by
  fin_cases j
  · exact P0.preserves_catalog cover catalog known h
  · exact P1.preserves_catalog cover catalog known h
  · exact P2.preserves_catalog cover catalog known h
  · exact P3.preserves_catalog cover catalog known h
end SecondStarGeometry

/- Every first-star counterexample gives a realized tuple. A single chosen orbit image suffices for each tuple. -/
namespace SecondStarGeometry
private def Excluded (k : SecondStar.Catalog) := ¬ ∃ P K, Cover P K ∧ ∀ t ∈ k, Realized P K t
end SecondStarGeometry
namespace FirstStar
open SecondStar SecondStarGeometry
private structure Pick where
  a : Fin 8
  b : Fin 8
  c : Fin 8
  d : Fin 8
  e : Fin 8
  f : Fin 10
private def raw (k : Pick) : Catalog := {label 0 0,label 1 0,label 2 k.a,label 3 k.b,label 4 k.c,label 5 k.d,label 6 k.e,label 7 k.f}
private def code (k : Pick) := k.a.val * 256 + k.b.val * 4096 + k.c.val * 65536 + k.d.val * 1048576 + k.e.val * 16777216 + k.f.val * 268435456

private def orientation (k : Pick) : Fin 4 :=
  [1,2,3].foldl (fun (a b : Fin 4) => if mapCode b (code k) < mapCode a (code k) then b else a) 0
private def canonical (k : Pick) : Catalog := move (orientation k) (raw k)
private def compatible (k : Pick) := ∀ s ∈ raw k, ∀ t ∈ raw k, s ≠ t → (s ∩ t).card ≤ 1
private def missing (k : Pick) := ¬ (k.a.val = 7 ∧ k.b.val = 1 ∧ k.c.val = 2)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
theorem rawKnown (k : Pick) : ∀ b ∈ raw k, ∀ n ∈ b, n ∈ knownCodes := by
  have h : ∀ i : Fin 8, ∀ j : Fin 16, ∀ n ∈ label i j, n ∈ knownCodes := by decide +kernel
  intro b hb n hn
  simp only [raw,Finset.mem_insert,Finset.mem_singleton] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact h 0 0 n hn
  · exact h 1 0 n hn
  · exact h 2 ⟨k.a.val,by have := k.a.isLt; omega⟩ n hn
  · exact h 3 ⟨k.b.val,by have := k.b.isLt; omega⟩ n hn
  · exact h 4 ⟨k.c.val,by have := k.c.isLt; omega⟩ n hn
  · exact h 5 ⟨k.d.val,by have := k.d.isLt; omega⟩ n hn
  · exact h 6 ⟨k.e.val,by have := k.e.isLt; omega⟩ n hn
  · exact h 7 ⟨k.f.val,by have := k.f.isLt; omega⟩ n hn
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
theorem index2 (s : Block) (m : s ∈ pairBlocks 0) : ∃ j : Fin 8, s = label 2 j := by
  have tab : pairBlocks 0 = Finset.univ.image (fun j : Fin 8 => label 2 j) := by decide +kernel
  rw [tab] at m
  obtain ⟨j,_,e⟩ := Finset.mem_image.mp m
  exact ⟨j,e.symm⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
theorem index3 (s : Block) (m : s ∈ pairBlocks 1) : ∃ j : Fin 8, s = label 3 j := by
  have tab : pairBlocks 1 = Finset.univ.image (fun j : Fin 8 => label 3 j) := by decide +kernel
  rw [tab] at m
  obtain ⟨j,_,e⟩ := Finset.mem_image.mp m
  exact ⟨j,e.symm⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
theorem index4 (s : Block) (m : s ∈ pairBlocks 2) : ∃ j : Fin 8, s = label 4 j := by
  have tab : pairBlocks 2 = Finset.univ.image (fun j : Fin 8 => label 4 j) := by decide +kernel
  rw [tab] at m
  obtain ⟨j,_,e⟩ := Finset.mem_image.mp m
  exact ⟨j,e.symm⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
theorem view5 : ∀ j : Fin 8, label 5 j = label5[j.val]! := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
theorem view6 : ∀ j : Fin 8, label 6 j = label6[j.val]! := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
theorem view7 : ∀ j : Fin 10, label 7 j = label7[j.val]! := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
theorem ofCanonical (excluded : ∀ k : Pick, missing k → compatible k → Excluded (canonical k)) : OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1.H1 := by
  rintro ⟨P,K,cover,⟨ta,tb⟩,absent⟩
  have h : Cover P K := cover
  obtain ⟨pa,hpa,qa⟩ := pair_exists h.2.2.2 h.2.2.1 0
  obtain ⟨a,ea⟩ := index2 _ qa
  have ra : Realized P K (label 2 a) := ⟨pa,hpa,ea⟩
  obtain ⟨pb,hpb,qb⟩ := pair_exists h.2.2.2 h.2.2.1 1
  obtain ⟨b,eb⟩ := index3 _ qb
  have rb : Realized P K (label 3 b) := ⟨pb,hpb,eb⟩
  obtain ⟨pc,hpc,qc⟩ := pair_exists h.2.2.2 h.2.2.1 2
  obtain ⟨c,ec⟩ := index4 _ qc
  have rc : Realized P K (label 4 c) := ⟨pc,hpc,ec⟩
  obtain ⟨pd,hpd,qd⟩ := pair_exists h.2.2.2 h.2.2.1 3
  obtain ⟨d,ed⟩ := labelIndex5 _ qd
  rw [←view5] at ed
  have rd : Realized P K (label 5 d) := ⟨pd,hpd,ed⟩
  obtain ⟨pe,hpe,qe⟩ := pair_exists h.2.2.2 h.2.2.1 4
  obtain ⟨e,ee⟩ := labelIndex6 _ qe
  rw [←view6] at ee
  have re : Realized P K (label 6 e) := ⟨pe,hpe,ee⟩
  obtain ⟨pf,hpf,qf⟩ := anchor_exists h.2.2.2 h.2.2.1
  rw [anchor_table] at qf
  obtain ⟨f,ef⟩ := labelIndex7 _ qf
  rw [←view7] at ef
  have rf : Realized P K (label 7 f) := ⟨pf,hpf,ef⟩
  let k : Pick := ⟨a,b,c,d,e,f⟩
  have placed : ∀ t ∈ raw k, Realized P K t := by
    intro t ht
    simp only [raw,Finset.mem_insert,Finset.mem_singleton] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ta
    · exact tb
    · exact ra
    · exact rb
    · exact rc
    · exact rd
    · exact re
    · exact rf
  have absentKey : missing k := by
    rintro ⟨ea,eb,ec⟩
    have a7 : a = 7 := Fin.ext ea
    have b1 : b = 1 := Fin.ext eb
    have c2 : c = 2 := Fin.ext ec
    subst a; subst b; subst c
    apply absent
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl|ht
    · exact ra
    rcases Finset.mem_insert.mp ht with rfl|ht
    · exact rb
    · rw [Finset.mem_singleton.mp ht]; exact rc
  have good : compatible k := by
    intro s hs t ht ne
    exact distinct_bound h.2.2.2 (placed s hs) (placed t ht) ne
  obtain ⟨L,hL,known⟩ := preserves_catalog (orientation k) h (raw k) (rawKnown k) placed
  exact excluded k absentKey good ⟨P,L,hL,known⟩
end FirstStar

/- Reuse the seeded, second-star and last-anchor statements for the first-star branch. -/
namespace FirstStar
open SecondStar SecondStarGeometry
private def b0 : Block := {34,132,1808,10305,53256}
private def b1 : Block := {17,72,6432,17026,41988}
private def b2 : Block := {15,240,5120,8704,18432,33024}
private def b3 : Block := {15,1808,4224,8224,16448,34816}
private def b4 : Block := {15,1088,6432,8320,16400,33280}
private def b5 : Block := {240,513,2056,4098,16640,41988}
private def b6 : Block := {240,257,516,3072,8194,53256}
private def b7 : Block := {20,264,5120,10305,17026,32800}

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
theorem canonicalKnown (k : Pick) : ∀ b ∈ canonical k, ∀ n ∈ b, n ∈ knownCodes := by
  have stable : ∀ p : Fin 4, ∀ n ∈ knownCodes, relabel p n ∈ knownCodes := by decide +kernel
  intro b hb n hn
  obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp hn
  exact stable (orientation k) m (rawKnown k s hs m hm)
private def reaches (k : Pick) := ∃ g : Fin 4, seedPrefix.toList.toFinset ⊆ move g (canonical k)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
theorem excludedPrefix (seed : OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R2.H2) (second : OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1.H2) (last : OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1.H3) {P K}
    (h : Cover P K) (prefixIn : ∀ t ∈ seedPrefix.toList, Realized P K t) : False := by
  have ta : Realized P K b0 := prefixIn _ (by decide +kernel)
  have tb : Realized P K b1 := prefixIn _ (by decide +kernel)
  have first : ∀ t ∈ ({b2,b3,b4} : Catalog), Realized P K t := by
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl|ht
    · exact prefixIn _ (by decide +kernel)
    rcases Finset.mem_insert.mp ht with rfl|ht
    · exact prefixIn _ (by decide +kernel)
    · rw [Finset.mem_singleton.mp ht]; exact prefixIn _ (by decide +kernel)
  have rest : ∀ t ∈ ({b5,b6} : Catalog), Realized P K t := by
    by_contra missing
    exact second ⟨P,K,h,⟨ta,tb⟩,first,missing⟩
  have finalSeed : Realized P K b7 := by
    by_contra missing
    exact last ⟨P,K,h,⟨ta,tb⟩,first,rest,missing⟩
  apply seed
  refine ⟨P,K,h,?_⟩
  intro t ht
  change t ∈ ({b0,b1,b2,b3,b4,b5,b6,b7} : Catalog) at ht
  simp only [Finset.mem_insert,Finset.mem_singleton] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ta
  · exact tb
  · exact first _ (by decide +kernel)
  · exact first _ (by decide +kernel)
  · exact first _ (by decide +kernel)
  · exact rest _ (by decide +kernel)
  · exact rest _ (by decide +kernel)
  · exact finalSeed
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
theorem ofUnshared (seed : OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R2.H2) (second : OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1.H2) (last : OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1.H3)
    (hard : ∀ k : Pick, missing k → compatible k → ¬ reaches k → Excluded (canonical k)) : OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1.H1 := by
  apply ofCanonical
  intro k m c
  by_cases shared : reaches k
  · obtain ⟨g,hg⟩ := shared
    rintro ⟨P,K,h,ys⟩
    obtain ⟨L,good,present⟩ := preserves_catalog g h (canonical k) (canonicalKnown k) ys
    apply excludedPrefix seed second last good
    intro t ht
    exact present t (hg (List.mem_toFinset.mpr ht))
  · exact hard k m c shared
end FirstStar
open FirstStar SecondStar SecondStarGeometry
private def reachAll (k : Pick) := ∃ g : Fin 4, ({{34,132,1808,10305,53256},{17,72,6432,17026,41988},{15,240,5120,8704,18432,33024},{15,1808,4224,8224,16448,34816},{15,1088,6432,8320,16400,33280},{240,513,2056,4098,16640,41988},{240,257,516,3072,8194,53256},{20,264,5120,10305,17026,32800}} : Catalog) ⊆ move g (canonical k)
private def reachSeven (k : Pick) := ∃ g : Fin 4, ({{34,132,1808,10305,53256},{17,72,6432,17026,41988},{15,240,5120,8704,18432,33024},{15,1808,4224,8224,16448,34816},{15,1088,6432,8320,16400,33280},{240,513,2056,4098,16640,41988},{240,257,516,3072,8194,53256}} : Catalog) ⊆ move g (canonical k)

def H1 : Prop := ∀ k : Pick, missing k → compatible k → reachAll k → Excluded (canonical k)

def H2 : Prop := ∀ k : Pick, missing k → compatible k → ¬ reachAll k → reachSeven k → Excluded (canonical k)

def H3 : Prop := ∀ k : Pick, missing k → compatible k → ¬ reachAll k → ¬ reachSeven k → reaches k → Excluded (canonical k)

def H4 : Prop := ∀ k : Pick, missing k → compatible k → ¬ reachAll k → ¬ reachSeven k → ¬ reaches k → Excluded (canonical k)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1.H1 := by
  intro h1 h2 h3 h4
  apply ofCanonical
  intro k missingKey compatibleKey
  by_cases all : reachAll k
  · exact h1 k missingKey compatibleKey all
  by_cases seven : reachSeven k
  · exact h2 k missingKey compatibleKey all seven
  by_cases five : reaches k
  · exact h3 k missingKey compatibleKey all seven five
  · exact h4 k missingKey compatibleKey all seven five
end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1
