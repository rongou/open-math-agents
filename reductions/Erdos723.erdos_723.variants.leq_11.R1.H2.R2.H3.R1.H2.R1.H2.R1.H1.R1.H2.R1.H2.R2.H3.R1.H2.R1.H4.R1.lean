import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R1
import Mathlib

/- Bundle second-star catalogs by their common seven blocks. Each remaining
   obligation excludes exactly the listed extensions of one fixed seed. -/
namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R1_H4_R1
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
private def label (i j : Nat) : Block := ((#[label0,label1,label2,label3,label4,label5,label6,label7])[i]!).getD j ∅
private def repCode (r : Nat) : Nat := (#[306190080,843060992,1111496448,1379931904,1648367360,1916802816,2185238272,2453673728,287446784,824317696,1092753152,1361188608,1629624064,1898059520,2166494976,2434930432,371332864,908203776,1176639232,1981945600,388110080,924980992,1193416448,1461851904,1730287360,1998722816,2267158272,2535593728,306321152,843192064,1111627520,1916933888,323098368,859969280,1128404736,1396840192,1665275648,1933711104,2202146560,2470582016,390207232,927078144,1195513600,1463949056,1732384512,2000819968,2269255424,2537690880,290592512,827463424,1095898880,1901205248,324146944,861017856,1129453312,1397888768,1666324224,1934759680,2203195136,2471630592,391255808,928126720,1196562176,1464997632,1733433088,2001868544,2270304000,2538739456,325195520,862066432,1130501888,1935808256,392304384,929175296,1197610752,1466046208,1734481664,2002917120,2271352576,2539788032])[r]!
private def catalog (n : Nat) : Catalog := ((List.range 8).map fun i => label i (n / 16^i % 16)).toFinset
private def stars : Finset (Finset (Fin 16)) := {{0,1,2,3}, {4,5,6,7}, {4,8,9,10}, {5,8,11,12}, {0,6,11,13}, {1,7,9,14}, {2,10,13,15}, {3,12,14,15}}
private def rows : Finset (Finset (Fin 16)) := (Finset.univ.powersetCard 2).filter fun r : Finset (Fin 16) =>
    ∀ s ∈ stars, (r ∩ s).card ≤ 1
private def V : Finset (Finset (Fin 16)) := stars ∪ rows
private def mask (v : Finset (Fin 16)) : Nat := ∑ i ∈ v, 2 ^ i.val
private def codes (k : Finset ↥V) := k.image (fun v => mask v.val)
private def ValidPairs (P : Finset (Fin 111)) (K : Fin 111 → Finset ↥V) :=
  ∀ x y : ↥V, x ≠ y →
    (Disjoint x.val y.val ↔ ∃! p, p ∈ P ∧ x ∈ K p ∧ y ∈ K p) ∧
    (∀ p ∈ P, x ∈ K p → y ∈ K p → Disjoint x.val y.val)
private def Cover (P : Finset (Fin 111)) (K : Fin 111 → Finset ↥V) : Prop :=
  P.card = 95 ∧ (Finset.univ.filter fun p => p ∈ P ∧ ((K p).filter fun v => v.val ∈ stars).card = 3).card = 2 ∧
  (∀ p ∈ P, (K p).card + ((K p).filter fun v => v.val ∈ stars).card = 8) ∧ ValidPairs P K
private def Realized (P : Finset (Fin 111)) (K : Fin 111 → Finset ↥V) (b : Finset Nat) : Prop :=
  ∃ p ∈ P, codes (K p) = b
private def Excluded (k : Catalog) := ¬ ∃ P K, Cover P K ∧ ∀ t ∈ k, Realized P K t
private def ClosedSeed (seed finalBlocks : Catalog) : Prop :=
  ∀ t ∈ finalBlocks, Excluded (insert t seed)
def H1 : Prop := ClosedSeed {{34,132,1808,10305,53256},{17,72,6432,17026,41988},{15,240,5120,8704,18432,33024},{15,1808,4224,8224,16448,34816},{15,1088,6432,8320,16400,33280},{240,258,2056,4608,16385,41988},{240,260,1025,2560,8194,53256}} {{20,264,5120,10305,17026,32800},{36,264,5120,10305,17026,32784},{36,1032,4112,10305,17026,33024},{24,260,5120,10305,17026,32800},{40,260,5120,10305,17026,32784},{260,1032,4112,10305,17026,32800},{24,1056,4100,10305,17026,33024},{264,1056,4100,10305,17026,32784}}
def H2 : Prop := ClosedSeed {{34,132,1808,10305,53256},{17,72,6432,17026,41988},{15,240,5120,8704,18432,33024},{15,1808,4224,8224,16448,34816},{15,1088,6432,8320,16400,33280},{240,264,2050,4608,16385,41988},{240,260,513,3072,8194,53256}} {{20,264,5120,10305,17026,32800},{36,264,5120,10305,17026,32784},{36,1032,4112,10305,17026,33024},{260,1032,4112,10305,17026,32800}}
def H3 : Prop := ClosedSeed {{34,132,1808,10305,53256},{17,72,6432,17026,41988},{15,240,5120,8704,18432,33024},{15,1808,4224,8224,16448,34816},{15,1088,6432,8320,16400,33280},{240,264,2050,4608,16385,41988},{240,260,1025,2560,8194,53256}} {{20,264,5120,10305,17026,32800},{36,264,5120,10305,17026,32784},{36,1032,4112,10305,17026,33024},{24,260,5120,10305,17026,32800},{40,260,5120,10305,17026,32784},{260,1032,4112,10305,17026,32800},{24,1056,4100,10305,17026,33024},{264,1056,4100,10305,17026,32784}}
section
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
theorem main : H1 → H2 → H3 → OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R1.H4 := by
  intro h1 h2 h3
  change ∀ r : Fin 80, r.val / 20 = 3 → Excluded (catalog (repCode r))
  intro r hr
  fin_cases r
  · exfalso; revert hr; decide +kernel
  · exfalso; revert hr; decide +kernel
  · exfalso; revert hr; decide +kernel
  · exfalso; revert hr; decide +kernel
  · exfalso; revert hr; decide +kernel
  · exfalso; revert hr; decide +kernel
  · exfalso; revert hr; decide +kernel
  · exfalso; revert hr; decide +kernel
  · exfalso; revert hr; decide +kernel
  · exfalso; revert hr; decide +kernel
  · exfalso; revert hr; decide +kernel
  · exfalso; revert hr; decide +kernel
  · exfalso; revert hr; decide +kernel
  · exfalso; revert hr; decide +kernel
  · exfalso; revert hr; decide +kernel
  · exfalso; revert hr; decide +kernel
  · exfalso; revert hr; decide +kernel
  · exfalso; revert hr; decide +kernel
  · exfalso; revert hr; decide +kernel
  · exfalso; revert hr; decide +kernel
  · exfalso; revert hr; decide +kernel
  · exfalso; revert hr; decide +kernel
  · exfalso; revert hr; decide +kernel
  · exfalso; revert hr; decide +kernel
  · exfalso; revert hr; decide +kernel
  · exfalso; revert hr; decide +kernel
  · exfalso; revert hr; decide +kernel
  · exfalso; revert hr; decide +kernel
  · exfalso; revert hr; decide +kernel
  · exfalso; revert hr; decide +kernel
  · exfalso; revert hr; decide +kernel
  · exfalso; revert hr; decide +kernel
  · exfalso; revert hr; decide +kernel
  · exfalso; revert hr; decide +kernel
  · exfalso; revert hr; decide +kernel
  · exfalso; revert hr; decide +kernel
  · exfalso; revert hr; decide +kernel
  · exfalso; revert hr; decide +kernel
  · exfalso; revert hr; decide +kernel
  · exfalso; revert hr; decide +kernel
  · exfalso; revert hr; decide +kernel
  · exfalso; revert hr; decide +kernel
  · exfalso; revert hr; decide +kernel
  · exfalso; revert hr; decide +kernel
  · exfalso; revert hr; decide +kernel
  · exfalso; revert hr; decide +kernel
  · exfalso; revert hr; decide +kernel
  · exfalso; revert hr; decide +kernel
  · exfalso; revert hr; decide +kernel
  · exfalso; revert hr; decide +kernel
  · exfalso; revert hr; decide +kernel
  · exfalso; revert hr; decide +kernel
  · exfalso; revert hr; decide +kernel
  · exfalso; revert hr; decide +kernel
  · exfalso; revert hr; decide +kernel
  · exfalso; revert hr; decide +kernel
  · exfalso; revert hr; decide +kernel
  · exfalso; revert hr; decide +kernel
  · exfalso; revert hr; decide +kernel
  · exfalso; revert hr; decide +kernel
  · have eqn : catalog (repCode 60) = insert ({20,264,5120,10305,17026,32800} : Block) {{34,132,1808,10305,53256},{17,72,6432,17026,41988},{15,240,5120,8704,18432,33024},{15,1808,4224,8224,16448,34816},{15,1088,6432,8320,16400,33280},{240,258,2056,4608,16385,41988},{240,260,1025,2560,8194,53256}} := by decide +kernel
    change Excluded (catalog (repCode 60))
    rw [eqn]
    exact h1 {20,264,5120,10305,17026,32800} (by decide +kernel)
  · have eqn : catalog (repCode 61) = insert ({36,264,5120,10305,17026,32784} : Block) {{34,132,1808,10305,53256},{17,72,6432,17026,41988},{15,240,5120,8704,18432,33024},{15,1808,4224,8224,16448,34816},{15,1088,6432,8320,16400,33280},{240,258,2056,4608,16385,41988},{240,260,1025,2560,8194,53256}} := by decide +kernel
    change Excluded (catalog (repCode 61))
    rw [eqn]
    exact h1 {36,264,5120,10305,17026,32784} (by decide +kernel)
  · have eqn : catalog (repCode 62) = insert ({36,1032,4112,10305,17026,33024} : Block) {{34,132,1808,10305,53256},{17,72,6432,17026,41988},{15,240,5120,8704,18432,33024},{15,1808,4224,8224,16448,34816},{15,1088,6432,8320,16400,33280},{240,258,2056,4608,16385,41988},{240,260,1025,2560,8194,53256}} := by decide +kernel
    change Excluded (catalog (repCode 62))
    rw [eqn]
    exact h1 {36,1032,4112,10305,17026,33024} (by decide +kernel)
  · have eqn : catalog (repCode 63) = insert ({24,260,5120,10305,17026,32800} : Block) {{34,132,1808,10305,53256},{17,72,6432,17026,41988},{15,240,5120,8704,18432,33024},{15,1808,4224,8224,16448,34816},{15,1088,6432,8320,16400,33280},{240,258,2056,4608,16385,41988},{240,260,1025,2560,8194,53256}} := by decide +kernel
    change Excluded (catalog (repCode 63))
    rw [eqn]
    exact h1 {24,260,5120,10305,17026,32800} (by decide +kernel)
  · have eqn : catalog (repCode 64) = insert ({40,260,5120,10305,17026,32784} : Block) {{34,132,1808,10305,53256},{17,72,6432,17026,41988},{15,240,5120,8704,18432,33024},{15,1808,4224,8224,16448,34816},{15,1088,6432,8320,16400,33280},{240,258,2056,4608,16385,41988},{240,260,1025,2560,8194,53256}} := by decide +kernel
    change Excluded (catalog (repCode 64))
    rw [eqn]
    exact h1 {40,260,5120,10305,17026,32784} (by decide +kernel)
  · have eqn : catalog (repCode 65) = insert ({260,1032,4112,10305,17026,32800} : Block) {{34,132,1808,10305,53256},{17,72,6432,17026,41988},{15,240,5120,8704,18432,33024},{15,1808,4224,8224,16448,34816},{15,1088,6432,8320,16400,33280},{240,258,2056,4608,16385,41988},{240,260,1025,2560,8194,53256}} := by decide +kernel
    change Excluded (catalog (repCode 65))
    rw [eqn]
    exact h1 {260,1032,4112,10305,17026,32800} (by decide +kernel)
  · have eqn : catalog (repCode 66) = insert ({24,1056,4100,10305,17026,33024} : Block) {{34,132,1808,10305,53256},{17,72,6432,17026,41988},{15,240,5120,8704,18432,33024},{15,1808,4224,8224,16448,34816},{15,1088,6432,8320,16400,33280},{240,258,2056,4608,16385,41988},{240,260,1025,2560,8194,53256}} := by decide +kernel
    change Excluded (catalog (repCode 66))
    rw [eqn]
    exact h1 {24,1056,4100,10305,17026,33024} (by decide +kernel)
  · have eqn : catalog (repCode 67) = insert ({264,1056,4100,10305,17026,32784} : Block) {{34,132,1808,10305,53256},{17,72,6432,17026,41988},{15,240,5120,8704,18432,33024},{15,1808,4224,8224,16448,34816},{15,1088,6432,8320,16400,33280},{240,258,2056,4608,16385,41988},{240,260,1025,2560,8194,53256}} := by decide +kernel
    change Excluded (catalog (repCode 67))
    rw [eqn]
    exact h1 {264,1056,4100,10305,17026,32784} (by decide +kernel)
  · have eqn : catalog (repCode 68) = insert ({20,264,5120,10305,17026,32800} : Block) {{34,132,1808,10305,53256},{17,72,6432,17026,41988},{15,240,5120,8704,18432,33024},{15,1808,4224,8224,16448,34816},{15,1088,6432,8320,16400,33280},{240,264,2050,4608,16385,41988},{240,260,513,3072,8194,53256}} := by decide +kernel
    change Excluded (catalog (repCode 68))
    rw [eqn]
    exact h2 {20,264,5120,10305,17026,32800} (by decide +kernel)
  · have eqn : catalog (repCode 69) = insert ({36,264,5120,10305,17026,32784} : Block) {{34,132,1808,10305,53256},{17,72,6432,17026,41988},{15,240,5120,8704,18432,33024},{15,1808,4224,8224,16448,34816},{15,1088,6432,8320,16400,33280},{240,264,2050,4608,16385,41988},{240,260,513,3072,8194,53256}} := by decide +kernel
    change Excluded (catalog (repCode 69))
    rw [eqn]
    exact h2 {36,264,5120,10305,17026,32784} (by decide +kernel)
  · have eqn : catalog (repCode 70) = insert ({36,1032,4112,10305,17026,33024} : Block) {{34,132,1808,10305,53256},{17,72,6432,17026,41988},{15,240,5120,8704,18432,33024},{15,1808,4224,8224,16448,34816},{15,1088,6432,8320,16400,33280},{240,264,2050,4608,16385,41988},{240,260,513,3072,8194,53256}} := by decide +kernel
    change Excluded (catalog (repCode 70))
    rw [eqn]
    exact h2 {36,1032,4112,10305,17026,33024} (by decide +kernel)
  · have eqn : catalog (repCode 71) = insert ({260,1032,4112,10305,17026,32800} : Block) {{34,132,1808,10305,53256},{17,72,6432,17026,41988},{15,240,5120,8704,18432,33024},{15,1808,4224,8224,16448,34816},{15,1088,6432,8320,16400,33280},{240,264,2050,4608,16385,41988},{240,260,513,3072,8194,53256}} := by decide +kernel
    change Excluded (catalog (repCode 71))
    rw [eqn]
    exact h2 {260,1032,4112,10305,17026,32800} (by decide +kernel)
  · have eqn : catalog (repCode 72) = insert ({20,264,5120,10305,17026,32800} : Block) {{34,132,1808,10305,53256},{17,72,6432,17026,41988},{15,240,5120,8704,18432,33024},{15,1808,4224,8224,16448,34816},{15,1088,6432,8320,16400,33280},{240,264,2050,4608,16385,41988},{240,260,1025,2560,8194,53256}} := by decide +kernel
    change Excluded (catalog (repCode 72))
    rw [eqn]
    exact h3 {20,264,5120,10305,17026,32800} (by decide +kernel)
  · have eqn : catalog (repCode 73) = insert ({36,264,5120,10305,17026,32784} : Block) {{34,132,1808,10305,53256},{17,72,6432,17026,41988},{15,240,5120,8704,18432,33024},{15,1808,4224,8224,16448,34816},{15,1088,6432,8320,16400,33280},{240,264,2050,4608,16385,41988},{240,260,1025,2560,8194,53256}} := by decide +kernel
    change Excluded (catalog (repCode 73))
    rw [eqn]
    exact h3 {36,264,5120,10305,17026,32784} (by decide +kernel)
  · have eqn : catalog (repCode 74) = insert ({36,1032,4112,10305,17026,33024} : Block) {{34,132,1808,10305,53256},{17,72,6432,17026,41988},{15,240,5120,8704,18432,33024},{15,1808,4224,8224,16448,34816},{15,1088,6432,8320,16400,33280},{240,264,2050,4608,16385,41988},{240,260,1025,2560,8194,53256}} := by decide +kernel
    change Excluded (catalog (repCode 74))
    rw [eqn]
    exact h3 {36,1032,4112,10305,17026,33024} (by decide +kernel)
  · have eqn : catalog (repCode 75) = insert ({24,260,5120,10305,17026,32800} : Block) {{34,132,1808,10305,53256},{17,72,6432,17026,41988},{15,240,5120,8704,18432,33024},{15,1808,4224,8224,16448,34816},{15,1088,6432,8320,16400,33280},{240,264,2050,4608,16385,41988},{240,260,1025,2560,8194,53256}} := by decide +kernel
    change Excluded (catalog (repCode 75))
    rw [eqn]
    exact h3 {24,260,5120,10305,17026,32800} (by decide +kernel)
  · have eqn : catalog (repCode 76) = insert ({40,260,5120,10305,17026,32784} : Block) {{34,132,1808,10305,53256},{17,72,6432,17026,41988},{15,240,5120,8704,18432,33024},{15,1808,4224,8224,16448,34816},{15,1088,6432,8320,16400,33280},{240,264,2050,4608,16385,41988},{240,260,1025,2560,8194,53256}} := by decide +kernel
    change Excluded (catalog (repCode 76))
    rw [eqn]
    exact h3 {40,260,5120,10305,17026,32784} (by decide +kernel)
  · have eqn : catalog (repCode 77) = insert ({260,1032,4112,10305,17026,32800} : Block) {{34,132,1808,10305,53256},{17,72,6432,17026,41988},{15,240,5120,8704,18432,33024},{15,1808,4224,8224,16448,34816},{15,1088,6432,8320,16400,33280},{240,264,2050,4608,16385,41988},{240,260,1025,2560,8194,53256}} := by decide +kernel
    change Excluded (catalog (repCode 77))
    rw [eqn]
    exact h3 {260,1032,4112,10305,17026,32800} (by decide +kernel)
  · have eqn : catalog (repCode 78) = insert ({24,1056,4100,10305,17026,33024} : Block) {{34,132,1808,10305,53256},{17,72,6432,17026,41988},{15,240,5120,8704,18432,33024},{15,1808,4224,8224,16448,34816},{15,1088,6432,8320,16400,33280},{240,264,2050,4608,16385,41988},{240,260,1025,2560,8194,53256}} := by decide +kernel
    change Excluded (catalog (repCode 78))
    rw [eqn]
    exact h3 {24,1056,4100,10305,17026,33024} (by decide +kernel)
  · have eqn : catalog (repCode 79) = insert ({264,1056,4100,10305,17026,32784} : Block) {{34,132,1808,10305,53256},{17,72,6432,17026,41988},{15,240,5120,8704,18432,33024},{15,1808,4224,8224,16448,34816},{15,1088,6432,8320,16400,33280},{240,264,2050,4608,16385,41988},{240,260,1025,2560,8194,53256}} := by decide +kernel
    change Excluded (catalog (repCode 79))
    rw [eqn]
    exact h3 {264,1056,4100,10305,17026,32784} (by decide +kernel)
end
end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R1_H4_R1
