import OMAReductions.R_Green14_W_3_13_R1_H1_R1_H2_R1

/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the “License”);
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an “AS IS” BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

open Set Green14
open scoped Classical

namespace OMA.GreenH2Windows

private def NoTriple (R : Nat → Prop) :=
  ∀ a d, 0 < d → R a → R (a+d) → R (a+2*d) → False

private theorem distinct_terms {R : Nat → Prop} (hn : NoTriple R) {u v w : Nat}
    (hu : R u) (hv : R v) (hw : R w) (he : u+w=2*v) (hne : u ≠ w) : False := by
  rcases (show u < w ∨ w < u by omega) with h | h
  · exact hn u (v-u) (by omega) hu (by simpa only [show u+(v-u)=v by omega] using hv)
      (by simpa only [show u+2*(v-u)=w by omega] using hw)
  · exact hn w (v-w) (by omega) hw (by simpa only [show w+(v-w)=v by omega] using hv)
      (by simpa only [show w+2*(v-w)=u by omega] using hu)

private structure Marks where
  rev : Nat
  dbl : Nat
  ev : Nat
  od : Nat
  deriving DecidableEq

private def mark (q : Nat) : Marks :=
  ⟨1 <<< (5*(160-q)), 1 <<< (10*q),
    if q%2=0 then 1 <<< (5*(q/2)) else 0,
    if q%2=1 then 1 <<< (5*(q/2)) else 0⟩

private def join (s t : Marks) : Marks :=
  ⟨s.rev ||| t.rev, s.dbl ||| t.dbl, s.ev ||| t.ev, s.od ||| t.od⟩

private def forbidden (s : Marks) (p : Nat) : Nat :=
  ((s.rev <<< (10*p)) >>> 800) ||| (s.dbl >>> (5*p)) |||
    ((if p%2=0 then s.ev else s.od) <<< (5*((p+1)/2)))

private def Good (R : Nat → Prop) (s : Marks) :=
  ∀ p t, R p → R t → t ≠ p → (forbidden s p).testBit (5*t) = false

private theorem mark_good {R : Nat → Prop} (hn : NoTriple R)
    {q : Nat} (hq : R q) (hq' : q ≤ 160) : Good R (mark q) := by
  intro p t hp ht hne
  have h₁ : t+q ≠ 2*p := fun he =>
    distinct_terms hn ht hp hq he (by rintro rfl; omega)
  have h₂ : t+p ≠ 2*q := fun he => distinct_terms hn ht hq hp he hne
  have h₃ : p+q ≠ 2*t := fun he =>
    distinct_terms hn hp ht hq he (by rintro rfl; omega)
  have single (x i : Nat) : (1 <<< x : Nat).testBit i = decide (x=i) := by
    rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]
  unfold forbidden mark
  by_cases ep : p%2=0 <;> by_cases eqo : q%2=1 <;> by_cases eqe : q%2=0 <;>
    simp only [ep, eqe, eqo, if_true, if_false, Nat.testBit_or, Nat.testBit_shiftRight, single,
    Nat.testBit_shiftLeft, Nat.zero_testBit, Bool.or_eq_false_iff,
    Bool.and_eq_false_imp, decide_eq_true_eq, decide_eq_false_iff_not]
  all_goals (repeat' apply And.intro) <;> intros <;> first | trivial | omega | simp

private theorem join_good {R : Nat → Prop} {s u : Marks} (hs : Good R s) (hu : Good R u) :
    Good R (join s u) := by
  intro p t hp ht hn
  have h₁ := hs p t hp ht hn
  have h₂ := hu p t hp ht hn
  unfold forbidden at *
  unfold join
  by_cases ep : p%2=0 <;> simp_all [Nat.testBit_or, Nat.testBit_shiftRight, Nat.testBit_shiftLeft]

private def addRed (s : Marks) (a p : Nat) : Marks × Nat :=
  let bad := forbidden s p
  (join s (mark p), (a ^^^ (a &&& bad)) ||| (1 <<< (5*p)))

private def Bad (hit : (Nat → Prop) → Prop) (seed : Marks × Nat) :=
  ∀ R : Nat → Prop, (∀ x, R x → x ≤ 160) → NoTriple R → hit R →
    Good R seed.1 → (∀ x, R x → seed.2.testBit (5*x) = true) → False

private theorem add_safe {R : Nat → Prop} {s : Marks} {a p : Nat} (hs : Good R s)
    (ha : ∀ x, R x → a.testBit (5*x) = true) (hp : R p) :
    ∀ x, R x → (addRed s a p).2.testBit (5*x) = true := by
  intro x hx
  by_cases he : x = p
  · simp [addRed, he, Nat.shiftLeft_eq]
  · simp [addRed, Nat.testBit_xor, ha x hx, hs p x hp hx he]

private def bases : Array Nat := #[0x1084210842108421,0x1004010040100401004010040100401,0x1000200040008001000200040008001000200040008001,0x1000010000100001000010000100001000010000100001000010000100001,0x1000000800000400000200000100000080000040000020000010000008000004000002000001,0x1000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001,0x1000000002000000004000000008000000010000000020000000040000000080000000100000000200000000400000000800000001,0x1000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001,0x1000000000008000000000040000000000200000000001000000000008000000000040000000000200000000001000000000008000000000040000000000200000000001,0x1000000000000400000000000100000000000040000000000010000000000004000000000001000000000000400000000000100000000000040000000000010000000000004000000000001,0x1000000000000020000000000000400000000000008000000000000100000000000002000000000000040000000000000800000000000010000000000000200000000000004000000000000080000000000001,0x1000000000000001000000000000001000000000000001000000000000001000000000000001000000000000001000000000000001000000000000001000000000000001000000000000001000000000000001000000000000001,0x1000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001]

private def pattern (n : Nat) (i : Nat) : Nat :=
  let e := i % 161
  let d := i / 161 + 1
  if 12*d ≤ e ∧ e < n then
    bases[d-1]! <<< (5*(e-12*d))
  else bases[0]!

private def Hits (n : Nat) (R : Nat → Prop) :=
  ∀ i, ∃ t, (pattern n i).testBit (5*t) = true ∧ R t

private def pointIndex (x : Nat) : Nat :=
  ((0x1156a09b803924348319387e2b696379421c3a5e077d151743706602950003121b8793610f7f0e004f4c8916465a855c37882509300000471d2e0c41364896579a601f20002c1400775426184b53743c499435910522785b3b8b3e9f921e00006e7c0021506a824e76750a4401409e8c976284739d5155865f7b328d062f049c6c3300004d6429650b3d31716859523f58101a996d6b275d08907298230d1381288e6f2d8a7a8f2a454a0067 : Nat) >>> (8*((x ^^^ (x-1))%173))) % 256

private def slotIndex (x : Nat) : Nat :=
  ((0xd100000000000000027500030b0004620004454f800064600062b00063213045d11b05a0000000fe0001b100000031d2ff1943082522e40000000002eb3bf00039e1160000002ce0004ec17b59b4f50000004d116e16a00058c27d4d80d200000039d00030300082b0000000000000000000000001686e22730c000004e0780002d40000570000000000000330000000001c30000001a56ea00003a2541dc1ae3040000f800000018a0000000000001880004d624546000000019100000026500038f00016d05624400012200077e0000004e403600000026b1740003c30004cb00039200000002119600044100000039b00000000000000000000000037700082c01400000001000000000000000043200000012300000037e0000720000bc13500000078b00082a6e92430008290000003a31a931f0000005840006d100000000010600045802300000000000000000000000017f0000003120000001e230e00000042f00e10118f58800000011900042100077f0d50000001270002760000000003b500004800017a0000000000000000000000000000000b900000043731000000000000019d0000000fc0000423a83220000000003a400006907c01c00000018400014100004b1d100059000000000000000000007f0000fa00030c08200002705444b0be1aa00031c0000002640000bb00000004108100000062303064221c0004e56ce4ff6da0870000000004fb23300002e00032000000c22137c4ef0000eb0000003060000dd00000000013a63707403703d1d73140000004630005a710b0000005a200012b2354441150000004e30133a20000001830ba0ea4e20000006d400000005c4de0002fa0006240000001de00023d00000000038a0ce3800000003af00000000059500000011108500001a00041f00078900026944603100000059737113d58500000000023800016900045f0000004570d400000000003c00041e26c26d0002e70e80004f96430000000000002410000000001c10000006e36d50000da36d45112d43800000000000000017526e0000000000f400021d6340f200000027f6d206e0000001cf0002740000000000000006e831117900000000012a00000000006d0000006470006dc3ab2c62d85a400000024f3b10000f00c10000004dc00021f00000062d3b32240000003c42e81da00000009f0004e600000006143400000000000000000031800005d63159a04d0003c20006d050700058f6220000e900000000017862c6cf0003990000f600000064800024900017004f4df0911c54ce0000000000000000e400042a4cc0000000001cd57700050000027a0000000001070001c91040000000790000000d02fe00000000039a1340000003a70004fa5a60000000006336db0000000000007840006dd0002dc0000000002fb02500000000000019e0003871861b80003936440000000004651310887850001b42580004593ac0000002704282d50002c86e622c4f70000000f70350001a842e0000000000000123ae45e0000000006300900000242c700000063e0170006250002f000000000000000000000000000000000021600000000011c0006de00026017d0000002d900000000025b0580000000000000001a20fd00000000002000002200019c07e4fe1d605b0000000000001d90000005a500000021519b00000063f00000038d09716664900000000000019700000000000059e0004fc2dd63c0001b64540000000002280000000001df0180005a000000004300000000003912100024200000006831b00023400000000000024e0000001c80000000000000000001c70005050003a924a0d83797870004420006401bb0000000ff00000000077c0002d200025000002a63962800023e62600011f00000032300000012f4f407700000000000011843600002f0004e11100000000003b25060001333860340000000000000d70000001710000000000000000000003ba0000001b20002fc0000002f600000000000036f0c40002c00002f100000000000000005017209b00019339c1c238e00000000000032102623210a0000000000f13aa00039827900000000000000063b0000004e00002312cb13f0000000980000004c941a0000002cc2ed4e80001800c224b4f200000000038b0000005744260003a509200058000000000000016700000000031e00d0001400000003a10000000d90004db5991c40cf0006e52ef0000000001c60000000000000006e40000000c724730022200000039500006400000037a00000025d00038100000043f0001ac06a4cf0000000000000006d600058b00000019537d0000000000006d93134dd7882e600006c00000000000000000000007d0000001ba0003b900000000000058a0003094f019f09900010e44d0000000000ed0000001a60000000c800044809d01d00000041c00023b0000db00030a2ea00025300000000000000007b0002204433890001c00003b00002481032db00000000000022700002900036e0004f10000002e50ec38800013800005200000000000057a3750000000003010000004240000003bb3840000000004521981a057c45c0000001874ca43100000030f00064113900008403b0000002230000e300018500000000000000037812e00009a23057f0000001b941b22638300000062e1bc00018c1cb2550000000000000000000000e500000026243b0004390000002820000003070000000000000000003b40000530000001dd5960000002c50600000000001b362f25f00000000077b10f0001092ec0003940000000001374302250000006e043d1af00021739600000004500042b0001bd1d408c01500000044e0002f33c00de6452cd6e100000000f00010000000004030500000000000000000004c4cd2fd00022b00000000059f00011e0000000000002ee43e0000001020000000002c40000001120000651132c221a1d200000018d0e10700000000000000002e239f0000004e91b027c0001903c50000001260000f90860000000000e70000000000001cc0000000110004fd0000670001170000000000000c60005892e900057b22f28100000011d0000660002135910002f72565020000001762de0ee00000000013b4661812180003be0001db77d3768281e100001b00037b1140cd2370001ce00000000000000026f63d0002140000006381320c33970004da00000000000057900018b0006df0002c312522e0005780000000000000000000004c75920002cf07508924c00009500011a0002d300000000000042000000021b63600000000000000000058e0000001b71a700001f0000387864f30000002ca0000a000000000000000000026125e1d322a0e00005010000000000000000004550002f82e04ed03e00000004600058242200025130200016c00078a17e00000044a02d0000003700000002d74330f500000025708f17c1d81b50000000002f50004e700000000010d00000000038200000000000027b0c50000000940000000000c95034d359c31525900042c0ca78278000002b00000027218926a00000018e00004a08000000000045645000021e0000000000004f600000038c0005040000d600063a4250000000004472da0000e200005f0000002c10e60000cc12463522944900000000000045a0001be4d43b70000626290000000004d70320004400710000000fb0000000002f92680000f300009e1775760004643ad0001d559d31a0004350000004c800024600000000000045b57e0001082f20002e100000000000001e2df08e4d200000057508d31600012800023f3bc5930004610000001ad00000000030d0000002634ee00037f0000000000ef31716f5a800042701625a19a00000062738500027800059825c06b0001bf3740831ca00043c03f0000002801e000000000016b10c2710000000000002770000000002d00000003720594d00004d53910001050000000000000736d301941d0001290006214293a600042d00000000012000007600019213e0000000003b823a02800000043a00008b00006f00000000000058d0002d609344f0cb26700000000000008a0000005860000002e30001a40550000000000470000bd0005a123c13c24027e5a300000000078300000000000045324d2d10000000000003a00636d844c07a0510000000001360000000000003bd4d90002c95812f47810003b631932419900000026600000000000062a4eb0bf0001732835835870001d00000dc1825940d312c6e70003c10000000000000001a10960000000000000000000000001ab00009c00042300000000004400021900000023622d0000df02c00004905e00057d0003733902391a36d74ea000 : Nat) >>> (12*((x ^^^ (x-1))%2099))) % 4096

private def convolution : Nat := 0x1000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000000000800000000000000800000000000000800000000000000800000000000000800000000000000800000000000000800000000000000800000000000000800000000000000800000000000000800000000000000800000000000000800000000000000000000000000000000000400000000000008000000000000100000000000002000000000000040000000000000800000000000010000000000000200000000000004000000000000080000000000001000000000000020000000000000400000000000000000000000000000000000000000000000000200000000000080000000000020000000000008000000000002000000000000800000000000200000000000080000000000020000000000008000000000002000000000000800000000000200000000000000000000000000000000000000000000000000000000000000000100000000000800000000004000000000020000000000100000000000800000000004000000000020000000000100000000000800000000004000000000020000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000080000000008000000000800000000080000000008000000000800000000080000000008000000000800000000080000000008000000000800000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000080000000100000000200000000400000000800000001000000002000000004000000008000000010000000020000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000800000020000000800000020000000800000020000000800000020000000800000020000000800000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000008000004000002000001000000800000400000200000100000080000040000020000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000080000800008000080000800008000080000800008000080000800008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000800100020004000800100020004000800100020004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002008020080200802008020080200802000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001084210842108421
private def slots : Nat := 0x108421000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000084210842108421084210800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000042108421084210842108421084210842108400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021084210842108421084210842108421084210842108421084200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010842108421084210842108421084210842108421084210842108421084210842100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008421084210842108421084210842108421084210842108421084210842108421084210842108421080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108420000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210000000000000000000000000000000000000000000000000000000000000000000000000000842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108000000000000000000000000000000000000000000000000000000000000421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084000000000000000000000000000000000000000000000210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842000000000000000000000000000000108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421000000000000000
private def high : Nat := slots <<< 4
private def fieldMask : Nat := slots * 31

private def pointHits (p : Nat) : Nat := ((convolution <<< (5*p)) &&& slots) <<< 4

private def redHits (board : Nat) : Nat :=
  high - ((high - ((board * convolution) &&& fieldMask)) &&& high)

private def erase (a p : Nat) := a ^^^ (a &&& (1 <<< (5*p)))

private abbrev State := (Marks × Nat) × (Nat × Nat)
private def leftStep (s : State) (p : Nat) : State :=
  (addRed s.1.1 s.1.2 p, (s.2.1 ||| pointHits p, s.2.2))
private def rightStep (s : State) (p : Nat) : State :=
  ((s.1.1, erase s.1.2 p), s.2)
private def Closed (s : State) := Bad (Hits s.2.2) s.1

private def masks : Array Nat :=
  let edge := ((2^10465-1)/(2^805-1) : Nat) <<< 784
  let n160 := high - (edge <<< 20)
  let n159 := n160 - (edge <<< 15)
  let n158 := n159 - (edge <<< 10)
  let n157 := n158 - (edge <<< 5)
  #[n157-edge, n157, n158, n159, n160]

private def active (s : State) : Nat := masks[s.2.2-156]! &&& (high-s.2.1)
private def counts (s : State) : Nat := high - ((s.1.2 * convolution) &&& fieldMask)

private def forced (mask tallies : Nat) : Nat :=
  let one := (tallies+slots) &&& mask
  if one=0 then 2093 else
    let zero := tallies &&& mask
    slotIndex (if zero=0 then one else zero)

private def firstSlot (mask : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | k+1, tallies =>
    let candidates := tallies &&& mask
    if candidates=0 then firstSlot mask k (tallies+slots) else slotIndex candidates

private def densePoint (v : Nat) : Nat :=
  ((0x555670577c7108588b7d6c722b0997599e8c767e236d6973002c000a39980f5a879f2f8d4b77467f3324006e066a957467000d2d4400930b913a3c9962103e5b52889ba08430648e4f4c12781f47408015345d251900546f7b078a6b2a969d7522680000380e862e4a4532000594660c4392903b613d519a83634e111e3f145c18537a89299c2100378549310465428f6050824d1d1317792820364803415f811c162735025e1b26011a0000 : Nat) >>> (8*((v ^^^ (v-1))%173)))%256

private def paint : Nat → Nat → Marks × Nat → Marks × Nat
  | 0, _, acc => acc
  | fuel+1, v, acc =>
    if v = 0 then acc else
      let p := densePoint v
      paint fuel (v &&& (v-1)) (join acc.1 (mark p), acc.2 ||| (1 <<< (5*p)))

private def widen (v : Nat) : Nat :=
  let v := (v ||| (v <<< 512)) &&& 0x1ffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff
  let v := (v ||| (v <<< 256)) &&& 0x1ffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffff
  let v := (v ||| (v <<< 128)) &&& 0x100000000000000000000000000000000ffffffff00000000000000000000000000000000ffffffff00000000000000000000000000000000ffffffff00000000000000000000000000000000ffffffff00000000000000000000000000000000ffffffff
  let v := (v ||| (v <<< 64)) &&& 0x10000000000000000ffff0000000000000000ffff0000000000000000ffff0000000000000000ffff0000000000000000ffff0000000000000000ffff0000000000000000ffff0000000000000000ffff0000000000000000ffff0000000000000000ffff
  let v := (v ||| (v <<< 32)) &&& 0x100000000ff00000000ff00000000ff00000000ff00000000ff00000000ff00000000ff00000000ff00000000ff00000000ff00000000ff00000000ff00000000ff00000000ff00000000ff00000000ff00000000ff00000000ff00000000ff00000000ff
  let v := (v ||| (v <<< 16)) &&& 0x10000f0000f0000f0000f0000f0000f0000f0000f0000f0000f0000f0000f0000f0000f0000f0000f0000f0000f0000f0000f0000f0000f0000f0000f0000f0000f0000f0000f0000f0000f0000f0000f0000f0000f0000f0000f0000f0000f0000f0000f
  let v := (v ||| (v <<< 8)) &&& 0x100c0300c0300c0300c0300c0300c0300c0300c0300c0300c0300c0300c0300c0300c0300c0300c0300c0300c0300c0300c0300c0300c0300c0300c0300c0300c0300c0300c0300c0300c0300c0300c0300c0300c0300c0300c0300c0300c0300c0300c03
  let v := (v ||| (v <<< 4)) &&& 0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421
  v

private def fromBits (n red allow : Nat) : State :=
  let acc := paint 161 red (⟨0,0,0,0⟩,0)
  ((acc.1,widen allow),(redHits acc.2,n))

private abbrev Cover (n red allow : Nat) := Closed (fromBits n red allow)

private def splitSlot (s : State) : Nat := firstSlot (active s) 14 (counts s)

private def live (s : State) (i : Nat) : Nat := pattern s.2.2 i &&& s.1.2

private def minMask (z : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | fuel+1, tallies =>
    let q := Nat.land z tallies
    if Nat.beq q 0 then minMask z fuel (Nat.add tallies slots) else q

private def skipPoints : Nat → Nat → Nat
  | 0, v => v
  | j+1, v => skipPoints j (Nat.land v (Nat.sub v 1))

end OMA.GreenH2Windows

namespace OMA.GreenH2Windows

private def WindowMeets (n : Nat) (R : Nat → Prop) : Prop :=
  ∀ a d, 0 < d → a + 12*d < n → ∃ t ≤ 12, R (a + t*d)

private def GapRule (n p k : Nat) : Prop :=
  ∀ S : Nat → Prop, (∀ x, S x → x < n) → NoTriple S → WindowMeets n S → S p →
    (∀ x, p < x → x ≤ p+k → ¬ S x) → False

private theorem windowBaseBit : ∀ d : Fin 14, 0 < d.val → ∀ t : Fin 13,
    bases[d.val-1]!.testBit (5*(t.val*d.val)) = true := by decide +kernel

private theorem windowLineBit {d : Nat} (hd : 0 < d) (hd' : d ≤ 13)
    {t : Nat} (ht : t ≤ 12) (a : Nat) :
    (bases[d-1]! <<< (5*a)).testBit (5*(a+t*d)) = true := by
  simpa [Nat.testBit_shiftLeft, Nat.mul_add, Nat.le_add_right] using
    windowBaseBit ⟨d, by omega⟩ hd ⟨t, by omega⟩

private theorem windowHits {n : Nat} {R : Nat → Prop} (hn : 13 ≤ n ∧ n ≤ 161)
    (hm : WindowMeets n R) : Hits n R := by
  intro i
  let d := i / 161 + 1
  let e := i % 161
  by_cases h : 12*d ≤ e ∧ e < n
  · have hd : 0 < d := by dsimp [d]; omega
    have hd' : d ≤ 13 := by omega
    obtain ⟨t, ht, hr⟩ := hm (e-12*d) d hd (by omega)
    refine ⟨_, ?_, hr⟩
    simpa only [pattern, show 12*(i/161+1) ≤ i%161 ∧ i%161 < n from h,
      true_and, if_true] using windowLineBit hd hd' ht (e-12*d)
  · obtain ⟨t, ht, hr⟩ := hm 0 1 (by decide) (by omega)
    refine ⟨_, ?_, hr⟩
    simpa [pattern, show ¬(12*(i/161+1) ≤ i%161 ∧ i%161 < n) from h] using
      windowLineBit (d := 1) (by decide) (by decide) ht 0

namespace Near

private def R (o : Nat) (r : Fin 160 → Bool) (x : Nat) : Prop :=
  o ≤ x ∧ x < o + 160 ∧ r (Fin.ofNat 160 (x - o)) = true

private structure NearCase (S : Nat → Prop) : Prop where
  bound : ∀ x, S x → x ≤ 157
  triples : NoTriple S
  meets : WindowMeets 158 S
  center : S 78
  shape : (¬S 79 ∧ ¬S 80) ∨ (S 76 ∧ S 79)

end Near

end OMA.GreenH2Windows
namespace OMA.GreenH2Windows

end OMA.GreenH2Windows

namespace OMA.GreenH2Windows

private def R (o : Nat) (r : Fin 160 → Bool) (x : Nat) : Prop :=
  o ≤ x ∧ x < o + 160 ∧ r (Fin.ofNat 160 (x - o)) = true

private def LineMeets (n : Nat) (S : Nat → Prop) : Prop :=
  ∀ a d, 0 < d → a+12*d<n → ∃ t ≤ 12, S (a+t*d)

private structure Window (n : Nat) (S : Nat → Prop) : Prop where
  inside : ∀ x, S x → x<n
  triples : NoTriple S
  meets : LineMeets n S

private def slice (n off : Nat) (S : Nat → Prop) (x : Nat) : Prop := x<n ∧ S (off+x)

private theorem slice_window {m n off : Nat} {S : Nat → Prop} (h : Window m S)
    (hn : off+n ≤ m) : Window n (slice n off S) := by
  refine ⟨fun _ hx => hx.1, ?_, ?_⟩
  · intro a d hd h₀ h₁ h₂
    exact h.triples (off+a) d hd h₀.2 (by simpa [Nat.add_assoc] using h₁.2)
      (by simpa [Nat.add_assoc] using h₂.2)
  · intro a d hd hend
    obtain ⟨t,ht,hs⟩ := h.meets (off+a) d hd (by omega)
    exact ⟨t,ht,by have := Nat.mul_le_mul_right d ht; omega, by simpa [Nat.add_assoc] using hs⟩

private theorem least {P : Nat → Prop} (v : Nat) (hv : P v) :
    ∃ k ≤ v, P k ∧ ∀ t < k, ¬P t := by
  induction v using Nat.strongRecOn with
  | ind v ih =>
    by_cases earlier : ∃ t < v, P t
    · obtain ⟨t,ht,hP⟩ := earlier
      obtain ⟨k,hk,hQ,hm⟩ := ih t ht hP
      exact ⟨k,by omega,hQ,hm⟩
    · exact ⟨v,by omega,hv,fun t ht h => earlier ⟨t,ht,h⟩⟩

private structure Arrangement (n p q u : Nat) (S : Nat → Prop) : Prop where
  window : Window n S
  leftRed : S p
  rightRed : S q
  blue : ∀ x, p<x → x<q → ¬S x
  extra : u>0 → S (p-u)
  nearBlue : ∀ t, 0<t → t<u → ¬S (p-t) ∧ ¬S (q+t)

private theorem base_bit : ∀ d : Fin 14, 0 < d.val → ∀ t : Fin 13,
    bases[d.val-1]!.testBit (5*(t.val*d.val)) = true := by decide +kernel

private theorem lineBit {d : Nat} (hd : 0 < d) (hd' : d ≤ 13) {t : Nat} (ht : t ≤ 12) (a : Nat) :
    (bases[d-1]! <<< (5*a)).testBit (5*(a+t*d)) = true := by
  simpa [Nat.testBit_shiftLeft, Nat.mul_add, Nat.le_add_right] using
    base_bit ⟨d,by omega⟩ hd ⟨t,by omega⟩

private theorem hits_window {n : Nat} {S : Nat → Prop} (hn : 13≤n ∧ n≤161) (hm : LineMeets n S) : Hits n S := by
  intro i
  let d := i/161+1
  let e := i%161
  by_cases h : 12*d ≤ e ∧ e < n
  · have hd : 0 < d := by dsimp [d]; omega
    have hd' : d ≤ 13 := by omega
    obtain ⟨t, ht, hr⟩ := hm (e-12*d) d hd (by omega)
    refine ⟨_, ?_, hr⟩
    simpa only [pattern, show 12*(i/161+1) ≤ i%161 ∧ i%161 < n from h, true_and, if_true] using lineBit hd hd' ht (e-12*d)
  · obtain ⟨t,ht,hr⟩ := hm 0 1 (by decide) (by omega)
    refine ⟨_, ?_, hr⟩
    simpa [pattern, show ¬(12*(i/161+1) ≤ i%161 ∧ i%161 < n) from h] using lineBit (d:=1) (by decide) (by decide) ht 0

private def Permitted (p q u x : Nat) := (x≤p ∨ q≤x) ∧ (x≤p-u ∨ p≤x) ∧ (x≤q ∨ q+u≤x)

private instance (p q u x : Nat) : Decidable (Permitted p q u x) :=
  inferInstanceAs (Decidable ((x≤p ∨ q≤x) ∧ (x≤p-u ∨ p≤x) ∧ (x≤q ∨ q+u≤x)))

private def planted (n p q u raw : Nat) : State :=
  let s : State := ((mark p,widen raw),(pointHits p,n))
  let t := leftStep s q
  if u=0 then t else leftStep t (p-u)

private theorem checked {n p q u r a : Nat} {S : Nat → Prop} (raw : Nat)
    (h : Arrangement n p q u S) (hc : Cover n r a) (hn : 13≤n ∧ n≤161)
    (ha : ∀ i : Fin n, Permitted p q u i.val → (widen raw).testBit (5*i.val)=true)
    (he : planted n p q u raw = fromBits n r a) : False := by
  have lim : ∀ x, S x → x≤160 := fun x hx => by have := h.window.inside x hx; omega
  have hp := mark_good h.window.triples h.leftRed (lim _ h.leftRed)
  have hq := mark_good h.window.triples h.rightRed (lim _ h.rightRed)
  have both := join_good hp hq
  have amb : ∀ x, S x → (widen raw).testBit (5*x)=true := by
    intro x hx
    apply ha ⟨x,h.window.inside _ hx⟩
    change (x≤p ∨ q≤x) ∧ (x≤p-u ∨ p≤x) ∧ (x≤q ∨ q+u≤x)
    refine ⟨?_,?_,?_⟩
    · by_cases a : p<x
      · exact Or.inr (Nat.le_of_not_gt (fun b => h.blue x a b hx))
      · omega
    · by_cases a : x<p
      · left
        apply Classical.byContradiction
        intro b
        have t := (h.nearBlue (p-x) (by omega) (by omega)).1
        rw [show p-(p-x)=x by omega] at t
        exact t hx
      · omega
    · by_cases a : q<x
      · right
        apply Classical.byContradiction
        intro b
        have t := (h.nearBlue (x-q) (by omega) (by omega)).2
        rw [show q+(x-q)=x by omega] at t
        exact t hx
      · omega
  have safeQ := add_safe hp amb h.rightRed
  have hit := hits_window hn h.window.meets
  have cl : Closed (planted n p q u raw) := he ▸ hc
  by_cases e : u=0
  · simp only [planted,e,if_true] at cl
    exact cl S lim h.window.triples hit both safeQ
  · simp only [planted,if_neg e] at cl
    have hu := h.extra (by omega)
    exact cl S lim h.window.triples hit (join_good both (mark_good h.window.triples hu (lim _ hu)))
      (add_safe both safeQ hu)

end OMA.GreenH2Windows

namespace OMA.GreenH2Windows
private def ClosedOpt : Option State → Prop
  | none => True
  | some s => Closed s

private def advanceOne (pick : Nat → Nat) : Nat → Bool → State → Option State
  | 0, _, s => some s
  | fuel + 1, direction, s =>
    let rest := live s (splitSlot s)
    if rest = 0 then none else
      let forced := pointIndex rest
      if rest = 1 <<< (5 * forced) then
        advanceOne pick fuel direction (leftStep s forced)
      else
        let p := pick rest
        some (if direction then rightStep s p else leftStep s p)

private def walkList (pick : Nat → Nat) (seed : State) : List Bool → Option State
  | [] => some seed
  | direction :: path =>
    (walkList pick seed path).bind (advanceOne pick 162 direction)

private structure Branch (pick : Nat → Nat) (seed : State) (path : List Bool) : Prop where
  closed : ClosedOpt (walkList pick seed path)

private def low (q : Nat) : Nat := q ^^^ (q &&& (q-1))

theorem reverse_low_spec (q : Nat) (hq : q ≠ 0) :
    ∃ i, q.testBit i = true ∧ low q = 2^i := by
  induction q using Nat.strongRecOn with
  | ind q ih =>
    by_cases odd : q % 2 = 1
    · have half : (q-1)/2 = q/2 := by omega
      refine ⟨0, by simp [odd], ?_⟩
      apply Nat.eq_of_testBit_eq
      intro i
      cases i with
      | zero =>
        rw [low, Nat.testBit_xor, Nat.testBit_and]
        simp [odd, show (q-1)%2 = 0 by omega]
      | succ i =>
        simp only [low, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow]
        simp only [Nat.testBit_succ, half]
        cases (q/2).testBit i <;> simp
    · have half : (q-1)/2 = q/2-1 := by omega
      obtain ⟨i, hi, he⟩ := ih (q/2) (by omega) (by omega)
      refine ⟨i+1, by simpa [Nat.testBit_succ] using hi, ?_⟩
      apply Nat.eq_of_testBit_eq
      intro j
      cases j with
      | zero =>
        rw [low, Nat.testBit_xor, Nat.testBit_and]
        simp [odd]
      | succ j =>
        have eq := congrArg (fun v : Nat => v.testBit j) he
        simp only [low, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow] at eq ⊢
        simp only [Nat.testBit_succ, half, Nat.succ.injEq]
        exact eq

private def reverseRest (q a : Nat) : Nat :=
  let u := Nat.xor q (Nat.land q (Nat.sub q (nat_lit 1)))
  Nat.land a (Nat.shiftRight (Nat.mul u (nat_lit 0x1084210842108421000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000802008020080200802008020080200800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400080010002000400080010002000400080010002000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200002000020000200002000020000200002000020000200002000020000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000080000040000020000010000008000004000002000001000000800000400000200000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000002000000080000002000000080000002000000080000002000000080000002000000080000002000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000080000000100000000200000000400000000800000001000000002000000004000000008000000010000000020000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000002000000000200000000020000000002000000000200000000020000000002000000000200000000020000000002000000000200000000020000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000080000000000400000000002000000000010000000000080000000000400000000002000000000010000000000080000000000400000000002000000000010000000000000000000000000000000000000000000000000000000000000000008000000000002000000000000800000000000200000000000080000000000020000000000008000000000002000000000000800000000000200000000000080000000000020000000000008000000000000000000000000000000000000000000000000004000000000000080000000000001000000000000020000000000000400000000000008000000000000100000000000002000000000000040000000000000800000000000010000000000000200000000000004000000000000000000000000000000000002000000000000002000000000000002000000000000002000000000000002000000000000002000000000000002000000000000002000000000000002000000000000002000000000000002000000000000002000000000000002000000000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001)) (nat_lit 0x28cc))

private def sitePlane : Nat := 0x108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421

private theorem sitePlaneBits : ∀ p : Fin 161, sitePlane.testBit (5*p.val) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private theorem transposeLines : ∀ k : Fin 2093,
    ((masks[4]!).testBit (5*k.val+4) = true →
      (reverseRest (2^(5*k.val+4)) sitePlane = pattern 160 k.val)) := by
  decide +kernel

private theorem rawLow (q : Nat) : Nat.xor q (Nat.land q (Nat.sub q 1)) = low q := rfl

private def primMin (z tallies : Nat) : Nat :=
  let q0 := Nat.land z tallies
  bif Nat.beq q0 (nat_lit 0) then
    let t1 := Nat.add tallies slots
    let q1 := Nat.land z t1
    bif Nat.beq q1 (nat_lit 0) then
      let t2 := Nat.add t1 slots
      let q2 := Nat.land z t2
      bif Nat.beq q2 (nat_lit 0) then minMask z (nat_lit 11) (Nat.add t2 slots) else q2
    else q1
  else q0

private def lookupPoint (x : Nat) : Nat :=
  Nat.mod (Nat.shiftRight (nat_lit 0x1156a09b803924348319387e2b696379421c3a5e077d151743706602950003121b8793610f7f0e004f4c8916465a855c37882509300000471d2e0c41364896579a601f20002c1400775426184b53743c499435910522785b3b8b3e9f921e00006e7c0021506a824e76750a4401409e8c976284739d5155865f7b328d062f049c6c3300004d6429650b3d31716859523f58101a996d6b275d08907298230d1381288e6f2d8a7a8f2a454a0067) (Nat.mul (nat_lit 8)
    (Nat.mod (Nat.xor x (Nat.sub x (nat_lit 1))) (nat_lit 173)))) (nat_lit 256)

private def lookupMedian (v : Nat) : Nat :=
  lookupPoint (skipPoints (Nat.div (Nat.mod v (nat_lit 31)) (nat_lit 2)) v)

private def basis (p : Nat) : Nat :=
  let shift := Nat.mul (nat_lit 5) p
  let base := Nat.add (nat_lit 4400) (Nat.mul (nat_lit 1200) (Nat.mod p (nat_lit 2)))
  Nat.lor (Nat.shiftLeft (nat_lit 1) (Nat.add shift shift))
    (Nat.lor (Nat.shiftLeft (nat_lit 1) (Nat.sub (nat_lit 3210) shift))
      (Nat.shiftLeft (nat_lit 1) (Nat.add base (Nat.mul (nat_lit 5) (Nat.div p (nat_lit 2))))))

private def blocked (m p : Nat) : Nat :=
  let shift := Nat.mul (nat_lit 5) p
  let base := Nat.add (nat_lit 4400) (Nat.mul (nat_lit 1200) (Nat.mod p (nat_lit 2)))
  Nat.lor (Nat.shiftRight m shift)
    (Nat.lor (Nat.shiftRight m (Nat.sub (nat_lit 3210) (Nat.add shift shift)))
      (Nat.shiftRight m (Nat.sub base (Nat.mul (nat_lit 5) (Nat.div (Nat.add p (nat_lit 1)) (nat_lit 2))))))

private def pack (m : Marks) : Nat :=
  (m.dbl % (1 <<< 1601)) ||| ((m.rev % (1 <<< 801)) <<< 2410) |||
    ((m.ev % (1 <<< 401)) <<< 4400) ||| ((m.od % (1 <<< 401)) <<< 5600)

private def PackedGood (R : Nat → Prop) (m : Nat) :=
  ∀ p t, R p → R t → p ≤ 160 → t ≤ 160 → t ≠ p → (blocked m p).testBit (5*t) = false

private theorem blocked_spec (m p : Nat) : blocked m p =
    (m >>> (5*p)) ||| ((m >>> (3210-(5*p+5*p))) |||
    (m >>> ((4400+1200*(p%2))-5*((p+1)/2)))) := rfl

private theorem packed_field_bit (x width base i : Nat) :
    (((x % (1 <<< width)) <<< base).testBit i) =
      (decide (base ≤ i) && (decide (i-base < width) && x.testBit (i-base))) := by
  rw [Nat.testBit_shiftLeft]
  rw [Nat.shiftLeft_eq, Nat.one_mul]
  rw [Nat.testBit_mod_two_pow]

private theorem packed_field_false (x width base i : Nat)
    (h : base ≤ i → i < base + width → x.testBit (i-base) = false) :
    (((x % (1 <<< width)) <<< base).testBit i) = false := by
  rw [packed_field_bit]
  by_cases hlo : base ≤ i
  · by_cases hhi : i-base < width
    · simp [hlo, hhi, h hlo (by omega)]
    · simp [hhi]
  · simp [hlo]

private theorem packed_pack_bit (s : Marks) (i : Nat)
    (hd : i < 1601 → s.dbl.testBit i = false)
    (hr : 2410 ≤ i → i < 3211 → s.rev.testBit (i-2410) = false)
    (he : 4400 ≤ i → i < 4801 → s.ev.testBit (i-4400) = false)
    (ho : 5600 ≤ i → i < 6001 → s.od.testBit (i-5600) = false) :
    (pack s).testBit i = false := by
  unfold pack
  rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or]
  have h0 : (s.dbl % (1 <<< 1601)).testBit i = false := by
    simpa only [Nat.shiftLeft_zero] using
      packed_field_false s.dbl 1601 0 i (fun _ hi => hd hi)
  have h1 := packed_field_false s.rev 801 2410 i hr
  have h2 := packed_field_false s.ev 401 4400 i he
  have h3 := packed_field_false s.od 401 5600 i ho
  rw [h0, h1, h2, h3]
  rfl

private theorem packed_pack_lane (s : Marks) {p t : Nat} (hp : p ≤ 160) (ht : t ≤ 160)
    (h : (forbidden s p).testBit (5*t) = false) :
    (blocked (pack s) p).testBit (5*t) = false := by
  simp only [forbidden, Nat.testBit_or, Nat.testBit_shiftRight, Bool.or_eq_false_iff] at h
  rcases h with ⟨⟨hr, hd⟩, hm⟩
  have hr' : (decide (10*p ≤ 800+5*t) && s.rev.testBit (800+5*t-10*p)) = false := by
    simpa only [Nat.testBit_shiftLeft] using hr
  have hm' : (decide (5*((p+1)/2) ≤ 5*t) &&
      (if p%2=0 then s.ev else s.od).testBit (5*t-5*((p+1)/2))) = false := by
    simpa only [Nat.testBit_shiftLeft] using hm
  rw [blocked_spec]
  simp only [Nat.testBit_or, Nat.testBit_shiftRight, Bool.or_eq_false_iff]
  constructor
  · exact packed_pack_bit s (5*p+5*t) (fun _ => hd) (by intros; omega)
      (by intros; omega) (by intros; omega)
  constructor
  · apply packed_pack_bit
    · intros; omega
    · intro hlo _
      have hg : 10*p ≤ 800+5*t := by omega
      rw [show 3210-(5*p+5*p)+5*t-2410 = 800+5*t-10*p by omega]
      simpa [hg] using hr'
    · intros; omega
    · intros; omega
  · by_cases ep : p%2=0
    · rw [ep]
      apply packed_pack_bit
      · intros; omega
      · intros; omega
      · intro hlo _
        have hg : 5*((p+1)/2) ≤ 5*t := by omega
        rw [show 4400+1200*0-5*((p+1)/2)+5*t-4400 = 5*t-5*((p+1)/2) by omega]
        simpa [ep, hg] using hm'
      · intros; omega
    · have op : p%2=1 := by omega
      rw [op]
      apply packed_pack_bit
      · intros; omega
      · intros; omega
      · intros; omega
      · intro hlo _
        have hg : 5*((p+1)/2) ≤ 5*t := by omega
        rw [show 4400+1200*1-5*((p+1)/2)+5*t-5600 = 5*t-5*((p+1)/2) by omega]
        simpa [ep, hg] using hm'

private theorem pack_good {R} {s : Marks} (hs : Good R s) : PackedGood R (pack s) := by
  intro p t hp ht hp' ht' hne
  exact packed_pack_lane s hp' ht' (hs p t hp ht hne)

set_option maxRecDepth 20000 in
private theorem packed_rows : ∀ q : Fin 161, basis q.val = pack (mark q.val) := by decide +kernel

private theorem basis_good {R} (hn : NoTriple R) {q} (hq : R q) (hq' : q ≤ 160) :
    PackedGood R (basis q) := by
  rw [show basis q = pack (mark q) from packed_rows ⟨q, by omega⟩]
  exact pack_good (mark_good hn hq hq')

private theorem packed_join {R} {m k} (hm : PackedGood R m) (hk : PackedGood R k) :
    PackedGood R (Nat.lor m k) := by
  intro p t hp ht hp' ht' hne
  have hm' := hm p t hp ht hp' ht' hne
  have hk' := hk p t hp ht hp' ht' hne
  change (blocked (m ||| k) p).testBit (5*t) = false
  simp only [blocked_spec, Nat.testBit_or, Nat.testBit_shiftRight, Bool.or_eq_false_iff] at hm' hk' ⊢
  exact ⟨⟨hm'.1, hk'.1⟩, ⟨hm'.2.1, hk'.2.1⟩, ⟨hm'.2.2, hk'.2.2⟩⟩

private theorem packedRed_safe {R : Nat → Prop} {m a p : Nat}
    (hb : ∀ t, R t → t ≤ 160) (hm : PackedGood R m)
    (ha : ∀ t, R t → a.testBit (5*t) = true) (hp : R p) :
    ∀ t, R t → (Nat.lor (Nat.xor a (Nat.land a (blocked m p)))
      (1 <<< (5*p))).testBit (5*t) = true := by
  intro t ht
  by_cases he : t = p
  · simp [he, Nat.shiftLeft_eq]
  · simp [Nat.testBit_xor, ha t ht, hm p t hp ht (hb p hp) (hb t ht) he]

private def hotPoint (x : Nat) : Nat :=
  Nat.land (Nat.shiftRight (nat_lit 0x519204315445807259953a869c1f07113c9a6a34337b1225573b0c6046481e528f7d833978094f757174791a5c5377660d98917c2d4d3d001d876c89815f88939f2e561c6722437a4c170a4a69906414611065133f189b5b689d299473166d057f4e42370e30381b366e508e9e7e2b40475e1526020b6b28232024a05a278a322c3e016f99970f5d8c0676632a848519498d6258704b358b4408212f96038255410000) (Nat.mul (nat_lit 8) (Nat.mod x (nat_lit 163)))) (nat_lit 255)

private theorem hotRows : ∀ i : Fin 161, hotPoint (1 <<< (5*i.val)) = i.val := by decide +kernel

private theorem binary_parts {r : Nat} (hn : r ≠ 0) (ho : r &&& (r-1) ≠ 0)
    (hp : (r &&& (r-1)) &&& ((r &&& (r-1))-1) = 0) :
    ∃ j k, r &&& (r-1) = 2^j ∧ r ^^^ (r &&& (r-1)) = 2^k := by
  let j := r.log2
  let v := r - 2^j
  have hrange := (Nat.log2_eq_iff (n := r) (k := j) (by omega)).mp (show r.log2 = j from rfl)
  have hr : r = v + 2^j := by dsimp [v]; omega
  have hv : v < 2^j := by rw [Nat.pow_succ] at hrange; omega
  have hv0 : v ≠ 0 := by
    intro hz
    have hpow : r.isPowerOfTwo := ⟨j, by simpa [hz] using hr⟩
    exact ho ((Nat.and_sub_one_eq_zero_iff_isPowerOfTwo hn).mpr hpow)
  have hhigh : (r &&& (r-1)).testBit j := by
    apply Nat.and_sub_one_testBit_log2 hn
    intro h
    exact ho ((Nat.and_sub_one_eq_zero_iff_isPowerOfTwo hn).mpr h)
  obtain ⟨l, hl⟩ := (Nat.and_sub_one_eq_zero_iff_isPowerOfTwo ho).mp hp
  have hj : l = j := by simpa [hl, Nat.testBit_two_pow] using hhigh
  have hl' : r &&& (r-1) = 2^j := hj ▸ hl
  have hr' : r = v ||| 2^j := hr.trans (Nat.or_two_pow_eq_add_of_lt hv).symm
  have hsub : r-1 = (v-1) ||| 2^j := by
    rw [Nat.or_two_pow_eq_add_of_lt (show v-1 < 2^j by omega), hr]; omega
  have hvand : v &&& (v-1) = 0 := by
    apply Nat.eq_of_testBit_eq
    intro i
    have h := congrArg (fun x : Nat => x.testBit i) hl'
    have hvi : i = j → v.testBit i = false := by
      intro hi; subst i; exact Nat.testBit_lt_two_pow hv
    have hwi : i = j → (v-1).testBit i = false := by
      intro hi; subst i; exact Nat.testBit_lt_two_pow (by omega)
    change (r &&& (r-1)).testBit i = (2^j).testBit i at h
    rw [hsub, hr'] at h
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_two_pow] at h
    by_cases hi : i = j
    · simp [hvi hi, hwi hi]
    · have hj' : j ≠ i := Ne.symm hi
      simpa [hj'] using h
  obtain ⟨k, hk⟩ := (Nat.and_sub_one_eq_zero_iff_isPowerOfTwo hv0).mp hvand
  refine ⟨j, k, hl', ?_⟩
  rw [hl', hr', ← hk]
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : j = i
  · subst i; simp [Nat.testBit_two_pow, Nat.testBit_lt_two_pow hv]
  · simp [Nat.testBit_two_pow, hi]

private def validBit (n k : Nat) : Prop :=
  ∃ i : Fin 2093, k = 5*i.val+4 ∧ (masks[4]!).testBit k = true ∧
    12*(i.val/161+1) ≤ i.val%161 ∧ i.val%161 < n

private def legalRow (n : Nat) (i : Fin 2093) : Nat :=
  if (masks[4]!).testBit (5*i.val+4) = true ∧
    12*(i.val/161+1) ≤ i.val%161 ∧ i.val%161 < n then 2^(5*i.val+4) else 0

private def legalWord (n : Nat) :=
  (List.finRange 2093).foldr (fun i w => legalRow n i ||| w) 0

private theorem legalFold (n k : Nat) (l : List (Fin 2093))
    (h : (l.foldr (fun i w => legalRow n i ||| w) 0).testBit k = true) : validBit n k := by
  induction l with
  | nil => simp at h
  | cons i l ih =>
    simp only [List.foldr_cons, Nat.testBit_or, Bool.or_eq_true_iff] at h
    rcases h with row | tail
    · unfold legalRow at row
      split at row
      · rename_i yes
        have eq : 5*i.val+4 = k := by simpa only [Nat.testBit_two_pow, decide_eq_true_eq] using row
        exact ⟨i, eq.symm, eq ▸ yes.1, yes.2⟩
      · simp at row
    · exact ih tail

private theorem landSubset (z t k : Nat) (h : (Nat.land z t).testBit k = true) :
    z.testBit k = true := by
  change (z &&& t).testBit k = true at h
  rw [Nat.testBit_and] at h
  exact (Bool.and_eq_true_iff.mp h).1

private theorem minMaskSubset (z fuel tallies k : Nat)
    (h : (minMask z fuel tallies).testBit k = true) : z.testBit k = true := by
  induction fuel generalizing tallies with
  | zero => simp [minMask] at h
  | succ fuel ih =>
    change (if Nat.beq (Nat.land z tallies) 0 then minMask z fuel (Nat.add tallies slots)
      else Nat.land z tallies).testBit k = true at h
    split at h
    · exact ih _ h
    · exact landSubset _ _ _ h

private theorem primMinSubset (z tallies k : Nat)
    (h : (primMin z tallies).testBit k = true) : z.testBit k = true := by
  unfold primMin at h
  simp only [Bool.cond_eq_ite] at h
  split at h
  · split at h
    · split at h
      · exact minMaskSubset _ _ _ _ h
      · exact landSubset _ _ _ h
    · exact landSubset _ _ _ h
  · exact landSubset _ _ _ h

private abbrev AdviceWorker := Nat → Nat → Nat → Nat → Nat

private def adviceRed (next : AdviceWorker) (p bit z a m tape : Nat) : Nat :=
  let shift := Nat.mul (nat_lit 5) p
  let newA := Nat.lor (Nat.xor a (Nat.land a (blocked m p))) bit
  let newZ := Nat.xor z (Nat.land z (Nat.shiftLeft convolution (Nat.add shift (nat_lit 4))))
  next newZ newA (Nat.lor m (basis p)) tape

private def adviceFork (next : AdviceWorker) (rest z a m tape : Nat) (flip : Bool) : Nat :=
  let others := Nat.land rest (Nat.sub rest (nat_lit 1))
  bif Nat.beq (Nat.land others (Nat.sub others (nat_lit 1))) (nat_lit 0) then
    let lowBit := Nat.xor rest others
    let first := bif flip then lowBit else others
    let second := Nat.xor rest first
    let mid := adviceRed next (hotPoint first) first z a m tape
    adviceRed next (hotPoint second) second z (Nat.xor a first) m mid
  else
    let p := bif flip then
      lookupPoint (skipPoints (Nat.sub (Nat.div (Nat.mod rest (nat_lit 31)) (nat_lit 2)) (nat_lit 1)) rest)
      else lookupMedian rest
    let bit := Nat.shiftLeft (nat_lit 1) (Nat.mul (nat_lit 5) p)
    let mid := adviceRed next p bit z a m tape
    next z (Nat.xor a bit) m mid

private def adviceSignature (rest : Nat) : Nat :=
  let others := Nat.land rest (Nat.sub rest (nat_lit 1))
  bif Nat.beq (Nat.land others (Nat.sub others (nat_lit 1))) (nat_lit 0) then rest
  else lookupMedian rest

private def thirdMask (a first second : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | fuel+1, q =>
    bif Nat.beq q (nat_lit 0) then (nat_lit 0) else
      let sig := adviceSignature (reverseRest q a)
      bif Nat.beq sig first || Nat.beq sig second then
        thirdMask a first second fuel (Nat.land q (Nat.sub q (nat_lit 1)))
      else q

private def adviceThird (next : AdviceWorker) (rest q2 z a m tape : Nat) : Nat :=
  let first := adviceSignature rest
  let second := adviceSignature (reverseRest q2 a)
  let q3 := thirdMask a first second (nat_lit 2093) (Nat.land q2 (Nat.sub q2 (nat_lit 1)))
  bif Nat.beq q3 (nat_lit 0) then adviceFork next rest z a m tape true
  else
    let rest3 := reverseRest q3 a
    bif Nat.beq (Nat.land rest3 (Nat.sub rest3 (nat_lit 1))) (nat_lit 0) then (nat_lit 0)
    else adviceFork next rest3 z a m tape false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def AdviceZero (next : AdviceWorker) : Prop := ∀ z a m, next z a m 0 = 0

set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private theorem adviceRed_zero {next : AdviceWorker} (zero : AdviceZero next) (p bit z a m : Nat) :
    adviceRed next p bit z a m 0 = 0 := zero _ _ _

set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private theorem adviceFork_zero {next : AdviceWorker} (zero : AdviceZero next) (rest z a m : Nat) (flip : Bool) :
    adviceFork next rest z a m 0 flip = 0 := by
  simp only [adviceFork, Bool.cond_eq_ite]
  split
  · rw [adviceRed_zero zero, adviceRed_zero zero]
  · rw [adviceRed_zero zero, zero]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private theorem thirdMask_subset (a first second : Nat)
    (fuel q k : Nat) (h : (thirdMask a first second fuel q).testBit k = true) :
    q.testBit k = true := by
  induction fuel generalizing q with
  | zero => simp [thirdMask] at h
  | succ fuel ih =>
    simp only [thirdMask, Bool.cond_eq_ite] at h
    split at h
    · simp at h
    · split at h
      · exact landSubset _ _ _ (ih _ h)
      · exact h

section
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def commonCatalog : List Nat := [
  0x40000000000000000000000000000040100000004010000000000000000000000000000010000000000000000000000401000000000000000000000000000400004000000100400000000000000000000000000100001000000000000000000000000000400000000000000000000010040000000000000000000000000010000100000004010000000000000000040000000000010040000000000000000000001000000000000000000000000000000,
  0x40000000000000000000000000000040100000004010000000000000000000000000000010000000000000000000000401000000000000000000000000000400004000000100400000000000000000000000000100001000000000000000000000000000400000000000000000000010040000000000000000000000000010000100000004010000000000000000040000000000010040000000000000000000001000000000000000004000000000000,
  0x10000000001000010000000400000000000000000000000000100400000000000000400000010000000000000000000000000000000040000001000000000000000004000040000000000000000000000000000000100400000000040100000000000000000000000000000000400000000000000000000010000000400000000000000000004000000000001004000000000000000010000100000000000000000000000000000000400000000000000000,
  0x4000000000001000000000000001004000000000000000000000000000000010000000000004010000100400000000000000000000000040000000000000000000400000000000000001000000000000000000000000100000000000000000000004000000100000000000000000000004010000000000004000040000000000000000000000000010000000000000000040100001000000000000400000000000000000000000000100000000000000000000,
  0x4000000000401000000000000001004000000000000000000000000000000010000000000004010000100400000000000000000000000040000000000000000000400000000000000001000000000000000000000000100000000000000000000004000000100000000000000000000004010000000000004000040000000000000000000000000010000000000000000040100001000000000000400000000000000000000000000100000000000000000000,
  0x1000000000000000000010000000000000000040000000004000000000000004010000100000000000000100000000000000000000000000000000400000000000000001000000040000000000000000000000000000000100001004000000000400000000000000000004000000000000004000000000001000000000000001000010000000000000000040000000000000000000000000000000100000000000000100000004000000000000000000000000400,
  0x1000000000000000000010000000000000000040000000004000000000000004010000100000000000000100000000000000000000000000000000400000000000000001000000040000000000000000000000000000000100001004000000000400000000000000000004000000000000004000000000001000000000000001000010000000000000000040000000000000000000000000000000100000000000000100000004000000000000000000040000400,
  0x1000000000000000000010000000000000000040000000004000000000000004010000100000000000000100000000000000000000000000040000400000000000000001000000040000000000000000000000000000000100001004000000000400000000000000000004000000000000004000000000001000000000000001000010000000000000000040000000000000000000000000000000100000000000000100000004000000000000000000000000400,
  0x1000000000000000000010000000000000000040000000004000000000000004010000100000000000000100000000000000000000000000040000400000000000000001000000040000000000000000000000000000000100001004000000000400000000000000000004000000000000004000000000001000000000000001000010000000000000000040000000000000000000000000000000100000000000000100000004000000000000000000040000400,
  0x1000000000000000000010000000000000000040000000004000000000000004010000100000000010000100000000000000000000000000000000400000000000000001000000040000000000000000000000000000000100001004000000000400000000000000000004000000000000004000000000001000000000000001000010000000000000000040000000000000000000000000000000100000000000000100000004000000000000000000000000400,
  0x1000000000000000000010000000000000000040000000004000000000000004010000100000000010000100000000000000000000000000000000400000000000000001000000040000000000000000000000000000000100001004000000000400000000000000000004000000000000004000000000001000000000000001000010000000000000000040000000000000000000000000000000100000000000000100000004000000000000000000040000400,
  0x400000000000000000000000000000001000000000000001004000040000000000000000000000004010000000000000000000000001000000000000000000000000000001004000040100000000000000000000000000000100400004000000000000000010040000000000000000000000000000000100000000000040000400000000000000000000000000100400000010000000000000000000000001000000000000000000000000000400000000000000000,
  0x400000000000000000000000000000001000000000000001004000040000000000000000000000004010000000000000000000000001000000000000000000000000000001004000040100000000000000000000000000000100400004000000000000000010040000000000000000000000000000000100000000000040000400000000000000000000000000100400000010000000000000000000000001000000000000000000000040000000000000000000000,
  0x400000000000000000000000000000001000000000000001004000040000000000000000000000004010000000000000000000000001000000000000000000000000000001004000040100000000000000000000000000000100400004000000000000000010040000000000000000000000000000000100000000000040000400000000000000000000000000100400000010000000000000000000000001000000000000000000000040000400000000000000000,
  0x100000000000000000400000000000000000000000040000000000010000100000000000040000001004000000000000000000000000400000000000000000000000000000401000000000100400000000000000000000000000100001000000000000000000000000000400000000000000000000010000000000004000000100000000000040100000000000000000000000010000000400000000040000000000000000000000000010000000000000000000000000,
  0x100000000000000000400000000000000000000000040000000000010000100000000000040000001004000000000000000000000000400000000000000000000000000000401000000000100400000000000000000000000000100001000000000000000000000000000400000000000000000000010000000000004000000100000000000040100000000000000000000000010000000400000000040000000000000000000000000010000000400000000000000000,
  0x100000000000040000001000000000000001000000000000000000010000000000000000000000400004000000000000000000000000000004010000000401000000000000000000000000100000004000000000000000000000100000000000000000000000000040000000000010000000000000000000000000000000040100000000000040000401000000000000000000000000000000004000040000001000000000000001000000000000000000000000000000,
  0x100000000000040000001000000000000001000000000000000000010000000000000000000000400004000000000000000000000000000004010000000401000000000000000000000000100000004000000000000000000000100000000000000000000000000040000000000010000000000000000000000000000000040100000000000040000401000000000000000000000000000000004000040000001000000000000001000000000100000000000000000000,
  0x100000000000040000001000000000000001000000000000000000010000000000000000000000400004000000000000000000000000000004010000000401000000000000000000000000100000004000000000000000000000100000000000000000000000000040000000000010000000000000000000000000000000040100000000000040000401000000000000000000000000000000004000040000001004000000000001000000000000000000000000000000,
  0x100000000000040000001000000000000001000000000000000000010000000000000000000000400004000000000000000000000000000004010000000401000000000000000000000000100000004000000000000000000000100000000000000000000000000040000000000010000000000000000000000000000000040100000000000040000401000000000000000000000000000000004000040000001004000000000001000000000100000000000000000000,
  0x40000000000000040000000000000000000000000000000100000000000000000400004000000000000004000000000001000000000000001000000000000000000010000000001004000040000000000000000000000000000000100000004000000000000000010000000000000000000000000000000040000000000000040000401000000000000001000000000100000000000000000001000000000000000004000000000000000000000000000000010000000000,
  0x40000000000000040000000000000000000000000000000100000000000000000400004000000000000004000000000001000000000000001000000000000000000010000000001004000040000000000000000000000000000000100000004000000000000000010000000000000000000000000000000040000000000000040000401000000000000001000000000100000000000000000001000000000000000004000000000000004000000000000000010000000000,
  0x40000000000000040000000000000000000000000000000100000000000000000400004000000000000004000000000001000000000000001000000000000000000010000000001004000040000000000000000000000000000000100000004000000000000000010000000000000000000000000000000040000000000000040000401000000000000001000000000100000000000000000400000000000000000004000000000000000000000000001000010000000000,
  0x40000000000000040000000000000000000000000000000100000000000000000400004000000000000004000000000001000000000000001000000000000000000010000000001004000040000000000000000000000000000000100000004000000000000000010000000000000000000000000000000040000000000000040000401000000000000001000000000100000000000000000400000000000000000004000000000000004000000000001000010000000000,
  0x40000000000000040000000000000000000000000000000100000000000000000400004000000000000004000000000001000000000000001000000000000000000010000000001004000040000000000000000000000000000000100000004000000000000000010000000000000000000000000000000040000000000000040000401000000000000001000000000100000000000000000401000000000000000000000000000000004000000000000000010000000000,
  0x40000000000000040000000000000000000000000000000100000000000000000400004000000000000004000000000001000000000000001000000000000000000010000000001004000040000000000000000000000000000000100000004000000000000000010000000000000000000000000000000040000000000000040000401000000000000001000000000100000000000000000401000000000000000000000000000000004000000000000000010000100000,
  0x40000000000000040000000000000000000000000000000100000000000000000400004000000000000004000000000001000000000000001000000000000000000010000000001004000040000000000000000000000000000000100000004000000000000000010000000000000000000000000000000040000000000000040000401000000000000001000000000100000000000000000401000000000000000004000000000000000000000000000000010000000000,
  0x40000000000000040000000000000000000000000000000100000000000000000400004000000000000004000000000001000000000000001000000000000000000010000000001004000040000000000000000000000000000000100000004000000000000000010000000000000000000000000000000040000000000000040000401000000000000001000000000100000000000000000401000000000000000004000000000000004000000000000000010000000000,
  0x40000000000000040000000000000000000000000000000100000000000000000400004000000000000004000000000001000000000000001000000000000000000010000000001004000040000000000000000000000000000000100000004000000000000000010000100000000000000000000000000040000000000000040000401000000000000001000000000100000000000000000400000000000000000004000000000000000000000000001000010000000000,
  0x40000000000010000000001000010000000400000000000000000000000000100400000000000000400000010000000000000000000000000000000040000001000000000000000004000040000000000000000000000000000000100400000000040100000000000000000000000000000000400000000000000000000010000000400000000000000000004000000000001004000000000000000010000100000000000000000000000000000000400000000000000000,
  0x40000000004000000000001000000000000001004000000000000000000000000000000010000000000004010000100400000000000000000000000040000000000000000000400000000000000001000000000000000000000000100000000000000000000004000000100000000000000000000004010000000000004000040000000000000000000000000010000000000000000040100001000000000000400000000000000000000000000100000000000000000000,
  0x4000000000000000000000000001000000000100000004000000000000000000000000401000000000000400000010000000000004000000000000000000000100000000000000000000000000040000400000000000000000000000000100400000000040100000000000000000000000000000100000000000000000000000010040000001000000000000400004000000000001000000000000000000000000100000000000000000400000000040000000000000000000000,
  0x1000000000000000000000000000400000000000000000000000040000000000010000100000000000040000001004000000000000000000000000400000000000000000000000000000401000000000100400000000000000000000000000100001000000000000000000000000000400000000000000000000010000000000004000000100000000000040100000000000000000000000010000000400000000040000000000000000000000000010000000000000000000000000,
  0x1000000000000000000000000000400000000000000000000000040000000000010000100000000000040000001004000000000000000000000000400000000000000000000000000000401000000000100400000000000000000000000000100001000000000000000000000000000400000000000000000000010000000000004000000100000000000040100000000000000000000000010000000400000000040000000000000000000000000010000000400000000000000000,
  0x1000000000000001000000000000000000010000000000000000040000000004000000000000004010000100000000000000100000000000000000000000000000000400000000000000001000000040000000000000000000000000000000100001004000000000400000000000000000004000000000000004000000000001000000000000001000010000000000000000040000000000000000000000000000000100000000000000100000004000000000000000000000000400,
  0x1000000000000001000000000000000000010000000000000000040000000004000000000000004010000100000000000000100000000000000000000000000000000400000000000000001000000040000000000000000000000000000000100001004000000000400000000000000000004000000000000004000000000001000000000000001000010000000000000000040000000000000000000000000000000100000000000000100000004000000000000000000040000400,
  0x1000000000100000000000000000400000000000000000000000040000000000010000100000000000040000001004000000000000000000000000400000000000000000000000000000401000000000100400000000000000000000000000100001000000000000000000000000000400000000000000000000010000000000004000000100000000000040100000000000000000000000010000000400000000040000000000000000000000000010000000000000000000000000,
  0x1000000000100000000000000000400000000000000000000000040000000000010000100000000000040000001004000000000000000000000000400000000000000000000000000000401000000000100400000000000000000000000000100001000000000000000000000000000400000000000000000000010000000000004000000100000000000040100000000000000000000000010000000400000000040000000000000000000000000010000000400000000000000000,
  0x1000000040000000000000040000000000000000000000000000000100000000000000000400004000000000000004000000000001000000000000001000000000000000000010000000001004000040000000000000000000000000000000100000004000000000000000010000000000000000000000000000000040000000000000040000401000000000000001000000000100000000000000000400000000000000000004000000000000000000000000001000010000000000,
  0x1000000040000000000000040000000000000000000000000000000100000000000000000400004000000000000004000000000001000000000000001000000000000000000010000000001004000040000000000000000000000000000000100000004000000000000000010000000000000000000000000000000040000000000000040000401000000000000001000000000100000000000000000400000000000000000004000000000000004000000000001000010000000000,
  0x1000000040000000000000040000000000000000000000000000000100000000000000000400004000000000000004000000000001000000000000001000000000000000000010000000001004000040000000000000000000000000000000100000004000000000000000010000100000000000000000000000000040000000000000040000401000000000000001000000000100000000000000000400000000000000000004000000000000000000000000001000010000000000,
  0x400000000000000000000000000100000000010000000000000000000100400000000040000000000000000000000004000000000000000000000000001000010000000000000000000000000004000000000400004000000000000000000000100000004000040000000000000000000000000000000100000000010000000000000000040000000000000000000000000000000100400000000000000001000010000000001000000000000000000000040000000000000000000000,
  0x400000000000000000000000000100000000010000000000000000000100400000000040000000000000000000000004010000000000000000000000001000010000000000000000000000000004000000000400004000000000000000000000100000004000040000000000000000000000000000000100000000010000000000000000040000000000000000000000000000000100400000000000000001000010000000001000000000000000000000040000000000000000000000,
  0x400000000000000001000000000000000000000000000000004000000000001004000000000000000000000000000004010000000000000000040000000000000000000000000010000000400000000000100000000000000000000000000000100001000000000000000004000000000000000000000000400000010000000001000000000000000000010000000000000000000000000004000040100000000000000100000000000000000000000000000000400000000000000400,
  0x400000000000000001000000000000000000000000000000004000000000001004000000000000000000000000000004010000000000000000040000000000000000000000000010000000400000000000100000000000000000000000000000100001000000000000000004000000000000000000000000400000010000000001000000000000000000010000000000000000000000000004000040100000000000000100000000000000000000000000040000400000000000000400,
  0x400000000000000001000000000000000000000000000000004000000000001004000000000000000000000000000004010000000000000000040000000000000000000000000010000000400000000000100000000000000000000000000000100001000000000100000004000000000000000000000000400000010000000001000000000000000000010000000000000000000000000004000040100000000000000100000000000000000000000000000000400000000000000400,
  0x400000000000000001000000000000000000000000000000004000000000001004000000000000000000000000000004010000000000000000040000000000000000000000000010000000400000000000100000000000000000000000000000100001000000000100000004000000000000000000000000400000010000000001000000000000000000010000000000000000000000000004000040100000000000000100000000000000000000000000040000400000000000000400,
  0x401000000000000000000000000100000000010000000000000000000100400000000040000000000000000000000004000000000000000000000000001000010000000000000000000000000004000000000400004000000000000000000000100000004000040000000000000000000000000000000100000000010000000000000000040000000000000000000000000000000100400000000000000001000010000000001000000000000000000000040000000000000000000000,
  0x100000000000000000000000000040000401000000000000000000000000000000004000000000000000000000000401000000000100000000000000000000000010000000401000000000000000000010000000000004000000000000000000000100000000000000000000000000040000000000010000000000000000000100400000010000000000000000000000001000000000100400000000000000000000000040000000000000000000000000000000100000004000000000000,
  0x100000000000000000000000000040000401000000000000000000000000000000004000000100000000000000000401000000000100000000000000000000000010000000401000000000000000000010000000000004000000000000000000000100000000000000000000000000040000000000010000000000000000000100400000010000000000000000000000001000000000100400000000000000000000000040000000000000000000000000000000100000004000000000000,
  0x100000000000000000000000010000000000000000000000400000000000000001004000000000400000000000000000000010000000000004000000000000000000000000000000010000100000000000040000000000000000000000000000000100400000000040100001000000000000001000000000000000000000000100000000000000000400000000000000400004000000000001000000000000000000000000000400000010000000000000000040000000000000000000000,
  0x100000000000000000000000010000000000000000000000400000000000000001004000000000400000000000000000000010000000000004000000000000000000000000000000010000100000000000040000000000000000000000000000000100400000000040100001000000000000001000000040000000000000000100000000000000000000000000000000400004000000000001000000000000000000000000000401000010000000000000000040000000000000000000000,
  0x100000000000000000000000010000000000000010000000400000000000000001004000000000400000000000000000000010000000000004000000000000000000000000000000010000100000000000040000000000000000000000000000000100400000000040100001000000000000001000000000000000000000000100000000000000000400000000000000400004000000000001000000000000000000000000000400000010000000000000000040000000000000000000000,
  0x100000000000000000000000010000000000000010000000400000000000000001004000000000400000000000000000000010000000000004000000000000000000000000000000010000100000000000040000000000000000000000000000000100400000000040100001000000000000001000000040000000000000000100000000000000000000000000000000400004000000000001000000000000000000000000000401000010000000000000000040000000000000000000000,
  0x100000004000000000000000000000000000000010000100400000000000000001004000000000400000000000000000000010000000000004000000000000000000000000000000010000000000000000040000000000000000000000000000000100400000000040100001000000000000001000000000000000000000000100000000000000000400000000000000400004000000000001000000000000000000000000000400000010000000000000000040000000000000000000000,
  0x100000004000000000000000000000000000000010000100400000000000000001004000000000400000000000000000000010000000000004000000000000000000000000000000010000000000000000040000000000000000000000000000000100400000000040100001000000000000001000000000000000000000000100000000000000000400000000000000400004000000000001000010000000000000000000000000000010000000000000000040000000000000000000000,
  0x100000004000000000000000000000000000000010000100400000000000000001004000000000400000000000000000000010000000000004000000000000000000000000000000010000000000000000040000000000000000000000000000000100400000000040100001000000000000001000000040000000000000000100000000000000000000000000000000400004000000000001000000000000000000000000000401000010000000000000000040000000000000000000000,
  0x100000004000000000000000000000000001000000000100000004000000000000000000000000401000000000000400000010000000000004000000000000000000000100000000000000000000000000040000400000000000000000000000000100400000000040100000000000000000000000000000100000000000000000000000010040000001000000000000400004000000000001000000000000000000000000100000000000000000400000000040000000000000000000000,
  0x100000004000000000000000000040000401000000000000000000000000000000004000000000000000000000000401000000000100000000000000000000000010000000401000000000000000000010000000000004000000000000000000000100000000000000000000000000040000000000010000000000000000000100400000010000000000000000000000001000000000100400000000000000000000000040000000000000000000000000000000100000004000000000000,
  0x100000004000000000000000000040000401000000000000000000000000000000004000000100000000000000000401000000000100000000000000000000000010000000401000000000000000000010000000000004000000000000000000000100000000000000000000000000040000000000010000000000000000000100400000010000000000000000000000001000000000100400000000000000000000000040000000000000000000000000000000100000004000000000000
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def Committed154 (R : Nat → Prop) (m : Nat) : Prop :=
  ∀ t, t < 154 → m.testBit (10*t) = true → R t

set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def Excludes154 (R : Nat → Prop) : Prop :=
  ∀ r ∈ commonCatalog, ¬ Committed154 R r

set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def SharedContains (R : Nat → Prop) : Prop :=
  ∃ r ∈ commonCatalog, Committed154 R r

set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private theorem excludes_of_not_shared {R : Nat → Prop} (no : ¬ SharedContains R) :
    Excludes154 R := fun r hr hc => no ⟨r, hr, hc⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def commonTerminal (m tape : Nat) : Nat :=
  bif commonCatalog.contains (m % (1 <<< 1601)) then tape else 0

set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private theorem commonTerminal_sound {R : Nat → Prop} {m tape : Nat}
    (committed : Committed154 R m) (excludes : Excludes154 R)
    (ok : commonTerminal m tape ≠ 0) : False := by
  simp only [commonTerminal, Bool.cond_eq_ite] at ok
  split at ok
  · rename_i member
    exact (excludes (m % (1 <<< 1601)) (by simpa using member)) (by
      intro t ht hb
      apply committed t ht
      change (m % 2^1601).testBit (10*t) = true at hb
      rw [Nat.testBit_mod_two_pow] at hb
      exact (Bool.and_eq_true_iff.mp hb).2)
  · exact ok rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private theorem pack_committed_bit (s : Marks) {t : Nat} (ht : t < 154) :
    (pack s).testBit (10*t) = s.dbl.testBit (10*t) := by
  simp only [pack, Nat.testBit_or, packed_field_bit, show (1 <<< 1601 : Nat) = 2^1601 by rfl,
    Nat.testBit_mod_two_pow]
  simp [show 10*t < 1601 by omega, show ¬ 2410 ≤ 10*t by omega,
    show ¬ 4400 ≤ 10*t by omega, show ¬ 5600 ≤ 10*t by omega]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private theorem committed154_red {R : Nat → Prop} {m p : Nat}
    (hm : Committed154 R m) (hp : R p) (bound : p ≤ 160) :
    Committed154 R (m ||| basis p) := by
  intro t ht hb
  rw [Nat.testBit_or] at hb
  rcases Bool.or_eq_true_iff.mp hb with old | new
  · exact hm t ht old
  · rw [show basis p = pack (mark p) from packed_rows ⟨p, by omega⟩, pack_committed_bit _ ht] at new
    have eq : 10*p = 10*t := by
      simpa [mark, Nat.shiftLeft_eq, Nat.testBit_two_pow] using new
    exact (show p = t by omega) ▸ hp

set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private theorem commonReverse_hits (R : Nat → Prop) (n q a : Nat) (hn : n ≤ 160)
    (hq : q ≠ 0)
    (valid : ∀ k, q.testBit k = true → ∃ i : Fin 2093, k = 5*i.val+4 ∧
      (masks[4]!).testBit k = true ∧ 12*(i.val/161+1) ≤ i.val%161 ∧ i.val%161 < n)
    (hit : Hits n R) (bound : ∀ p, R p → p ≤ 160)
    (allow : ∀ p, R p → a.testBit (5*p) = true) :
    ∃ p, R p ∧ (reverseRest q a).testBit (5*p) = true := by
  obtain ⟨k, hk, hu⟩ := reverse_low_spec q hq
  obtain ⟨i, hi, mask, hstart, hend⟩ := valid k hk
  have hfull : pattern n i.val = pattern 160 i.val := by
    simp [pattern, hstart, hend, show i.val % 161 < 160 by omega]
  obtain ⟨p, hp, hr⟩ := hit i.val
  have plane := sitePlaneBits ⟨p, Nat.lt_succ_of_le (bound p hr)⟩
  have law := transposeLines i (hi ▸ mask)
  have single : low (2^k) = 2^k := by
    have hlt : 2^k-1 < 2^k := by have := Nat.two_pow_pos k; omega
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases h : j = k
    · subst j
      simp [low]
    · have ne : k ≠ j := Ne.symm h
      simp [low, ne]
  have eq : reverseRest q sitePlane = pattern n i.val := by
    rw [hfull, ← law, ← hi]
    simp only [reverseRest, rawLow, hu, single]
  have hbit : (reverseRest q sitePlane).testBit (5*p) = true := eq ▸ hp
  have plane' : sitePlane.testBit (5*p) = true := plane
  change (sitePlane &&& _).testBit (5*p) = true at hbit
  simp only [Nat.testBit_and, plane', Bool.true_and] at hbit
  refine ⟨p, hr, ?_⟩
  change (a &&& _).testBit (5*p) = true
  simp only [Nat.testBit_and, allow p hr, Bool.true_and, hbit]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def commonStep (next : AdviceWorker) : AdviceWorker :=
  fun z a m tape =>
    let q := primMin z (Nat.sub high (Nat.land (Nat.mul a convolution) fieldMask))
    let rest := reverseRest q a
    bif Nat.beq rest (nat_lit 0) then bif Nat.beq q (nat_lit 0) then commonTerminal m tape else tape else
      let others := Nat.land rest (Nat.sub rest (nat_lit 1))
      bif Nat.beq others (nat_lit 0) then adviceRed next (hotPoint rest) rest z a m tape else
        let tail := Nat.shiftRight tape (nat_lit 1)
        bif Nat.beq (Nat.land tape (nat_lit 1)) (nat_lit 0) then
          adviceFork next rest z a m tail false
        else
          let q2 := Nat.land q (Nat.sub q (nat_lit 1))
          let suffix := Nat.shiftRight tail (nat_lit 1)
          bif Nat.beq (Nat.land tail (nat_lit 1)) (nat_lit 0) then
            bif Nat.beq q2 (nat_lit 0) then adviceFork next rest z a m suffix true else
              let rest2 := reverseRest q2 a
              bif Nat.beq (Nat.land rest2 (Nat.sub rest2 (nat_lit 1))) (nat_lit 0) then (nat_lit 0)
              else adviceFork next rest2 z a m suffix false
          else adviceThird next rest q2 z a m suffix

set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def commonLoop (fuel : Nat) : AdviceWorker :=
  Nat.rec (motive := fun _ => AdviceWorker) (fun _ _ _ _ => 0) (fun _ => commonStep) fuel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private theorem commonStep_zero {next : AdviceWorker} (zero : AdviceZero next) : AdviceZero (commonStep next) := by
  intro z a m
  simp only [commonStep, Bool.cond_eq_ite]
  split
  · split
    · simp only [commonTerminal, Bool.cond_eq_ite]; split <;> rfl
    · rfl
  · split
    · exact adviceRed_zero zero _ _ _ _ _
    · exact adviceFork_zero zero _ _ _ _ _

set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private theorem commonLoop_zero (fuel : Nat) : AdviceZero (commonLoop fuel) := by
  induction fuel with
  | zero => intro z a m; rfl
  | succ fuel ih => exact commonStep_zero ih

set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def CommonSound (next : AdviceWorker) : Prop :=
  ∀ z a m tape, (∀ k, z.testBit k = true → validBit 154 k) → next z a m tape ≠ 0 →
    ∀ R : Nat → Prop, (∀ t, R t → t ≤ 160) → NoTriple R → Hits 154 R →
      PackedGood R m → (∀ t, R t → a.testBit (5*t) = true) →
      Committed154 R m → Excludes154 R → False

set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private theorem commonRed_sound {next : AdviceWorker} (sound : CommonSound next)
    {z a m p tape : Nat} (valid : ∀ k, z.testBit k = true → validBit 154 k)
    (yes : adviceRed next p (1 <<< (5*p)) z a m tape ≠ 0)
    (R : Nat → Prop) (hb : ∀ t, R t → t ≤ 160) (hn : NoTriple R) (hit : Hits 154 R)
    (hm : PackedGood R m) (ha : ∀ t, R t → a.testBit (5*t) = true) (hc : Committed154 R m) (hx : Excludes154 R) (hp : R p) : False := by
  apply sound _ _ _ _ _ yes R hb hn hit (packed_join hm (basis_good hn hp (hb p hp)))
    (packedRed_safe hb hm ha hp) (committed154_red hc hp (hb p hp)) hx
  intro k h
  apply valid k
  change (z ^^^ (z &&& _)).testBit k = true at h
  simp only [Nat.testBit_xor, Nat.testBit_and] at h
  cases hz : z.testBit k <;> simp [hz] at h ⊢

set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private theorem commonFork_sound {next : AdviceWorker} (sound : CommonSound next)
    (zero : AdviceZero next)
    {rest z a m tape : Nat} {flip : Bool}
    (valid : ∀ k, z.testBit k = true → validBit 154 k)
    (othersNZ : rest &&& (rest-1) ≠ 0)
    (R : Nat → Prop) (hb : ∀ t, R t → t ≤ 160) (hn : NoTriple R) (hit : Hits 154 R)
    (hm : PackedGood R m) (ha : ∀ t, R t → a.testBit (5*t) = true)
    (hc : Committed154 R m) (hx : Excludes154 R)
    (t : Nat) (ht : R t) (hbit : rest.testBit (5*t) = true)
    (yes : adviceFork next rest z a m tape flip ≠ 0) : False := by
  let others := rest &&& (rest-1)
  simp only [adviceFork, Bool.cond_eq_ite] at yes
  split at yes
  · rename_i he
    have nz : rest ≠ 0 := by intro hh; simp [hh] at hbit
    obtain ⟨j,k,hj,hk⟩ := binary_parts nz othersNZ (Nat.eq_of_beq_eq_true he)
    let first := if flip then rest ^^^ others else others
    let second := rest ^^^ first
    let mid := adviceRed next (hotPoint first) first z a m tape
    change adviceRed next (hotPoint second) second z (a ^^^ first) m mid ≠ 0 at yes
    have midNZ : mid ≠ 0 := by
      intro h
      rw [h, adviceRed_zero zero] at yes
      exact yes rfl
    have hf : ∃ l, first = 2^l := by
      cases flip
      · exact ⟨j,hj⟩
      · exact ⟨k,hk⟩
    have hs : ∃ l, second = 2^l := by
      cases flip
      · exact ⟨k,hk⟩
      · refine ⟨j,?_⟩
        change rest ^^^ (rest ^^^ others) = 2^j
        rw [← Nat.xor_assoc]
        simpa using hj
    obtain ⟨l,hl⟩ := hf
    by_cases high : ∃ u, R u ∧ l = 5*u
    · obtain ⟨u,hu,lu⟩ := high
      have hb1 : first = 1 <<< (5*u) := by simp [hl, lu, Nat.shiftLeft_eq]
      have hp : hotPoint first = u := hb1 ▸ hotRows ⟨u, Nat.lt_succ_of_le (hb u hu)⟩
      unfold mid at midNZ
      rw [hp,hb1] at midNZ
      exact commonRed_sound sound valid midNZ R hb hn hit hm ha hc hx hu
    · have hnone : ∀ u, R u → first.testBit (5*u) = false := by
        intro u hu
        have hne : l ≠ 5*u := fun h => high ⟨u,hu,h⟩
        simp [hl,hne]
      have hb2 : second.testBit (5*t) = true := by
        change (rest ^^^ first).testBit (5*t) = true
        simp [hbit,hnone t ht]
      obtain ⟨l2,hl2⟩ := hs
      have lt : l2 = 5*t := by simpa [hl2,Nat.testBit_two_pow] using hb2
      have hpow : second = 1 <<< (5*t) := by simp [hl2,lt,Nat.shiftLeft_eq]
      have hp : hotPoint second = t := hpow ▸ hotRows ⟨t,Nat.lt_succ_of_le (hb t ht)⟩
      rw [hp,hpow] at yes
      apply commonRed_sound sound valid yes R hb hn hit hm ?_ hc hx ht
      intro u hu
      simp [ha u hu,hnone u hu]
  · let p := if flip then lookupPoint (skipPoints ((rest%31)/2-1) rest) else lookupMedian rest
    let bit := 1 <<< (5*p)
    let mid := adviceRed next p bit z a m tape
    change next z (a ^^^ bit) m mid ≠ 0 at yes
    by_cases hp : R p
    · have midNZ : mid ≠ 0 := by
        intro h
        rw [h, zero] at yes
        exact yes rfl
      exact commonRed_sound sound valid midNZ R hb hn hit hm ha hc hx hp
    · apply sound _ _ _ _ valid yes R hb hn hit hm ?_ hc hx
      intro u hu
      have hne : 5*p ≠ 5*u := by
        intro hh
        exact hp (show u = p by omega ▸ hu)
      simp [bit, Nat.shiftLeft_eq, hne, ha u hu]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private theorem commonStep_sound 
    (next : AdviceWorker) (sound : CommonSound next) (zero : AdviceZero next) :
    CommonSound (commonStep next) := by
  intro z a m tape valid yes R hb hn hit hm ha hc hx
  let q := primMin z (Nat.sub high (Nat.land (Nat.mul a convolution) fieldMask))
  let rest := reverseRest q a
  let q2 := Nat.land q (Nat.sub q 1)
  let tail := Nat.shiftRight tape 1
  let suffix := Nat.shiftRight tail 1
  have qValid (k : Nat) (h : q.testBit k = true) : validBit 154 k :=
    valid k (primMinSubset _ _ _ h)
  have restHit (h : q ≠ 0) := commonReverse_hits R 154 q a (by decide) h qValid hit hb ha
  have fork (q' tape' : Nat) (h : q' ≠ 0) (qv : ∀ k, q'.testBit k = true → validBit 154 k)
      (ng : reverseRest q' a &&& (reverseRest q' a - 1) ≠ 0) (flip : Bool)
      (ok : adviceFork next (reverseRest q' a) z a m tape' flip ≠ 0) : False := by
    obtain ⟨t, ht, hbit⟩ := commonReverse_hits R 154 q' a (by decide) h qv hit hb ha
    exact commonFork_sound sound zero valid ng R hb hn hit hm ha hc hx t ht hbit ok
  simp only [commonStep, Bool.cond_eq_ite] at yes
  split at yes
  · rename_i h0
    by_cases hq : q = 0
    · change (if Nat.beq q 0 = true then commonTerminal m tape else tape) ≠ 0 at yes
      exact commonTerminal_sound hc hx (by simpa [hq] using yes)
    have nq := hq
    obtain ⟨t, _, hbit⟩ := restHit nq
    change Nat.beq rest 0 = true at h0
    change rest.testBit (5*t) = true at hbit
    simp [Nat.eq_of_beq_eq_true h0] at hbit
  · rename_i h0
    change Nat.beq rest 0 ≠ true at h0
    have nz : rest ≠ 0 := by intro h; exact h0 (by simp [h])
    have nq : q ≠ 0 := by intro h; apply nz; simp [rest,reverseRest,h]
    split at yes
    · rename_i he
      obtain ⟨t, ht, hbit⟩ := restHit nq
      change Nat.beq (rest &&& (rest-1)) 0 = true at he
      obtain ⟨k,hk⟩ := (Nat.and_sub_one_eq_zero_iff_isPowerOfTwo nz).mp (Nat.eq_of_beq_eq_true he)
      have kt : k = 5*t := by simpa [rest,hk,Nat.testBit_two_pow] using hbit
      have rt : rest = 1 <<< (5*t) := by simp [hk,kt,Nat.shiftLeft_eq]
      have er : hotPoint rest = t := rt ▸ hotRows ⟨t,Nat.lt_succ_of_le (hb t ht)⟩
      change adviceRed next (hotPoint rest) rest z a m tape ≠ 0 at yes
      rw [er,rt] at yes
      exact commonRed_sound sound valid yes R hb hn hit hm ha hc hx ht
    · rename_i he
      change Nat.beq (rest &&& (rest-1)) 0 ≠ true at he
      have ng : rest &&& (rest-1) ≠ 0 := by intro h; exact he (by simp [h])
      split at yes
      · exact fork q tail nq qValid ng false yes
      · have q2Valid (k : Nat) (h : q2.testBit k = true) := qValid k (landSubset _ _ _ h)
        split at yes
        · split at yes
          · exact fork q suffix nq qValid ng true yes
          · rename_i h2
            change Nat.beq q2 0 ≠ true at h2
            have nq2 : q2 ≠ 0 := by intro h; exact h2 (by simp [h])
            split at yes
            · exact yes rfl
            · rename_i hrest
              exact fork q2 suffix nq2 q2Valid
                (fun h => hrest (by change Nat.beq (reverseRest q2 a &&& (reverseRest q2 a-1)) 0 = true; simp [h])) false yes
        · let first := adviceSignature rest
          let second := adviceSignature (reverseRest q2 a)
          let q3 := thirdMask a first second 2093 (q2 &&& (q2-1))
          change adviceThird next rest q2 z a m suffix ≠ 0 at yes
          simp only [adviceThird, Bool.cond_eq_ite] at yes
          split at yes
          · exact fork q suffix nq qValid ng true yes
          · rename_i h3
            change Nat.beq q3 0 ≠ true at h3
            have nq3 : q3 ≠ 0 := by intro h; exact h3 (by simp [h])
            have q3Valid (k : Nat) (h : q3.testBit k = true) :=
              q2Valid k (landSubset _ _ _ (thirdMask_subset _ _ _ _ _ _ h))
            split at yes
            · exact yes rfl
            · rename_i hrest
              exact fork q3 suffix nq3 q3Valid
                (fun h => hrest (by change Nat.beq (reverseRest q3 a &&& (reverseRest q3 a-1)) 0 = true; simp [h])) false yes

set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private theorem commonLoop_sound  (fuel : Nat) :
    CommonSound (commonLoop fuel) := by
  induction fuel with
  | zero => intro z a m tape valid yes; exact False.elim (yes rfl)
  | succ fuel ih => exact commonStep_sound _ ih (commonLoop_zero fuel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private theorem commonExclusion (z a m tape : Nat)
    (valid : ∀ k, z.testBit k = true → validBit 154 k)
    (checked : commonLoop 162 z a m tape = 1)
    (R : Nat → Prop) (bound : ∀ t, R t → t ≤ 160)
    (free : NoTriple R) (hit : Hits 154 R)
    (good : PackedGood R m) (allowed : ∀ t, R t → a.testBit (5*t) = true)
    (committed : Committed154 R m) (excludes : Excludes154 R) : False :=
  commonLoop_sound 162 z a m tape valid (by rw [checked]; decide) R bound free hit
    good allowed committed excludes

end

private structure CommonChunkState where
  z : Nat
  a : Nat
  m : Nat

private def commonChunkRed (s : CommonChunkState) (p : Nat) : CommonChunkState :=
  ⟨s.z ^^^ (s.z &&& (convolution <<< (5*p+4))),
   (s.a ^^^ (s.a &&& blocked s.m p)) ||| (1 <<< (5*p)),
   s.m ||| basis p⟩

private def commonChunkBlue (s : CommonChunkState) (p : Nat) : CommonChunkState :=
  ⟨s.z, s.a ^^^ (1 <<< (5*p)), s.m⟩
private def GapClosed (_z a m : Nat) : Prop :=
  ∀ R : Nat → Prop, (∀ t, R t → t ≤ 160) → NoTriple R → Hits 154 R →
    PackedGood R m → (∀ t, R t → a.testBit (5*t) = true) →
    Committed154 R m → Excludes154 R → False

private def CommonChunkProves (s : CommonChunkState) : Prop :=
  (∀ k, s.z.testBit k = true → validBit 154 k) → GapClosed s.z s.a s.m

private theorem commonChunkLeaf (s : CommonChunkState) (tape : Nat)
    (check : commonLoop 162 s.z s.a s.m tape = 1) : CommonChunkProves s := by
  intro valid R bound free hit good allowed hwitness excludes
  exact commonExclusion _ _ _ _ valid check R bound free hit good allowed hwitness excludes

private theorem commonChunkSplit (s : CommonChunkState) (p : Nat)
    (red : CommonChunkProves (commonChunkRed s p))
    (blue : CommonChunkProves (commonChunkBlue s p)) : CommonChunkProves s := by
  intro valid R bound free hit good allowed committed excludes
  by_cases hp : R p
  · have vRed : ∀ k, (commonChunkRed s p).z.testBit k = true → validBit 154 k := by
      intro k h
      apply valid k
      change (s.z ^^^ (s.z &&& _)).testBit k = true at h
      simp only [Nat.testBit_xor, Nat.testBit_and] at h
      cases hz : s.z.testBit k <;> simp [hz] at h ⊢
    exact red vRed R bound free hit (packed_join good (basis_good free hp (bound p hp)))
      (packedRed_safe bound good allowed hp) (committed154_red committed hp (bound p hp)) excludes
  · apply blue valid R bound free hit good _ committed excludes
    intro t ht
    have neq : 5*p ≠ 5*t := by
      intro eq
      have same : t = p := by omega
      exact hp (same ▸ ht)
    simp [commonChunkBlue, Nat.testBit_xor, Nat.shiftLeft_eq, neq, allowed t ht]

private theorem commonChunkRoot (s : CommonChunkState) (mask : Nat)
    (legal : mask = legalWord 154) (subset : s.z &&& mask = s.z)
    (proof : CommonChunkProves s) : GapClosed s.z s.a s.m := by
  apply proof
  intro k h
  rw [← subset, Nat.testBit_and, Bool.and_eq_true] at h
  exact legalFold _ _ _ (legal ▸ h.2)

private def commonGap154Mask : Nat := 0x1084210842108000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000842108421084210842108421084000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000421084210842108421084210842108421084210842000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000210842108421084210842108421084210842108421084210842108421000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000108421084210842108421084210842108421084210842108421084210842108421084210800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000084210842108421084210842108421084210842108421084210842108421084210842108421084210842108400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000042108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842100000000000000000000000000000000000000000000000000000000000000000000000000000000000010842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421080000000000000000000000000000000000000000000000000000000000000000000008421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210840000000000000000000000000000000000000000000000000000004210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108420000000000000000000000000000000000000002108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210000000000000000

set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private theorem commonGap154Legal : commonGap154Mask = legalWord 154 := by decide +kernel

private def commonGap9_s1 : CommonChunkState :=
  commonChunkRed (commonChunkRed ⟨commonGap154Mask, 0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421080000000000421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421, 0⟩ 74) 83
private def commonGap9_z : Nat := commonGap9_s1.z
private def commonGap9_a : Nat := commonGap9_s1.a
private def commonGap9_m : Nat := commonGap9_s1.m

private def commonGap10_s1 : CommonChunkState :=
  commonChunkRed (commonChunkRed ⟨commonGap154Mask, 0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108421000000000000421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421, 0⟩ 74) 84
private def commonGap10_z : Nat := commonGap10_s1.z
private def commonGap10_a : Nat := commonGap10_s1.a
private def commonGap10_m : Nat := commonGap10_s1.m

private def commonGap11_s1 : CommonChunkState :=
  commonChunkRed (commonChunkRed ⟨commonGap154Mask, 0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108420000000000000421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421, 0⟩ 74) 85
private def commonGap11_z : Nat := commonGap11_s1.z
private def commonGap11_a : Nat := commonGap11_s1.a
private def commonGap11_m : Nat := commonGap11_s1.m

private def commonGap12_s1 : CommonChunkState :=
  commonChunkRed (commonChunkRed ⟨commonGap154Mask, 0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108400000000000000421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421, 0⟩ 74) 86
private def commonGap12_z : Nat := commonGap12_s1.z
private def commonGap12_a : Nat := commonGap12_s1.a
private def commonGap12_m : Nat := commonGap12_s1.m

private def commonGap13_s1 : CommonChunkState :=
  commonChunkRed (commonChunkRed ⟨commonGap154Mask, 0x210842108421084210842108421084210842108421084210842108421084210842108421084210842108000000000000000421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421, 0⟩ 74) 87
private def commonGap13_z : Nat := commonGap13_s1.z
private def commonGap13_a : Nat := commonGap13_s1.a
private def commonGap13_m : Nat := commonGap13_s1.m

section

set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def cg9b4 : CommonChunkProves (commonChunkRed (commonChunkRed commonGap9_s1 67) 94) :=
  (commonChunkLeaf _ 0x8654615ed996fe0447d5746b030ea83ff1e8fcf1acac32cd92f49f06bd2c13832100d72b5b0d130f98799c4881d411fd8208c0a604fccfe19560de244e724007d6607e248301ec70f30105d9a56cb30b2098196b049e04c224fc8a5b132ce7e05dd0577ada06c040002b128007169e79ea02c1306321182e60d9085018a3181b67ea03b24607647addc9c67a703b97 (by decide +kernel))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def cg9b10 : CommonChunkProves (commonChunkRed (commonChunkBlue (commonChunkRed commonGap9_s1 67) 94) 90) :=
  (commonChunkSplit _ 88
    (commonChunkLeaf _ 0x7d68f040c4ec410e022425e0d2dd5f65a0866070d6e4583225c49dcd92611971629e1878a09b35a34583d099634dac7540e95b052fce2425c1 (by decide +kernel))
    (commonChunkLeaf _ 0x136c3045c06600da415193b1301488910301c5b63f473ce829c2b18d2219b72fdb56ab47977fb97021ac132cd96601a15e510a3a547c5542c485209f27e8803280cd9b6f16f53fcc30756c56bbe74f3ac2d180f780605fceaae25240e55f9a0f97684715638ae1287e84f45618dfa0f0e3eb0081b7cf31e56c4b4433bb2962b301bcf04c602a79ca60381b07191b700c26030d0fa90b8c8611b15c9e06100063d5 (by decide +kernel))
  )

set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def cg9b22 : CommonChunkProves (commonChunkRed (commonChunkBlue (commonChunkBlue (commonChunkRed commonGap9_s1 67) 94) 90) 96) :=
  (commonChunkSplit _ 45
    (commonChunkLeaf _ 0x1d5c0a32279ec38dbc1247176a29c66f6d86c0c87a83c941a3373d358caec11045c91963eb111227de5950793b88138de7f02143cf6bc1a9ffc9063ba00178e4c002c578c9861ac1285ef81605891f698f4afe031c2916f6983248281e18402a69b155cb2d0f3d88610dcf283d3785435c0dcda1121ce (by decide +kernel))
    (commonChunkSplit _ 40
      (commonChunkLeaf _ 0x26740dced97b18c8621c01f5108a813e881f9520da7b07dff0181cb044aa45b9a80ce16580b80c9548d2382280682a55100941a74cf198c1e528acecf7606a799c1403cea94dbe0021927e71495 (by decide +kernel))
      (commonChunkSplit _ 50
        (commonChunkLeaf _ 0x3b87631f983096f2ca4c70117942623c39ad8cd556136b02780b92c08f741b6dd2f80bab90708a850cec88dcc064f0637518063b9b1757310444bd13bda36be19ff401b1d770bf3ca97100169e01b7 (by decide +kernel))
        (commonChunkLeaf _ 0x8f3660dabd6cc0870c158266acf81d30f22d565546986008802f0c216a23804029852a839e043778651bf2dad74d6d47c19331894f3db683657ee508613415047e0031d86ac04d9625809a818619ae6d713b350639439fe24322c30c7fa838607831feb034c26baabc80e747e7b1 (by decide +kernel))
      )
    )
  )

set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def cg9b23 : CommonChunkProves (commonChunkBlue (commonChunkBlue (commonChunkBlue (commonChunkRed commonGap9_s1 67) 94) 90) 96) :=
  (commonChunkSplit _ 88
    (commonChunkLeaf _ 0xb37864cced00990b61e1280fd1c54143079ebecf11aca407c050632424f432f0432351231804804330d6cdc919d9b21caa8c6bee8346db15a05aef8a03c0f100328bd060840a11b8401015d482842dc299c8a261fcc48c921912fe9c913c3605aa146b0e0af560eb8933060826f0801719b3e3f (by decide +kernel))
    (commonChunkSplit _ 98
      (commonChunkLeaf _ 0xebd942a54d8c2f0097e0150c20072b8a28a299e8639b806a2504de31a660d4c6e9f06069ac9040ccc595b8cb2022009cb81f2815e7a1fc9004c90008143c301e44763839b80cccd9408100b0f5e8477 (by decide +kernel))
      (commonChunkSplit _ 86
        (commonChunkLeaf _ 0x9370881bf1ca78a0011b3b823241f4bd7631eb0e4b18001ead089cd3376eb2418396ceb3d3105206587f9008d8b6a5000bef200b3c60583c0dd9eb6d1418076e8e960d3a2800 (by decide +kernel))
        (commonChunkSplit _ 100
          (commonChunkLeaf _ 0x21200de104e633948ead643d0c622a2e20d34930ffe9fe4775684b522013fec009ec06f1938f8550734b15dc6ffd1816bae896281f415587e1901d29d18c8bb8d29358837eac7522fd26e92daf6aad941cd56180b10534aa63c291811eb0d9790795410a4429cacae94a98607e6042566f261e022615f3fd03a0825a0958502544640546fda86b5586904e431ad5e8c0749353680481b32b540536721e0045e6f80b0061201c2e2422b045005fca7003a789c (by decide +kernel))
          (commonChunkLeaf _ 0x507c0bbdc96b09f0c30f863f22f125e4af2ae4e04511d254701c5ca9c00e266b441d9c100d6012d7b553951aeda8997052c226419dafe0a80acf75b7e4dccb97c380d47 (by decide +kernel))
        )
      )
    )
  )

set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def cg9b6 : CommonChunkProves (commonChunkRed (commonChunkBlue commonGap9_s1 67) 63) :=
  (commonChunkSplit _ 61
    (commonChunkSplit _ 42
      (commonChunkLeaf _ 0x1c34f7edfc6fb740833229c73d7e802651869b003007b87b3824000ff3197160297879d8ea6f983ddc81d3918e48587e64f36c0838a1080f5e40dbcd2a22b30a78d357300ae4b2801cb874118d010247478cf67dd13143301de46acfceca22b4161 (by decide +kernel))
      (commonChunkSplit _ 47
        (commonChunkLeaf _ 0x1c764cc0cb02f07a82e02ccc619e5e782bcbe0017c0006462227bdb69f37b51b0c8d500c04c6dcc6036941da533f119b5e78f15348418d4d9d2dd02bc4043421632d48ac3938da9180256cad598842eab6b324460c6735705080d8401ab10e8beee3a92fc1800000a6e (by decide +kernel))
        (commonChunkLeaf _ 0x9fbc07313e9c25a47bf78fc11819cfa0a1d12c4d8850db0c00db88c8974cb6b20a1ef421a61da5ad4bf6b0135c4ecdd91935302cc4531a195b409ab8fea00e60028985cf08c8b1e862d1369bfba033d73888570f302ad2d8f2b30cdb00be014c7ac6b3e034d8f346c01958500ecb7323676a23aa0e63c33f0486a29cc6f28d5 (by decide +kernel))
      )
    )
    (commonChunkSplit _ 58
      (commonChunkLeaf _ 0x1f152b1684f345203a3060dc76d038008d8ca790ac99d8680040a2c001870a73a2160ebd2ef3df3035d0b1f98dd5cf6012c9686262235304b1995e6d9b20908b2002591407d80654f86fde21527145a8d1f6ac29fbd3061a604e311bf71c3dd88427800058a68000f3af59f5b0ab8232fbb817306db7a34b7d86ce1b4300a6158fdb003333bc1b40343d058f2518c2cce440fd07e (by decide +kernel))
      (commonChunkSplit _ 64
        (commonChunkLeaf _ 0x4cfdef318308cb0728efcb23359f83c1c2a2a92023dc1139c48a1662c348103001cca93552f4028c10b78cf0ff10a193c9e0fb7c205fd968765deddd48618c3aa102060bc459f91ac90c225adc1714a84ce6c0687e10e01b (by decide +kernel))
        (commonChunkLeaf _ 0x10320b0c02032bc7e92ecfb3620684ec15405a1780b7705f81edd03722014585680133f7e724c264096492b50782a98f46d83245a6b12cd5a2f5c029e21bc6463c0e5af3d239481b4313eb390b84f516faa1fcf4531540c4cf871ba23333084394a7c9f37c0822045326765c8443752919650c2796d802b03693cc99a0672fafc0aa333ae0fc01fe041a578df580840d50b240f830780dd (by decide +kernel))
      )
    )
  )

set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def cg9b14 : CommonChunkProves (commonChunkRed (commonChunkBlue (commonChunkBlue commonGap9_s1 67) 63) 69) :=
  (commonChunkSplit _ 58
    (commonChunkLeaf _ 0x4a9a1006c346c1960230469cf5980f808ee5ae246901344b34bb1205012206651b42d27806f02f9dd23832f20e01989761619d3d953ebd71270f323e6391065e52295a059b4255498034ed9e63b454f4854f492cd3494fc9e7890c2b8376b05008f547fa0e20618654fa8bc5a7e767d5b2e35a82161064183e6688bcaaae02b3811413e670bec7998400a5 (by decide +kernel))
    (commonChunkSplit _ 61
      (commonChunkSplit _ 52
        (commonChunkLeaf _ 0x4d844a580b30a3486af5980594558624192701861b4a2814c095920bb0f0905c5f199105321a11a5c6153caafee0667717608308243b5 (by decide +kernel))
        (commonChunkSplit _ 47
          (commonChunkLeaf _ 0x2fdb1c2d4388220473c00023430ab388358ced114f0609eac4bdc84bc1a20351107aa92d28f1653fca852cc4e214d62625e6265bfd2f71071c8116e9676424529052fd1e2ac111297444821d1346b86505ab45e18904dbe00cb47f9c8c00abcd25dd50a43a3b9fe6d (by decide +kernel))
          (commonChunkLeaf _ 0x93a10602840cff4853695b688c0c0c056c1264048344ef340095b4ff60a5403623c52d88e11c0e4011b1b1e7800f3af3ac18821004b6e344a06277288084a02ac3371cec0434fc0fdb4694678e4a0298a3100d854a034183fdc196e6860604 (by decide +kernel))
        )
      )
      (commonChunkSplit _ 52
        (commonChunkLeaf _ 0x17852c17c57d49d4c527a8e402a209d48891e00f1fd8408ed1db03e31345edfd80032bf54fbd95731e6a1eb8409f451288ce047de04f100ccbf2040e2d25821834cfb60352931262042f1bc4b0a81fe885c5a09d324b8b04d4e85d1d0e00a9fa8e8685dfc6021879db68b6a87d234b0244cbf4a048004b5c3241ccd0c437da7808818c0a9a62ce6ebd143a858d20f004602c841a3c10 (by decide +kernel))
        (commonChunkSplit _ 70
          (commonChunkLeaf _ 0x20830405500263fc2d3ec3e9400d808847ffe3fc91473f23b233cc45971cac00a7e7dead43c4dc9299d2f94042c0f91b00e6c4cf81cd6 (by decide +kernel))
          (commonChunkLeaf _ 0x43066c82c498c90787a6a8a0e992e0e4d1aa6179191d2916138ac864e26607e539830765a8d81a92d45d6f164f8f894cb087923ca62d060824312bf94df8a870a246052018f92c03c406304065c0066b2629d076cf16204503e82d68af295b01853084475483fa06ccf350c20446033137f106248dd1c31d75d7bc0161935a821809c0321372d1a30a4929bb7202c4cc5640e004e74c013804da19a6ccd8c3041218a310663bce192009259 (by decide +kernel))
        )
      )
    )
  )

set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def cg9b60 : CommonChunkProves (commonChunkRed (commonChunkRed (commonChunkBlue (commonChunkBlue (commonChunkBlue commonGap9_s1 67) 63) 69) 61) 57) :=
  (commonChunkSplit _ 90
    (commonChunkLeaf _ 0x77c67151c0077e3cd0205adf82ea72d7e19cc07efa0c81d8090403683ec5f8e830d712031998640043ab588ff2d9adfa70c999a661e3184ff45844ce16dc0dd0afcf872841c28394ba1f3b7649b82420835d77032d7b80fcea187db405cdf88465ecff186dd44b7375c0903f9584f652b9f206c182819b9df062931 (by decide +kernel))
    (commonChunkSplit _ 84
      (commonChunkLeaf _ 0x39ebf11606c3672acc5e2026418cc400437e4140f029734261848463151b08c0008cde63c87db4252618f8e73c08f0e0656c1c1432 (by decide +kernel))
      (commonChunkSplit _ 93
        (commonChunkLeaf _ 0x71450e0e200ab24af9d90cfa41bb63d58b4ec3a2320d08d8c8e1052f02d8b17dd6655165d57825ae8ab0e6f34 (by decide +kernel))
        (commonChunkLeaf _ 0x2f4a68c87ab35e01c98728342607e80ccd6692051b683d3227a3676913abe4b1c33a72653ffd5e1b20fc614f6c53a42184906286689a0e87221d0abef46c01ad949ebd9b3e61e998110a3416b63de46f94aedf71457f2f2c1a7625e005d92c00ffa18aeeca15fa53bf60fd6cd3c384412c3870b4a981c8f003d6e4e75f6e40729e0b486f98db263d2ee3f41aca81d00091e9a8c9ccc1 (by decide +kernel))
      )
    )
  )

set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def cg9b61 : CommonChunkProves (commonChunkBlue (commonChunkRed (commonChunkBlue (commonChunkBlue (commonChunkBlue commonGap9_s1 67) 63) 69) 61) 57) :=
  (commonChunkSplit _ 54
    (commonChunkLeaf _ 0x121b3ea00b4f7127b95a3960c074cda6285021a8108d9d0625012ca19a8890635e7afc12e0052fde87584d625c090d13620e2520da226552a706cfd4bfb95b857dee6bee263ee3dde04f509b80d233c1a95041274927e40e7b15f7205c090b0d4da80446ab98180b800e3e2db0d0b (by decide +kernel))
    (commonChunkSplit _ 60
      (commonChunkSplit _ 47
        (commonChunkLeaf _ 0x868e581e797df823ef0fa2071424562c074036191dd89bb67ab198160169a6d80261f89b81b4f03c210392080b0b4dc4587b2e2810790d4a6406f3b1802cf76f4251025293e894c03021690e42e45e7490017d5c1925e304ef0f2 (by decide +kernel))
        (commonChunkLeaf _ 0x21809508d236b24d13c48209b69c679f01948318bf9308599783ac0a2350ff207de97e78f18b09c59fc7a80369db64cdbc11866db059756013141e00f244108bd49c0c82c7b30e7c57a60b8568e746a54f5d68b5f541e431f49caaed00a7f395d1baaa51241cb9a58f5d1209 (by decide +kernel))
      )
      (commonChunkSplit _ 51
        (commonChunkLeaf _ 0x59ad91c232c24ea7fb130a752dad32518940bf1b26dd221b7cd70ca7bc560287d21811a6e6d9311344f2350ba19285bc0635833667cd5dae1003761c981ba0e1f80244a85c3a22660e62742c083d20001304a45b0f828409664a8ba8610160303cf62a80a01b1697cd1b80c8f131c43901798103a48074240 (by decide +kernel))
        (commonChunkLeaf _ 0x1ce0b4bd20c530a005f21402c950842fd9d261b41f1f62b1da066c4301c9206070b5423483ca13f19022620a68c91822f816ec15789344919b213f0ca6e0027f32e68303098166fb5153c683cb95030937019805ae (by decide +kernel))
      )
    )
  )

set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def cg9b62 : CommonChunkProves (commonChunkRed (commonChunkBlue (commonChunkBlue (commonChunkBlue (commonChunkBlue commonGap9_s1 67) 63) 69) 61) 71) :=
  (commonChunkSplit _ 62
    (commonChunkSplit _ 23
      (commonChunkLeaf _ 0x2c87f3065360c1bd50de2f5100cfc8bbe5b6d8f30f4f1d5423f84c0a9c7408a0e058a (by decide +kernel))
      (commonChunkSplit _ 32
        (commonChunkLeaf _ 0x22ef6103bc5c13c4ae0c31f16e7b4d5f80500940033f1b1b04147b38b72854f4000f97ab2a3e3d83057f9a3374 (by decide +kernel))
        (commonChunkSplit _ 14
          (commonChunkLeaf _ 0x101804512711d04b029091f49912cb418108a406a96e5b3cf2cb446540e1410af51d8e0589420a5c66a8015510aa6da02c6225268e716fce528dda00a0868a264540d22b2aa2e7041414e60006abf40697c6821028100514c42444d8294440109031f9edb3c146ccdcf01d8c3188081d894480fd415e7e73ec9676aaf11bceced22b025407db52210a50143ada7963a0a0121bc5b3670319e82f9652a0b013e56b3bc0b9ddd4 (by decide +kernel))
          (commonChunkSplit _ 113
            (commonChunkSplit _ 44
              (commonChunkLeaf _ 0x534085abe224821e44018c054fe4134bbb032cc408eb3c1805ee257087931bc01a8ba8000d4d0a7d35ac3c0040947dd0c0a608411b6a6f8fd3a56881e38ccde9affc4bafe1abc0c7ca1bfd618675855ffcc4a (by decide +kernel))
              (commonChunkLeaf _ 0x484d483747b06844c0e0d356a35360e185a13cdb80f61e196807d03fca03f022ab61b907030db64b1c5010b6a96b8a7621c6402a2711f2804a89da443a2bd518a155558a9f9aa31144a484b062510208b1364ac37c8d2c5a58c935559031c0987e4982500049e3c107163387884e869ad43004f853c011d5103b81b4328198ea4912200e740d0253a7a0d68812a0df8d34407280bc967848333137349a1 (by decide +kernel))
            )
            (commonChunkLeaf _ 0x40010028071f9ab78b4df8ef00206a00c44196f63030b03a4b5031c5d8dbc (by decide +kernel))
          )
        )
      )
    )
    (commonChunkSplit _ 60
      (commonChunkLeaf _ 0x277582b600f5e815f0681a74da334206c4f82e9b41754608f8c3327eb0c49abc55680a83028a0df56e4d4f640b00474e3aa00018182533f691c050d5148c920482b81f0b4016183effb4bd6e4c89806962dfa0ce938628a3b0185028a36a844c606e4741995154a5d477e980ac8a107e150084a80a324bfc45cab (by decide +kernel))
      (commonChunkLeaf _ 0x7c0333133ac5ded6f29e798f6b79302f6c1a07906461e89a05d9ec137a63188747c0dfe786c6599b6143fed26ff29b094d63ff115ee64210fb41a72e804ea28a75402003c087030566748b0d129042dac81055a008981ee91a4c09fa606626fe63382011f1a216c87006 (by decide +kernel))
    )
  )

set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def cg9b126 : CommonChunkProves (commonChunkRed (commonChunkBlue (commonChunkBlue (commonChunkBlue (commonChunkBlue (commonChunkBlue commonGap9_s1 67) 63) 69) 61) 71) 59) :=
  (commonChunkSplit _ 66
    (commonChunkLeaf _ 0x3abd76c69293fc8781a690a201578a86c482ad5812ee1c7968 (by decide +kernel))
    (commonChunkSplit _ 68
      (commonChunkSplit _ 26
        (commonChunkLeaf _ 0x5800c7e3e807a9f5f12080064d0965e8465f46ccbeab9ee5099c933394a82ad68c98faea851d3ea25c12c10ba46a8220c2d411908e69978aab6f2602418f090f92720535e6268003abc533ef16de (by decide +kernel))
        (commonChunkSplit _ 17
          (commonChunkLeaf _ 0x2f3c3e0470af065d24d540d185c21b5a6ba08f009ce4c104021dbb32a (by decide +kernel))
          (commonChunkLeaf _ 0x299b030102e60036481c9490a4919166d9805b98b1bc41a881c8a91822c48369b1b6010749176fc94ffae07bb520cdf2cd8bfb4e6440742e208a1c00c18a1a00ca60890a1906000106867150e670a35350933695640fb83a00028aa8c4660210cf34f90a1990bf00116651171aa0e220e19a54cbc00 (by decide +kernel))
        )
      )
      (commonChunkLeaf _ 0xff9c80f3f2b7f99ad131ba1f550001a7c4600b09fceb6d45346401d16aa3db06cbd8164ea8c362d73cd421a52382a9e615db650bb42404010c55e551326370ef8268710c9877e11ebd04101ae663c6049b0a16f0d87caae579301d8557e3b41bc9c02524d58170cd0420aa3260348f621e2331a8068f86eaf8189e9f37782615d142860743980000310201f4ee60483aec077d7e9923f75004960345ecb365e52a00279c310084 (by decide +kernel))
    )
  )

set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def cg9b127 : CommonChunkProves (commonChunkBlue (commonChunkBlue (commonChunkBlue (commonChunkBlue (commonChunkBlue (commonChunkBlue commonGap9_s1 67) 63) 69) 61) 71) 59) :=
  (commonChunkSplit _ 73
    (commonChunkSplit _ 66
      (commonChunkLeaf _ 0xa482aa77ec4c208b84175b0b00b0dc69f3faf7fdf1db6dfe0a3d940400416004429eaf60d0471380812a4ed4213d9114084e04183f3331fdcc08ed98a1e8b0b58001c89b2e04304020c9f0bb430ea6a0946a7bc708a034a80daa1f18d3ae8619450443e4f25b383ea5b66e17b1053581d047f6398aa870151e0f662c7a8ce4f498275610aeaa184c188886019c784336705c990b7046145081853e8ec0e95e3254f0ddf349 (by decide +kernel))
      (commonChunkSplit _ 64
        (commonChunkLeaf _ 0x118282699e069b514de175a0f357592610caaad68c811a51939887f2f005ac480269902251e902862b80bfc43b470085620b80e50718d0ac6c2ae894f93fe032a (by decide +kernel))
        (commonChunkSplit _ 68
          (commonChunkLeaf _ 0x1c961bc884739e5e145b093ec23515f567d2814aa20a48e50260fef0ebb124508fe910aab9583182b541878eb985f5d022aa888fb7fba6cb84394d068730150019a990ab (by decide +kernel))
          (commonChunkLeaf _ 0x20c238476cc91e7a2f6ae09495e91b6cf1cbc06801edcb9a2cd609d83c84dd5a689c0f2a26430d12293c63509112eab564c06231d27901a74e468c349ed1ce4ec2804b4e674a029fc361f47e73a4d948c3301fd400048e813062e12323b177ed5e1ec144e1107afb59b52a19502557 (by decide +kernel))
        )
      )
    )
    (commonChunkSplit _ 57
      (commonChunkSplit _ 64
        (commonChunkSplit _ 97
          (commonChunkLeaf _ 0x38a35d3bd5b408b790d48ee08376800d0b0afe0c2032df91e1500390d7e032e7857a7 (by decide +kernel))
          (commonChunkLeaf _ 0x17e06ff7fd135703e1321afc09631318d840c3a53f1ae0534ba3eac630612a4547b2643f3b829062692ca1821ae61fb7418068b60196200086861e508018277ac05da85c4fa867dbcab2678005367f22b679b6a2f51f7e3f87b325b8aa764e9d6c18f8c0456099c5d9920006a6c1d6b193f10700f9993c27c2218b743cfc1eac34ad26bb5fa8006c716dd6d902400c1b6a19e135b4cfc795 (by decide +kernel))
        )
        (commonChunkLeaf _ 0x17bea2e1e00d15d2550da9585ebd1699f3d299057406b49662538d3c358a4d9398ae2051ee9cf4519976201cc512860c2418ee2916615830c77331874036209618566a3d224f5dd82042b9033f78036f0e21994bdf9c227cd61847e64bef5b06aa3a76163f00cae0179d0383db9ad4204e1b1cb10041b6e92045d5e65c8580fd848bc04b1680656b3c100f173d488018995b51e10 (by decide +kernel))
      )
      (commonChunkLeaf _ 0x1 (by decide +kernel))
    )
  )

set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def cg9b1 : CommonChunkProves commonGap9_s1 :=
  (commonChunkSplit _ 67
    (commonChunkSplit _ 94
      cg9b4
      (commonChunkSplit _ 90
        cg9b10
        (commonChunkSplit _ 96
          cg9b22
          cg9b23
        )
      )
    )
    (commonChunkSplit _ 63
      cg9b6
      (commonChunkSplit _ 69
        cg9b14
        (commonChunkSplit _ 61
          (commonChunkSplit _ 57
            cg9b60
            cg9b61
          )
          (commonChunkSplit _ 71
            cg9b62
            (commonChunkSplit _ 59
              cg9b126
              cg9b127
            )
          )
        )
      )
    )
  )

set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def commonGap9_closed : GapClosed commonGap9_z commonGap9_a commonGap9_m :=
  commonChunkRoot commonGap9_s1 commonGap154Mask commonGap154Legal (by decide +kernel) cg9b1
end

section

set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def cg10b4 : CommonChunkProves (commonChunkRed (commonChunkRed commonGap10_s1 67) 87) :=
  (commonChunkSplit _ 65
    (commonChunkLeaf _ 0x20670266460d84074054e347051c32f20c5fc85ab093c856dc7b27bc005405af890c0311680d924ff6cd41c7ea7b6da81b9a6e862cc5644108c6d3488fe4b1d951efc7e17c2017df79d879b4a153469d18d99d15 (by decide +kernel))
    (commonChunkLeaf _ 0x4cc0180614a20bfea39e255810f553d2dc39d33707866902a8a0a18d5047fa6aa1644131a1e0fa19a9e6012713be4734b009d3f0c03eab28647a06eeecb89bf9f64d2ec00f0144afa9009bf30005721186d8c6141a29b48010f758022e6802dd6833a22553b018e461115a4ca8ad81fab4626006b0841793343151a08fe1280690638884d940f484c547c022614b0993bf0affc5c957263448004a902c72850047141e59de113080f89e34f2f (by decide +kernel))
  )

set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def cg10b10 : CommonChunkProves (commonChunkRed (commonChunkBlue (commonChunkRed commonGap10_s1 67) 87) 85) :=
  (commonChunkSplit _ 57
    (commonChunkLeaf _ 0x4157b8e7b1d1bd59a741bb98623c49f01092978bc4e482a95cb19830040000dc444441036d56d65e819597ecd1a1ffe0a0030603e502bd1ba523d0478a013 (by decide +kernel))
    (commonChunkSplit _ 54
      (commonChunkSplit _ 42
        (commonChunkLeaf _ 0x10f58ed2bb032c1e492c84174d99137f922c390c006adeb1940c9 (by decide +kernel))
        (commonChunkSplit _ 33
          (commonChunkLeaf _ 0x1d87f718e80f8f8dd1e9933027357578080860533102186b6067bea760cab65f3ce86a4aacaf86b0360c39320acf18bc580d8198c475960c9586047ebe86a1890059c1c01b3aeb9b966371e9f0a144c64a315321d1566b92305241d5341e1d8ef2eff0d8056c32f3251260d6a5c48d0c3cd (by decide +kernel))
          (commonChunkLeaf _ 0xfa9e0c01dd6244dc020c607c184c45aae260257eea3a75a10d05948ab4a6358600ff3c0981a267ac3c2dfe734f98c38598435c58408db4f4a81b9eee78db16e480d7ab5d384 (by decide +kernel))
        )
      )
      (commonChunkSplit _ 66
        (commonChunkLeaf _ 0x1dcfe3980d6b1833071a7ff8041856fbcafa406523c20f54c78de8f5168710a880159614193382fe6beaf (by decide +kernel))
        (commonChunkSplit _ 51
          (commonChunkLeaf _ 0x51d9900685a2967110f8662a303238d4514c0c62930e449332e0206da6c2f0183b13b2360c276dc6403c4419907d8401106f2641001d9a08d62ff5b9a208618602a33ed46635 (by decide +kernel))
          (commonChunkLeaf _ 0x4d001c02aa4d9e778140b814a36f08e76212cd05a63e0136c57940f0a51d37a65ac943c19f428b5fede3f0333104b233465e87582e5ffa69ec0dc1a1fd9a7938604536041fc99b64304c63ce0635a1161007440c76003c33cd5e204d27828a056ec1cd07dbc6b00337be4e00e4581fd0c06abcb20c364176a3950dd1c159a3111917225315f68110366738050c79 (by decide +kernel))
        )
      )
    )
  )

set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def cg10b22 : CommonChunkProves (commonChunkRed (commonChunkBlue (commonChunkBlue (commonChunkRed commonGap10_s1 67) 87) 85) 89) :=
  (commonChunkSplit _ 40
    (commonChunkLeaf _ 0x17007fb31ec348c016b038e9417c8a11e029152804824cb810a0f34880db8124c195a6b5181cc252fd169a92e257a505432d9ebbfe02050c4f40602014c2b93150793a42a9788521cc85b (by decide +kernel))
    (commonChunkLeaf _ 0x28387804643201f85891c32bb38198568659e21955b1dc48bc076608aeef395b2a228b02e7ff24202cd819cc004018086450dd3e0f55f43698b82180b60400011e496406d402cfc8a223c0cc58624e449ff156a13107530038f12056e3e4ac39538dc015a8296602254001bc1f85420a824032b2cda410dacbb9afd30f00bc018a09053c510046bede09c38d24dc012e642098a0101847bf716d619ec04e0a8a3f6ff7d12c4799449b4 (by decide +kernel))
  )

set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def cg10b23 : CommonChunkProves (commonChunkBlue (commonChunkBlue (commonChunkBlue (commonChunkRed commonGap10_s1 67) 87) 85) 89) :=
  (commonChunkSplit _ 73
    (commonChunkLeaf _ 0xe6451d800526bcb78c818e20108309b0d18a136a1ab865b8c0ab0255b0f41708500a41c086fd8671bb88cf173003dc2464d2be4094c1c941851e8874c7024069ff63aaa1d7bbc1cced2840f36105095cd89064d3e89e6c20503728030c69d4f22360a019d70181fb8780d8000c6d6cbc598111e3c05ec6362201a51801460e83c030439fde784d93d04004f0553 (by decide +kernel))
    (commonChunkSplit _ 91
      (commonChunkSplit _ 69
        (commonChunkLeaf _ 0x4a4bb901830811629cb007680c41459e22ecdf4a311c04d4dce0b249f859583aa0f76 (by decide +kernel))
        (commonChunkSplit _ 65
          (commonChunkLeaf _ 0x810bf1b457f15e31114084021444266b227ace2f5181b481995a049e783a8c3e349a2b11990a0218d2ae4fc32e4d0ffecc102d9eb00c790ce03c11a81b3e0200036081ccc12cf182f1a840a7974e4c7970086f7cdb757 (by decide +kernel))
          (commonChunkLeaf _ 0x4559800552a019a3c8db304f12134d94a46df70cc3401a07040860a16cb3caf9d3075fad2cadeb4870533fc2bb666cc618e39444254f00666def46690acf2ca146fd4e607cd71624015e97ea0be14501f2ad5410117ce330e083a33312fea5198f4cde19c52281db0d4cfc748635c880ef7 (by decide +kernel))
        )
      )
      (commonChunkSplit _ 71
        (commonChunkLeaf _ 0x442894cb3a801353843427eac54b0d86c7344b4cbb0476338e27575787143c5071f6c3c060135121900fafc64c04f49b588268000490b4e0431ec3054876d8c201dce0b095d1063cb5f83f0f9024a9678bc3d (by decide +kernel))
        (commonChunkSplit _ 93
          (commonChunkSplit _ 100
            (commonChunkLeaf _ 0x262978ca556453b10454154036558318091bb0f9c8fb9690f2a6c4fde156f83e6d0a899d805e818e323110d8400c85e9b07372468a943aa80cc8e784241e6883a7e0a924dac (by decide +kernel))
            (commonChunkLeaf _ 0xe1ac300a11e01310711e48fdd84e18601801a00c6167b003f0bd0a4754e3702dfc9d197b8a18341403538dd010857b29398c93940d646c330f3aa626dcc99e50fe36f18c317deda2a35caa845d484f6a1ab801541240452abf48d38280440e9efe67870febc0e63f8531c70a01829c720b8ca601ebb6a0010b0c9 (by decide +kernel))
          )
          (commonChunkLeaf _ 0x802491182cc2901bb828afe4034310640a06003fc6c62059e7ae9cc79ef58b641 (by decide +kernel))
        )
      )
    )
  )

set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def cg10b12 : CommonChunkProves (commonChunkRed (commonChunkRed (commonChunkBlue commonGap10_s1 67) 65) 85) :=
  (commonChunkSplit _ 58
    (commonChunkLeaf _ 0x5fb7f03d87b000ff718180443d66db3963d63c3ba20db1dfdc1d859848045a (by decide +kernel))
    (commonChunkSplit _ 61
      (commonChunkLeaf _ 0xe19b6c25446c89802633222bc484379707c1bd5 (by decide +kernel))
      (commonChunkLeaf _ 0x911930a832d6c946e20f8472311feb0ae9d3092f80120084527b84b603c59f0cfa75e4141320905d84de0ac60c81d290f171e02005044037f087c833dfb5e5b5f8c5404084061fd8733125ea7b690f8480529200a4ae403b0ac08a86498cce8081a412f044089606380005289200d22ce5e17d0637193fb9e5207e31631c0a465987681818381e86bb9178f070fac862eb8e081840de372d451049a706109828cd6c9fac24c9cb209783101e (by decide +kernel))
    )
  )

set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def cg10b13 : CommonChunkProves (commonChunkBlue (commonChunkRed (commonChunkBlue commonGap10_s1 67) 65) 85) :=
  (commonChunkSplit _ 87
    (commonChunkSplit _ 73
      (commonChunkLeaf _ 0x733072000c30c880d5f81e60010050b88bf84928d15fb3950de3c4d9c4617b9a6fa8772097ca37e57675c3be000f0a67aa735170678aab670aa4c18627249e1a87643f475957d90743075f8037e54f1cae6c0f0e6329dbdbd804a71815a61fe5170a814311c376a86b6378de93735fae (by decide +kernel))
      (commonChunkLeaf _ 0xb14b0978018d01e80250ec0184299f75f414009878c9a23577aa0313036043356c32cf200d041cee572fd8a4447ed36c1eff2c187aaadbb6985e292a05f089f6d3ff234041a7c5dd0201279087583d5e72c8ef191523662db2a37965103143a08c31ae1386eab918deb1a3602680c0c1932070b8dcf22e03588cff064e21f834612cdaf976688061a82903ece01e8357fd46561c22c458a99154d6826b104081d8cb2ae69a1f69db42d0221 (by decide +kernel))
    )
    (commonChunkSplit _ 73
      (commonChunkLeaf _ 0x442846636f867eed9fde7a7a0047f681422fc640ed101f470a2501cf3497a776a2856598a46d0d2020def669550874c16da2d68096180d859015b593b61dbf461a7046ea63706f1adf6df02407eb1f83478a322022f7c363b20975cbcb29fb698f59126e0d46fb039312ac9a9f8f684e838d0ec19d9140632d5a66b455948a2600d0c7320d66de6786650b3c6c02bbb0ffce993fbe800d0e5e7b4e56 (by decide +kernel))
      (commonChunkSplit _ 89
        (commonChunkLeaf _ 0x20a064ac3de40182460e078d4740b0ea88dfe18e7de35d1ffd34fc4a26f070f7f599edd04d9efc00b2ff0ec20e31920835b9bc234b8c1717014050a404e0044b3479c369a77785ffcce86abf3bb00c083351af784df3f41f (by decide +kernel))
        (commonChunkSplit _ 71
          (commonChunkLeaf _ 0x1f1cd5083c8d00a2fd507b68c6d054ea9d7c2696f5a5db401891bd200f5bff8306871abb4a5e6b646ce2d2a533ec19b4732fd16 (by decide +kernel))
          (commonChunkSplit _ 91
            (commonChunkSplit _ 58
              (commonChunkLeaf _ 0x9b680d48b191f96830e864c2029201c3f4562c8ce597043f2d38cdd32971c62822ef51ee98ef1b632843122ab613046359d0001e0b01b5d620a2b2cfc9 (by decide +kernel))
              (commonChunkLeaf _ 0x2fc030a7c2427cc9c1661935794dbf3c300c2dd23b719f8a7020526571cac0c33700c898f613b4f3961b4de01a9e8f76efdace8fda65006978848d8a933616b866d0c81b10a19be01c65ab11654280a3f2d56cd815c054a029ee8544a89c7f80312c32ae0a07f23a5ffa418b6a80520a0d025bca7e8ee001300b68f7cc028e6df8854a10d72ad14 (by decide +kernel))
            )
            (commonChunkLeaf _ 0x9d94bf00adb034d1c01410df46022 (by decide +kernel))
          )
        )
      )
    )
  )

set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def cg10b14 : CommonChunkProves (commonChunkRed (commonChunkBlue (commonChunkBlue commonGap10_s1 67) 65) 69) :=
  (commonChunkSplit _ 91
    (commonChunkSplit _ 58
      (commonChunkLeaf _ 0x3bf796e1034ca5807569f0020ad614b4057403a90c8781f2eeb02680e00cc3e54b8604f2c904d7ac7859806f0c4244f20f67e3f00c61a0b5818780750f66254f47406861754894c091a3dd53a26dc458488387bcad029211d983 (by decide +kernel))
      (commonChunkLeaf _ 0x16398b8ab2608302c44ec043b0309e144ab66df06fd8ec5ae190b4a8606c9e28668f907e30e810541a2038d86e6bee59aa2ac29400c484c1431e0e80864643e00c664b518a06338116ef3d71ccece6944c03c5cf1e7fa49ece9ee018088319dd0189308833095412c4e4180d483c2e6314bb542903005d2a03133e225bf23432d6d9ed4567a0b253e008e8800040270848d70326cd828345c3c2337c18c1752895cbcea0639ef2f9efe2c3be (by decide +kernel))
    )
    (commonChunkSplit _ 93
      (commonChunkLeaf _ 0x81916336062aef0535519e0654cac59049e760d03aa090130f04c7e0ff83b99ef89c4789769209bf84c065d6411e48160a5e28385826586b8f8e07ef1b9b708103f35e9867b8a902c0a803085f4006977265eba2a9290b42cf80a7422f0052d6 (by decide +kernel))
      (commonChunkSplit _ 89
        (commonChunkLeaf _ 0x9f82bd42ce1097f81ea2117828564f95a05082571108f1004592e8a20a22b954b76fdf4c041bb2736aae42751060bb76d98d0052a1952d2a42bce10c747ea10998d1019b53bf1340c28724a10f02 (by decide +kernel))
        (commonChunkSplit _ 95
          (commonChunkLeaf _ 0x1362040a45009008809ec9c0cc36dd65b3d0d42671dac90d42d21633d89e805c8c8cde482b7c437ab19059dc1e872b10318c244c1bebc2aab221a50002c09f605f5350906030a2801e2e3641e90f1a4a841e100cdae190da253aa00859da0e25e832765c8907b44549120bf6142c9e60849 (by decide +kernel))
          (commonChunkLeaf _ 0x3e5c340c57f92f033143741c1c326afe5503fc74330b402cc80fc855562f905497c142210045ab9b9408bafde802de9087e520c44fe6610348f282bb4e96c0ac5704e99d1e35b781e00f4afcc66064721b8ed20bdb4935b384cd82dcd8494bc00341d54013a318cfc704a2418c80102af6c1ef67848892a1b69aacd1922026d (by decide +kernel))
        )
      )
    )
  )

set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def cg10b30 : CommonChunkProves (commonChunkRed (commonChunkBlue (commonChunkBlue (commonChunkBlue commonGap10_s1 67) 65) 69) 63) :=
  (commonChunkSplit _ 87
    (commonChunkLeaf _ 0xecb26205b8f08f6337302c4c0020c0c893d86e7c1c900e9bdb4b14451cb3f30c07fb8fa10c6a4b0ae32115e4bd5eda87614f3fc94a8b9762b6c7c46e39fc6417288c67b10681ec9a76595ffb641b30dfb040e7ef701bb0412238c02168322201d1b0c915513998f8326261a53a0088006aefa4816bc095d43029d22d844ab36c909ea9e093265ce52c21fb698b9268df436d (by decide +kernel))
    (commonChunkSplit _ 73
      (commonChunkLeaf _ 0x38b679c1d71f0448f14915ddf49f7027e517e6084a0517c0a079e39e81f02c32c020baf96e319a026d2966ff95f478ac2a37f000c66f03a10b49d51c59d8682afe509ca64098866001b13d980d6c02661f87cbb4aa1d43d10b3fe4431a414070613dc3c5e1983c8ec1141f36550ac33110e1a973392a343c0799574 (by decide +kernel))
      (commonChunkLeaf _ 0x17305cf180afb3bc05037fcdc872c1f3b60c089ddc580b3a151e0830ac5d18c2c01058d9020cfed6401ca448a570026ef542b3ac0c077d21570d98b6ee5704c4a11a1c16e5c002352e7a3ae91aa64d20d7d1a0442228cb07d3f1151b423c9cf306646900ef8c999c651534a8bf10801378ec0c1026713cec223880847f283c5638155e0afcd60360424d4ccf78b0032e (by decide +kernel))
    )
  )

set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def cg10b62 : CommonChunkProves (commonChunkRed (commonChunkBlue (commonChunkBlue (commonChunkBlue (commonChunkBlue commonGap10_s1 67) 65) 69) 63) 71) :=
  (commonChunkSplit _ 61
    (commonChunkLeaf _ 0x700172f79a08fc88101f313dff1c93b676338089b87802c8902000c86961e59e6a68c602181e8ec5ac5b72d10475b098f42473f2a00985431d7c13bc5070cb7cc65b5fe1e031b279ea279eef897557b29c084987206daa9103df52ecd2ac88113d20d1f1e558e541faa0dd62c1b7384a351acae (by decide +kernel))
    (commonChunkSplit _ 60
      (commonChunkLeaf _ 0x13e34834ea3ec8523694199da15d1e2849ea78c885a29bc7052817849c585416c0c037c35ad5fb99186463000a2f448c8e0ad4fc97f8e53def6f31aca86b16141440e275e16a8a24673f04447b30be411db9a7c6de9309940c85cce0fc241a857ea6833a2c19065c54c54680c0540f9855b904f853cb61e1a6e6dd39181a00722187a6815f6d005411a05 (by decide +kernel))
      (commonChunkSplit _ 62
        (commonChunkLeaf _ 0x3b9ab7e19eac4a8e1d0cfd14fd98cc189e99e244ddb9dab99954df892105356ea980007ff9970db206f9f309e0bd1803c32c00cb2f820805e284ed71d93b1a6ab781affbe26ba476b8d44021694bf0d18008c8dcd2093543893 (by decide +kernel))
        (commonChunkLeaf _ 0xb0ff0319067d42a18c018ae000dd03fdff78d5193c50bcd980781fbddf8a7004bd8d1fb9dc8233a2d8675dba90009c6d8700b3d92682df700e077c7730220f3bc2600418998c34808b0f9f148431a1fe4eb66986086270fe242d2cc944dd806183c1cc34254969fc11e8063f1d58b260b04ee101b051fa64882b32ecf6a3283748e491db290527bea97 (by decide +kernel))
      )
    )
  )

set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def cg10b63 : CommonChunkProves (commonChunkBlue (commonChunkBlue (commonChunkBlue (commonChunkBlue (commonChunkBlue commonGap10_s1 67) 65) 69) 63) 71) :=
  (commonChunkSplit _ 61
    (commonChunkSplit _ 85
      (commonChunkLeaf _ 0xe23805c848c354312bc43383816b5b2ea14d001af15f9402664664b8551e588406e0ea34d36c0c7e74230c90bcc37624e55b41543cb83769956a3e08efb0bb670466fc578a8a41b93bdca5af8913a8086ac1a35a40a40a83784780da74473c63112daddba88d769f8e22b40bcd2720e1e31180600d08600d0b29e2021e6d430c7209807f840e24125f (by decide +kernel))
      (commonChunkLeaf _ 0x80528e6668f92e27563905a2880ce1f367a55016253e52155d349ca6ac440049e3b8532dc8a884bd685a172f39a18d0abe5b7832c881a4a33e801cc68125990d004a37e934cecb51fda5980af494081830a4 (by decide +kernel))
    )
    (commonChunkSplit _ 73
      (commonChunkSplit _ 68
        (commonChunkLeaf _ 0x77f804c8dac98114cf424660bc04962c8190d5de2d336729e11f13950381e550364cdfe7613569e9903b3993003bff5feb34121c91d8b14e776c77f802a1003ccb0ab18da0082cc5ff0926a96269751c40074f1ea7b294df297a0427b366870e91d92001d278546e9 (by decide +kernel))
        (commonChunkSplit _ 66
          (commonChunkLeaf _ 0x1cac9d18890f12ac901f77291accbd688c2370805143c07fe56230009e0d0f000f198000841e3d98c09e2584c2283858df95e0e088b8e0c040a103728709c800a183cf2cc932c97fe449 (by decide +kernel))
          (commonChunkSplit _ 70
            (commonChunkLeaf _ 0x3fba48f135d262292c2816d88287a2d3a167a0465a15dfbe2c163da053c2000d0a298e0c3188064dfa7fa1004561344f637f1bc8f8b1e02e57e0931024bb207517da9fcca2f878684f26ab36881033340de387102 (by decide +kernel))
            (commonChunkLeaf _ 0x101a1e96550c01a7ae68970068fe1405c6a16a0df484e6a90d8e0419ba6632d65078c6c080572a627f8a64666d34952e898a0a4bc0397b0ebe08a546bcc0e1ffcd0190102454e23a5f25b404904d2c0c19ad98609a922c0a7318ed44454429590b6da38e360d51757 (by decide +kernel))
          )
        )
      )
      (commonChunkLeaf _ 0x124b7f1b30d040641a9fd41a96e4e43fa688008a246500b11b9ad14021c1326070a0d1d45f8b2b397a13d0e019335d6614522a9484eed83fc6e5738c9f5f91ee30f8ff2806b7492d4fba0a7049f63b4933819293860352dc1a9950fa338949b7f9492880185a8f960956a85 (by decide +kernel))
    )
  )

set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def cg10b1 : CommonChunkProves commonGap10_s1 :=
  (commonChunkSplit _ 67
    (commonChunkSplit _ 87
      cg10b4
      (commonChunkSplit _ 85
        cg10b10
        (commonChunkSplit _ 89
          cg10b22
          cg10b23
        )
      )
    )
    (commonChunkSplit _ 65
      (commonChunkSplit _ 85
        cg10b12
        cg10b13
      )
      (commonChunkSplit _ 69
        cg10b14
        (commonChunkSplit _ 63
          cg10b30
          (commonChunkSplit _ 71
            cg10b62
            cg10b63
          )
        )
      )
    )
  )

set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def commonGap10_closed : GapClosed commonGap10_z commonGap10_a commonGap10_m :=
  commonChunkRoot commonGap10_s1 commonGap154Mask commonGap154Legal (by decide +kernel) cg10b1
end

section

set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def cg11b4 : CommonChunkProves (commonChunkRed (commonChunkRed commonGap11_s1 67) 87) :=
  (commonChunkSplit _ 92
    (commonChunkLeaf _ 0x55c38fdd9959be3f691259fa3dc32b18b8f401b500ce31a64f54301d2f5ec1f328b01bead0af6e2600a50b819cc12cb1a091442a9104d8880028fac2d3dc0e5cf7e1ba9ba97bc0041b05d (by decide +kernel))
    (commonChunkLeaf _ 0x1f2f9e2288aa01f8cdc9f8a93480ca379812b959ab00326e85f6738da76364af29bfe76cfc8e8dbacc990d8335878650c064f63f6436024899b4b18a8b22c43524078077a3e9d19dc66cd2a91060737e0ecd0052eaa0e3b2dd4f43cd828c0e94745438ee1f8cae4ba5e60c826d8f22cbdb23b3da50941ba04b0262c207c9d698bf1137a9e5df837794cc73b7e07e9cb7332dec7320d63bed563dbfc5fe1da (by decide +kernel))
  )

set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def cg11b10 : CommonChunkProves (commonChunkRed (commonChunkBlue (commonChunkRed commonGap11_s1 67) 87) 72) :=
  (commonChunkSplit _ 92
    (commonChunkLeaf _ 0x85c111084cf5530fd992de61366d180299a056f14d66402f079a5e20a18319eedf91c2456604ae886d8ec45c72f447cdeac40008a01a06a831f (by decide +kernel))
    (commonChunkSplit _ 90
      (commonChunkLeaf _ 0xb3413b90f368913a903243b2570490214216661e0f53626f4a9c60322a1359652b883a (by decide +kernel))
      (commonChunkSplit _ 94
        (commonChunkLeaf _ 0x1f12cdb14c8e866980eec7318cd0019e0603dc304f010e132a096772fc5914de4b004fddc2081907350310d2a1a283c692018505631a564bf5f131ba358bff6286460e85801920f405056506bb1839adf8a862ce6889800331114e094f72c44b7f60405e6f74a3d8f98d856c9438c13e82164a676743575b (by decide +kernel))
        (commonChunkLeaf _ 0x9832bdb30b61e18c9c79905858f0644d8991059e0c7cd1bba9078a08553dd4f81a5c7208488c043e8f54e5e038b378a04e54e2b02e44ca0cc840cdb03b99b827a2101e8fda0ba697b81169c59f5685b4d97a4ab6ccbc80f3d862cef0f48c143c278868452895188050780ca8306a9823239e2199970266280024fe9c1455 (by decide +kernel))
      )
    )
  )

set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def cg11b11 : CommonChunkProves (commonChunkBlue (commonChunkBlue (commonChunkRed commonGap11_s1 67) 87) 72) :=
  (commonChunkSplit _ 90
    (commonChunkSplit _ 57
      (commonChunkLeaf _ 0x23d510641948e44f182a0383a3cbb1041d359343d5292bc64c87b2068e0f9870cc061a7a8dda2d1e9565e0bf5b4c021011d907000da50abec545574000066855803ef32f (by decide +kernel))
      (commonChunkLeaf _ 0x40d78aa2f6da523a036c5e6987020ae227a33781010b833802101943ed9665cea0f26afc754b375d74c16e0051bc8c84f308b890d9d8e086bbfdf57a775b2c46103728182889edcc0bc102c3317b14c3d33e0a66474a232c2b48d161d0b1942242d4b96fdc70d7c21c01890fc7986d8d71b60acdd6504 (by decide +kernel))
    )
    (commonChunkSplit _ 69
      (commonChunkLeaf _ 0x2ab028c90e3d201bcc409d18cf8182dcf7c309347fc046f5a78c17528ec013e1f2125f282bedd75a66af664c65990460c4bf0a102c11150838c80e90836162342518c67316a02340b10c4e85a001bfd08b7986af9f06619e84021ee3d01c7219a85a8540babbf42319b4327a9659586024046a635a8088b (by decide +kernel))
      (commonChunkSplit _ 93
        (commonChunkLeaf _ 0x2fe4288001d0b9f2853f502801aef4d00451bcd8028a0d32bacc30423291f2efb15a41364c71d20b76b3c8dcac2bc7fb41ee1e4b4006f417a4beac6650902744ca9af2f3c3a926684c64a3e2947b9fa33013263360293b142b2c480f6c4d8281c5 (by decide +kernel))
        (commonChunkLeaf _ 0x100620011eedf0346215ed0a03101606060f22006599fd616cc2ff87c279830aa4102ead9c299b7c02d800581198ae0a387270b02673025404190a40e4b722ec69042974573ae7141c2c2bd9e280050c085521811 (by decide +kernel))
      )
    )
  )

set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def cg11b6 : CommonChunkProves (commonChunkRed (commonChunkBlue commonGap11_s1 67) 69) :=
  (commonChunkSplit _ 92
    (commonChunkSplit _ 58
      (commonChunkLeaf _ 0xf936e27fa6360bd11e76cd9c2649b7146cb42c00004180c458d06b045626851806cad02a3009a8219001656de0303439d1d3bc045a6c6614323299446418f3 (by decide +kernel))
      (commonChunkLeaf _ 0x585848f8286783800427101d783494320120f179d4a606243e5fa3b69572241f142112530a17ebd2bf242b9501321801c5594f61e0b18028375f15609f9635d334bc057bd1ecb4007562066510f43f1b37563763e602314b734170819468b2972dad54b9cdc63820a1e0056283f5ba1d2d7400e0805ae3f90894f54394c0149940715824646524e716c588031829b961b282b49e7b51da (by decide +kernel))
    )
    (commonChunkSplit _ 94
      (commonChunkSplit _ 60
        (commonChunkLeaf _ 0x20d66094de206a60039e6c3c382303077c54df5c7941a4381164b3cb9f906135e44f7b5bc4 (by decide +kernel))
        (commonChunkLeaf _ 0x1ddc09d28e7aaa2b10365d003063c0873203e083901501ef8331e8bc6299e1723c74b303e77ea9d3823440d682174a2807624317041c0e552078121a8c2acedc59480f031c0ab337187cc443f00a0bf3640b6c81a809ab5550541e0c9346be02fa792bf18af235d803571290689540cc15b0317921f93dde05e8502ed939ee146a8297600416458284660195937a1df63e15a00c14db4e10c2fd2368bb1a18bfe985b3b (by decide +kernel))
      )
      (commonChunkSplit _ 90
        (commonChunkLeaf _ 0x5e878da4e8885fd35ac02c99fbd9e23e0a41a0267b30c2930c1e80816ceb0396010d87e00568700a40c0a86c41e2209606ec89345d1485010d810f02320deebfc581e8030c048b51517643325e4b6 (by decide +kernel))
        (commonChunkSplit _ 98
          (commonChunkLeaf _ 0x2667e80186f52fb9103184feb15c9c20deb6b53d0b41429d72735bd0c99eede0ab30c4413bc75bc1201263113fd330a37da364685b208f264b828dd90037cf20ea480770cc381b8520cd2c13b065807e00501c7a734d0fc3c1f9b77c0181c2abc00120dad2035b31f6e2120c601f7c7971b5a0f06c6c522809341fcf5a34d7293d5b418ccad468cff (by decide +kernel))
          (commonChunkSplit _ 88
            (commonChunkLeaf _ 0x226e95bffbd5b8d9205a2b0541825f2695ab242f0a51f419000a0915044119104102ca8ba00e0451fab4efa10a69caa24abd7befd6cd5f04627d3a5e9b0d6d8fc000553388286d782b6bb671a367d00eb9fc2dae9d937e12c2d5b840c320614159c113f097d0c1f0486a138cd2 (by decide +kernel))
            (commonChunkLeaf _ 0x272fe79c06223fa33bf17c1e4bcd45452cd06815d6c052d5f38ff1829881b57c205eb6d7840413104f3839e0ef99743a03ec259bf39a25600169ffe8848534d6e45b5400592b4a49afd357b5402dda8693c0b18202b0182cca0c66ec9836c601e05d098aa26531eeaae2d4b5637313fb49081e91fe585323fca5 (by decide +kernel))
          )
        )
      )
    )
  )

set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def cg11b14 : CommonChunkProves (commonChunkRed (commonChunkBlue (commonChunkBlue commonGap11_s1 67) 69) 65) :=
  (commonChunkSplit _ 87
    (commonChunkSplit _ 92
      (commonChunkLeaf _ 0x23de824363c0066268d7b0c480c66fc80c74e348bf0a102634dc25530d218ebe050801e4203d4087800301835cd1096b037839799872054fd7d2c794011603081f4987b09df8936425071616b23e41eae9e40011d4cfe5801936e7310919e94e6981e9906bdf98c502dc61b378218c4e7a03ca050c341a3c61fdcaab (by decide +kernel))
      (commonChunkSplit _ 94
        (commonChunkLeaf _ 0x5d0380ba2fa3e8c99659f18cc051cf32780ce0d4733003fc1db18da31a6ec6b8f564137a17ff193873a5d55e5e0069fd55f4e55b1ef11e78f2063a00815b4036f7a0 (by decide +kernel))
        (commonChunkSplit _ 90
          (commonChunkLeaf _ 0x46af4720243ebd80d214345e80e5961354cdd0e03547f378d98cc01b2c5b1a4083afa80e63078477390ac6396a9b5208dc6495bdf4ba803079a1 (by decide +kernel))
          (commonChunkLeaf _ 0x5734fff1f0a363cf59eb036f1283c4245798fd7e50241f1c73c0b88951073f9a157690070ab603e0a317f188029ffbfd6d36c868366a00004a2330178320bbfeb765efc907d951b5c7077ef6ac9484001401dd9b31aa465c38f93731f1c49928c6928d6236b7508c5584b4acd04f073c018943713433181e8ab05a0a933d6ddc6b5 (by decide +kernel))
        )
      )
    )
    (commonChunkSplit _ 72
      (commonChunkLeaf _ 0x44f3505976d5cd358362739faa606a9223d1b407a1e08048255cf434030158b1ad7836c699cd31807182005e0a03119aee717a686f04d670eb4230188c33c786c2cf3d81c1da1df9b6c546c335348317844ee08042800e98631c718aa0031a067ef0c32806ae7b1821cc34610d2e1a9e7622c19e53d81a880e7e0281672bf21d0972583f0f628203761576f11be8a6662709e11a990f5c038a86e6169 (by decide +kernel))
      (commonChunkSplit _ 90
        (commonChunkLeaf _ 0x165f8a97b5a810060153a218502f4330ec32b6a86516d9f879ecc64412d5d089d00023c33c7c399e19a4616f348a940e67f49c2d9981b00de4ffde318350a5fbb1d0f10410423680ed3dba0b3d1c900c9004fae5cb6c5fcf0de8432010400bd3e400bab9b023173b36ab30cc5f4bf90c9a80f00d6123c10c9d80a4125bc13c1e168b8591cc761415 (by decide +kernel))
        (commonChunkLeaf _ 0x591fda1a281e70a4e90160a961563c3d62833a4599b08f99398be0f8c9166f5ce40fd206ace06d96981123da23103e4f0ff036000f62512635077a38656e894a211f9ea0204a6dd855726c1799f07cd20f250c1290a0e601b6d0f47e6d28e0da6c90bb1ef401b618bfca2d6d2f8650646824a3d66f351f5 (by decide +kernel))
      )
    )
  )

set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def cg11b30 : CommonChunkProves (commonChunkRed (commonChunkBlue (commonChunkBlue (commonChunkBlue commonGap11_s1 67) 69) 65) 71) :=
  (commonChunkSplit _ 87
    (commonChunkSplit _ 92
      (commonChunkLeaf _ 0xbe327582d27e00146ba0a091811e7a93d3671edd6b301a461184388eb8012cc22009379e0202175b130999ebce1ee20063c1a668c3731936098d97ec9971e829a3446eee6304144 (by decide +kernel))
      (commonChunkLeaf _ 0x11051ee861c5f0751dceb85f002caf040289140f59e06c425e6a0629e701016fd7ac47230bc141080016e8a01e5150717c3205a6a0f134b2073582f3f6de3d18d2369d5dc33700bac1c7536154a40206c1c49da4e54a59ee5018c9bf9c37623c050d5426d4ac5fac331cc4f7af5690d81ebdde4395d309b042f04cf6c604c51361e02154c (by decide +kernel))
    )
    (commonChunkSplit _ 90
      (commonChunkLeaf _ 0x860c835553479d8b5105b5010680fe9a3cc6545790468d26f190287629f7d048294b8a86dd82191336d67fd50b7e9706fa1805a218c262e111024f3f05e3aa6c6e605a3e80353585a11ba6010462e5bcaa6eaf18bef0d0441dcabe09f908a038820ac2a9cc054f18fbf82ac14398716c3a0e19e88f46e02260a1d96883485e3e56ee461e060666186bf19e38475cd2a (by decide +kernel))
      (commonChunkSplit _ 72
        (commonChunkLeaf _ 0x3fa1e81ec020dd6b8072227ee01f0074de1903c0202550b0f51c3dc20829f133ab82a0c3a00a0aabbbf7adff1ee289400b9e8e12db936db920de20de5d130d96807f8bb6d823a6f2877b62f175a3df518187b81d45f218942d92b1e2c47fc64e687b89b61ed6c41090f2b14b009169926fc6d1c90658ea6a89230765e6204a27e20547cec991c0411896e4c0faa80022a8c0200d1800aab0f0c09d9528c011589927 (by decide +kernel))
        (commonChunkLeaf _ 0xa5b84ac695116feb5c316c2860d9c9559f07b8081cdfe07e9907f430ba9b65e00026085e7666da03eac53366af08483f414f40400568268f6e999e390ea40b15500491ba982a25212a5c443740c40ca0c9384788624fd65927ecf2ff0a82903c65e5e685923dc0c31bba06c6a469be5be6bac17f5724a001a153777c171aa09d90004359686551661 (by decide +kernel))
      )
    )
  )

set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def cg11b62 : CommonChunkProves (commonChunkRed (commonChunkBlue (commonChunkBlue (commonChunkBlue (commonChunkBlue commonGap11_s1 67) 69) 65) 71) 61) :=
  (commonChunkSplit _ 72
    (commonChunkSplit _ 47
      (commonChunkLeaf _ 0x82e8508c0cfcc4a9d806367ea06b226672b30ab4d8030bc39dcf1b3633110077e900cd76e710a985d69e4b18107f38a49b4d8725a09c00a4337971410 (by decide +kernel))
      (commonChunkLeaf _ 0x218741b07afd2304020bb3d1ca78de0428e4595ceb6b9d060b6aaee5d407f014000a5ecacd1dc60283c5c5d06ae012747aca1e6ea071016d410a9cecfaa1b6173766d3c93cb8b790c79841c018d0f01c35842d9f221a03a5d579e1a24221d4f3921dbb687157033210c20421023540a112a6f647ad128a173 (by decide +kernel))
    )
    (commonChunkSplit _ 90
      (commonChunkLeaf _ 0x7dff7eba9ca119bb743eb4ff87d4ac5994230246bbd27610000aba12e1f9a91072103794d96cc8497ff9286e08eb080ec2b3756f6004eb6c9514f0064d3e1b8e3c6b3ba5756ff2bd807c350a6191ad0e601ba60608f519a07313733d0527686b47ee2 (by decide +kernel))
      (commonChunkLeaf _ 0x21001a457d73eb8b62902498d18a5801f6c8842001768ab460bf2a70c00d6ee3a9204c4faf9b8d5c4b9dff905cc10934808caa1a9f0523242fc13553d315beca145c41d585413cac047c183624420572b220165ad58046492b89037fda2b2a42ca560987798ff0130f9715062e410329b8f28010518437d2577bc1d8a2d61004e918d659 (by decide +kernel))
    )
  )

set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def cg11b63 : CommonChunkProves (commonChunkBlue (commonChunkBlue (commonChunkBlue (commonChunkBlue (commonChunkBlue commonGap11_s1 67) 69) 65) 71) 61) :=
  (commonChunkSplit _ 73
    (commonChunkSplit _ 87
      (commonChunkLeaf _ 0x2edd0f5db7393a13f18fc4c868fcc30d7cc677502cf0da0cc1065650a1d19f8a4e5d14ecd0036072ba69ac806dfe12199195b3ab0b19501d92e85ea15d1300b1fb9980787477e0e881882406d9b6e7a124038d3c7f833c070404d003629 (by decide +kernel))
      (commonChunkLeaf _ 0x7cc061ba0044194b2d7601acb133bc8cfa5cd8da2e81471a56c00d4d7e9015f9062422162fa6e70e943f1a38632bff6bf0e126306ce94da302eb90c882065af39bc4b83126a68040666268f8cad12096911e2e3488d2e5910a78ba60d006aac69581a86cef079e0c987d4b3f5e7e570a639b31900996c623e3d8f3c1fbd866f2e (by decide +kernel))
    )
    (commonChunkSplit _ 59
      (commonChunkSplit _ 66
        (commonChunkLeaf _ 0x13fc63153e5be43e4574107a8b2580e5f808d63279e3c0216830efb365700d08836c43056801814cd6a7f2354a9b463a078696840f699101b1155cc64029975fec30b7142986912b2709a981a68388620c0c0780c123c9e503f047dcdb65f2 (by decide +kernel))
        (commonChunkLeaf _ 0x8fcb851f3c4f75c37b933237d46650379964878b794967b7c6bfecf31ffbc02e295730a49b5d30c4f8041f6037405ed05e6d80c4e117ecbb225e1055de2e2143fdd7c76217e804c152787c07990654ea58c348d62606e1e3c188aa5f52f080012c1f4f178bba4d27210418f05865ac6c69e120243895a8784606b8604c9c4fd0fe960a41a6ad812740d825aaefc62653b0aed9faca771bb1163f062d24a660a5ca481fe7708306cb5d1840d133406d8c984438d0 (by decide +kernel))
      )
      (commonChunkLeaf _ 0x1 (by decide +kernel))
    )
  )

set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def cg11b1 : CommonChunkProves commonGap11_s1 :=
  (commonChunkSplit _ 67
    (commonChunkSplit _ 87
      cg11b4
      (commonChunkSplit _ 72
        cg11b10
        cg11b11
      )
    )
    (commonChunkSplit _ 69
      cg11b6
      (commonChunkSplit _ 65
        cg11b14
        (commonChunkSplit _ 71
          cg11b30
          (commonChunkSplit _ 61
            cg11b62
            cg11b63
          )
        )
      )
    )
  )

set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def commonGap11_closed : GapClosed commonGap11_z commonGap11_a commonGap11_m :=
  commonChunkRoot commonGap11_s1 commonGap154Mask commonGap154Legal (by decide +kernel) cg11b1
end

section

set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def cg12b2 : CommonChunkProves (commonChunkRed commonGap12_s1 67) :=
  (commonChunkSplit _ 87
    (commonChunkLeaf _ 0x4f434fb3daadb166a020f321a1380e6444300000b580e819cfc66356e3c6ab9dc006c7465566e19ba06335003a19e8dc15c43de09598a6bf1896c29a7e620ed28c605c191a4810bf47d016f42c9608873904dc51e9550221f9600a16e8e1cacb046a27c882602b224a0b8f303fbee8866ba0a16c54332a23b19a514067577064416030166b0729b08c442e4d9a06181594c9eede3e037dc08bcc4acc4fd57b1 (by decide +kernel))
    (commonChunkSplit _ 89
      (commonChunkLeaf _ 0x4f0788a8621876319871d1dde283651a650c73183d7826378601ab30812d88183620e00e8bc39836c5932106508000ecd08a452736a00af1618b8d12f05b086078800cf8a313ccc8da5ce99ac0640f6cc9a18ab081670cb301a4a7fafd0f48be157df2e8594db35d6ccb98badbcdbbec16424f14d0391bbf128f58300161 (by decide +kernel))
      (commonChunkSplit _ 73
        (commonChunkLeaf _ 0xfbde070bfd186f2acc890bfd6840d75d0e1c53eba93a3c1b97bac20242aa607cc1fa68c209d86a16cba5ae0986394f815b26026698cddfff90be98b4a34c7f0b53c1c857754170f434a30047e8b1 (by decide +kernel))
        (commonChunkSplit _ 91
          (commonChunkLeaf _ 0xe90ecdd5ce2121a1acc29c8ec4ec891782d403fd9e04fa04c20b81d5135621db777505ec94903c57eb1700502fc (by decide +kernel))
          (commonChunkLeaf _ 0x75f9fa150aa9efc3cd904823cd55b9c0fc8f1244e0090a93d00cf05b00e000731581467619c674f8e27a06d28b05913fd010a06bbe01781ebec35d04063459f6951a4b03413c30f8730d0d5db507e23d0e761429d7544367028783970540d9052e60cd76daa070542de405bcaa1608f812363af8a4e696ac0305badaf040198bcadc3587a20b898e26142d8e18407df90a4c1a253d (by decide +kernel))
        )
      )
    )
  )

set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def cg12b6 : CommonChunkProves (commonChunkRed (commonChunkBlue commonGap12_s1 67) 69) :=
  (commonChunkSplit _ 61
    (commonChunkLeaf _ 0x11698430c7af07a0006010770662051e37a260f6401b071eb19961564d0d601cbbf31d45b5563e2272afc8086c167c03692f6fdd4f8f607f06ba8cf0fcb7029fa419e226cd293ece8cbdc0184dea8444426b61130ba848230a659136b760c36091c549414ced983031c0881056dcffcb2409f83988267dfa0ece18203f0 (by decide +kernel))
    (commonChunkSplit _ 58
      (commonChunkLeaf _ 0x1129350a015f00f031ef6800af6787ffbe63006b0022471dc10782f532e3f000446b2e235aa86400916d18053d7ee6266c7a032e8a76976417eb7302c08900615f88840061c4410071938aa00a54d774521ffc205901ec47080098aa6db3990a39569ef114873bcb958f40690f0ae65398009a097e0ce06880c9daea259705c26421f (by decide +kernel))
      (commonChunkSplit _ 70
        (commonChunkLeaf _ 0x1d97908053d34e1e7ca1f50185c2d11f845294769cfd858fab38ec948001a087a1fa52fee31fc3e449878a15236c31c34800e0ee5c (by decide +kernel))
        (commonChunkSplit _ 55
          (commonChunkLeaf _ 0x3b2040e6d336f27996e5720a20a467f5fb9fc554ef078a00ae93faec712e4829fb45fe32333175cbc5d20cdabe405a5e3372c1a348a583a389a6aed9dff797ddbc50e581e44d08d05600dd27ee13404248aaf007b30155ddcab0d4415222ebfcebe5dac00bd4b99838092e9b26a6033f64d21d7b19287896d4881b791bd610 (by decide +kernel))
          (commonChunkLeaf _ 0x1000b00740cbf04c5fbd5b9e8703c1712942d629a188a894b3a33d35685669038221a10f0a0338698d85009c57982a7e40603c12e0059 (by decide +kernel))
        )
      )
    )
  )

set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def cg12b28 : CommonChunkProves (commonChunkRed (commonChunkRed (commonChunkBlue (commonChunkBlue commonGap12_s1 67) 69) 65) 87) :=
  (commonChunkSplit _ 64
    (commonChunkLeaf _ 0x1373d0e28f98cd542008191b1e14c0344d22552e23094485e1ebed6fc0654522f49a90f6d1a06c33378d74e2520e161993d8b1fad229d912802ae64bd1ab902012cfc005361f590397b8178e043fc47bc4f438eef442338ea (by decide +kernel))
    (commonChunkLeaf _ 0x446ba1f6c31a134162b918aa03749851ea12e081d24f3d567cf4f2ce258129824050c0c03a0b2a568721376800c3bc22f5dc022a2c221d60614daa90135c803a03688c02842005e2215df19140305bc1e9185de3b4a09f45617eaa7f2572f10e3a2ad62f2cfb18003784c1f8f0f31b6e6c205260a3410a0011b65ce09851034c517eaa9 (by decide +kernel))
  )

set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def cg12b58 : CommonChunkProves (commonChunkRed (commonChunkBlue (commonChunkRed (commonChunkBlue (commonChunkBlue commonGap12_s1 67) 69) 65) 87) 89) :=
  (commonChunkSplit _ 95
    (commonChunkSplit _ 38
      (commonChunkLeaf _ 0x54d5b9191c8ba01d4f06ad7291448394459576c1cf35 (by decide +kernel))
      (commonChunkSplit _ 32
        (commonChunkLeaf _ 0x48a120ff283679 (by decide +kernel))
        (commonChunkSplit _ 47
          (commonChunkLeaf _ 0x45046148380820504008cc780a889c50d1b7947ac5f5508187007025c47d1e6155885e09c54680d11750205c8158b93cb95d5426a74051a44fb7124806941da1818651c715203b75ee21eb3919cfe4e28a94e0fa5a87099f350c9d1d (by decide +kernel))
          (commonChunkLeaf _ 0x40cd440a663366e340f5081a8317019aea18da19b2e8dc85a4bb5012c86fa64d20862c0a5940ef352e063c03d0947d0a738a4247f0690a771a80348d (by decide +kernel))
        )
      )
    )
    (commonChunkLeaf _ 0x28d0f3e9efb4ae63a8a3c80fe0372f51080e86a8b80218959644235674180f4e823c89ab49804 (by decide +kernel))
  )

set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def cg12b59 : CommonChunkProves (commonChunkBlue (commonChunkBlue (commonChunkRed (commonChunkBlue (commonChunkBlue commonGap12_s1 67) 69) 65) 87) 89) :=
  (commonChunkSplit _ 73
    (commonChunkLeaf _ 0x941b2ebddf32150149867284a105a44010a83dd4b0e40323f608c442c19c12ee577 (by decide +kernel))
    (commonChunkSplit _ 91
      (commonChunkLeaf _ 0x3fb00a903470317818a4b371b1407fad5d6858b110fc0b88872105d7d1d186d04b6e1949e618df58ec160346a117c613a38bd469d4f85d850de9b002fa21e191c2652a7ec67b2c0d70ff4940181d17628e00455326bf6c9f11e8cc820f26c2abdb4a590c3000c5b160ffd92fd626b7ea5cfb764088861f50d0 (by decide +kernel))
      (commonChunkSplit _ 71
        (commonChunkSplit _ 95
          (commonChunkSplit _ 38
            (commonChunkLeaf _ 0x1c3f8aa8c92a5a43127bd9dbdba3b43ba111480ee16ef0f9200b095f12f471 (by decide +kernel))
            (commonChunkSplit _ 32
              (commonChunkLeaf _ 0x1ca1512e6021d81053ef2b9badf9196595 (by decide +kernel))
              (commonChunkLeaf _ 0x8b5ce7c055ad42a92b5a110e5d81a5c906270b0adec19be6089c64281840c92441243b8d581cdc6a560036548164e8802d24db4041215cce54365698c7a3490591a0463058471bd643cc195d12b6490c7cc4e6423073625036d9ec91d99511ba085c0a440609ec80620794975 (by decide +kernel))
            )
          )
          (commonChunkLeaf _ 0xbc5d8c8fc9c90d866b59ca491e52427c4f260efce21a0c3180078de6741776c0107e3e8c3d49f0019 (by decide +kernel))
        )
        (commonChunkLeaf _ 0x1 (by decide +kernel))
      )
    )
  )

set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def cg12b30 : CommonChunkProves (commonChunkRed (commonChunkBlue (commonChunkBlue (commonChunkBlue commonGap12_s1 67) 69) 65) 71) :=
  (commonChunkSplit _ 91
    (commonChunkLeaf _ 0xbf1818cb28a0240cc68fcd1701f0e80793ebe00eba651a9aff01202078c7c084180176fe430329203ec13f10233938fb6304835cf4c98f426941760123144c1024b12aa8738a8545010ae634 (by decide +kernel))
    (commonChunkSplit _ 93
      (commonChunkLeaf _ 0x204a10d142d8410c2bbf30f0000510a11b6bc3393fc7a754d4d253ed365fd31b691df99c030f56ea256010368de2a06eeb98fdcc7f2b3f202b9887485ac02d0fa9c454662cdcd6701ce1525 (by decide +kernel))
      (commonChunkLeaf _ 0x2c1980836818d97a413ae9501001cf09f3d413916f00bbc1e0411904e7e78abb0cd70cddfdf113c74aa95925b8679c2188b5d5c9c308add525bbcd33d5b1fbb58318cbb798240bc834adc6b0c018b08cc725c0dec602bef0dcb0d836606c09e0a1237002077d287663d4508f576f7e2561bc8b5044ce039eaa8ad0234e8c9c222a0cd85301c798dbff9b7b8661854b8c223f02b5c8ae4c73349ef3b (by decide +kernel))
    )
  )

set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def cg12b31 : CommonChunkProves (commonChunkBlue (commonChunkBlue (commonChunkBlue (commonChunkBlue commonGap12_s1 67) 69) 65) 71) :=
  (commonChunkSplit _ 63
    (commonChunkSplit _ 87
      (commonChunkLeaf _ 0x1651d6130f0fa142772b82e9032db203c025c92632422f630ea46d28735c606b9e850201d83f0e3811e00240982f27dda6da84b04c03b9e3115e8bdb34e630bb6295a4f4ca6a4697b601f9a4497b31a3961d9703406d0963dc0fad82764c54821cf7d8f69323802 (by decide +kernel))
      (commonChunkSplit _ 89
        (commonChunkLeaf _ 0x826b75f135d6f641e43040783ac00bb30cec26624a0a9889602de4c8bc7e0768ec0db814880aa247b12e101498a0ff5d5117b01cf456c1b10b6ab105930678bc21c4d8a7bc08c200e55c0b368793044f546ea6f1f9d7400109822411a30ce8c52a8de602a0b2b180604da054e62c06430c1796ecc10a6893983388849e62e64d (by decide +kernel))
        (commonChunkLeaf _ 0x15f382408801626ab3106daf59e78d63138522780dcde10fb97c6042fed26538c3659b39337b75731929324f9890ae69c26c9801a3f61f1049fe2cc04226310008a41a88b4e400061418fc71480c409c004abd (by decide +kernel))
      )
    )
    (commonChunkSplit _ 73
      (commonChunkSplit _ 66
        (commonChunkLeaf _ 0x3b71f80ad38328285c01879c069fa6069b2b248679c0f01000e1980796f50023d5ef02bfa9100e684a02bd3a5a39b07e26f216a75e19580d52c9d708ddb63ccc08022de3a1fbe7c7019c824905091da310d3a5800637ec9f5ad8b410386e4db1975122 (by decide +kernel))
        (commonChunkLeaf _ 0x15e1225b680d998c0f4d4580e47e8adb65a159005978e237cf6aa22692e03c0111d246f7887213c9fd7042aa6f2a44882a650bf22c8da4b6f467833076418a3062f33a19902e6114703480d41509f08942c8138b6837f0233a37352535088c1b3019e3663213800019a7e91951e32da4e3b855f5811b1ad060c37fbcb459223a1c4181c333f3b67 (by decide +kernel))
      )
      (commonChunkLeaf _ 0x1 (by decide +kernel))
    )
  )

set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def cg12b1 : CommonChunkProves commonGap12_s1 :=
  (commonChunkSplit _ 67
    cg12b2
    (commonChunkSplit _ 69
      cg12b6
      (commonChunkSplit _ 65
        (commonChunkSplit _ 87
          cg12b28
          (commonChunkSplit _ 89
            cg12b58
            cg12b59
          )
        )
        (commonChunkSplit _ 71
          cg12b30
          cg12b31
        )
      )
    )
  )

set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def commonGap12_closed : GapClosed commonGap12_z commonGap12_a commonGap12_m :=
  commonChunkRoot commonGap12_s1 commonGap154Mask commonGap154Legal (by decide +kernel) cg12b1
end

section

set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def cg13b4 : CommonChunkProves (commonChunkRed (commonChunkRed commonGap13_s1 69) 94) :=
  (commonChunkSplit _ 58
    (commonChunkLeaf _ 0x76310e1e031e1ee33188ec42489cb021192874fc1b380439f40aa93c3229d10d8301be943ac022936544710db78143806f286af1c01131a635204ff0aa (by decide +kernel))
    (commonChunkLeaf _ 0xa4f3d0f5636a6b5b4cc495d1ccc09d5ba1605fa432ba44e29048df404ec58216d503c18210d69d0c3d32e47517a280101c013208031901a5e098194bc262a70d471b778342f251ce03eeee9215ef46f009a0435cbac4519da5d0f2bda8e379fa09260d853193a1e8ecc8d2df023bf8e7b802881351faf42e983280cb8160cf2651798d3a0da444a5d (by decide +kernel))
  )

set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def cg13b5 : CommonChunkProves (commonChunkBlue (commonChunkRed commonGap13_s1 69) 94) :=
  (commonChunkSplit _ 92
    (commonChunkLeaf _ 0x56023108b127fc0d603cab5bcee86696fe30c3b8fd36565d6702579b8d26aed91157569f6588d3864cd63de624142e4501c11287e67f7a438c3760889801c47a85c264987f733f5e32f037a9e1578588080d7cc404031ed80057 (by decide +kernel))
    (commonChunkSplit _ 96
      (commonChunkSplit _ 67
        (commonChunkLeaf _ 0x14cd5fda1b3e6974e195780613e08670ac2d8f1487466309ffb43bc414caf7ed24c9d8ef30ca0d8b1eed81485f55cc6f6c71eab9de00c4966dc24b8cadc0bc45b46f8eadc01182327a6ea8fbd25143fd (by decide +kernel))
        (commonChunkSplit _ 58
          (commonChunkLeaf _ 0x1f218b593db73c848b264f9e14581379aeb520fc4196619f9148298e97d1a7e793021d36bca0160005366653af8ea519e19fbe8c37204668f24c00858851b068e3825e6023502b016afb38c6996878c6b7665a05143602b2bcc4bc660482f37 (by decide +kernel))
          (commonChunkLeaf _ 0x15ab315da0f71c4000d7900b81321ef862509041b2fc51dfef89872079952189965f0ff1539a050689e0080a1badea9044c1dbce437ddea225d9da9aa45104bd040741acbd1bb72141228cc195210aa016ba605c034c1c858841081105126231321a609a60066956fa5c1d8f052d0d1e64905211c696204010d36c2e400c24040d93802c033b089565cc5d9e8a (by decide +kernel))
        )
      )
      (commonChunkSplit _ 90
        (commonChunkLeaf _ 0x490c1db864f000ec3c22050e71e4485a291dc000010df781090e952d53fc64a572c3f23e86898e4a39c272f6055 (by decide +kernel))
        (commonChunkSplit _ 98
          (commonChunkLeaf _ 0x442efda0de984370bef5f994033c9ea30c00143f28e4e6f793b491573d0c96a24a5e28b159f0e27921609811210037cda13ccef3d5f21425d55581b453219e592c56c8225f064b699ee94612764621e3e2d449ae264dc9b05498bd (by decide +kernel))
          (commonChunkLeaf _ 0x2d80cf3e5a9c95d093df492c400176a3d8371c864ab3f1cf01db4b00ea4a21fee84d120026a0e084cd836031eebdfdea6147d290c239c60b83195c0c2820ed2a08f0f1ffb0f1f612660a32d42c82b46118fdb4b156f33a66f0f0c8073e258e5d (by decide +kernel))
        )
      )
    )
  )

set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def cg13b12 : CommonChunkProves (commonChunkRed (commonChunkRed (commonChunkBlue commonGap13_s1 69) 67) 94) :=
  (commonChunkLeaf _ 0x28b8e0f18f89bc30790860d826db56ab932c0f78c622500609954662482db98067c0e28865187e13c91e50a97f319cf0606c418d9e58106762dadc0dba581a890c23320015f2fd2f3644d270c0d18078a2004bc55a163318d80d5244d149054438a1e5ab676ca3f8fcc70014f1b703126f0ac89fce490448af90e590df46852188f3d8b6e74b7d6a2186cc1e00c49a30182eb12b19971b18e6ae0312e029799cd500164b4174f87bc98dfa489d77a63c02ca2f048460e45fb651b9 (by decide +kernel))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def cg13b26 : CommonChunkProves (commonChunkRed (commonChunkBlue (commonChunkRed (commonChunkBlue commonGap13_s1 69) 67) 94) 92) :=
  (commonChunkSplit _ 91
    (commonChunkLeaf _ 0xaa38ae53f1819ec8cbfbfd024624e803ee21007c223782c2d0c5af0a6624c0 (by decide +kernel))
    (commonChunkLeaf _ 0x47ed53be8163796937b505bc22323206e2a96dd24ac650ba2f9f40c27d859fdbc7863c59453f07b2bad7040d2bc019839012cad48178963c6e72c00710adcfa85b2b28a06741480ffbef88b6d616d0a808aa1ea303541aa56e30b0eab8a38c4a3b5413b372748e891fae1ba02486fe1337fe369799e9013ff6c09c6fc7485de04824aa876f0d61265b005e1a0781a64875803515ac2fbff9755f (by decide +kernel))
  )

set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def cg13b27 : CommonChunkProves (commonChunkBlue (commonChunkBlue (commonChunkRed (commonChunkBlue commonGap13_s1 69) 67) 94) 92) :=
  (commonChunkSplit _ 96
    (commonChunkSplit _ 57
      (commonChunkLeaf _ 0x1f0a23b34a6020258d2a31817f003e40f4080b2ea18387731fd87f2041f8c6e08a9a1a8c68c82403494620657dcb6410b05f500df92100c51d864893220060c79fea3017d (by decide +kernel))
      (commonChunkSplit _ 63
        (commonChunkLeaf _ 0x1505d043b0bb0d483f731d0b6538c5b4455e4474dc73a3123202cd8f5 (by decide +kernel))
        (commonChunkSplit _ 54
          (commonChunkLeaf _ 0x462e3261d6681541bce956302ef31632b0228231e105aa5e34116a551b0ca657d995c214a9ac6883204fdfd1c8141982be99119fc33dbbc08609b5c940361 (by decide +kernel))
          (commonChunkLeaf _ 0x433bac0336a25466212004c25178d1e368be96a8f4b3c868a2235d3d11039928f8b656cfbd0154bf80ff9c8aa6a8136d77f20d9d23d091420e6bb3484f60da71b3c262d6d610064f3c15020619e8d22820e4d6809f66707770840f98f374f50228df9ef2ce8e00bda04bf11fb2d5c13c3e47bc008b22838880a435 (by decide +kernel))
        )
      )
    )
    (commonChunkSplit _ 90
      (commonChunkLeaf _ 0x81e1c60601d1434ca2fcfb4165c5e815de7ace14002f614ba88560a3ac3cf6678dc0fdc2009d6f0c5611c0767c01efc9966b909a6104b70a656cc4cee6c5b292c6c8fde31f14d8f62010168d2600c149bd523ae1af0e2150610004032bd2c34017c1b5e61c17a5b74de5d7b (by decide +kernel))
      (commonChunkSplit _ 98
        (commonChunkLeaf _ 0x11af0a7e1a0986ef662e088039309b0e1337c1001909dd0cc1f1b4f24e01b4143f2025c8680388889891283cac3f23c03d371c81a19e3920f1a207585cf09fe1c17812e4fc2c03c18001ce9fe790428103447a4b6dff6e5097895e876c4328d217811d16ed151a8283978f047a902db86d030a6389f (by decide +kernel))
        (commonChunkLeaf _ 0x2048964a349d272386e5d6222a2f16f62ce806c25c4402f00ba01096dbaaaf874338838477e6de05cb80c80cdc01062d60104483c8227e017e84185e640db64602229629cd9d4e50a065b7340507ec424e42adf2baa84583c948277820446d029e3f50699aab5a4b2d0f2418986e05518917164e16e90aad11e4489efa047d3f0d5a470a68061c329f9 (by decide +kernel))
      )
    )
  )

set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def cg13b14 : CommonChunkProves (commonChunkRed (commonChunkBlue (commonChunkBlue commonGap13_s1 69) 67) 71) :=
  (commonChunkSplit _ 94
    (commonChunkLeaf _ 0x1f4084dc30300f201207540c2637fe3058df05a3195dfd7a1e629dadfb1195b5a9050862005283f7f0856880a6541670f09ccf19b594d4372500319a3724004a1a69b12e04c03c17e8e063a96f5110a68c88c0231a300487327606eb529167690c30008ff3c2a860402aa3d899ee0a6fb690462b044806a440c158a1a6e9961612b6145a6c2f15cd896d4087 (by decide +kernel))
    (commonChunkSplit _ 92
      (commonChunkLeaf _ 0xb571658a0004e08f6005850c492c024503e4010aa7926464043159ef935548c458b20629429a0901b0a014ae183cad8c25bad16292835902deb00386425 (by decide +kernel))
      (commonChunkSplit _ 96
        (commonChunkLeaf _ 0x10c58cdc087db6adffe3645d1400c1af05627e8c193f8307b23ca87b4c3686606b42ff14bbcc4fd297da3091f4089b5999d77c5c7a89403a069c82dbd6df97200260bfa1752a40bad0316eb416244913284de6fb69345494a02558d9dd839cce0576184ad638b1bc2f3deaab03dfa035672e430666d88970239ff06f4131af0493ff7ee070a920342353da028c546071426a1aae8360b099b855946c95428f881cae7e24646f81a94dd3e32a5ad17 (by decide +kernel))
        (commonChunkSplit _ 90
          (commonChunkLeaf _ 0xf88fbd7627eb806140fc7203afc35c975474a2106015da3307f7f98443736a01e51eb0f8ee4cf4c206d8786ef48a651db302f (by decide +kernel))
          (commonChunkLeaf _ 0xf817b3ff3b0e8f6563a5b8c08021fa83e06e9d31acc0095e0f074912f280ff54479b2b0038e0308830faf786195438448033d8f8f176e427244c5f81b603210c831ee34f1dec5b3008a37800164443c9602cd2f6fd680d512109bc07c57b061112d338b57560040647d875f07f41e953a7189c48e2cc83bd437fe2e036b018aa3cfdfc231317efb10c27e1974c7116 (by decide +kernel))
        )
      )
    )
  )

set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def cg13b60 : CommonChunkProves (commonChunkRed (commonChunkRed (commonChunkBlue (commonChunkBlue (commonChunkBlue commonGap13_s1 69) 67) 71) 65) 94) :=
  (commonChunkSplit _ 46
    (commonChunkLeaf _ 0xb3ae358a1b4eed211cad78268f0069c5b6424364630479bf4585020041f0bbf0661ea6c552ec0a137b460a8e6074ee0b2f336d9cf9003db985b2ced0a2e819a0673a0d962a011cee397dad2dec7a3 (by decide +kernel))
    (commonChunkSplit _ 41
      (commonChunkLeaf _ 0x24080517e626e8c119e470203c41c01691af91a7a20aa83ce829d31ec6833e22dcc8b082e337811b121d3d40c866380f488c8c0bb0 (by decide +kernel))
      (commonChunkLeaf _ 0x3a265a0e915c8d368210c6a00c181cbccc485d548852ff8ff66b1b2525cff816046563f6935451623a06db0480104b64f1e2e3aac2d5943f7c9c93583e9dfbf97022a9dcf4392ca4d14513ce3083bc104c67b1cda084461e9913af8570f61ebfb28585a91fc027283eafe022b458e3c9e4a73cadd31fba41a64ff3186a552046d8e4540eac0039b80079e298954f2083df034d56de22235fa54746486d070070c67c (by decide +kernel))
    )
  )

set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def cg13b61 : CommonChunkProves (commonChunkBlue (commonChunkRed (commonChunkBlue (commonChunkBlue (commonChunkBlue commonGap13_s1 69) 67) 71) 65) 94) :=
  (commonChunkSplit _ 92
    (commonChunkSplit _ 73
      (commonChunkLeaf _ 0x22d40cfe02ede041461e0e6ad532a04e413db936057e0587ea323a9e180bf8024fa07aa300c3f2093f519e5eb444d003ec93161cbc16447638a50ef (by decide +kernel))
      (commonChunkLeaf _ 0x7670bd1a84625265a905cb4bc482e4315e29e2e03c88012cd02420307fb50ff81a43a859918461989a37244813242ad16923eabd1e476d2b5ee939bd71027941f7598bc203789833c91241633ed47837501e022ca8e642c9ed3290886c2cb32c9528ba53f4d7eaca6031576f24f028a2a01ad3e183c29800bf1180226c59aa3e53d5c134fd0428fac1ff4be180390cf106912d5611c00462471c06f288a6f4b (by decide +kernel))
    )
    (commonChunkSplit _ 96
      (commonChunkSplit _ 64
        (commonChunkLeaf _ 0x981f564611973a864ddefce3e82d9cd186e840a0d8928607b3b459368e4a55c109e51e367e75e003019252f05e0bc3275a1d747b222f1c1d08fc027336097b436a49b (by decide +kernel))
        (commonChunkLeaf _ 0x3a6785a0d4cc105e79efed3200436c96c343cf113bbf04e0c4a225e243c79ae9b0cef84b2db338f04a311bf42f6e630c13549c6971bd2360a20a3cd27aaa8461fe2b11034ba2084d21aa2542c038aa76411623a2285833e19e00c671024a59a0816b241e7f1b51196a91cb840a048c400979338759582d4b31326dc0278980de84b100b243596a6b8969e77dc9cc019687693c88700570f6aef0d46f4a9e505080203c19c882ff00ccbe (by decide +kernel))
      )
      (commonChunkSplit _ 90
        (commonChunkLeaf _ 0x2dc7bd085e0b8889c033b972b157ddd97bc00bbf8e485e23ac70453bf7aab74c18c470dd1af7431f50e93ac79a6015edb33aa6a187c90980d66474db2e8bdbbc62856c491487424b459b3a89a3e91a0a1497b14333c1a906ff26415828601e5c975086037bd2ec037e8e542c5e043bfff41890619984fd02189 (by decide +kernel))
        (commonChunkSplit _ 98
          (commonChunkLeaf _ 0x2284e854cf613309a598c237c4859077836231c243839358dada8aa5d045b9267781b805699c023d91e918d5a418a0b15d87a3240e4b8327020f791b36c9054aff1fe53641e2540eee946c8d0d64cdf847dab9b174e0c08ec6b1efb0740f39bafc6191ca9e06a0686aa63310c01b25c4024a382b039e06bc630fec0790680023383446d (by decide +kernel))
          (commonChunkLeaf _ 0xa0c13eba37c313411101db362c3e9a31e6383320021b0e452f687c902c9a468b5f437ab93047763c4730e07114ce8ae279acd54a43998f095d822c2a6541c54c69882a205d50aa6b24abd554402c4559578ca50ac1611fa8ef8ee2220ca7d9cf0f467e2c740f8936ceac1c83c3d15049c6a081f9ca4f513c48f00b4ca3332158e1f75c60dd0248a028435bbf3244013cfa8e0c (by decide +kernel))
        )
      )
    )
  )

set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def cg13b62 : CommonChunkProves (commonChunkRed (commonChunkBlue (commonChunkBlue (commonChunkBlue (commonChunkBlue commonGap13_s1 69) 67) 71) 65) 73) :=
  (commonChunkSplit _ 94
    (commonChunkLeaf _ 0x1418103763996679912d55493c6602c64f8944ac196570583a145819b7a812d14c54b4b9ef435f0d53af2c05d1e7379328082c1e6634dd6800fd2c780ba181416bff13a18c6e3976de5a1ef3862f700fd830281588ab420a57e06006024af612e061b80c2fa9c2f938f903612a08c15cc4a34605e4285fad60338380a005d46f6024a9fe2f1a33d5045b15cd063c4f404f616141e475d03606b5a86e22576de634b0dbbc89f00fc456190cb6cc143c6599986d5c5c431a00ca (by decide +kernel))
    (commonChunkSplit _ 92
      (commonChunkLeaf _ 0x2340f02102a1d1006cc0ed06802fa80e0525fda299b0b30bbab1c9101f021645bf8a4abf6f174b1eb1099a606956551be8fd0f0d9840606ecb40954c3e0001c0ab0d6403f5aa3ad4bedb718b6778d36857693b4e4f6a655b1930c1788f0c2bc9770661847e6ce6d7076005 (by decide +kernel))
      (commonChunkSplit _ 96
        (commonChunkSplit _ 70
          (commonChunkLeaf _ 0x718a450c4a247e1c11095456987fe82c0760bf2367f4120eba5d6f8784885ee70e07a31b52aa4694c0a285aedaa99902ee005528c5b62d899e982009a95b299a51c86347fec327 (by decide +kernel))
          (commonChunkLeaf _ 0xeaeb994015f683600d81e8e031f8c27fb23c3087ec03e731433c0a250e3590dd8e3c0fa7899e0b3066196f6d361c1981d0bb789098658be007eba1c4f853db78dd44083a0694189352e585b667580f8899c2076969849656e50d95483671cc0086f3d4c16c8e12428fd227c62fba44d844046166a2483d9d60d9247326623118aba5dc8bec88916e17b0720d981a (by decide +kernel))
        )
        (commonChunkLeaf _ 0x112bb3d7151a2902afd2104800a7180003a9dcbc92b14b55e16fe2d63b6353486d0594ba080800a18ce84de7e37380054161caac2880c1165576ac325a4e6af27827045404374a671211b6b8041ef62f9210c65c185374b020742eb7e31a56e1bc0d82780049d9bc57bbf51f8343d038ab1aa5e2822618f87028d6850ab88523077aa12000806ee0ea6500ca9516689212f55f509859921a2fd5e6a8ed5 (by decide +kernel))
      )
    )
  )

set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def cg13b63 : CommonChunkProves (commonChunkBlue (commonChunkBlue (commonChunkBlue (commonChunkBlue (commonChunkBlue commonGap13_s1 69) 67) 71) 65) 73) :=
  (commonChunkSplit _ 63
    (commonChunkSplit _ 58
      (commonChunkLeaf _ 0x4cc3f832b022a428d198d1009e6d6f97c69029d88d591fa33460479aa960007fd6b6141c6da132b4aa6f3b3100573ff0f6e226c3513f21dedd47bdebcdd2055a137cb11f25874d58c9fdadb6bf4e62593050c1e4a03000277 (by decide +kernel))
      (commonChunkSplit _ 64
        (commonChunkLeaf _ 0xb772c643f9819032ff5a999698c6a3a102c469fe08b1600b07148de4514210a0231647503a92142b00c83664358181b2b626de70e21068eaea7dc2f40cad343c5065a74a13b5904cc05b38881f1822ac1b1eb988dbdcc2f9eecef60ad (by decide +kernel))
        (commonChunkLeaf _ 0x88072c0ca654b2005021a15aaad19e4d5682e1612328d3a1b280fff17a3e6a35400de12654872b5b05165eb2318a5e82ad15c110797e37c2113d99c6c0dede9833db885000186a40dfb745184e9e397ea2d014dec09051288a5946848002c20c23cf003c010d360dae5af652060519f70c09b504e769a1a40d40e9d1ee81447381ff820f7910f0f5c9206d9c02621a2b0da9d (by decide +kernel))
      )
    )
    (commonChunkLeaf _ 0x1 (by decide +kernel))
  )

set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def cg13b1 : CommonChunkProves commonGap13_s1 :=
  (commonChunkSplit _ 69
    (commonChunkSplit _ 94
      cg13b4
      cg13b5
    )
    (commonChunkSplit _ 67
      (commonChunkSplit _ 94
        cg13b12
        (commonChunkSplit _ 92
          cg13b26
          cg13b27
        )
      )
      (commonChunkSplit _ 71
        cg13b14
        (commonChunkSplit _ 65
          (commonChunkSplit _ 94
            cg13b60
            cg13b61
          )
          (commonChunkSplit _ 73
            cg13b62
            cg13b63
          )
        )
      )
    )
  )

set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def commonGap13_closed : GapClosed commonGap13_z commonGap13_a commonGap13_m :=
  commonChunkRoot commonGap13_s1 commonGap154Mask commonGap154Legal (by decide +kernel) cg13b1
end

private def CommonSeedAllowed (g a : Nat) : Prop :=
  ∀ t : Fin 154, (¬ (74 < t.val ∧ t.val < 74+g)) →
    t.val ≠ 74-g → t.val ≠ 74+2*g → 2*t.val ≠ 148+g →
    a.testBit (5*t.val) = true

private theorem commonSeedContains {g z a m : Nat} (hg : 0 < g ∧ g ≤ 13)
    (marks : m = basis 74 ||| basis (74+g)) (lane : CommonSeedAllowed g a)
    (closed : GapClosed z a m)
    (T : Nat → Prop) (inside : ∀ t, T t → t < 154)
    (nt : NoTriple T) (hits : Hits 154 T) (left : T 74) (right : T (74+g))
    (blue : ∀ t, 74 < t → t < 74+g → ¬ T t) : SharedContains T := by
  have hb : ∀ t, T t → t ≤ 160 := fun t ht => Nat.le_trans (Nat.le_of_lt (inside t ht)) (by decide)
  apply Classical.byContradiction
  intro no
  apply closed T hb nt hits _ _ _ (excludes_of_not_shared no)
  · rw [marks]
    exact packed_join (basis_good nt left (by decide)) (basis_good nt right (by omega))
  · intro t ht
    refine lane ⟨t, inside t ht⟩ (fun h => blue t h.1 h.2 ht) ?_ ?_ ?_
    · intro eq
      exact distinct_terms nt ht left right (by dsimp at eq ⊢; omega) (by dsimp at eq ⊢; omega)
    · intro eq
      exact distinct_terms nt left right ht (by dsimp at eq ⊢; omega) (by dsimp at eq ⊢; omega)
    · intro eq
      exact distinct_terms nt left ht right (by dsimp at eq ⊢; omega) (by omega)
  · rw [marks, ← Nat.zero_or (basis 74)]
    have empty : Committed154 T 0 := by intro t ht h; simp at h
    exact committed154_red (committed154_red empty left (by decide)) right (by omega)

private theorem commonGap9_contains
    (T : Nat → Prop) (inside : ∀ t, T t → t < 154)
    (nt : NoTriple T) (hits : Hits 154 T) (left : T 74) (right : T (74+9))
    (blue : ∀ t, 74 < t → t < 74+9 → ¬ T t) : SharedContains T :=
  commonSeedContains (by decide : 0 < 9 ∧ 9 ≤ 13)
    (by decide +kernel) (by unfold CommonSeedAllowed; decide +kernel)
    commonGap9_closed T inside nt hits left right blue

private theorem commonGap10_contains
    (T : Nat → Prop) (inside : ∀ t, T t → t < 154)
    (nt : NoTriple T) (hits : Hits 154 T) (left : T 74) (right : T (74+10))
    (blue : ∀ t, 74 < t → t < 74+10 → ¬ T t) : SharedContains T :=
  commonSeedContains (by decide : 0 < 10 ∧ 10 ≤ 13)
    (by decide +kernel) (by unfold CommonSeedAllowed; decide +kernel)
    commonGap10_closed T inside nt hits left right blue

private theorem commonGap11_contains
    (T : Nat → Prop) (inside : ∀ t, T t → t < 154)
    (nt : NoTriple T) (hits : Hits 154 T) (left : T 74) (right : T (74+11))
    (blue : ∀ t, 74 < t → t < 74+11 → ¬ T t) : SharedContains T :=
  commonSeedContains (by decide : 0 < 11 ∧ 11 ≤ 13)
    (by decide +kernel) (by unfold CommonSeedAllowed; decide +kernel)
    commonGap11_closed T inside nt hits left right blue

private theorem commonGap12_contains
    (T : Nat → Prop) (inside : ∀ t, T t → t < 154)
    (nt : NoTriple T) (hits : Hits 154 T) (left : T 74) (right : T (74+12))
    (blue : ∀ t, 74 < t → t < 74+12 → ¬ T t) : SharedContains T :=
  commonSeedContains (by decide : 0 < 12 ∧ 12 ≤ 13)
    (by decide +kernel) (by unfold CommonSeedAllowed; decide +kernel)
    commonGap12_closed T inside nt hits left right blue

private theorem commonGap13_contains
    (T : Nat → Prop) (inside : ∀ t, T t → t < 154)
    (nt : NoTriple T) (hits : Hits 154 T) (left : T 74) (right : T (74+13))
    (blue : ∀ t, 74 < t → t < 74+13 → ¬ T t) : SharedContains T :=
  commonSeedContains (by decide : 0 < 13 ∧ 13 ≤ 13)
    (by decide +kernel) (by unfold CommonSeedAllowed; decide +kernel)
    commonGap13_closed T inside nt hits left right blue

section
variable {R : Nat → Prop}
namespace SharedGapBoundary

def Contains (R : Nat → Prop) (o m : Nat) : Prop :=
  ∀ i, i < 154 → m.testBit (10*i) = true → R (o+i)

def NoTriple (R : Nat → Prop) : Prop :=
  ∀ a d, 0 < d → R a → R (a+d) → R (a+2*d) → False

def WindowMeets (n : Nat) (R : Nat → Prop) : Prop :=
  ∀ a d, 0 < d → a+12*d < n → ∃ t ≤ 12, R (a+t*d)

def Gap (R : Nat → Prop) (o : Nat) : Prop :=
  ∀ p, o+75 ≤ p → p ≤ o+82 → ¬ R p

def center (o m p : Nat) : Bool :=
  decide (o ≤ p ∧ p < o+154) && m.testBit (10*(p-o))

theorem center_sound (h : Contains R o m) (hc : center o m p = true) : R p := by
  unfold center at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  have hh := h (p-o) (by omega) hc.2
  rwa [show o+(p-o)=p by omega] at hh

def makesTriple (p x y : Nat) : Bool :=
  decide (x < y ∧ ((p < x ∧ p+y = 2*x) ∨ (x < p ∧ p < y ∧ x+y = 2*p) ∨ (y < p ∧ x+p = 2*y)))

theorem makesTriple_sound (h : NoTriple R) (hc : makesTriple p x y = true)
    (hx : R x) (hy : R y) (hp : R p) : False := by
  unfold makesTriple at hc
  simp only [decide_eq_true_eq] at hc
  obtain ⟨hxy, hpx|hmid|hyp⟩ := hc
  · exact h p (x-p) (by omega) hp (by rwa [show p+(x-p)=x by omega])
      (by rwa [show p+2*(x-p)=y by omega])
  · exact h x (p-x) (by omega) hx (by rwa [show x+(p-x)=p by omega])
      (by rwa [show x+2*(p-x)=y by omega])
  · exact h x (y-x) (by omega) hx (by rwa [show x+(y-x)=y by omega])
      (by rwa [show x+2*(y-x)=p by omega])

abbrev Row := Nat × Nat × Nat

def row (n o m : Nat) (w : Row) : Bool :=
  let (a,d,bs) := w
  decide (0<d ∧ a+12*d<n) && (List.range 13).all (fun t =>
    let p := a+t*d
    let x := (bs >>> (16*t)) % 256
    let y := (bs >>> (16*t+8)) % 256
    decide (o+75 ≤ p ∧ p ≤ o+82) ||
      (center o m x && center o m y && makesTriple p x y))

theorem row_sound (hm : Contains R o m) (ht : NoTriple R) (hg : Gap R o)
    (hw : WindowMeets n R) (hc : row n o m w = true) : False := by
  obtain ⟨a,d,bs⟩ := w
  unfold row at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨t, ht', hp⟩ := hw a d hc.1.1 hc.1.2
  have h := List.all_eq_true.mp hc.2 t (List.mem_range.mpr (by omega))
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · simp only [decide_eq_true_eq] at h
    exact hg _ h.1 h.2 hp
  · simp only [Bool.and_eq_true] at h
    exact makesTriple_sound ht h.2 (center_sound hm h.1.1) (center_sound hm h.1.2) hp

set_option maxHeartbeats 1000000 in
theorem rows_sound {rows : List (Nat × Row)} (hrows : rows.all (fun (m,w) => row n o m w) = true)
    (hm : ∃ w, (m,w) ∈ rows) (hcolor : Contains R o m) (ht : NoTriple R)
    (hg : Gap R o) (hw : WindowMeets n R) : False := by
  obtain ⟨w, hr⟩ := hm
  have hc := List.all_eq_true.mp hrows (m,w) hr
  exact row_sound (w := w) hcolor ht hg hw hc

theorem row_for_model {models : List Nat} {rows : List (Nat × Row)}
    (hm : m ∈ models) (he : rows.map Prod.fst = models) : ∃ w, (m,w) ∈ rows := by
  rw [← he, List.mem_map] at hm
  obtain ⟨⟨m', w⟩, hw, h⟩ := hm
  cases h
  exact ⟨w, hw⟩

end SharedGapBoundary

private def sharedBoundaryRows158_4 : List (Nat × SharedGapBoundary.Row) := commonCatalog.zip [
(3,8,0x411f412700006a2c5f272a192619371f2c1a26101f1927196b37),
(3,8,0x411f412700002a0926092a195d091a092c1a26101f1927196b37),
(1,13,0x7d5d8e8c9274481a48273b1a000032224921211a272122182f18),
(0,9,0x451e9333330c0000741c720c4e1e4e0c31171f171c17331e381c),
(0,9,0x451e9333330c0000741c720c4e1e4e0c31171f171c17331e381c),
(1,13,0x72475e2c5e39471847258c2c0000721265054b057b4b4e2e5b2e),
(1,13,0x72475e2c5e39471847258c2c0000721265054b057b4b4e2e5b2e),
(1,13,0x72475e2c5e39471847258c2c0000721265054b057b4b4e2e5b2e),
(1,13,0x72475e2c5e39471847258c2c0000721265054b057b4b4e2e5b2e),
(1,13,0x72475e2c5e39471847258c2c0000721265054b057b4b4e2e5b2e),
(1,13,0x72475e2c5e39471847258c2c0000721265054b057b4b4e2e5b2e),
(2,7,0x2f165e245e165b0b4d0b2423310b230b362323164423),
(2,7,0x2f16750d5e16200d4b0d24232f0d2f23362323164423),
(2,7,0x2f16750d5e165b0b4d0b2423310b230b36230d0b4423),
(3,7,0x381900007919760e2a195a0e4c0e3319300e4e335f38301d190e),
(3,7,0x381900002a0b790b6b0b5a0e4c0e410b330b4e330e0b301d190e),
(2,3,0x1b10301630101b191b191b193e291b16281b2b1b4e2b1b103019),
(2,3,0x190c3016160c1b19280c1b19100c160c100c2b1b100c1b10160c),
(2,3,0x1b103115301019151510161516151915281b15104e2b1b102815),
(2,3,0x190c3115160c1915280c1615100c160c100c1510100c1b10160c),
(2,7,0x28085e242f245e08241c2e1c44313124281c2f1c2815),
(2,7,0x2808280f2f245e08241c2e1c44313124281c150f1c0f),
(2,7,0x28082f1d6a0a5e084e0a1d154431240a4e2f0a082815),
(2,7,0x2808280f6a0a5e084e0a1d154431240a4e2f0a082815),
(2,7,0x2808280f2f245e08241c2e1c1d1c3124281c2f1c1c0f),
(2,7,0x2808280f2f245e08241c44061d1c2806281c2f1c1c0f),
(2,7,0x28082f1d2f245e08241c1d151d1c3124281c2f1c2815),
(2,7,0x2808280f2f245e08241c1d151d1c3124281c150f1c0f),
(2,7,0x28082f1d6a0a5e084e0a42084431240a4e2f0a082815),
(1,13,0x7d5d97899274481a48273b1a000032224921211a272122182f18),
(0,9,0x451e9333330c0000741c720c4e1e4e0c31171f171c17331e381c),
(2,9,0x482299318a2e0000870d270d4e224d113c312911482e5932180d),
(3,7,0x381900007919760e2a195a0e4c0e3319300e4e335f38301d190e),
(3,7,0x381900002a0b790b6b0b5a0e4c0e410b330b4e330e0b301d190e),
(1,13,0x72475e2c5e39471847258c2c0000721265054b057b4b4e2e5b2e),
(1,13,0x72475e2c5e39471847258c2c0000721265054b057b4b4e2e5b2e),
(3,7,0x381900007919760e2a195a0e4c0e3319300e4e335f38301d190e),
(3,7,0x381900002a0b790b6b0b5a0e4c0e410b330b4e330e0b301d190e),
(2,7,0x28082f1d6a0a5e084e0a1d154431240a4e2f0a082815),
(2,7,0x2808280f6a0a5e084e0a1d154431240a4e2f0a082815),
(2,7,0x28082f1d6a0a5e084e0a42084431240a4e2f0a082815),
(2,7,0x830d750d3c38590d4b0d24231a1631241c1623169049),
(2,7,0x830d750d3c38590d4b0d24231a1631241c1623169049),
(1,13,0x5f2162345f3b624e4521625f00003b345f0b450b1e1834213b1e),
(1,13,0x5f2162345f3b624e3b0d625f00003b345f0b450b1e1834213b1e),
(1,13,0x5f2162345f3b5f484521483400003b345f0b450b1e1834213b1e),
(1,13,0x5f216234480d5f483b0d483400003b345f0b450b1e1834213b1e),
(2,7,0x830d750d3c38590d4b0d24231a1631241c1623169049),
(0,11,0x76684e238e4e3609320c9109352865093523360c2309914e3219),
(0,11,0x76684e238e4e3609320c9109352865093523360c2309914e3219),
(1,13,0x62276f4e480d5b404017892f0000622248222927140d36222714),
(1,13,0x62276f4e480d4616401749360000622248222927140d36222714),
(1,13,0x62276f4e480d5b404017892f0000622248222927140d36222714),
(1,13,0x62276f4e480d4616401749360000622248222927140d36222714),
(1,13,0x62276f4e480d5b404017892f0000622248222927140d36222714),
(1,13,0x62276f4e480d5b404827892f0000622248222927140d36222714),
(1,13,0x62276f4e480d4616401749360000622248222927140d36222714),
(2,9,0x48229c2e8a2e0000870d270d4e224d113c312911482e5932180d),
(0,11,0x76684e2399433609320c9109352865093523360c2309914e3219),
(0,11,0x76684e2399433609320c9109352865093523360c2309914e3219)
]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem sharedBoundaryRefute158_4 (hm : m ∈ commonCatalog)
    (hcolor : SharedGapBoundary.Contains R 4 m) (ht : SharedGapBoundary.NoTriple R)
    (hg : SharedGapBoundary.Gap R 4) (hw : SharedGapBoundary.WindowMeets 158 R) : False := by
  apply SharedGapBoundary.rows_sound (rows := sharedBoundaryRows158_4) (by decide +kernel) ?_ hcolor ht hg hw
  exact SharedGapBoundary.row_for_model hm (rows := sharedBoundaryRows158_4) (by decide +kernel)

end

private def GapEvidence (K : (Nat → Prop) → Prop) (g : Nat) : Prop :=
  ∀ T : Nat → Prop, Window 154 T → T 74 → T (74+g) →
    (∀ x, 74 < x → x < 74+g → ¬ T x) → K T

private def BoundaryExcludes (K : (Nat → Prop) → Prop) (n o : Nat) : Prop :=
  ∀ S : Nat → Prop, NoTriple S → WindowMeets n S →
    (∀ x, o+74 < x → x ≤ o+74+8 → ¬ S x) → K (slice 154 o S) → False

private theorem shareGap {K : (Nat → Prop) → Prop} {n o : Nat} (fits : o+154 ≤ n)
    (classify : ∀ g, 9 ≤ g → g ≤ 13 → GapEvidence K g)
    (exclude : BoundaryExcludes K n o) : GapRule n (o+74) 8 := by
  intro S inside triples meets center blue
  let T := slice 154 o S
  have win : Window 154 T := slice_window ⟨inside, triples, meets⟩ fits
  have anchor : T 74 := ⟨by decide, center⟩
  have empty (x : Nat) (lo : 74 < x) (hi : x ≤ 82) (hx : T x) : False :=
    blue (o+x) (by omega) (by omega) hx.2
  obtain ⟨j,hj,hr⟩ := win.meets 75 1 (by decide) (by decide)
  have found : 0 < j+1 ∧ T (74+(j+1)) := ⟨by omega, by simpa only [Nat.mul_one, show 74+(j+1) = 75+j by omega] using hr⟩
  obtain ⟨g, limit, ⟨pos, red⟩, minimal⟩ := least (P := fun d => 0 < d ∧ T (74+d)) (j+1) found
  have lower : 9 ≤ g := Nat.le_of_not_gt (fun h => empty (74+g) (by omega) (by omega) red)
  apply exclude S triples meets blue
  apply classify g lower (by omega) T win anchor red
  intro x lo hi hx
  apply minimal (x-74) (by omega)
  refine ⟨by omega, ?_⟩
  rwa [show 74+(x-74) = x by omega]

private theorem classifyGap (g : Nat) (lo : 9 ≤ g) (hi : g ≤ 13) : GapEvidence SharedContains g := by
  intro T win left right blue
  have hits := windowHits (n := 154) (by decide) win.meets
  have cases : g=9 ∨ g=10 ∨ g=11 ∨ g=12 ∨ g=13 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl
  · exact commonGap9_contains T win.inside win.triples hits left right blue
  · exact commonGap10_contains T win.inside win.triples hits left right blue
  · exact commonGap11_contains T win.inside win.triples hits left right blue
  · exact commonGap12_contains T win.inside win.triples hits left right blue
  · exact commonGap13_contains T win.inside win.triples hits left right blue

private theorem liftBoundary {n o : Nat}
    (refute : ∀ {m R}, m ∈ commonCatalog → SharedGapBoundary.Contains R o m →
      SharedGapBoundary.NoTriple R → SharedGapBoundary.Gap R o →
      SharedGapBoundary.WindowMeets n R → False) : BoundaryExcludes SharedContains n o := by
  intro S nt hw gap ⟨m, mem, contained⟩
  exact refute mem (fun i hi bit => (contained i hi bit).2) nt
    (fun p lo hi => gap p (by omega) (by omega)) hw

private theorem nearLong : GapRule 158 78 8 :=
  shareGap (o := 4) (by decide) classifyGap (liftBoundary sharedBoundaryRefute158_4)

theorem transfer_corner : OMA.R_Green14_W_3_13_R1_H1_R1_H2_R1.H4 := by
  intro c g h hg hgb hh hlow hhb hex hneq htwo htriple hline h80 hgap
  let S : Nat → Prop := fun x => x < 158 ∧ c x = true
  apply nearLong S
  · intro x hx; exact hx.1
  · intro a d hd ha hb hc
    have he := htriple a (a+d) (a+2*d) ha.1 hb.1 hc.1 ha.2 hb.2 hc.2 (by omega)
    omega
  · intro a d hd hb
    obtain ⟨i, hi⟩ := hline a d hd hb
    have hi12 : i.val ≤ 12 := by omega
    have hmul := Nat.mul_le_mul_right d hi12
    exact ⟨i.val, hi12, by constructor <;> [omega; exact hi]⟩
  · exact ⟨by omega, hgap.2.1⟩
  · intro x hx hxb hred
    have he := hgap.2.2.2.2 x hx (by omega)
    change x < 158 ∧ c x = true at hred
    rw [he] at hred
    cases hred.2

end OMA.GreenH2Windows

theorem OMA.solution : OMA.R_Green14_W_3_13_R1_H1_R1_H2_R1.H4 :=
  OMA.GreenH2Windows.transfer_corner
