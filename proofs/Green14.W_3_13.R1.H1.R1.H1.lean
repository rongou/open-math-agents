import OMAReductions.R_Green14_W_3_13_R1_H1_R1
-- Derived from the merged proof of Green14.W_3_13.R1.H1 (its near-case machinery, applied to the 159-site set of H1).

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


/-!
# Exact mixed van der Waerden number W(3,13)

Bruce Landman, Aaron Robertson and Clay Culver computed `W(3,13) = 160` in *Some New Exact van der Waerden Numbers*.
Tanbir Ahmed, Oliver Kullmann and Hunter Snevily list the value in *On the van der Waerden numbers w(2;3,t)*.
The lower bound is certified by the explicit 159-bit
coloring checked below (found with a SAT solver), with no red 3-term and no blue 13-term
progression. For the upper bound, look outward from the two middle positions of a 160-bit
coloring. Thirteen consecutive blue positions already give the required progression, so some
red position is among the central fourteen. Reflection lets us put the nearest red on the left.
The three finite hypotheses partition its seven possible distances from the middle. Indices in
these hypotheses start at zero, and `true` denotes red. Every progression in the hypotheses lies
inside the interval.

This file adapts the Apache-2.0 reduction of W(3,11) by James Halldon (PR 1046, reductions/Green14.W_3_11.R1),
whose order and arithmetic-progression lemmas are in turn adapted from Dominic Dabish's proof of
W(3,9), open-math-agents PR 591. The 159-site coloring and the central-distance partition used here come from Nicholas Leko’s W(3,13) reduction (PR 3990).
-/

-- Reduction Green14.W_3_13.R1 of Green's Problem 14 — W(3,13)
-- Reduction by Nicholas Leko, PR 3990.

open Set Green14
open scoped Classical



/-!
# The middle two central gaps for W(3,13)

PR 5267 supplies the original middle-case proof and search certificate.
Nicholas Leko supplied the central-gap reduction in PR 3990.
The bit-mask arguments adapt PR 4877 and the earlier work credited there (PRs 1192, 1879, 2630 and 3245).

Choose the first red point to the right of the given red point. Its distance g
is at most thirteen. For distances five through nine, restrict to a symmetric
window of length 165-g. Reflection puts the nearest red point outside the gap
on the left. For distances ten through thirteen, a common 159-site window
suffices. An exhaustive certificate excludes the resulting 64 configurations.

For six of these searches across the near, middle and far cases, shift the red site to 74 in the same 154-site interval.
If the next eight sites are blue, the first red to the right has distance 9 through 13.
A checked search proves that the coloring contains the red sites of at least one of 60 patterns.
For every pattern and each of the three placements in the larger interval, a blue progression is forced: any other color at one of its sites would form a red triple.
The search only proves containment; it never assumes that the unspecified sites are blue.
All search tapes and boundary witnesses are checked by Lean.
The certificate batches are definitions so that Lean elaborates their bodies synchronously instead of queuing hundreds of simultaneous replays.
-/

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

-- Four views of the chosen red positions give every forbidden third point
-- by shifts. The last two views compress even and odd positions separately.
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
-- The fifth bit of each progression records whether it already meets red.
private def pointHits (p : Nat) : Nat := ((convolution <<< (5*p)) &&& slots) <<< 4

private def redHits (board : Nat) : Nat :=
  high - ((high - ((board * convolution) &&& fieldMask)) &&& high)

private def erase (a p : Nat) := a ^^^ (a &&& (1 <<< (5*p)))

private theorem erase_safe {R : Nat → Prop} {a p : Nat}
    (ha : ∀ x, R x → a.testBit (5*x) = true) (hp : ¬R p) :
    ∀ x, R x → (erase a p).testBit (5*x) = true := by
  intro t ht
  have hne : p ≠ t := fun he => hp (he ▸ ht)
  simp [erase, Nat.testBit_xor, ha t ht, Nat.shiftLeft_eq, Nat.testBit_two_pow, show 5*p ≠ 5*t by omega]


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

private def dfs : Nat → State → Bool
  | 0, _ => false
  | fuel+1, s =>
    let rest := live s (splitSlot s)
    if rest = 0 then true else
      let p := pointIndex rest
      let left := dfs fuel (leftStep s p)
      if rest = 1 <<< (5*p) then left else left && dfs fuel (rightStep s p)



private def minMask (z : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | fuel+1, tallies =>
    let q := Nat.land z tallies
    if Nat.beq q 0 then minMask z fuel (Nat.add tallies slots) else q

private def skipPoints : Nat → Nat → Nat
  | 0, v => v
  | j+1, v => skipPoints j (Nat.land v (Nat.sub v 1))

private def medianPoint (v : Nat) : Nat := pointIndex (skipPoints ((v%31)/2) v)

private theorem liveRed {R : Nat → Prop} {n a : Nat} (hits : Hits n R)
    (allowed : ∀ x, R x → a.testBit (5*x) = true) (i : Nat) :
    ∃ x, R x ∧ (pattern n i &&& a).testBit (5*x) = true := by
  obtain ⟨x, hx, red⟩ := hits i
  exact ⟨x, red, by simp [hx, allowed x red]⟩

private theorem singleRed {R : Nat → Prop} {mask p : Nat}
    (h : ∃ x, R x ∧ mask.testBit (5*x) = true) (one : mask = 1 <<< (5*p)) : R p := by
  obtain ⟨x, hx, bit⟩ := h
  rw [one, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow] at bit
  have eq : p = x := by have := of_decide_eq_true bit; omega
  exact eq ▸ hx

private theorem emptyCover (s : State) (i : Nat) (empty : live s i = 0) : Closed s := by
  intro R _ _ hits _ allowed
  obtain ⟨x, _, bit⟩ := liveRed hits allowed i
  change (live s i).testBit (5*x) = true at bit
  simp [empty] at bit

private theorem forcedCover (s : State) (i p : Nat) (one : live s i = 1 <<< (5*p))
    (child : Closed (leftStep s p)) : Closed s := by
  intro R bound free hits good allowed
  have red := singleRed (liveRed hits allowed i) one
  exact child R bound free hits (join_good good (mark_good free red (bound _ red)))
    (add_safe good allowed red)

private theorem splitCover (s : State) (p : Nat)
    (red : Closed (leftStep s p)) (blue : Closed (rightStep s p)) : Closed s := by
  intro R bound free hits good allowed
  by_cases hp : R p
  · exact red R bound free hits (join_good good (mark_good free hp (bound _ hp)))
      (add_safe good allowed hp)
  · exact blue R bound free hits good (erase_safe allowed hp)

end OMA.GreenH2Windows


/-!
# The two central gaps in W(3,13)

PR 5642 supplies the original near-case proof and search certificate.
PR 3990 supplies the central-gap reduction; PR 5287 identifies the 158-site obstruction.
The propagation arguments adapt PR 4877 and its credited predecessors.

For a coloring with site 79 red, consider the two sites immediately to each
side of the center and the two sites at distance two. Each opposite pair
contains a blue site. Reflect the interval 0 through 158 if necessary.
Either both sites immediately to the right (80 and 81) are blue, or 77 and
80 are red. Shift the sites 1 through 158 left by one. The resulting board
has site 78 red. It has either sites 79 and 80 blue, or sites 76 and 79 red.
The original two-blue gap already has the first of these forms. The two
packed finite searches rule out both forms on the common 158-site interval.
-/

-- Geometric adapter for the shared W(3,13) closure roots.
-- Original finite searches and geometric reductions: PRs 5267 and 5642.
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

private def Goal (r : Fin 160 → Bool) :=
  ∃ (b : Bool) (a d : Fin 160), 0 < d.val ∧ a.val + (if b then 2 else 12)*d.val < 160 ∧
    ∀ t : Fin 13, t.val ≤ (if b then 2 else 12) → r (Fin.ofNat 160 (a.val + t.val*d.val)) = b


private def R (o : Nat) (r : Fin 160 → Bool) (x : Nat) : Prop :=
  o ≤ x ∧ x < o + 160 ∧ r (Fin.ofNat 160 (x - o)) = true

private theorem noTriple_of {r : Fin 160 → Bool} (hn : ¬ Goal r) (o : Nat) :
    NoTriple (R o r) := by
  intro a d hd h₀ h₁ h₂
  obtain ⟨ha, _, h₀⟩ := h₀
  obtain ⟨_, _, h₁⟩ := h₁
  obtain ⟨_, he, h₂⟩ := h₂
  apply hn
  have hend : a - o + 2 * d < 160 := by omega
  refine ⟨true, ⟨a - o, by omega⟩, ⟨d, by omega⟩, hd, hend, ?_⟩
  intro t ht
  change t.val ≤ 2 at ht
  change r (Fin.ofNat 160 (a - o + t.val * d)) = true
  rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with hz | hu | ht
  · simpa only [hz, Nat.zero_mul, Nat.add_zero] using h₀
  · simpa only [hu, Nat.one_mul, show a + d - o = a - o + d by omega] using h₁
  · simpa only [ht, show a + 2 * d - o = a - o + 2 * d by omega] using h₂

private theorem red_hits {r : Fin 160 → Bool} (hn : ¬ Goal r) {o a d : Nat}
    (ha : o ≤ a) (hd : 0 < d) (he : a + 12 * d < o + 160) :
    ∃ t ≤ 12, R o r (a + t * d) := by
  apply Classical.byContradiction
  intro h
  apply hn
  have hend : a - o + 12 * d < 160 := by omega
  refine ⟨false, ⟨a - o, by omega⟩, ⟨d, by omega⟩, hd, hend, ?_⟩
  intro t ht
  change t.val ≤ 12 at ht
  change r (Fin.ofNat 160 (a - o + t.val * d)) = false
  cases hv : r (Fin.ofNat 160 (a - o + t.val * d)) with
  | false => rfl
  | true =>
    exfalso
    apply h
    have htd : t.val * d ≤ 12 * d := Nat.mul_le_mul_right d ht
    refine ⟨t.val, ht, by omega, by omega, ?_⟩
    simpa only [show a + t.val * d - o = a - o + t.val * d by omega] using hv

-- The centered 159-site restriction is the observation in PR 5287.
private def Flip159 (S : Nat → Prop) (x : Nat) : Prop := x ≤ 158 ∧ S (158-x)

private theorem flip_noTriple {S : Nat → Prop} (hn : NoTriple S) :
    NoTriple (Flip159 S) := by
  intro a d hd h₀ h₁ h₂
  obtain ⟨_,h₀⟩ := h₀
  obtain ⟨_,h₁⟩ := h₁
  obtain ⟨he,h₂⟩ := h₂
  apply hn (158-(a+2*d)) d hd h₂
  · simpa only [show 158-(a+2*d)+d = 158-(a+d) by omega] using h₁
  · simpa only [show 158-(a+2*d)+2*d = 158-a by omega] using h₀

private theorem flip_lineMeets {S : Nat → Prop} (hh : WindowMeets 159 S) :
    WindowMeets 159 (Flip159 S) := by
  intro a d hd he
  obtain ⟨t,ht,hr⟩ := hh (158-(a+12*d)) d hd (by omega)
  have hmul := Nat.mul_le_mul_right d ht
  refine ⟨12-t, by omega, ?_, ?_⟩
  · rw [Nat.sub_mul]
    omega
  · have heq : 158-(a+(12-t)*d) = 158-(a+12*d)+t*d := by
      rw [Nat.sub_mul]
      omega
    exact heq.symm ▸ hr

private structure NearCase (S : Nat → Prop) : Prop where
  bound : ∀ x, S x → x ≤ 157
  triples : NoTriple S
  meets : WindowMeets 158 S
  center : S 78
  shape : (¬S 79 ∧ ¬S 80) ∨ (S 76 ∧ S 79)

private theorem shiftWindow {T : Nat → Prop} (ht : NoTriple T)
    (hm : WindowMeets 159 T) (hr : T 79)
    (shape : (¬T 80 ∧ ¬T 81) ∨ (T 77 ∧ T 80)) : ∃ S, NearCase S := by
  let S := fun x => x ≤ 157 ∧ T (x+1)
  refine ⟨S, fun _ h => h.1, ?_, ?_, ⟨by decide, hr⟩, ?_⟩
  · intro a d hd h₀ h₁ h₂
    apply ht (a+1) d hd h₀.2
    · simpa only [show a+1+d=(a+d)+1 by omega] using h₁.2
    · simpa only [show a+1+2*d=(a+2*d)+1 by omega] using h₂.2
  · intro a d hd he
    obtain ⟨t, h, hred⟩ := hm (a+1) d hd (by omega)
    have htd := Nat.mul_le_mul_right d h
    exact ⟨t, h, by omega, by simpa only [show a+1+t*d = a+t*d+1 by omega] using hred⟩
  · rcases shape with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · exact Or.inl ⟨fun h => h₁ h.2, fun h => h₂ h.2⟩
    · exact Or.inr ⟨⟨by decide,h₁⟩,⟨by decide,h₂⟩⟩

private theorem windowZero {r : Fin 160 → Bool} (hn : ¬Goal r)
    (ha : r (Fin.ofNat 160 79) = true) : ∃ S, NearCase S := by
  let T := fun x => x ≤ 158 ∧ R 0 r x
  have ht : NoTriple T := fun a d hd h₀ h₁ h₂ => noTriple_of hn 0 a d hd h₀.2 h₁.2 h₂.2
  have hm : WindowMeets 159 T := by
    intro a d hd he
    obtain ⟨t,h,hr⟩ := red_hits hn (o:=0) (a:=a) (by omega) hd (by omega)
    have htd := Nat.mul_le_mul_right d h
    exact ⟨t,h,by omega,hr⟩
  have hc : T 79 := ⟨by decide,by decide,by decide,ha⟩
  have flip := shiftWindow (T:=Flip159 T) (flip_noTriple ht) (flip_lineMeets hm)
    (show Flip159 T 79 from ⟨by decide,hc⟩)
  by_cases h80 : T 80
  · have h78 : ¬T 78 := fun h => ht 78 1 (by decide) h hc h80
    by_cases h77 : T 77
    · exact shiftWindow ht hm hc (Or.inr ⟨h77,h80⟩)
    · exact flip (Or.inl ⟨fun h => h78 h.2, fun h => h77 h.2⟩)
  · by_cases h81 : T 81
    · have h77 : ¬T 77 := fun h => ht 77 2 (by decide) h hc h81
      by_cases h78 : T 78
      · exact flip (Or.inr ⟨⟨by decide,h81⟩,⟨by decide,h78⟩⟩)
      · exact flip (Or.inl ⟨fun h => h78 h.2, fun h => h77 h.2⟩)
    · exact shiftWindow ht hm hc (Or.inl ⟨h80,h81⟩)

-- Added for step Green14.W_3_13.R1.H1.R1.H1: the body of windowZero for an arbitrary 159-site set.
private theorem nearFromT {T : Nat → Prop} (ht : NoTriple T) (hm : WindowMeets 159 T) (hc : T 79) :
    ∃ S, NearCase S := by
  have flip := shiftWindow (T:=Flip159 T) (flip_noTriple ht) (flip_lineMeets hm)
    (show Flip159 T 79 from ⟨by decide,hc⟩)
  by_cases h80 : T 80
  · have h78 : ¬T 78 := fun h => ht 78 1 (by decide) h hc h80
    by_cases h77 : T 77
    · exact shiftWindow ht hm hc (Or.inr ⟨h77,h80⟩)
    · exact flip (Or.inl ⟨fun h => h78 h.2, fun h => h77 h.2⟩)
  · by_cases h81 : T 81
    · have h77 : ¬T 77 := fun h => ht 77 2 (by decide) h hc h81
      by_cases h78 : T 78
      · exact flip (Or.inr ⟨⟨by decide,h81⟩,⟨by decide,h78⟩⟩)
      · exact flip (Or.inl ⟨fun h => h78 h.2, fun h => h77 h.2⟩)
    · exact shiftWindow ht hm hc (Or.inl ⟨h80,h81⟩)

private theorem windowOne {r : Fin 160 → Bool} (hn : ¬Goal r)
    (ha : r (Fin.ofNat 160 78) = true)
    (hb : ∀ i : Fin 160, 78 < i.val → i.val < 81 → r i = false) : ∃ S, NearCase S := by
  let S := fun x => x ≤ 157 ∧ R 0 r x
  refine ⟨S, fun _ h => h.1, ?_, ?_, ⟨by decide,by decide,by decide,ha⟩, Or.inl ⟨?_,?_⟩⟩
  · exact fun a d hd h₀ h₁ h₂ => noTriple_of hn 0 a d hd h₀.2 h₁.2 h₂.2
  · intro a d hd he
    obtain ⟨t,h,hr⟩ := red_hits hn (o:=0) (a:=a) (by omega) hd (by omega)
    have htd := Nat.mul_le_mul_right d h
    exact ⟨t,h,by omega,hr⟩
  · intro h
    have he : r (Fin.ofNat 160 79) = true := h.2.2.2
    rw [hb (Fin.ofNat 160 79) (by decide) (by decide)] at he
    cases he
  · intro h
    have he : r (Fin.ofNat 160 80) = true := h.2.2.2
    rw [hb (Fin.ofNat 160 80) (by decide) (by decide)] at he
    cases he

end Near

private def nearFull : Nat := widen (2^158-1)

private theorem nearSeedA :
    (fromBits 158 0x40000000000000000000 0x3ffffffffffffffffffe7fffffffffffffffffff).1 =
      (mark 78, widen 0x3ffffffffffffffffffe7fffffffffffffffffff) := by decide +kernel

private theorem nearSeedB :
    (fromBits 158 0xd0000000000000000000 0x3ffffffffffffffffffad9ffffffffffffffffff).1 =
      addRed (join (mark 78) (mark 79)) (addRed (mark 78) nearFull 79).2 76 := by decide +kernel

private theorem nearAllowedA : ∀ i : Fin 158, i.val ≠ 79 → i.val ≠ 80 →
    (widen 0x3ffffffffffffffffffe7fffffffffffffffffff).testBit (5*i.val) = true := by
  decide +kernel

private theorem nearAllowedFull : ∀ i : Fin 158, nearFull.testBit (5*i.val) = true := by
  decide +kernel

private theorem commonNearImpossible {S : Nat → Prop} (h : Near.NearCase S)
    (coverA : GapRule 158 78 2)
    (coverB : Cover 158 0xd0000000000000000000 0x3ffffffffffffffffffad9ffffffffffffffffff) : False := by
  have hb (x : Nat) (hx : S x) : x < 158 := by have := h.bound x hx; omega
  have bound (x : Nat) (hx : S x) : x ≤ 160 := by have := hb x hx; omega
  have hit : Hits 158 S := windowHits (by decide) h.meets
  have good := mark_good h.triples h.center (by decide)
  rcases h.shape with ⟨h79, h80⟩ | ⟨h76, h79⟩
  · apply coverA S hb h.triples h.meets h.center
    intro x lo hi
    rcases (show x = 79 ∨ x = 80 by omega) with rfl | rfl
    · exact h79
    · exact h80
  · change Bad (Hits 158) (fromBits 158 _ _).1 at coverB
    rw [nearSeedB] at coverB
    have start (x : Nat) (hx : S x) : nearFull.testBit (5*x) = true :=
      nearAllowedFull ⟨x, hb x hx⟩
    have g1 := join_good good (mark_good h.triples h79 (by decide))
    exact coverB S bound h.triples hit
      (join_good g1 (mark_good h.triples h76 (by decide)))
      (add_safe g1 (add_safe good start h79) h76)

theorem greenNear_of_commonCovers
    (coverA : GapRule 158 78 2)
    (coverB : Cover 158 0xd0000000000000000000
      0x3ffffffffffffffffffad9ffffffffffffffffff) :
    OMA.R_Green14_W_3_13_R1.H1 := by
  intro r j _ hhi hr hb
  change Near.Goal r
  apply Classical.byContradiction
  intro hn
  rcases (show j.val = 0 ∨ j.val = 1 by omega) with hj | hj
  · obtain ⟨S, h⟩ := Near.windowZero hn (by simpa only [hj] using hr)
    exact commonNearImpossible h coverA coverB
  · obtain ⟨S, h⟩ := Near.windowOne hn
      (by simpa only [hj] using hr) (by simpa only [hj] using hb)
    exact commonNearImpossible h coverA coverB

end OMA.GreenH2Windows
namespace OMA.GreenH2Windows

private def FarRed159 (r : Nat → Bool) (x : Nat) : Prop := x < 159 ∧ r x = false

private def FarRed160 (r : Nat → Bool) (x : Nat) : Prop := x < 160 ∧ r x = false

private def FarMono159 (r : Nat → Bool) := ∃ (b : Bool) (a d : Nat),
  0 < d ∧ a + (if b then 12 else 2) * d < 159 ∧
  ∀ t ≤ (if b then 12 else 2), r (a + t*d) = b

private def FarMono160 (r : Nat → Bool) := ∃ (b : Bool) (a d : Nat),
  0 < d ∧ a + (if b then 12 else 2) * d < 160 ∧
  ∀ t ≤ (if b then 12 else 2), r (a + t*d) = b

private theorem farNoTriple159 {r : Nat → Bool} (hmono : ¬ FarMono159 r) :
    NoTriple (FarRed159 r) := by
  intro a d hd h0 h1 h2
  apply hmono
  refine ⟨false, a, d, hd, ?_, ?_⟩
  · exact h2.1
  · intro t ht
    change t ≤ 2 at ht
    rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with ht | ht | ht
    · simpa [ht] using h0.2
    · simpa [ht] using h1.2
    · simpa [ht] using h2.2

private theorem farNoTriple160 {r : Nat → Bool} (hmono : ¬ FarMono160 r) :
    NoTriple (FarRed160 r) := by
  intro a d hd h0 h1 h2
  apply hmono
  refine ⟨false, a, d, hd, ?_, ?_⟩
  · exact h2.1
  · intro t ht
    change t ≤ 2 at ht
    rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with ht | ht | ht
    · simpa [ht] using h0.2
    · simpa [ht] using h1.2
    · simpa [ht] using h2.2

private theorem farLineMeets159 {r : Nat → Bool} (hmono : ¬ FarMono159 r) :
    WindowMeets 159 (FarRed159 r) := by
  intro a d hd hend
  by_contra hn
  apply hmono
  refine ⟨true, a, d, hd, hend, ?_⟩
  intro t ht
  have htd : t*d ≤ 12*d := Nat.mul_le_mul_right d ht
  have hpos : a + t*d < 159 := by omega
  cases hr : r (a+t*d) with
  | false => exact False.elim (hn ⟨t, ht, ⟨hpos, hr⟩⟩)
  | true => rfl

private theorem farLineMeets160 {r : Nat → Bool} (hmono : ¬ FarMono160 r) :
    WindowMeets 160 (FarRed160 r) := by
  intro a d hd hend
  by_contra hn
  apply hmono
  refine ⟨true, a, d, hd, hend, ?_⟩
  intro t ht
  have htd : t*d ≤ 12*d := Nat.mul_le_mul_right d ht
  have hpos : a + t*d < 160 := by omega
  cases hr : r (a+t*d) with
  | false => exact False.elim (hn ⟨t, ht, ⟨hpos, hr⟩⟩)
  | true => rfl

private theorem farPaint160 : paint 161 0x2000000000000000000 (⟨0,0,0,0⟩,0) =
    (mark 73, 1 <<< (5*73)) := by decide +kernel

private theorem farMask160 : ∀ i : Fin 160, i.val ≤ 73 ∨ 85 < i.val →
    (widen 0xffffffffffffffffffc003ffffffffffffffffff).testBit (5*i.val) = true :=
  by decide +kernel

private theorem farNoMono159
    (hcover : GapRule 159 74 8)
    (r : Nat → Bool) (hr : r 74 = false) (hb : ∀ x, 74 < x → x ≤ 82 → r x = true) :
    FarMono159 r := by
  by_contra hmono
  let R := FarRed159 r
  have htriple : NoTriple R := farNoTriple159 hmono
  have hmeets : WindowMeets 159 R := farLineMeets159 hmono
  apply hcover R (fun _ hx => hx.1) htriple hmeets ⟨by decide, hr⟩
  intro x lo hi hx
  have hfalse : r x = false := hx.2
  have htrue := hb x lo hi
  simp [hfalse] at htrue

private theorem farNoMono160
    (hcover : Cover 160 0x2000000000000000000 0xffffffffffffffffffc003ffffffffffffffffff)
    (r : Nat → Bool) (hr : r 73 = false) (hb : ∀ x, 73 < x → x ≤ 85 → r x = true) :
    FarMono160 r := by
  by_contra hmono
  let R := FarRed160 r
  have htriple : NoTriple R := farNoTriple160 hmono
  have hmeets : WindowMeets 160 R := farLineMeets160 hmono
  have hhit : Hits 160 R := windowHits ⟨by omega, by omega⟩ hmeets
  have hmark : Good R (mark 73) := mark_good htriple ⟨by decide, hr⟩ (by decide)
  have hallowed : ∀ x, R x → (widen 0xffffffffffffffffffc003ffffffffffffffffff).testBit (5*x) = true := by
    intro x hx
    have hside : x ≤ 73 ∨ 85 < x := by
      by_cases h : x ≤ 73
      · exact Or.inl h
      · right
        by_contra hgt
        have hle : x ≤ 85 := Nat.le_of_not_gt hgt
        have htrue : r x = true := hb x (by omega) hle
        change x < 160 ∧ r x = false at hx
        rw [htrue] at hx
        cases hx.2
    exact farMask160 ⟨x, hx.1⟩ hside
  have hpaint := farPaint160
  have hclosed : Bad (Hits 160) ((mark 73, widen 0xffffffffffffffffffc003ffffffffffffffffff)) := by
    simpa only [Cover, Closed, fromBits, hpaint] using hcover
  exact hclosed R (by intro x hx; change x < 160 ∧ _ at hx; omega) htriple hhit hmark hallowed

private def FarGoal (r : Fin 160 → Bool) :=
  ∃ (b : Bool) (a d : Fin 160), 0 < d.val ∧
    a.val + (if b then 2 else 12)*d.val < 160 ∧
    ∀ t : Fin 13, t.val ≤ (if b then 2 else 12) → r (Fin.ofNat 160 (a.val+t.val*d.val)) = b

private lemma farShift {width o : Nat} (hw : o+width≤160) (r : Fin 160 → Bool)
    (h : ∃ (b : Bool) (a d : Nat), 0<d ∧ a+(if b then 12 else 2)*d<width ∧
      ∀ t≤(if b then 12 else 2), (!r (Fin.ofNat 160 (o+(a+t*d))))=b) : FarGoal r := by
  obtain ⟨b,a,d,hd,he,hh⟩ := h
  have hlen : (if b then 12 else 2 : Nat) ≥ 1 := by cases b <;> decide
  have hdb := Nat.mul_le_mul_right d hlen
  refine ⟨!b, ⟨o+a, by omega⟩, ⟨d, by omega⟩, hd, ?_, ?_⟩
  · have hend : o+(a+(if b then 12 else 2)*d)<160 := by omega
    cases b <;> simpa [Nat.add_assoc] using hend
  · intro t ht
    cases b <;> simp_all [Nat.add_assoc]

private theorem greenFar_of_roots
    (h159 : GapRule 159 74 8)
    (h160 : Cover 160 0x2000000000000000000 0xffffffffffffffffffc003ffffffffffffffffff) :
    OMA.R_Green14_W_3_13_R1.H3 := by
  intro r j hlo hhi hr hb
  have mid (x : Nat) (hx : x < 160) (hl : 79-j.val < x) (hu : x < 80+j.val) :
      r (Fin.ofNat 160 x) = false := by
    apply hb
    · simpa only [Fin.val_ofNat, Nat.mod_eq_of_lt hx] using hl
    · simpa only [Fin.val_ofNat, Nat.mod_eq_of_lt hx] using hu
  rcases (show j.val = 4 ∨ j.val = 5 ∨ j.val = 6 by omega) with h|h|h
  · apply farShift (width := 159) (o := 1) (by omega)
    exact farNoMono159 h159 (fun x => !r (Fin.ofNat 160 (1+x)))
      (by simpa [h] using hr) (by
        intro x hl hu
        have hmid := mid (1+x) (by omega) (by omega) (by omega)
        simpa [hmid])
  · apply farShift (width := 159) (o := 0) (by omega)
    simpa [FarMono159, Nat.zero_add] using
      (farNoMono159 h159 (fun x => !r (Fin.ofNat 160 x))
        (by simpa [h] using hr) (by
          intro x hl hu
          have hmid := mid x (by omega) (by omega) (by omega)
          simpa [hmid]))
  · apply farShift (width := 160) (o := 0) (by decide)
    simpa [FarMono160, Nat.zero_add] using
      (farNoMono160 h160 (fun x => !r (Fin.ofNat 160 x))
        (by simpa [h] using hr) (by
          intro x hl hu
          have hmid := mid x (by omega) (by omega) (by omega)
          simpa [hmid]))

end OMA.GreenH2Windows

namespace OMA.GreenH2Windows
private def Goal (r : Fin 160 → Bool) :=
  ∃ (b : Bool) (a d : Fin 160), 0 < d.val ∧ a.val + (if b then 2 else 12)*d.val < 160 ∧
    ∀ t : Fin 13, t.val ≤ (if b then 2 else 12) → r (Fin.ofNat 160 (a.val + t.val*d.val)) = b

private def R (o : Nat) (r : Fin 160 → Bool) (x : Nat) : Prop :=
  o ≤ x ∧ x < o + 160 ∧ r (Fin.ofNat 160 (x - o)) = true

private theorem noTriple_of {r : Fin 160 → Bool} (hn : ¬ Goal r) (o : Nat) :
    NoTriple (R o r) := by
  intro a d hd h₀ h₁ h₂
  obtain ⟨ha, _, h₀⟩ := h₀
  obtain ⟨_, _, h₁⟩ := h₁
  obtain ⟨_, he, h₂⟩ := h₂
  apply hn
  have hend : a - o + 2 * d < 160 := by omega
  refine ⟨true, ⟨a - o, by omega⟩, ⟨d, by omega⟩, hd, hend, ?_⟩
  intro t ht
  change t.val ≤ 2 at ht
  change r (Fin.ofNat 160 (a - o + t.val * d)) = true
  rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with hz | hu | ht
  · simpa only [hz, Nat.zero_mul, Nat.add_zero] using h₀
  · simpa only [hu, Nat.one_mul, show a + d - o = a - o + d by omega] using h₁
  · simpa only [ht, show a + 2 * d - o = a - o + 2 * d by omega] using h₂

private theorem red_hits {r : Fin 160 → Bool} (hn : ¬ Goal r) {o a d : Nat}
    (ha : o ≤ a) (hd : 0 < d) (he : a + 12 * d < o + 160) :
    ∃ t ≤ 12, R o r (a + t * d) := by
  apply Classical.byContradiction
  intro h
  apply hn
  have hend : a - o + 12 * d < 160 := by omega
  refine ⟨false, ⟨a - o, by omega⟩, ⟨d, by omega⟩, hd, hend, ?_⟩
  intro t ht
  change t.val ≤ 12 at ht
  change r (Fin.ofNat 160 (a - o + t.val * d)) = false
  cases hv : r (Fin.ofNat 160 (a - o + t.val * d)) with
  | false => rfl
  | true =>
    exfalso
    apply h
    have htd : t.val * d ≤ 12 * d := Nat.mul_le_mul_right d ht
    refine ⟨t.val, ht, by omega, by omega, ?_⟩
    simpa only [show a + t.val * d - o = a - o + t.val * d by omega] using hv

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

private def mirror (n : Nat) (S : Nat → Prop) (x : Nat) := x<n ∧ S (n-1-x)

private theorem mirror_window {n : Nat} {S : Nat → Prop} (h : Window n S) : Window n (mirror n S) := by
  refine ⟨fun _ hx => hx.1, ?_, ?_⟩
  · intro a d hd h₀ h₁ h₂
    apply h.triples (n-1-(a+2*d)) d hd h₂.2
    · simpa only [show n-1-(a+2*d)+d=n-1-(a+d) by have := h₂.1; omega] using h₁.2
    · simpa only [show n-1-(a+2*d)+2*d=n-1-a by have := h₂.1; omega] using h₀.2
  · intro a d hd he
    obtain ⟨t,ht,hs⟩ := h.meets (n-1-(a+12*d)) d hd (by omega)
    have hmul := Nat.mul_le_mul_right d ht
    refine ⟨12-t,by omega, ?_, ?_⟩
    · rw [Nat.sub_mul]; omega
    · simpa only [show n-1-(a+(12-t)*d)=n-1-(a+12*d)+t*d by rw [Nat.sub_mul]; omega] using hs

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

private theorem orient {n p q : Nat} {S : Nat → Prop} (h : Window n S)
    (hc : p+q+1=n) (enough : 13≤p) (hpq : p<q)
    (hp : S p) (hq : S q) (blue : ∀ x, p<x → x<q → ¬S x) :
    ∃ u, 1≤u ∧ u≤13 ∧ ∃ T, Arrangement n p q u T := by
  obtain ⟨k,hk,hS⟩ := h.meets (p-13) 1 (by decide) (by omega)
  let P := fun u => 0<u ∧ (S (p-u) ∨ S (q+u))
  have ex : P (13-k) := ⟨by omega,Or.inl (by
    simpa only [Nat.mul_one, show p-13+k=p-(13-k) by omega] using hS)⟩
  obtain ⟨u,hu,huP,hmin⟩ := least (P:=P) (13-k) ex
  obtain ⟨positive, side⟩ := huP
  have near (t : Nat) (ht : 0<t) (ht' : t<u) : ¬S (p-t) ∧ ¬S (q+t) :=
    ⟨fun a => hmin t ht' ⟨ht, Or.inl a⟩, fun a => hmin t ht' ⟨ht,Or.inr a⟩⟩
  refine ⟨u,by omega,by omega,?_⟩
  rcases side with hl|hr
  · exact ⟨S,h,hp,hq,blue,fun _ => hl,near⟩
  · refine ⟨mirror n S,mirror_window h,?_,?_,?_,?_,?_⟩
    · exact ⟨by omega, (show n-1-p=q by omega) ▸ hq⟩
    · exact ⟨by omega, (show n-1-q=p by omega) ▸ hp⟩
    · intro a h₁ h₂ hm
      exact blue (n-1-a) (by omega) (by omega) hm.2
    · intro _
      exact ⟨by omega, (show n-1-(p-u)=q+u by omega) ▸ hr⟩
    · intro t ht hlt
      obtain ⟨nl,nr⟩ := near t ht hlt
      exact ⟨fun a => nr ((show n-1-(p-t)=q+t by omega) ▸ a.2),
        fun a => nl ((show n-1-(q+t)=p-t by omega) ▸ a.2)⟩

private theorem original_window {r : Fin 160 → Bool} (hn : ¬ Goal r) : Window 160 (R 0 r) := by
  exact ⟨fun x hx => by have := hx.2.1; omega, noTriple_of hn 0,
    fun a d hd he => red_hits hn (by omega) hd (by omega)⟩

private theorem cases_for {r : Fin 160 → Bool} {j : Fin 7} (hn : ¬ Goal r)
    (hlo : 2≤j.val) (hhi : j.val≤3)
    (hr : r (Fin.ofNat 160 (79-j.val))=true)
    (hb : ∀ i : Fin 160, (79 - j.val < i.val) → (i.val < 80 + j.val) → r i=false) :
    (∃ g u T, 5≤g ∧ g≤9 ∧ 1≤u ∧ u≤13 ∧ Arrangement (165-g) (82-g) 82 u T) ∨
    (∃ g T, 10≤g ∧ g≤13 ∧ Arrangement 159 76 (76+g) 0 T) := by
  let S := R 0 r
  let x := 79-j.val
  have hx : 76≤x ∧ x≤77 := by dsimp [x]; omega
  have win : Window 160 S := original_window hn
  have base : S x := ⟨by omega,by omega,by simpa [S,x] using hr⟩
  obtain ⟨k,hk,hS⟩ := win.meets (x+1) 1 (by decide) (by omega)
  let P := fun g => 0<g ∧ S (x+g)
  have e : P (1+k) := ⟨by omega,by simpa [Nat.add_assoc] using hS⟩
  obtain ⟨g,hg,⟨hgpos,hred⟩,minimal⟩ := least (P:=P) (1+k) e
  have gap : 2*j.val<g := by
    apply Classical.byContradiction
    intro h
    let i := Fin.ofNat 160 (x+g)
    have hi : i.val=x+g := by dsimp [i]; exact Nat.mod_eq_of_lt (by omega)
    have eq := hb i (by rw [hi]; dsimp [x] at *; omega) (by rw [hi]; dsimp [x] at *; omega)
    have red : r i=true := by simpa [S,R,i] using hred.2.2
    simp [eq] at red
  have noMid (a : Nat) (ha : x<a) (hb : a<x+g) : ¬S a := by
    intro h
    exact minimal (a-x) (by omega) ⟨by omega, by simpa only [show x+(a-x)=a by omega] using h⟩
  by_cases small : g≤9
  · left
    let p := 82-g
    let n := 165-g
    let off := x-p
    let T := slice n off S
    have hp : 13≤p ∧ p<82 := by dsimp [p]; omega
    have shifted : off+p=x := by dsimp [off,p,x] at *; omega
    have sum : off+82=x+g := by dsimp [off,p,x] at *; omega
    have length : off+n≤160 := by dsimp [off,n,p,x] at *; omega
    have hh : Window n T := slice_window win length
    have r₁ : T p := ⟨by dsimp [n,p]; omega,by simpa only [shifted] using base⟩
    have r₂ : T 82 := ⟨by dsimp [n]; omega,by simpa only [sum] using hred⟩
    have blue (a : Nat) (aa : p<a) (ab : a<82) : ¬T a :=
      fun ha => noMid (off+a) (by omega) (by omega) ha.2
    obtain ⟨u,h₁,h₂,U,hU⟩ := orient hh (by dsimp [n,p]; omega) hp.1 hp.2 r₁ r₂ blue
    exact ⟨g,u,U,by omega,small,h₁,h₂,hU⟩
  · right
    let off := x-76
    let T := slice 159 off S
    have h₁ : off+76=x := by dsimp [off]; omega
    have h₂ : off+(76+g)=x+g := by omega
    refine ⟨g,T,by omega,by omega,slice_window win (by dsimp [off]; omega),?_,?_,?_,?_,?_⟩
    · exact ⟨by decide, by simpa only [h₁] using base⟩
    · exact ⟨by omega, by simpa only [h₂] using hred⟩
    · intro a aa ab ha
      exact noMid (off+a) (by omega) (by omega) ha.2
    · omega
    · intro t _ ht; omega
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

private theorem g5u1 (c212 : Cover 160 0x430000000000000000000 0xfffffffffffffffffe7c36bfffffffffffffffff) {S} (h : Arrangement 160 77 82 1 S) : False :=
  checked 0xfffffffffffffffffffc3fffffffffffffffffff h c212 (by decide) (by decide +kernel) (by decide +kernel)

private theorem g5u10 (c213 : Cover 160 0x420080000000000000000 0xfffffffffffffffdf004200ffdefffffffffffff) {S} (h : Arrangement 160 77 82 10 S) : False :=
  checked 0xfffffffffffffffff004200fffffffffffffffff h c213 (by decide) (by decide +kernel) (by decide +kernel)

private theorem g5u11 (c214 : Cover 160 0x420040000000000000000 0xfffffffffffffffbe0042007ff7bffffffffffff) {S} (h : Arrangement 160 77 82 11 S) : False :=
  checked 0xffffffffffffffffe0042007ffffffffffffffff h c214 (by decide) (by decide +kernel) (by decide +kernel)

private theorem g5u12 (c215 : Cover 160 0x420020000000000000000 0xfffffffffffffff7c0042003ffdeffffffffffff) {S} (h : Arrangement 160 77 82 12 S) : False :=
  checked 0xffffffffffffffffc0042003ffffffffffffffff h c215 (by decide) (by decide +kernel) (by decide +kernel)

private theorem g5u13 (c216 : Cover 160 0x420010000000000000000 0xffffffffffffffef80042001fff7bfffffffffff) {S} (h : Arrangement 160 77 82 13 S) : False :=
  checked 0xffffffffffffffff80042001ffffffffffffffff h c216 (by decide) (by decide +kernel) (by decide +kernel)

private theorem g5u2 (c237 : Cover 160 0x428000000000000000000 0xfffffffffffffffffd742cefffffffffffffffff) {S} (h : Arrangement 160 77 82 2 S) : False :=
  checked 0xfffffffffffffffffff42fffffffffffffffffff h c237 (by decide) (by decide +kernel) (by decide +kernel)

private theorem g5u3 (c240 : Cover 160 0x424000000000000000000 0xfffffffffffffffffb64267bffffffffffffffff) {S} (h : Arrangement 160 77 82 3 S) : False :=
  checked 0xffffffffffffffffffe427ffffffffffffffffff h c240 (by decide) (by decide +kernel) (by decide +kernel)

private theorem g5u4 (c244 : Cover 160 0x422000000000000000000 0xfffffffffffffffff74422deffffffffffffffff) {S} (h : Arrangement 160 77 82 4 S) : False :=
  checked 0xffffffffffffffffffc423ffffffffffffffffff h c244 (by decide) (by decide +kernel) (by decide +kernel)

private theorem g5u6 (c248 : Cover 160 0x420800000000000000000 0xffffffffffffffffdf0420fdefffffffffffffff) {S} (h : Arrangement 160 77 82 6 S) : False :=
  checked 0xffffffffffffffffff0420ffffffffffffffffff h c248 (by decide) (by decide +kernel) (by decide +kernel)

private theorem g5u7 (c252 : Cover 160 0x420400000000000000000 0xffffffffffffffffbe04207f7bffffffffffffff) {S} (h : Arrangement 160 77 82 7 S) : False :=
  checked 0xfffffffffffffffffe04207fffffffffffffffff h c252 (by decide) (by decide +kernel) (by decide +kernel)

private theorem g5u8 (c255 : Cover 160 0x420200000000000000000 0xffffffffffffffff7c04203fdeffffffffffffff) {S} (h : Arrangement 160 77 82 8 S) : False :=
  checked 0xfffffffffffffffffc04203fffffffffffffffff h c255 (by decide) (by decide +kernel) (by decide +kernel)

private theorem g5u9 (c256 : Cover 160 0x420100000000000000000 0xfffffffffffffffef804201ff7bfffffffffffff) {S} (h : Arrangement 160 77 82 9 S) : False :=
  checked 0xfffffffffffffffff804201fffffffffffffffff h c256 (by decide) (by decide +kernel) (by decide +kernel)

private theorem g6u1 (c272 : Cover 159 0x418000000000000000000 0x7ffffffffffffffffcfc1bafffffffffffffffff) {S} (h : Arrangement 159 76 82 1 S) : False :=
  checked 0x7ffffffffffffffffffc1fffffffffffffffffff h c272 (by decide) (by decide +kernel) (by decide +kernel)

private theorem g6u10 (c273 : Cover 159 0x410040000000000000000 0x7ffffffffffffffbf0041007fefbffffffffffff) {S} (h : Arrangement 159 76 82 10 S) : False :=
  checked 0x7ffffffffffffffff0041007ffffffffffffffff h c273 (by decide) (by decide +kernel) (by decide +kernel)

private theorem g6u11 (c274 : Cover 159 0x410020000000000000000 0x7ffffffffffffff7e0041003ffbeffffffffffff) {S} (h : Arrangement 159 76 82 11 S) : False :=
  checked 0x7fffffffffffffffe0041003ffffffffffffffff h c274 (by decide) (by decide +kernel) (by decide +kernel)

private theorem g6u12 (c275 : Cover 159 0x410010000000000000000 0x7fffffffffffffefc0041001ffefbfffffffffff) {S} (h : Arrangement 159 76 82 12 S) : False :=
  checked 0x7fffffffffffffffc0041001ffffffffffffffff h c275 (by decide) (by decide +kernel) (by decide +kernel)

private theorem g6u13 (c276 : Cover 159 0x410008000000000000000 0x7fffffffffffffdf80041000fffbefffffffffff) {S} (h : Arrangement 159 76 82 13 S) : False :=
  checked 0x7fffffffffffffff80041000ffffffffffffffff h c276 (by decide) (by decide +kernel) (by decide +kernel)

private theorem g6u2 (c285 : Cover 159 0x414000000000000000000 0x7ffffffffffffffffaf416bbffffffffffffffff) {S} (h : Arrangement 159 76 82 2 S) : False :=
  checked 0x7ffffffffffffffffff417ffffffffffffffffff h c285 (by decide) (by decide +kernel) (by decide +kernel)

private theorem g6u3 (c291 : Cover 159 0x412000000000000000000 0x7ffffffffffffffff6e413beffffffffffffffff) {S} (h : Arrangement 159 76 82 3 S) : False :=
  checked 0x7fffffffffffffffffe413ffffffffffffffffff h c291 (by decide) (by decide +kernel) (by decide +kernel)

private theorem g6u4 (c296 : Cover 159 0x411000000000000000000 0x7fffffffffffffffeec411afbfffffffffffffff) {S} (h : Arrangement 159 76 82 4 S) : False :=
  checked 0x7fffffffffffffffffc411ffffffffffffffffff h c296 (by decide) (by decide +kernel) (by decide +kernel)

private theorem g6u5 (c300 : Cover 159 0x410800000000000000000 0x7fffffffffffffffde8410bbefffffffffffffff) {S} (h : Arrangement 159 76 82 5 S) : False :=
  checked 0x7fffffffffffffffff8410ffffffffffffffffff h c300 (by decide) (by decide +kernel) (by decide +kernel)

private theorem g6u7 (c304 : Cover 159 0x410200000000000000000 0x7fffffffffffffff7e04103fbeffffffffffffff) {S} (h : Arrangement 159 76 82 7 S) : False :=
  checked 0x7ffffffffffffffffe04103fffffffffffffffff h c304 (by decide) (by decide +kernel) (by decide +kernel)

private theorem g6u8 (c305 : Cover 159 0x410100000000000000000 0x7ffffffffffffffefc04101fefbfffffffffffff) {S} (h : Arrangement 159 76 82 8 S) : False :=
  checked 0x7ffffffffffffffffc04101fffffffffffffffff h c305 (by decide) (by decide +kernel) (by decide +kernel)

private theorem g6u9 (c306 : Cover 159 0x410080000000000000000 0x7ffffffffffffffdf804100ffbefffffffffffff) {S} (h : Arrangement 159 76 82 9 S) : False :=
  checked 0x7ffffffffffffffff804100fffffffffffffffff h c306 (by decide) (by decide +kernel) (by decide +kernel)

private theorem g7u1 (c327 : Cover 158 0x40c000000000000000000 0x3ffffffffffffffff9fc0debffffffffffffffff) {S} (h : Arrangement 158 75 82 1 S) : False :=
  checked 0x3ffffffffffffffffffc0fffffffffffffffffff h c327 (by decide) (by decide +kernel) (by decide +kernel)

private theorem g7u10 (c330 : Cover 158 0x408020000000000000000 0x3ffffffffffffff7f0040803ff7effffffffffff) {S} (h : Arrangement 158 75 82 10 S) : False :=
  checked 0x3ffffffffffffffff0040803ffffffffffffffff h c330 (by decide) (by decide +kernel) (by decide +kernel)

private theorem g7u11 (c331 : Cover 158 0x408010000000000000000 0x3fffffffffffffefe0040801ffdfbfffffffffff) {S} (h : Arrangement 158 75 82 11 S) : False :=
  checked 0x3fffffffffffffffe0040801ffffffffffffffff h c331 (by decide) (by decide +kernel) (by decide +kernel)

private theorem g7u12 (c332 : Cover 158 0x408008000000000000000 0x3fffffffffffffdfc0040800fff7efffffffffff) {S} (h : Arrangement 158 75 82 12 S) : False :=
  checked 0x3fffffffffffffffc0040800ffffffffffffffff h c332 (by decide) (by decide +kernel) (by decide +kernel)

private theorem g7u13 (c333 : Cover 158 0x408004000000000000000 0x3fffffffffffffbf800408007ffdfbffffffffff) {S} (h : Arrangement 158 75 82 13 S) : False :=
  checked 0x3fffffffffffffff800408007fffffffffffffff h c333 (by decide) (by decide +kernel) (by decide +kernel)

private theorem g7u2 (c342 : Cover 158 0x40a000000000000000000 0x3ffffffffffffffff5f40b6effffffffffffffff) {S} (h : Arrangement 158 75 82 2 S) : False :=
  checked 0x3ffffffffffffffffff40bffffffffffffffffff h c342 (by decide) (by decide +kernel) (by decide +kernel)

private theorem g7u3 (c347 : Cover 158 0x409000000000000000000 0x3fffffffffffffffede409cfbfffffffffffffff) {S} (h : Arrangement 158 75 82 3 S) : False :=
  checked 0x3fffffffffffffffffe409ffffffffffffffffff h c347 (by decide) (by decide +kernel) (by decide +kernel)

private theorem g7u4 (c354 : Cover 158 0x408800000000000000000 0x3fffffffffffffffddc408e7efffffffffffffff) {S} (h : Arrangement 158 75 82 4 S) : False :=
  checked 0x3fffffffffffffffffc408ffffffffffffffffff h c354 (by decide) (by decide +kernel) (by decide +kernel)

private theorem g7u5 (c357 : Cover 158 0x408400000000000000000 0x3fffffffffffffffbd84086dfbffffffffffffff) {S} (h : Arrangement 158 75 82 5 S) : False :=
  checked 0x3fffffffffffffffff84087fffffffffffffffff h c357 (by decide) (by decide +kernel) (by decide +kernel)

private theorem g7u6 (c359 : Cover 158 0x408200000000000000000 0x3fffffffffffffff7d04082f7effffffffffffff) {S} (h : Arrangement 158 75 82 6 S) : False :=
  checked 0x3fffffffffffffffff04083fffffffffffffffff h c359 (by decide) (by decide +kernel) (by decide +kernel)

private theorem g7u8 (c362 : Cover 158 0x408080000000000000000 0x3ffffffffffffffdfc04080ff7efffffffffffff) {S} (h : Arrangement 158 75 82 8 S) : False :=
  checked 0x3ffffffffffffffffc04080fffffffffffffffff h c362 (by decide) (by decide +kernel) (by decide +kernel)

private theorem g7u9 (c365 : Cover 158 0x408040000000000000000 0x3ffffffffffffffbf8040807fdfbffffffffffff) {S} (h : Arrangement 158 75 82 9 S) : False :=
  checked 0x3ffffffffffffffff8040807ffffffffffffffff h c365 (by decide) (by decide +kernel) (by decide +kernel)

private theorem g8u1 (c376 : Cover 157 0x406000000000000000000 0x1ffffffffffffffff3fc06faffffffffffffffff) {S} (h : Arrangement 157 74 82 1 S) : False :=
  checked 0x1ffffffffffffffffffc07ffffffffffffffffff h c376 (by decide) (by decide +kernel) (by decide +kernel)

private theorem g8u10 (c377 : Cover 157 0x404010000000000000000 0x1fffffffffffffeff0040401ffbfbfffffffffff) {S} (h : Arrangement 157 74 82 10 S) : False :=
  checked 0x1ffffffffffffffff0040401ffffffffffffffff h c377 (by decide) (by decide +kernel) (by decide +kernel)

private theorem g8u11 (c378 : Cover 157 0x404008000000000000000 0x1fffffffffffffdfe0040400ffefefffffffffff) {S} (h : Arrangement 157 74 82 11 S) : False :=
  checked 0x1fffffffffffffffe0040400ffffffffffffffff h c378 (by decide) (by decide +kernel) (by decide +kernel)

private theorem g8u12 (c379 : Cover 157 0x404004000000000000000 0x1fffffffffffffbfc00404007ffbfbffffffffff) {S} (h : Arrangement 157 74 82 12 S) : False :=
  checked 0x1fffffffffffffffc00404007fffffffffffffff h c379 (by decide) (by decide +kernel) (by decide +kernel)

private theorem g8u13 (c380 : Cover 157 0x404002000000000000000 0x1fffffffffffff7f800404003ffefeffffffffff) {S} (h : Arrangement 157 74 82 13 S) : False :=
  checked 0x1fffffffffffffff800404003fffffffffffffff h c380 (by decide) (by decide +kernel) (by decide +kernel)

private theorem g8u2 (c389 : Cover 157 0x405000000000000000000 0x1fffffffffffffffebf405bbbfffffffffffffff) {S} (h : Arrangement 157 74 82 2 S) : False :=
  checked 0x1ffffffffffffffffff405ffffffffffffffffff h c389 (by decide) (by decide +kernel) (by decide +kernel)

private theorem g8u3 (c392 : Cover 157 0x404800000000000000000 0x1fffffffffffffffdbe404ebefffffffffffffff) {S} (h : Arrangement 157 74 82 3 S) : False :=
  checked 0x1fffffffffffffffffe404ffffffffffffffffff h c392 (by decide) (by decide +kernel) (by decide +kernel)

private theorem g8u4 (c395 : Cover 157 0x404400000000000000000 0x1fffffffffffffffbbc4047bfbffffffffffffff) {S} (h : Arrangement 157 74 82 4 S) : False :=
  checked 0x1fffffffffffffffffc4047fffffffffffffffff h c395 (by decide) (by decide +kernel) (by decide +kernel)

private theorem g8u5 (c398 : Cover 157 0x404200000000000000000 0x1fffffffffffffff7b84043afeffffffffffffff) {S} (h : Arrangement 157 74 82 5 S) : False :=
  checked 0x1fffffffffffffffff84043fffffffffffffffff h c398 (by decide) (by decide +kernel) (by decide +kernel)

private theorem g8u6 (c399 : Cover 157 0x404100000000000000000 0x1ffffffffffffffefb04041bbfbfffffffffffff) {S} (h : Arrangement 157 74 82 6 S) : False :=
  checked 0x1fffffffffffffffff04041fffffffffffffffff h c399 (by decide) (by decide +kernel) (by decide +kernel)

private theorem g8u7 (c400 : Cover 157 0x404080000000000000000 0x1ffffffffffffffdfa04040befefffffffffffff) {S} (h : Arrangement 157 74 82 7 S) : False :=
  checked 0x1ffffffffffffffffe04040fffffffffffffffff h c400 (by decide) (by decide +kernel) (by decide +kernel)

private theorem g8u9 (c401 : Cover 157 0x404020000000000000000 0x1ffffffffffffff7f8040403fefeffffffffffff) {S} (h : Arrangement 157 74 82 9 S) : False :=
  checked 0x1ffffffffffffffff8040403ffffffffffffffff h c401 (by decide) (by decide +kernel) (by decide +kernel)

private theorem g9u1 (c413 : Cover 156 0x403000000000000000000 0xfffffffffffffffe7fc037ebfffffffffffffff) {S} (h : Arrangement 156 73 82 1 S) : False :=
  checked 0xffffffffffffffffffc03ffffffffffffffffff h c413 (by decide) (by decide +kernel) (by decide +kernel)

private theorem g9u10 (c414 : Cover 156 0x402008000000000000000 0xfffffffffffffdff0040200ffdfefffffffffff) {S} (h : Arrangement 156 73 82 10 S) : False :=
  checked 0xffffffffffffffff0040200ffffffffffffffff h c414 (by decide) (by decide +kernel) (by decide +kernel)

private theorem g9u11 (c415 : Cover 156 0x402004000000000000000 0xfffffffffffffbfe00402007ff7fbffffffffff) {S} (h : Arrangement 156 73 82 11 S) : False :=
  checked 0xfffffffffffffffe00402007fffffffffffffff h c415 (by decide) (by decide +kernel) (by decide +kernel)

private theorem g9u12 (c416 : Cover 156 0x402002000000000000000 0xfffffffffffff7fc00402003ffdfeffffffffff) {S} (h : Arrangement 156 73 82 12 S) : False :=
  checked 0xfffffffffffffffc00402003fffffffffffffff h c416 (by decide) (by decide +kernel) (by decide +kernel)

private theorem g9u13 (c417 : Cover 156 0x402001000000000000000 0xffffffffffffeff800402001fff7fbfffffffff) {S} (h : Arrangement 156 73 82 13 S) : False :=
  checked 0xfffffffffffffff800402001fffffffffffffff h c417 (by decide) (by decide +kernel) (by decide +kernel)

private theorem g9u2 (c427 : Cover 156 0x402800000000000000000 0xfffffffffffffffd7f402deefffffffffffffff) {S} (h : Arrangement 156 73 82 2 S) : False :=
  checked 0xffffffffffffffffff402ffffffffffffffffff h c427 (by decide) (by decide +kernel) (by decide +kernel)

private theorem g9u3 (c431 : Cover 156 0x402400000000000000000 0xfffffffffffffffb7e40276fbffffffffffffff) {S} (h : Arrangement 156 73 82 3 S) : False :=
  checked 0xfffffffffffffffffe4027fffffffffffffffff h c431 (by decide) (by decide +kernel) (by decide +kernel)

private theorem g9u4 (c434 : Cover 156 0x402200000000000000000 0xfffffffffffffff77c4023cfeffffffffffffff) {S} (h : Arrangement 156 73 82 4 S) : False :=
  checked 0xfffffffffffffffffc4023fffffffffffffffff h c434 (by decide) (by decide +kernel) (by decide +kernel)

private theorem g9u5 (c438 : Cover 156 0x402100000000000000000 0xffffffffffffffef784021e7fbfffffffffffff) {S} (h : Arrangement 156 73 82 5 S) : False :=
  checked 0xfffffffffffffffff84021fffffffffffffffff h c438 (by decide) (by decide +kernel) (by decide +kernel)

private theorem g9u6 (c441 : Cover 156 0x402080000000000000000 0xffffffffffffffdf704020edfefffffffffffff) {S} (h : Arrangement 156 73 82 6 S) : False :=
  checked 0xfffffffffffffffff04020fffffffffffffffff h c441 (by decide) (by decide +kernel) (by decide +kernel)

private theorem g9u7 (c443 : Cover 156 0x402040000000000000000 0xffffffffffffffbf6040206f7fbffffffffffff) {S} (h : Arrangement 156 73 82 7 S) : False :=
  checked 0xffffffffffffffffe040207ffffffffffffffff h c443 (by decide) (by decide +kernel) (by decide +kernel)

private theorem g9u8 (c444 : Cover 156 0x402020000000000000000 0xffffffffffffff7f4040202fdfeffffffffffff) {S} (h : Arrangement 156 73 82 8 S) : False :=
  checked 0xffffffffffffffffc040203ffffffffffffffff h c444 (by decide) (by decide +kernel) (by decide +kernel)

private theorem noSmall (c212 : Cover 160 0x430000000000000000000 0xfffffffffffffffffe7c36bfffffffffffffffff) (c213 : Cover 160 0x420080000000000000000 0xfffffffffffffffdf004200ffdefffffffffffff) (c214 : Cover 160 0x420040000000000000000 0xfffffffffffffffbe0042007ff7bffffffffffff) (c215 : Cover 160 0x420020000000000000000 0xfffffffffffffff7c0042003ffdeffffffffffff) (c216 : Cover 160 0x420010000000000000000 0xffffffffffffffef80042001fff7bfffffffffff) (c237 : Cover 160 0x428000000000000000000 0xfffffffffffffffffd742cefffffffffffffffff) (c240 : Cover 160 0x424000000000000000000 0xfffffffffffffffffb64267bffffffffffffffff) (c244 : Cover 160 0x422000000000000000000 0xfffffffffffffffff74422deffffffffffffffff) (c248 : Cover 160 0x420800000000000000000 0xffffffffffffffffdf0420fdefffffffffffffff) (c252 : Cover 160 0x420400000000000000000 0xffffffffffffffffbe04207f7bffffffffffffff) (c255 : Cover 160 0x420200000000000000000 0xffffffffffffffff7c04203fdeffffffffffffff) (c256 : Cover 160 0x420100000000000000000 0xfffffffffffffffef804201ff7bfffffffffffff) (c272 : Cover 159 0x418000000000000000000 0x7ffffffffffffffffcfc1bafffffffffffffffff) (c273 : Cover 159 0x410040000000000000000 0x7ffffffffffffffbf0041007fefbffffffffffff) (c274 : Cover 159 0x410020000000000000000 0x7ffffffffffffff7e0041003ffbeffffffffffff) (c275 : Cover 159 0x410010000000000000000 0x7fffffffffffffefc0041001ffefbfffffffffff) (c276 : Cover 159 0x410008000000000000000 0x7fffffffffffffdf80041000fffbefffffffffff) (c285 : Cover 159 0x414000000000000000000 0x7ffffffffffffffffaf416bbffffffffffffffff) (c291 : Cover 159 0x412000000000000000000 0x7ffffffffffffffff6e413beffffffffffffffff) (c296 : Cover 159 0x411000000000000000000 0x7fffffffffffffffeec411afbfffffffffffffff) (c300 : Cover 159 0x410800000000000000000 0x7fffffffffffffffde8410bbefffffffffffffff) (c304 : Cover 159 0x410200000000000000000 0x7fffffffffffffff7e04103fbeffffffffffffff) (c305 : Cover 159 0x410100000000000000000 0x7ffffffffffffffefc04101fefbfffffffffffff) (c306 : Cover 159 0x410080000000000000000 0x7ffffffffffffffdf804100ffbefffffffffffff) (c327 : Cover 158 0x40c000000000000000000 0x3ffffffffffffffff9fc0debffffffffffffffff) (c330 : Cover 158 0x408020000000000000000 0x3ffffffffffffff7f0040803ff7effffffffffff) (c331 : Cover 158 0x408010000000000000000 0x3fffffffffffffefe0040801ffdfbfffffffffff) (c332 : Cover 158 0x408008000000000000000 0x3fffffffffffffdfc0040800fff7efffffffffff) (c333 : Cover 158 0x408004000000000000000 0x3fffffffffffffbf800408007ffdfbffffffffff) (c342 : Cover 158 0x40a000000000000000000 0x3ffffffffffffffff5f40b6effffffffffffffff) (c347 : Cover 158 0x409000000000000000000 0x3fffffffffffffffede409cfbfffffffffffffff) (c354 : Cover 158 0x408800000000000000000 0x3fffffffffffffffddc408e7efffffffffffffff) (c357 : Cover 158 0x408400000000000000000 0x3fffffffffffffffbd84086dfbffffffffffffff) (c359 : Cover 158 0x408200000000000000000 0x3fffffffffffffff7d04082f7effffffffffffff) (c362 : Cover 158 0x408080000000000000000 0x3ffffffffffffffdfc04080ff7efffffffffffff) (c365 : Cover 158 0x408040000000000000000 0x3ffffffffffffffbf8040807fdfbffffffffffff) (c376 : Cover 157 0x406000000000000000000 0x1ffffffffffffffff3fc06faffffffffffffffff) (c377 : Cover 157 0x404010000000000000000 0x1fffffffffffffeff0040401ffbfbfffffffffff) (c378 : Cover 157 0x404008000000000000000 0x1fffffffffffffdfe0040400ffefefffffffffff) (c379 : Cover 157 0x404004000000000000000 0x1fffffffffffffbfc00404007ffbfbffffffffff) (c380 : Cover 157 0x404002000000000000000 0x1fffffffffffff7f800404003ffefeffffffffff) (c389 : Cover 157 0x405000000000000000000 0x1fffffffffffffffebf405bbbfffffffffffffff) (c392 : Cover 157 0x404800000000000000000 0x1fffffffffffffffdbe404ebefffffffffffffff) (c395 : Cover 157 0x404400000000000000000 0x1fffffffffffffffbbc4047bfbffffffffffffff) (c398 : Cover 157 0x404200000000000000000 0x1fffffffffffffff7b84043afeffffffffffffff) (c399 : Cover 157 0x404100000000000000000 0x1ffffffffffffffefb04041bbfbfffffffffffff) (c400 : Cover 157 0x404080000000000000000 0x1ffffffffffffffdfa04040befefffffffffffff) (c401 : Cover 157 0x404020000000000000000 0x1ffffffffffffff7f8040403fefeffffffffffff) (c413 : Cover 156 0x403000000000000000000 0xfffffffffffffffe7fc037ebfffffffffffffff) (c414 : Cover 156 0x402008000000000000000 0xfffffffffffffdff0040200ffdfefffffffffff) (c415 : Cover 156 0x402004000000000000000 0xfffffffffffffbfe00402007ff7fbffffffffff) (c416 : Cover 156 0x402002000000000000000 0xfffffffffffff7fc00402003ffdfeffffffffff) (c417 : Cover 156 0x402001000000000000000 0xffffffffffffeff800402001fff7fbfffffffff) (c427 : Cover 156 0x402800000000000000000 0xfffffffffffffffd7f402deefffffffffffffff) (c431 : Cover 156 0x402400000000000000000 0xfffffffffffffffb7e40276fbffffffffffffff) (c434 : Cover 156 0x402200000000000000000 0xfffffffffffffff77c4023cfeffffffffffffff) (c438 : Cover 156 0x402100000000000000000 0xffffffffffffffef784021e7fbfffffffffffff) (c441 : Cover 156 0x402080000000000000000 0xffffffffffffffdf704020edfefffffffffffff) (c443 : Cover 156 0x402040000000000000000 0xffffffffffffffbf6040206f7fbffffffffffff) (c444 : Cover 156 0x402020000000000000000 0xffffffffffffff7f4040202fdfeffffffffffff) (g u : Nat) {S} (hg : 5≤g) (hg' : g≤9) (hu : 1≤u) (hu' : u≤13)
    (h : Arrangement (165-g) (82-g) 82 u S) : False := by
  rcases (show g=5 ∨ g=6 ∨ g=7 ∨ g=8 ∨ g=9 by omega) with rfl|rfl|rfl|rfl|rfl
  · rcases (show u=1 ∨ u=2 ∨ u=3 ∨ u=4 ∨ u=5 ∨ u=6 ∨ u=7 ∨ u=8 ∨ u=9 ∨ u=10 ∨ u=11 ∨ u=12 ∨ u=13 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact (g5u1 c212) h
    · exact (g5u2 c237) h
    · exact (g5u3 c240) h
    · exact (g5u4 c244) h
    · exact h.window.triples 72 5 (by decide) (h.extra (by decide)) h.leftRed h.rightRed
    · exact (g5u6 c248) h
    · exact (g5u7 c252) h
    · exact (g5u8 c255) h
    · exact (g5u9 c256) h
    · exact (g5u10 c213) h
    · exact (g5u11 c214) h
    · exact (g5u12 c215) h
    · exact (g5u13 c216) h
  · rcases (show u=1 ∨ u=2 ∨ u=3 ∨ u=4 ∨ u=5 ∨ u=6 ∨ u=7 ∨ u=8 ∨ u=9 ∨ u=10 ∨ u=11 ∨ u=12 ∨ u=13 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact (g6u1 c272) h
    · exact (g6u2 c285) h
    · exact (g6u3 c291) h
    · exact (g6u4 c296) h
    · exact (g6u5 c300) h
    · exact h.window.triples 70 6 (by decide) (h.extra (by decide)) h.leftRed h.rightRed
    · exact (g6u7 c304) h
    · exact (g6u8 c305) h
    · exact (g6u9 c306) h
    · exact (g6u10 c273) h
    · exact (g6u11 c274) h
    · exact (g6u12 c275) h
    · exact (g6u13 c276) h
  · rcases (show u=1 ∨ u=2 ∨ u=3 ∨ u=4 ∨ u=5 ∨ u=6 ∨ u=7 ∨ u=8 ∨ u=9 ∨ u=10 ∨ u=11 ∨ u=12 ∨ u=13 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact (g7u1 c327) h
    · exact (g7u2 c342) h
    · exact (g7u3 c347) h
    · exact (g7u4 c354) h
    · exact (g7u5 c357) h
    · exact (g7u6 c359) h
    · exact h.window.triples 68 7 (by decide) (h.extra (by decide)) h.leftRed h.rightRed
    · exact (g7u8 c362) h
    · exact (g7u9 c365) h
    · exact (g7u10 c330) h
    · exact (g7u11 c331) h
    · exact (g7u12 c332) h
    · exact (g7u13 c333) h
  · rcases (show u=1 ∨ u=2 ∨ u=3 ∨ u=4 ∨ u=5 ∨ u=6 ∨ u=7 ∨ u=8 ∨ u=9 ∨ u=10 ∨ u=11 ∨ u=12 ∨ u=13 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact (g8u1 c376) h
    · exact (g8u2 c389) h
    · exact (g8u3 c392) h
    · exact (g8u4 c395) h
    · exact (g8u5 c398) h
    · exact (g8u6 c399) h
    · exact (g8u7 c400) h
    · exact h.window.triples 66 8 (by decide) (h.extra (by decide)) h.leftRed h.rightRed
    · exact (g8u9 c401) h
    · exact (g8u10 c377) h
    · exact (g8u11 c378) h
    · exact (g8u12 c379) h
    · exact (g8u13 c380) h
  · rcases (show u=1 ∨ u=2 ∨ u=3 ∨ u=4 ∨ u=5 ∨ u=6 ∨ u=7 ∨ u=8 ∨ u=9 ∨ u=10 ∨ u=11 ∨ u=12 ∨ u=13 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact (g9u1 c413) h
    · exact (g9u2 c427) h
    · exact (g9u3 c431) h
    · exact (g9u4 c434) h
    · exact (g9u5 c438) h
    · exact (g9u6 c441) h
    · exact (g9u7 c443) h
    · exact (g9u8 c444) h
    · exact h.window.triples 64 9 (by decide) (h.extra (by decide)) h.leftRed h.rightRed
    · exact (g9u10 c414) h
    · exact (g9u11 c415) h
    · exact (g9u12 c416) h
    · exact (g9u13 c417) h
private theorem noLarge (gap : GapRule 159 76 8) (g : Nat) {S} (hg : 10≤g)
    (h : Arrangement 159 76 (76+g) 0 S) : False :=
  gap S h.window.inside h.window.triples h.window.meets h.leftRed
    (fun x lo hi => h.blue x lo (by omega))
end OMA.GreenH2Windows

open OMA.GreenH2Windows in
theorem OMA.greenMiddle
    (longGap : GapRule 159 76 8)
    (c212 : Cover 160 0x430000000000000000000 0xfffffffffffffffffe7c36bfffffffffffffffff)
    (c213 : Cover 160 0x420080000000000000000 0xfffffffffffffffdf004200ffdefffffffffffff)
    (c214 : Cover 160 0x420040000000000000000 0xfffffffffffffffbe0042007ff7bffffffffffff)
    (c215 : Cover 160 0x420020000000000000000 0xfffffffffffffff7c0042003ffdeffffffffffff)
    (c216 : Cover 160 0x420010000000000000000 0xffffffffffffffef80042001fff7bfffffffffff)
    (c237 : Cover 160 0x428000000000000000000 0xfffffffffffffffffd742cefffffffffffffffff)
    (c240 : Cover 160 0x424000000000000000000 0xfffffffffffffffffb64267bffffffffffffffff)
    (c244 : Cover 160 0x422000000000000000000 0xfffffffffffffffff74422deffffffffffffffff)
    (c248 : Cover 160 0x420800000000000000000 0xffffffffffffffffdf0420fdefffffffffffffff)
    (c252 : Cover 160 0x420400000000000000000 0xffffffffffffffffbe04207f7bffffffffffffff)
    (c255 : Cover 160 0x420200000000000000000 0xffffffffffffffff7c04203fdeffffffffffffff)
    (c256 : Cover 160 0x420100000000000000000 0xfffffffffffffffef804201ff7bfffffffffffff)
    (c272 : Cover 159 0x418000000000000000000 0x7ffffffffffffffffcfc1bafffffffffffffffff)
    (c273 : Cover 159 0x410040000000000000000 0x7ffffffffffffffbf0041007fefbffffffffffff)
    (c274 : Cover 159 0x410020000000000000000 0x7ffffffffffffff7e0041003ffbeffffffffffff)
    (c275 : Cover 159 0x410010000000000000000 0x7fffffffffffffefc0041001ffefbfffffffffff)
    (c276 : Cover 159 0x410008000000000000000 0x7fffffffffffffdf80041000fffbefffffffffff)
    (c285 : Cover 159 0x414000000000000000000 0x7ffffffffffffffffaf416bbffffffffffffffff)
    (c291 : Cover 159 0x412000000000000000000 0x7ffffffffffffffff6e413beffffffffffffffff)
    (c296 : Cover 159 0x411000000000000000000 0x7fffffffffffffffeec411afbfffffffffffffff)
    (c300 : Cover 159 0x410800000000000000000 0x7fffffffffffffffde8410bbefffffffffffffff)
    (c304 : Cover 159 0x410200000000000000000 0x7fffffffffffffff7e04103fbeffffffffffffff)
    (c305 : Cover 159 0x410100000000000000000 0x7ffffffffffffffefc04101fefbfffffffffffff)
    (c306 : Cover 159 0x410080000000000000000 0x7ffffffffffffffdf804100ffbefffffffffffff)
    (c327 : Cover 158 0x40c000000000000000000 0x3ffffffffffffffff9fc0debffffffffffffffff)
    (c330 : Cover 158 0x408020000000000000000 0x3ffffffffffffff7f0040803ff7effffffffffff)
    (c331 : Cover 158 0x408010000000000000000 0x3fffffffffffffefe0040801ffdfbfffffffffff)
    (c332 : Cover 158 0x408008000000000000000 0x3fffffffffffffdfc0040800fff7efffffffffff)
    (c333 : Cover 158 0x408004000000000000000 0x3fffffffffffffbf800408007ffdfbffffffffff)
    (c342 : Cover 158 0x40a000000000000000000 0x3ffffffffffffffff5f40b6effffffffffffffff)
    (c347 : Cover 158 0x409000000000000000000 0x3fffffffffffffffede409cfbfffffffffffffff)
    (c354 : Cover 158 0x408800000000000000000 0x3fffffffffffffffddc408e7efffffffffffffff)
    (c357 : Cover 158 0x408400000000000000000 0x3fffffffffffffffbd84086dfbffffffffffffff)
    (c359 : Cover 158 0x408200000000000000000 0x3fffffffffffffff7d04082f7effffffffffffff)
    (c362 : Cover 158 0x408080000000000000000 0x3ffffffffffffffdfc04080ff7efffffffffffff)
    (c365 : Cover 158 0x408040000000000000000 0x3ffffffffffffffbf8040807fdfbffffffffffff)
    (c376 : Cover 157 0x406000000000000000000 0x1ffffffffffffffff3fc06faffffffffffffffff)
    (c377 : Cover 157 0x404010000000000000000 0x1fffffffffffffeff0040401ffbfbfffffffffff)
    (c378 : Cover 157 0x404008000000000000000 0x1fffffffffffffdfe0040400ffefefffffffffff)
    (c379 : Cover 157 0x404004000000000000000 0x1fffffffffffffbfc00404007ffbfbffffffffff)
    (c380 : Cover 157 0x404002000000000000000 0x1fffffffffffff7f800404003ffefeffffffffff)
    (c389 : Cover 157 0x405000000000000000000 0x1fffffffffffffffebf405bbbfffffffffffffff)
    (c392 : Cover 157 0x404800000000000000000 0x1fffffffffffffffdbe404ebefffffffffffffff)
    (c395 : Cover 157 0x404400000000000000000 0x1fffffffffffffffbbc4047bfbffffffffffffff)
    (c398 : Cover 157 0x404200000000000000000 0x1fffffffffffffff7b84043afeffffffffffffff)
    (c399 : Cover 157 0x404100000000000000000 0x1ffffffffffffffefb04041bbfbfffffffffffff)
    (c400 : Cover 157 0x404080000000000000000 0x1ffffffffffffffdfa04040befefffffffffffff)
    (c401 : Cover 157 0x404020000000000000000 0x1ffffffffffffff7f8040403fefeffffffffffff)
    (c413 : Cover 156 0x403000000000000000000 0xfffffffffffffffe7fc037ebfffffffffffffff)
    (c414 : Cover 156 0x402008000000000000000 0xfffffffffffffdff0040200ffdfefffffffffff)
    (c415 : Cover 156 0x402004000000000000000 0xfffffffffffffbfe00402007ff7fbffffffffff)
    (c416 : Cover 156 0x402002000000000000000 0xfffffffffffff7fc00402003ffdfeffffffffff)
    (c417 : Cover 156 0x402001000000000000000 0xffffffffffffeff800402001fff7fbfffffffff)
    (c427 : Cover 156 0x402800000000000000000 0xfffffffffffffffd7f402deefffffffffffffff)
    (c431 : Cover 156 0x402400000000000000000 0xfffffffffffffffb7e40276fbffffffffffffff)
    (c434 : Cover 156 0x402200000000000000000 0xfffffffffffffff77c4023cfeffffffffffffff)
    (c438 : Cover 156 0x402100000000000000000 0xffffffffffffffef784021e7fbfffffffffffff)
    (c441 : Cover 156 0x402080000000000000000 0xffffffffffffffdf704020edfefffffffffffff)
    (c443 : Cover 156 0x402040000000000000000 0xffffffffffffffbf6040206f7fbffffffffffff)
    (c444 : Cover 156 0x402020000000000000000 0xffffffffffffff7f4040202fdfeffffffffffff) : OMA.R_Green14_W_3_13_R1.H2 := by
  intro r j hlo hhi hr hb
  change Goal r
  apply Classical.byContradiction
  intro hn
  rcases cases_for hn hlo hhi hr hb with ⟨g,u,S,hg,hg',hu,hu',h⟩|⟨g,S,hg,hg',h⟩
  · exact (noSmall c212 c213 c214 c215 c216 c237 c240 c244 c248 c252 c255 c256 c272 c273 c274 c275 c276 c285 c291 c296 c300 c304 c305 c306 c327 c330 c331 c332 c333 c342 c347 c354 c357 c359 c362 c365 c376 c377 c378 c379 c380 c389 c392 c395 c398 c399 c400 c401 c413 c414 c415 c416 c417 c427 c431 c434 c438 c441 c443 c444) g u hg hg' hu hu' h
  · exact noLarge longGap g hg h

namespace OMA.GreenH2Windows
private def ClosedOpt : Option State → Prop
  | none => True
  | some s => Closed s

/-- Propagate mandatory red points until contradiction, a genuine binary split,
or the fuel bound. `false` selects red and `true` selects blue. -/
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

set_option maxRecDepth 20000 in
private theorem advanceOne_sound (pick : Nat → Nat) (fuel : Nat) (s : State)
    (hl : ClosedOpt (advanceOne pick fuel false s)) (hr : ClosedOpt (advanceOne pick fuel true s)) :
    Closed s := by
  induction fuel generalizing s with
  | zero => exact hl
  | succ k ih =>
    let i := splitSlot s
    let v := live s i
    let forced := leftStep s (pointIndex v)
    change ClosedOpt (if v = 0 then none else if v = 1 <<< (5 * pointIndex v)
      then advanceOne pick k false forced else some (leftStep s (pick v))) at hl
    change ClosedOpt (if v = 0 then none else if v = 1 <<< (5 * pointIndex v)
      then advanceOne pick k true forced else some (rightStep s (pick v))) at hr
    by_cases empty : v = 0
    · exact emptyCover s i empty
    · rw [if_neg empty] at hl hr
      by_cases one : v = 1 <<< (5 * pointIndex v)
      · rw [if_pos one] at hl hr
        exact forcedCover s i _ one (ih forced hl hr)
      · rw [if_neg one] at hl hr
        exact splitCover s (pick v) hl hr

private def walkList (pick : Nat → Nat) (seed : State) : List Bool → Option State
  | [] => some seed
  | direction :: path =>
    (walkList pick seed path).bind (advanceOne pick 162 direction)

private structure Branch (pick : Nat → Nat) (seed : State) (path : List Bool) : Prop where
  closed : ClosedOpt (walkList pick seed path)

private theorem bind_fork (f g : State → Option State)
    (joiner : ∀ s, ClosedOpt (f s) → ClosedOpt (g s) → Closed s) :
    ∀ o : Option State, ClosedOpt (o.bind f) → ClosedOpt (o.bind g) → ClosedOpt o
  | none, _, _ => True.intro
  | some s, hl, hr => joiner s hl hr

/-- Join two verified siblings into a verified heap-path parent. -/
private theorem forkList {pick : Nat → Nat} {seed : State} (path : List Bool)
    (left : Branch pick seed (false :: path))
    (right : Branch pick seed (true :: path)) :
    Branch pick seed path := by
  have hleft : ClosedOpt
      ((walkList pick seed path).bind (advanceOne pick 162 false)) := left.closed
  have hright : ClosedOpt
      ((walkList pick seed path).bind (advanceOne pick 162 true)) := right.closed
  exact ⟨bind_fork _ _ (advanceOne_sound pick 162) (walkList pick seed path) hleft hright⟩

/-- Low-to-high heap-path bits, consumed from root toward leaf. -/
private def bits : Nat → Nat → List Bool
  | 0, _ => []
  | depth + 1, path => (path % 2 == 1) :: bits depth (path / 2)


private abbrev At (s : State) (d p : Nat) := Branch medianPoint s (bits d p)

private def low (q : Nat) : Nat := q ^^^ (q &&& (q-1))

/-- Isolating the low bit of a nonzero mask selects an actual set bit. -/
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

/-- A nonzero selected mask has an actual legal line; no claim about scoring is needed. -/
private theorem reverseRest_hits (R : Nat → Prop) (n q a : Nat) (hn : 156 ≤ n ∧ n ≤ 160)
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

private def PackedBad (n a m : Nat) : Prop :=
  ∀ R : Nat → Prop, (∀ t, R t → t ≤ 160) → NoTriple R → Hits n R →
    PackedGood R m → (∀ t, R t → a.testBit (5*t) = true) → False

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

set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private theorem legalWords : ∀ j : Fin 5, masks[j.val]! = legalWord (156+j.val) := by
  decide +kernel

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

private theorem activeValid {s : State} (hn : 156 ≤ s.2.2 ∧ s.2.2 ≤ 160)
    (k : Nat) (hk : (active s).testBit k = true) : validBit s.2.2 k := by
  simp only [active, Nat.testBit_and, Bool.and_eq_true] at hk
  let j : Fin 5 := ⟨s.2.2-156, by omega⟩
  have hr := legalWords j
  change masks[s.2.2-156]! = legalWord (156+(s.2.2-156)) at hr
  rw [show 156+(s.2.2-156) = s.2.2 by omega] at hr
  exact legalFold _ _ _ (hr ▸ hk.1)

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

private def adviceStep (next : AdviceWorker) : AdviceWorker :=
  fun z a m tape =>
    let q := primMin z (Nat.sub high (Nat.land (Nat.mul a convolution) fieldMask))
    let rest := reverseRest q a
    bif Nat.beq rest (nat_lit 0) then bif Nat.beq q (nat_lit 0) then (nat_lit 0) else tape else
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

private def adviceLoop (fuel : Nat) : AdviceWorker :=
  Nat.rec (motive := fun _ => AdviceWorker) (fun _ _ _ _ => 0) (fun _ => adviceStep) fuel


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
private theorem adviceThird_zero {next : AdviceWorker} (zero : AdviceZero next) (rest q2 z a m : Nat) :
    adviceThird next rest q2 z a m 0 = 0 := by
  simp only [adviceThird, Bool.cond_eq_ite]
  split
  · exact adviceFork_zero zero _ _ _ _ _
  · split
    · rfl
    · exact adviceFork_zero zero _ _ _ _ _

set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private theorem adviceStep_zero {next : AdviceWorker} (zero : AdviceZero next) : AdviceZero (adviceStep next) := by
  intro z a m
  simp only [adviceStep, Bool.cond_eq_ite]
  split
  · split <;> rfl
  · split
    · exact adviceRed_zero zero _ _ _ _ _
    · exact adviceFork_zero zero _ _ _ _ _

set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private theorem adviceLoop_zero (fuel : Nat) : AdviceZero (adviceLoop fuel) := by
  induction fuel with
  | zero => intro z a m; rfl
  | succ fuel ih => exact adviceStep_zero ih

set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def AdviceSound (n : Nat) (next : AdviceWorker) : Prop :=
  ∀ z a m tape, (∀ k, z.testBit k = true → validBit n k) →
    next z a m tape ≠ 0 → PackedBad n a m

set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private theorem adviceRed_sound {n : Nat} {next : AdviceWorker} (sound : AdviceSound n next)
    {z a m p tape : Nat} (valid : ∀ k, z.testBit k = true → validBit n k)
    (yes : adviceRed next p (1 <<< (5*p)) z a m tape ≠ 0)
    (R : Nat → Prop) (hb : ∀ t, R t → t ≤ 160) (hn : NoTriple R) (hit : Hits n R)
    (hm : PackedGood R m) (ha : ∀ t, R t → a.testBit (5*t) = true) (hp : R p) : False := by
  apply sound _ _ _ _ _ yes R hb hn hit (packed_join hm (basis_good hn hp (hb p hp)))
    (packedRed_safe hb hm ha hp)
  intro k h
  apply valid k
  change (z ^^^ (z &&& _)).testBit k = true at h
  simp only [Nat.testBit_xor, Nat.testBit_and] at h
  cases hz : z.testBit k <;> simp [hz] at h ⊢

set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private theorem adviceFork_sound {n : Nat} {next : AdviceWorker} (sound : AdviceSound n next)
    (zero : AdviceZero next)
    {rest z a m tape : Nat} {flip : Bool}
    (valid : ∀ k, z.testBit k = true → validBit n k)
    (othersNZ : rest &&& (rest-1) ≠ 0)
    (R : Nat → Prop) (hb : ∀ t, R t → t ≤ 160) (hn : NoTriple R) (hit : Hits n R)
    (hm : PackedGood R m) (ha : ∀ t, R t → a.testBit (5*t) = true)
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
      exact adviceRed_sound sound valid midNZ R hb hn hit hm ha hu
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
      apply adviceRed_sound sound valid yes R hb hn hit hm _ ht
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
      exact adviceRed_sound sound valid midNZ R hb hn hit hm ha hp
    · apply sound _ _ _ _ valid yes R hb hn hit hm
      intro u hu
      have hne : 5*p ≠ 5*u := by
        intro hh
        exact hp (show u = p by omega ▸ hu)
      simp [bit, Nat.shiftLeft_eq, hne, ha u hu]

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

set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private theorem adviceStep_sound {n : Nat} (window : 156 ≤ n ∧ n ≤ 160)
    (next : AdviceWorker) (sound : AdviceSound n next) (zero : AdviceZero next) :
    AdviceSound n (adviceStep next) := by
  intro z a m tape valid yes R hb hn hit hm ha
  let q := primMin z (Nat.sub high (Nat.land (Nat.mul a convolution) fieldMask))
  let rest := reverseRest q a
  let q2 := Nat.land q (Nat.sub q 1)
  let tail := Nat.shiftRight tape 1
  let suffix := Nat.shiftRight tail 1
  have qValid (k : Nat) (h : q.testBit k = true) : validBit n k :=
    valid k (primMinSubset _ _ _ h)
  have restHit (h : q ≠ 0) := reverseRest_hits R n q a window h qValid hit hb ha
  have fork (q' tape' : Nat) (h : q' ≠ 0) (qv : ∀ k, q'.testBit k = true → validBit n k)
      (ng : reverseRest q' a &&& (reverseRest q' a - 1) ≠ 0) (flip : Bool)
      (ok : adviceFork next (reverseRest q' a) z a m tape' flip ≠ 0) : False := by
    obtain ⟨t, ht, hbit⟩ := reverseRest_hits R n q' a window h qv hit hb ha
    exact adviceFork_sound sound zero valid ng R hb hn hit hm ha t ht hbit ok
  simp only [adviceStep, Bool.cond_eq_ite] at yes
  split at yes
  · rename_i h0
    have nq : q ≠ 0 := by intro h; exact yes (by simp [q] at h; simp [q,h])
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
      exact adviceRed_sound sound valid yes R hb hn hit hm ha ht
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
private theorem adviceLoop_sound {n : Nat} (window : 156 ≤ n ∧ n ≤ 160) (fuel : Nat) :
    AdviceSound n (adviceLoop fuel) := by
  induction fuel with
  | zero => intro z a m tape valid yes; exact False.elim (yes rfl)
  | succ fuel ih => exact adviceStep_sound window _ ih (adviceLoop_zero fuel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def adviceOpt (tape : Nat) : Option State → Bool
  | none => Nat.beq tape (nat_lit 1)
  | some s => decide (156 ≤ s.2.2 ∧ s.2.2 ≤ 160) &&
      Nat.beq (adviceLoop (nat_lit 162) (active s) s.1.2 (pack s.1.1) tape) (nat_lit 1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private theorem adviceOpt_sound (tape : Nat) {o : Option State}
    (ok : adviceOpt tape o = true) : ClosedOpt o := by
  cases o with
  | none => trivial
  | some s =>
    change (decide (156 ≤ s.2.2 ∧ s.2.2 ≤ 160) &&
      Nat.beq (adviceLoop 162 (active s) s.1.2 (pack s.1.1) tape) 1) = true at ok
    obtain ⟨hn,hs⟩ := Bool.and_eq_true_iff.mp ok
    have hwindow := of_decide_eq_true hn
    have nz : adviceLoop 162 (active s) s.1.2 (pack s.1.1) tape ≠ 0 := by
      rw [Nat.eq_of_beq_eq_true hs]; decide
    intro R hb hnt hit hm ha
    exact adviceLoop_sound hwindow 162 _ _ _ _ (activeValid hwindow) nz R hb hnt hit (pack_good hm) ha

set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private theorem advised (s : State) (d p tape : Nat)
    (ok : adviceOpt tape (walkList medianPoint s (bits d p)) = true) : At s d p :=
  ⟨adviceOpt_sound tape ok⟩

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

-- Common model file SHA256: 1c63e8b92193a090735bc446aced5ba49ac9baeaf91d2d93b6811d88ebb47118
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
private def sharedBoundaryRows159_0 : List (Nat × SharedGapBoundary.Row) := commonCatalog.zip [
(37,10,0x59155b2356234a15481b81554a333d2300007016660c22153416),
(37,10,0x59155b2356234a153d05815533053d2300008105660c59051505),
(0,13,0x591659236344491d594a882e0000572b4a1e2b231e16492b8844),
(72,7,0x5b1a5413541a5b2f8f714a1b4a22635b3e18704a2f080000761a),
(72,7,0x5b1a5413541a5b2f8f714a1b4a22635b3e188b2f2f080000761a),
(0,13,0x88744801480e3b013b0e483500002101210e1401140e35212814),
(0,13,0x88744801480e3b013b0e483500002101210e1401140e35212814),
(0,13,0x632a4801480e3b013b0e483500002101210e1401140e35212814),
(0,13,0x632a4801480e3b013b0e483500002101210e1401140e35212814),
(25,11,0x70436130613b48145a43472848350000280b4a2a4a1447013b2a),
(25,11,0x70436130613b48145a43472848350000280b4a2a4a1447010e03),
(38,10,0x91845a2070564912491c3f123f1c911f00002b122b1c59071c12),
(38,10,0x91845a2070564912491c3f123f1c911f00002b122b1c57091c12),
(38,10,0x91845a2070564912491c3f123f1c911f00002b122b1c59071c12),
(1,13,0x5b19561c55275534482792260000260a5515190a2c0a1c156734),
(1,13,0x5b19561c55275534482792260000260a5515190a2f0715076734),
(70,7,0x530c602d71565627644a65534a243f153a129224842400002c12),
(70,7,0x530c602d4a085627644a65534a243f153a129224842400002708),
(70,7,0x530c602d71565627644a65534a243f153a129224842400002c12),
(70,7,0x530c602d4a085627644a65534a243f153a129224842400002708),
(0,13,0x5a185e2d664a5e47401847330000711157114a04402d33204020),
(0,13,0x5a185e2d664a400b4018330b0000770b57114a04402d33204020),
(0,13,0x5e205e2d664a4719594a47330000711157114a04402d33204020),
(0,13,0x5e205e2d664a400b594a330b0000770b57114a04402d33204020),
(0,13,0x5a185e2d664a400b4018330b0000770b2a204a04191833204020),
(0,13,0x5a185e2d664a400b4018330b0000800266024a04191818020402),
(0,13,0x5a185e2d664a4719401847330000711157114a04191833204020),
(0,13,0x5a185e2d664a400b4018330b0000770b57114a04191833204020),
(0,13,0x5e205e2d664a4719594a47330000711157114a04402d33204020),
(0,13,0x591659236344491d594a93230000572b4a1e2b231e16492b8844),
(72,7,0x5b1a5413541a5b2f936d4a1b4a22635b3e18704a2f080000761a),
(2,13,0x6b386b45572a836b441e95250000790d251449092a232d1e4423),
(1,13,0x5b19561c55275534482748340000260a5515190a2c0a1c156734),
(1,13,0x5b19561c55275534482748340000260a5515190a2f0715076734),
(0,13,0x88744801480e3b013b0e483500002101210e1401140e35212814),
(0,13,0x88744801480e3b013b0e483500002101210e1401140e35212814),
(1,13,0x5b19561c55275534482792260000260a5515190a2c0a1c156734),
(1,13,0x5b19561c55275534482792260000260a5515190a2f0715076734),
(0,13,0x5e205e2d664a4719594a96200000711157114a04402d33204020),
(0,13,0x5e205e2d664a400b594a330b0000770b57114a04402d33204020),
(0,13,0x5e205e2d664a4719594a96200000711157114a04402d33204020),
(1,13,0x5309531664454718884a4a3800007b091f09470912091612592d),
(1,13,0x5309531664454718884a4a3800007b091f09470912091612592d),
(37,10,0x83694a0148075b37481b564134077e300000301d1d011b07301a),
(37,10,0x83694a0148075b37481b56413407300900007d091d011b074109),
(37,10,0x83694a0148075b37481b441d34077e300000301d1d011b07301a),
(37,10,0x83694a0148074409481b441d3407300900007d091d011b074109),
(1,13,0x5309531664454718884a4a3800007b091f09470912091612592d),
(70,7,0x642e73534a08736158328d614a243f154a328b732e0800003a2e),
(70,7,0x642e73534a08736158328d614a243f154a328b732e0800003a2e),
(0,13,0x70447d6b491044133c103209000025094a1e45092b0913103c1e),
(0,13,0x57127d6b491044133c10320900002509231245094a3213101209),
(0,13,0x70447d6b491044133c103209000025094a1e45092b0913103c1e),
(0,13,0x57127d6b491044133c10320900002509231245094a3213101209),
(0,13,0x70447d6b491044133c103209000025094a1e45092b0913103c1e),
(0,13,0x70447d6b4910706b3c103209000025094a1e45092b092b1c3c1e),
(0,13,0x57127d6b491044133c10320900002509231245094a3213101209),
(2,13,0x6b386b45572a836b441e95250000790d251449092a232d1e4423),
(70,7,0x642e73534a08736158328d614a243f154a328b732e0800003a2e),
(70,7,0x642e73534a08736158328d614a243f154a328b732e0800003a2e)
]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def sharedBoundaryRows159_2 : List (Nat × SharedGapBoundary.Row) := commonCatalog.zip [
(1,8,0x3f1d3f250000682a5d2528172417351d2a18240e1d1725176935),
(1,8,0x3f1d3f2500002807240728175b0718072a18240e1d1725176935),
(2,13,0x5b185b2565464b1f5b4c8a300000592d4c202d2520184b2d8a46),
(74,7,0x5d1c5615561c5d3191734c1d4c24655d401a724c310a0000781c),
(74,7,0x5d1c5615561c5d3191734c1d4c24655d401a8d31310a0000781c),
(2,13,0x8a764a034a103d033d104a370000230323101603161037232a16),
(2,13,0x8a764a034a103d033d104a370000230323101603161037232a16),
(2,13,0x652c4a034a103d033d104a370000230323101603161037232a16),
(2,13,0x652c4a034a103d033d104a370000230323101603161037232a16),
(2,13,0x8a764a034a103d033d104a370000230323101603161037232a16),
(2,13,0x8a764a034a103d033d104a370000230323101603161037232a16),
(0,7,0x2d145c225c1459094b0922212f092109342121144221),
(0,7,0x2d14730b5c141e0b490b22212d0b2d21342121144221),
(0,7,0x2d14730b5c1459094b0922212f09210934210b094221),
(1,7,0x361700007717740c2817580c4a0c31172e0c4c315d362e1b170c),
(1,7,0x36170000280977096909580c4a0c3f0931094c310c092e1b170c),
(72,7,0x550e622f73585829664c67554c2641173c149426862600002e14),
(72,7,0x550e622f4c0a5829664c67554c2641173c14942686260000290a),
(72,7,0x550e622f73585829664c67554c2641173c149426862600002e14),
(72,7,0x550e622f4c0a5829664c67554c2641173c14942686260000290a),
(0,7,0x26065c222d225c06221a2c1a422f2f22261a2d1a2613),
(0,7,0x2606260d2d225c06221a2c1a422f2f22261a130d1a0d),
(0,7,0x26062d1b68085c064c081b13422f22084c2d08062613),
(0,7,0x2606260d68085c064c081b13422f22084c2d08062613),
(0,7,0x2606260d2d225c06221a2c1a1b1a2f22261a2d1a1a0d),
(0,7,0x2606260d2d225c06221a42041b1a2604261a2d1a1a0d),
(0,7,0x26062d1b2d225c06221a1b131b1a2f22261a2d1a2613),
(0,7,0x2606260d2d225c06221a1b131b1a2f22261a130d1a0d),
(0,7,0x26062d1b68085c064c084006422f22084c2d08062613),
(2,13,0x5b185b2565464b1f5b4c95250000592d4c202d2520184b2d8a46),
(74,7,0x5d1c5615561c5d31956f4c1d4c24655d401a724c310a0000781c),
(0,9,0x4620972f882c0000850b250b4c204b0f3a2f270f462c5730160b),
(1,7,0x361700007717740c2817580c4a0c31172e0c4c315d362e1b170c),
(1,7,0x36170000280977096909580c4a0c3f0931094c310c092e1b170c),
(2,13,0x8a764a034a103d033d104a370000230323101603161037232a16),
(2,13,0x8a764a034a103d033d104a370000230323101603161037232a16),
(1,7,0x361700007717740c2817580c4a0c31172e0c4c315d362e1b170c),
(1,7,0x36170000280977096909580c4a0c3f0931094c310c092e1b170c),
(0,7,0x26062d1b68085c064c081b13422f22084c2d08062613),
(0,7,0x2606260d68085c064c081b13422f22084c2d08062613),
(0,7,0x26062d1b68085c064c084006422f22084c2d08062613),
(0,7,0x810b730b3a36570b490b222118142f221a1421148e47),
(0,7,0x810b730b3a36570b490b222118142f221a1421148e47),
(0,13,0x734a4c094c164a1f6058320900007f034c1c321c4a321f167239),
(0,13,0x734a4c094c164a1f6058320900007f035d0b430b4a320b09160b),
(0,13,0x734a4c094c164a1f6058320900007f034c1c321c4a321f167239),
(0,13,0x734a4c094c164a1f6058320900007f035d0b430b4a320b09160b),
(0,7,0x810b730b3a36570b490b222118142f221a1421148e47),
(72,7,0x663075554c0a75635a348f634c2641174c348d75300a00003c30),
(72,7,0x663075554c0a75635a348f634c2641174c348d75300a00003c30),
(2,13,0x72467f6d4b1246153e12340b0000270b4c20470b2d0b15123e20),
(2,13,0x59147f6d4b1246153e12340b0000270b2514470b4c341512140b),
(2,13,0x72467f6d4b1246153e12340b0000270b4c20470b2d0b15123e20),
(2,13,0x59147f6d4b1246153e12340b0000270b2514470b4c341512140b),
(1,13,0x59158880470b441247253e2000007212200b3e1225204c2d150b),
(1,13,0x72478880470b441247259a1e00007212200b3e1225204c2d592d),
(1,13,0x59158880470b441247253e2000007212200b3e1225208047150b),
(0,9,0x46209a2c882c0000850b250b4c204b0f3a2f270f462c5730160b),
(72,7,0x663075554c0a75635a348f634c2641174c348d75300a00003c30),
(72,7,0x663075554c0a75635a348f634c2641174c348d75300a00003c30)
]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem sharedBoundaryRefute159_2 (hm : m ∈ commonCatalog)
    (hcolor : SharedGapBoundary.Contains R 2 m) (ht : SharedGapBoundary.NoTriple R)
    (hg : SharedGapBoundary.Gap R 2) (hw : SharedGapBoundary.WindowMeets 159 R) : False := by
  apply SharedGapBoundary.rows_sound (rows := sharedBoundaryRows159_2) (by decide +kernel) ?_ hcolor ht hg hw
  exact SharedGapBoundary.row_for_model hm (rows := sharedBoundaryRows159_2) (by decide +kernel)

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



private def sN773 := fromBits 158 0x40000000000000000000 0x3ffffffffffffffffffe7fffffffffffffffffff

set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapSeed3 : State := leftStep sN773 81
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf3_8 : At nearGapSeed3 3 8 :=
  advised nearGapSeed3 3 8 (nat_lit 0xa3ab3c93c32dcac6c2b52e89b7b8581d396cc954141b918f1ca32346a178c7f40910e5806b9e7f4626c3f03e495e26fa7404cac3a92ab60c71f9b18717866b6fd1cf072ff41de261fab04b09220c6300637d24f37fc6b0cf0398f3d860280eaf9130d0af1b48460a92ffd997d0201a049c7638637a358897f8e) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf3_18 : At nearGapSeed3 4 18 :=
  advised nearGapSeed3 4 18 (nat_lit 0x25e746f52515b406fb680831421f2617a038ff090f1e58e88189cab3cdc47624354cff84420fcb3819741b50e2a20759e330d007636e0a6aac57703188c312e91973891e053dd200c505856f0eb806e8e8865320635b83c8813b9cd1878660107ab154617a01f51e22710882370) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf3_19 : At nearGapSeed3 4 19 :=
  advised nearGapSeed3 4 19 (nat_lit 0x1286a50f3ccbcf8b11e08484a2243958140e337655b022656be66904090cedecea813f00edd0ba855dab29838e205cd946a8c8605f3b690edd7e57e7811a01f7d02c0080c88ef15888ed506fd82c9ec59f98ac3855fb692dffff640d46d8a9e0c14c0751e941227710ba8cf89204ec2aea6d340716ab34b69ea3f5229895087c4070745fe0c3be49d3d761ec36206078fdad235b8814654f748aafdd40c1be70b50e11e33f1444065f99e24f4745c12f8a0025304086c6a07f60b55a069f2f996b2c08ae9633a60ccd12cb9a5a14c615ce650542c596214231c593cef054b810ce66f5eb29701342fb35e1f82c831afd6c72f301320fb41f7140507e378b001a77e0b7ea0789fffbb1e75318858a6fcfd12a1a5637d5b8d8510285531e1a42e4ac0ccaa4148123728a2827382f2) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf3_10 : At nearGapSeed3 3 10 :=
  advised nearGapSeed3 3 10 (nat_lit 0xaee3ad95c05d86c000342bd7d58aaeb3017fb6475ef1802604beb0f9f7b885e2c103df901a18cd98e2e1c350080fc230a785a5f29a44f91e282bc6809a0fdcec478edd8110557337ad1dc1836e949a2af3000c19bd454ebc1e0af41a3805f94c29b8df06f60bd17140658a439a90cf469c6bfc00991c438576423629867f029e6912408c0b22f9639803ec85418bb888ba335ce30f2c91dbd01ca1344026305dc0700861b4c742f5b6dc9d654a60e855855412310c1264712d121a12890bd66fc8438746ee0ba35ae628c02c21343e6e88dc8789a439f1138fcf285890000a3ed35a99cd0ff999b5056a23142c594dd42394013b304c38904034606c47fff4d02b3b45810f8c715bec06858084a87363c2d17207d7e04090c6bb60e00bc7e37c919217f6d5003e2900626037e83db6cd3e3d94e4298aa4014e13f1e408010d3f2cd3c29caee001128634492f41ac1da98ef1e2a05639746ab12c38f9500780a307d2bda4b5570f14c5fc0796bd) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf3_22 : At nearGapSeed3 4 22 :=
  advised nearGapSeed3 4 22 (nat_lit 0x116fa9158008430c56bdb5541a0025c64ebd81c11edbf37c1dd9c538779b107820d286c642c4830c4d2e03371a58cdefe712fd7a6c10703efb984cf420126a042393ad00518113138a14ecd329781abb2c2562666ca2bd91c28930261539b47e5799a646ab3bcf2960c5326794610736adf70797c78bf8783424027939b9ab1abaffc486fd62222d6cb1ccec34991b5a34ea223d8aae01c0658304bf88a8874906711452dc21f1eff6ccc5cc4b09f81e2e168805bf55830e8e329ed0257a6ac7757daa9ac2c32314784d09a62631f9041407938b543f853c8616c5f1a012691b1b7760a6683b3242f8792eba0392a) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf3_46 : At nearGapSeed3 5 46 :=
  advised nearGapSeed3 5 46 (nat_lit 0x1c79d1d2412d7e46e2c783c6923333b3bf0800903420b2a41cc6c435758b4d548ae00f2a4470534ce954fc70d56067081007cc283015402646ad74fd60d775ce010ffb6673f144dd206586525a5b0184941900434138b80248525ae88211b2a66c67a338041311367248051a92d8d61829f80d8f786dad9d3c2d86005adf847879218cb0f7e8319c173b2fef0b41190013d8fea8ec10e00229bb7406a3583800c88062b81e305109b2b01a60930bdc60f6d499e47a29b9831) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf3_94 : At nearGapSeed3 6 94 :=
  advised nearGapSeed3 6 94 (nat_lit 0x2ae01801c403f64c17286f4ca154378c3c03da3a4444f2400d9858901b48d76b108813333c020adfc0a18ae20a03c000c1b81a87a785f8c665d20837bc9837f9739338bcb0e42dd8f478a114696503004c0e7b68bd5097209d1e5c723b358a1acc5667f69ebf0a709aa2f3633fff65a638607919b27985462fec03603b858bf3c280f3119b7cc318f02f0cf16010288969874366006a956c05d78f63d84c063ac1e0f234b1eb8276edbb1977f6f0a4d6c409d209d6ff000d1102ade440b044dc4603aaeb33826dc89f27e0354e294818672910e10228e3210512762f560560e226e6e58c93c869c2843cf5cfc23c2fd0e5500c4f7c4f0ec8ea1c1096009c3ffce51c5d7ae1b53156a0c8c0c4467ec510b5e8838467e21656e68ca02fabd09784c236e4107dc316135d72902281816f69f50ba8bc2ba7414d9e17eaf0b50010e5c80f478d0e1bf0e56de5) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf3_95 : At nearGapSeed3 6 95 :=
  advised nearGapSeed3 6 95 (nat_lit 0xfe1d5e8a1d1276b024d4c042e62ac4e3d9f103032615c316976d6a06efad3124ba541034030f8294ef21f85c42c164430242e3adc8458860dbc0962d8130c0188b7622b9686d3382e31180aad3410f0a0d63fe21fbbc890261fa06b1845636d47f73b239fa7057404184a81b312ae082b4dd6dbb699eed81152900480d602705d5378986430f71ed2ed9e2037cd1820d96f07a8b8f24e4c60a84cc70c918a85c9980f14692b3212556a143c0c1e81c6290e60c79186519b04427ef63544fa66123f2c74061556bbf63887814e263328ae2aaffde77945814b1be83d1dd01e6705ba402967a58037a42ed) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf3_12 : At nearGapSeed3 3 12 :=
  advised nearGapSeed3 3 12 (nat_lit 0x11c1f9a421805f0a1803d0acde41883e09820072a1a7ad0089406459090c608969771b7845ca3fefe066dfcf5a1da93319fe3a207a920a7a254e1ef760a8ce3a8581e37acfc362ae2f0505e255e905df8dd6bd3c8bd1112778aae059478a37c067a78c7e961254098983e3897d0ce334fde0078d253e843407f41fcb1db3ee47cd403f70c2dc146a202836ca390b340ec2a5892816c12114259f88459e31a6c00099849cce496d74d39f0dfca17b0b847328231fe2c4790518c0c5e88a303da46314057cc0f5c6d5f1379f810a9424826a88b0480848005a5c730c4ee760f951a6b0250a0dc320416a12083d) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf3_26 : At nearGapSeed3 4 26 :=
  advised nearGapSeed3 4 26 (nat_lit 0x852d63587b805c0b0aa2b819a7e4051855bef06c63c6620b8ef985dc4019709910f340e0c036618803a051f312319b6a28d85e8ff8e8690a4a079321b7782c3bcd5c9472f2e1a8bfe4050237274e95568ffcccc2dea244e78a0210857ed22869683f07c51b5cd20181a030c514c87e436974bd7f0e1dc983098cb89054261068dcd0480e5109ed8287092b62b6a40001af6386065905ee2fc4ba266370314001dedbac5fd840d62ca531e19b8ed08c539547971480143aa552811630040de95d28020c04612fa426a504e7113d46950a31c7a166c85232e3962bf1b58f3732e6008346605db8b5e5e1879c62dd39e8281ca6b28d3cab732dc4fd8439494d38ad00375bbfd901f9ae350a451ebbb5a7809) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf3_54 : At nearGapSeed3 5 54 :=
  advised nearGapSeed3 5 54 (nat_lit 0xa10cc226de447034807b54f9c1a4eb3fca1772aeada6d89700a26061abc8d09c6f1de45a638604132667d6af300763a2950e1e6bcc378619c9636f6ce7046752e798824b2b4d44cc11c2a71210934d542edf6a4ce16cf483933577bc9b99e48ccfaf2362bc2019731b0130ed82f6007d96a2ffd1b1a45d732bd7199ad11140815a271b09e2c62c078341f9c7619b1716d420780b443a580401a5b11c71c43d819ea05f018bc5cb4b2063800ab73570d2b82d90001e0cc46119a88a194605d7979b86a48340b909e059d0cc0460bc0826ea36cc41cb2cd9a1fa6ea0e810a04420a1b2ae678dbe40909b27adcc49e33bcda9ede9b68486a0fe0f8219e424ad96434250351b97521be) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf3_110 : At nearGapSeed3 6 110 :=
  advised nearGapSeed3 6 110 (nat_lit 0x721ab6a660257210f57d2a09482036683e94720aeabc10c242cb6585c836d040dc99a5459ee0c7e1f0801dfb819e67149c888300851453c1b83be348e6202c181180336275a137dd0c674410a770c277d94f4711bb65c30a29840d97590a5805456f8bc0734d3bc09018376711c053c79f901477c5bb02398015134e21299b3368c408200e87d70208331705d81591ac2206280cb53296b220f3b58a352c89a398e8ee4ba4eee3098c94661b61bc78250b0cd204e26c2bb0ede36b287083212799e79f868104021f37994dfedec83c1d990ebb210ed052203e0c995a013a9061c20eb521090750ac8314a29bd64) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf3_111 : At nearGapSeed3 6 111 :=
  advised nearGapSeed3 6 111 (nat_lit 0x3b80c7104b47153a6054d048103da4810098194108d0e29c11b99d35ada094e46099a0371b0600a46b9cb52b5f70a312140980014694b0f55360ccb1e043cdccb7884c1e20a6ee63b4de07178b8bd1cf7c0465cab940f917cc7c20cb21d0165887b41ee0395897861966425e8ba1c8866001818cddb66b6fa865cd0e676211188447b410a2a2d7af6dcbf6fc09ede983027890a2edd69d950c70517986f78f389939c9741ccf2a18b898b1bda061b142a201a996912de1923390cccbf2ac2705e695b34090e1004fa018f34821fe1db7d1314b4b168256b054e08f2548510052f2d94a13d0023a58893a2c2a69d902f0064f37ae16092a01d1473512f7c3752ae5bb6d7e7b06ce489b9fc084351b11e0a2893224fcde4fc54065310466c5b58b932385ed4334a6e1bc186f97d5cd7b5c191a1a1480928ecd82f26982257371f5c4350a50398cb607b2a0008241fc30432f473804ec938ceb400ac23823382cd4c3399a0c8d57762c032c754a02e9807ea436f0da3da6e79883be028aa75f847a) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf3_28 : At nearGapSeed3 4 28 :=
  advised nearGapSeed3 4 28 (nat_lit 0x1c6b595bc18617e2003ff117dba12ab12a096cdb128f0fc7d0380236602b58d7ef84922130613dd2a99622c674e6b3c7878f7d8ff671ae61945569fb44600912c41b48ff4dd8468f04b89116204662305a62bcd0b1407ba) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf3_58 : At nearGapSeed3 5 58 :=
  advised nearGapSeed3 5 58 (nat_lit 0x2c86d24bab50d06d024a44c938073c6a29a833c7709e00c87a300810ae0a30be1b801f5507bc6281d85619454c77080a7bee0150c8646da5b05c520a6e955f50897c20362e374190a840007b2b5cc1a045) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf3_118 : At nearGapSeed3 6 118 :=
  advised nearGapSeed3 6 118 (nat_lit 0x5fd40e3dfac2a5ec0d8065fc1c0c776729530be0d916c3c4b5e896598a063f99e0001e0a1b01fe13694807bfcf1d0038ef5cd06ff5cd69463009f846181c370b6240ed63bf33908dd5df21e614a0c34ae064e2a5117c3cd672f1b5693896e8c21808208bc08a8de63548891cb6710233fa5e62663f4108d304033bc026f760201350702fbf5811b00c2369a0d74d3a1340f0105dd39eb19c14c98118ade2c70813d048a5f00c6362fd99621c7361168) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf3_238 : At nearGapSeed3 7 238 :=
  advised nearGapSeed3 7 238 (nat_lit 0x43a8616adcc10cb847041424a15a22c0d5a1ec70d0a0c40284be1380a7097c0ea6d021998ff6adca85a8d3d34fd04f0700341e1ebbf043e8619ab8df293bd2db4b448c4180b0dfa4b9918c5341843bc0d047c70aa020) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf3_478 : At nearGapSeed3 8 478 :=
  advised nearGapSeed3 8 478 (nat_lit 0x13f0b87d5fb4f3a85a40e222081fa1807ea3aaa91f90209b312668c6f7e660bdafa455c0755aaf4906c196ac84bc32c29409852419a0b6de5fc1c8c0019d5a544d807bd1f0f0d399bf526f35a94c8f682f9a99f7cd8c16d716cfca16f032135d7a9dd1b459882c78340e708077bfcb83609d88dd60136c1383416da2f93e0ada68f1b4d8c6c395e048b2b0af) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf3_479 : At nearGapSeed3 8 479 :=
  advised nearGapSeed3 8 479 (nat_lit 0x1379d006508751dc509ecc61c2a7fd46b30c11f0f9580be6c73c11832f7733394b45719b9512a42ccc63e4b44856091044eb12a9aaf1bcca8c820473eb004c76a9cd50771a184710ed0340320003979c53ffc236e1a5e1ce96d00f189992c81e37b5517731807d236749b83b4c478ae55b0c07228dacd92be40ad85e433330f4c2272be0de91ec638993aefe95767efc43e87b8331b6029d8a2872c92583016c2b0d4b28cfb4342e9917a9215d1ea0be73bf71cd43735b9a8278fec3563e6640466e01b603a16a822bd86c35b98f0675d0c49705b6024a4b6d9b698f1230c8bdd41e2ea0c0070385c4f8c7fd6f4fdb0c38893a984c13011a5374379f58182b2841104b28484afff3999d3be370014306e77ac066430428f0321e0f2a63b5bdc58c06cd) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf3_60 : At nearGapSeed3 5 60 :=
  advised nearGapSeed3 5 60 (nat_lit 0x1ff48712a557a4db7be1813796b878f04d394233748280b9c633349e1b03627b259b0592e8dc8578225ece0069ae6863ac2ff0019f27f718d23f782cfddfb5a5256a22ccf0e6fca379e23642d5af35347bcb10000dc4770b3869cb8e5075e3488228f064) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf3_122 : At nearGapSeed3 6 122 :=
  advised nearGapSeed3 6 122 (nat_lit 0x5cdf6853452a89aa36aab5b598a3350b568030ea1f89860204c90081d6e19e6b2f1e019b18bcd2e2e950203d288acf1deb8a99bd0c35da6100c4610683719d68a92ffff007335282afbaad83b6bd342345bb08b42a181bbdb11e2f43711a10744edfe650e6fce2087dfa46c7ac0c59798c06012895b621bfd5e43b350e6308102e0d0e1bac1f060291f5646ee9acdb35333a4b60b7755) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf3_246 : At nearGapSeed3 7 246 :=
  advised nearGapSeed3 7 246 (nat_lit 0x13056af077fb3777b21798afc9460c878101e118d87594c1c5bc85fff3ab460fd16dfc3e21431b9a2623eac4c1f4de950c3b25b1b791c434b0fd67b2326b2345a2827a0c03c790810258c5023b9795099) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf3_494 : At nearGapSeed3 8 494 :=
  advised nearGapSeed3 8 494 (nat_lit 0x2ff8e09660824134552ae55ddf6d42ba9c9a8dc2698c6401c4254d53322d38db8fd98fcefbff05702d3417f5021e3d586be23036651387b629160565b470880296d133c03c7e250030340540494f6ce0090c37e8630cc78a8e760a1a1ff5fd90967359a34107cdad8907f66f7a9b38f0b00006d12922443672d5860037d64310a06fb20b08bae2f8409e586b6421d03d8c42695823263691836b585168095031) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf3_495 : At nearGapSeed3 8 495 :=
  advised nearGapSeed3 8 495 (nat_lit 0x8c10c19e1b710f46ac5403d19587fe0c3338cd80cc649fe8e23ebda6b40641320a3f51c5604a979deba3d05b31e8ab002c8ce6551001421a8e91d80ea297a1d115743578f5489a64e07feadffde5e15087b4792da2c4b70899c3d20e886cca40f82023adb01a17186e7ded22149050c13a9666680ed406a2bd0316bb181c9dfc2ff7f4e88f70f8fb2e52007e80d0426a63c8c1b912440e467c611ec325465fdf37e020a184d0ef6600891cdbc60dba0c8094bc2345e0c63fdccfc8a4f00eac8998fa40248d3540b48448a99bfc65b1af9ec821088ec452a24f779e10e0de56f5dc63834ef) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf3_124 : At nearGapSeed3 6 124 :=
  advised nearGapSeed3 6 124 (nat_lit 0x224f0518b7735c1bdf55e2118d06864497a4805ba893fb289019304630f946fa24e0c7b6a0d22249bcafafa1e06e64481444e07af17800117005b84e06a368add2f4c197b1f8328e1b16f2) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf3_250 : At nearGapSeed3 7 250 :=
  advised nearGapSeed3 7 250 (nat_lit 0x238534110cc5ef8039372ac487862bf80c60218c2a1888f87f081315bf7e5f600c0bd84f4944c46ffff2640c5fb0025bedf78b7eef3c32bc558c02037e24cf46f387bce09033fd3e007557e621c4957e55e623ed2c21be06f231361861a87d307fbae173703e75cfabd6a97302b02b6c6da04e7) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf3_502 : At nearGapSeed3 8 502 :=
  advised nearGapSeed3 8 502 (nat_lit 0x1cfdfc0cac2af175061e0c4aec0b5e65e0811507c6b1ab6048e815821555507510aa7084828e83db9e0b6cc356063f56344170ec6e620f6b400c33333c2e8016a4180d069e896eb141d304a296e88fc80191eab91de0e34cb9b397b63832842311271e084c1e66f3e7ef143fe80ba614fd5c0a1c38230a5951041a50afa1d3b57c6111edc176300c15350645123313f7331837720178c777f81b4801ea7b7) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf3_503 : At nearGapSeed3 8 503 :=
  advised nearGapSeed3 8 503 (nat_lit 0x711de667fc57821c152478ddbd2a6945a33c07b7026c05bd320dd540aac1e19aab31eecd50d8db9597a312d290280e8e199d2f95a23903199200569040cdb47c0242fc06981a5d604aafda45c2d9a6af5ac808002819e6119e2282e9def708dd3c6d377a81a8063987ac2cff002aa1aad7141884c4a1d5af599a66a4bf3c8480158008438b50a3cb3039881752fcbe99c612891813f8443082904acd5813832c0098045955f162b9a868ec01227962a9282a4198803b63f96281c47280623336a00e826fdd1978123c60c55ac6e0a5dac1049018e2100222f73d41c2b31d8f952b541462575bc0db4c0547aed83f6728935cee297dad63c60258c85e948c068a84b79caa6ac1308708081b5a5b02bf8021d5bb7b619e86518b65a74) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf3_252 : At nearGapSeed3 7 252 :=
  advised nearGapSeed3 7 252 (nat_lit 0x2135c208818172cbdd606a4302c86c1bce01e0cb44042cd886b2028ecb4f5c8542e9cd1436842482ae5124e00180f62448b0100008487ea43ab764a31ed1872f8baeb5b9c15021e1315d58e9cabea2136b9a0a0cd3c4ca4bc0447e12f9da84a3ad9b2cfa9d57d215e568637eab37b29b0c4cc07e1e6d65bbf30) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf3_253 : At nearGapSeed3 7 253 :=
  advised nearGapSeed3 7 253 (nat_lit 0xac43083043a805ac8c5eecce1f98b283ac5f64144de8cc72389052629300c723670375a6a422328c44fd42c14040257eb51aa74b158d92c3c85e4c555687890292d9e50614a78733112b04d9f5f65768badb6faffa4b33fb7cf312d8784b9c135e76300e87a825e88e0c07a84c0a97fda60900235d526943c0be34158fd6000e5433690b4044c307b6e43bfd2f9eba66ec20bc6df74932163765f0e137020179c0827a4a02215fe03cf478c1642ac76400280b01c8cb8a4c058d555faa630d8106c4f09e123158c1f89352cc2153a87c02984c2b8c590d800d57b9f78e7c155042020080c66a864db713629681424163a9238caaa13e73c3b1b09412132dc7f09128122a89c0782805afbf034e20e181812bedd36fe35d80445325a1a8d28889cb9e042094c0052a9884b6c6d8006d16003c0c8eec5de5a7de6509ad158e0bbdb3e2ab6bd6138e8fd6924f358900a5df) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf3_508 : At nearGapSeed3 8 508 :=
  advised nearGapSeed3 8 508 (nat_lit 0x49b55c1c8cc7ee2bb03ebd2906730a5bf21e83140a090e208c25f6fe4863fb59aabfc48989a3f1c2816a57f2ee660d60ff1c6bd00dbee9870efed8a1534998954163181eca3334317062c00143115fd586f486f85df96139288226967bf4d28e44a09b2d4921d2914196c1c9a0fc0be92760f3d28cdb6f36e5b4e0876c06cb79b2cb0c279fd5d81080fa68d7) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf3_1018 : At nearGapSeed3 9 1018 :=
  advised nearGapSeed3 9 1018 (nat_lit 0x880080b4375385796539c910d0632d7cb9283b29405df18782c219453cd80983805b0eec19b232528bada20023d0fd9eb4002dd18a2dad6bc27d4644b0e8117a1600c76402b8fc455a809d656060e6b7ca40447a3cc222770b30f8bc4d1c543b0a5ec0e046a016402263b24143c2820daa2846303722121e111b99b49a8450b4660464121505a4beb238c2286a75e54624080024b8) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf3_2038 : At nearGapSeed3 10 2038 :=
  advised nearGapSeed3 10 2038 (nat_lit 0x25343d93802fd8f3a44307a4660b46d04e06696979c2ab033b9f160a834614d0f2448ae2bee1e06cb783882b32c3e182def254440b988d2f3a0327b18bc07e6161536d15fc5fedc0de9811bb3ab640b1e2fcfacb0e0011c46e4d844301a87c24e15892bd050f345d451408ece23040439bb1d3a6cc1f1805c1d7) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf3_2039 : At nearGapSeed3 10 2039 :=
  advised nearGapSeed3 10 2039 (nat_lit 0x11a1f48e8a3a6375d2c16eda84090de3377e272ea580011b68353f1ca95c174ae0af422102198dc82ea0d605345a72d7e13879036c714bbc17519577d6aee088e6eb44afff87830735065d618f00a1889b1480404806f5fd674ceb4f4610475d17fa0a3362697cea8c0b42207e006f7a6e6ed35a10a119ccb0d7d680884b8b6500f028e37ee66f16608606c4c050035a79e257c9d6eef47650eab3c192e27a195a2b1518019137cfb0bed82c071840d30819933e32e6c1c11ec1f54a8e804803c3250788255e507ac0bd5398edbe4041a320d9a578e51dc2909756cad234684a93874073637b0c788381f26441e3dc66e5f446c06d6a0884ffe972fb8cbe5220c3788d13fc87278c277b3b0ccd200dc950feba1f5440395) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf3_510 : At nearGapSeed3 8 510 :=
  advised nearGapSeed3 8 510 (nat_lit 0x46840134435fb68d257c77c11632605e676146a4f20bec5c8706661a0438409d440ef0d287f5b300baf0459bbf030183155800a470208b2242161c034630a8212be83da5bfdaa604226fc310968d01c3769817e1940812d6073ae627ab218c41fa21f00246d6d000be007445c38605405833453226e89860103bc998c5aac359b7ff16cc01699240506c62c7bac72d93d4d5) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf3_4088 : At nearGapSeed3 11 4088 :=
  advised nearGapSeed3 11 4088 (nat_lit 0x441840053fc6dd401812c1669b340d88f0a36444ca6c7471408add03a1337f) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf3_4089 : At nearGapSeed3 11 4089 :=
  advised nearGapSeed3 11 4089 (nat_lit 0x273d3a22a13f3316bd312204714fe6b6ba275ae6ad3881041ae4574c23400664d49d5ca384ef2a8284ae1383601f790432) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf3_2045 : At nearGapSeed3 10 2045 :=
  advised nearGapSeed3 10 2045 (nat_lit 0x251e386929284c1056b60067151bb23981702008b4a265613d71e2001e85ca12271bcfab36971aa613f4297cda4a006ef660a3bcaa456069d5942b55d31ffedb60960a4ca91ea6c33127f06760ac1888e1e79ae652389033e16ad2152a03f355314a27024376a343323aec2f2060aff84b59cc3ee6895f815d0f20f1a6340f6304961aa144c8d18b08871355868c0c14bdb5cd88153047ae780a3314d0a1807c0f2fd63e2017e5aba0d8108241f78efef7e180e3c1e4abda2c88428149e0c0e49e8b9ba324931907295e56d069e73d4ab3e39f7ec88513b1b020c621953c401441dd70ecdef2fb3a2d5527c0244b12d05893d910d80fd01dfb317c3be2d2f6ac295b5790a91c01c6f0d87589000192094c92257f29ae68560c8143033476ccd3862f3f00396954bf6d85502ebfde8208321edd86e85aa0e6ec76788460434ae5) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf3_2046 : At nearGapSeed3 10 2046 :=
  advised nearGapSeed3 10 2046 (nat_lit 0x2ab9042fcc0701f6f5441c4ab9f41a69320ca9c161ebed31382d8a0c0404ad04fd807d09c38acc93008c5134a248c36fe30d1cbc11f50019c76d81412e702b563596fa0df2cf048ee86cf018361c9fb31203521927f91920790923e93cab00500ac103c0ac16e1a194f790746f2b8340dae001c130dae1873c0cc0355068aa0825004d4ae561065741e958b7e2645b1d3d8109cdb2c8663527bf9883f4ec9f6ba65b77070bc77c071868bd4006a38265286572742802012de330d3ec8a650aa9a210331017b15f3931cd922818c0dc351be494094d9190422b11474159c42a04600952986c7c0ced887d9651f8902a69a18438643fa4ae611200f4d) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf3_2047 : At nearGapSeed3 10 2047 :=
  advised nearGapSeed3 10 2047 (nat_lit 0x254077e3bad9facb14e55d00c39d4b2143784504b83aaf1b3952a8f7060a533855446b6d80334a853f4d784c1852f071b94a4a5d924e6f3a334fa0e4c6640834000b2b0a6470743c7478697871c6de8c8c19e135413a062464328041d1e7735b27fa3248360f38d9fd68b5012574db4480d3bf0c0583ef3c8de1d2bd1a72a0620df07ec068150ca478f056109e434cb0304d6bbbc6d119bc3a561d520a47eef3f1b76813b5c9bafffc51a68d7d80f92410c18bde8af25000b3c961872491eb9a2e983f16e304007269aacab844a0bbfb5620adab39ce9416420513a6539f670d4794534216339476618c62946ecf608bc7fd40063305fe21764e20761b619a6c5812b3bec05c2bdc48788fcc5d43336f3140f20d47c12b534e58f365003821eeb110c854da48265c80ded3c032dd642a433f9) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapClosed3 : Closed nearGapSeed3 :=
  (forkList (bits 0 1) (forkList (bits 1 2) (forkList (bits 2 4) nearGapLeaf3_8 (forkList (bits 3 9) nearGapLeaf3_18 nearGapLeaf3_19)) (forkList (bits 2 5) nearGapLeaf3_10 (forkList (bits 3 11) nearGapLeaf3_22 (forkList (bits 4 23) nearGapLeaf3_46 (forkList (bits 5 47) nearGapLeaf3_94 nearGapLeaf3_95))))) (forkList (bits 1 3) (forkList (bits 2 6) nearGapLeaf3_12 (forkList (bits 3 13) nearGapLeaf3_26 (forkList (bits 4 27) nearGapLeaf3_54 (forkList (bits 5 55) nearGapLeaf3_110 nearGapLeaf3_111)))) (forkList (bits 2 7) (forkList (bits 3 14) nearGapLeaf3_28 (forkList (bits 4 29) nearGapLeaf3_58 (forkList (bits 5 59) nearGapLeaf3_118 (forkList (bits 6 119) nearGapLeaf3_238 (forkList (bits 7 239) nearGapLeaf3_478 nearGapLeaf3_479))))) (forkList (bits 3 15) (forkList (bits 4 30) nearGapLeaf3_60 (forkList (bits 5 61) nearGapLeaf3_122 (forkList (bits 6 123) nearGapLeaf3_246 (forkList (bits 7 247) nearGapLeaf3_494 nearGapLeaf3_495)))) (forkList (bits 4 31) (forkList (bits 5 62) nearGapLeaf3_124 (forkList (bits 6 125) nearGapLeaf3_250 (forkList (bits 7 251) nearGapLeaf3_502 nearGapLeaf3_503))) (forkList (bits 5 63) (forkList (bits 6 126) nearGapLeaf3_252 nearGapLeaf3_253) (forkList (bits 6 127) (forkList (bits 7 254) nearGapLeaf3_508 (forkList (bits 8 509) nearGapLeaf3_1018 (forkList (bits 9 1019) nearGapLeaf3_2038 nearGapLeaf3_2039))) (forkList (bits 7 255) nearGapLeaf3_510 (forkList (bits 8 511) (forkList (bits 9 1022) (forkList (bits 10 2044) nearGapLeaf3_4088 nearGapLeaf3_4089) nearGapLeaf3_2045) (forkList (bits 9 1023) nearGapLeaf3_2046 nearGapLeaf3_2047)))))))))).closed
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapSeed4 : State := leftStep (rightStep sN773 81) 82
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf4_4 : At nearGapSeed4 2 4 :=
  advised nearGapSeed4 2 4 (nat_lit 0x9e9b19e568e33d067e3006c935560a002468b7ce31b4620e878a585a2540657a009aa2c0fc27385e4ed4285e73d0571e161fd3165760f32070d7eb6280920b1fe659980cc0017fbb6ab9cc381672d980eca20265f606f0ede551b1b18c519ca7f8701cd0c90b6ef963c0868938821054a821b07a7b00fe4041188155ed4082f2c5c226d422c96013d8e1cedcd45f99f19a20ed00569729889bc36b8182bf40a433834181884afc09a3cda00e93cb3a20422a8261c7d5522765a267e50a29689dccce6cca1c7a9c4026f1fb3afe83479e2d4ca300abccdc1522364aa155a60239b615c716b1ae9770310840c7d2d8d4a92200ab33c65081c223091744b69a5f6b495e8f013b0b9968e1506f31f6774240db407831870c149ad12e9d01e3a616069e5305627eda70160a0a983e85ab540af54f5c23205c8a2b0001ee757b0db8011a6aedaee3894208263bfef7b5c240d961b7382f4000f63606c57e08019510bb5163a039) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf4_20 : At nearGapSeed4 4 20 :=
  advised nearGapSeed4 4 20 (nat_lit 0x2881e8bec9bc5d6703ae7faf988094ef3991aa965e430b4e26ca1229c0d46abd9c23fab6e808da9f7412918c5a6436a903de24227da99120f50dd1ecf049ce106d7c661104f86b83f81808b02c02d2e2e) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf4_21 : At nearGapSeed4 4 21 :=
  advised nearGapSeed4 4 21 (nat_lit 0x21580634016683e8007193fa68df5348b3c2e2941982be8111b71875959dd00a010f987e74644a83f0306e04fdbf6617760363fb6831ec0882dac0b913c0656885100028698833d110c05ff8fb836f78020106007c34842f01ac121ea35cae0a5ac3cc60ee0602da1ee64548862e29b5a60d230664cc08329f7c29eccf7a762f57917c010951986411331ab1bf2af1c4cdba121f900e42aea95d52ce4560462de7ab92d1e902d00c0324410002b86d6d5fbd29d5799a1029d721e6f187fe42addb30074697b2331dce408c1128ef0e0c28a6d4081d0b2a6c04e6592848854c19b8904142b88035c09c990e5fb2069bcf764bcf100489c3d0dd078081890d2011a2d12041f9f5ec8be607baa96c7f8c3ac28050c32232df8196a02a952a6c4059251481e4082691d2dbcc0789e48c3b412db3c4fc100c6aa60a5b150076b031b21640a0e0a10d0c3b0f7bd7c846f7302a098d82516cc8952af2d188cb2a3840c54f6e809907ac422e8b895e46437d3cc5c3806769bc8ec5) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf4_22 : At nearGapSeed4 4 22 :=
  advised nearGapSeed4 4 22 (nat_lit 0x7dd7cc9a2d3df32a65e60d4b1799952a186f3b08db2f01a94afb2066850230eb343f5d0f02b53e200908aeb842106cf10f78fb96f12fd1495463e0455809a08e982540265013ac7240ec801e3875fd5d32e2ac5a109ea48942b356bd8c851f75c9d0ef3ca44c1c310b508f407ef3bf6aa79ba6490610cc2204cbf6801ce31c0ff0402dc713424108cc303d64831011859004d83642b91fc4a485a26b3a00f70e13249b1884895e904cb122a1810b8387523e813585a5198f4990a622d02fa8ddc63b6409002c2447fda5d8d90014bb0004cac8ec29a456aa4e0152a3ec3f5624a25393fda30db911f00aa8ef54350c2984be28dd116758b37b44b2076a2fbe6e2951a69dc08aa567644) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf4_46 : At nearGapSeed4 5 46 :=
  advised nearGapSeed4 5 46 (nat_lit 0x2560cbf5c82b26d1e3ae9ac6a0bd22e77968f54a4ba74ed4afa6c62603f5188f7f124cd42e86227aa1a09e48d9d04cc06121db2e280a1e5001c0011736b5903f8a130201431581a84b8000b7e4b479474131320eec347c4217959011baf110fd1b347f6d389c44165270d9095e6ff123848958211b1acb9b57be6a514387360d59305306fa549fe02e536068c1540b024741916a3828c44e0204289ae317c83202616036030ba8102121545bf4e9a7c9211c4daaee9f1cacc0055818df82ed1d6840f41215eb3057ce721624390a56fc961cb020f3a0f233c53156b552d166745c95b349b4014cda565c5c3ea2787eb926d576a80283c7a652) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf4_94 : At nearGapSeed4 6 94 :=
  advised nearGapSeed4 6 94 (nat_lit 0x435698374c3b0639c35a52fbafe9b5a5cfb33803f860f409f8a833041fbc3063a9329d558ba6a576510fa05528d51c83f6817d071991b96cc458747001598874724c0061581a30aeaa0c5657061af24e0c5008418cfbffaf45c77618eba3917628c38fbd112b59fa1be0340e34dc87b78de52100d20f4ef70939e2c3b05ace1a95090e2d21970f80aa39a2bb73a3082afa187aeae5da7c97ace28902915500994d9bfd3986f85c5494417114dff43b9538153422d80b43260e0521ab9a66611c24f394560fd07dee6e667c1b0f649cd5b941582ca00336850481607f79106459ca0248150f9f00594197cac09e502763f2608e1c7ddee1a3286738a0494cdf198caacf4619f62a39a7428773836868b37496ab6600c4d98236e74037c1a08a8524d) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf4_190 : At nearGapSeed4 7 190 :=
  advised nearGapSeed4 7 190 (nat_lit 0xbe35b602418483b6c619a0dda1c7ae4287254c32423d79b0f8151544e4abbe7017957d9f565623aac6748b1b367eca210149431c061831baed237151b90861fd87064ad7244b2200c14faeaa68080c26538e31959280ff0fce0245835b704581e863fb77c5c49e2524d54d94eea4806979c2238973404d08fd04a8026d6fc5a107598eea16f6647810250a0a902252a6182058360707e37180c0c30c1a37c0d80c7e83fc00002404f34ac3f34d3981228c42b443227c0030ff9baea3ffd2f0649a00c8325411a92c448e03982aa3b643aa52a98b749b4d4919cd169b2028ba41d51ab072417cb1194164925e6809ecd38460b9296422348400b0015924626c8f50bf4bc07a0fd211ddf4705f010396dfe5a2cb9e02f0c17b54b5c6764f0c52d824e92103231bec6f2532a8253ac7003454b07c20cf83a81d74c348095be6007caabccbe6d3db81a202f56d7344ff932a5415090a48fe) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf4_191 : At nearGapSeed4 7 191 :=
  advised nearGapSeed4 7 191 (nat_lit 0x1006499919d797219586185015a72559aa713ca92b0c60a0199530c1a7e54c635c5e97c2ee03433de129b7d280c88045eb815823c3cc1b25a83469d46a60f859041c5142905de6d44a824d0ba7fb470a50555a6395329bae783047a9af4a4258f255940706601265054cc6dc4541c8a93c8d1949c4c8080001d8141978caa27017f590daf03dc10b73c8af5a5530428a3c130751c81212510f398e9b0ac3401dd1e440001e82a0db9ccd12d9b40500310cd06304758c992472413a156bc859351129bc981dcd6a4672904827bb09126dfc3dea07e851089) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf4_12 : At nearGapSeed4 3 12 :=
  advised nearGapSeed4 3 12 (nat_lit 0x1129e96006586e70ab598165879610101844000ae316cd6b72c0c6ae6ca1e023807aa622614681bcd08dd24040016c1b2de4aac92a0a8ef014532cf13b23c0c3f08852e437210da1e104cc524e4262758c3d031a0227080816f3e33e48281dad0e5b2a28da9181d00cb59e66331b7d60498b83441ea8dfa456058fe903c3c65818361f312576a06b3641664149d421afde0389107d94260b89d9e9b8644bb538ba057f) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf4_26 : At nearGapSeed4 4 26 :=
  advised nearGapSeed4 4 26 (nat_lit 0x207b102891a72dbf9c9288332700a8f510c2b7dc2f22042d5106d2fe5e5144f98bb29f8636f00f4c076dc9ca9463fef52221c0b1ea000ed611a2202110076575398119b50ce841aea603667cc56c0274623baf1e6046788c42310532ee5cbe0eb85390250f7ba583c2700f83e1c20680fa40f74aa3ee88b4997e78ccf0f82ce89e0f1e01e86c7a8053049bc40603808419cab814599d43fc4e718c6332243f85fa603e00c7a0bc19ecddb1bc74ec65096b3ab17eb6f7f37c6df00a3d0dfc81a09bae1e22e1a) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf4_54 : At nearGapSeed4 5 54 :=
  advised nearGapSeed4 5 54 (nat_lit 0x1fc4484e0e980fd99865f7003f466f5a239b88209c44e93908d34c4c3e2302fc1ec5e279af85da87b0013aa83cf501bcc14585a20954653bb08c262e8d00f0280700551f20b035c1a9aa078878b20c3e2771b1679001782940325827c5aa7631dcba031a996ab3c2b2e56f10d9a3f3811d3d241dc824f434547a1d786f21798aba64cd9d87439421eb10723690e7a7442ad71682601806929a0005a632df4465100043c18d2809ccae4d2d8249b72185c20530001149480319688039844a910d41d0a04ae7a97) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf4_110 : At nearGapSeed4 6 110 :=
  advised nearGapSeed4 6 110 (nat_lit 0x71d99a859ca238147e6206201ae618d53c07053d143d4818a91b235e41bf0773b3d83e1d4f2303fd5d2f6ee1850cbd518a063db01a6006c3503a3ceceec343f9b30e4c0969c95ed18ac9a99ae1a380898a76a444948ab9e8c32b8fd8a2483cff9e26001b10cb2289dbc62901508a9e19d8d852e97f31bf29d0788a61de613201090064c953969e20fceb53d8d05889339021564ef9ea6e6062e4612f04bff18217db83950578b8c6f7f60baec7d5ba902c1786371162cddfc0b7fdf7e160c6d59644e0f2238c0565c340d668af8311e51302ec0896d26ca01c4903771e2b89c5b95b6800acf0b4e0406f166253e004231db5bc395bd285b) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf4_222 : At nearGapSeed4 7 222 :=
  advised nearGapSeed4 7 222 (nat_lit 0x9689200f437e41994ac4911cf682a0394110c043ac6b5522885adbc004298e5ff352d42608b1410b80c2817126c8020544a23671107263c6f543e759a78e7a23340dd177e2c998b920c96d1630b01) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf4_223 : At nearGapSeed4 7 223 :=
  advised nearGapSeed4 7 223 (nat_lit 0x38e5a2b91e82821fbc40a321901abbcac3332b92d8da01ee9c6861007810e48a407ec19a0b46f0b12f8820d28c20640959e1c01b3a4de4809ca63f15ed3cc750264f10420233abf4b9a021bc4ce5c89995f487ab061d49d6c00e69d5809e06c5d279c025b030432d83d208160b65f03676229abdb0680bff24f17833488cc335037224a780c180713329034191bb80190200866c76e8947ea0e25e00900d7229890ed5312e672861604230f1fed290580190590680b7b0a508dfa4ee47b06da7f0421be640ab83bbd304207644150410d224a480a1ac8e0d42207cba510c59828f3a77e733c8847e41aa25a2cc0c3d8953e8cc415b80022123aa4209b2db6c80d0281b806236adab60716f2e89617308cc88400b4011114ec0836438538e4df3dfa274024d09b05cabe0e476629a44c21c10079e8e46c3cd1ba4c882ce20801956bd12ef415252cc81bdd1f9e6189864867e8a325acb51c3208fe0f098365d980864f398481e06c0e0180016a) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf4_28 : At nearGapSeed4 4 28 :=
  advised nearGapSeed4 4 28 (nat_lit 0x495aaca36966500f33a0c16f5b13e612a11231fa809c84e74a87829798efa0f48dea2287cc1e000645fcfb19803056f94edfd437964f638e5f459987b32b5c0c03f444ae06e79e4c19a4e2751a545e4fd4b2d82a157af2cf60e3458876ecb42623dc429926a17881a9a34a8665b270fc4402d5f0d87add9780632d082dc855e645993b92845d3c86bd844504b8e6e576eebd437438dcff50985e1aa700bd97a01ec7232b2eacf) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf4_58 : At nearGapSeed4 5 58 :=
  advised nearGapSeed4 5 58 (nat_lit 0x84421a133c3183127104f7c97255ffa01e010a2a246899700585b0a34e1ec2dacaaa45802b1590b8ea55d53caa0c19b4219a3000c534c0359b3428f29b182a041866264588096a7f83dee92439e31388001b1fe65f184aff929e0779800b81a83c4b040c4e94c32c541b4214ef7905c623f4ac3b8c0006318a204d1515ad76e93d6cec89d9f6c311d26448733441983a00607f8c0bd37628b01e330d7630d7fb3f1243d859f504c5cbc40e8a1ee49a052b899bb00e4c84886302438900d450a18103f3ca8179ba210c4a5243033e25ad4d28ae4a0506980280b3fa35198a733616c68a091821a20aecc022830b149c88f52e27ebc94) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf4_118 : At nearGapSeed4 6 118 :=
  advised nearGapSeed4 6 118 (nat_lit 0x1c0256aa06c527d1342061c11d253bc1070070096d791fdf86e0deb33a503cf3553b5f1d9c658757c2c83d288a3fa44d432a792186d86485ebe3a374f4c900505bccc3961803e05a7770c8df32bc3bb76726d86062107e03463b52c43453247e4248356c33d026f1563a27ad607aeda9fc520ec432ccc76037fc0772a05254902fe280f693f7d31babd4627636f803069000250330a56a832b2d4800e611220c6a) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf4_238 : At nearGapSeed4 7 238 :=
  advised nearGapSeed4 7 238 (nat_lit 0x91b0103b76d130e1f043881c252c673219bb25f8cacf5b6ce5c828cf431dc26a91813d0cbd46001e18a04d341360443d95e04de0b005a8821bd70f034ff2ec3c04c83ddc36204116a083281063b396b82f08e205953a4888578b24076c068c097d5b0be0bcc375b287a15b3e71f0bd48262591e6ae208154298048261377a412d5a412e2846e0ddf9e301a0b81d6153806b8420a47af849945692c2d3943dba98efcc171f4b616b7419110786f62192048b8a36f36adf61a18f062547a) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf4_478 : At nearGapSeed4 8 478 :=
  advised nearGapSeed4 8 478 (nat_lit 0x236919d21e4093718ff2ff5a82170d441af11e5de6d23c5c660b3637b44c5a8032351f6cab6b88b0db4e2b6602b86b1ed9eeb0376cf1cd09b0fe7b1a3722ac0c82b1b6247a32a1a66d099b0321e5bdcbd4e92413e70f58c11cf52018091e8e2c601349e4f7b13ae37930d050248a502b98a041c13007b920477330d282f861d60894b49) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf4_479 : At nearGapSeed4 8 479 :=
  advised nearGapSeed4 8 479 (nat_lit 0x4de776fad250a3f398409428430a0dca3534032f8c887826fbf91a7b69b91e5d54357a64c621c024650ec267f1699d868d0074f0d7524abf7303301c4c8afd09d606223305e5bd5fb713813d020f13ce60612a36ef3409eeb103f388961329c8e04c0e0da6ac77b363c2e3352d648341f1e0d33780326034fda09f98080c907318cd784c93d0385e06cf38e58a3a0016afe1e8581015a7b522aa9c8076d40143139fd8190aebd4cb340800216b84f493b92d1b93648b6bc4d950e260203ebce0841039f81ff0438483400c60c28f5708c45e2c902298c8de451663a8f700bc645bb1001e4d8d71178a0c0dd4731156c14a91059885adf3cd50403b7b94037b9) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf4_60 : At nearGapSeed4 5 60 :=
  advised nearGapSeed4 5 60 (nat_lit 0x13d965b003e818ac6b726e60056525f6153d377ab4a7dd468a9cdfe5dd89480886daf3130650cbb3978fa8a45bf7f44ce049621c159a66e87c6b40b3256878080423216608c5c3d660801825147821106440c01d0039bdbc605a84bec005610c755cb0585c3fd8014758fd01600318ebb8382ec96e534c3109978488ff68776888d7ad492a420343f41610944193f5f7184c061036116def5bc018d0fab54a27bf2436819978c20ad3ef122408138f1a0d4902201b710799b560ca1c1a0f7a069de1b30215084819e702c00df803f2b218dc5e077cdd2207e20608f063b35811a053b754c0c035b58ae224d28615c3852192637e18c80166fb342020440dd8f4a7066e) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf4_122 : At nearGapSeed4 6 122 :=
  advised nearGapSeed4 6 122 (nat_lit 0xf8c182373cef81de33da33282ff4949b2cba052d8be2408430ad44039f59a7349c081fea19ac847daf44886c5698388f804f6040816b5d8383d0d3211c030335db5927e24a1ad809f4e2f6a15343068708c856af1b4267f277b5307970081e718bf61e6e82e33143ad8be3c6297a2b6835754ca4af935b8231b2d1c9f446f82021064820403baef65d983db6c2d5204c0b7c8131c8cedeb8b4c0c1cc6787378b1b3ebdc63082) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf4_246 : At nearGapSeed4 7 246 :=
  advised nearGapSeed4 7 246 (nat_lit 0xe80cc287e00c3d61c5f4181a382b40465f47aadd0468e166336da7df91fa439c009ce03c1606b0cf466301f007c348017ea06d95db895004c5c3819e48c1c753cc91efe100d903750b78362b8258f00eff381302625e3005e515dc8fc3be11bea19931913f3182012c74843e7e326241b95e04fab86d87ef7b42fcc7804bd7a1af75) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf4_494 : At nearGapSeed4 8 494 :=
  advised nearGapSeed4 8 494 (nat_lit 0x9807dea251c41c1d3c37607478e3882611988fe7b0c554f7ba491b09311f0364362266c46b3f1be55408db10a743a75c619d880097f62f1b0d43da03702457b260ba9da3670c83066ee20124069ef83dc5dd8503d3e8400c06ae6071352948819bb04d40081b882584035a0e57eccc1774c27c1fff1a928014bb8df28e390f4e2780c482e9a8c9201451d5040dac0f6d259b505331ec835c7601a83d4827b243c2bafecfbc72b93863141291516c68ba5ea6ff) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf4_495 : At nearGapSeed4 8 495 :=
  advised nearGapSeed4 8 495 (nat_lit 0x508d0e7a100a50070402988806e50de260d7a165f926fc31812094cabe40d150c8133352d352080117d62c409a2f86081908109061831dbdb07720250c3ac3c2a21a157011176df6c4a90a9123fdb0ca12f719b2bad9a484ed9a0a83bfc636bec706f2325b80a6b0946fccd58cbe52547fe54da7f1932e1f9d72b80c94f694beaa6c4d7761b6015326e7c964460b591f0c404475316256c029c82f2d1d9019c2e37d18123c14ba6620784ff57bf4ac3fea29a08a09b240fae69a676153878c0d28d55a8b8d5415cc6004f7291063d461dbf0961d4da0194ca04688e444078c0cced986b673dd8ddcd9f38600d7ff5a17853dc0286699813d0104b0d1a576f227e4a0732a8655e5e20f850c1292e) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf4_124 : At nearGapSeed4 6 124 :=
  advised nearGapSeed4 6 124 (nat_lit 0x1c2aa701920e5a060d0020df64b51c0c5116361c54c21a4ca053e048511501a9513c096a5edea22129a68df3bafcdf53405a78a500512452418686280f95660426f0e194c5985435acc34865355eb610c94d80ed08f0cd00890cc2059cbcd0b90c6b3042fee55ce182a3eeaeb9233781347c0ac18112d) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf4_250 : At nearGapSeed4 7 250 :=
  advised nearGapSeed4 7 250 (nat_lit 0xe8d086052854998aebd0514892392af472ef60052fd5259194e05ffe371a708b8d12277bc10b371209a9d88118c034baf2633d4032040cbaf625fe834216bd3c32071305215f3c6dc40c0415a1f8c0a680135fa16fc88575ba0ba43f974f0f64a325f9a1171e4a14914c8dedac28fbaced5dfb57) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf4_502 : At nearGapSeed4 8 502 :=
  advised nearGapSeed4 8 502 (nat_lit 0x4e86f4f1a15b494381e2d57e2333d9108403adb9a71d0077c8fcf2c49668f29af2114818a1612617bd66d8e884ef86d72665381e3afc64da492a092e4553c03f29cc4bec5ae9e0934800d2bdfcbc351d0b13c466a4f8382ba560aaa86c41da6e3ceab28c2fe259c5b33c540e93cd58f04d3d027c08040d06f039d40ab1231ad87816f00fc1c6ae16224060c992657153d0e726028417913b89ede3b90697030a2f48ea8c15cce5e2c55b393f1a6420909c8a3c3ba006b6a8938e30dc19e6aa7ee73ff334ba7b6a5faa877ba5348e6a22247e92) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf4_503 : At nearGapSeed4 8 503 :=
  advised nearGapSeed4 8 503 (nat_lit 0x2294c00c348259ee4f3ac20d0aa2dfd50c2fd55bafebc14377c9e833be07017316c84c31153d05b047dbc43faca0968183d630caa204243f64133b7d683d464070aa85415a05600e10de02807d75d6d6774039e4455439fd95c0b60509baf7803b6c6fb9cb957d59275fb64ab8e61e98df810cc6f32513002d0160b4c0f8cf30060d045578075361113207687a7c14780a329c165fbd8516de2a27c3c7377ae6b80dfd25c0325c9cd1b1280ed013f376822) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf4_126 : At nearGapSeed4 6 126 :=
  advised nearGapSeed4 6 126 (nat_lit 0xf82bdd911e02213fdb04029b3b06b1b3b21c060876dc022835a4d3a063234dd470126152c40bd3b132d120ce4d7f6314140e9b003f0f046825a5e80621067b07aaf140b802c01e7bf5e51e0078036acb1ea046ac57cccdd5cb0329706efcfca3042a082986004cc03dc656cd02e1353716514ca04059707c1e06199e763b840c14250915c0546552c7f9e51b27e5ed8eff931e4ac175ffa32f26733f270ba5c4906fd2937a8e8d1002061b9aac65d7021512ffcd18a02ec6f6f191be81a663b821b483f96f8570380a7b18022d3453e3d9c387ae0086b95f9b47224a0038a8237c39b0299cbcc80009043de3ca20d6b8df71c39387e350626087bf48790a4b819005e0d17eee0ae6636fa004b14600e74bd8b259a86c19c982588a38014f6b1497823983bfcf90c2b19bddfc95861f9ad00b83683302a800015c98993460f9f2fe578ef0002c221c7044c04487146f6020816d10c60e58478dea030d4087d8923f500b608) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf4_508 : At nearGapSeed4 8 508 :=
  advised nearGapSeed4 8 508 (nat_lit 0x80c1e1151a0694324b6875ccd2c7ed175e13dc2705bc0cd278218def195b4c19cbc344606b003d0025b7e66e72bbf2628006305d82994d0fa29c009d997bb32ccc0e9821c992ad5062e8c42800180f3b183e7d0461fbc71a8d8fbf295e7600f2324d25f3311ec730bb) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf4_1018 : At nearGapSeed4 9 1018 :=
  advised nearGapSeed4 9 1018 (nat_lit 0x738eb81762da61a09fab01a661edd1b09320cf5042004d5b983ff53492ce40af659de8650dc03a21d1c038c362c107e01858638319e248f117967be62c3d05b3f882633e6690f80e23f4651b55603f2016d0843e0ceae181ca68ace37db103802d0cc21fa57c7a5a373ec52712051f5b2dfa978c1200fbc15e0669d877b3c3a7b0c7) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf4_1019 : At nearGapSeed4 9 1019 :=
  advised nearGapSeed4 9 1019 (nat_lit 0x11cbd60e9649fb001e7f8000566b9738c6d13040798992a241a08de584020003e802cd841315e195b6322f4a8002730dfc2e0c291eb995a3f7f3b6d3fc1210cc18200306950246d01d98027088d8c1a140e04348d3813f577b3fa0162d16e102278489c02133014d45362801000fd9f0220393ac348b4c6999f43cf08a6fb05913460d59f948181e2b023bbc59e47ae393dca58ff83cdc17251a72ab889e430e19806011cab17818513c851171a0a0daf100637a394def02f030598840260cb5cf8f1e9ecf60e825f2d0824629ec6418da6515294120ac01b1b3457da7e0877f5c3e630aae7b43c230fa5ea78887b31a9e56) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf4_510 : At nearGapSeed4 8 510 :=
  advised nearGapSeed4 8 510 (nat_lit 0x729d9f36208e17403290176c7e5ccf04a3120a72d29130601f4a06321f025639ec1d201ea58029ec8e392d378a19030dfd08710831ce201c34c0b89cd23d6044e180884613efff2083cc87987d0135700057c4e0d7b99ad78b11bc790879f608905430e55902e5ffd5c781810266bb1ebf1431093393124e036c98092039219b0fc74da88ba600b61b23ac0d813ce1a18512d4e66f909e8779302816f6d45731bd52eeb205bf3864dd60396410c05b75c28a745ec3ce2c28118b6d624a7aade14c0c81142431014134a5d3009602a920467ac34037fa663a12af827850796571563523ab876d2c99f0bd0c6f2d98fb00a0d48931a699095ec052d584e4a42b80ba62e5) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf4_511 : At nearGapSeed4 8 511 :=
  advised nearGapSeed4 8 511 (nat_lit 0x983dead6c59581df5478bf11007f00296765410f21c6a1001e6e38dbd6af5984cf4668a925c4a4f1e7a2258c35e0741b0be2d80307bc71a4da29e5df679f4fdf01482b4c09cf500d4c7777b3791dc1d7223d44648d09217f0c3b9210cee42338eaf186901428c01647e1b27118d80386976b6f341a9ce395ff71918600e79b219a8e26c3882e1b20ae26440cd56b2423412bc180006868224e2c1722eb9c50a4dc0f0c9b613cb4a218f0e70391fa05e6e9ee2081101e7aeb5ee77280f1512e0ee02e7de36838924dd0f3f2065d96a94b2074070121922bbd865021fb27afb819448ba7973c7c1adcb610598004b) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapClosed4 : Closed nearGapSeed4 :=
  (forkList (bits 0 1) (forkList (bits 1 2) nearGapLeaf4_4 (forkList (bits 2 5) (forkList (bits 3 10) nearGapLeaf4_20 nearGapLeaf4_21) (forkList (bits 3 11) nearGapLeaf4_22 (forkList (bits 4 23) nearGapLeaf4_46 (forkList (bits 5 47) nearGapLeaf4_94 (forkList (bits 6 95) nearGapLeaf4_190 nearGapLeaf4_191)))))) (forkList (bits 1 3) (forkList (bits 2 6) nearGapLeaf4_12 (forkList (bits 3 13) nearGapLeaf4_26 (forkList (bits 4 27) nearGapLeaf4_54 (forkList (bits 5 55) nearGapLeaf4_110 (forkList (bits 6 111) nearGapLeaf4_222 nearGapLeaf4_223))))) (forkList (bits 2 7) (forkList (bits 3 14) nearGapLeaf4_28 (forkList (bits 4 29) nearGapLeaf4_58 (forkList (bits 5 59) nearGapLeaf4_118 (forkList (bits 6 119) nearGapLeaf4_238 (forkList (bits 7 239) nearGapLeaf4_478 nearGapLeaf4_479))))) (forkList (bits 3 15) (forkList (bits 4 30) nearGapLeaf4_60 (forkList (bits 5 61) nearGapLeaf4_122 (forkList (bits 6 123) nearGapLeaf4_246 (forkList (bits 7 247) nearGapLeaf4_494 nearGapLeaf4_495)))) (forkList (bits 4 31) (forkList (bits 5 62) nearGapLeaf4_124 (forkList (bits 6 125) nearGapLeaf4_250 (forkList (bits 7 251) nearGapLeaf4_502 nearGapLeaf4_503))) (forkList (bits 5 63) nearGapLeaf4_126 (forkList (bits 6 127) (forkList (bits 7 254) nearGapLeaf4_508 (forkList (bits 8 509) nearGapLeaf4_1018 nearGapLeaf4_1019)) (forkList (bits 7 255) nearGapLeaf4_510 nearGapLeaf4_511)))))))).closed
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapSeed5 : State := leftStep (rightStep (rightStep sN773 81) 82) 83
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf5_8 : At nearGapSeed5 3 8 :=
  advised nearGapSeed5 3 8 (nat_lit 0xab2f2016220295b8d33f3ffdc34c1655832850ccd60d5c968d16428eb01bc8ccab2cbcfe9305285135f3c10d96103c8d007847a35a906ccf049e56c102be6238e70a084079043480fc3554013191c07aa04f0d446aa5b0443e96eb4f1a99390cb41001c13b11) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf5_18 : At nearGapSeed5 4 18 :=
  advised nearGapSeed5 4 18 (nat_lit 0x460601a67a8166b07a8cc20a72d390c357aaddd192821c497ac6028ee3c4bc603c001125cba20cd4984b8c970c2a74e4d46457f96fcc0248a210610742f0655ba222aea4259f2543cf5) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf5_19 : At nearGapSeed5 4 19 :=
  advised nearGapSeed5 4 19 (nat_lit 0xe5209bc9c1870cfd24562312d6794502063bb3688150ff1006a0054360e244b2927a966b4619648c3208f19b20e08169e56008606b5542067c6fd4e2ab16f86f9b1caef42e54b710fce806a1a11c2230ac1346dc957ea05c355205474060538b63f01377295e83aa7310197ba7a8f038d639d14e54181842a984ab6a33338f03842d4230141cacc6048cd0343e3b3c14c701bd2c3a8fbe7d1ea9542d20bb52de4084a14f7bb183322ef54416786771c68bfafe80a5b4bfd7dc0a891b80f7f8c2447621f74465d5e00a608c2c85424057031bf3b060152944da6029bd1848360ad6b5d9e88a4657f77d8c30559c85c662f75007c0258abb290ceb9271374c4e13904993400d0150c44a3f3c02df13556f0f61a29e70fcaaec5b4e99b09ec9f90543659b5983ca7a25aa85d739c3915f9a918d8c80f720dd66b56501a1e50496d94c2b11cf3d0e8e184dc9c9576aa84053db09829c5c4214d58c01730440773a41) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf5_20 : At nearGapSeed5 4 20 :=
  advised nearGapSeed5 4 20 (nat_lit 0x54966e02308594b3021900c327231c859e6e2c950f0e8158e4da253713e66b4213c48066347025e47b36c3cc39e422d8506319296f370346c484998e0a13951786b7f26e9c17895a5130b3ef08380120dfdfcf1af) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf5_42 : At nearGapSeed5 5 42 :=
  advised nearGapSeed5 5 42 (nat_lit 0x5293d135674ac9bb0f4cc082dea444c98767efd10cd8e5ec80e106cf278431858c2243b4044e60fc660acc0b0fca999fbc3198c7800020d532cfc6686c861308f14b58ba532042f529be) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf5_43 : At nearGapSeed5 5 43 :=
  advised nearGapSeed5 5 43 (nat_lit 0x44bd18ab0488d99e3dbe63d49bc518d1539007b1accb5da2108b0b08500c56a20abbe0921ad62c47daf6d4b2364800af37d2884d87ea8a58f23274bd1ae2520183f64c0f054a98f0b0f8f7f63da3229d08aa1a4d12345186b2911a96f00117e406f051ec6643f12b146ffa8398ee04df3a9235b332c2fdeae127efdf8521bb1be2274b6ee2ab84a7b0c377a46852246063860865a705ad39970408ebc09745d0ab4a228cee0193b1a0706998038228f9b8040f71e98c5cd3cc54d500ee2f2bf307d3dd08429bbb6af71003a07059cd154798d84d8341900b20cbde21cbf1df18801c0c52808e67cdcd2701a44b162bf9860fa65d4703bf5f0a0f5f0a2cf217aa81637e060ec0d3a7ca857543daa42a3814f691a0b86605203ce11e3e8b3a30cf7b95fa0c053f7f05904c67eb84e5484306a24033dbb14768c93200c258695d5d446efbdd4b80800636b5b3fcdc1151b553cae66c3b) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf5_44 : At nearGapSeed5 5 44 :=
  advised nearGapSeed5 5 44 (nat_lit 0x98cd26610215d440c556eb33c52c381c883a4149468720dbd4106de6cee6c37cdf58a98b63ad372017d94309282000945e5b09418c034194f8201885a6d210c90f617cb0877f9a34660ffcb00e27d2a4869a2e94cc2587ab4fd8) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf5_45 : At nearGapSeed5 5 45 :=
  advised nearGapSeed5 5 45 (nat_lit 0x43c902da27000c42bc8d8f777ea0ad8642143c306a6f31e7cd02e83f8d0c3a007188e8d80dda2165f02482cd1410f701af1398b0bc70c760850d479dbe628790338d8507fa1071fa3dfcd369760835fa2530802b80194c32bbf29918c380bab3c5f94d8604240ed41eeeba7fc00ec28724ab15098a07ff4b73b36d458861b3217147344a55450e3d2520633c51c89a5f0009984f2ca65fc0f95ec86cc6784847c4dfba9ae5442f0ec34f7fe10c72c5ecbf2a0b47018f0f4468afc15a7c4980acc5779851e87c0b0ded34615600294c321dc81cc09cd98cd97b95e3acf71c9374092d00256c320d828073d45eeb80456553ad779a8aa0b1097f7e0696105a2072a6b3860e683d7d663be0b53022e541817231fb78d14e023686c3009c6a660751ca0db2627b50dc616d8b894c6774b960af41a38c1e61129ff4d0c805145cc8d345bf04ce18d38d6d) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf5_46 : At nearGapSeed5 5 46 :=
  advised nearGapSeed5 5 46 (nat_lit 0x3a01ccc193f3a762aff657548e3ee941c903bfbfdf5ed33ea179acc9f0e6d9d1aa4c1662590322972e0355de9cb3be909d5a2a87e76131059f22230577085621c6410217d6cea24050e47b9e835e82fe104e8a4e1986a296421d0c89ce662becd03d59088302676411520f598308e8026265d0d1131d1b3b189ac403ac00ca2b66480c1c4b1c3115) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf5_94 : At nearGapSeed5 6 94 :=
  advised nearGapSeed5 6 94 (nat_lit 0x1d334455ce3772515456d560d9e623906895fb8c3de360b9aa1e4f90350f95542c107baebca6e54d1a937a415c2b804731e50d1019914a1f9fa3a84102c2b5f6b78920ca107a396340c990011011fbb20a9da92034830044c0a04ace2530a2178806ff61fc7e9427d4a31bd1e0cee0520aa97d00bab3f96e281c0664ea41b9556811bc1814e2c82010fcc97c1053df96ee6378006e76940acec6495126205f318946070c805012107e8016a419b128c384465107850c8f2582d0175c808a722925e69ee94e4d4aaa1455000745555f5cb2232181693) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf5_95 : At nearGapSeed5 6 95 :=
  advised nearGapSeed5 6 95 (nat_lit 0x1278f011ecac840f451acdd84a21509559e01b5e1bda79781c5ca8e1858173cc18434476af601b8111244eb33a50abac7c548644bc42928a91fd10a7f3f0a08b0a7fff9b25f691413a02080e5f080d8320011020196294a96ab7d055eea12cb3cb4dbefb027b0c3ea6345cbbc2fc6f1e8ace14612ff732e0c7ea0f19e826be600ac032066c986c0d7a861006190060c44172598fc037790591031e9bf8b227b63f1a5c00024f7e63a1174aa0366d47962221040ac7a3ca9c1dee64069535931601b684466b81d9d60c5801e9d68c05907a487e7981b84685f517317498466836090ccf456a96571ef251e1e46b23075e66d1db4487a878b180b8e41591) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf5_12 : At nearGapSeed5 3 12 :=
  advised nearGapSeed5 3 12 (nat_lit 0x51d3355f0c3ee2fe3ae62190e3f0408fc8cf38044c3c276607242e57042028592d8bdca055c1090da080333212b06c230dcbef800cad9891a1fc4714f3a84fdc0155aedb5b89a8c673ff16043b0989f8cbcae4eb6b406da4a0854aa019c18100b41588936e13da6b984cb10c0c0434f221439a3203d80607e130887f948197fe70c0ca1e8374d6d973a0568c4da5c4aee95b339301c77eedf82e70128f6d05dc99a86e19783f510c90dfb1a27641e4fb3a53baa17ae9e03b14dd7a778c171f5be9dcbe489fb0046809939e30b510c1df85bf0980d2ec190c096296a6c4b13101dbcd24baa4318c1eab143d1273ff24c11ac72051983ea442101901241016d510866004246c0014066f777b3fa6f3f448aa416) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf5_26 : At nearGapSeed5 4 26 :=
  advised nearGapSeed5 4 26 (nat_lit 0xf89d1e76869e4fcf828e36bec2a0fcd4bff9821d47c1c67694d14c0072c3d113f59a62bdbd5f51efd07209a0e6e18bcd138629943782a428c300007b610f5ec01440e86c1969e8c1b93e0828a060a1708fa278ef04672d8164a800183d29b7d58657069bffc7a3c0134af36c084af7483cb77a236cc793a6986cc0746b3343a1bdb2e090e3d3ba3cb1ab08f135e8e5f6273b187911b093006248057894200c0dc066e0d5909d7cec00b3ec0968e63818d362136f59142b8df2fc2c04aadd531ab60bc38a1dab6302c33034a1d814c2fc3b5f478f1881403533d06786b4b23e002daf9ebbba0c01ff5e163d120adccc2610955dc8fc0e0287760f1dc0e80108f002186045e01ee87135311e58a1507f893c086de19840a08c013275eb37f20d3166458bc0d3dfb21210d8817c8259e813c084e411bc228aaf1f028e10b17a7006a341a604a5f9092c873f46c20634d0020ac239882c6eb0e23017) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf5_54 : At nearGapSeed5 5 54 :=
  advised nearGapSeed5 5 54 (nat_lit 0x167388e3b0a02bc593a4c742e46438813e0edad24ecec2402a9ec069094d22e04d34037128bcdce1512d0ff03b9a81cd504b604536e33d5210740188db951a008b604274290c93d1023e98060ed8bab316810502a726d3bc6d83897968210d1a3f3c0131df52309ec79c941ea8f88345c6e17deb7000025fe128b15b06ac564c0a190724a76484d2126eaf6789e0e06858052b419288a8d76e4c31807aae27e5302a94558aee0d37d01076d328021bb67beb00b1e1775e15bf22ac349a91e11b7d6c9984eccf0af33404a58aaba584c5c0f54e4811ce9) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf5_110 : At nearGapSeed5 6 110 :=
  advised nearGapSeed5 6 110 (nat_lit 0x1dd36700836241c40e48cd75aeab160fde4395b202c461e0c2fa3b88400601350279670ee9700f4453c5063098d1a76c0799add01c1b7b0687601e49878b2ed4d15da430b82408390d1e8d2a87c48203fa30697bd1df42502080197e981f9ac7c006e50797d0d257555600b56fe7ade2304ced94e6c183aa74a805242486051c764012c15d2e91c998fd8c6050c42366d2c2500e06d20d322045c00d86c6d18332517fc1abf865106aa1bd0c01e348a85a9a970805ab82a32821d3442448e80985fe97a97b0a47028f1470d10100ae18be2d421f95283b8061e3ec2bdf84edff874290bfb93a3023ededbe22f046063cd8d20fc01eea7469362d4) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf5_111 : At nearGapSeed5 6 111 :=
  advised nearGapSeed5 6 111 (nat_lit 0xe81a2a546c336728c00358786f63ef4b3d01f97c743810350f8c1fb1e08b0b1e3902251a8bf74060180ec267d48509e686419e5d958129fd322a7d98128803f8625160e04ae8a8de9f9b37136108e2a9ea0c09ec0c04d3086afc4dee7f5b822e111cca9098f618709f818831b49e61f890a75932dab0c33f421c81987d12fa29903a842a4f40eeb6b915866c541f8a96a9c65b142d51f17acd84c25877335de40f4002088012d64bc07d5e159b4612c40d3e9e3c0bc0813f2a1ef44c227d4e527451b0252d6a284442d41de0df6139e6aba427f2d6bae75d73d4851020b2b422024cbcc4d710311947e5870038c170e6fb0b8082a68a223452ab2011b15d6009e8e0dc025373d99a7d423d17a081332b13e8e719f86d83623e7a5e40898a630ebea563216fd39e01b44712b5c43f501504041e82736c5f16f200b7711a1aa20283ba998f93d2a26f629) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf5_28 : At nearGapSeed5 4 28 :=
  advised nearGapSeed5 4 28 (nat_lit 0x551ed96310a272b0aa8170fedf7e6457581e6078ccb2a0ad01d78a8f0800e1ec26c45a3033abb5981ebb02e7327fb41e90882d0839cc8746a127df901e5085940453c3d20167980e8ba381303200784064be1aaa23f48f404433a68303f9466a4d74f28445539e830768454441c162903431080c616049f15e3878b53f1cc3b43801e354ad50ec31f7ee0410c64506e) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf5_116 : At nearGapSeed5 6 116 :=
  advised nearGapSeed5 6 116 (nat_lit 0x1700935f98840625829b2514893f9844695604371484aca363a62749247ad91041edb3b6e984df90000a18ce814211369740e2c7c66f68c0aa) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf5_117 : At nearGapSeed5 6 117 :=
  advised nearGapSeed5 6 117 (nat_lit 0x58dea901000aa32120c421827776b9a78d0649c3c9f3eab137396f3eec0a8b5804b4c620490252805e9469ec542e60a3401a09e87510bd8d9fb42545ea150decdd54cf01d57269100ec1f7a12a5db792d26a6706420221d04805ed9f39d8028dd1bc90c0466c667031a92e7e9001881f9f4c891288fa35704d2f60ff81980c0006196bff0750fe3291d534f72e7ddfe9ad7e683c01556361cf5199c304f882ef84d5e976d857a27889da6f33b1866b0d08561a81f6fff33c18646cfde14aa7efa04e2a4261cca0d87b06d1a61a51334724c5dff494a0117f1ce4030170c466b013c9906bc919a9ea85dec60cc50b90587f43e2a605941ae0442bc8208b080ca38abc045c854d66690923e52fcbd27e4c426cd1ad800060f137405b2e008f0508f888ebe33598c4924b9e48905c563040ec1203f100e61514cd160e0c2d2e40c3d179096de130a3c) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf5_118 : At nearGapSeed5 6 118 :=
  advised nearGapSeed5 6 118 (nat_lit 0xfe43b6123a91030160f9037f871c9876f51d6197f731c6500131c2bdf444c6040cc90175742a318c85f000a1680804609262595742ece763ca5ec36303757190a8928263209c513ca079c66bc02e790e506c2e189fc94a4cbd85123002c0607a0cc18832720586d4309ff01081d046098e98f17c06c0c4fa3e0b58ef5ecdc2) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf5_238 : At nearGapSeed5 7 238 :=
  advised nearGapSeed5 7 238 (nat_lit 0x39e3218ca826708242f96c16814f198022484c4b425e0aa34a4360e5535b592db553ff4e65de1118bee2db22f72c093d88c854a50687f11398de4c4c8e3c5b480232f50c021dd2d1d04ae0f18a538393c0fcd848cd0283ccfee30a84263074f69486ef71460ae5551ebf99232159eb66c31d024b57ebc1892931fa12e6ef981b3e117897fa0b79c060bcc3b983090a2bc79ea0393680c763ae5ed6be0423bd95005a90b140120e1f3fa760023a5dc7d800277b5bf97216c3a02c6003d6846d08c181ac00f3b3e23b09a31f5a31a05c683fd901f63c025be72f60726d00541a190e780e) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf5_239 : At nearGapSeed5 7 239 :=
  advised nearGapSeed5 7 239 (nat_lit 0x58d249b3670a309823d7a834c936b3099055080e608625f4366187a56b86c1e893790cd05497a16501cb45783103401bc0d0721b330630f3425227101476150001e98c806c0c22ce1bf43e184057c0c986e56e4871e2c7391e13ca2302ef1040b55c187823c3c4fa915951960545e945c55e626b0630de1eabc3a8d2f5de075390c53274077ad129a60ec724359c5c089d54017195126fe00b4ca8203d22900dcfd36006786acd6becfb3608d990ac48981c1be0236c17ca0ca817fc46b06845d18523c8fb615d41c69a203279bfa4d5da4c495044f140da15a81786b660118ca2851855766c911ed4f06c5875db238cf87061a9ef8f7847f547e66c300a201a3d222b90f2413950283f01eb64f40b5f9a590bbe0a0150c5a6dacf321cb0fda2e84f4b2927aad844affa2808131) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf5_60 : At nearGapSeed5 5 60 :=
  advised nearGapSeed5 5 60 (nat_lit 0x2f16203ccc6f04b6d6ff1613a053f6e1b0fc7ce307c674a0e05d46e051c004ffe3fd3797f1f483c47c7687886960aa284797217e885f0afcf93f1064181054334720b200775def610c64b4aa32171e1e80d18389b1a1a6e3502637ce045d41bc6c7a61d307a57a624018c302a4120026b1f17262404984170c6f6f6c2598d0f4b5ca7c2cc2cb8d96c069deed0661a6ea16e3fdec7864fce4c42cd1b05ac90eb348b) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf5_122 : At nearGapSeed5 6 122 :=
  advised nearGapSeed5 6 122 (nat_lit 0xfe900c28181e2eccac20620ca4c01fcd52d1755c78c3967c982961f5844c10c28818e3b0624aac88e9795ac698ce1a1b4def0f38f48480511fcdb9c7e5f0373c620c119f20dfab9a58c6104261009657ced25290d13496486ea0382459bd57) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf5_246 : At nearGapSeed5 7 246 :=
  advised nearGapSeed5 7 246 (nat_lit 0x121ada442293c1c4c20010dfe87c2f5903af0082c357c4a0224dce12057a14575ab6d2568331fa2c811d9d374caf331ccfb2fe427fece8d74a904183c2b9910cb5e4b340f0eda1d4929c9a8146513c86c62b125bd19e8fb715377b8056e2f4cec8a3210e826f20d1ca1c05a82016e07c6f50b742e3082c5788c03600104e7a012d828f1abd4042308187cc6a0602b001b05f2d4ea854c6bdbd87f03f7274e4130c21af954f3c963b15eca213c0711946accc766b010f1a) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf5_247 : At nearGapSeed5 7 247 :=
  advised nearGapSeed5 7 247 (nat_lit 0x11b471d7c2943132598077d7146cdb762906081b81c7371493c8928b03118049d94a0e19465b1e23971dea65c6ccd2dd8be73c69e5ef78458e3c8849b5d4525f6d05295cf314c82a064c99f4200c2376190decfb88681e83f832fc8865a799172cf5870195b2363a07b4142ea7854af198346b1649f6d28f0c171b387400290784038b11421a184b507cc7b87c7c0c0985f36238d5c21b81ee7ce58a0c8c62b7c6ea1827ec3c067713c7019813074c19dc1584168b21f9a0041cbde422b4200d944ac34b43616e1603219271b0beb09f01ce27ca900980d500d5c366400761c1e0c3f28c1f538203a58d280ed4e883d040c11620b7859a4fd41e9e0bd8b800143d66b5000e9a1c15005a3c0cc7d8a0de64e4fd1075c8e50b90b759b2f320a8d862a64e13c105cc534a54e01180c046a1552a651141d5502233e1f0c32c02d4247c85489f8606e1908938d8cfc6ec028d3f0052cdc4048e080eb57e9235) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf5_124 : At nearGapSeed5 6 124 :=
  advised nearGapSeed5 6 124 (nat_lit 0x12dbfd26f8ca872c4a273f59860dc1bdf12c66a399bef1bf39ec219836dfaf328407a428c98b6534f77fc6ccc6be04be5c6681e191819c1f02430441c508335276d6012e91ad38b9e0683d5218491711be615185496cf015218d8e680141275d6307c846e70985e180dc3f9632d1c4c031b10) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf5_250 : At nearGapSeed5 7 250 :=
  advised nearGapSeed5 7 250 (nat_lit 0x1d39803900d4aa84312aa0f6560e9e9fe0f00558e61f00432259546551ace8aadd6e66cfb41828481281b2ee7a242830291a217fd51a76da15082c50f1903008f286c00b1140729c040ea68b38b18a7351) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf5_251 : At nearGapSeed5 7 251 :=
  advised nearGapSeed5 7 251 (nat_lit 0x1f707180d367cf20142679e5b4844ffe50c0935ba4f82a2608c415e7c98d8777e6484947b0f29857b6971802f1b9a7d4b8b8375b274308c06ea27f675d3f66070e5553643852221a0f94c158d76e562553a95b59ecc7b9ec3eb90a890fa08b30000e4922d9e100f0033269c78b2d803001f705f8e374f6070c77e20bf47ed98990a4146c3555522bc609e4a8f01810f33e92c64a4e4e03d9543d267d31436ac3a3d8689accad8dfabd005a22cda9293d83a029723c200d46550d01b50851802e740b3093fc5fd1bcf2cb46298297c28f5a5ff56a516f887e07e9384c1b98c3459b7a8a788109eb92c6d6fb1f40c548581bbe2a90f7c7ce8dcc81990a42179603294fa183c5d832da9b4e2ae741b6f819b2c995c24010e1be260dc761f9e0301210ca98d375427daf08d9351c2ef7bd42698fec02c634a2a9) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf5_252 : At nearGapSeed5 7 252 :=
  advised nearGapSeed5 7 252 (nat_lit 0x4c3cad29fda0644f4e0f8a56d346844d088729a0c36001886bb2599687c41d8228b3b3f1e637340530ae0242d4271dd620b4821b0c88a81edc4ee3a38b4de0e55925c18af952a86aa88b709199c25b8e28fceb680024cb81e4ea72746a261484ec520ecbfc1898b15004eabed23113781bf3247862bcccd71699302639085b6aad6e4a162c80de64d1f78c1746c10250a036b780408a61838245dfe91937864035708f064819436eddc486c1d45e186badb083eb8dad6016479223114c68dde03405897b18175d51862315b1dcb7c69677f07ad766af87b92c13c0269269300d3c4556d5e5ec2edc003a1de80c14f01e5516c7b72c7f17e6d275a878fdc2eec50458d1b244f5bb667434) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf5_253 : At nearGapSeed5 7 253 :=
  advised nearGapSeed5 7 253 (nat_lit 0xab002d227427fe50601358de0d9bb26c872ee0b72979261a1a607141521ee21780691973e07a198521210428ccc3194c4d09b1e632ab302a6080c05f93d3014bb88c5242d03013691b44011760f43153fe2cc55c00359cd787711994c27b0690f345614ee06d80065608f708fcf050f4e08fefcc2927b151601ca61b4b1df0c0695c266336a2d304178e6407320ad51f524c860223a8477f408b1a1e473d398cf0152b5410a6e0fd7d52a910714f34326200d35844069e00c8122f03d9f59c2898a28510b59087263246bf2a9459c9db27616e2b7b8e044b81912dea0015dd55d48c0635c2cc8b8e8c5b38fa2f6c63c0ec4df98cc682d4421af22008686a6f84463b9877c0d4f7dc31631edfe101f9b0ed9e520791c92b6098006d73266df30756803b013240852c435813715b28e1830288a00d676ee0ec2831758077edac6607001146aa009cf0e01be00985881fe61da83714284100282d35fb2451c427cccd3b6577621c3bf2c46aa6560cf0e) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf5_254 : At nearGapSeed5 7 254 :=
  advised nearGapSeed5 7 254 (nat_lit 0x4f84d58f6d8067b1a2aa7d9160eb5bc32942e8792355accf68255b734ae31fd67cd70f88320ec226f0ef04b0830a0600559e87a4b11725a583d65f941e5f9acdf03bb4e93046c1bf378c9d09a7df16b69c0034fe24ab7447d44ed80c431f5bd53454a00034d81da43e73d4e5d43e405b3c994406421b83c0a1308246a3b2dcc425f9c8109993491cc0c1c7f87d87b6e0519c1ec883a55f418d0094217042753f04e22f91613583834def53f122231183100bd4c50e750bac0ed863fd038e009516008841435121ab8fbf1d167943b6a5b1e38caec81a7bd993055807eaac0d984d00d06130dfc4d2e58df2600ce41ea260981e58027e561e3dfa823f4aa634300177acb2d4ac646f07b66af82474) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf5_1020 : At nearGapSeed5 9 1020 :=
  advised nearGapSeed5 9 1020 (nat_lit 0x5be5f1de94624a5ab6e308e23bba2d22e52401a1f87044fe1c7e944f0c6c582c14f17ad4304cc0c155c41afd09c248e0673ff287b03b09f8c5328a01e806308d6c46c59e076e0278651fde10a04e52024000556e220fd81c40c7feae78196186cd8339270cf1ec5b03aca91b24e8110208b507143726176c9c9752045d) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf5_1021 : At nearGapSeed5 9 1021 :=
  advised nearGapSeed5 9 1021 (nat_lit 0x1183980a970cc01803630a1e840800090a5900c6613728414efc27ed954f8f0cdfb118422b75037a24847d16c2802a441250585806f7bb3d802085de2a54d22769df824ea6330061c02055be2b456340736818746e90063200c378f8000fbc832091dd1536632d41350802a9867e95d168a6fc7b1f784cf7a3d7a6f1e0b7e8f1b945b8dc46b318c530518cdaa59cb83e80b1ef7a865f8bd98d118d094fe018654ba79f79bb5ae805d4f2a1976c62b934088b45102a00c665779adca56be415b3c75831800c19a3ca29c01861a1466006cc00840741aac93d7ce90400248d8e80804b5961ec9e1960c2640d0ad9194158696377a9fc10658fbfc47cf7340662d0069123ac63617459f42c4c8c8a0df37a22ba) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf5_511 : At nearGapSeed5 8 511 :=
  advised nearGapSeed5 8 511 (nat_lit 0xae6ea20f26568043da6450cfc7a3d85c141cde50d0040880fe1d5ded6d4fd893053c9518fe164d2bd0633a070216008087d4d15ad81c79a3336d54bf8dcf60a5ba106655886236dffe6c7cc0e200626cc01b9583f02b84741e383a32f3063c3460cc2b700e0c81f90d0df4f6a9d98babc940684391597863b98279c02e7f3365f6ecf4abae50c0a23dbebc6cc10a8635e913856809844e9b453143c1801ea9) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapClosed5 : Closed nearGapSeed5 :=
  (forkList (bits 0 1) (forkList (bits 1 2) (forkList (bits 2 4) nearGapLeaf5_8 (forkList (bits 3 9) nearGapLeaf5_18 nearGapLeaf5_19)) (forkList (bits 2 5) (forkList (bits 3 10) nearGapLeaf5_20 (forkList (bits 4 21) nearGapLeaf5_42 nearGapLeaf5_43)) (forkList (bits 3 11) (forkList (bits 4 22) nearGapLeaf5_44 nearGapLeaf5_45) (forkList (bits 4 23) nearGapLeaf5_46 (forkList (bits 5 47) nearGapLeaf5_94 nearGapLeaf5_95))))) (forkList (bits 1 3) (forkList (bits 2 6) nearGapLeaf5_12 (forkList (bits 3 13) nearGapLeaf5_26 (forkList (bits 4 27) nearGapLeaf5_54 (forkList (bits 5 55) nearGapLeaf5_110 nearGapLeaf5_111)))) (forkList (bits 2 7) (forkList (bits 3 14) nearGapLeaf5_28 (forkList (bits 4 29) (forkList (bits 5 58) nearGapLeaf5_116 nearGapLeaf5_117) (forkList (bits 5 59) nearGapLeaf5_118 (forkList (bits 6 119) nearGapLeaf5_238 nearGapLeaf5_239)))) (forkList (bits 3 15) (forkList (bits 4 30) nearGapLeaf5_60 (forkList (bits 5 61) nearGapLeaf5_122 (forkList (bits 6 123) nearGapLeaf5_246 nearGapLeaf5_247))) (forkList (bits 4 31) (forkList (bits 5 62) nearGapLeaf5_124 (forkList (bits 6 125) nearGapLeaf5_250 nearGapLeaf5_251)) (forkList (bits 5 63) (forkList (bits 6 126) nearGapLeaf5_252 nearGapLeaf5_253) (forkList (bits 6 127) nearGapLeaf5_254 (forkList (bits 7 255) (forkList (bits 8 510) nearGapLeaf5_1020 nearGapLeaf5_1021) nearGapLeaf5_511)))))))).closed
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapSeed6 : State := leftStep (rightStep (rightStep (rightStep sN773 81) 82) 83) 84
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf6_8 : At nearGapSeed6 3 8 :=
  advised nearGapSeed6 3 8 (nat_lit 0x17708370219f7aa500d54808a34f7bf2c29009b96d85a4a00604285093eaabaafde336e430780260ac33ae754723bc4830fc13c1c75453fd20add4c59cc8f18322a2378281b8e001afd23dfe8752ab44153fb5018114c1b3e5a650c315ffc4197d125ebbc088b012b152e050508310180c60eb94c61d379b512b8231d75063c1bc1c1d4f70fa90eae0c6125708661134fe66892818097fc97b586d4e114a13c86194c1647ec08e104c12f9ec5910180924f143040dee8afbf672f6692ba1a10007e448802624294e4bd85f3c144308e3c6e88b37d) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf6_9 : At nearGapSeed6 3 9 :=
  advised nearGapSeed6 3 9 (nat_lit 0x5d234611024b2e640a814a6ab08c323c29dc6d0b6734ac62ff5bd0cff5440915e860ea035540a43bf6c555a06761e611807066bd723cc023817d85c672732a0a5141c900ac22012cc1fb2a39a9e5839a8534c4d2c7550da0e579b946540ad8e5031d1979edefe9e507ea6a48db28464374ceeb463582721894b6d524886476a40c1e4c0e74b60d10e0707852eab4331ca46dd2761b7438c1b06b6213920a1b6843903f88834dc6c66ddf001c095881b00e38a02a7062898b76c0e67d8cc50a07861285dd80b4de60dfe38e4b49a986b20978ce9fe36994bc0c3c62c218f1e0d0858615d8895cf4511232627a118de4e6e2d180d3831fd48018836d5) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf6_10 : At nearGapSeed6 3 10 :=
  advised nearGapSeed6 3 10 (nat_lit 0x10098780abbcb13759fb23e35063622e420e0b9a5811ae8520832d77805be1e06207ba435f8b6ab801deb8211f00a69ba3260978d4c1058e811da5f2686de9140d57f0fed5c4b442a700330e0e86c8d5e870407bd900990c655cb8c91e018c20331a180c34c849e097872809036111b40b63600702e65aef07c619086d2e86de49e3520840401c982a1e4c4226) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf6_22 : At nearGapSeed6 4 22 :=
  advised nearGapSeed6 4 22 (nat_lit 0x1448f00437296811e71f1c3010878d804077040d0030104e0601e10a9935a73d2520f05c8662125ef8666e5c036cea3441c6f27b0a61b66c4010ed63046316d318660e0116885c9818036e0a3c183da4c0f19323c64c90279405e00487b801458447c4068aa783084f1e326d8c06b333826692aa6b89a01e09ba8c0c201242302872301ac8571100b4524400a4f8da00e12009601e55181b3b9b05015956d51e7c103b50360c04a2087331982b8d4826844bc3b061bd1a480804411142c68daa56518088faa42e30249041754d602dd3b192e4deccd1c381d06e844746760871f245490f84bc623d12fb8600142408d24ac157c5cf675e4c605b70914306c4730b6ba98fb0a64cd00cb4294ab2166c1a0984160286a73f5be277ba80c40006310c22082) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf6_46 : At nearGapSeed6 5 46 :=
  advised nearGapSeed6 5 46 (nat_lit 0x1cca608235ec6383637b110b5ed43b2e0f4c0e94880c49148410089a3705c14bc7f134a5718efb75d8a73387f9f6013c6dd3132fe9903437c0fc580798b048b0637a046c78c7769e14867789afeb8f0f76a50c80ee2201b1001f72c3781) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf6_47 : At nearGapSeed6 5 47 :=
  advised nearGapSeed6 5 47 (nat_lit 0x15700029568df44970562632901e05d3ca05b8b031b00f1e0c50b49135d73228ab6a01c9b83033f1280021a7d31f9b48d98b4b2af6034fb422554c4129b98d3c413f1e4028f139a49f8030a9ab446401164bf9506441256c02a4440796c27aa9912c1313301880ae8e81a7784d9359e1bc060205eddbcb5cad079214ecb72c41c0c5df8dab9a31506f9951830f6234dd0384d77a6a17871017d4872e184d28101f206433c8636b563928c57d3fb5e01d8a99d3dea2d98c84240206b9608d94c5c88ed228b44419cb965ecf8ee5fa1a519d74e6177758787b000c416648280e7902d9e359e14821819fc7256c8f8286372010640268e2d4dea2ce1ac018afd9fa1648ff028d5630000aff7c6710f452c51500d6a9f12f19f903b600cd5e4794d68d2e) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf6_12 : At nearGapSeed6 3 12 :=
  advised nearGapSeed6 3 12 (nat_lit 0x12578242a3911edfc860b080725b97aac9b62908008978cd853293b2efd0c4080b9e86472635bd688850686686326405529fe473e0fac5809a6fdfe89827badc40cf787d18a4a011a82c1f206cdf471543ac10090c379dc447e065e6c172d10c8e6830c85b0f6e4060da883eb0458b0998885acff917d680ce900028c6c0edf5cc83606822e09a41cde089b29f631760a3a7ea79347302689ded3aae64b587e2134b27b86b7806fd554df) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf6_26 : At nearGapSeed6 4 26 :=
  advised nearGapSeed6 4 26 (nat_lit 0x1440a0c46fc03da91244d4a4535a1373000d426581eb1f5fd1518cd100ae1ae08f80134e534140f366a01515a404c04e57cf62830421bb22788780f66258c05f4bcdbd3ded9525310418ba7240ae35868ac003935964e519981b967a18331c4cf147fad62646709ab431265ac2af8c1d93c782ce886d9e037120cc5423f17d24f8f76488d6c7084d47e11265c6454b4bbf0f212e8e83e493513421503249e6a6b2cd7ab5135d3f6bd43440c9a5222423c66046683f02436a6879470c3c31cfd18dcb321f9e042c2284b8198301eb712280f6a525b20d9e8a708248cb95fa013a4928bf353b50eeb1ea0c10525000be832000c1913f96d45c0a902937b661cc29fef7a3d0e69c42ac2ce55) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf6_54 : At nearGapSeed6 5 54 :=
  advised nearGapSeed6 5 54 (nat_lit 0x75c0014d00ca98284ceb0e89784df0d876a0695c2d3b02468caacb802de798e05c48fe1403a5c003f4c4e12dec5310153c30c52003f1e120c806dbc49c3982632c02dfe3374b6905607e484c11ffe18f03d79b0e7a51fcc1ad6b692707a0c290030e05cf40d774fcea604db3034807cd140affb7336eba123f47ea8019109e94e0a0907f83760c2502c704c463a7a73c1824544714518a8cc28919) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf6_110 : At nearGapSeed6 6 110 :=
  advised nearGapSeed6 6 110 (nat_lit 0x1f70c010e66f5439851bd908e34b0b0969ba44053f15911321c577dbff6e3e6910ec5bea0481259c0dfa00c2b26a4d04574244a01078274570bf9f982208af82ce) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf6_222 : At nearGapSeed6 7 222 :=
  advised nearGapSeed6 7 222 (nat_lit 0x413d803822b27e7a0001be23c2c386a8cc41a93227a145c79a0c9aa099512e47155f4f34a7900e43258520140a02a985540d86c99b6a1ef80800cb70649e073c1ce12d54c0b51aeb55d8548a9800126a29551152051a497e2d97a208aa8cdf418bd8d1a6420c81b570f92880f7396bbe21326b00346d598fd94690d65d430c35c20ba161e2705173346020219b) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf6_446 : At nearGapSeed6 8 446 :=
  advised nearGapSeed6 8 446 (nat_lit 0x1cc6dd92590c1ff43d66a3aaa65f91dfbd8dea80d679d91dcb68698666784f4548117a32cd619646bf201b46176ef8a68b719558f30ca424733ea097df0bcbc7fad0f4190027611c5790049aa22179905ad5a231d16316664baa8c07797) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf6_447 : At nearGapSeed6 8 447 :=
  advised nearGapSeed6 8 447 (nat_lit 0x8c34ff42ebf81ce96de58a00650624107b52cffffcad886d46519b9f6f90341162708d38812dd3db00c8812348763927bba03cf45df72cbcf89de00c1455a64196edae56b3ac462401b58e3e08e678db6930363943e350203483c1eee832c877994c6ae93fd0c0f639029fc410627b0664c5a8321c30ad1d473d44583b9c891f01d80018aaac0a118aabcab009a19aabd05c81960c064091b7bc20fd20b21986edc7e740d1f780b3a942821f86d0b39a9ff03c28329b962d2c6205180134132d73427c4d69d82d7a15aade06b002805a2129604e127b320e5862d895063377f0214890819110736c3d03555296c984208932a8a407c46ef061e6eed3ae54c1ff3d85b76045cb24009b9a81801ce52149d2ed52ac038fa7da3ad65b25c61ca685511fe48fe77beab1c39308d4c0fa48aa48644a29834c0f1438d0ce4d1) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf6_28 : At nearGapSeed6 4 28 :=
  advised nearGapSeed6 4 28 (nat_lit 0x48667529a9b193880392d062d30079665ada055e960f11610830281b7f40001a5094077815cb815650d4437664d9b361850b43f6cae1c0d094b83cc4d018f41ed302403ac846c0bd3cb08a2947697530994d0c571f7d155ea731fd94f3af40163bef0e18b2fdc0368041ae9f8ea5e6c26cd385e71b60d88326809948991351856bb61c0086391da1e4e9f73f8499b20fffc6bf00238955b0b1beeb8a860a4bf5320723a0a0d07c6e32d02136ad30f51d8c2f6d037c142110d701121c084f587500803578c28280bc06d929d81c1a5a88406535ec02082c788ab2c69eebaec8c1f0c07af) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf6_58 : At nearGapSeed6 5 58 :=
  advised nearGapSeed6 5 58 (nat_lit 0x3941063814a062765ff81b02cff1d58be8bcd1cd07071066ba4e15e373cdfbb825a7d4a1ac0a3a5fcac7294237450879eab3c1ae2405e413218f9610ec102c334f892c414c30fe71ac68e227cd72661970021e2215b01adb4219c7cb584215ab81d924b0c7612a550a24dc702263c6159a4dda994ecd61540d656960c36a208681931ecf06fc986baa6e664873100f27ba069f9a0155f3a628232b9010002cb97) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf6_118 : At nearGapSeed6 6 118 :=
  advised nearGapSeed6 6 118 (nat_lit 0x1209e6e4420539052e31836d9b90a6cda690012094e904b781cc160c747f8ee798206fe5d810694aef84df599b220ed04c4a0f41150e7e410f202174931b8b604419dc5432c312fc85c3870348b40c1fda4c4665a2f0cd9ac5fdea32c72bf4bb598010d468e56090f300) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf6_119 : At nearGapSeed6 6 119 :=
  advised nearGapSeed6 6 119 (nat_lit 0x831fae034784e4402737c7879465158c2c6212215c507daeb63653fbdcdf002d6e107c0f446dea648a3a894402357bae826a2d40409003065515e0ce1fc256bcef8dbc91701520699b859c2f6d52e558060b635ecb0195b02626ce284fc70a75b181509d23d0ab67b0dd0cc0b04603c66c3b734ba17656a10f4e40da585958427200517a588b7f190058a1014bfb37b09b08f0d8af083714ad1a30fd95ed6a37a056c0100a836a9cd40fcd08e61ff068c667712d0a861340cc34c2c53a552ccad4aa51d70456f83594d4780c08845363ec4c97882c2f274c6f287c8f55984129b31128440cfe81eea2cf95c2c5d56bb73621310a1521d83824a630a26b9008dd34e1fe9aab021cc81081083a1bcea81b0aadefdb746f062e16a56be2a988863bd04f7d519e5081acd4b31e57e049ce4912cc56571de081c01be9e101e180fcdd032d02f1d1) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf6_60 : At nearGapSeed6 5 60 :=
  advised nearGapSeed6 5 60 (nat_lit 0x7cb2381c3db09a9fc515aa8d398328b82053533ffc04aa6d404eb4d46004bd6147127ed0ca65218c008ea8b062c345d861e45910231a52320843a860840e44336042517ae277a2fce9620e126346db2e02aa024f016c82c31daa12545a288616b04d641030a30aab6a370ae14a209e3374e3a8a0c405077651814808c28702864472c038ed283820e1101a019d56c03d8828c07bfa1f10f9f67b3130f921adea8e2d8a280d325ad9df1dfd8cf303d50d80cf08c2e278293342843e2d41c66e09c5914b04e500498e95c7c200d486ecf240f02e68a2cbc1c3d4ccaf0c3abc88db98463658f83625e3a1771f601bde008d081feefaf27aa) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf6_122 : At nearGapSeed6 6 122 :=
  advised nearGapSeed6 6 122 (nat_lit 0x587ff9c9b2abeca4005d0c5f1c6b81859870a7dfe819fa44cd1e536646f004f8617ac9abc4977448c7944d76ea62349c9ca20722279e2cb4a2ee2fbe519bc0007903ccd8f281d6b8346cb2938c6206c56ca6463ffe4c12367147aeb22fc85886759e368f77c0410dedecc35380c82b8c3a0a0d2481bf153ca81d341e23e1b712) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf6_246 : At nearGapSeed6 7 246 :=
  advised nearGapSeed6 7 246 (nat_lit 0x1cd150c4c1ad6e7b9f812247bef2d1ac000e0a5804e7a0acb3fdaf095c00981c6a9e3161295c00bb79af519089701d040143ac05c5a1c07faf449d88028d5e318c209e016893a89430f40060970b10c15c9ccaaca02a7495a53d2686b31e616c50254cd9d03501e57c00654fbc040311809e4076919cce91006139bc20880743b41594e17483986e015b6c07174545ac0838c44d4629bf9e11438c6f3069c9373ca71cb605dd8db709a12a6124eb00bbf0f9bca0137332c6fe7146d4330730e7e04ad01eb60924082270db858a6698c8581a406616b61e0905fc81b2553d493e6d) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf6_247 : At nearGapSeed6 7 247 :=
  advised nearGapSeed6 7 247 (nat_lit 0x5f5e4137b203311d086c38b66f506d2c61129a017cb62bc154cf2cd8f7669f39028b66f15703e406c2a311a179bc7d882eecc592ea02d4dcf9cccf211e9a20059f8ebf620fbc96d1d5855c796095d9a800b280d94272698872c87f9708647ae744bf037951d54d55451a4b3363f94ee4347818cccfc1b007e628c8411c6665bc62800b01b20977b1c12848347e1203a8881a5cb78ade5b13046f98cd8a4a6ecbbea00f98d5a7f46c50704c934cf01bc12994c9a8a1ecfc61dc6201070765e83b659cbc060422041ffd7f202f84c488ed146208259751fac7b4885037d60fe811037fdc309208a0d5bc6f75141a47c72aaa09355f5e988c5d90b912f8c822572ec6c0446321dc7ddfc783fcc03edd0195fd44412835) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf6_124 : At nearGapSeed6 6 124 :=
  advised nearGapSeed6 6 124 (nat_lit 0x8442d0cafd03f601c6d80e63303c7b6e7470eae0010a29e3001382818031e008546de0bf37e1648bfccadb7b650c88401c6e) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf6_250 : At nearGapSeed6 7 250 :=
  advised nearGapSeed6 7 250 (nat_lit 0xe5a08518c940b19c6000f000240f751ac0fdb1eceade063c280c00567fb600726f78e7df5e80903711df335920912e55c70666c2ed664c9a32a80cb29563767006065db0936438e2320c4b83c281e4c1868de6a99a0b824363b2c1c05a255358645cbc2d4f8014497475327372a8a4aef1c812b0600f2db95cfc939d20b) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf6_251 : At nearGapSeed6 7 251 :=
  advised nearGapSeed6 7 251 (nat_lit 0xe95c04e6f8257bc500fcfc20ac54627665c3a7130e5f41bc12ae33166a1ed35e941e20804054088735dcc5579821b38ed86be4e9002f9403065d884de8c632ffcb4a0d2fa40b12177e0804320eda4840c0683eb025e004a7131eae3c0260ac29a46cfabe191a6f60803e8461dde79ef216c542800a17f3bab180307e50a059504b2e851c48bbc9126d290c3c0a28cc06ff30863205c1792d414631e54a011d39a342319f3bde46145cc1fb99d8f907ac7ec13cd3e3088842f204e2d67571e2645b70bb9d09181523043744922e781f9a36cc5cb4f82bd5344216516b2d153e9b08a0ff211a83c0294c6ace8858350f0cb49e96f21488e8e4c830ecf265df010851e276705133cc3181541e12550983c078c28409eb5) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf6_126 : At nearGapSeed6 6 126 :=
  advised nearGapSeed6 6 126 (nat_lit 0x2f1012aa27c841e168709400212c0bb28c8c0f190e15c2d60295eb306a0963c60d1024f270f6d96d8c6d83128db0f8e8c4582be78ab8a239188282f13c6a78158d763456873bc0c001488b6632c1d5556be4aff84c75c736ff88e09ea05b74a4487a728039275b14daf6cfb0d884039fb8fc0e18ee495dca07ad8e980f27c43f9522a352423819819cbd05d5052ce95bc28d020b0c25ee074b00597c169ee270f50a1e18bc84648172fce7d8cdc72814838e0f04b521a046aa131b63011d0c80af830c0870286275c4d92e00b9e321b6f55616313eda54021e832a022008e05bb7368701933eb35a50fd0a9203225820e24a02e877ea214ba8aa30985ac55372f08bb0260a0882a5cd64d0f6cc4ca45a23a632db81fbbfac91328d022c61e6b015be2151c3acc82001513147e858b2d63064e6449250036326200c6269f445d28ab8a2a03021086cefaa18c2598201110c824a50abb46d874ce8053987db80c0a8004d538f1269d50ca590c1d914b4b1) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf6_254 : At nearGapSeed6 7 254 :=
  advised nearGapSeed6 7 254 (nat_lit 0x9f06459700d73ffd8afee5447680b86a1a44f247744161f2cc3eafe541c6d41686780a04f0043c44444f44635800694b7fa8267a0b350646b22486606c5bdf004e417b316834eafc40c3fd0015b0ca33a3a839b36798661b57f732a1b8f7283378c9d443df022ae0cfa8867b10787e1ccd86e1608fee043360f0ae8ba81a45b10b0d75f8b5a40e5d812e052dcd506c5fc7a88360530f039469e6980046034050759c04bdd75d0532595ac10da5913d8f0056c06956a00eae649fb927acbe4089bb632e27d52a0098002330231fe102f065c7ec70f0365665362f97ae025114ecd2e60061c2e606012d483fcaf7020f7f01061d3755864b8013d4ffc52e22c6ffc9a70ab5ad8c704c3ca00973f06fa5bb01799cb9daa958a6501e022413099396dc40601120e4a73007e3ccf2c34c93fe21f5ae098470fae40ec2b234e77c62e3ae5e1dc07cb500ecf6829) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf6_255 : At nearGapSeed6 7 255 :=
  advised nearGapSeed6 7 255 (nat_lit 0x5e00736dc46fc110ae2830dc43ae980031e4581c2878a694910999a855741e6186cf289053029d17a0b7794b5461a5996f0635252f2d606b41e086299aacd0aee8c1920e366822c6b91ae0d20d40b84bbc0c57c0f03989ad6063e98ba8227ebd2222a4ac6a74bfdc820d35c1344e40f910d1165fecb192a3d61326f7fe215fcc96c0250143f3c49109b6938d78516669ad52502e280024c18de074fc0f20e03c845550680e87a4310335c6df1ee534d9973758bd9182327eaa48ffbfb1a2a20d03af1d319e940f0b5ec3a244d871240808649af4e4d0a153198bd80c4610060a004f890ea602004387321aa39355562686d7a6f86df32347847a30210135012c2a732022220502e301a6cc5d524f4cd834154f0091000c2c0a04c860d4237384a340008b210e5c83c163088b3d4) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapClosed6 : Closed nearGapSeed6 :=
  (forkList (bits 0 1) (forkList (bits 1 2) (forkList (bits 2 4) nearGapLeaf6_8 nearGapLeaf6_9) (forkList (bits 2 5) nearGapLeaf6_10 (forkList (bits 3 11) nearGapLeaf6_22 (forkList (bits 4 23) nearGapLeaf6_46 nearGapLeaf6_47)))) (forkList (bits 1 3) (forkList (bits 2 6) nearGapLeaf6_12 (forkList (bits 3 13) nearGapLeaf6_26 (forkList (bits 4 27) nearGapLeaf6_54 (forkList (bits 5 55) nearGapLeaf6_110 (forkList (bits 6 111) nearGapLeaf6_222 (forkList (bits 7 223) nearGapLeaf6_446 nearGapLeaf6_447)))))) (forkList (bits 2 7) (forkList (bits 3 14) nearGapLeaf6_28 (forkList (bits 4 29) nearGapLeaf6_58 (forkList (bits 5 59) nearGapLeaf6_118 nearGapLeaf6_119))) (forkList (bits 3 15) (forkList (bits 4 30) nearGapLeaf6_60 (forkList (bits 5 61) nearGapLeaf6_122 (forkList (bits 6 123) nearGapLeaf6_246 nearGapLeaf6_247))) (forkList (bits 4 31) (forkList (bits 5 62) nearGapLeaf6_124 (forkList (bits 6 125) nearGapLeaf6_250 nearGapLeaf6_251)) (forkList (bits 5 63) nearGapLeaf6_126 (forkList (bits 6 127) nearGapLeaf6_254 nearGapLeaf6_255))))))).closed
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapSeed7 : State := leftStep (rightStep (rightStep (rightStep (rightStep sN773 81) 82) 83) 84) 85
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf7_4 : At nearGapSeed7 2 4 :=
  advised nearGapSeed7 2 4 (nat_lit 0x2222a30c05535294f00664c880f307c73358f11407631a0b0fc0b5d409e24b893f02681ed9e00d02b55c09860323bf318c7059137f0f35d380a830571504258ba709898d8a0c38b3c64da425b843080850c492bad2776d9042dddc87eb2bf0cf0ed0b4e9a3107609b3ecbb62b946a505944ab2f61de85db43d4ab65b4a73e1da882f74b90207bb850aeb53d1e5ceb801a3e327f9f180040838515bd7bdb8cc0f0d24bae044dcc07983c1e2e54fc8c477402bcdfa42aa557019ab8781bea53d3c58f65585207d25932c1c15fe610d561745c2b9409e55f600e406642c29210e82a3a9bde720460d20e5c175bc4a05419576868ab03b88d46961a0c934fd4f34f684e660aa38fc794cfba843e348820b82d19aa6191f353415247201e9563fa42a8ee4a279e905f9e3070e087b7260a508997ad41cb0080790d3371b6a26b86d4e900674492c0a64a32804240080146b2e961733ab3cc044fca7b1a60b78fc2072a308b1c810b1ec3fa) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf7_10 : At nearGapSeed7 3 10 :=
  advised nearGapSeed7 3 10 (nat_lit 0x41ecb35a0021be9331a3342268d40939825e08104b3e8eff3034fcc66a4d1f92df8738aa301160870678d863ca7149c65e580d1c44cbe8f30c0204acc462aa15467334c79e43398e8dfdf9a05656621e74e101f363dc42497ccf197d8d35865070f06226848076d148f728cceb039ad9e807079c49dc957a782e061ec845d500b47a8088843061086300041139bba540c190de42828864ab6730c8d8ce01b00270898a1d79b52ce981090c1212cfd93787c9013d021f60c32aa705365d019607686033b3535f83819c5341d6ca16d32c5051147209641bc06b195cde02340bf41520a5dc09afd8f017a24063a78a88a9d714fdea419d0e41684072803377fef23190027e44bef6dfb328cfe2645602c17a7851ee2cba1c182bff) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf7_22 : At nearGapSeed7 4 22 :=
  advised nearGapSeed7 4 22 (nat_lit 0x458db023ff5f8a328096bd2a142a599052041341ab2e201d3a928056e75f9e8526eb57f00691c06f670220d55f3e64c552908125624663bc5ac9399238a87800e0763fcf4a17ff47c4a8d01b29a307a0a2a880680a1bba4097465900d91153234ce001a248ca4318945f3081e0f1edd9ff9179098f80cdb2422408140a6e782f70e1da98878852f033ac3ff2c6fd0b0ba292a059) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf7_46 : At nearGapSeed7 5 46 :=
  advised nearGapSeed7 5 46 (nat_lit 0xbed610b94adbff4f849443ac1d3b041a81b74831ae1844035a92505a2b55a180236a5624f28d800f0aa841b22cd88c562bb402f79602d5563915234a3e689c8f15931b5e5061428022e1e1e4a18118352db9820c4810ce62068a4aca66db018132006b4524737c597385398c8c98c202deafbe096a6001ad7c370900f673804501e70804c6718396d251a1685c8caad81bcc32ac0c28f225445909438c361d898e3d) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf7_47 : At nearGapSeed7 5 47 :=
  advised nearGapSeed7 5 47 (nat_lit 0x11040db5105700027889f486df565f00da0e476b52e28f7344b32f2934400e0ee22b6da7634630a8f0fddee908730343adca34d16b91418ea50211956e42e8206b161ac9f19e4a69a71817b825364d4c99d68804bc5c2e9a19b5d140720cc1b06d080719038142fe48770daeb02a980495b3343e19e1132a8b27ae922a1c0fad6377199e3a09897cd1629e270d32df01d0b1aa06b3b70d6030c8d878857e126884c2b3025cb5f9a3cc26cdf0d747b18c4261fb691237f1375312f301eea0fc900d4831003ae30a08e55b8696320238699e7808951c03c46100a44f8e16037f36020fb933989dd70360d8494293a77a8985259ac1b7986cef8d5c4a28098a3360144c902904c79f90406856438944b0f4a14007b637698195cc88cdbb12104fd) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf7_12 : At nearGapSeed7 3 12 :=
  advised nearGapSeed7 3 12 (nat_lit 0x57cd15809a1c5b4ad0a4001cb3068440c1e22e3264475382288d3582c85d3b466e0cff7f13457c3df8868f873405fa70b12a5282e48c3919a83404162683076175084239085ab4632fc2101ee3f049300c1fe3694ac06f8364e180bcb59c02d99291ac467e0c0c16a77e21b5e994186465c0036a43409bc00002045011a3b786a4fed845c23300342ce2061d07a3466310df734cd0238207c0d3e2029069c58a052153fd25e6c93a2f493c9ee) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf7_26 : At nearGapSeed7 4 26 :=
  advised nearGapSeed7 4 26 (nat_lit 0x118013448d8cfec0703318786ec43c21f60201f1040588cb934114c68606860af4ad10248c0c08291317839a4b8a041119dbfd93020004804223c0063900ec780e75101fbd88a951583f74041f9c0f2cc31a6e007b985e65e64c23e9c49cd4ada1e66fc3ee030db278158a8060a5f04719a5cf3c46737a4c59736e8d3c166081829095c570c596de97cacc0398f2b700d57c83c5ac4d52bb02278bc0bbd5e5e1910942001ab5d56481a404050d1777fbefa3431131c3039f5181c303c0d46118ceba0162a58167dba3e6b505a3c06f7230fbdc50338459f66ac3d57c63f981ed) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf7_54 : At nearGapSeed7 5 54 :=
  advised nearGapSeed7 5 54 (nat_lit 0x10f492c0a496382eaa4b86b88804f5e124c435c182207e100c55048490681d70788811ce14483fb4cb3a4cebf7ed10c32b123ad9d0725af1842840063d87100d4cc639ed2d072ad43afdb8dbd8e88431ab8b918800da215cf18606b296142fc8c8e0d9ce1a64c0dc67f) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf7_55 : At nearGapSeed7 5 55 :=
  advised nearGapSeed7 5 55 (nat_lit 0x4f037c3697f9f1d0403f47807ad2ab2d01437da859773c490b71370120c86b32461407bac079018f7b9b99a1a4876690f48518ca9a25582c68159a28c814906642077f706294fdab1346002a82eb0d062d82a7b84f0f73d71e380b98da7c04b67ae9e5045406180cb081f907e9abe5c3a0d769271c49e936e498a99a2ebbde4bb0d31e4d522a62c7e4e3f5dd50a828c2ea1218911a2aa80200aa5513452977b7e8e90875279573ba309e6302e1ba043d3144a856ba033408db1038a208600b56f12104cbe980bc017d6b0bd19328164ebaa7292100f1dbc6446fcadb66afeaea34c3fc0fbdea26fa503440b48f167017334b8c2a135987cbac06b3bffcd0e14b37fed8f8512af84400bcb61d7b8f9bc1eeb5104ec2f3511c60ed10a1d48191420bd3047bd3d8c1800532631337a505d8e2adcdbdb21a46cdf0715e17ffdf60eb9f6311ab227c30adc53440004ffeb49be38e52dd8a5f860270f010051e7a6b4) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf7_28 : At nearGapSeed7 4 28 :=
  advised nearGapSeed7 4 28 (nat_lit 0xfe030db0e736290da59c6b4018d63399e38a56840597c0320920f7fc35330d087ef774d958659faa797e26c0c330aa8cd849b0d7de506a067e5896677332f0cf093bc82b0d6bf8c02825046509c250108bc92ac052972206028aa65a8ec050c8cd04405de0668a1af1e74969da5b1403575e4f1ebc9b15e5aa865a351598c7036f4c0d5a007cc9e81bf848052d6f73e033420e156b262f6334bd19671ce7e10a1f7ddd47f07966b22fc1e406df5d2685c3804c8e39b1cecf89e833dd0401d01ec06939bfa07cabe9b1d30d06578481b2f0587648f1bc1977c5f48323b320e81028d156fedf64bedcdcf348a2b021896186a28f13198923ffd33124fc91d0b663c990cf5110192a6263495e2d4e83905a7c055c3f3554aabcf4358fcc831c01d5480ed146ca9) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf7_58 : At nearGapSeed7 5 58 :=
  advised nearGapSeed7 5 58 (nat_lit 0xe392ce52f95069116efeb43d0060db318cc47adc6662e08ec6d73be72a230d3179e9da28be35fa4b18352f92802dbdef12f0d0c4ae736d0f5683b921105543c372978a37d3f8e4502dd8eedd5e0c7c68c508b743c851ffb1fe31da461efdca99477fa31cbb683d9e08d06e696789e6cd861c6673e1097c1346066e32af7ee6e0799a8688f3c87f1ec99e2360008d345ad075612282da0ac5d7e10c863900f7651678179966147e0d31e00d4a3cfaf5dbf3fc402c847aee001a99a06858bcf446d01e2023c1c40b868b7536ffc2a06900918cc57971d13448a32156f4ca43098a7a467918b83c019e6bacd68c75a1078a54859a887a1df94427) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf7_118 : At nearGapSeed7 6 118 :=
  advised nearGapSeed7 6 118 (nat_lit 0x5462237ea195a03510075a307b18a963eaf181024525982d111af53f0cdcac7211630c3dbf1849c6661ec68413448be3a97438410d6426f267186459101b0058830f8aee29e780b1dbe25900a0034536248bb8d01a966265dc0f5000ae206ce00b2f2216d7c45f7a5d4a2b168d5c01d9c811707213306cf0d71b15be937587ec43235aff415342468590465ec7502809a0e9d8c0334726f2ee0a39f83591031f94f2e2e034e82e788772860678d58947dbb35c85c1d64c8868249f3ecc4982c78b873f1dfc94d43209ab8529a331a0e6cd3ff8eb6c11538f6fef4f7ffe76d60ed30143f32a218a410087faf3e1aa581eaad8f82202f3bb29b2c00300a2c4fd1235f5aec608f91ca1ae48cc9a70301ac777fe7e6ccb229ef42f23780c770ba40cea8410b2ecefa83d392224263a065e5ea93d81298959917801645f0b303c95af25e861cdbe81c054c9) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf7_238 : At nearGapSeed7 7 238 :=
  advised nearGapSeed7 7 238 (nat_lit 0xf86ccdfeb27b1c59932b2d1882c650ed1f961db29812c6e09252db2212ac0ec580c330d7161a35018d4e0d53442a9c1aa1cc0063f180ca151bd89c40a7a201800cfed49988af52b353e318748559187e43e6a75b900c90c2ef5a900b9e3261f020984b89e277a4880c00513709a2686c3dda1db7cb8a11ec41d93524a4345b52979eef189cdac0207ebe38018099324347c4efa187992f50c7e9b2158bd836decc278c42b802d2854892c16e4716470c0947a2ac64fb97404e1dcc0046b63c7220d49334cf10d9b3819de) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf7_239 : At nearGapSeed7 7 239 :=
  advised nearGapSeed7 7 239 (nat_lit 0x3fe508de3684330f64e902cef35d33d2000d8d1147e1cd00af8ab70214b51200004c6079c8024eb2f62e0336aa1d4c69b7528abe000d49dbcb4c00946a70308021e9b676dfe5ec77126e61c6da6149028e224db70a1fe236479c1023cb10b0136ebcd258c696983b46f5340998022324b02063caea6135bb26fc51ae6b7376074ae17c0f7ed7bcd4b86d76d2c6ca873fde803fd28a75e5e344a46b485138880c0c6cd2b8f343341fb1a01130980c649bbea21eb13a083a313c20c4cf462c178d9145cc283da0e87e4fb9ad46198662e9a064d5c008d6ba399e38630956861920699f90175a62048805d5dea6d51fadfdfec73cd9d416ee018bc10000575b628eb2090412c1a9888167c42f94cf4827ece18001e441) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf7_60 : At nearGapSeed7 5 60 :=
  advised nearGapSeed7 5 60 (nat_lit 0x146ef58e070a0ffd4261f01972099afc413bc69b1d44011d865b030982d1d9f44771ea228df86302e3018b3c3262fff10c690222caf21ffa08750e12735e2f621deaaae114affe9298703383feff0f5b98d6cfc78fbf1f97bebc0c43d25bab6f05b88ac2db23347b007ed46d3397dd119f088d8360913515099445be1f0f8aa0bb466c29c2a30276a54832200b42c2125e674dbe7d76c524057a94d201183530a4b47e5ae15b04ab8fc79cdf54f0648602b61253400f0320538bdae181317014025) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf7_122 : At nearGapSeed7 6 122 :=
  advised nearGapSeed7 6 122 (nat_lit 0x82336cb809103c0d0534e3a8cb4021536f1f4eb146e1596824c8e7f82609189ac0d21dd1623759298d8c5794198ef383c66977947108a795d6286ec5c15294011a175808c5d346edf580c8d003d4890f4117f22e05fb52dc3d86d8d362987e0d68d3e3d8342ae59de7b22903d5361a63a17e48eb432554ebc9750c507810093a8001defd14daeb442467f8e845e097b710a00c12e5) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf7_123 : At nearGapSeed7 6 123 :=
  advised nearGapSeed7 6 123 (nat_lit 0x10239171caba25674d0427a8c0c4087e07b0512b44f4785d496800f0ff71840a39430e0280f451057a2059e463800f4a3f010219f0f4a8f591d80ec1fe0cca50e47cb6c5e6f7c5662d500a3f980d1ab100320620001a14a2004447feb98261f408809865601803792abc38c6a4f26e9c531cc5bc3320c1ce8017bf5b1158333b9e863ea0a5b090f0599a4bc0104967adf06647eeea5801e8bbaca4f536a9c3649ed30641f251d5282f4538e490006de3222d08839b985fa5f0183d5361fa4052008169f4f2d0b9ef2a8fd45f25c61e6cec287dea0ae70c5195f461c63c6815c2f0c3f18ed145091be2404348119d8f3aecb617df) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf7_124 : At nearGapSeed7 6 124 :=
  advised nearGapSeed7 6 124 (nat_lit 0x4e0509df6379efc5069e7132d09f6f79e04d49a373a8c6c4e015423bb0d76143e57cb06bc5620c381e65d791d7964c2ca7800a062c296c5c9ec2ec9b30) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf7_250 : At nearGapSeed7 7 250 :=
  advised nearGapSeed7 7 250 (nat_lit 0x1de162021f91b4d3e1b3d80540c0158a4d2a81eca613c2f236ccd3378fcd481bbcc79678455241a050ab8224d764099d4b17e26312d62d3f2db78a30232fe3af8e07400c4f4a40cdb070c50a8c01f93b2e322bfa442db083098b08ca5847b447e421d019d2c475e8c0793aea1ea906b6ae4faef3958e100caceea98c6bc72db9d269c0930584e3880998d9477289284cbf86cde39c9682d0155840d8399004220c18dc850360c34a070aa02072d4205a8bd22c3cd30493dda162e59f2581d) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf7_502 : At nearGapSeed7 8 502 :=
  advised nearGapSeed7 8 502 (nat_lit 0x3af40432ec11394c90800641551a5ee48300c50d1aafbd61e2c8530a48da2b691d196e282bd9e0d00c6fe847d24aa77d18430283e22c207990788402faf64690f0e16a032e840eccfbceb004496b2341f101763e2ec5510ad557b008291bc44034f0df009c77933884e49d2c3ac3cf0e37ff7bce8961fa1e3da2703f0822023cc430375e314840820382406a2809f5a776f8fb9b7a6d494e852afa9dba32c91c195b1da94f0300c41700809c403e6056442b0da023d2ee87c0a56874905) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf7_503 : At nearGapSeed7 8 503 :=
  advised nearGapSeed7 8 503 (nat_lit 0x39c1360fa21d160f9f9c55a7694c2d0910412eb9502ab7cf00164cf50b0168d7bc154082da636797b791642cc48cfcf5d1b2070bc392c05d8c3b95b1cd2cd030586d5ee8bd11b064904a820a43c6fad6ab8d72f900f637f2593e1d1f2e472ac8cd88cb624190c487f8345dc06534063c314301717196981ed744003d8026bc719708e1f55dde1d0cfb156bee5f2f9eaac3a032fb027a34ed2aeab938df79f8329fae4678c56e44df1058e719088a070c2021a89ac7d93b6036049210dd8d6dfe1428231324c780681cadb1ad6c2458a6d51cd00a8ef58012b00034f9b62fb67e55bf5c47d0fc9f572184c7006c049ed01a87e062e007f96813bc3e788042d237f6b4a69ceca80dd50148c918a6f31c4b96845a481a6990a35804e3e5218707b7ea0709a018224a94f841b6f3be3a241aff5293761e301e7b9a6c1b35de6dc425cad1334d229391812016dd12c2740bcf65ae618c6ed0e12067fd440d3c1a3dc4bd2e1a8425b18ed) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf7_252 : At nearGapSeed7 7 252 :=
  advised nearGapSeed7 7 252 (nat_lit 0x10883879b0fc651a556675610e6ff98001997e350223a3111b97f088e2b824105e51036f2640d88ece07afaf23d5ca5d1b53000253751b034850ef4728063c4119881c4991c61b557484187e1016f01f8e3cf766583b17eab0601e61e143eadc634821efedba1dcbbc06db2622e946a3ecb92f38fb03e1366193f9de3a9c359466721b31af21362bc0617341cd43f1129dd6788fb) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf7_506 : At nearGapSeed7 8 506 :=
  advised nearGapSeed7 8 506 (nat_lit 0x8c2342b027fc11fcd2dd006deaf183e212f804610468f52b640e10ec98f6e6530582d107626010e4361599866933f3324fc63d407a8ecb0cf69cefa7883dc550de7924b87915992347a0e045a103a50f741f00d2e63d32724a0a5198d0c11e9b1772b596d74dce04c06ce588ff5241304070234680119237e1162b5a0625f044b4544374596c0dfca3d3e3a1abea96083500ebc550bd09a2b7fa6cfc0424555811bf65963c502c2039c48aa6586bdc77df303c9ca63338bda2f828002f5eb63c3f84aa22fb037dd00c4d1e7dc6505b05ebad085c2597) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf7_507 : At nearGapSeed7 8 507 :=
  advised nearGapSeed7 8 507 (nat_lit 0x2264f61055893f6e8971683f6a520f1289333f540e1004140674786a123cf4626bf5c90515857896b62d0800119e8988f663fa8797a7f80f7f1d0707e4d51120f0d65002cef5f988cc4c88c064a15319a076031a399057b02a4f1a3ff160c474d015d70412d091c78575d8c22bcd83090541c00bcc8316c2518068e00b7adf050ace95d63400a3c1f3894c606184c01018000b539760300a182391872378d5c45a923bb55d4d1869f68c3889087da42043cc15aad3cd23d4b56c2fb341508c1a0960780d3031918964b8260c88a9689dd0f410afef6b4c935427951d83c24a9027167a4e14cd5c0c96844e3840c504090117b3b2631883ace244dc0a423431a24cd0c00d3b2c1168e14c97d39065aaf78624b00027961ac) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf7_508 : At nearGapSeed7 8 508 :=
  advised nearGapSeed7 8 508 (nat_lit 0x1535bf142c076611a02423d44cafccecac000a5f1b5358417d94150c731aab8f0da0252ec0080a6b06) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf7_1018 : At nearGapSeed7 9 1018 :=
  advised nearGapSeed7 9 1018 (nat_lit 0x929aae18c352a34c334ac018fe40509ba4c23fde1e977166a216e3f82bbf79b0784ab349b7500622c72442af22fc04a6400c13b62e072b2d3503da3de90830264f088f253503d0e027d6bf1802d6eabd9a00027f71bee0b301b945e164eedb4e8b8f032815c07360f0b02e465f7c8240fbdb10510716aae21b02a6c3d478ae62db1230856f1169546564866a59e83333535906e880bd0486ef5412300ff98c7589870041555cb808d2803433637e51aefe3c7954576e3228342a6ba6df4043c0db006dba96976def1586097) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf7_1019 : At nearGapSeed7 9 1019 :=
  advised nearGapSeed7 9 1019 (nat_lit 0x4ae7d06040868c5dc1c9cd6a2b7847b06fe28e932fd36f79828a71128c27026777d01173818a0025935ae1fa890dc303e9e96ad02d0082c799166adbae227c3031fa0491b5d719487a134eeb0f852d26fe8e0f95a68244efbad057392466203423c707a7f4a743cdcbc1cec7ddb64e703262d5b247d9b79db11a920ae80b698aa47dab894481553bb0dbcdfd200b5114303c3edda73a45f97a304df8f6898564658436a44fbb10060482b3c19e91a3130fc02f1bf43fdf898000808331eb9214fa3af46903a053a6d21704e339624aba934a260c3ef500ad09f4e5cb7e69c8018c2e3d80c68c93855041761eda3c09d68e05a594dd42d83ecaac8a22c57d54e7671b0c115a419994b456a4c64a07039bfee70771d5ae2243068011905e3771f1e346699bf23f4efa9e6851460224329b1cf54e0b672008048615c04602df8501922ac283df7b8073f50046ce7a3b061184443b34e) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf7_510 : At nearGapSeed7 8 510 :=
  advised nearGapSeed7 8 510 (nat_lit 0x4c03f1abb1c54d5632403fc73ac8be6c3d037703887b3eec80409c435403117d984d0b011704c531fd7be0970375563ca8f8552d4c54108a7d8f2e58177f662d2f0f08ff50bdbca981c1aa43aa0d3498414ce20bd9dd4ac1c4b7567e31e02160c033f2e4c10cbf6ed06ac723474c0e01db392a3f0f66ae180ac6401a9ecd4c18789df6cd011544e77a05362c13988b41e621d01541a7f1d54a5550e8a1bdcd8889df2fd4417195428b1d9a44b8535d90065a2caf0686b92d938c8201aaa03f1b39b5f8601b3b5af8c03ccce1fe60c40e050c46a90da5fc3c5e62960fe14fc8703230f1ac20d6121637d2df29e5ccd3094cef53f20d39fde5e31ca4c0c2e9b3b77a06582d1e2119b75b3fac1feb7acc46031c0581e77034b0a508b1900abf475552b4039f6e) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf7_1022 : At nearGapSeed7 9 1022 :=
  advised nearGapSeed7 9 1022 (nat_lit 0x153e3b529ed2e94d6036f362ca30bb53e650e19c42c1060b850c2959f52fe42b58c31b30a76f9ac084da51958144428b2010ceed87ecf644c043487c067dcbcfa60e1d14eb718cfcc0a0786c92b5740de7f2718a2b34f474600678905) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf7_1023 : At nearGapSeed7 9 1023 :=
  advised nearGapSeed7 9 1023 (nat_lit 0x10b5488601909acd02607d5e7b3c36cdc8b206ffcc05c0aaa0de9d49f669a919b0d522e05c86061897efcf42c84319f11a8d0d60fc67208a418ddee65046958221cea894fe548c20299065857a9baf0c48ffce1ae1f2929c4f29cb6141b67b5c2bd642437f832416329080e641341e1a20184c94f532f0111cb6035080a18a8ecf17d3c1ebade0c5e0d30091dd4a0d1d03d79677869554961a634299b10f351fb162b1ba2c77659686c2c0b95cdbb638561881426a0c7e96b6b72c31c7eac91ff980fa931584f1e8f65e12c2fffcd34bcd87cab7a0f981b3d8471b29e01610edc0bc0c796e372ec362054752b32150c38179826e479d8313548d4b11512ed332294c60e279d808260367426880299b40f59f82153a0dbc98c4ca3d01b6a14c2349bd50c020445356680fadcfe5c4251b35bbc019c12ccab84e92d8e538fbfad4fb1a6298a193c03e2aca25507685c20c890acfe) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapClosed7 : Closed nearGapSeed7 :=
  (forkList (bits 0 1) (forkList (bits 1 2) nearGapLeaf7_4 (forkList (bits 2 5) nearGapLeaf7_10 (forkList (bits 3 11) nearGapLeaf7_22 (forkList (bits 4 23) nearGapLeaf7_46 nearGapLeaf7_47)))) (forkList (bits 1 3) (forkList (bits 2 6) nearGapLeaf7_12 (forkList (bits 3 13) nearGapLeaf7_26 (forkList (bits 4 27) nearGapLeaf7_54 nearGapLeaf7_55))) (forkList (bits 2 7) (forkList (bits 3 14) nearGapLeaf7_28 (forkList (bits 4 29) nearGapLeaf7_58 (forkList (bits 5 59) nearGapLeaf7_118 (forkList (bits 6 119) nearGapLeaf7_238 nearGapLeaf7_239)))) (forkList (bits 3 15) (forkList (bits 4 30) nearGapLeaf7_60 (forkList (bits 5 61) nearGapLeaf7_122 nearGapLeaf7_123)) (forkList (bits 4 31) (forkList (bits 5 62) nearGapLeaf7_124 (forkList (bits 6 125) nearGapLeaf7_250 (forkList (bits 7 251) nearGapLeaf7_502 nearGapLeaf7_503))) (forkList (bits 5 63) (forkList (bits 6 126) nearGapLeaf7_252 (forkList (bits 7 253) nearGapLeaf7_506 nearGapLeaf7_507)) (forkList (bits 6 127) (forkList (bits 7 254) nearGapLeaf7_508 (forkList (bits 8 509) nearGapLeaf7_1018 nearGapLeaf7_1019)) (forkList (bits 7 255) nearGapLeaf7_510 (forkList (bits 8 511) nearGapLeaf7_1022 nearGapLeaf7_1023))))))))).closed
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapSeed8 : State := leftStep (rightStep (rightStep (rightStep (rightStep (rightStep sN773 81) 82) 83) 84) 85) 86
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf8_4 : At nearGapSeed8 2 4 :=
  advised nearGapSeed8 2 4 (nat_lit 0x5540109008a08414820e98340c255880a01b826438414015060d98102912ce9d40b8924bb2e3691022aa20fb7e11223778c1c468dcca020776ec8757496b5c7185e89e0645f43a654f000daf8d518b4341e3749c8a8fc66c7811c14ebdfa1725e075401e15204130261865f350201e3f57172915c64468f0869d68d322425a7b6d5410f4d0312912293e4a6731fe1b2f84f8eb86313888001ab09570c84839006ac5429d081c0c0a0d34b181d1052cacbf908060f0de83780751b2307078e05b104e34278c0e4e113980985106a88840d769e9f093aab3e0ad2e31008ea3e081003f42240a014376fe59562d61d120c356100744acb3126d00639911a9519730d96b2e21b1593fc) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf8_10 : At nearGapSeed8 3 10 :=
  advised nearGapSeed8 3 10 (nat_lit 0xa0c1c34bc50dace6c35105c81aee009b78e6819dc41285eca0d92c7451960225ed21defd02a4b5123d7425ce38460e05afd3c3b2151a178ea695b82b21838476ecafa37c501d0d576c94922d682fc2790aca0b6862f82a13662876059ec258cbb61e414c50f49c8ce46a1a9a9e611e29ee460217962194031d9f707bd9853e81b2092809f08f7a615e237a32120c90e4410c1243632109240ad103040e753ac781adb680306f3319b) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf8_22 : At nearGapSeed8 4 22 :=
  advised nearGapSeed8 4 22 (nat_lit 0x23a67bcc00a7934beca643ed436a114e9bd70c94c5909ff70280e4029b668f16091bcf131012d6699090680084400f92b22e1d71189d2007984a734026fe02ab104b06de8f21edf4bd91cf2d47ffd331c08c804a661d585cda0d4fcdaeeacc1e228d67d0134b805083ec9e73e3c43b871c6547d04ea0fadf878e1787206d3103f6a438ae62ba7a17f18511036026641b544221190f08fa849bcc7554421f91b889897fd6aaf4d1285ffe82020d2afb4c27d334f30d1a88c1d36900d40b9f5e00ba58b12c8ec2441410baf) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf8_46 : At nearGapSeed8 5 46 :=
  advised nearGapSeed8 5 46 (nat_lit 0x4005160c19bdcd9f86bc3003241b607812b646c71981356983d0078042af066ac106c787e071e02db4a7026b843f4e124f87a46fc50c10eb0dfa152e564c7b03f045fcdd4bae2ad027e5904cf4c8c6247c08813439e1c036612023170552a88450c1b4530814bc3eb934e86064941980a3f6274fc52a9f306e076cb6c12608109cca8c5bd0023781b8c463fc18d6e34cd63a5f99d01be408567ecf) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf8_47 : At nearGapSeed8 5 47 :=
  advised nearGapSeed8 5 47 (nat_lit 0x1d07fcd35849245f7ad9bcf33d61383dc63d7c9016abbc31a0d7191e3467cd85017f77519d49ba250056ed5107d4e3cf8501009bc57b988a0430c80c54640476982b8ecaa92cc83c5011805d9878034b38cc27e86c322883042d8ba4c13322ab2043b270994e7d1588bb85dccae3a7f5cea08b3d7009a061b4060c7c7095f2cd00119ae3b27143ce1cec975066df1b0c24a257402806d343ba6d01410c014f25eda8ca111e05ef7cb8877c67c331127e0a8c498e881f4b42ce0cbbc4222b6364b37ec60197aa20e0e7e5fa8223c1f4ea87c862cbdb7b77e101939edfb4ba8602a0743d16c42458053444f403e3facce2dc22946fe80162849f62cf3a9f6f809a402004362f7117c30f248f92305035c7d9f28d511303c49e2dfe0bd0b1228ad2939d415ba5e2398cd60f9954104008aa1145bfa90cca7f908ee51f601741c4c0fd05cbfa09de93f7c0ed708974d820b390e588a110bf442adaebc88231947b8a03e9) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf8_12 : At nearGapSeed8 3 12 :=
  advised nearGapSeed8 3 12 (nat_lit 0x20f252b53a4e300f5503d15b0972d73692df3b514998b1b5bd877bcccab4407b4fb0197c7993012c8c211328c5100302aa50e380029aad4eb506a09021a4f06ee75e1d8d46b1600d1b91996275db93c7369e8dd8e7f19903c808a533c33d18ac034731837e0d3f490c0422a285a6ca2f80f4a3c50c0f929b1d42d4c1126282ec6e0c4064c8f20dbaea2e4b6879e1858e230202af663b9a506c553f38e4cf00900de11e10676d843debf4d89146397c90e20df89ff1b399dcd1d0830c683bd263f9c57f416acfcbbcc381c0a89bbd019b3f005f50024f8e8e0cd5c73f060ceb43bf33074) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf8_26 : At nearGapSeed8 4 26 :=
  advised nearGapSeed8 4 26 (nat_lit 0x246bfe14cc54fb8081409905124b1ba6dcb001042f041a633ffd8b7a6ac4cd6a3cd16fd1955c91e4158a198e0010f38e88636a00472930804c3e9185175d7111095d8b986b93a71ca1b90c05cf4aa17ea91d85525bad4e1b244084db034c555ccdac021de0f8fe26f60154617da83b6430d6c00b2ce3a6cc2e2c53991ecced810686803acf0c4e545046d8db02b87b6202fd30d618dfe2c7ccfa347cb03648e032c30287ecfa376b022102b336961120a275dac69eb) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf8_54 : At nearGapSeed8 5 54 :=
  advised nearGapSeed8 5 54 (nat_lit 0xe00fd042e35592c096e103083d934d10d1a31f3c3a0812af8385efc52f99bd467f8a0b322b604e5cb01ca0ff44bf033faef9fd4eac66b129813f88c63833010051e0789560b3a8e9a7d7f82001537d84128365d4288721216139004c) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf8_110 : At nearGapSeed8 6 110 :=
  advised nearGapSeed8 6 110 (nat_lit 0x3e0b05e0a8cb858eca9901f0fe5624b0140f3d86831b1bdb4db12098f28413230b3a86a082000fc51d30335549cd0a19ffbf865b22b3d80b87e10a703aca8f7e6762620d844c0f658069c36f000aaa27805312049c0f593759506da19e037ff3b93deb494cda3e6a4caa59d040b8d0a5ff65d465220583270dec5063b0e6f9c9e600e99f080bf5b091c182c3bfb16c7f4ce88b11c7d880a0fbd313eac72495a29f080400215) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf8_111 : At nearGapSeed8 6 111 :=
  advised nearGapSeed8 6 111 (nat_lit 0x2eddf9941d36ff5fdb7804ad715aeffe07af29ed61cbe138879963b5b33ff7adc87e12c64834103a22435d01308c7795d89f7b6cb1435a2ac887ba4a0bd37b45be7445fa6c090c5e6e486bec0b106f4f738c00bf99f627058d8f25064105d034eb1e6f7899002d49746e0009abd61016e15d6735ec99f5da43cfdf03421f7c728903383f2ad7cd3795d9be81efb690762880ceb01e12c18f00bc0c210be8201ac1ca0120af4525f734e64899ae642c069801c0baa83595fbe418fca6042a81ebfd19bf7375553ad63225eda305be6da0060c48a58478b28a751a2edf201a2b89a7d1680200b700e81a705f8563e15a5f02c7d6dcf26898fa80790ec498065c03973098f4c049d) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf8_28 : At nearGapSeed8 4 28 :=
  advised nearGapSeed8 4 28 (nat_lit 0x24bc624450420420489055345aab80fd0f306464f7ef39b534695d32012004b5c4c17847bdfd45164563b75cd181ff8419bc1745e12242bf222767b95aace65e6fb6229bfdf4f7fb8a77caf1f10537cf07908e1491a6075811765663a526185dd7d0ba34f084d34b0862a017211491706b8c06920952782f71695fa48e7e10fc36902f83bd1f200d5902a2ff5c0d71e) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf8_29 : At nearGapSeed8 4 29 :=
  advised nearGapSeed8 4 29 (nat_lit 0x9b01de999a807dc3fca43282c1f306b041b2070f527978da05bf6a18e0936f026f8b85310b4911c30b406ef3a36c55e36eec7243034999a6647e6610d409bbd812a48658f84e2ffcf00129fdf53c482c824318697adb679b19e3d7888aec7bc13e792daf357bc51eeb590d3641a063e012d986ffda1d1e09f0f7fc63f6f01e1150320845070000cf124106600658f707f8117b062662c0619d4806a612ac86cd5c4ffb190140f005b7b41afeb8f48cd8ef06cf6a88135407836e743032060efcc6825052c3f0d20115b223044e01b4c4b91c0012360c47b4abc4f2314110adc6c0a7853d0007bf0c090c0107478027d2fd7e690618274d1275a7957632fc505e302183fd01171681041822875e487e03bb60354307d4296661d202054c147016399c53c0dc23937a6d5226e4f32aa2cc05e2da6199a347e075c0186c643d3c660e6a4) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf8_60 : At nearGapSeed8 5 60 :=
  advised nearGapSeed8 5 60 (nat_lit 0x3946f8ac20bd066ccc31b6aca9070a0660cd130231109f90bcaf4026a684b3e64d6040f3ff2cc53547de68807ee30c27964d01124202c19cb950bd98382df89459f45be6fd6b20b213a81e6adac057ce83190d8862523f94060cca15466ef4948e334c4c8eb0acd049414324198dd21936fca0a5abd956327ad3508) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf8_61 : At nearGapSeed8 5 61 :=
  advised nearGapSeed8 5 61 (nat_lit 0x8377ca8384941604aae2db7e5c78c8f136b80986ee6330cbe317bdb9514ddad22bcd531a85d047864127b0980d8e0c8bfc516649421a354285f14f241428f0ac0e2329c101f0c15fba449c3c7fe60559f807fcb6f8203d3348c7ee5200d37c694d00cc009e45d315e1dd71c401b4052c1a57e0b4fe7cf37f4aa0625d23a9e463c46028e82b354954360078c1be1ebf4b5c1fb5396234ac43081d2fee6c02b781a1d71040942814500d0fe936f097645429a03984988c57ae817a3ab3d6d81b984383e85dba0c061067a1902849956b638043131dc30d88d1dadaa9fd1111243c3fd3b11601a30661e330ed839f9de01697b30de27a82ba2ae24227045552f41e81103880de41b4c30452622c2c4af3926e6cd2eba0a80f1c21a79f318828d061a693782ded00b97) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf8_124 : At nearGapSeed8 6 124 :=
  advised nearGapSeed8 6 124 (nat_lit 0x2b58f11988efc869e3c81e3003f8bf4413cca15d566d76b3c6780ad27a6da446766bc0b1b0f8cb580e7c5a90107e05b296397eae3344c5b610cd003184c697989b980e0f3d466d974780ada8b30873dfc3b2ca1eda4c29b1ce9eecc8dd1848a543ba7b9aa8274811a031460197015119e18063d1ca82c55ee882226f075bfb328a351f25d010c079df979882672b032b5dde8) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf8_125 : At nearGapSeed8 6 125 :=
  advised nearGapSeed8 6 125 (nat_lit 0x1f0288684945ff42b1d309bc3c664f046ffefd47d7215b60c39397f716b9add0f82fe81de6265309075dd3c62ea03dbb9c2705ab03f688fd57ef3541ab9b68270069420e0c4500e2511c090184221817cbc696084d179616910e07973e50204f4e14ab009496c658afd6a983cb85c3760b0291fef680c1ad940fe52056258354201f26c788a67300a0823abc3634d83f0eac411dcdb3437853e6480313c7fbd1b5a48502c47f243ca4cfde3251d1154082f8093f0932f0c40840120cc9d00f2d384d754ac6fa6c0c4a6d57bae542d81505b6f0a247079194b83ca229160459acd4ab87da541a1c1806bf48cae7b460882155e2a37916ddacae80bbce075100842c260a018f7a41b011f0e7c3681c05e2a17bf6408c4338abdc4880330788e65a0c40f866043284de1e4e281f9b3a94e) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf8_126 : At nearGapSeed8 6 126 :=
  advised nearGapSeed8 6 126 (nat_lit 0x82a8c98db25e0aa54ff632aa0a463174e9f20f420d43140d02cab82b80139f83788d8795f4579bc02603afdb26ffaad379cd02e32bb7fb59eebe17de04889409f12470b350a8949598bd05c48684340c2174cbb011c53e330d88df9a491773660f1e79b59e7f818403a03cbea3c65731839f6803acbdfdca56799e2682de981ac5ee721322be04c6f4a6819b367afd507496046200daf79498b61baabcbd2aa1d331501daffb00043301474e8c1b31179711e70cc831eef09ce422cb7f83e243ac62ccd1b3a379c0e282e6f39320780c010db1f49668e12108138caf6cd5e311d8cfa1f8fe2f2457c48cc65d0d98242ca637ff463b18137c03c282f0f08c8808f0df28ea0d7756ad9ce51ad2ca99b92140669e92881fc824e3906c527e1e13381030ca6cd2e03415f3889c72d0f8c66c0154) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapLeaf8_127 : At nearGapSeed8 6 127 :=
  advised nearGapSeed8 6 127 (nat_lit 0x3aa0d98e67c5633100c8c5419bbaffaa67f2e39e387f6a158bc518923ab3f0523659e343c626588d1ec0808bcc61ca60d6b06fc4d3aa7889afb7a3d3b8b612823a3819f5875898f0440804001f8720d70830d286f3995b40f03a8610180968402319ae93bf3745a408a870c888d74b983a355861ba8679e27cfe97dfa6ac16acd3eae3631e3111f19f46b6349802e08684110f4b5535fa237699c5d9008b33c8531051036a557358b29734f2aa53537e8795d0cdc2cf4219aea346fb55f8027b836ebb158e9db1d96a0bdfe43d9ab03adf230dfe7db1847032b3bfe5bc2082099e5296a3599ee938827f4f7334238f72) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def nearGapClosed8 : Closed nearGapSeed8 :=
  (forkList (bits 0 1) (forkList (bits 1 2) nearGapLeaf8_4 (forkList (bits 2 5) nearGapLeaf8_10 (forkList (bits 3 11) nearGapLeaf8_22 (forkList (bits 4 23) nearGapLeaf8_46 nearGapLeaf8_47)))) (forkList (bits 1 3) (forkList (bits 2 6) nearGapLeaf8_12 (forkList (bits 3 13) nearGapLeaf8_26 (forkList (bits 4 27) nearGapLeaf8_54 (forkList (bits 5 55) nearGapLeaf8_110 nearGapLeaf8_111)))) (forkList (bits 2 7) (forkList (bits 3 14) nearGapLeaf8_28 nearGapLeaf8_29) (forkList (bits 3 15) (forkList (bits 4 30) nearGapLeaf8_60 nearGapLeaf8_61) (forkList (bits 4 31) (forkList (bits 5 62) nearGapLeaf8_124 nearGapLeaf8_125) (forkList (bits 5 63) nearGapLeaf8_126 nearGapLeaf8_127)))))).closed

private def Follows (S : Nat → Prop) (s : State) : Prop :=
  Good S s.1.1 ∧ ∀ x, S x → s.1.2.testBit (5*x) = true

private theorem followsRed {S} {s : State} {p : Nat} (h : Follows S s) (hn : NoTriple S)
    (hp : S p) (hb : p ≤ 160) : Follows S (leftStep s p) :=
  ⟨join_good h.1 (mark_good hn hp hb), add_safe h.1 h.2 hp⟩

private theorem followsBlue {S} {s : State} {p : Nat} (h : Follows S s)
    (hp : ¬ S p) : Follows S (rightStep s p) := ⟨h.1, erase_safe h.2 hp⟩

private theorem nearFromGaps
    (short3 : Closed nearGapSeed3)
    (short4 : Closed nearGapSeed4)
    (short5 : Closed nearGapSeed5)
    (short6 : Closed nearGapSeed6)
    (short7 : Closed nearGapSeed7)
    (short8 : Closed nearGapSeed8)
    (long : GapRule 158 78 8) : GapRule 158 78 2 := by
  intro S inside hn meets center blue
  have bound (x : Nat) (hx : S x) : x ≤ 160 := by have := inside x hx; omega
  have hit : Hits 158 S := windowHits (by decide) meets
  have initial : Follows S sN773 := by
    change Good S (fromBits 158 _ _).1.1 ∧ _
    rw [nearSeedA]
    refine ⟨mark_good hn center (by decide), fun x hx => nearAllowedA ⟨x, inside x hx⟩ ?_ ?_⟩
    · intro eq; exact blue 79 (by decide) (by decide) (eq ▸ hx)
    · intro eq; exact blue 80 (by decide) (by decide) (eq ▸ hx)
  by_cases r81 : S 81
  · have step : Follows S nearGapSeed3 := followsRed initial hn r81 (by decide)
    exact short3 S bound hn hit step.1 step.2
  have upto81 : Follows S (rightStep sN773 81) := followsBlue initial r81
  by_cases r82 : S 82
  · have step : Follows S nearGapSeed4 := followsRed upto81 hn r82 (by decide)
    exact short4 S bound hn hit step.1 step.2
  have upto82 : Follows S (rightStep (rightStep sN773 81) 82) := followsBlue upto81 r82
  by_cases r83 : S 83
  · have step : Follows S nearGapSeed5 := followsRed upto82 hn r83 (by decide)
    exact short5 S bound hn hit step.1 step.2
  have upto83 : Follows S (rightStep (rightStep (rightStep sN773 81) 82) 83) := followsBlue upto82 r83
  by_cases r84 : S 84
  · have step : Follows S nearGapSeed6 := followsRed upto83 hn r84 (by decide)
    exact short6 S bound hn hit step.1 step.2
  have upto84 : Follows S (rightStep (rightStep (rightStep (rightStep sN773 81) 82) 83) 84) := followsBlue upto83 r84
  by_cases r85 : S 85
  · have step : Follows S nearGapSeed7 := followsRed upto84 hn r85 (by decide)
    exact short7 S bound hn hit step.1 step.2
  have upto85 : Follows S (rightStep (rightStep (rightStep (rightStep (rightStep sN773 81) 82) 83) 84) 85) := followsBlue upto84 r85
  by_cases r86 : S 86
  · have step : Follows S nearGapSeed8 := followsRed upto85 hn r86 (by decide)
    exact short8 S bound hn hit step.1 step.2
  have upto86 : Follows S (rightStep (rightStep (rightStep (rightStep (rightStep (rightStep sN773 81) 82) 83) 84) 85) 86) := followsBlue upto85 r86
  apply long S inside hn meets center
  intro x lo hi
  rcases (show x ≤ 80 ∨ x=81 ∨ x=82 ∨ x=83 ∨ x=84 ∨ x=85 ∨ x=86 by omega) with h|rfl|rfl|rfl|rfl|rfl|rfl
  · exact blue x lo h
  all_goals assumption

private def sN800 := fromBits 158 0xd0000000000000000000 0x3ffffffffffffffffffad9ffffffffffffffffff
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def bN800_2 : At sN800 1 2 :=
  advised sN800 1 2 (nat_lit 0x49aa6264c4403106f0c5e4e343173041107b61b6d019f68fcc019c83189332b410199b3260bf0f0f413e930572a400219927c8aa029e04a482f86e2120920a3882c522d9a3536a8990d8e4580bc6177fd8c146c62d2d80f2e088b7ee366590e20dd4bd1879fffb0d091e38e12860762211d7ba38c63db0d530ca7ee9509e11b2309d98e9512afcb18b0cc030630f3089868f6d14f159b6d5aebe234868bc50e21f804717aa790b16c0bc0069c42dc3bc18f3918a14366b8a786c3811d054aac4206aeeb27d889801507b660a84e0078e08b95004f6f1844260715013926c0a8a74270690684442015409f16be6179ae6082b900f46901c3f51e8628c9980810b83cde834d5f6176dd77caec507850f0f909873ab87a8100a00a1c078645a461718c3d0198991e615591d76150fa5db8607b1cdff9ca470591732b35e9cd8b41020cb17190740131d) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def bN800_6 : At sN800 2 6 :=
  advised sN800 2 6 (nat_lit 0xbf340490e5e4f63c70ecc98004b7c7259800f748fe9cfed546c283241b31089e1d8d57722643edbaa32abe11ce27e7525f1386a0013b0066e403420387e1ed9b8d585a788bd818839d92404f1816ccda6e4e2b43e7c174c316fa7c5dbdd02d32ddfd5047605b57219848861a403426d0048a0a06c01b9d8b0a1bf03c040301e9963ff3c06c0226122508aa468964886016581447dbd3808e3013e022fb6e074f98c14742aade62d9790a09cf0c092104de0e74ffbe4b0c8f84ec26009d84c1b106f0f43f65171fa78373d8809a098e07c85019c19b280f23dcfd114ada247a064c9889b3c207398154e94bc37ae0699339d371f202de9428f600182bde58007fdc4dd4ad7a289909328374f35c0cec31ae5883fab9816b02938f4f05b529fe46cce021b3c97218ea490b182155148ead062c0a9913815405b450b4382821dc2a2a23d3db4c6891ba119c7d92e431a0ba404996fb337818a7a2a803273f5e3738c34dec594067ad017f528c40ae949a0988a5f800724233fc133bdd5316763037b2c38065b844056686be1e0d16ce39df4284408d0343a0363833aff25e45b3799e7bf2afc9a9595969415b58698304a6a0dec7144d35d4) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def bN800_14 : At sN800 3 14 :=
  advised sN800 3 14 (nat_lit 0x3b2fe6d9be19c40838c02060ed3ad54587971111accdfc583308fc0c3c5ada20101159e82b860b2e57bb10a0e61bbf98da8c872d245d3066deb8478f087e8e85f0c726f835e87c2d9e1b0b02f682554300e282a81df651a00b470e0244c63f037b8406c6e9e78db140a1c017bacc37eccab4225da5912faf3f9bab3e1a115f730196879c059c22866be904c6ae23a3884b103ad9c276bb1cbd22d2be1fbff10c140fb517804f61d54f030dc64b0627c63c4dec9783d255b1baa0a4799fdae2e4d42673fc08041ac6bc367ffe4fd7c7dd208fd24f46e448bab8c0020222108c9a30304f8a97d01bac01278883e19b19ac00c864d9b5a94568be8001b642716d3a00f802ae664252dc112c9234188473644f036f8c15cb225c14b3800388692deb14ec1a001097b1122126278c3d4a2b09837e56f7b43bedce80a647e20cac2a20ec10c8f1cdb1ac483f16d7508f9737bc12405b4e720a1dc08c4aae28b957d900c214c7f430707eeb24c941101a26337c4a8e096730cfb890b9ca4d804) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def bN800_30 : At sN800 4 30 :=
  advised sN800 4 30 (nat_lit 0x20a751688c3621e2d2253b0944118d62cb1408a3c9848ea94a4b1ffe52d4c40f36855d1ad78230fc5056af888c76cee0766cf70fcefc8a6c5c6f3aabaf2b868de82ea5367127ad51072488d223627e4b60ec196bca6506053091f1ebbb0f2f26383c213ec1f02b4b00c91902dd6a41421afe23743f57241e1c0b0a4f361e3cbdbcd0e62308a70d58c0281569ed009207c93622d1002cbe4c2fb847ec65cf73d00d8a47a265c0a8c2d6494997beec1405757c81b1ae1b0674814d3ffe548d0fcd847c038c60c2c047620de80d5071d82dc2512b521e615fb25602888ab7fd3673ee76519e8e037cc89019eb484e330cd317094df0f09403112051c1fe1783a768d2b42c05a015af29c525515da25b674c0864428ad2e31cf01b18cb810097403de36489ad7a482684a037433f60c4802999231d702c490d773f504081e65b057b168ea201b7eddfe20c683151a5e8632061514817f933055) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def bN800_31 : At sN800 4 31 :=
  advised sN800 4 31 (nat_lit 0x40e8976b949d1536545c12a916894d24d3d3106d20292cb420662cdd51aef67acce886e10241a4433931fea19fa06c26384103427b631800e661957019655b2930985ca89a2f3e8a8821cc304e52a25c7054bf8280424caf052f30e808d547ba6c8d4e72c4cc0c8bd9bfc34cc026a2029e8b5339003de98dc2233a7a98f9e885096836a7e906006999a6d7981260d07a8b050b683a9b7a02b24638989f6ebfb4183b034b821e9b479d30867e89f7cb1987c4203e82830e38f08783226d4043566e244fe2851442e4cd285194f1fee24c01c1fdfa0545e4055a632a5db84840fae086de91f31f0c2e9952f236b2c320cb15027833164eb4609c85504946084a0e8e3e0681c2292c64900236879f59fb42f316d4025f579578a21602042b410a9d9206fdf2a1cc2239589f8930f015f026456c0d32840909c022f26d8589809a4320f2df1ec4c0869c001f83cf2c28dc750479ed90584c8359c760a65dc2fb04f1ea9024d8062551bcaadd024206001b367ae0ccddf32ad2888e58060f00602046a621ec2641914aaa8ea04fca738594a37798bae61f36463f1cf55ac9e8f335de17b8404e96dd8810519f6003edbfec74518cc0a1133bbf04200d001640684e02381014f430130260e358fba2a4c686908d2080747afe4f5ae052db2056fc055ce2ef4e3a421e106800a5b43e7f8366fe324b2f457ca2b60281a05ae27a1571154c1030146022c42444f2c4560cd32c88c376448f06f4055cddb1cd59ae02d069a36e437191fbe) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def N800 : Cover 158 0xd0000000000000000000 0x3ffffffffffffffffffad9ffffffffffffffffff :=
  (forkList (bits 0 1) bN800_2 (forkList (bits 1 3) bN800_6 (forkList (bits 2 7) bN800_14 (forkList (bits 3 15) bN800_30 bN800_31)))).closed

private def sM212 := fromBits 160 0x430000000000000000000 0xfffffffffffffffffe7c36bfffffffffffffffff
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def bM212_2 : At sM212 1 2 :=
  advised sM212 1 2 (nat_lit 0x23f660afbfb4e2a57ca55144576966a2973146a9d3f697084e6904403b78baa59132202786c5859b0cba4065480258d6fc31e012d3cdee5a1472a4eb199b4ce9abc062856df460640cfd92a594a55d2506388e1ba5a29d9411c3185f0a206bf289c1503c8688116c9782ae7d7b00a55e51c3620145110b5b4fad445013ae5af45c888e4b0b2940b8a0319eea48c1edcf139a6dd8e86351e0f25bec16a1460e14d83326664836205b35e9c52228af6d030bdade229006064c852496085c188cbf468f29d319b8cbdd520a0f4fd7961c71d46b670f311a9c5305110559868272500468396867c75157822031e90a5e8bae043000b5524ac131117b4b6733f022de8a8619d70a4907000359ece7a65404c62011129ba6483254b6ef15d538ba0d1e4de1eb10d4784ea42201e140ff0f443b73fc28fde052281ffc844b7007af602f5d8e6d803075f86f324324db3237e919755e486bd8407992493e20134602d189bbd12205a09c5a4c9210dbf31c4383dc1cc6cb05ac0780f8318178c8ef0d5c454888600e0956f0b7fc8ff0ebcf090a67b50d455cde239113f733c84be81ead1b8423b4b0acf1908dea08fc32fbd301e8a51) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def bM212_3 : At sM212 1 3 :=
  advised sM212 1 3 (nat_lit 0x5503a3d2736740b36fc13046d00fa365d0f6841a294a41efbfe7c00fa37c608ab9aa8c4b8bc324f81501b49c43a60087ba4540220009b8124f0b28bb0b691ec310018bfd9032650284a5477892465f93004209aa0590a20482349e25807e0bd19837c602ffbec688cfbe0346b0fc50b96813414168f7629341c0f37d86243e73d5b47c9185204371bf6403ec517b6054c31a03539218070a3983027f63d89121ba29918465d97bde32fb1a9e118a92f719b9fa180a01284c904b3ae24b7ea540ac55c82a39773db7672231ecc9945415e981b34a0fd38fc8b6a937f063124b157068034b01aa8a2f5c16f0982882da406cf8af101119f4554a40b00200518766c3d97914710906bf6cbd17961ed1474fcc760d3040c78040944a980ecb0ae650bd5edb2b788929e0d80b351eee390449243ce4cff22e8b2800a99239806fc14f8f812e7477d876dd6be07b00ba167cd1149c98bfbbd00ac05c959282c1f0f030c2f58798c206bf0001d8e1f30603330bf80600b09ae17d4096ecda39985022bd1dd538ec84cf4d342e5210641003ad05dd0910a2080c3ad2726426382af64a4013389874906bc49a23881129860065c963ead061242bc1e6d07e0b84975feb7c9a68093db94002dac001d107bc41284cc8400885c2041e726bee3383ff0505dd3b224efdd832c80e8149442436562adafb5952d87ced84174f83086f3b45f6c34fe2e0cc665002ca79c8b5345428cf094ac8d6cff7e4fc162ab9fb600e6231505304d4349341b0451acebce6be0856add1057c703eb3bde24d3c10b530da8a44a0b1a3cbf3edf5855961c9a628621aa24990b379f78458e4f72be5b6c442589c911796cea408a303738c160c0d443862a200046ce091ca863477a88b4f48f) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in

private def sM213 := fromBits 160 0x420080000000000000000 0xfffffffffffffffdf004200ffdefffffffffffff
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in

private def sM214 := fromBits 160 0x420040000000000000000 0xfffffffffffffffbe0042007ff7bffffffffffff
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in

private def sM215 := fromBits 160 0x420020000000000000000 0xfffffffffffffff7c0042003ffdeffffffffffff
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in

private def sM216 := fromBits 160 0x420010000000000000000 0xffffffffffffffef80042001fff7bfffffffffff
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in

private def sM237 := fromBits 160 0x428000000000000000000 0xfffffffffffffffffd742cefffffffffffffffff
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def bM237_2 : At sM237 1 2 :=
  advised sM237 1 2 (nat_lit 0x11ded333c7aeae74ff6c89e8db50579ffa403d5937cd2278d47f22d28514a58c6cdf79147da2803884c6446f6c59cf45fe3e06763c5700500e86ca407adebc3d1b81cff7949a0d9179b3e8099de89f005d3447c58b419880cfd672c26915d00c89c94859c0584fe9060b37e904e64e0cde1b46b2bdd2203a929a7ef6a7088285a064b0768f31044b04602d1a495da1856533fb337aa1aac2643f77f907f52c28661ba6a38791980e406e642033aab307a003934eb62089684a6004934ae0dcee85edf15dc422182eeab58dd8155c42432876bc431ccd651150a61c90d9248b55b8ecef38b64017af2284ae1523ff617985579082a05f4e268037f1eb4531e1a68eaaeb204dc06840ff0c412d0468ab881de6377c44844d771c8050038cc30a5b074abafdfe8f92035180f9e2c9205d56ebe084b40416802d853552e183dc998cf1b018008b098471972333862d00f1bcf2db4c44167e2b9d16599848a27507c98888446a914e04203e26b6cc24b26c59af181280182d41098c1318dd6a518a606d6780dfcc16a0603614c101418914851f800877080df1280355fac826e) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def bM237_6 : At sM237 2 6 :=
  advised sM237 2 6 (nat_lit 0x5804f4439b18c93e063d61f8bc00b0b50a9086bb91dc5ca4d8dd506187d18ad7aca1004c39aa01c914c8a008454cf0ab43468b8f2c207e320803f4e9d301388e04005d3501919d63029c06822a31bf10c0228c9555e22146958610a1e5c8e201b34d00d454fc18ceffbe0646b00caa53662c083a7d8c70768190b3d7b82a21847a18e076421dd1906def074137c0801b10d67c55814633187fc0d7a1350198cbac5bdbf132bb9ea982610380b18e724c343e35827808d697a47cc0202574a05a465cb23681870c3dc51f082026ee97e0104b1c20f816b1cb558f1a09a16303998d861be7b1f37a10d59098bcf7dc87d9d87f7) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def bM237_7 : At sM237 2 7 :=
  advised sM237 2 7 (nat_lit 0x49eb8df5024f1ac33664980060a25a1c7ac05418eeda930ce1051b0c2d1eb94201d7707e43d24a46fa36116cb01400302908398c32c0d040420fe49822d4af0c322f405b7ade3e4c50f2986dc2c361727a233a95b191c1c98208cc72ebc92ba5cbc08070320c02718949313a084bb24fa2997e48d43e839c84182db20fa8920e345035f5205310d18f6cd1615430300634cc06e356e4740e20780eb1806387b847eb94a351805683825ee0b32901c0f7a2ad2c6d9c58a8356b7d20c83445030bcc7cd7b7bdc5cbc5561af5010d9272312bba7841815a0c7a2fd3c1b209a32b6a18dc3fa52fa82bad9e1e42826399bf2bafe4e1dee785acc8c03204117c06b0142d1690d56661f4517cef200060d21d219d82abf4be1b001224949489b26db555a1091dc7c505ce92f8b40931860e72a1ab64ce14ba6da292e03c5ad47252b0874a0ac01bdb7fcdd1c076a2ccae187cdfc9e051de4e91e78c468400e992b06a36ba972419cf4d60e6ac2a9ded5f35f899a8b2fc2616c5023123c60556f4963440ba9c618a9fa8097e80b8a059f87c0c05e1288ff211363881a4930739f97b87080d8159054c0ecf9801eab0080cacc036248723d04100293f4da8d66f605ebc02d11e0e05b334087b1b624f0c7b54305e180ff9583410689a0bc68aad9b220845102078d85b4f5640aaa007968e6460c411836d4a57065a6030190acc90484589450d4a5354b7e1e644076a0301fb1f9fcb44a6c974d4ac6591be41da8651e0a1afc0c02e24df197446a78421953c64dd00269e023af04303bd027b7142b9904a6640a4714305016c5c822a68f8b02de60dbdf0c49e86838eef436a7e0bf0eca3e0d889ac64ba1fa1031775982b22e4631dcecfde69d8233b0636ab7b322a141ad98f380722900f00a794fa4ea1c0a8a519e0007991b109ace8d27a) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in

private def sM240 := fromBits 160 0x424000000000000000000 0xfffffffffffffffffb64267bffffffffffffffff
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in

private def sM244 := fromBits 160 0x422000000000000000000 0xfffffffffffffffff74422deffffffffffffffff
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in

private def sM248 := fromBits 160 0x420800000000000000000 0xffffffffffffffffdf0420fdefffffffffffffff
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in

private def sM252 := fromBits 160 0x420400000000000000000 0xffffffffffffffffbe04207f7bffffffffffffff
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in

private def sM255 := fromBits 160 0x420200000000000000000 0xffffffffffffffff7c04203fdeffffffffffffff
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in

private def sM256 := fromBits 160 0x420100000000000000000 0xfffffffffffffffef804201ff7bfffffffffffff
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in

private def sM272 := fromBits 159 0x418000000000000000000 0x7ffffffffffffffffcfc1bafffffffffffffffff
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def bM272_2 : At sM272 1 2 :=
  advised sM272 1 2 (nat_lit 0x11ec56b83e03fd18afc5bcd482d21799c00b6a400813101ec6702780303dc84052868570713e1593f29081c0c0c55d0ac1444109eb8432e32842a50187e231e2610400aa84b34c0234b97afc4c40b0aec88d6996eb467341483f76bfc7afc060d81030a3663761259a0af8644ce93446b293c98d1f082503489e534e10a85dcf1cc5452713b66400c3e06b6605203c8a8b0ca974364c5918780609a23c1403eff3a9536f861889c46c1f2d608858883e9015fa09bd2963631c698c553e0f9430c4f02dbd07916e43c1a27c0b59a1650bb8922ff11584a9d01c4804600f606606ba560dc21a13c892bef309080813ab8e026168e7b6016ca5cfca515472a81fbe05750ee0ab7c19b57448020426024d00650860e980deaa02c13e7a05520066811528818) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def bM272_3 : At sM272 1 3 :=
  advised sM272 1 3 (nat_lit 0x531d2c40008430c45c179ab961a05fed04282897b13680fac46fb910cce1ae1b534635f12008ddb3c402006000c0013c730ebd27e4f31da18ccb307aebd73d82c34fdb885161c9cb31b5d855277794ff55a080cdd648e3b6b16b310dac621df6a472df28f9f201a8146f435e7a91b8d0117b5423d4dc4ff906e08c0f060a0ece7c9103012a9d0c3464f840319bf314532ac53b75c18112d4a6818b52f213115ac01d4c5e797d200a3a7a701fde4e5f10b67016e36531fe8635642c0361b805018a027d77b682eb3f4867bfc30d0c98b9c9794382afe879e6cc019736102709188c11302fd0a0158354606a80bc720d10431418005f8d7d03d48badb12926f88d4a41561c1a8f066d1946143111dc00a94d3a99ad790a13d04a7f4b34b39e47ba8e45adee355037b0f2c1d67fe9cbf79a2e62caa9165c1b1cde2b9df858195e828f2c0363d248a301188a0c5971304a030c71fde3615346512f106915a77aac914d148c044a6509881be52613a568233caeb3640d61150c0926de2f55c5347159e3d371090f409b291b05a8a29a660b6c6ee143122b09942164c3ccfb677cd1307193de7b2043bd56443a2c5c6c889d744be8863a6cc910388c07c85000f644d9c34106989ac9cbefa29a0c025e269f5cfd6f6057b081021e752296c14208315461788130e1b3ec704f263c3788fa6dc339039eb0f97919b2fde0f040f2d784302bc63518feb6218e498f878ea420d07e44705c79eb7a205d0f93ec6f1f80a5e0fb16d6b756399580f6053b0c4c56d1f08cc678bbed81bda4c222248f8d19e4ba42478336e6760ea44f09f7ffd2948ca3dc0599be2c357dc9f17290076d3c90634a3b468e651ade40e7efc6b102322018037489d028ac02417022f0830d2f82e2827a3981a200194316e0cbfe01429f72f062fc6c86a4e14e658d43e9e6591582d7409a13972447269a7d280cc28219ed0101b6f026e010522fb0dc0ea4458748044a240e06694c410910235) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in

private def sM273 := fromBits 159 0x410040000000000000000 0x7ffffffffffffffbf0041007fefbffffffffffff
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in

private def sM274 := fromBits 159 0x410020000000000000000 0x7ffffffffffffff7e0041003ffbeffffffffffff
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in

private def sM275 := fromBits 159 0x410010000000000000000 0x7fffffffffffffefc0041001ffefbfffffffffff
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in

private def sM276 := fromBits 159 0x410008000000000000000 0x7fffffffffffffdf80041000fffbefffffffffff
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in

private def sM285 := fromBits 159 0x414000000000000000000 0x7ffffffffffffffffaf416bbffffffffffffffff
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in

private def sM291 := fromBits 159 0x412000000000000000000 0x7ffffffffffffffff6e413beffffffffffffffff
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in

private def sM296 := fromBits 159 0x411000000000000000000 0x7fffffffffffffffeec411afbfffffffffffffff
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in

private def sM300 := fromBits 159 0x410800000000000000000 0x7fffffffffffffffde8410bbefffffffffffffff
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in

private def sM304 := fromBits 159 0x410200000000000000000 0x7fffffffffffffff7e04103fbeffffffffffffff
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in

private def sM305 := fromBits 159 0x410100000000000000000 0x7ffffffffffffffefc04101fefbfffffffffffff
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in

private def sM306 := fromBits 159 0x410080000000000000000 0x7ffffffffffffffdf804100ffbefffffffffffff
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in

private def sM327 := fromBits 158 0x40c000000000000000000 0x3ffffffffffffffff9fc0debffffffffffffffff
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def bM327_2 : At sM327 1 2 :=
  advised sM327 1 2 (nat_lit 0x5260298231e801b598b382680c3f751003c56f51b50049656205c35e33514f41b725580eed973f2307ae3bf54a739000002c2849d475022ee4b2ef44e7f99b0e025835ced9e9555565c9e4a8484413c6aef603e80165507d93e74862aac0146d8ca3d642e166180c174a680afc061826558c156c6d9d0014207db290dc93149a6b0ef0c2f33f2010801285231b9060d4f129075c4e80057573021cee20e8530002e1aec3ee703c91d6c86351a304b7a5f035445e1a3eb0f12aa21725e15b2031c504e3616a1fbe80d038a1ec0ead20096004464d8657bc083d53c3b887ef3017d1f162dc00fdb6a41f02e7401290ea817c3a98ca79dccd02f0ec435c66d483e6d2e102f152bf4792e0480a47ab88a2c7988c1941fb3650865fcf7810c1337e59041a3f27401d4f85f20fc0e88ef5ee0d0332000873a85164f341306d8d80d1c0f0a3c4065) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def bM327_6 : At sM327 2 6 :=
  advised sM327 2 6 (nat_lit 0xe350a3f05151ac6ce939080405d18702426388d84ecabeee4cb1b047f0e87cf37411700348f7088250a88787a34e895320f296645575bc26fc7ea32a006052819fa210c60827043e81c4834db3839a9c21c0798819219c0180887ee561a2982fb01ac8e95e7d9010721c0f821b5eb063d95cb878a6d33c670e782510702508e0ce6640528007d6ac2c26b318fcb19b9dac9ba36f814cff8ba8d2bfd10c921c01063081e2c64ab5216f6ff69b90e69) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def bM327_15 : At sM327 3 15 :=
  advised sM327 3 15 (nat_lit 0x84ff5784e3c0e0a065cc901edca4431163fe93ec10d245499f07e29cdf8918fde340e288cc87e6a0fc2d2840205974b6b6419e8c6e9dafc26cd5db4cbe1ef15751a199e4ad0c39032fe40a38f9bca9d442e1f3f00ad6ee234305037b0cc3232c73d2dd622f6085c09135904241ab6f0226b01845811e812bd0c4accecf623fc48a92830240c400015189248100a03ae35abc66002b1a9b8c0003cac1f58a600c44cf6ff6c38c98f54a7b45d0d4cb07166a10fa42130032320147e17be72c7df669f00803a98099013b689a11a334b31b20fbe8b71168536aca02206647c1a23b494d2a45676d261b6030668f88225a08280874da6aa6c78066aeb9a0e1e1fa4bc9717f6efc2176436b91991975b0cbd87a34e0bcda102200c9e6b1b72f840e506535d4f6b023406a7e033a97d61fe44bd5e6c6befc9d159dbd7601b5e62d1c2e074c4a3343f441201604482005639221df1febe571978c2d2da97964311e3615241ec24eb5f7699e0f8ea8a449ea988e30b20900b186881aea2eabc48e8b35027c1c62f87ace7d2802c8462ff6812d43826a9a70815097fb01f22fd0a0153200e72b08022e3827dc408ed280660200ec0904283cb89a2b289ba42a54cef6d92718a643c5e018c430a17bb7800047fd2f74fe3de324659bbf509a4a121908181e2f8168e52bfd3f51010a7802d7b1e82e34c6890fc085b3c2c74ae4025dfdb86ac297927a097815a82bef9a103916003c578ebcccf111284a8818d89c79d72e4e1b115d0c02a4d1817f1970a5025238f05fdf06f1b02208de919be81e10d02ecc639937d37980e4488d51c02596e66181c915d3fa56c8b9981b65c0e6d1d49ad4db80006fea42297aa0bf0d534c84f798a6fc61c6570c4bcd0b4aa63663b689f442905965c00dc52e81b0d8314053526ad7075bd67716505602acb7393c991355429e5eb22f0c35d4afe4096060353b99743e8e278ab01ee) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in

private def sM330 := fromBits 158 0x408020000000000000000 0x3ffffffffffffff7f0040803ff7effffffffffff
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in

private def sM331 := fromBits 158 0x408010000000000000000 0x3fffffffffffffefe0040801ffdfbfffffffffff
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in

private def sM332 := fromBits 158 0x408008000000000000000 0x3fffffffffffffdfc0040800fff7efffffffffff
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in

private def sM333 := fromBits 158 0x408004000000000000000 0x3fffffffffffffbf800408007ffdfbffffffffff
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in

private def sM342 := fromBits 158 0x40a000000000000000000 0x3ffffffffffffffff5f40b6effffffffffffffff
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in

private def sM347 := fromBits 158 0x409000000000000000000 0x3fffffffffffffffede409cfbfffffffffffffff
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in

private def sM354 := fromBits 158 0x408800000000000000000 0x3fffffffffffffffddc408e7efffffffffffffff
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in

private def sM357 := fromBits 158 0x408400000000000000000 0x3fffffffffffffffbd84086dfbffffffffffffff
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in

private def sM359 := fromBits 158 0x408200000000000000000 0x3fffffffffffffff7d04082f7effffffffffffff
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in

private def sM362 := fromBits 158 0x408080000000000000000 0x3ffffffffffffffdfc04080ff7efffffffffffff
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in

private def sM365 := fromBits 158 0x408040000000000000000 0x3ffffffffffffffbf8040807fdfbffffffffffff
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in

private def sM376 := fromBits 157 0x406000000000000000000 0x1ffffffffffffffff3fc06faffffffffffffffff
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in

private def sM377 := fromBits 157 0x404010000000000000000 0x1fffffffffffffeff0040401ffbfbfffffffffff
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in

private def sM378 := fromBits 157 0x404008000000000000000 0x1fffffffffffffdfe0040400ffefefffffffffff
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in

private def sM379 := fromBits 157 0x404004000000000000000 0x1fffffffffffffbfc00404007ffbfbffffffffff
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in

private def sM380 := fromBits 157 0x404002000000000000000 0x1fffffffffffff7f800404003ffefeffffffffff
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in

private def sM389 := fromBits 157 0x405000000000000000000 0x1fffffffffffffffebf405bbbfffffffffffffff
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in

private def sM392 := fromBits 157 0x404800000000000000000 0x1fffffffffffffffdbe404ebefffffffffffffff
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in

private def sM395 := fromBits 157 0x404400000000000000000 0x1fffffffffffffffbbc4047bfbffffffffffffff
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in

private def sM398 := fromBits 157 0x404200000000000000000 0x1fffffffffffffff7b84043afeffffffffffffff
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in

private def sM399 := fromBits 157 0x404100000000000000000 0x1ffffffffffffffefb04041bbfbfffffffffffff
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in

private def sM400 := fromBits 157 0x404080000000000000000 0x1ffffffffffffffdfa04040befefffffffffffff
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in

private def sM401 := fromBits 157 0x404020000000000000000 0x1ffffffffffffff7f8040403fefeffffffffffff
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in

private def sM413 := fromBits 156 0x403000000000000000000 0xfffffffffffffffe7fc037ebfffffffffffffff
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in

private def sM414 := fromBits 156 0x402008000000000000000 0xfffffffffffffdff0040200ffdfefffffffffff
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in

private def sM415 := fromBits 156 0x402004000000000000000 0xfffffffffffffbfe00402007ff7fbffffffffff
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in

private def sM416 := fromBits 156 0x402002000000000000000 0xfffffffffffff7fc00402003ffdfeffffffffff
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in

private def sM417 := fromBits 156 0x402001000000000000000 0xffffffffffffeff800402001fff7fbfffffffff
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in

private def sM427 := fromBits 156 0x402800000000000000000 0xfffffffffffffffd7f402deefffffffffffffff
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in

private def sM431 := fromBits 156 0x402400000000000000000 0xfffffffffffffffb7e40276fbffffffffffffff
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in

private def sM434 := fromBits 156 0x402200000000000000000 0xfffffffffffffff77c4023cfeffffffffffffff
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in

private def sM438 := fromBits 156 0x402100000000000000000 0xffffffffffffffef784021e7fbfffffffffffff
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in

private def sM441 := fromBits 156 0x402080000000000000000 0xffffffffffffffdf704020edfefffffffffffff
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in

private def sM443 := fromBits 156 0x402040000000000000000 0xffffffffffffffbf6040206f7fbffffffffffff
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in

private def sM444 := fromBits 156 0x402020000000000000000 0xffffffffffffff7f4040202fdfeffffffffffff
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in

private def sG72 := fromBits 160 0x2000000000000000000 0xffffffffffffffffffc003ffffffffffffffffff
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def bG72_4 : At sG72 2 4 :=
  advised sG72 2 4 (nat_lit 0x14ae999865767b9184c28d87e4344d728100e001800bd09001b4409781303293e065481e74e829bf536989db498d2e718ed021deb4c76e5a14b40b8a7a3dd6b40142181dc30c89627d2538a17265182f250e9b1180a8765c591a7148c286cde3636e4c61c02e3cfa7221b22008a9a34c194619702c19ec7ea63337fb9b725a44d4ba0fa102f80c787b8ce61f92aa0b853930626cbbb8c03e483e532047dc3aa10b079d3a2046e2487c56ed52d16cd86938096d6046987f754504a06411aa84) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def bG72_5 : At sG72 2 5 :=
  advised sG72 2 5 (nat_lit 0x1000900677020a308979ab87e91d0c83392951a66805558fdbf808842df1869777ced1c124cf0423d1e22b03e000386848cb5fd88a326e988b5ca6dc430d4039da2032cf0b42baf4c13bb72fd3f819f8022603c201e2660c5288928d4a7e2dcb8499716aae52227eb5aa630004def200c6d4a75bde38532c380c204c653a707efbcc9ebcdcf3a4fec700001a7e4887849d4e24fa58c6406dc3d494a994c84c448690248c8360704c3455d55da0d1e626f49c3e000d9bef123d2111043c1c4fb64e3aaf4057f27a42f3a7626ebf13de800107f721323c369e0e7f321727b3de7c0e9d4135dc42f0018060966cc8b1079c1020806a9bf78388906d697e01d8ae4c3dbdf7a9a53c0652009b720a19aea8f47e4c2a183ced8c8292818c6642267b4fe84ffbaa90b2b20ab359f00b9f020276b4087c8471ba7d063807b74c403140580001e47ca629c4e508112a0fc4000949253b012250e8a83c13001406b081009a48d6300a80a9a8c98acd32228e106c70a982613205236411a4baccf9f112465140641bba6963b322136465101c4ccafb75237eb6d3fbd338c45e1ca511bdced6c100e104000cf096bae7fae3c9050b374019d14de4bb8f6a36ee7c6709d718a01ab2d9bad60bb1f63c19c4b5a7542a41f40938e0402a0fd000108faabf25c579051cc1091285120971e1b0dbfc208dfc5a78b4db903c0ca5dd4643f4d959f54b0d5e6e349be3c9f55d49ecb11a70c99ac6bcc504172280e65e33b3082d1499582f61ee703829a9f986930b3f80cb0c336403c2e06151e499c8da71859444131fbe) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def bG72_13 : At sG72 3 13 :=
  advised sG72 3 13 (nat_lit 0xbfd0b62fb81d8f2b2640690c10956aaa1f72443ad741430b8fcc04ab70ce1f96e3503a29426ef78007b73000cc931c540d79b09df9ebc9f97022b698848104fb5864eff0e01f1cb007b6a0d44a25783dfa3b406e53532936f4393b2f40a552c8a0017817510a64ecf8d7b1262c9d06427c201acde294c5218676d23041469a0000839416b2a872bfc8e1540443c14f4ba39c986e18f120510d74e7bb607137108dfafc8c8c88288fdf12ddc8d0f10855960ca9c038801e827b559d8a12309e9b2b0e930c5806c6607c6d79a39cd58e92f381b1ad0c40c98127c20d58a52246189f94c5642c604cbe0a6af49852b4985a3ea049354755c34066fb18dc012f6137a2b28a22fb0b88856fb1aa7785fb1511d1c4c38698800f8461d85383fceff16f875cbee6dad9c64d4ab6c68d34730ebb689ed53e24209daa13a9185018cd10d54e1c65b75e99e646d4e38ac4219d44814b00f7939480731e0e1bc10d134b23bd3f69880154abefec6a31854cb9bf34655e6003c156f872162691b45439845dbbe4701e458bda4d2f082ee4886c4fcc152ce0e6a1e98698ca016408187662140bd111442d6316495fe2fc79c119408c70d6db6065536b584018c9bd1ae55104bf8a238c20aabeb46dffc01bb9d185a32942a6a07e0fe41636d9081f5c5f3e2d5620b8e03c6c01508d8129bbd261362005bb798c187cf30709815aaaa6987acb5081cc47be310daf09c62d680f1709ab710a5fdf64cd13714b41618c4f523b35428046549d2258ca1745fd46834719440d45da092500ffc507062c1ac9711b994e3012c980f62a077e45db00c0ea85b94f6901207ea1fbac36882093aaa2d3318c42baaf054443c3afb19a382629fcc58572c310622060cf62503a13937274d2f0c3e16f602fff7c7c072e3202185415019fb9af3d46fa7fb71c35858b61601d2c7bc05904bbde411a55cb0c07369a57b030e0d9256da96161126de) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def bG72_14 : At sG72 3 14 :=
  advised sG72 3 14 (nat_lit 0xbd6c837a6da747f41f86c4fce77fcb742e31d9a71f66edb98f823e8a16fd051242c424d21c934d50615bead2204ec4a17940ee4b834eb2608397d8c076ab544606e1ac5cda654f09f3ce68d7b63aa212afda6f009d4a42c2146f3514eb97ed8157091544088bd1b143660ea69e780281b00081cca1d4739c8081580726d2f1fd1067210a1e5b52085f19254f0ec8829bf0c1906a5749ca6e1a033f1e2456bfd1a6070725a8018008db40e3ccf4e162ccef77cc25103f506af35a87e588824ef6ea40e4d8a3613f032c4032e48c792b8ae5cf2d0623250d21a068d362d13ba32c18166b32818aad9ea9bd2a41192856ad800864025f2ad1dfe058944c202d76cca042db869a37cba7cc9df69209fa2c8218f8409100f09e3e0f41ca071bdfc1c024d33363731a116807fe80c2a103c216356f25a84af60577128f9ced6cba4234803655c493c687c51a89fc004464742382c1c0b89cddc44e0363c2c0f7254199c07f54829d71b9d8b73fcaddd7bb6ca2921b90a46c4662f0c065e8014c58fbea3ea3bc76c4ed09ce55674e6227441ae198666ff720bacf272bcfc76d3d9ba7e79b341310dec870332b51bb77024b6004789483180b2a2c85d8414cf7ce857316dc89b1936fcbb2ea903a8e469544b7f95ab48a717ead5a601f2be35c9221afc00a35653fe7d2939e998c7c34d1c900f5f683a1aab26f37) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def bG72_60 : At sG72 5 60 :=
  advised sG72 5 60 (nat_lit 0x1c65eb6d1b1a924dac428aa265a0e96be546d074c5c2c6c5f43fe04e1f8a1020348f3b8d35b36a703031528b9192241a640011044496c4120c2490c4903839f8e42e17182e0442c5e15d86cd17587072cc50f383a2b96457eedcd16889e37952b537f0821e67a02661aa6d28f710019ec32e4882a86886bb96a743c9ab440bdbb7015323c3fa33c1702a1eee322c368894a70fe24aef77e511863d0ccf6a7e8c3e7feb13e06469f01109a200f50d2b036ea8ac40cef8b30862fe20d4ba48897f8ccf0705de2f2f13d10ca400e58cd2f46460161ac15b37a3522e48a1703f4000da606657c538a7be94afacbe61a8e43294ca0ff51129) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def bG72_61 : At sG72 5 61 :=
  advised sG72 5 61 (nat_lit 0x1577f06a5c0822ea8c01851b12da62a9ed88205c3c1e1c489bbf8f1e8973eb64bb204111e918506c68bfc9b0b1284747b4a00ea98132aadb0ff29b23ff4748771a91e46dd3b0c3a2e42c0156426dbfa0db24945c5e79c0140c3ee4d955f030c001a8a83c871600d38e72b3a8b4661e4a1976f63ae5babb8e37a3b0f400961f9aec59efc5089e630009bb455c905dcc88439218366aa4959280e4c6258c0c865699b302208468b5f43086018f223ccf3699f05e69deb350e0e0e1c4800d0e70970f86f388b10406c7ae8c258a4253e52c968e06116ec5c8038a0f08b2c06df9c605ce0a3c142adbf7b8e2f727e29e1c523cc5d092cbd9500214187ea4050046e8ae508336f07656e7680327ffae7be57ec9f3db804512d7cb0879f834a368e8ead144d848f7ea428fb10184c1ed625c076948501d57c0285a0e0ec14de529ca2650433d187927adbe0dbc245082e17e4aee3c241a9bc620430a129f0d2e4d8399f4c11f79b86e71421268de8a578b5ccd887eff2e0000f96e7d36caa43f459a103b1300c06757dd7b5518fcc1957283a5d10b5f3b15080d400e2a9c53afda02603d4269cf0866712ab0679adc35b8421d068be08a3a4b5d01402e6200481fe247ad013a0af12d0805bea88edb5ef53e7c7962c4d200c5e95619f080132e5ed37fffe1903ef5d913765902020a8de5db2aab358c9e58b8fccc58014cca27dccba9b26c8cb9301017df2f57bc23d50054c6593a70be5fb508c355d9a729381706409359c6b02e4c3ca2d90dcc069a11b5d278db85e8d423154996a4a6e978905c862bc2feb87e076400359d20e0f7e02fb3e6b4838b2c789c17008a270d8cf01edd9a0b40f455df883de7c26c848aba05b8cf0fda76fd982808f185539868c0cead9e6afd1a05282c15d61a7d0ce02600165069eec8e584bbb43469918448f05a7179f46e31c653afc5731c282d126ade6e7e02400c077541f9883c6d83d790446a2249e432da63d8d657095959c5f037439a82d030c0dc880c84796c5a8c46b942733c0c639a850904be6b490967a005be) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def bG72_31 : At sG72 4 31 :=
  advised sG72 4 31 (nat_lit 0x4403a60277eb791c5410d00c42109499548c3ee0675745f21ab1e53e3ebcb62caa3e89aca386948b2da421ca373aa616e56800064baa87a8a6f0ba59d868f56c33edb87eda6164780714951be364ec0cdfbc0802c0498ea213d9f67a39c07fb2c20d369f3be79e7a7a406c0f8fb24578dcea5ea449b11ff7c40d5c0ca28d24aee5ca2ac2b2c84a92c6ecd0f37ac4363078801f192e1361a518cef85c5970e240f2f48eb90605fe6120460b05c47f140d55168d676abc4cea05d2c295625f04c15f59e6ed80a1e93aa19f1ed84f5563fc0b4416100aaaeb4a7a9445ac5705e218216f9d00aa8c3f11ba8b754e7db6f1a20bc5093f85fd1fc4f755fdf84630826e4f79208d04ea12223792443ea49a98100fa318a11e54f53641521910ff1cf1f0ff8cbb05696c2c107ba8133546bc30d5fa42090494e8ca00074eec54958a5aa48b7f175a2d8d4d21b41652e080ba80a189c08b8c6e605482c39375008f40e0e639bc82a9e7a2f84de8ee3e1dbd35f1cf46ec0cacf70141781006521234fd760c103fb5c06348bfb5950094f4819d60129bf82895961d58b23fd020d8029080c299103211df851c98b2540ebc1ce5aaa98c68750fd17921818a0b82687c8c451b503bc2ed3cf8620fcf4082e0272b18a0dc04c85d82c09a00242fd2433955e58b94c7c4107862637f150c3800ec993c55cddd95012af008118055c78f81438d6ef00fde3c59843cdc4ac18259b0e1871dd22d46b2cc421f735e86c3ea594e2008304c1986f5d194300399169d8270766d5193f0f35c4fce990301d7f3c6da0da12e6003119357c489762a250433d9c244e1723188dde393ecab051916c7957269ad3bd203787b51e468ba53103af0d3a0cb8240e1c4a85251ab2c1042a82e97e376c7a6046579404371892434acc88c03b0709698a3c363bda1c037aea13c423516a33020616481711944511006d215ba800af04001010d0f109e985ee6cc130c79c903184da4dbc46d7d6fc99752cf23103f068c7b18d06135e51603ccf5080c3334324685f2050bc895066e0361421d6ec53733381c2214f1ada8e861ec7cce7a4144a442636adf2da200d254821414f1581001b2ea8581627a81f09bcc088a040883550094cf4de13919be0645fe77664b744564a1931676636313ae7577685810d0259cf54ea3b7fcea360703041be8fc254a3984b60744006aa09a555a69d19a2eac0d57c3722dd48aaf16fc0c12d5fdaddd2fbb4779f4fe39f8f78d7c348b05c4bb8330c24873aec67f702a) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in



theorem stepH1 : OMA.R_Green14_W_3_13_R1_H1_R1.H1 := by
  intro LL RR _ _ hdisj
  dsimp only
  intro hno
  by_contra hcon
  push Not at hcon
  let T : Nat → Prop := fun x =>
    x ≤ 158 ∧ (x = 79 ∨ (x < 79 ∧ 79-x ∈ LL) ∨ (79 < x ∧ x-79 ∈ RR))
  have ht : NoTriple T := by
    intro a d hd h0 h1 h2
    obtain ⟨-, r0⟩ := h0
    obtain ⟨-, r1⟩ := h1
    obtain ⟨hb2, r2⟩ := h2
    by_cases hmid : a + d = 79
    · rcases r0 with h | ⟨-, hl⟩ | ⟨h, -⟩
      · omega
      · rcases r2 with h' | ⟨h', -⟩ | ⟨-, hr⟩
        · omega
        · omega
        · have e1 : 79 - a = d := by omega
          have e2 : a + 2*d - 79 = d := by omega
          rw [e1] at hl
          rw [e2] at hr
          exact Finset.disjoint_left.mp hdisj hl hr
      · omega
    · exact hno a d hd (by omega) hmid r0 r1 r2
  have hm : WindowMeets 159 T := by
    intro a d hd he
    obtain ⟨t, htd⟩ := hcon a d hd (by omega)
    have hle : t.val * d ≤ 12 * d := Nat.mul_le_mul_right d (by have := t.isLt; omega)
    exact ⟨t.val, by have := t.isLt; omega, by omega, htd⟩
  have hc : T 79 := ⟨by decide, Or.inl rfl⟩
  obtain ⟨S, h⟩ := Near.nearFromT ht hm hc
  exact commonNearImpossible h (nearFromGaps nearGapClosed3 nearGapClosed4 nearGapClosed5 nearGapClosed6 nearGapClosed7 nearGapClosed8 nearLong) N800

end OMA.GreenH2Windows


theorem OMA.solution : OMA.R_Green14_W_3_13_R1_H1_R1.H1 :=
  OMA.GreenH2Windows.stepH1
