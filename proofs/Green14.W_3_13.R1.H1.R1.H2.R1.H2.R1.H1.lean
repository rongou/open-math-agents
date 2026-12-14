import OMAReductions.R_Green14_W_3_13_R1_H1_R1_H2_R1_H2_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_13.R1.H1.R1.H2.R1.H2.lean (author @bgross0; it reuses the merged certificate by @Kay0k1, credits kept below)
-- The declarations below are copied verbatim from that merged proof (all of it except its final OMA.solution).

/- The progression masks, packed search, and its soundness lemmas are from
   the merged Green14 proof, including the work credited there to PRs 4877,
   5267 and 5642. This certificate covers the 158-site board with 78 red
   and 80 blue. Each subtree uses the first shortest remaining progression. -/
/-! Exact restricted-coloring corollary. Reuses the merged certificate by @Kay0k1 from commit b36180aa7725fd4fc5a1bdc85268f83590a1c5b8, with its existing credits preserved. The final adapter interprets the Boolean coloring directly as the certified red set. -/
namespace OMA.GreenShort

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

private theorem dfs_sound (fuel : Nat) (s : State) (ok : dfs fuel s = true) : Closed s := by
  induction fuel generalizing s with
  | zero => contradiction
  | succ fuel ih =>
    intro R bound hn hit hs ha
    let i := splitSlot s
    let rest := live s i
    let p := pointIndex rest
    obtain ⟨t, ht, hrt⟩ := hit i
    have hbit : rest.testBit (5*t) = true := by simp [rest, live, ht, ha t hrt]
    change (if rest = 0 then true else if rest = 1 <<< (5*p) then dfs fuel (leftStep s p)
      else dfs fuel (leftStep s p) && dfs fuel (rightStep s p)) = true at ok
    split at ok
    · rename_i he
      simp [he] at hbit
    · have left (hp : R p) (hl : dfs fuel (leftStep s p) = true) : False :=
        ih _ hl R bound hn hit (join_good hs (mark_good hn hp (bound _ hp))) (add_safe hs ha hp)
      split at ok
      · rename_i he
        rw [he, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow] at hbit
        exact left ((show t = p by have := of_decide_eq_true hbit; omega) ▸ hrt) ok
      · obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp ok
        by_cases hp : R p
        · exact left hp hl
        · exact ih _ hr R bound hn hit hs (erase_safe ha hp)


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

private def WindowMeets (n : Nat) (R : Nat → Prop) : Prop :=
  ∀ a d, 0 < d → a + 12*d < n → ∃ t ≤ 12, R (a + t*d)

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


private theorem forkList {pick : Nat → Nat} {seed : State} (path : List Bool)
    (left : Branch pick seed (false :: path))
    (right : Branch pick seed (true :: path)) :
    Branch pick seed path := by
  have hleft : ClosedOpt
      ((walkList pick seed path).bind (advanceOne pick 162 false)) := left.closed
  have hright : ClosedOpt
      ((walkList pick seed path).bind (advanceOne pick 162 true)) := right.closed
  exact ⟨bind_fork _ _ (advanceOne_sound pick 162) (walkList pick seed path) hleft hright⟩


private def bits : Nat → Nat → List Bool
  | 0, _ => []
  | depth + 1, path => (path % 2 == 1) :: bits depth (path / 2)


private abbrev At (s : State) (d p : Nat) := Branch medianPoint s (bits d p)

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

private def seed158 := fromBits 158 0x40000000000000000000 0x3ffffffffffffffffffeffffffffffffffffffff
private abbrev A158 (d p : Nat) := At seed158 d p
private structure Certified (d p : Nat) : Type where
  proof : A158 d p
private theorem leaf158 (d p budget : Nat)
    (h : adviceOpt (1 <<< budget) (walkList medianPoint seed158 (bits d p)) = true) : A158 d p :=
  advised seed158 d p (1 <<< budget) h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def b8 : Certified 3 8 := ⟨leaf158 _ _ 3260 (by decide +kernel)⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def b18 : Certified 4 18 := ⟨leaf158 _ _ 3723 (by decide +kernel)⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def b38 : Certified 5 38 := ⟨leaf158 _ _ 2107 (by decide +kernel)⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def b78 : Certified 6 78 := ⟨leaf158 _ _ 3063 (by decide +kernel)⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def b79 : Certified 6 79 := ⟨leaf158 _ _ 6943 (by decide +kernel)⟩
private def b39 : Certified 5 39 := ⟨forkList (bits 5 39) b78.proof b79.proof⟩
private def b19 : Certified 4 19 := ⟨forkList (bits 4 19) b38.proof b39.proof⟩
private def b9 : Certified 3 9 := ⟨forkList (bits 3 9) b18.proof b19.proof⟩
private def b4 : Certified 2 4 := ⟨forkList (bits 2 4) b8.proof b9.proof⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def b20 : Certified 4 20 := ⟨leaf158 _ _ 3471 (by decide +kernel)⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def b42 : Certified 5 42 := ⟨leaf158 _ _ 3770 (by decide +kernel)⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def b43 : Certified 5 43 := ⟨leaf158 _ _ 8729 (by decide +kernel)⟩
private def b21 : Certified 4 21 := ⟨forkList (bits 4 21) b42.proof b43.proof⟩
private def b10 : Certified 3 10 := ⟨forkList (bits 3 10) b20.proof b21.proof⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def b44 : Certified 5 44 := ⟨leaf158 _ _ 2328 (by decide +kernel)⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def b90 : Certified 6 90 := ⟨leaf158 _ _ 3665 (by decide +kernel)⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def b182 : Certified 7 182 := ⟨leaf158 _ _ 1068 (by decide +kernel)⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def b183 : Certified 7 183 := ⟨leaf158 _ _ 9131 (by decide +kernel)⟩
private def b91 : Certified 6 91 := ⟨forkList (bits 6 91) b182.proof b183.proof⟩
private def b45 : Certified 5 45 := ⟨forkList (bits 5 45) b90.proof b91.proof⟩
private def b22 : Certified 4 22 := ⟨forkList (bits 4 22) b44.proof b45.proof⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def b92 : Certified 6 92 := ⟨leaf158 _ _ 7482 (by decide +kernel)⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def b186 : Certified 7 186 := ⟨leaf158 _ _ 3533 (by decide +kernel)⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def b187 : Certified 7 187 := ⟨leaf158 _ _ 6486 (by decide +kernel)⟩
private def b93 : Certified 6 93 := ⟨forkList (bits 6 93) b186.proof b187.proof⟩
private def b46 : Certified 5 46 := ⟨forkList (bits 5 46) b92.proof b93.proof⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def b94 : Certified 6 94 := ⟨leaf158 _ _ 9209 (by decide +kernel)⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def b190 : Certified 7 190 := ⟨leaf158 _ _ 6766 (by decide +kernel)⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def b382 : Certified 8 382 := ⟨leaf158 _ _ 6044 (by decide +kernel)⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def b383 : Certified 8 383 := ⟨leaf158 _ _ 8343 (by decide +kernel)⟩
private def b191 : Certified 7 191 := ⟨forkList (bits 7 191) b382.proof b383.proof⟩
private def b95 : Certified 6 95 := ⟨forkList (bits 6 95) b190.proof b191.proof⟩
private def b47 : Certified 5 47 := ⟨forkList (bits 5 47) b94.proof b95.proof⟩
private def b23 : Certified 4 23 := ⟨forkList (bits 4 23) b46.proof b47.proof⟩
private def b11 : Certified 3 11 := ⟨forkList (bits 3 11) b22.proof b23.proof⟩
private def b5 : Certified 2 5 := ⟨forkList (bits 2 5) b10.proof b11.proof⟩
private def b2 : Certified 1 2 := ⟨forkList (bits 1 2) b4.proof b5.proof⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def b24 : Certified 4 24 := ⟨leaf158 _ _ 4190 (by decide +kernel)⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def b50 : Certified 5 50 := ⟨leaf158 _ _ 5693 (by decide +kernel)⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def b102 : Certified 6 102 := ⟨leaf158 _ _ 6631 (by decide +kernel)⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def b103 : Certified 6 103 := ⟨leaf158 _ _ 8185 (by decide +kernel)⟩
private def b51 : Certified 5 51 := ⟨forkList (bits 5 51) b102.proof b103.proof⟩
private def b25 : Certified 4 25 := ⟨forkList (bits 4 25) b50.proof b51.proof⟩
private def b12 : Certified 3 12 := ⟨forkList (bits 3 12) b24.proof b25.proof⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def b52 : Certified 5 52 := ⟨leaf158 _ _ 2685 (by decide +kernel)⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def b106 : Certified 6 106 := ⟨leaf158 _ _ 2622 (by decide +kernel)⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def b107 : Certified 6 107 := ⟨leaf158 _ _ 8833 (by decide +kernel)⟩
private def b53 : Certified 5 53 := ⟨forkList (bits 5 53) b106.proof b107.proof⟩
private def b26 : Certified 4 26 := ⟨forkList (bits 4 26) b52.proof b53.proof⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def b216 : Certified 7 216 := ⟨leaf158 _ _ 4119 (by decide +kernel)⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def b217 : Certified 7 217 := ⟨leaf158 _ _ 8600 (by decide +kernel)⟩
private def b108 : Certified 6 108 := ⟨forkList (bits 6 108) b216.proof b217.proof⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def b218 : Certified 7 218 := ⟨leaf158 _ _ 3919 (by decide +kernel)⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def b438 : Certified 8 438 := ⟨leaf158 _ _ 1839 (by decide +kernel)⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def b439 : Certified 8 439 := ⟨leaf158 _ _ 8829 (by decide +kernel)⟩
private def b219 : Certified 7 219 := ⟨forkList (bits 7 219) b438.proof b439.proof⟩
private def b109 : Certified 6 109 := ⟨forkList (bits 6 109) b218.proof b219.proof⟩
private def b54 : Certified 5 54 := ⟨forkList (bits 5 54) b108.proof b109.proof⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def b110 : Certified 6 110 := ⟨leaf158 _ _ 8983 (by decide +kernel)⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def b222 : Certified 7 222 := ⟨leaf158 _ _ 8858 (by decide +kernel)⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def b446 : Certified 8 446 := ⟨leaf158 _ _ 8445 (by decide +kernel)⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def b894 : Certified 9 894 := ⟨leaf158 _ _ 7217 (by decide +kernel)⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def b895 : Certified 9 895 := ⟨leaf158 _ _ 6511 (by decide +kernel)⟩
private def b447 : Certified 8 447 := ⟨forkList (bits 8 447) b894.proof b895.proof⟩
private def b223 : Certified 7 223 := ⟨forkList (bits 7 223) b446.proof b447.proof⟩
private def b111 : Certified 6 111 := ⟨forkList (bits 6 111) b222.proof b223.proof⟩
private def b55 : Certified 5 55 := ⟨forkList (bits 5 55) b110.proof b111.proof⟩
private def b27 : Certified 4 27 := ⟨forkList (bits 4 27) b54.proof b55.proof⟩
private def b13 : Certified 3 13 := ⟨forkList (bits 3 13) b26.proof b27.proof⟩
private def b6 : Certified 2 6 := ⟨forkList (bits 2 6) b12.proof b13.proof⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def b56 : Certified 5 56 := ⟨leaf158 _ _ 4309 (by decide +kernel)⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def b114 : Certified 6 114 := ⟨leaf158 _ _ 2037 (by decide +kernel)⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def b230 : Certified 7 230 := ⟨leaf158 _ _ 3324 (by decide +kernel)⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def b231 : Certified 7 231 := ⟨leaf158 _ _ 9195 (by decide +kernel)⟩
private def b115 : Certified 6 115 := ⟨forkList (bits 6 115) b230.proof b231.proof⟩
private def b57 : Certified 5 57 := ⟨forkList (bits 5 57) b114.proof b115.proof⟩
private def b28 : Certified 4 28 := ⟨forkList (bits 4 28) b56.proof b57.proof⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def b116 : Certified 6 116 := ⟨leaf158 _ _ 3304 (by decide +kernel)⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def b117 : Certified 6 117 := ⟨leaf158 _ _ 8868 (by decide +kernel)⟩
private def b58 : Certified 5 58 := ⟨forkList (bits 5 58) b116.proof b117.proof⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def b236 : Certified 7 236 := ⟨leaf158 _ _ 1629 (by decide +kernel)⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def b474 : Certified 8 474 := ⟨leaf158 _ _ 2054 (by decide +kernel)⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def b475 : Certified 8 475 := ⟨leaf158 _ _ 8762 (by decide +kernel)⟩
private def b237 : Certified 7 237 := ⟨forkList (bits 7 237) b474.proof b475.proof⟩
private def b118 : Certified 6 118 := ⟨forkList (bits 6 118) b236.proof b237.proof⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def b952 : Certified 9 952 := ⟨leaf158 _ _ 4910 (by decide +kernel)⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def b1906 : Certified 10 1906 := ⟨leaf158 _ _ 8181 (by decide +kernel)⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def b1907 : Certified 10 1907 := ⟨leaf158 _ _ 8339 (by decide +kernel)⟩
private def b953 : Certified 9 953 := ⟨forkList (bits 9 953) b1906.proof b1907.proof⟩
private def b476 : Certified 8 476 := ⟨forkList (bits 8 476) b952.proof b953.proof⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def b477 : Certified 8 477 := ⟨leaf158 _ _ 4529 (by decide +kernel)⟩
private def b238 : Certified 7 238 := ⟨forkList (bits 7 238) b476.proof b477.proof⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def b956 : Certified 9 956 := ⟨leaf158 _ _ 8538 (by decide +kernel)⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def b1914 : Certified 10 1914 := ⟨leaf158 _ _ 2793 (by decide +kernel)⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def b1915 : Certified 10 1915 := ⟨leaf158 _ _ 7243 (by decide +kernel)⟩
private def b957 : Certified 9 957 := ⟨forkList (bits 9 957) b1914.proof b1915.proof⟩
private def b478 : Certified 8 478 := ⟨forkList (bits 8 478) b956.proof b957.proof⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def b958 : Certified 9 958 := ⟨leaf158 _ _ 5552 (by decide +kernel)⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def b1918 : Certified 10 1918 := ⟨leaf158 _ _ 4489 (by decide +kernel)⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def b3838 : Certified 11 3838 := ⟨leaf158 _ _ 3684 (by decide +kernel)⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def b3839 : Certified 11 3839 := ⟨leaf158 _ _ 7215 (by decide +kernel)⟩
private def b1919 : Certified 10 1919 := ⟨forkList (bits 10 1919) b3838.proof b3839.proof⟩
private def b959 : Certified 9 959 := ⟨forkList (bits 9 959) b1918.proof b1919.proof⟩
private def b479 : Certified 8 479 := ⟨forkList (bits 8 479) b958.proof b959.proof⟩
private def b239 : Certified 7 239 := ⟨forkList (bits 7 239) b478.proof b479.proof⟩
private def b119 : Certified 6 119 := ⟨forkList (bits 6 119) b238.proof b239.proof⟩
private def b59 : Certified 5 59 := ⟨forkList (bits 5 59) b118.proof b119.proof⟩
private def b29 : Certified 4 29 := ⟨forkList (bits 4 29) b58.proof b59.proof⟩
private def b14 : Certified 3 14 := ⟨forkList (bits 3 14) b28.proof b29.proof⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def b120 : Certified 6 120 := ⟨leaf158 _ _ 1837 (by decide +kernel)⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def b242 : Certified 7 242 := ⟨leaf158 _ _ 3404 (by decide +kernel)⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def b486 : Certified 8 486 := ⟨leaf158 _ _ 1029 (by decide +kernel)⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def b1948 : Certified 10 1948 := ⟨leaf158 _ _ 5806 (by decide +kernel)⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def b1949 : Certified 10 1949 := ⟨leaf158 _ _ 5626 (by decide +kernel)⟩
private def b974 : Certified 9 974 := ⟨forkList (bits 9 974) b1948.proof b1949.proof⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def b975 : Certified 9 975 := ⟨leaf158 _ _ 3792 (by decide +kernel)⟩
private def b487 : Certified 8 487 := ⟨forkList (bits 8 487) b974.proof b975.proof⟩
private def b243 : Certified 7 243 := ⟨forkList (bits 7 243) b486.proof b487.proof⟩
private def b121 : Certified 6 121 := ⟨forkList (bits 6 121) b242.proof b243.proof⟩
private def b60 : Certified 5 60 := ⟨forkList (bits 5 60) b120.proof b121.proof⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def b122 : Certified 6 122 := ⟨leaf158 _ _ 5829 (by decide +kernel)⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def b246 : Certified 7 246 := ⟨leaf158 _ _ 6885 (by decide +kernel)⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def b988 : Certified 9 988 := ⟨leaf158 _ _ 2246 (by decide +kernel)⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def b989 : Certified 9 989 := ⟨leaf158 _ _ 8262 (by decide +kernel)⟩
private def b494 : Certified 8 494 := ⟨forkList (bits 8 494) b988.proof b989.proof⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def b990 : Certified 9 990 := ⟨leaf158 _ _ 5152 (by decide +kernel)⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def b1982 : Certified 10 1982 := ⟨leaf158 _ _ 4294 (by decide +kernel)⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def b1983 : Certified 10 1983 := ⟨leaf158 _ _ 9919 (by decide +kernel)⟩
private def b991 : Certified 9 991 := ⟨forkList (bits 9 991) b1982.proof b1983.proof⟩
private def b495 : Certified 8 495 := ⟨forkList (bits 8 495) b990.proof b991.proof⟩
private def b247 : Certified 7 247 := ⟨forkList (bits 7 247) b494.proof b495.proof⟩
private def b123 : Certified 6 123 := ⟨forkList (bits 6 123) b246.proof b247.proof⟩
private def b61 : Certified 5 61 := ⟨forkList (bits 5 61) b122.proof b123.proof⟩
private def b30 : Certified 4 30 := ⟨forkList (bits 4 30) b60.proof b61.proof⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def b248 : Certified 7 248 := ⟨leaf158 _ _ 5970 (by decide +kernel)⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def b498 : Certified 8 498 := ⟨leaf158 _ _ 2526 (by decide +kernel)⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def b499 : Certified 8 499 := ⟨leaf158 _ _ 7788 (by decide +kernel)⟩
private def b249 : Certified 7 249 := ⟨forkList (bits 7 249) b498.proof b499.proof⟩
private def b124 : Certified 6 124 := ⟨forkList (bits 6 124) b248.proof b249.proof⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def b250 : Certified 7 250 := ⟨leaf158 _ _ 9998 (by decide +kernel)⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def b1004 : Certified 9 1004 := ⟨leaf158 _ _ 3223 (by decide +kernel)⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def b2010 : Certified 10 2010 := ⟨leaf158 _ _ 2375 (by decide +kernel)⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def b2011 : Certified 10 2011 := ⟨leaf158 _ _ 9904 (by decide +kernel)⟩
private def b1005 : Certified 9 1005 := ⟨forkList (bits 9 1005) b2010.proof b2011.proof⟩
private def b502 : Certified 8 502 := ⟨forkList (bits 8 502) b1004.proof b1005.proof⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def b2012 : Certified 10 2012 := ⟨leaf158 _ _ 3624 (by decide +kernel)⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def b2013 : Certified 10 2013 := ⟨leaf158 _ _ 7232 (by decide +kernel)⟩
private def b1006 : Certified 9 1006 := ⟨forkList (bits 9 1006) b2012.proof b2013.proof⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def b2014 : Certified 10 2014 := ⟨leaf158 _ _ 5910 (by decide +kernel)⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def b2015 : Certified 10 2015 := ⟨leaf158 _ _ 9366 (by decide +kernel)⟩
private def b1007 : Certified 9 1007 := ⟨forkList (bits 9 1007) b2014.proof b2015.proof⟩
private def b503 : Certified 8 503 := ⟨forkList (bits 8 503) b1006.proof b1007.proof⟩
private def b251 : Certified 7 251 := ⟨forkList (bits 7 251) b502.proof b503.proof⟩
private def b125 : Certified 6 125 := ⟨forkList (bits 6 125) b250.proof b251.proof⟩
private def b62 : Certified 5 62 := ⟨forkList (bits 5 62) b124.proof b125.proof⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def b504 : Certified 8 504 := ⟨leaf158 _ _ 2496 (by decide +kernel)⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def b1010 : Certified 9 1010 := ⟨leaf158 _ _ 2455 (by decide +kernel)⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def b1011 : Certified 9 1011 := ⟨leaf158 _ _ 9519 (by decide +kernel)⟩
private def b505 : Certified 8 505 := ⟨forkList (bits 8 505) b1010.proof b1011.proof⟩
private def b252 : Certified 7 252 := ⟨forkList (bits 7 252) b504.proof b505.proof⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def b1012 : Certified 9 1012 := ⟨leaf158 _ _ 2269 (by decide +kernel)⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def b2026 : Certified 10 2026 := ⟨leaf158 _ _ 2086 (by decide +kernel)⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def b2027 : Certified 10 2027 := ⟨leaf158 _ _ 8575 (by decide +kernel)⟩
private def b1013 : Certified 9 1013 := ⟨forkList (bits 9 1013) b2026.proof b2027.proof⟩
private def b506 : Certified 8 506 := ⟨forkList (bits 8 506) b1012.proof b1013.proof⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def b2028 : Certified 10 2028 := ⟨leaf158 _ _ 2017 (by decide +kernel)⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def b2029 : Certified 10 2029 := ⟨leaf158 _ _ 9809 (by decide +kernel)⟩
private def b1014 : Certified 9 1014 := ⟨forkList (bits 9 1014) b2028.proof b2029.proof⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def b2030 : Certified 10 2030 := ⟨leaf158 _ _ 7598 (by decide +kernel)⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def b4062 : Certified 11 4062 := ⟨leaf158 _ _ 6754 (by decide +kernel)⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def b8126 : Certified 12 8126 := ⟨leaf158 _ _ 4297 (by decide +kernel)⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def b16254 : Certified 13 16254 := ⟨leaf158 _ _ 8340 (by decide +kernel)⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def b16255 : Certified 13 16255 := ⟨leaf158 _ _ 2651 (by decide +kernel)⟩
private def b8127 : Certified 12 8127 := ⟨forkList (bits 12 8127) b16254.proof b16255.proof⟩
private def b4063 : Certified 11 4063 := ⟨forkList (bits 11 4063) b8126.proof b8127.proof⟩
private def b2031 : Certified 10 2031 := ⟨forkList (bits 10 2031) b4062.proof b4063.proof⟩
private def b1015 : Certified 9 1015 := ⟨forkList (bits 9 1015) b2030.proof b2031.proof⟩
private def b507 : Certified 8 507 := ⟨forkList (bits 8 507) b1014.proof b1015.proof⟩
private def b253 : Certified 7 253 := ⟨forkList (bits 7 253) b506.proof b507.proof⟩
private def b126 : Certified 6 126 := ⟨forkList (bits 6 126) b252.proof b253.proof⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def b1016 : Certified 9 1016 := ⟨leaf158 _ _ 5636 (by decide +kernel)⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def b1017 : Certified 9 1017 := ⟨leaf158 _ _ 9305 (by decide +kernel)⟩
private def b508 : Certified 8 508 := ⟨forkList (bits 8 508) b1016.proof b1017.proof⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def b2036 : Certified 10 2036 := ⟨leaf158 _ _ 2881 (by decide +kernel)⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def b4074 : Certified 11 4074 := ⟨leaf158 _ _ 1747 (by decide +kernel)⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def b4075 : Certified 11 4075 := ⟨leaf158 _ _ 9087 (by decide +kernel)⟩
private def b2037 : Certified 10 2037 := ⟨forkList (bits 10 2037) b4074.proof b4075.proof⟩
private def b1018 : Certified 9 1018 := ⟨forkList (bits 9 1018) b2036.proof b2037.proof⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def b4076 : Certified 11 4076 := ⟨leaf158 _ _ 4728 (by decide +kernel)⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def b4077 : Certified 11 4077 := ⟨leaf158 _ _ 7440 (by decide +kernel)⟩
private def b2038 : Certified 10 2038 := ⟨forkList (bits 10 2038) b4076.proof b4077.proof⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def b8156 : Certified 12 8156 := ⟨leaf158 _ _ 1295 (by decide +kernel)⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def b8157 : Certified 12 8157 := ⟨leaf158 _ _ 9703 (by decide +kernel)⟩
private def b4078 : Certified 11 4078 := ⟨forkList (bits 11 4078) b8156.proof b8157.proof⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def b8158 : Certified 12 8158 := ⟨leaf158 _ _ 7938 (by decide +kernel)⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def b16318 : Certified 13 16318 := ⟨leaf158 _ _ 4100 (by decide +kernel)⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def b16319 : Certified 13 16319 := ⟨leaf158 _ _ 6997 (by decide +kernel)⟩
private def b8159 : Certified 12 8159 := ⟨forkList (bits 12 8159) b16318.proof b16319.proof⟩
private def b4079 : Certified 11 4079 := ⟨forkList (bits 11 4079) b8158.proof b8159.proof⟩
private def b2039 : Certified 10 2039 := ⟨forkList (bits 10 2039) b4078.proof b4079.proof⟩
private def b1019 : Certified 9 1019 := ⟨forkList (bits 9 1019) b2038.proof b2039.proof⟩
private def b509 : Certified 8 509 := ⟨forkList (bits 8 509) b1018.proof b1019.proof⟩
private def b254 : Certified 7 254 := ⟨forkList (bits 7 254) b508.proof b509.proof⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def b1020 : Certified 9 1020 := ⟨leaf158 _ _ 6193 (by decide +kernel)⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def b4084 : Certified 11 4084 := ⟨leaf158 _ _ 2684 (by decide +kernel)⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def b4085 : Certified 11 4085 := ⟨leaf158 _ _ 9318 (by decide +kernel)⟩
private def b2042 : Certified 10 2042 := ⟨forkList (bits 10 2042) b4084.proof b4085.proof⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def b4086 : Certified 11 4086 := ⟨leaf158 _ _ 3516 (by decide +kernel)⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def b8174 : Certified 12 8174 := ⟨leaf158 _ _ 2919 (by decide +kernel)⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def b8175 : Certified 12 8175 := ⟨leaf158 _ _ 9259 (by decide +kernel)⟩
private def b4087 : Certified 11 4087 := ⟨forkList (bits 11 4087) b8174.proof b8175.proof⟩
private def b2043 : Certified 10 2043 := ⟨forkList (bits 10 2043) b4086.proof b4087.proof⟩
private def b1021 : Certified 9 1021 := ⟨forkList (bits 9 1021) b2042.proof b2043.proof⟩
private def b510 : Certified 8 510 := ⟨forkList (bits 8 510) b1020.proof b1021.proof⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def b2044 : Certified 10 2044 := ⟨leaf158 _ _ 6729 (by decide +kernel)⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def b8180 : Certified 12 8180 := ⟨leaf158 _ _ 1296 (by decide +kernel)⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def b8181 : Certified 12 8181 := ⟨leaf158 _ _ 9471 (by decide +kernel)⟩
private def b4090 : Certified 11 4090 := ⟨forkList (bits 11 4090) b8180.proof b8181.proof⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def b8182 : Certified 12 8182 := ⟨leaf158 _ _ 6233 (by decide +kernel)⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def b16366 : Certified 13 16366 := ⟨leaf158 _ _ 3758 (by decide +kernel)⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def b65468 : Certified 15 65468 := ⟨leaf158 _ _ 1617 (by decide +kernel)⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def b130938 : Certified 16 130938 := ⟨leaf158 _ _ 2692 (by decide +kernel)⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def b130939 : Certified 16 130939 := ⟨leaf158 _ _ 8632 (by decide +kernel)⟩
private def b65469 : Certified 15 65469 := ⟨forkList (bits 15 65469) b130938.proof b130939.proof⟩
private def b32734 : Certified 14 32734 := ⟨forkList (bits 14 32734) b65468.proof b65469.proof⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def b32735 : Certified 14 32735 := ⟨leaf158 _ _ 7002 (by decide +kernel)⟩
private def b16367 : Certified 13 16367 := ⟨forkList (bits 13 16367) b32734.proof b32735.proof⟩
private def b8183 : Certified 12 8183 := ⟨forkList (bits 12 8183) b16366.proof b16367.proof⟩
private def b4091 : Certified 11 4091 := ⟨forkList (bits 11 4091) b8182.proof b8183.proof⟩
private def b2045 : Certified 10 2045 := ⟨forkList (bits 10 2045) b4090.proof b4091.proof⟩
private def b1022 : Certified 9 1022 := ⟨forkList (bits 9 1022) b2044.proof b2045.proof⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def b4092 : Certified 11 4092 := ⟨leaf158 _ _ 7648 (by decide +kernel)⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def b16372 : Certified 13 16372 := ⟨leaf158 _ _ 2752 (by decide +kernel)⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def b16373 : Certified 13 16373 := ⟨leaf158 _ _ 8261 (by decide +kernel)⟩
private def b8186 : Certified 12 8186 := ⟨forkList (bits 12 8186) b16372.proof b16373.proof⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def b8187 : Certified 12 8187 := ⟨leaf158 _ _ 8825 (by decide +kernel)⟩
private def b4093 : Certified 11 4093 := ⟨forkList (bits 11 4093) b8186.proof b8187.proof⟩
private def b2046 : Certified 10 2046 := ⟨forkList (bits 10 2046) b4092.proof b4093.proof⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def b16376 : Certified 13 16376 := ⟨leaf158 _ _ 1804 (by decide +kernel)⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def b16377 : Certified 13 16377 := ⟨leaf158 _ _ 8375 (by decide +kernel)⟩
private def b8188 : Certified 12 8188 := ⟨forkList (bits 12 8188) b16376.proof b16377.proof⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def b16378 : Certified 13 16378 := ⟨leaf158 _ _ 7273 (by decide +kernel)⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def b65516 : Certified 15 65516 := ⟨leaf158 _ _ 3290 (by decide +kernel)⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def b131034 : Certified 16 131034 := ⟨leaf158 _ _ 2235 (by decide +kernel)⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def b131035 : Certified 16 131035 := ⟨leaf158 _ _ 7921 (by decide +kernel)⟩
private def b65517 : Certified 15 65517 := ⟨forkList (bits 15 65517) b131034.proof b131035.proof⟩
private def b32758 : Certified 14 32758 := ⟨forkList (bits 14 32758) b65516.proof b65517.proof⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def b65518 : Certified 15 65518 := ⟨leaf158 _ _ 3759 (by decide +kernel)⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def b131038 : Certified 16 131038 := ⟨leaf158 _ _ 5520 (by decide +kernel)⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def b131039 : Certified 16 131039 := ⟨leaf158 _ _ 6121 (by decide +kernel)⟩
private def b65519 : Certified 15 65519 := ⟨forkList (bits 15 65519) b131038.proof b131039.proof⟩
private def b32759 : Certified 14 32759 := ⟨forkList (bits 14 32759) b65518.proof b65519.proof⟩
private def b16379 : Certified 13 16379 := ⟨forkList (bits 13 16379) b32758.proof b32759.proof⟩
private def b8189 : Certified 12 8189 := ⟨forkList (bits 12 8189) b16378.proof b16379.proof⟩
private def b4094 : Certified 11 4094 := ⟨forkList (bits 11 4094) b8188.proof b8189.proof⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def b8190 : Certified 12 8190 := ⟨leaf158 _ _ 4157 (by decide +kernel)⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def b16382 : Certified 13 16382 := ⟨leaf158 _ _ 2016 (by decide +kernel)⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private def b16383 : Certified 13 16383 := ⟨leaf158 _ _ 8147 (by decide +kernel)⟩
private def b8191 : Certified 12 8191 := ⟨forkList (bits 12 8191) b16382.proof b16383.proof⟩
private def b4095 : Certified 11 4095 := ⟨forkList (bits 11 4095) b8190.proof b8191.proof⟩
private def b2047 : Certified 10 2047 := ⟨forkList (bits 10 2047) b4094.proof b4095.proof⟩
private def b1023 : Certified 9 1023 := ⟨forkList (bits 9 1023) b2046.proof b2047.proof⟩
private def b511 : Certified 8 511 := ⟨forkList (bits 8 511) b1022.proof b1023.proof⟩
private def b255 : Certified 7 255 := ⟨forkList (bits 7 255) b510.proof b511.proof⟩
private def b127 : Certified 6 127 := ⟨forkList (bits 6 127) b254.proof b255.proof⟩
private def b63 : Certified 5 63 := ⟨forkList (bits 5 63) b126.proof b127.proof⟩
private def b31 : Certified 4 31 := ⟨forkList (bits 4 31) b62.proof b63.proof⟩
private def b15 : Certified 3 15 := ⟨forkList (bits 3 15) b30.proof b31.proof⟩
private def b7 : Certified 2 7 := ⟨forkList (bits 2 7) b14.proof b15.proof⟩
private def b3 : Certified 1 3 := ⟨forkList (bits 1 3) b6.proof b7.proof⟩
private def b1 : Certified 0 1 := ⟨forkList (bits 0 1) b2.proof b3.proof⟩
private theorem coloring_false (closed : Closed seed158) (c : Nat → Bool)
    (hf : ∀ x y z, x<158 → y<158 → z<158 → c x=true → c y=true → c z=true → x+z=2*y → x=z)
    (hh : ∀ a d, 0<d → a+12*d<158 → ∃ i : Fin 13, c (a+i.val*d)=true)
    (hc : c 78 = true) (h80 : c 80 = false) : False := by
  let red (x : Nat) : Prop := x < 158 ∧ c x = true
  have bound (x : Nat) (hx : red x) : x ≤ 157 := by exact Nat.le_of_lt_succ hx.1
  have center : red 78 := ⟨by decide, hc⟩
  have nt : NoTriple red := by
    intro a d hd h0 h1 h2
    have e := hf a (a+d) (a+2*d) h0.1 h1.1 h2.1 h0.2 h1.2 h2.2 (by omega)
    omega
  have meets : WindowMeets 158 red := by
    intro a d hd hb
    obtain ⟨i, hi⟩ := hh a d hd hb
    have hile : i.val ≤ 12 := by omega
    have hmul := Nat.mul_le_mul_right d hile
    exact ⟨i.val, hile, by constructor; omega; exact hi⟩
  have marked : seed158.1.1 = mark 78 := by decide +kernel
  have mask : ∀ i : Fin 158, i.val ≠ 80 → seed158.1.2.testBit (5*i.val) = true := by decide +kernel
  apply closed red (fun x hx => Nat.le_trans (bound x hx) (by decide)) nt (windowHits (by decide) meets)
  · rw [marked]; exact mark_good nt center (by decide)
  · intro x hx
    apply mask ⟨x, hx.1⟩
    intro e
    change x = 80 at e
    have h := hx.2
    rw [e, h80] at h
    cases h

end OMA.GreenShort


-- Step proof (proverF2r for @YevhenDiachenko0): a consequence of the copied lemmas.
theorem OMA.solution : OMA.R_Green14_W_3_13_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro c hf hhit _ _ h78 _ h80
  exact OMA.GreenShort.coloring_false OMA.GreenShort.b1.proof.closed c hf hhit h78 h80
