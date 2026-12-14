import OMAReductions.R_Green14_W_3_13_R1_H1_R2_H1_R1

/-!
# An isolated red site at 78 in the 158-site coloring

The arithmetic-progression masks and soundness lemmas come from @anmolspace's
PR #5642 and its merged three-red-site specialization, PR #9049. The original
formalization credits NickLeko, ZedingZhang, MrSeizy, Vincent T. Mossman and
PanPapag. Ahmed, Kullmann and Snevily established the numerical result.

Credit for this H4 specialization: @sprajs.
The certificate splits the upper search tree into independent subtrees. Each subtree
checks both colors for a candidate on a progression with the fewest available sites.
-/

namespace OMA.Green14Isolated78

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

private def geom (n k : Nat) : Nat := (2 ^ (n * k) - 1) / (2 ^ k - 1)

private def sumAux : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumAux n f + f n

private def bases : Array Nat :=
  #[geom 13 5, geom 13 10, geom 13 15, geom 13 20, geom 13 25, geom 13 30,
    geom 13 35, geom 13 40, geom 13 45, geom 13 50, geom 13 55, geom 13 60, geom 13 65]

private def pattern (i : Nat) : Nat :=
  let e := i % 161
  let d := i / 161 + 1
  if 12*d ≤ e ∧ e < 158 then
    bases[d-1]! <<< (5*(e-12*d))
  else bases[0]!

private def Hits (R : Nat → Prop) :=
  ∀ i, ∃ t, (pattern i).testBit (5*t) = true ∧ R t

private def pointIndex (x : Nat) : Nat :=
  ((0x1156a09b803924348319387e2b696379421c3a5e077d151743706602950003121b8793610f7f0e004f4c8916465a855c37882509300000471d2e0c41364896579a601f20002c1400775426184b53743c499435910522785b3b8b3e9f921e00006e7c0021506a824e76750a4401409e8c976284739d5155865f7b328d062f049c6c3300004d6429650b3d31716859523f58101a996d6b275d08907298230d1381288e6f2d8a7a8f2a454a0067 : Nat) >>> (8*((x ^^^ (x-1))%173))) % 256

private def slotIndex (x : Nat) : Nat :=
  ((0xd100000000000000027500030b0004620004454f800064600062b00063213045d11b05a0000000fe0001b100000031d2ff1943082522e40000000002eb3bf00039e1160000002ce0004ec17b59b4f50000004d116e16a00058c27d4d80d200000039d00030300082b0000000000000000000000001686e22730c000004e0780002d40000570000000000000330000000001c30000001a56ea00003a2541dc1ae3040000f800000018a0000000000001880004d624546000000019100000026500038f00016d05624400012200077e0000004e403600000026b1740003c30004cb00039200000002119600044100000039b00000000000000000000000037700082c01400000001000000000000000043200000012300000037e0000720000bc13500000078b00082a6e92430008290000003a31a931f0000005840006d100000000010600045802300000000000000000000000017f0000003120000001e230e00000042f00e10118f58800000011900042100077f0d50000001270002760000000003b500004800017a0000000000000000000000000000000b900000043731000000000000019d0000000fc0000423a83220000000003a400006907c01c00000018400014100004b1d100059000000000000000000007f0000fa00030c08200002705444b0be1aa00031c0000002640000bb00000004108100000062303064221c0004e56ce4ff6da0870000000004fb23300002e00032000000c22137c4ef0000eb0000003060000dd00000000013a63707403703d1d73140000004630005a710b0000005a200012b2354441150000004e30133a20000001830ba0ea4e20000006d400000005c4de0002fa0006240000001de00023d00000000038a0ce3800000003af00000000059500000011108500001a00041f00078900026944603100000059737113d58500000000023800016900045f0000004570d400000000003c00041e26c26d0002e70e80004f96430000000000002410000000001c10000006e36d50000da36d45112d43800000000000000017526e0000000000f400021d6340f200000027f6d206e0000001cf0002740000000000000006e831117900000000012a00000000006d0000006470006dc3ab2c62d85a400000024f3b10000f00c10000004dc00021f00000062d3b32240000003c42e81da00000009f0004e600000006143400000000000000000031800005d63159a04d0003c20006d050700058f6220000e900000000017862c6cf0003990000f600000064800024900017004f4df0911c54ce0000000000000000e400042a4cc0000000001cd57700050000027a0000000001070001c91040000000790000000d02fe00000000039a1340000003a70004fa5a60000000006336db0000000000007840006dd0002dc0000000002fb02500000000000019e0003871861b80003936440000000004651310887850001b42580004593ac0000002704282d50002c86e622c4f70000000f70350001a842e0000000000000123ae45e0000000006300900000242c700000063e0170006250002f000000000000000000000000000000000021600000000011c0006de00026017d0000002d900000000025b0580000000000000001a20fd00000000002000002200019c07e4fe1d605b0000000000001d90000005a500000021519b00000063f00000038d09716664900000000000019700000000000059e0004fc2dd63c0001b64540000000002280000000001df0180005a000000004300000000003912100024200000006831b00023400000000000024e0000001c80000000000000000001c70005050003a924a0d83797870004420006401bb0000000ff00000000077c0002d200025000002a63962800023e62600011f00000032300000012f4f407700000000000011843600002f0004e11100000000003b25060001333860340000000000000d70000001710000000000000000000003ba0000001b20002fc0000002f600000000000036f0c40002c00002f100000000000000005017209b00019339c1c238e00000000000032102623210a0000000000f13aa00039827900000000000000063b0000004e00002312cb13f0000000980000004c941a0000002cc2ed4e80001800c224b4f200000000038b0000005744260003a509200058000000000000016700000000031e00d0001400000003a10000000d90004db5991c40cf0006e52ef0000000001c60000000000000006e40000000c724730022200000039500006400000037a00000025d00038100000043f0001ac06a4cf0000000000000006d600058b00000019537d0000000000006d93134dd7882e600006c00000000000000000000007d0000001ba0003b900000000000058a0003094f019f09900010e44d0000000000ed0000001a60000000c800044809d01d00000041c00023b0000db00030a2ea00025300000000000000007b0002204433890001c00003b00002481032db00000000000022700002900036e0004f10000002e50ec38800013800005200000000000057a3750000000003010000004240000003bb3840000000004521981a057c45c0000001874ca43100000030f00064113900008403b0000002230000e300018500000000000000037812e00009a23057f0000001b941b22638300000062e1bc00018c1cb2550000000000000000000000e500000026243b0004390000002820000003070000000000000000003b40000530000001dd5960000002c50600000000001b362f25f00000000077b10f0001092ec0003940000000001374302250000006e043d1af00021739600000004500042b0001bd1d408c01500000044e0002f33c00de6452cd6e100000000f00010000000004030500000000000000000004c4cd2fd00022b00000000059f00011e0000000000002ee43e0000001020000000002c40000001120000651132c221a1d200000018d0e10700000000000000002e239f0000004e91b027c0001903c50000001260000f90860000000000e70000000000001cc0000000110004fd0000670001170000000000000c60005892e900057b22f28100000011d0000660002135910002f72565020000001762de0ee00000000013b4661812180003be0001db77d3768281e100001b00037b1140cd2370001ce00000000000000026f63d0002140000006381320c33970004da00000000000057900018b0006df0002c312522e0005780000000000000000000004c75920002cf07508924c00009500011a0002d300000000000042000000021b63600000000000000000058e0000001b71a700001f0000387864f30000002ca0000a000000000000000000026125e1d322a0e00005010000000000000000004550002f82e04ed03e00000004600058242200025130200016c00078a17e00000044a02d0000003700000002d74330f500000025708f17c1d81b50000000002f50004e700000000010d00000000038200000000000027b0c50000000940000000000c95034d359c31525900042c0ca78278000002b00000027218926a00000018e00004a08000000000045645000021e0000000000004f600000038c0005040000d600063a4250000000004472da0000e200005f0000002c10e60000cc12463522944900000000000045a0001be4d43b70000626290000000004d70320004400710000000fb0000000002f92680000f300009e1775760004643ad0001d559d31a0004350000004c800024600000000000045b57e0001082f20002e100000000000001e2df08e4d200000057508d31600012800023f3bc5930004610000001ad00000000030d0000002634ee00037f0000000000ef31716f5a800042701625a19a00000062738500027800059825c06b0001bf3740831ca00043c03f0000002801e000000000016b10c2710000000000002770000000002d00000003720594d00004d53910001050000000000000736d301941d0001290006214293a600042d00000000012000007600019213e0000000003b823a02800000043a00008b00006f00000000000058d0002d609344f0cb26700000000000008a0000005860000002e30001a40550000000000470000bd0005a123c13c24027e5a300000000078300000000000045324d2d10000000000003a00636d844c07a0510000000001360000000000003bd4d90002c95812f47810003b631932419900000026600000000000062a4eb0bf0001732835835870001d00000dc1825940d312c6e70003c10000000000000001a10960000000000000000000000001ab00009c00042300000000004400021900000023622d0000df02c00004905e00057d0003733902391a36d74ea000 : Nat) >>> (12*((x ^^^ (x-1))%2099))) % 4096

private def convolution : Nat :=
  sumAux 13 fun i => geom 13 (5*(i+1)) <<< (5*i*161)

private def slots : Nat :=
  sumAux 13 fun i => geom (161 - 12*(i+1)) 5 <<< (5*(i*161 + 12*(i+1)))

private def mask158 : Nat :=
  (sumAux 13 fun i => geom (158 - 12*(i+1)) 5 <<< (5*(i*161 + 12*(i+1)))) <<< 4

private def high : Nat := slots <<< 4
private def fieldMask : Nat := slots * 31
-- The fifth bit of each progression records whether it already meets red.
private def pointHits (p : Nat) : Nat := ((convolution <<< (5*p)) &&& slots) <<< 4

private def erase (a p : Nat) := a ^^^ (a &&& (1 <<< (5*p)))

private theorem erase_safe {R : Nat → Prop} {a p : Nat}
    (ha : ∀ x, R x → a.testBit (5*x) = true) (hp : ¬R p) :
    ∀ x, R x → (erase a p).testBit (5*x) = true := by
  intro t ht
  have hne : p ≠ t := fun he => hp (he ▸ ht)
  simp [erase, Nat.testBit_xor, ha t ht, Nat.shiftLeft_eq, show 5*p ≠ 5*t by omega]

private abbrev State := (Marks × Nat) × Nat
private def leftStep (s : State) (p : Nat) : State :=
  (addRed s.1.1 s.1.2 p, s.2 ||| pointHits p)
private def rightStep (s : State) (p : Nat) : State :=
  ((s.1.1, erase s.1.2 p), s.2)
private def Closed (s : State) := Bad Hits s.1

private def firstSlot (mask : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | fuel+1, tallies =>
    let hits := tallies &&& mask
    if hits != 0 then slotIndex hits else firstSlot mask fuel (tallies+slots)

private def selectSlot (s : State) : Nat :=
  let available := high - ((s.1.2 * convolution) &&& fieldMask)
  firstSlot (mask158 &&& (high - s.2)) 14 available

private def prefer (v m : Nat) : Nat :=
  let u := v &&& m
  if u = 0 then v else u

private def rule4 (v : Nat) := pointIndex (v &&& (v-1))

private def skipPoint (v : Nat) := let w := v &&& (v-1); if w = 0 then v else w

private def sk : Nat → Nat → Nat
  | 0, v => pointIndex v
  | n + 1, v => sk n (skipPoint v)

private def rng (a b : Nat) : Nat := geom (b - a + 1) 5 <<< (5 * a)

private def r1 (a b v : Nat) : Nat := pointIndex (prefer v (rng a b))

private def r2 (a b c v : Nat) : Nat := pointIndex (prefer (prefer v (rng a b)) (rng c 157))

private def nearMask (c b : Nat) : Nat :=
  sumAux 158 fun p =>
    let d := if p ≥ c then p - c else c - p
    if ((d / 6) &&& (1 <<< b)) = 0 then 1 <<< (5 * p) else 0

private def mkNear (c : Nat) : Nat → List Nat
  | 0 => []
  | b + 1 => nearMask c b :: mkNear c b

private def applyMs : List Nat → Nat → Nat
  | [], v => pointIndex v
  | m :: ms, v => applyMs ms (prefer v m)

private def m41 := mkNear 36 5
private def m59 := mkNear 54 5
private def m71 := mkNear 66 4
private def m83 := mkNear 78 4
private def m95 := mkNear 90 4
private def m107 := mkNear 102 5
private def m125 := mkNear 120 5
private def m143 := mkNear 138 5
private def m162 := mkNear 157 5

private def n41 := applyMs m41
private def n59 := applyMs m59
private def n71 := applyMs m71
private def n83 := applyMs m83
private def n95 := applyMs m95
private def n107 := applyMs m107
private def n125 := applyMs m125
private def n143 := applyMs m143
private def n162 := applyMs m162

private def check (choose : Nat → Nat) : Nat → State → Bool
  | 0, _ => false
  | fuel+1, s =>
    let rest := pattern (selectSlot s) &&& s.1.2
    if rest = 0 then true else
      let p := pointIndex rest
      if rest = 1 <<< (5*p) then check choose fuel (leftStep s p) else
        let q := choose rest
        check choose fuel (leftStep s q) && check choose fuel (rightStep s q)

private theorem b {s : State} (q : Nat) (hl : Closed (leftStep s q))
    (hr : Closed (rightStep s q)) : Closed s := by
  intro R bound hn hit hs ha
  by_cases h : R q
  · exact hl R bound hn hit (join_good hs (mark_good hn h (bound _ h))) (add_safe hs ha h)
  · exact hr R bound hn hit hs (erase_safe ha h)

private theorem sound (choose : Nat → Nat) (n : Nat) (s : State) (ok : check choose n s = true) : Closed s := by
  induction n generalizing s with
  | zero => simp [check] at ok
  | succ n ih =>
    simp only [check] at ok
    split at ok
    · rename_i hz
      intro R bound hn hit hs ha
      obtain ⟨t, hb, ht⟩ := hit (selectSlot s)
      have h : (pattern (selectSlot s) &&& s.1.2).testBit (5*t) = true := by simp [hb, ha t ht]
      simp [hz] at h
    · split at ok
      · rename_i he
        intro R bound hn hit hs ha
        obtain ⟨t, hb, ht⟩ := hit (selectSlot s)
        have h : (pattern (selectSlot s) &&& s.1.2).testBit (5*t) = true := by simp [hb,ha t ht]
        rw [he, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow] at h
        let p := pointIndex (pattern (selectSlot s) &&& s.1.2)
        have hp : R p := (show t = p by have := of_decide_eq_true h; dsimp [p]; omega) ▸ ht
        exact ih _ ok R bound hn hit (join_good hs (mark_good hn hp (bound _ hp))) (add_safe hs ha hp)
      · exact b _ (ih _ (Bool.and_eq_true_iff.mp ok).1) (ih _ (Bool.and_eq_true_iff.mp ok).2)

private theorem k (r : Nat → Nat) {s : State} (h : check r 60 s = true := by decide +kernel) : Closed s := sound r 60 s h
private theorem c1 (x y : Nat) {s : State} (h : check (r1 x y) 60 s = true := by decide +kernel) : Closed s := sound (r1 x y) 60 s h
private theorem c2 (x y z : Nat) {s : State} (h : check (r2 x y z) 60 s = true := by decide +kernel) : Closed s := sound (r2 x y z) 60 s h
private theorem k0 {s : State} (h : check n107 60 s = true := by decide +kernel) : Closed s := sound n107 60 s h
private theorem k1 {s : State} (h : check rule4 60 s = true := by decide +kernel) : Closed s := sound rule4 60 s h
private theorem k2 {s : State} (h : check n95 60 s = true := by decide +kernel) : Closed s := sound n95 60 s h
private theorem k3 {s : State} (h : check (sk 2) 60 s = true := by decide +kernel) : Closed s := sound (sk 2) 60 s h
private theorem k4 {s : State} (h : check n83 60 s = true := by decide +kernel) : Closed s := sound n83 60 s h
private theorem k5 {s : State} (h : check n162 60 s = true := by decide +kernel) : Closed s := sound n162 60 s h
private theorem k6 {s : State} (h : check (sk 3) 60 s = true := by decide +kernel) : Closed s := sound (sk 3) 60 s h
private theorem k7 {s : State} (h : check n125 60 s = true := by decide +kernel) : Closed s := sound n125 60 s h
private theorem k8 {s : State} (h : check n71 60 s = true := by decide +kernel) : Closed s := sound n71 60 s h
private theorem k9 {s : State} (h : check pointIndex 60 s = true := by decide +kernel) : Closed s := sound pointIndex 60 s h
private theorem ka {s : State} (h : check n59 60 s = true := by decide +kernel) : Closed s := sound n59 60 s h
private theorem kb {s : State} (h : check n143 60 s = true := by decide +kernel) : Closed s := sound n143 60 s h

private def seedMask : Nat := geom 158 5 - (geom 6 5 - 2 ^ 10) <<< 380
private def seed : State := ((mark 78, seedMask), pointHits 78)

set_option maxHeartbeats 0 in
private theorem t0 : Closed (leftStep seed 82) :=
  (b 83 (b 75 (b 64 (b 96 k4 k0) (b 56 k1 (b 60 (c2 52 124 89) (b 52 k8 k4)))) (b 67 (b 68 k0 (b 72 (b 71 k2 k6) (b 64 k4 (b 60 k2 (b 44 k0 k4))))) (b 68 (b 69 (b 89 k1 (b 90 k3 k0)) (b 71 k0 (b 61 (b 64 k6 (b 59 (c1 44 92) (b 49 k8 k4))) (b 63 k1 (b 65 (b 66 k1 (b 56 k0 ka)) (b 57 (b 64 k4 k1) (c2 36 60 49))))))) (b 69 (b 72 (b 63 k7 k1) (b 64 k1 (b 52 (b 92 k0 k2) k2))) (b 70 (b 71 k6 (b 61 (c2 36 60 49) (b 63 k8 (b 65 (b 72 k2 k6) k4)))) (b 71 (b 61 k4 (b 62 k1 (b 63 (c2 32 104 69) (b 65 (c2 52 124 89) k2)))) (b 72 (b 63 k2 (b 65 (b 64 k6 k3) k1)) (b 65 (b 64 (b 96 k1 (b 104 k1 k5)) (b 56 (b 92 k3 (b 60 k0 (b 96 k3 k4))) (b 60 k7 k0))) (b 66 (b 61 k1 (b 63 (c1 64 112) k5)) k9))))))))) (b 68 (b 67 (b 71 k0 (b 85 (b 95 k0 (b 98 (c2 32 104 69) k0)) (b 87 k3 (b 91 k6 k0)))) (b 69 (b 71 (b 89 k1 (c1 104 152)) (b 85 k3 (b 89 (b 63 k3 k6) (b 91 k6 k7)))) (b 71 (b 87 k0 (b 89 (b 61 k3 (b 57 k0 (b 49 k2 ka))) (b 91 k0 (b 95 k8 kb)))) (b 61 (b 85 (b 89 k0 (b 98 k7 k0)) (b 87 (b 89 k6 (b 98 k3 k5)) k1)) (b 63 (b 85 k0 (b 87 (c1 24 72) (b 89 (b 65 k7 (b 57 (c1 52 124) (b 49 k1 k5))) k9))) (b 65 (b 85 k8 (b 87 k1 (b 89 (b 55 (c2 36 60 49) (c2 84 132 109)) k9))) (b 59 (b 85 (b 66 (c2 4 52 29) (b 91 k3 k0)) k9) k9))))))) (b 71 (b 73 (b 87 (b 84 k5 (c2 44 92 69)) (b 89 (b 84 k5 k8) (b 95 (b 88 k3 (b 92 k6 k6)) (b 97 k6 k2)))) (b 75 (b 87 k2 (b 91 k4 (b 95 k0 (b 97 k0 k3)))) (b 87 (b 72 k8 (b 84 (b 70 k0 (b 62 k8 k6)) (b 88 k2 (b 56 k2 (c2 32 104 69))))) (b 89 (b 72 (b 69 k7 (b 61 (c2 32 104 69) ka)) (b 84 (b 70 k5 (b 62 k6 k3)) (b 88 (b 70 k6 (b 62 k0 k4)) (b 92 (b 56 (c2 24 72 49) ka) k7)))) (b 91 (b 92 (b 69 (c1 52 124) k5) (b 95 k7 (b 98 k2 k4))) (b 95 (b 65 (b 84 ka (b 94 (c2 96 120 109) (b 104 (c1 56 80) (c1 44 92)))) (b 57 (b 97 k8 k7) (b 49 k5 k2))) (b 97 (b 88 k7 (b 90 k2 (b 92 (b 53 k8 k2) k7))) k9))))))) (b 62 (b 73 (b 89 k2 (b 65 (c2 44 92 69) (b 92 (b 75 ka k6) (b 95 (b 88 k5 (c2 16 40 29)) k3)))) (b 75 (b 65 (b 87 k4 (b 93 k8 (b 95 k0 k7))) (b 92 (b 67 k1 k8) (b 95 k7 (b 98 (b 84 (c2 52 124 89) k5) (b 101 (b 84 (c1 96 120) (b 85 k3 k6)) k9))))) (b 67 (b 69 k0 (b 85 (b 65 k7 k3) (b 87 k3 k1))) (b 69 (b 85 k8 (b 89 (c2 44 92 69) k0)) (b 65 (b 85 k1 (b 87 k4 (c2 36 60 49))) (c2 76 100 89)))))) (b 65 (b 89 (b 87 (b 72 k0 (b 84 (c2 52 124 89) (b 64 k5 k3))) (b 63 (b 95 (c2 52 124 89) (b 103 k8 k0)) (b 95 (b 66 (c2 52 124 89) k0) (b 55 k4 (b 59 k0 k7))))) (b 92 (b 73 k2 (b 75 k0 (c1 36 60))) (b 95 (b 73 (b 72 k2 k0) (b 75 (b 64 k0 (b 66 k1 k0)) (b 67 k8 (b 85 (b 72 kb (b 84 k8 k5)) (b 87 (b 55 (c1 84 132) k0) k9))))) (b 98 (b 84 (b 64 k3 k6) (b 85 k3 (b 87 k1 k5))) (b 101 (b 73 k4 (b 75 (c2 52 124 89) (b 85 k0 (b 87 (b 88 k6 k5) k1)))) (b 104 (b 85 k6 k1) k9)))))) (b 56 (b 89 (b 73 (b 61 (c2 24 72 49) (b 63 (c2 32 104 69) k6)) (b 70 k0 k6)) (b 92 (b 73 k8 k8) (b 95 (b 73 (b 72 (c2 32 104 69) k0) k7) (c1 36 60)))) (b 59 (b 89 (b 73 k0 (b 69 k2 k8)) (b 92 (b 73 k1 k1) (b 95 (b 73 k2 (b 75 k4 (b 67 k0 k0))) (b 98 (b 50 k6 (b 44 k7 (b 38 k2 k2))) k9)))) (b 50 (b 89 (b 73 k6 k3) (c1 72 144)) (b 53 (b 89 (b 73 k8 k8) (b 92 (b 73 k1 (b 75 k1 ka)) k9)) k9)))))))))
private def rs1 : State := rightStep seed 82
set_option maxHeartbeats 0 in
private theorem t1 : Closed (leftStep rs1 83) :=
  (b 67 (b 70 (b 68 (c1 44 92) (b 72 k4 (b 84 (b 92 (c1 96 120) k0) (b 92 k1 k1)))) (b 85 (b 68 (b 86 k6 (b 90 k0 (b 94 k3 k2))) (b 72 (b 90 k5 (b 91 k6 k3)) (b 64 (b 96 k4 k0) (b 60 k0 (b 52 k4 (b 44 (c2 32 104 69) k2)))))) (b 91 (b 69 (b 90 kb (b 95 k7 (c1 44 92))) (b 61 k3 (b 57 (b 93 k0 k3) (b 49 (b 93 k1 k0) (b 53 k7 k0))))) (b 94 (b 93 (b 71 k3 (b 61 k7 k4)) (b 97 k1 (b 101 k8 (b 109 k1 k3)))) (b 97 (b 84 (b 86 k5 (b 61 k2 k2)) (b 86 (b 87 k6 (b 93 k7 (c1 44 92))) (b 87 k8 (b 92 k6 (b 93 (c1 64 112) (b 95 k5 (c2 56 80 69))))))) (b 100 (b 69 (b 86 k1 (b 90 k2 (b 92 (c1 36 60) k4))) (b 93 (b 71 (c2 64 112 89) (b 61 k4 k5)) (b 101 k2 (b 105 k0 k1)))) (b 103 (b 90 k6 (b 92 k8 (b 95 (c2 56 80 69) k2))) (b 106 (b 90 k0 (b 93 (b 65 k8 k2) (b 95 k3 kb))) k9)))))))) (b 70 (b 75 (b 85 k0 (b 94 k1 (b 97 k8 k4))) (b 69 (b 72 (b 63 k1 (b 64 k0 (b 65 k2 (b 56 (c1 24 72) k1)))) (b 92 (b 91 k8 (b 94 k3 k6)) (b 52 (c1 96 120) k0))) (b 71 (b 68 (c2 24 72 49) (b 61 k0 (b 63 k2 (b 65 k6 k2)))) (b 61 (b 47 (b 85 k4 (b 89 k4 ka)) (b 37 k1 (b 42 k0 (b 32 k5 k0)))) (b 63 (b 85 k5 (b 89 k2 (b 65 k3 (b 49 k4 k2)))) (b 65 (b 66 k1 (b 56 (b 106 k3 (b 111 k7 k2)) (b 51 k2 k1))) (b 59 (b 85 (c1 92 157) (b 89 (b 91 k0 (b 94 kb k6)) (b 93 (c2 56 80 69) (c1 44 92)))) k9))))))) (b 85 (b 74 (b 75 (b 68 (c1 52 124) k3) (b 69 (b 61 k6 k5) (b 61 (b 68 k3 (b 64 k1 (b 56 k3 k7))) (b 57 (b 68 (c1 52 124) k7) kb)))) (b 75 (b 68 (c2 36 60 49) (b 69 k6 (b 62 ka (b 63 k0 ka)))) (b 68 (b 69 (b 61 (c2 44 92 69) (b 64 k4 k5)) (b 61 k0 (b 63 (b 64 k2 k5) (b 65 (c2 52 124 89) (b 57 (b 64 k6 k3) k5))))) (b 69 (b 61 k6 (b 64 (b 62 k1 k1) (b 58 k4 (b 49 k2 (b 52 (b 72 (c2 36 60 49) (b 56 k3 k3)) k1))))) (b 72 (b 63 (b 86 k5 (b 90 k6 (b 96 (c2 24 72 49) k5))) (b 65 (c2 24 72 49) k2)) (b 65 (b 64 k1 (b 56 (b 60 (c1 32 104) (b 96 (c2 24 72 49) k6)) k0)) (b 66 (b 61 k1 (b 63 (k n41) k0)) k9))))))) (b 61 (b 64 (b 91 k0 (b 94 (b 74 k1 (c2 32 104 69)) (b 97 k4 (b 100 (c1 64 112) k6)))) (b 91 (b 74 k0 (b 68 k2 (b 69 k7 k2))) (b 94 (b 74 (b 68 ka k3) (b 68 (b 65 k2 k0) (b 69 k5 (b 71 (b 56 k8 (c2 32 104 69)) (b 63 (c2 36 60 49) (b 65 k4 k1)))))) (b 97 (b 74 (b 84 k2 (c2 64 112 89)) (b 75 k4 (b 68 k6 (b 71 k4 (b 65 k1 (c2 56 80 69)))))) (b 100 (b 69 (c2 96 120 109) (b 93 k2 (b 101 k0 (b 109 k1 k2)))) k9))))) (b 64 (b 91 (b 69 (b 40 ka k0) (b 63 k3 k0)) (b 94 (b 74 k5 (b 75 (b 68 k1 k5) (b 68 (c2 4 52 29) (b 69 k8 (b 65 k2 (c1 36 60)))))) (b 97 (b 75 (c2 52 124 89) (b 63 ka (b 65 k5 k4))) (b 100 (b 72 k0 (b 87 (c1 52 124) k3)) (b 103 (b 75 k3 (b 69 (c1 64 112) (b 65 k8 k0))) k9))))) (b 55 (b 91 (b 71 (c2 36 60 49) (b 63 k1 k4)) (b 94 (b 68 k8 (b 71 k1 (b 63 k4 ka))) kb)) (b 58 (b 91 (b 74 k5 (b 69 (b 72 k0 (b 84 k0 (c2 36 60 49))) k4)) (b 94 (b 69 k2 (b 71 k4 (b 63 k2 k5))) (b 97 (b 75 k6 (b 71 k2 (b 63 k5 (b 65 (b 43 k2 (b 39 k2 (c1 36 60))) k1)))) k9))) (b 52 (b 91 (b 69 (b 50 k3 (b 45 (c2 52 124 89) (b 40 (c1 24 72) k1))) (b 71 k1 k6)) k9) k9))))))))
private def rs2 : State := rightStep rs1 83
set_option maxHeartbeats 0 in
private theorem t2 : Closed (leftStep rs2 84) :=
  (b 73 (b 74 (b 85 k6 (b 87 (b 67 k6 (b 63 k4 (b 65 k8 k3))) (b 89 k0 (b 91 (b 60 k6 (b 50 k4 k0)) (b 93 (c2 56 80 69) (b 97 k7 k8)))))) (b 71 (b 87 (b 70 k6 (b 66 k1 (b 56 k2 (b 60 k0 k3)))) (b 89 k2 (b 91 (b 48 k2 ka) (b 93 (b 70 k6 (b 66 k3 (b 56 (c1 52 124) (b 60 k5 k8)))) k1)))) (b 86 (b 64 k0 (b 66 k2 (b 56 k1 (b 58 (b 67 k5 k3) (b 52 k1 k1))))) (b 89 (b 65 (b 85 k1 k5) (b 56 (b 69 k3 ka) (b 59 k0 (b 50 ka k5)))) (b 65 (b 92 (c1 96 120) (b 98 (c2 36 60 49) (b 101 k1 (c2 24 72 49)))) (b 92 (b 56 (c1 52 124) (b 59 ka k1)) k4)))))) (b 75 (b 85 (b 74 (c2 52 124 89) (b 68 k4 (b 89 (b 69 k1 ka) k0))) (b 87 (b 89 k3 (b 61 k0 (b 65 k0 (b 57 (b 97 k7 (b 101 (c2 56 80 69) (b 105 (b 54 k3 (c2 52 124 89)) (c1 104 152)))) k1)))) (b 89 (b 70 k0 (b 88 k1 (b 91 (b 64 k8 (b 55 k8 (b 58 (c2 52 124 89) k1))) k4))) (b 91 (b 74 k6 (b 71 k5 (b 86 k8 (b 92 k8 (b 95 k4 k8))))) (b 95 (b 67 k3 (b 70 k6 k4)) (b 97 (b 74 (b 67 ka ka) (b 68 k1 (b 62 k5 k0))) k1)))))) (b 67 (b 69 (b 85 (c2 36 60 49) (b 91 (b 74 ka k0) (b 93 k0 k6))) (b 71 (b 87 (b 61 k5 k0) (b 91 (b 61 ka (b 93 k7 k0)) (b 93 (b 61 k7 (b 65 k7 (b 57 k1 (b 53 ka (c2 104 152 129))))) k0))) (b 85 (b 74 (b 95 (c2 36 60 49) (b 98 k3 (b 104 k7 k3))) (b 68 k6 (b 62 k3 k6))) (b 87 (b 74 k3 (b 68 k1 (b 62 k1 (b 65 k0 k7)))) (b 91 (b 74 k0 (b 68 k0 (b 86 k0 k6))) (b 93 (b 61 k7 (b 65 (b 86 k5 (c2 52 124 89)) (b 57 k4 (b 49 k8 (b 53 k2 k2))))) k9)))))) (b 69 (b 71 (b 89 k7 (b 91 (b 61 (c1 72 144) (b 55 ka k6)) k7)) (b 85 (b 74 k6 (b 68 k3 (b 89 (b 62 k5 (b 65 k8 (c2 52 124 89))) (b 65 (c2 36 60 49) (b 95 k5 (c2 52 124 89)))))) (b 89 (b 70 ka (b 88 ka (b 64 k2 (b 91 (b 61 (c2 24 72 49) (b 55 k2 k0)) k1)))) (b 91 (b 74 k0 (b 68 k1 (b 86 k4 (b 62 k0 (b 92 (b 56 k4 ka) k1))))) (b 93 k3 (b 95 (b 70 ka (b 88 (c2 24 72 49) (b 64 k1 kb))) k9)))))) (b 71 (b 87 (b 70 k4 (b 61 (b 88 (c1 44 92) k5) kb)) (b 89 (b 70 k7 (b 88 k3 k3)) (b 91 (b 70 k5 (b 61 (b 74 k5 k2) (b 55 k7 k1))) (b 93 (b 70 k8 k0) k7)))) (b 61 (b 85 (b 74 k1 (b 68 k0 k8)) (b 87 (b 68 k0 (b 70 (c2 84 132 109) (b 65 (b 88 (c1 52 124) (b 94 k0 (b 97 (c2 24 72 49) (c2 96 120 109)))) k6))) k7)) (b 63 (b 85 (b 68 ka (b 70 k7 k5)) (b 87 k6 (b 89 (b 74 k5 (b 68 k0 (b 70 k0 (c1 56 80)))) k9))) (b 65 (b 85 (b 70 k3 (b 64 k1 (b 55 k1 (b 58 k5 ka)))) (b 87 (b 55 (c2 76 100 89) (b 97 (b 70 (c1 96 120) (b 64 k4 k0)) k2)) k7)) (b 59 (b 85 (b 74 k1 k6) k9) k9)))))))))
private def rs3 : State := rightStep rs2 84
set_option maxHeartbeats 0 in
private theorem t3 : Closed (leftStep rs3 85) :=
  (b 73 (b 74 (b 88 k7 (b 64 (b 100 (c2 44 92 69) k4) (b 56 k1 (b 60 k6 ka)))) (b 86 (b 62 (b 72 (c2 52 124 89) k4) (b 65 k1 (b 56 k2 (b 59 (c2 44 92 69) (b 50 k5 (b 53 (c2 64 112 89) (b 47 (b 67 k8 k1) k9))))))) (b 89 (b 62 k8 (b 65 (c2 44 92 69) (b 56 k4 (b 59 k2 k7)))) (b 62 (b 65 k2 (b 95 (b 88 k7 (b 96 k4 k6)) (b 98 k6 (c1 92 157)))) (b 65 (b 95 ka (b 98 k2 (b 101 (c1 96 120) kb))) (b 56 (b 95 k8 k0) k8)))))) (b 75 (b 74 (b 67 (b 68 (c2 32 104 69) (c1 64 112)) (b 68 k5 (b 69 k6 (b 61 (b 88 k0 (b 64 (c2 24 72 49) k1)) (b 62 (c1 64 112) (b 64 (b 55 (c1 36 60) k4) k7)))))) (b 68 (b 86 k6 (b 89 k3 (b 98 k0 (b 101 (c2 36 60 49) k2)))) (b 86 (b 67 k6 (b 69 (c1 52 124) (b 62 ka (c2 52 124 89)))) (b 89 (b 62 (c2 56 80 69) (b 56 (b 69 k0 k0) k1)) (b 62 (b 98 k1 kb) k8))))) (b 67 (b 74 (b 68 (b 86 k0 (b 90 k6 (b 94 (c2 52 124 89) k8))) (b 72 (b 91 k3 (b 42 (c1 24 72) (b 35 k1 k3))) (b 88 (b 42 k1 (b 35 k0 k4)) (b 64 (b 100 k0 k2) (b 52 (b 100 (b 61 k3 (c2 44 92 69)) k9) k9))))) (b 68 (b 86 (b 64 k1 (b 59 k8 k3)) (b 95 (b 46 k1 k1) (b 98 (b 61 k4 (b 46 k2 k0)) (b 101 (b 90 ka (b 94 kb k2)) (b 104 (b 61 k7 k5) k0))))) (b 86 (b 62 k1 (b 65 k8 (b 59 k0 (b 50 k1 (b 53 ka (b 47 (b 69 (c1 52 124) (b 64 (c2 44 92 69) k6)) k9)))))) (b 62 (b 65 k0 (b 95 (b 88 k0 k2) (b 98 k2 k3))) (b 65 (b 95 k3 (b 98 k1 (b 101 k8 (b 104 (b 50 k2 k1) k9)))) (b 59 (b 95 k1 k0) k9)))))) (b 69 (b 74 (b 61 k8 (b 55 (b 68 (c1 64 112) k4) (b 58 k4 k6))) (b 68 (b 61 (b 46 k6 (c2 36 60 49)) (b 64 k2 (b 55 (b 95 k0 k0) (b 49 (c2 52 124 89) (b 52 k3 k2))))) (b 86 (b 61 k2 (b 64 k1 (b 55 k1 (b 58 k3 (c1 32 104))))) (b 89 (b 62 k1 (b 65 (c2 24 72 49) (b 56 (b 63 k2 (b 55 k0 (b 59 (c1 92 157) ka))) k4))) (b 65 (b 95 (b 63 k1 k4) k5) (b 95 (b 62 k3 (b 56 (b 88 (c2 56 80 69) (b 94 k7 (b 96 (c1 72 144) k7))) k4)) (c2 52 124 89))))))) (b 61 (b 74 (b 91 (b 68 ka (b 72 k3 (b 64 (c2 32 104 69) (c2 32 104 69)))) (b 55 (b 59 ka (b 99 (c2 52 124 89) (b 103 k0 k1))) (b 59 k2 (b 51 k1 k4)))) (b 68 (b 86 (b 63 k0 (c2 96 120 109)) (b 89 k7 (b 98 (b 87 (b 64 (c2 4 52 29) k3) k0) (b 101 k1 (b 104 (b 60 (c2 32 104 69) (b 53 k2 k6)) (b 107 (b 90 (c1 36 60) k8) k9)))))) (b 70 (c2 32 104 69) (b 72 (b 86 k0 (b 89 k0 k7)) (b 65 (b 86 k5 (b 89 k1 (b 98 k2 (b 101 k1 k8)))) k8))))) (b 63 (b 68 (b 70 k6 (b 64 k2 (b 55 k2 (b 49 (b 62 (c1 24 72) (b 90 ka k2)) (b 52 k2 k5))))) (b 70 (b 89 k7 k5) (b 72 (b 86 (b 64 k6 (b 55 k5 (b 49 k2 k0))) (b 89 (b 64 k7 (b 58 k4 (b 49 (c2 44 92 69) k3))) k5)) (b 65 (b 55 k5 (b 58 k8 (b 49 (c2 24 72 49) k7))) (b 66 (b 62 (c2 32 104 69) k3) k9))))) (b 65 (b 70 (b 87 k6 (b 59 (c1 44 92) k2)) (b 64 (b 87 (b 56 k2 (b 51 k0 k5)) (b 55 k1 (b 59 k2 (b 51 k2 k0)))) (b 55 (b 68 k0 (b 72 k7 (b 88 k2 k2))) (b 58 (b 87 k5 k0) (b 49 (b 87 (b 74 k7 (b 95 k8 k3)) (b 59 k9 k4)) (b 46 (b 87 (b 59 k4 k1) (b 59 k0 k0)) k9)))))) (b 59 (b 74 (b 68 ka (b 62 (c2 64 112 89) (b 64 k4 k8))) (b 68 (b 70 k5 (b 64 k1 (b 55 k8 (b 49 ka (b 52 (b 57 k1 (c1 76 100)) k2))))) (b 70 (b 89 k7 (b 95 k2 k5)) (b 66 (b 64 k1 k1) k9)))) k9))))))))
private def rs4 : State := rightStep rs3 85
set_option maxHeartbeats 0 in
private theorem t4 : Closed (leftStep rs4 86) :=
  (b 73 (b 75 (b 62 k6 (b 66 k2 (b 56 k6 (c1 52 124)))) (b 87 (b 72 (b 67 k3 k3) (b 64 (b 100 (b 62 (c1 36 60) k1) (b 104 k6 k0)) (b 92 k7 k3))) (b 89 (b 72 k5 (b 88 k7 k0)) (b 91 (b 72 k3 (b 88 (b 50 k0 k4) (b 64 (b 100 ka k0) (b 92 k8 k0)))) (b 93 (b 88 kb (b 97 k5 (b 103 (b 72 k3 k3) (b 106 k2 k5)))) (b 95 (b 88 (b 96 k0 (b 105 k1 k1)) (b 97 kb (b 100 k2 (b 103 k0 (b 106 k5 k0))))) (b 97 (b 67 (b 90 k7 (b 96 k2 k1)) (b 71 k3 (b 63 k8 k1))) k9))))))) (b 67 (b 75 (b 88 k3 (b 91 k6 (b 100 k0 k3))) (b 69 (b 91 k1 (b 93 k0 (b 95 (b 88 k6 k5) k9))) (b 71 (b 87 k1 (b 91 k2 (b 93 k6 k8))) (b 87 (b 91 k0 (b 97 (b 68 k0 (b 72 k0 ka)) (b 100 k7 (b 103 k0 (c1 64 112))))) (b 91 (b 61 k0 (b 93 (c1 52 124) (b 57 k2 (b 97 (b 49 k0 (c2 44 92 69)) (c2 52 124 89))))) (b 93 (b 88 (b 49 k2 k1) (b 97 k7 (b 103 (b 49 k0 (c2 52 124 89)) k5))) k9)))))) (b 88 (b 75 (b 89 (b 55 (c2 52 124 89) (c2 52 124 89)) (b 91 k2 (b 93 (c2 36 60 49) k4))) (b 69 (b 71 k4 (b 89 k0 (b 91 k3 (b 93 k3 (c2 32 104 69))))) (b 71 (b 89 (b 61 k1 k1) (b 91 k5 (b 93 k4 k0))) (b 63 (c1 104 152) (c2 24 72 49))))) (b 61 (b 64 (b 69 k1 (b 87 (b 68 k0 k5) k5)) (b 91 (b 75 k2 (b 69 (c2 32 104 69) (b 71 (b 68 k1 k0) k6))) (b 97 (b 69 ka (b 71 (b 87 k2 (b 52 k0 k2)) k5)) (b 100 (b 75 (c1 52 124) k0) k9)))) (b 64 (b 69 k0 (b 63 k1 (b 65 (b 87 (b 97 (b 55 k1 k0) k0) k3) k9))) (b 91 (b 55 (b 75 k3 (b 69 k3 k4)) (b 58 k1 (b 52 (b 75 k1 k3) k9))) (b 58 (b 97 (b 69 k4 (b 71 k5 k1)) k9) k9)))))))
private def rs5 : State := rightStep rs4 86
set_option maxHeartbeats 0 in
private theorem t5 : Closed (leftStep rs5 87) :=
  (b 73 (b 74 (b 88 (b 67 k0 (c1 44 92)) (b 64 k0 (b 92 k5 (b 56 k4 k0)))) (b 71 (b 88 (b 92 k3 k0) (b 92 (b 91 (c1 52 124) (b 94 ka k2)) (b 56 k5 (b 60 (b 100 k0 (b 104 k5 k1)) k1)))) (b 62 (b 89 k5 (b 65 k0 (b 92 k4 k1))) (b 65 (b 89 (b 94 (c1 32 104) (b 97 k5 k1)) (b 92 (b 94 k6 k8) (b 95 k3 (b 98 (b 72 k4 k3) (b 104 (b 61 ka (b 66 k0 k2)) k9))))) (b 56 (b 89 (b 92 (c1 52 124) (b 94 k1 (c2 32 104 69))) (b 92 k5 (c1 32 104))) (b 50 k1 k1)))))) (b 75 (b 88 (b 74 k1 (b 71 k8 (b 65 k1 k2))) (b 90 (b 68 k4 k0) (b 92 (b 91 (c1 104 152) (b 94 k1 ka)) (b 94 (b 89 k1 (b 95 k5 k8)) (b 98 (b 67 k8 (b 70 k3 (b 61 (c2 64 112 89) k8))) (b 100 (b 68 k8 (b 71 k2 k7)) (b 102 k7 k7))))))) (b 67 (b 74 (b 88 (b 65 (c2 24 72 49) (c1 52 124)) (b 91 k6 (b 94 k4 (b 97 k6 k0)))) (b 68 (b 70 (c1 44 92) (b 91 k6 (b 94 k0 (b 97 k5 k2)))) (b 71 (b 92 k3 (b 95 k2 (b 98 ka (b 101 (b 61 k4 k0) (b 104 (b 72 (c1 52 124) k2) kb))))) (b 62 (b 65 k0 (b 92 k1 (b 95 (c2 56 80 69) (b 98 k8 (b 101 (b 88 (c1 36 60) k0) k9))))) (b 65 (b 92 k1 (b 95 k3 (b 98 (b 72 k0 k0) (b 101 (b 88 k3 k7) k4)))) (b 59 (b 92 k8 (c1 52 124)) k1)))))) (b 71 (b 70 (b 68 k6 (b 88 k7 (b 92 k7 k0))) (b 61 (b 88 kb (b 91 k8 (b 94 (b 89 kb k3) (b 97 k8 (b 100 (b 65 k0 (b 93 ka k0)) k9))))) (b 58 (b 88 k7 (b 91 k5 (b 94 k1 (b 97 (b 90 (c2 72 144 109) (b 100 k3 kb)) k9)))) (b 49 k5 k1)))) (b 61 (b 68 (b 70 (b 89 k3 k0) (b 64 (b 91 k5 (b 94 k0 (b 97 k1 (c1 32 104)))) (b 91 (c1 84 132) (b 94 (b 89 k2 (b 92 k4 (b 98 k0 k0))) (b 97 (c1 112 157) k6))))) (b 70 (b 65 k0 k5) (b 72 (b 62 (b 88 k0 k6) (b 65 (b 88 (c1 96 120) (b 64 (c1 24 72) (c1 104 152))) k2)) (b 65 (b 88 (b 92 k5 (b 101 k0 k1)) (b 64 (b 94 k0 (b 97 k3 k5)) (b 94 (b 89 (c1 24 72) (c2 36 60 49)) (b 97 (c2 24 72 49) (c2 56 80 69))))) k4)))) (b 63 (b 74 (b 64 k6 (b 55 (c2 52 124 89) k3)) (b 68 k1 (b 70 k0 (b 72 (b 30 k3 (b 21 k1 k6)) k0)))) (b 65 (b 70 (b 55 k8 (b 97 k2 (b 49 k8 k2))) (b 64 (b 56 (b 88 k0 k2) (b 51 (b 101 (c2 32 104 69) (b 106 k7 (b 111 k7 (c2 32 104 69)))) (b 46 (b 101 k5 kb) (c1 44 92)))) (b 55 (b 88 k2 (b 94 (b 68 (c2 64 112 89) (b 72 (c2 52 124 89) (c1 52 124))) (c1 56 80))) (b 58 (b 88 (c2 52 124 89) k7) k5)))) k9)))))))
private def rs6 : State := rightStep rs5 87
set_option maxHeartbeats 0 in
private theorem t6 : Closed (leftStep rs6 88) :=
  (b 73 (b 75 (b 89 (b 65 k4 k0) (b 65 (c1 44 92) k2)) (b 89 (b 71 (b 62 k2 k0) (b 63 (b 91 k3 k2) (b 91 k5 (b 95 k2 k0)))) (b 91 (b 74 (b 92 k7 (b 95 k3 (b 101 k0 k1))) (b 71 k3 (b 62 k2 k0))) (b 93 (b 74 k6 (b 71 k5 (b 62 k3 k6))) (b 95 (b 96 k6 (b 54 k8 (b 47 k7 (b 110 k7 k1)))) (b 97 (b 74 k7 k0) (b 99 (b 74 k4 (b 71 k0 k6)) k9))))))) (b 75 (b 89 (b 70 ka (b 64 (c1 92 157) (b 55 (b 69 (c2 52 124 89) (b 71 k4 (c2 36 60 49))) (b 58 (b 69 ka ka) (b 49 k8 (c2 32 104 69)))))) (b 91 (b 74 (b 92 (c2 52 124 89) k0) (b 71 k5 (c1 64 112))) (b 93 (b 74 k4 (b 71 k6 k1)) (b 95 (b 69 (c1 52 124) (b 65 (c2 52 124 89) (b 57 kb k1))) (b 97 (b 74 (b 92 (c1 52 124) (b 104 (c2 44 92 69) (b 107 ka k1))) (b 71 (b 92 ka k6) k1)) (b 99 (b 74 kb k3) k9)))))) (b 67 (b 69 (b 91 (b 74 k0 k1) (b 93 k8 (b 95 (b 74 k2 k3) k9))) (b 71 (b 91 k0 (b 93 k4 (b 95 k8 k4))) (b 91 (b 74 (b 61 k1 k2) k0) (b 93 (b 74 (b 49 k0 (c2 44 92 69)) (b 62 (c1 56 80) (b 65 k3 k2))) k9)))) (b 69 (b 71 (b 89 k4 (b 91 (b 92 k4 (b 95 k1 k1)) (b 93 ka (b 95 (b 55 k6 (b 58 k5 k1)) (b 97 (b 65 k5 (b 90 k5 (c2 56 80 69))) k9))))) (b 89 (b 70 k1 (b 61 ka (b 64 k6 (b 55 k1 k2)))) (b 91 (b 74 (b 92 k7 k5) (b 62 (b 92 k6 k4) (b 92 (b 56 (c1 72 144) (k n41)) k0))) (b 93 k2 (b 95 (b 63 k8 (b 55 k1 (b 59 (c2 32 104 69) (b 51 (b 70 (c1 32 104) (b 64 ka (b 58 k0 (k n41)))) (c2 56 80 69))))) k9))))) (b 71 (b 89 (b 70 (b 92 k6 ka) (b 61 k4 (b 55 (b 62 k4 k0) (b 58 (b 65 k1 k4) (b 49 k4 kb))))) (b 91 (b 61 k7 (b 93 kb kb)) (b 93 (b 70 k5 (b 61 k3 (b 55 ka k1))) (b 95 (b 65 k3 (b 57 k7 k4)) (b 97 (b 61 (c2 32 104 69) (b 65 (b 70 k4 k8) (b 57 kb (b 49 k8 k1)))) k9))))) (b 63 (b 89 (b 74 (b 61 (c1 92 157) ka) (b 70 k0 (b 72 ka k4))) k9) (b 65 (b 89 (b 95 (c2 44 92 69) (b 99 k4 k0)) k9) k9)))))))
private def rs7 : State := rightStep rs6 88
set_option maxHeartbeats 0 in
private theorem t7 : Closed (leftStep rs7 89) :=
  (b 73 (b 90 (b 94 (c2 32 104 69) (b 97 k1 (b 103 k8 (b 106 k4 (b 109 (c1 64 112) k3))))) (b 92 (b 91 (b 75 k1 k5) (b 94 k1 (b 97 k4 (b 103 (b 93 k3 k7) (b 109 k5 k3))))) (b 94 (b 72 k7 (b 64 (c2 36 60 49) k4)) (b 96 (b 91 k4 (b 97 (c2 44 92 69) (b 106 (b 64 (c2 64 112 89) ka) (b 109 k7 (c2 44 92 69))))) (b 98 (b 72 k4 (b 64 k1 (b 56 k7 k7))) (b 102 (b 72 (c2 24 72 49) (b 64 k4 (b 56 k7 ka))) (b 104 (b 72 (c1 56 80) ka) k9))))))) (b 75 (b 70 (b 91 k3 (b 94 k6 (b 97 k6 k0))) (b 91 (b 64 (b 94 (c2 16 40 29) k1) (b 55 (b 92 k0 k8) (b 58 k2 (b 52 (b 92 k7 k1) k9)))) (b 94 (b 64 (b 74 k1 k7) k2) (b 97 (b 64 (b 90 k1 k1) k0) k9)))) (b 69 (b 70 (b 65 ka (b 56 (b 55 k1 k2) (b 59 (c2 76 100 89) k8))) (b 64 (b 91 k7 (b 94 k8 k3)) (b 91 (b 61 (b 55 ka kb) (b 55 (b 68 k3 (b 92 k6 k4)) (b 58 (b 92 (k n41) k1) (b 52 (b 50 k0 k2) k9)))) (b 94 (b 61 k2 (b 55 (b 68 k5 (b 56 k6 k4)) k0)) (b 97 (b 61 k0 k1) k9))))) (b 71 (b 70 (b 68 k8 (b 92 (b 91 (c2 36 60 49) (b 94 k7 (b 97 k7 k3))) (b 60 k0 k2))) (b 91 (b 61 k3 (b 55 (c1 36 60) (b 58 k1 k2))) (b 94 (b 61 (b 103 (c2 32 104 69) k7) (b 55 k1 k4)) (b 97 (b 61 k0 k0) k9)))) (b 63 (b 70 (b 68 ka (b 65 k0 (b 59 k4 (b 50 (c2 44 92 69) k2)))) (b 64 (b 74 k2 k0) (b 91 (b 74 (c1 52 124) (b 68 k5 ka)) (b 94 (b 61 (c2 64 112 89) k1) k5)))) (b 65 (b 70 (b 55 k0 (b 59 (b 94 ka k1) k7)) (b 64 (b 94 k0 (b 97 k0 k7)) (b 94 (b 61 k8 k2) k0))) k9))))))
private def rs8 : State := rightStep rs7 89
set_option maxHeartbeats 0 in
private theorem t8 : Closed (leftStep rs8 90) :=
  (b 73 (b 75 k7 (b 91 (b 74 k6 (b 71 k3 (b 62 (c2 52 124 89) k6))) (b 93 (b 74 k1 (b 71 k6 k5)) (b 95 (b 94 k7 (b 97 k4 (b 103 k1 (b 106 (c2 32 104 69) k2)))) (b 97 k6 (b 99 (b 67 k4 (b 72 k0 (b 62 k2 k8))) k9)))))) (b 75 (b 91 (b 74 k3 (b 68 (c1 56 80) k1)) (b 93 k7 (b 95 (b 67 k3 k0) (b 97 (b 74 k1 k4) (b 99 k3 (b 101 (b 67 (c2 12 84 49) k7) k9)))))) (b 67 (b 69 k7 (b 71 (b 91 k5 (b 93 k4 (b 95 k1 k2))) (b 91 (b 74 k0 (b 68 k3 k3)) (b 93 (b 61 (b 99 (c2 52 124 89) (c1 56 80)) (b 51 k2 k3)) k9)))) (b 69 (b 71 (b 61 k8 k6) (b 91 (b 74 ka (b 68 (b 61 k3 (b 64 k1 (c1 52 124))) (b 62 k7 k5))) (b 93 k6 (b 95 (b 70 k1 k4) k9)))) (b 71 (b 91 (b 70 k3 (c1 56 80)) (b 93 k6 (b 95 k0 (b 97 (b 70 k2 k4) k9)))) k9)))))
private def rs9 : State := rightStep rs8 90
set_option maxHeartbeats 0 in
private theorem t9 : Closed (leftStep rs9 91) :=
  (b 73 (b 92 (b 74 (b 60 k5 (b 52 (c2 36 60 49) k3)) (b 71 k3 (b 62 (b 69 k2 k1) (b 56 k4 (b 59 k1 k6))))) (b 94 k0 (b 96 (b 74 k4 (c2 32 104 69)) (b 98 (b 74 (c2 52 124 89) (b 71 k3 (b 62 k2 (b 56 kb ka)))) (b 100 (b 74 (b 64 (c1 44 92) (b 60 k8 (c2 36 60 49))) (b 71 k7 (b 62 (b 95 (c1 124 157) (c2 72 144 109)) k5))) k2))))) (b 75 (b 92 (b 67 (b 74 (c1 52 124) (c2 44 92 69)) (b 70 (c2 32 104 69) (b 61 k4 (b 55 (c1 52 124) (b 52 (b 69 (c2 36 60 49) k4) k9))))) (b 94 k0 (b 96 k6 (b 98 (b 67 k2 (b 70 k8 (b 61 (c2 36 60 49) k8))) (b 100 (b 74 (b 95 k3 (b 101 (c1 116 140) (c1 112 157))) (b 68 k7 k1)) k4))))) (b 67 (b 92 (b 74 (b 95 k4 (b 55 (c2 64 112 89) (c2 32 104 69))) (b 68 k7 (b 71 k7 (b 62 (b 60 ka (b 52 (c2 32 104 69) (c2 56 80 69))) (b 59 k1 (b 53 (b 52 k3 (c1 52 124)) k9)))))) (b 94 (b 74 k1 (b 68 k0 k0)) (b 96 (b 74 k1 (b 68 (c1 56 80) (b 71 k2 kb))) (b 98 (b 74 (c2 52 124 89) (b 68 (c1 84 132) (b 71 (c2 56 80 69) (b 62 (c1 64 112) k1)))) (b 100 (b 74 (b 68 k6 (b 72 k1 (b 64 k5 (c1 52 124)))) (b 68 k0 (b 71 (c2 52 124 89) k1))) k4))))) (b 69 (b 92 (b 70 (b 56 k4 k1) (b 61 (b 55 ka k1) (b 55 (b 97 (c1 36 60) (b 105 k8 (b 109 k0 k1))) (b 58 (b 95 (b 97 (c2 104 152 129) k7) (b 100 (c1 36 60) (c1 44 92))) (b 52 (b 50 (c2 36 60 49) (b 45 k0 (c2 32 104 69))) k9))))) (b 94 (b 95 kb (b 98 k2 (b 101 (c1 104 152) k1))) (b 96 (b 95 (b 105 k5 (b 109 (c2 96 120 109) (c2 56 80 69))) (b 98 k2 (b 107 (b 74 k5 (c2 44 92 69)) ka))) (b 98 (b 70 k3 (b 61 k4 (b 64 k4 (b 55 (b 68 (c2 56 80 69) k8) k2)))) (b 100 (b 95 (b 97 (c2 44 92 69) k7) (b 101 (c1 52 124) (b 107 (c2 44 92 69) (c1 32 104)))) (b 102 (b 95 k5 k1) k9)))))) (b 71 (b 70 (b 61 (c1 32 104) k0) (b 61 (b 92 (b 97 k2 k3) (b 94 k5 (b 96 k4 (b 98 (c2 52 124 89) (b 100 kb k0))))) (b 55 (b 93 k4 (c1 104 152)) (b 58 (b 57 k2 k0) (b 52 (b 57 k4 (b 49 k7 ka)) k9))))) k9)))))

private theorem solved : Closed seed :=
  b 82 t0 (b 83 t1 (b 84 t2 (b 85 t3 (b 86 t4 (b 87 t5 (b 88 t6 (b 89 t7 (b 90 t8 (b 91 t9 k9)))))))))

private def LineMeets (n : Nat) (S : Nat → Prop) : Prop :=
  ∀ a d, 0 < d → a + 12*d < n → ∃ t ≤ 12, S (a+t*d)

private theorem base_bit : ∀ d : Fin 14, 0 < d.val → ∀ t : Fin 13,
    bases[d.val-1]!.testBit (5*(t.val*d.val)) = true := by decide +kernel

private theorem lineBit {d : Nat} (hd : 0 < d) (hd' : d ≤ 13) {t : Nat} (ht : t ≤ 12) (a : Nat) :
    (bases[d-1]! <<< (5*a)).testBit (5*(a+t*d)) = true := by
  simpa [Nat.testBit_shiftLeft, Nat.mul_add, Nat.le_add_right] using
    base_bit ⟨d,by omega⟩ hd ⟨t,by omega⟩

private theorem hits_of {S : Nat → Prop} (hm : LineMeets 158 S) : Hits S := by
  intro i
  let d := i/161+1
  let e := i%161
  by_cases h : 12*d ≤ e ∧ e < 158
  · have hd : 0 < d := by dsimp [d]; omega
    have hd' : d ≤ 13 := by omega
    obtain ⟨t, ht, hr⟩ := hm (e-12*d) d hd (by omega)
    refine ⟨_, ?_, hr⟩
    simpa only [pattern, show 12*(i/161+1) ≤ i%161 ∧ i%161 < 158 from h, true_and, if_true] using lineBit hd hd' ht (e-12*d)
  · obtain ⟨t,ht,hr⟩ := hm 0 1 (by decide) (by decide)
    refine ⟨_, ?_, hr⟩
    simpa [pattern, show ¬(12*(i/161+1) ≤ i%161 ∧ i%161 < 158) from h] using lineBit (d:=1) (by decide) (by decide) ht 0

private theorem closeWindow (S : Nat → Prop) (bound157 : ∀ x, S x → x ≤ 157)
    (hn : NoTriple S) (hm : LineMeets 158 S)
    (h78 : S 78) (h79 : ¬S 79) (h80 : ¬S 80) (h77 : ¬S 77) (h81 : ¬S 81) (h76 : ¬S 76) : False := by
  have bound (x : Nat) (hx : S x) : x ≤ 160 := by have := bound157 x hx; omega
  have good := mark_good (R := S) hn h78 (by decide)
  have allowed : ∀ i : Fin 158, i.val ≠ 79 → i.val ≠ 80 → i.val ≠ 77 → i.val ≠ 81 → i.val ≠ 76 →
      seedMask.testBit (5*i.val) = true := by decide +kernel
  have start (x : Nat) (hx : S x) : seedMask.testBit (5*x) = true := by
    apply allowed ⟨x,by have := bound157 x hx; omega⟩
    · exact fun h => h79 (h ▸ hx)
    · exact fun h => h80 (h ▸ hx)
    · exact fun h => h77 (h ▸ hx)
    · exact fun h => h81 (h ▸ hx)
    · exact fun h => h76 (h ▸ hx)
  exact solved S bound hn (hits_of hm) good start

end OMA.Green14Isolated78

open OMA.Green14Isolated78 in
theorem OMA.solution : OMA.R_Green14_W_3_13_R1_H1_R2_H1_R1.H4 := closeWindow
