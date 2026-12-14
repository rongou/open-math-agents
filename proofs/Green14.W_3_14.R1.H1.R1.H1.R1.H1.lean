import OMAReductions.R_Green14_W_3_14_R1_H1_R1_H1_R1

/-!
# Adjacent red sites at 91 and 92

This certificate uses the symmetric window of positions zero through 183.
The arithmetic-progression masks and red-site geometry adapt @anmolspace's
PR #5642 and PR #9049. The reflection argument adapts @nijv's PR #8792.
The original formalization credits NickLeko, ZedingZhang, MrSeizy,
Vincent T. Mossman and PanPapag. The numerical result is due to Ahmed,
Kullmann and Snevily. The adjacent-window proof is by @sprajs.
-/
namespace OMA.AdjacentWindow

private def Goal (N : Nat) (c : Nat → Bool) : Prop :=
  ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 13)*d < N ∧
    ∀ t : Fin 14, t.val ≤ (if b then 2 else 13) → c (a+t.val*d) = b

private lemma goal_reflect {N : Nat} {c : Nat → Bool}
    (h : Goal N (fun x => c (N - 1 - x))) : Goal N c := by
  obtain ⟨b, a, d, hd, hb, hm⟩ := h
  let L : Nat := if b then 2 else 13
  change a + L * d < N at hb
  refine ⟨b, N - 1 - (a + L * d), d, hd, by change N - 1 - (a + L * d) + L * d < N; omega, ?_⟩
  intro t ht
  change t.val ≤ L at ht
  have hL : L ≤ 13 := by cases b <;> decide
  have ht' : L - t.val < 14 := by omega
  have hmul := Nat.mul_le_mul_right d ht
  have hsub := hm ⟨L - t.val, ht'⟩ (by change L - t.val ≤ L; omega)
  have heq : N - 1 - (a + (L - t.val) * d) = N - 1 - (a + L * d) + t.val * d := by
    rw [Nat.sub_mul]; omega
  simpa only [heq] using hsub

private def geom (step cnt : Nat) : Nat :=
  ((1 <<< (step * cnt)) - 1) / ((1 <<< step) - 1)

private def sumAux (f : Nat → Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | k+1, acc => sumAux f k (acc ||| f k)

private def slots : Nat := sumAux (fun i => geom 5 (184 - 13 * (i + 1)) <<< (920 * i + 65 * (i + 1))) 14 0
private def high : Nat := slots <<< 4
private def cv : Nat := sumAux (fun i => geom (5 * (i + 1)) 14 <<< (920 * i)) 14 0
private def fm : Nat := slots * 31
private def bases : Nat := sumAux (fun i => geom (5 * (i + 1)) 14 <<< (1024 * i)) 14 0
private def lowbit (x : Nat) := Nat.xor x (Nat.land x (Nat.sub x 1))
private def index (x : Nat) := Nat.land 255 (Nat.shiftRight 0x623b5f149b3858b15c748f116731988aa935a84d55687aae1040590a427157638c82910e3a816426782e0041955348874eada619223204a7a51bb24a9630523ca065175b776a8dab6b130d5a853d290056511c071e993f1a6d6e5d2c54211d6024278986007f83b68e000c0b7ca13780697eb300618b9f23006f7509492b08150079033e9eb49234ac507d43456694847b444bb025aab533a35e901688021f9c702f202a01000fa46c00a2724c1806b7af46974728369305732d12004f009a3976009d0000 (Nat.mul 8 (Nat.mod (lowbit x) 197)))
private def lineCode (x : Nat) := Nat.land 16383 (Nat.shiftRight 0x48c000000038c08190000482000214500001b8119000000000000002c5a376c00046f40000000000000000000000003898d950000c3c124686463c080f0000000000194f0002455000087d00024d20adcd633820478a2d00000000626103c54500000000002c0a00028a0000213b000000053ea03c1618c550000000000000000001b321e01ae17940410000d8643ac4d211680000000000a24400045a00000000249000023a000000000000005528000000186465f000000005ea84746e40001c64000099547bd9ae00000006282c5093fc00054d80005780000374400038d40000000000064000033480000000000000004646cc000514206e10f112200000000000ce6000040a000189b000000000006f3753c0002078000000012200000000000000000115971f40004884000835c000549c000000000000024960000000320800000000000000000000000000006494231cdc387240a0001cf0078000020dcd8bb0c800013e8262184ac78000209600000000000c0a36ccc329065491000000023ea473121e85f00000000000000191285a000000000010f014d800063994694654a6c706400007308051be1d6309d8000b10400000000000000000000000000000000000000000000000009b300004d700018500000000000194555b48d257e40007550000000000082940960398000341244b85280000000000a0a0000000000072454a5000045f000087384611ae4872c2d14c40000000e710002837000000090a24c8279444b65a0ac100000000ab4000000000000000000000d59621c00039d800028d400037f83020003041244c968208c46e0000000a1b800035b4419a2a859006f50f5000000061b800000015ea000000044b0000000000000000000001096000061c305090400005400002c4b10140003015d5e000283211a453b00000000000a3f25c8d7700011364280000a0f097c261800000019180b7c00000011130000000632000051e00000002c00000085f0000000643ac69000159534b000000002d52976896000000000010c80001936000000042bd069049c000b07a1311c1c50e000123044242f300018eb53d40000000000421c00000000000aa0000000190953c000084105d641058be649e032000000000005a900005c715f000003fd441000146e0000c4b22bc00083200000000000000116d90b44eb27e400000000006050000635c0000000a440000000002800001f40000000000600119a84240002154a8f000016d7424a26000000093341a91b7c0000000000000184b21b80000000977000190413981a492a86580000000b17ca71176e4e1080d4e100000000a3c037000000027aa4af562c000000000048206d034ecd220000d7c000182d55f0cb400001ef4385d3b3781c1e411800000004c81a6435252f80000b2c24e114065d70b4000249ca5304ec00000000000000000a2324fa0000c7d36b827100000000000000630ec1900000000000000a21c000000000065b400053340000000000402800042f9d86457913b0000000000000017f8000000000047081d164b1509000021700000000000000000023f2b1800000000000000a9e00000001475c5072090a5000023000000000000000417c000000080a80dc000000011d735c000000000000000000002c640000c4600024dc0002c14541000000000000000000849d9b85500000000207800006fd000000000000000001cfa141000000000000000a760a00000000185a580c0a000014af489a84165c80003a00000a1e10ff00000000001d6800000000ba40000000000000107300000000ac85e0000144b83484f56384000844ca30000098100014eb27d06da5619c285320000000027b0000000405000047300000001c5a000000000024e600020820000a800000000000107d837098b53480000000000000000047944b9000000016b800080519a40000e5d476c000000154f000020840644af157829e008c0000439cb900000000000000625800030b400000000000002c46000212c169000063fd82893d400008ac00000014e6000000066540008028000000000054b0000000199a0c460fa56b80000000000000000017319bd57580009190e530001037000000000000004744c6962d0000371c9c790f0000000191d00000000000ab2000000080a000038ac0001605545062c000385c00000028230001869000000000008aa21401fe0000000000000000002e4403e00f167d5d1061800050c84a5366800000000000000000155000016f400033219810000294000057200000000001d2c0064c9b00000000000000000000000000f5035c0000000000041000050dc9d600000000001caf5064000357803c717e069000025d519000046a40000000000430c0000003405000000000000003104000511a07d12a800031908a515b606401a40006230000000006e10c814a000000074620be926d118762c000308c0be0000000000301412580000000000367c000221e8be000000000005ef00000000000000267e5090000cdc00030050000000458d53100000009052c3c8282423a1a440051cc702000000513855770000000000212239ec9ef00018910c3000016680000000c1e000000045000000000000567c000000071163d4000000000000008b945dd81e000180a05dc6e900024b493ac000000000075146a3199c000321d8cd000000045168000884ad00000000205000031400000000000901560d0000000000000028e959000000002a294dc130c00008481180000000000199f000000000000002744000000000022d00000000000662c00000000000001c690000000821c0730550000c0788918000000000147d00003160000000230c0001ab514f00000000000000000000071cf0280c80000c0c8000380c0000000437548860d4640000485cdf9000000000020ff00000000000922000000000000008334000156599062bc84b000000010b499a0c1c0002a1414f547551800020f060f00000000000180d5b356906c1058c000000118665500000001cff0000000000124e000000028711f4000120d000000000000000ce648c37be0500002c0500000000000000523000002464c3000000000005091708000067ccaf31e000000019b3c1186d5000000083d4aad5730000d0000b90000000000000000000001af0000000067691689b8000000000000000154e49000000023980002460d400001d1d6104000000000070f102d00008645000000000067b0000000000280f000000000000003334000000063f0000000000000025b4d27420a0c300000001a500000001cd20000000471c00063ea45f384854f0000c5f22084dc45ca4006619c6e62a8000066805000018a520a000083864a00001ce62106c8236f647d1938000075800000009bd00000003438000000000090c8000000000020b442361e00000002c5511ccd81264111d0002c73299d940b0a02fd424591364c45d100000000000a4e0000a99935d85513c0a7b0a6400000001f9000025805165040000000535c00018215130000aa800000007386c6e54399c20000000000284b00000000af000027f8285000208c8398000807955900b40000001832000000056e19c700000000000000388400000015db0000000000000003849e035a0c00000000015dc078929400036a45f9000153ba1cd5810000c2856a400006040000000000903d59a087000022f800005794871adc000383400000000000000159000000000011fe0d0c0000000cb900000c31b1800023c0000502a8190000d31000246945f005a0000000346000011f594a000185f000000073ae855000000000015e535c8000000000005a00000d34000000000073d40000000e58608ce4e000000000008a0a2e557260656080003023211924932a8e4418e800010781f4000000000028504910a0d000093b07940000000000000000000010d7000000000008d700000a574c4896b21ca120000000253cdd6a2bd0e647a80000000000705156814b000000002da000103c603c000480c136401400000015fe6370000007a0053708000000145f00000001655d4012fb019462c0000cd15c7000068f20f0a62000000005f08eb0d2123f703c32f18ac00000014b43280000920894050a0cf50000e3a0708de5000049b65642c118c00008118000364289b09100001bb8000000000000004461051d59000122b0000000194c1ea09b0000000000043e9c230000000000000000000f00000000b0dc0002b2c000000091d000000000000001528000292684600014820000000434813148e8000000104b16cc0000000a03000008700000000000000000000092e4d4532f90500000931000000000019770000000076c0000001c8c000000000000000000000741028a52e6882000000013fc00000011d693c000000005b8000056800000000000000000031b000000031cc000000019561cc0008064da4000000032940000001423099d0cd0000c6e0001d22032000000009a900020aa003ce85000000000000000000c91000000000004cd66a4000000209100008cd000303c185c00000018b900018461b2c0000000000b03c09b000000000000002708000749c0000000cd7000069e000088c00020eb921c0000000000b1f593b2a8c00000000000000a08558d5c200000eb020a87d00008c800000000334000000000057bc000398a8c30000000251400002bc95900000000000dcc752800023d400033fd963a294000000110403e800000010dc0000000416800000014c34780000000202350b40d23a3c000826c00000009cc1aa0000000008c00000000000d09000000003706b2344c0000001000702800000000000000000000155e33e800075ddca500010b4148a44119b1c41503dc0075f0000850245000000000001154000000026b94a0355000044c42d00000000288403200000000000000000106e71540000001032a07800072aa05f00000006014000000000000000000000000000004b000025355505f447e400038fc0005168cf0000012c721c00032300000000000000149b0000000467dd6d000000000008dc82bc000726d1b8000045500000000000000071d5f4000090e303c00042a9922634886934d800042e451853fc0008438000042400090dc00000511a4744c00000006620834000484983737a800070dc00036e2c23000000000014050000000149c00081040000000000000000000000aa3a29d7200014550001c32407800000000000000e67408dcc330de13608d4000000000091b80009118abc162e82d21682ee50f00000001d3600000000002073000000012d0000000000012828c8000300f907870c0000000452800046064be19c680a31680002a50000276c000000089b00000000ca8441000092c158c9a400015bd6578000000205a52585130000ab7a014680017cd4a7118685000000000000000001c7820c800000000006209127426ca580a8c00000019cc0b1800000000000000000000000008980000000cc35050064000000005c8000000302d10a0a1700008e10000000000014000a00000cf800018d494a000000000012350000000000000000010557014d4f0001c967438000000032561f400000020b4000000018840000000ce19244000200000039b096323fd10e419202d000000034740007605c4b00014aa28ad07872d00000000000325800082e70003064000044c00037d0000812c0b440a1ccd91e02f8000000000028140000936000068a00000000000000507b03700009540001ca00000ceb242400072fb00a8154000000095e7320000 (Nat.mul 14 (Nat.mod (lowbit x) 2389)))
private def base (di : Nat) := Nat.land (Nat.sub (Nat.shiftLeft 1 1024) 1)
  (Nat.shiftRight bases (Nat.mul 1024 di))
private def layout (code : Nat) : Nat :=
  let a := Nat.div (Nat.land code 1023) 5
  let i := Nat.shiftRight code 10
  if a + 13*(i+1) < 184 then Nat.shiftLeft (base i) (Nat.mul 5 a) else base 0
private def seek (m s : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | k+1, w => let v := Nat.land w m
              match Nat.beq v 0 with
              | true => seek m s k (Nat.add w s)
              | false => v
private def tag (p : Nat) : Nat :=
  (1 <<< (2760-5*p)) ||| ((1 <<< (4000+10*p)) |||
    (1 <<< ((if p%2=0 then 7000 else 9000)+5*(p/2))))
private def ban (m p : Nat) : Nat :=
  (m >>> (2760-10*p)) ||| ((m >>> (4000+5*p)) |||
    (m >>> ((if p%2=0 then 7000 else 9000)-5*((p+1)/2))))
private structure St where
  m : Nat
  a : Nat
  u : Nat

private def pt (x : Nat) := Nat.shiftLeft 1 (Nat.mul 5 x)
private def left (s : St) (p : Nat) : St :=
  let t := pt p
  ⟨Nat.lor s.m (tag p), Nat.lor (Nat.xor s.a (Nat.land s.a (ban s.m p))) t,
   Nat.xor s.u (Nat.land s.u (Nat.shiftLeft cv (Nat.add 4 (Nat.mul 5 p))))⟩
private def right (s : St) (p : Nat) : St :=
  ⟨s.m, Nat.xor s.a (Nat.land s.a (pt p)), s.u⟩
private def ins (s : St) (p : Nat) : St :=
  if s.a.testBit (5*p) then left s p else {s with a := 0}

private def Red (c : Nat → Bool) (t : Nat) := t < 184 ∧ c t = true
private def Good (c : Nat → Bool) (m : Nat) := ∀ p t, Red c p → Red c t →
  p ≠ t → (ban m p).testBit (5*t) = false
private def Fits (c : Nat → Bool) (s : St) :=
  Good c s.m ∧ ∀ t, Red c t → s.a.testBit (5*t) = true
private def Closed (s : St) := ∀ c, ¬Goal 184 c → Fits c s → False

private lemma triple {c : Nat → Bool} (hn : ¬Goal 184 c) {u v w : Nat}
    (hu : Red c u) (hv : Red c v) (hw : Red c w)
    (he : u+w=2*v) (hne : u ≠ w) : False := by
  have mono {a b e : Nat} (ha : Red c a) (hb : Red c b) (hc : Red c e)
      (lt : a < e) (eq : a+e=2*b) : False := by
    apply hn
    refine ⟨true, a, b-a, by omega, ?_, ?_⟩
    · change a+2*(b-a)<184; have := hc.1; omega
    · intro t ht
      change t.val ≤ 2 at ht
      rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with h | h | h
      · simpa [h] using ha.2
      · simpa [h, show a+(b-a)=b by omega] using hb.2
      · simpa [h, show a+2*(b-a)=e by omega] using hc.2
  rcases lt_or_gt_of_ne hne with h | h
  · exact mono hu hv hw h he
  · exact mono hw hv hu h (by omega)

private lemma tag_good {c p : _} (hn : ¬Goal 184 c) (hp : Red c p) : Good c (tag p) := by
  intro q t hq ht hne
  have pb:=hp.1; have qb:=hq.1; have tb:=ht.1
  have n1 : t+p ≠ 2*q := fun he => triple hn ht hq hp he (by rintro rfl; omega)
  have n2 : t+q ≠ 2*p := fun he => triple hn ht hp hq he (Ne.symm hne)
  have n3 : p+q ≠ 2*t := fun he => triple hn hp ht hq he (by rintro rfl; omega)
  have single (a i : Nat) : (1 <<< a : Nat).testBit i = decide (a=i) := by
    rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]
  unfold ban tag
  by_cases ep : p%2=0 <;> by_cases eq : q%2=0 <;>
    simp only [ep, eq, if_true, if_false, Nat.testBit_or, Nat.testBit_shiftRight,
      single, Bool.or_eq_false_iff, decide_eq_false_iff_not]
  all_goals (repeat' apply And.intro) <;> omega

private lemma joined {c : Nat → Bool} {u v : Nat} (hu : Good c u) (hv : Good c v) :
    Good c (Nat.lor u v) := by
  intro p t hp ht hne
  have a := hu p t hp ht hne
  have b := hv p t hp ht hne
  change (ban (u ||| v) p).testBit (5*t) = false
  unfold ban at *
  simp_all only [Nat.testBit_or,Nat.testBit_shiftRight,Bool.or_eq_false_iff,true_and]

private lemma ptbit (p i : Nat) : (pt p).testBit i = decide (5*p=i) := by
  simp [pt, Nat.shiftLeft_eq, Nat.testBit_two_pow]
private lemma fitsL {s : St} {c p} (hn : ¬Goal 184 c) (f : Fits c s) (hp : Red c p) :
    Fits c (left s p) := by
  refine ⟨joined f.1 (tag_good hn hp), ?_⟩
  intro t ht
  by_cases he : p=t
  · simp [left,ptbit,he]
  · simp [left,Nat.testBit_xor, f.2 t ht, f.1 p t hp ht he]
private lemma fitsR {s : St} {c p} (f : Fits c s) (hp : ¬Red c p) :
    Fits c (right s p) := by
  refine ⟨f.1, ?_⟩
  intro t ht
  have he : 5*p ≠ 5*t := fun h => hp ((show t=p by omega) ▸ ht)
  simp [right,Nat.testBit_xor, f.2 t ht,ptbit,he]
private lemma fitsIns {s : St} {c p} (hn : ¬Goal 184 c) (f : Fits c s) (hp : Red c p) :
    Fits c (ins s p) := by
  simpa [ins, f.2 p hp] using fitsL hn f hp

private lemma b {s : St} (p : Nat) (hl : Closed (left s p)) (hr : Closed (right s p)) :
    Closed s := by
  intro c hn hs
  by_cases hp : Red c p
  · exact hl c hn (fitsL hn hs hp)
  · exact hr c hn (fitsR hs hp)

private lemma bbit : ∀ i : Fin 14, ∀ t : Fin 14,
    (base i.val).testBit (5*(t.val*(i.val+1))) = true := by decide +kernel
private lemma hits {c : Nat → Bool} (hn : ¬Goal 184 c) (code : Nat) :
    ∃ t, (layout code).testBit (5*t) = true ∧ Red c t := by
  have line (a i : Nat) (hb : a+13*(i+1)<184) :
      ∃ t, ((base i) <<< (5*a)).testBit (5*t) = true ∧ Red c t := by
    have hr : ∃ t : Fin 14, c (a+t.val*(i+1)) = true := by
      by_contra! nr
      apply hn
      exact ⟨false,a,i+1,by omega,hb,fun t _ => by simpa using nr t⟩
    obtain ⟨t,hr⟩ := hr
    have ht := Nat.mul_le_mul_right (i+1) (show t.val ≤ 13 by omega)
    refine ⟨_,?_, ⟨by omega,hr⟩⟩
    simpa [Nat.testBit_shiftLeft, Nat.mul_add, Nat.le_add_right] using bbit ⟨i,by omega⟩ t
  unfold layout
  dsimp only
  split
  · exact line _ _ ‹_›
  · simpa using line 0 0 (by decide)

private def rest (s : St) :=
  Nat.land (layout (lineCode (seek s.u slots 16 (Nat.sub high (Nat.land (Nat.mul s.a cv) fm))))) s.a
private def pick (mask xs : Nat) :=
  let near := Nat.land mask xs
  index (if Nat.beq near 0 then xs else near)
private def check (mask : Nat) : Nat → St → Bool
  | 0, _ => false
  | n+1, s =>
    let xs := rest s
    if xs = 0 then true else
    let p := pick mask xs
    if xs = pt p then check mask n (left s p) else
    check mask n (left s p) && check mask n (right s p)

private lemma checked (mask fuel : Nat) (s : St) (ok : check mask fuel s = true) : Closed s := by
  induction fuel generalizing s with
  | zero => simp [check] at ok
  | succ fuel ih =>
    simp only [check] at ok
    split at ok
    · rename_i hz
      intro c hn f
      obtain ⟨t,hb,hr⟩ := hits hn (lineCode (seek s.u slots 16 (Nat.sub high (Nat.land (Nat.mul s.a cv) fm))))
      have bit : (rest s).testBit (5*t) = true := by simp [rest, f.2 t hr]; exact hb
      simp [hz] at bit
    · split at ok
      · rename_i he
        intro c hn f
        obtain ⟨t,hb,hr⟩ := hits hn (lineCode (seek s.u slots 16 (Nat.sub high (Nat.land (Nat.mul s.a cv) fm))))
        have bit : (rest s).testBit (5*t) = true := by simp [rest, f.2 t hr]; exact hb
        rw [he,ptbit] at bit
        exact ih _ ok c hn (fitsL hn f ((show t = pick mask (rest s) by have := of_decide_eq_true bit; omega) ▸ hr))
      · exact b _ (ih _ (Bool.and_eq_true_iff.mp ok).1) (ih _ (Bool.and_eq_true_iff.mp ok).2)

private def R (a k : Nat) : Nat := geom 5 k <<< (5 * a)
private abbrev C (m : Nat) (s : St) := check m 60 s = true
private lemma k0 {s} (h : C (0) s := by decide +kernel) : Closed s := checked _ 60 s h
private lemma k1 {s} (h : C (R 58 53) s := by decide +kernel) : Closed s := checked _ 60 s h
private lemma k2 {s} (h : C (R 70 53) s := by decide +kernel) : Closed s := checked _ 60 s h
private lemma k3 {s} (h : C (R 46 53) s := by decide +kernel) : Closed s := checked _ 60 s h
private lemma k4 {s} (h : C (R 82 53) s := by decide +kernel) : Closed s := checked _ 60 s h
private lemma k5 {s} (h : C (R 106 53) s := by decide +kernel) : Closed s := checked _ 60 s h
private lemma k6 {s} (h : C (R 34 53) s := by decide +kernel) : Closed s := checked _ 60 s h
private lemma k7 {s} (h : C (R 70 29) s := by decide +kernel) : Closed s := checked _ 60 s h
private lemma k8 {s} (h : C (R 106 29) s := by decide +kernel) : Closed s := checked _ 60 s h
private lemma k9 {s} (h : C (R 94 53) s := by decide +kernel) : Closed s := checked _ 60 s h
private lemma ka {s} (h : C (R 58 29) s := by decide +kernel) : Closed s := checked _ 60 s h
private lemma kb {s} (h : C (R 118 29) s := by decide +kernel) : Closed s := checked _ 60 s h
private lemma kc {s} (h : C (R 118 53) s := by decide +kernel) : Closed s := checked _ 60 s h
private lemma kd {s} (h : C (R 130 29) s := by decide +kernel) : Closed s := checked _ 60 s h
private lemma c1 {s} (a : Nat) (h : C (R a 53) s := by decide +kernel) : Closed s := checked _ 60 s h
private lemma c2 {s} (a : Nat) (h : C (R a 29) s := by decide +kernel) : Closed s := checked _ 60 s h

private def initial : St := ⟨0, geom 5 184, high⟩
private lemma initialFits (c : Nat → Bool) : Fits c initial := by
  constructor
  · intro p t _ _ _; simp [initial, ban]
  · intro t ht
    have tested : ∀ i : Fin 184, initial.a.testBit (5*i.val) = true := by decide +kernel
    exact tested ⟨t, ht.1⟩

private def SClosed (P : (Nat → Bool) → Prop) (s : St) : Prop :=
  (∀ c, P c → P (fun x => c (183 - x))) →
  (∀ c, ¬Goal 184 c → P c → Fits c s) →
  ∀ c, ¬Goal 184 c → P c → False

private lemma L {P s} (h : Closed s) : SClosed P s :=
  fun _ hfits c hn hp => h c hn (hfits c hn hp)

private abbrev Ptt (P : (Nat → Bool) → Prop) (u : Nat) (c : Nat → Bool) : Prop :=
  P c ∧ c u = true ∧ c (183 - u) = true
private abbrev Pff (P : (Nat → Bool) → Prop) (u : Nat) (c : Nat → Bool) : Prop :=
  P c ∧ c u = false ∧ c (183 - u) = false
private def ins2 (s : St) (u : Nat) : St := ins (ins s u) (183 - u)
private def right2 (s : St) (u : Nat) : St := right (right s u) (183 - u)
private def tf (s : St) (u : Nat) : St := right (ins s u) (183 - u)

private lemma sb {P s} (u : Nat)
    (htt : SClosed (Ptt P u) (ins2 s u))
    (hff : SClosed (Pff P u) (right2 s u))
    (htf : Closed (tf s u))
    (hu : u < 184 := by decide) : SClosed P s := by
  intro hsym hfits c hn hp
  have hv : 183 - u < 184 := by omega
  have huv : 183 - (183 - u) = u := by omega
  cases hu1 : c u with
  | true =>
    cases hu2 : c (183 - u) with
    | true =>
      exact htt (fun c' ⟨h1, h2, h3⟩ => ⟨hsym c' h1, h3, by simpa only [huv] using h2⟩)
        (fun c' hn' ⟨h1, h2, h3⟩ => fitsIns hn' (fitsIns hn' (hfits c' hn' h1) ⟨hu, h2⟩) ⟨hv, h3⟩)
        c hn ⟨hp, hu1, hu2⟩
    | false =>
      exact htf c hn (fitsR (fitsIns hn (hfits c hn hp) ⟨hu, hu1⟩) (fun h => by simp [Red, hu2] at h))
  | false =>
    cases hu2 : c (183 - u) with
    | false =>
      exact hff (fun c' ⟨h1, h2, h3⟩ => ⟨hsym c' h1, h3, by simpa only [huv] using h2⟩)
        (fun c' hn' ⟨h1, h2, h3⟩ => fitsR (fitsR (hfits c' hn' h1) (fun h => by simp [Red, h2] at h)) (fun h => by simp [Red, h3] at h))
        c hn ⟨hp, hu1, hu2⟩
    | true =>
      let c' := fun x => c (183 - x)
      have hn' : ¬Goal 184 c' := fun hg => hn (goal_reflect hg)
      have hp' : P c' := hsym c hp
      have h1' : c' u = true := hu2
      have h2' : c' (183 - u) = false := by simpa only [c', huv] using hu1
      exact htf c' hn' (fitsR (fitsIns hn' (hfits c' hn' hp') ⟨hu, h1'⟩) (fun h => by simp [Red, h2'] at h))

private abbrev P0 : (Nat → Bool) → Prop := fun c => c 91 = true ∧ c 92 = true
private def s0 : St := ins (ins initial 91) 92
private abbrev P1 := Pff P0 87
private def s1 : St := right2 s0 87
private abbrev P2 := Pff P1 84
private def s2 : St := right2 s1 84
private abbrev P3 := Pff P2 81
private def s3 : St := right2 s2 81

set_option maxHeartbeats 0 in
private theorem t0 : SClosed (Ptt P0 87) (ins2 s0 87) :=
  (sb 66 (sb 61 (sb 73 (L k0) (sb 72 (sb 46 (L k0) (L k0) k0) (sb 80 (L ka) (L k0) k0) k0) k0) (sb 69 (sb 55 (sb 76 (L k0) (L k0) k0) (sb 50 (L k0) (L k0) k0) k0) (sb 53 (sb 77 (L k0) (L k0) k1) (sb 73 (L k0) (L k3) k6) k1) k3) k6) (sb 76 (sb 53 (sb 58 (sb 55 (L k0) (L k0) k0) (sb 81 (L k0) (L k0) k0) k0) (sb 73 (L k0) (sb 57 (L k2) (L k1) (c2 82)) k0) k3) (sb 72 (sb 85 (L k0) (sb 69 (L k0) (L k7) k4) k0) (sb 70 (sb 65 (L k4) (L k1) k3) (sb 68 (L k2) (L (b 80 k5 k5)) k8) (b 99 k5 (b 103 k5 k7))) (b 99 k5 (b 103 kc k3))) (b 99 k1 (b 102 k5 (b 103 k5 (b 104 k2 k8))))) (b 85 k3 (b 109 k1 (b 113 k2 k8))))
set_option maxHeartbeats 0 in
private theorem t1a : Closed (left (tf s0 87) 94) :=
  (b 98 (b 74 (b 99 k8 kc) (b 78 (c2 34) (b 68 k2 (b 70 k6 (b 72 k1 k6))))) (b 99 (b 79 k1 (b 81 k3 (b 84 ka (b 73 k5 (b 74 k8 (b 76 k1 k1)))))) (b 100 (b 103 kc (b 105 k2 (b 107 k2 (b 111 k7 (b 115 k2 k5))))) (b 102 (b 103 k5 (b 105 k7 (b 107 k2 (b 109 k3 k7)))) (b 103 (b 73 (b 105 k8 k1) (b 74 ka (b 75 k3 (b 76 k9 k1)))) (b 104 (b 86 (c2 82) (b 74 (b 105 k9 k1) (b 76 k3 (b 68 k3 k1)))) (b 105 (b 106 k5 (b 108 k3 (b 110 k7 (b 112 k2 (b 114 (b 113 k9 k2) k1))))) (b 106 (b 108 k2 (b 113 k3 k2)) (b 107 (b 108 k2 (b 110 k2 k2)) (b 108 (b 109 k2 (b 111 k0 (b 113 k8 (b 115 k2 k1)))) k0))))))))))
set_option maxHeartbeats 0 in
private theorem t1b : Closed (right (tf s0 87) 94) :=
  (b 98 (b 85 (b 80 k3 (b 74 (b 101 k6 (b 102 k8 k3)) (b 68 k1 (b 70 k3 (b 64 k1 k3))))) (b 79 (b 99 k3 (b 101 ka (b 107 k2 (b 111 k3 k7)))) (b 80 (b 101 k3 (b 81 k3 (b 77 k8 k1))) (b 81 (b 88 k2 (b 74 k8 (b 78 k4 k1))) (b 73 (b 113 k1 (b 77 k7 (b 117 k3 (b 121 k1 k1)))) (b 74 (b 101 (b 75 k1 k1) (b 77 (b 99 k5 k5) (b 69 k8 k5))) (b 75 (b 101 k1 k8) (b 77 (b 99 k6 (b 114 k5 (b 69 k5 k5))) k1)))))))) (b 99 (b 86 (b 79 k1 (b 84 k1 (b 74 k3 (b 76 k1 (b 77 k1 k1))))) (b 102 (b 104 kc (b 108 k1 (b 109 k2 k2))) (b 74 (b 104 kb (b 112 k3 (b 114 k3 (b 116 k4 (b 118 k5 k8))))) (b 78 (b 100 k1 (b 108 k6 (b 110 ka (b 112 k2 (b 114 k2 k1))))) (b 70 (b 110 ka (b 118 k1 k5)) (b 62 (b 110 k2 k3) (b 66 (b 110 k2 k1) (b 58 (b 110 k4 k3) k4)))))))) (b 100 (b 101 (b 103 k8 (b 104 kc (b 105 k1 (b 106 kb (b 107 k2 k3))))) (b 103 (b 104 k2 k1) (b 105 (b 104 k2 (b 114 k2 k1)) (b 107 (b 102 k7 (b 111 k2 (b 117 kb k2))) (b 111 (b 85 ka (b 81 k1 k1)) (b 115 (b 81 k3 k2) (b 117 (b 106 k2 (b 110 k3 k2)) (b 119 (b 85 k8 (b 73 k1 k1)) k0)))))))) (b 101 (b 102 (b 79 k7 (b 74 k9 (b 75 k2 (b 76 k1 k3)))) (b 104 (b 86 k3 (b 106 k2 (b 74 (b 114 kc kd) k2))) (b 106 (b 105 k4 (b 108 k1 (b 114 k2 (b 117 k2 (b 123 k3 k2))))) (b 108 (b 86 k2 k2) (b 112 (b 86 k1 (b 74 k9 k2)) (b 114 (b 109 k2 (b 118 k3 (b 121 k3 (b 124 k1 (b 130 k1 k3))))) (b 116 k2 (b 118 (b 103 k2 (b 107 kd k2)) (b 120 (b 103 k7 k1) k0))))))))) (b 102 (b 103 (b 73 k2 (b 74 k4 (b 75 k1 (b 76 k1 k1)))) (b 105 (b 88 k1 (b 73 k4 (b 78 k1 k4))) (b 107 (b 85 k8 (b 81 k1 (b 109 k1 k2))) (b 109 (b 77 (b 85 k1 (b 70 k6 k6)) (b 119 k1 (b 71 k1 k1))) (b 111 k4 (b 115 (b 85 k2 (b 81 k1 (b 73 k8 k3))) (b 119 (b 81 k4 (b 73 kb k7)) k0))))))) (b 103 (b 104 (b 73 k2 (b 74 kc k1)) (b 106 (b 85 k1 k1) (b 108 k4 (b 110 (b 84 k4 (b 109 k1 k1)) (b 112 (b 86 ka (b 74 (b 78 k1 (b 118 k1 k6)) k1)) (b 116 (b 86 k1 (b 74 k2 k2)) (b 118 (b 107 k7 (b 109 k7 k5)) (b 120 (b 74 k1 k7) k0)))))))) (b 104 (b 105 (b 86 k7 (b 110 k5 (b 74 (b 114 kb kb) k3))) (b 107 (b 86 k2 (b 106 k2 (b 74 k3 k1))) (b 109 (b 108 k2 (b 111 ka ka)) (b 111 k4 (b 113 (b 108 kc (b 114 (b 106 k1 k2) (b 120 k2 (b 123 k1 (b 126 k1 k5))))) (b 115 (b 85 k4 (b 81 k5 kc)) (b 119 (b 85 k1 k2) k0))))))) (b 105 (b 106 (b 88 k1 (b 108 k3 (b 113 k9 k3))) (b 108 k3 (b 110 (b 84 k2 k2) (b 112 (b 86 k3 (b 74 k1 k2)) (b 114 (b 86 k3 (b 74 (b 85 k7 (b 81 (c1 10) (b 73 k6 ka))) (b 78 (b 88 k1 (b 76 k3 k3)) (b 62 k3 k3)))) (b 116 (b 86 k2 (b 74 k1 k1)) (b 120 (b 84 k4 k9) k0))))))) (b 106 (b 107 (b 111 k4 (b 114 k4 k5)) (b 109 (b 108 (c2 82) (b 111 k4 (b 114 k1 (b 117 k2 k1)))) (b 111 (b 85 k3 k3) (b 113 (b 118 k2 (b 62 (b 132 k3 k4) (b 55 k2 k1))) (b 115 k4 (b 117 (b 77 k1 (b 119 k4 k2)) k1)))))) k0)))))))))
set_option maxHeartbeats 0 in
private theorem t2 : SClosed (Ptt P1 84) (ins2 s1 84) :=
  (sb 65 (sb 58 (sb 89 (L k0) (sb 52 (L k5) (L k7) kd) k0) (sb 70 (sb 72 (L k0) (L k6) k0) (sb 62 (L k3) (L k1) k3) k3) k2) (sb 73 (sb 48 (sb 89 (L k0) (L k0) k1) (sb 41 (L k0) (L k1) k1) k3) (sb 71 (sb 79 (L k0) (L k6) k2) (sb 67 (L k6) (L (b 79 k2 (b 81 k1 (b 75 k2 k7)))) k2) (b 101 k2 k9)) (b 97 k4 k9)) (b 108 k2 (b 113 k2 (b 73 kc (c2 94)))))
set_option maxHeartbeats 0 in
private theorem t3a : Closed (left (tf s1 84) 94) :=
  (b 95 (b 101 k1 (b 102 k2 (b 103 k3 (b 105 k2 (b 107 k0 (b 108 (b 85 k3 (b 81 k1 k3)) k1)))))) (b 101 (b 102 k2 (b 106 k9 (b 112 k3 (b 114 k2 kb)))) (b 102 (b 103 k4 (b 105 k1 (b 107 k7 (b 109 k2 kb)))) (b 103 (b 106 k7 (b 108 k2 (b 110 kb (b 116 k1 k2)))) (b 105 (b 106 k8 (b 108 (b 69 k9 k3) (b 110 k3 (b 112 k1 (b 114 k3 k1))))) (b 106 (b 108 k1 (b 111 k1 (b 114 (c2 94) (b 117 k2 k1)))) (b 107 (b 108 k4 (b 111 (c2 94) k7)) (b 108 (b 109 k1 (b 111 k2 (b 113 (c2 82) (c2 82)))) k0))))))))
set_option maxHeartbeats 0 in
private theorem t3b : Closed (right (tf s1 84) 94) :=
  (b 95 (b 97 (b 101 k1 (b 104 k2 (b 105 k1 (b 107 kb (b 108 k2 (b 109 k3 k1)))))) (b 101 (b 85 k3 (b 79 k5 (b 75 k5 (b 69 k5 (b 71 k1 k3))))) (b 102 (b 85 k3 (b 105 k1 (b 81 k3 kd))) (b 103 (b 105 k2 (b 108 k2 k5)) (b 104 (b 85 k1 (b 105 k2 k2)) (b 105 (b 108 k1 (b 110 k2 (b 112 k4 (b 114 (c2 94) k2)))) (b 107 (b 108 k4 (b 111 k2 (b 114 (c2 94) k2))) (b 108 (b 85 k2 (b 81 k1 (b 109 k2 k2))) (b 109 (b 111 kc (b 114 k1 (b 117 kd k1))) k0))))))))) (b 97 (b 101 (b 108 k6 (b 114 k1 (b 117 k3 (b 120 k8 k5)))) (b 104 (b 105 k4 (b 108 k7 (b 114 k1 (b 120 k1 (b 123 (b 106 kc k2) k7))))) (b 105 (b 106 k3 (b 108 k4 (b 112 k2 k5))) (b 106 (b 108 k2 (b 111 k1 (b 114 k1 (b 117 k1 (b 123 k1 k1))))) (b 107 (b 108 k3 (b 111 k2 k1)) (b 108 (b 113 kd (b 116 k2 (b 122 k2 k2))) (b 109 (b 112 k2 (b 114 kc (b 116 k9 (b 118 kd k4)))) (b 111 (b 112 k2 (b 114 k2 (b 116 k4 k1))) k0)))))))) (b 101 (b 102 (b 108 k2 (b 73 (b 107 kc k9) (b 78 k1 (b 68 k2 (b 63 kc k1))))) (b 104 (b 105 k6 (b 108 k6 (b 114 k2 (b 120 k4 k2)))) (b 106 (b 105 k3 (b 108 k3 (b 114 k3 (b 117 k2 k2)))) (b 108 (b 69 (b 105 kc k4) (b 62 k2 k3)) (b 112 (b 105 k6 (b 114 k1 (b 117 k1 (b 120 k2 (b 126 (b 86 k9 k2) k0))))) (b 114 (b 82 k1 (b 124 k3 (b 64 k6 k3))) (b 116 k4 k2))))))) (b 102 (b 103 (b 85 k3 (b 89 k2 (b 105 k3 (b 109 k2 k2)))) (b 105 (b 83 (b 106 k1 k1) (b 73 k9 (b 78 k2 k1))) (b 107 (b 85 k7 (b 110 k5 (b 115 k2 k3))) (b 109 (b 104 k2 (b 110 k2 (b 119 k9 (b 122 k1 (b 125 k6 k2))))) (b 111 (b 85 k3 (b 89 k5 k2)) (b 115 (b 85 k2 k2) (b 117 (b 106 k2 (b 108 k8 k1)) (b 119 (b 89 k2 k2) k0)))))))) (b 103 (b 105 (b 106 (b 110 k3 k1) (b 108 k9 (b 110 (c2 82) k1))) (b 108 (b 85 kc (b 89 k0 k8)) (b 111 (b 85 (c2 94) (b 89 k1 k4)) (b 117 (b 106 (c2 82) (b 112 kb (b 116 (c2 82) (b 118 k2 k5)))) (b 120 (b 82 k1 (b 110 k1 (b 74 k5 k5))) (b 123 (b 85 k3 k2) (b 126 (b 85 k3 (b 89 k5 k2)) k0))))))) (b 104 (b 105 (b 86 k2 (b 82 k3 (b 110 k1 k3))) (b 107 (b 108 kc k2) (b 109 (b 108 kb (b 111 kb (b 120 k4 k1))) (b 111 (b 106 k0 k2) (b 113 (b 108 k1 (b 114 k2 (b 120 k1 (b 123 k3 k1)))) (b 115 (b 108 (c2 82) k1) (b 119 (b 85 k7 k2) k0))))))) (b 105 (b 106 (b 83 (b 116 k1 (b 117 ka (b 122 k2 k1))) (b 108 k3 (b 113 k9 (b 73 k3 kb)))) (b 108 (b 86 k2 (b 82 k1 (b 110 k1 (b 78 k1 k2)))) (b 110 (b 83 (b 112 k5 k2) (b 113 k2 (b 73 k6 (b 78 k1 k1)))) (b 112 (b 86 k6 (b 82 k6 (b 74 k6 (b 78 k3 k4)))) (b 114 (b 83 k3 (b 113 k3 k3)) (b 116 (b 86 k7 (b 82 k6 kb)) (b 120 k9 k0))))))) (b 106 (b 108 (b 109 kb (b 111 (c2 142) (b 113 k3 (b 115 k4 (b 117 k0 k5))))) (b 111 (b 83 kb (b 113 (b 85 kd k1) (b 118 k4 (c2 94)))) (b 114 (b 107 k2 (b 109 k2 (b 113 k2 (b 115 k4 k4)))) (b 117 (b 83 k1 (b 113 k6 (b 118 (b 124 k9 k2) (b 123 k3 (b 133 k3 k1))))) (b 123 (b 109 (b 124 k3 k6) (b 113 k2 k7)) (b 126 (b 107 k9 (b 113 k1 k4)) k0)))))) k0))))))))
set_option maxHeartbeats 0 in
private theorem t4 : SClosed (Ptt P2 81) (ins2 s2 81) :=
  (sb 64 (sb 88 (L k0) (sb 55 (L k1) (L k3) kc) k3) (sb 74 (sb 55 (L k1) (L k1) k3) (sb 68 (L k1) (L (b 76 (b 95 k5 (b 105 (c2 82) k4)) (b 78 (b 95 k8 (b 105 k4 k9)) (b 72 (b 95 k4 (b 105 k2 k1)) (b 62 k2 (b 66 (b 73 k1 (b 75 k8 k3)) k0)))))) (b 95 k1 (b 105 k5 (b 107 k3 k9)))) (b 95 (b 105 kd ka) (b 105 k2 (b 107 k2 (b 111 k2 k1))))) (b 88 (b 105 ka k3) (b 108 kb (b 73 (c2 142) (b 68 k1 k2)))))
set_option maxHeartbeats 0 in
private theorem t5 : Closed (tf s2 81) :=
  (b 105 (b 94 (b 108 (b 82 k1 (b 78 k3 k1)) (b 113 (b 73 k3 (b 74 k1 (b 76 (c1 10) k2))) (b 73 k4 (b 78 (b 100 k3 k3) (b 63 k2 k2))))) (b 106 (b 82 k8 (b 74 k6 (b 62 k3 (b 66 (b 89 k2 k3) (b 58 k1 k7))))) (b 82 (b 74 k5 (b 75 k4 (b 76 k4 (b 78 k1 (b 67 (c2 82) (b 68 (c2 82) k5)))))) (b 110 (b 78 k2 (b 62 k2 (b 66 (b 67 k1 (b 47 k3 k2)) (b 58 k6 k3)))) (b 74 (b 78 (b 100 ka k1) (b 114 (b 73 k6 k8) (b 122 k2 (b 126 k5 kb)))) (b 78 (b 114 (b 73 k6 (b 76 k3 (b 67 ka k3))) (b 122 k1 (b 126 k1 (b 130 k1 k1)))) (b 114 (b 62 k7 (b 66 (b 54 k5 (b 46 k2 (b 38 (b 126 ka k4) (b 30 k3 k3)))) (c2 34))) k1))))))) (b 108 (b 94 (b 82 (b 79 k6 k1) (b 78 k4 (b 72 (b 77 k3 (b 62 k3 (b 65 k3 k1))) (b 64 (b 73 kc k1) (b 66 (b 73 k2 k3) k0))))) (b 95 (b 78 k1 (b 62 (c2 34) (b 66 k2 k1))) (b 97 (b 80 k8 k2) (b 98 (b 80 k3 (b 82 k4 k0)) (b 104 (b 82 k2 k5) (b 106 (b 82 k2 (b 62 k1 (b 66 (b 126 k4 k2) k1))) k0)))))) (b 111 (b 94 (b 95 k2 (b 98 (b 80 k3 (b 82 k3 (b 74 k4 (b 76 k4 k2)))) (b 100 (b 104 k2 (b 110 k9 (b 113 k9 k2))) k7))) (b 95 (b 97 k1 (b 100 k1 (b 104 k1 (b 106 ka kb)))) (b 97 (b 107 kc (b 77 k1 (b 119 k5 k1))) (b 98 (b 100 (b 79 k0 (b 74 k2 k7)) (b 80 k3 (b 110 ka (b 75 ka (b 120 k1 (b 125 k1 k3)))))) (b 100 (b 74 (b 106 k3 (b 78 kd kc)) (b 78 k1 (b 66 k5 (b 58 kd k1)))) (b 104 (b 82 k1 (b 74 k1 (b 62 k1 (b 66 k2 k4)))) (b 106 (b 82 k1 (b 74 k3 (b 62 (c2 82) (b 66 (b 114 k2 (b 126 ka (b 132 k1 k9))) (b 58 k6 (b 50 k7 k3)))))) k0))))))) (b 114 (b 94 (b 95 k3 (b 98 k2 (b 100 (b 113 (b 123 k4 k1) k1) k2))) (b 95 (b 97 (b 100 k1 k2) (b 100 kb (b 104 k1 (b 106 k2 kc)))) (b 97 (b 107 k3 (b 83 k1 (b 77 k2 (b 119 k8 (b 125 (b 53 kb k2) k5))))) (b 98 (b 100 (b 113 k3 kb) (b 107 kb (b 109 (b 123 k2 k4) kc))) (b 100 (b 113 (b 123 k1 (b 127 k1 (b 131 kc k3))) (b 115 k1 k8)) (b 104 (b 107 k1 (b 113 (b 106 k2 kd) k1)) (b 106 (b 107 k2 (b 109 kb (b 113 k3 (b 115 k5 (b 117 kc k9))))) k0))))))) (b 117 (b 94 (b 95 k1 (b 98 (b 100 k0 k1) (b 100 kd k7))) (b 95 kc (b 97 (b 106 k1 k2) (b 98 (b 100 k2 (b 106 k2 (b 107 ka k2))) (b 100 (b 106 k1 (b 107 k2 k1)) (b 106 (b 72 k2 (b 66 k3 (b 60 kd k3))) k0)))))) (b 120 (b 94 (b 95 k1 (b 98 kb (b 100 k1 ka))) (b 95 (b 97 k5 (b 100 k5 k5)) (b 97 (b 104 k1 (b 107 ka k9)) (b 98 (b 107 (b 85 k9 kb) k2) (b 100 k4 (b 104 (b 82 k1 k1) k0)))))) (b 123 (b 95 (b 97 k8 (b 100 k7 (b 104 kb (b 106 (b 85 ka (b 113 k4 k6)) k0)))) (b 97 (b 104 k7 k1) (b 98 (b 109 k1 k1) (b 100 k1 (b 104 (b 109 k1 (b 113 k4 k2)) (b 106 (b 109 (b 72 k6 k1) (b 113 k2 (b 115 k7 k7))) k0)))))) k0)))))))
set_option maxHeartbeats 0 in
private theorem t6 : SClosed (Ptt P3 78) (ins2 s3 78) :=
  (sb 73 (sb 59 (L k3) (L (c2 82)) k2) (sb 61 (L (b 86 k7 (b 114 k2 k3))) (L (b 83 (b 100 k1 (b 108 ka (b 112 k3 (b 114 k3 (b 116 k1 k1))))) (b 75 (b 100 k1 (b 108 k1 (b 112 (b 86 k6 kc) (b 114 (b 117 k4 (b 63 k0 (c2 142))) k2)))) (b 67 (b 100 k3 (b 108 k3 (b 112 k3 (b 114 (b 69 k6 (b 57 k6 k3)) k3)))) (b 69 (b 100 (b 107 k6 k1) (b 108 (b 120 k1 (b 66 k9 (b 129 k8 (b 57 k9 k1)))) (b 112 (b 55 k6 (b 50 k9 (b 45 k3 k3))) (b 114 (b 82 kd (b 76 k3 k1)) (b 116 (b 86 kc k1) k1))))) (b 71 (b 100 k3 (b 108 (c2 94) (b 112 k3 (b 114 (b 128 k0 k2) k1)))) (b 63 (b 74 k1 (b 76 k9 (b 68 k1 (b 70 k1 k6)))) k0))))))) (b 89 (b 108 k1 (b 112 k2 k1)) (b 75 k4 (b 67 (b 111 k6 (b 112 k9 k1)) (b 69 (b 101 k3 (b 107 k6 k2)) (b 71 k1 k3)))))) (b 94 (b 76 k1 k1) (b 74 (b 100 k3 (b 112 k1 k3)) (b 114 (b 69 k6 (b 59 (c2 94) k1)) (b 69 k1 k1)))))
set_option maxHeartbeats 0 in
private theorem t7 : SClosed (Pff P3 78) (right2 s3 78) :=
  (sb 75 (sb 86 (L k0) (L (b 85 (b 94 kc (b 98 k3 k2)) (b 88 (b 95 k3 (b 103 k1 (b 104 kd k0))) (b 89 (b 94 (b 68 kc k3) (b 98 k3 (b 101 kd k3))) (b 79 (b 101 kb k1) (b 80 k3 (b 82 (b 101 (b 130 k1 k1) (b 113 k1 k3)) (b 77 (b 68 k1 (b 70 k6 (b 72 k1 k3))) k0)))))))) (b 94 k3 (b 95 k9 (b 101 k1 (b 103 k4 (b 104 k9 k1)))))) (sb 72 (L (b 69 (b 94 k1 (b 59 k2 (b 45 k2 k4))) (b 63 (b 97 k1 (b 85 k3 k4)) (b 57 (b 114 k4 (b 123 k4 (b 60 (c1 10) (b 132 (b 51 k4 k4) (b 51 (b 141 k4 (b 159 (c1 10) k2)) k4))))) (b 51 (b 97 k4 (b 85 k1 (b 89 k1 (b 77 k5 k5)))) (b 45 (b 67 ka (b 61 k1 k1)) (b 39 k3 (b 27 (b 67 k3 (b 61 k1 k3)) k0)))))))) (L k0) (b 114 (b 100 (b 85 (b 95 k1 (b 101 k1 k1)) (b 79 (b 94 k1 (b 98 k9 k1)) (b 80 k1 (b 83 k3 (b 74 k3 k3))))) (b 101 (b 98 k8 (b 73 k4 (b 63 (b 85 kb k1) (b 58 k4 k7)))) (b 104 (b 89 k0 k3) (b 106 (b 116 k3 (b 124 k1 (b 128 (b 61 k1 k3) (b 132 k4 (b 144 (c2 82) (b 148 (b 107 k2 k2) k0)))))) (b 107 (b 94 k3 k1) (b 109 (b 95 k6 k3) k0)))))) k0)) (b 111 (b 97 (b 95 k4 (b 89 k1 (b 113 k2 k2))) (b 98 (b 89 (b 94 k1 (b 106 k1 k3)) (b 113 k1 (b 77 k2 k3))) (b 100 (b 85 k3 (b 113 k2 k1)) (b 103 (b 113 k4 (b 77 kb k3)) (b 104 (b 88 k2 (b 113 kc k4)) (b 106 (b 85 ka (b 89 k4 (b 113 k1 k2))) k0)))))) (b 114 (b 97 (b 88 (b 98 k2 k8) (b 89 k1 (b 79 k1 k1))) (b 98 (b 100 (b 101 ka (b 113 k3 k1)) (b 101 (b 85 k6 k1) k1)) (b 100 (b 94 ka (b 74 k4 (b 62 (b 85 k9 k3) k4))) (b 101 (b 73 (b 85 ka (b 86 k7 k3)) (b 63 (b 85 k4 (b 86 k3 k1)) (b 53 k4 (b 43 k2 k3)))) (b 104 (b 95 k7 (b 113 (b 106 k1 kd) (c2 82))) (b 106 (b 95 k6 (b 113 (b 88 kb (b 73 ka k1)) (b 115 k2 k2))) k0)))))) (b 117 (b 97 (b 88 (c2 82) (b 89 k3 k5)) (b 98 (b 100 (b 85 k5 (b 88 k1 k1)) (b 72 k8 (b 128 k1 k3))) (b 100 (b 101 k3 (b 103 k1 (b 106 k4 (b 110 k1 k1)))) (b 101 (b 103 k3 (b 106 k2 k2)) (b 103 (b 85 k2 (b 86 k1 (b 88 k3 k6))) (b 106 (b 86 k1 (b 79 k2 k1)) k0)))))) k0))))
set_option maxHeartbeats 0 in
private theorem t8 : Closed (tf s3 78) :=
  (b 108 (b 94 (b 95 (b 73 k9 (b 77 k3 k3)) (b 75 k5 (b 115 k1 (b 70 k5 k2)))) (b 95 (b 79 k3 (b 109 (b 103 ka (b 117 k3 k3)) (b 114 (c2 94) (b 119 k8 (b 69 (b 129 k4 k4) k1))))) (b 97 (b 89 (b 80 k3 (b 110 k4 (b 75 k4 kd))) (b 79 k2 (b 109 k3 (b 114 k2 k2)))) (b 98 (b 82 k1 (b 112 k2 k2)) (b 101 (b 80 k2 (b 75 k1 k1)) (b 103 (b 89 k2 (c2 94)) k0)))))) (b 111 (b 94 (b 95 k5 (b 98 k1 k1)) (b 95 (b 97 (b 75 kc (b 77 k3 (b 67 k3 k3))) (b 100 k1 (b 107 (c2 142) (b 109 (b 114 k1 k5) k0)))) (b 97 (b 89 (b 79 k2 (b 75 k1 k3)) (b 107 k3 (b 113 k2 (b 77 (b 98 kc ka) (c2 34))))) (b 98 (b 89 k2 (b 77 k2 k1)) (b 100 (b 77 k1 (b 69 k1 k1)) (b 103 (b 110 k1 (b 112 k2 (b 116 k4 k9))) k0)))))) (b 114 (b 94 (b 95 (b 100 ka k5) (b 98 k5 (b 100 k2 (b 101 (b 80 (c2 34) (b 75 k7 k3)) k2)))) (b 95 (b 97 (b 100 k3 (b 101 k4 k4)) (b 100 (b 101 k6 k1) (b 101 (b 82 k3 (c2 94)) (b 107 k4 (b 109 (b 77 k1 ka) k0))))) (b 97 (b 98 k1 (b 100 (b 101 k9 k1) (b 101 (b 75 ka k3) (b 107 k3 (b 109 k3 (c2 82)))))) (b 98 (b 100 (b 101 k3 k2) (b 112 k3 k2)) (b 100 (b 101 (b 79 k1 (b 74 k6 (b 69 k1 k3))) (b 113 k7 (b 115 k2 (b 117 k2 k4)))) (b 101 (b 80 k2 (b 75 (b 82 k1 (b 112 k2 (b 76 k3 k3))) (b 60 k3 k3))) k0)))))) (b 117 (b 94 (b 95 k8 (b 98 (b 100 k5 k1) (b 100 (b 101 k1 (b 103 k3 k7)) (b 101 k2 k2)))) (b 95 (b 100 k1 (b 110 k1 (b 116 k1 (b 118 kd k1)))) (b 97 (b 98 k6 (b 100 k1 (b 101 k1 (b 109 kd k3)))) (b 98 (b 100 k1 (b 101 k6 (b 103 k1 (b 107 k4 k6)))) (b 100 (b 86 k7 (b 110 k1 (b 118 k8 (b 126 k8 (b 130 (b 103 kb k6) k0))))) (b 101 (b 112 k1 k2) (b 103 (b 112 k2 (b 116 k1 k2)) k0))))))) (b 120 (b 94 (b 95 k1 (b 98 k4 (b 100 k8 (b 101 k3 k4)))) (b 95 (b 97 ka (b 100 k8 (b 101 k1 (b 103 k5 (b 107 k5 (b 109 (b 77 k1 k1) k0)))))) (b 97 (b 98 k1 (b 100 k1 (b 101 k1 (b 107 k1 (b 109 (b 115 k6 kb) k1))))) (b 98 (b 100 k5 k8) (b 100 (b 101 kb k8) (b 101 (b 103 k3 (b 107 k1 (b 109 k3 k4))) (b 103 (b 107 k3 (b 109 k5 (b 110 k4 (b 112 k3 k1)))) k0))))))) k0)))))

private theorem root : SClosed P0 s0 :=
  sb 87 t0 (sb 84 t2 (sb 81 t4 (sb 78 t6 t7 t8) t5) (b 94 t3a t3b)) (b 94 t1a t1b)

private theorem result : ∀ c : Nat → Bool, c 91 = true → c 92 = true →
    (∀ q : Nat, 91 < q → q < 92 → c q = false) → Goal 185 c := by
  intro c h91 h92 _
  have H : Goal 184 c := by
    by_contra hn
    exact root (fun _ ⟨a, b⟩ => ⟨b, a⟩)
      (fun c' hn' ⟨a, b⟩ => fitsIns hn' (fitsIns hn' (initialFits c') ⟨by decide, a⟩) ⟨by decide, b⟩)
      c hn ⟨h91, h92⟩
  obtain ⟨b, a, d, hd, hb, ht⟩ := H
  exact ⟨b, a, d, hd, Nat.lt_trans hb (by decide), ht⟩

end OMA.AdjacentWindow

theorem OMA.solution : OMA.R_Green14_W_3_14_R1_H1_R1_H1_R1.H1 := OMA.AdjacentWindow.result
