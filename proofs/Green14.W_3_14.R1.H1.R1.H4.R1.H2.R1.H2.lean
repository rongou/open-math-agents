import OMAReductions.R_Green14_W_3_14_R1_H1_R1_H4_R1_H2_R1

/-!
# Red sites 40 and 80 inside the positive window

The packed arithmetic-progression search and branch schedule are adapted from
@sprajs (PR #85724) and @Hee-San's positive-window adaptation (PR #124312).
Earlier mask and seeded-search work is credited to @anmolspace and @nijv.
The original formalization credits NickLeko, ZedingZhang, MrSeizy, Vincent T.
Mossman and PanPapag. The numerical result is due to Ahmed, Kullmann and Snevily.

The additional invariant decodes the first band of red-site tags to certify
the color of each selected site. A branch closes as soon as both required
sites have been certified red, or its remaining candidates miss a progression.
-/
namespace OMA.InteriorRedPair

private def GoalPos (c : Nat → Bool) : Prop :=
  ∃ (b : Bool) (a d : Nat), 0 < a ∧ 0 < d ∧ a + (if b then 2 else 13)*d < 186 ∧
    ∀ t : Fin 14, t.val ≤ (if b then 2 else 13) → c (a+t.val*d) = b

private def HasTarget (c : Nat → Bool) : Prop :=
  ¬ (c 40 = true ∧ c 80 = true)

private def geom (step cnt : Nat) : Nat :=
  ((1 <<< (step * cnt)) - 1) / ((1 <<< step) - 1)

private def sumAux (f : Nat → Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | k+1, acc => sumAux f k (acc ||| f k)

private def slots : Nat :=
  sumAux (fun i => geom 5 (186 - 13 * (i + 1)) <<< (930 * i + 65 * (i + 1))) 14 0
private def high : Nat := slots <<< 4
private def cv : Nat := sumAux (fun i => geom (5 * (i + 1)) 14 <<< (930 * i)) 14 0
private def fm : Nat := slots * 31
private def bases : Nat := sumAux (fun i => geom (5 * (i + 1)) 14 <<< (1024 * i)) 14 0
private def lowbit (x : Nat) := Nat.xor x (Nat.land x (Nat.sub x 1))
private def index (x : Nat) := Nat.land 255 (Nat.shiftRight 0x623b5f149b3858b15c748f116731988aa935a84d55687aae1040590a427157638c82910e3a816426782e0041955348874eada619223204a7a51bb24a9630523ca065175b776a8dab6b130d5a853d290056511c071e993f1a6d6e5d2c54211d6024278986007f83b68e000c0b7ca13780697eb3b8618b9f23006f7509492b08150079033e9eb49234ac507d43456694847b444bb025aab533a35e901688021f9c702f202a01b90fa46c00a2724c1806b7af46974728369305732d12004f009a3976009d0000 (Nat.mul 8 (Nat.mod (lowbit x) 197)))
private def lineCode (x : Nat) := Nat.land 16383 (Nat.shiftRight 0x50900000000000000000028000000009000a3027940000000000000000065dc0003a3c000000000000002bc503c00034ec0000000000143846e5064168108c00000000000000000733400053ac00031900005280014000000000000000000918000000000001bd233685a3052c5f000284b91f488c00000000000a8f90c8000135c00022a800038c00006528000708c0000002855000019f0000000617c000b1cc000185c0000000000808f40f35dd02838ea46900000000001caf0000000000146900006c160f20a04870000000000000000000000000b08c1a4000029e000000000000000000000a26c00000019a41a145d1308d5a90000000000064900000009398d4a7424000a2e4000000205000000001294000000000037580001ac8339124540a000185a000000018c115400000500000000449c0000bb80004618000000191318d4000000000073995ef000000040280002ac8000000000000002adc0dc4f5000000000016172564316000188204104cd0000000000000045641cc000186400024910a1400000000000b2c00000001e500014c821b800031e1437464000000000000001d68000000000000000001423000091306680000000000000000057080000000000000032a000000000020b9000027100004b4258e1181140800000000000015c7b0c800001548d7552ac7864d8000000186e0000000492400000000a5000000000010af00000003578a49000000021e00000000000000000063ad046000000092d00004258ca59014000276c000000000000020eb00018ff00000009280e8a0000000485e4e10ba40ff0000000000000000000000002878316861c817d80028d4def7028977000212216540000002c5500009950000676349c02806b8000000000000000006500000434800044b07020000000026c00027a868f0000000c06400034610b9000000004618e12528000149c00060c8000000105f0000000941000063d400000000000000000030d8cd000000f00006bc19100000c44000844c000937000000028c8000081e23fe8cd262c0870000000000032f00000000bcc57c000000000000000001c9b000013b45f1cf037f80000000000312d80a00002620000cb4735c000000145aa1f460313fc000b21c0b90000000000202800015900000922000196d00024462050000000000000014be03c000033d400005788230000000317ce2b00000000000000462c00035640003488522000000033c000001ba0af09380007654000000000027e40000001069671c9045500000188606e00000000001527000053b0000d7c930c000000000000009c2917dcb9a03c06445000005604000423182301cc00000028d2000000081905a900020be00000000000000000102d666800065f28050bf4d90441000028ac0000001caa173000013c000082d10aa0000990637000060154b90000000000000064600000000e3f00011ea00000004744a62a21c00053e8000000000024d80000001055094e40f000008c000000028e892c5758276000000018e8186000246e00000003a50cdc05f11a4000000033fc00062446e4470991d0000000000000045b4000000000037d0e1700000000000000000242d0000000000000000000000000000000000084380000001d9044ec000000188c000000043ac00015b4000703c00000004b9b1a6078000000000000000a3c00000014910000d9f1a640000000e5800008b400000000000000000144136a40000000a0d25f0531000096871040000000000000000080dc0000000db342080000001c87000058b43c0c3271e0e4400000000001023000033400000000000000000211d000000073ae44182a9cb4000000000000000001c820000000400000000011e048d40000000000000000055b4000662d878849c0000000455000000057d24d2000000056cca6c0b0400047f8cd235a0000000000015c9d4a32f91ef000000027f8000000000000000001668000000080566cc221000000083480000d7251350524788078000374500500015bd00009d6701400000000000000ceb00002f84730177000000041f400047e601900000001460000a0b4c96000103c00000000000000825800070519bd1528000321c000000155e000058152080000003046000000026cc032403e86e000146e00019d13500ad000000000758000852a8aa000000000011d6000048741b8a9936180000000000b1680000a6400057aa48c0000000328000000018c8000158b147400000011e5000000000000000000a679438c9167318c3000000083200000002c0500015cc712c0002add4d723d46c600f00000000864000110e000123a106400012f9c91000288ca08c34824261542140000370800026680000002c3783fd5540000000000184176180000000000a0c9963000000034d88c8b1bac1e0000000000019555164af315400000000000000d5400000000000000000000000020a500020cd144c000326c8f00000000378000081f444100014ff0000000000120d21040000000ac119ec1fe000005a000000000000003795221000000011ce046000082d0000000000000000000000000000000000018980000001ca0000000034b09a400008dc74ec2b700000000000000643800050780004104000000000000000b400015220000000000000081cc0000000000087201400b6487000154f00000000ac8000820800029eec0a05b7023000000039d80000001cc300000000000000000000000000008014140000000006cc0000002c7d0002087c0f01271118000285c00010a08a000000cd000157200021400000000082093b00000000000000741118100000000000ada496193b93fc00013e8000000000000015d100000000000000000000041e00000a50000000000000000000000000494dcf5749c000000000073e80006064a80000000054100000001c50000000000000000001990000000000000004320000000000054b111d7474e034282131000000074b0000566ac0f0000c05000000000000000000000826c000000187d758c00000000fa000105a02094550000000000000000000000000a0800018730000172000000000000000000abc000200f0000000000212c0000000525800052a8258000023f15000000c80000000000000028410000000000302800028640002c2800014dc00000007064212000000071a4000000241e0002414138400000034050000000000149b651400000000002550000257800048481a960b48fa73481596708000000000045a10e6369000055a000000000003604000212cc5020f0000000200073fd24e74600000c6c000211800019b06cb000122b153d400000045a43e80001a7800070c809100006d59320000000180f00014af435c00000000000000e7b000000000002a3000004153c05db00008e662a8000000000000015a4453c00050c826c0000e8519c4000a30c25d000000060780004140000621c00000000000000000000048232303430640000000000000000000000000514023a00000001b4026708d400044c589b2a140aa00000000425d542b1800064b000031a4000000000000015f9388400039740001c58a3f000000000000000000000b1042441c1c0dc00000000001cc813480001a00000c0c886900000000000000044e4d73118000000157c171c93146f51360001c7348c0cb970005450000000000000000000000000000080c000430c0005294000558dc2d45280001c445c222e5d7222f95dbc03d8a0271c0001551cdc000000000005b3542400000000000000000000000058351130064000000000010dc0000c1c000000000075dc27b0000a8a91900005014000078032502820e600010b400000000000000017c00000000000000e53161800000015b800028a50000000230c00000000af72fa13b0000000000000000010e10000000000000000005bd00028a0000123f0000000521c0001834a711794000000040057800000000000a050000117d45f000000027bf0057154000000000045791ae0000000000041e0000d7200006ad2ab42c600012440000000c05063f45dc00001a645a43fe88200000001a500000000d6337300000744000000000000000000000e710000000000000000000000000000629418b000010e451443200006082aa000000000000000a4e0000000000000000019a900004c30000000c12c00000012030000000511800027300000001d59000119a1a8c50411a684600000000000000000000061a400037a868a0029c96247400000028000000cd7000148c36b8000000247340dcacb561885f00000008104000c07889b0000000000200a000015448985d611f400000000000000e4e0000d6d39b0000000000015640000000000000000070dec8c00000000001536000087d62e414592580000000c280002891000055e26e0000294c000303c61200004a073840000001931424605a02580be000000034764be665400000000000a2a03200015ae0d5e828000000000ddd8100000006424a7628480000000e99000000060a06670000000649f02d42f960800000000000000000000511e00000d4834d07080004050000000000007d05ea260422b0000ce11974c6e01e00001b6800000000000000131000000000001b80000000812c000071c90e2348000a1cc6fd0000577000000014d8000000018190a0000000243c9334000000286900014d200000000000000000012200000003000000a17c00000000000001d4f0000000000000016e11a90000000000014f000202d000000004742da000000000000000b402df20c864e4064855306400051cc0000000cc3103c40525b40005438000000000000028b400000000002c2d639800043358f00002c82000000000000000000000b191c3c000000066b91f426b95e5711a0fa000000074d800000024fa60515950000000253dd13000104b0000000000000000000000000dc70002c9167598b40000000000000000000000000d0400015fe0000000000000091414e100005f40000000342608c07a800000024eb0000000a1400003514000132000000000000000000000000017f8e2681a45a452d0927384800014b0000000000000030410002c000000d4f07e499f92080002b540000000a03a0f000000000000001896035c00016ba0e143730000000000000089654c64b9580c12c53342d50001d0e17bc00022440000000000000000065528190002c4b00006e90000e62000000000019720001c1e60dc0004488000000044b21cc2e400000002618000000153b00018d7c14000015a0000000198600011c751f4000830cdbd000000000002170000000748909b0000000000083700028be08c2c3c0000000076c00000000002a8c46480f00000001922000071b0000000000244b383400000000003820caa0000a1c31f4653000000000021040000882000000000000000001464000004b584800012bca440000023000081932bc0004190000429640a000000050f101e000000033995592a518be853e4aa4820000000000000000004460000000340000000003a000000001c6e000000084d8000915442d465485a0002055198800090dc14aa2be4f5000059f837000036e00000078000612c000000185000000002884000000195900009e053988a50000c1e18ac00031cc000000249b0000945000000003ac9f4421c4eb00000000000000000000000000003208000942681e000000000000000000000000000001f40001370000000142d512c00046e300a00000000001172000000040c800000000001962423000000074c400017e40d2000147800004aa000184600000000001518000080a30f1c5a00006f300000000000000667d8550aa14c3000000063eac5000000000000000000000072940001b7dd8b22bcc2d476dd4527459b800000007232c1910f00005474000000000000000f500024190000000567c000000157775b4000000000000000000000000000049b0000226000000000020f500000000002c466604000011800000004e600006eeb0520f034380000000cc80000000000000038d68961230000000000000000001640d130c30df9203c249a028a2653d4cfa8424000000000000000008246145000041434c4ddb0000000000000041cc0007578000719116343d40000000e1c310470c0c08000178000000000000000e67302990407bc000000040a26a40000002837653c5632a7800000020d703991b330dc0000000000717c0e136540000000163221f40a000000000000000000000000097200006b704d996800009bd362ca5d467c000366800071f4ccd00000000000000442595e23ac828000000003200000000000000020d0000000238433e000000070a000000000001aa00000000000392400075f00001be0000000000062bc0000000000634800000024a593c094050a1513750049600000000000a580000000 (Nat.mul 14 (Nat.mod (lowbit x) 2659)))
private def base (di : Nat) := Nat.land (Nat.sub (Nat.shiftLeft 1 1024) 1)
  (Nat.shiftRight bases (Nat.mul 1024 di))
private def layout (code : Nat) : Nat :=
  let a := Nat.div (Nat.land code 1023) 5
  let i := Nat.shiftRight code 10
  if 0 < a ∧ a + 13*(i+1) < 186 then Nat.shiftLeft (base i) (Nat.mul 5 a) else Nat.shiftLeft (base 0) 5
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

private def Red (c : Nat → Bool) (t : Nat) := 0 < t ∧ t < 186 ∧ c t = true
private def Good (c : Nat → Bool) (m : Nat) := ∀ p t, Red c p → Red c t →
  p ≠ t → (ban m p).testBit (5*t) = false
private def Fits (c : Nat → Bool) (s : St) :=
  Good c s.m ∧ (∀ t, Red c t → s.a.testBit (5*t) = true) ∧
    (∀ t, 0 < t → t < 186 → s.m.testBit (2760 - 5*t) = true → c t = true)
private def Closed (s : St) := ∀ c, ¬GoalPos c → HasTarget c → Fits c s → False

private lemma triple {c : Nat → Bool} (hn : ¬GoalPos c) {u v w : Nat}
    (hu : Red c u) (hv : Red c v) (hw : Red c w)
    (he : u+w=2*v) (hne : u ≠ w) : False := by
  have mono {a b e : Nat} (ha : Red c a) (hb : Red c b) (hc : Red c e)
      (lt : a < e) (eq : a+e=2*b) : False := by
    apply hn
    refine ⟨true, a, b-a, ha.1, by omega, ?_, ?_⟩
    · change a+2*(b-a)<186; have := hc.2.1; omega
    · intro t ht
      change t.val ≤ 2 at ht
      rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with h | h | h
      · simpa [h] using ha.2.2
      · simpa [h, show a+(b-a)=b by omega] using hb.2.2
      · simpa [h, show a+2*(b-a)=e by omega] using hc.2.2
  rcases lt_or_gt_of_ne hne with h | h
  · exact mono hu hv hw h he
  · exact mono hw hv hu h (by omega)

private lemma tag_good {c p : _} (hn : ¬GoalPos c) (hp : Red c p) : Good c (tag p) := by
  intro q t hq ht hne
  have pb:=hp.2.1; have qb:=hq.2.1; have tb:=ht.2.1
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
private lemma fitsL {s : St} {c p} (hn : ¬GoalPos c) (f : Fits c s) (hp : Red c p) :
    Fits c (left s p) := by
  refine ⟨joined f.1 (tag_good hn hp), ?_, ?_⟩
  · intro t ht
    by_cases he : p=t
    · simp [left,ptbit,he]
    · simp [left,Nat.testBit_xor, f.2.1 t ht, f.1 p t hp ht he]
  · intro t ht hbound hbit
    change (s.m ||| tag p).testBit (2760-5*t) = true at hbit
    rw [Nat.testBit_or, Bool.or_eq_true] at hbit
    rcases hbit with h | h
    · exact f.2.2 t ht hbound h
    · have single (a i : Nat) : (1 <<< a : Nat).testBit i = decide (a=i) := by
        rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]
      have hpB := hp.2.1
      have he : p=t := by
        unfold tag at h
        split at h <;> simp only [Nat.testBit_or, single, Bool.or_eq_true, decide_eq_true_eq] at h <;> omega
      exact he ▸ hp.2.2

private lemma fitsR {s : St} {c p} (f : Fits c s) (hp : ¬Red c p) :
    Fits c (right s p) := by
  refine ⟨f.1, ?_, f.2.2⟩
  intro t ht
  have he : 5*p ≠ 5*t := fun h => hp ((show t=p by omega) ▸ ht)
  simp [right,Nat.testBit_xor, f.2.1 t ht,ptbit,he]

private lemma b {s : St} (p : Nat) (hl : Closed (left s p)) (hr : Closed (right s p)) :
    Closed s := by
  intro c hn htgt hs
  by_cases hp : Red c p
  · exact hl c hn htgt (fitsL hn hs hp)
  · exact hr c hn htgt (fitsR hs hp)

private lemma bbit : ∀ i : Fin 14, ∀ t : Fin 14,
    (base i.val).testBit (5*(t.val*(i.val+1))) = true := by decide +kernel
private def pairRed (s : St) :=
  s.m.testBit 2560 && s.m.testBit 2360

private lemma closed_of_red_pair {s : St} (h : pairRed s = true) : Closed s := by
  intro c _ ht f
  obtain ⟨h40,h80⟩ := Bool.and_eq_true_iff.mp h
  exact ht ⟨f.2.2 40 (by decide) (by decide) h40, f.2.2 80 (by decide) (by decide) h80⟩

private lemma hits {c : Nat → Bool} (hn : ¬GoalPos c) (code : Nat) :
    ∃ t, (layout code).testBit (5*t) = true ∧ Red c t := by
  have line (a i : Nat) (ha : 0 < a) (hb : a+13*(i+1)<186) :
      ∃ t, ((base i) <<< (5*a)).testBit (5*t) = true ∧ Red c t := by
    have hr : ∃ t : Fin 14, c (a+t.val*(i+1)) = true := by
      by_contra! nr
      apply hn
      exact ⟨false,a,i+1,ha,by omega,hb,fun t _ => by simpa using nr t⟩
    obtain ⟨t,hr⟩ := hr
    have ht := Nat.mul_le_mul_right (i+1) (show t.val ≤ 13 by omega)
    refine ⟨_,?_, ⟨by omega,by omega,hr⟩⟩
    simpa [Nat.testBit_shiftLeft, Nat.mul_add, Nat.le_add_right] using bbit ⟨i,by omega⟩ t
  unfold layout
  dsimp only
  split
  · rename_i hcond
    exact line _ _ hcond.1 hcond.2
  · exact line 1 0 (by decide) (by decide)

private def rest (s : St) :=
  Nat.land (layout (lineCode (seek s.u slots 16 (Nat.sub high (Nat.land (Nat.mul s.a cv) fm))))) s.a
private def pick (mask xs : Nat) :=
  let near := Nat.land mask xs
  index (if Nat.beq near 0 then xs else near)
private def check (mask : Nat) : Nat → St → Bool
  | 0, s => pairRed s
  | n+1, s =>
    if pairRed s = true then true else
    let xs := rest s
    if xs = 0 then true else
    let p := pick mask xs
    if xs = pt p then check mask n (left s p) else
    check mask n (left s p) && check mask n (right s p)

private lemma checked (mask fuel : Nat) (s : St) (ok : check mask fuel s = true) : Closed s := by
  induction fuel generalizing s with
  | zero =>
    simp only [check] at ok
    exact closed_of_red_pair ok
  | succ fuel ih =>
    simp only [check] at ok
    split at ok
    · rename_i htz
      exact closed_of_red_pair htz
    · split at ok
      · rename_i _ hz
        intro c hn _ f
        obtain ⟨t,hb,hr⟩ := hits hn (lineCode (seek s.u slots 16 (Nat.sub high (Nat.land (Nat.mul s.a cv) fm))))
        have bit : (rest s).testBit (5*t) = true := by simp [rest, f.2.1 t hr]; exact hb
        simp [hz] at bit
      · split at ok
        · rename_i _ _ he
          intro c hn htgt f
          obtain ⟨t,hb,hr⟩ := hits hn (lineCode (seek s.u slots 16 (Nat.sub high (Nat.land (Nat.mul s.a cv) fm))))
          have bit : (rest s).testBit (5*t) = true := by simp [rest, f.2.1 t hr]; exact hb
          rw [he,ptbit] at bit
          exact ih _ ok c hn htgt (fitsL hn f ((show t = pick mask (rest s) by have := of_decide_eq_true bit; omega) ▸ hr))
        · exact b _ (ih _ (Bool.and_eq_true_iff.mp ok).1) (ih _ (Bool.and_eq_true_iff.mp ok).2)

private def initial : St := ⟨0, geom 5 185 <<< 5, high ^^^ (geom 995 14 <<< 69)⟩
private lemma initialFits (c : Nat → Bool) : Fits c initial := by
  refine ⟨?_, ?_, ?_⟩
  · intro p t _ _ _
    simp [initial,ban]
  · intro t ht
    have tested : ∀ i : Fin 186, 0 < i.val → initial.a.testBit (5*i.val) = true := by decide +kernel
    exact tested ⟨t,ht.2.1⟩ ht.1
  · simp [initial]

private def R (a k : Nat) : Nat := geom 5 k <<< (5 * a)
private lemma k0 {s} (ok : check (R 58 53) 70 s = true := by decide +kernel) : Closed s := checked _ 70 s ok
private lemma k1 {s} (ok : check (R 46 53) 70 s = true := by decide +kernel) : Closed s := checked _ 70 s ok
private lemma k2 {s} (ok : check (R 70 53) 70 s = true := by decide +kernel) : Closed s := checked _ 70 s ok
private lemma k3 {s} (ok : check (R 106 53) 70 s = true := by decide +kernel) : Closed s := checked _ 70 s ok
private lemma k4 {s} (ok : check (R 82 53) 70 s = true := by decide +kernel) : Closed s := checked _ 70 s ok
private lemma k5 {s} (ok : check (R 34 53) 70 s = true := by decide +kernel) : Closed s := checked _ 70 s ok
private lemma k6 {s} (ok : check 0 70 s = true := by decide +kernel) : Closed s := checked _ 70 s ok
private lemma k7 {s} (ok : check (R 106 29) 70 s = true := by decide +kernel) : Closed s := checked _ 70 s ok
private lemma k8 {s} (ok : check (R 94 53) 70 s = true := by decide +kernel) : Closed s := checked _ 70 s ok
private lemma k9 {s} (ok : check (R 58 29) 70 s = true := by decide +kernel) : Closed s := checked _ 70 s ok
private lemma ka {s} (ok : check (R 118 53) 70 s = true := by decide +kernel) : Closed s := checked _ 70 s ok
private lemma kb {s} (ok : check (R 70 29) 70 s = true := by decide +kernel) : Closed s := checked _ 70 s ok
private lemma kc {s} (ok : check (R 118 29) 70 s = true := by decide +kernel) : Closed s := checked _ 70 s ok
private lemma kd {s} (ok : check (R 94 29) 70 s = true := by decide +kernel) : Closed s := checked _ 70 s ok
private lemma r1 (a) {s} (ok : check (R a 53) 70 s = true := by decide +kernel) : Closed s := checked _ 70 s ok
private lemma r2 (a) {s} (ok : check (R a 29) 70 s = true := by decide +kernel) : Closed s := checked _ 70 s ok
private lemma r (a k) {s} (ok : check (R a k) 70 s = true := by decide +kernel) : Closed s := checked _ 70 s ok

private def s0 : St := right (right (left (left initial 92) 95) 93) 94
private abbrev s514 := right s0 91
private abbrev s814 := right s514 85
private abbrev s1012 := right s814 87
private abbrev s1444 := right s1012 79
private abbrev s1744 := right s1444 81
private abbrev s1936 := right s1744 83
private abbrev s2188 := right s1936 73

set_option maxHeartbeats 0 in
private theorem t0 : Closed (left s0 91) :=
  (b 96 (b 85 (b 102 k4 (b 103 k2 (b 104 k1 (b 106 k0 (b 108 kd k0))))) (b 79 (b 102 k0 (b 104 k0 (b 106 k3 (b 107 k1 (b 108 k2 k2))))) (b 80 (b 103 k0 (b 105 k4 (b 106 k1 k7))) (b 81 (b 102 k3 (b 104 k0 (b 105 k2 (b 106 (r2 34) k0)))) (b 82 (b 103 k0 (b 104 k4 (b 105 k0 k0))) (b 83 (b 73 k6 (b 76 ka (b 77 k0 k0))) (b 84 (b 74 k0 (b 75 k4 k0)) (b 77 (b 109 k2 (b 117 k7 (b 121 k0 k3))) (b 78 (b 73 k2 (b 69 (b 105 k1 k3) k3)) k6))))))))) (b 81 (b 97 (b 100 k0 (b 104 k3 (b 105 k7 (b 106 k0 (b 107 kd (b 108 k2 k0)))))) (b 100 (b 102 k0 (b 111 k0 (b 114 (b 113 k4 kc) k9))) (b 102 (b 105 k2 (b 107 (b 85 ka (b 117 kc k0)) (b 111 (b 106 k7 k0) (b 115 (b 83 k4 (b 108 k8 k1)) (b 117 k0 (b 119 k1 ka)))))) (b 104 (b 82 k0 (b 74 k0 (b 62 k0 k0))) (b 105 (b 84 k0 (b 74 k1 (b 114 k9 kc))) (b 106 (b 108 k0 (b 111 k9 (b 114 k2 (b 123 (b 85 k0 k0) k6)))) (b 107 (b 84 kc (b 108 k1 (b 111 kc (b 114 ka k3)))) (b 108 (b 78 k0 (b 62 k0 k1)) k6)))))))) (b 84 (b 97 (b 101 k0 (b 104 k2 (b 105 k2 (b 107 k5 (b 108 k2 (b 109 k3 kc)))))) (b 101 (b 85 k1 (b 79 k3 (b 75 k3 (b 69 k3 (b 71 k0 k1))))) (b 102 (b 85 k1 (b 105 k0 (r2 130))) (b 103 (b 105 k2 (b 108 k2 (b 117 kc k3))) (b 104 k2 (b 105 (b 83 k2 (b 75 k9 (b 67 k0 k2))) (b 107 (b 85 k2 k8) (b 108 (b 85 k0 (b 109 k2 k2)) (b 109 (b 111 ka (b 114 k0 (b 117 (r2 130) k0))) k6))))))))) (b 75 (b 86 (b 79 k6 (b 74 k0 (b 69 k1 k1))) (b 88 (b 105 (b 104 k3 (b 74 k0 k8)) (b 108 k0 (b 111 k7 (b 78 k3 k3)))) (b 79 (b 102 k5 (b 108 k0 k0)) (b 80 k0 (b 82 (b 105 k5 k1) (b 77 (b 67 k1 (b 70 k7 (b 61 k3 k1))) (b 78 (b 74 k6 (b 69 (r2 34) k1)) k6))))))) (b 78 (b 102 (b 101 k7 (b 105 k7 (b 73 k0 (b 77 k1 (b 69 (b 117 (b 57 k5 k5) k3) k6))))) (b 105 (b 108 k2 (b 110 ka (b 114 (b 88 k0 k1) (b 116 k2 k9)))) (b 108 (b 79 k1 (b 109 (b 103 k9 (b 117 k1 k1)) (b 114 k4 (b 119 k3 (b 69 (b 129 k4 k4) k0))))) (b 111 (b 97 (b 77 k1 (b 67 k1 k1)) (b 100 k0 (b 107 (r2 142) (b 109 (b 114 k0 k3) k6)))) (b 114 (b 97 (b 100 k1 (b 101 k4 k4)) (b 100 k1 (b 101 k4 (b 107 k1 (b 109 (b 77 k0 k9) k6))))) (b 117 (b 100 k9 (b 110 k0 (b 116 k0 (b 118 (r2 130) kc)))) (b 120 (b 97 k9 (b 100 k6 (b 101 k0 (b 103 k3 (b 107 k9 (b 109 (b 77 k0 k0) k6)))))) k6))))))) (b 69 (b 102 (b 85 (b 103 k4 k0) (b 86 k0 (b 79 k3 (b 83 k0 k0)))) (b 105 (b 86 (b 83 k0 k9) (b 88 k1 k2)) (b 108 (b 85 (b 83 k9 k0) (b 86 k3 (b 79 k8 (b 83 k2 kb)))) (b 111 (b 83 k7 (b 74 k0 k7)) k5)))) (b 72 (b 102 (b 85 k2 (b 86 k0 k4)) (b 105 (b 86 k1 k1) (b 108 (b 86 k1 (b 106 k1 k2)) (b 111 (b 86 k0 k1) (b 114 (b 100 kb (b 101 k4 (b 104 k7 (b 106 k1 k9)))) k6))))) (b 63 (b 102 k0 (b 105 (b 86 k2 (b 88 k3 (b 80 k0 k1))) k4)) (b 66 (b 102 (b 85 k2 k2) (b 105 (b 86 k6 (b 88 k9 k4)) (b 108 (b 80 k4 k8) k6))) (b 60 (b 102 (b 85 k0 (b 86 k5 k5)) k6) k6))))))))))

set_option maxHeartbeats 0 in
private theorem t1 : Closed (left s514 85) :=
  (b 96 (b 101 (b 86 k2 (b 102 k9 (b 82 k2 (b 70 k1 k2)))) (b 102 (b 103 k2 (b 111 k2 (b 113 k2 (b 115 k0 k2)))) (b 103 (b 86 k2 (b 106 ka (b 82 k0 k2))) (b 104 (b 109 kc (b 111 k4 (b 115 k2 k2))) (b 106 (b 80 (b 82 k9 (b 70 k1 k0)) (b 82 k1 (b 76 k0 (b 68 (b 70 k5 k2) (b 70 k0 k1))))) (b 108 (b 109 k3 (b 112 k6 (b 115 kd k0))) (b 109 (b 86 k2 (b 82 k0 (b 110 kd k2))) (b 110 (b 112 kd (b 115 k1 (b 118 k1 (b 121 k2 k2)))) k6)))))))) (b 87 (b 100 (b 62 k1 (b 66 k1 k0)) (b 101 (b 102 k1 (b 106 k1 (b 74 k4 kb))) (b 102 (b 107 k1 (b 111 kc k3)) (b 104 k0 (b 106 (b 108 k1 (b 111 k0 (b 114 k1 (b 123 kb k8)))) (b 107 (b 110 k0 (b 74 k9 (r2 82))) (b 108 k2 k2))))))) (b 102 (b 81 (b 108 k0 (b 113 k1 (b 73 k7 k0))) (b 84 (b 103 k9 (b 115 k1 (b 118 k1 k8))) (b 69 (b 103 k6 (b 107 k0 (b 111 k4 (b 113 k2 kc)))) (b 72 (b 104 k2 (b 79 k5 k0)) (b 63 (b 104 k5 (b 114 k1 k0)) (b 66 k2 (b 60 (b 86 k5 (b 80 k0 k0)) k6))))))) (b 81 (b 97 (b 108 k2 (b 68 (b 111 k4 k3) k0)) (b 100 (b 111 k0 (b 114 k1 k0)) (b 101 (b 84 k2 (b 108 k4 (b 111 kc ka))) (b 104 (b 82 ka k2) (b 106 (b 108 k1 (b 111 k0 (b 114 kc k0))) (b 107 (b 112 k0 (b 115 kb (b 118 k2 k4))) (b 108 (b 112 k3 (b 115 k2 k0)) k6))))))) (b 84 (b 97 (b 101 k2 (b 103 k2 k0)) (b 101 k2 (b 103 (b 108 ka (b 117 k3 k2)) (b 104 k2 (b 107 k0 (b 108 k2 k2)))))) (b 69 (b 108 (b 79 k1 (b 80 k5 (b 83 k2 (b 73 k0 (b 74 k1 k4))))) (b 111 (b 80 k0 (b 83 k5 (b 74 k1 (b 76 ka k5)))) k0)) (b 72 (b 108 (b 88 k1 (b 106 k1 k0)) (b 111 (b 86 k0 (b 106 k1 k1)) (b 114 (b 77 k2 (b 119 k1 k9)) k6))) (b 66 (b 108 (b 80 k2 (b 73 k1 (b 74 k7 k4))) k6) k6))))))))

set_option maxHeartbeats 0 in
private theorem t2 : Closed (left s1012 79) :=
  (b 99 (b 100 (b 81 k2 k2) (b 88 (b 75 k5 (b 78 k1 k2)) (b 82 (b 109 kd (b 112 (b 101 kd k9) (b 115 ka (b 118 (b 101 k0 k2) k9)))) (b 109 (b 84 (b 77 k4 (b 61 k5 (b 65 (r2 82) ka))) (b 112 k2 (b 77 (r2 82) (b 70 (b 96 ka k1) (b 56 (b 133 k0 k2) kc))))) (b 112 (b 90 kb (b 74 k0 (b 70 k1 k2))) (b 115 (b 101 k9 (b 102 k0 (b 104 k2 (b 108 k3 ka)))) (b 118 (b 101 (b 102 k0 (b 104 kb (b 108 k9 k1))) (b 102 k9 (b 104 k2 (b 107 k8 (b 108 k2 (b 110 k4 k1)))))) k0))))))) (b 81 (b 100 (b 102 k8 (b 114 k0 (b 117 k5 k3))) (b 101 (b 97 k7 (b 106 k2 (b 82 k7 (b 112 k2 (b 115 ka (b 118 (b 102 k5 k2) k6)))))) (b 102 (b 106 ka (b 115 (b 113 ka k8) (b 118 k0 k3))) (b 104 (b 90 k0 (b 82 k0 (b 74 k0 (b 78 k1 k0)))) (b 106 (b 96 kc (b 90 k3 (b 108 k2 (b 114 k0 k3)))) (b 107 (b 97 (b 121 k8 (b 123 k3 k3)) (b 82 (b 112 k5 kc) (b 112 (r1 10) (b 115 k1 (b 118 (b 113 k1 k3) k7))))) (b 108 (b 97 k2 (b 112 k8 (b 115 (b 113 k8 (b 117 ka k3)) (b 118 (b 117 k0 k1) k6)))) (b 110 (b 96 kc k5) k6)))))))) (b 75 (b 97 (b 90 k0 (b 84 k2 (b 108 k7 (b 78 k6 k1)))) (b 101 (b 73 k1 (b 69 k3 (b 61 k1 (b 65 k8 (b 53 (b 67 kc (b 68 ka k1)) k0))))) (b 73 (b 113 k3 (b 121 k9 (b 125 k5 k5))) (b 69 (b 113 k2 (b 117 k1 k5)) (b 61 (b 113 (b 88 k3 k1) k2) (b 65 (b 113 k5 (b 117 k0 k5)) k7)))))) (b 69 (b 96 (b 103 k3 (b 106 ka (b 109 (b 107 kb (b 67 k1 k1)) k8))) (b 90 (b 97 k1 (b 103 k7 (b 106 k1 (b 109 (b 86 k0 k2) k1)))) (b 102 (b 100 k4 (b 103 k1 (b 106 ka k1))) (b 84 (b 97 k4 (b 103 k1 (b 109 k0 k0))) (b 108 (b 86 (b 88 k5 (b 106 (r2 34) k0)) (b 78 kb (b 70 (b 101 kc k1) (b 62 (b 106 k8 kc) k5)))) (b 78 (b 114 k8 (b 117 (r2 82) k7)) k0)))))) (b 57 (b 117 (b 74 k5 (b 70 (b 97 k4 k7) (b 71 k2 (b 72 k4 k4)))) (b 123 (b 96 k2 k2) (b 129 (b 96 (b 109 k1 k4) (b 90 (b 86 k5 k5) (b 84 k2 k2))) (b 135 (b 90 k7 k2) (b 141 (b 97 kb (b 109 k8 (b 113 k2 k4))) k6))))) (b 51 (b 117 (b 90 k9 (b 78 k1 k0)) (b 123 k4 (b 129 (b 97 k2 (b 101 k2 k0)) (b 135 (b 77 k7 (b 61 k4 (b 53 k8 k4))) k6)))) (b 45 (b 117 (b 74 kb (b 68 k2 (b 71 k0 (b 72 k0 (b 64 k4 (b 65 (b 84 k0 k2) k6)))))) (b 123 (b 97 k0 (b 73 k0 k0)) (b 129 (b 84 k0 (b 78 k0 (b 72 k0 k2))) k6))) (b 39 (b 117 (b 72 k4 (b 60 k0 (b 54 (r1 10) k1))) (b 123 (b 97 (r2 82) (b 73 k0 k0)) k6)) (b 33 (b 117 (b 77 k0 (b 61 k2 (b 65 (b 60 k0 (b 54 k8 k5)) k0))) k6) k6)))))))))

set_option maxHeartbeats 0 in
private theorem t3 : Closed (left s1444 81) :=
  (b 97 (b 82 (b 73 k8 (b 78 k1 (b 68 (b 118 k7 k0) (b 63 (b 118 k5 k0) k9)))) (b 73 (b 90 k7 (b 105 k2 (b 108 k0 (b 114 (b 100 k3 (b 101 ka k3)) k7)))) (b 76 (b 90 k9 (b 105 k0 (b 111 k1 kb))) (b 61 (b 83 k4 (b 108 (b 105 k5 kb) (b 118 k3 k2))) (b 64 (b 90 (b 74 k2 (b 75 k0 k2)) (b 105 k5 (b 108 k0 (b 111 k0 (b 114 (b 83 k7 k0) k7))))) (b 55 (b 74 k8 (b 69 k8 k0)) (b 58 (b 49 k5 (b 43 k9 (b 37 k1 (b 31 (b 100 k1 k5) (b 25 (b 100 k3 (b 118 kb k1)) (b 13 (b 84 k1 k5) k6)))))) k6))))))) (b 100 (b 82 (b 99 k1 (b 111 k2 (b 114 k1 k8))) (b 73 (b 99 k3 (b 102 k0 (b 114 k1 k2))) (b 76 (b 99 (r2 34) (b 102 kb (b 111 k0 k8))) (b 61 (b 115 k0 k3) (b 64 (b 55 k1 (b 49 k0 k2)) (b 58 (b 55 k1 (b 49 k2 k2)) k6)))))) (b 82 (b 106 (b 96 k0 (b 90 k0 (b 105 k0 (b 111 k0 k0)))) (b 112 (b 96 k3 (b 99 (b 101 k1 k2) (b 101 kd k0))) (b 115 (b 96 k0 (b 99 k0 (b 101 (r1 10) (b 104 k5 k1)))) (b 118 (b 96 k2 (b 99 k0 k7)) (b 121 (b 96 kb (b 99 k2 (b 104 k2 k2))) (b 124 (b 73 k1 k4) k6)))))) (b 73 (b 106 (b 96 (b 90 k3 k2) (b 90 (b 104 k2 (b 69 k4 k0)) (b 102 k0 (b 105 k9 (b 108 k9 (b 114 k0 k0)))))) (b 112 (b 86 (b 96 k7 k7) (b 90 k3 (b 74 (b 114 k7 k1) (b 62 k5 k0)))) (b 76 k9 (b 115 (b 64 (b 83 k1 (b 71 k0 k1)) (b 58 k1 (b 52 k4 (b 46 k0 kd)))) k6)))) (b 76 (b 106 (b 96 (b 90 k0 (b 74 ka k5)) (b 90 k5 (b 102 k2 (b 105 k1 (b 111 k1 k1))))) (b 112 k7 (b 115 (b 61 k0 (b 55 k0 (b 49 k0 k0))) (b 118 (b 61 k1 (b 55 k2 k1)) k6)))) (b 64 (b 106 (b 61 (b 105 k1 (b 113 k5 k1)) (b 55 (b 115 k4 (b 121 k2 k1)) (b 49 (b 115 k2 (b 121 k9 kc)) (b 43 (b 115 k9 k2) k5)))) k6) k6))))))

set_option maxHeartbeats 0 in
private theorem t4 : Closed (left s1936 73) :=
  (b 86 (b 96 (b 103 k4 (b 82 k2 (b 109 (b 105 kc k1) kb))) (b 90 (b 97 (b 101 k0 (b 103 ka k9)) (b 103 k1 (b 106 (b 75 k0 (b 69 k1 k1)) (b 109 (b 105 k8 k0) k8)))) (b 102 (b 100 k0 k0) (b 105 (b 75 k0 (b 78 k4 (b 69 (b 97 k9 (b 88 k1 k2)) (b 72 k0 (b 63 k0 k1))))) (b 108 (b 75 k3 (b 78 k7 (b 69 (b 88 k1 k1) k1))) (b 78 k0 k3)))))) (b 88 (b 99 (b 80 k2 (b 82 k8 (b 74 k5 k5))) (b 105 (b 75 k0 (b 78 k0 k1)) (b 108 (b 80 k8 k1) (b 78 k1 kc)))) (b 90 (b 80 (b 96 (b 103 k1 (b 106 kd k3)) (b 101 k0 (b 106 k0 k9))) (b 82 (b 59 k3 (b 49 k8 (b 44 (b 99 k1 k3) (b 39 (b 99 k9 k0) k5)))) (b 76 (b 75 k5 (b 78 k0 (b 69 k1 (b 72 k2 (b 63 k0 (b 66 k0 (b 48 (b 99 k0 k9) k6))))))) (b 77 (b 97 k2 (b 106 k4 (b 109 k0 k0))) (b 78 (b 97 k0 (b 103 k1 k0)) k6))))) (b 80 (b 75 (b 82 k3 k0) (b 78 (b 97 k3 (b 100 k0 k1)) (b 69 (b 74 k0 (b 70 k7 k9)) (b 72 kd (b 63 (b 96 k5 k0) (b 57 k4 k4)))))) (b 82 (b 96 (b 75 k2 (b 78 k7 (b 63 k3 (b 66 k7 (b 57 (b 99 k0 k7) k4))))) (b 99 (b 75 (b 62 k1 k0) (b 78 k0 (b 63 k3 (b 66 (b 100 k2 k5) (b 57 k8 k8))))) (b 105 (b 75 k8 (b 78 k0 k0)) (b 75 kd k1)))) (b 78 (b 97 (b 105 k0 (b 108 k0 k0)) (b 100 (b 99 k0 k0) (b 103 (b 96 (r2 82) (b 102 k9 (b 105 k0 (b 108 k0 k0)))) (b 109 (b 96 (b 110 k8 k0) (b 110 k1 (b 40 kc k7))) (b 76 k0 (b 115 (b 99 k3 k1) k6)))))) k6))))))

set_option maxHeartbeats 0 in
private theorem t5 : Closed s2188 :=
  (b 75 (b 86 (b 88 (b 105 k1 (b 69 k0 k4)) (b 82 kd (b 76 k0 (b 67 k0 (b 70 k9 k4))))) (b 88 (b 99 (b 105 k0 k0) (b 105 (b 82 k1 (b 74 k0 (b 78 k1 (b 70 kc (b 66 k0 k0))))) (b 108 (b 97 kd k2) (b 111 (b 97 k0 k2) (b 78 k0 (b 114 (b 97 k0 ka) k0)))))) (b 90 (b 80 k1 (b 82 (b 97 k0 (r2 82)) (b 84 k0 (b 76 (b 97 k0 k1) k2)))) (b 80 (b 82 k4 (b 76 k4 (b 67 (b 97 k2 k0) (b 61 (b 97 k2 k2) k0)))) (b 82 (b 103 (b 96 k2 (b 105 (r2 142) k4)) (b 78 (b 97 k4 k0) (b 63 (b 97 k0 k0) (b 53 k0 (b 43 (b 113 k0 k4) (b 48 (b 113 k5 k1) k6)))))) (b 84 (b 97 k2 (b 103 k0 k0)) (b 78 (b 76 (b 97 kd k0) (b 67 (b 97 k0 k0) k7)) k6))))))) (b 77 (b 88 (b 78 (b 105 k2 (b 108 k0 (b 111 (b 97 k7 k3) k2))) (b 69 (b 105 k2 k1) (b 72 k1 k0))) (b 90 (b 97 (b 101 k2 (b 105 k4 (b 106 k0 (b 108 k2 (b 109 ka k0))))) (b 82 (b 78 k5 (b 68 k1 (b 63 k5 k0))) (b 76 (b 106 k9 (b 109 k1 k0)) (b 67 (b 106 k1 (b 109 (b 108 k0 kb) k3)) (b 70 (b 106 k3 k5) k6))))) (b 80 (b 102 (r2 82) (b 106 k0 (b 82 k0 (b 78 k8 k8)))) (b 82 (b 96 (b 103 k8 (b 78 k0 k9)) (b 99 (b 84 k3 (b 78 k6 (b 63 k3 k7))) (b 105 (b 84 k7 k0) (b 84 (b 97 k3 (b 101 k2 (b 103 k0 k7))) (b 78 (b 111 (b 97 k1 k7) (b 114 k1 k1)) k6))))) (b 84 (b 97 k8 (b 103 k0 k5)) (b 78 (b 67 (b 97 k3 (b 100 k0 (b 103 k0 (b 109 (b 110 k5 k1) k6)))) (b 70 (b 97 k8 (b 100 k1 (b 103 k6 k1))) (b 55 k0 (b 58 (b 97 k8 k0) k6)))) k6)))))) (b 67 (b 80 (b 97 (b 90 k0 (b 84 ka k0)) (b 101 (b 69 k0 (b 61 k0 (b 57 k2 k1))) (b 105 (b 69 k0 (b 61 k2 (b 57 k4 (b 49 k2 k2)))) (b 109 (b 69 k1 (b 61 k0 k1)) (b 113 (b 69 k2 (r2 82)) k3))))) (b 82 (b 101 (b 96 k1 (b 99 k7 k8)) (b 105 (b 122 k4 (b 66 k1 (b 129 k5 k0))) (b 109 (b 61 k0 (b 65 k0 k4)) k5))) (b 84 (b 97 (b 74 k4 (b 78 k0 k3)) (b 103 (b 105 k5 (r2 82)) (b 109 (b 74 (b 69 k0 k0) (b 78 (b 69 k0 (b 65 k1 (b 57 k0 k3))) (b 70 k3 k0))) k4))) (b 74 (b 86 (b 97 kb (b 101 (b 69 k1 kb) k0)) (b 88 (b 78 k1 (b 69 k3 k0)) (b 76 k0 (b 78 (b 97 k8 k9) k6)))) (b 76 (b 86 (b 90 k9 k2) (b 88 kd (b 90 (b 103 k0 (b 78 ka ka)) (b 78 (b 97 k7 (b 100 k0 (b 103 k0 (b 109 k5 k5)))) k6)))) (b 78 (b 97 (b 69 k1 (b 49 (b 105 k8 k8) (b 54 k0 k0))) (b 100 (b 99 k9 (b 102 k0 (b 111 k0 k4))) (b 88 k8 (b 103 (b 69 kb k0) (b 109 (b 69 (b 62 k1 k1) (b 65 k1 (b 57 k1 (b 49 k2 k5)))) k6))))) k1)))))) (b 69 (b 80 (b 88 (b 99 k4 (b 105 k7 k1)) (b 76 (b 103 k8 k4) (b 70 (b 78 k4 (b 63 k9 k1)) (b 61 k8 k7)))) (b 84 (b 97 (b 74 k0 (b 78 k1 k0)) (b 103 k0 (b 70 (b 109 k1 k1) k6))) (b 74 (b 86 (b 97 k3 (b 100 k3 (b 88 (b 109 k8 (r2 34)) k1))) (b 88 (b 99 k1 (b 105 k7 (b 108 k5 kd))) k5)) (b 76 (b 86 (b 97 k7 (b 109 (b 99 k0 k8) k0)) (b 88 (b 99 ka k0) (b 90 (b 97 k8 (b 103 (b 101 ka (b 105 k3 k7)) (b 106 k4 (b 109 (b 78 ka k3) k3)))) (b 78 (b 97 k3 (b 100 k0 (b 103 (b 96 k5 k0) (b 109 (b 110 ka (b 118 ka ka)) k8)))) k6)))) (b 78 (b 88 (b 70 (r2 34) (b 55 k2 (b 58 k1 (b 49 k5 k5)))) (b 70 (b 97 k5 (b 100 k0 (b 103 k1 k1))) (b 55 k1 k5))) (b 72 (b 86 (b 70 k0 k4) k6) k6)))))) (b 71 (b 97 (b 90 (b 86 k4 (b 80 k3 k2)) (b 78 (b 65 k5 (b 57 k2 (b 49 k5 k1))) k4)) (b 101 (b 80 k4 (b 82 (b 90 ka (b 84 k2 (b 78 k7 k0))) (b 84 k3 (b 74 k0 (b 76 kd k2))))) (b 105 (b 82 (b 61 k4 (b 65 k1 (b 57 k0 k4))) (b 76 k6 (b 70 k3 k0))) (b 109 (b 61 k4 (b 65 (b 86 k2 (b 88 kb (b 82 k9 k0))) (b 57 (b 88 k5 (b 82 k2 k4)) (b 53 (b 121 kb (b 129 k2 k1)) k6)))) (b 61 (b 117 k4 kb) (b 65 (b 117 (b 103 k0 (b 115 k1 k0)) (r2 34)) k6)))))) k6)))))

set_option maxHeartbeats 0 in
private theorem h0 : Closed s0 :=
  (b 91 t0 (b 85 t1 (b 87 (b 100 (b 88 (b 80 k3 k0) (b 73 (b 81 k0 (b 109 k7 (b 77 k0 (b 121 k0 k7)))) (b 76 (b 101 k2 (b 81 k7 k2)) (b 67 k2 (b 70 k2 (b 61 (r2 82) (b 64 k0 (b 58 (b 80 k3 k1) k6)))))))) (b 88 (b 80 (b 99 kb k0) (b 83 (b 99 k2 k2) (b 73 (b 74 k7 (b 78 k5 k0)) (b 74 (b 77 (r2 82) (b 69 k0 (b 65 k3 k1))) (b 75 k0 (b 76 (b 77 k3 k0) (b 77 k2 k0))))))) (b 73 (b 106 (b 105 k1 (b 81 k1 (b 109 kd (b 113 (b 74 k0 k0) (b 77 k0 (b 121 k0 k0)))))) (b 109 (b 96 (b 86 k4 (b 90 k2 k0)) (b 110 (b 99 k3 (b 90 k7 k1)) (b 68 k4 (b 124 k4 (b 61 k6 k2))))) (b 112 (b 105 k5 (b 113 k8 (b 121 kb k1))) (b 76 k7 (b 115 (b 96 k3 (b 99 k3 k8)) k6))))) (b 76 (b 106 (b 83 (r2 82) (b 63 k8 (b 58 k8 k1))) (b 109 (b 77 k4 (b 69 k4 (b 61 ka (b 49 kb k1)))) (b 112 k2 (b 115 k0 (b 118 (b 101 k1 k2) k6))))) (b 67 (b 106 (b 80 k1 (b 83 k1 k1)) (b 109 (b 80 k2 (b 83 k1 (b 84 k1 (b 74 k1 k1)))) k2)) (b 70 (b 106 (b 83 k3 k0) (b 109 (b 77 k4 (b 69 k1 (b 61 k1 k2))) (b 112 (b 80 k0 (b 83 k4 k0)) k6))) (b 64 (b 106 (b 74 k0 (b 75 k0 (b 77 k9 k1))) k6) k6))))))) (b 79 t2 (b 81 t3 (b 83 (b 97 (b 84 k2 (b 75 (b 105 k8 (b 108 (r2 82) k0)) (b 78 k2 (b 72 (b 105 k9 k1) (b 63 k6 (b 66 (b 105 k1 k1) k6)))))) (b 73 (b 75 (b 105 k8 (b 113 kd kd)) (b 69 (b 105 (b 131 k1 k3) (b 109 k2 (b 113 k7 (r2 82)))) (b 72 (b 99 k6 (b 105 k1 k1)) (b 66 (b 64 k2 (b 44 k8 (b 39 k7 kd))) (b 57 (b 96 k7 k0) k0))))) (b 77 (b 105 (b 103 k9 (b 109 (b 88 k0 (b 82 k5 k2)) k9)) (b 109 (b 99 k1 (b 111 (b 90 k1 k1) k2)) (b 117 k4 (b 121 (b 96 k0 k7) (b 125 k1 (b 129 k2 (b 133 (b 65 k4 k5) k6))))))) (b 69 (b 105 (b 88 k0 (b 67 (b 103 k5 k0) (b 70 k5 k5))) (b 109 (b 88 k4 (b 67 (b 90 k1 (b 108 k0 k5)) (b 70 (b 99 k1 (b 90 (r2 82) k1)) k2))) (b 113 (b 103 k2 (b 67 k7 k8)) (b 117 k8 k0)))) (b 61 (b 109 k8 (b 113 (b 80 k3 (b 75 k1 k2)) (b 117 (b 75 k1 k2) (r 154 32)))) (b 65 (b 105 (b 75 k4 (b 76 k2 (b 78 k3 (b 68 k1 k3)))) (b 109 (b 76 k5 (b 78 k1 (b 68 (r1 10) k1))) (b 113 k5 (b 117 k4 k5)))) (b 57 (b 105 (r2 82) k2) (b 49 (b 105 (b 75 k7 (b 67 k1 k2)) k3) (b 53 (b 105 (b 75 k0 (b 67 k1 k5)) (b 109 (b 67 k0 k2) k6)) k6))))))))) (b 73 t4 t5)))))))

end OMA.InteriorRedPair

open OMA.InteriorRedPair in
theorem OMA.solution : OMA.R_Green14_W_3_14_R1_H1_R1_H4_R1_H2_R1.H2 := by
  intro c h92 h95 gap hinterior
  by_contra bad
  have hn : ¬GoalPos c := fun ⟨b, a, d, ha, hd, hlast, hmono⟩ =>
    hinterior b a d ha hd hlast hmono
  exact h0 c hn bad (fitsR (fitsR (fitsL hn (fitsL hn (initialFits c) ⟨by decide, by decide, h92⟩)
    ⟨by decide, by decide, h95⟩)
    (fun h => Bool.false_ne_true ((gap 93 (by decide) (by decide)).symm.trans h.2.2)))
    (fun h => Bool.false_ne_true ((gap 94 (by decide) (by decide)).symm.trans h.2.2)))
