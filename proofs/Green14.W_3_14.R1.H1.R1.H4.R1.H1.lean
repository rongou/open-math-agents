import OMAReductions.R_Green14_W_3_14_R1_H1_R1_H4_R1

/-!
# Two blue sites between red sites 91 and 94

This certificate uses the symmetric window of positions zero through 185.
The arithmetic-progression masks and red-site geometry adapt @anmolspace's
PR #5642 and PR #9049. The reflection argument adapts @nijv's PR #8792.
The original formalization credits NickLeko, ZedingZhang, MrSeizy,
Vincent T. Mossman and PanPapag. The numerical result is due to Ahmed,
Kullmann and Snevily. The central gap-three proof is by @sprajs.
-/
namespace OMA.GapThreeCenter

private def Goal (c : Nat → Bool) : Prop :=
  ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 13)*d < 186 ∧
    ∀ t : Fin 14, t.val ≤ (if b then 2 else 13) → c (a+t.val*d) = b

private lemma goal_reflect {c : Nat → Bool}
    (h : Goal (fun x => c (185 - x))) : Goal c := by
  obtain ⟨b, a, d, hd, hb, hm⟩ := h
  let L : Nat := if b then 2 else 13
  change a + L * d < 186 at hb
  refine ⟨b, 185 - (a + L * d), d, hd, by change 185 - (a + L * d) + L * d < 186; omega, ?_⟩
  intro t ht
  change t.val ≤ L at ht
  have hL : L ≤ 13 := by cases b <;> decide
  have ht' : L - t.val < 14 := by omega
  have hmul := Nat.mul_le_mul_right d ht
  have hsub := hm ⟨L - t.val, ht'⟩ (by change L - t.val ≤ L; omega)
  have heq : 185 - (a + (L - t.val) * d) = 185 - (a + L * d) + t.val * d := by
    rw [Nat.sub_mul]; omega
  simpa only [heq] using hsub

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
  if a + 13*(i+1) < 186 then Nat.shiftLeft (base i) (Nat.mul 5 a) else base 0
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
private def paint : St → List Nat → St
  | s, [] => s
  | s, p::ps => paint (ins s p) ps
private def clearBlue : St → List Nat → St
  | s, [] => s
  | s, p::ps => clearBlue (right s p) ps
private def initial : St := ⟨0, geom 5 186, high⟩
private def initialCase (rs bs : List Nat) := clearBlue (paint initial rs) bs

private def Red (c : Nat → Bool) (t : Nat) := t < 186 ∧ c t = true
private def Good (c : Nat → Bool) (m : Nat) := ∀ p t, Red c p → Red c t →
  p ≠ t → (ban m p).testBit (5*t) = false
private def Fits (c : Nat → Bool) (s : St) :=
  Good c s.m ∧ ∀ t, Red c t → s.a.testBit (5*t) = true
private def Closed (s : St) := ∀ c, ¬Goal c → Fits c s → False

private lemma triple {c : Nat → Bool} (hn : ¬Goal c) {u v w : Nat}
    (hu : Red c u) (hv : Red c v) (hw : Red c w)
    (he : u+w=2*v) (hne : u ≠ w) : False := by
  have mono {a b e : Nat} (ha : Red c a) (hb : Red c b) (hc : Red c e)
      (lt : a < e) (eq : a+e=2*b) : False := by
    apply hn
    refine ⟨true, a, b-a, by omega, ?_, ?_⟩
    · change a+2*(b-a)<186; have := hc.1; omega
    · intro t ht
      change t.val ≤ 2 at ht
      rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with h | h | h
      · simpa [h] using ha.2
      · simpa [h, show a+(b-a)=b by omega] using hb.2
      · simpa [h, show a+2*(b-a)=e by omega] using hc.2
  rcases lt_or_gt_of_ne hne with h | h
  · exact mono hu hv hw h he
  · exact mono hw hv hu h (by omega)

private lemma tag_good {c p : _} (hn : ¬Goal c) (hp : Red c p) : Good c (tag p) := by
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
private lemma fitsL {s : St} {c p} (hn : ¬Goal c) (f : Fits c s) (hp : Red c p) :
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
private lemma fitsIns {s : St} {c p} (hn : ¬Goal c) (f : Fits c s) (hp : Red c p) :
    Fits c (ins s p) := by
  simpa [ins, f.2 p hp] using fitsL hn f hp

private lemma bb {s : St} (p : Nat) (hl : Closed (left s p)) (hr : Closed (right s p)) :
    Closed s := by
  intro c hn hs
  by_cases hp : Red c p
  · exact hl c hn (fitsL hn hs hp)
  · exact hr c hn (fitsR hs hp)

private lemma bbit : ∀ i : Fin 14, ∀ t : Fin 14,
    (base i.val).testBit (5*(t.val*(i.val+1))) = true := by decide +kernel
private lemma hits {c : Nat → Bool} (hn : ¬Goal c) (code : Nat) :
    ∃ t, (layout code).testBit (5*t) = true ∧ Red c t := by
  have line (a i : Nat) (hb : a+13*(i+1)<186) :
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
      · exact bb _ (ih _ (Bool.and_eq_true_iff.mp ok).1) (ih _ (Bool.and_eq_true_iff.mp ok).2)

private def R (a k : Nat) : Nat := geom 5 k <<< (5 * a)
private lemma k0 {s} (ok : check 0 70 s = true := by decide +kernel) : Closed s := checked 0 70 s ok
private lemma k1 {s} (a : Nat) (ok : check (R a 53) 70 s = true := by decide +kernel) : Closed s := checked (R a 53) 70 s ok
private lemma k2 {s} (a : Nat) (ok : check (R a 29) 70 s = true := by decide +kernel) : Closed s := checked (R a 29) 70 s ok
private lemma k3 {s} (ok : check (R 154 32) 70 s = true := by decide +kernel) : Closed s := checked (R 154 32) 70 s ok
private lemma k4 {s} (ok : check (R 166 20) 70 s = true := by decide +kernel) : Closed s := checked (R 166 20) 70 s ok

private lemma initialFits (c : Nat → Bool) : Fits c initial := by
  constructor
  · intro p t _ _ _; simp [initial, ban]
  · intro t ht
    have tested : ∀ i : Fin 186, initial.a.testBit (5*i.val) = true := by decide +kernel
    exact tested ⟨t, ht.1⟩
private lemma paintFits {c : Nat → Bool} (hn : ¬Goal c) (rs : List Nat) (s : St)
    (f : Fits c s) (red : ∀ p ∈ rs, Red c p) : Fits c (paint s rs) := by
  induction rs generalizing s with
  | nil => exact f
  | cons p ps ih =>
    apply ih
    · exact fitsIns hn f (red p (by simp))
    · intro q hq; exact red q (by simp [hq])
private lemma clearFits {c : Nat → Bool} (bs : List Nat) (s : St)
    (f : Fits c s) (blue : ∀ p ∈ bs, ¬Red c p) : Fits c (clearBlue s bs) := by
  induction bs generalizing s with
  | nil => exact f
  | cons p ps ih =>
    apply ih
    · exact fitsR f (blue p (by simp))
    · intro q hq; exact blue q (by simp [hq])

private def SClosed (P : (Nat → Bool) → Prop) (s : St) : Prop :=
  (∀ c, P c → P (fun x => c (185 - x))) →
  (∀ c, ¬Goal c → P c → Fits c s) →
  ∀ c, ¬Goal c → P c → False

private lemma L {P s} (h : Closed s) : SClosed P s :=
  fun _ hfits c hn hp => h c hn (hfits c hn hp)

private abbrev Ptt (P : (Nat → Bool) → Prop) (u : Nat) (c : Nat → Bool) : Prop :=
  P c ∧ c u = true ∧ c (185 - u) = true
private abbrev Pff (P : (Nat → Bool) → Prop) (u : Nat) (c : Nat → Bool) : Prop :=
  P c ∧ c u = false ∧ c (185 - u) = false
private def ins2 (s : St) (u : Nat) : St := ins (ins s u) (185 - u)
private def right2 (s : St) (u : Nat) : St := right (right s u) (185 - u)
private def tf (s : St) (u : Nat) : St := right (ins s u) (185 - u)

private lemma sb {P s} (u : Nat)
    (htt : SClosed (Ptt P u) (ins2 s u))
    (hff : SClosed (Pff P u) (right2 s u))
    (htf : Closed (tf s u))
    (hu : u < 186 := by decide) : SClosed P s := by
  intro hsym hfits c hn hp
  have hv : 185 - u < 186 := by omega
  have huv : 185 - (185 - u) = u := by omega
  cases hu1 : c u with
  | true =>
    cases hu2 : c (185 - u) with
    | true =>
      exact htt (fun c' ⟨h1, h2, h3⟩ => ⟨hsym c' h1, h3, by simpa only [huv] using h2⟩)
        (fun c' hn' ⟨h1, h2, h3⟩ => fitsIns hn' (fitsIns hn' (hfits c' hn' h1) ⟨hu, h2⟩) ⟨hv, h3⟩)
        c hn ⟨hp, hu1, hu2⟩
    | false =>
      exact htf c hn (fitsR (fitsIns hn (hfits c hn hp) ⟨hu, hu1⟩) (fun h => by simp [Red, hu2] at h))
  | false =>
    cases hu2 : c (185 - u) with
    | false =>
      exact hff (fun c' ⟨h1, h2, h3⟩ => ⟨hsym c' h1, h3, by simpa only [huv] using h2⟩)
        (fun c' hn' ⟨h1, h2, h3⟩ => fitsR (fitsR (hfits c' hn' h1) (fun h => by simp [Red, h2] at h)) (fun h => by simp [Red, h3] at h))
        c hn ⟨hp, hu1, hu2⟩
    | true =>
      let c' := fun x => c (185 - x)
      have hn' : ¬Goal c' := fun hg => hn (goal_reflect hg)
      have hp' : P c' := hsym c hp
      have h1' : c' u = true := hu2
      have h2' : c' (185 - u) = false := by simpa only [c', huv] using hu1
      exact htf c' hn' (fitsR (fitsIns hn' (hfits c' hn' hp') ⟨hu, h1'⟩) (fun h => by simp [Red, h2'] at h))

private def s0 : St := initialCase [91, 94] [92, 93]
private abbrev s41 : St := right2 s0 86
private abbrev s64 : St := right2 s41 84
private abbrev s75 : St := right2 s64 80
private abbrev s76 : St := ins2 s75 76
private abbrev s80 : St := right2 s75 76

set_option maxHeartbeats 0 in
private theorem t78 : Closed (right2 s76 70) :=
  (bb 133 (bb 52 (bb 67 (bb 46 (bb 31 k4 (bb 34 (k1 70) (bb 22 (bb 118 (k2 142) k0) (bb 7 (k2 142) k3)))) (bb 31 (bb 118 k3 k4) (bb 34 k0 (bb 22 (bb 118 (k2 142) (k1 82)) (bb 16 (bb 148 (k1 70) (k2 70)) k0))))) (bb 37 (bb 118 (k2 142) (bb 148 (k1 58) (bb 154 (k2 106) (bb 160 (k1 46) (k1 70))))) (bb 31 (bb 118 (bb 139 (k1 82) (k1 82)) (bb 148 (k1 82) (bb 154 (k1 58) (bb 160 (k1 46) (k2 82))))) (bb 25 (bb 118 (bb 139 (k1 82) (k1 82)) (bb 148 (k1 58) (bb 154 (k1 106) (bb 160 (k1 46) (bb 178 (bb 139 (k2 70) (bb 145 (k1 94) (k1 58))) k0))))) (bb 7 (bb 46 (bb 118 (k2 142) (bb 148 (k2 58) (bb 154 k0 (bb 160 (k1 46) (k1 58))))) (bb 40 (bb 118 (k1 94) (k1 58)) (bb 34 (bb 160 (k1 46) (bb 178 (bb 139 (k2 58) (k1 58)) k0)) (bb 22 (bb 118 (k2 142) (bb 148 (k1 82) (k2 82))) (bb 16 (bb 118 (bb 139 (k1 82) (k1 58)) (bb 148 k0 (bb 154 (k1 46) (bb 160 (k2 106) (bb 178 (bb 139 (k1 46) (k2 106)) k0))))) k0))))) k0))))) (bb 34 (bb 130 (bb 139 (bb 160 (k1 34) (bb 163 (k1 46) (k1 34))) (bb 145 (k1 46) (bb 160 (bb 67 (k2 94) (bb 37 (k1 82) (k1 46))) (k1 58)))) (bb 136 (bb 145 (k1 46) (bb 151 (k1 94) (bb 160 (bb 67 (k1 94) (bb 37 (k1 58) (k1 46))) (bb 166 (bb 67 (k2 94) (bb 37 (k1 82) (k1 46))) (k1 58))))) (bb 160 (bb 67 (k1 70) (bb 37 (k1 46) (bb 31 (k1 46) (bb 25 (k1 58) (bb 13 (k1 70) (k2 106)))))) (bb 166 (bb 67 (k1 70) (bb 37 (k1 94) (bb 31 (k2 58) (bb 25 (k1 34) (k1 70))))) (bb 178 (bb 139 (bb 67 (k1 70) (bb 37 (k1 58) (k1 58))) (bb 145 (bb 67 (k1 82) (k1 58)) (bb 151 (k1 58) (bb 163 (bb 67 (k2 106) (k1 70)) (bb 169 (bb 67 (k1 82) (bb 37 (k2 106) (k1 58))) k0))))) k0))))) (bb 25 (bb 64 (bb 130 (bb 139 (k1 46) (k1 82)) (bb 136 (k1 46) (bb 148 (k1 58) (bb 160 (k1 106) (bb 166 (k2 106) (k2 106)))))) (bb 46 (k1 34) (bb 37 (bb 148 (k1 82) (bb 154 (k1 82) (bb 160 (k1 46) (bb 166 (k1 34) (k2 106))))) (bb 40 (bb 118 (bb 139 (k1 82) (k1 82)) (bb 130 (bb 139 (k2 94) (k1 106)) (bb 136 (bb 145 (k1 70) (k1 58)) (bb 154 (k1 58) (k1 58))))) k0)))) (bb 16 (bb 67 (bb 37 (bb 130 (bb 139 (k1 70) (k1 34)) (bb 148 (k1 82) (k1 70))) (bb 31 (bb 130 (bb 139 (k1 94) (k1 94)) (bb 148 (k1 94) (k1 82))) (bb 28 (bb 130 (k2 142) (k1 70)) (k2 58)))) (bb 64 (bb 31 (bb 130 (k2 142) k0) (bb 28 (bb 13 (k2 106) (bb 7 (bb 130 (k2 142) (k1 46)) k0)) (bb 22 (bb 13 (k1 58) k0) k0))) (bb 37 (bb 139 (bb 148 (k2 70) (bb 154 (k1 70) (bb 160 (k1 46) k4))) (bb 148 (k2 70) (bb 154 (k1 58) (bb 160 (k1 70) (bb 163 (k2 106) (k1 70)))))) (bb 40 (bb 31 (bb 118 k3 (bb 130 (bb 139 k0 (k1 58)) (k1 58))) (bb 13 (bb 118 (k2 82) (bb 130 (k2 106) (k1 34))) (bb 7 (bb 118 (k2 82) (bb 130 (k1 58) (k1 58))) k0))) k0)))) (bb 7 (bb 67 (bb 46 (bb 139 (bb 148 (k2 58) k4) (bb 148 (k1 70) (bb 154 (k1 34) (bb 160 (k2 58) (bb 163 (k2 106) (k1 70)))))) (bb 31 k0 (bb 28 (bb 148 (k1 58) (bb 163 (k2 106) (k1 58))) (k2 142)))) (bb 64 (bb 46 (bb 130 k3 (k1 58)) (bb 40 (bb 130 (k2 70) (k2 142)) (bb 31 (bb 148 (k2 58) (k1 58)) (bb 28 (bb 130 k3 (bb 136 (k1 58) (bb 148 (k2 70) (k1 70)))) (bb 22 (bb 136 k0 (bb 148 (k2 70) (k2 106))) k0))))) (bb 46 (k1 34) (bb 37 (bb 148 (k1 46) (bb 154 (k1 46) (bb 160 (k1 46) (bb 163 (k1 70) (bb 166 (k1 46) (bb 169 (k1 70) (k1 94))))))) (bb 40 (bb 151 (bb 118 (k1 58) (bb 136 (k1 82) (k1 58))) (bb 154 (k1 34) (bb 160 (k1 34) (bb 163 (k2 106) (k1 82))))) k0))))) k0))))) (bb 52 (bb 151 (bb 55 (bb 46 (bb 25 (k1 82) (bb 22 (k2 94) (bb 7 (k1 82) (k1 82)))) (bb 40 (k2 94) (bb 25 (bb 118 (k1 82) (bb 148 (k1 106) (k1 82))) (bb 22 (bb 118 (k1 94) (k1 94)) k0)))) (bb 49 (bb 40 (k1 70) (bb 34 (k1 106) (bb 25 (bb 118 (k1 106) (k1 70)) (bb 19 (bb 118 (k1 106) (k2 58)) (k1 58))))) (bb 25 (bb 118 (k1 58) (bb 148 (k1 58) (bb 154 (k1 106) (bb 160 (k1 46) (k1 58))))) (bb 19 (bb 118 (k1 58) (bb 148 (k1 58) (bb 154 (k1 106) (bb 160 (k1 58) (k1 58))))) (bb 7 (bb 46 (bb 118 (k2 82) (k1 58)) (bb 40 (k1 106) (bb 34 (k1 58) (bb 22 (bb 118 (k1 70) (bb 148 (k1 70) (k1 70))) (bb 16 (bb 118 (k1 46) (bb 148 (k1 94) (k1 46))) k0))))) k0))))) (bb 160 (bb 121 (bb 55 (bb 46 (k1 82) (k1 82)) (bb 49 (k2 82) (bb 37 (k2 70) (bb 25 (k2 94) (bb 19 (k1 46) (k1 46)))))) (bb 139 (k1 46) (bb 145 (bb 67 (k1 10) (bb 55 (k1 10) (bb 49 (bb 40 k0 (k2 106)) (bb 31 (k1 58) (k1 94))))) (bb 148 (bb 37 (k1 58) (bb 31 (k1 46) (bb 25 (k1 94) (bb 19 (k1 70) (k1 70))))) k0)))) (bb 169 (bb 118 (bb 121 (bb 154 (bb 55 (k1 82) (k1 10)) (bb 157 (bb 55 (k1 58) (k1 10)) (k1 34))) (bb 148 (bb 55 (k1 10) (bb 37 (k1 82) (bb 31 (k1 58) (k1 10)))) (bb 154 (bb 55 (bb 46 (k2 82) (k2 82)) (bb 37 (k2 82) (bb 31 (k2 82) (k1 82)))) (bb 157 (bb 55 (k1 82) (k1 10)) k0)))) (bb 121 (bb 154 (bb 55 (k1 82) (k1 10)) (bb 157 (bb 172 (k1 10) (bb 178 (bb 55 (k1 10) (k1 10)) k0)) (bb 163 (bb 37 (k2 106) (bb 7 (bb 172 (k2 58) (k1 58)) k0)) k0))) (bb 145 (bb 67 (bb 148 (k1 82) (bb 154 (k1 10) (bb 172 (k2 82) k0))) (bb 55 (bb 148 (k1 82) (bb 154 (k1 10) (bb 172 (k2 94) (k1 58)))) (bb 31 (bb 148 (k1 58) (k1 58)) (bb 25 (bb 148 (k1 106) (k1 58)) k0)))) (bb 148 (bb 37 (k2 94) (bb 31 (k1 58) (bb 25 (k1 106) (bb 22 (k1 46) (k1 70))))) k0)))) (bb 178 (bb 118 (bb 121 (bb 139 (bb 55 (k1 10) (k1 10)) (bb 154 (k1 10) (bb 157 (bb 37 (k1 70) (k1 10)) (k1 34)))) (bb 139 (bb 37 (k1 70) (bb 31 (k1 58) (bb 25 (k2 94) (bb 19 (k1 58) (k2 94))))) (bb 154 (k1 82) (bb 157 (bb 37 (k1 70) (bb 19 (k1 58) (k1 70))) k0)))) (bb 121 (bb 139 (bb 55 (k1 10) (k1 106)) (bb 145 (bb 55 (k1 82) (k1 58)) (bb 154 (bb 37 (k1 106) (k1 10)) (bb 157 (bb 55 (k1 10) (bb 49 (k2 106) (bb 37 (k1 70) (k1 10)))) (bb 163 (bb 49 (k2 106) (bb 37 (k1 34) (k1 58))) k0))))) (bb 139 (k1 82) (bb 145 (bb 31 (k1 58) (bb 34 (k1 58) (bb 25 (k2 94) (bb 19 (k1 70) (k1 58))))) (bb 148 (bb 37 (k1 70) (bb 31 (k1 34) (bb 25 (k1 58) (bb 19 (k1 70) (bb 22 (k1 34) (bb 16 (k1 58) (k2 58))))))) k0))))) k0)))) (bb 34 (bb 151 (bb 49 (bb 136 (k1 70) (k1 70)) (bb 25 (bb 136 (k1 94) (bb 160 (k1 58) (bb 166 (k1 58) (k1 58)))) (bb 19 (bb 136 (k1 94) (bb 160 (k2 58) (bb 166 (k2 58) (k1 58)))) (bb 13 (bb 136 (k1 58) (bb 160 (k1 70) (k2 94))) (bb 7 (bb 136 (k1 82) (bb 160 (k1 58) (bb 166 (k1 58) (k1 58)))) k0))))) (bb 160 (bb 121 (bb 49 (k1 82) (bb 37 (k1 82) (bb 25 (k2 82) (k1 46)))) (bb 130 (k1 94) (bb 136 (k1 94) (bb 139 (bb 67 (k1 70) (bb 37 (k1 58) (bb 31 (k1 58) (bb 25 (k1 82) (k2 58))))) (bb 145 (bb 67 (k1 58) (bb 49 (k2 106) (bb 31 (k2 58) (bb 25 (k1 34) (k1 46))))) k0))))) k0)) (bb 25 (bb 151 (bb 64 (bb 136 (k1 106) (bb 148 (k2 94) (bb 160 (k1 70) (k1 70)))) (bb 55 (k1 46) (bb 49 (k1 58) (bb 46 (bb 118 (k1 58) (bb 148 (k2 70) (bb 154 (k1 70) (bb 160 (k1 58) (k1 70))))) (bb 40 (bb 118 (k1 82) (bb 136 (k1 58) (bb 154 (k1 58) (bb 160 (k1 58) (k2 58))))) k0))))) k0) k0))))
set_option maxHeartbeats 0 in
private theorem t82 : Closed (right2 s80 72) :=
  (bb 90 (bb 95 (bb 79 (k1 58) (bb 81 (bb 102 (k1 58) (bb 103 (k1 106) (bb 104 (k2 58) (k1 58)))) (bb 82 (k1 70) (bb 83 (bb 102 (k2 58) (k2 106)) (bb 77 (bb 68 (bb 104 (k1 46) (bb 108 (k1 82) (k2 106))) (bb 56 (k2 106) (k1 106))) (k2 130)))))) (bb 103 (bb 104 (k2 118) (bb 107 (k1 106) (k1 70))) (bb 107 (bb 85 (bb 100 (k1 46) (bb 104 (k1 82) (bb 108 (bb 82 k0 (k2 34)) (k1 34)))) (bb 77 (bb 117 (bb 96 (k1 106) (k1 46)) (bb 121 (bb 87 (k1 70) (k1 46)) (bb 125 (k1 58) (bb 129 (bb 87 (k1 106) (bb 69 (k1 58) (k1 46))) (bb 133 (bb 87 (k1 46) (k1 34)) k0))))) (bb 69 (bb 117 (k2 82) (bb 121 (bb 79 (k2 94) (k2 82)) (k1 118))) (k1 46)))) (bb 111 (bb 104 (bb 85 (k1 70) (k1 94)) (bb 83 (bb 96 k0 (k1 70)) (k1 46))) (bb 115 (bb 104 (bb 85 (k1 82) (bb 81 (k1 58) (bb 77 (bb 121 (k1 58) (k2 94)) (k1 46)))) (bb 83 (k1 58) (bb 110 k0 (k1 58)))) (bb 117 (bb 83 (bb 96 (k1 46) (bb 102 k0 (bb 106 (k1 94) (k1 58)))) (bb 74 (k1 58) (bb 77 (bb 110 (k1 46) (bb 116 (k1 118) (bb 119 (bb 100 (k1 106) (k1 58)) k0))) (k1 82)))) (bb 119 (bb 104 (bb 106 (k2 82) (bb 108 (bb 121 k0 (k1 82)) (k1 106))) (bb 83 (bb 96 (k2 70) (k1 58)) (bb 110 (k1 94) (bb 74 (k1 70) (bb 77 (bb 100 (k1 94) (bb 102 (k1 58) (bb 106 (k1 58) (bb 108 (bb 96 (k1 94) (bb 68 (k1 94) (k1 46))) k0)))) k0))))) k0))))))) (bb 82 (bb 96 (bb 102 (k1 106) (bb 103 (bb 81 (k1 106) (k1 58)) (bb 104 (k1 70) (k1 58)))) (bb 98 (bb 87 (bb 85 (k2 118) (k1 70)) (bb 81 (k1 58) (bb 75 (k1 58) (bb 78 (k1 46) (bb 69 (bb 108 (bb 107 (k1 94) (k1 118)) (k1 118)) k0))))) (bb 102 (bb 68 (bb 89 (k1 94) (bb 77 (k1 46) (k2 94))) (bb 64 (bb 104 (k1 58) (bb 108 (k1 46) (k1 34))) (bb 56 (k1 70) (bb 60 (k1 58) (k1 82))))) (bb 103 (bb 104 (bb 87 (k1 58) (k1 58)) (bb 108 (bb 68 (k1 118) (bb 64 (k1 82) (k1 70))) (bb 116 (bb 68 (k1 94) (bb 64 (bb 133 (bb 52 (bb 43 (k1 34) (k1 10)) (k1 34)) (bb 52 (bb 121 k0 (bb 127 (k1 70) (k2 142))) (k1 34))) (k1 70))) (k1 34)))) (bb 104 (bb 87 (k1 70) (bb 81 (k1 46) (bb 108 (bb 75 (k1 58) (bb 69 (k1 58) (k2 58))) (k2 70)))) (bb 107 (bb 87 (k1 82) (bb 78 (k1 70) (bb 69 (bb 108 (bb 68 (k2 118) (k1 58)) (k1 82)) (k1 70)))) (bb 108 (bb 111 (k1 58) (bb 115 (bb 89 (k1 58) (bb 83 (k1 58) (k1 58))) (bb 117 (bb 89 (k1 58) (bb 83 (k2 70) (k1 58))) (k1 58)))) k0))))))) (bb 74 (bb 95 (bb 102 (bb 100 (k2 70) (k1 70)) (bb 81 (bb 111 (k1 34) (k1 58)) (k2 94))) (bb 103 (bb 87 (bb 98 (k2 94) (bb 104 (k2 58) (k1 82))) (bb 81 (bb 96 (k2 58) (k1 70)) (bb 83 (k1 82) (bb 75 (k1 58) (bb 77 (k1 82) (k1 106)))))) (bb 107 (bb 96 (bb 87 (k1 82) (bb 79 (k1 70) (bb 83 (k1 106) (k2 70)))) (bb 87 (bb 104 (k1 82) (k2 70)) (bb 102 (bb 100 (k2 82) (k1 70)) (bb 78 (k1 58) (k1 34))))) (bb 111 (bb 96 (k1 70) (bb 98 (k1 58) (bb 100 (k1 94) (bb 102 (k1 58) (k2 142))))) (bb 115 (bb 102 (bb 104 (k1 58) (k1 58)) (bb 104 (k2 58) (bb 106 (k1 82) (k1 46)))) (bb 117 (bb 102 (bb 106 (k1 82) (bb 112 (k1 82) (bb 116 (bb 96 (k2 94) (bb 100 (k1 94) (k1 82))) k0))) (bb 106 (bb 96 (k1 70) (k2 58)) (bb 110 (bb 96 (k1 46) (k2 58)) (bb 112 (bb 98 (bb 87 (k1 58) (k1 58)) (k2 94)) k0)))) (bb 119 (bb 102 (bb 104 (k1 118) (bb 106 (k2 70) (bb 112 (k1 58) (k1 58)))) (bb 104 (k1 82) (k2 94))) k0))))))) (bb 78 (bb 95 (bb 100 (bb 85 (k1 106) (bb 81 (k1 94) (bb 73 (k1 70) (bb 77 (bb 102 (k1 58) (bb 103 (k1 106) (k1 58))) (k1 58))))) (bb 108 (bb 68 (bb 85 (k1 58) (bb 89 (k1 34) (k1 34))) (bb 64 (bb 98 (k1 58) (k1 82)) (bb 56 (bb 98 (k1 106) (bb 116 (k1 46) (k1 58))) (bb 60 (k1 70) (bb 52 (bb 98 (k1 94) (k1 118)) k0))))) (bb 68 (k1 46) (bb 64 (bb 116 (bb 98 (k1 34) (bb 102 (k1 46) (k1 82))) (k1 106)) (k1 46))))) (bb 98 (bb 103 (bb 100 (k1 70) (k1 70)) (bb 107 (bb 100 (k1 70) (k1 82)) (bb 111 (bb 89 (k1 94) (k1 70)) (bb 115 (bb 100 (k1 70) (bb 106 (k1 94) (k2 34))) (bb 117 (bb 100 (k1 46) (bb 106 (k1 46) (bb 108 (k2 94) (k2 58)))) (k2 58)))))) (bb 89 (bb 102 (bb 103 (k1 70) (bb 107 (k2 82) (bb 111 (k1 106) (bb 117 (k1 106) (k1 46))))) (bb 103 (k1 58) (bb 106 (bb 107 (k1 46) (bb 111 (k1 58) (k1 58))) (bb 107 (bb 85 (k2 94) (k1 46)) (bb 108 (bb 112 (k1 46) (bb 77 (k1 58) (k1 46))) k0))))) (bb 107 (bb 83 (bb 85 (k1 106) (k1 82)) (bb 77 (bb 100 (bb 116 (k2 130) (k1 46)) (bb 85 (k1 58) (k1 70))) (bb 68 (bb 85 (k1 94) (k1 34)) (k1 46)))) (bb 83 (bb 116 (bb 100 (k1 58) (bb 102 (k1 58) (k1 58))) (bb 119 (k1 58) k0)) (bb 77 (bb 116 (bb 103 (bb 96 (k1 94) (bb 100 (k1 34) (k1 34))) (bb 115 (k2 58) (bb 117 (k2 106) (k1 58)))) (bb 119 (bb 100 (k1 46) (k1 106)) k0)) k0)))))) (bb 68 (bb 79 (bb 95 (k1 82) (bb 107 (bb 96 (k2 94) (bb 87 (k1 46) (k1 94))) (bb 111 (k1 82) (bb 115 (k1 94) (bb 117 (k2 94) (k1 70)))))) (bb 83 (bb 96 (bb 73 (k1 46) (bb 77 (k1 70) (bb 69 (bb 103 (k1 82) (k2 34)) (k1 46)))) (bb 102 (bb 69 (k1 70) (k1 34)) (bb 69 (bb 108 (k1 46) (k1 46)) (k1 34)))) (bb 73 (bb 85 (bb 95 (k1 82) (bb 107 (k2 58) (bb 111 (k1 118) (k2 130)))) (bb 87 (bb 103 (k1 58) (bb 107 (bb 77 (k1 34) (k1 34)) (bb 111 (k1 34) (k1 106)))) (k2 106))) (bb 75 (bb 85 (bb 111 (k1 58) (bb 115 (k1 58) (bb 117 (k1 82) (k1 70)))) (bb 87 (k1 70) (bb 89 (bb 95 (k1 106) (bb 111 (k1 94) (bb 115 (k2 106) (bb 117 (k1 106) (k1 106))))) (bb 77 (bb 96 (k2 106) (bb 102 (bb 95 (k1 118) (k1 82)) (bb 108 (bb 117 (k1 106) (k1 118)) (k1 58)))) k0)))) (bb 77 (bb 96 (bb 103 (k1 58) (bb 107 (k1 46) (bb 117 (k1 94) (k1 70)))) (bb 87 (bb 103 (k1 106) (bb 107 (k1 58) (bb 115 (k1 70) (k1 58)))) (bb 69 (bb 102 (bb 64 (k1 94) (k1 46)) (bb 108 (bb 95 (k1 46) (k1 46)) k0)) (bb 66 (bb 102 (k2 94) (k1 46)) k0)))) (k1 82)))))) (bb 70 (bb 96 (bb 89 (k2 106) (bb 77 (bb 103 (bb 104 (k1 118) (k1 34)) (bb 107 (k1 94) (k1 82))) (k1 70))) (bb 100 (bb 79 (bb 56 (k1 70) (k2 70)) (bb 81 (bb 95 (k1 70) (bb 103 (k1 70) (k1 70))) (bb 83 (k1 106) (bb 73 (k1 106) (bb 75 (k1 94) (k1 82)))))) (bb 104 (bb 102 (bb 107 (k1 82) (bb 108 (k2 106) (k1 118))) (bb 81 (bb 108 (k1 70) (k1 58)) (bb 108 (k1 46) (k1 58)))) (bb 108 (bb 64 (bb 85 (k1 58) (bb 87 (k1 106) (bb 81 (k1 106) (k1 58)))) (bb 56 (bb 87 (k2 70) (bb 81 (k1 82) (bb 69 (k2 82) (k1 106)))) (bb 60 (k1 58) (bb 52 (bb 120 (k1 58) (bb 128 (bb 48 (k2 70) (k1 46)) (k1 46))) k0)))) (bb 64 (bb 116 (bb 98 (k1 70) (bb 102 (k1 70) (k1 70))) (k1 70)) (bb 60 (bb 116 (bb 98 (k1 46) (k1 58)) k0) k0)))))) (bb 66 (bb 96 (bb 79 (bb 107 (k1 82) (k1 82)) (bb 73 (k1 94) (bb 75 (k1 94) (bb 77 (bb 103 (k1 58) (k2 58)) (k1 106))))) (bb 100 (bb 79 (k1 46) (bb 81 (bb 73 (k1 94) (bb 75 (k1 58) (bb 77 (k1 106) (k1 46)))) (bb 73 (k1 46) (bb 75 (k1 58) (bb 77 (bb 87 (k1 46) (bb 102 (k2 58) (bb 108 (bb 95 (k1 106) (k1 46)) k0))) (k1 106)))))) (bb 104 (bb 87 (k1 70) (bb 102 (k1 58) (bb 81 (k1 70) (bb 108 (bb 79 (k1 106) (bb 83 (k1 58) (k1 46))) (k1 82))))) (bb 108 (bb 64 (bb 85 (k1 58) (bb 81 (k1 46) (k1 46))) (bb 56 (bb 85 (k1 70) (bb 79 (k1 70) (bb 81 (k1 34) (bb 83 (k1 58) (k1 34))))) (bb 60 (bb 98 (k1 34) (bb 110 (k1 82) (k1 58))) (bb 52 (bb 98 (k1 70) (bb 110 (bb 79 (k1 82) (k1 46)) (k1 58))) k0)))) (bb 112 (bb 64 (k1 34) (bb 56 (k2 70) (k1 82))) (k1 70)))))) k0)))))))
set_option maxHeartbeats 0 in
private theorem t84 : Closed (tf s75 76) :=
  (bb 89 (bb 96 (bb 100 (bb 107 (k2 94) (bb 108 (k2 70) (k1 58))) (bb 104 (k1 70) (bb 107 (k1 70) (bb 108 (k1 106) (bb 110 (bb 111 (k1 58) (bb 113 (k1 82) (k1 58))) k0))))) (bb 98 (bb 81 (bb 108 (k2 94) (k1 106)) (bb 108 (bb 75 (k1 58) (bb 78 (k1 94) (bb 69 (k2 82) (k1 70)))) (bb 111 (k1 58) (k2 106)))) (bb 100 (bb 81 (k1 106) (k1 58)) (bb 103 (bb 81 (bb 108 (k1 46) (bb 111 (k2 118) (bb 114 (k1 118) (k1 106)))) (k2 82)) (bb 104 (bb 81 (k1 58) (k1 46)) (bb 107 (bb 78 (k1 46) (k1 94)) (bb 108 (bb 95 (k1 34) (bb 111 (k1 82) (bb 113 (k1 58) (bb 115 k0 (bb 117 (k1 106) (k2 70)))))) k0))))))) (bb 81 (bb 95 (bb 98 (k1 58) (bb 100 (k2 82) (bb 102 (bb 103 (k1 94) (k1 58)) (bb 103 (bb 90 (k1 82) (k1 58)) (bb 104 (k1 118) (k1 58)))))) (bb 98 (bb 103 (k1 46) (bb 111 (bb 100 (k1 70) (k1 82)) (bb 113 (k1 106) (k1 82)))) (bb 104 (bb 103 (k1 70) (bb 111 (k2 94) (bb 113 (bb 83 (k2 142) (k1 46)) (k1 58)))) (bb 83 (bb 96 (k1 106) (bb 100 (k1 70) (bb 102 (k1 58) (bb 103 (k1 94) (k1 46))))) (bb 74 (bb 96 (k1 58) (k2 94)) (bb 77 (bb 110 (bb 96 (k1 46) (bb 100 (k1 106) (k1 46))) (bb 113 (k1 46) k0)) k0)))))) (bb 73 (bb 87 (bb 74 (k1 106) (bb 77 (k2 94) (k1 70))) (bb 90 (k1 46) (bb 83 (k1 34) (bb 77 (k1 70) (k1 82))))) (bb 77 (bb 96 (bb 103 (k1 94) (bb 107 (k1 106) (bb 113 (k1 94) (bb 117 (bb 108 (k2 58) (k2 58)) (k1 106))))) (bb 87 (bb 100 (k2 82) (bb 102 (k1 82) (bb 103 (k1 70) (bb 104 (k1 46) (bb 107 (k1 82) (k1 46)))))) (bb 90 (bb 100 (k1 58) (bb 102 (k1 118) (bb 107 (bb 108 (k1 46) (k1 46)) (k1 34)))) (bb 69 (bb 102 k0 (bb 108 (bb 117 (k1 46) (k2 118)) k0)) (bb 72 (k1 58) (bb 66 (bb 102 (k1 46) (bb 108 (bb 113 (k1 46) (bb 117 (k1 46) (k1 46))) k0)) k0)))))) (bb 69 (bb 117 (bb 95 (k1 46) (bb 98 (k2 58) (k2 82))) (bb 121 (bb 103 (bb 87 (k1 82) (bb 90 k0 (bb 82 (bb 133 (bb 37 k3 (k1 34)) (bb 52 (k1 34) k0)) (k1 34)))) (bb 107 (bb 87 (k1 94) (k1 70)) (k1 82))) (k1 58))) (bb 65 (bb 113 (bb 90 (k2 94) (k1 70)) (bb 121 (bb 90 (k1 106) (k1 94)) k0)) (bb 57 (bb 113 (bb 98 (k1 82) (bb 83 (k1 94) (bb 68 (k1 82) (k1 34)))) k0) k0)))))))
set_option maxHeartbeats 0 in
private theorem t85 : Closed (tf s64 80) :=
  (bb 96 (bb 100 (bb 103 (k1 70) (bb 107 (k1 70) (bb 110 (k1 58) (bb 111 (k1 94) (bb 113 (bb 114 (k1 58) (bb 117 (k1 70) (bb 123 (k1 58) (k1 58)))) (k1 58)))))) (bb 103 (bb 81 (bb 104 (k1 118) (bb 113 (k1 118) (k1 58))) (bb 73 (k1 70) (bb 77 (k2 58) (bb 61 (k1 46) (k2 58))))) (bb 104 (bb 107 (k1 94) (bb 109 (k1 82) (bb 111 (k2 94) (bb 113 (k2 70) (k2 118))))) (bb 106 (bb 107 (bb 90 (k2 94) (bb 78 (k1 58) (bb 72 (k1 70) (k1 58)))) (bb 109 (k1 106) (bb 111 (k2 58) (bb 113 (bb 114 (k1 106) (bb 117 (k2 58) (bb 123 (k2 58) (k2 58)))) (bb 115 (k1 94) (bb 117 (k1 106) (k1 70))))))) (bb 107 (bb 110 (k1 46) (bb 114 (k2 106) (bb 116 (bb 111 (k2 130) (bb 117 (k1 34) (k1 82))) (bb 122 (k1 58) (k1 94))))) (bb 109 (bb 110 (k1 82) (bb 114 (k1 106) (bb 116 (k1 106) (k2 106)))) (bb 110 (bb 111 (k1 70) (bb 113 (bb 114 (k2 70) (k1 70)) (bb 115 (k1 70) (bb 117 (bb 83 (k1 34) (k1 46)) (k2 58))))) k0))))))) (bb 90 (bb 95 (bb 103 (k1 58) (bb 104 (k1 34) (bb 106 (k1 82) (k1 58)))) (bb 103 (bb 81 (k1 58) (bb 73 (k1 58) (bb 61 (k1 70) (k1 58)))) (bb 104 (bb 107 (k2 106) (bb 109 (k1 70) (bb 111 (k1 82) (bb 113 (k2 58) k0)))) (bb 106 (bb 107 (k1 58) (bb 83 (k1 70) (bb 110 (k1 118) (bb 113 (k1 118) (bb 116 (k1 70) (k1 94)))))) (bb 107 (bb 77 (k1 94) (bb 61 (k1 94) (k1 46))) k0))))) (bb 81 (bb 111 (bb 95 (k1 106) (bb 98 (bb 100 (k1 70) (bb 104 (k1 70) (bb 112 (k2 94) (bb 120 (k1 58) (k1 70))))) (bb 100 (k2 94) (bb 103 (k1 58) (k1 70))))) (bb 114 (bb 95 (bb 98 (k1 106) (k2 70)) (bb 98 (bb 100 (k2 106) (k1 70)) (bb 100 (k1 58) (bb 103 (bb 117 (k1 94) (bb 122 (k1 10) (k1 34))) (k1 70))))) (bb 117 (bb 95 (k1 70) (bb 98 (bb 100 (k1 106) (bb 103 (k1 58) (bb 106 (k2 118) (k1 46)))) (bb 100 (k1 58) (bb 103 (k1 58) (k1 58))))) (bb 120 (bb 95 (k2 70) (bb 98 (k1 106) (bb 103 (k1 70) (k2 58)))) (bb 123 (bb 95 (k1 70) (bb 98 (k1 70) (bb 100 (k1 58) (k1 58)))) k0))))) (bb 75 (bb 111 (bb 89 (k2 70) (bb 109 (k1 58) (k1 70))) (bb 78 (bb 114 (k1 70) (k1 58)) (bb 114 (bb 95 (k1 106) (bb 98 (k1 70) (k1 70))) (bb 117 (bb 95 (k1 118) (bb 98 (k1 46) (k2 94))) k0)))) (bb 78 (bb 111 (bb 95 (k1 106) (bb 98 (k1 70) (bb 100 (k1 58) (bb 103 (k1 70) (bb 106 (k1 70) (bb 107 (bb 112 (k1 118) (k1 10)) k0)))))) (bb 114 (bb 95 (bb 100 (k2 106) (bb 103 (k1 46) (k2 118))) (bb 98 (k1 82) (bb 100 (k2 106) (bb 103 (k1 70) (bb 106 (k1 46) (bb 107 (bb 112 (k1 118) (bb 116 (k1 118) (k1 106))) k0)))))) (bb 117 (bb 63 (bb 83 (k2 106) (bb 118 (k2 106) (k1 46))) (bb 57 (bb 95 (k1 106) (bb 98 (k1 58) (bb 100 (k1 46) (k2 142)))) (bb 51 (bb 98 (k1 106) (bb 100 (k2 70) (k1 46))) (bb 45 (bb 120 (k1 58) (bb 48 (k2 70) (bb 30 (k1 58) (k1 10)))) (bb 33 (bb 120 (k1 70) (bb 129 (k1 58) (bb 138 (k1 34) (bb 48 (bb 147 (k1 58) (bb 165 (k1 106) (k1 46))) (k1 46))))) k0))))) (k1 46)))) (bb 72 (bb 111 (bb 85 (bb 95 (k1 106) (bb 100 (k2 130) (k1 46))) (bb 89 (k1 106) (bb 73 (bb 113 (k2 106) (bb 117 (k1 106) (k1 94))) (bb 61 (k1 34) (bb 65 (k1 46) (k1 82)))))) (bb 114 (bb 95 (k1 46) (bb 98 (k2 106) (bb 100 (k1 106) (bb 103 (k1 94) (bb 106 (k1 58) (k1 106)))))) k0)) k0))))))
set_option maxHeartbeats 0 in
private theorem t86 : Closed (tf s41 84) :=
  (bb 95 (bb 100 (bb 85 (k1 70) (bb 81 (k1 70) (bb 69 (k1 46) (k2 58)))) (bb 102 (bb 85 (k1 70) (bb 105 (bb 107 (k1 70) (k1 58)) (bb 81 (k1 58) (bb 69 (k2 70) (k1 70))))) (bb 103 (bb 108 (k2 106) (bb 110 (k1 94) (bb 114 (k1 70) (bb 116 (k2 70) (k1 94))))) (bb 105 (bb 79 (bb 81 (k2 58) (bb 69 (k1 70) (bb 61 k0 (k1 58)))) (bb 81 (k1 46) (bb 75 (bb 80 (k1 58) (k1 58)) (bb 67 (bb 69 k0 (bb 61 (k1 70) (bb 65 (k1 46) (k1 70)))) (bb 69 (k1 58) (bb 71 (k1 58) (k2 82))))))) (bb 107 (bb 85 (k1 94) (bb 69 (k1 46) (bb 65 (k1 106) k0))) (bb 108 (bb 85 (k1 46) (bb 81 (k1 58) (bb 109 (k1 70) (k1 46)))) (bb 109 (bb 90 (k1 70) (bb 111 (k2 94) (bb 114 (k1 58) (bb 117 k0 (bb 120 (k1 70) (k1 70)))))) k0))))))) (bb 80 (bb 96 (bb 107 (k1 70) (bb 67 (bb 110 (k1 82) (k2 106)) (bb 62 (k1 58) (k1 70)))) (bb 100 (bb 107 (k1 82) (bb 83 (k1 70) (bb 110 (k2 70) (bb 113 (k1 106) (k1 70))))) (bb 103 (bb 81 k0 (bb 73 (k2 106) (k1 58))) (bb 105 (bb 107 (k1 46) (bb 110 (bb 112 (k1 58) (k1 58)) (bb 113 (k1 94) (bb 122 (bb 73 (k1 46) (k1 58)) k0)))) (bb 106 (bb 85 (k1 94) (bb 81 (k1 58) (bb 109 (k1 46) (bb 113 (k1 46) (bb 73 (k1 82) (k1 82)))))) (bb 107 (bb 85 (k1 34) (bb 73 (k1 82) (k2 94))) k0)))))) (bb 83 (bb 96 (bb 100 (k1 106) (bb 102 (k1 118) (bb 103 (k1 58) (bb 106 (k1 46) (bb 107 (k1 94) (k1 46)))))) (bb 100 (bb 81 (k1 82) (k1 70)) (bb 102 (bb 107 (k1 118) (bb 116 (k2 70) (bb 119 (k2 70) (k1 70)))) (bb 103 (bb 107 (k2 70) (bb 117 (k1 70) (k1 58))) (bb 106 (bb 81 (k1 34) (bb 109 (k1 94) (k1 58))) (bb 107 (k1 58) (bb 108 (bb 110 (k2 70) (k1 70)) k0))))))) (bb 68 (bb 107 (bb 79 (k2 58) (bb 82 (bb 85 (k1 46) (k2 58)) (bb 73 (bb 85 (k1 46) (k1 82)) (bb 78 (k1 58) (bb 70 k0 (bb 71 (k2 34) (k2 70))))))) (bb 110 (bb 96 (k1 58) (bb 103 (k1 106) (bb 105 (bb 79 (k1 58) (k1 58)) (k1 106)))) (k1 58))) (bb 71 (bb 107 (bb 87 (k1 46) (bb 105 (bb 73 (k1 34) (k1 46)) (bb 69 (k1 82) (k1 46)))) (bb 110 (bb 96 (k1 46) (bb 100 (k1 46) (bb 103 (k1 34) (bb 105 (k1 46) (k1 34))))) (bb 113 (bb 96 (k1 58) (bb 100 (k1 46) (bb 103 (k1 94) (bb 105 (k1 46) (k1 46))))) k0))) (bb 65 (bb 107 (bb 79 (k1 46) (bb 73 (bb 102 (k1 46) (k1 94)) (bb 76 (k1 46) (bb 69 (k1 46) (k1 70))))) k0) k0))))))
set_option maxHeartbeats 0 in
private theorem t87 : Closed (tf s0 86) :=
  (bb 87 (bb 98 (bb 79 (k1 70) (bb 82 (k1 58) (bb 73 (k1 46) (k1 58)))) (bb 100 (bb 79 (k1 70) (bb 84 (k1 58) (bb 73 (k2 106) (k1 46)))) (bb 103 (bb 73 (k1 94) (bb 77 k0 (k1 58))) (bb 104 (bb 105 (bb 111 (k2 130) (bb 112 k0 (bb 113 (k1 58) (k2 118)))) (bb 109 (k1 70) (bb 113 (k1 58) (k1 70)))) (bb 105 (bb 107 (k1 70) (bb 110 (k1 106) (bb 113 (k1 46) (bb 122 (k2 70) (k1 58))))) (bb 106 (k1 58) (bb 107 (k1 82) (bb 108 (bb 110 (k1 82) (bb 113 (k1 58) (k1 94))) k0)))))))) (bb 84 (bb 95 (bb 100 (k1 82) (bb 101 (k1 46) (bb 103 (k1 58) (bb 105 (bb 79 (k1 58) (k1 58)) (bb 107 (k1 58) (bb 108 (k1 70) (k1 46))))))) (bb 100 (bb 105 (k1 46) (bb 108 (k1 58) (bb 111 (k1 46) (bb 117 (k1 70) (k1 46))))) (bb 101 (bb 106 (k2 106) (bb 110 (k1 106) (k1 82))) (bb 103 (bb 73 (k1 70) (k2 58)) (bb 105 (bb 79 (k1 34) (bb 73 (k1 46) (bb 75 (k1 46) (bb 69 (k1 46) (k1 58))))) (bb 106 (bb 109 (k1 70) (bb 113 (k1 94) (k2 70))) (bb 107 (k2 58) (k1 70)))))))) (bb 75 (bb 105 (bb 82 (bb 103 (k1 58) (k1 82)) (bb 72 (bb 103 (k1 70) (bb 108 (k1 58) (k1 58))) (bb 62 (bb 112 (k1 94) (k1 94)) (bb 57 (bb 112 (k1 34) (k1 94)) (bb 52 (k1 46) (k1 46)))))) (bb 108 (bb 95 (k2 106) (bb 103 (k1 70) (bb 109 (bb 98 (k1 70) (bb 89 (k2 106) (bb 104 (k1 82) (k1 58)))) (bb 111 (k1 82) (bb 115 (k2 58) (bb 117 (bb 89 (k2 106) (k1 46)) (bb 119 (bb 85 (k1 58) (k1 70)) k0))))))) (bb 111 (bb 95 (k1 70) (bb 98 (k1 82) (k1 46))) (bb 114 (bb 80 (k2 106) (k1 106)) (bb 117 (bb 95 (k1 46) (bb 98 (k2 106) (bb 100 (k1 46) (k2 106)))) k0))))) (bb 69 (bb 105 (bb 82 (bb 104 (k1 82) (k1 106)) (bb 72 (k1 58) (bb 62 (k1 106) (bb 57 (k1 58) (k1 58))))) (bb 108 (bb 95 (bb 85 (k1 46) (k1 46)) (bb 107 (bb 100 (k1 70) (k1 82)) (bb 109 (k1 46) (bb 111 (k1 82) (bb 115 (k1 46) (k1 94)))))) (bb 111 (bb 95 (k1 82) (bb 98 (k1 58) (bb 100 (k1 58) (k1 70)))) (k1 70)))) (bb 72 (bb 105 (bb 85 (bb 73 (k1 46) (bb 71 (k1 46) (k1 34))) (bb 73 (bb 95 (k1 46) (k1 46)) (bb 71 (bb 89 (k1 58) (k1 58)) (bb 61 (bb 89 (k1 46) (k1 46)) (bb 63 (bb 89 (k1 34) (k1 58)) (bb 65 (bb 68 (k1 82) (k1 82)) k0)))))) (bb 108 (bb 95 (bb 85 (k1 106) (bb 89 (k1 58) (k2 94))) (bb 85 (bb 104 (k1 58) (bb 107 (k1 46) (bb 113 (k1 94) (k1 34)))) (bb 115 (k2 94) (bb 70 (k2 130) (k1 46))))) (bb 111 (bb 85 (k1 58) (bb 73 (k2 118) (k2 106))) (bb 114 (bb 95 (k1 106) (bb 98 (k1 94) (bb 101 (k2 58) (k1 94)))) k0)))) (bb 63 (bb 105 (bb 79 (k1 46) (bb 80 (bb 73 (k1 58) (bb 76 (k1 46) (k1 46))) (bb 82 (k1 58) (bb 73 (k1 70) (bb 74 (k1 70) (k2 34)))))) (k1 46)) (bb 66 (bb 105 (bb 79 (bb 100 (k1 34) (k1 58)) (bb 82 (k1 58) (k1 46))) (bb 108 (bb 79 (k1 70) (bb 73 (k1 46) (bb 77 (k1 46) (k1 46)))) k0)) k0)))))))
set_option maxHeartbeats 0 in
private theorem root : SClosed (fun c => c 91 = true ∧ c 94 = true ∧ ∀ q, 91 < q → q < 94 → c q = false) s0 :=
  (sb 86 (sb 69 (sb 64 (sb 71 (L k0) (L k0) k0) (sb 68 (sb 62 (L k0) (L k0) k0) (sb 48 (L (k2 70)) (L (k1 70)) (k1 82)) (k1 94)) (k1 58)) (sb 66 (sb 68 (sb 75 (L k0) (L k0) k0) (sb 58 (L (k1 82)) (L (k1 34)) k0) k0) (sb 57 (sb 72 (L (k1 58)) (L (k1 58)) (k1 82)) (sb 72 (L (k1 58)) (L (bb 87 (k1 70) (bb 84 (k1 58) (bb 75 (k1 70) (k1 70))))) (k1 58)) (bb 98 (k2 70) (bb 101 (k1 94) (bb 110 (k2 106) (k2 70))))) (bb 98 (k1 70) (bb 101 (k1 118) (bb 110 (k2 82) (bb 113 (k1 46) (k1 70)))))) (bb 98 (k2 106) (bb 101 (k1 58) (bb 110 (k2 106) (k1 58))))) (sb 84 (sb 65 (sb 57 (sb 58 (L k0) (L (k1 82)) (k1 46)) (sb 72 (L k0) (L (k1 106)) (k1 46)) (k1 70)) (sb 59 (sb 68 (L (k1 70)) (L (k1 46)) (k1 58)) (sb 68 (L (bb 79 (k1 58) (bb 83 (k1 34) (bb 73 (k1 46) (k1 58))))) (L (bb 95 (bb 90 (k1 82) (bb 102 (k2 82) (k1 70))) (bb 80 (k1 106) (bb 83 (bb 90 (k1 94) (k1 94)) (bb 71 (bb 90 (k1 58) (bb 102 (k1 58) (bb 105 (k2 58) (k1 58)))) (bb 62 (bb 85 (k1 58) (k1 70)) k0)))))) (bb 90 (k1 70) (bb 102 (bb 107 (k1 58) (k2 58)) (bb 105 (k1 82) (k1 70))))) (bb 90 (k1 70) (bb 102 (k1 46) (bb 105 (k1 46) (bb 114 (k1 70) (k1 70)))))) (bb 90 (k1 70) (bb 102 (k1 58) (bb 105 (k1 70) (k1 106))))) (sb 80 (sb 78 (sb 61 (L (k2 142)) (L (k2 70)) (k1 94)) (sb 75 (L (bb 89 (k1 58) (bb 71 (k1 70) (bb 65 (k1 34) (k1 46))))) (L (bb 96 (bb 89 (k1 58) (bb 104 (k1 118) (bb 113 (bb 100 (k1 58) (bb 106 (k1 70) (bb 118 (k1 58) (bb 120 (k1 58) (k1 34))))) (bb 122 (bb 106 (k1 58) (bb 111 (k1 82) (k1 70))) k0)))) (bb 90 (bb 95 (bb 79 (k1 58) (bb 81 (k1 106) (bb 73 (k1 34) (k1 46)))) (bb 104 (k1 94) (bb 113 (k1 70) (bb 122 (bb 112 (k1 70) (bb 124 (k1 118) (k1 34))) k0)))) (bb 81 (bb 95 (k1 58) (bb 89 (k1 58) (bb 104 (k1 58) (bb 113 (k1 58) (k1 58))))) (bb 72 (bb 95 (bb 89 (k1 94) (k1 70)) (bb 89 (bb 85 (k1 58) (bb 79 (k1 58) (bb 67 (k1 34) (k1 106)))) (bb 104 (k1 58) (bb 113 (bb 74 k0 (k1 34)) (k1 58))))) (bb 63 (bb 95 (bb 89 (k1 82) (bb 73 (k1 106) (bb 61 (k1 34) (k2 118)))) (bb 89 (k1 46) (bb 104 (k1 46) (bb 113 (k1 82) (k1 46))))) k0)))))) (bb 95 (bb 106 (k1 58) (bb 109 (k1 106) (bb 111 (k2 106) (k2 118)))) (bb 89 (bb 104 (k1 94) (bb 122 (k1 58) (k2 58))) (bb 104 (k1 106) (bb 122 (bb 71 (k1 58) (bb 65 (k1 70) (k1 46))) k0))))) (bb 95 (k1 118) (bb 89 (k1 34) (bb 113 (bb 67 (k1 106) (k1 70)) (bb 122 (bb 71 (k1 58) (bb 59 (k1 46) (k1 46))) k0))))) (sb 76 (sb 70 (L (bb 55 (bb 28 (bb 130 (k1 106) (k1 58)) (bb 22 (k1 70) (bb 13 (bb 130 (k1 106) (bb 145 (k1 94) (k1 94))) k0))) (bb 19 (bb 52 (k1 70) (bb 40 (bb 130 (k1 94) (k1 94)) (bb 34 (bb 130 (k1 70) (bb 145 (k1 70) (k2 70))) (bb 28 (bb 130 (k1 46) (bb 145 (k1 58) (k2 58))) k0)))) (bb 13 (bb 40 (bb 130 (k1 46) (bb 166 (k2 94) (k1 94))) (bb 34 (bb 130 k4 (bb 166 (k1 70) (bb 172 (k1 70) (k2 142)))) (bb 28 (bb 130 (k1 46) (bb 166 (k1 94) (bb 172 (k2 94) (k2 142)))) k0))) (bb 7 (bb 130 (bb 40 (k1 94) (k1 70)) (bb 151 (bb 166 (k2 94) (k1 34)) (bb 157 (bb 166 (k1 70) (k1 34)) k0))) k0))))) (L t78) (bb 87 (k1 58) (bb 89 (k1 118) (bb 90 (k2 94) (bb 81 (k1 82) (k1 94)))))) (sb 72 (L (bb 85 (bb 100 (bb 104 (k1 94) (bb 74 (k2 94) (k1 46))) (bb 104 (bb 87 (k1 46) (bb 81 (k1 58) (bb 111 (k1 46) (k1 58)))) (bb 106 (k2 58) (bb 107 (k1 106) (k1 46))))) (bb 87 (bb 81 (k2 94) (bb 73 (k1 46) (bb 77 (bb 90 (k1 58) (k1 46)) (k1 94)))) (bb 79 (bb 98 (k1 94) (bb 100 (k1 58) (bb 104 (k1 58) (bb 106 (k1 46) (k1 94))))) (bb 81 (bb 98 (bb 100 (bb 74 (k1 106) (bb 77 (k1 118) (bb 65 (k1 118) (k1 58)))) (bb 104 (k2 118) (bb 108 (k2 94) (k1 94)))) (bb 100 (bb 104 (k1 118) (bb 74 (k2 118) (k1 46))) (bb 103 (k1 82) (bb 104 (k1 46) (k1 58))))) (bb 82 (bb 89 (k1 94) (bb 61 (k1 82) (k1 34))) (bb 77 (bb 117 (k1 82) (bb 123 (k1 58) (k1 94))) (bb 78 (bb 89 (k1 106) (bb 73 (k1 58) (k1 46))) k0)))))))) (L t82) (bb 95 (bb 85 (bb 100 (k1 58) (bb 102 (k1 82) (bb 104 (k1 70) (bb 106 (k1 46) (bb 107 (k1 58) (k1 46)))))) (bb 79 (bb 107 (k1 94) (bb 115 (k1 70) (bb 117 (k2 106) (bb 119 (k1 106) (k2 130))))) (bb 81 (bb 98 (bb 106 (k1 58) (bb 108 (k2 94) (bb 111 (k1 106) (k1 106)))) (bb 103 (k2 118) (bb 108 (bb 104 (k1 118) (k1 46)) (k1 70)))) (bb 82 (k1 106) (bb 75 (bb 89 (k2 106) (k1 58)) (bb 77 (bb 90 (k1 106) (bb 102 (bb 73 (k1 46) (bb 70 (k2 106) (bb 61 (k1 46) (k2 106)))) (bb 108 (bb 89 (k1 58) (bb 117 (k1 46) (k1 46))) (k1 94)))) (bb 78 (bb 89 (k1 46) (k1 106)) k0))))))) (bb 98 (bb 103 (bb 100 (k1 58) (k2 106)) (bb 107 (k1 94) (bb 111 (bb 100 (k1 118) (bb 104 (k1 58) (bb 108 (k1 70) (bb 112 (k1 46) (bb 120 (bb 74 (k1 46) (k1 58)) k0))))) (bb 115 (bb 100 (k1 82) (k1 70)) (bb 117 (bb 100 (k1 70) (bb 106 (k1 118) (k1 70))) (k1 70)))))) (bb 89 (bb 100 (bb 85 (k1 58) (bb 79 (k1 46) (k1 58))) (bb 102 (bb 103 (k1 46) (bb 107 (k1 70) (bb 111 (k1 118) (k1 46)))) (bb 103 (k2 106) (bb 104 (bb 107 (k1 106) (bb 111 (k1 46) (k1 58))) (bb 107 (k1 46) (bb 108 (bb 119 (k1 46) (k1 58)) k0)))))) (bb 104 (bb 103 (k2 106) (bb 107 (bb 85 (k1 94) (k1 106)) (bb 111 (bb 74 (k1 82) (bb 68 (k1 94) (k1 46))) (bb 115 (bb 85 (bb 108 (k1 46) (k1 58)) (bb 81 (k1 58) (bb 77 (k1 58) (k1 106)))) (bb 119 (bb 106 (k1 94) (bb 108 (k1 70) (k2 58))) k0))))) (bb 107 (bb 74 (bb 85 (k1 58) (bb 77 k0 (k1 46))) (bb 77 (bb 102 (bb 96 (k1 70) (bb 100 (k1 58) (k1 46))) (bb 130 (bb 46 (k1 118) (k1 46)) (k1 46))) (bb 68 (bb 85 (bb 87 (k1 34) (k1 106)) (k1 70)) (k1 46)))) (bb 77 (bb 119 (bb 100 (k2 82) (bb 102 (bb 103 (k1 94) (k1 46)) (bb 103 (k1 58) (bb 106 (k1 46) (k1 46))))) k0) k0))))))) t84) t85) t86) t87)

private lemma goalFromRoot : OMA.R_Green14_W_3_14_R1_H1_R1_H4_R1.H1 := by
  intro c h91 h94 gap
  by_contra hn
  refine root ?_ ?_ c hn ⟨h91, h94, gap⟩
  · intro c' ⟨h1, h2, h3⟩
    exact ⟨h2, h1, fun q l u => h3 (185 - q) (by omega) (by omega)⟩
  · intro c' hn' ⟨h1, h2, h3⟩
    apply clearFits
    · apply paintFits hn' _ _ (initialFits c')
      intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> exact ⟨by decide, ‹_›⟩
    · intro p hp ⟨_, hc⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;>
        exact Bool.false_ne_true ((h3 _ (by decide) (by decide)).symm.trans hc)

end OMA.GapThreeCenter

open OMA.GapThreeCenter in
theorem OMA.solution : OMA.R_Green14_W_3_14_R1_H1_R1_H4_R1.H1 := goalFromRoot
