import OMAReductions.R_Green14_W_3_14_R1_H1_R1_H3_R1

/-!
# First red after a long blue interval

A finite search on the 185 sites excludes every coloring with the stated
anchor and gap. Each available fourteen-term progression must contain a red
site. Selecting one excludes the third site of every red arithmetic triple
it would complete. Lean checks each remaining search subtree by reduction.

The bit-mask verifier follows @sprajs's gap-three certificate and
@anmolspace's progression masks (PRs #5642 and #9049). The underlying
van der Waerden number is due to Ahmed, Kullmann and Snevily.
-/
namespace OMA.LateFirstRed

private def Goal (N : Nat) (c : Nat → Bool) : Prop :=
  ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 13)*d < N ∧
    ∀ t : Fin 14, t.val ≤ (if b then 2 else 13) → c (a+t.val*d) = b

private def geom (step cnt : Nat) : Nat := ((1 <<< (step * cnt)) - 1) / ((1 <<< step) - 1)
private def sumAux (f : Nat → Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | k+1, acc => sumAux f k (acc ||| f k)

private def slots : Nat := sumAux (fun i => geom 5 (185 - 13 * (i + 1)) <<< (925 * i + 65 * (i + 1))) 14 0
private def high : Nat := slots <<< 4
private def cv : Nat := sumAux (fun i => geom (5 * (i + 1)) 14 <<< (925 * i)) 14 0
private def fm : Nat := slots * 31
private def bases : Nat := sumAux (fun i => geom (5 * (i + 1)) 14 <<< (1024 * i)) 14 0
private def lowbit (x : Nat) := Nat.xor x (Nat.land x (Nat.sub x 1))
private def index (x : Nat) := Nat.land 255 (Nat.shiftRight 0x623b5f149b3858b15c748f116731988aa935a84d55687aae1040590a427157638c82910e3a816426782e0041955348874eada619223204a7a51bb24a9630523ca065175b776a8dab6b130d5a853d290056511c071e993f1a6d6e5d2c54211d6024278986007f83b68e000c0b7ca13780697eb3b8618b9f23006f7509492b08150079033e9eb49234ac507d43456694847b444bb025aab533a35e901688021f9c702f202a01000fa46c00a2724c1806b7af46974728369305732d12004f009a3976009d0000 (Nat.mul 8 (Nat.mod (lowbit x) 197)))
private def lineCode (x : Nat) := Nat.land 16383 (Nat.shiftRight 0x4e690b40000000cc8299c0000000590b03c577000063f421c00066e147d935c000000000092f840f53854aa00020000000000492400013ac0000000000402800000020af094c0000000c500000d7200001f400511ae000000042e580f0000d59000000000009720000887000000090c8e210000000000000061a4000000068a44ec00047f800000014cd000063a35b40005821c5f0000000000194a0000000399c00084ec0000000000000062100015680001995c0000000c80000000160d0000c641849819349c00000006e9a2e40d7730c60800008963781c8c44c686e0000000000100000028140c300002821221264200f0001c6400006d000000000002c1e0000000000001e000152744600000001d220000000333647d00000000000000444c90404ec000000085000000005528104000000011f5504000000047800000000000242550e31b8c5a000000029b00001a0289170a0963000000028d4000026f03714c400013204b90000837000000000000000001432562c00005020fa00015d6000000000015540ca8000b1b80000000c41155000000009d600000008078000000000000020aa000199000008ff0000c3c000114f00004a0000029900000004744000626d073000000055c80000000000000194f0001ceb0000d09000153b00010d20000432000192c000000075780000000e9416564140af01a944100000001154000209163ac5681578000000000071e1069016800000034050000000000000021540000000000764105ab050000000000042d16030000000000000000000000000000a12c000820915e000000000004190000000076c000000000001f4000812c00015f24050000000000000000dc4a50bf4a441bf60780000e6c382000063840006474469a14189101042c6000112200024e100000000000000000000070f0cfa000000000000000000000a2a9caf426c000617ce4e0000c0075f04e10000e1c000000091e0000553c000903c0009000000191064900000000002c87000029e366a441621c0000002140000000002f82030000000821c6ad30b40000b900000424000000212c5731414423064e021c000000000048200000000000085c00000000000000000926c0000000000458c45500000000000ce1000000000018b9000000000000006744ab7420800000000000001545130e0190000000a118e0361680000002841000000000002350001d4a000000000011c7000000066f40000000000000028500011d6000000000008280000000000000002943160000a1c000000000000003618000120923f000094f20782265208000b140000726c93101b80005028127c06544600000000000da937d0000117cc0a000000025b4000224400054260f5452800000000009372c8c0000000000123a83c18a0c12c00065dc000098862600000001b1945a00008b9107800092bc00092950a500018a529d8dea00000000000000000034d000000060dd0780001c050000000570800008e85a405b646e2a14000000018b644dcfa29611950000000230c000000000000002a354600e1000000009380000000a0304d8a30153d56d00000000be00003654000000000050170460000000479400000010f500009180000d9f00000004849c46000000047a8d310000aad0000000753c000848996845c8000078000000000000000000000197c000000032328c8930e44600001c2000000017e5577000028f1960000000199a000000000005ef00014fa0000000000180a71686e40000000000198b4337400105188c385c6a81140000000000000001860000000000300500019c700000000000800000300a4050000144c000000026738fdd09635cacb539800063e80000001846b10400043e800064ee4fa00000000000000000250456040eb0000000000047300009e0243862b0000c19000118b52bc000000000022bec5f90a00000000000000000019ec32547302b7000000070dc00002099cc0002c4b0000000544c0000000e1263d4000000214500010e60000000373000024740000000000067c000000000000004960000000000000050a1032148800031cc0000000000000119f80140008528a4e000155e74b19540001c1900008e6000000000014a000009c200000008140000000000007bd4c8317c6cb03fc4b40001ce600000000000e49000000037f80003690000167c000000161267080000ac8000526c0000000000000000005f0000000145f00001b8000000000000c343ad46e2618000412dcf0000000000005ae51400000000000000143cb0a14d7160480509ec00000008730000000269000000000004938208000104114104d7000000000000003988ddb0000c690000000756400001e000090280000000000000114529c48be00000000000e3a000000000000fa000099f0000d0e485c0003a15909000061700000001af000021f4000000300f34ec40500018c30000423344c00048ac00013c000037440000b6987832a8000712dd720000c9b737181e00000000000000235c00000010190000000162c0001a1400048700000000000000208c0000a3f000243c000154000001220001c0027f8d2c0a2818100000000001c140000000000000075b411da25a4b4000000000008f000006b224898af00000003960000000289ba1e097c00000000000000000000081b8940000051800015f9566800070b40003a2a11300000000000c3200000000001d3600010d747be4b90000000a2d0000476c0000000000000000000f000030a0000000000025a24aa64394000000000403c0000001423000000009d800034d80000000000308c6ee00014640000000000000012a80001bcd1b8000102800010aa0000000000282800002e900024f00000000a0004370000000000070c00028be0000000000000000000000c0826c0000000000000000000001870000000288c000000006900000000cf500000002ac800000000000d200dc00001bd1a8c0001c590e12924e4451a503c03d400028e98aa000141e93ac00082d010e00020b9000015e36e193100008f583483391119cc820b40000000c8200008461c09d0e00020dca0280000000a7b0000000000066209600000000113012c06480a0000000000066cc00f000060d000000000000000001c7381f58dc00000b992598550280def1b041680bce11d0000000000000000000000ab400075506b70000000000000000000001a7800000006990000ad000000000002455c0f00000000000a17e464000213100020be00015a40001d63000092700024cd233489b00000c80000000b1e0cd739c54eb0002037000000014d80002208000721dd1d31555d1126c00000000000000000849d8b4470894a0000de500010f02b559867410c14383400012bc1b300000000000000000210e0000000000141900001630000000842400065b4000353c0000001c9102a94730000000000000000018ff00000002a3c00013340000000000052800035dd0910000dbd52f800000b400045dc0002a7ac0a00011360c6c98b0000096000000063980001be28a5620821212f8000c0519720000131000065300019360000000000059a0000e5d3a0000000028730000000000000083359ae000000046f4d4a2a64e7b0000352350000013e89ae07e408c00000000001ca500024190794000000000000000002885050916886419c45d1648984b0002c3700020a020f00001028d5400000d2006400050b48fa10b400000002c100000000d5c23000000000001cf5c104000601400011bac4640b400000000000000400000000057d000046cc00040de0d702d000080c81ae00028a03516c3200000000000000000048c0001d86a1540000000000000248c000183c632000000009ef0000000149c33e00000000001109000287d00015ae000100500000000000000708ec6962590ff42bc0000000000000107d0001c960000000000120d000044b00008aa0000000000098113fc0000b540000000000000000000000000118000000000000014b9000000010a00af000000042f800031e1ccd430c000c0b4000000000026cc0000002819362c5b3a19000016f55b80b2d940000000083980000001c0a346147846a4635605000000008320000d044191159000000007f80000000311000145591a4000658c5ea00024ff000049126f400050dc000000000000000000000000000000031f4000000000066040000244000217c000121c00000000000000000449c000a0b40000000000564000048c00000000000357821c0000000734800075020960000000000250e6690a0d491000084d912c000000000000000001d8b811800000015c70000000206400000000000000c8743218d200018f000000000000000000122600000000000000000000093980000bba85a7208000051400013d400057bc00000000004690000000081457a856d32440000000000176c9952550000830e832000000000000000000000073000083fc23f000000015c8c4b0000000802884bc0c89d10000563a33607372a80000002014208d441000000028acaa8000000093d400000008e100005a93759904325800025dc00000007070000334002800093209450002c05000000008aec2d56a40000000000000250900000000002c00576c172000000000018280000000853dd1300001950000000912c00090795e054c5c69521d4dc000000072f80000001586000000000001d600024730b7c0000000d8122324a0294c0000001c551438000000051d07a81770000000000058675a1595000000000000f0a01649100000000000a8a61f4a940000000000000000020e126e00008105c7d071c000000000000006d5b15480a00000000000ac1000000010f00001b68000000000032bc0001780cc30000000558e80f000095e000106e00015fe0000000b208000000028024b1235000000071040000001841b168000556400000004d2266987390dc00074c40000000cf0056405f000159f0000000000000072800000000000229400033fc00000018cd203c9cc0cbc19071400002564ceb38991686564000a078e2b151400017f8000000182d000000024d8000934800035a0d22000047800000000000055000191875dc0000000000000045a0000a80364116d000000055f1c320000000525ac2301cc878234800081a400000000001c440000000000b1cdcff0000000832066c6000000707800016e195e000340a0000000289800072e400000000002280d63819205f00009e500009f400000000000a5d328014fa0dc5c700000000000000a1a400000000000a50e8f41540000000000503c000000022100000000000913a30c0002b19186000119a73840000000e35000000023ac0000002823a21c0001976118917dd18000000004b09a9033400027a80000000630000000000000003118000608cd7c0000cbe61b8ce600006671708e3032e4000000000021a40000000023c078000000000000011f90000000000052c00000001564000000109600000000000000000025d56f454a0000000000000019d819a0000000512c0000001cd727e4000a2bcc1e0000343110400000008c800000000000000000000000000000b40000000085a667c0001758000000152c0000000b1f4000000149172d00000000000000000000000000000dc200000001a3c0005294000651460354880000000c37649c000000111d00012533371d450000000428119000000001b7c000276c00000014c3000086e45018be00001180000000408c000000000061424500000000000020d39da09b000248700014b4000000000000000000000237000007440000000000271c0500000000460400000000000000000000000036b800053c0000298800061900000c1d10e0000000000000000000320000000480c000000006983ad832092400017d0000b0f2423371dd2737e504600000003294000394c00009c40000000db3808c2a8000000084100280000000000202d0000000c0a105f0001d3b00015e50000005000050980f000005505400000000000288232d0000000151d407917c09130230000000815400000000000002c1953fc0008295536000000011904dc0000000a0f0a1730148b4000000000014f500000e60000000000000053480000000000703c93b000000000010dc2105c6e1a50cd2303c00000019a917300007606c6400015b3179400000000000000aa300000000000abc00000003474000816800000011f4000148c0002482000000014eca120000000 (Nat.mul 14 (Nat.mod (lowbit x) 2579)))
private def base (di : Nat) := Nat.land (Nat.sub (Nat.shiftLeft 1 1024) 1)
  (Nat.shiftRight bases (Nat.mul 1024 di))
private def layout (code : Nat) : Nat :=
  let a := Nat.div (Nat.land code 1023) 5
  let i := Nat.shiftRight code 10
  if a + 13*(i+1) < 185 then Nat.shiftLeft (base i) (Nat.mul 5 a) else base 0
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

private def Red (c : Nat → Bool) (t : Nat) := t < 185 ∧ c t = true
private def Good (c : Nat → Bool) (m : Nat) := ∀ p t, Red c p → Red c t →
  p ≠ t → (ban m p).testBit (5*t) = false
private def Fits (c : Nat → Bool) (s : St) :=
  Good c s.m ∧ ∀ t, Red c t → s.a.testBit (5*t) = true
private def Closed (s : St) := ∀ c, ¬Goal 185 c → Fits c s → False

private lemma triple {c : Nat → Bool} (hn : ¬Goal 185 c) {u v w : Nat}
    (hu : Red c u) (hv : Red c v) (hw : Red c w)
    (he : u+w=2*v) (hne : u ≠ w) : False := by
  have mono {a b e : Nat} (ha : Red c a) (hb : Red c b) (hc : Red c e)
      (lt : a < e) (eq : a+e=2*b) : False := by
    apply hn
    refine ⟨true, a, b-a, by omega, ?_, ?_⟩
    · change a+2*(b-a)<185; have := hc.1; omega
    · intro t ht
      change t.val ≤ 2 at ht
      rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with h | h | h
      · simpa [h] using ha.2
      · simpa [h, show a+(b-a)=b by omega] using hb.2
      · simpa [h, show a+2*(b-a)=e by omega] using hc.2
  rcases lt_or_gt_of_ne hne with h | h
  · exact mono hu hv hw h he
  · exact mono hw hv hu h (by omega)

private lemma tag_good {c p : _} (hn : ¬Goal 185 c) (hp : Red c p) : Good c (tag p) := by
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
private lemma fitsL {s : St} {c p} (hn : ¬Goal 185 c) (f : Fits c s) (hp : Red c p) :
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

private lemma b {s : St} (p : Nat) (hl : Closed (left s p)) (hr : Closed (right s p)) :
    Closed s := by
  intro c hn hs
  by_cases hp : Red c p
  · exact hl c hn (fitsL hn hs hp)
  · exact hr c hn (fitsR hs hp)

private lemma bbit : ∀ i : Fin 14, ∀ t : Fin 14,
    (base i.val).testBit (5*(t.val*(i.val+1))) = true := by decide +kernel
private lemma hits {c : Nat → Bool} (hn : ¬Goal 185 c) (code : Nat) :
    ∃ t, (layout code).testBit (5*t) = true ∧ Red c t := by
  have line (a i : Nat) (hb : a+13*(i+1)<185) :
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
private structure Rule where
  inner : Nat
  middle : Nat
  outer : Nat

private def pick (mask : Rule) (xs : Nat) :=
  let first := Nat.land mask.inner xs
  let second := Nat.land mask.middle xs
  let third := Nat.land mask.outer xs
  index (if Nat.beq first 0 then
    (if Nat.beq second 0 then (if Nat.beq third 0 then xs else third) else second)
    else first)

-- Once a progression has been chosen, a blue branch keeps that same
-- progression. Its remaining sites still include a red site, so the expensive
-- scan for a new progression is needed only after placing a red site.
private def run (mask : Rule) : Nat → St → Nat → Bool
  | 0, _, _ => false
  | n+1, s, xs =>
    if xs = 0 then true else
    let p := pick mask xs
    let l := left s p
    if xs = pt p then run mask n l (rest l) else
      run mask n l (rest l) && run mask n (right s p) (Nat.xor xs (Nat.land xs (pt p)))

private def check (mask : Rule) (fuel : Nat) (s : St) := run mask fuel s (rest s)

private lemma viable {c : Nat → Bool} (hn : ¬Goal 185 c) {s : St} (f : Fits c s) :
    ∃ t, (rest s).testBit (5*t) = true ∧ Red c t := by
  obtain ⟨t,hb,hr⟩ := hits hn (lineCode (seek s.u slots 16 (Nat.sub high (Nat.land (Nat.mul s.a cv) fm))))
  exact ⟨t,by simp [rest, f.2 t hr]; exact hb,hr⟩

private lemma run_sound (mask : Rule) (fuel : Nat) (s : St) (xs : Nat)
    (ok : run mask fuel s xs = true) (c : Nat → Bool) (hn : ¬Goal 185 c) (f : Fits c s)
    (live : ∃ t, xs.testBit (5*t) = true ∧ Red c t) : False := by
  induction fuel generalizing s xs with
  | zero => simp [run] at ok
  | succ n ih =>
    simp only [run] at ok
    obtain ⟨t,hbit,hr⟩ := live
    split at ok
    · rename_i hz
      simp [hz] at hbit
    · split at ok
      · rename_i he
        rw [he,ptbit] at hbit
        have ht : t = pick mask xs := by have := of_decide_eq_true hbit; omega
        have fit := fitsL hn f (ht ▸ hr)
        exact ih _ _ ok fit (viable hn fit)
      · obtain ⟨ol,orr⟩ := Bool.and_eq_true_iff.mp ok
        by_cases hp : Red c (pick mask xs)
        · have fit := fitsL hn f hp
          exact ih _ _ ol fit (viable hn fit)
        · apply ih _ _ orr (fitsR f hp)
          have hne : 5 * pick mask xs ≠ 5*t := by
            intro eq
            have : pick mask xs = t := by omega
            exact hp (this ▸ hr)
          exact ⟨t,by simp [Nat.testBit_xor,hbit,ptbit,hne],hr⟩

private lemma checked (mask : Rule) (fuel : Nat) (s : St) (ok : check mask fuel s = true) : Closed s :=
  fun c hn f => run_sound mask fuel s _ ok c hn f (viable hn f)

private def initial : St := ⟨0, geom 5 185, high⟩
private def insertKnown (s : St) (p : Nat) :=
  if s.a.testBit (5*p) then left s p else {s with a := 0}
private def paint : St → List Nat → St
  | s, [] => s
  | s, p::ps => paint (insertKnown s p) ps
private def clearBlue : St → List Nat → St
  | s, [] => s
  | s, p::ps => clearBlue (right s p) ps
private def initialCase (rs bs : List Nat) := clearBlue (paint initial rs) bs
private lemma initialFits (c : Nat → Bool) : Fits c initial := by
  constructor
  · intro p t _ _ _
    simp [initial,ban]
  · intro t ht
    have tested : ∀ i : Fin 185, initial.a.testBit (5*i.val) = true := by decide +kernel
    exact tested ⟨t,ht.1⟩
private lemma paintFits {c : Nat → Bool} (hn : ¬Goal 185 c) (rs : List Nat) (s : St)
    (f : Fits c s) (red : ∀ p ∈ rs, Red c p) : Fits c (paint s rs) := by
  induction rs generalizing s with
  | nil => exact f
  | cons p ps ih =>
    apply ih
    · have hp := red p (by simp)
      simpa [insertKnown,f.2 p hp] using fitsL hn f hp
    · intro q hq; exact red q (by simp [hq])
private lemma clearFits {c : Nat → Bool} (bs : List Nat) (s : St)
    (f : Fits c s) (blue : ∀ p ∈ bs, ¬Red c p) : Fits c (clearBlue s bs) := by
  induction bs generalizing s with
  | nil => exact f
  | cons p ps ih =>
    apply ih
    · exact fitsR f (blue p (by simp))
    · intro q hq; exact blue q (by simp [hq])
private theorem fromCase (rs bs : List Nat) (h : Closed (initialCase rs bs))
    {c : Nat → Bool} (hr : ∀ x ∈ rs, Red c x) (hb : ∀ x ∈ bs, ¬Red c x) : Goal 185 c := by
  by_contra hn
  exact h c hn (clearFits bs _ (paintFits hn rs _ (initialFits c) hr) hb)

private def rng (a k : Nat) : Nat := geom 5 k <<< (5 * a)
private def r3 (i : Nat) (w1 w2 : Bool) : Rule :=
  let o := 12 * i
  ⟨if w1 then rng (60 + o) 25 else rng (66 + o) 13,
   if w2 then rng (40 + o) 65 else rng (52 + o) 41,
   rng (24 + o) 97⟩

private def R0 : Rule := r3 2 false true
private def R1 : Rule := r3 2 true true
private def R2 : Rule := r3 1 true true
private def R3 : Rule := r3 3 false true
private def R4 : Rule := r3 1 false true
private def R5 : Rule := r3 0 false false
private def R6 : Rule := r3 3 false false
private def R7 : Rule := r3 0 true true
private def R8 : Rule := r3 0 true false
private def R9 : Rule := ⟨0, 0, 0⟩
private def R10 : Rule := r3 2 false false
private def R11 : Rule := r3 1 false false
private def R12 : Rule := r3 1 true false
private def R13 : Rule := r3 0 false true
private def R14 : Rule := r3 4 false false
private def R15 : Rule := r3 4 true false
private def R16 : Rule := r3 3 true true
private def R17 : Rule := r3 4 false true
private def R18 : Rule := r3 2 true false
private def R19 : Rule := r3 4 true true
private def R20 : Rule := ⟨rng 58 53, 0, 0⟩
private def R21 : Rule := ⟨rng 70 53, 0, 0⟩
private def R22 : Rule := ⟨rng 82 53, 0, 0⟩
private def R23 : Rule := r3 3 true false
private lemma k0 {s} (h : check R0 70 s = true := by decide +kernel) : Closed s := checked R0 70 s h
private lemma k1 {s} (h : check R1 70 s = true := by decide +kernel) : Closed s := checked R1 70 s h
private lemma k2 {s} (h : check R2 70 s = true := by decide +kernel) : Closed s := checked R2 70 s h
private lemma k3 {s} (h : check R3 70 s = true := by decide +kernel) : Closed s := checked R3 70 s h
private lemma k4 {s} (h : check R4 70 s = true := by decide +kernel) : Closed s := checked R4 70 s h
private lemma k5 {s} (h : check R5 70 s = true := by decide +kernel) : Closed s := checked R5 70 s h
private lemma k6 {s} (h : check R6 70 s = true := by decide +kernel) : Closed s := checked R6 70 s h
private lemma k7 {s} (h : check R7 70 s = true := by decide +kernel) : Closed s := checked R7 70 s h
private lemma k8 {s} (h : check R8 70 s = true := by decide +kernel) : Closed s := checked R8 70 s h
private lemma k9 {s} (h : check R9 70 s = true := by decide +kernel) : Closed s := checked R9 70 s h
private lemma ka {s} (h : check R10 70 s = true := by decide +kernel) : Closed s := checked R10 70 s h
private lemma kb {s} (h : check R11 70 s = true := by decide +kernel) : Closed s := checked R11 70 s h
private lemma kc {s} (h : check R12 70 s = true := by decide +kernel) : Closed s := checked R12 70 s h
private lemma kd {s} (h : check R13 70 s = true := by decide +kernel) : Closed s := checked R13 70 s h
private lemma ke {s} (h : check R14 70 s = true := by decide +kernel) : Closed s := checked R14 70 s h
private lemma kf {s} (h : check R15 70 s = true := by decide +kernel) : Closed s := checked R15 70 s h
private lemma kg {s} (h : check R16 70 s = true := by decide +kernel) : Closed s := checked R16 70 s h
private lemma kh {s} (h : check R17 70 s = true := by decide +kernel) : Closed s := checked R17 70 s h
private lemma ki {s} (h : check R18 70 s = true := by decide +kernel) : Closed s := checked R18 70 s h
private lemma kj {s} (h : check R19 70 s = true := by decide +kernel) : Closed s := checked R19 70 s h
private lemma kk {s} (h : check R20 70 s = true := by decide +kernel) : Closed s := checked R20 70 s h
private lemma kl {s} (h : check R21 70 s = true := by decide +kernel) : Closed s := checked R21 70 s h
private lemma km {s} (h : check R22 70 s = true := by decide +kernel) : Closed s := checked R22 70 s h
private lemma kn {s} (h : check R23 70 s = true := by decide +kernel) : Closed s := checked R23 70 s h
private lemma k (m : Rule) {s} (h : check m 70 s = true := by decide +kernel) : Closed s := checked m 70 s h

private def s0 := initialCase [91, 102] (List.range' 92 10)
private def s0r := right s0 88
private def s0rr := right s0r 84
private def s0rrr := right s0rr 86

set_option maxHeartbeats 0 in
private theorem t0 : Closed (left s0 88) :=
  (b 86 (b 69 (b 115 (b 104 k7 (b 110 ke (b 119 kh (b 122 kc k4)))) (b 105 (b 89 k4 ka) (b 111 k1 (b 109 (b 110 kd k4) (b 117 kk k2))))) (b 75 (b 103 k0 (b 105 k8 (b 109 (k ⟨rng 94 29, 0, 0⟩) (b 111 k1 k4)))) (b 60 (b 89 k2 (b 105 k0 (b 109 k0 (b 77 k1 k5)))) (b 66 (b 105 k4 k1) (b 78 k4 (b 72 (b 105 ke k1) kc)))))) (b 107 (b 77 (b 87 (b 109 k0 (b 121 k8 k5)) (b 81 k0 (b 90 ke (b 78 k4 (b 72 ki (b 60 (b 111 k0 (b 117 k2 k2)) k9)))))) (b 68 (b 79 k0 (b 81 (b 90 k1 (b 70 kd k1)) (b 82 k6 k0))) (b 71 (b 109 k2 k1) (b 89 (b 79 k5 (b 73 k6 (b 78 k5 (b 67 k0 (b 70 kd k0))))) (b 65 (b 105 k3 (b 81 (b 79 kj k0) ke)) (b 83 (b 105 k2 k4) ka)))))) (b 89 (b 105 (b 104 (b 79 kd k2) (b 128 (b 110 k5 (b 68 k0 k0)) (b 110 k5 (b 125 k8 k2)))) (b 111 (b 70 (b 104 kd (b 110 kf (b 119 k7 (b 122 k0 kd)))) (b 110 (b 73 k3 kc) (b 75 (b 104 kb (b 119 k0 k0)) k4))) (b 109 (b 110 k0 (b 75 (b 120 kb k0) (b 70 k5 kd))) (b 103 (b 106 k8 (b 108 k5 k1)) (b 119 (b 106 k7 (b 108 (k ⟨rng 70 29, 0, 0⟩) (b 110 k0 ke))) (b 117 (b 106 ke (b 108 kf (b 110 k4 ke))) k9)))))) (b 104 (b 109 (b 65 (b 115 k5 (b 119 k0 (b 123 k0 k1))) (b 83 k0 (b 77 kb (b 68 k2 k0)))) (b 115 (b 77 (b 81 ka (b 121 k7 kd)) (b 65 (b 105 kh (b 81 kd (b 73 k7 k3))) (b 83 k5 kb))) (b 111 (b 83 k4 (b 77 kh k4)) (b 105 (b 110 ke (b 112 ki k0)) (b 119 (b 108 k2 (b 110 kb kc)) k9))))) (b 83 (b 125 (b 106 ke (b 71 k0 (b 120 k3 (b 127 k3 (b 134 kl k0))))) (b 122 (b 81 kj kn) (b 110 (b 105 ki (b 109 kg k0)) (b 119 (b 81 k0 kg) k9)))) (b 110 (b 71 (b 117 kh (b 109 (b 77 k0 (b 69 k0 kc)) (b 121 k1 k6))) (b 77 (b 119 (b 125 ka (b 62 ka k2)) (b 103 k6 (b 109 k0 (b 111 k3 k5)))) (b 68 (b 109 k3 (b 105 k4 (b 81 k7 (b 117 k0 k5)))) k9))) (b 77 (b 119 (b 62 (b 90 k2 k7) (b 68 (b 87 k0 (b 73 k4 k0)) (b 56 (b 122 k7 k1) (b 50 k8 k7)))) k9) k9)))))))
set_option maxHeartbeats 0 in
private theorem t1 : Closed (left s0r 84) :=
  (b 110 (b 124 (b 109 k0 (b 103 (b 87 k5 (b 108 kj kj)) (b 119 kh (b 105 kb (b 107 kj (b 111 kh k3)))))) (b 112 (b 103 k0 (b 105 k5 (b 109 ke (b 115 kg ke)))) (b 64 (b 108 (b 89 kj kf) (b 116 kf (b 128 k2 kc))) (b 82 (b 89 k5 (b 74 k0 k4)) (b 76 (b 104 k3 (b 56 k3 k1)) (b 70 (b 130 (b 89 kf kc) (b 142 k0 (b 148 kj ka))) kb)))))) (b 89 (b 103 (b 70 k2 (b 85 k2 (b 105 kl k8))) (b 105 (b 83 (b 67 k0 k7) (b 78 (b 85 k5 (b 75 k0 kc)) (b 68 k2 (b 58 (b 118 k2 k2) (b 53 k2 k8))))) (b 111 (b 85 (b 73 kj (b 75 k3 k5)) (b 75 (b 125 k4 k6) (b 70 (b 125 k3 (b 130 k0 k3)) (b 65 k6 k7)))) (b 107 (b 85 k8 (b 70 kg kf)) (b 109 (b 108 kl (b 122 k3 (b 52 kh kd))) (b 119 (b 106 kd k2) (b 117 (b 106 kf (b 108 k1 (b 112 k6 ke))) k9))))))) (b 83 (b 105 (b 125 (b 106 kk k7) (b 116 k6 (b 86 k6 (b 104 k0 (b 107 k6 (b 122 (b 124 k3 k4) k9)))))) (b 81 (b 90 k4 (b 115 k4 (b 70 k0 ke))) (b 109 (b 69 ke k8) (b 73 (b 117 kk (b 125 k0 k0)) (b 117 (b 69 kb kl) k6))))) (b 104 (b 107 (b 86 k8 (b 74 ke (b 68 kg k1))) (b 105 (b 73 k3 (b 68 k0 k8)) (b 109 (b 85 k8 (b 71 k8 (b 57 k5 k1))) (b 119 (b 81 k5 k1) (b 111 k6 (b 115 (b 85 kk k0) k9)))))) (b 86 (b 125 (b 65 kc (b 73 (b 90 k0 k4) (b 69 kb k8))) (b 119 (b 109 k1 k2) (b 107 k0 (b 116 k0 (b 122 k1 k1))))) (b 107 (b 71 (b 85 k6 (b 105 k4 (b 109 k0 kg))) (b 74 (b 116 k2 (b 124 (b 85 kg kj) (b 128 kc kf))) (b 68 (b 105 k4 (b 81 k3 k4)) (b 65 (b 108 k6 (b 73 k0 k6)) k9)))) (b 74 (b 116 (b 103 k0 (b 105 k0 (b 111 km (b 115 kc k3)))) k9) k9)))))))
set_option maxHeartbeats 0 in
private theorem t2 : Closed (left s0rr 86) :=
  (b 109 (b 104 (b 83 k5 (b 108 kk (b 58 k7 k0))) (b 108 (b 89 ke (b 119 (b 77 k3 k0) k3)) (b 120 (b 112 kh (b 76 (k ⟨rng 94 29, 0, 0⟩) (b 68 k1 k1))) (b 112 (b 89 k6 (b 110 k3 (b 119 k1 (b 125 k1 kc)))) (b 124 (b 76 ka (b 68 k0 (b 72 (b 103 k0 k7) k9))) k1))))) (b 105 (b 104 (b 83 k4 (b 73 ke (b 63 (b 123 k1 ka) kk))) (b 116 (b 76 kg (b 68 ka (b 72 km (b 64 (b 87 k1 k1) k6)))) (b 76 k3 (b 112 (b 89 k1 (b 110 kg (b 125 kk k1))) (b 72 k6 k2))))) (b 103 (b 89 (b 78 kb kf) (b 85 (b 108 kk (b 112 k0 (b 76 kh k0))) (b 73 (b 117 k4 kj) (b 77 k1 k2)))) (b 107 (b 69 (b 104 k0 (b 108 kf (b 76 k2 k1))) (b 85 kg (b 89 k1 (b 73 k1 k0)))) (b 115 (b 125 (b 104 k5 (b 112 k6 (b 76 kb kc))) (b 119 kf (b 104 (b 85 (b 83 k8 kk) (b 73 k3 k3)) (b 110 kj (b 116 (b 85 k1 km) kh))))) (b 111 (b 69 (b 85 k2 (b 110 kh (b 75 k0 k8))) (b 89 (b 75 kg (b 78 k3 kc)) (b 73 (b 85 k2 (b 90 ke (b 110 kg kc))) (b 85 kb (b 77 k1 k6))))) (b 117 (b 112 (b 83 k8 k1) (b 106 kg (b 108 (b 121 k3 k3) (b 110 k5 (b 114 km (b 116 (b 121 kg (b 124 kb kc)) k9)))))) (b 119 (b 89 kf (b 77 (b 121 ke (b 125 k0 kg)) (b 73 (b 121 kj (b 125 kc kb)) k5))) k9))))))))
set_option maxHeartbeats 0 in
private theorem t3 : Closed (left s0rrr 74) :=
  (b 89 (b 60 (b 116 (b 73 ki (b 52 k7 k4)) (b 112 (b 73 kb (b 52 k7 k7)) k2)) (b 64 (b 112 ki (b 116 kl k2)) (b 68 (b 112 k0 (b 116 k0 (b 72 k2 (b 120 (b 103 k5 k2) k1)))) (b 72 (b 112 k8 (b 116 ke (b 120 k2 kb))) k4)))) (b 104 (b 105 (b 85 kg (b 127 ki (b 71 k4 (b 120 k3 (b 64 k1 k1))))) (b 109 (b 83 k0 (b 68 k0 (b 63 k4 (b 58 k1 k4)))) (b 115 (b 85 ka (b 81 k1 k3)) (b 107 (b 118 k3 k1) (b 111 kc (b 119 (b 110 ke k3) k9)))))) (b 83 (b 60 (b 116 (b 85 k6 k2) (b 107 k7 (b 110 kd (b 119 k3 (b 125 (b 112 kh k7) k9))))) (b 72 (b 125 (b 85 kd (b 81 k4 k4)) (b 107 kn (b 116 k1 kn))) (b 68 (b 112 k5 (b 76 kb (b 116 k7 (b 120 (b 107 k8 ka) k0)))) (b 76 k4 k8)))) (b 110 (b 68 (b 116 (b 87 k6 k1) (b 112 ki (b 76 kb (b 120 k1 (b 124 (b 82 kf (b 70 k5 k0)) k9))))) (b 76 (b 103 (b 112 k5 (b 116 kb k8)) (b 73 k5 kd)) (b 64 (b 112 ka (b 116 k3 k8)) (b 56 ki (b 60 (b 112 k1 k1) k9))))) (b 107 (b 76 (b 116 k1 (b 120 k2 kg)) (b 68 (b 116 k1 (b 72 ka (b 120 (b 103 k1 k6) k1))) (b 72 (b 116 k3 (b 120 k5 k4)) (b 64 (b 116 k1 ka) ka)))) (b 77 (b 116 (b 111 kh (b 103 k2 (b 115 (b 121 k7 k4) (b 117 k2 k1)))) (b 119 (b 112 (b 76 kd (b 68 ke k4)) (b 76 k7 (b 68 kh kc))) k9)) (b 116 (b 105 (b 60 k0 (b 76 k1 (b 68 (b 87 kn k7) (b 72 k8 kb)))) (b 117 (b 85 k3 kb) (b 115 (b 85 kk (b 81 k1 k1)) (b 103 (b 85 k3 k8) (b 111 kb (b 119 (b 81 k5 kc) k9)))))) k9)))))))
set_option maxHeartbeats 0 in
private theorem t4 : Closed (right s0rrr 74) :=
  (b 82 (b 68 (b 89 (b 129 (b 103 k6 (b 105 k2 k6)) (b 108 k6 (b 66 k1 (b 59 k5 k6)))) (b 77 (b 66 k7 (b 108 (b 90 ka k0) (b 115 k5 k1))) (b 107 (b 81 (b 104 ka (b 108 km k1)) (b 69 (b 105 ke (b 109 ki (b 117 kf k1))) (b 61 k6 k2))) (b 83 (b 105 kd (b 109 k0 k4)) (b 104 (b 119 (b 81 k8 k5) (b 105 (b 118 kd k0) (b 109 k0 k3))) (b 110 (b 105 kb (b 81 k0 (b 109 k6 k5))) k9)))))) (b 77 (b 76 kk (b 64 (b 104 k2 (b 108 k1 (b 112 kf kg))) (b 56 k5 (b 60 (b 108 kb k4) k0)))) (b 89 (b 72 (b 104 (b 105 k4 k3) (b 116 (b 108 kb (b 129 k1 k7)) (b 56 kb k0))) (b 60 (b 79 ke k1) (b 56 k4 (b 64 (b 81 km (b 78 kk k0)) (b 52 (k ⟨rng 70 29, 0, 0⟩) kb))))) (b 65 (b 83 (b 85 k2 (b 105 k5 k2)) (b 104 (b 108 (b 76 k2 k7) (b 63 (b 76 kd ka) kf)) k1)) (b 83 (b 69 (b 72 ka k4) (b 85 k2 k4)) (b 71 (b 104 (b 85 ke (b 105 k2 k0)) (b 107 k1 kk)) k9)))))) (b 76 (b 83 (b 66 (b 104 ki (b 110 k1 k5)) (b 81 (b 78 k4 k8) (b 63 (b 85 ka k2) (b 78 kk (b 72 (b 70 k9 (b 62 k4 k1)) k1))))) (b 110 (b 68 (b 90 k1 (b 66 ke k0)) (b 77 (b 103 k1 (b 108 (b 107 k6 k8) k1)) (b 71 (b 85 k3 kd) k1))) (b 77 (b 119 (b 90 kg (b 70 ki (b 65 k8 ka))) (b 104 (b 107 k9 (b 109 k7 (b 111 k5 kc))) (b 107 (b 108 k5 k1) (b 116 (b 103 k8 k5) k9)))) (b 104 (b 81 (b 68 k1 k8) (b 85 ka (b 87 k2 k2))) (b 107 (b 68 (b 87 k6 (b 90 k6 k1)) kg) k9))))) (b 90 (b 77 (b 72 (b 104 k8 (b 107 k6 (b 83 k5 k5))) (b 70 (b 68 k1 k4) (b 68 (b 106 ke ki) (b 62 k2 k2)))) (b 83 (b 70 (b 104 k1 kd) (b 68 (b 106 kj (b 58 kf k1)) (b 72 (b 104 kb (b 107 k0 (b 116 kd kd))) ka))) (b 104 (b 85 k1 (b 87 kb (b 79 kd k5))) (b 107 k5 k3)))) (b 78 (b 68 (b 110 (b 108 kb (b 112 kb k0)) (b 107 (b 108 kf (b 116 k1 (b 72 k0 (b 120 k1 k6)))) (b 89 (b 103 k8 (b 105 k5 (b 109 ke (b 111 kf km)))) (b 83 k5 k8)))) (b 89 (b 56 (b 108 ke (b 112 (b 110 k0 (b 116 k4 k1)) k4)) (b 60 (b 108 k3 (b 112 k0 ka)) (b 64 (b 62 kc (b 44 kd (b 38 k4 km))) (b 72 (b 85 k7 (b 105 kd k9)) k3)))) (b 83 (b 72 (b 107 k2 (b 116 k0 (b 119 k0 k2))) (b 56 k0 k1)) (b 77 (b 116 (b 72 ka (b 64 (b 62 k8 kd) k8)) (b 107 k4 (b 110 k0 (b 119 (b 72 k0 (b 64 kd kd)) k9)))) k7)))) k9))))

private def s1 := initialCase [91, 104] (List.range' 92 12)
private def s1l := left s1 82
private def s1r := right s1 82
private def s1rr := right s1r 90

set_option maxHeartbeats 0 in
private theorem t5 : Closed (left s1l 113) :=
  (b 81 (b 65 (b 68 (b 72 ka (b 63 ki k4)) (b 88 k4 (b 63 k5 (b 53 k5 kd)))) (b 89 ka (b 74 ka (b 77 k4 (b 68 (b 67 k6 (b 61 k0 (b 63 ka k0))) (b 62 (b 75 ka ki) k9)))))) (b 84 (b 65 (b 53 k1 (b 88 k4 (b 68 ka (b 63 k8 kd)))) (b 89 k8 (b 74 k4 (b 68 k2 (b 71 (b 85 k4 k8) k2))))) (b 87 (b 65 (b 88 kc (b 68 kc (b 63 kd k5))) (b 85 (b 75 ka (b 67 kk k6)) (b 57 k5 k5))) (b 90 (b 75 (b 80 k8 (b 77 ka kb)) (b 72 k7 (b 63 k0 (b 66 (b 79 kf kd) (b 57 k0 kd))))) (b 75 (b 114 (b 106 k1 (b 118 kc (b 121 k4 (b 127 (b 108 ke ki) k2)))) (b 105 (b 85 k2 (b 125 k0 k5)) (b 108 (b 86 k3 k6) kh))) (b 66 (b 105 (b 89 k6 (b 61 k4 k5)) (b 108 (b 110 ke kf) k7)) (b 72 (b 114 (b 74 k4 kf) (b 105 (b 86 k6 k7) (b 108 kj k3))) (b 63 (b 105 (b 108 ke (b 114 kh k2)) k9) k9))))))))
set_option maxHeartbeats 0 in
private theorem t6 : Closed (right s1l 113) :=
  (b 111 (b 83 (b 72 (b 85 kj (b 89 kd k4)) (b 90 k5 (b 69 (b 88 k4 (b 68 k4 (b 64 k8 k9))) kc))) (b 108 (b 109 (b 86 k7 (b 90 kg kc)) (b 89 kd (b 85 k3 (b 81 kc (b 77 k6 k3))))) (b 88 (b 89 k8 (b 105 k3 (b 81 k0 k2))) (b 68 (b 123 (b 89 k0 k0) (b 138 (b 90 kd (b 72 kb k5)) (b 128 (b 87 k0 (b 90 k4 k1)) (b 133 (b 90 k7 k2) k9)))) (b 63 (b 123 k2 (b 128 (b 86 ka (b 89 k2 kc)) k0)) (b 58 (b 123 k7 k1) k9)))))) (b 119 (b 108 (b 81 (b 77 kb (b 68 kg k7)) (b 85 (b 87 k5 kg) (b 109 kh (b 77 k5 k0)))) (b 90 (b 114 k3 (b 120 k3 (b 123 k1 k1))) (b 87 (b 114 k3 k3) (b 81 (b 114 k2 k3) ke)))) (b 105 (b 83 (b 63 (b 53 k2 (b 85 kh (b 89 kb (b 69 kd (b 65 kb kb))))) (b 69 (b 79 k5 (b 71 k5 kc)) (b 90 k8 (b 72 k7 k7)))) (b 123 (b 71 (b 89 k2 (b 125 k7 (b 131 kf (b 143 k4 k1)))) (b 89 (b 120 kf (b 64 kl kc)) (b 65 (b 125 k6 (b 131 ke (b 137 ke k8))) (b 53 k6 k7)))) (b 88 (b 65 (b 90 ke (b 84 ka (b 108 k1 (b 114 k5 kc)))) (b 89 k0 (b 107 kc (b 53 k3 k0)))) (b 108 (b 89 (b 115 k3 (b 116 ke k3)) (b 71 (b 107 kd (b 131 k4 (b 143 k2 ka))) (b 65 (b 107 k7 (b 131 kd k8)) (b 107 k6 k0)))) (b 118 (b 53 (b 84 k6 (b 114 k6 (b 120 k0 k8))) (b 48 (b 89 k3 (b 107 k5 k0)) (b 63 (b 114 kc (b 72 k1 k8)) (b 68 (b 84 k5 k8) k8)))) (b 68 (b 133 (b 107 k0 (b 109 k6 k6)) kg) (b 63 (b 133 (b 107 k0 (b 109 kf (b 110 k0 (b 114 kh k6)))) k9) k9))))))) (b 107 (b 129 (b 87 kb (b 90 k0 k2)) (b 108 (b 85 k8 (b 89 kg k6)) (b 114 k3 (b 120 (b 87 k7 (b 90 kf k6)) k9)))) (b 115 (b 90 (b 85 kb (b 81 k0 (b 109 k6 (b 77 k4 kd)))) (b 108 (b 81 k0 (b 85 k6 (b 89 k0 (b 109 kg k6)))) (b 81 (b 87 k5 (b 114 k0 (b 120 k0 k8))) (b 87 k1 (b 84 (b 114 k1 ka) kl))))) (b 109 (b 90 (b 123 (b 83 kc (b 77 k5 kd)) (b 108 k8 (b 120 k4 kh))) (b 87 (b 108 k3 (b 120 k1 ka)) (b 84 (b 108 kg (b 120 k8 k3)) (b 81 (b 108 kc k8) (b 108 (b 75 k6 (b 69 k5 (b 72 k6 k4))) k9))))) k9))))))
set_option maxHeartbeats 0 in
private theorem t7 : Closed (left s1r 90) :=
  (b 113 (b 77 (b 75 (b 39 k5 (b 74 k0 (b 49 k5 (b 54 k5 (b 44 k8 k5))))) (b 111 (b 106 k5 (b 121 ke (b 124 k8 (b 127 k1 k0)))) (b 87 (b 88 kd (b 106 k2 (b 112 kh k8))) (b 57 (b 81 k7 (b 129 kc k7)) (b 81 ka (b 123 (b 51 (b 112 k0 kf) (b 45 k2 kc)) k7)))))) (b 72 (b 65 (b 75 k8 k7) (b 85 (b 73 kd (b 75 k2 (b 71 kd kd))) (b 73 (b 86 k4 k4) (b 61 k8 k4)))) (b 107 (b 70 (b 68 ka ka) (b 74 (b 88 k3 ka) (b 68 k8 (b 71 k1 k4)))) (b 87 (b 68 (b 88 k7 k0) (b 73 (b 86 kb (b 74 k7 (b 71 kb (b 62 k4 ka)))) (b 74 (b 85 k7 (b 81 k7 k0)) (b 75 kb kb)))) (b 62 (b 132 (b 85 kc (b 86 k5 (b 88 ka (b 79 kd k0)))) (b 112 (b 105 kh (b 123 kg kf)) (b 127 (b 85 kc k2) k9))) (b 112 (b 52 (b 73 k7 k3) (b 57 k6 (b 47 k2 k7))) ka)))))) (b 109 (b 83 (b 107 k6 (b 112 kb (b 77 k1 (b 67 k3 k6)))) (b 88 (b 80 k1 (b 74 k1 (b 77 k0 k2))) (b 108 (b 87 kk (b 77 k0 k4)) (b 68 (b 123 kd (b 133 k0 (b 138 (b 81 k1 ka) k9))) (b 123 (b 63 k2 k0) k1))))) (b 105 (b 124 (b 108 kb (b 110 kc (b 111 k3 kb))) (b 112 (b 88 k0 (b 83 k4 (b 73 kc k3))) (b 115 (b 87 k0 (b 107 k2 k1)) (b 121 (b 110 k0 ka) (b 127 kh (b 130 k3 ke)))))) (b 111 (b 85 (b 121 k3 (b 125 kc (b 129 k3 kb))) (b 81 (b 121 ki (b 125 k0 (b 129 k0 k1))) (b 73 (b 125 (b 88 k3 (b 123 kj (b 128 k3 (b 133 k2 k1)))) (b 77 (b 121 k5 k2) kj)) (b 77 (b 121 k5 (b 125 k2 (b 129 k0 k1))) k8)))) (b 107 (b 85 kg (b 81 (b 121 kc (b 125 k7 k2)) (b 77 (b 121 k5 (b 125 k0 k1)) k8))) (b 115 (b 77 (b 129 (b 88 k4 (b 83 k4 k8)) (b 108 k0 (b 114 k6 (b 120 k6 (b 123 k0 k8))))) (b 85 (b 108 ka (b 114 k6 (b 120 k3 (b 129 k7 k0)))) (b 81 (b 87 k4 k0) (b 73 (b 121 ke (b 125 k4 k2)) k3)))) (b 119 (b 112 (b 114 ka ki) (b 106 (b 87 kb (b 127 k3 k3)) (b 114 kh (b 108 (b 121 kh (b 124 ki ki)) kh)))) k9)))))))
set_option maxHeartbeats 0 in
private theorem t8 : Closed (left s1rr 84) :=
  (b 113 (b 87 (b 65 (b 79 k2 (b 73 kk (b 67 k4 (b 58 kb k2)))) (b 85 ke (b 73 k2 (b 57 k4 k4)))) (b 127 (b 108 k3 (b 123 (b 61 ki ki) (b 105 (b 86 kd k8) (b 111 ke (b 114 k5 kh))))) (b 107 (b 86 kf (b 106 kj kf)) (b 112 (b 105 kf (b 123 (b 86 k4 (b 106 kk k0)) k6)) (b 132 (b 67 k6 (b 72 k3 k2)) (b 137 (b 67 ki ke) k9)))))) (b 111 (b 70 (b 107 ki (b 67 ka (b 72 km k8))) (b 106 (b 88 k1 (b 83 k0 (b 73 k1 k3))) (b 86 k3 (b 110 k3 (b 74 k3 k6))))) (b 105 (b 118 (b 68 (b 110 k5 (b 74 kg (b 70 k4 k7))) (b 89 (b 86 kk (b 70 k8 k8)) (b 110 (b 87 k7 k3) (b 75 k8 (b 61 kc (b 138 (b 54 ke k2) k9)))))) (b 122 (b 110 k8 (b 74 k1 (b 114 ka (b 70 ka ka)))) (b 86 k6 (b 110 k1 (b 74 kb (b 114 (b 70 kj kf) k9)))))) (b 107 (b 114 (b 89 k5 k2) (b 120 (b 86 kl (b 106 k2 k2)) (b 87 kc (b 108 kc (b 126 (b 85 k6 kh) k9))))) (b 109 (b 87 (b 119 kk kg) (b 123 (b 112 k4 (b 122 (b 67 k0 (b 72 k1 k5)) kj)) (b 108 kl (b 120 k2 (b 126 (b 119 kg (b 131 kf kj)) k9))))) (b 119 (b 81 (b 108 kl k3) (b 73 (b 85 k4 (b 121 k1 (b 125 k0 k1))) (b 85 kl k5))) (b 115 (b 87 k2 (b 108 k3 (b 114 k3 (b 120 k3 kh)))) k9)))))))
set_option maxHeartbeats 0 in
private theorem t9 : Closed (right s1rr 84) :=
  (b 88 (b 66 (b 87 (b 106 k4 (b 74 k1 (b 114 kf kf))) (b 105 (b 86 k3 (b 74 k1 (b 114 ki k3))) (b 81 k3 kg))) (b 87 (b 54 (b 106 kc (b 110 ke k1)) (b 74 k0 (b 62 k3 (b 58 (b 106 k7 kf) k5)))) (b 81 (b 70 (b 105 k1 (b 108 k3 k3)) (b 62 k3 k2)) (b 75 (b 111 (b 112 k1 (b 77 (b 86 k5 k5) k1)) (b 105 k1 (b 108 kc (b 114 (b 113 kj kj) k9)))) (b 69 (b 105 k7 (b 108 k3 (b 111 (b 70 kj ka) k9))) (b 63 (b 105 (b 107 k3 k7) k9) k9)))))) (b 76 (b 87 (b 58 (b 86 k7 (b 110 k4 k2)) (b 66 (b 80 k4 (b 74 k4 k0)) (b 86 (b 73 k2 (b 63 kb ka)) (b 74 (b 73 k2 (b 68 k1 (b 63 k5 k5))) (b 62 (b 110 k1 (b 114 k4 k5)) k0))))) (b 105 (b 66 (b 89 k8 (b 79 k8 (b 80 k4 (k ⟨rng 94 29, 0, 0⟩)))) (b 72 k4 (b 69 k1 (b 81 k8 (b 75 k1 (b 63 (b 85 k7 (b 86 k2 k4)) k9)))))) (b 114 (b 115 (b 81 k3 (b 75 k6 k3)) (b 107 k2 (b 111 (b 81 k6 kj) (b 113 k7 kg)))) (b 81 (b 120 (b 74 ki k0) (b 108 k5 (b 111 kh ka))) (b 108 (b 66 (b 110 kj kg) (b 75 ki (b 69 k3 k0))) (b 111 (b 75 ki (b 69 kc k1)) k9)))))) (b 86 (b 87 (b 113 (b 77 (b 73 k0 (b 58 k0 k7)) (b 73 (b 72 k7 (b 64 k4 k4)) (b 65 (b 79 k7 k4) k2))) (b 73 (b 105 k0 (b 77 k7 (b 125 kf k4))) (b 105 (b 108 kl k6) (b 109 (b 108 kk (b 58 k3 k5)) k2)))) (b 105 (b 72 (b 112 k2 (b 118 k7 (b 70 kb k2))) (b 66 (b 107 k2 k1) (b 75 k6 (b 69 k7 k2)))) (b 108 (b 72 (b 118 ki (b 70 k1 ki)) (b 66 (b 118 ka (b 70 k1 k2)) (b 75 (b 77 k0 k3) k3))) (b 111 (b 75 (b 113 kd k1) (b 72 (b 83 k7 (b 113 k4 (b 73 kc ka))) (b 69 (b 64 k2 kk) k9))) (b 114 (b 75 k6 (b 72 (b 107 k4 k6) k9)) k9))))) (b 80 (b 66 (b 108 (b 110 kf (b 114 k3 (b 118 ki (b 70 ki k6)))) (b 72 (b 87 k0 k2) (b 81 (b 107 k7 k2) (b 105 (b 110 k6 (b 114 kh (b 118 k7 k1))) (b 87 (b 109 kk k8) kj))))) (b 72 (b 74 k5 (b 106 k7 (b 58 (b 114 k4 kh) (b 70 (b 114 k1 (b 118 kf (b 122 k2 k7))) ki)))) (b 87 (b 58 (b 106 k6 (b 110 k6 k1)) (b 74 (b 63 k6 ke) k3)) (b 81 (b 74 k3 (b 70 (b 107 k7 (b 77 ka k4)) (b 62 k1 k8))) (b 75 (b 105 ke (b 108 kk (b 111 k3 k3))) (b 63 (b 105 (b 74 k7 (b 70 (b 110 k7 k0) k0)) k9) k9)))))) k9))))

private lemma force (p : Nat) (hp : p < 185) (h : Closed (initialCase [91, p] (List.range' 92 (p - 92))))
    (c : Nat → Bool) (anchor : c 91 = true) (red : c p = true)
    (blue : ∀ x : Nat, 91 < x → x < p → c x = false) : Goal 185 c := by
  apply fromCase _ _ h
  · intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ⟨by decide, anchor⟩
    · exact ⟨hp, red⟩
  · intro x hx redSite
    simp only [List.mem_range'] at hx
    exact Bool.false_ne_true ((blue x (by omega) (by omega)).symm.trans redSite.2)

end OMA.LateFirstRed

open OMA.LateFirstRed in
theorem OMA.solution : OMA.R_Green14_W_3_14_R1_H1_R1_H3_R1.H4 := by
  intro c p hp anchor red blue
  rcases hp with rfl | rfl
  · exact force 102 (by decide) (b 88 t0 (b 84 t1 (b 86 t2 (b 74 t3 t4)))) c anchor red blue
  · exact force 104 (by decide) (b 82 (b 113 t5 t6) (b 90 t7 (b 84 t8 t9))) c anchor red blue
