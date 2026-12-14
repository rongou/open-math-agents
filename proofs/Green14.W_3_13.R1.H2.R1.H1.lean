import OMAReductions.R_Green14_W_3_13_R1_H2_R1

/-!
# Six interior blue sites after the red anchor

The search certificate forces a red triple or blue thirteen-term progression
in the 158-site window with red site 75 and blue sites 76 through 81.
The arithmetic-progression verifier adapts @sprajs's adjacent-window certificate,
following @anmolspace's PR #5642 and PR #9049 and @nijv's PR #8792.
-/
namespace OMA.EndpointRed

private def Goal (N : Nat) (c : Nat → Bool) : Prop :=
  ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 12)*d < N ∧
    ∀ t : Fin 13, t.val ≤ (if b then 2 else 12) → c (a+t.val*d) = b

private def geom (n k : Nat) : Nat := (2 ^ (n * k) - 1) / (2 ^ k - 1)
private def sumAux : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumAux n f + f n

private def slots : Nat := sumAux 13 fun i => geom (158 - 12 * (i + 1)) 5 <<< (790 * i + 60 * (i + 1))
private def high : Nat := slots <<< 4
private def cv : Nat := sumAux 13 fun i => geom 13 (5 * (i + 1)) <<< (790 * i)
private def fm : Nat := slots * 31
private def bases : Nat := sumAux 13 fun i => geom 13 (5 * (i + 1)) <<< (1024 * i)
private def lowbit (x : Nat) := Nat.xor x (Nat.land x (Nat.sub x 1))
private def index (x : Nat) := Nat.land 255 (Nat.shiftRight 0x519204315445807259953a869c1f07113c9a6a34337b1225573b0c6046481e528f7d833978094f757174791a5c5377660d98917c2d4d3d001d876c89815f8893002e561c6722437a4c170a4a69906414611065133f189b5b689d299473166d057f4e42370e30381b366e508e007e2b40475e1526020b6b28232024005a278a322c3e016f99970f5d8c0676632a848519498d6258704b358b4408212f96038255410000 (Nat.mul 8 (Nat.mod (lowbit x) 163)))
private def lineCode (x : Nat) := Nat.land 16383 (Nat.shiftRight 0x37458780000000000000011cc5a424b14a5000285a312c0000000000644e41e726c000a050446000000000000000000000000000000001d1035e4730001c410001586000000000009f900000ff00000001438000121c000000000018fd00008fd14a0001545271d07d262c41e3758000550000051180000000000000000000000000000000000000000010e6269012233998ff000000000009e551b80000001432000000061f541e285c00000000000000000060519f12580000002041000096d000000092e400017082b20001c1e0000000000144b73e9caf0001190000280f18e800000000002550000000000013851e0000000000011b30000000321d4be00020d200000000000000000000030a0000000000000002129155832744c000524400081540000000000026e07841a400004ec27100000000000814256400036a40000000000000000007f8000000000000010e1000000009b0d7200000000000d9a05c8000000000053c0d7700002806014455000055400000000b1800017d00007372491000000002f80000000000000004b64c400500000000000000000000001a400045b400019c4000000000000b400000000000000000000062b11e000000000000000000025816d0001cbe1474000730c000066800028e940021f40006140e21000015e000000010dc0003474ca5000000016a50aa000014a0002823a0b50a00000d1310141541488873000000042d00003064000244c0001398000000066732bc000430c000000000024c4000560400000000000000d6d0118168426cd68a00000000000000000d9f226c000000105f47940005029d0900000000000000094e0c852a800000011d6021c94a00028050001cf00001c1473224af446203700001770000000289800000009db33fccdc12e400055b400000000000000dcc034953b2848635914000002e4000000157c00000cd838400037a800000024140000c41000059a538400013fc00000000000000000a17c000839800021040000000000000145a0000000067c000630c0004140000201400000000000000000658c1ea0000000003c5400000dfe3140055000107850b5caa0000000000000032800000000000000053b000000000008dc000249b46e0000000243c000000000000000000000000194f37be02800000004604000000055e15cac0f28fc226117c00000014f506f428a00018d2000185f3604000043800020c800000000000001c8c000023a0001d310000da4000002800000005014cfa537195e0000d7c0002087623242d0000658000000000010eb542400023fc00000000000002873000000000008a0000189b00004c8220800053340004424000000000000018e63230000823000080509a921548e1207800064610379064000047400052e400009ec00000000000000000903c000235c28582080000000000530c0006244000000012700000000000000908c00000000aa0001922000000072085db20a183c615400006cc85f087180a0000000807800000020b490ca0960000ceb14c64a0325800072800f031180000000000000106400000000654000000111383718be000045a535d4c890281ae835c88c0000000282190400011bd12bc00000000000000000702800000000000000000000000000020a52244000000000000f000000000000000d3b1974000242400000000000001513a065c5f167c000000119a0000000000000072e4d0e058dceb00014550000559008d89600005d600000000001c280000000921c0000af1019112d02853980003640000098940f0001c2d0000c6400009770000d4f81b8000812c00060a159a00000000000000000000046a6441135c0000000000000000051040000001d0e000000000000000000082283483c50a0000000000004600000001c050000d8b50f09ea105000000000000001527141000027bc0001a64000071c000000284110f00006424000a1402cb11a412c61b80000000a4943c0000000147315f00000002c37000000000000001064000462c000000248c189800000020c3000000037e400000000000000000000000054390140000000b0c8000185c00000000000000000000042800000000000000421c0003488603470954f00005f95564000455000030b460d000100a62bc0000000000000061c000000000000000001469000000000002c1000043232a800012d04fa00000000424000803c0000000a0324100000001437000000062a8000000159000020640000c5a712c258330d01e000247d00000000000019076dce1000000000000000000000000196d0000000000000000000000000000000000000018fa0ab60cd203c4500000e1c000105a0000c3c00024966336428638400000001a900005d15654000000000000000000000000a1908cd54b000000014af000102db10484b16b8000000000083c00001a0000051f686900008f5000000000018820001954294c0000001d270000000142400056a400004d94eb0190a3542bc2d50000de5412c000000000044108d2085c000000000081a5423a12cdf40000000075800083ad04600000000000000000000000000000000590000000000000c330280af31e15319168000a1e0cd20000a1c71ba02d22bc000037094000014a027d000000011db0000d950000000053cd63703d5770000000b028000130c00060dc0000000d09317c000a0f0000000042d91e0e172118a300000000000008c0000000000000000000000001163000000044899270a640007461cd200000007140000000000036f4000000000000000000000000000094f52302670000091a0a0000000244b000000045f000000014b40000000000000009740001a51186000000071182a800015a40000000000000000014143834000a0c8000000099ab0000003564000000000052589812295140332000031b800000000000001c3700000000730000506680a0834000000000042940000000dc700000506529c87000103200000eb0001c5a408c00054880000000000562c0000001d22000093b38480000a8dc320000000000112c00010cd000193600005e032e4000816800062800000000186801456313c108c0000000517c91d00009c20001cf5308c00017bc00034610be0001568000000a000082d5410850000052c000000092091a4103c577b0b400000000000000000a119c69a0dc0001a3cc69547600010298190000000000000001e184100005b300000001334000000049b607ac143514d270001131000000011040000001c190000000153c000056400000009d61654000000185a194c00000020af221cd3600000007000a44000060827f800006908f000000000001ccd000097c0398000149c00082a88b90000000000000071e000002808be00000000000000000022b00011c700010d200024646438482267e4b43208000000116821e0c142258000000080000001b8000000081f40005348037007a046000046400015540410000632067b0000c05b01511d45dcd546514000000007300000000000000000086400020f541b80000000000078000000000000000000000193b0000000a1540fa000203c00020730000000000086e00024aa0320000000022133d40000000000443a0a0739897201f400082f85fe000000041540000b4058b35780000000000000112742e58140000000303c06e21a580f000068505000000002c23000000061194fa000155e144c5e500009b811bb005000017c0002050000192c00000000104a5d02d00000000000000000009d9c7d0000000000000000001c200000000000cbe202800004c40000000000521c000082029e307868a000000031f51720000000000148200000000000db3000000016e028f258d1591230000000000061ce46e0000000000182d4370000000014500011d154d800041ce02308d686e00000a50000000000000000000000000000000205f00008c80001041526ca2b000159f0001d1d246000000008eb917c676000000026cc00000008c363ac00000005c700018d70000c32000000000018f000000002618000000000007e5cd70000000000024e0000000000000000008fa206400032444aa00002b71348000000061200018a50000000293800022a800036e0000000000013aec283500000a1f400000020b90000000257800000000000000000000186400000001910000000000043d400045149e00000000000000000000001989d04335c00007964370000000000000082440000001c230000d86000100f401400065a05cc00000003334d04000000044edc5500000000000d310000032000209bb07800036b800000004a50000000128240000018b4091018b07bc0000001c960000ce116f4000000180019b184b2438000288400000000000001887000000080664050000000608c11361a4000453e00a00018dc51e10ff31cc4be0a50000000000032d14ff000064e71cc0000000cf00000000000023026b80000000000b0640000000000000056800000001604000000000025a11ae00000000000000000000080c800000005360001959000000021698b900014503528837000000055284f50050c370000de00001572457a4462654dc2432156300009d122d000000024a50000a5800011cc23982490001cff34b00001924000273109115140000000927000000012444dc00000000000518100109600000000000c9b15b40000000000208c1900001cb40000000000062142080000000000b0f005f00000000000000382000000005ea546054a038400065000000000000080d0d700001f4000000044d800000000002640000380c000000000070f0000000000000000000000000a07800025146300001ca50001d2c00000006474000000119500000000000000108d46431558f5000000000000000000000000000024d89bd7190000000047d30000f5161b000000246940f000000000000001c9143e8000376c92201680000000000 (Nat.mul 14 (Nat.mod (lowbit x) 2053)))
private def base (di : Nat) := Nat.land (Nat.sub (Nat.shiftLeft 1 1024) 1)
  (Nat.shiftRight bases (Nat.mul 1024 di))
private def layout (code : Nat) : Nat :=
  let a := Nat.div (Nat.land code 1023) 5
  let i := Nat.shiftRight code 10
  if a + 12*(i+1) < 158 then Nat.shiftLeft (base i) (Nat.mul 5 a) else base 0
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

private def Red (c : Nat → Bool) (t : Nat) := t < 158 ∧ c t = true
private def Good (c : Nat → Bool) (m : Nat) := ∀ p t, Red c p → Red c t →
  p ≠ t → (ban m p).testBit (5*t) = false
private def Fits (c : Nat → Bool) (s : St) :=
  Good c s.m ∧ ∀ t, Red c t → s.a.testBit (5*t) = true
private def Closed (s : St) := ∀ c, ¬Goal 158 c → Fits c s → False

private lemma triple {c : Nat → Bool} (hn : ¬Goal 158 c) {u v w : Nat}
    (hu : Red c u) (hv : Red c v) (hw : Red c w)
    (he : u+w=2*v) (hne : u ≠ w) : False := by
  have mono {a b e : Nat} (ha : Red c a) (hb : Red c b) (hc : Red c e)
      (lt : a < e) (eq : a+e=2*b) : False := by
    apply hn
    refine ⟨true, a, b-a, by omega, ?_, ?_⟩
    · change a+2*(b-a)<158; have := hc.1; omega
    · intro t ht
      change t.val ≤ 2 at ht
      rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with h | h | h
      · simpa [h] using ha.2
      · simpa [h, show a+(b-a)=b by omega] using hb.2
      · simpa [h, show a+2*(b-a)=e by omega] using hc.2
  rcases lt_or_gt_of_ne hne with h | h
  · exact mono hu hv hw h he
  · exact mono hw hv hu h (by omega)

private lemma tag_good {c p : _} (hn : ¬Goal 158 c) (hp : Red c p) : Good c (tag p) := by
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
private lemma fitsL {s : St} {c p} (hn : ¬Goal 158 c) (f : Fits c s) (hp : Red c p) :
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

private lemma bbit : ∀ i : Fin 13, ∀ t : Fin 13,
    (base i.val).testBit (5*(t.val*(i.val+1))) = true := by decide +kernel
private lemma hits {c : Nat → Bool} (hn : ¬Goal 158 c) (code : Nat) :
    ∃ t, (layout code).testBit (5*t) = true ∧ Red c t := by
  have line (a i : Nat) (hb : a+12*(i+1)<158) :
      ∃ t, ((base i) <<< (5*a)).testBit (5*t) = true ∧ Red c t := by
    have hr : ∃ t : Fin 13, c (a+t.val*(i+1)) = true := by
      by_contra! nr
      apply hn
      exact ⟨false,a,i+1,by omega,hb,fun t _ => by simpa using nr t⟩
    obtain ⟨t,hr⟩ := hr
    have ht := Nat.mul_le_mul_right (i+1) (show t.val ≤ 12 by omega)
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

private def initial : St := ⟨0, geom 158 5, high⟩
private lemma initialFits (c : Nat → Bool) : Fits c initial := by
  constructor
  · intro p t _ _ _
    simp [initial,ban]
  · intro t ht
    have tested : ∀ i : Fin 158, initial.a.testBit (5*i.val) = true := by decide +kernel
    exact tested ⟨t,ht.1⟩

private def R (a k : Nat) : Nat := geom k 5 <<< (5 * a)
private theorem k (a n : Nat) {s : St} (h : check (R a n) 70 s = true := by decide +kernel) : Closed s := checked _ 70 s h
private theorem k0 {s : St} (h : check (R 46 53) 70 s = true := by decide +kernel) : Closed s := checked _ 70 s h
private theorem k1 {s : St} (h : check (R 58 53) 70 s = true := by decide +kernel) : Closed s := checked _ 70 s h
private theorem k2 {s : St} (h : check (R 34 53) 70 s = true := by decide +kernel) : Closed s := checked _ 70 s h
private theorem k3 {s : St} (h : check (R 70 53) 70 s = true := by decide +kernel) : Closed s := checked _ 70 s h
private theorem k4 {s : St} (h : check 0 70 s = true := by decide +kernel) : Closed s := checked _ 70 s h
private theorem k5 {s : St} (h : check (R 35 27) 70 s = true := by decide +kernel) : Closed s := checked _ 70 s h
private theorem k6 {s : St} (h : check (R 82 53) 70 s = true := by decide +kernel) : Closed s := checked _ 70 s h
private theorem k7 {s : St} (h : check (R 59 27) 70 s = true := by decide +kernel) : Closed s := checked _ 70 s h
private theorem k8 {s : St} (h : check (R 94 53) 70 s = true := by decide +kernel) : Closed s := checked _ 70 s h
private theorem k9 {s : St} (h : check (R 95 27) 70 s = true := by decide +kernel) : Closed s := checked _ 70 s h
private theorem ka {s : St} (h : check (R 71 27) 70 s = true := by decide +kernel) : Closed s := checked _ 70 s h
private theorem kb {s : St} (h : check (R 83 27) 70 s = true := by decide +kernel) : Closed s := checked _ 70 s h
private theorem kc {s : St} (h : check (R 106 52) 70 s = true := by decide +kernel) : Closed s := checked _ 70 s h
private theorem kd {s : St} (h : check (R 107 27) 70 s = true := by decide +kernel) : Closed s := checked _ 70 s h
private theorem ke {s : St} (h : check (R 10 53) 70 s = true := by decide +kernel) : Closed s := checked _ 70 s h

private def s0 : St := right (right (right (right (right (right (left initial 75) 76) 77) 78) 79) 80) 81

set_option maxHeartbeats 0 in
private theorem t0 : Closed (left s0 82) :=
  (b 74 (b 83 (b 69 k3 (b 70 k3 (b 71 k0 (b 72 k0 (b 61 (b 64 k1 (b 56 k8 k8)) kb))))) (b 85 (b 58 k1 (b 53 k0 (b 43 k1 (b 48 k3 k2)))) (b 87 (b 69 k1 (b 65 k0 (b 57 k3 k0))) (b 91 (b 69 k0 (b 61 k3 (b 65 (b 93 kc k0) k0))) (b 93 (b 69 k0 (b 61 k0 (b 65 k2 (b 49 k2 k0)))) (b 95 (b 61 k3 (b 65 kb (b 57 (b 97 k0 k9) ka))) (b 97 (b 84 (b 92 k2 (b 98 k0 k1)) (b 88 k1 k0)) (b 99 (b 69 k1 (b 61 k2 k0)) (b 101 (b 84 k9 (b 86 k9 (b 92 (k 131 27) k3))) k4))))))))) (b 70 (b 83 (b 61 (b 64 k3 (b 56 k0 k6)) (b 62 k1 (b 63 k7 (b 64 k3 (b 66 k1 k0))))) (b 71 (b 85 k0 (b 61 k9 k0)) (b 86 (b 62 k0 (b 56 k0 (b 59 k0 (b 50 k1 k1)))) (b 62 (b 92 k0 (b 95 k0 k0)) (b 56 (b 92 k1 (b 95 (b 73 kb k7) k6)) (b 59 (b 92 (b 85 (k 119 27) k0) k2) k1)))))) (b 72 (b 83 (b 63 k0 (b 64 k6 (b 65 k5 (b 66 k0 k0)))) (b 71 (b 61 (b 64 k8 (b 56 k1 k0)) (b 63 k2 (b 64 (k 118 40) k0))) (b 86 (b 65 k8 (b 56 k7 (b 59 k1 (b 50 k0 k2)))) (b 65 (b 95 k3 (b 98 k5 k0)) (b 56 (b 95 k0 k8) k2))))) (b 62 (b 83 (b 64 k0 (b 92 k0 (b 56 k0 (b 60 k0 (b 96 k2 ke))))) (b 71 (b 69 k2 (b 85 ke (b 61 k0 k0))) (b 86 (b 56 k5 (b 60 kc (b 52 k5 (b 44 k5 k0)))) (b 65 (b 92 k1 (b 95 k1 (b 98 k8 (b 101 k1 k1)))) (b 92 (b 85 k2 (b 91 k0 (b 93 (b 69 k1 k0) (b 95 k0 (b 97 ka (b 99 k5 k1)))))) (b 95 (b 73 k5 (b 61 k1 (b 57 k1 k0))) (b 98 (b 84 k9 (b 85 k1 (b 87 k1 k1))) (b 101 (b 59 k0 (b 53 k1 (b 47 k1 (b 41 k1 (b 35 k1 k0))))) k4)))))))) (b 64 (b 83 (b 71 (b 69 k2 k8) (b 65 k5 (b 56 k5 (b 59 k1 (b 50 k5 (b 44 k5 k0)))))) (b 71 (b 69 k0 (b 85 k0 (b 61 k3 k1))) (b 65 (b 92 k5 (b 95 k5 (b 98 k5 k0))) (b 56 kb (b 59 (b 92 k0 k5) k4))))) (b 66 (b 83 (b 88 k0 (b 92 k5 k7)) (b 71 (b 55 k0 (b 58 k7 (b 49 k2 k0))) (b 86 (b 65 k2 (b 56 k6 (b 59 kb (b 53 (b 60 kc k3) k1)))) (b 65 (b 92 k3 (b 95 k5 k2)) (b 92 (b 56 k0 (b 59 k0 (b 53 (b 60 k8 (b 52 k1 k0)) k4))) k0))))) (b 56 (b 73 (b 67 k4 (b 61 (b 84 k8 k5) (b 63 k0 (b 65 ke k6)))) (b 67 (b 86 k0 (b 65 k2 k6)) (b 71 (b 61 (b 84 k1 (b 88 k1 k3)) (b 63 k1 k5)) (b 63 (b 84 ka k5) (b 65 (b 61 k2 (b 58 k1 (b 49 (b 50 k1 k5) k6))) k4))))) (b 58 (b 83 (b 73 k0 (b 69 k1 k3)) (b 71 (b 88 k8 (b 52 ke k3)) (b 86 k1 (b 65 (b 95 k0 (b 98 k0 k2)) k0)))) (b 60 (b 73 (b 83 kb (b 65 k5 k0)) (b 67 k2 (b 69 (b 83 k1 (b 86 k6 k5)) (b 63 k1 (b 65 (b 61 k1 k2) k4))))) k4)))))))))
private abbrev r1 := right s0 82
set_option maxHeartbeats 0 in
private theorem t1 : Closed (left r1 83) :=
  (b 73 (b 68 (b 84 (b 88 k0 k6) (b 86 (b 69 k1 k1) (b 88 k1 (b 90 k0 k2)))) (b 70 (b 72 kb (b 84 k3 (b 86 k0 (b 88 k1 (b 90 k4 (b 92 k0 k2)))))) (b 72 (b 62 k0 (b 64 k5 (b 65 k0 (b 66 k0 k5)))) (b 62 (b 86 k6 k0) (b 64 (b 84 k2 (b 88 k2 kb)) (b 66 (b 86 ka (b 88 k0 k0)) k2)))))) (b 70 (b 74 (b 84 k1 (b 86 k0 (b 88 k1 (b 90 k1 k7)))) (b 72 (b 63 k0 (b 55 k8 k0)) (b 84 (b 69 k0 (b 89 k1 (b 61 (b 97 k0 k9) k0))) (b 86 (b 69 k7 k1) (b 88 (b 69 kb (b 85 k2 (b 89 k1 (b 61 k2 k1)))) (b 90 (b 85 ka (b 94 k1 (b 100 k0 k1))) (b 92 (b 85 k1 (b 94 k1 (b 97 k7 k1))) (b 94 (b 68 k1 (b 64 kd k7)) k4)))))))) (b 85 (b 74 (b 86 k4 (b 88 k1 (b 90 k1 (b 94 k1 (b 98 k1 k3))))) (b 68 (b 72 k5 (b 86 k7 (b 88 k0 (b 90 k2 k0)))) (b 72 (b 86 k1 (b 88 k2 (b 90 k2 k4))) (b 62 k3 (b 64 (b 88 k3 k0) (b 66 (b 86 k0 (b 88 k0 k1)) k8)))))) (b 88 (b 61 (b 74 (b 69 k8 (b 97 k0 k0)) (b 64 k1 k7)) (b 64 (b 69 k1 (b 89 k3 k3)) (b 55 (b 89 ke k2) (b 58 (b 74 k3 (b 68 k8 k5)) (b 49 (b 74 k2 k3) k2))))) (b 61 (b 64 (b 74 k2 (b 84 k0 ka)) (b 94 (b 74 k7 (b 84 (b 62 k5 k3) k3)) (b 97 (b 74 (b 84 k0 k0) k6) (b 100 (b 74 k9 k3) k4)))) (b 64 (b 94 (b 74 k0 (b 68 k0 k1)) (b 97 (b 74 k0 k0) (b 100 (b 74 k0 (b 68 k1 (b 72 k8 k0))) k6))) (b 55 (b 94 (b 68 k0 k7) k2) (b 58 (b 94 (b 74 k5 (b 68 k2 k1)) (b 97 (b 74 k0 k0) k4)) k4))))))))
private abbrev r2 := right r1 83
set_option maxHeartbeats 0 in
private theorem t2 : Closed (left r2 84) :=
  (b 74 (b 67 (b 85 k5 (b 87 k9 (b 89 k5 (b 91 k2 (b 95 k1 k1))))) (b 70 (b 61 k4 (b 62 k0 (b 63 k2 (b 55 k2 (b 57 (b 68 k2 (b 60 k4 k0)) k0))))) (b 85 (b 68 k2 (b 69 k1 (b 71 k0 (b 72 k6 k1)))) (b 88 (b 61 k8 (b 55 k7 (b 58 k2 k6))) (b 61 (b 91 k0 (b 97 (b 63 kc k5) k2)) (b 91 (b 55 ka (b 58 k5 kb)) k2)))))) (b 68 (b 85 (b 71 k8 (b 89 k0 (b 92 k3 (b 98 k0 (b 101 k9 k0))))) (b 87 (b 73 kc (b 67 k1 (b 70 k0 ka))) (b 89 (b 73 (b 88 kc k0) (b 67 k5 (b 70 k2 (b 88 k1 k9)))) (b 91 (b 71 k3 (b 86 k0 (b 92 k1 (b 95 k9 k0)))) (b 95 (b 67 k1 (b 70 kd k0)) (b 97 (b 92 k2 (b 98 (b 101 k1 k0) (b 101 (b 73 k8 k0) (b 104 k9 k8)))) (b 99 k1 (b 101 (b 73 k0 (b 70 kc k6)) k4)))))))) (b 70 (b 71 (b 85 k0 (b 89 k0 (b 61 k0 k1))) (b 62 (b 86 (b 91 k0 k0) (b 89 k2 (b 92 k7 (b 95 k5 (b 101 (b 63 k0 k0) k4))))) (b 59 (b 86 k0 (b 89 k0 k3)) (b 50 (b 86 k0 k1) (b 53 (b 86 k2 k5) ka))))) (b 72 (b 67 ka (b 61 (b 71 k0 (b 62 (b 58 k5 k0) (b 65 k3 k0))) (b 62 (b 64 k1 k1) (b 63 (b 58 k2 (b 50 (b 86 kc (b 90 k0 (b 98 k6 (b 102 (b 114 k3 k5) k4)))) ka)) (b 64 k3 k3))))) (b 62 (b 85 (b 71 kb (b 89 k1 (b 92 k9 (b 98 (b 61 k1 k1) k3)))) (b 91 (b 67 k2 (b 61 (b 58 k0 k6) (b 64 k0 (b 55 k0 (b 58 (b 86 k2 k8) (b 52 (b 69 k3 k1) k4)))))) (b 94 (b 87 k7 (b 95 k2 (b 97 k8 k1))) (b 97 (b 67 ka (b 61 (b 90 k2 k0) (b 64 k9 (b 58 (b 90 k8 k9) k4)))) (b 100 (b 67 ka (b 61 (b 87 k8 k8) kb)) k1))))) (b 64 (b 71 k0 (b 65 (b 89 k0 (b 92 k0 k0)) (b 56 (b 89 k5 k2) (b 59 (b 89 k2 (b 92 k3 k2)) k2)))) (b 58 (b 73 (b 86 k2 k0) (b 67 (b 65 k0 k6) (b 69 (b 65 ka k0) (b 63 k2 (b 65 (b 88 k1 (b 61 k8 (b 91 (k 118 40) k2))) k4))))) (b 60 (b 86 k0 (b 50 k3 (b 54 k7 k0))) k4))))))))
private abbrev r3 := right r2 84
set_option maxHeartbeats 0 in
private theorem t3 : Closed (left r3 85) :=
  (b 74 (b 86 (b 67 k1 (b 68 (b 69 k0 (b 55 k5 k2)) (b 69 k0 (b 70 k7 (b 71 k0 (b 72 k8 k0)))))) (b 88 (b 89 k0 (b 92 (b 87 k7 (b 93 k1 k7)) (b 98 k1 (b 104 k0 (b 107 (b 90 kd k8) (b 110 k7 k7)))))) (b 90 (b 68 k2 (b 72 ka (b 64 k0 (b 92 k0 k0)))) (b 92 (b 87 (b 67 k0 k1) (b 93 k6 (b 102 k0 (b 105 (b 68 k2 k0) (b 108 k0 (b 111 k1 kb)))))) (b 94 (b 89 kc (b 98 k1 (b 101 k1 (b 104 k3 k1)))) (b 98 (b 68 k3 (b 64 k2 (b 56 k0 kc))) (b 100 (b 89 k0 (b 91 k0 k0)) k4))))))) (b 68 (b 70 (b 86 k0 (b 88 k9 (b 90 k2 (b 92 k3 (b 94 k1 k8))))) (b 72 (b 86 (b 73 k5 (b 67 k0 (b 55 k0 kd))) (b 88 k8 (b 90 k1 (b 92 k5 (b 94 (b 71 k2 k0) kb))))) (b 86 (b 73 (b 90 k1 (b 93 k0 k1)) (b 67 k5 (b 55 (b 62 k2 (b 92 k0 k0)) (b 58 k1 (b 49 k1 (b 52 k0 k1)))))) (b 88 (b 71 k9 (b 89 k1 (b 92 kd k1))) (b 90 (b 67 k2 (b 53 k2 (b 39 k0 (b 32 k0 k1)))) (b 92 (b 62 k5 (b 66 (b 73 k6 (b 55 k5 k0)) (b 94 k3 kb))) (b 94 (b 71 k1 (b 89 k1 (b 98 k6 (b 101 kd k9)))) k4))))))) (b 70 (b 71 (b 86 k6 (b 88 k0 (b 90 k0 (b 92 k0 k1)))) (b 86 (b 62 k2 (b 56 k1 (b 59 k0 (b 50 k1 (b 53 k2 k1))))) (b 89 (b 62 k2 (b 56 k1 (b 59 k3 k1))) (b 62 k0 (b 92 (b 56 k2 (b 59 k0 k3)) k0))))) (b 72 (b 71 (b 86 k8 (b 88 k0 (b 90 k1 k0))) (b 86 (b 62 k2 (b 56 k0 (b 50 k0 (b 53 k3 k0)))) (b 89 (b 62 k8 (b 56 kc k0)) (b 62 k0 k1)))) (b 62 (b 86 (b 92 k7 (b 60 k2 (b 96 k2 k0))) (b 64 k9 k0)) (b 64 (b 88 (b 71 (b 89 k6 k0) k1) (b 66 (b 90 k0 k2) (b 90 (b 71 k1 k1) k4))) (b 66 (b 86 (b 71 k0 (b 56 k2 (b 59 k2 k1))) (b 88 (b 71 kd (b 89 k6 k0)) (b 90 kb (b 92 (b 71 k7 (b 56 k2 (b 59 k4 k0))) k4)))) (b 60 (b 86 (b 67 k0 (b 69 (k 118 40) k1)) k4) k4))))))))
private abbrev r4 := right r3 85
set_option maxHeartbeats 0 in
private theorem t4 : Closed (left r4 86) :=
  (b 74 (b 67 (b 87 k4 (b 89 k0 (b 91 k6 (b 93 k0 (b 95 k1 k0))))) (b 70 (b 87 k1 (b 92 k1 (b 57 k9 k0))) (b 88 (b 89 k2 (b 91 k3 (b 93 k1 k7))) (b 61 k1 (b 91 (b 55 k1 k1) ka))))) (b 68 (b 73 (b 87 k0 (b 89 (b 43 ka (b 36 k1 k1)) (b 91 k2 (b 93 k1 (b 95 (b 101 k1 (b 105 k8 k6)) k6))))) (b 67 (b 89 (b 70 k0 (b 88 k2 k0)) (b 65 k6 k2)) (b 70 (b 89 k0 k0) (b 88 (b 55 k0 (b 58 k0 (b 49 k1 k2))) (b 91 (b 55 k1 (b 58 k0 k1)) (b 94 (b 55 k1 k0) k4)))))) (b 70 (b 87 (b 71 kc (b 62 k0 (b 56 k1 k1))) (b 89 (b 72 k1 (b 88 k0 (b 60 kd k2))) (b 91 (b 69 k3 k5) (b 93 (b 71 k0 (b 62 k0 (b 56 k1 (b 59 k3 k1)))) (b 95 (b 73 k1 (b 69 k0 (b 61 kc k1))) (b 99 (b 69 k0 (b 61 k0 k1)) (b 101 (b 69 k0 k5) k4))))))) (b 72 (b 73 (b 87 k0 (b 89 k5 (b 91 k0 (b 93 k5 (b 95 (b 94 k2 k1) kc))))) (b 67 (b 65 k2 k2) (b 88 (b 61 k3 (b 55 k4 (b 49 k1 k2))) (b 91 (b 61 k5 k0) (b 94 (b 61 ke k1) k4))))) (b 62 (b 73 (b 56 (b 69 k9 k0) (b 52 k6 (b 44 k1 k0))) (b 67 (b 91 k0 (b 94 k0 k0)) (b 61 (b 91 k2 k9) (b 91 (b 55 k0 k5) k0)))) (b 66 (b 73 (b 65 k0 (b 56 (b 69 k3 k1) (b 50 k0 (b 53 k0 k0)))) (b 67 (b 56 k8 k0) (b 88 (b 89 k0 (b 91 k7 (b 93 k0 k0))) (b 61 k0 (b 91 (b 55 k0 (b 58 kb k6)) k0))))) (b 60 (b 67 (b 65 k0 (b 56 k2 k1)) (b 69 k0 (b 71 k2 (b 63 k4 k1)))) k4)))))))
private abbrev r5 := right r4 86
set_option maxHeartbeats 0 in
private theorem t5 : Closed (left r5 87) :=
  (b 74 (b 88 (b 69 (b 67 k0 (b 70 k7 k4)) (b 65 (b 67 k2 kb) (b 93 k7 (b 57 k3 k0)))) (b 90 (b 67 k1 k3) (b 92 (b 91 k2 (b 94 ka k0)) (b 94 (b 67 k6 (b 70 k3 (b 64 k0 k1))) (b 96 (b 67 k2 (b 70 (b 91 kc (b 97 k0 kd)) (b 64 k1 k9))) (b 98 (b 91 k0 k1) k4)))))) (b 68 (b 70 (b 88 k0 (b 90 k0 k3)) (b 72 k0 (b 88 (b 73 kd (b 67 k1 (b 64 k6 k1))) (b 90 (b 73 k1 (b 67 k7 k7)) (b 92 k1 (b 94 (b 73 k9 (b 67 k3 (b 64 k4 k1))) k4)))))) (b 70 (b 71 k6 (b 62 (b 72 k0 (b 90 k1 (b 92 k0 kd))) (b 56 (b 89 ke (b 92 k1 k8)) (b 59 (b 89 k9 k0) k9)))) (b 72 (b 88 k0 (b 90 k0 (b 92 (b 73 ka k6) (b 94 k0 (b 96 k3 (b 98 (b 62 k7 k1) k4)))))) (b 62 (b 64 k1 k0) (b 64 (b 88 (b 71 k3 (b 65 k6 k6)) (b 66 k1 (b 90 (b 71 k1 k0) k4))) (b 66 (b 88 (b 71 k0 (b 65 (b 92 k0 k0) (b 56 k6 k1))) (b 90 k1 (b 92 (b 73 k3 k1) k4))) k4)))))))
private abbrev r6 := right r5 87
set_option maxHeartbeats 0 in
private theorem t6 : Closed (left r6 88) :=
  (b 74 (b 89 (b 67 (b 93 k7 (b 96 k0 k2)) (b 70 k9 (b 64 k2 (b 55 k2 (b 58 k3 k7))))) (b 91 (b 92 k0 (b 95 k9 (b 98 k9 (b 104 k1 (b 110 k1 k7))))) (b 93 (b 92 k1 (b 95 k1 (b 104 k1 (b 107 k0 k7)))) (b 95 (b 69 (b 97 k3 k0) (b 61 (b 65 k2 (b 97 k8 k0)) (b 65 k5 k3))) (b 97 (b 92 k1 (b 98 kc (b 104 kd (b 107 (b 61 k1 (b 65 k2 (b 57 k3 k2))) (b 110 (b 103 k1 (b 111 k2 k1)) (b 113 (b 99 k0 k8) k4)))))) (b 99 (b 92 k2 (b 98 k9 (b 104 k0 k7))) k4)))))) (b 68 (b 89 (b 70 k5 (b 66 (b 73 ke (b 55 k0 k2)) (b 94 k2 (b 98 k2 (b 102 k6 k0))))) (b 91 (b 71 k1 (b 92 k1 (b 95 k6 k0))) (b 93 (b 71 k7 (b 92 kb (b 95 k7 (b 104 k0 (b 107 (b 66 k5 k6) k4))))) (b 95 (b 90 k0 (b 96 k1 (b 99 k7 (b 105 k7 k6)))) (b 97 (b 71 (b 69 k9 (b 57 k6 k2)) (b 92 k1 (b 98 k9 (b 104 k1 (b 107 (b 45 k0 k2) k4))))) (b 99 (b 92 k1 (b 98 k0 k0)) k4)))))) (b 70 (b 71 (b 89 k0 (b 61 k2 (b 93 ka k1))) (b 56 (b 89 k0 (b 92 k1 (b 95 k2 kc))) (b 59 (b 89 k2 (b 92 k1 k3)) (b 50 k1 k1)))) (b 72 (b 71 (b 89 k0 k0) (b 65 (b 89 k1 k0) (b 59 (b 89 k2 k7) k1))) (b 64 (b 71 (b 92 k6 (b 97 (b 52 k2 (b 47 k8 k0)) k1)) (b 65 (b 89 k1 k1) (b 56 (b 89 k2 (b 92 k6 k6)) (b 59 (b 89 k7 (b 92 k1 k1)) (b 50 (b 89 (b 73 k3 k2) k4) k4))))) (b 66 (b 89 (b 73 (b 65 k2 (b 56 k6 k2)) (b 67 (b 56 ke k0) (b 55 (b 71 k0 k0) (b 58 k6 (b 49 (b 52 k0 k5) k8))))) (b 91 (b 71 k7 (b 65 k0 k3)) (b 93 (b 71 k0 (b 65 kd (b 92 kd k7))) (b 95 (b 71 k0 (b 65 k0 (b 56 k1 kd))) (b 97 (b 71 k2 (b 65 ke k2)) (b 99 (b 71 k0 k7) k4)))))) k4))))))

private theorem h0 : Closed s0 := b 82 t0 (b 83 t1 (b 84 t2 (b 85 t3 (b 86 t4 (b 87 t5 (b 88 t6 k4))))))

end OMA.EndpointRed

open OMA.EndpointRed in
theorem OMA.solution : OMA.R_Green14_W_3_13_R1_H2_R1.H1 := by
  intro c anchor gap
  let inside : ℕ → Bool := fun i => c (i+1)
  have hgoal : Goal 158 inside := by
    by_contra hn
    have f0 := fitsL hn (initialFits inside) ⟨by decide, anchor⟩
    have hb (p : ℕ) (lo : 75 < p) (hi : p < 82) : ¬Red inside p := fun r =>
      Bool.false_ne_true ((gap (p+1) (by omega) (by omega)).symm.trans r.2)
    exact h0 inside hn (fitsR (fitsR (fitsR (fitsR (fitsR (fitsR f0
      (hb 76 (by decide) (by decide))) (hb 77 (by decide) (by decide)))
      (hb 78 (by decide) (by decide))) (hb 79 (by decide) (by decide)))
      (hb 80 (by decide) (by decide))) (hb 81 (by decide) (by decide)))
  obtain ⟨b,a,d,hd,hbound,hcolors⟩ := hgoal
  refine ⟨b,a+1,d,by omega,hd,?_,?_⟩
  · change a + (if b then 2 else 12)*d < 158 at hbound; omega
  · intro t ht
    simpa only [inside,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hcolors t ht
