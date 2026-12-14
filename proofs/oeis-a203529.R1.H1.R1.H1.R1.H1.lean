import OMAReductions.R_oeis_a203529_R1_H1_R1_H1_R1

/-! A verified prefix scan for the two small moduli. When a nonprime is
inserted, the new pairs are precisely those ending at the new point and
starting at a point in the complementary residue class. -/

namespace A203529PrefixCertificate
open Finset

private def np (x : ℕ) := (Icc 1 x).filter fun a => ¬ a.Prime
private def pairs (q : ℕ) (s : Finset ℕ) :=
  (s ×ˢ s).filter fun z => z.2 < z.1 ∧ q ∣ z.2+z.1

private lemma np_succ (x : ℕ) :
    np (x+1) = if (x+1).Prime then np x else insert (x+1) (np x) := by
  by_cases hp : (x+1).Prime
  · rw [if_pos hp]
    ext a
    simp only [np, mem_filter, mem_Icc]
    exact ⟨fun ⟨⟨h₁,h₂⟩,h₃⟩ => ⟨⟨h₁,by
      have hh : a ≠ x+1 := fun e => h₃ (e ▸ hp)
      omega⟩,h₃⟩,
      fun ⟨⟨h₁,h₂⟩,h₃⟩ => ⟨⟨h₁,by omega⟩,h₃⟩⟩
  · rw [if_neg hp]
    ext a
    simp only [np, mem_insert, mem_filter, mem_Icc]
    by_cases h : a = x+1
    · subst a
      simp [hp]
    · simp [h, show a ≤ x+1 ↔ a ≤ x by omega]

private lemma np_le {x a : ℕ} (h : a ∈ np x) : a ≤ x :=
  (mem_Icc.mp (mem_filter.mp h).1).2

private lemma pairs_insert (q z : ℕ) (s : Finset ℕ)
    (hz : ∀ a ∈ s, a < z) :
    (pairs q (insert z s)).card =
      (pairs q s).card + (s.filter fun a => q ∣ a+z).card := by
  let e : ℕ ↪ ℕ × ℕ := ⟨fun a => (z,a), fun _ _ h => congrArg Prod.snd h⟩
  have he : pairs q (insert z s) =
      pairs q s ∪ (s.filter (fun a => q ∣ a+z)).map e := by
    ext p
    rcases p with ⟨b,a⟩
    simp only [pairs, mem_filter, mem_product, mem_insert, mem_union, mem_map]
    constructor
    · rintro ⟨⟨hb,ha⟩,hlt,hd⟩
      rcases ha with rfl | ha
      · rcases hb with rfl | hb
        · omega
        · exact False.elim (Nat.lt_asymm hlt (hz _ hb))
      rcases hb with rfl | hb
      · exact Or.inr ⟨a,⟨ha,hd⟩,rfl⟩
      · exact Or.inl ⟨⟨hb,ha⟩,hlt,hd⟩
    · rintro (⟨⟨hb,ha⟩,hlt,hd⟩ | ⟨c,⟨hc,hd⟩,hh⟩)
      · exact ⟨⟨Or.inr hb, Or.inr ha⟩,hlt,hd⟩
      · change (z,c) = (b,a) at hh
        obtain ⟨rfl,rfl⟩ := Prod.ext_iff.mp hh
        exact ⟨⟨Or.inl rfl,Or.inr hc⟩,hz _ hc,hd⟩
  have hdis : Disjoint (pairs q s) ((s.filter (fun a => q ∣ a+z)).map e) := by
    refine disjoint_left.mpr ?_
    intro p hp hq
    obtain ⟨a,_,rfl⟩ := mem_map.mp hq
    have hh := hz z (mem_product.mp (mem_filter.mp hp).1).1
    omega
  rw [he, card_union_of_disjoint hdis, card_map]

private lemma residue_complement (q a z : ℕ) (hq : q = 4 ∨ q = 8) :
    q ∣ a+z ↔ a%q = (q-z%q)%q := by
  rcases hq with rfl | rfl <;> omega

private structure State (q : ℕ) where
  cnt : ℕ
  bins : Vector ℕ q
  sum : ℕ
  score : ℕ
  deriving DecidableEq

private def initial (q : ℕ) : State q := ⟨0,Vector.replicate q 0,0,0⟩

private def smallDivisors : List ℕ :=
  [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,
   97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,
   181,191,193,197,199,211,223,227,229,233,239,241,251]

private def primeBool (n : ℕ) : Bool := @decide (n.Prime) (Nat.decidablePrime' n)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem smallDivisors_cert :
    ∀ p : Fin 257, primeBool p.val = smallDivisors.contains p.val := by
  decide +kernel

private theorem smallDivisors_complete {p : ℕ} (hp : p ≤ 256) :
    p.Prime ↔ p ∈ smallDivisors := by
  let : Decidable p.Prime := Nat.decidablePrime' p
  have hc := smallDivisors_cert ⟨p,by omega⟩
  have hc' : primeBool p = smallDivisors.contains p := hc
  change @decide (p.Prime) (Nat.decidablePrime' p) = smallDivisors.contains p at hc'
  constructor
  · intro h
    exact List.contains_iff_mem.mp (by rw [← hc']; exact decide_eq_true h)
  · intro h
    exact of_decide_eq_true (by rw [hc']; exact List.contains_iff_mem.mpr h)

private theorem smallDivisors_sound {p : ℕ} (hp : p ∈ smallDivisors) : p.Prime := by
  apply (smallDivisors_complete ?_).2 hp
  simp [smallDivisors] at hp
  omega

private def quickPrime (z : ℕ) : Bool :=
  if z ≤ 65536 then
    decide (2 ≤ z) && !(smallDivisors.any fun p => decide (p < z) && decide (p ∣ z))
  else primeBool z

private theorem quickPrime_iff (z : ℕ) : quickPrime z = true ↔ z.Prime := by
  unfold quickPrime
  by_cases hz : z ≤ 65536
  · rw [if_pos hz, Bool.and_eq_true_iff]
    have divs : (smallDivisors.any fun p => decide (p < z) && decide (p ∣ z)) = true ↔
        ∃ p ∈ smallDivisors, p < z ∧ p ∣ z := by
      simp only [List.any_eq_true, Bool.and_eq_true_iff, decide_eq_true_eq]
    constructor
    · rintro ⟨h₂b, hbad⟩
      have h₂ : 2 ≤ z := of_decide_eq_true h₂b
      by_contra hn
      let p := z.minFac
      have hprime : p.Prime := Nat.minFac_prime (by omega)
      have hdvd : p ∣ z := Nat.minFac_dvd z
      have hlt : p < z := (Nat.not_prime_iff_minFac_lt (by omega)).mp hn
      have hdiv : p ≤ z / p := Nat.minFac_le_div (by omega) hn
      have hsq : p * p ≤ z := (Nat.mul_le_mul_right p hdiv).trans (Nat.div_mul_le_self z p)
      have hp : p ≤ 256 := by
        by_contra! h
        have hprod := Nat.mul_le_mul (show 257 ≤ p by omega) (show 257 ≤ p by omega)
        omega
      have he := divs.mpr ⟨p,(smallDivisors_complete hp).1 hprime,hlt,hdvd⟩
      simp [he] at hbad
    · intro hp
      refine ⟨decide_eq_true hp.two_le, ?_⟩
      cases ht : (smallDivisors.any fun p => decide (p < z) && decide (p ∣ z)) with
      | false => rfl
      | true =>
        obtain ⟨p,hm,hlt,hd⟩ := divs.mp ht
        have h := (Nat.dvd_prime_two_le hp (smallDivisors_sound hm).two_le).mp hd
        omega
  · rw [if_neg hz]
    let : Decidable z.Prime := Nat.decidablePrime' z
    change decide z.Prime = true ↔ z.Prime
    exact decide_eq_true_iff

private def step {q : ℕ} (hq : 0 < q) (z : ℕ) (s : State q) : State q :=
  if quickPrime z = true then s else
  let i := z % q
  let j := (q-i)%q
  have hi : i < q := Nat.mod_lt _ hq
  have hj : j < q := Nat.mod_lt _ hq
  ⟨s.cnt+1,s.bins.set i (s.bins[i]+1) hi,s.sum+s.cnt/q,s.score+s.bins[j]⟩

private def agrees {q : ℕ} (x : ℕ) (s : State q) : Prop :=
  s.cnt = (np x).card ∧
  (∀ i : ℕ, ∀ hi : i < q, s.bins[i] = ((np x).filter fun a => a%q=i).card) ∧
  s.sum = (∑ j ∈ range (np x).card, j/q) ∧
  s.score = (pairs q (np x)).card

private theorem initial_spec (q : ℕ) : agrees 0 (initial q) := by
  have hen : np 0 = ∅ := by simp [np]
  simp [agrees,initial,hen,pairs]

private theorem step_spec {q x : ℕ} {s : State q} (hq : q = 4 ∨ q = 8)
    (hpos : 0 < q) (hm : agrees x s) : agrees (x+1) (step hpos (x+1) s) := by
  obtain ⟨hc,hb,hs,hscore⟩ := hm
  unfold agrees
  rw [np_succ]
  by_cases hp : (x+1).Prime
  · simp only [step, quickPrime_iff, if_pos hp]
    exact ⟨hc,hb,hs,hscore⟩
  · simp only [step, quickPrime_iff, if_neg hp]
    have hn : x+1 ∉ np x := fun hh => by have := np_le hh; omega
    have hcard := card_insert_of_notMem hn
    refine ⟨by rw [hcard,hc],?_,?_,?_⟩
    · intro i hi
      rw [Vector.getElem_set,filter_insert]
      by_cases h : (x+1)%q = i
      · simp only [h, if_true]
        rw [card_insert_of_notMem (fun hz => hn (mem_filter.mp hz).1), hb i hi]
      · simp only [if_neg h]
        exact hb i hi
    · rw [hcard,sum_range_succ,hs,hc]
    · rw [pairs_insert q _ _ (fun a ha => (np_le ha).trans_lt (by omega))]
      rw [hscore,hb]
      congr 2
      ext a
      simp only [mem_filter]
      rw [residue_complement _ _ _ hq]


private def Well (q x : ℕ) : Prop :=
  (∑ j ∈ range (np x).card, j/q) ≤ (pairs q (np x)).card

private def scan {q : ℕ} (hq : 0 < q) :
    ℕ → ℕ → State q → State q × Bool
  | 0, x, s =>
    let t := step hq (x+1) s
    (t, decide (t.sum ≤ t.score))
  | h+1, x, s =>
    let u := scan hq h x s
    let v := scan hq h (x+2^h) u.1
    (v.1,u.2 && v.2)

private theorem scan_spec {q : ℕ} (hq : q=4 ∨ q=8) (hp : 0 < q)
    (h x : ℕ) (s : State q) (hs : agrees x s) :
    agrees (x+2^h) (scan hp h x s).1 ∧
      ((scan hp h x s).2 = true → ∀ y, x < y → y ≤ x+2^h → Well q y) := by
  induction h generalizing x s with
  | zero =>
    have hm := step_spec hq hp hs
    refine ⟨hm,?_⟩
    intro ht y hxy hy
    have e : y = x+1 := by simp at hy; omega
    subst y
    have ht' : (step hp (x+1) s).sum ≤ (step hp (x+1) s).score :=
      of_decide_eq_true ht
    unfold Well
    rw [← hm.2.2.1, ← hm.2.2.2]
    exact ht'
  | succ h ih =>
    let u := scan hp h x s
    let v := scan hp h (x+2^h) u.1
    have hu := ih x s hs
    have hv := ih (x+2^h) u.1 hu.1
    have hadd : x+2^(h+1) = x+2^h+2^h := by rw [pow_succ]; omega
    rw [hadd]
    refine ⟨hv.1,?_⟩
    intro ht y hxy hy
    change (u.2 && v.2) = true at ht
    obtain ⟨hta,htb⟩ := Bool.and_eq_true_iff.mp ht
    by_cases hyl : y ≤ x+2^h
    · exact hu.2 hta y hxy hyl
    · exact hv.2 htb y (by omega) hy

private def seed {q : ℕ} (a : Array (State q)) (i : ℕ) : State q :=
  a[i]?.getD (initial q)

private def Link {q : ℕ} (hp : 0 < q) (a : Array (State q)) (i : ℕ) : Prop :=
  scan hp 8 (256*i) (seed a i) = (seed a (i+1),true)

private def Batch {q : ℕ} (hp : 0 < q) (a : Array (State q)) (i : ℕ) : ℕ → Prop
  | 0 => True
  | n+1 => Link hp a i ∧ Batch hp a (i+1) n

private instance {q : ℕ} (hp : 0 < q) (a : Array (State q)) (i n : ℕ) :
    Decidable (Batch hp a i n) := by
  induction n generalizing i with
  | zero => exact isTrue trivial
  | succ n ih =>
    letI : Decidable (Link hp a i) := inferInstanceAs (Decidable (_ = _))
    letI := ih (i+1)
    exact inferInstanceAs (Decidable (Link hp a i ∧ Batch hp a (i+1) n))

private theorem batch_link {q : ℕ} (hp : 0 < q) (a : Array (State q))
    {i n j : ℕ} (hh : Batch hp a i n) (hj : i ≤ j) (hj' : j < i+n) :
    Link hp a j := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    obtain ⟨hl,hr⟩ := hh
    by_cases h : j=i
    · simpa only [h] using hl
    · exact ih hr (by omega) (by omega)

private theorem all_from_links {q : ℕ} (hq : q=4 ∨ q=8) (hp : 0 < q)
    (a : Array (State q)) (hseed : seed a 0 = initial q)
    (hl : ∀ i < 256, Link hp a i) (x : ℕ) (hx : x < 65536) : Well q x := by
  have invariant : ∀ i ≤ 256, agrees (256*i) (seed a i) := by
    intro i hi
    induction i with
    | zero => simpa only [Nat.mul_zero,hseed] using initial_spec q
    | succ i ih =>
      have hh := scan_spec hq hp 8 (256*i) (seed a i) (ih (by omega))
      have he := hl i (by omega)
      unfold Link at he
      rw [he] at hh
      convert hh.1 using 1; omega
  by_cases hx₀ : x=0
  · subst x
    have h : np 0 = ∅ := by simp [np]
    simp [Well,h,pairs]
  · let i := (x-1)/256
    have hi : i < 256 := by dsimp [i]; omega
    have hh := scan_spec hq hp 8 (256*i) (seed a i) (invariant i hi.le)
    have he := hl i hi
    unfold Link at he
    rw [he] at hh
    exact hh.2 rfl x (by dsimp [i]; omega) (by dsimp [i]; omega)

set_option maxRecDepth 10000 in
private def ledger4 : Array (State 4) := #[
  ⟨0,#v[0,0,0,0],0,0⟩,
  ⟨202,#v[64,40,63,35],5000,5369⟩,
  ⟨415,#v[128,83,127,77],21321,22520⟩,
  ⟨633,#v[192,128,191,122],49770,52097⟩,
  ⟨852,#v[256,173,255,168],90312,94089⟩,
  ⟨1073,#v[320,218,319,216],143380,148849⟩,
  ⟨1294,#v[384,268,383,259],208658,216101⟩,
  ⟨1514,#v[448,313,447,306],285768,295587⟩,
  ⟨1739,#v[512,363,511,353],377146,389260⟩,
  ⟨1962,#v[576,409,575,402],480200,495043⟩,
  ⟨2185,#v[640,457,639,449],595686,613514⟩,
  ⟨2407,#v[704,503,703,497],723003,744200⟩,
  ⟨2633,#v[768,552,767,546],865270,889681⟩,
  ⟨2860,#v[832,602,831,595],1021020,1048751⟩,
  ⟨3082,#v[896,650,895,641],1185800,1217675⟩,
  ⟨3308,#v[960,698,959,691],1366204,1401999⟩,
  ⟨3532,#v[1024,748,1023,737],1557612,1597805⟩,
  ⟨3758,#v[1088,796,1087,787],1763442,1808021⟩,
  ⟨3985,#v[1152,846,1151,836],1983036,2032057⟩,
  ⟨4213,#v[1216,896,1215,886],2216565,2270081⟩,
  ⟨4435,#v[1280,945,1279,931],2456436,2515636⟩,
  ⟨4668,#v[1344,997,1343,984],2721444,2784697⟩,
  ⟨4893,#v[1408,1047,1407,1031],2990235,3059106⟩,
  ⟨5113,#v[1472,1092,1471,1078],3265290,3341017⟩,
  ⟨5343,#v[1536,1144,1535,1128],3565785,3646657⟩,
  ⟨5566,#v[1600,1191,1599,1176],3869762,3957417⟩,
  ⟨5799,#v[1664,1242,1663,1230],4200651,4293229⟩,
  ⟨6023,#v[1728,1291,1727,1277],4531555,4631136⟩,
  ⟨6252,#v[1792,1343,1791,1326],4882812,4988499⟩,
  ⟨6483,#v[1856,1393,1855,1379],5250420,5361972⟩,
  ⟨6707,#v[1920,1439,1919,1429],5619628,5738892⟩,
  ⟨6934,#v[1984,1488,1983,1479],6006578,6133041⟩,
  ⟨7164,#v[2048,1539,2047,1530],6411780,6544879⟩,
  ⟨7391,#v[2112,1588,2111,1580],6824665,6965361⟩,
  ⟨7620,#v[2176,1636,2175,1633],7254240,7402213⟩,
  ⟨7847,#v[2240,1687,2239,1681],7693003,7848968⟩,
  ⟨8074,#v[2304,1737,2303,1730],8144648,8308819⟩,
  ⟨8299,#v[2368,1785,2367,1779],8605026,8778204⟩,
  ⟨8529,#v[2432,1836,2431,1830],9088716,9269641⟩,
  ⟨8755,#v[2496,1887,2495,1877],9576876,9766924⟩,
  ⟨8986,#v[2560,1940,2559,1927],10089032,10286861⟩,
  ⟨9213,#v[2624,1989,2623,1977],10605315,10812382⟩,
  ⟨9442,#v[2688,2042,2687,2025],11139200,11355019⟩,
  ⟨9672,#v[2752,2093,2751,2076],11688612,11913069⟩,
  ⟨9902,#v[2816,2144,2815,2127],12251250,12484513⟩,
  ⟨10131,#v[2880,2198,2879,2174],12824580,13067093⟩,
  ⟨10367,#v[2944,2250,2943,2230],13429153,13678749⟩,
  ⟨10592,#v[3008,2301,3007,2276],14018512,14279125⟩,
  ⟨10819,#v[3072,2348,3071,2328],14625936,14897185⟩,
  ⟨11046,#v[3136,2396,3135,2379],15246242,15528309⟩,
  ⟨11274,#v[3200,2445,3199,2430],15882248,16174951⟩,
  ⟨11501,#v[3264,2493,3263,2481],16528375,16832302⟩,
  ⟨11732,#v[3328,2547,3327,2530],17199112,17512839⟩,
  ⟨11963,#v[3392,2598,3391,2582],17883190,18206917⟩,
  ⟨12191,#v[3456,2647,3455,2633],18571465,18906576⟩,
  ⟨12421,#v[3520,2698,3519,2684],19278945,19624793⟩,
  ⟨12655,#v[3584,2751,3583,2737],20012301,20367376⟩,
  ⟨12883,#v[3648,2802,3647,2786],20740020,21106981⟩,
  ⟨13109,#v[3712,2851,3711,2835],21474181,21854106⟩,
  ⟨13340,#v[3776,2903,3775,2886],22237780,22628683⟩,
  ⟨13566,#v[3840,2952,3839,2935],22997762,23402041⟩,
  ⟨13796,#v[3904,3003,3903,2986],23784304,24200367⟩,
  ⟨14024,#v[3968,3055,3967,3034],24577060,25005959⟩,
  ⟨14251,#v[4032,3105,4031,3083],25379250,25821676⟩,
  ⟨14484,#v[4096,3155,4095,3138],26216040,26669415⟩,
  ⟨14716,#v[4160,3207,4159,3190],27062724,27527611⟩,
  ⟨14948,#v[4224,3262,4223,3239],27922864,28399347⟩,
  ⟨15177,#v[4288,3312,4287,3290],28785078,29274849⟩,
  ⟨15406,#v[4352,3364,4351,3339],29660402,30163597⟩,
  ⟨15635,#v[4416,3416,4415,3388],30548836,31065633⟩,
  ⟨15867,#v[4480,3469,4479,3439],31462278,31991332⟩,
  ⟨16094,#v[4544,3516,4543,3491],32369058,32913205⟩,
  ⟨16322,#v[4608,3564,4607,3543],33292800,33851701⟩,
  ⟨16555,#v[4672,3615,4671,3597],34250226,34821396⟩,
  ⟨16790,#v[4736,3669,4735,3650],35229618,35812075⟩,
  ⟨17024,#v[4800,3721,4799,3704],36218560,36812985⟩,
  ⟨17251,#v[4864,3770,4863,3754],37191000,37801349⟩,
  ⟨17481,#v[4928,3820,4927,3806],38189430,38814249⟩,
  ⟨17711,#v[4992,3870,4991,3858],39201085,39840541⟩,
  ⟨17938,#v[5056,3919,5055,3908],40212512,40868477⟩,
  ⟨18168,#v[5120,3969,5119,3960],41250444,41921401⟩,
  ⟨18402,#v[5184,4024,5183,4011],42320000,43003753⟩,
  ⟨18632,#v[5248,4076,5247,4061],43384612,44083645⟩,
  ⟨18860,#v[5312,4128,5311,4109],44453020,45168673⟩,
  ⟨19091,#v[5376,4181,5375,4159],45548740,46279404⟩,
  ⟨19319,#v[5440,4228,5439,4212],46643311,47391057⟩,
  ⟨19550,#v[5504,4280,5503,4263],47765538,48528649⟩,
  ⟨19779,#v[5568,4333,5567,4311],48891216,49671052⟩,
  ⟨20011,#v[5632,4384,5631,4364],50045010,50839937⟩,
  ⟨20238,#v[5696,4434,5695,4413],51186962,52000267⟩,
  ⟨20469,#v[5760,4485,5759,4465],52362261,53191606⟩,
  ⟨20699,#v[5824,4537,5823,4515],53545726,54391884⟩,
  ⟨20934,#v[5888,4590,5887,4569],54768578,55628479⟩,
  ⟨21161,#v[5952,4638,5951,4620],55962910,56841961⟩,
  ⟨21388,#v[6016,4685,6015,4672],57170124,58068545⟩,
  ⟨21619,#v[6080,4736,6079,4724],58411836,59327105⟩,
  ⟨21851,#v[6144,4789,6143,4775],59672350,60603924⟩,
  ⟨22087,#v[6208,4843,6207,4829],60968403,61913696⟩,
  ⟨22319,#v[6272,4895,6271,4881],62256061,63217936⟩,
  ⟨22549,#v[6336,4946,6335,4932],63545901,64525897⟩,
  ⟨22782,#v[6400,4998,6399,4985],64866050,65862231⟩,
  ⟨23011,#v[6464,5048,6463,5036],66176760,67192097⟩,
  ⟨23242,#v[6528,5100,6527,5087],67512200,68545429⟩,
  ⟨23472,#v[6592,5148,6591,5141],68855112,69907149⟩,
  ⟨23706,#v[6656,5200,6655,5195],70234952,71303025⟩,
  ⟨23932,#v[6720,5247,6719,5246],71580612,72670723⟩,
  ⟨24161,#v[6784,5300,6783,5294],72957160,74067289⟩,
  ⟨24399,#v[6848,5356,6847,5348],74401701,75525297⟩,
  ⟨24632,#v[6912,5409,6911,5400],75829612,76970521⟩,
  ⟨24859,#v[6976,5459,6975,5449],77233806,78396716⟩,
  ⟨25090,#v[7040,5512,7039,5499],78675968,79858009⟩,
  ⟨25324,#v[7104,5566,7103,5551],80150460,81349475⟩,
  ⟨25548,#v[7168,5614,7167,5599],81574764,82798675⟩,
  ⟨25779,#v[7232,5667,7231,5649],83056716,84300244⟩,
  ⟨26012,#v[7296,5718,7295,5703],84565012,85826779⟩,
  ⟨26241,#v[7360,5772,7359,5750],86060640,87343881⟩,
  ⟨26475,#v[7424,5825,7423,5803],87602466,88903404⟩,
  ⟨26710,#v[7488,5878,7487,5857],89164658,90482615⟩,
  ⟨26941,#v[7552,5929,7551,5909],90713715,92052062⟩,
  ⟨27176,#v[7616,5985,7615,5960],92303284,93658825⟩,
  ⟨27406,#v[7680,6032,7679,6015],93872402,95249521⟩,
  ⟨27638,#v[7744,6082,7743,6069],95468562,96865707⟩,
  ⟨27867,#v[7808,6135,7807,6117],97057278,98477044⟩,
  ⟨28100,#v[7872,6186,7871,6171],98687200,100126447⟩,
  ⟨28330,#v[7936,6239,7935,6220],100309448,101770805⟩,
  ⟨28568,#v[8000,6295,7999,6274],102002044,103478831⟩,
  ⟨28797,#v[8064,6346,8063,6324],103644003,105144073⟩,
  ⟨29023,#v[8128,6395,8127,6373],105277305,106803464⟩,
  ⟨29256,#v[8192,6446,8191,6427],106974564,108520923⟩,
  ⟨29484,#v[8256,6497,8255,6476],108648540,110219597⟩,
  ⟨29718,#v[8320,6552,8319,6527],110380082,111970665⟩,
  ⟨29946,#v[8384,6600,8383,6579],112080392,113696089⟩,
  ⟨30173,#v[8448,6648,8447,6630],113786155,115428049⟩,
  ⟨30406,#v[8512,6701,8511,6682],115550402,117213203⟩,
  ⟨30638,#v[8576,6753,8575,6734],117320562,119005327⟩,
  ⟨30868,#v[8640,6804,8639,6785],119088744,120797461⟩,
  ⟨31100,#v[8704,6859,8703,6834],120885700,122616615⟩,
  ⟨31334,#v[8768,6913,8767,6886],122711778,124463207⟩,
  ⟨31564,#v[8832,6965,8831,6936],124519980,126295801⟩,
  ⟨31796,#v[8896,7016,8895,6989],126357304,128155849⟩,
  ⟨32032,#v[8960,7070,8959,7043],128240112,130057691⟩,
  ⟨32263,#v[9024,7123,9023,7093],130096515,131937968⟩,
  ⟨32495,#v[9088,7174,9087,7146],131974381,133838973⟩,
  ⟨32726,#v[9152,7227,9151,7196],133857522,135746293⟩,
  ⟨32956,#v[9216,7275,9215,7250],135745764,137659975⟩,
  ⟨33186,#v[9280,7326,9279,7301],137647232,139586967⟩,
  ⟨33418,#v[9344,7376,9343,7355],139578632,141542129⟩,
  ⟨33647,#v[9408,7427,9407,7405],141498253,143488584⟩,
  ⟨33882,#v[9472,7482,9471,7457],143481800,145493115⟩,
  ⟨34119,#v[9536,7538,9535,7510],145496211,147526605⟩,
  ⟨34348,#v[9600,7586,9599,7563],147455964,149513719⟩,
  ⟨34584,#v[9664,7639,9663,7618],149489340,151567471⟩,
  ⟨34814,#v[9728,7692,9727,7667],151484418,153589093⟩,
  ⟨35044,#v[9792,7743,9791,7718],153492720,155624155⟩,
  ⟨35274,#v[9856,7793,9855,7770],155514248,157672635⟩,
  ⟨35508,#v[9920,7851,9919,7818],157584504,159765679⟩,
  ⟨35739,#v[9984,7902,9983,7870],159641646,161849029⟩,
  ⟨35970,#v[10048,7954,10047,7921],161712128,163945843⟩,
  ⟨36208,#v[10112,8007,10111,7978],163859304,166112167⟩,
  ⟨36441,#v[10176,8063,10175,8027],165975090,168252326⟩,
  ⟨36672,#v[10240,8117,10239,8076],168086112,170390013⟩,
  ⟨36902,#v[10304,8165,10303,8130],170201250,172533259⟩,
  ⟨37135,#v[10368,8217,10367,8183],172357461,174714400⟩,
  ⟨37365,#v[10432,8270,10431,8232],174499221,176884401⟩,
  ⟨37593,#v[10496,8319,10495,8283],176635410,179051302⟩,
  ⟨37823,#v[10560,8370,10559,8334],178803505,181248061⟩,
  ⟨38050,#v[10624,8421,10623,8382],180956288,183432951⟩,
  ⟨38281,#v[10688,8471,10687,8435],183160230,185664854⟩,
  ⟨38513,#v[10752,8522,10751,8488],185387140,187918737⟩,
  ⟨38749,#v[10816,8575,10815,8543],187666251,190220450⟩,
  ⟨38985,#v[10880,8632,10879,8594],189959286,192536049⟩,
  ⟨39219,#v[10944,8683,10943,8649],192246636,194848516⟩,
  ⟨39449,#v[11008,8731,11007,8703],194508226,197139942⟩,
  ⟨39677,#v[11072,8782,11071,8752],196763203,199427105⟩,
  ⟨39913,#v[11136,8835,11135,8807],199110990,201798070⟩,
  ⟨40144,#v[11200,8885,11199,8860],201422520,204138701⟩,
  ⟨40378,#v[11264,8942,11263,8909],203777672,206519447⟩,
  ⟨40612,#v[11328,8995,11327,8962],206146512,208914119⟩,
  ⟨40845,#v[11392,9044,11391,9018],208518831,211313673⟩,
  ⟨41078,#v[11456,9097,11455,9070],210904722,213726815⟩,
  ⟨41313,#v[11520,9149,11519,9125],213324840,216171986⟩,
  ⟨41545,#v[11584,9202,11583,9176],215727606,218603441⟩,
  ⟨41777,#v[11648,9256,11647,9226],218143828,221048465⟩,
  ⟨42008,#v[11712,9312,11711,9273],220563004,223497697⟩,
  ⟨42246,#v[11776,9363,11775,9332],223069442,226026141⟩,
  ⟨42477,#v[11840,9414,11839,9384],225515703,228502897⟩,
  ⟨42708,#v[11904,9466,11903,9435],227975304,230993119⟩,
  ⟨42938,#v[11968,9515,11967,9488],230437512,233487409⟩,
  ⟨43172,#v[12032,9567,12031,9542],232956112,236033275⟩,
  ⟨43407,#v[12096,9622,12095,9594],235499253,238602493⟩,
  ⟨43638,#v[12160,9674,12159,9645],238012562,241147011⟩,
  ⟨43867,#v[12224,9724,12223,9696],240517278,243685633⟩,
  ⟨44101,#v[12288,9776,12287,9750],243090225,246286369⟩,
  ⟨44333,#v[12352,9828,12351,9802],245654695,248881257⟩,
  ⟨44564,#v[12416,9880,12415,9853],248221480,251479865⟩,
  ⟨44796,#v[12480,9935,12479,9902],250812804,254101811⟩,
  ⟨45024,#v[12544,9986,12543,9951],253372560,256697535⟩,
  ⟨45257,#v[12608,10040,12607,10002],256001878,259356529⟩,
  ⟨45492,#v[12672,10097,12671,10052],258667512,262049285⟩,
  ⟨45728,#v[12736,10148,12735,10109],261358384,264766357⟩,
  ⟨45961,#v[12800,10199,12799,10163],264028710,267466838⟩,
  ⟨46191,#v[12864,10251,12863,10213],266677965,270150232⟩,
  ⟨46421,#v[12928,10304,12927,10262],269340445,272846977⟩,
  ⟨46653,#v[12992,10354,12991,10316],272039475,275577945⟩,
  ⟨46885,#v[13056,10405,13055,10369],274751961,278322470⟩,
  ⟨47122,#v[13120,10457,13119,10426],277536800,281132843⟩,
  ⟨47352,#v[13184,10508,13183,10477],280252812,283883805⟩,
  ⟨47585,#v[13248,10560,13247,10530],283017736,286679809⟩,
  ⟨47816,#v[13312,10608,13311,10585],285772324,289468401⟩,
  ⟨48051,#v[13376,10662,13375,10638],288588300,292312981⟩,
  ⟨48283,#v[13440,10713,13439,10691],291381870,295139404⟩,
  ⟨48513,#v[13504,10765,13503,10741],294164640,297957874⟩,
  ⟨48752,#v[13568,10820,13567,10797],297070312,300887029⟩,
  ⟨48980,#v[13632,10869,13631,10848],299855560,303711073⟩,
  ⟨49211,#v[13696,10922,13695,10898],302690710,306580981⟩,
  ⟨49447,#v[13760,10974,13759,10954],305601003,309519277⟩,
  ⟨49680,#v[13824,11027,13823,11006],308487960,312438491⟩,
  ⟨49915,#v[13888,11080,13887,11060],311413446,315393569⟩,
  ⟨50146,#v[13952,11132,13951,11111],314302592,318318053⟩,
  ⟨50376,#v[14016,11181,14015,11164],317192484,321244909⟩,
  ⟨50609,#v[14080,11235,14079,11215],320133556,324218766⟩,
  ⟨50839,#v[14144,11284,14143,11268],323050071,327172561⟩,
  ⟨51069,#v[14208,11337,14207,11317],325979811,330139678⟩,
  ⟨51300,#v[14272,11386,14271,11371],328935600,333131647⟩,
  ⟨51530,#v[14336,11440,14335,11419],331891848,336125585⟩,
  ⟨51765,#v[14400,11494,14399,11472],334926021,339190369⟩,
  ⟨51994,#v[14464,11542,14463,11525],337896008,342199919⟩,
  ⟨52227,#v[14528,11595,14527,11577],340931328,345269044⟩,
  ⟨52460,#v[14592,11647,14591,11630],343980220,348351891⟩,
  ⟨52692,#v[14656,11699,14655,11682],347029512,351436743⟩,
  ⟨52931,#v[14720,11756,14719,11736],350184880,354617377⟩,
  ⟨53157,#v[14784,11804,14783,11786],353181753,357659033⟩,
  ⟨53389,#v[14848,11855,14847,11839],356271471,360784754⟩,
  ⟨53620,#v[14912,11905,14911,11892],359361240,363912181⟩,
  ⟨53854,#v[14976,11962,14975,11941],362504738,367088867⟩,
  ⟨54087,#v[15040,12012,15039,11996],365648403,370267473⟩,
  ⟨54322,#v[15104,12063,15103,12052],368832800,373483885⟩,
  ⟨54556,#v[15168,12115,15167,12106],372017364,376702079⟩,
  ⟨54787,#v[15232,12166,15231,12158],375174528,379897589⟩,
  ⟨55024,#v[15296,12220,15295,12213],378427560,383179885⟩,
  ⟨55261,#v[15360,12276,15359,12266],381694635,386476297⟩,
  ⟨55488,#v[15424,12329,15423,12312],384837024,389663577⟩,
  ⟨55726,#v[15488,12383,15487,12368],388145522,393000113⟩,
  ⟨55955,#v[15552,12436,15551,12416],391342276,396238977⟩,
  ⟨56194,#v[15616,12494,15615,12469],394692608,399615911⟩,
  ⟨56426,#v[15680,12546,15679,12521],397958472,402919507⟩,
  ⟨56660,#v[15744,12599,15743,12574],401266120,406261875⟩,
  ⟨56896,#v[15808,12655,15807,12626],404615904,409643279⟩,
  ⟨57125,#v[15872,12705,15871,12677],407879641,412949926⟩,
  ⟨57351,#v[15936,12755,15935,12725],411113475,416231600⟩,
  ⟨57587,#v[16000,12805,15999,12783],414504028,419654316⟩,
  ⟨57822,#v[16064,12859,16063,12836],417894050,423078093⟩,
  ⟨58059,#v[16128,12916,16127,12888],421326906,426541537⟩,
  ⟨58294,#v[16192,12968,16191,12943],424744658,429993305⟩,
  ⟨58529,#v[16256,13021,16255,12997],428176216,433458962⟩,
  ⟨58759,#v[16320,13074,16319,13046],431548131,436873165⟩,
  ⟨58994,#v[16384,13127,16383,13100],435007008,440366389⟩
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ck4_0 : Batch (by decide : 0 < 4) ledger4 0 4 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ck4_4 : Batch (by decide : 0 < 4) ledger4 4 4 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ck4_8 : Batch (by decide : 0 < 4) ledger4 8 4 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ck4_12 : Batch (by decide : 0 < 4) ledger4 12 4 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ck4_16 : Batch (by decide : 0 < 4) ledger4 16 4 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ck4_20 : Batch (by decide : 0 < 4) ledger4 20 4 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ck4_24 : Batch (by decide : 0 < 4) ledger4 24 4 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ck4_28 : Batch (by decide : 0 < 4) ledger4 28 4 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ck4_32 : Batch (by decide : 0 < 4) ledger4 32 4 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ck4_36 : Batch (by decide : 0 < 4) ledger4 36 4 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ck4_40 : Batch (by decide : 0 < 4) ledger4 40 4 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ck4_44 : Batch (by decide : 0 < 4) ledger4 44 4 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ck4_48 : Batch (by decide : 0 < 4) ledger4 48 4 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ck4_52 : Batch (by decide : 0 < 4) ledger4 52 4 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ck4_56 : Batch (by decide : 0 < 4) ledger4 56 4 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ck4_60 : Batch (by decide : 0 < 4) ledger4 60 4 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ck4_64 : Batch (by decide : 0 < 4) ledger4 64 4 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ck4_68 : Batch (by decide : 0 < 4) ledger4 68 4 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ck4_72 : Batch (by decide : 0 < 4) ledger4 72 4 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ck4_76 : Batch (by decide : 0 < 4) ledger4 76 4 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ck4_80 : Batch (by decide : 0 < 4) ledger4 80 4 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ck4_84 : Batch (by decide : 0 < 4) ledger4 84 4 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ck4_88 : Batch (by decide : 0 < 4) ledger4 88 4 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ck4_92 : Batch (by decide : 0 < 4) ledger4 92 4 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ck4_96 : Batch (by decide : 0 < 4) ledger4 96 4 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ck4_100 : Batch (by decide : 0 < 4) ledger4 100 4 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ck4_104 : Batch (by decide : 0 < 4) ledger4 104 4 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ck4_108 : Batch (by decide : 0 < 4) ledger4 108 4 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ck4_112 : Batch (by decide : 0 < 4) ledger4 112 4 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ck4_116 : Batch (by decide : 0 < 4) ledger4 116 4 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ck4_120 : Batch (by decide : 0 < 4) ledger4 120 4 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ck4_124 : Batch (by decide : 0 < 4) ledger4 124 4 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ck4_128 : Batch (by decide : 0 < 4) ledger4 128 4 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ck4_132 : Batch (by decide : 0 < 4) ledger4 132 4 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ck4_136 : Batch (by decide : 0 < 4) ledger4 136 4 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ck4_140 : Batch (by decide : 0 < 4) ledger4 140 4 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ck4_144 : Batch (by decide : 0 < 4) ledger4 144 4 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ck4_148 : Batch (by decide : 0 < 4) ledger4 148 4 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ck4_152 : Batch (by decide : 0 < 4) ledger4 152 4 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ck4_156 : Batch (by decide : 0 < 4) ledger4 156 4 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ck4_160 : Batch (by decide : 0 < 4) ledger4 160 4 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ck4_164 : Batch (by decide : 0 < 4) ledger4 164 4 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ck4_168 : Batch (by decide : 0 < 4) ledger4 168 4 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ck4_172 : Batch (by decide : 0 < 4) ledger4 172 4 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ck4_176 : Batch (by decide : 0 < 4) ledger4 176 4 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ck4_180 : Batch (by decide : 0 < 4) ledger4 180 4 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ck4_184 : Batch (by decide : 0 < 4) ledger4 184 4 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ck4_188 : Batch (by decide : 0 < 4) ledger4 188 4 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ck4_192 : Batch (by decide : 0 < 4) ledger4 192 4 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ck4_196 : Batch (by decide : 0 < 4) ledger4 196 4 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ck4_200 : Batch (by decide : 0 < 4) ledger4 200 4 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ck4_204 : Batch (by decide : 0 < 4) ledger4 204 4 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ck4_208 : Batch (by decide : 0 < 4) ledger4 208 4 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ck4_212 : Batch (by decide : 0 < 4) ledger4 212 4 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ck4_216 : Batch (by decide : 0 < 4) ledger4 216 4 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ck4_220 : Batch (by decide : 0 < 4) ledger4 220 4 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ck4_224 : Batch (by decide : 0 < 4) ledger4 224 4 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ck4_228 : Batch (by decide : 0 < 4) ledger4 228 4 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ck4_232 : Batch (by decide : 0 < 4) ledger4 232 4 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ck4_236 : Batch (by decide : 0 < 4) ledger4 236 4 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ck4_240 : Batch (by decide : 0 < 4) ledger4 240 4 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ck4_244 : Batch (by decide : 0 < 4) ledger4 244 4 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ck4_248 : Batch (by decide : 0 < 4) ledger4 248 4 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ck4_252 : Batch (by decide : 0 < 4) ledger4 252 4 := by
  decide +kernel

private theorem all4 (i : ℕ) (hi : i < 256) : Link (by decide : 0 < 4) ledger4 i := by
  have hg : i / 4 < 64 := by omega
  interval_cases h : i / 4
  · exact batch_link _ _ ck4_0 (by omega) (by omega)
  · exact batch_link _ _ ck4_4 (by omega) (by omega)
  · exact batch_link _ _ ck4_8 (by omega) (by omega)
  · exact batch_link _ _ ck4_12 (by omega) (by omega)
  · exact batch_link _ _ ck4_16 (by omega) (by omega)
  · exact batch_link _ _ ck4_20 (by omega) (by omega)
  · exact batch_link _ _ ck4_24 (by omega) (by omega)
  · exact batch_link _ _ ck4_28 (by omega) (by omega)
  · exact batch_link _ _ ck4_32 (by omega) (by omega)
  · exact batch_link _ _ ck4_36 (by omega) (by omega)
  · exact batch_link _ _ ck4_40 (by omega) (by omega)
  · exact batch_link _ _ ck4_44 (by omega) (by omega)
  · exact batch_link _ _ ck4_48 (by omega) (by omega)
  · exact batch_link _ _ ck4_52 (by omega) (by omega)
  · exact batch_link _ _ ck4_56 (by omega) (by omega)
  · exact batch_link _ _ ck4_60 (by omega) (by omega)
  · exact batch_link _ _ ck4_64 (by omega) (by omega)
  · exact batch_link _ _ ck4_68 (by omega) (by omega)
  · exact batch_link _ _ ck4_72 (by omega) (by omega)
  · exact batch_link _ _ ck4_76 (by omega) (by omega)
  · exact batch_link _ _ ck4_80 (by omega) (by omega)
  · exact batch_link _ _ ck4_84 (by omega) (by omega)
  · exact batch_link _ _ ck4_88 (by omega) (by omega)
  · exact batch_link _ _ ck4_92 (by omega) (by omega)
  · exact batch_link _ _ ck4_96 (by omega) (by omega)
  · exact batch_link _ _ ck4_100 (by omega) (by omega)
  · exact batch_link _ _ ck4_104 (by omega) (by omega)
  · exact batch_link _ _ ck4_108 (by omega) (by omega)
  · exact batch_link _ _ ck4_112 (by omega) (by omega)
  · exact batch_link _ _ ck4_116 (by omega) (by omega)
  · exact batch_link _ _ ck4_120 (by omega) (by omega)
  · exact batch_link _ _ ck4_124 (by omega) (by omega)
  · exact batch_link _ _ ck4_128 (by omega) (by omega)
  · exact batch_link _ _ ck4_132 (by omega) (by omega)
  · exact batch_link _ _ ck4_136 (by omega) (by omega)
  · exact batch_link _ _ ck4_140 (by omega) (by omega)
  · exact batch_link _ _ ck4_144 (by omega) (by omega)
  · exact batch_link _ _ ck4_148 (by omega) (by omega)
  · exact batch_link _ _ ck4_152 (by omega) (by omega)
  · exact batch_link _ _ ck4_156 (by omega) (by omega)
  · exact batch_link _ _ ck4_160 (by omega) (by omega)
  · exact batch_link _ _ ck4_164 (by omega) (by omega)
  · exact batch_link _ _ ck4_168 (by omega) (by omega)
  · exact batch_link _ _ ck4_172 (by omega) (by omega)
  · exact batch_link _ _ ck4_176 (by omega) (by omega)
  · exact batch_link _ _ ck4_180 (by omega) (by omega)
  · exact batch_link _ _ ck4_184 (by omega) (by omega)
  · exact batch_link _ _ ck4_188 (by omega) (by omega)
  · exact batch_link _ _ ck4_192 (by omega) (by omega)
  · exact batch_link _ _ ck4_196 (by omega) (by omega)
  · exact batch_link _ _ ck4_200 (by omega) (by omega)
  · exact batch_link _ _ ck4_204 (by omega) (by omega)
  · exact batch_link _ _ ck4_208 (by omega) (by omega)
  · exact batch_link _ _ ck4_212 (by omega) (by omega)
  · exact batch_link _ _ ck4_216 (by omega) (by omega)
  · exact batch_link _ _ ck4_220 (by omega) (by omega)
  · exact batch_link _ _ ck4_224 (by omega) (by omega)
  · exact batch_link _ _ ck4_228 (by omega) (by omega)
  · exact batch_link _ _ ck4_232 (by omega) (by omega)
  · exact batch_link _ _ ck4_236 (by omega) (by omega)
  · exact batch_link _ _ ck4_240 (by omega) (by omega)
  · exact batch_link _ _ ck4_244 (by omega) (by omega)
  · exact batch_link _ _ ck4_248 (by omega) (by omega)
  · exact batch_link _ _ ck4_252 (by omega) (by omega)

set_option maxRecDepth 10000 in
private def ledger8 : Array (State 8) := #[
  ⟨0,#v[0,0,0,0,0,0,0,0],0,0⟩,
  ⟨202,#v[32,22,31,17,32,18,32,18],2450,2686⟩,
  ⟨415,#v[64,44,63,39,64,39,64,38],10557,11257⟩,
  ⟨633,#v[96,67,95,60,96,61,96,62],24727,26054⟩,
  ⟨852,#v[128,90,127,83,128,83,128,85],44944,47051⟩,
  ⟨1073,#v[160,113,159,108,160,105,160,108],71422,74424⟩,
  ⟨1294,#v[192,137,191,130,192,131,192,129],104006,108047⟩,
  ⟨1514,#v[224,161,223,153,224,152,224,153],142506,147793⟩,
  ⟨1739,#v[256,187,255,176,256,176,256,177],188139,194635⟩,
  ⟨1962,#v[288,209,287,200,288,200,288,202],239610,247530⟩,
  ⟨2185,#v[320,235,319,224,320,222,320,225],297297,306763⟩,
  ⟨2407,#v[352,256,351,249,352,247,352,248],360900,372095⟩,
  ⟨2633,#v[384,280,383,272,384,272,384,274],431977,444848⟩,
  ⟨2860,#v[416,304,415,295,416,298,416,300],509796,524390⟩,
  ⟨3082,#v[448,330,447,318,448,320,448,323],592130,608862⟩,
  ⟨3308,#v[480,354,479,344,480,344,480,347],682276,701014⟩,
  ⟨3532,#v[512,379,511,366,512,369,512,371],777924,798927⟩,
  ⟨3758,#v[544,401,543,390,544,395,544,397],880782,904031⟩,
  ⟨3985,#v[576,427,575,415,576,419,576,421],990522,1016052⟩,
  ⟨4213,#v[608,451,607,442,608,445,608,444],1107230,1135046⟩,
  ⟨4435,#v[640,476,639,466,640,469,640,465],1227110,1257814⟩,
  ⟨4668,#v[672,502,671,492,672,495,672,492],1359556,1392348⟩,
  ⟨4893,#v[704,528,703,517,704,519,704,514],1493895,1529539⟩,
  ⟨5113,#v[736,552,735,541,736,540,736,537],1631367,1670484⟩,
  ⟨5343,#v[768,578,767,565,768,566,768,563],1781557,1823316⟩,
  ⟨5566,#v[800,604,799,591,800,587,800,585],1933490,1978657⟩,
  ⟨5799,#v[832,628,831,616,832,614,832,614],2098876,2146600⟩,
  ⟨6023,#v[864,652,863,639,864,639,864,638],2264272,2315561⟩,
  ⟨6252,#v[896,678,895,666,896,665,896,660],2439844,2494210⟩,
  ⟨6483,#v[928,703,927,690,928,690,928,689],2623590,2680979⟩,
  ⟨6707,#v[960,725,959,714,960,714,960,715],2808138,2869451⟩,
  ⟨6934,#v[992,751,991,740,992,737,992,739],3001556,3066513⟩,
  ⟨7164,#v[1024,776,1023,765,1024,763,1024,765],3204100,3272439⟩,
  ⟨7391,#v[1056,800,1055,790,1056,788,1056,790],3410485,3482680⟩,
  ⟨7620,#v[1088,825,1087,817,1088,811,1088,816],3625216,3701099⟩,
  ⟨7847,#v[1120,851,1119,841,1120,836,1120,840],3844540,3924476⟩,
  ⟨8074,#v[1152,876,1151,864,1152,861,1152,866],4070306,4154424⟩,
  ⟨8299,#v[1184,902,1183,889,1184,883,1184,890],4300439,4389111⟩,
  ⟨8529,#v[1216,926,1215,915,1216,910,1216,915],4542226,4634820⟩,
  ⟨8755,#v[1248,953,1247,937,1248,934,1248,940],4786250,4883490⟩,
  ⟨8986,#v[1280,981,1279,963,1280,959,1280,964],5042270,5143441⟩,
  ⟨9213,#v[1312,1005,1311,989,1312,984,1312,988],5300355,5406180⟩,
  ⟨9442,#v[1344,1032,1343,1013,1344,1010,1344,1012],5567240,5677498⟩,
  ⟨9672,#v[1376,1060,1375,1036,1376,1033,1376,1040],5841888,5956588⟩,
  ⟨9902,#v[1408,1087,1407,1061,1408,1057,1408,1066],6123150,6242331⟩,
  ⟨10131,#v[1440,1111,1439,1087,1440,1087,1440,1087],6409758,6533546⟩,
  ⟨10367,#v[1472,1137,1471,1115,1472,1113,1472,1115],6711985,6839374⟩,
  ⟨10592,#v[1504,1163,1503,1139,1504,1138,1504,1137],7006608,7139537⟩,
  ⟨10819,#v[1536,1187,1535,1164,1536,1161,1536,1164],7310264,7448592⟩,
  ⟨11046,#v[1568,1210,1567,1190,1568,1186,1568,1189],7620360,7764142⟩,
  ⟨11274,#v[1600,1233,1599,1216,1600,1212,1600,1214],7938306,8087454⟩,
  ⟨11501,#v[1632,1257,1631,1242,1632,1236,1632,1239],8261313,8416119⟩,
  ⟨11732,#v[1664,1283,1663,1265,1664,1264,1664,1265],8596624,8756419⟩,
  ⟨11963,#v[1696,1307,1695,1291,1696,1291,1696,1291],8938605,9103458⟩,
  ⟨12191,#v[1728,1332,1727,1318,1728,1315,1728,1315],9282685,9453262⟩,
  ⟨12421,#v[1760,1357,1759,1343,1760,1341,1760,1341],9636368,9812380⟩,
  ⟨12655,#v[1792,1383,1791,1370,1792,1368,1792,1367],10002987,10183665⟩,
  ⟨12883,#v[1824,1409,1823,1397,1824,1393,1824,1389],10366790,10553426⟩,
  ⟨13109,#v[1856,1435,1855,1419,1856,1416,1856,1416],10733814,10927024⟩,
  ⟨13340,#v[1888,1462,1887,1443,1888,1441,1888,1443],11115556,11314341⟩,
  ⟨13566,#v[1920,1484,1919,1466,1920,1468,1920,1469],11495490,11701044⟩,
  ⟨13796,#v[1952,1509,1951,1494,1952,1494,1952,1492],11888704,12100168⟩,
  ⟨14024,#v[1984,1535,1983,1517,1984,1520,1984,1517],12285024,12502979⟩,
  ⟨14251,#v[2016,1558,2015,1544,2016,1547,2016,1539],12686063,12910810⟩,
  ⟨14484,#v[2048,1584,2047,1571,2048,1571,2048,1567],13104400,13334681⟩,
  ⟨14716,#v[2080,1609,2079,1597,2080,1598,2080,1593],13527684,13763783⟩,
  ⟨14948,#v[2112,1636,2111,1620,2112,1626,2112,1619],13957696,14199668⟩,
  ⟨15177,#v[2144,1662,2143,1643,2144,1650,2144,1647],14388745,14637448⟩,
  ⟨15406,#v[2176,1688,2175,1671,2176,1676,2176,1668],14826350,15081780⟩,
  ⟨15635,#v[2208,1713,2207,1694,2208,1703,2208,1694],15270510,15532816⟩,
  ⟨15867,#v[2240,1739,2239,1720,2240,1730,2240,1719],15727173,15995661⟩,
  ⟨16094,#v[2272,1762,2271,1745,2272,1754,2272,1746],16180506,16456606⟩,
  ⟨16322,#v[2304,1786,2303,1771,2304,1778,2304,1772],16642320,16925854⟩,
  ⟨16555,#v[2336,1811,2335,1798,2336,1804,2336,1799],17120975,17410701⟩,
  ⟨16790,#v[2368,1840,2367,1824,2368,1829,2368,1826],17610612,17906048⟩,
  ⟨17024,#v[2400,1867,2399,1851,2400,1854,2400,1853],18105024,18406505⟩,
  ⟨17251,#v[2432,1893,2431,1875,2432,1877,2432,1879],18591188,18900706⟩,
  ⟨17481,#v[2464,1918,2463,1901,2464,1902,2464,1905],19090345,19407156⟩,
  ⟨17711,#v[2496,1941,2495,1926,2496,1929,2496,1932],19596115,19920306⟩,
  ⟨17938,#v[2528,1966,2527,1951,2528,1953,2528,1957],20101772,20434277⟩,
  ⟨18168,#v[2560,1991,2559,1979,2560,1978,2560,1981],20620680,20960713⟩,
  ⟨18402,#v[2592,2019,2591,2004,2592,2005,2592,2007],21155400,21501897⟩,
  ⟨18632,#v[2624,2043,2623,2030,2624,2033,2624,2031],21687648,22041827⟩,
  ⟨18860,#v[2656,2069,2655,2051,2656,2059,2656,2058],22221796,22584371⟩,
  ⟨19091,#v[2688,2096,2687,2075,2688,2085,2688,2084],22769598,23139751⟩,
  ⟨19319,#v[2720,2118,2719,2101,2720,2110,2720,2111],23316826,23695568⟩,
  ⟨19550,#v[2752,2143,2751,2128,2752,2137,2752,2135],23877882,24264345⟩,
  ⟨19779,#v[2784,2171,2783,2152,2784,2162,2784,2159],24440664,24835557⟩,
  ⟨20011,#v[2816,2197,2815,2180,2816,2187,2816,2184],25017503,25419988⟩,
  ⟨20238,#v[2848,2225,2847,2204,2848,2209,2848,2209],25588422,26000173⟩,
  ⟨20469,#v[2880,2251,2879,2228,2880,2234,2880,2237],26176014,26595879⟩,
  ⟨20699,#v[2912,2278,2911,2253,2912,2259,2912,2262],26767689,27196027⟩,
  ⟨20934,#v[2944,2303,2943,2280,2944,2287,2944,2289],27379056,27814311⟩,
  ⟨21161,#v[2976,2327,2975,2308,2976,2311,2976,2312],27976165,28421012⟩,
  ⟨21388,#v[3008,2351,3007,2334,3008,2334,3008,2338],28579716,29034306⟩,
  ⟨21619,#v[3040,2377,3039,2360,3040,2359,3040,2364],29200514,29663588⟩,
  ⟨21851,#v[3072,2405,3071,2385,3072,2384,3072,2390],29830713,30302014⟩,
  ⟨22087,#v[3104,2433,3103,2412,3104,2410,3104,2417],30478680,30956905⟩,
  ⟨22319,#v[3136,2458,3135,2438,3136,2437,3136,2443],31122451,31609020⟩,
  ⟨22549,#v[3168,2485,3167,2463,3168,2461,3168,2469],31767314,32263020⟩,
  ⟨22782,#v[3200,2512,3199,2492,3200,2486,3200,2493],32427330,32931128⟩,
  ⟨23011,#v[3232,2535,3231,2517,3232,2513,3232,2519],33082628,33596070⟩,
  ⟨23242,#v[3264,2561,3263,2542,3264,2539,3264,2545],33750290,34272747⟩,
  ⟨23472,#v[3296,2585,3295,2567,3296,2563,3296,2574],34421688,34953651⟩,
  ⟨23706,#v[3328,2610,3327,2595,3328,2590,3328,2600],35111550,35651562⟩,
  ⟨23932,#v[3360,2632,3359,2622,3360,2615,3360,2624],35784324,36335378⟩,
  ⟨24161,#v[3392,2658,3391,2645,3392,2642,3392,2649],36472540,37033676⟩,
  ⟨24399,#v[3424,2685,3423,2672,3424,2671,3424,2676],37194751,37762676⟩,
  ⟨24632,#v[3456,2711,3455,2701,3456,2698,3456,2699],37908648,38485247⟩,
  ⟨24859,#v[3488,2736,3487,2725,3488,2723,3488,2724],38610689,39198351⟩,
  ⟨25090,#v[3520,2762,3519,2751,3520,2750,3520,2748],39331712,39928986⟩,
  ⟨25324,#v[3552,2789,3551,2775,3552,2777,3552,2776],40068900,40674743⟩,
  ⟨25548,#v[3584,2816,3583,2799,3584,2798,3584,2800],40780996,41399346⟩,
  ⟨25779,#v[3616,2842,3615,2826,3616,2825,3616,2823],41521914,42150096⟩,
  ⟨26012,#v[3648,2867,3647,2851,3648,2851,3648,2852],42276004,42913397⟩,
  ⟨26241,#v[3680,2895,3679,2876,3680,2877,3680,2874],43023760,43671922⟩,
  ⟨26475,#v[3712,2922,3711,2902,3712,2903,3712,2901],43794615,44451692⟩,
  ⟨26710,#v[3744,2948,3743,2928,3744,2930,3744,2929],44575652,45241316⟩,
  ⟨26941,#v[3776,2974,3775,2954,3776,2955,3776,2955],45350123,46026040⟩,
  ⟨27176,#v[3808,3003,3807,2979,3808,2982,3808,2981],46144848,46829433⟩,
  ⟨27406,#v[3840,3026,3839,3006,3840,3006,3840,3009],46929350,47624790⟩,
  ⟨27638,#v[3872,3053,3871,3032,3872,3029,3872,3037],47727372,48432913⟩,
  ⟨27867,#v[3904,3078,3903,3057,3904,3057,3904,3060],48521673,49238553⟩,
  ⟨28100,#v[3936,3105,3935,3084,3936,3081,3936,3087],49336576,50063259⟩,
  ⟨28330,#v[3968,3130,3967,3109,3968,3109,3968,3111],50147642,50885423⟩,
  ⟨28568,#v[4000,3157,3999,3135,4000,3138,4000,3139],50993880,51739453⟩,
  ⟨28797,#v[4032,3185,4031,3159,4032,3161,4032,3165],51814803,52572108⟩,
  ⟨29023,#v[4064,3208,4063,3182,4064,3187,4064,3191],52631397,53401826⟩,
  ⟨29256,#v[4096,3234,4095,3207,4096,3212,4096,3220],53479968,54260604⟩,
  ⟨29484,#v[4128,3262,4127,3232,4128,3235,4128,3244],54316900,55109960⟩,
  ⟨29718,#v[4160,3290,4159,3258,4160,3262,4160,3269],55182612,55985486⟩,
  ⟨29946,#v[4192,3314,4191,3286,4192,3286,4192,3293],56032710,56848142⟩,
  ⟨30173,#v[4224,3338,4223,3313,4224,3310,4224,3317],56885535,57714080⟩,
  ⟨30406,#v[4256,3364,4255,3339,4256,3337,4256,3343],57767600,58606655⟩,
  ⟨30638,#v[4288,3391,4287,3364,4288,3362,4288,3370],58652622,59502750⟩,
  ⟨30868,#v[4320,3416,4319,3393,4320,3388,4320,3392],59536656,60398716⟩,
  ⟨31100,#v[4352,3444,4351,3419,4352,3415,4352,3415],60435076,61308249⟩,
  ⟨31334,#v[4384,3471,4383,3443,4384,3442,4384,3443],61348056,62231603⟩,
  ⟨31564,#v[4416,3496,4415,3466,4416,3469,4416,3470],62252100,63147954⟩,
  ⟨31796,#v[4448,3521,4447,3492,4448,3495,4448,3497],63170704,64077989⟩,
  ⟨32032,#v[4480,3547,4479,3519,4480,3523,4480,3524],64112048,65028905⟩,
  ⟨32263,#v[4512,3573,4511,3544,4512,3550,4512,3549],65040192,65969041⟩,
  ⟨32495,#v[4544,3598,4543,3570,4544,3576,4544,3576],65979067,66919552⟩,
  ⟨32726,#v[4576,3624,4575,3596,4576,3603,4576,3600],66920580,67873188⟩,
  ⟨32956,#v[4608,3648,4607,3622,4608,3627,4608,3628],67864644,68830050⟩,
  ⟨33186,#v[4640,3675,4639,3647,4640,3651,4640,3654],68815320,69793567⟩,
  ⟨33418,#v[4672,3699,4671,3672,4672,3677,4672,3683],69780962,70771185⟩,
  ⟨33647,#v[4704,3725,4703,3697,4704,3702,4704,3708],70740715,71744418⟩,
  ⟨33882,#v[4736,3754,4735,3724,4736,3728,4736,3733],71732430,72746674⟩,
  ⟨34119,#v[4768,3782,4767,3751,4768,3756,4768,3759],72739576,73763406⟩,
  ⟨34348,#v[4800,3805,4799,3780,4800,3781,4800,3783],73719396,74756895⟩,
  ⟨34584,#v[4832,3832,4831,3808,4832,3807,4832,3810],74736024,75783760⟩,
  ⟨34814,#v[4864,3859,4863,3832,4864,3833,4864,3835],75733506,76794585⟩,
  ⟨35044,#v[4896,3882,4895,3857,4896,3861,4896,3861],76737600,77812119⟩,
  ⟨35274,#v[4928,3908,4927,3884,4928,3885,4928,3886],77748306,78836340⟩,
  ⟨35508,#v[4960,3938,4959,3909,4960,3913,4960,3909],78783376,79882839⟩,
  ⟨35739,#v[4992,3965,4991,3938,4992,3937,4992,3932],79811889,80924430⟩,
  ⟨35970,#v[5024,3990,5023,3965,5024,3964,5024,3956],80847072,81972804⟩,
  ⟨36208,#v[5056,4017,5055,3994,5056,3990,5056,3984],81920600,83055948⟩,
  ⟨36441,#v[5088,4045,5087,4019,5088,4018,5088,4008],82978435,84126014⟩,
  ⟨36672,#v[5120,4073,5119,4043,5120,4044,5120,4033],84033888,85194861⟩,
  ⟨36902,#v[5152,4096,5151,4070,5152,4069,5152,4060],85091400,86266494⟩,
  ⟨37135,#v[5184,4125,5183,4095,5184,4092,5184,4088],86169447,87357084⟩,
  ⟨37365,#v[5216,4150,5215,4118,5216,4120,5216,4114],87240270,88442140⟩,
  ⟨37593,#v[5248,4172,5247,4146,5248,4147,5248,4137],88308307,89525538⟩,
  ⟨37823,#v[5280,4198,5279,4170,5280,4172,5280,4164],89392297,90623952⟩,
  ⟨38050,#v[5312,4223,5311,4191,5312,4198,5312,4191],90468632,91716475⟩,
  ⟨38281,#v[5344,4248,5343,4217,5344,4223,5344,4218],91570545,92832439⟩,
  ⟨38513,#v[5376,4274,5375,4243,5376,4248,5376,4245],92683942,93959394⟩,
  ⟨38749,#v[5408,4303,5407,4272,5408,4272,5408,4271],93823439,95110209⟩,
  ⟨38985,#v[5440,4330,5439,4296,5440,4302,5440,4298],94969897,96268052⟩,
  ⟨39219,#v[5472,4356,5471,4324,5472,4327,5472,4325],96113514,97424272⟩,
  ⟨39449,#v[5504,4380,5503,4350,5504,4351,5504,4353],97244251,98570014⟩,
  ⟨39677,#v[5536,4404,5535,4375,5536,4378,5536,4377],98371683,99713578⟩,
  ⟨39913,#v[5568,4432,5567,4402,5568,4403,5568,4405],99545517,100899078⟩,
  ⟨40144,#v[5600,4457,5599,4427,5600,4428,5600,4433],100701224,102069437⟩,
  ⟨40378,#v[5632,4487,5631,4451,5632,4455,5632,4458],101878742,103259835⟩,
  ⟨40612,#v[5664,4513,5663,4477,5664,4482,5664,4485],103063104,104457183⟩,
  ⟨40845,#v[5696,4537,5695,4505,5696,4507,5696,4513],104249205,105656956⟩,
  ⟨41078,#v[5728,4563,5727,4530,5728,4534,5728,4540],105442092,106863552⟩,
  ⟨41313,#v[5760,4590,5759,4557,5760,4559,5760,4568],106652092,108086163⟩,
  ⟨41545,#v[5792,4620,5791,4582,5792,4582,5792,4594],107853417,109301948⟩,
  ⟨41777,#v[5824,4648,5823,4609,5824,4608,5824,4617],109061470,110524392⟩,
  ⟨42008,#v[5856,4674,5855,4633,5856,4638,5856,4640],110271000,111748974⟩,
  ⟨42246,#v[5888,4701,5887,4662,5888,4662,5888,4670],111524160,113013226⟩,
  ⟨42477,#v[5920,4728,5919,4690,5920,4686,5920,4694],112747233,114251532⟩,
  ⟨42708,#v[5952,4753,5951,4715,5952,4713,5952,4720],113976976,115496659⟩,
  ⟨42938,#v[5984,4778,5983,4742,5984,4737,5984,4746],115208022,116743786⟩,
  ⟨43172,#v[6016,4803,6015,4770,6016,4764,6016,4772],116467264,118016676⟩,
  ⟨43407,#v[6048,4830,6047,4795,6048,4792,6048,4799],117738775,119301322⟩,
  ⟨43638,#v[6080,4856,6079,4820,6080,4818,6080,4825],118995372,120573600⟩,
  ⟨43867,#v[6112,4881,6111,4847,6112,4843,6112,4849],120247673,121842854⟩,
  ⟨44101,#v[6144,4907,6143,4872,6144,4869,6144,4878],121534088,123143298⟩,
  ⟨44333,#v[6176,4932,6175,4898,6176,4896,6176,4904],122816265,124440736⟩,
  ⟨44564,#v[6208,4957,6207,4921,6208,4923,6208,4932],124099600,125740119⟩,
  ⟨44796,#v[6240,4986,6239,4946,6240,4949,6240,4956],125395204,127051090⟩,
  ⟨45024,#v[6272,5012,6271,4973,6272,4974,6272,4978],126675024,128348862⟩,
  ⟨45257,#v[6304,5038,6303,5000,6304,5002,6304,5002],127989625,129678300⟩,
  ⟨45492,#v[6336,5066,6335,5026,6336,5031,6336,5026],129322384,131024642⟩,
  ⟨45728,#v[6368,5091,6367,5053,6368,5057,6368,5056],130667760,132383229⟩,
  ⟨45961,#v[6400,5117,6399,5081,6400,5082,6400,5082],132002865,133733436⟩,
  ⟨46191,#v[6432,5143,6431,5107,6432,5108,6432,5106],133327435,135075098⟩,
  ⟨46421,#v[6464,5169,6463,5134,6464,5135,6464,5128],134658618,136423386⟩,
  ⟨46653,#v[6496,5195,6495,5160,6496,5159,6496,5156],136008075,137788900⟩,
  ⟨46885,#v[6528,5219,6527,5186,6528,5186,6528,5183],137364260,139161185⟩,
  ⟨47122,#v[6560,5243,6559,5212,6560,5214,6560,5214],138756620,140566450⟩,
  ⟨47352,#v[6592,5267,6591,5239,6592,5241,6592,5238],140114568,141941889⟩,
  ⟨47585,#v[6624,5295,6623,5267,6624,5265,6624,5263],141496972,143339844⟩,
  ⟨47816,#v[6656,5320,6655,5295,6656,5288,6656,5290],142874208,144734120⟩,
  ⟨48051,#v[6688,5347,6687,5322,6688,5315,6688,5316],144282138,146156394⟩,
  ⟨48283,#v[6720,5372,6719,5350,6720,5341,6720,5341],145678865,147569562⟩,
  ⟨48513,#v[6752,5397,6751,5375,6752,5368,6752,5366],147070192,148978806⟩,
  ⟨48752,#v[6784,5425,6783,5401,6784,5395,6784,5396],148522968,150443439⟩,
  ⟨48980,#v[6816,5450,6815,5425,6816,5419,6816,5423],149915536,151855505⟩,
  ⟨49211,#v[6848,5476,6847,5452,6848,5446,6848,5446],151333053,153290400⟩,
  ⟨49447,#v[6880,5504,6879,5480,6880,5470,6880,5474],152788140,154759536⟩,
  ⟨49680,#v[6912,5530,6911,5504,6912,5497,6912,5502],154231560,156219212⟩,
  ⟨49915,#v[6944,5557,6943,5532,6944,5523,6944,5528],155694245,157696716⟩,
  ⟨50146,#v[6976,5582,6975,5557,6976,5550,6976,5554],157138760,159158978⟩,
  ⟨50376,#v[7008,5607,7007,5584,7008,5574,7008,5580],158583648,160622388⟩,
  ⟨50609,#v[7040,5635,7039,5609,7040,5600,7040,5606],160054126,162109330⟩,
  ⟨50839,#v[7072,5659,7071,5638,7072,5625,7072,5630],161512326,163586144⟩,
  ⟨51069,#v[7104,5686,7103,5664,7104,5651,7104,5653],162977139,165069646⟩,
  ⟨51300,#v[7136,5710,7135,5691,7136,5676,7136,5680],164454976,166565636⟩,
  ⟨51530,#v[7168,5737,7167,5713,7168,5703,7168,5706],165933042,168062673⟩,
  ⟨51765,#v[7200,5766,7199,5740,7200,5728,7200,5732],167450070,169595032⟩,
  ⟨51994,#v[7232,5789,7231,5768,7232,5753,7232,5757],168935006,171099761⟩,
  ⟨52227,#v[7264,5816,7263,5792,7264,5779,7264,5785],170452608,172634392⟩,
  ⟨52460,#v[7296,5840,7295,5819,7296,5807,7296,5811],171976996,174175813⟩,
  ⟨52692,#v[7328,5865,7327,5844,7328,5834,7328,5838],173501584,175718278⟩,
  ⟨52931,#v[7360,5896,7359,5872,7360,5860,7360,5864],175079208,177308544⟩,
  ⟨53157,#v[7392,5921,7391,5896,7392,5883,7392,5890],176577588,178829402⟩,
  ⟨53389,#v[7424,5947,7423,5925,7424,5908,7424,5914],178122389,180392162⟩,
  ⟨53620,#v[7456,5971,7455,5951,7456,5934,7456,5941],179667216,181955905⟩,
  ⟨53854,#v[7488,5999,7487,5975,7488,5963,7488,5966],181238906,183544271⟩,
  ⟨54087,#v[7520,6026,7519,6002,7520,5986,7520,5994],182810680,185133576⟩,
  ⟨54322,#v[7552,6050,7551,6031,7552,6013,7552,6021],184402820,186741757⟩,
  ⟨54556,#v[7584,6075,7583,6058,7584,6040,7584,6048],185995044,188350864⟩,
  ⟨54787,#v[7616,6101,7615,6084,7616,6065,7616,6074],187573568,189948614⟩,
  ⟨55024,#v[7648,6124,7647,6111,7648,6096,7648,6102],189200024,191589816⟩,
  ⟨55261,#v[7680,6153,7679,6135,7680,6123,7680,6131],190833503,193238088⟩,
  ⟨55488,#v[7712,6178,7711,6159,7712,6151,7712,6153],192404640,194831707⟩,
  ⟨55726,#v[7744,6209,7743,6188,7744,6174,7744,6180],194058830,196499916⟩,
  ⟨55955,#v[7776,6234,7775,6213,7776,6202,7776,6203],195657150,198119328⟩,
  ⟨56194,#v[7808,6261,7807,6240,7808,6233,7808,6229],197332256,199807801⟩,
  ⟨56426,#v[7840,6289,7839,6263,7840,6257,7840,6258],198965130,201459673⟩,
  ⟨56660,#v[7872,6313,7871,6288,7872,6286,7872,6286],200618896,203130910⟩,
  ⟨56896,#v[7904,6342,7903,6314,7904,6313,7904,6312],202293728,204821610⟩,
  ⟨57125,#v[7936,6365,7935,6340,7936,6340,7936,6337],203925540,206474925⟩,
  ⟨57351,#v[7968,6389,7967,6366,7968,6366,7968,6359],205542400,208115719⟩,
  ⟨57587,#v[8000,6413,7999,6396,8000,6392,8000,6387],207237618,209827063⟩,
  ⟨57822,#v[8032,6441,8031,6422,8032,6418,8032,6414],208932570,211538954⟩,
  ⟨58059,#v[8064,6471,8063,6449,8064,6445,8064,6439],210648939,213270638⟩,
  ⟨58294,#v[8096,6497,8095,6476,8096,6471,8096,6467],212357756,214996535⟩,
  ⟨58529,#v[8128,6523,8127,6504,8128,6498,8128,6493],214073476,216729343⟩,
  ⟨58759,#v[8160,6551,8159,6528,8160,6523,8160,6518],215759376,218436442⟩,
  ⟨58994,#v[8192,6578,8191,6557,8192,6549,8192,6543],217488756,220182991⟩
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ck8_0 : Batch (by decide : 0 < 8) ledger8 0 4 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ck8_4 : Batch (by decide : 0 < 8) ledger8 4 4 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ck8_8 : Batch (by decide : 0 < 8) ledger8 8 4 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ck8_12 : Batch (by decide : 0 < 8) ledger8 12 4 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ck8_16 : Batch (by decide : 0 < 8) ledger8 16 4 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ck8_20 : Batch (by decide : 0 < 8) ledger8 20 4 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ck8_24 : Batch (by decide : 0 < 8) ledger8 24 4 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ck8_28 : Batch (by decide : 0 < 8) ledger8 28 4 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ck8_32 : Batch (by decide : 0 < 8) ledger8 32 4 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ck8_36 : Batch (by decide : 0 < 8) ledger8 36 4 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ck8_40 : Batch (by decide : 0 < 8) ledger8 40 4 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ck8_44 : Batch (by decide : 0 < 8) ledger8 44 4 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ck8_48 : Batch (by decide : 0 < 8) ledger8 48 4 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ck8_52 : Batch (by decide : 0 < 8) ledger8 52 4 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ck8_56 : Batch (by decide : 0 < 8) ledger8 56 4 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ck8_60 : Batch (by decide : 0 < 8) ledger8 60 4 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ck8_64 : Batch (by decide : 0 < 8) ledger8 64 4 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ck8_68 : Batch (by decide : 0 < 8) ledger8 68 4 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ck8_72 : Batch (by decide : 0 < 8) ledger8 72 4 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ck8_76 : Batch (by decide : 0 < 8) ledger8 76 4 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ck8_80 : Batch (by decide : 0 < 8) ledger8 80 4 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ck8_84 : Batch (by decide : 0 < 8) ledger8 84 4 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ck8_88 : Batch (by decide : 0 < 8) ledger8 88 4 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ck8_92 : Batch (by decide : 0 < 8) ledger8 92 4 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ck8_96 : Batch (by decide : 0 < 8) ledger8 96 4 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ck8_100 : Batch (by decide : 0 < 8) ledger8 100 4 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ck8_104 : Batch (by decide : 0 < 8) ledger8 104 4 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ck8_108 : Batch (by decide : 0 < 8) ledger8 108 4 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ck8_112 : Batch (by decide : 0 < 8) ledger8 112 4 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ck8_116 : Batch (by decide : 0 < 8) ledger8 116 4 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ck8_120 : Batch (by decide : 0 < 8) ledger8 120 4 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ck8_124 : Batch (by decide : 0 < 8) ledger8 124 4 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ck8_128 : Batch (by decide : 0 < 8) ledger8 128 4 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ck8_132 : Batch (by decide : 0 < 8) ledger8 132 4 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ck8_136 : Batch (by decide : 0 < 8) ledger8 136 4 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ck8_140 : Batch (by decide : 0 < 8) ledger8 140 4 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ck8_144 : Batch (by decide : 0 < 8) ledger8 144 4 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ck8_148 : Batch (by decide : 0 < 8) ledger8 148 4 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ck8_152 : Batch (by decide : 0 < 8) ledger8 152 4 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ck8_156 : Batch (by decide : 0 < 8) ledger8 156 4 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ck8_160 : Batch (by decide : 0 < 8) ledger8 160 4 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ck8_164 : Batch (by decide : 0 < 8) ledger8 164 4 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ck8_168 : Batch (by decide : 0 < 8) ledger8 168 4 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ck8_172 : Batch (by decide : 0 < 8) ledger8 172 4 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ck8_176 : Batch (by decide : 0 < 8) ledger8 176 4 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ck8_180 : Batch (by decide : 0 < 8) ledger8 180 4 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ck8_184 : Batch (by decide : 0 < 8) ledger8 184 4 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ck8_188 : Batch (by decide : 0 < 8) ledger8 188 4 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ck8_192 : Batch (by decide : 0 < 8) ledger8 192 4 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ck8_196 : Batch (by decide : 0 < 8) ledger8 196 4 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ck8_200 : Batch (by decide : 0 < 8) ledger8 200 4 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ck8_204 : Batch (by decide : 0 < 8) ledger8 204 4 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ck8_208 : Batch (by decide : 0 < 8) ledger8 208 4 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ck8_212 : Batch (by decide : 0 < 8) ledger8 212 4 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ck8_216 : Batch (by decide : 0 < 8) ledger8 216 4 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ck8_220 : Batch (by decide : 0 < 8) ledger8 220 4 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ck8_224 : Batch (by decide : 0 < 8) ledger8 224 4 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ck8_228 : Batch (by decide : 0 < 8) ledger8 228 4 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ck8_232 : Batch (by decide : 0 < 8) ledger8 232 4 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ck8_236 : Batch (by decide : 0 < 8) ledger8 236 4 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ck8_240 : Batch (by decide : 0 < 8) ledger8 240 4 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ck8_244 : Batch (by decide : 0 < 8) ledger8 244 4 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ck8_248 : Batch (by decide : 0 < 8) ledger8 248 4 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ck8_252 : Batch (by decide : 0 < 8) ledger8 252 4 := by
  decide +kernel

private theorem all8 (i : ℕ) (hi : i < 256) : Link (by decide : 0 < 8) ledger8 i := by
  have hg : i / 4 < 64 := by omega
  interval_cases h : i / 4
  · exact batch_link _ _ ck8_0 (by omega) (by omega)
  · exact batch_link _ _ ck8_4 (by omega) (by omega)
  · exact batch_link _ _ ck8_8 (by omega) (by omega)
  · exact batch_link _ _ ck8_12 (by omega) (by omega)
  · exact batch_link _ _ ck8_16 (by omega) (by omega)
  · exact batch_link _ _ ck8_20 (by omega) (by omega)
  · exact batch_link _ _ ck8_24 (by omega) (by omega)
  · exact batch_link _ _ ck8_28 (by omega) (by omega)
  · exact batch_link _ _ ck8_32 (by omega) (by omega)
  · exact batch_link _ _ ck8_36 (by omega) (by omega)
  · exact batch_link _ _ ck8_40 (by omega) (by omega)
  · exact batch_link _ _ ck8_44 (by omega) (by omega)
  · exact batch_link _ _ ck8_48 (by omega) (by omega)
  · exact batch_link _ _ ck8_52 (by omega) (by omega)
  · exact batch_link _ _ ck8_56 (by omega) (by omega)
  · exact batch_link _ _ ck8_60 (by omega) (by omega)
  · exact batch_link _ _ ck8_64 (by omega) (by omega)
  · exact batch_link _ _ ck8_68 (by omega) (by omega)
  · exact batch_link _ _ ck8_72 (by omega) (by omega)
  · exact batch_link _ _ ck8_76 (by omega) (by omega)
  · exact batch_link _ _ ck8_80 (by omega) (by omega)
  · exact batch_link _ _ ck8_84 (by omega) (by omega)
  · exact batch_link _ _ ck8_88 (by omega) (by omega)
  · exact batch_link _ _ ck8_92 (by omega) (by omega)
  · exact batch_link _ _ ck8_96 (by omega) (by omega)
  · exact batch_link _ _ ck8_100 (by omega) (by omega)
  · exact batch_link _ _ ck8_104 (by omega) (by omega)
  · exact batch_link _ _ ck8_108 (by omega) (by omega)
  · exact batch_link _ _ ck8_112 (by omega) (by omega)
  · exact batch_link _ _ ck8_116 (by omega) (by omega)
  · exact batch_link _ _ ck8_120 (by omega) (by omega)
  · exact batch_link _ _ ck8_124 (by omega) (by omega)
  · exact batch_link _ _ ck8_128 (by omega) (by omega)
  · exact batch_link _ _ ck8_132 (by omega) (by omega)
  · exact batch_link _ _ ck8_136 (by omega) (by omega)
  · exact batch_link _ _ ck8_140 (by omega) (by omega)
  · exact batch_link _ _ ck8_144 (by omega) (by omega)
  · exact batch_link _ _ ck8_148 (by omega) (by omega)
  · exact batch_link _ _ ck8_152 (by omega) (by omega)
  · exact batch_link _ _ ck8_156 (by omega) (by omega)
  · exact batch_link _ _ ck8_160 (by omega) (by omega)
  · exact batch_link _ _ ck8_164 (by omega) (by omega)
  · exact batch_link _ _ ck8_168 (by omega) (by omega)
  · exact batch_link _ _ ck8_172 (by omega) (by omega)
  · exact batch_link _ _ ck8_176 (by omega) (by omega)
  · exact batch_link _ _ ck8_180 (by omega) (by omega)
  · exact batch_link _ _ ck8_184 (by omega) (by omega)
  · exact batch_link _ _ ck8_188 (by omega) (by omega)
  · exact batch_link _ _ ck8_192 (by omega) (by omega)
  · exact batch_link _ _ ck8_196 (by omega) (by omega)
  · exact batch_link _ _ ck8_200 (by omega) (by omega)
  · exact batch_link _ _ ck8_204 (by omega) (by omega)
  · exact batch_link _ _ ck8_208 (by omega) (by omega)
  · exact batch_link _ _ ck8_212 (by omega) (by omega)
  · exact batch_link _ _ ck8_216 (by omega) (by omega)
  · exact batch_link _ _ ck8_220 (by omega) (by omega)
  · exact batch_link _ _ ck8_224 (by omega) (by omega)
  · exact batch_link _ _ ck8_228 (by omega) (by omega)
  · exact batch_link _ _ ck8_232 (by omega) (by omega)
  · exact batch_link _ _ ck8_236 (by omega) (by omega)
  · exact batch_link _ _ ck8_240 (by omega) (by omega)
  · exact batch_link _ _ ck8_244 (by omega) (by omega)
  · exact batch_link _ _ ck8_248 (by omega) (by omega)
  · exact batch_link _ _ ck8_252 (by omega) (by omega)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem finite_prefix : OMA.R_oeis_a203529_R1_H1_R1_H1_R1.H1 := by
  intro x q hx hq
  rcases hq with rfl | rfl
  · exact all_from_links (Or.inl rfl) (by decide) ledger4 (by rfl) all4 x hx
  · exact all_from_links (Or.inr rfl) (by decide) ledger8 (by rfl) all8 x hx

end A203529PrefixCertificate

theorem OMA.solution : OMA.R_oeis_a203529_R1_H1_R1_H1_R1.H1 :=
  A203529PrefixCertificate.finite_prefix
