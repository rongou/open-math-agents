import OMAReductions.R_oeis_a131615_R1
import Mathlib

/- Combined proof assembled from the merged child components. Credits to the original authors. -/


/-!
# A131615: two 128-digit counts suffice on the finite interval

The units digit covers every exponent congruent to 3 modulo 4. In the two
remaining orbits (even exponents, and exponents congruent to 1 modulo 4),
the lists below certify 838 and 424 distinct exponents, respectively, with
no 7 in the lowest 128 digits and a 7 by the 202nd digit. Consequently only
two upper bounds are required. They use no digit above position 127 and
can be checked by iterating multiplication by 9 or 81 modulo 10^128.

Credit: @IvanWest33. The numerical search supplied witnesses. Their
distinctness, both digit tests, and the cardinality argument are checked here.
-/
namespace OMA.R_oeis_a131615_R1_H1_R1

def H1 : Prop :=
  ((Finset.Icc 40000 1000000000).filter fun k =>
    k % 2 = 0 ∧ ∀ i : Fin 128, 3^k / 10^i.val % 10 ≠ 7).card ≤ 838

def H2 : Prop :=
  ((Finset.Icc 40000 1000000000).filter fun k =>
    k % 4 = 1 ∧ ∀ i : Fin 128, 3^k / 10^i.val % 10 ≠ 7).card ≤ 424

section

private theorem digit_of_absence (j : ℕ) : ∀ x : ℕ, 7 ∉ Nat.digits 10 x → x / 10^j % 10 ≠ 7 := by
  induction j with
  | zero =>
    intro x absent
    rcases Nat.eq_zero_or_pos x with rfl | pos
    · simp
    · rw [Nat.digits_def' (by decide) pos, List.mem_cons, not_or] at absent
      simpa using Ne.symm absent.1
  | succ j ih =>
    intro x absent
    rcases Nat.eq_zero_or_pos x with rfl | pos
    · simp
    · rw [Nat.digits_def' (by decide) pos, List.mem_cons, not_or] at absent
      simpa only [Nat.div_div_eq_div_mul, pow_succ'] using ih (x/10) absent.2

private theorem digit_mod (x i d : ℕ) (h : i < d) :
    x % 10^d / 10^i % 10 = x / 10^i % 10 := by
  obtain ⟨b,rfl⟩ : ∃ b, d = i + (b+1) := ⟨d-i-1, by omega⟩
  rw [pow_add, Nat.mod_mul_right_div_self, pow_succ,
    Nat.mod_mod_of_dvd _ (dvd_mul_left 10 (10^b))]

private theorem binary_power (f : ℕ → ℕ → ℕ)
    (zero : ∀ k, f 0 k = 1)
    (step : ∀ n k, f (n+1) k = (f n (k/2))^2 * (if k%2=0 then 1 else 3) % 10^202)
    (n k : ℕ) (h : k < 2^n) : f n k = 3^k % 10^202 := by
  induction n generalizing k with
  | zero =>
    have : k=0 := by simpa using h
    subst k
    rw [zero]
    decide
  | succ n ih =>
    rw [pow_succ] at h
    rw [step, ih _ (by omega)]
    have e : 3^k = (3^(k/2))^2 * (if k%2=0 then 1 else 3) := by
      by_cases p : k%2=0
      · rw [if_pos p, mul_one, ← pow_mul]; congr 1; omega
      · rw [if_neg p, ← pow_mul, ← pow_succ]; congr 1; omega
    exact ((Nat.mod_modEq _ _).pow 2 |>.mul_right _).trans (congrArg (· % 10^202) e.symm : _)

private theorem clear_iff (clear : ℕ → ℕ → Bool)
    (zero : ∀ x, clear 0 x = true)
    (step : ∀ d x, clear (d+1) x = (decide (x%10 ≠ 7) && clear d (x/10)))
    (d x : ℕ) : clear d x = true ↔ ∀ i < d, x / 10^i % 10 ≠ 7 := by
  induction d generalizing x with
  | zero => simp [zero]
  | succ d ih =>
    rw [step, Bool.and_eq_true, decide_eq_true_eq, ih]
    constructor
    · rintro ⟨h0,ht⟩ (_|i) hi
      · simpa using h0
      · simpa only [Nat.div_div_eq_div_mul, pow_succ'] using ht i (by omega)
    · intro h
      refine ⟨by simpa using h 0 (by omega), ?_⟩
      intro i hi
      simpa only [Nat.div_div_eq_div_mul, pow_succ'] using h (i+1) (by omega)

private theorem exhaust (P : ℕ → Prop) [DecidablePred P] (xs : List ℕ)
    (nd : xs.Nodup) (n : ℕ) (size : xs.length = n)
    (upper : ((Finset.Icc 40000 1000000000).filter fun k =>
      P k ∧ ∀ i : Fin 128, 3^k/10^i.val%10 ≠ 7).card ≤ n)
    (valid : ∀ k ∈ xs, (40000 ≤ k ∧ k ≤ 1000000000) ∧ P k ∧
      (∀ i : Fin 128, 3^k/10^i.val%10 ≠ 7) ∧ 7 ∈ Nat.digits 10 (3^k))
    (k : ℕ) (lo : 40000 ≤ k) (hi : k ≤ 1000000000) (phase : P k) :
    7 ∈ Nat.digits 10 (3^k) := by
  let candidates := (Finset.Icc 40000 1000000000).filter fun k =>
    P k ∧ ∀ i : Fin 128, 3^k/10^i.val%10 ≠ 7
  have sub : xs.toFinset ⊆ candidates := by
    intro t ht
    have v := valid t (List.mem_toFinset.mp ht)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr v.1, v.2.1, v.2.2.1⟩
  have eq := Finset.eq_of_subset_of_card_le sub
    (by rwa [List.toFinset_card_of_nodup nd, size] : candidates.card ≤ xs.toFinset.card)
  by_contra absent
  have mem : k ∈ candidates := Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨lo,hi⟩, phase, fun i => digit_of_absence _ _ absent⟩
  exact absent (valid k (List.mem_toFinset.mp (eq.symm ▸ mem))).2.2.2

end

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem main : H1 → H2 → OMA.R_oeis_a131615_R1.H1 := by
  intro hEven hOne k lo hi
  change k ≤ 1000000000 at hi
  let f : ℕ → ℕ → ℕ := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1)
    (fun _ prev k => (prev (k/2))^2 * (if k%2=0 then 1 else 3) % 10^202)
  let clear : ℕ → ℕ → Bool := Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
    (fun _ prev x => decide (x%10 ≠ 7) && prev (x/10))
  let good (b r t : ℕ) := decide (40000 ≤ t ∧ t ≤ 1000000000 ∧ t%b=r) &&
    clear 128 (f 30 t) && !clear 202 (f 30 t)
  have sound (b r t : ℕ) (h : good b r t = true) :
      (40000 ≤ t ∧ t ≤ 1000000000) ∧ t%b=r ∧
      (∀ i : Fin 128, 3^t/10^i.val%10 ≠ 7) ∧ 7 ∈ Nat.digits 10 (3^t) := by
    simp only [good, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨a,ub,res⟩,short⟩,long⟩ := h
    have power := binary_power f (fun _ => rfl) (fun _ _ => rfl) 30 t (by omega)
    have iffClear := clear_iff clear (fun _ => rfl) (fun _ _ => rfl)
    rw [power, iffClear] at short
    refine ⟨⟨a,ub⟩,res,fun i => ?_,?_⟩
    · have small := short i.val i.isLt
      rwa [digit_mod _ _ _ (by have := i.isLt; omega)] at small
    · by_contra absent
      have miss : clear 202 (f 30 t) = true := by
        rw [power, iffClear]
        intro i hlt
        rw [digit_mod _ _ _ hlt]
        exact digit_of_absence _ _ absent
      simp_all
  by_cases even : k%2=0
  · let xs : List ℕ := [
      70386, 2954772, 3439646, 6542848, 7561008, 8343496, 8621512, 9218994,
      9315562, 11143214, 11193980, 16289536, 17361220, 18227934, 18647450, 18992644,
      19597182, 21125992, 21960448, 22251340, 23125608, 23342452, 23397888, 26811822,
      28631890, 28901208, 30203562, 31695096, 35639014, 36343828, 38349182, 38576852,
      43868310, 44125534, 45000586, 46174236, 47902014, 47907208, 49261240, 49414124,
      49572882, 51004098, 52837232, 53435058, 54470418, 54649200, 55357682, 55944350,
      56373628, 58452154, 58468340, 59908308, 60657802, 61435346, 63025688, 65458510,
      65815956, 67124226, 67326998, 68772442, 69831134, 71773708, 73285710, 75733536,
      78465258, 83685994, 83924228, 84486336, 85129656, 87386330, 90193392, 90915578,
      91290204, 92711688, 92892266, 93843542, 94899988, 99054696, 100774226, 103393626,
      104501680, 104609514, 106705730, 107423414, 107466086, 108152098, 111545318, 113118676,
      113679256, 113760288, 114891822, 114897756, 114966722, 115188202, 116983396, 119190026,
      124912770, 127721250, 129063278, 129147170, 129404318, 135440132, 136207428, 136450928,
      139074902, 139372860, 140233298, 140615940, 141564784, 141672838, 141770662, 146118566,
      147149472, 149020280, 149792376, 149975370, 150532608, 151791194, 151981218, 154049862,
      155454508, 155764172, 155872402, 156206830, 158881296, 163805522, 165529212, 165904452,
      168527820, 169863182, 172144288, 172838238, 174131658, 174575232, 174691678, 181084598,
      182215554, 184046708, 187850524, 188031852, 189666588, 190671214, 191027440, 191544578,
      191605402, 191938742, 195112200, 196322800, 198412618, 200365236, 200624100, 202041200,
      203218614, 207855442, 207863228, 209549064, 211164028, 211698242, 212166236, 212355952,
      218630532, 219309930, 219803046, 219867148, 220186112, 220789566, 221873370, 221930146,
      223325542, 223384614, 223810394, 223899876, 224236814, 224536802, 224996166, 225458990,
      225669898, 227485448, 228774598, 229003904, 229396702, 230106352, 231038488, 232838586,
      232869232, 234688718, 234775490, 236039818, 236669854, 238014040, 238496370, 238721512,
      239051828, 240412220, 241307322, 243760222, 244061382, 245527958, 246497334, 247619628,
      250072196, 250262566, 251001418, 251411672, 252053576, 252256378, 253505650, 254264136,
      254746430, 255883060, 257101458, 257431822, 259376652, 260292602, 260551880, 262199712,
      263642870, 266171802, 266431150, 269183898, 270088000, 270522722, 273337922, 274242634,
      276273892, 276859566, 277520898, 277674982, 280405250, 280803558, 282140942, 282420846,
      282829530, 283429338, 283534728, 284497462, 288155886, 288454908, 289391888, 292001392,
      294275198, 294914678, 296186892, 297087564, 297672410, 298552602, 299958282, 300144956,
      300341872, 302734112, 304924180, 305912788, 306503196, 307780902, 308784040, 309742682,
      309797058, 310502196, 312077482, 312350736, 313103048, 313142662, 313142824, 313390942,
      314760014, 315864990, 315915934, 317165650, 318058232, 318174430, 319289948, 319650414,
      320115054, 320537896, 322513338, 322676572, 322842670, 324063624, 324298034, 325500770,
      326885660, 326905742, 328050562, 328314566, 329587480, 330575280, 332343472, 332741346,
      335535088, 338171220, 341178426, 341807876, 343296550, 346267192, 346581088, 346669056,
      350281582, 350807420, 353348404, 353809862, 354370930, 354795296, 355160232, 357015178,
      357252494, 358223988, 358642894, 361464552, 361747336, 362165228, 363063156, 363496360,
      364666488, 368455314, 369637810, 371003240, 372894298, 373644690, 376945826, 379428804,
      380643544, 380913808, 381579548, 381843800, 382671712, 383767732, 386133608, 387115598,
      387903134, 388637848, 388968960, 393668636, 394781348, 394823794, 394833926, 397756240,
      398315660, 398375762, 398788432, 400549764, 400566192, 400574026, 401990060, 402430354,
      402872408, 402971886, 403811944, 403955904, 404649460, 405374922, 405420604, 405505458,
      408059172, 408974188, 412943472, 415023392, 415352388, 415438534, 415846514, 417455972,
      417674266, 419906630, 421928284, 422469288, 422627992, 422769272, 423241976, 424268888,
      424551728, 424948710, 426282048, 426351802, 426454430, 426833372, 428255578, 430069612,
      430885666, 432553662, 433207828, 436234862, 436535714, 438407138, 442341840, 442394186,
      442655682, 443404932, 444546762, 445682170, 446474364, 446524744, 446762888, 449232972,
      449591510, 449646058, 449805730, 451149822, 451878252, 455260920, 455498492, 457286058,
      457385054, 457762302, 458381440, 459358718, 460143138, 460340648, 463096340, 463717084,
      464191126, 465801418, 468491692, 468683878, 469230162, 471236040, 475121628, 475629266,
      478985676, 479447026, 480387770, 483506252, 483889940, 484566448, 485320418, 487095984,
      487858226, 488471682, 489541230, 489958560, 491140542, 492192442, 494608992, 494919796,
      497357846, 498785750, 499055154, 499444862, 501700524, 504872808, 506724648, 509749314,
      510727726, 511120824, 511180218, 511574932, 513547236, 514894538, 516956828, 517243908,
      517306996, 519046164, 519098382, 519137962, 519211026, 519627632, 519878466, 520930526,
      521166702, 521209444, 524181658, 524337392, 524554182, 524927728, 524996256, 525544656,
      526187480, 526597218, 526892888, 530054988, 530297638, 534240202, 534891490, 535245844,
      538492900, 538978586, 540015626, 540380638, 540947578, 541077864, 541649890, 542402558,
      545598578, 546324644, 549135510, 549667322, 549990334, 550480456, 553417876, 554676604,
      554875108, 555446538, 555556490, 557025058, 557340754, 558545808, 559526572, 562029890,
      562311500, 562597088, 564864898, 568384020, 570035742, 572385222, 573600648, 576697104,
      577211560, 577398634, 578455954, 579302818, 581933920, 582263170, 582369932, 583662386,
      583862848, 585401634, 586349382, 586983552, 587035592, 588481422, 589570908, 592293746,
      594452512, 595951128, 596277318, 597214140, 601162982, 601921014, 602585346, 602741604,
      603198186, 605296388, 607966498, 609946918, 614955300, 615852388, 616684020, 618692482,
      619397718, 623248242, 625288726, 626493878, 627624262, 628715814, 632454960, 632864378,
      633316244, 635424590, 638707766, 639492976, 639898602, 642255764, 643950778, 645833956,
      646940026, 647412466, 653488758, 653588200, 654233882, 659307802, 662268126, 662593154,
      663933294, 663986794, 664382236, 665590504, 665829444, 666154728, 671452046, 672035112,
      672848758, 674007486, 674032708, 674321976, 677050044, 678754044, 679483008, 680607798,
      680879742, 681626834, 682724334, 684937176, 685208078, 686856298, 687407002, 689302438,
      690691914, 691164502, 691668522, 691671170, 693115972, 693118976, 694236750, 694739934,
      695180222, 696079320, 696558030, 696608126, 696963954, 698526556, 699013824, 699715648,
      702178820, 702967054, 704522572, 704835962, 708574250, 708603242, 709722882, 713944924,
      714577688, 716371758, 716618544, 717271814, 720719778, 720984046, 723098076, 723213480,
      726197514, 726650188, 727638448, 729395022, 729615542, 731462246, 733429996, 733598802,
      735594454, 737069882, 737585552, 738417488, 738734612, 738981712, 739029296, 740982102,
      741884932, 741967170, 743353132, 743907014, 744061882, 745643998, 745756100, 748737530,
      750260256, 750454612, 750956360, 751385086, 751859152, 751934780, 757273284, 759476186,
      760607192, 760916636, 762275378, 762962602, 764280346, 764449782, 764543238, 766849140,
      767112890, 769228890, 769610678, 770845892, 772973136, 773751476, 774499590, 774561548,
      774858986, 776845612, 777102958, 777723112, 780593592, 781761828, 782342612, 784218460,
      784224708, 785298002, 785659498, 787978288, 788650354, 788665384, 790727144, 790780264,
      791138008, 791837084, 792331454, 792438784, 794888310, 794891476, 795079484, 795672194,
      799700088, 802237644, 810148346, 810355000, 810504710, 811076844, 811256112, 811880626,
      812595638, 814601560, 816035700, 819943012, 820007318, 820475422, 823986176, 825164434,
      826462038, 826823756, 827288824, 827528084, 828413734, 830282362, 832078588, 835857088,
      836113928, 836899834, 836989536, 837427136, 837581762, 839926766, 840177548, 840760034,
      840936644, 843430614, 843895326, 844073256, 844814636, 844814864, 849605100, 850127840,
      851084228, 851153718, 852475592, 853029718, 853590054, 853823676, 854326398, 855665136,
      857471722, 858557294, 860715522, 862239928, 862684502, 862929620, 863574100, 864623836,
      864697566, 866777032, 869280432, 870463090, 871494304, 872053254, 873768188, 874112850,
      875024012, 878750254, 879619956, 880642920, 882814962, 882927608, 884531400, 884941304,
      885754586, 885850814, 888411322, 892593766, 894840342, 896971696, 897088138, 897971900,
      900527560, 901333932, 902584220, 903270032, 903970496, 906739818, 907345826, 910225448,
      910625486, 911338428, 911539432, 912211926, 913912508, 914291696, 914990536, 919155798,
      919585296, 920240536, 924222104, 925352186, 926808362, 927443000, 927777844, 933500744,
      934894750, 935278120, 936738848, 937197438, 937468070, 941198202, 941729410, 942251670,
      948458026, 948676492, 950637534, 951499614, 952044348, 954814744, 956569788, 957523140,
      958650386, 958971072, 961418340, 964340310, 965140460, 965960026, 966271814, 966604804,
      967441486, 968037914, 968501546, 969548382, 969716966, 971931504, 972781484, 973106284,
      974802890, 975413878, 976745638, 977808784, 980860438, 982120540, 985292496, 985494096,
      987432156, 989450566, 990278704, 995517158, 998900762, 999931392]
    have ok : xs.all (good 2 0) = true := by decide +kernel
    apply exhaust (fun x => x%2=0) xs (List.Pairwise.nodup (List.isChain_iff_pairwise.mp (by decide +kernel : xs.IsChain (· < ·)))) 838 (by decide +kernel) hEven
      (fun t ht => sound 2 0 t (List.all_eq_true.mp ok t ht)) k lo hi even
  by_cases one : k%4=1
  · let xs : List ℕ := [
      891881, 2870281, 9974469, 11663937, 17222129, 20675621, 21065149, 22273349,
      29159673, 30228445, 33866461, 34558401, 38862281, 39531909, 40654717, 43368657,
      44050241, 47179841, 49142985, 50188957, 52163817, 53863329, 55408385, 56696033,
      57500701, 57818149, 62587165, 63032473, 63927949, 64232101, 64643813, 72549609,
      77474213, 77919125, 81749145, 84019801, 84969365, 92092409, 92168629, 95444793,
      97410081, 98055469, 99185481, 99823493, 100229673, 104662765, 105340173, 106220041,
      109149889, 109583057, 114351273, 114907185, 117348109, 117652397, 117917525, 117939709,
      118690089, 120128385, 120332869, 122711765, 126431281, 128030345, 128156729, 128690945,
      130549297, 131939189, 132115305, 134236113, 135125345, 135847089, 142272901, 143693905,
      145572509, 149382589, 150182429, 150210041, 150662969, 163608533, 165373657, 165951773,
      174786713, 180372517, 181233333, 182672749, 186363281, 187456465, 189347513, 190653241,
      190994381, 193979709, 196285593, 196805225, 198260933, 200451629, 201120813, 205533365,
      207740221, 208053829, 208103281, 208634117, 210521013, 213718337, 214257105, 214720201,
      215037273, 216368625, 216411237, 216501473, 216752365, 218031529, 218238793, 219576889,
      220088365, 221471349, 223214221, 223881773, 224651057, 225897961, 226925581, 228985425,
      236976609, 237302817, 239034049, 241338721, 241533941, 242335141, 243286317, 244691593,
      246641061, 247703257, 253225657, 257060821, 258056805, 261295141, 265798689, 273217525,
      278316781, 278906765, 281364229, 283554937, 285546133, 287364829, 288211001, 288890925,
      289786741, 292382717, 294659669, 295303545, 300256701, 304114609, 307648057, 309062249,
      314328949, 314815797, 320464161, 320723221, 321367061, 323308221, 325971901, 328458833,
      330869969, 332295801, 337224129, 338661773, 342950745, 344099249, 345359729, 346141985,
      356560189, 357321749, 359015813, 361628117, 366239917, 366729025, 366975413, 367128841,
      370052061, 370700905, 371785725, 374077317, 375566045, 376004597, 377997025, 380341929,
      382911797, 384039793, 388495321, 391394081, 391940745, 397799913, 403585049, 404367845,
      404600929, 405501849, 406442489, 407606205, 408802637, 414288557, 414699109, 417075313,
      422779125, 431961737, 433476293, 434915949, 437889873, 439644909, 440557005, 442684045,
      442688261, 445965985, 451688117, 461153445, 461551697, 468538957, 468711481, 470169493,
      473803841, 475671597, 475787201, 478166089, 479788373, 480447549, 485946417, 488019389,
      491921961, 494103149, 497848485, 515822541, 518424149, 519069285, 520118241, 522608593,
      524205013, 525980669, 527668561, 530982433, 531780821, 533444801, 545097417, 551678209,
      560685181, 560982901, 564893613, 567470889, 572773593, 576201449, 580417189, 581619637,
      582088213, 582129313, 582347041, 583574849, 586942737, 593359625, 594626257, 597200513,
      597571261, 602790701, 605484705, 609805633, 610392645, 614080601, 615446405, 617551209,
      617848649, 620161805, 622494625, 623421981, 626183897, 627536625, 627677149, 628452985,
      636105033, 645444381, 649218641, 654926833, 657501237, 660034273, 665322549, 669289581,
      669688941, 673239617, 673451505, 678327765, 681008957, 683469609, 686306185, 691488925,
      692622433, 696952401, 697295545, 697527873, 697650225, 702754997, 710339837, 715655373,
      717877765, 723127365, 726621669, 727013837, 728864017, 729258133, 732385909, 734901709,
      738702109, 740467973, 740836157, 748346697, 754864605, 759261029, 760904493, 761210557,
      762865697, 764450613, 767275469, 769847405, 771759661, 775163333, 777658505, 778627041,
      779840281, 782121909, 783241937, 790934041, 795511333, 797059221, 797908389, 798930389,
      799201021, 800631781, 801473141, 805260837, 807672097, 808643613, 810041949, 810528185,
      816556201, 817840757, 821942941, 824695869, 825839145, 828327497, 832187529, 834278545,
      840468757, 846946437, 847335765, 847991801, 849112061, 855393385, 855625493, 856678445,
      858962989, 861800737, 863838545, 869099161, 869718905, 872089481, 872966373, 875633965,
      877430761, 881593201, 888845285, 889599189, 893359469, 894117461, 896733625, 897680689,
      898521781, 900872369, 907121305, 910258829, 911759761, 912221481, 914831141, 916646789,
      917945513, 918356173, 919537005, 920972013, 921595813, 923194485, 923295089, 924813989,
      924926357, 927849881, 928086757, 928189973, 929561485, 930762661, 932947513, 933913345,
      936820797, 937013189, 942477905, 942854173, 943027237, 945019905, 948640997, 953531205,
      955432533, 956145105, 959326301, 959943149, 961733949, 965358137, 966022081, 966054009,
      968078489, 969696169, 971854781, 972273881, 975011709, 976092985, 976298557, 976880005,
      977555305, 978128413, 994342741, 994811509, 995443637, 996949593, 998118833, 998687661]
    have ok : xs.all (good 4 1) = true := by decide +kernel
    apply exhaust (fun x => x%4=1) xs (List.Pairwise.nodup (List.isChain_iff_pairwise.mp (by decide +kernel : xs.IsChain (· < ·)))) 424 (by decide +kernel) hOne
      (fun t ht => sound 4 1 t (List.all_eq_true.mp ok t ht)) k lo hi one
  have three : k%4=3 := by omega
  have split : k = 4*(k/4)+3 := by omega
  have cyc : 3^4 ≡ 1 [MOD 10] := by decide
  have last : 3^k % 10 = 7 := by
    conv_lhs => rw [split, pow_add, pow_mul]
    calc
      _ = (1^(k/4) * 3^3) % 10 := (cyc.pow (k/4)).mul_right (3^3)
      _ = 7 := by norm_num
  by_contra absent
  exact digit_of_absence 0 _ absent (by simpa using last)

end OMA.R_oeis_a131615_R1_H1_R1


namespace OMAOuterCase1


/- The binary modular power proof follows IvanWest33’s merged reduction
   oeis-a131615.R1.H1.R1, Apache-2.0. -/

/- Each certificate pair records two bits per lane and one tile count.
   The bits select 64, 80, 96, or 128 decimal places for each progression.
   An exponent with no seven in the lowest 128 places passes every shorter test. -/
namespace DecimalOrbit
def bcd : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, v => v%10 + 16*bcd n (v/10)

def rep : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n+1, b, v => v + b * rep n b v

/-- A low bit in each hexadecimal digit records a decimal borrow. -/
def corr (mask x raw : Nat) := Nat.land mask (Nat.xor x (Nat.shiftRight (Nat.xor x raw) 4))

private theorem join_and {w a b c d : Nat} (ha : a < 2^w) (hc : c < 2^w) :
    (a + 2^w*b) &&& (c + 2^w*d) = (a &&& c) + 2^w * (b &&& d) := by
  let v := (a + 2^w*b) &&& (c + 2^w*d)
  have hm : v % 2^w = a &&& c := by
    simp [v, Nat.and_mod_two_pow, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt, *]
  have hd : v / 2^w = b &&& d := by
    simp [v, Nat.and_div_two_pow, Nat.add_mul_div_left, Nat.div_eq_of_lt, *]
  simpa only [← hm, ← hd] using (Nat.mod_add_div v (2^w)).symm

private theorem corr_rec (n x raw : Nat) :
    corr (1+16*n) x raw =
      ((x%2 + (x/16)%2 + (raw/16)%2)%2) + 16*corr n (x/16) (raw/16) := by
  let v := x ^^^ ((x ^^^ raw) >>> 4)
  have hv : corr (1+16*n) x raw = (1 &&& (v%16)) + 16*(n &&& (v/16)) := by
    convert join_and (w:=4) (a:=1) (b:=n) (c:=v%16) (d:=v/16) (by decide) (Nat.mod_lt _ (by decide)) using 1
    · simp [corr, v, Nat.mod_add_div]
    · rfl
  rw [hv, Nat.one_and_eq_mod_two]
  have h : v / 16 = (x / 16) ^^^ (((x / 16) ^^^ (raw / 16)) >>> 4) := by
    simp only [v, show (16:Nat) = 2^4 from rfl, Nat.xor_div_two_pow,
      Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, Nat.xor_div_two_pow]
  rw [h]
  change (v%16)%2 + _ = _ + _
  congr 1
  simp only [v, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 16), Nat.xor_mod_two_eq,
    Nat.shiftRight_eq_div_pow,
    Nat.xor_div_two_pow]
  change (x + ((x/16) ^^^ (raw/16))) % 2 = _
  rw [Nat.add_mod, Nat.xor_mod_two_eq]
  omega

private theorem carry (n v c : Nat) (hc : c ≤ 8) :
    ∃ u, 15*bcd n v + c = bcd n (9*v+c) + 6*corr (rep n 16 1) (bcd n v) (15*bcd n v+c)
      + 16^n * u := by
  induction n generalizing v c with
  | zero => exact ⟨c, by simp [bcd, corr, rep]⟩
  | succ n ih =>
    let d := v%10
    let t := v/10
    let q := (9*d+c)/10
    have hd : d < 10 := Nat.mod_lt _ (by decide)
    have hq : q ≤ 8 := by dsimp [q]; omega
    have hx : v = d + 10*t := (Nat.mod_add_div _ _).symm
    have hq' : (15*d+c)/16 = q := by dsimp [q]; omega
    have hr : (15*d+c)%16 = (9*d+c)%10 + 6*((d%2+q%2)%2) := by
      dsimp [q]
      omega
    have hraw : (15*(d+16*bcd n t)+c)/16 = 15*bcd n t+q := by omega
    have hpar : ((d+16*bcd n t)%2 + ((d+16*bcd n t)/16)%2 +
        ((15*(d+16*bcd n t)+c)/16)%2)%2 = (d%2+q%2)%2 := by
      rw [hraw, show (d+16*bcd n t)/16 = bcd n t by omega]
      omega
    have hdiv : (9*v+c)/10 = 9*t+q := by dsimp [q]; omega
    have hrem : (9*v+c)%10 = (9*d+c)%10 := by omega
    obtain ⟨u, hu⟩ := ih t q hq
    refine ⟨u, ?_⟩
    simp only [bcd, rep, hdiv, hrem, corr_rec, pow_succ']
    change 15*(d+16*bcd n t)+c = _ + 6*(_ + 16*corr _ ((d+16*bcd n t)/16)
      ((15*(d+16*bcd n t)+c)/16)) + _
    rw [hpar, hraw, show (d+16*bcd n t)/16 = bcd n t by omega]
    rw [Nat.mul_assoc 16 (16^n) u]
    omega


abbrev Width := Fin 16
def d (w : Width) := 8*(w.val+1)
def db (w : Width) := 4*d w
def bb (w : Width) := db w+32
def D (w : Width) := 2^db w
def B (w : Width) := 2^bb w
def ones (w : Width) := rep (d w) 16 1
def Q : Nat := 2^32-1
def bits (x r : Nat) := x ^^^ ((x ^^^ r) >>> 4)

private theorem numeric : ∀ w : Width,
    D w = 16^(d w) ∧ 16*(D w) < B w ∧ 8*ones w < D w ∧
    D w ∣ B w ∧ 16*D w ∣ B w ∧ D w % Q = 1 ∧ B w % Q = 1 ∧
    d w ≤ 128 := by decide +kernel

private theorem bcd_bound (n v : Nat) : bcd n v < 16^n := by
  induction n generalizing v with
  | zero => simp [bcd]
  | succ n ih =>
    simp only [bcd, pow_succ']
    have := ih (v/10)
    omega


private theorem maskLow (w : Width) {a u v : Nat} (ha : a < D w) (h : u % D w = v % D w) :
    a &&& u = a &&& v := by
  have e (z : Nat) : a &&& z = a &&& (z % D w) := by
    rw [← Nat.mod_eq_of_lt (lt_of_le_of_lt Nat.and_le_left ha), D, Nat.and_mod_two_pow,
      Nat.mod_eq_of_lt (show a < 2^(db w) from ha)]
  rw [e u, e v, h]

private theorem masked (w : Width) (a m v low high : Nat) (ha : a < D w) (hh : v/B w=high)
    (hl : v%D w=low%D w) : (a+B w*m) &&& v = (a &&& low) + B w*(m &&& high) := by
  obtain ⟨_,hb,_,hd,_⟩ := numeric w
  have h := join_and (w:=bb w) (a:=a) (b:=m) (c:=v%B w) (d:=v/B w)
    (lt_trans ha (by change D w < B w; omega)) (Nat.mod_lt _ (Nat.two_pow_pos _))
  change (a+B w*m) &&& ((v%B w)+B w*(v/B w)) = (a &&& (v%B w)) + B w*(m &&& (v/B w)) at h
  rw [Nat.mod_add_div] at h
  rw [h, hh, maskLow w ha (v:=low) (by rw [Nat.mod_mod_of_dvd _ hd, hl])]

private theorem split_high (w : Width) (x h : Nat) (hx : x < B w) : (x+B w*h)/B w = h := by
  rw [Nat.add_mul_div_left _ _ (show 0<B w from Nat.two_pow_pos _), Nat.div_eq_of_lt hx, Nat.zero_add]

private theorem split_low {B : Nat} (x h : Nat) (w : Nat) (hw : w ∣ B) :
    (x+B*h)%w = x%w := Nat.ModEq.add_left_cancel' 0 (by
      simpa using (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hw h)).add_left x)


private theorem bits_high (w : Width) (x r : Nat) :
    bits x r / B w = bits (x/B w) (r/B w) := by
  simp only [bits, B, Nat.xor_div_two_pow, Nat.shiftRight_eq_div_pow,
    Nat.div_div_eq_div_mul, Nat.xor_div_two_pow]
  rw [Nat.mul_comm ((2:Nat)^4)]

private theorem shr_low {D : Nat} (x y w : Nat) (h : x % (2^w*D) = y % (2^w*D)) :
    (x >>> w)%D = (y >>> w)%D := by
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, ← Nat.mod_mul_right_div_self x,
    ← Nat.mod_mul_right_div_self y, h]


private theorem bits_low (w : Width) (x r hi hr : Nat) :
    bits (x+B w*hi) (r+B w*hr) % D w = bits x r % D w := by
  obtain ⟨_,_,_,hd,hs,_⟩ := numeric w
  have hx : (x+B w*hi)%D w = x%D w := split_low _ _ _ hd
  have he : ((x+B w*hi) ^^^ (r+B w*hr)) % (2^4*D w) = (x ^^^ r) % (2^4*D w) := by
    have e : 2^4*D w=2^(4+db w) := (pow_add _ _ _).symm
    rw [e]
    have hdvd : 2^(4+db w) ∣ B w := e ▸ hs
    simp only [Nat.xor_mod_two_pow]
    rw [split_low _ _ _ hdvd, split_low _ _ _ hdvd]
  simpa only [bits,D,Nat.xor_mod_two_pow] using
    congrArg₂ (fun a b : Nat => a ^^^ b) hx (shr_low _ _ 4 he)

/-- Multiplication by fifteen produces the carries for decimal multiplication by nine.
    Each borrowing digit requires a correction of six before dropping the guard digit. -/
def step (digits body x : Nat) : Nat :=
  let raw := 15*x
  Nat.land body (Nat.sub raw (6*corr digits x raw))

abbrev Lane := Width × Nat

def pack (f : Width → Nat → Nat) : List Lane → Nat
  | [] => 0
  | (w,v)::vs => f w v + B w*pack f vs

def value := pack (fun w => bcd (d w))
def masks (f : Width → Nat) := pack (fun w _ => f w)
def times9 (l : Lane) : Lane := (l.1,9*l.2)

private theorem step_aux (vs : List Lane) :
    ∃ z, 15*value vs = z + 6*corr (masks ones vs) (value vs) (15*value vs) ∧
      value (vs.map times9) = masks (fun w => D w-1) vs &&& z := by
  induction vs with
  | nil => exact ⟨0, by decide +kernel⟩
  | cons p vs ih =>
    obtain ⟨w,v⟩ := p
    obtain ⟨z, hz, hz'⟩ := ih
    obtain ⟨de,bl,ml,dd,_⟩ := numeric w
    obtain ⟨u, hu⟩ := carry (d w) v 0 (by decide)
    simp only [Nat.add_zero] at hu
    rw [← de] at hu
    let y := bcd (d w) (9*v) + D w*u
    let x := bcd (d w) v
    let h := value vs
    have bx : x < D w := de ▸ bcd_bound _ _
    have rx : 15*x < B w := by omega
    have by' : bcd (d w) (9*v) < D w := de ▸ bcd_bound _ _
    have hy : y < B w := by dsimp [y]; change 15*bcd (d w) v < _ at rx; omega
    have split : 15*(x+B w*h) = 15*x + B w*(15*h) := by ring
    have hc : corr (ones w+B w*masks ones vs) (x+B w*h) (15*(x+B w*h)) =
        corr (ones w) x (15*x) + B w*corr (masks ones vs) h (15*h) := by
      rw [split]
      change (ones w+B w*_) &&& bits _ _ = (ones w &&& bits _ _) + B w*(_ &&& bits _ _)
      apply masked w _ _ _ _ _ (by omega)
      · rw [bits_high, split_high _ _ _ (by omega), split_high _ _ _ rx]
      · apply bits_low
    refine ⟨y + B w*z, ?_, ?_⟩
    · change 15*(x+B w*h) = y+B w*z + 6*corr (ones w+B w*masks ones vs) (x+B w*h) (15*(x+B w*h))
      rw [hc, split]
      change 15*h = _ at hz
      have e : 15*x = y + 6*corr (ones w) x (15*x) := by dsimp [x,y,ones]; omega
      calc
        _ = (y+6*corr (ones w) x (15*x)) + B w*(z + 6*corr (masks ones vs) h (15*h)) :=
          congrArg₂ (fun a b : Nat => a+B w*b) e hz
        _ = _ := by ring
    · change bcd (d w) (9*v) + B w * value (vs.map times9) =
        (D w-1+B w*masks (fun w => D w-1) vs) &&& (y+B w*z)
      rw [masked w (D w-1) _ (y+B w*z) (bcd (d w) (9*v)) z (by omega)
        (split_high _ _ _ hy) (by dsimp [y]; rw [split_low _ _ _ dd, Nat.add_mul_mod_self_left])]
      rw [hz', Nat.and_comm (D w-1), D, Nat.and_two_pow_sub_one_eq_mod,
        Nat.mod_eq_of_lt (show bcd (d w) (9*v) < 2^db w from by')]

private theorem step_correct (vs : List Lane) :
    step (masks ones vs) (masks (fun w => D w-1) vs) (value vs) = value (vs.map times9) := by
  obtain ⟨z,h,e⟩ := step_aux vs
  change _ &&& (15*value vs - 6*corr (masks ones vs) (value vs) (15*value vs)) = _
  rw [show 15*value vs - 6*corr (masks ones vs) (value vs) (15*value vs) = z by omega]
  exact e.symm

def marked (digits x : Nat) := (8*digits) &&& ((x+digits) ^^^ x)

private theorem marker_rec (n v : Nat) :
    marked (rep (n+1) 16 1) (bcd (n+1) v) =
      (if v%10=7 then 8 else 0) + 16*marked (rep n 16 1) (bcd n (v/10)) := by
  let d := v%10
  let h := bcd n (v/10)
  let m := rep n 16 1
  have hd : d < 10 := Nat.mod_lt _ (by decide)
  let z := ((d+16*h)+(1+16*m)) ^^^ (d+16*h)
  have za : (d+16*h)+(1+16*m) = (d+1)+16*(h+m) := by ring
  have zh : z/16 = (h+m) ^^^ h := by
    change z/2^4 = _
    simp only [z, za, Nat.xor_div_two_pow]
    change ((d+1+16*(h+m))/16 ^^^ ((d+16*h)/16)) = _
    rw [show (d+1+16*(h+m))/16 = h+m by omega, show (d+16*h)/16 = h by omega]
  have zl : z%16 = (d+1) ^^^ d := by
    change z%2^4 = _
    simp only [z, za, Nat.xor_mod_two_pow]
    change ((d+1+16*(h+m))%16 ^^^ ((d+16*h)%16)) = _
    rw [show (d+1+16*(h+m))%16 = d+1 by omega, show (d+16*h)%16 = d by omega]
  have lo := (by decide : ∀ i : Fin 10, (8 &&& ((i.val+1) ^^^ i.val)) =
      (if i.val=7 then 8 else 0)) ⟨d,hd⟩
  have hx := join_and (w:=4) (a:=8) (b:=8*m) (c:=z%16) (d:=z/16)
    (by decide) (Nat.mod_lt _ (by decide))
  change (8+16*(8*m)) &&& (z%16+16*(z/16)) = _ at hx
  rw [Nat.mod_add_div, zl, zh, lo] at hx
  change 8*(1+16*m) &&& z = _
  rwa [show 8*(1+16*m) = 8+16*(8*m) by ring]

def absent : Nat → Nat → Bool
  | 0, _ => true
  | n+1, v => decide (v%10 ≠ 7) && absent n (v/10)

private theorem flag_zero (n v : Nat) :
    marked (rep n 16 1) (bcd n v) = 0 ↔ absent n v = true := by
  induction n generalizing v with
  | zero => simp [marked,rep, bcd, absent]
  | succ n ih => rw [marker_rec]; by_cases e : v%10=7 <;> simp [absent,e,ih]


def eligible (p : Lane) := absent (d p.1) p.2

def counts := pack (fun w v => if absent (d w) v then D w else 0)

private theorem mark_aux (vs : List Lane) :
    ∃ z, masks D vs = z + marked (masks ones vs) (value vs) ∧
      masks D vs &&& z = counts vs := by
  induction vs with
  | nil => exact ⟨0, by decide +kernel⟩
  | cons p vs ih =>
    obtain ⟨w,v⟩ := p
    obtain ⟨z,hz,he⟩ := ih
    obtain ⟨de,bl,ml,dd,_⟩ := numeric w
    let x := bcd (d w) v
    let f := marked (ones w) x
    have hf : f < D w := lt_of_le_of_lt Nat.and_le_left ml
    have h0 : D w-f < B w := by omega
    have bx : x < D w := de ▸ bcd_bound _ _
    have hx : x < B w := by omega
    have hflags : marked (ones w+B w*masks ones vs) (x+B w*value vs) =
        f+B w*marked (masks ones vs) (value vs) := by
      let m := masks ones vs
      let h := value vs
      change (8*(ones w+B w*m)) &&& (((x+B w*h)+(ones w+B w*m)) ^^^ (x+B w*h)) = _
      rw [show 8*(ones w+B w*m) = (8*ones w)+B w*(8*m) by ring,
        show (x+B w*h)+(ones w+B w*m) = (x+ones w)+B w*(h+m) by ring]
      apply masked w _ _ _ ((x+ones w) ^^^ x) ((h+m) ^^^ h) ml
      · unfold B
        rw [Nat.xor_div_two_pow]
        change ((x+ones w+B w*(h+m))/B w ^^^ ((x+B w*h)/B w)) = _
        rw [split_high _ _ _ (by omega), split_high _ _ _ hx]
      · simp only [D, Nat.xor_mod_two_pow]
        change (((x+ones w+B w*(h+m))%D w) ^^^ ((x+B w*h)%D w)) = _
        rw [split_low _ _ _ dd, split_low _ _ _ dd]
        rfl
    refine ⟨(D w-f)+B w*z, ?_, ?_⟩
    · change D w+B w*masks D vs = ((D w-f)+B w*z)+marked (ones w+B w*masks ones vs) (x+B w*value vs)
      rw [hflags, hz, Nat.mul_add]
      omega
    · change (D w+B w*masks D vs) &&& ((D w-f)+B w*z) =
        (if absent (d w) v then D w else 0) + B w*counts vs
      have hj := join_and (w:=bb w) (a:=D w) (b:=masks D vs) (c:=D w-f) (d:=z) (by change D w<B w; omega) h0
      change (D w+B w*masks D vs) &&& (D w-f+B w*z) = (D w &&& (D w-f))+B w*(masks D vs &&& z) at hj
      rw [hj,he]
      apply congrArg (· + B w*counts vs)
      have iz := flag_zero (d w) v
      change f=0 ↔ _ at iz
      by_cases e : f=0
      · simp [e,iz.mp e]
      · have hn : (D w-f).testBit (db w) = false := Nat.testBit_lt_two_pow (by change D w-f<D w; omega)
        have hz0 := Nat.two_pow_and (D w-f) (db w)
        change D w &&& (D w-f) = D w*((D w-f).testBit (db w)).toNat at hz0
        rw [hz0,hn]
        rw [if_neg (fun h => e (iz.mpr h))]
        simp

private theorem counts_mod (vs : List Lane) :
    counts vs ≡ vs.countP eligible [MOD Q] := by
  induction vs with
  | nil => rfl
  | cons p vs ih =>
    obtain ⟨w,v⟩ := p
    obtain ⟨_,_,_,_,_,ed,eb,_⟩ := numeric w
    have dd : D w ≡ 1 [MOD Q] := ed.trans (by decide +kernel : 1=1%Q)
    have bb' : B w ≡ 1 [MOD Q] := eb.trans (by decide +kernel : 1=1%Q)
    change (if absent (d w) v then D w else 0) + B w*counts vs ≡ _ [MOD Q]
    cases e : absent (d w) v
    · simpa [List.countP_cons,eligible,e] using bb'.mul ih
    · simpa [List.countP_cons,eligible,e,add_comm] using dd.add (bb'.mul ih)

def stride (twice : Bool) := if twice then 4 else 2
def move (s : Nat) (p : Lane) : Lane := (p.1,p.2+s)
def power (p : Lane) : Lane := (p.1, 3^p.2)
def good (p : Lane) := eligible (power p)

def cover (s : Nat) : Nat → List Lane → List Lane
  | 0, _ => []
  | n+1, xs => xs ++ cover s n (xs.map (move s))

def drive (twice : Bool) (digits body hi : Nat) : Nat → Nat → Nat → Nat :=
  Nat.rec (fun _ a => a) fun _ next x a =>
    let y := step digits body x
    next (if twice then step digits body y else y) (a + (hi &&& (hi - marked digits x)))

private theorem masks_map (f : Width → Nat) (g : Lane → Lane) (h : ∀ p, (g p).1=p.1) (xs : List Lane) :
    masks f (xs.map g) = masks f xs := by
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    change f (g p).1 + B (g p).1*masks f (ps.map g) = f p.1+B p.1*masks f ps
    rw [h,ih]

private theorem drive_sound (t : Bool) (n : Nat) (xs : List Lane) (a : Nat) :
    drive t (masks ones xs) (masks (fun w => D w-1) xs) (masks D xs) n (value (xs.map power)) a ≡
      a + (cover (stride t) n xs).countP good [MOD Q] := by
  induction n generalizing a xs with
  | zero => simp [drive,cover, Nat.ModEq.refl]
  | succ n ih =>
    let vs := xs.map power
    have mpow (f : Width → Nat) : masks f vs = masks f xs := masks_map f power (fun _ => rfl) xs
    obtain ⟨z,hz,he⟩ := mark_aux vs
    have ms : masks D vs - marked (masks ones vs) (value vs) = z := by omega
    rw [mpow,mpow] at ms
    rw [mpow] at he
    have st := step_correct vs
    rw [mpow,mpow] at st
    have st' := step_correct (vs.map times9)
    simp only [masks_map _ times9 (fun _ => rfl),mpow] at st'
    have hstep : (if t then step (masks ones xs) (masks (fun w => D w-1) xs)
        (step (masks ones xs) (masks (fun w => D w-1) xs) (value vs))
        else step (masks ones xs) (masks (fun w => D w-1) xs) (value vs)) =
        value ((xs.map (move (stride t))).map power) := by
      cases t
      · rw [if_neg (by decide), st]
        apply congrArg value
        simp only [vs,List.map_map]
        apply List.map_congr_left
        intro p _
        apply congrArg (fun k : Nat => (p.1,k))
        change 9*3^p.2 = 3^(p.2+2)
        rw [pow_add, mul_comm]; rfl
      · rw [if_pos rfl,st,st']
        apply congrArg value
        simp only [vs,List.map_map]
        apply List.map_congr_left
        intro p _
        apply congrArg (fun k : Nat => (p.1,k))
        change 9*(9*3^p.2)=3^(p.2+4)
        rw [pow_add, mul_comm (3^p.2), ← mul_assoc]; rfl
    have hnext := ih (xs.map (move (stride t))) (a+counts vs)
    simp only [masks_map _ (move _) (fun _ => rfl)] at hnext
    change drive t _ _ _ n _ (a+(masks D xs &&& (masks D xs - marked (masks ones xs) (value vs)))) ≡ _ [MOD Q]
    rw [ms,he,hstep]
    apply hnext.trans
    rw [cover,List.countP_append]
    have ha := ((counts_mod vs).add_left a).add_right ((cover (stride t) n (xs.map (move (stride t)))).countP good)
    simpa only [vs,List.countP_map,← Nat.add_assoc,show eligible ∘ power = good from rfl] using ha
def M : Nat := 10^128

private theorem bcd_mod (n v : Nat) : bcd n (v % 10^n) = bcd n v := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    simp only [bcd, pow_succ', Nat.mod_mul_right_div_self,
      Nat.mod_mod_of_dvd _ (dvd_mul_right 10 _), ih]

def mp : Nat → Nat → Nat :=
  Nat.rec (fun _ => 1) fun _ prev k => (prev (k/2))^2 * (if k%2=0 then 1 else 3) % M

private theorem mp_ok (n k : Nat) (h : k < 2^n) : mp n k = 3^k % M := by
  induction n generalizing k with
  | zero =>
    have : k=0 := by simpa using h
    subst k
    decide +kernel
  | succ n ih =>
    rw [pow_succ] at h
    change (mp n (k/2))^2 * (if k%2=0 then 1 else 3) % M = 3^k % M
    rw [ih _ (by omega)]
    have e : 3^k = (3^(k/2))^2 * (if k%2=0 then 1 else 3) := by
      by_cases p : k%2=0
      · rw [if_pos p, mul_one, ← pow_mul]; congr 1; omega
      · rw [if_neg p, ← pow_mul, ← pow_succ]; congr 1; omega
    exact ((Nat.mod_modEq _ _).pow 2 |>.mul_right _).trans (congrArg (· % M) e.symm : _)


def K : Nat := 2^1279
def S : Nat := 2^851
def U : Nat := 2^426
def Z : Nat := 2^1275-1

def tape (b : Nat) : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, f => f 0 + b*tape b n (fun j => f (j+1))

def coeff (j : Nat) := (S+10^j-1)/10^j

/-- The fixed-point reciprocals determine exact quotients throughout the input range. -/
private theorem table_bound : ∀ i : Fin 128,
    S ≤ coeff i * 10^i.val ∧ M*(coeff i*10^i.val-S)<S ∧ M*coeff i<K := by decide +kernel

private theorem quotient_correct (v j : Nat) (hv : v<M) (hj : j<128) :
    (v*coeff j)/S = v/10^j := by
  let d := 10^j
  let c := coeff j
  have hd : 0 < d := Nat.pow_pos (by decide)
  obtain ⟨hlo,hhi,_⟩ := table_bound ⟨j,hj⟩
  change S≤c*d at hlo
  change M*(c*d-S)<S at hhi
  have eq : c*d=S+(c*d-S) := by omega
  have a : (v/d)*d ≤ v := Nat.div_mul_le_self _ _
  have b : v < (v/d+1)*d := by rw [Nat.mul_comm]; exact Nat.lt_mul_div_succ v hd
  have low : (v/d)*S ≤ v*c := calc
    _ ≤ (v/d)*(c*d) := Nat.mul_le_mul_left _ hlo
    _ = ((v/d)*d)*c := by ring
    _ ≤ v*c := Nat.mul_le_mul_right _ a
  have high : v*c < (v/d+1)*S := by
    apply Nat.lt_of_mul_lt_mul_right (a:=d)
    calc
      v*c*d = v*S+v*(c*d-S) := by rw [Nat.mul_assoc]; exact congrArg (v*·) eq |>.trans (Nat.mul_add _ _ _)
      _ < v*S+S := Nat.add_lt_add_left ((Nat.mul_le_mul_right _ hv.le).trans_lt hhi) _
      _ = (v+1)*S := by ring
      _ ≤ ((v/d+1)*d)*S := Nat.mul_le_mul_right _ b
      _ = (v/d+1)*S*d := by ring
  exact Nat.div_eq_of_lt_le low high

private theorem tape_mul (n x : Nat) (f : Nat → Nat) :
    x*tape K n f = tape K n (fun j => x*f j) := by
  induction n generalizing f with
  | zero => simp [tape]
  | succ n ih =>
    simp only [tape, Nat.mul_add]
    rw [← Nat.mul_assoc, Nat.mul_comm x K, Nat.mul_assoc, ih]

private theorem tape_ext (n : Nat) (f g : Nat → Nat) (h : ∀ j<n, f j=g j) :
    tape K n f = tape K n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [tape,tape,h 0 (by omega),ih (fun j => f (j+1)) (fun j => g (j+1)) (fun j hj => h _ (by omega))]

private theorem extract (n : Nat) (f : Nat → Nat)
    (h : ∀ j<n, f j<K ∧ f j/S<U) :
    ((tape K n f) >>> 851) &&& rep n K (U-1) = tape K n (fun j => f j/S) := by
  induction n generalizing f with
  | zero => simp [tape,rep]
  | succ n ih =>
    let x := f 0
    let rest := tape K n (fun j => f (j+1))
    obtain ⟨hx,hq⟩ := h 0 (by omega)
    have hh : ((x+K*rest)>>>851)/K = rest>>>851 := by
      rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
        Nat.div_div_eq_div_mul,Nat.mul_comm (2^851) K,← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_left _ _ (by decide +kernel : 0<K),Nat.div_eq_of_lt hx, Nat.zero_add]
    let y := (x+K*rest)>>>851
    have hl : (y%K)%U=x/S := by
      rw [Nat.mod_mod_of_dvd _ (by decide +kernel : U ∣ K)]
      dsimp only [y]
      rw [Nat.shiftRight_eq_div_pow]
      change (x+K*rest)/S%U=x/S
      rw [show K*rest=S*(U*(4*rest)) by rw [show K=S*U*4 by decide +kernel]; ring,
        Nat.add_mul_div_left _ _ (by decide +kernel : 0<S),Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hq]
    have eq := join_and (w:=1279) (a:=y%K) (b:=y/K) (c:=U-1) (d:=rep n K (U-1))
      (Nat.mod_lt _ (by decide +kernel)) (by decide +kernel)
    change (y%K+K*(y/K)) &&& (U-1+K*rep n K (U-1)) =
      ((y%K) &&& (U-1)) + K*((y/K) &&& rep n K (U-1)) at eq
    rw [Nat.mod_add_div] at eq
    change y &&& (U-1+K*rep n K (U-1)) = _
    rw [eq,show (y%K &&& (U-1))=x/S from (Nat.and_two_pow_sub_one_eq_mod _ 426).trans hl,
      hh,ih (fun j => f (j+1)) (fun j hj => h _ (by omega))]
    rfl

private theorem tape_shorten (n v : Nat) (hv : v<10^n) :
    tape K (n+1) (fun j => v/10^j) = tape K n (fun j => v/10^j) := by
  induction n generalizing v with
  | zero =>
    have : v=0 := by simpa using hv
    subst v
    simp [tape]
  | succ n ih =>
    change v/10^0 + K*tape K (n+1) (fun j => v/10^(j+1)) = v/10^0 + K*tape K n (fun j => v/10^(j+1))
    simp only [pow_succ' 10, ← Nat.div_div_eq_div_mul]
    rw [ih (v/10) (by rw [Nat.div_lt_iff_lt_mul (by decide)]; simpa [pow_succ] using hv)]

private theorem shifted_quotients (v : Nat) (hv : v<M) :
    tape K 128 (fun j => v/10^j) >>> 1279 = tape K 128 (fun j => v/10^(j+1)) := by
  rw [Nat.shiftRight_eq_div_pow]
  change (v/10^0 + K*tape K 127 (fun j => v/10^(j+1)))/K = _
  rw [Nat.add_mul_div_left _ _ (by decide +kernel : 0<K)]
  have hx : v < K := hv.trans (by decide +kernel)
  simp only [pow_zero,Nat.div_one,Nat.div_eq_of_lt hx,Nat.zero_add,pow_succ' 10, ← Nat.div_div_eq_div_mul]
  exact (tape_shorten 127 (v/10) ((Nat.div_lt_iff_lt_mul (by decide)).mpr hv)).symm

private theorem tape_sub (n v : Nat) :
    tape K n (fun j => v/10^j) =
      tape K n (fun j => v/10^j%10) + 10*tape K n (fun j => v/10^(j+1)) := by
  induction n generalizing v with
  | zero => simp [tape]
  | succ n ih =>
    simp only [tape, pow_zero,Nat.div_one,pow_succ' 10,← Nat.div_div_eq_div_mul]
    have it := ih (v/10)
    simp only [pow_succ' 10, ← Nat.div_div_eq_div_mul] at it
    rw [it]
    have hv := Nat.mod_add_div v 10
    linear_combination -hv

private theorem dig_mod (n v : Nat) :
    tape K n (fun j => v/10^j%10) ≡ bcd n v [MOD Z] := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    simp only [tape,bcd,pow_succ' 10,← Nat.div_div_eq_div_mul,pow_zero,Nat.div_one]
    exact (((by decide +kernel : K ≡ 16 [MOD Z]).mul (ih (v/10))).add_left _)

private def reciprocals : Nat := 0x45511606df7b077235e6f83d211d54b5a6c1f3e1f05e9ffe38a354ded71bc5e9ebec235ddd031c2f1a77168c5e7e58f52f4960fafa2c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000056a55b889759c94ec360b64c6964a9e3107270da6c7647fdc6cc2a168ce2b76466e72c355443e33ae114dc2f761def327b1bb939b8b540000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006c4eb26abd303ba27438e3df83bdd45bd48f0d110793d9fd387f349c301b653d80a0f742a954dc09995a133b53a56aff19e2a78826e2780000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000087625f056c7c4a8b11471cd764ad4972c9b2d0554978d07c869f01c33c223e8ce0c9351353aa130bffb0980a288ec5bee05b516a309b0d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a93af6c6c79b5d2dd598e40d3dd89bcf7c1f846a9bd7049ba846c2340b2ace3018fb8258289497ceff9cbe0cb2b2772e987225c4bcc1cfa0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d389b478798234794aff1d108d4ec2c35b27658542ccc5c2925872c10df581bc1f3a62ee32b9bdc2bf83ed8fdf5f14fa3e8eaf35ebf24374000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001086c219697e2c1979dbee454b0a2737431f13ee6937ff73336ee8f715172e22b2708fba9bf682d336f64e8f3d736da38ce325b0366eed4508000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014a8729fc3ddb71fd852e9d69dccb10513e6d8ea0385ff50004aa334da5cf9ab5f0cb3a942f4238804b3e2330cd0490c701bef1c440aa89647000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019d28f47b4d524e7ce67a44c453fdd4658e08f2484677f24005d4c0210f4381636cfe09393b12c6a05e0dabfd0045b4f8c22eae3550d52bbd8400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020473319a20a6e21c2018d5f568fd497ef18b2eda5815eed00749f029531461bc483d8b8789d77848759116fc40572236f2ba59c2a50a76ace34000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002858ffe00a8d09aa3281f0b72c33c9bdeadedfa90ee1b6a84091c6c33a7d97a2b5a4cee696c4d565a92f55cbb506ceac4af68f0334e4d14581be00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000326f3fd80d304c14bf226ce4f740bc2d65969793529a245250b63874091cfd8b630e02a03c760abf137b2b3ea24882575db432c4021e0596e22d400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003f0b0fce107c5f19eeeb081e3510eb38befc3d782740ad66e4e3c6910b643cee3bd183484b938d6ed859f60e4adaa2ed35213f7502a586fc9ab8820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004ecdd3c1949b76e06aa5ca25c2552606eebb4cd63110d8c09e1cb8354e3d4c29cac5e41a5e7870ca8e707391dd914ba882698f52434ee8bbc166a0c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000628148b1f9c25498854f3caf32ea6f88aa6a200bbd550ef0c5a3e642a1cc9f343d775d20f6168cfd320c907654f59e92a303f326d422a2eab1c048f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007b219ade7832e9bea6a30bdaffa50b6ad504a80eacaa52acf70cdfd34a3fc7014cd53469339c303c7e8fb493ea3306374bc4eff0892b4ba55e305b25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000099ea0196163fa42e504bced1bf8e4e458a45d21257d4e75834d017c81ccfb8c1a00a818380833c4b9e33a1b8e4bfc7c51eb62becab761e8eb5bc71ed4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c06481fb9bcf8d39e45ec2862f71e1d6ecd74696edca212e42041dba2403a6f2080d21e460a40b5e85c08a271defb9b66663b6e7d653a632632b8e688c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f07da27a82c370885d767327bb4e5a4ca80d183ca93ca979d2852528ad0490ae8a106a5d78cd0e362730acb0e56ba823fffca4a1cbe88fbefbf67202ab000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012c9d0b1923744caa74d40ff1aa21f0dfd2105e4bd38bd3d847266e72d845b4da2c9484f4d70051c3b0fcd7dd1ec6922cfffbcdca3ee2b3aebaf40e83556000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000177c44ddf6c515fd5120913ee14aa6d17c69475dec86ec8ce58f00a0f8e572210b7b9a6320cc066349d3c0dd4667836b83ffac13cce9b609a69b112242aaa000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d5b561574765b7ca568b58e999d5085db83993567a8a7b01ef2c0c9371ecea94e5a80fbe8ff07fc1c48b1149801644664ff9718c024238c1041d56ad35540000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024b22b9ad193f25bcec2e2f24004a4a752647f82c192d19c26af70fb84e68253a1f1213ae33ec9fb235add59be01bd57fe3f7cdef02d2c6f14524ac5882a9000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002ddeb68185f8eef2c2739baed005cdd126fd9f6371f78603305b4d3a662022e88a6d69899c0e7c79ec3194b02d822cadfdcf5c16ac38778ad966dd76ea3533f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039566421e7772aaf7310829a8407414570bd073c4e756783fc722088ffa82ba2ad08c3ec03121b98673df9dc38e2b7d97d43331c5746956d8fc094d4a4c280dc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000047abfd2a6154f55b4fd4a34125091196ccec490b6212c164fb8ea8ab3f92368b584af4e703d6a27e810d7853471b65cfdc93ffe36d183ac8f3b0ba09cdf32110c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005996fc74f9aa32b223c9cc116e4b55fc80275b4e3a9771be3a7252d60f76c42e2e5db220c4cc4b1e2150d66818e23f43d3b8ffdc485e497b309ce88c416fe954c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006ffcbb923814bf5eacbc3f15c9de2b7ba0313221c93d4e2dc90ee78b93547539b9f51ea8f5ff5de5a9a50c021f1acf14c8a73fd35a75dbd9fcc422af51cbe3a9e90000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008bfbea76c619ef3657eb4edb3c55b65a883d7eaa3b8ca1b93b52a16e7829928828726653337f355f140e4f02a6e182d9fad10fc8311352d07bf52b5b263edc9462200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000aefae51477a06b03ede622920b6b23f12a4cde54ca6fca278a2749ca1633f72a328effe8005f02b6d911e2c35099e390798553ba3d5827849af27631efce93b97a840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dab99e59958885c4e95fab368e45eced74e015e9fd0bbcb16cb11c3c9bc0f4f4bf32bfe20076c3648f565b7424c05c7497e6a8a8ccae3165c1af13be6bc238a7d9240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001116805effaeaa73623b7960431d76828d2181b647c4eabddc7dd634bc2b13231eeff6fda8094743db32bf2512df07391bde052d2ffd9bdbf321ad8ae06b2c6d1cf6d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000155c2076bf9a55103aca57b853e4d4233069e223d9b6256d539d4bc1eb35d7ebe6abf4bd120b9914d1ff6eee5796c90762d586787bfd02d2efea18ed9885f788643483600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ab328946f80ea54497ceda668de092bfc845aacd023aec8a8849eb266034de6e056f1ec568e7f5a067f4aa9ed7c7b493b8ae8169afc4387abe49f28fea7756a7d41a428000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000215ff2b98b6124e95bdc291003158b76fba57158042c9a7ad2a5c65eff842160986cae676c321f30881f1d5468db9a1b8a6da21c41bb546996ddc6f33e5152c51c920d2f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000029b7ef67ee396e23b2d3335403daee54ba8ecdae0537c119874f37f6bf6529b8be87da01473ea6fcaa26e4a9831280a26d090aa3522a2983fc9538b00de5a77663b6907ab000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003425eb41e9c7c9ac9f88002904d1a9e9e93281198685b15fe92305f46f3e7426ee29d081990e50bbd4b09dd3e3d720cb084b4d4c26b4b3e4fbba86dc115f1153fca43499520000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000412f66126439bc17c76a003346061464637f215fe8271db7e36bc7718b0e1130a9b444a1ff51e4eac9dcc548dccce8fdca5e209f3061e0de3aa9289315b6d5a8fbcd41bfa58000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000517b3f96fd482b1db94480401787997d7c5ee9b7e230e525dc46b94dedd1957cd42155ca7f265e257c53f69b1400233d3cf5a8c6fc7a5915c95372b7db248b133ac0922f8ea00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000065da0f7cbc9a35e52795a0501d697fdcdb76a425dabd1e6f535867a16945fadc0929ab3d1eeff5aedb68f441d9002c0c8c3312f8bb98ef5b3ba84f65d1edadd80970b6bb7247000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007f50935bebc0c35e717b086424c3dfd412544d2f516c660b282e8189c39779930b74160c66abf31a924331524f40370faf3fd7b6ea7f2b320a92633f4669194e0bcce46a4ed7c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009f24b832e6b0f4360dd9ca7d2df4d7c916e9607b25c77f8df23a21ec347d57f7ce511b8f8056efe136d3fda6e31044d39b0fcda4a51ef5fe8d36fc0f18035fa18ec01d84e28dac000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6ede63fa05d314391503d1c79720dbb5ca3b899ef395f716ec8aa67419cadf5c1e56273606cabd98488fd109bd4560881d3c10dce66b37e3084bb12de043789f27024e61b3112800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f8a95fcf88747d9475a44c6397ce912a33cca6c06b07b74dca7ad5011203d973325ebb103887d6cfe5ab3c54c2c96b8aa248b1514200605dbca5e9d79585456c6f0c2e1fa1fd56e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000136d3b7c36a919cf9930d5f7c7dc23574c0bfd07085c9a5213d198a415684cfcffef669d446a9cc83df160b69f37bc66d4adadda5928078752bcf644d7ae696c78acf39a78a7cac8800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018488a5b445360437f7d0b75b9d32c2d1f0efc48ca73c0e698c5fecd1ac2603c3feb4044958543fa4d6db8e44705ab8089d91950ef720969276c33d60d9a03c796d8308116d1bd7a90000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e5aacf2156838545f5c4e532847f73866d2bb5afd10b1203ef77e806172f84b4fe61055bae694f8e0c9271d58c71660ac4f5fa52b4e8bc3714740cb910084b97c8e3ca15c862cd9318000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025f1582e9ac24669773361e7f259f50680876a31bc54dd684eb55e2079cfb65e23df946b29a03a3718fb70e4aef8dbf8d763378e76222eb44d9910fe7540a5e7dbb1cbc9b3a7b80f7db00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002f6dae3a4172d803d5003a61eef0724820a944be2b6a14c26262b5a89843a3f5acd77985f40848c4df3a4d1ddab712f70d3c057213aaba6160ff553e1290cf61d29e3ebc2091a6135d180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003b4919c8d1cf8e04ca4048fa6aac8eda28d395edb64499f2fafb6312be548cf3180d57e7710a5af61708e0655164d7b4d08b06ce989568f9b93f2a8d9735033a4745ce6b28b60f98345c8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004a1b603b06437185fcd05b390557b290b3087b6923d5c06fb9ba3bd76de9b02fde10ade14d4cf1b39ccb187ea5be0da204adc8823ebac338278ef530fd024408d9174205f2e3937e41736800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005ca23849c7d44de77c04720746ad9f34dfca9a436ccb308ba828cacd49641c3bd594d959a0a02e2083fdde9e4f2d910a85d93aa2ce6974063172b27d3c42d50b0f5d12876f9c785dd1d03e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000073cac65c39c961615b058e891859070217bd40d447fdfcae9232fd809bbd234acafa0fb008c839a8a4fd5645e2f8f54d274f894b8203d107bdcf5f1c8b538a4dd33457294b83967546444d200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000090bd77f3483bb9b9b1c6f22b5e6f48c29dac910959fd7bda36bfbce0c2ac6c1d7db8939c0afa4812ce3cabd75bb732a071236b9e6284c549ad4336e3ae286ce148016cf39e647c1297d5605c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b4ecd5f01a4aa8281e38aeb6360b1af34517b54bb07cdad0c46fac18f3578724dd26b8830db8da1781cbd6cd32a4ff488d6c4685fb25f69c1894049c99b288199a01c83085fd9b173dcab87300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e2280b6c20dd523225c6da63c38de1b0165da29e9c9c1184f58b971f302d68ee147066a3d127109d623ecc807f4e3f1ab0c7582779ef74431eb905c3c01f2a2000823a3ca77d01dd0d3d668fc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011ab20e472914a6beaf3890fcb4715a1c1bf50b4643c315e632ee7ce6fc38c329998c804cc570d4c4bace7fa09f21cee15cf92e31586b5153e6674734b026f4a800a2c8cbd15c4254508cc033ac000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001615e91d8f359d06e5b06b53be18db0a322f24e17d4b3db5fbfaa1c20bb46f3f3ffefa05ff6cd09f5e9821f88c6ea4299b43779bdae8625a8e0011901dc30b1d200cb7afec5b352e964aff04096800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b9b6364f30304489f1c8628ad9f11ccbebaee19dc9e0d237af94a328ea18b0f0ffeb8877f4804c7363e2a76af8a4d3402145582d1a27af1318015f42533cde4680fe59be772027a3bddbec50bc1800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022823c3e2fc3c55ac6e3a7b2d906d63fee69a9a053c5906c59b79cbf3249edd2d3fe66a95f1a05f903cdb5145b6ce08102996ae3860b19ad7de01b712e80c15d8213df02e14e8318cad52e764eb170000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002b22cb4dbbb4b6b1789c919f8f488bcfea04140868b6f487702583eefedc694788fe0053b6e0877744c12259724818a1433fc59c678de018dd58224d7a20f1b4e298d6c399a223defd8a7a13e25dcc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000035eb7e212aa1e45dd6c3b607731aaec3e485190a82e4b1a94c2ee4eabe9383996b3d8068a498a95515f16aefceda1ec9940fb7038171581f14ae2ae0d8a92e221b3f0c74800aacd6bced1898daf53cc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000043665da9754a5d754c74a3894fe15a74dda65f4d239dde139f3a9e256e38647fc60ce082cdbed3aa5b6dc5abc290a67bf913a4c461cdae26d9d9b5990ed379aaa20ecf91a00d580c6c285ebf11b28be8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000543ff513d29cf4d29f91cc6ba3d9b112150ff7206c855598870945aec9c67d9fb79018a3812e8894f2493716b334d01af7588df57a4119b0905022ff528858154a9283760810ae0f8732766ed61f2edb000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000694ff258c744320747763f868cd01d569a53f4e887a6aafea8cb971a7c381d07a5741ecc617a2aba2edb84dc60020421b52eb172d8d1601cb4642bbf272a6e1a9d3724538a14d99368ff140a8ba6fa9120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000083a3eeeef9153e891953cf68300424ac40e8f222a99055be52fe7ce11b4624498ed1267f79d8b568ba9266137802852a227a5dcf8f05b823e17d36aef0f509a14484ed686c9a0ff8433ed90d2e90b9355c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a48ceaaab75a8e2b5fa8c3423c052dd751232eab53f46b2de7be1c196217ad5bf285701f584ee2c2e936ff9856032674ab18f54372c7262cd9dc845aad324c0995a628c287c093f6540e8f507a34e782b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cdb02555653131b63792f412cb06794d256bfa5628f185f961ada31fba9d98b2ef26cc272e629b73a384bf7e6b83f011d5df32944f78efb81053a571587edf0bfb0fb2f329b0b8f3e912332498c221635c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001011c2eaabe7d7e23c577b1177dc817a06ec6f8ebb32de777ba190be7a944fedfaaf07f30f9fb42508c65ef5e0664ec164b56ff3963572ba614688ecdae9e96cef9d39faff41ce730e356bfedbef2a9bc33000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000141633a556e1cddacb6d59d5d5d3a1d888a78b7269ff96155a89f4ee193963e9795ac9efd387a12e4af7f6b3587fe271bde2cbf07bc2cf68f9982b2811a463c82b848879bf12420fd1c2c6fe92eaf542b3fbf0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000191bc08eac9a41517e48b04b4b488a4eaad16e4f047f7b9ab12c72299f87bce3d7b17c6bc8698979ddb5f4602e9fdb0e2d5b7eec9ab3834337fe35f2160d7cba3665aa982ed6d293c63378be37a5b29360faec0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f62b0b257c0d1a5dddadc5e1e1aace25585c9e2c59f5a815d778eb40769ac1ccd9ddb86ba83ebd8552371783a47d1d1b8b25ea7c160641405fdc36e9b90dbe8c3ff153e3a8c8738b7c056edc58f1f383939a6c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000273b5cdeedb1060f55519375a5a1581aeae73c5b77073121b4d5726109441724010552686924e6ce6a6c4dd648d9c64626def651b1b87d19077d344a427512e2f4feda8dc92fa906e5b06ca936f2e706478810640000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000310a3416a91d47932aa5f8530f09ae21a5a10b7254c8fd6a220acef94b951ced0146a702836e20820507614bdb1037d7b096b3e61e269c5f495c815cd312579bb23e91313b7b93489f1c87d384afa0c7d96a147c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003d4cc11c53649977f54f7667d2cc19aa0f094e4ee9fb3cc4aa8d82b79e7a6428419850c32449a8a28649399ed1d445cd9cbc60dfa5b043771bb3a1b407d6ed829ece357d8a5a781ac6e3a9c865db88f9cfc4999af8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004c9ff163683dbfd5f2a35401c77f201492cba1e2a47a0bf5d530e3658618fd3251fe64f3ed5c12cb27db88068649574103eb79178f1c5454e2a08a2109cca8e34681c2dcecf11621789c943a7f526b3843b5c001b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005fc7edbc424d2fcb6f4c2902395ee819b77e8a5b4d988ef34a7d1c3ee79f3c7ee67dfe30e8b3177df1d26a0827dbad1144e6575d72e3696a1b48aca94c3fd31c18223394282d5ba9d6c3b9491f27060654a330021b8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000077b9e92b52e07bbe4b1f3342c7b6a220255e2cf220feb2b01d1c634ea1870b9ea01d7dbd22dfdd5d6e47048a31d29855961fed34cf9c43c4a21ad7d39f4fc7e31e2ac0793238b2944c74a79b66f0c787e9cbfc02a25c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000095a8637627989aaddde7001379a44aa82eb5b82ea93e5f5c24637c2249e8ce864824dd2c6b97d4b4c9d8c5acbe473e6afba7e882038354b5caa18dc88723b9dbe5b570977ec6df395f91d18240acf969e43efb034aee800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bb127c53b17ec1595560c018580d5d523a63263a538df7332d7c5b2adc630227da2e1477867dc9e1fc4ef717edd90e05ba91e2a2846429e33d49f13aa8eca852df22ccbd5e789707b77645e2d0d837c45d4eb9c41da9e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e9d71b689dde71afaab8f01e6e10b4a6c8fbefc8e87174fff8db71f5937bc2b1d0b99995681d3c5a7b62b4dde94f518729365b4b257d345c0c9c6d895327d26796eb7fecb616bcc9a553d75b850e45b574a2683525144a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001244ce242c5560e1b95672c260994e1d07b3aebbb228dd23ff7124e72f85ab35e44e7fffac2248b711a3b621563a325e8f383f21deedc81730fc388eba7f1c7017ca65fe7e39c6bfc0ea8cd326651d722d1cb02426e595b80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016d601ad376ab91a27ac0f72f8bfa1a449a09a6a9eb3146cff4d6e20fb6716035d621fff972adae4d60ca3a9abc8bef633064eea56a93a1cfd3b46b2691ee38c1dbcff7e1dc8386fb1253007effe64ceb863dc2d309efb22800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c8b821885456760b197134fb6ef8a0d5c08c105465fd9883f20c9a93a40db8434baa7ff7cf5919e0b8fcc9416baeeb3bfc7e2a4ec5388a43c8a185f03669c6f252c3f5da53a468b9d6e7c09ebfdfe02667cd3387cc6b9eac000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000023ae629ea696c138ddfcd823a4ab6c90b30af14697f7cfea4ee8fc1388d1126541e951ff5c32f6058e73bfb91c69aa60afb9db4e27686acd4bac9e76c440438aee774f350e88d82e84ca1b0c66fd7d83001c08069bf868655e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002c99fb46503c7187157c0e2c8dd647b4dfcdad983df5c3e4e2a33b186b0556fe9263a67f333fb386f210afa7638414f8dba85221b14285809e97c6147550546daa152302522b0e3a25fca1cf80bcdce3c0230a0842f6827eb540000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000037c07a17e44b8de8dadb11b7b14bd9a217c118fe4d7334de1b4c09de85c6acbe36fc901f000fa068ae94db913c651a37129266aa1d9326e0c63db79992a46989149a6bc2e6b5d1c8af7bca4360ec141cb02bcc8a53b4231e6278000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000045b0989ddd5e71631191d6259d9ed00a9db15f3de0d00215a21f0c56273857edc4bbb426c0138882da3a12758b7e60c4d7370054a4f7f098f7cd257ff74d83eb59c106b3a063463adb5abcd439271923dc36bface8a12be5fb130000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000571cbec554b60dbbd5f64baf0506840d451db70d5904029b0aa6cf6bb1066de935eaa13070186aa390c89712ee5df8f60d04c069ce35ecbf35c06edff520e4e630314860887c17c992316c094770df6cd3446f9822c976df79d6a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006ce3ee76a9e3912acb73de9ac6482510966524d0af450341cd5083469d4809638365497c8c1e854c74fabcd7a9f577339045f08441c367ef03308a97f2691e1fbc3d9a78aa9b1dbbf6bdc70b994d174808158b7e2b7bd497584c3c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000881cea14545c75757e50d64177da2e54bbfe6e04db16441240a4a418449a0bbc643e9bdbaf26269f92396c0d9472d50074576ca5523441eac3fcad3def0365a7ab4d0116d541e52af46d38ce7fa05d1a0a1aee5db65ac9bd2e5f4a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000aa242499697392d2dde50bd1d5d0b9e9eafe098611dbd516d0cdcd1e55c08eab7d4e42d29aefb04776c7c710f98f8a40916d47cea6c1526574fbd88d6ac43f119620415c8a925e75b18887021f8874608ca1a9f523f17c2c79f71c70000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d4ad2dbfc3d07787955e4ec64b44e86465bd8be79652ca5c85014065eb30b2565ca1d38741ab9c595479b8d537f36cd0b5c899c25071a6fed23aceb0c5754ed5fba851b3ad36f6131deaa8c2a76a9178afca14726ceddb379874e37a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000109d8792fb4c495697ab5e277de16227d7f2ceee17be77cf3a641907f65fcdeebf3ca48691216836fa998270a85f04804e33ac032e48e10be86c9825cf6d2a28b7a9266209884b397e56552f3514535d6dbbc998f082952057e921c584000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014c4e977ba1f5bac3d9635b15d59bab1cdef82a99dae15c308fd1f49f3f7c16a6f0bcda83569c244b93fe30cd276c5a061c09703f9db194ee287be2f434874b2e5936ffa8bea5e07ddebea7b02596834c92abbff2ca33a686de36a36e5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019f623d5a8a732974cfbc31db4b0295e416b635405199b33cb3c671c70f5b1c50acec11242c432d5e78fdbd0071477087a30bcc4f851dfa29b29adbb141a91df9ef84bf92ee4f589d566e519c2efc241fb756afef7cc0902895c44c49de0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002073accb12d0ff3d203ab3e521dc33b5d1c63c2906600200be0b80e38d331e364d827156d3753f8b6173d2c408d994ca98bcebf63666578b41f41929d921365786b65ef77a9e32ec4ac09e6033abb2d27a52c5beb5bf0b432bb355f5c55200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000289097fdd7853f0c684960de6a5340a34637cb3347f80280ed8e611c707fe5c3e0e30dac88528f6e39d0c7750b0ff9fd3eec26f3c3ffed6e12711f744f6983ed6863f6b55945bfa75d70c5f840969f8718e7772e632ece13f6a02b7336a68000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032b4bdfd4d668ecf825bb91604e810cc17c5be0019f6032128f1f9638c9fdf34d91bd117aa673349c844f9524dd3f87c8ea730b0b4ffe8c9970d67516343e4e8c27cf462af972f9134ccf77650bc4768df2154f9fbfa8198f4483650044fe80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003f61ed7ca0c0328362f2a75b862214ff1db72d80207383e9732e77bc6fc7d7020f62c55d9501001c3a5637a6e148f69bb250fcdce23fe2fbfcd0c125bc14de22f31c317b5b7cfb7582003553e4eb594316e9aa387af921ff315a43e40563dc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004f3a68dbc8f03f243baf513267aa9a3ee524f8e0289064e3cffa15ab8bb9ccc2933b76b4fa41402348ebc590999b34429ee53c141acfdbbafc04f16f2b1a15abafe33dda325c3a52e28042a8de262f93dca414c699b76a7efdb0d4dd06bcd260000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000063090312bb2c4eed4a9b257f019540ce9e6e371832b47e1cc3f89b166ea83ff3380a546238d1902c1b26b6f4c0020153469e8b192183d2a9bb062dcaf5e09b169bdc0d50bef348e79b20535315afbb78d3cd19f84025451ebd1d0a14486c06dc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007bcb43d769f762a89d41eedec1fa91024609c4de3f619da3f4f6c1dc0a524ff0060ce97ac705f43721f064b1f00281a818462ddf69e4c75429c7b93db358c1dc42d310a4eeb01b2181e86827db1baa5708c06076502e96666c644c995a87089000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009abe14cd44753b52c4926a9672793542d78c3615cf3a050cf23472530ce6e3ec079023d978c77144ea6c7dde6c0322121e57b957445df9293439a78d202ef2535387d4ce2a5c21e9e2628231d1e294eccaf07893e43a3c00077d5fbfb128cab3f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c16d9a0095928a2775b7053c0f1782938d6f439b430886502ec18ee7d0209ce709742ccfd6f94d9625079d560703ea96a5eda7ad1575777381481170683aaee82869ca01b4f32a645afb22be465b3a27fdac96b8dd48cb00095cb7af9d72fd60e400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f1c90080baf72cb15324c68b12dd633870cb148213caa7e43a71f2a1c428c420cbd13803ccb7a0fbae4984ab88c4e53c4f6911985ad2d550619a15cc82495aa232843c82222ff4fd71b9eb6dd7f208b1fd17bc67149afdc00bb3e59b84cfbcb91b400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012e3b40a0e9b4f7dda7edf82dd794bc068cfdd9a298bd51dd490e6f4a3532f528fec58604bfe5893a99dbe5d66af61e8b634355fe71878aa47a009b3fa2dbb14abf254ba2aabbf23cce2866494dee8ade7c5dab80d9c1bd300ea0df026603abe7621000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000179ca10c9242235d511e976394d79eb08303d500b3eeca6549b520b1cc27fb2733e76e785efdeeb894052df4c05b3a62e3c142b7e0de96d4d9880c20f8b929d9d6eee9e8b556aeecc01b27fdba16a2d961b75166110322c7c124916c2ff8496e13a8d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d83c94fb6d2ac34a5663d3c7a0d865ca3c4ca40e0ea7cfe9c2268de3f31f9f100e14a1676bd6a66b9067971f07208fb9cb19365d9163c8a0fea0f2936e774504caaa462e2ac5aa7f021f1fd289c4b8fba2525bf9543eb79b16db5c73bf65bc99892f6000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024e4bba3a4875741cebfcc8b9890e7f3ccb5fcd119251c3e432b0315cefe786d41199c9c146cc500674817ce6c8e8b3a83ddf83f4f5bcbac93e492f384a151645fd54d7b9b577151ec2a6e7c72c35e73a8ae6f2f7a94e6581dc923390af3f2bbfeb7b300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002e1dea8c8da92d12426fbfae7eb521f0bfe37c055f6e634dd3f5c3db42be1688916003c31987f640811a1dc207b22e0924d5764f2332be97b8ddb7b065c9a5bd77caa0da822d4da667350a1b8f74361092da0afb593a1fee253b6c074db0ef6afe659fb00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039a5652fb1137856d30baf9a1e626a6cefdc5b06b749fc2148f334d2136d9c2ab5b804b3dfe9f3d0a160a532899eb98b6e0ad3e2ebff6e3da715259c7f3c0f2cd5bd491122b8a11001024ca273514394b7908dba2f88a7e9ae8a4709211d2b45bdff079a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000480ebe7b9d58566c87ce9b80a5fb05082bd371c8651c7b299b30020698490335632605e0d7e470c4c9b8ce7f2c0667ee498d88dba6ff49cd10da6f039f0b12f80b2c9b556b66c9540142dfcb10259479e574b128bb6ad1e41a2cd8cb696476172d7ec97fe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005a126e1a84ae6c07a9c24260cf79c64a36c84e3a7e6399f401fc02883e5b4402bbef87590ddd8cf5fc27021ef70801e9dbf0eb1290bf1c4055110ac486cdd7b60df7c22ac6407ba9019397bdd42ef9985ed1dd72ea45865d20b80efe43bd939cf8de7bdfc4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000709709a125da07099432d2f9035837dcc47a61c91dfc8071027b032a4df215036aeb692f5154f0337b30c2a6b4ca026452ed25d734eee3506a554d75a8814da39175b2b577d09a9341f87dad493ab7fe768654cfa4d6e7f468e612bdd4acf88437161ad7b40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008cbccc096f5088cbf93f87b7442e45d3f598fa3b657ba08d4319c3f4e16e9a4445a6437b25aa2c4059fcf35061fc82fd67a86f4d022a9c2484eaa0d312a1a10c75d31f62d5c4c13812769d189b8965fe1427ea038e0ca1f1831f976d49d836a544dba18da1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000afebff0bcb24aafef78f69a51539d748f2ff38ca3eda88b093e034f219ca40d5570fd459ef14b750707c30247a7ba3bcc1928b2042b5432da6254907d74a094f9347e73b8b35f1861714445ec26bbf7d9931e484718fca6de3e77d489c4e444e961289f109300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dbe6fecebdedd5beb573440e5a884d1b2fbf06fcce912adcb8d8422ea03cd10aacd3c9706ad9e5248c9b3c2d991a8cabf1f72de8536293f90fae9b49cd1c8ba37819e10a6e036de79cd955767306af5cff7e5da58df3bd095ce15c9ac361d5623b972c6d4b7c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000112e0be826d694b2e62d01511f12a6061fbaec8bc02357593e70e52ba484c054d5808bbcc85905e6dafc20b38ff612fd6ee74f962683b38f7539a421c4063ae8c5620594d09844961840faad40fc85b343f5df50ef170ac4bb419b3c1743a4abaca7cf7889e5ae0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015798ee2308c39df9fb841a566d74f87a7a9a7aeb02c2d2f8e0d1e768da5f06a0ae0aeabfa6f476091bb28e073f397bccaa1237bb024a07352880d2a3507c9a2f6ba86fa04be55bb9e513958913ba72014f357252adccd75ea12020b1d148dd697d1c356ac5f19200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ad7f29abcaf485787a6520ec08d23699194119a5c37387b71906614310f6c848d98da56f90b1938b629f31890f07dabfd496c5a9c2dc890272a1074c249bc0bb46928b885edeb2a85e587aeb58a90e81a302cee759400d36496828de459b14c3dc6342c5776df5c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000218def416bdb1a6d698fe69270b06c43f5f91600f345069a4df47f993d5347a5b0ff10ecb74ddf86e3b46fdeb52c9d16fc9bc77143393ab430f49491f2dc2b0ea18372e6a76965f5275ee99a62ed352220bc382a12f901083dbc23315d701d9f4d37c1376d54973140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000029f16b11c6d1e108c3f3e0370cdc8754f3775b8130164840e1719f7f8ca8198f1d3ed527e52157689ca18bd66277c45cbbc2b94d940789613d31b9b66f9335d249e44fa05143bf727136a400fba8826aa8eb463497b7414a4d2b2bfdb4cc25072085b18548a9bcfd500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000346dc5d63886594af4f0d844d013a92a305532617c1bda5119ce075f6fd21ff2e48e8a71de69ad42c3c9eecbfb15b573eab367a0f9096bb98c7e28240b780346dc5d63886594af4f0d844d013a92a305532617c1bda5119ce075f6fd21ff2e48e8a71de69ad42c3c9f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004189374bc6a7ef9db22d0e5604189374bc6a7ef9db22d0e5604189374bc6a7ef9db22d0e5604189374bc6a7ef9db22d0e5604189374bc6a7ef9db22d0e5604189374bc6a7ef9db22d0e5604189374bc6a7ef9db22d0e5604189374bc6a7ef9db22d0e5604189374bc6c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000051eb851eb851eb851eb851eb851eb851eb851eb851eb851eb851eb851eb851eb851eb851eb851eb851eb851eb851eb851eb851eb851eb851eb851eb851eb851eb851eb851eb851eb851eb851eb851eb851eb851eb851eb851eb851eb851eb851eb851eb851eb851eb854000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

private def quotientMask : Nat := 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff

/-- Compute all decimal quotients in parallel, subtract adjacent ones to obtain digits,
    and reduce modulo the radix relation to pack them in hexadecimal positions. -/
def bulk128 (x : Nat) :=
  let q := Nat.land (Nat.shiftRight (Nat.mul reciprocals x) 851) quotientMask
  Nat.mod (Nat.sub q (Nat.mul 10 (Nat.shiftRight q 1279))) 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff


set_option maxRecDepth 3000 in
private theorem bulk_ok (v : Nat) (hv : v<M) : bulk128 v = bcd 128 v := by
  let C := tape K 128 coeff
  let H := rep 128 K (U-1)
  let q := Nat.land (Nat.shiftRight (Nat.mul C v) 851) H
  have eq : q = tape K 128 (fun j => v/10^j) := by
    change ((C*v) >>> 851) &&& H = _
    dsimp only [C,H]
    rw [Nat.mul_comm _ v,tape_mul,extract]
    · exact tape_ext _ _ _ (fun j hj => quotient_correct v j hv hj)
    · intro j hj
      obtain ⟨_,_,h⟩ := table_bound ⟨j,hj⟩
      refine ⟨(Nat.mul_le_mul_right _ hv.le).trans_lt h, ?_⟩
      rw [quotient_correct _ _ hv hj]
      exact (Nat.div_le_self _ _).trans_lt (hv.trans (by decide +kernel : M<U))
  have hvv := tape_sub 128 v
  have hq : q - 10*(q >>> 1279) = tape K 128 (fun j => v/10^j%10) := by
    rw [eq,shifted_quotients _ hv,hvv, Nat.add_sub_cancel_right]
  have hmod := dig_mod 128 v
  rw [Nat.ModEq, Nat.mod_eq_of_lt ((bcd_bound _ _).trans (by decide +kernel : 16^128<Z))] at hmod
  have comp : (q-10*(q >>> 1279))%Z = bcd 128 v := hq ▸ hmod
  exact (show bulk128 v=(q-10*(q >>> 1279))%Z by
    unfold bulk128
    have hc : C=reciprocals := by decide +kernel
    have hm : H=quotientMask := by decide +kernel
    show _ = Nat.mod (Nat.sub q (Nat.mul 10 (Nat.shiftRight q 1279))) Z
    dsimp only [q]
    rw [hc,hm]
    rfl).trans comp


private theorem bcd_split (m n v : Nat) :
    bcd (m+n) v = bcd m v + 16^m*bcd n (v/10^m) := by
  induction m generalizing v with
  | zero => simp [bcd]
  | succ m ih =>
    simp only [Nat.succ_add, bcd, ih, pow_succ' 16, pow_succ' 10, ← Nat.div_div_eq_div_mul]
    ring

private theorem encoded_low (w : Width) (v : Nat) (hv : v<M) :
    bulk128 v &&& (D w-1) = bcd (d w) v := by
  obtain ⟨de,_,_,_,_,_,_,hle⟩ := numeric w
  have ee := bcd_split (d w) (128-d w) v
  rw [show d w+(128-d w)=128 by omega] at ee
  rw [bulk_ok v hv, D,Nat.and_two_pow_sub_one_eq_mod]
  change bcd 128 v % D w = _
  rw [de,ee,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (bcd_bound _ _)]

def width (c : Nat) : Width :=
  match c%4 with
  | 0 => 7
  | 1 => 9
  | 2 => 11
  | _ => 15

def line : Nat → Nat → Nat → Nat → List Lane
  | 0, _, _, _ => []
  | n+1, k,g,c => (width c,k) :: line n (k+g) g (c/4)

def seeds : Nat → Nat → Nat → Nat → Nat :=
  Nat.rec (fun _ _ _ => 0) fun _ prev x f c =>
    let w := width c
    Nat.add (Nat.land (bulk128 x) (Nat.sub (D w) 1))
      (Nat.shiftLeft (prev (Nat.mod (Nat.mul x f) M) f (c/4)) (bb w))

private theorem seed_correct (n k g c : Nat) :
    seeds n (3^k % M) (3^g % M) c = value ((line n k g c).map power) := by
  induction n generalizing k c with
  | zero => rfl
  | succ n ih =>
    have e : (3^k%M * (3^g%M))%M = 3^(k+g)%M := by rw [pow_add,Nat.mul_mod (3^k) (3^g)]
    change (bulk128 (3^k%M) &&& (D (width c)-1)) +
      (seeds n ((3^k%M*(3^g%M))%M) (3^g%M) (c/4) <<< bb (width c)) = _
    rw [e,ih,Nat.shiftLeft_eq,Nat.mul_comm _ (2^bb (width c)), encoded_low _ _ (Nat.mod_lt _ (by decide +kernel : 0<M))]
    change bcd (d (width c)) (3^k%M) + B _*_ = bcd (d (width c)) (3^k) + B _*_
    apply congrArg (· + B (width c)*value ((line n (k+g) g (c/4)).map power))
    let p := d (width c)
    have dvd : 10^p ∣ M := pow_dvd_pow _ (numeric _).2.2.2.2.2.2.2
    rw [← bcd_mod p ((3^k)%M),Nat.mod_mod_of_dvd _ dvd,bcd_mod]

def digitMask (w : Width) := (D w-1)/15

private theorem digitMask_eq (w : Width) : digitMask w = ones w :=
  (by decide +kernel : ∀ w : Width, digitMask w=ones w) w

def expand (f : Width → Nat) : Nat → Nat → Nat :=
  Nat.rec (fun _ => 0) fun _ prev c =>
    let w := width c
    Nat.add (f w) (Nat.shiftLeft (prev (Nat.div c 4)) (bb w))

private theorem expand_ok (f : Width → Nat) (n c k g : Nat) : expand f n c = masks f (line n k g c) := by
  induction n generalizing c k with
  | zero => rfl
  | succ n ih =>
    change f (width c)+(expand f n (c/4) <<< bb (width c)) = _
    rw [ih _ (k+g),Nat.shiftLeft_eq,Nat.mul_comm _ (2^bb (width c))]
    rfl

def span : Nat → Nat → Nat :=
  Nat.rec (fun _ => 0) fun _ prev c => bb (width c) + prev (c/4)

private theorem expand_rec (f : Width → Nat) (n c : Nat) :
    expand f (n+1) c = f (width c) + B (width c)*expand f n (c/4) := by
  change f _ + (expand f n (c/4) <<< bb (width c)) = _
  rw [Nat.shiftLeft_eq,Nat.mul_comm _ (2^bb (width c))]
  rfl

set_option maxRecDepth 4000 in
private theorem shape (n c : Nat) :
    expand (fun _ => 1) n c + 2^span n c = (expand D n c)*2^32+1 := by
  induction n generalizing c with
  | zero => change (0:Nat)+2^0=0*2^32+1; decide +kernel
  | succ n ih =>
    rw [expand_rec,expand_rec,show span (n+1) c=bb (width c)+span n (c/4) from rfl,pow_add]
    change 1+B _*_ + B _*_ = (D _ + B _*_)*2^32+1
    have be : B (width c) = D (width c)*2^32 := pow_add _ _ _
    rw [Nat.add_assoc, ← Nat.mul_add,ih]
    rw [Nat.mul_add, Nat.mul_one, Nat.add_mul]
    rw [← be]
    ring

private theorem parts (n c : Nat) :
    expand (fun w => D w-1) n c + expand (fun _ => 1) n c = expand D n c ∧
    expand digitMask n c*15 = expand (fun w => D w-1) n c := by
  induction n generalizing c with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    obtain ⟨hb,hd⟩ := ih (c/4)
    simp only [expand_rec]
    have hdpos : 0<D (width c) := Nat.two_pow_pos _
    have hdig : digitMask (width c)*15 = D (width c)-1 :=
      (by decide +kernel : ∀ w : Width, digitMask w*15 = D w-1) (width c)
    constructor
    · calc
        _ = (D (width c)-1+1) + B (width c)*(expand (fun w => D w-1) n (c/4)+expand (fun _ => 1) n (c/4)) := by ring
        _ = _ := by rw [hb, Nat.sub_add_cancel hdpos]
    · rw [Nat.add_mul,hdig,Nat.mul_assoc,hd]

def layoutBody (hi n c : Nat) := hi-(hi*2^32+1-(1 <<< span n c))

private theorem layout_ok (n c : Nat) :
    layoutBody (expand D n c) n c = expand (fun w => D w-1) n c := by
  have hs := shape n c
  have hp := (parts n c).1
  simp only [layoutBody,Nat.shiftLeft_eq,Nat.one_mul]
  omega

/-- Lane bases and guard bits are powers of two with exponents divisible by 32.
    Reducing modulo two to the 32nd power minus one sums the surviving lane flags. -/
def tile (t : Bool) (l w k c : Nat) :=
  let hi := expand D l c
  let body := layoutBody hi l c
  drive t (body/15) body hi w
    (seeds l (mp 31 k) (mp 31 (w*stride t)) c) 0 % Q

private theorem len_line (n k g c : Nat) : (line n k g c).length = n := by
  induction n generalizing k c with
  | zero => rfl
  | succ n ih => simp [line,ih]

private theorem len_cover (n s : Nat) (xs : List Lane) : (cover s n xs).length = n*xs.length := by
  induction n generalizing xs with
  | zero => simp [cover]
  | succ n ih => simp [cover,ih,Nat.succ_mul,Nat.add_comm]

private theorem mem_line (n k g c i : Nat) (h : i < n) : ∃ w, (w,k+g*i) ∈ line n k g c := by
  induction n generalizing k i c with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => exact ⟨width c,by simp [line]⟩
    | succ i =>
      obtain ⟨w,hw⟩ := ih (k+g) (c/4) i (by omega)
      refine ⟨w,List.mem_cons_of_mem _ ?_⟩
      simpa [Nat.mul_succ,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using hw

private theorem mem_cover (s n k i : Nat) (u : Width) (xs : List Lane) (h : (u,k) ∈ xs) (hi : i<n) :
    (u,k+s*i) ∈ cover s n xs := by
  induction n generalizing xs k i with
  | zero => omega
  | succ n ih =>
    rw [cover, List.mem_append]
    cases i with
    | zero => simpa using Or.inl h
    | succ i =>
      right
      have h' : (u,k+s) ∈ xs.map (move s) := List.mem_map_of_mem (f:=move s) h
      simpa [Nat.mul_succ,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using ih (k+s) i _ h' (by omega)

def goodFull (k : Nat) := absent 128 (3^k)

private theorem absent_mono (n m x : Nat) (h : n ≤ m) (hu : absent m x = true) : absent n x = true := by
  induction n generalizing m x with
  | zero => rfl
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      simp only [absent,Bool.and_eq_true] at hu ⊢
      exact ⟨hu.1,ih _ _ (by omega) hu.2⟩

def domain (t : Bool) (a b : Nat) :=
  (Finset.Ico a b).filter fun k => k%stride t = (if t then 1 else 0) ∧ goodFull k = true

def Bound (t : Bool) (a b c : Nat) := (domain t a b).card ≤ c

private theorem merge {t : Bool} {a b c x y : Nat}
    (h : Bound t a b x) (j : Bound t b c y) : Bound t a c (x+y) := by
  have inc : domain t a c ⊆ domain t a b ∪ domain t b c := by
    intro k hk
    obtain ⟨hi,p⟩ := Finset.mem_filter.mp hk
    obtain ⟨l,r⟩ := Finset.mem_Ico.mp hi
    by_cases hc : k < b
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨l,hc⟩,p⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega,r⟩,p⟩)
  exact (Finset.card_le_card inc).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add h j))

set_option maxRecDepth 3000 in
private theorem certify (t : Bool) (l w k c mask : Nat) (hk : k<2^31)
    (hw : w*stride t < 2^31) (hs : w*l < Q)
    (hp : k%stride t = (if t then 1 else 0))
    (ok : tile t l w k mask = c) : Bound t k (k+w*l*stride t) c := by
  let s := stride t
  let xs := line l k (w*s) mask
  let all := cover s w xs
  have len : xs.length = l := len_line _ _ _ _
  have inc : domain t k (k+w*l*s) ⊆ ((all.filter good).map Prod.snd).toFinset := by
    intro j hj
    obtain ⟨hi,phase,gd⟩ := Finset.mem_filter.mp hj
    obtain ⟨lo,up⟩ := Finset.mem_Ico.mp hi
    have pe : j%s=k%s := phase.trans hp.symm
    let v := (j-k)/s
    have hspos : 0<s := by cases t <;> decide
    have ej : j = k+s*v := by
      rw [show s*v=j-k from Nat.mul_div_cancel' ((Nat.modEq_iff_dvd' lo).mp pe.symm)]
      omega
    have vlt : v < w*l := by
      apply Nat.lt_of_mul_lt_mul_left (a:=s)
      rw [Nat.mul_comm s (w*l)]
      omega
    have hwp : w>0 := by cases w <;> simp_all
    have hl : v/w < l := by apply (Nat.div_lt_iff_lt_mul hwp).mpr; rwa [Nat.mul_comm]
    obtain ⟨u,hx⟩ := mem_line l k (w*s) mask (v/w) hl
    have mem := mem_cover s w _ (v%w) u xs hx (Nat.mod_lt _ hwp)
    have eq : k+w*s*(v/w)+s*(v%w) = j := by
      calc
        _ = k+s*(v%w+w*(v/w)) := by ring
        _ = j := by rw [Nat.mod_add_div, ← ej]
    apply List.mem_toFinset.mpr
    apply List.mem_map.mpr
    refine ⟨(u,j), List.mem_filter.mpr ⟨eq ▸ mem, ?_⟩, rfl⟩
    exact absent_mono _ _ _ (numeric u).2.2.2.2.2.2.2 gd
  have ca : (domain t k (k+w*l*s)).card ≤ all.countP good := by
    rw [List.countP_eq_length_filter]
    simpa only [List.length_map] using (Finset.card_le_card inc).trans (List.toFinset_card_le _)
  have num := drive_sound t w xs 0
  simp only [Nat.zero_add] at num
  have eq : tile t l w k mask = all.countP good := by
    simp only [tile,layout_ok]
    have ed := (parts l mask).2
    have ec : expand (fun w => D w-1) l mask / 15 = expand digitMask l mask := by
      rw [← ed, Nat.mul_div_cancel _ (by decide)]
    rw [ec,mp_ok _ _ hk,mp_ok _ _ hw,seed_correct,
      show digitMask=ones from funext digitMask_eq]
    simp only [expand_ok _ l mask k (w*s)]
    change _ = all.countP good % Q at num
    rw [num,Nat.mod_eq_of_lt]
    apply lt_of_le_of_lt List.countP_le_length
    simpa [all,len_cover,len] using hs
  exact ca.trans (by omega)


def series (t : Bool) (l w : Nat) : List (Nat × Nat) → Nat → Prop
  | [], _ => True
  | p::cs, k => tile t l w k p.1 = p.2 ∧ series t l w cs (k+w*l*stride t)

private theorem series_bound (t : Bool) (l w : Nat) (cs : List (Nat × Nat)) (k : Nat)
    (hw : w*stride t < 2^31) (hs : w*l < Q)
    (hk : k+cs.length*(w*l*stride t) < 2^31) (hp : k%stride t = (if t then 1 else 0))
    (ok : series t l w cs k) : Bound t k (k+cs.length*(w*l*stride t)) (cs.map Prod.snd).sum := by
  induction cs generalizing k with
  | nil => simp [Bound,domain]
  | cons p cs ih =>
    obtain ⟨m,c⟩ := p
    obtain ⟨head,tail⟩ := ok
    let jump := w*l*stride t
    have up : k+(cs.length+1)*jump < 2^31 := hk
    rw [Nat.add_mul, Nat.one_mul] at up
    have h1 := certify t l w k c m (by omega) hw hs hp head
    have ph : (k+jump)%stride t = (if t then 1 else 0) := by
      dsimp [jump]
      rwa [Nat.add_mul_mod_self_right]
    have h2 := ih (k+jump) (by change k+jump+cs.length*jump < _; omega) ph tail
    have out := merge h1 h2
    change Bound t k (k+(cs.length+1)*jump) (c+(cs.map Prod.snd).sum)
    rw [Nat.add_mul, Nat.one_mul, Nat.add_comm (cs.length*jump), ← Nat.add_assoc]
    exact out

private theorem absent_of_digits (d x : Nat) (h : ∀ i < d, x/10^i%10 ≠ 7) : absent d x := by
  induction d generalizing x with
  | zero => rfl
  | succ d ih =>
    change (decide (x%10 ≠ 7) && absent d (x/10)) = true
    rw [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨by simpa using h 0 (by omega), ih _ ?_⟩
    intro i hi
    simpa only [Nat.div_div_eq_div_mul, pow_succ'] using h (i+1) (by omega)

private theorem finish (t : Bool) (a b c : Nat) (hb : 1000000000 < b)
    (ha : ∀ k : Nat, 40000 ≤ k → k%stride t = (if t then 1 else 0) → a ≤ k)
    (hc : Bound t a b c) :
    ((Finset.Icc 40000 1000000000).filter fun k =>
      k%stride t = (if t then 1 else 0) ∧ ∀ i : Fin 128, 3^k / 10^i.val % 10 ≠ 7).card ≤ c := by
  apply (Finset.card_le_card (t:=domain t a b) ?_).trans hc
  intro k hk
  obtain ⟨hi,phase,ds⟩ := Finset.mem_filter.mp hk
  obtain ⟨lo,up⟩ := Finset.mem_Icc.mp hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨ha _ lo phase, by omega⟩,phase,
    absent_of_digits _ _ (fun i hi => ds ⟨i,hi⟩)⟩





private def totals0 : List (Nat × Nat) := [
  (0x650800811405b144c15518645584c64455106429584a25a1541554154a600281451515955d85454001594516414453874779194a544225045d6d49062555550505504159471111084621414598574d6152114401951a52a54c5599951550555d,1),
  (0x458186014016240de169711a50421348551d1105d8797151d4155501955861042509428501d53766200160559595895640451055806180044519e640490414616559461228309501058b511f9501a5560528140648d447541515460176665105,0),
  (0xa0b851550531649194255844855c315549105409501695761d54962154917116a964924954125905597055555d410655124505959651414a5656051555c5555e21855864521415544574001152518a44617146950559465811965e05554541aa,0),
  (0x1645035465019268149d55120505253414661545555247c1559415150d46551250108856555581908205ca509115591516645841505006686560a555111191514540519a00452a5503595905058511104b75105919169120058a1a6415044545,0),
  (0x21205120d44050525588467593556641515055100417a5455c25259244055616544551482085914156068a0555441821d9321424141496515962546c0040611085a2016a911164045a05a9040a55a2029951851c15541485414d411917154095,1),
  (0x54a6d0e51a2845142811910595a6991811455d4421a5109045153054272a445581551b695845549680141144559414580518a4060411559c5429941155556970648147690d26565575215006156551504d411657591505055655419854850912,1),
  (0x516951540511545665111315a54085518124614025141655501215525214845595a00210d1614401e89451568500d0c1592064006165696945144414978d54a4da95801645159148b641a61514955439591085205c615545521592101d8540da,0),
  (0x4525146019085d0341654052759261656144451954c5c850b42d114419d5954508195164096a5a40d0018699d0454565652555424110115485704471151260545655850505514505442959901092a40519190261958568444645516455511514,0),
  (0x15459d861544a9151482d059045234144891596461452552a312509552644565849aa44956141199414059085c000911440a105591554708544450520495545d1970164024955899d7844aa944c85144234002965d14512561105894a5645115,0),
  (0x1450124309289011565054445519a0159a961612464160425521169608d24465385195165517044946568e559513015451659553224450505159114916085509295505d86558195105559555144b08540010d60454ad61414558615731511681,0),
  (0x9341475055a15050158511d594160507d540314210655841151c56984945a5545640010542c91b5d05221111c56929970450945559076025411570542a4994990005659550565551150455848021845825961049014510184169a1a9c5649011,0),
  (0x1655600651420656410704025596d510034550244640405501459508045a01a0c555e65549511a55501502659d5519181d5115554551445e52844455100395845e69011540e11454455489925449510559251819946264495920420559241459,1),
  (0x4394504505545259501465185091513525454924405561458545644d60269546d55005150621518111410820001945a45459255417555d119554140f514405261247595419240246bc6d4522504605085855569604118880c40c555145555090,1),
  (0x122552015758145035390a565936917005a5921111d7214d60d550515555025714055105002d964662599115426555d8451455541714a551859c425550810160956505514d4548553054445c5154500504165945549b4106605665014456a0,0),
  (0x9c4059149c4414f02d595935115555044584553840d1545a58c9542514650085046590e55475462111e51140d55559576755154559946918d24466d4454158581525905624414155950111411a446d45646041a5615068921455649525554457,2),
  (0x1d1151555960915544805554046595159200519d05561011c5195195405505a566a3558163482005545286f550921276685280406859105994101514150044055ea55204211904545545152595550503450211081054558978818851d1121910,2),
  (0x24941d911b44548d174559440626282d8269891544456515584516151155157585512510108416442515816556816054755684483560115a9424587160195869d8b21685844191695d6549125355449585c9696434a4604a49629001d1561160,0),
  (0x27945952556840196855504c01411454149405615556011881110470159515500cd550641554691111855d6505964d4025044555056615a555924997544184715154156415884805166058405225d6052270611c905554546554156205555401,0),
  (0x49944153483595614c55444155644501d1141d950b544d1156945147050306451c82612211204144154518564482629666004159a595345c5455715554b11469145250601756261445291974446c85c654596954918051548095544624500480,2),
  (0x47559255105144c4d5540da555f74159540825552a5609251110050101c44c545859644062644a51881496830425231080559411581506141364058141d5084855591005556115250005a5517160441368751d59940504001565644865605420,0),
  (0x5695521158155565594411515054921411514144b95145766654900511415150451e5a40841565154151194e549940c446255105015974551545946510015565551410005565152416116451401651655412445200405119c540059d1419062,0),
  (0x54651441444c98515e4031124400580660a95016214861814730181a4a956110100314492524579d1250709605955640954149456965193026094c5045145947b5994909051609455155641486069950510264250195940a5151725416259455,0),
  (0xa45148140085608984599156544748455810556014950442811a85453665944c0155612625345545010415566856556555545745400844401654411569d6a8494169484815561636059021442485a5966641601185519951e541955055503914,0),
  (0x508115543415514154521016a458953404abd825001d601b9425840416556514155011569554151d55640286445c985404116506a68585411451495545f55512486012711529411555414e095554524055968d917154d1621065114456455546,0),
  (0x5d411bd8544184c4179644511511847da45576165157554a27915511544551544105d6280549192d24554119510415920c5485444154148030512c101614b15250ea316171454646659ab80006584568219f0845518000548a55154199151006,0),
  (0x516004e446159504d5244565112046846854954c5809555064c5416854d54655416f5187240255264457115564228554102656a819113d194a54750061d91425440584305505d9544560541091a5500544542913585515105595415a549221e7,0),
  (0x95d5411659210957d549405546c4464191861c4241d44411000408881551442519455494e851890fc4456517144d65d489949e2555a44115055155557554440565500915955452941995549044d891950d551622109496585561151445e505d1,0),
  (0x954558929911559555910519045142546059905b556194854d6d44115c2115a91c459100054455a545e01052545400552c4100809965910414181064660816855656e4a12441a516056d4055946551db011544445a4265441455155205d156,1),
  (0x8d15750135196804551994166b4620151266a41558694444a505445d554e25950424450251541552098919560540422654b695655d40d461616504044a550892515b6b111455125440520448545561a654045049055a4094a510c51584544006,0),
  (0xa1255015400549519805102154558e564401555595511254544595544112550565515140193099085e1540e1564611611a945455a54565011164555750609456160661080568961a79569060d060915596151604256456745044153155141656,1),
  (0x1001604055195144170555956050c1514542b2162459451044218048e6748144985504155005144085542442624161541155451150980599051903465455557a5009446221550a486d2656541e1495185a1c55104855a5504595451947450463,1),
  (0x2551750256954506ac497310421951551660440405705541914151014015a155d40a4140a11e841416980d91404551490055805555407618009015190655a465824445445f12491d4d9061591408021911511854100411a545362d4665975549,1),
  (0x4004515751914d5566596501166159141ae5550119256d455995651044510451d5a55c6931525110405548942094409661924644598044d809102181578565c54809555144d5541c0106611142081559441450643550590905196055525084c2,1),
  (0x575a54456956790585d8545c4012094e1251665447018404596041060654195103860985681c640149039105951554844951a7655455868555410020151990521d111845085554e8644096105910214959769d1854595608655575a245150495,1),
  (0x55712b156461415150046550d145430614458a411454a9449294582249314151145055bc545a668a11d01411560c11916815550119255445485c95145495616d51954508558145515418049425411014a0c0465564198d616015960055589846,0),
  (0x41180401945405441155554511991015167592545001542515195569445194b55554a01a5455e1480a6484160000055649004b0547d459458601513914c2956090075a04214015616484441565555141c8564125941096090122254640954515,1),
  (0x1235400e704456b45f251724840565075019a7456045526556d45991a156354551559402648514545265546195645656a5594409a419415780159955544549d455494881515c510d516105ae441951a900360549b62051a6554529425c1216e6,0),
  (0x9c1443484497491025500412051d65455056ac5581919547112510459148126920325426589104b545694948155114495611a01295a10554455046e4685b5094075d1557504244104505556b584994471915451545018461d5549362615056c6,2),
  (0x114458061555560745044916654da80544196141416125555056817959018558140065416751414549510a9595725545581a166414429464061605443590445594054154d6541804a5845d1055480525114a6641096949581155914149119691,0),
  (0x5b545c4442e5142216859865072151591145440502565445514156555818659a40d54411111510913150592451a2595184289114366894602059595d6980150ca1d044d13491419615684a025555a8595656140541c895c5e460245615511755,3),
  (0x138921910548216425161068621460644524482555c1565556a1589506220614495f5545a0590044611450515544095070a514794415524504065541a650001a0541404359158484c402b41550551554759150601182a561a5010945025156c,0),
  (0x4851057a9a6a691576164555f1554451019559046a5814106c1cd4711595004505121544141565105940151d91d627504a1414954e1807161541056522995529846490858955544a569065549d957b6065219601ad09464a44a4745541915855,0),
  (0x116556450804491258156591445971546654545054410821ad11c4985145155405944414951845410057845ad512553d5411055d961085811516015590545c996a5428210395016839489214215942435055266551965297aa0a54a891511016,0),
  (0x1b61a1541450833645514920106464b14104842a4a594545205644149451a554659629115664c000a2194414845218a08a455415494052155695161566008603150042ed44445615400459547c5540514169c69191118614851945556589514,0),
  (0x85060952945568048594406999524a4961a0168140544465549221089552443952d52a50040767564699554614d9041553141559615955c385654550e5b449902525504185505d5aa4442544855459825555422da028956504a645191188d650,0),
  (0x61b14504194101d0051d15984944216968795549d422ac90059104d1180585c401624194a131444c4c4115145199ae654588606180642114558844546508855d575109467544951219515595857165114055114030451a544561451159501589,1),
  (0x42469ca9645a150864155445a6245265151558564809524105c945624194505494652554854529411155558b448d5915d15515a59a04105750990141a574d9565955558c663247801544514254581544840640785590650d5504101502355124,0),
  (0x5545494519a550994445116445050517665555630e1010554555580592a7401155506c85c55218a15448d44845553458551651118591541504145c555124855419454505355018951682890554a04d51196628c8c255142011055914a1441481,0),
  (0x40591474542186214b1015554540058512554558515166055108415504dd5154555441510665085b2656d88604c54941022505200241981a445550255d514141514546944512675861859441511188d16946454026500446b259545151014107,2),
  (0x5011552167052455465de469207429611a1a95683412572175510a255955521a16048e154605d4440565815159251841614055646215645850554512526406508c2115415411121b1045255c1546102505141348010a52054556961251945418,0),
  (0x158455441949115006f945691586116451510654144158001515409925755d5655555544d470158545544941675c442450a014769ed81051156964251550664119811c66141169659485154d53820a1d448c6515645941581430117685516445,0),
  (0x95a54141e191551806d55d542507496150610550542551511505641515505244940405357500557484881505114141a05795456951141105155444410612549b450115052451184015b50505551144521c2245849155156454915011578a5418,1),
  (0x6555418500004554511604ab8545885119d49658544d90611515a4595a575454695950e419049ea8551116550d181555550d458404554245785500d84151551c618084001755101d5459156a55155552154611540545a8911515299791a05195,0),
  (0x9111450817511404101404599d5049d1842551034d64594a84515488949696954161c5585654564050aa561e4c4511565592908e40765c550550449675454565112065655114520691025496550509d15654b9584011210558a106497882194,1),
  (0x105605147849715550521100a094055519058419164011c58a171128445141a5c0445555107145711181811114449864145010618161428196091540979101404214400109551202441954495571986a2054e0d8d1a425109659661a61415510,0),
  (0x5550765554295052575451771195250601149016d599124259759151a045d8144455105544495409919b4450554918421c554906101d59425859e141512454a594557145441509a5c1035045a162956159156681055481551180169665951150,0),
  (0x59561661d05014928a051106554694588424457848964448712941094b55584598195616635449551d45955560814675540111651265421955d553855410545912555904a580155357856197956606545650450255510504252115124059599,0),
  (0xc10305042125148905d10d05325c414804559914846445060659665040959116165359455501415800515141291055800460464511491090142535c40519a45640450010644744406444506c3159951414455a5455015481444582564525524,0),
  (0x6144981e551540244a24901940c91670410d1521495510265a25505a116a414a140101512444530924215454964d8485560559151804045155453c5311544427511505045501250116e25736556860c15401214555545269a1160e5380291501,0),
  (0x145d9549811d11605540c1d0119454529471b510176852545545189541489460599542465555015105f544445500455945f5161915d551400944101a1598544c411555545454469816400a60005595514468a561115058455656101151548055,0),
  (0x64904514528669562540555709545154478952454559057900184896886c78951402015a6205855282b4174395455558548517641181536a4551580514458945d032554186678451458455206504154998565499455592405090015455544491,1),
  (0x869114552499d912554552855555479168552d85491955555d9057521609a54f54516115141a17892416014a680549c57015495d105a821085dc30011451048439658416464560540dd5945a9554294050051569654a51055305559050599117,1),
  (0x805d5490214110511544155655e21c5971864da450a5d514d19541456612129185156810018954051545655155595c4124041156662555651015455556415544545455a021985559459316146a087925565944aa555541550910566555142512,0),
  (0xa514315415096050554550455b90994654869064667850165ad05415045065411159644849c4185191454421992901e061d610521551a458590960048554546515565246171511415995100585256106519594875861572114048a14966b9064,0),
  (0x1091552599901105565a6941455545f56485647558535494557904535719504544905455484610085e4011967b95d160867550159195714154015144a15901a6e03147055905521514144a55565436665105061a615621487055640011012592,1),
  (0x84652111555292515850225024a637045a44045091555964090919144214d048688555d41515604d52455610525941105141445a644505510d1441a5614188860468249124559465d056456466965545566c126440585500754e143ac3564704,1),
  (0x64465559154748955554545b46422645811451515115a4641500841511464550216581890155051d1555565995017318440199c372815244095551145154504545981618924456a4704d0d45c659106699155165b15490509914154675551550,0),
  (0x505181435426548555114195141955235511966190454201c401404c20085991240d5654515109414595940e01554555456a501541557a5c59e418198907845914a016e6086140255545915496464554a55612164055513100a2018511515450,0),
  (0x414511854691961e44a161155419965544555995000531a42049951048551449512895916601760725645e5a414959954014246614116011125054516255175a254417a21524994141a4679155709a540001c21bd27059aa0440541044586190,0),
  (0x4215040580495c44475c455a581268575453154505d3504d65dd119640515961164560544c068806150d1512c1545005194413390d5c2d1d54871050164555d590c05966045691511649586545558452a856140783545455518854491194516,0),
  (0xc46454195511841414245d25612856569654144555656104725c45590e10c88464c445659245a556350956514056559f1456954101045052142698464905150654526691951181564646699494a5475650125615902590950945492d50055244,0),
  (0x895151185549055ac5457435055566501866114424502c82445205919254d0b96a01525820659440555590551982045955959746a41895596042540980405775915d55541152181242089a5890d0155548568555465555420069255040559239,0),
  (0x58431a1a252d8c0829949275101044151011944251d9525456521e878944565a6d6458d54495364550141d1194856056511551045514b4465552519551255494511544596511446475850155a4499225549004585d42a9869156559551038595,0),
  (0x1404017585910954119d06a111510179111498411895419255865558565573305589ac9456455930005151551403494516455127415518865582c55594b25a51125d55984544526942445755042109410584465567751115625a95405651655d,0),
  (0x1115441411852c68a515d6c511299801205221522262909045444690155111504145158001145c049595469498446045551861047a75284255d5503943491814d404b70011461059704a2941055d55244040464098515199245955561b685549,2),
  (0x171102949014561505115881d40559241848e630562456553154856908c315406930956d5654584864145056cc6416122540400457551146d559d55445515448d09922056565186a641207501122005591465419544154579004154619554590,0),
  (0x444c029611191590813530905090245a822517555605596255b12588164951454055945180514486145d2554111628119054951504524556554611b454741059144415167544025154451550d486519159004585651115d4591d029456405595,1),
  (0x6617652c467450915556465482a02768543576164515069492550894651b9816111644484551944114514364651118854055c1510842095775600916a8950961066b104695481815649218514814950552456291651a1994711546155c504980,0),
  (0x1d9401540151c5d4451595495442211155556517a5214841911915b506a420696695955868a1400541256857491d4550a0050a214059f146a9544d84404a112d056112412054a6351450206470d00d612259805254384259465c84605150515,1),
  (0x965665444d2415596a1120b11c615166155401758058906450059601456656d4400544841055005545046604c0452654a555054a445964545746558941289581591978551a51442815851215191864104450996000110450283554b18d414655,0),
  (0xc404056574455466557475246464b154590510595901445266612169654650e74015c5d545855a82401a5700510535549594090516490053915465064190481159564544414194511a51681151e914938589600408a6d84a289a045611559117,0),
  (0x508b09a521506140949711412895504520d421598255544495195465957118556842b405941740005619445074219159154959a559a41051614911040415a1840419594015955915421554128528854501055960046688521141955184a95540,2),
  (0xe015c9a559d211a9544851a41147815165696420c054421516545875514464518485516a15645051859101541659050775074595665e0d11065594064585a9b5065a0550560016499441519441120755414141805118518511469617451a4144,0),
  (0x47116401466058555055544a12190423955105554104696a25657110559416759930011449154a45159441101569654453510104950651245691154803a404410a50609140a019856111a5164c01455901508855584541106055064955a60945,3),
  (0x405059555555000440e421463150159554558a900411555441240b4568208586846674451a99581c2c19444f9450d54615191452810424d10451544660412254a144291545255451555a551050955b85255511815510a121014759a04796555d,0),
  (0x1861416d95944946a50a542d01455c455084950524506109041405526849c0044265108222609470a02542545a18c150218447913661815165407815873101fc4595667541719d720510024011599349465481446555145d152543015115005d,0),
  (0x74491414694905d9565454d14d6624151006146da56a418145110650554153450e595481155161955708484155014528149a5201d18b484615144492a55505b5d469d999421590814244159215168810156500501619442415142a4504755131,1),
  (0x91188a1185516b45147905014501901155a62601255d55655606e93344058459f564941511685141c247e661055494b15e5244b580547544e4455526d8519459627116186d35551541a194552006cb65457155165418e455546555454975116,0),
  (0x5414050464582159e64445406591544957535559101d005528044041804201c4811051aa05192444064916245916d4584996519b5602452701151971501554406a1d15451611045294150a54485205099376530696565951151510500544542,0),
  (0xdd696504556153405655b29d79143d4847445dd1205600d45950601559588542a0ca915155104455451585552145561a59455184961c99941652190558555a581485e116a725440d04002694e1545846516846520651254550d6900545146359,1),
  (0x211054495550714565441505989559504647455410524441445a555618965445d674048901569545415ce448541a5481541351529159615d489151495d451a415110401545911911452500515925455618520420001551482564211656444,1),
  (0x4252516d485445ab4261596271964124169554540545214644181106515464546242c44506240a64099495a2762048864895941d944655d55554a5515904471114418cc0047748850451100c4754921510551604905344935219415518940207,0),
  (0x31554541b251019519552d1507251154561a6111016004110015595c54521515114611564253312465444955ad448064811d546064018864465242641d999514101c0258a749a8da64085014941435675515595754542151552481595654b455,2),
  (0x455542a1455996150041989105a5152516781180415559542103115555d5d414165295a511161524844154186842a14565844184447119055801610421261514de01c25d2556159f11891154110514151056c1050941492596944d514a055949,1),
  (0x55055150519519b575e545c5150159540755410f1d52a86d006854504544516464045551975556540ae615520051136541484d549101566545454895160165134109290900001559228195145697555441498452596105041513517524553115,1),
  (0x784465d0995561588124462645091599969453654952426185655406231759120445118262404061c551591c55416197021551144151955955419446914608664749801855515185001046654504551042274412419251555258515820557644,1),
  (0x19144581899c649d151a65550c65049145015997411520151696609420a5159051442c555911496455040554646555183516215162955041a191495955841562166551c1684261f50445414055425905550584101709b10511814441050170d5,0),
  (0x95a60918510565500514458050458454546a5d091199515d4b605502145255242041479115300200444d518914a88950510455295209a044905405197695266c191470649156955c549dc220a05542000455a052610242664890a58191192611,0),
  (0x15581515151465016941041121f0556115164011c14a8646a060040111064115269e9d2155261954556405149815e045b96c9085584d41f8244e41455855a0186569171445f11683041950527914081415211505283554411616455505055568,0),
  (0x491525261014129451806465501546469196664519d60449556555144014597537a5586687045822506149600095204440512126041554516555054088255b112a5095552d0512514405415d5055151456450443151314c14051956b5529443b,2),
  (0x5049185415650680d8502411a2d47915479550495181155d210955504153150414460405a55559515d44110551661011850686634563449a175554619a1565122516685151e60551d65541041517644d01441654119115004d5125514036951,0),
  (0x4b48561514191954054428724045641045820610101605ce9618922246551180515014252547995425415151144510502656591909594815534d5056a445411110404655150416515511a860442559091544359151a15d35c107019208245001,1),
  (0x500841b92868251c9121555669115854599595140515511364409a19511565124551a0590500525164b551556566596512454417526d1511113511510159a4a10851805b4552451555e0020a7804544944517504a81415914504845552550816,1),
  (0x4661545454405ed02924d544f56445e650540d5b8545556145411554454595808149d9965a81554115f128465244986568625901516104099455100644156505454481851045558681e5562141974c8584060680005e59101615556584559a16,0),
  (0x4505196624454155041d4564420545091554040a949c9196dc5000655425459a14144d915079915960d66854405040024519565545555455155451224511999891645a945504564514be544155440504611444651550878045a1440205454296,1),
  (0x15525455955d810d256954655626253421599848909b5550898a11900952c5606650049414400474700205861c6415419565525c6586dd5c011541a4060b265149624110695014504080441525859405059141445545659159517807655c6956,0),
  (0x5254e2a25a405750430951511040e411169855056004598d5952452045d54695e040046d57656521c255c595450454d4154118514541891606a019119495525015189109a1155cd45144e55a15454115461024a5051104864461501044194855,1),
  (0x418a6c6524576055484504982a441155019695005595565529950569610d601a195185d18d665601e17559519615405641595415165851425090c5115159c2096578511142491646240625554911541055194d75441d510b595411468141dd55,0),
  (0x4828590845525055510154535449d17444d505565122601512841579494449910065511106555004106410041525019355e129115440c1564e4550041559215166355605054411e41d5459454541440060284499550145051091d65a86416565,0),
  (0x952059525141557f851114a51611851c44354c54225c5521451960604a5105660754ac5455505511951225452455a5a414044651c21551854595581141284404581a15a4140655c948582d755501050852a60429402044544151641080481531,0),
  (0x55595211400517155024615541459566055a65e56c355551aa094556c591859005165145780522544465d1d5146614415098156951422512945510594450875a4c054211059a15140d555f4061551401940199114a04460521b7591415912510,1),
  (0x3196159684915559c545749c54756097518119465950a505451312d567619555610255a0451491d51012115454f95756414c94408401574849055556144448544906025457ae5a51182558658555290151429514614429819955914186485c9,1),
  (0x91814450e0051418a81655555131474d1842675065940d059505955618458984808549699a21514158e555545d8501112251095152d15c15055558946711135540251519684444814191589a55794035552512154640c1146503465556559548,0),
  (0x21594414445568441609460195e0c111482591551854685505548069531114674195185c00102114874845d651561501055151582408454246098649094585555ea45156501455156554140242191d59583590a5695411604155910401156140,1),
  (0x60396451059151105456cd55516594154965567b540056155565540d052515e75545057455745554550846d61118556a510315504602045254a9b1464a115054418f5995951a85c51a95751e5605560161946110564695c255218a6106500445,1),
  (0x519241c46100d46452455515451b4225a5472994699064c42514d5404818a455999144515c11a56004514a160955ad10012206345931515b515520144560a69256c405666615954155550110402115554444514555ac8754404645056562c51,0),
  (0x455911411ee16851120d5910250664555954814455615d015d591415144926909564511a5116854455446964218842568045591510a4494d690554e514554954340144880485651a011520458155444465452652f140595d2456086144195555,1),
  (0xa51a80585f645251645d1a9595462d9159441145551411051661491450440445d564a464425528419420008586551119454646550214705159564095404585555052a94597845166a4e4916095525b1110043059013215555051245814958845,0),
  (0x5a910d551408456547545501d14510510445664541595d091816515001955594a262510e1944095445619614452a689013114b9854c21185514555a547588052695650554986486835538137019d570100246526c989b55514215d5ba7569525,1),
  (0x89040921444556159554d698441514261450505542a9559140505325511494ad855a004728001a48105224162718690468651491114005c5811404514240c15492551455145451d645598125510608556411142c495470114535526469445544,0),
  (0x5140151102414210918554155d40505315945226589210015158414c500599676a4011555169144519511508a59e54595021202151655511429555a145a41541009124145050a51990506d285064121704824265521047566115821061154155,0),
  (0x690550421892258651167611004081554068091145b6a55158565e1511151c610d164403406915266400011695539005156219146988254950590451c50de5172201541e1518c4501c81245a44a6711926550545148496459142185516595124,1),
  (0x51a1466654554d98549392a421555525150d557e506688196510559e465a42575465046499511f63e559694784252e844e56005545516502151152a4668441234d995544495156102145415694d85649955650411514151952511416485d5284,0),
  (0x995468410604445056051545249904455581d54a5140568a9500d015554555151155261510041514500056512c1505c141765280294c691179c7c915795246b516515554410d159515463add815154f951cd4151e4655f1d6c56460010114651,0),
  (0x17414260a94005114f918107a4901851517545d8619504549550681459544a1719124598155194c4161c94466a541611c50521141501519061216d5445415608618b52424295d851454562951418050196e44456d6245415d4b5155758156471,1),
  (0x5610540958501c259441c5485346609059590795555591590d4045504245595951481865d146454911d05459691565605c4c1755556556884695545154505451125615845e2115481145639306551705552124551485546554859215550654a0,0),
  (0xa5151455556495559a45642656140615a97656555554441115211986652268565155504424861189405414154855554845581980614545271255410144519d155c46a80554591050511d304682ca49051750155159904166052452659451515b,0),
  (0x141520292539548559005865691514805560459505641601950c2654154a155554e5919ca020055101150e014560544640056451653ad59190954602193865050054750596551d544593558145444d0955543050984691186861989886589904,0),
  (0x4612551143750505a452404209110519a456d544011e15b650d055e2857545415d2505490516b1454a281440505155404844199555451195612d95018114199441534c8576542455499111444555959015c51199824155159201515124945045,1),
  (0x585646159557965141504141515569016404456a2856651544519206155825441110526558951155410898b644099946a9149114242c44555d513251155c061995ac152505505550829522415a456d9959045615432456855560400058029105,0),
  (0xc13408583d04104594a34124155211850793115114554191945456520558485568590e954646146059525855a1150545552344d554925150505025551a54239959552854465545616949544401115095850748d6519161825154700e47848a51,0),
  (0x1d124210296415547614094e102625691501131514a90525b556514848114240509500345527891454451d9514254d1d4129a595611068414554142551109114351650011054ad9d5da561d694484b5506665505455460485196954501495011,0),
  (0xa0c1140124551541101a061250055d53e11512915514048510545954515855091001a18518a589365397216245056219054580d1116554126099b254764245101852559967199584515c509545520154c5993155594601945952479086029902,1),
  (0x48045501d80155d0b695a6044699840041504158543240111a006154814145555465555365160c05956050c464015444011299549c1281495510046246902a445a0114154c4d46645451459591554421565959148a511484c555551586180515,0),
  (0x165464158059a41551551551d114521244060905141501409544109155954003460941451911501c444b94132455557550a9455141446144a5546940504d4028155a4051404425514485555241a5856146935c5465a5141591611155586b065,0),
  (0x5f2655144d152589165a95d44544660116a11411a5810401584594541e585147556a054518544650455054641641686557755d101829550615501115614451954fa1615540110856214814621061255415401894551795155152555a6005056,0),
  (0x11955956646595120c16a14a516187116845564a8445552205605185d915464c84501555509949151859299555194958544550aa096615a5151912c00551504698155105455a16551e0554105499525584468614a61a6716914081759011a57,0),
  (0x5146b31753019455880106540549941905560545115452402474455a51058106d51449811460618001143524019561644940127a052954e590148595169654595a9d941534205280505744052199555944604d08414915a2195915065751d100,0),
  (0x5009115521844554145a5236544d8195d1855540184404b14944549a401016840c06580c50515c14054421194801150812194416d241844d5515410157051281a5965186360414911065269455144950a715d0c5508596154153d500d2018815,0),
  (0x44266656084951c414e45714d15431528421e859199405265914d581100558a451a269251014495c49493558454a440262496825002a14264919165e018590145045c02151191a4440687139a69144580914485591020204424a5d2111510424,0),
  (0x216400d1472890515b441516456164545119117b6125646761864995583d544491551006145e55995a86554154516005d1144414d485460d1555954a45b584474c14011455005c569a054b44a14005455141d795141550115668144401d50001,0),
  (0x5795545414284b5152051410145105410040559185569510016454563547508d40d55556909e2755855564555010160562451191851557621035451554172a3094114a465918555534010480549140002410235ba4660c580495515290567815,1),
  (0x556465062152194994145594547414014c514180b405068954466026491254055e541851056194505d154821486c40c564285048855948955664240145555455161455456658514951147418315564598c85450551400441587655515055555,1),
  (0x364d500420153451654000130151154106210215645404f46341944458941d145964516946550150150211911c156041194956f51500004aa558094651906454597515755654151421354455004410a6971440456451954554557314156581ad,1),
  (0x15458044185855850484a10518181515545515461113994465045299144d1584541912855551505505a109552d511d91900554040100061509b54758810a455959504255945848450c75121d5552595519990395641a87585f06582262029145,1),
  (0x5a0161740555020651a1d46154965b18950c051498d85699915295048595502492060555694651515595416550021096c00856065155410a0555552115541150412577514a44405644816449d9156559425494e611654618458c959854654d50,0),
  (0xc5055564756140506d1544855841154c2411ac8145e41d4698411989185144110a21d45155b25956511403500900455458056940c5654a4592469103611970914a585281001672011465109714815865a0514450458295945d5a146284811557,0),
  (0x644685646459d56852c4431551549612660261615d6415056544551255d85141681745161d5581149565056a0057651a4d90d5111596124559245d951844d5504005566100a1452e101845047550545269d4569022571e4d645540955141153d,0),
  (0x255015141089215e4565851101559690526a478562513585545d40513441464416505001446140144264395115c44420040051494592751915916013788424415119958380114251165a644941051120419514156189155455046d5645010129,1),
  (0xd441009594555555159725104500050084355148051165d4944150152a5016405557c46126645596066555340412d5a518d402504a5042144d0500045600018455089605449701115595249958550401005465c1469150745565057505264908,0),
  (0x15524251849061660025652655a4444b455d65416d995c901064641a54954a50454625d291a015591504255022465003242785414905911245752915141019511a99844085544111054853465514bad5a65958065406946d4169549465569014,0),
  (0x75520940589542065551955051184849115851051105655487150424009453450154713942145da06c09928549921dce05965115515511661055e15155126111661415514101611516404158d6989b611655516590015144419d198531551003,0),
  (0x461545454146565465b15190579065909200595502d8c5951009041954441445434a455649874491401190861449519951550a1b81494659400101a61047ac14401591547912955502604a78406ac16665115704551541005295581049456080,1),
  (0x251021d91145195d99954526754115265011155496955200c554269d9061160a51819b189415651547855e5159656956d04456818924140552549905458619940955855995501111549419a9510761460742814550628d654454a155185d0401,0),
  (0x449595650084411850554536446194159449413551c11550141675cc1025a4344456055115556c3517a545d5310951545241594084198481555401148498650001d85451351152541d5c44c83256465656b555941a616626cd9455b653758150,2),
  (0x41110a625406914684415e551454065285a46e2001946440e54004554544549865041158965441b521555a1ee80262191845161910012255540995518455650018514951664012c120545455109165555b130a96d199125545166464401551ad,0),
  (0x5564193951c44165566435648614540d01265404109a755181914101090754419061c751554045214715a41aa140411651195445851150163519a54e4505054181555980215184556e550968555d091804915495510158079248541796854454,0),
  (0x91418016550d21105125566411415655115912a2145244251006451056112588455aa494c415428186a0405415616005690515615544e158885195556400511014d1444184d796252565c166a4045402446a2455e51651984165914a05551064,2),
  (0x9050549955895bd5526d800204594346255804570445910996155612512264968555405a9155111c196594518000165219915462d414452d541a5345e55659194414456914a6d166619a60151555580905525615581654470501535991044094,0),
  (0x1e555114198435504595195415445dc644304148354064453245155454451551412514c5885594465411447556566201d44409f1a165655552407755514550555d36182240090645456089ec15a079505514158441a0651d6156194712445200,1),
  (0x556348d5d45a109818155404511a485214555474146e6465b7d545561041041965109189151545114151d854761057516548a8541558661201d505459455036588944a5059d05454095508545045a94250756468852454844519414615555987,1),
  (0xe95104454465468475646586d411945944904550020150916188156102429646981424d58411044854045508245021959016d2569507108c010118e89564963090941441054da5d10615656511e06116950616d1151740850459d0249041675,0),
  (0x196459845210a14145505411545155b040d4037d48555521041d495549164a11015515040611b15014642250081558518342541d54d421b97152905504510461a24519015153801a545040542444549a5525c2ae0504549c8955454214559c7,0),
  (0x10951413459559818266154555552526451915465914804550550a195516450145584a15b059656044446525545554804d54455b5501065415642990b55f995415545651655455a5210918165901068005404850e6245895e16995a9d7061424,0),
  (0x44414041599d5d080504456554914553154115694514694135506510164171951522561055420101005894110745d619d0515815019565571505d61546099516255905202544650416545510145045855054169055a5656d15841c56a5651255,0),
  (0x8465159151d50556495554420101a20561461456447456c605211615551d69155690916994b5194514015ad81471556566661140c28020555069455d4d04111f514591464a3051055544655511115456d51d911640584241104f55d624628650,0),
  (0x181102584655110141960849d40594595a45617190919459501445910241505566581268459d4687500445555925a51d41443a4495558650295151419655101163199451445905001215590114a055015755204855552111a19e51551892264,0),
  (0xa001040155d0480c5315504544114109181984404585c508481110444d6587416510558b14154520555511831020045569c554151759852542564558177955140559150c984804568554505d9740066d165545964599165551809601a4c44120,1),
  (0x524558513519540106a085532c57e90d5859445d585056912185545059656551545545a559061c51805264555115541725160e55551000510625551685a49a5551651555405517590c0619534941515066954062755c94100644040255655011,0),
  (0x555582a8469511865011c68b4d95945606254862418204462520492015c155158546095564a4444695d86056a41814049410646600589910142658549855554451a4526255b1860500140758151551422894147111102605451d81454436101b,0),
  (0x4550c254506040154155497a459745854209b64151492541415094c0665645591d5579966168600452031241e42549545565462456595610e4059459151959450415140115090a9564124845400448621e569211124905490a52555696159699,1),
  (0x5314839215175c0540546517461409a484da5255525514195a64c95520415691f2540601450546517442e86d64546714552511224014664576161156131551150404588815d55511aa1419645960e5994224149014445050655d5051981401c4,0),
  (0x147424565585751466556840555455175a75565495008820412615541559a90150916665110a516344555f154153140004191065405044551a154655400855d942981a968030656114f74545452515844589b42a601524553455250485208145,0),
  (0x86554650d555505104864041444441905150864484001491e411115505109854156144d051459ad1559194645559a1848a5148d545092614a955456789d41966651255995105588151551405621501455d8095055635205454644c9458439524,0),
  (0x554449544805544024859085108588219105454951604118a050410584840416a555151105415d658419061255455614d44560161462945650595442445528650861229592591255152561b555565061495486450600545044a2345154512002,0),
  (0x51515615555669085e50a61159b41585915554515429080152650545556005461195951950107d251851419410a711504141045511413545490021d014d1604454940678050521255664414569945d1e51560448955262f525256885904a1155,1),
  (0x4040470141641595664561955ab6104551910b16911444015579156572581112595a9558e252159916161592598a12491c69510561514554818195109154562842916154565617112554500471145562454055041515408511105114716d1051,0),
  (0x952412415660557056454c510014c40c59a017504045215695545285456519805458081955151544105411026696599a59290594050b2252118951540455548850540048d1984105548c015591115605116590081149a6c5055e578534155445,2),
  (0x451cc40929854d56475445f409856b4186d64561811074155585204d259210150054945954853545558a825910455519114862915a55641124536405b5275349450462549404456815521559105544455a59405506185514265ac605f6655509,0),
  (0x5165752591286a594000014555665411549464146536155d44a56806a554565506e464d48941c940468852109485516276413128099d25183a9150d505445521440444090961940a561509555a8558562504110005124551495a515202185515,0),
  (0x1e554018b10044558506400552506a405641115c1461064660505a445447356453e6544194405498459d8255441089564dc51b4402694194548054555065535511044964a45a440142861983555958a171098931145415145451515555414444,1),
  (0x540045925852dd55441955247521544192412198155412055a516976515584565a4969d541548196424184511a4544651095845419442409552270617210551220451564415d0d15556d401a4450099560541161255125592551153554558154,0),
  (0x2141555c154a1920516d219a694009104a55a01965195f554456445451555254195611501192256504449d42549459611504594785055505059e5061e0540111540555844442a9c50271916975515144416285b12a14841255d0945084105911,2),
  (0x5159d510155565411996845804551155411c5005541745a4d52155416006402d246591481554745464155440053144595440b50413c5952e9e245916a19a4e25d51a1861665d4459a55a11656445545052158d596899454655405410151195b5,1),
  (0x91519254176614650986595541655e256456946054914159650a610a4614c848501d614445162155894042542010914685649515055495dd455a1147a044156a455655252158654ce1db1115611534495551694054522e06c786015945d14569,0),
  (0x552e8442a55958e6152541254959109a505158058161515515c55f455204202551441a5501554585540c555654e54185a71495221b9055065096a14b12445558895519554291455401405a441105457151553514542660050402449290454575,0),
  (0x5549a01419160174114490a55195195595595c90460156951369555da6050540196804588899560114026a40574555885565155a0191571019022675985404508015705505081026144b45915245476069511654c1995415565011291550005e,0),
  (0x55562854c92665042520c255152521daa55530415b424985914804142990602a516411441012969506894555544115404641144544d21451462652448552c6555544454264a50568417750017614563455555204164504681257505157991145,0),
  (0x85d5946502542145546605905a5949585458d115a510004d887571569911181051655444544484e4548555521656145600414104145a8645d54590958115514549572556495435541491105109046a452551211445549545546d805695405755,0),
  (0xe24754d5599561585437500096973a658085141194a51041a0d61a1540431515a520544511595651004065165049c707604621054015577540469557114cf19c14511c95546d6e614a547070544a5c6110d5415005615951a5108864d3450491,1),
  (0x18119c45124545000915aa1704443551515105694b129056518515500a1180050654567d1615414849510614416604615a15164555c4a650444464446010445045412685612d4590458014161576095608452054618211d10549143405644146,0),
  (0x5580d729064604541513141620141548158a6185658a55255055691451d4555411585115444105048561604614545458110159526050205c54406010114656480068145160b5911014811a2555596442565716a08555551551514465444541b1,1),
  (0x14551194055a67102a957455168111889545515a5400c695849256481101559a011555014545900136125541815156568316f54061020155455931605195065559855492659121a518451549156595845890554352505501180d408812549144,2),
  (0x41110d5114620111568a55a11d196555512155175853664551045656550640566001d8905440500614a56101114500502415805654545519052055165852685b1531d51041451c519c6d20319544450156a515d44546745a281d705598b95565,0),
  (0x41449169a654094598254108435641a4454dd4c00532925852885526544d15950486050622a65525104591f5410640555c45952c5615504529755930515514428954214d5440545885583d9985456445459594545a53c5504915591528655199,3),
  (0x487641152515490571166d05a0542168566441822449110525906751610766045565144465906451546055548545cd2a22219696a6697148101590111e9525594454065151dc4955515551650545454459411391041155475444519675502126,1),
  (0x54165544a8957450294a5044454151418652645445518554659224444550a4958595a45045c5550545c4d5563125515d18155115551454551a0521144102069c11885903646415855558519958261595071480d2144154c5151442164580155,0),
  (0x2419951451544a121451255446061651742248841c04195586317a5066d011520174158015104455555521d489b1850120da05525121944216b01146831d8a644844f8504745755941b2596e5191164008515454203415055192444915591454,0),
  (0x695408365992152429616a5166d555554599062985416485614948954110119d445195551d18565559205115054a5494203080855961941154150423c45a55495850d11415561a5116964200568b922651d65495234945aa4455701621740e64,1),
  (0x192857595456e5550915120945a44616261294812671c1150541655448514d45954483a454c41c1010554da50a54114928105471056d52a56599050201440a049645f5465118454644761245424595945904166a59151a1551196555614601c7,0),
  (0x4454515f005122065b6012501155904496155105d405964a5520a65680161057245465551594415181214600545410414919015445196021985441440ad546429040377d658445a611575415040015656d90ac08501165415e95115543154554,0),
  (0x544550544450191315540544502c8084459a49f41228609841401902100595299945914209194144655545185521052121552d4055a6021255d71500465d5061260594541055a945906a55511498d04719641892204a60454500511551954570,0),
  (0x56465a4514b1651651d0949251142975411095d451a9469582c5081a041595045e59095081441976400661626161514554011440dc552541264555155555154582049004d7a590b1116a140c555098162345809465b31a14524454598118a510,1),
  (0x4140118464d96646242440558543018741555550a55a9595691a5865555475406105d192004940940445254b450650494601d3255459084d143505111541a15d164184952cd6544b1450501d5025554c58546a756555891561443d050956165d,0),
  (0x4555654254549516756595b180045495115095404c895444475645804251115170545156696011546a56150811685078541512144050510096540900514101544d258555014566b6856549695540415175a56571d5585518020448844115944f,0),
  (0x438411d555055545ba91041b5605544e59041598641012816b955c948d5a655015d0512e44d415554891162650554557a6151a019511547819516d414105945039a170d44d42040a10598551514453195c005104555490105416915265011492,0),
  (0x56d558155105615165590891251015604149569074408960058b49d569045d4a5054d55010245511546501a54405469015141541415d55e4458aa140156a15590015551554141310691615b5810589a6251ca4160545685574b506558042511,0),
  (0x50511191241115617412a0542186190715165658552459d44559155655890c49951041e134516d5260147114514061611c1644645591021200095552a1058d45844901045579b5740565695651194c540945051694510559208564a26029868b,0),
  (0x800145582615551451554582514450d0061419eb44694504145514587c1d5008070691451c151671105105008526550650561505125551116649525156704252059544513455d91618405101494510920585054115562a958051445f5458549,0),
  (0x1654398014a0295a29c0504011614710149215d5944988aa16a444d1550560556531506568254618990e179a1548556d5052244545c162a141490121508551e555530605105c42051905450645815614549485e1548a50492214045595642465,0),
  (0xd4414426558a54516501012454549a800518514874a1101996540a47551594542574d0579801541061689011055585510939500d2655d400420594554166044c65418990814548a144414511601a542655c6596558995e551516581315914450,0),
  (0x1816454244852466b5959045ae9545806195084506414062901081115065455640815554590414147811511191b595b5975958a091710d9544681414265905d3655599151511a5552454000655c014745157445592994104458515d40225219,1),
  (0x5687105d2115614495951d1d09515994849a45464599584a994a85452d91c691804446d1415144805713946915556622240244521a1400645d4d8555715351518d10905556407846d99514486151514225516584180410d4145250962581550,0),
  (0x4645006d040951546a191a0448689281254629610460545917058159051954016082055505561144574955259054451de4685684a48245571515a515554a54561145e5204144c530545845644a5a644084815084856655544b01501475115166,0),
  (0x2114495144676456441541019280510594550546504148c10d5a450b4616566456050000589829550071594712140145012116545035560966c1402610d54955015450410100042a2d4111584045911154150757545855551a55401405440151,0),
  (0x17169454416264055580451574140202118a545845854d0690154155441580259912528d1011e541634106843645d5485541045851657049914428611145445670200261454a8d4078a11164500d5a414450564541942366590658a505105049,0),
  (0x465920506690524560559415544585168282491359c21555949c554b141514504656529c45508d5101d26585c152244464516245805515d055414247505156d51155545695566541415155f16890264a554154558603643a857405541574595,1),
  (0x5554955512115045254161521b05054511a86249401153594465559460554561575501556950589844d8925d0650444041118191619948d19954142154040044a14015165586156550005690591465c81a455158635a557119108547545d611d,0),
  (0x5179951fc5444140d24654545151402d14dd14155965054142510404d11655d515417946555481c928b455184159551185e544c3410d9384462104504951509268574506e154755151010545550514a1014b7095940b62151514342585442459,2),
  (0x12811454596195105552550971195541524110455876110454d458245591f81d4015565124694080549140154d505446111544590654558140015041b04554114050554b558558100a50115255084a84547555504504446104595551544d118,1),
  (0x155514660921612460540184d444640447655861927416654590b615a8051965514195541d9957565496c2518140140d128284026555c949005d5499060092901175a9154a440111656408690802435459515165457155170062535911109058,0),
  (0x85c490106050501649161451885259598525155b6651051945992585465569954a1964d1d9555401c898940455c5712a18612405156595885555d4d1651910020491110615d1449555150824804505075450550104805124a04f129155984068,0),
  (0x50481401759a11a61d92479a41940450058204a8925580216051849555541601a920011c5655596615044959456a864054b0625616553557151005c441954a50515a11a2146a460458694612085002911060055559594250b0c9492558194381,0),
  (0x5596246264d911561061665124a17442b594a442562590004791559c50835108911914295015295144495474c50101125a532519017054248508110956660994044004500e3a159091615541151c2544161a56605744014585815a4259651a94,0),
  (0x460824665015154946a4549416050944465466050468555164a5b26411419255415055d5411e052865164450548194464245466e55661455c4450585a10455e4442a14802285551604049157506455885d91d955a18555a4510901499444d84,0),
  (0x75510555545550549459855555f5816644615484914065551155525a64155914295655541a0945965554058650491155091989c74001d5265551529405699495158591385850570841511526420444a7641b857450554036514111008351b0c5,0),
  (0x9631594554155555185d11a106457155552545041297e5955429dd5609544c545d65516111855ae004445514476816aa15145551451155545480e2c1415694505515494a54055140604254401414c77324150556054404814650551c11844258,0),
  (0x1045b00b45598046a4d95c654419455290c44494e5525431964511164010714509450094255770475250d55158149d6484b249455155455aa5124a455185514544410455647a04555411548549148512209447611010431a54505d16d9e8a1d8,0),
  (0x50291444635155506555682500249251611125585451550545058591269148c14417d501115056515215542159544d51d051151d571595b5b5059114a199254468195a450491250ca5d95419541542da0510508a342969f2515a45d6e1354108,0),
  (0x514518dc19111559121510565655519954559a167755556604001a41a46650121da5910654946554604112151557551044295146a5c400a49a151946451459411101512445aa59815c46450441f48024819505a1544c99d156258605d1951455,1),
  (0x2191455505411515250120269e8d159452650561261136304610479d4658251854165842511155651809404516415c6555514a9e669409011515064682584574551165991510246149111754554a69495564952815544094119562521514410,1),
  (0xc254518195856495500559115525015810069586404560142005825158510104544955755859955455551244175115e2504c64a65d06a121645d1645552442d2861949188145415515515504c109a5104e0d016015051540e661954901511084,1),
  (0x955d175191940a45121455515501754b55050510555a3054520066630185546267798641151754551550441244752212d454d5661154500446140ecd850141569510a1441054807058546a944484452612855c1325211515550417061100914,0),
  (0x2f5548d45550125450952505880296445d565145549d74055450450d756505565a5609d5603560955c414505145101c414855296400e1571695d459916410564584011a6a5429451928555a5518811519151561611c041a0b7169590565cc51a,0),
  (0x5145055520554418505466160972111050a044551e14421516a6551559f1c14a500591169c1450a6195570301a4119555941559201414410159661d15446165192515a91040614469125a6621855056a15556106139005405705248c19584544,0),
  (0x164169404516594549536815d58466115055325c540902d63568141565955521d1449564120574459436d94048045450509014551161860545521555245251050104045984d55194504009011401570466239190014051118515b920111c455d,1),
  (0xc9157d54a5101795556580d110254e5a446844404180a915465c555071c2419451541411545451255641a5589466d01828155e262046016555220120150554206aa4a445356050544411606062a545255149196119a482a95c5394a549495055,1),
  (0x214665139095405619905546540875411a411a2415940574a7a7265901186141c44c195954111106151522489a59d0465549005666404755151309942d567855d5559062519216460563567058165451402164465255945516616421b85e6585,1),
  (0x98c413664450c155615a4149401495264195906059654556146106d0524419596701905124aa20291c70954425611445644c1105454d4395504551128d545191144b22694054510555122941155d55044561931914a11556099044205a806685,1),
  (0x65146159401ca1068551224196045191154646041a155851851591989164768651026511a665995120457a9814164242a3455456968c04054595e50061825a93a55d945915555594616459e1545440400156406150565d96225919121b250544,1),
  (0x5545447891c1062895b9915a055a7105a5d1554922554116881d8a500d40184511124a56858019649825194d50275244598551c115a5650167415a0ad445593421751eed15455157142245b515520534164904055250415935075a509c284022,2),
  (0x85001558559018814543315255017144455525064078155840491714426944555594516564459546a754113145016458555515539c11000146d5954444441550956585491514a1255a6ce5159469456585955294511421552400580c0d011141,0),
  (0x4558172264961822d414558141914c18d141c1559111d46451445085115a5586e911d5050555425551450ae229654a55098996855d82101c41f4554111c185115051a0a54514551412567015061a555266a14485448197596552155c1954411,0),
  (0x19095914465024511535665e66544564125205954251451655e649056514665049511411040924641515411d55661515480845555444522555542585445d094516d45e85494014a1e451100485045a5d501dd99d165d5456c546414355848455,0),
  (0x5491181144624945d4566450c84445549241651501605169141445181201555c488c544501554411891d85400841411294559d103850855104214648511d14510045517412462945654446a55e6147110551554545514458160a140954455a40,0),
  (0x855298522a4051616444167541998415c95594098085184155889ba115954905548455d51041859a45491145575559515991501185566595b71a2d95165146455629945185041058447509160d555116d554005411294d1c4502555401254449,0),
  (0x155591521154491a00919514010505012855144653861485925019915415852b52a4940485599445245944419658588104221548956503b74441954530245115114c14458519535d00a4904145b56855166146146855653165454b4950495819,0),
  (0x15a11265141041541055452141414252c4150619545179421c857199891615604170501345720301d105334550010144990212454456d8551965a51054951932614595451a53542547015141015454402501a415150458490106455544558500,1),
  (0x5516564e15115102e15162941224a556946415156451644055119654470901746446194408962524621514a10554205d465035544154551519901259594541554579d35041c41106095612930089604444444559254766504654556a51594245,0),
  (0xd64889441105104075214954455547d810556911550154159409244552c951184155681510f44952d550122871104518249a6541092621d47614814936714496450961650d912480259010444115841018845420445459544584616085032455,1),
  (0x1a185a8944189550421055352910560461c4908514445a5124455554150500101a448955540a1772179535d50524d4d552149399653195591012d005354414140476e94986103044849d9555a4551416054510c151571980a045470122404440,0),
  (0x5a05404546b54055614581165411155415549940043228050905242616845004444214e25540a485995548455116884151511554351905725610168244454d4401186079651549911615720519544759d58564a454294059599517553d5405d0,0),
  (0x580809826055429110189450591102445618540604d46455555a1674194254904d5796191452904512590752547455054611412511191791008110455314811757245a26511524d51560119442181251289c164557104511455e4641891c6855,1),
  (0x595119415048204491119541554146506561355404711234154569505511814a8002a95751164502545250602710068880555160559dc41760273844c445055a749941549545654449214501644465741d75481c59eb55554f46955458500915,1),
  (0x989565609541905516c544285411259121148d0d59452051455555a5476295251aa078651501804556040541541601111491555540a1a4e5585644645551150461250464021072e655540185b491418506a5154450b8915a5644209118102524,1),
  (0x91551155136454551445158546616605616025465124155245a8a04451e494641504615142d104161500005647557088956416050d111161824484d408556715155594415415245155169945109850103d49b590014110c99906058225850154,1),
  (0x5489565a455521075815640124211545924515650115192894594508555da541625304156829911541857154450105055964825e684568819410516755416614024554119d560544558b52401955659415083549451c1136394449958131980,0),
  (0x46951571701510420544651905112d64446654918d59448044491400612421655810251152014040154c614a5207c46a54c50561666171114465005440445153a59555586927d5168143025ad1051055115155658914b414654544414051654e,2),
  (0x7108855784111aa44550051410041550805550851515796844061592145a41419140160d5a9451412454049270c5a84451018510500a5155c01106555516060585064616565900541741945159d954550587815169c125a1047a054644651a45,0),
  (0x90545404a4451455525548558106d4656418445546888625911151240464555455501513ad25225545155144104404555941154918d05c55555045481a405d541559851564457447a505549131000862051a953d5820405562a4505445290a49,0),
  (0x154ac109154592104b821a509976c5974559791a051555a361a9158157195005055d214059145029538568565115507a6552a86261d164a2444654d5404414640485121415059912918810154955854518d51151511545156611505514814562,0),
  (0x19654154550190049754905015201d64574598855c055154715945565495110755140216450a142151555555605560405548049115441c050c104044654595218260445065c61081d155508855605551a5659d545686459905451144515a6711,1),
  (0x18955578671122415155914a14610040115a6091f94408104148a5590457945641516755b65a405515014504494549a18055044199515e40165546466454c99a49642115d0406824557035dd048160a55456505552651218805a6550522e550,0),
  (0x41462195588482555455689456990a45092885240511611943a5637244855614d5d55084911916609894486452069c8a2822a5e40151a61451525544655541855416891985599d96209c584702055665001de084445195511551e19552125514,1),
  (0xa58596656416241975451389a011011145509514414599557454f5644281dd2a28405196168848161146441049145951a5111d0854891190d465855e4554956924145c5684a56895058025254902501544448850890241494894641661525415,3),
  (0x5a60698116041587514156055015524019408715984555a871a5545104960154550d45191440585844800985e5c1190b2f654950911516155445a495599401289a999410590061218015019155440494095255a570561509245801959b005005,0),
  (0x3d064c815145a18111445002519095404448e2502291622541916681519980541951401559948942540a242844104565508580865921919005552542409e1428150961116655904c495588190245080024065301856556151251446924014455,0),
  (0x7311449956616155a5044860b54414d0b430b194654555144951150886046649668082841925191610653550522548245491180255015555546560046568111455664555171811251226519664150661610126014175195cc6a03950455d2953,0),
  (0xf444661455404642418459110b05502c4641406597111162560c4524a684511115415466960021517519a197295251945552519951444c83541945915621651418815560114019178425da65e1124174a4510014456151d4a5d5a44ba5444354,0),
  (0x1650285650450558509754654204141aec17952515550046090452455660149550440151551928a555569255055840448d515e55480106552134964056a4410554451217685154911114094719514430de553110954855160151402372054d01,1),
  (0x11094810c585909515496266b119948115091446445140a518159535144600045559516589a4540e1165557988191c4515855495646a45161a35150086610292956555045440359555949b6c92114551411563849445514559601515966d64ad,0),
  (0xd0501046458054549806568491534554161541945555404519445165464510409219c5855d51118a6a44202d56190572111642015545816956152595511691400011546871850492445a6840259624da25963585645948501e2554b964425666,0),
  (0x855563516514a59501c8871417416514c0c5424a52445a6824105951411a50411055154995534265006581445d516100a91920e59586411015571142546415155c6056540a750452059655568555156544561a54120144558496989515911405,0),
  (0x5745d05509501a17059454540a11211795a4106451845224915055444139465750c511116456a2da50564550d69ac65152441355718150415874441114a50850499841509143410504b59254611255855004150515b255047545d51510555015,0),
  (0x1a41645146110e2594554519085841d20055258641915644056495095501c9155186515a482144455666565541a154249515045d4470a191636585519568a1409114570588104b56455148a5652500a519548547505555054154169c44453969,0),
  (0x551052d4246551114d16755045452024140d4654911447510954659a516600525505485248797c01050975692526505111856251455691c24812215449d14115091881514590470be54d5105a4a85445275644011130925655108920150a5054,0),
  (0x9185511648d00654164e5d5544955451596e55155110401301a519041574965a6a6615945554005f051164464a00650151696569d54d5202966454550a5585558149034659e66445b5164115550500559a97dd62049471514540365a1b524955,0),
  (0x611a564106291925851a495dd5c02645955552a2939501115111554095145220455641454454a585140645d1c44985410c2052816365550958d0a2147161551155511c1c1785a2c4530155c1a5444e50a0582064d69072511256083535650594,1),
  (0xc4150161d954c05414955e5a5625591901621188090b69519545555694454486548540554450451125555562540260515555e54814a265486759486647805601402018511952459194a113540564152004865444144595195621565a45144614,0),
  (0x4b0657575164558470609402a105859540271092054d150555919545924665b11620605958408156c591145100214e992598545515141419406a544410a551318603504554c41155d441111c04650515254145555561450a9041515610940115,0),
  (0x4a445504583050c16194c4129512616a5e45d59e14151585112840ac20554555475cd19599691001105411499d61aa0954218154561661449495255561492540559549a5515542e650154a0154555480530505304021548d147311004874645c,1),
  (0x54d44454210586121540965911555013744ab60181151951649155209549555445827095c904079410182951621a1d0540554190901455855410558204141080a605a41954645404055550165555265471594195519856602512409544154264,1),
  (0x2554e15100529512011e586154551d74452454559404a82c98508505446565041409620159555224915915141552a55827955804463501558554546541404d44452d506151584595751951100551512a3195141141255760121c4840b6445689,0),
  (0x4d091822596605152451845195c6113546245510aa01d27155180549a155252415976186a1721409541451565665405150409451655412514149e6d195548495554401111545c897585c11846645505568256905407029575a4126154416561d,0),
  (0x5120096462108d0154905f594805a94508545555951804a451154514650664554ce11d166d54954c931110014d84c08405445d413455104066106061157601421d45415511258994190a41416630515194211615005915541d10a45c15697142,0),
  (0x100400151512571505556815555441508a0546182536450001400255c00685601057a5146426681142143961555829630840051e45360515555824051112500255560456611b086554098841005646401109518620655871510948556ba4208a,1),
  (0x4014425e4516551554654541100595559921a56046d515e05056109c2465655154515215b0c115947c480645100106456945556341810146447562416502582005012085559445041505504850098614805120921140552041116040017d611d,0),
  (0x88f1424958d41119904555864558569625585c6299a595541061411049941545523545555109444641650214492650b1559a46055408054468554455658845516d90850d705d8251200694525c1996a4356505a5964649928d2d562857527955,1),
  (0x181141d5864a495025015951154114125268104444102156605139448259415448619550044855e0154201c556442251445a552245191614101143468b051981186950544219655504656944595082475514566800506018406048a9645494a4,0),
  (0xd695196061144d1521851491543927a4514156a501a50c2421519498115e4831518c45645155004662550403693519100d546e51764c22562220701e09192a745985442206145a146721a91682454440cd4a17818976e854485564555142a152,0),
  (0x510560211d5455a3661666c5414c404507601e108581158455015501a9854551d5509549a5191441415559a6314199a6144111105751084849595545a41641ae55780e6e5130115167513491d5409a454159411285765aa80d64521114719555,0),
  (0x559940255178512711144544085944550022441349069556914d4651030096444055934641514004914584258452229217545561150461541755184894b11455799921094165a5064190049105665549935551a6250991115195464554444b56,1),
  (0x5115129521455485744405545045d1165641458558106491151151275141114a555ad19045695184013466156340552890594d09124025559079815a645050451602540159665751801550955574145e58019055911851468580465965516510,1),
  (0x5545513c0514146445618150ea554404459404954c4400144d35612a556615e1564414071505446a5025254995550164055b595945489351548f8554086a89647191b4e465542941051559414421559459d48055402151262099110715115a55,0),
  (0x51554611689a4065459455410195d06505b01406141071612555105555491451a741211045a15545aa5924564562141519946d5455d52f44454455405901551445257400649547245de241015256514995551050755214451b96365a4d4018ad,0),
  (0x16b160561d54515900022505b2014015622505804491652555759154499a66005025d05164115548100800614911465414871404599941105e520811d8d10514501971943841d5a549616516605551575185554084400114400d65a0591b214,2),
  (0x504a192115f54895361c780055254421a465415108940529858151564165a91954845404975445564110140590568b191d510040910110a444004746754581c550600a06492684015e1549401746557a565571614309544617c0514504451417,1),
  (0x55149929824959166951c9214a5185495654413155544955511420144125165261596500a1415511655550694500054513514c151557084154556055114441936564542945554080512d1401141651162111445b150156545145285115142451,0),
  (0x6565552711705514d5504244554514158055911155dc8045a5503116251a941445679a4159445044a45545a6c4455c545756a50529d5b34550515545601381a450270e15c9c1561011551d2454491e8855645115695384451681151719755441,0),
  (0x94d691855061167180491117158114643654708a04a56c4a428946691154960540914509015d1546312a75552155890116176011151542464555141105725461a1540585005459455578426454839459554526d1d9428140550544855c85d914,0),
  (0x59104594ac1051494c65151650515585145c41554f81d5147a5154d4868450449599229050456155441799541412250055a594616850164159658458100509155505054128553526052148479906594124299f9155509555541545550a215585,0),
  (0x855055297014050815185a02b119246c32a450455e154185456145115154522c7165c15535544a504414059944650a81aa1013524559f6110200715511169601415465165088a101a1551165154654552511539964a14162565149db528444b6,0),
  (0x7905b29187950355556981515c59511241d549745565dbc914400001455261401166440190219155101105d66446414515114a3410512156405571104a92151100d1d4756a14566101d812884a855941447819555152e64104942461295446d5,0),
  (0x89955212115464706715565541598159505554d055555995985253345024ca442840744516415015041d021594644993595515a546546725445854561a564912096d8585d7101764124512665c4654569919194d991117458052955692055546,0),
  (0x54800126a41c9565440655141121116e7a4545a5815019576d6191968041450185490555111851414d5c7406664455256d104252a155155b5d4986234110101515905446c584d0a144e42657505005511542022259245515575206a804553211,0),
  (0x2022405615584a115d41204460111915440545158a44100819801548454195511a66553591814054132405061428144841a225521123092041555952181505916555634544354d09d115456196b921554a465426941204110242081564489828,0),
  (0x40491550699585911554501b1851d16a02151a154008d419161912448551558542442150a09504717a49469415582592018455899446450b1054555815558c9512552741541a556664555554428614269566554055456558461487b405506554,1),
  (0x401756651544130204314059489506c50080954564040005915550270500855454581566550559566d5524054164685444320481210235548265014465141122459405441158a4dc05516a19506759c835604665c07025545850428068b0f520,0),
  (0x9154490d1215b448054517922816a255650511144014105d54116d16424585154150a14c0109461d4961641494586361c045059e0925211594a12955461515516c8545925d9555454429c85664455900940ac61010516595252611440d254486,1),
  (0x54115983562111408145989a9069108809a59555555145b3155705559560615449519855449854950690f61304051645a45140894585440584417114085652404515535050c551415400581455552441e4d1415a61665584951608425a5155d5,0),
  (0xd152118516a6165575991558814146055994625612507e015441e453015254455115504344119829968156451560595d5105716e460859c51142121999455414915446465929089560641a146e5506061551c4460945975924519c451a595510,0),
  (0x939e544124517459096105846241a80811692114107111541045444552261106945040145415e095c51456545a51451455154a7a1455405a11915565146915045561544701441945111454111a815891555584746485969595156ab541104445,1),
  (0x8095c60255c611900b21595068505855534944805585556345cc495451d519101146057426542515514c5415550461925654501012515021696554b999193112a9d1055985899517a9d541795550901546b51c515105145994054c111255854,0),
  (0x5019594560510d50448f40b0044151250a05151458504c15195545d54515411901549405065e454d52b51581545565449442110346655441a5559d24156e194507c4515402648645525955551449544588412185952865454044456046596525,0),
  (0x2d55a544447447644590541080193060154c11502152931954655b25705c45859c09485011ad564651144646644119408844054405584484d502581011860651816581d148556595369555952aa551114566120d145545205589445a926045a4,0),
  (0x57055085b544562454c050d8570625094547512155850551851055481420a49650508462510b61510041639a04220619056102545654495614529808d558535110a1884d511d8aa05115497417644c4695081671445595591686555064159420,0),
  (0x50242158d054c48107555511574518681905c05545524c54110425229465255450895254c1195554514648987901419142552944358652152550a5a95cca441520101a615941da6484021415956d4556576c71210159154265650042001205d1,0),
  (0x54595545118059551505450552245466145815164514111944801450559e569555c91797068555420d1a4569555a10905245506261a6558054949c591b6955006405599e274515dd55540241954454615050565104551d64006576501c544111,0),
  (0x99451191959545a65120145250e545048a59444468885555016956584d105621440411941956448501525558e01085824960588556594600404154350510581b15501119014d1065a1459904550502011164905155056601502548242093d081,2),
  (0x1501655455c51554805485489584045a15800501299954605555c51116555251101685092545524014851515541180495855a58115971024c184062844c4560589814159910135e4015551005921550886455d91075402181906658251096458,0),
  (0x565004019240159510155309156561151566c154510160155545101c515115094659594175511795282018156540155d4d9444845858956251914465d5406155d5241916441501104500c40648d29416e442850111b16111760499655045a545,0),
  (0x595a05519055f04a02085f5a545169555074059564881214149150084560a855456550159151504285d15884715b10500960586214a6515d644517159455666294551d9515559515a11241d6148940c1850421521593f1044114655595101345,1),
  (0x115411045b4865538154862125004c5014919055855a191518505554580450b595b5480554808560a9515451614164a5971544e55106d4941918541003051052961160506300595641a52847041564691151552972555445588515491055d08e,0),
  (0xa456d711110945685461e54441c25551cc50144c8d179c51659105094541494c08515c5452085265885c10651545c54215050051951010204188516554158d51655565144855554b8014c7159c7001065445304857b049520861455555162108,2),
  (0x4700059445589a5252114014184145052514659d60195545494045045a4ac181511451572645416634561194154451541154a124051555d54a54900956915545595461410751424110b80074699655d046c15666944181059a58549758159794,2),
  (0x952d6109559511148155004195454a5450448418144513116455098d025545521612a7544015472c9443154bd550c55541400550121955041e254946611005859427855554856495655914865d2d56129548459155565751954055308510429,1),
  (0x5e01961c62c50540124544116f1444c1505751141b441445545557e545014414415505982084459a6415199154514884055846129541a80054044541389d855148354150658d8546925441145166ea4952545010456913068484155601654669,0),
  (0x39a415495215514059c1d1454591559c11155055544451509551293585994015508565507680165125441571511b16056455a3a955c6524105d06918454546543112145d46d55b095a5460652155265555299595461900596146055121381165,0),
  (0x65a415529445519901495155655191569640a0157503ab6562513063554004454059111554be14525a485252454851055584a5115915804802595491545552814045955151529552556389905620806042261645525954562a41595566866159,0),
  (0x4d5666d2461475455854d5695952264621155908459606104594641a5440505144611c2055a056105156985516115017044651002840464256e990159141d5955a7954cc7540c5c890540465556196554518544831d6465065810154d15e3061,0),
  (0x5477851c190456551154b8715280955d15251656961a5655854844544558511819051454496164474564815a1c1556585095911d4565599510459571916e9955d5445585a80446573478546b6080115555501514414554141095546695155455,1),
  (0x8a05a654d56902109665516051849624045410410d44556444155a5543420655479106450562941a84a551249404915055418561425144491d4051555196c1907d9175195196184411501441143149465a4554210545524215856458d5d5556b,0),
  (0x50455104535861b914465441dc515554196269104d895d55026414011551051409549818a1454585184554511649155c55b06d4415690924507407885545558a64545944510556518645581205585084329112251455161141c369451445504a,1),
  (0x519442055a59a1554985091696204946d4655911d05456542894465516956098d9444555484055525446498b5955805710259208d091000446525650a49506465ab855516106580545a0956118862061dd619555110d58585941054454545955,0),
  (0x468118505595001668d45151a7141c3356d85451255a85529d1459151d859940568408255151555501154a4565568116498581982615851911490e8640488644914d75481554525a41454544010559455518551104527820152199642405d056,0),
  (0x816905095d727544015411441514154561d22050a951044a958c5024150265d029445091512da505074177544545108458d54405794665154550040160a661158171ac49035015515157180c0586454ac96d6814621455144564554c07b04515,0),
  (0x301100481950b456858124a94c94d94555140005248254551405014146a580b1e45c1149651411185445a50525244504462041c00505850505915a46c6485855461565ca415504055804558171551c62dc1454364a5051115664419554135255,1),
  (0x86d16625810191414c11519562d50444404109116552445426145495547b1525659556d32004506550a14811915548a591885418549a155831628766544625c60145989055114518565680d54568014446812465a46418614514512060165611,0),
  (0x15c19505465555191551510218281439019855546515164c5549448555c694604c1564061655516001a551491d4052018651481484651841855484802415a55124141755112d1148016551895556198942415890494541559509145995830114,0),
  (0xa6585554550554060406019c08448451095511654441455931016400141190556655655085c054474461151554358815911955d40548015157010517d515571414565451914481551605505452596555405112061585045580148498185a9156,1),
  (0x1090110495045e02935567491549401a255749516501225589022554916e150541155d419855057549544558482495115694404454159a5689450d421854881175955e54596221458611c04415216515d555412556595511025c585395454521,1),
  (0x515145a45011018190166045690046a11155150181145505565d7644ad379515144177457611182551592116554444852105414185a802102594060265555d565707514d2164a4505d5950d11415019425042505149325040516281541101195,0),
  (0x1955450556951526409120455849552a855895885915505425460955d4210414540445009278511456649050451495098556445261a544c174a21f4558441455752610420f153149d421395948594571051555154950156144952550444b9525,1),
  (0x56100118582511c51756069905918001d514157851659811056455549819550405b796721d501158844619064459401812544011042552561086e9c46052940455558250d30551451424514cd11154000510244a6110861004a5a01555151542,0),
  (0x104094655120171151542140191724425255206001560116091441821005427e1234412248948c5d4094ce90506060010514a0555b45455515915910452591e96555548d041a496130443859941511751a952252d1419a11ba14d5e501054440,1),
  (0x5058009451517b108645052514447414500854406415960640a3859024148156555091808113545c89250a5c58e4425765d9455968545547a50154864529122834252515b414f5552541481251451143550148855143690d4546a181546109,0),
  (0x56155875341912561845464691115429691b2405510912491655925505a51245254101544155588155d15178105816485155a559d545542422555c1254400b0004210d1d25c55580554155450695441519d69c55154654052041555555155299,0),
  (0x41456d4509c81846200455242994585251558595c575541560015479645964144d150150892d4161341835115a10746651151917556418154446dd1e82119261045d4d7225744d084955a157453144540405008554511a254092184551115614,0),
  (0x44c6995455495519102a09158144054215497153495191018576188641056454879510554641565494895745c285940b644915510755825491454054855075519495051965611a094543455704541804456511462960d50561950c59c046451,0),
  (0x54455104100d8550494559b4041a4055965411501a581506a514587515655991445411154c1558a1511845894595768515475045414518c0d094cc454415841d05942514a1529d510050141134915265745126605151007845956981151425,0),
  (0x551494954591444447408146840029719549182164ca457050555546395d262065768118245541596c96545601781804c6a5144016155449145055181651126591904112051419414161a1954a096550111204459402250414312450565555b5,0),
  (0x562769471446160298086400c4305755700484566957405958065514f9544980654510609659111006001555410d164199441459484a441511a11550410954058505545d4746560550c6515c42155125a51415065697849165704019d1850195,0),
  (0x5355a05219460916014150046625664915468591845585c6511b802910517951015758157595557564550e41625448659901c0504124619481066615515992d5141299d05149185a12545118015aa5958d255d6455450015911514855114664d,2),
  (0x94d0416659114558505580a558d9465594655540408310c10140910322501825252904555564196595562511741644445154605190899116985141d04e4514224965a782255115705141690912561051054a0c0a92455558a011404a10158281,0),
  (0x46d5a160d8525696a3946944764a92c544975550056c145005455c4a92101515c4685551490515114211685814104d515108dd8516b1295645cc1607940555565e5929157450512780591541840d555553c105dc4d444445402549564614d65,0),
  (0x15a454225535354195518958551c5a11482d01184614641415a1150c64295c06255a51528a10650565445510554440012b54504515a115558d44142510280055485545556612985a99123450556702058005850515956111146613411a51d587,1),
  (0xb115001650186a845a561425515259469553054816192951a1561b461554545790415389599454428414515514195854155558ac565569552256a91651419515944a504a26a4151555511a14151941081450361485105559955286516a565002,0),
  (0x144660a4b555201410789092048515a519146455566154651100184951114954a405a6d82395168252200892201112160555255695514e15595d1159a55d9851744524045060659858000247543421855806641c54049950154261145464f1d5,1),
  (0x61145894425415514a5681115457641256949152246495819e5059144580129564164002194515014c495455391695d511980d545972894145568164406a0c6524465511051008a066851a414945455242516494815970655445151605514800,1),
  (0x94190d5651445145c5699904546c4917018a555162c8559550544e01945414c624a2001d25541112600148cb4f012755255610955491514566a455649150c1795108581a11569d960655168366e6040495645564294915124d96654154161254,2),
  (0x4441a46552d1d255865018545502551d5a905a24074094551951451254d4449d461015d618515a05615195555640555951606d5555544155660211151551055a556a5555251511659225458d451644510041166905525a06659058c155c458a4,0),
  (0x50001414675545451d644a6a1168046640855584b6917c451a955678664511915155189151159554651071045102025d9954581202154426a615640559459a5164005517052412148898452154556556161144651955441521050555144650a0,0),
  (0x144985162156444f411de416420504521115598400116069559455c541001085c1c850d029110551451659904059055555a2158e145124560514955418655586855505466405496499855952169549512dd358518541658754415561a5901165,0),
  (0x8755613688521166518a619666551506d01611450624159045456955013600ad151556851c5628250840190491556585054785553080794445c194185a15563141520d456551942a554640a6541511294a55419410041e5554556d595019410,0),
  (0x456542515440555c98c954c05645c8551555459444044649b55409615151a5720451596d4d805964260166148546566a41515414545509518124515a44a4b015955269244651414b8d6525459d1705455801849506085638559568a411564549,0),
  (0x625625150543196918800511d64299344488d0541415e55745461665551655951449560e7411b6564208849828c5610751755556d9d9115685021815401455a05045519a2154686491a0111646565451551504d46072810471785045605486a8,0),
  (0x53cb5241914401c6d4600146719514141519d955414014084451098654405c10d49395566581190467704164e55a0071998162041191d551410294745f5953d85065a05108111941403d504101a621485029544645507d209925954695841132,0),
  (0x9454d3544804525514c416868210a54a01541115159904945c6688d1540540990065c54654480558441571439d5675014274296096555e441155587614442694068965004153c05465041440214155354092595495445944056508155556a265,0),
  (0x56561545121105590015017d9b442583617d515495514450554529551a101ce225a255294544440161654341c0e17570502110a94145255653827811545e1555a9914562110499599e160610010141c05d550450850455444955424405549141,0),
  (0x545460982105a154445984890d1785941629a145948544121104a55994415935414a445141152c412459480821546431045491449142328555418d14558143248981454140114515255819e45c166855c6505255461448d538010a484866b558,0),
  (0x64105900701055156154605206541414195d1045941414151c145925241d94525565639a51618a54914901780505215592081152689a21568514b615558216552465952d1b4411ae785685478694215455404155506141516100115491945662,1),
  (0x98454565598655114804414556134001d55084259444146669194651c05491049980d46501419015655590225500258142251e5005984112555402066c020451140d14515214964531404106d751552550c19418de4195501760c991451115d,1),
  (0xb6299151ba609482554500424b4590386556850491522450a74b95639454691551157014a906692914400656014d11304116950701d441b85952945404185161154586415665956e6458212442164a7550865145282665659090a561d8901000,2),
  (0x694510626154854664456525a599020494606e585514a444485550695c8465d00994215645155d60205555515a54a4459246a85461845525651494119405617154959a443b4421a5565046565a4851003945114d92969148411a976246740609,1),
  (0x19974a121516d18165816840944441500455655514655918043894545615544455514066685014494515050595184505564544011221548149549096d550966592451b05658475ab199444164154055911941555552595081511622411056414,1),
  (0x41559511454549100655945915445631515059151594506116655452640466166455365551584474804a154945a455665954d2f400589619614551d66d4750131155681836877545555785f40180489216459939150941205504563809422551,0),
  (0x527464d8491499164146144212515510514414504205199155c904001124614150114549454440458455257156995581856195509750531915c5490416520056115864126240454041859561065ae11a1551169505925a510a94248049450420,2),
  (0x1945504485549b451455085e56416955d4555d055314595428044a4509100615865512554978d115406414452914955100705de618e4115419451421401a5545951205567469065515512005a05550655471071921196451b52571550b561014,0),
  (0x9659b540766555641261604685940495024905414554ad114106505462565526544474815159005559d565551998549416703d525258954870a2d895c15029105511525205257d085946999155aac5110541441a1465a0551504551566569151,2),
  (0x146105445455a0652023504411625c5145c25414110c51110625605745915152444e965215549d88141284455654104d99641a50d114409656550119544155558108025cc11d70019580406455290e644555945444a44094510455354554b251,2),
  (0x45042454864071944141116501145255258071640015410154519555667965546516d5765405561451105565365154116d51446f555310411101750494554175056a86242250525c615e575210208464927450505051569a54d408545505a181,2),
  (0x1911951151c4544da6551586040514583951481559805a1175565505a8241501501d51e525656165708496015800801951151a5565150a1156d04560161205484146456a511005695459126182a1182a58451505ca715095075412651149a651,1),
  (0x56c205510055150a452156401454440554424514120612055354594600165455456784d64050955b41ce6413514d9165515540c458459265525444d2e144591550164149015129814715139551510e64554624595c7452050a05141907750856,2),
  (0x1545524506445565550a5994055d5515404004465151491851059950516111165559154845155485724968601828749a1405454122147d7910554005855095d299159661815951142055151404801194515c110192405545559c010d46429656,0),
  (0x5099068d67654210799529844581415546523611599a5500116062515096044e1140699091111540215056d554404755015950507655450664154551701156495045515d861500587624951405d7506516814848897340494d610a5581565655,0),
  (0x11ad11940d2601455055105165b611715511516055959916440544059015102015544174450da52a1911401a571955119590705494534255454515404495b210945459544102d05585446549d455501812451512192654541405124461908761,1),
  (0x50045148541595550455c9080106054351117459088651541036454a15515d6705a1656549454123251a0d5154005996454544781194410151826146a48595655142061410540251c81c5480082955198134185111110128459400e61b154180,0),
  (0x960555042567554141905652511558105506485159545151755201461164051c2148550b26059625555554e54581800435e169610905527659115b90d1515419751459b0152065671b9644001403015d415194546598405810911454510654a4,1),
  (0x1556945a548250961054418d119f0531904d245c2552010115154b1d014485844c4941415411551149a956095444518645604460415c604450551d0254604459518584516094065519465546d1411461429b00085b5060555b1511563145595e,2),
  (0x152646804244585152196957950155090535511624050142164714965555d38569555b54095c1110059596695a21989584104b55ca0012154125414a19a25264199545575c895d85045554196848439555195559455d85050d65510295155153,0),
  (0x101144151411a16015a5555555095a0615699156054a9159d511511941155119940a110444511401444539115964809561155041001414aa15480944054951454824255419555940544025245535d56a5984112994852d054a62179691a44021,1),
  (0x119df95e4845155586559100421055524458d200282655d51b185975a7a42575150481441434640c94440901e05550145584585254101849181e5112e50555084e65554144952a1891d999459951944715485cd99445515515409560b4095598,1),
  (0x424c246288118594506154a918d511519260465182813c6b25414159850291541916119b44544951841540754180a510125504955110b70945554000420655546561749561944121495d5505186575944495345410d1509105515975b4116592,0),
  (0x46045457805945c6545ac5e5111c8054500dd912152a54019d72585812124a16d41e714065091b4d305115549d561046cd4448156550905190167596e5111a7855a5e881551401055929455060451675010145114020685949dd959450595544,0),
  (0x621020180a46469100156515980155204b141150515495478542544155247594950145215544457491591541950089965510c5511c0589500418215214e55541595625a5950043504181247454560009988613984545994517190046855245ca,2),
  (0x4549556004245819016d98459525411145421d145746a160a081541687402546955435650522415bf15d515564d02594454660c51d855556801c125560559851c4a56204914365045d554155805950856559166514519104648704d540111658,0),
  (0x4436156745c955904170155d9006508541605545755451b177405716411c2569409200598593445194545225964a44508050061800854048d5401515089454507606566015450841465d556615058955056a54418595524545524b5964015190,0),
  (0x451a15492414451542549425d6555144ad544e67011605b411b8695516556455198981464855146a35745606565141a599d656581151a895440d282158616450a15c45255414505541515481451501404a411142715114755558054805b00595,2),
  (0x44d951946115a0101d10b17085161265006554444530464005455050a44155596a828d6565f5560471440504161046555555502445544552999025558755412055546445946596415144685b6555c05d5155555615045d5d5049121054511221,0),
  (0xd95615d528a1098158791845a650501659111848011555405456d1261044606845442696905551119121501957a129800605d15550414840d4617414254c144d58898164244860492515d5542504202025d49906104a40941581468284571015,0),
  (0x7151519150650455860514155a56c2011405558850455587215555442558551058256995155490053005a481820659054b085e564164d0567501485641051f55550556a124dd85452545519510554941154050405494a1107091692152549095,1),
  (0x5645128554d391556b1650010450659c01055166506542154864578b5151829115e121a11510880005555840d96594a660564a01d0510845912545451004675459514c84705414d5116211544051840869509496a55065055558611651115443,1),
  (0x55e55c2111568576650144501865291419455159516a047c49a9494614d5151d415956d6504515656555613a556442650551654d1a5495426614958219454a17a5a94012546331d74dd00540453609155102425525067a5444c5490126d6100,0),
  (0x1356440124c551160264d8d70562512256855069062536194e45555646889112701585654604014245d486051555901959611150400512555188652455175545455055156551455815555981556041510840141545441408536d13551252969,1),
  (0x8421395629949512951515910566401005855199000155d1d390659555014a1695475150560551590a95556959215d5260151495655095190e459543445956961542414596296502cb062219859191112551542369e55425009525021d515504,2),
  (0x66904160c9510580045557841454051501451111a15515505654995601615e5241562945d521b54a44497e244102190d4416695165044158558284651295591944801d18545015410c0883c42145058141351165102592916414101555019544,1),
  (0x198103a5a106852b55951390005645541045055c2654016555515159455550051050809c104ac545466c2590546610462d52219d6d5626516155a4d5491a1970188b05150404965481a9565521401355545005444055150446055e4149995645,0),
  (0x65504011e49294194586bc114055415600468095a55c4464964d15510611442515404d169a1711841214426554656451dc1a5520a20646942065421531551915845558955007052591951525015524109956458e629515662556d067f020022,1),
  (0xa5015156505545a4929739151811526981515412246194891490154549562a92605094650d097511171c12a106541655144052108855410615566640475605b5d5666215344128605811450811d4519954545a55510515061509415544f94414,0),
  (0xd6954954245911141109514a14146475745489518356a669010104574950071554159548695695953b10559595415694124805875a464d8010d645514055915464616498555224555854a4547611901015414599451068495911055e59514151,1),
  (0x55955a44818146745592b16759111a54609040916624ca01561145b5548146190865095a90a59155658f551b547541d249412455154c960515155c45114565851641245151569568167441194d145555d21145551555545545120951e1168140,0),
  (0x114912305d0574994946606818854544081588511c2095b16515515205552110545c4599401b8161464c550541161018609028115464199c50a461581556651971612500292455142940c005404956601170456456565a515941112949454981,0),
  (0x9d3445505b0461485053453911a0e405245511561511953410465c46515006540511554014615449590445625155055d9410564a914495451164551910501551016155512150350515ad1e91504d725e80589d54901b5091462a42504864c991,0),
  (0xd45040981650d5960651154152519780a25a521b5411555a114694149251465844a50d51140e4b442009415515a1196265596009258528645944115171124560527c547154d14a10585645144259d0c654459471084d14552371041766551c55,2),
  (0x565922145152462e942194514950546a461805596111098410549852945e0890919055d8585a04100b48549057344611109556571952d1254a9055499645550609544214556519911489144054a14685256515d4b26118280de1891451110519,0),
  (0x6452905557d48554019c464496056634d494115455151a5165650081316098140055531435a91017470655085545d5550155a64115528454055564255424964924412191d4056065504446458052a24659080244569434605558485146542e25,0),
  (0x45769085149b545558551955845440595079e491615664591445400195d84551a54545f482651151864a6929160514c9a164561211155585554611009aa90412089628911d6495165165465555816585699155a514952471718455463a501504,1),
  (0x18571c5d406594a405a4046401509016404110185506165e4401560415a508400499208559aa1545030561c1180119097154460a14118a0055100408505784209885d10791241554921552958554400056164111f89654512505446666184615,1),
  (0x896155481595441291152551255060658445056690716750f5e1195174604e5414a659116654587145328527c0155515004994305350596514480485ad556415551595511451d11444a2561753609155962465a084c4501a81764a701154e51,0),
  (0xd415441355101219024155448194814110451195504018444a580441500cad551a451da444645595555894045540054455568553568565a544a7050488ad5456454058905045090505095526198559463107795a5b144556546a47649195d588,1),
  (0x2200411592640606444851104d59116a55564897050151545504559442871459445c5a239a40917a544d510215559f64511a1015121a55910809601161150f082c205b9544a64059216435485555e425c562156582015e30695156e95455a635,0),
  (0x99699965251247522095416519521fd8581115554501458555a5b2554598056598d59105955c2044511245001565d40119617165054650901681e8416074515950408958ea958525434545902004505444045156560655864145801541951461,0),
  (0x49a8424156525413941518c5446215a58055640441446504555411a3514556984469654056405604655580c15122195072240491986114655108504d1151481145680561043446551525a1114458154a50802561284065548a161da951255545,0),
  (0x6164941101743f854055946480151754a40518541414a6914541008756542251292994594445110544364a011f20545567106a851474665410205d108a12545c0e981811654544455011a405500644d150485955729a42025a59559165012510,1),
  (0x658d1454824a115416d65949d01551582508865855114a5a59145565815002914455509624c525005415115567911a6085a049058151a81594115484559551585501516054e255a849a59151a414a442529c16110044452c1544506511561744,1),
  (0x34dab5915494195441854b1a595d61666450185445144454215555450014665050455a5565a4455060d994659105810541115595509465155546545195c505565105451018c5910c21544048565911915ca19404d072560c5991055546515430,1),
  (0x4415155484560914551410115745d55081261159b42051055514955646711051016b510116a592615cbd1d185452595056152515124454026aa2456952a45454895843185181580459255c241501454420189681201115115d01d25485464834,1),
  (0x254115006e95a6445a5969d14183510585595975908961156411a0355d10509141c45545001509214a51511124208055d9121577625014496486145652155555561152115545f052b956115506a67105414451945551b548520511555d225510,2),
  (0x24601705751040e854595805101f54294ad44a6494864901995505140468545000541551251561445475ac296265449590146514b82d1816055b16915056165d04505141914150455059089144a6094a406274598554558c5e65644555245c01,0),
  (0x56e6585052054508540015585950446915545965142951455125545052463713144c1454808541050940d104d00610052551405864151146095a55161025d2ba955649114015100544100630550445510914569400427d14554964168450961d,1),
  (0x154415241154765585844584454518950341c85154464c530559054674458554b6112295d58926590581914915556710a519055a9a4455504215159529619011a4654045914152b5714978594251155502e51415156561450454154980416464,0),
  (0x6155711861229a84509590547765a2565185a045052046ba51d918680d5455885118501a102e15599550070155461010437465116699145089555450915464811144d556529451014451414259592819144d5891155d561598502a14ba585106,2),
  (0x1461915115251044400107685651411569a45126024041942540551154567451059e169551546569445465400d10515859445142058464115258415d4195a248098511566159c656167456509185161001498e40b64914594296511064110105,0),
  (0x66591d238641e515660064255156235950077558004502250911d6159a0664954545c915a54666468d50094d642852a5146085404179859459705398141552d620115554d239456108511450896f5111115116815687074c11569141148824d5,1),
  (0x2145615d6456055a151494c441411513819152554955451456644446c5a116809dd1140bd9a5515d09585509441921a441d22035ad356055516954174411188405641e42050180444001488450654160141441695688564415b4805174945564,0),
  (0x1d45d1442954091544d145d8594c1540147f6135448460528474114455a055515705d1654155568114541c005055015d526745b915146c4451145065995455464404ca55124245912469110254068155048950167919558d169d10a4544445d4,1),
  (0x8018550462405945b9562449c540c2249146a3d56507d69401555148654069409792594454415559521672954a9619504e18e0911d8c75a2119615944455775415a54211161b011411516401114f5296991569054515d51514d626d850495744,1),
  (0x24569465856546890402114994405555196b152983205545d64887956d6159054511415f05e0115449156055417454444084444585519145865795081166814515906045c085085261c45a2740456315505519401911924196605d265600285a,0),
  (0x6004145144151246554d8284454514275766455874155615124494485814a625594d1881580955540d4944da551125165a652005942427445a22455511a56cb80945a425919551541004471147171a42a5144595459050259419551141554d95,0),
  (0x66645899958d16105a4550408604518596590064250514004050a600094559a40065059548651c51590916560091504511111141544402056445915429956125405145c014604560461469646195561091145254675104055565a0340925457,1),
  (0x105985051ca174854a05441860450655111195415462705500649455801451e259a245405869d5255155d250521951115502a6a55890c54195c9500055711625055115a464516465554455546988529058556617d5510a14745222615656394a,0),
  (0x1456516115c5ccd500a215144010d4654a0965515444551551506100027b00918551099025984dbd145504a486535640920a514d5949555555569449649096a814850d920d486598445545440150954a11e45496004544852915946656550a55,2),
  (0x1855a555166250141595a56511144420dd4414655844414554754090501555151548574872551011191448000015598815284551d52452494157e49124505585244910555a6251950655518154421501d5465799155661865a1a10555941895c,0),
  (0x64104505206745456459689456555445100401199602584524a59505945884555559165796514253541a210555421580254008291810550401500104940524285125694540026848d80445640052a182487061149810552546a9551c11505840,0),
  (0xd554d4731b417575a0d2104105a4610d926c511551c291546654554061610671149525181810452400096115045158d010554824546588474247a10684957855500101115c2b1c491115485946514251426556d1121552650b6956c601d09045,1),
  (0x69850268153d54652402d25d410554606085655650a109448602415814251a255864664519405154835150160251c7558964087589899625a5d0c455809554194117166915153550905840114511501611a345dd491564503596022545444404,0),
  (0x955841055450950182060545552e1514c92155560cc41594c195805505c115117454041a0815525216590101091659545545044c011553655a2054261065045510551b11504545105559a206255090545550128688555110c405a652c9761146,1),
  (0x8450401642054557d594664018551da0915441a922498510955415453294414944a5035ad51454d88a464215401445489862553841281621a41248544601845a29d114950625225555009855c999946442504e4525174554718150010734e414,0),
  (0x214545515954500106a5a4d915644904145055500d45734716d60455100556659595408511145846211695175554552041645504505019251096c16962425902109575065891589051e62668500506819291423065589451555252850590dd6,0),
  (0x2595c5761650e641444621690c5144555f10560a25400141125560180915ad5ba691585181690556545465545145546556954043545585255164160215245c2544413110511851014166146219501628855504201170455d2925555010166651,0),
  (0x41625510255a408a048462958b9111054c15f15c5151002d244a5e5154a40558a60459550045a595119110599143544511484086009195301210c6d254811511868645844943415540465155719551455406c6455d5c9a54015984464505b1a6,0),
  (0x1450455d0450545042988245c9240545a44557656125245595547502541d1502412550551524457525e4748505595564558664165460a6954d115416691116d5561454555147185597510192559160129106d41645651169050a550254a56129,2),
  (0xc155858421151419d94169055905e454652880427095974800651455545650625854d558195a4145e594d08454944640415569d500651050155114a450d41a45440411191419055954c6905555254561050511a54b01011a4551599144505605,0),
  (0x504904410529ac11542176445c5934552482554225505451675595553014550951154446a448155550555640940158418540d519545529a995d01214698451a414515b9042801345204115884526525511504119d1160d18e004610042071809,0),
  (0x4894085a5454103410a6a17404154951055451014146440911555044685506455105856845996645544241586559a0558499425586956410060105a49595b9a1910508158881511d505ac101999d1e59531486654451919590451d8554445115,0),
  (0x214940580085521540413460505c84c1951177121461535151541060566504506dc5669a159656354144a0948461105655014580442559811121426946c100494f556049110166500440505559202616bd946454410682605455512151591440,0),
  (0x96195a1491564995621044635516365545917141904698558051255565796159500504156404597552495504d51580564a90955a99096881460545490c110518411455586252945356165592041c594255890120106117769448855180d0928,1),
  (0x49c700080050211855095579881529446145c9416574c942124202055549650b516750143044110292195545041255075054542092005125d5d0611174558f955145464640544884245d55419460046055643600506c91458941764925496514,1),
  (0x4422411e188416a56949d582b6944062110058900618459562065160955151658443188550541f98550a65305045114451459595954a19049741251551148b4d5914540096675885652e616011606d1110d5b365540500114555945051598152,1),
  (0x940998a440008412615905511261154b4551990811505404d595556011a1015156147855d554545441518450148575d5920650046561d521540148555451c62115041c459054016046a0550d94444141151581525158154581653854586615a0,0),
  (0x44125551515408259456415707642241535551515415494685197605248355822d154a7112125565114449451024551515950448555845555111555950404846445550655586195001475194290544909151d41115415a39105554480a245b91,0),
  (0x60b055801454c5001600155549055914516185441554844191251299191550914d811056569555419546545645829594a0247550465a1d4444551444064905106184515f8559514c96045947a811915641185185595464711e46850101524615,0),
  (0x195069865451d544625154265595974cd001611848c96b159901249a2120099480574916815554504044500b511182156256c9155004196184659055915618202594bc40205640858029859584264954045554a6194046940018588010161120,0),
  (0x2596454645441a1414954f041bb2498951c11501595a848524146210544555545450450210555455570905185520550154560509c5454446442436454a5868a4185058141100a4a145d4815452e6596515464575064551405552909655184409,1),
  (0xc5ca5554aa5504245847417817d502025714218711441506479600515acc01485075055563594545d41d64c475816448584165751135562501555185556441501563684106485407a45668cd542516549515c9515545a3025500125864405510,1),
  (0x8d654a175001d01a55514445595584595252159515786b465151463254670e046155506968a4564259c00555045d8d865d05550585551500946155405140581046a10411459954974114a69055564540685500551d46554da480950465484226,0),
  (0x8869085644124111e459815ba54414154644441446855615950659858169165081500543551565915755915646004153004592115580015552356559919016164858464651254707868a564521a6655334512845199151481411910055550655,0),
  (0x1c85994345542454625671452105454461946401c2970112515519543c550263d09e585811054194165495545636415071d75995550524604159c922a61614c260455500a195544422455901135899445c054555055545256444619500884103,0),
  (0x455841559581119b552b4a65741860641149a56561415254911515595d24550460ab2d6a5048648419164565da51674704044518010550105819c584411004794325405102440104254222d99b14605454d49a46c28611504491413144890569,1),
  (0x4424201798f694156591259924545146a6441486562654e56c12550164754649d985005110699d205901801252515164d4194555200614a01941515155259254535755040955600499445005253559456a5209220960445e655841151a1cf641,1),
  (0x15e415a541124975c959589ac115805455561405414555258af92511868557550901455809641512a64a198d8428f925819459610a524465ad6246404111a5512555530049248459a1959a349110170540595354159681512a50921845014155,2),
  (0x155291465519442900124858615491112551585e80a9014d140248401298512102555811649d4544469694551510d41160460025d4515101954111a6066558550500681550441908174840419d549058166a23c4214462141480181655805114,0),
  (0x9010509d86c5125198294956554865505922404504651584150485501952825485414e996411a96555155811424195088414415515155664555966866e6161514415015d102575a005da04125949455175455a814501541f1444596ac5910581,0),
  (0x85155945510442495595753944442a14144c1605d50096512015690548811102891d4416101800a454945465965856a95219129948612150051194055814112014692be9045015204a0543c06706595558651965a3055532e585514918531451,0),
  (0x4419514264149b5130644524410a494546592915405a000944515910546559546445506a605504144599455802185046545616152101814155d54069509d65463805a78424511465104912c449a4096c5d786d5513451665548059659540351a,0),
  (0x1551215518104551663e40654ae551505849445d0a704951959db4552665455456448a155a4165b4a4154144150624206852263555565084505568ac1c421d85618458d1519059d526115c2da150616656145056112441295166424566711424,1),
  (0x55085485511552695194110084488462450505554d5447931194244910564a5909345405101508756a215894c455805755510100660159197245a555915560918412555540445496212520855c4574255655120608094427815064595e5611b5,1),
  (0x905054150d9049220454546455546154a69078092463661845814a6a250c699151400486051585151528450064846065594a011191c844ed72c6586659411006d92984144145901225068459164295d51044d695425552510501517a55851658,0),
  (0x6e2665511040590451944b5419c540435502241659b0435114726950469ec0601550041088406584f528644050545105945158590522548b612451c551156926954197505a427a454108900547965555155555135c41595445915154c4454165,2),
  (0x1721045546cd404615507511555256554196471955419ca08e610e190259555458710551151da55506445961151150654a205465415985308151552117c11840568510116580180274246a29555d52186555519569415741615a81c5a9540641,1),
  (0x818145160945540055552155517521451656441465558561454019455556845151d4145e5404011844aa1414e6005181055481874159552910811556519541485065510559158559457891542418851105d1605554515e55a4591550d151114d,2),
  (0x6534454a5601504d81596551350518560151014055956848d510305604a971641467552555447086450011a532e5100457a640e920ab1994852661055050009201c52b7655851987595104005594a859066541665440fb56515255d510505907,0),
  (0x58945544154626416259954595501966261a9001655841456055916294a6455205d56051071054078a09101109795592406591881614a1645105454204510695404d5001b442316855501471484962695641919150904164d55851885084014,1),
  (0x19464240558518682461c549549594495f4114124145116560072565199155911458115565c914571558149a454155549555712575987562478555d41161212176451754458814468551525a1568453544156154851150429590417515454485,0),
  (0x1156065512a4a986c601551951c841455c944446e54641192565465355495455a5401175495415560914151ab1515da646549079941211a6344455551c2159a0541146d5155815c582e21018556150755757149017b152517540105605576444,0),
  (0x50752856116155045421c95952d615416510a16b560ed49949914211154514220b1458547507189964c07a41157425c055534114995910635641563112125d10554512406d5551640240445595a6e23254444550591451685d48445155697501,0),
  (0x583506541559424146855115655528511190506002344315446404155016015576d40595685594194d54067140199401581158645451300561150111511d615505555480542458114c41c24042d115994211508c441894152280201505048014,0),
  (0x1440565945116055a89986511581401a02498215061514412095111944700024656465557500a6001405385056358561e54689d5518cd5650655581169425168544c958d51407110661741051445b7475406525606518455005c798694d9a625,0),
  (0x170d01140a1a459546186d958115a4a952024294655991015640245504665005575431185104115110154ac59a496e26010442654455640405095600856d4511545e185009555154155564892554d2902501a5544504519e558009841141557,2),
  (0x6544545514450945590a419665446a450e98756171a2141a494e510b4b4114646865595551a65511645a5c006954894055554351c3551c20555861155005515859119445548a251188401585e45914021154597114c11564201161841d415064,0),
  (0x51265566512a46641491d951748024444611549550c814114c65045510401c86075850062592410200611549541568a591e55011214559250911151511595195d55592a54155462505a155915052846557514198395121550150411944543555,1),
  (0x5a5258451565105400618d65052a651100940455455515552c552015159950211515972551451aac5d921244b5511315118b84d40699c5841621d26d901558654415a521926894430458022045d9018550519524980813e42215250061418051,0),
  (0x444550519118114e986555555554214156909509511268256141495d08d455104581160644605b44104755598d5442d555550a0059592001c8154574510d69985910241046210b155510501941a585552645579540190345142610081a559252,0),
  (0xd2448cd1545640515146532a15515659025514241d881140d591595406098754a55b96154055562120648126449155059014401440596650500758869959540656544400016954945415645125597917519544111560f821d666711456405525,0),
  (0x506225048211490145465219d8006452d5945960165b5141085279241449557a15199645209b505540850a515589106445444080116156010561052156609101561c1964a560511915608540877c8518545b5425955696542055505559158114,1),
  (0x55088084541115931143650a91556515345506e655159952200855d05605db261119186826116191d459408492511594514d4115447600945955040555170494595ae451154510252586511554846151089154a1559606498097055582405001,0),
  (0x72541758550448560745990ac91574452514500d5919aa499510554681305e60a1401d4569054264458e63510511a57911c54390ad544550425145d515159a681409951561450495412c75999c8560110955d819542595e4420641443492441,0),
  (0x4456405155a1495110819456d552074615369415421611a35645a55a60605d985018215115460010424b0541552c192110141859115453544155166264525562154681020195c45a4cc68a64d04845551562507591cc55752510145515609484,0),
  (0x65914525190457514d445155195595645221160425154f3841591d5555455354440551640151710a580459582940549514d46915598d0664c0541615049455582445065095555690145261185a41c0407509213c515545859e51515624058144,1),
  (0x449142660418e56290209141241148849685114555ad5454c115840014150445805e545565505459184529414a55515852240455511521140980644545619160525764141045c409802c5845554e51645575050118504456314945694957545,1),
  (0x64986111505155201d512240869414714140111729244550d12971158415325219464101145494690558904440150450525251a901506a452149195555a9157450416954450454545545002648449416242418255552809916d5a349512469,0),
  (0x7192944455645650944544541842580e69510a144954a54391128544200205095d4445e51164af14104451152650415190401046141159511609510a57564a865514383160544947545851541559261504a46507545515555215091145c85819,0),
  (0x51454589845410654511554525251449664555a044559101455405554416580148994a651414710151e465165051425514406a1011dd89014466504064d615543155218d44691809c245294111101952555561649b44655111c24555065da501,1),
  (0x8956511544001512909405959cb274d655725295a5005755101076065455a451455d61698685035006158160542a1465565540202561f1e5055056068541971a4a84516040b56c29421603691591004326554295c6451951410446590861155,1),
  (0x350554c50101550685992d41a405141419122614483c5a5519415b945185055554510554470195459501e596579567060054506a040411114070115785552d016145855565b0056444a8510b51955645429910211189456158614a1554941456,1),
  (0x50515555d60124b545554099154145109c4105560565318516514528c984051c552125111082214d4943515739505544e537455504462d44921654464451415c5514c595151055560565119a92a156a04592559e141067e64944559415499754,0),
  (0x446815760794449408401d0655455455259ab4e91560512454010554052145c5500d55149555a4a45515952169100c915481dd4151119500152940c661252154446855a0661652514546506a94511c851640ea5451952266658000405925154c,1),
  (0x756860504a19546714531729160161089541a6542459a15641340464a2650a111115056307d64810152555e5145109a051e554436b01954955081944591821665505292044062145591142554185860594582c949051154475211104655a5d00,0),
  (0x551201521155135d0150520414406954429554488c70194c209481508191510658659545445611059a9798151051511851640d902844440188519594045516051084029418104155040d6544c6150c586151a8045541091018575615597c458,2),
  (0x85da25911149410148944855611581111444109e151664b7549515151415715401279476059835456409115496b4d9169d5551661057c44851551652059a45a600015541141081104950247531e451154110508516101459a6c2564504540542,1),
  (0x5b99854c458551d0251043995014869655659545d98e096014a04556e1574087524541525963351655484505464415769818524546354154642014594a24091341519543445b5555580a1491585c6555871444ad210791519555509915551105,0),
  (0x154064101441590456554585414556ad44454145d54606d80505550a144452265244901541691186109945500a901951092d055066404b9561b8ad401245509299566495655461851445181554504549984990111494a5417164215498c1401a,0),
  (0x1552c444400551541504161199641a11450984500876601419424a862a459a94060257115550125515953a914815069940c4112068602a654094410512422591a0547c40188462195286504d6ed049c50456466544019111721b550259431201,0),
  (0x961a556925445601555550c590d2016213b04515550551962d0445d5318409111065400744a9516598779559805543413854a591d85c4584518105704800954255b0119b054d8445a5570224542552d45b55010d09463159464348145414544,1),
  (0x815484656131d516911111a51510005c694095094155974149949917045564601a40662555d00961358155614609e5445451115d284552494205024647635e4081089555d415054617415511369a51562801566952840a441518641ae1564186,0),
  (0x5206a512450555a451104065387951562000019951111944752a415d140495856694552124270244a4166485205045d059d264059111161584184158252d745119155565768121406474511d5534b680b590b85b5615615528b001544e5115d5,0),
  (0x56478941a0051b1450519969456114055944a555c06019445e615d11d055565005659915184514559019515a16555464154d17155082c55c15451861534654508955a6a65642544451525955201061495204560554a5555480864d5105544280,1),
  (0x4614159906a00146551524045140044596124625516219254118755199100559585095515185445551885845445541a5355522a60441454889641445664589101101114864585a015a09141540569553a5969096591145245545d21d55111511,0),
  (0xa9205155059c41412c925006109151973195519558020a4e0da190084405575191485796560515501964210543952546514651106a0b1422005919009525a1551404479057912184101d1455541044649561e64a3641e6670c1955a415115140,1),
  (0x518150a53081296256459024259010501252021446781e599151915555958544445241581041f49596115d581664820451516115255501112485115019515175454c924451116516582040b1411548545c06090550b2181a1541176125e5254a,1),
  (0x45566912205655855594664551654914180358556054815195452495409214541a144548155559850905d43555456c936534159182455541455625518412194484518164098441455a44525c941150040655045612155a699984150104a54064,0),
  (0x205259446a5516451256458686c59154152d645694608a442958e1415025a99009500194705504492551d042195e4a15509d9493105010754054085f6051c145211a155441e44895965444185354051168567111595a5185941525224e675246,1),
  (0x98444115d0486551445a449944550840554515517715495228b975859610118858495a9854112054519500055650d589c9251c415a4645952059645504c61472848149454955509d155716504405591008654555625119952d5515d115914902,0),
  (0x55542902154117638249141517504415020045954161144d5b55911164141a855444362115711755551840041935418558575414545419b55114a99009145515545d46114598a25c8895e844f86195359564865586444185c945615264519101,1),
  (0x20862d21250a0806815491565044985c5319148811510401a5600440811460111d0a54a0a12a5815557455952451551425d16666608048441455225198555965151441a8506455252454011965651c95552ab1121464d916405c25a065a21190,0),
  (0x60468500555295905510111494555054794121c9442201400142650d515661951514125861559a848544545f640651c1a001546422d1050505059952444549545951105545a1514051a46d161191645a5175404462949500415160551859685a,2),
  (0x15155625941531121a0192157601502554331545666d35045460d0496041956504664104d56581816955544010914545554405115a1165559564190d854832945454641005449544050916106194905615968495606444615555955d5429915d,1),
  (0x5491155082919b446d45085301360065128d5c54e400415241c04c40747713714645444a10545594124995251955599f605141046161455044654411116a5059d5451550a604824a45524148551552460451245495057ec456485124121d8154,0),
  (0x5a446955414110526061854454a5492015155548451610e4459550a886a6455555195915409515555b0254515915515b556864441d59b4964440001140d46066b15444515951520790dc901a00370551410545084025696515955d415a171510,0),
  (0x196b2851015451b151418108194554755584d42559951455024001355d514059454085021426255515599464445c2050945664a16614111440155154439e090941555941c41116054c799514d5211266951494510491e14225550528520094a6,2),
  (0x9041690414d04914559598101056e5a4a841589d406188154895115e5112541399966521945e51ad4451516c10354642166d103f0026413626555615529582551685109985900551b10505466650594161554847528545581045818519116954,3),
  (0x9051254255175517446486a515647551401504b29194412454014552d5055494051011516158450411541441508614426851951a424540449111516b19665559515b52550661593552d67005500653449548544851a45914a55d510194129555,1),
  (0x5191440c1115225060130b510556258815561508484459d5154215580858545584b9201916855a149602951056154105401d1855580655852451589a41035d50d8401600211645455d5451155006352e65482502311558041524359266105545,0),
  (0x15429451701a5015694529360d9550c52660e055046d6450497425d824595c11b6154425094556451e5285d05589005218255850655285595956a91459526714151944196756468041e82d80039608945195554410e535014556644408206111,1),
  (0x4641149459799651044664565468595675495a0041b59450555500950040426137484d49a0d560751455e01c445569601a541684a5011145055b4a8d454984416115580800156517655649514521a44a80a3b00966861055565042631048c146,0),
  (0x565541c2150652464125d22546921153551b5866456415940d4908995568605151245365415a5617a65456541c0555401410544258d249510414018151795164425405d1265146a5844588512104149525125104354055162456055117454499,2),
  (0x6842545950586455942944451e5561c55326131049a846aa61805295461925250a4162c6b4014d05a9508416114901022515555a24991428140422a092015865145551901e99055551177151551444a01904054905901825441644559459c65c,0),
  (0x85578154065f55809912a85454141051051495010557475508194459450a550198145150055a488d150915c7255511850155912890254445191555598446519414961520546421045166095495455547421455050b8956524520642b1210a9a5,1),
  (0x5550011414441905511256b40606801058405b1562145695a61c85601001d89544544152954011964ca46215426409351404050a0640494155926a7905281aa064409881451454aac5835652123011625712455044595521545404420501105,0),
  (0xdd4551941455a50220555095551578948290426166054647045651068989464154cc51014060545605611991475494469515414115215504559161141440114251584954250111454056465435409d790551ad8565210515505252a610401a95,2),
  (0x5544091564700115190a93055555099441081114855516140445259450109540d53058401505646486156850559584984522490591951419a580658859644a4408600955549c0542539451666085555454541ee054d21705421585c07105855d,0),
  (0x4155765538655d545155950157455515996906555154465145425054441148610400845581013441893043541056456365694076506404a5546185505a691279898580145591d404245a4522191255eac40c1525444274165515508500281444,2),
  (0x19504155595c54851755455652806752511425a1f01d95556445ad4184110526aa214469861e1297444741515d201555344906885555585624084152475056566154a89442516005140e219147115559e655654085116496545592c464005564,1),
  (0x6405d184650144511080110951590419450616652496741141492105615557146851146516850a101212597513cb0904067455543519445640018192449445a196545546a91450681044410552d111689911b095164441a715555b51446c5415,1),
  (0x60044515134817518549100659052c445d5159a545404497a145155109502540969554551095705011544100666466191594ae65654495a494600b66165505542151c4a9554554555f0930515134556e5549563c2c5586199504849554037424,0),
  (0x556015159d56d31405150d5b0411543155b5140c1954800551100196588511705501903184195421654154564545555244014145955115606516a641956815004591755454a41c1550058685496441ac551055051257448818a8905615621941,0),
  (0x5940d15051417010018054114485d14400264c17662061e655d04425596455229151055140445f4a4114621685204086a19519a55400191596455555d95514060905055516ac4556946985548545371545448295994414011a86415561153442,1),
  (0x10a9510000a489a442555a0551580511b698e46195d911162555185d84454044508c1612d816811441a150521401481144095045080a15405a425d555220015524a9439287461548245255135064411510915440186111549006564148965644,2),
  (0x425594615911574614525669915582104511051954581159154991562115851955510115418457550851112135112d255151441550511065108585515552550805750c40150465014475b9155101a5b1516a5014151955984655885445541554,0),
  (0x5619161455611511155f045580551144519425211405905508459481586558256a9140406559051650655746055047696122111146145501a9150211544564b8ed4475509081d4941544651549584a5508655058804114055848505195518167,2),
  (0x25449169215408445780255411525155a590950651104441a0521255415159894552d1450c141006964117205054461440511d10996616942a59913874044019c15495508152090044054d0556959254c5a6791011619165906094d555115489,0),
  (0x5555541014014504109a2605555515081511406415510964a58611c54095845a1a2515884456a660155026041d558584621449194052311dc01935612194745021542805264d5210d114154456544911142854532155459a9089624154155840,1),
  (0xa0602054513005559ac1680554144505610050654941582285502480852650858855915b696351a5144660292180414504558a356050055c675d15680511868444904261d8992505c1919511158455152456a07156655314c205814114a1557e,0),
  (0x59114d906551124d14661916250855c0788714654a54188054c8510401145d5515e45944595899954f5836630550d55f0541448948884855050a51c5186556251515d1150544041540594158504c161119340955581808881552114445011109,0),
  (0x51441555154424aa150017251164955c544591645667990995164d5962d0102452455415251149464194454c48132500055950552d5994485005d61b457590514848415115162019530401085c164dd0444601a445254b448441540056104115,2),
  (0x22205225f14059425558755a8693051151d11151805443549541592091419a5945840231967020555c019355160405645531e556221155091484501608424089d36e4724a10944441d55419511155158110445a9757555651457058690901480,0),
  (0x58a510694444851014106510a13504a91756241c100085199441504a015942544885518118950194614792651505c11555457044155451205022155a98659591ec3c55095545944a959d0684d9104254190411417086d59405491a5154086260,2),
  (0x312559e016550559d59550000a4800182591c5c5545516649916401c119565e255655581955425a192790550541161442415059554a48591551584425979274544a0995466516195084559051941845d204615465612a4512100215444595590,0),
  (0x65094592d16045054291119552624642108116554592150540916865155814146d519515644545584514015615559c7555a616116f04947551101385616054d8554c64550185842c1492734415891542a11469440b66500d1558179980155551,1),
  (0x71dd45445095065059955951654165520641454051501395941d957511959623005415455c1ed350150182464752c625a50255a5105214581251215755265584e6015019500185625441155528246255441469011481506011d8561e60465945,0),
  (0x105cc51181841445722050b9530555514046514a52935505514413656641955105101de5a2b51910005d45424e64805265b1450585091181094565505184522192ab009017549121604610c12465556647014715542679454548c55194553454,1),
  (0x55d698909594400475750951589a46218615526246455584050c6454216849714617542d5401124419e159c406259b4505015901814945165942056491057435151645004941855485102035d01501455495555411554925090575564151a184,0),
  (0xd069310195a0250174591405415511420195491728321415a4028811221678951505256544489165c9199945165055458444549154545545614240464641105695946685204101b505511301528491085691001925155486594546556720d42,0),
  (0x7500524555557418099432854414091118451255201611912649104154ac50524594055547554524a29155591555540860405b6414e1295884065504559941d176d052204511192451d84185415589518551154045212952300dd54834444961,1),
  (0x5011827656905469592568404595942105d83195897145552455007d8528b94591445172104465f47541921264894241191402154656815d455a554c580c14122192124d2405112055550445451454665015558d545106740566944042555151,1),
  (0x194249185511551948dc90525512da65195599155501504546510475141421b25589b636544156561245516d75d092821556341551565b0654551452949515d11557521585450005a5051110555148169520a210901115124670164ad982d591,0),
  (0x5946641565284495104451716555475456464415599b64605a045641500d2594442551184329101655421641e41458211989196161902149028c705a41435699551d15060614101b11035984355da51957405141442109448659155051240854,0),
  (0x551c84405665415511a6359b5425180154955024366554416d3f145105016155512420d12552b95974511855155094ee51165615105645125415511555452055055059451da265502566205109994690561264c6555121016514316540650995,0),
  (0x5a63d4d4a555085509a5952186558215d1709a1179d51c402a35244404554c6444c4416b01060b165855c691109516d454c5551456119151360059710934d509595381184514555859962d055545142589591115510554504d71540924419595,1),
  (0x4545965269445144511442485d525211521006555458952955454554d809555112c612566555558609b8155186125758b555051715354191614850521540527504405c545d110135501851a545515555165556565d9095501455951905668945,0),
  (0x240525541859589a54015164d4105a52a6a57a50d6a05105604444bdcce5442585751885504146c445c5945d2453c2745118450668a581247045214126900118345588555112661855755285615699820d45564481491f15825554874457144d,0),
  (0x145a4955a68551556511559755195286042951c191595a19d5945085205a16155115294420019446445d47e155455983405029746b522159504500845400447554558544404254440814171590154540014154040618c2a44058d11553031531,0),
  (0x155ac945151780015524450518d190025554508e115551655145191015e1516605469dc51a205530196104755da16029005050954424851611551558630918406858515155551595e54409410550217690955914906940154471261405615580,0),
  (0x5995601465160621a58901668495d546551595495406785175812515c841a4196276421659d5551570d4545d4928505264115158625404114998c069606851111555111152510561634c555115519551415145d4458412472940014224574115,1),
  (0x1c10041454045451712546c54115456954651b760040259595105181715951505444849547a509f454558814050081096055120155041590940685915945464445421f7250597648c4a952561741819044585835a55a61265a51429455551022,0),
  (0x9204900f64040454065151555714405c5212945194610a4445159c5465684105156535d968d49259606518165942514915525519250555415510540650958955545994881140694651c18689216331154094181a995664562646444a519c51a0,0),
  (0x62549056c8401452555d194414005472450419515906150555d417457a94591a901031514524244521b1c9a1815e1144514115444689948040126044544591156661454101590911102551551a04145565915480444b89418522d59455165889,0),
  (0x154005156956519444419da9a6a4111a561941162401c00448546b1710d85146512521419069254516094614065d5955c011121855415465150c34294451f05881569445105165415159b150111e6d44061853411b161d4411650642185c4956,0),
  (0x555545d19d56e9419805155844154500450a0482515540154aa195425544a359554578455895685546154121015521258554654579645b596449721415099455106589444b945416625449402954cc8556645d46870a925415765515475a5825,1),
  (0x19546c75485554525924045299217562114955959500625548954d616353130591661a15959514245295509091540955d324205661d1440456587269946516414b151c55e8955444986645155212050115990414a1505655149044d5dd86e5,1),
  (0x511042145141190544155400194159a4010554655703465550196c6348590521dd1195068106111194909ea7011055b45205514016158d480556d451464455604905215185095151574251802ea5584500826463440556a65661914215955445,0),
  (0x52051694754654859d20554514a556b05557d7d050531494565553519a187015463d56a1548400851461a1454415666546541159556259845554095599511052c584257209440655c10121055009536014156499655a454440500d211151517a,1),
  (0x155e8a546b1651e45118119988105590c5a499815411066605585560a4563756a1599164b59510081559c45569c1055145590a9255455051a1154485450519154556731554894996d57005818115540411146156840546506115554055188605,0),
  (0x2104543025c4151253511525595581504d24946109c5404181551c05455856462556142695555552044248900005a55072465098845914f545554164a5681044543010554150914401154286045591514306115555015950464d44141505455,0),
  (0x509a126544b856a656590534080759d1945885441381e576d004745554148554145154165455245860650b156551e00856145140c65789515556506050128551d59511621045481419e8425412505555a49a0105094204500004510941546404,0),
  (0x252011c56255088950155406154101564085600248566255291c596810a5048105544505915444915556711615401c7950442941586565069551555121054550001c505081a63611554518469224c91509185650604615595265507511594454,0),
  (0x4659621475906481545884552014951550556159615a1551e58015d024551e28a852414511519542556e45457150259610286595094b405050129510546701555570095184b4155470614190d0551511211429495444882944d55363641664c1,0),
  (0x6414113404111d999150395d6e855c50a055504441554115755554668251464d512349149695192014414068540a16845485a48209980a5371525c521375210254554551552d8652511940466575045950615c545254454d206441151455835c,3),
  (0x444b1121110c0145054011455110611214450154655164640429142c5486658856555511548416545c02640a63d210195551c14111480b2d2a555752200286451054108845b45588d4634094951001065de0550a05d46550655941011965045a,0),
  (0x306504996531a11545558b03649554258a511444605c49565459961115465115a134411255581014586260429de125811ca85618a0551090559c5951151050d28404655804444911350558501925c4510452574845865c524342861a51296095,0),
  (0x994440252590126455951454431454114591244016527181451517411585415159465c8594940424916b5645156929054527981118516845f156441480115368510d0723515551041651044551075454125445b555541445555255db81445411,0),
  (0x409514c5564084a17377152575101580455a256010d5249514950401a5504446d4665594513150584511118c292849954945555654415149567a559105500951a145595c6166654a055916451543511540506516a14440854e54146d4560a255,0),
  (0x4551211253141654070419950a69410148055556604507965824111305951515825816a1d452940d065c2009c409340604e431501190e415a8a501506e15d6506385409145786405543985160945881171044010856155801440840444951511,0),
  (0xc01654154006a915000515461145a64c054625105827511557545060095491460409554992408857544500958561559419195554415519175a1639a1162a5086804970191595059061f20495294455158670510614472736551420bb530d358b,1),
  (0x669454711694065864168541518664a581241561652221415435d9159954ce50555d5d4a44550555c45118556548097501b209511161556445181a90822195961914669578a4500d44b0d6955c515580805966541a7995022342695945600892,1),
  (0x952151e11c956414e58531553055455914497816524949101a980323511551a515d9155818244991549544501511454455580029615165d06845500515251554066404a569114455d566945618136509555051c055714a809199415486322998,0),
  (0xdd655508a1950a64442855555445548c551905654555442565d150545655bb06445589995940059169546c0050c50105504511c901172572951e716014254510a54d148c181479040995404967791451150645046514295561551656505b1512,0),
  (0x4a1124859154511115151019569564804575145671a85695295d9451d015555222088055486155400a520b20005451655245806132053145515455c801420545500613545509444455769495152455491043ad51005b182652011a108495e46,0),
  (0x2015440251541085509559620541556d4555535076061557405693011401d855b046464556036754844878461d459485544592d33419980c5012450a965599094d51455050068150865544581559864412656d4696545515156551559144450,0),
  (0x418500a5525a011575017451815655f1a4944160456555e421045997d4145016d0550555555d1777515590559200a5256545189556d552558182545688605150690d640665004103b15519651215556d44552207540608895154521414751917,2),
  (0x1d5106512018544605655057420d6975210446c741645a6254155101145561351101600a56118955959e445859104094618126c815510155052495054d4501119356193157045515965554564464180d58454826317648491180614949564149,1),
  (0x1556161115814d56006540595552901446064718518500b158247194698854148544451a0551245525497456910195410658054510438515519544117d54d15141545263d862950081154eb821a15d56253355d059b5569441295812154b58c5,1),
  (0xde44221515101555b955564d855555601980811415f5940a8595858484555d104482501006570019aa2489a455118405501929859451182014d5984165105d124015009666057d5915214445596051409112850555899a64425487951a05d598,1),
  (0x446211955c555404159445895705141591155051400053195108464111501584111655551a5512190455115404ca1395516840d8148a05182d44408589415145020591526441545059411491656b4961945840c1311856429526a08154065514,0),
  (0x4975525016481405d9954646814565851649a6040521094994156451748191bd56061451544a12165690415455751551504522c1150595909455942a050545a952a595415665259152455551d0047180449c4594545051d19c59555062040c95,0),
  (0x451a94195151481910404d54a69165095541074559956084515168a497946978944024459569b589299000214551154508455515555ab7152098c671952140595c165856565555565125058561155e015958455791115045a44111480d505900,2),
  (0x4098511254e6460594555105756205156541a694e5824040969529145145a5455455921105151555655104474445b674211965550a4051509445469d469e5a581019645591005056551658645160394454518a39e06006091024050155015154,0),
  (0x1949495054390a004988147465144d554511015010404111695050054164401956347484540485852ac014994100154645554444a1345d514909545111561522900902815618581151602659695191521754660845da65556452815a12954009,2),
  (0x1caa1644549904445069005886004505158b5e0b19a682455665915115a100a401901115009555554116955245002a554146909224202584015936450123153456564a5455e5154540545554954a5636808500702542106d964c16194a42490,0),
  (0x828404640d514151811555971488142210d555810495365105162161139545552d59d556904157d5095442144521041104ce4039141419165872420c11855249825c061530845446465416132015456191259d955668b450d56151d1411d5460,0),
  (0x29550429440904454a954555999535400d5586055465a4a69092155055a0c989150095755a1d5555924507410d54554541625185670411515970140619592556644544739645a49455a09d59479595648154612c561111546155955da1504249,0),
  (0x745d99526551550538495a2e296504054411455490455c51a1006645757041202518d4441055d1958158894f22b1817452450569d415965014655554124065696049055085a6492555a122559554294854c4005321035d741480225011418151,0),
  (0x4200550545555294685425875799910505048115156460a9411459950141051945044146d5455100903505410681151645454511449900e0c15210e389550951444a4546a6540a5d560851496a80259545151100501444449561410541940152,1),
  (0x450e214491555155428854245814045054448750119975651015115542689901955915544544506501a4925927451166251511044d905415b8501004c10054555a45501410ac81044925545401441c15504954945c0441195ec4945294494554,2),
  (0x15659156586744915c99c594140a06061041152e44265550065a554460a4401b74569394c2a69111e540d7054751a955654564545219111f166545543512596104d8459495118634110181414460020865551144845915051d1482505554d104,0),
  (0x455548454060148104445150740500511054855694509452950900261555144000511846955515fae144a859155139456025124405a55454165664a56249555421515695959549164009d464642d1b8247a48141455951115505101261999465,1),
  (0x1155423155542505859918650006155691562550025592541261550d9501504924040851a0b5654956414891d51244118005400151122829a4015595615545551411474415457542a5684d555e5115516511060205015555055594dd81354682,1),
  (0x71155102904045659125a14157555630d5650105a44450124d214151955509556415175a866080715a2147511917091d55a8814955665ec5428074054192811450d4446555506116d805012813b40415f4195950828140140105614008650554,0),
  (0x5456d8a91292e4515815c101524105540254917c980855626654558c01944154946149646599955c506c8140451044717040418255938174490255545115498511b815541151186402360551452440582561151554659450698181051291d4c0,1),
  (0x5559151d25804945947940555445145440e95202150865411150895a1494249115401659400551444114565594151551a5956944051c45500a2505655153225555116235005995607509091415d95882433256451441c5585895d05885548514,0),
  (0x599455450112725e955611a9415014415454880415d361621142a40548c449064152d4555421455586450154606c16514554ad291114451811410514404842994154c654400556296568507a44444051125410259765a88915145614d5052285,0),
  (0x90651559a9815591944552c561441445949d116b84092894595509414743469542d0185069114815211611817564545104555045595051230563a4d56355090ca54656556240415111551556849305556404140650a06546956261064504159,0),
  (0x44621c644244555451415841559a35486155468425058000424155446046561449c645055159050a8415d45464881b5441a7c941595550114191559111355d0245481545050652172540d755a01a5562142299d615544088c80205082cc4a154,0),
  (0x594151a4115159541625a15944415500021915625e4551209d6c550a56840401590531180555a150591156119411044405804a805534c4644989511741525044443460401581859b8111a5068455151151452484151225564a140e5450524db5,0),
  (0x548245110511114441204684156705450529010a614019240084211789054515659b19454a045219561041052105841551415554025455415944916511b9545146a451105445294550410445106541281156581948d649e258865150a559541,1),
  (0x545559260122142461950516514659d55901a9555316400410d467b44b515058651511a0555495590a5530045566355b65950a6d955b59c615090500009559ba151664461949550515854584828956150447614a045217125075084521500805,0),
  (0x6561944586514474556411a481669095562145158405145491d595559b49a4521070261109a29045440839946578541715a78444555587550055551255a1145014501554525551556544d551184054591580552159466619451850c7d0445a0,1),
  (0x50442951048611195119459961155d490a95e4594444625112810799183555a6559950f1564504a5a759154154481452609955259619152148055a1596946985555000002014d51151424863d2402855255a441aa181451a8521461560107666,0),
  (0x50145c9565646d455431d54015d5014460445816554755415a6555094955965451054445614655541156a4851195151111a51d4d011cd517a34540742191514551110e241955585855821410156154114615148514740400ddf455051014545c,1),
  (0x44d79104515d15e5404624561905522a47566526555081495d91a54481244b4841455555544565955965570a4444629240595190055125540189084156211553ca414951d509015941729482c10191646956181651645a512515d69596449535,0),
  (0xda50801150550454594566846408412585559292115566a41410100060108005045552965515940d57014410247a551c55441555990555251504555d9c59914551505260545254545101059e51144011305a5116956554cd28006442805429,0),
  (0x5018415955281254115047551649544891555540615491511400454512056151562536515669c15185141668524552564531f85e5484550000455516191040104759256454145996658b066556509550a9095445949516488c95363144422605,0),
  (0x3b055567445c79556ad2121401d481c94307591455445a1115a511558511814581966514a01055915b456515d512959564a085451c2441513146419895205511818451146185908410586501676491510d560760021514556554115858545049,1),
  (0x6725992958528505665456000541868500166291406861550185055164515104915515116796161980b11549106554586914120915164210499000281550545845454715c26411612505088015110558541440614015564a3595141565a55548,1),
  (0x44146715858985444015851550552d60105445851909557814110504559188544468119512651091525611511625251269851052404c1a81555ada5690510444a05669194e556995655952149545855721636550712d53614128076904555175,0),
  (0x4e50e45159101c9946556548514c15007553155985769125909864444d45614954449852145446951059b010951429522947021416050140a25611811454871106365200c5544c1541511044a45576c0a5a0155446a42985465155a445490559,0),
  (0x5904245754444055584142914d41d524114546254851503914a95565449117040155259009111455450551455454556159d59540440b04106314902984446115c7544c81551516595901655557d510517510a5694115a5554514118404046955,0),
  (0x855450164c455841645c0815051256555504255551949544981590554c09018d65552120446206165555491955554846085154085618d1965554264815218545406405105815555624501151846571665956506415110201c248090010045545,0),
  (0x9d6185c5265455582514245b0168656d8c5545629c504619d042905919510181709451b18495416205152441e494005155005461595d66514415110554112410450554e61055090509c449165050d411595907a16414c8519455641104705891,0),
  (0x42250861d8461491a9465784191104448566171055544915049501054410249611561801d4545516ad4017512241053c58d4691359552944846b16154001d4994559684419461556851655515144056e8125019551621500755c905154464404,1),
  (0x45445896249554554a975880195410128156146589501555514954b445a12545126545719455524b554009944941655401834277099099044104610654430126455065e0175950e1b2e1815155358080408605114148d56a4584464455455116,0),
  (0x16155446985541415654411554154894961205455a86452914111501c95565525841a6415a0111f0541641d59109147145519155169244124517044944585402c9564581148715585505065000915cc96150484356a4160552505711a561515d,0),
  (0x5b588955115959872081641035159812525448450510442955544116d44186651d8145655849a51106586205540c2601955873589575018544a13455410404414885115400a9415485959551646f506118886da11e0510545651504540455015,0),
  (0x4a8611d6150591616182546619204d9741432565146455844c655115417857d6656651854615114440601651541484565159909255910550544142546124a15189c1132191951241954551450224650144101117d65362700401582944484055,1),
  (0x44850405541555541450c9154484119512556861540915055041544502215104555940545554440977441d5010015a121b21a14156934d65056649651aa125185841181915524a6615969530155516582409421612d005759686744f84d60291,0),
  (0x94490157a7669048d18d451908105458d04495861ad541d10a5455501a1a45596d911a94847614654554555991810055135465511651124506055520554451400506621515555412c0694152410134c6509599396449655650955a155959545,2),
  (0x20004451510195518195681511554245160551015465154555d1125530510141446442ab6524501d75406511451165589e4049505615450244556008d2a318d62055098244514148aa645a01b59b955110041716151151c24159690451810672,1),
  (0x459175657059615681e57454c61094e724298555511555425111554989467469054994444545990d58014a8909155544d0584074575055288a5506524da9c5461b945591a34550592a110915164d5565565121455da15494174125da589ad449,1),
  (0x1d567582015c05405045125551525a5455411566555a5550562764025255455d558581419241575a8094545159445168a85551851481655664505b2125512356559500554104951652055411380949019152554410215415542741d69515108,1),
  (0x46102756256495b61458560554940905105871560449572195559251558555652494264064143514b101514246854575b11144582150511c85415551595145561c61401349550955925111957942a2310a09824194ca39c45445196155292592,0),
  (0x71140058838629597455d18851902095a2c434106060591455212b565401565051445095405064944152253949995e04a0186494301412979649b5586504555d756551275014216055988555457965000948515515954191450905e515c51414,1),
  (0x5552452599615510d94a26544185a955c610000153154406750504a4501866d54a5dc0e144165c50510501054005d61177659775464134085a50554590456254546552355952a015938920494244145584d10021645555a50140459694624559,0),
  (0x63485d4d364940155545545455929355a4984155545315465a2545857552516d102966a14155502160164594622024059255540410119551597660455558316942b49255a9d215618850755158541035665545414a5754098845456875647a55,0),
  (0x15d01298756d2455594c5da8352d4402648999715598454541559942540965651d10802e596d919055451049891214548878a819414215c50475113a56655116f466001022a665458065651a441f52554a495584144250191c90462755158445,0),
  (0x1725599ba2168530434011816450525650a9195059465a56811a695158150564d44612224a55160054104406934886620d4651d5559285d146912614f0a51950056552440c56a615655b8419d5257541496144141894a55d4514a6d555548564,1),
  (0x825b415d5915428548295110591651601145666549559556955d5445a9515010015157d59664452159204948643050d01455141450464115215545095a91140401540944625568651d4904458140d41015518562564519178466166554462641,0),
  (0x449554541566646605601500134d245140a45955598446461a52115525815a93583ac541644a471608125a518102412d0116814065056810459a109315054105414441154241e45001541537a91406564845190910369580461310d59a64669a,1),
  (0x9454151505445569104119561159355491319116065155a69140511295059c113501451d0745529955494140554d945151145194515d4375c4518914890696551c51418225185665911114455458140612a5251901665101619c9c4409d14901,1),
  (0x2bd058958a550765025565605149495954dc42106445044495a45a41644c8c72004545a692111951944551516655415600d5452614b5599606bb5559513987662c4495029051902558546049121d2504451d5551131464511560561196414599,1),
  (0x56a59144452844507149956648e0956595442505d15c55149650415a642858b51451695055542115811846869c4548249705168411d595916415c4544a6511943016505f114651559548440d115d11315948188550540a4411144511145f154,1),
  (0x2261151292528444016b604d55d0a5245bdda6e294521554115280165625655195e115a4041057530955156960d056514a5a0548454559549688851251546405545565653a126501556545515576995555655a4a10054511c654515184554975,0),
  (0x5206d11045961844a11546455401025540d510965185545a26a494506459a69440455552156aa346984941140455564615560587d512415141045500d0c1541519c8851051001410a215442426956561201f94d4257444103959d85905490110,0),
  (0x815d8056d5115810d18494c55cc81d2136717095c81113046564581553952521151180150458415118d154095a55740500199151d471a01144161551564455551510555261114a138445a0510644150017147143089152a5059ea891548415cf,0),
  (0x5484724807a9153540746645145108540916a95866761191c4006684920b05a015421541b566556151536f0141910054001556604410857540100172495644545444245952273501d60af46916a1514136487105650105441145099814455145,0),
  (0xd0441641c6461a412191898285584d151415196661659810065d9145855589551245e121081515a5d056104415556455955066144145519668564156745565040840546591014651ca645842017154588646120119249e918050455a81821659,0),
  (0x6940871a6451905752984910d400942142115480c51115144d684a05416508235954125615154451d1051474a07569548531854a42551e552545510594452dd4524595a66a5b815a1a1521e898d055144501126300c4518049156d119985a064,0),
  (0x4554621a208456451144645556441042246905640665444450800254131915544550161422210584c7265015141515951a2443414d01156557916611759811504075444544557980952792181e94e6914a954410c9557854d0715595712d5154,0),
  (0x1155501151451455651190654a1a4984525d2116a4208445a8455211426514565494544549968655993546c441514113524655b195594416e40451118753851719507460749540c1671516560459531a1115d681406486554416850515540116,1),
  (0x586454144511156555a94a12143165940999156524264460655584508a95545411549148061565d15115461864125144da056566555141510455e4e600511651d41591584515551120429595820621424e4085cc40594644240491a509109420,0),
  (0x20555110884124501576655650055509684354554514457915656900d481b4a594109101065248455416911451940011d5465904555151156e4544555561255412015451255425a19a9254595849686574559585444648692100928559d45441,3),
  (0x4c562411540524411128496614556a0181680414592e21845556584101514c59446096551b5940251552499454656454601859420020644125555694450a1548d441245044995155446035411589158555432045904014516056508499551845,0),
  (0x405a19d57015166154282445509945464a9811a610d561a651555627400a86651611c1111395645546525044455995548592940469a40516916617554191a5815065551d58551668251360351915190515455596006118505044951015148424,0),
  (0x48510a084145556251159505540505865854a2426540145056d918641595144a494009610525656981155942446242d0c14d105d516935612251559515050514744480585914155461555345052951856919355106555159010452554119859,0),
  (0x3314c515e088255c1140545400000415500604d9644a5a1a2596505655428150040a569090461505d149916594c644560a56554a15604451614648d145a4a709b4500004061a8186055851738152840570564510514598855304415254418555,0),
  (0x999541594651415541405d654014430189600347566507075555a71585040956229d4054444a9d2158c0444509455514a6500a651012498019455119644554955a14411548665431459107951556554494596055a5411a462e51a1512492554,1),
  (0x24460556d6a650457650768001e1544555596c1de6e95a01818014d0031125458045409114695147d18129d959509c615859c914945d5104905280045556255145158c9615501ba555214d15156095611955014904965720aa56911613496492,2),
  (0x7d98d45695555504826459404a43645154466655511604625050041651948401665c51418564ac150945545256745156141669884e569521455190895561504550105519645445819365468615a7521455695852454952545505191011214141,1),
  (0x8705090544d605d015464446187485499492065490051549915119585251055410a5593660411424652507544541d1014a1619246151917511114a552045565e40545541589a258001240551d1414b5910449516945940444046507415105164,0),
  (0x551554954980290555b71488055080585165082a7241143d851447552955851490691505a086711516a85a2044c05560600161525540921049515125148044594144144124615971842c5521069478545206098254105581a44484591a954514,0),
  (0x4415056d491545395564c5911541140b5354575555515155455514541546564d93008345911521755d956191184449080510595415539201052961144045450b18a9919a96491895496410194019405116845401944552651551506655080555,3),
  (0x9961554515655104154185847498451510144511b808462969571452104541295e15a555b1993a01442415d5585445415a9864534584a8450004895991419501084545dc5de165455454040454a44a809505651490a0d5455e1659960254504,0),
  (0x15d626511546511511550164644650555711906665591940081d58b001156084594d4950459a45145094001552404050104156ca0445255209641a45444055311555554559017451098504116a9b541c450b54501545996b225846254e559503,1),
  (0x40919925005045111a60465102295191116d49164080427525555a8148557500715508009915059c9655c6111502151485555511835958945506555155584445458055026611a56d9445036214740044909058859155545515ea40450496151d,2),
  (0x14435514092855544164551590945216355200676506685516555554918455755163404916859a9155505454151756415418955551509108451578041071994684121599a455951448115552155219550958066151410954755a5451549546e9,1),
  (0x11055170d94625501541c51711a9c526800497ee515451199155511a6511565436514580c65518564b15d540308435500955b0290850a14455094100500111655146098054500854e1658505441505571015248554444c252156520277545811,2),
  (0x4006571551a1955411918340a5c9b515906994144481295d641106084986055505057054054d4d1520359014b089216563051551047194a52944501a000c9595618da4975554581865064541616644412095251569711155c922904056543411,1),
  (0xe7451059490c042515a451901856099940011d949550744525501a15517450174122990404494074011b54771091e6189542794d035b545650141a52256d5d51d140d955648964481168405414b5172001a46951086a50e84578a95416106551,0),
  (0x5851a5051394e029406c954155414955172816411495520510644990500554a69359d647e545519de0416014e5921115129601559a555455ca22961505118407688705226b5621507568a5510105160635555047a4153a4574059b9264045158,3),
  (0xd44195771555646d5026550e1888664861054141a624785655811852d440555c05951561956193555a9614151494450547140615867588b5345502515451159d9008304cc1755570428545505515a0a0954412009aa67540706055b585808f20,0),
  (0x75554539d2a510500811550155476614514091689e4c814156451484566511621641da544654545851759544a10167453a455ed9ad759d1044846856435196412881e15a205d5560c84641841521261918d16546045294491641050451248151,0),
  (0x597459510354555d405441521c51516581504055295199414855c5252d4645220918114a115516403112515285440515d990556150441511542005204a44468651444045a1148556515945631551460a76566268c61c5d159548216105215545,0),
  (0xc4e1931aa10616112154e4215e2596952482b75e7847456945605554812485554351b24851a516e65005911561144990151745a2995154480a515544c55541604552651451711a045451025414158505115550875855555105615c5100002586,1),
  (0x1594661151526d040365955815911541561e461654a670051421115a650658161156446551055045741959d95942444555615596d9248450954842494804b811195171109945202058544201049281c6944c5544a49425419901a80e9545a165,0),
  (0x14054c55000606455c565551a0551414550555515421442450d092515411265456194590c505055549d6110069111d01241614495615168501414445105b4052e5601446092505668194915016b25101501450466e10948d85440845655439d1,1),
  (0x24646d5691415954558544515b5810655505869c4571715c55151519644542956d89401665c40609144226516555540083601505050007d391105964818d1a9492552d500455555a24455126a251e14015528505053116559841541e29d01566,0),
  (0x182261d1151121e559e855425142955949a16021515505561104a10914411085355455191f624507195545d51142515126b4411140545535554216b962ed50b94125548865344112845146516149d5148c61569409b840686440131025d01984,0),
  (0x725e594691921e0955590554485e4171500586524585154454516c05a45556469114265cc4e111059411164045660545811b15512b919563a5b0451856d86da454815a47961835154645241199511a1452145521004411590194719314de1564,0),
  (0x15060260041019255412939515195a564125255650155511065225059791945054951694084421400551a41022165558275d1068459051051a901909164184e117850421402825c5855454b99445911455515c20d26150525116456124513409,0),
  (0x40585855905911801a10195163868d54554819a74111166d59051150546555c554641a4288511c5500824628529155184596620451450e1491810106489105610656b78666442dc31554159661005c01111d8954058584852a85140905254112,0),
  (0x69114854444489665d5191140758165566190440104261996d9359145a65055d0a4d01514461546861985d45912850862107114c4942518556cd415116195154205040585211094852458454141552745214449408504196c55091651a25216,0),
  (0x6ea5461d8521141651425e408b45256d6848050451825515012515643106950459995115094052554569d0853108451555d956e6448c69aad2095049515559a2942185269d19446615141a144e4051154165d40445649355095e536a15846441,1),
  (0x4198150556752541d520655606d09b56154a855866403d81091194ce941a55552950615256512204445555055511122225456a00916859415644140556156591201094d5155615a401d65618515515a90d2bd4629545545c67129569151095,0),
  (0xc41d8111551454415954595190106879106344189818445619531461d4410557442844100a655876585096b99914542416411450a554544415845011855508956905665056a555c024594129e5900425a1154089151094141195154161249144,0),
  (0x204488109178546153805560971844051d5025660556279c49069460429d04566065a105454542145293d6a04965d01941119472056055a8244519949f165841855557555216691919155544717055d559804c7f5a165a55058b555863154514,1),
  (0x61016025111551968454c0840845504d452964200900591658911058a5559115501bd554394d2141915445105e545005155627541456650405404515552153468401415610d5445941464415d54544494501785b968604454580458631560651,3),
  (0x1481510101d155918104545144541a5519f06141654dd4d59505879016211250901315511615634805ca0544527602d551656b11097b501950418455d462b05443114869618855555639576909455855110540519d2588024d54055a5206a173,0),
  (0xc100255056451505255be8221442ae1440242d118565655d41850586c1ae5a62114555515949456956c54174264d940364a686655e1211149105158121361517080511141454500015941649855555552565518d571504594b31555e56451065,0),
  (0x4915909715048509490194174554504168594414d54114543609454821155412044d4a855508946420071121455550566aad4b9566934114165145061613565505f549d454852151554055504511820196582454460549850814112642212526,1),
  (0x53d1564148016d155d85155454690451852a49805569158191711e0811618084481090115105145446a1695018254509a5a14585415714546005566951a048641121d19601214146075049112205465255505140965464941645059589410284,1),
  (0x351725555856455441195165154599415614051000091071505594141151654445390515251140224d60499955511119440468d18d9159618ad54568055523100012851695640455494425042860140184051445151c02103541510455450c6d,0),
  (0x76507a591543004555554150565a45589516555600455aa1651225541d0949510404715167a4595615561c48143115d54145004995910455a42411ad4124955544105546649075b5bd15590415649495c9519415418251442495120456045555,0),
  (0x55114805550a64858516194542b5992c15045a46b4662655144854541dd3614594144149415a985024285866a545455941559149511860a6019124559657148c595645061465445504504649154d66481141519545405211045059295104544,1),
  (0x14515c516856d950147c04b05d1620504155525c01a452c8598140654650995459a1531a764445a5d5855112516151d81010144504494515612556525511420c246d15695d69a4541851494655506a9959545129228a401a5550515086499422,0),
  (0x9a451466954450796908800b063159510164850a045545514695881c68454001000915541555145255402154111511590084555585651804214e5051e15551321648524224a4441a49415a59540719656558451481115494d458652420423c12,0),
  (0x56655587164c56569b1411674115144020a25205952502d845419655068091d150885050d095f25420520411c405505c815515a4154dd90915091841465558111500525801155115441155475195645815540b055795b85816155491a9141a0,0),
  (0x4531644525a95054580a16814516411164035a54999541a441544155590841dee82155454c96555455d415c5104475119506555620506455941e261401458265597055155219745541d49a04015425514794456557966ed16655991581510015,1),
  (0x45285d15015465741b444b4165519514259142649145002063d5254440169044560214a8166250b050545b551411920966069601561a185045d05899145515321581241159016414a124275061180a567ade16a8550611054045459251412b44,3),
  (0x694517915545555a09519544d60951520715244522905554554006451419404045e466046446151a5069124510425105494685446569551954126455745895111855815555512010014165d6915110146751504554d47549195182408446551,1),
  (0x32966116a1545a466570400404505212ba9d0a1692a00531104545756c10425122404520c040322041825555901a508541601496458508611518049050918515a754504925052154556015496991c55161054559a15244844591505644159555,0),
  (0x565561555408956065155654541520a14495281415a442501995164918245784e516d8564d01544b6171856b4545524152d545a519157555bc592155505119957658515c24e11c2548065414145042441f558149414156135a4515b04192154a,2),
  (0x5514540611646d514481654424045a9514251926201a95747813900b404a5959299159525451056555505c040119821155651255456004601154455955401dd8341410b5410d841385b24555518504569563504145195605468d502989801d5,1),
  (0x4053105141861086190015a412502411555544454c95524665190151a1158977d1554ab201912ad5545864855021761821515491f295549655651954c3259551145942044925ad4d90151956c91619150454556407060017410104853058469,0),
  (0x4518505416010105515654d054679000526431895004410a8550695865a657065624686a6408643691554746852955150161486554250c565158194982991059591b9d50129995512641c64159555412044605140105c4525d11665412e55549,3),
  (0x1549268028544000465663084421c5d01a65852560470517794551506515451438456455541555441906019514152468155545459a015a1425525094d150454812115100640116a0a1d43c41a6a424966144000b61488b556089546b51604114,1),
  (0x4b45968120556959116602561752059a58525854100051514062426565442411068915165650a65410541155d069430329114145555184851554154152351195d5d8c4560010106e902164150545051c0205406950b5651195a24615810564a4,0),
  (0x17455555551d1115145894596599e111c55d54510521564504a695984914525452569598016484548a014d05148015106d25b1a44369258345845a11558d440208965016543656541010a5111855185155056d61555161450484459555946406,0),
  (0x15d4a50595180544d168505a159515425552595b025455f65956121940451aad114212b95405152585548796504611498494e4544978546a910964252044d955275556163156115552498045044524152150828796548a451465150152615484,1),
  (0x41851b5851141351940555958411496590594452061561641d5606811897555555096514d505d465669555618261901645085915914100156855045728445196670004555449151114445755a4585650d6898205951045667015d45e95802555,0),
  (0x591428194515142d56555564942950855110d5952085950191155104164490641005144115089554511111158494d55561149056505161481a45c5505014948344e14478654a640561114146515429a025481651746740a46a64412062116925,0),
  (0x26042486840164566185689161310159884896454b46965755155114d12446455667215595544502150093750801d105b2552c5845031414284d943d495c7962511544600510656855c0649544a1192591514b05d98554435091571745010400,1),
  (0x45695859151589b5526012100955301659a416d65115d49841102866441220343594450581c2592645485665687944945011104652505b1a50511555d9505164841100405104114cd602119149910165417456646155869c4514425056515454,1),
  (0x4454055430a1525a145195071956450c5555045125472196710205555d545512d28555528511151992415f15815502d65459885918255010901544550022444172541501640648997714965516854695525956806351154126894555c1452415,0),
  (0x1456440145656551a84491055546057455553179610155589545a58417515554856538516541518a65541d1922625640855911463150111250665698520501451062958680664555545664415556254414015554551089057526450614435651,0),
  (0x260505459651557469845485860462d4449451945a79201145a455c5011289265665255541591914e45444581d24b5615456504415921151559554426d41549514446414124402815555135a8406525385615416d094b149546510496107555,1),
  (0x1211d401182145415515051008a5c4a976a01c6410828623937524aa11c20796049455862a236528604a54515552114a954f55364665419c6d8c494045500a55544545985445552155419b455105525911a76d156951641155465c5a44020c80,1),
  (0x6445044840024509245a65144795114855564418077159148694449575116641565645905021155559540442d45110163231519108c1940925598d011166144540211445546d2555125591169871055065410a050358137981456559151a6541,0),
  (0x9465474107198445c414248507a56651f0559470092051525554052686551604161040855c10150441504080950585600515651444154d06480145214569601114558e48559554481254014245814514256155500971911139a04696571a5d02,0),
  (0x41959515965206505515451454154751457549019365554045449545161651555125b4540427005417142c426845c516615c5644bbf565e47522594a4044b4a546405910455515e5969095040928688d65d5454695145590251511a855445571,0),
  (0x8114e055067d521154191411550541458d185555a41195540612766551651394404a84455546a56859281000051550c95684445855855921184606321789819165559564925806158255441104c515d99a98655455561411298489085134401,0),
  (0x15c14554190a410a60098d425140154650651511196c444250e2629501645445c059b40555139106409994456442104541205555264435514405a1151150514541169556a6084c39444a05919545544495655151392548d4455451121510054,1),
  (0x640a558151098502804115615146616514083681145a40555a545541514541116146051e55914554641b0244510213801116e5545559570515265245154685051a440194150450504815d4501c115210418515914555455d1415102544154561,1),
  (0x16644651070a14105924552519514280d1594405566850515c05841574150701946a956a56109921d049a9469259861519e4851a766154668682409d81a485515084441641441502415176890098965441c919045114056a4960554911545455,0),
  (0x5554165a5805051645644801c815579154b1869e545111511504155105034409a48e9cc5040448556915194951264a042a51451585079275413456561d585d6105945401419481175512455044545615041c101515d04467145609418146114,0),
  (0xc511165100055512811411950c4443601055da416645564445714411525601551171916d55a49545814a535114531549455d092156015e6155d455516846163c11149462c16114046510055d900818180515951470468851755544d365515246,1),
  (0x554575154644b2d1502129789515141850d35054531d02115a5c514490515050566413415510155d991125290a5310a808415458257790122595c5155515234a4015451150614565a949558c556552554148585d0516d9224895d14605065255,0),
  (0x1155642d95806681051577598b124511115555454b120146416044d504654e5959dc6194814515441481550144a640548586105164624654505510412705016416459452461d8b645f80196485426140a6582955191025944c5519508504314,0),
  (0x521611455414f5692505465a5152500155054562155041256051555114622985554d50655a50594618644510446555354051c055415c56491455411525416ac00646494104494144509210d96495859661481454b21963811c057451500595a4,0),
  (0x50105465620854146045944911015981212425511071912449941559850881d451c5414959a559516451995891014564c56d95500580a5664510a4440176c147590909145651529640518d5505525d041d8a4b255495642515886140254d5850,0),
  (0x554024056944016054559608d6152521852861115545a595c79905505597ee8d401515194531501609859183590462a452249a5155569554160145064951461940651105a018106555851d05249844a270a665061010258559975405115c5661,0),
  (0x51374201a161161455145581198565511dc101184851155559195554d5124445698e4551145445946851945945564755054996414594184554669558c965284609126741416419421d145145958035918095005718154191219904800914804,2),
  (0x16555586645444150544c0445a245482551055125515571514555055435044415684552451101401da0106596005a75040440d9b5556644544210101e0165d726515d9a54419d589498650441161664012d91914540914545058164551106541,1),
  (0x10154981551591256405585014d535148d012208115158058105654094407011d14156258514458e0056410629618174641014861042d44512152c10844e15c191550517519d4e36259191c40624a4542a295594551459b575455700a0979059,1),
  (0x1001549509512175c0a059150016a355915800400416140045a101915b49a6505842019555695581a56341d82944211655d0555424a6545947518115555544c964a5195669505054a15605587155656950554655352114569115ad2141555445,0),
  (0x5550295a25091755115569645612125045012454750505305455051104078415252518648d7c1950668551d594695415554411501d519191541a71595514406055450419614384405455512595b5555045186945055558944559510455150114,1),
  (0xa78244808550549ad65d0869404154110d8d64941556644d97541555195515044d418511958651854a41691820411d844458551519714015f01628659890450583a145051a5551595d551130506b9165c616459541555049119418692551596,0),
  (0x1289540591505a1318c2854041021546151a55648a684544091282547510896559145551965649454602505404955044043512494114485551c2a68294566411d55d09214a4115841959481211446955556600114256325500c5546451451c8,1),
  (0x20a55061142f59356491556d55141900219040440155845506d914718918145149c5551008ea05055c44451540444113c6740451a999158108c25045828195541905c9414ed55474c1346409541845175844a116850445545941e55455551549,2),
  (0x1140515a9941550122451145a6094a4911199595114871511616192655141144712155056106855290e52545586911107591010105508441d451d5509954151121995045141444665054549c113161375105075455560055564125850a865444,1),
  (0x2a10417559154115551cd45e750094119a4015d4266454441503241555182560465059a1d65612959953045598509515644545552541640950751459165555622154106552a15455105528292765015554510126354855404544a41b51955546,0),
  (0x50356904502d5a9110990128c5ad0650e57615051f925a64605805515057951509468441651496835511556595b409190558742444c0445540455a3d568945555545a02421c0004145541101548500481551404129614484ad44165559104a94,0),
  (0x442614155a15555570476155411454045425644a05564551110455db1554c15041d64895c812655551598545566565d05591950985441161554555654004414c861845104151081045523543a5145040500616445845555d4c14480515d54410,0),
  (0x5c11295515455a595d4a093154755a4044425445e4516545855511985410955405451985c825694051148611141156a571611551555515515465a4517514004e21a1480080415552625525d6066269568159954149123d0513816115d5404669,1),
  (0x450525a57595501185412050631851c2495144a194912849714894695001536121687404244c861a559116545d41411914450531015e481a01305256054056081a616462511a459449515a55051015576702900564a029484955417485846884,3),
  (0x4c6581b10048661817d6204d051995926549482607a4481801540955611961571010c525215675706540554501444240140169621911555950159245915615451860545446651c6095501156959101a16d05105942059245165055d141557054,0),
  (0x56405b659612981516514159b455545114409405540558542147919711558b55518414c0594656444444195404c0125591264955654804a561656145d6415984071051815449944032924495845640a5104558014692606555444a0569706941,1),
  (0x614840106d5251119300d869b1a914499565601165950a72d4dea46248611514699112851565542514192248254512455547d135544451554406115990991e0a904f6042180692795ca6665045001d60055672555448424c21595555605064a,0),
  (0x5411901061444924144904591422a5b905256555014211652199850215a0542106145540b45d466641655112124549111654505496c9602156604a54654144454575450c845741144575a94314141180455154128445556085541d31119655a6,1),
  (0x4514717c645240508661164515406445145444aa5965265105559510d62455163a15519251545038112165a8181d291401455006304452155512555545c7585555451125489c5555441914095592510954265451085602589404140651185442,0),
  (0x41d95185583a441486a4559549845725414585491944541c571914404c19574a655564711181f5561440641455406601e44158104d75411114864211154197555031510d6954019298501559568591815241e0086945545815949540a45710a0,0),
  (0x2275065130a416c040118961591605419155595065415155554251a591200b50392500241919579525505411505045586554d85545614505ac605495316c4545d2664b4465d5196955d18509651545944641a4e0440610260515441150194540,0),
  (0x4455c455015654361625445555150245844150200594253556551154015550518915195115c5150290115815396429443495006546200811551443c60112481d550985940599a50565652d253115d18444718541160451089555811ba9459451,0),
  (0x511546141110425a801105d514944495964058156e90135d1015d51544c5004961a25504156461732515796190905b550409e141465904574213bd000110415845559555a54555455644482554540444454514156445568534890661d5823135,1),
  (0x9863918505911484956911086614542415661c5014994958403082564491554165511460420e5221058051565265d61812085a1845946d00758148d67404c649111505415279567686426250914112110a8485169555597ab254501451951515,1),
  (0x15102d1e5125150155155524155980a45198655e064556405230411485184500104755575144644557519589510a664910459915545515607501544040441100052405d5546155025630015566748b6195555625655915596525d55150591498,0),
  (0x4540514854807c6d54995195150481455560955a400551194164005689991255155414600af414441440045942a1649605584627451522405796569145d10265605449590125030c1565446c58b4419521151150434451176855589565125581,0),
  (0x444251c184194000455c1965514446561845a465945614d905420584185544655699459400911b2661044440105590164558c4500d10545181a484851455056665da15d159109c5414192456a01546553552414494557b55b950451154060a46,2),
  (0x54464d2c209d85c4461890949658d54011c98142516191584542555cc9458555557480258614114010e5855152590050071165534584641545d1428f955011955295114451055058425e0515a515a11655504515514249150505155b55426ba0,1),
  (0x504455191158555911d851509142e412410644e45066905c95c141055c841586548155960984209c41044160494158098444e801d554640161117d0c5858471145915466477445112a8901a17171341419485054154904d495d44d5032456561,1),
  (0x895459558883490c5144111b64251651616d11014555451b45586104446211461918540841a71455054154a44915084551145552c78110644102255429940b555400068851168449074551850568185554650406851a588112a14a6671580572,1),
  (0x43514419446559595615294690494115a11414940051357a44c4554c5aa6454515656915899516451176462611019511110120114156a5254044655465588510450405951902a54445210a8010000c5994044655151660121555451431525825,0),
  (0x5554a960316c414666625679195a81541d51861556152155521160155519431241d409554504759905582441452a618910241350506954145119749a440590a251428412556917695505041054511045a485a44d59340005555504a755045414,2),
  (0x605556548451615165566650054156059555919442841149d911041051651e15550760151511514691127161c45081450841588545045555565486102a5d180916641555a455592055149045650505121554a510554419005695a16554551158,0),
  (0x1141548616460a9151100c52744441510262112115555054046455456864148550510815435545545155154649429144551b11071c19780259524145a046541515005155d016510a6451459542515405a4571285161550d1105151d4b899141d,0),
  (0x9415774946d08466589462990105542453a54501a5555141941103d111094055481446550501907145912454a0074036861a94c0118555805151790489741879a59b119011c459666945915130496480952249156025410919a0545151b95906,0),
  (0x8444151b85420841544185705511255d0554454641d45d6552584a21499559962105914a1155655510101445659051055514083505e1491500618540621013534140941580920904555c521b965570645e81a0414215644834745152241050a6,0),
  (0x5525545500015ae957315151552657091140158626455855101195c55040518a554096d502595156586110151951134e5555515e445559545141812551525a8481a546451514045549216b216518714665181000101511705501595105075410,1),
  (0x116408112569046544147250594257620176906959006190415165d05466459559165155699554446944156b5458658d555450b2111560941410254451548569811c96154159516265593015635a421757515aa05461905138a51d4460955740,2),
  (0x715a0111502594361654042082eb451a1511149bd5825659511192504091449456459344061559005556d70909204474250858544504a14951541c9469b80110240644a4966161506415d0608e4040727441809910800a4654055d505440c8a5,0),
  (0x15551011989563216861140120545484450cd50740119105a44455098514006451e46151414694459416451505151e4805551174498684a51515a221192517615845525d166d1651a55e85111a69b41184575911565550558501445556665648,0),
  (0x36089196855468d5116d554118311595110155740264554095551060ae186612da4271611565846594b989c59554151640215959546411155a8181555565125104182a05495161254512580a4895961424095404a1995561454a450642845594,1),
  (0x452b816d8e555604a959f555654c7d9414441568352441051101504544531519464865950465746104692751451549345425014871510115531159994654555e1655559558515240145156606286585509515425a015e999150406550151155b,0),
  (0x92868045540559062611a4c91506656415502642045042302140b1549794d511a4455415a50565054559553646105862455a056674615158504140e9e44250459554821948913659015518511118515151671922610404c534422d2113518b54,0),
  (0x95415215406558471655555d56614a559554920466296945445925005111051d57059594516955669315125614421160186a80455768144885c84701c221146148644604559194e14121105296147445418545444125c56245562542049162d4,0),
  (0x9e155995404945435159159045555a0486550d415d51988115511158965802555965506140501510022505455045864404854094545404101818a55500361555091142835aa1750454519849c0511925665140594644819414805d1009124454,0),
  (0x6196150415559b85612184598914d5597168415759521560730539559101001463060506065106110118524480411500195005911420554810645e5145544014444154415168169556412554558860474116492450b159444649445487d53840,2),
  (0x5450169c750546559448701523c3655584667c58041138545405aa1110490489514211661285455951544d5691484186512b7136d6419a041538456a50544254d9554154055251561655750965d51088040984515491414154b51440115116d4,1),
  (0x78850197559585198555141134485248850105157a51a5292a14591599d4154119445660011400996a5016452458224911055543d885595516838544d98052d0555a0558455598a215645505052645c6605d47168a4041505552508410401c56,0),
  (0x1565591548606555515156451851045196511545a1555085145511102455a1159d401966224065941006c453540611841985101045854101015284455006a495158921c75100190555a15750751484449189552705574891b96829c40a100566,0),
  (0x18444224554220504414455002865644c1101577558685954451551111515508c22595a16114406385456444c5d05555555082061255495855110264554546a15825561614485848c4645554d15515912b438415942565805968956010446069,1),
  (0x748015d50456e3154655544a846184154450860956114598124830055a11121154054d9005144510251191a149905415515244952a95d461169503445112551445594c165155401458506566c161961502515156d15125541574598558019559,0),
  (0x75161645ed676644505669854581501550c49164949410694559243944451561c6551914850754011055e5d48815d551556441d5155001d61910d1446515400415642141d44a656541149508096414150551a154550463550556111766b96555,0),
  (0x81044c565850159841a562d5656040599745801560556e97411a7584a4a514240191054950562591156ab51d10641509510555145568145545145464115151a51551a1194614615599264d59534575542196e6111524545549928a1261406019,0),
  (0x415025956e4191016564290557875d816156100145506155419141a62445266095899431e9996005040985d4591a575a956a05141e4119856851155555225598c519944976522806d65594661585645418695065041411065630494119110595,0),
  (0x4552045156012555a8061971441665450d557154401452095496168071965167025515611195562599555455e15251856105140064610551b8985991065445195945911354440311542604544891245a8c416114868654073515151555495809,0),
  (0x8555d5561a114994944540460510246601d546a60425554d21452519050845457464a810981495559c4081454481142145916215115151a4166c555859451e15101110606101525389594044518157144194644880855006556a949554145579,0),
  (0x5a45105112178115d5200449076416542a445410b015164850508d9d556051420500089414159bd06634105556519506504245560101955155501125504021642011155455410150164209100115598561502211699214641445656005155814,1),
  (0x54934110a59155b0155206551526519518a99512654449519606221050559213501104595564454850481d214008e146451548011204559006405f1945515d445555451114541615551157491656192a7841545521623951b55176155d568145,1),
  (0x559a6ac1a1954529076065419f552781114021595230548519d845105654a94551454013245455545014315305054100901391045440185798150951444859685290059610c17248e16906851162105415144115d16415590c15011199471980,0),
  (0x1605529598a464544405e06511158584141094125500865516952525597900068d911414241255756554251065d9a245a55545206515915949584451310454d55419ba050155111295005769401a1e545514439d4055a1554850570506665491,0),
  (0x5586019945795bd1072c5545605099455446dd4b4252146840b5491586a16055525441926d06001045568911157049548514152944411115814551555104d14549144542456585515b415951d190575420026540505625411406841482791445,0),
  (0x4485458a145945550a945182b4c5581494d288017c515565859105114409115150450118526547404b0688615115251550640542505155495065212416162014166284154c586b5195020455175a8144a66019541742014054546528145a981,0),
  (0x5d68596f70bd454b51e66a855155b6665646420004415009853a95605505a419415811819825414656404194a5a01555154499455152e445055f196507441c104456015059c55455d48641b60549595050445545089022156559915448641559,0),
  (0x5812453418905521695515a05585245609806904451365055559c679a1d025c41541b41411044610919d96152418b651418215445c05111545464455411665859d24514495604b1305141550d90a256558642811111555442295051465a58441,2),
  (0x2641057176991d151065540a4052960520511555a47a411005485841505566554106841155454d41804144454648bb19b5549ad656050968251151006654164255a15516164150010400c70954544595255542f91650049156825092b88a624,0),
  (0x191209101450115284044156491044527145549815914c6ac25581c445545c4640066512841342991541a4555484558555502111d54125552861d1405580151114445217c055da01411940c41050505240414951880670654a51501cd9625a00,1),
  (0x55596d88059551a55a011224114454a5a8a96155515311652df1c50655a4155057d4c850d41855886548954442695560d14544b547155542154597501159105182569545c056e35354a44015945c805a861a551524584024521958604a155556,0),
  (0x9441572559540669025851d56204b4426564555428504891547195455615223055550951a556526515644860902c15257506050521221395341585805715440151504051045841810255555571d81599452565455485a147568b54635d5b4626,0),
  (0x42446611055a85143911065561464510a955544509e5c25447440401018a48571a94a495584504355505a5448595d515a491401448b57455085551455a45555541555551518501605d991452c941014058751258c15155651050d51545595519,0),
  (0x62641567648551144558048449941d56214840545632614581515949046d9550a161549599414891444a109609450d504011196895a0280601041405040844a84164145d6a160554070109694112517855672459991048518165551655455152,0),
  (0x88141105506408dd155416046540d3115391155125169499115011045094550510411154844a8592551c21415010191506a06540860c65546a504411651010950484a54855161a644028c55810e158511548112c555050501555014555019595,1),
  (0x1561445642991118449651452601a545694006a011c564916415045a554095658655214111a004984515259185a26199150415115009454151544191845254c6655488450505047156647525144a1473a4426355595264108613641155449454,1),
  (0xb1658409d1891454074ab714416205913451505e681915480945858436455854011a44d110519360557402556855501519160461156315614415624500af95656026514495541cb6b047515801705585448541955652011116019440521d1510,1),
  (0x594a45405619568050412856155499956d45451551451665544557141d1544401856509402464906d650455589714180c150961a4509a094111505545544615a19550405454c62e92594d21051a555512470550455511190444941555551100,1),
  (0x741858450454614955135641056d5454a4d1564564691152650651a855a5514515a251554051b7159f626442029049112b5580191446155565014125229d2a05517155546659084118b0508425444545956904196754101155a51a4520112955,0),
  (0x5561058a48026515034925555450590511a4115a44a55684965604054975f4414215506596185081491511539056c4151954544956504452552152124154b45095901055435455446059105531994541680a46050500591064344e4819459415,0),
  (0x2805515410531915551645445d2165820a5954449c992144561519645a4405174404b24518a85d091048458751d41a555555a10450440070154605580899565694110519106194844044994453165410d845166151905a56264554c015554962,1),
  (0x601544594984154824945944a4548652151481656516560e5415144560944155140546268451214601652d1dd9511079665480809938a805518950c50964155091545146a950184185541620a1a5552624551242665054445515095957150565,0),
  (0x400b63b94159540205604556080459874134590749126154b992099a00542554515153d1838114d6c85d4555a109542c4058955501150145195155559657554835890d1116d0558151259556515064681d0564065145111516c561128454135,1),
  (0x4652141494156a606516549801446696655d448110a51511555996645608d5440d425081258599546512144416155067195544659113425d46e145715546c9698155152565021521a4d156010405105452192404a07029591545950459464842,1),
  (0x1e44841554155047105505a5749213515454158608651221515b555019665412156084110a561551156152599424540144189654804444591514666626554405864355552015784d554165240190585155880484515506581000809550501514,1),
  (0x51604856b11a04910556554584a0109511a554841119549492554055667ad5115055329d5658c59501b51650500510455957455052124145154575865911148155111558251456656408562100c01581a496841159111491550f91251102599c,1),
  (0x1599d4519c9609455844649960614552555515525005418a474870450554105559134a511515403650480445d1502550e9555466915011148a5410678450181455506515834185528424194551811a54426595871a0026855550524451155955,0),
  (0x64094c1006325540411681114955a509a15191166211254559605480446655c19585520716d6554553a140c61401651055428a6476055546169045911416169555514500505555506914109545840441a94545157654a465605905545546021,1),
  (0x1514565540259c53485485516195425541815544181599561151b03555544751485410850a191441561552515066b5595a104056c5408511150d4224599519055896945a51505e2ac00554114d9155402154554a5514551151059555e5655941,0),
  (0x1500529645110211d44a44a8152d15585018244544b551420554452060580616514464101518989001814e69119a05211544805559955504c0065558494b19a0901515061694055990dd44541055854964555996500814399585540059649451,1),
  (0x51585c15851855419651856451461c44889994855621546513812479949454555167195595e49568c08a55405811a05171558c5517555961400518e547002a84848139c06410808415574c544110945627b51591d5045eb55605456216455f05,0),
  (0x501255040406155104240a5645a56995535555165441451519751b455645251917611458546542591544dd4406a64056aa64145d502014950451554111ca15150507555211491453115095661555a55601851a9115140505d95a412101148104,0),
  (0x4656658649552489140418360575955654c5511521529599dc5e4941220141054901111454964c5515402025219527715605985614551990d9542455a45604562e17495d40511581496d8680d5a1651552515519511044505220514421590a54,0),
  (0x525504114051056505065155a58406050001157955955258544854149181a551498b5a141ba45441d141111682510330144655855791555851509455d1804511541c5e555850224763510515519911155a70059491616341112a804559150945,1),
  (0x3663510904109594995502dc14c55151a046041596b16561752926949550584809148214549a511614957545015e554545544018515fd098062404545875704601427c444504445525325085405550851192f51030c41952b525595d250697,1),
  (0x51581622295169605c61501515b81454515450401514906041851581440a0c5155169851305902844401811655261155804d5945581410550544b4524550549d0458a2144158515254142505805685451541535555241881412440544a215597,0),
  (0x511441065455805154409450959152556a554649124454490159b44d2855851011002e5551507265954382211c1105d5c651101964690448155494a55915445115441491e596542518509aa44458959591510466102d105974c0c45256419464,0),
  (0x4955794240804951448699425552e24500145994950468114d4600512050595501964f104450521254146565625560455a445005719010912e019612d057eb75414555047515518e150596d56122b71197da459a209150141014400455914e48,0),
  (0x846554d9585720114a94555258d498255112065419857598174d51510151d105a55491e16410411465429065994345545589154255a45962969941519594405111d551444111511475155944091559a269885c5066a4804551951905a64591c5,1),
  (0x8d424696415485209571569655566610125452856e45591511665576195168005951d51414635602412050058046ea42421080741590558d411495141555285995025d6021543b55c051185515511558556519741510895d1a34915841550955,0),
  (0x545191455701850386144085195781495811891540554a14504e540d5065555596469824d96164545218a5543811551520651559874205611b12411696851506165045960455e446540591180116052754c48a44415a1510595424458105191b,1),
  (0x29545510850154590119641804149166a410485ad5415525441d691731d4555e4a895154710b0c18085096451554184425114565541a411054955510511551904715003054655490906685945145951880112944601491524015915152991515,2)]

private def totals1 : List (Nat × Nat) := [
  (0x9c01265765a026d59449511a1545511504904149e15546c5005056518412146ea195154526154850a95551497245a5455542a83251685505651652015a54015d5205d566452728454525a01151545450b1450450551805851a41511551291550,0),
  (0x4b975149971c51571d944100401594400841499512e6666558114111044061496960861300aa64e255645854c9514575425c014145d5917850d9645555159194514464542015aa4256441145d071645520d02215445019696150254427549581,0),
  (0x559645544094250a115790814950d15544a5a7605a5544445b1828216501915430951651885c5170550541141906145e5050d5116874654bc405e505a54411d04150280420061560556241a46044551616195554011596545115554615213092,0),
  (0x58648192091251d4554255d85405695451a1d5950451514552115556916529d6565110114446515140bd0991d98551014846514919805687298054814655555508f455c942405554410655450244155958b945641668654010515a5564485465,1),
  (0x50057548112645a4d0554552504590411050515549559455165556915456542611524195871045742c64da0822406155551d5d11965014110065014e51545958525b8442419a0555154d5d65540642c429660550499459dd6f8544594167545d,0),
  (0x655411449209919524545a514515564151a154da16006189445951540595d409846500418e950095481d555386145194745494140d11555055610599a924484d655159144090511aa1910a120718185501195016654df128511b048459245119,0),
  (0x9140042f59e0084751a165ad15543506514145846a98d149214015551149585049155a14944652144566065115475441d040450a555480542469401ba0050545a02a4d4255d45d1245001448551246d0110505e05455d1005574491540441606,0),
  (0x4dd9b318596541446a5a46550551141657955e051e50564584084119902915c581455c00455054055665205a4521a84b421415354515634525444489542645545119192819155114075cd1465a06047461844c686444a5555219058255055294,0),
  (0x51559104b31585842065245a5d1518aa5450104949555d10e514511014505099040552766911516455811196528124594855180111495115244a05a565551255a14531565415154525901125941198e5d0504531068106645115113465559495,1),
  (0x5510450554598d464041253416544b580014511160445047156654c0505664910901445604528145184170015414947450110114155a815564815485de345805091845111512d555196168654785a5028468d685514944144a9a51685219641a,0),
  (0x995411410850506055946110a49405551b6654545551115950039190aa7105515446e15059954a5264047588c165751545898551469459d652950280471598811514167584554946516455211054019255905624512d5511818084651590a5cd,0),
  (0x8995629858841910c5504115541840100599b25754d168604a124444856514401985116d2551a950449454926555565091259550154668404581500842141849c285455955065459191045514ee04554d9475551118110591525495050054671,0),
  (0x9e4559201cf5015142495d9496055404db52a4488967166531521140a2617315fa50587405055612a141241798154a5549855096108524346156510745782046556a1d11751400517945058f0547b05451a65585101645450514d34901540925,1),
  (0x765649655e6605451589255421491aac185051125461601555140010d114541156455865456440523049d551509865651d565925666449445d11905950519100115041425454a482551d58658545a08459556105954c3070809992052031860,0),
  (0x29581065425595455a45550554171025e54466490101445406930154514504415644355014559116450111a144255254115610521e5044540a15904745044947446486881645121e1099114068006c11e74025449586a60129d7191760460480,0),
  (0x25414451455599485524519c7a6411144600128940525515b551141450150551a71588515c9245591501559926a129651005645655119751591305045155594250435a5545964426d5141151f55b2b3752144f94605441266445595454460059,0),
  (0x61a4116994265d5506151155292555694414185144b49404c1d2158dd9914515889241480455555064852525d464a55446454552154a454551968d534598514d081505601c91410444085259e48502e591212a514044a9585998445048141051,0),
  (0x50b55278a11555951915954a1a131565596564a1072501055b215544065139095d487255b651840668a4010450225415616d254212544554115847482281055989159d2d4514142a0661584810595a58597a0a4440651615105514751a2551,1),
  (0x591615590b558501508105196515950549126555182501545552694616117642510116416949550614661462101456214655891519614555545415451d02584a850521560845d545745a856844e549a055054586710541415954515604548952,1),
  (0x5e0a101255505646654445554841483597a5546691816162545955016c7a176190021a121544185592691984106456575554454200054560d1a445514556090a945450105957751e5811156910121655911140541444a81045064524550a3a20,2),
  (0x905963544445484c058956540910105418510945a1a588051d521404bb5a5516d0514580150a591416102646d10762564169600845105d9510b6987905a6243435005055b1844056a35db54194565661da146851849b101541651155a5610211,1),
  (0x364518528761de0155419479114424450119459641156a251145d261240258d47464155555844318115aa15649a99116a405859992059101575654500605255152106442a17026105720555555654440655565215589a4591849511655864815,0),
  (0x41644111531541451c960591654542250c09414050c75659b55a30555146148450630454342548415151518416c79516518186546555059a5491015a1388646515454d1a544144454ad5b4552409a96195175558512159125614584155a04544,0),
  (0x1445024496652911090565511529404445132418510201455156b424005944842951510256645571956045f2504751055511038d495461a590154e841461c75121181402150541295154a455564514ad5748145954186456445111124192501a,1),
  (0x19464500896694491d85049458810199504401592899554550a015c0535554065554496534d5055a616b01403645c2241559941244155015416615c996551450435659045416524561966501656648d145195a8416551ad25151545fe4205161,0),
  (0x144d5106045190106048158550590450a28408138656455a0144505254504459401501815854419005119951855084555615047058214941304119145825a5645754560157854915905442341694500146914199554612842865946094541541,1),
  (0x4515046550565c4a5531094114a4100651559542400c165225404e505540255001119554c011a415502554949055055541d53156005650404a4404015166505d5500382564a448597156465046b44d5481995455141521116515966464741455,0),
  (0x40487506a14601850219108442c005514015061145214476114951445698604d4465155665895c199c5d64254754049019a56544859654025560445619d806420451150445061d551510550459055049860141405920d5b45a451307655015,0),
  (0x655564424155072b1b3001084046914682951a6004946696155646551950155458615256803281496c521141415404172d690044850154554909d824054415681b0547114505aa11e4187365785064b12644025411040442148851586452141,0),
  (0x51a510e554519d42644d09540c90500555464a014814e423595549455a5540449918246517416d4c4c115165804505955510959749146410461924050a61651559945e229600065511525844579a606144050a8461d16a0050919516951005e0,3),
  (0x746048a05457151698525465194500510155a16d85a41428541164405214445411e8151557949556664150452123446281555644d84455045065445960652a5455488710171051a4555156559155548691151454555513558555190941195457,0),
  (0x513119645105554097512105045912515400854850555c1554a9244455445155645565548d44554951db545479917a115129866596254041111056731499561552144244052505c94556580540544c2459711155144116266615865401491614,0),
  (0x48314d415e031451565517014950d15092352d54c11165195a55404d444f15551445162110516045106150d199594945959550150154994144454844401005254555111c9ac309c14218590681815042254b4594555155951524994544484595,1),
  (0xa555545449607059515141444511455109410184541816401055214181644945526012552a916495151259405004da451514601004a4545c654529515590741515d60556527450847ae4191e143b4465874944594404446559a4110655a15095,4),
  (0x51a184448ac126510405411659066954841591455055254547545440042196555a509280d5787181159c365005981589515a12250155449146a36559205505550106809d5485a1555455dc175958594040515514055111554556112554852518,1),
  (0x560143511d0007a450425d5440514105746105d821a117488146a55d17421252512a161556516412455558555555614a9101904155004615980980c050459815449156064900d545625155508c5094141455141045805142a50a556554849551,0),
  (0x864600511449512251158428481101154505590585096a11e41745834562688941522581dd5611142546155401828461674584549c415571614061089158155a401551c763b5506415c6146d4545345515011950168415458650730011521187,3),
  (0x4168951976042073339546666c5a45544455554210054b811115555910549105441444a554449814946206456251540570058448691a0515a14d55a66846554c62051940b154855198149041a204754a5555c0a1521305156945241189945156,0),
  (0x5146566975561650541815446158656a5557145818955085864446975591501477044915474152d552655885051550915181592549d5341549200650546990c055418644848594c50549508555518908527096151994008558410590a2052554,0),
  (0x5c561614555005241511a554557559a9954408512c004805048647490290264544584a51154111019111101450415105554a5912452ba66545255695876d25c485011514560759059854551811549845565044144a021515d8549511a4559560,0),
  (0x12575d81905154f58745111182dc95521114951154341d5495954845187562465061116050145845685115497408c058c66e05c654551064901191051812114460515104d4407050451758a555146454142d4b21655505441874894245116095,0),
  (0x51039450c95014a15504186421d91418612185012911a90110a5541656014158594c902a55151504180546114989191c81456448051842009649c8155056042514166551041199066454286545455990d1ca55644c92114454d4575392164954,2),
  (0x204584605552855911ca144b411955785655551545224426466416205565a0515cb941d10159265441a55452d60541279551658d691d91126554051501a50690d5564551595465191626151136546222c95000559d8368151500054594d5159,2),
  (0x441c889055994551200715623159821458065c25145151415825c50194105e41106811551454519556096a5149a8427115509055545ad146d46951a86244199044910569451415650091952145193911018526575406864d9485155095655555,2),
  (0x74109934d4041845456474496d6141645041545164054494550005551456962a09555c574955ed49655821211515494e501954051110447240400959d640154068521055460536581505518646501159458515241446105615b5144544402415,0),
  (0x51011845841050caa561145151d6654082162566d2265149105866459104a44121451554992441518815445101519951549a1126601259114001669485014949520519429537442800592d899455145536525584a6450912049541044194654a,2),
  (0x197598915d915130505440531445244014045d4581d585015524514546555111a55569297c400914046585a404520596559542416e11411261d09d502691220655464595756272960566625485409425116414656dd5951761115394405245,1),
  (0x4519548159411686596140554023060d1a58855644011814877424a4141251c551357414116917656904646465794559113484165750520154401095515c459aa4814544195054d4a05024516945644541505b161100402606e9895515654556,0),
  (0x605662142592865914a94d15515205a35e59165019459415119209254549510429118056441455555655651400a52215dc495524982098c6941455155501146029499410620560559151157141002a045696a4154504495e3181511406901001,0),
  (0x159494425641519414402490265446158240223151766549a5015504551628515854155245004184894414455871c6414545561e50054020694617145585962940825101496545666467180154116569969950c066544a4805d0154115150241,0),
  (0x55a19829985c01156980056090c158691641915514656a6632400575455525515c1919849480d3b951967745922159457005154501655454119555540e720540951551014d554184945141614411166451552958a19451411564304441154119,0),
  (0x60457555212050d24754852895241135a0866a45150455045d01d050440411dd5c09516514d5594155629a551619411056042d582491658400d6446250995d4845d58a45678250804110451d15455864a558689ace1529404444051a1519d91c,1),
  (0x49518446a82865856166565512215a015a5800559153164d05e4614d61941182151450531a241508840c3194154406545084510900204b64566c5450c2186911029d67558404186923954554545045565940474450055401a224550499251449,1),
  (0x4a4655160d144552e891465145440394575994562260556154515146140816d115454d545665980455554568495d955945614531454841a46844751031245655110561595d50554556c1462426361522755a41c0562a9e140514452252211601,0),
  (0xe11856556157585418446444d45540555cc9457104104500c8795545251a442d784558154c1434150165191155c10d125a05b85754068655551194969019685ad615864026d1411114555948c1521597015800100c569691509d451911570840,0),
  (0x549114a1189510551b11586c0a16414a59b945655114964c950508508095b5154114e81554c4246c51a5055d94134519111210645c95064499a5520694256059995245985a0494119025a15a124565814442551046255855905515565875416d,0),
  (0x104154406951515154290514021555b120440419041389546a515006244916511044511b4145016540644418841454451145a518534010548512155ca64219a11591561a129004d6045568416040151548444555445424925559650058425d51,0),
  (0x15171690905190a0494541914a151581cd544564145451919191602066a65805515d4241165106be255616605155225324295544905540091130515d89c61221614185564510454944955a4205519a194451058199565aa53150441616908041,0),
  (0x25065a2641849964a094209585354a5851555540410458055d5515549a15610a0561554055049465194c6105450155c50554908856521d66251265a159695905d4551417a5145d12456155412194561945d445a691519566010154748b09a414,1),
  (0x479120525055ba65665c500270721965221259459505941191205145266950645555161f550615890508240494e265506b45562555a2d95a552164056c54554490101458d009d25058d64828558b557944e48954441557510515414e45c90d52,1),
  (0xa0582401652d580150d9445501942154595651502d055054514041091705545104c255114075655c1d1541551445450241a24db6700464541412e595405552988851c5611481596554d21d549062445521604545865d60d41155141466915904,1),
  (0x11175619e1650519985165966179110254584a14e415256519616e16a455154229045054e16562e551554a58c6551d011049114d80001410595584516965a19166448527011253511505105124802ada16451480455d50570545190545554544,0),
  (0x55b54861911025a101614169540119467842864014d16165264a5958545011581560204414748551119484d3414609098855044c0565d1465253295b10c0110456211159545059565a051854299119514515c99811a81821c261590655a14da4,0),
  (0x896448101957845911165844000155441153050555c41c801990aa515990985195849040154465404514018114598597e1550415058129516a4545260125c51154251a564050759594185034114891144064506215961d1d6545970985908942,0),
  (0x48a065090611015484114511404056449155659d0053144604501496577a80515154244406a55a0e71544211e5da6185155150824505145415691959041969445534b895594a6154600d1c11554984154196557295936540115a485441615459,0),
  (0x45150856446578854001040451551511185104911557508914055190815595952d15cc31060155115c4059569156545275505e39455581418145100c65945605585842114e45251194d51015a012545555276521645521961d5c008910205551,1),
  (0x5d1554605555518505849540655959612141510100561654911789121814820115214959a0a45950445d5865425021d44d00417513510525465e456545445155459e1b002651544501189401245214a59211414555004952854519d2450c5dba,1),
  (0x59004958068301c57926105575112054144e4451414822052510544b06821146458d1488442051194120169024ca01a5151162894161545a1665251401554695565955914a5506005025b44ea511257590d50900566428421b10450608081555,0),
  (0x46550005559548854141954082015544179a555d49110054586525544550501051848400655195b44d155149c441d5115196584444a60515555614151565110924dd255531558751841151c2011914169651456178440710745198454e955495,1),
  (0x4054982c55111544805c5005401911952544518a8d1006d5554914564208521a442105b7015605d0417555dc959895526455445314456598d2454846515464805554541562656d111511411111444655d09050459331a5254594e82559150228,1),
  (0x41192d9400622490145658214955625044054545860540548406504990552555910a208855116411165561e155181d06d028545095566511805275344441092469154570a4451406d0419552491925540069a9424846498416c4152496450045,2),
  (0x90050049140145d409295e019621266025064694d644144511041625bf545b10865601096d521855156515951550615504b514d11155955412e505105c1494524551141554154096546c644842545471202495513a6c5c18214a86455555549d,1),
  (0x4956255459520465588435954d1d44529051550a5586804520016476565916425600654668424165962601850d51818185b588280058555748121642128514971d1451975540514640501b112151114511416455041642750574440451a50851,1),
  (0x25051857057c4d4259504650511551101815576d14421691555114491a5509a601d8856a1a1042464675005959049454266445052558059928120469455151089890557586c155a559412855a55610051650605210d54159a91155656941655a,0),
  (0x85914159955828105d0500d86569145e25665255892454440545614554594159ab51481665054615560164409575908496566655214461121046615416114169448116219484554151526d4d963596c042549585111d54575157301680065356,0),
  (0x176105219166455656929245965005155c513460405545c501565856456551521555169156ad89945590855440548245515014847550991555d45496a1589269924010411148105955411c441040716555605555425591981121406060257519,0),
  (0x44d78410400104041605945d1984a434a18545545514f0510a1925915571510a515e14d0515426105d54152466714941580556211025c5d44459d84015c85421578181645112050a855051d451570159548615455545554419464511407809e6,0),
  (0x9952982965171a00555404456349528695114e66454f1f55442600922161150555654461451551514a4089695601215412811d50582515074048616549d404e94015439121656054595040844960d4241415111b028044511485054115554155,1),
  (0x1940051245587535056544196c555444904553961311565959515610a65a84724214897145385a10456d44647909549646851a8009110594a95a15055c5109d614b980d541150615000a02456b4455946101d17087854285099404a451456500,0),
  (0x7591025150515541156161255c41556175025559254a54514545810147192881555d544155594a4565169366554584501588554244900584d20559a8c212186425215555051040a541d51180541ea586155594479541611888421420651b5598,1),
  (0x815511d5491241457054468241045275021d05104465155050066c155881420145559c9556651d94663115a5144341606a1951d056549111326651129345510a149d1450441941041148221105815406146541474445685584a512454165256,0),
  (0x2511595554561054155358540417d1089456714c00412616590541509254410165161456b19414c01168954555591454115545048144905421015a0415110964115015145804411557d269c5a514015151550dc6c06869796145050501c41254,0),
  (0x4484569a420510695951566a411c1125162442106050b5a91201971751767690545566455515a5160194555d040145400994055165581a42005976000855574b984442465169107519121a4250451048406151975b97559b575583055418d675,0),
  (0x16616e101489165d750332472005559545551445508459741c5599114420049754920091411259680864181585058490501a2d145a962e45642025681949744514740650141465964149544595845009751545411455051541061458a9445659,1),
  (0x56099255111168249c2449b5755d59042141569115c4a49a1485d1544109556054905569d454152e49555c42075a184995754405b65135552545821c248009515554ec6053441d1455d5510149825c19a19156199cd555114745511911471996,1),
  (0x4e595001b556000a45811d01659099451555552541dc94495874565506555d9495540416d9546c114191454545a440401115580515202014905092590425044d4700a9540541720a564525505549606545417470191556441541213145416444,1),
  (0x4a54a52054564194591014425469a645801521640072186465501552a83505162aa542105a1555811042941259458252a64850198456dc1854601205600568551556b558d98457595554a1425169230931068a729502d466054176a516445d45,1),
  (0x64155523685916445349855408051081454d857451115524150704791b240282416646d50aa540515d404906b56450075445628104167855440705485404395c45415661665a16404155012a554404259045581d15624414541582449559556,0),
  (0x415190551950314655495261531c065a2956a5d116155009592b59b69e55084456a15319414546d805513546517880580155060125010505855051065d415090e41155d210654554524140712d4944a3941151b615055c515449120454421000,0),
  (0x55355a11d159040880504059494d699191805241a9d01b93515266055515594591550269c84104055515180440059f5c52150559215606c2480098a91555a5510145194ad55c40552540941215409a0dc04a6580424457459401552114805455,0),
  (0x845dd985422566555b509244509451a2561404d6d525b464904506194996475541a5581915e246a05917725d25940a51804418159655065145984114411559a1899169c075410492056154c15715d11501551559532870a68555454dc4152140,0),
  (0x48020161c40d204949441094545150151545581415149615856521454215912849805611504954da0a5455104450a600402250122455b2598556d144958956254141146425945025622455918495920460611545051e51117975515085514615,1),
  (0x96066125411b914005585e1e01911214542c688041a5569560560ca459a45212575959556695254904d59590044912195590924455210d16507707970584511a5628441444a5710409d4152469855104d1131c600410614a1aa4155466974580,0),
  (0xa49155184e555226953a0406114d1940c36145080516555a2495424552549840556d5419fe44585405a05428461811549555180111815191a4d452501855505244847b7ae17c4501911545885d927689d41614185644466460195015a01a8554,2),
  (0x10014119566194151559265529542555500155119140100442595046d71800214554554152298a04c557664850510e44004c50950521604311085d41250618450553961165516322516054a146607912c522140e455565700561050055948451,2),
  (0x554514104352a4611115422115999100504090b4550196154125185a4952a0d4152595b54401490315455b42c6576905149525041595d9141146a55fd55049a252496546090125454944655548140699547155544542950486d9a55a96581015,0),
  (0x15119454015005146855058946114595c15036292001854155b71a9100155251144a064954558455121540554015444151585360618806756485d050a149484681946555479562766418715622555444142950c18546470481552a1269251545,0),
  (0x64a946450351600254654f756905592435094459845544514b5a5569161111214404819401942153259b629519050455805695610445d159682168595465465499a2505011498552955d819467a08a44158052814a94109015651358515045a8,2),
  (0x45050d419863542152a54189655452545a54902595451515145514555455514519408985108515144aa1544c4261e8445904a5a49554484d5790c4015151195535d914595417525041545151064988055145c5a545611131a882d55516156092,0),
  (0x21404a510196a552510484745ea409915a570590598605945280754190488151c90890b1180550196201d9866102161455611468c74d64545505a5352050511410211455558478144441851251b5914640906969498590655545040455854554,1),
  (0x6d661415954281e0537915655584420291445a0c45d605155962141c485054855224993ada1d960094805554191555541115185559665448001559600360d4594580944259540518057601011911811a5410451411676c855109a6114311610a,0),
  (0x7c44cc558a451a69550830155309405a04529545514954a450650524483455574074111951e455e557444541a4161455561211164551114908190a991110545005a204569410601820a0d143400405b539255945605658513550535596152404,1),
  (0x7c7045417251945a519247256585944d150871596163182c11145404a64360044424556a1940105e004140905d135e411619184451a2554a571d4659155664220b50960416850450d425298459810012576944691146550604d5151150965216,0),
  (0x91a5814a9bc0914541625545122941104645c116010941190265520400015147010444914555e46071989d80095101551554593515545519c8056c409654366ac5920411406556054985145504151554a04545905050917541534410541054a5,0),
  (0x8208146126104565564155885115291959440115665a981b15538955aa54554025148911c524104d94009450189d54544008906165495700415510465324500229531856517551840914451cd4400485b9595022646611125455294289705545,0),
  (0x7e041157664464516595af26547190516554d62549556649a0515906554155550044564860805dc80110264914586654455141546a845506474459553065474a55506204419192411525d525144155480559657056a485885481114050003606,1),
  (0x445049151514540505995a54954114455c95966544362555a14455525515185545744d484551335314155da0520150a69444441495da526e0504c4655444111725201556581054116e5155457526141844501605547814a0553510594542a816,2),
  (0x526565ea55445545055615a6a595045551554ba590410415920748455596da5611446150081686454556044d5515154891021432805561b4d6109116552154558809815a54254c4994841454415b951401690565104859115540446204156144,0),
  (0x506414054452962645550594446465a15155115915056152955551855155595314140548840a30056852409856151655a16494d02593908154944cd51554054840446d5454911964548555d49118632549046155a24921510915855541446184,0),
  (0x5d4a2056511584521615559a91441445055662854a5411594c52851999548949d45561558441c230350a45c175512491667e14521b0244450415d4d6541552109625156546684154500052e549c5044445442525150551953047545077414520,0),
  (0x81542a58115575440525986055c0445295544195416254c910a440511152015850221041281446505010341814f25045e8555214455547515614405516a591459912240458502494554642145014506016d15454560941594554515124049551,1),
  (0x115087413531109912859541551661c5595464446450b01131521555542001550508048b546473e95b95451508015a1559427152528a1485069142511f690107e90455801546a4647553c5054405010645794502d911a0565554500555411165,0),
  (0x342908542895957a405611504699424414255154032455014500d5811456654511515d4021655115a66205451441017054457211a06155015661619414847505150154405b260016814914c155149565f26414153c5550858568224536945115,0),
  (0x75445581248514a351445451145619140604655064100d56a445b50d0d556355551c516655460151844454889242b0572118095514051055154556246110244940802951456991564205014046219159650456155444985e922853557158c21a,0),
  (0x9058511c81004410514a1455134406a951001444693945a52944fb511511231550940451154d55145581d01266815a054550e2648144800555457249055955907155d25645572445010506c74651355055255951b4125840060410041054ed94,0),
  (0x128404519552105115550654a15a5591452f4a4b15540911545551851f51541042881156465598443515101959044a95554159585a29615550900a885585974544575515505844040594164755261511649514049d505011900c491144040965,0),
  (0x48550465458152454291c451590e42646552a546059489595859045215904049451115614652509c08a21151d94c68407414559045c0975a996414609254954495551659590472107758474401404c4446451250155464824551e52055164864,1),
  (0x55458a114515568a6954811915549545456142e54518961a39154516512855564a146515dd0ae151251191405c5191794965240256456415145559555540450556650554885241509670141059a5411ba96014475462151d9168550805761518,0),
  (0x9d51045b70651146550671946e401d45946212154621716254656a565658045555d1c14292941541655e51566115a5094551f56149106444495507514e4027551492a0065184402415205034005551915125444023672158e14551143994d650,0),
  (0x14315451285515114495315d845266565106e607499551155554a65d354c4441b150815561655a19905029808645542822d71a15b7214a521414465a102541045402514505c4151584512645521218156a551c50284562d1140441956a413516,1),
  (0x9a312011b68a45591846551e241010a620551142650655661014a281515969d54554255451506221567566464451819415652915a55d404961599043156d6514124988141425555940551d552112500911200912153565496619049404410e48,0),
  (0x4514554a9b541055d57c530185545457451965c968a8d166614561369a2954067514244944d1510946515d6641605109590113651822554454490194161040615926110019415084a60044a9459591604158560954619e18d20564bd19411111,0),
  (0x8491118450514545555404605405c6440554469835456554676555556606111115c8465042560253642055e4221954559255054950114112151085515991164519b96d461d70055499130695801a9154505554616106c159010001170e063115,0),
  (0x58518246511454481051159654554115599410561498895980515a24004b6601409e45551556510419559146902643129514296a414548410071581945819d01da1581810d745054639505c649909449684410545501955520495500d4416958,1),
  (0x604259655156a290504d05105104455581001449251155c418235007846514c252664514466165518605481aa64499532d0580054194551a1d0e05e455054965441115151215055e50125469050121526550c09444940098d990999095002525,0),
  (0x94460d985594c535964598518700c42e4585501d645884195111081451041584a40654c13595015c11190101964048061514215425505519458101445515254661195751417461622251a7661551840651445142d2d1a150c216569513061256,1),
  (0x4e104b2608444152041e10144084151a545215540409510004169058011b490590641d5355c542189744648694450111a545545b5105452510410581267012141550b59440d59501755a96251109b15f8679454551465255185913550217556,0),
  (0x90ada50549522815116516248552410a160d11915811a4400a6569056164903192601d091550054655445a4500a91405615454115d24556045150051164a49605375650509155184912544401625171d18c91e58915190491500151144854455,0),
  (0x4504555550655961158074556a9949565335104541464648616c18c4511a1054095c5141a540d8415b444024649dd5058154a0615b16534115544572573171074a664469111594ca506555886455156185401851119519591954148040856920,0),
  (0x15655c520105d43144501656665a55a914509556559550551861519110531265005a856445654098135564455496b550151548481657065950a5458868a51555814555150517515c96f525d189542405555d010455311cd85814529248510512,0),
  (0x5544a74950541546569095d465065254415616556d242428415568614355508595988416a55268445e8195515411350510951914115645846444150541961575401515500062251686552565415541959046045e455155d101d41251d5240119,1),
  (0x65512d851434208050141524450b85444554904160042912c61b55555451580509d544871f682655594951536d519ec9550416859ba0161065509448945424594d5509105469815652855e156aa44504459a5902441815454525164154764115,2),
  (0x46001a012514c550d42255818d054544544c1145704d46815664951d89518150a1683516241d56658459b5554551846505250d12810f41a4051be1255505ec0525584146142598485561662164546148651454011141054154157444e919501d,0),
  (0x61445dc06442a45951c9052215595145130815494115552746484499405061632805152699453741854611565914046165000057458859552016564451552564014524082547005418194611142050511505531811d551545704a50244990401,1),
  (0x5164162350e551505548012495554459976094515104051385055226481255a02564608165e052d8256042505446a22a541447155115554655645940635911a0654268456601020b44601140185581540e5901411169041452864050d0485511,0),
  (0x6551556444015510185911501f4169180f5514181216794364a0455d558556164d514944d4665915111c48614155145054884574911011453459155508088572915410801151155194d6800953c555575458583045669059a054446104158514,1),
  (0xb6185515105d1186484176196915105405454437251404180541166b453416068411112a0099810055e55664146714a252750559549444b456505156255452555d1fa15411e5901958484566046a15056735418576222540d129495045545319,0),
  (0x69059545254984654506d5745c0a9409d51711945b5405486d5145a450555518554154635275492d4418591589507056c55515166155a5415104598141505150191515a0606144e015261d519514857494559c641d450606a694105c84514451,0),
  (0x51055590105759c65900564155550c254045509406354688064741626556413325545554492e516954555404755446591143685165844139645819009555000e114060544914005520914660814137a681051e0511019a565a55495114378155,0),
  (0x559549461480870106545155425700544165590551962414414156d102545455418696824c01495542581359150545351458595e2c74a115065061399544261502104414441a411515401923450155453501546506a26356954d935916865558,1),
  (0x409515d31611565054740065495244535c5b15514557d4076515d51d060245464991110102965a414161123496a85500706182111401c181411550e8415c49151514518910254954554a2181a95511541545b1055b5014542055654958509191,2),
  (0x6a445157549585059715851445955d509169516355560991184555478614515466d896e1144525166655b1484a8e142a10011453595519018569221585460a5171513095a43205d19541a0018655445144151059598515059011409409550429,0),
  (0x224151055452451545059461f6c4944507405559d44d660155058845286010a6a5c30531155e55b19115150165144044b657d01417048164942121e14545d41057a214b94455511550911556206560a5551d1d541245996c805b188455111935,2),
  (0x15545445515559414551b1c921214545954d0921615425844540511465415429240508449595124e110251ad515451d51165264860214566541854512154a8550119145456582954d959555590015d5521665455645415550f6a44d1b585d45,0),
  (0x159c14144605056580451a5995201d45654598164465b265d4041598e259678c12794529504945152512115515254a12455150414a54026586350501255449145695b15a5058501240661c05a42457410965c444951504818a4a636401214578,0),
  (0x54530155164415557515c046a1555945a615999454944149c41811a5615116582151ac215157590451445260e555545f441019105414555544595814576559754091911120556111104754818a55051266541155505311a84408005110191d51,1),
  (0x5475511526146414605151510d51015291515d05d2510285115855850051544534510656589551952565516594481d519c6154850d41500543905759c0014a8555a201043509a0411a9695054255015461892281054691145555455499145125,0),
  (0x5845581a54750c9040515ed218852227647415455105e94420544225455445161145699559507048d441493089101c61402e15755004175116400a98029d1065817541455045551491059a649011925957549518d9451158019195849952455c,1),
  (0x54145190244504235599714144104e1705d5b452652d5724a522559815954682e1095559e5251650651651506156150014909162484a411055951541054141516515941565441616404941695634a1555451914250150f590855880505964725,2),
  (0x8d1a0924051a8841150402362a71420122106404551544601c61559145082488440515a4c55a0115074655998525062600904021585644a5a453554549105591150d55a8751d544a546151698864a0409005a54b615101952042091410555541,0),
  (0xa1274454444a544961555518006808191905512141d14491401541651100544ac54547140466445720561954654450652542099558542024921985a1513a540910144a0069140146664415504412444025194154661355d98355d41561494685,1),
  (0xc461309445004714a298549d141450459a91151052518a51511d16214056158a065104123460b4945c1a646416156ad53160002590519585545282544515548601d645a5139f1901911c455d4400c55ad4109511584102184306915554c19654,0),
  (0x9045154995866545450b85054575561444e4655615091175500441151556882055d6507d3a1114906446157044471d91d9555660424450555194245129564251110519534941616555026a59011141151a085c40856544464105554499599560,1),
  (0x5601952510185242550afe43bb941657511905565036b6654184e46664811565040065154d4820965154c0d6910015d55250458454151188556498606215755a4661019155555640419521950915558464044749501446994d1e057811555696,0),
  (0x5586145410e5036490601d6a5451490c5455545065514655915601517988450195455526904650428411a62a4164825881015a945156642151a07657915551544611440494a1061956145894011529944508a850527600594295987525a56590,0),
  (0x483199e6547d5686505e1154545495a1115a45921642114555079557d64595592e5625446415549052105420d0454e118957841119485a51c166349511e41020591584c99159055445255411151141185515444541548169510161d25d574601,0),
  (0x44415d1240044199454445a105218094c4444464a6961d554844613456555d1d645182255980845456456a01640594806451a155542826412a1006055544442c9985d42141541603454554545940862515090544590a552a17944559155445b6,0),
  (0x955512f102455416551815590115176544d4614555941d459a845444581cd644406d191514405456175a56e1250966547141055531021451511455094541544995585a45585465559155098055a629651591464025115244c455146105441555,1),
  (0x45756545484554051461652d49114055805a691751258521010249114104500605505520915851040c5215515408184969910451595186e15496d59410050b959014564195115600654041a611542e105119554c504181541545465a11315195,0),
  (0xa405005512564415550175150654060406959019414656005a44954495e12165809a10d35240445d665951044991d41a2020a1444414d811910178410545441555365480925114161041515519ad81468554611590655c9509169361e3a5c565,0),
  (0x110955815404105406045415162615955445055441335546015451464b59052508d15585355141505544d75204551518015888a2e40e0845569b815057914451954d05280269a18251588642884da11c506e3da46141b114419895156414400,1),
  (0xa559925894d65166455549539154501410ea1815497384594d75665106911545751852c52559854565564019582a1484016140551555715441d01429d555090cc954590299d597a1544055501434911503505548b9965045d0c68a5d24180511,0),
  (0xd54511401412015501099a041086495489a405019993115415219245867151156015dd54650a2554111455d5556555144144194154408591654981750404166567541529015014407610a6576044144464165140778514150129541000555544,0),
  (0x5445051215156354545815773995e24d4c169511256855944051045150911501981164641151e405156ba16d5815595050008449411490194d55550555499c6145841565185168515509988050055956651549c5619954544895d2515b121845,2),
  (0x549488085559d9a6e115405d054551009151149506405501245181954554658668c45514cee05955015c0590105559566c85096d56871490a45c11541289955764505004a4910846522550a35d9895749510051644511112799445557c55051a,0),
  (0x41455b556111665459064694d455564695995557544b651b5452644061452140065495164402110055647114154190905116409104951741642c4004d581104905560d169115a0c110091109045415521019548811a41810266451555868422,1),
  (0x514565551a4155015891165559624465a55a54cf49553104020255019714141501549e5455554011504c09515160004194644145450872a4655604064485142044a69565627416405456551594a9110590165a6e144650137051a96067549452,0),
  (0x444504a1241554d514215151010015541105a405249240150044a2559445a9808a5505451b0445456054545d390098159580407586e618561410705966195517606764411900138046b566508545006a60769a041045590145944519c854565,0),
  (0x14955002d4416563d9441515fa8671548591215d5940984149545d015542501c8019540096452445715005905229817457f466d51a12d624a00514565544521502169159542517524805955028002054e434d541111615615d511453c8091540,0),
  (0x11508590991d54154505db09114541e069555544615a5260585506014501125852d5404955968548491ba555140024b5175c574940556102505551a59545c9056069548425992516588151949151d44274662164411c25115610412651544589,0),
  (0x8a00065105446449d952154431140191f55598d555525c56705218918544751461c7a94510155546451d5215a9518c6095e74101544804106157b54506d74485549951a411081a95454c200405205561144594149541b9549441560655850911,0),
  (0x5040050544055051594942245250d944141505594510455516a55166194656645e016156262144814880169406954451505049508853501645158455514110c5191d54e6465401545511044dd66842515188155cd65258561786c61561545844,0),
  (0x41d564641401251004758855c05a0890ad21502582145104154555846055971742919452554594354856804a4455c120540551d66902555404054966155654040555194831596249515458109180915c959099544515515584569bd542c54855,1),
  (0x4c4055915450404a42295c5210b5416191a50546455115144a57d6644565150011511464c98b052d0568e504155165dd41944811525b9952516100014155a1594105a40157946599a60205945551155506414523196555447154410959665856,1),
  (0x16545645e4913559745644005504400199b59099555b25854504523296642161659045e508575049160964d1659a50015151104640450115a459155952918a495149c449451411161194509271147d5502407585081885195415149825745454,2),
  (0x40c32574551a122430154415d4f565460d598700906941940a54c35a4095686810d440959644855041a5581490140405e25116955441900001d14185915a050645a655662954402055195542454549461401917574652a556002485515141554,1),
  (0x8658051905095476895416915089346855524595954651050450e54c955a59191556118671ad155485659416601540466204540c500046a9924a7584451317050406c5555c510152094524500516559565454194410310151154091544506585,0),
  (0x14255745194115110a506881216a469456550114504195a12144644711956069554104d1566165914605441512145509408591501560519514822c1555194569166114455514565524d00951110c1914a42605451474001500c60a49d1895845,0),
  (0xc14028545d5e511a19050ed0515509050055541746112110511415925448055564412444d15111746525722024010e916954210a01593545455455525055111790951955400111390558804284055255046504556510561015c5a05551c54490,0),
  (0x6d5f7155105180444d54a511825624148509d557521355a55f4448454905410665289b22152492559064594559442261520155158005456142541509755a1145919950544551155511391c01155600401442214a556520a2951c535560455042,1),
  (0x2a0546944084154545455c576674290478099656424005595858505191750a9c94611065550859825331874501545580846405650590541c748a141044a840a69158554444985514276456505599110015252465541545511565911500552492,0),
  (0x40465190531669056de1a5141435181558550c11215054251a44814858804865658012515005594d1143640a5255125084819510949c1100518959d540494d5462548952450a9145d10425501101680416910450948209948400564465691151,0),
  (0x18b06491055054440500666c56955061c083189441759515284508488575150589b995471040424505485219556685096120151005655625515600610069110980444125511655454207405462545165212256801a115d515424169821527598,0),
  (0x18415840a0155015d41a5505615141008564565c43559502971455044805c4351812111419099155558b59555559044585c812495559d5425a1755501c99885c5046558119656554514555054515a11142551d155830144516d910280584151,1),
  (0x211896506c81005814549199040415b605451551510134904565744141589541645528601881115146515682141784156198d95551110a015542966a53d415405461855450155415045511959014554050525650559804514949811101415559,0),
  (0xed898895902b0415d565150a180551141d51955d1601462aa20090651458541458955105a0366353140859950159144650455816496a1085554655a1631759114605241a44929055442500255400165046015b75557455814415684a25144854,0),
  (0x4156545459451642565c66516811864914643d14559151125955512463481408a005242c5841684a14401114004156545429555455440545485096551a4715a1546915291c19c186519155502455510546951a1145154029585955955161a105,0),
  (0x79911141152611e711114844409859541595249865159229a548261234515110c36064102284d15095554869d4921525158602456594514545251565001410452a54466580b60120404d60e46a04c2114810a055494851c441999155b42b0544,1),
  (0x92955190005614145c1c55445584556115491155264090190f8001585015151d250230485055555b88ca451619121105691444d6a4410501820444961525520929565021525684515102801a44550a5108708181e15085105c55048152598483,0),
  (0x105565c54459558591d558505415010565610856058211505014517542519850153665628a4518051148840c5594255614901414246474554548555992555105541614544416f0d454062658411159c4162d145d59106d1aa14560554019d964,0),
  (0x201464608102455141110915509400425618a4505424548955045502449d50a55155d84558552dc51c9442161dc04485046011591675a34561924945105195562105459a1806118a114090195170111555552110111d144d2670e109a1946624,0),
  (0x4599121141155185961ab215411054955575094418464651101526405a50414560651415a645490015143d054174a1d5511371645a69a456856215040158455659554051454406154aa1144092125449341512d154189554551255c06c659441,0),
  (0x144099965404804447a55644d564204041151412246544411560455550510526401154261559161445544930087411655582555614c514406c5125115455459640c0e8591414521669654641205905282d418d48591d41041451d4a95a12551a,0),
  (0x5051405c5100b4751495644556200b446145544151580d5241169754653645891118d612142991926064014456654545350653530459518440189924615114c6620105dc905184914066015220556a56976555f4a55525d544405198346e6105,0),
  (0x46444444500dd74c51857d5461052905542950a11407997049664556957582070159d4855a501458617555145449511455056e955b4595a2416d507851454a1051851540645676d5436927510419441154602465965555428465318618061919,0),
  (0x5570a05518961114306608945454665442700a5501106118185150b1145055192110180465584455219569806419896c42141a60544c635115915152956914626191cb56645528164125851414168c455440525ad3811f55054246095480489,1),
  (0x45d915a986155a1004645b84611546719155215855915410490445915194954545550467155199e46855600915a155d495a85144150510455a011450695846512555585840140255519504964554965025104f5415664985551950e2194a0485,0),
  (0x55425554d56e0541519d5dd2545954460755689c49770d5146517875318040454245e5a9815554245b679455553545055a505551c4609141518311583530911215651785458509146a40258955046584582541a552004516b00d311546355d48,1),
  (0x444245d15141716d5415650658110054951212464452465081928462450150446900554050544576540156c68411540068094a25551442955551294461416204416944c5054552140895050556706510485501505549511769094461092d4340,1),
  (0x540955450a14241064151a0555501199909088d52604044c415d5214155901021454a4a8500a0440851516594449445646451148699504625555604444c0a105591945c4101545518845641609119914406651a0455526105441758844a2b658,0),
  (0x7855e5c59104906954451050524514265412449f55455205922644505050155550515450055905992764a68454180505295146796515098444160506555106519097006509a54551108494683753180141815185050111155815445e55115744,0),
  (0x3505101561242011415655511448550444151458766511149d5689044511111984110cf55a440095e2151409551c3545465720a15544604004911065404650a4416505c01605964552415384641455915555050545455f5525795a155856150,1),
  (0x1154400950c60566610257500559890559110011560d55500969659155141a55658a511d45144944155c68d99a2468568905c4562214591054184541455189011918444d9aa644544545505486645b499499436a551599955295014391a7612d,0),
  (0x184969100165052945555649480014064a4641a4235408581089125906c5235815957a964d5056159440529140614108444119804445155541d5a155755156557450c2011404141120558555064c0541521906400415c4556190915414455455,1),
  (0x1a75319120291455505504591c45148584055610916452155412916050d68454440d85544065412615941401125241a6541045a0502151541095d48a8172e45554805f05556c4591a212ac6851432155a1199e55511046d965321a448410544,0),
  (0x455411592114924a31551506254a412405004950465118985544158561d41185015953554a05345114554481d827529a65a52146189a17c4514015193715041456115444c544423508409624315544256450929454511c5c45845491254c0454,0),
  (0x5e1604655111049904840055c4666290a5504151129c4670506112459a415002d624564891111341ad11145c5510245445684572160259384609514061450244495124a8018115a5d581817c119151505855744765656695541654559460a999,0),
  (0x581d1904c99454e4954145514520932554858545a6500448491015918425155856156412d10554141d554058165995953314460431995160844545251415846641649914851411a441515466465558505154641010461d95da49646975111425,0),
  (0x95e5541452545a89815040140654199941c06941696405560484459444d44908544a0d4655810456775854592165594505c415957061115195955052a21522120005144599515552134417911999155ae5221916b445d541158425d555441923,0),
  (0x44140248566926950805849d01505505445a485545895a154804f0641543154410190582415414255829158e44502e42156655c1004590544455504505575205858545796016661a94141542015565541154515464254474a545455c05185590,1),
  (0x2985521541409510d107b55e519611112a41854c1410d55160c75c150985ab46629265141548a441126a498d5b75040414182040a205465574556447019485015504459511420814953029090811645d6d9576a5916044924454211519549115,0),
  (0x484164111544449015014215b09635911214894444445010c144192920e25690446911557b4525917d4c5496441354171a612a1489500652ab61910991554562644d6c4a9485e9619028818589444d0499153d31354a40415059951615505407,0),
  (0x10060159405145645d12135516502a0554081554465586054054052128581699c50640011664065455424055545085640906501354599158041015115548145316000944660102478497a154546662d0047158544565155459a5097555584538,0),
  (0x645dab1405559a71641d106a754545404509312586116556541110d42104150515051568804451802555458445115619215b514c0841010135525154412815140281051550904310111956094155062844511551548584055a46499045154449,1),
  (0x4161064451550815650a64669a992048798672d55505511451186018695044550515054501412013c4457c961450234450158155951525051d45645441695695d11055555415150826021510816a255064452157111241191553140411e12013,0),
  (0x4735518601551c04151441605108572805541405124416002074555086556054924154105984456001501d025e54a0956050861044f055551132b2205545a142d128c80454d15414840121455557514704495a05d755461551231151459535,1),
  (0x87191561003094525045d514c859410404554179495660885c44464410fd510554104019f407e405252465269155446151444dd510840555a118454544170605518556101180045441d084446501182415850471152159651441616145b1891d,0),
  (0x720b25140451d5911a94664a5845406044154754458155565436159a642159c454208215854920055602b5100406552451165412799682445751855607111519402449a554175650798c6564091494e924146555920015514845502251119c14,1),
  (0x4425596441451041915d7441294da4c49056174520542564952394502559410d0b6604155a21a45415545958415514d12415b99920512116549d41540111d4575431184842855991649854458415055511056144a452443151889494655a8611,1),
  (0x142e50101451651195125544cbb6116150140456440144a45658db058011501ea5555151455104181114212454854021015044c555412541c9161944151115541049455117814021a50425595872116566555c190484295908235118c4595ca3,0),
  (0xe410555215060514b154455021a74996134204440550526951802109584575144804114644169051a62414025759a11555d05719894942d96444952505c258a4506d55118515415510509557146605046991c055158169115858454645015191,0),
  (0x950451458564555e165114044480441841495795515495851a2612505201605441515154656184096915e51111152645794655346845629689475491482550914a484959450655551492048d654555038a6f444456c54406454594290285821,0),
  (0x5205058175837852015114698921785541911d59d581444105364a551544509c164411606555154015a103559150a6065342f655565555156900665191044192561560590616508611459410825d1498c1915008545d5595491544501581196d,0),
  (0x1348600158555141059aa65521001046106a1751511243994049995151056158595214140715859042860559599d61069945400a4149459588021c95a66449900251518301091552850114d6459445114455501255505511547711905a86da19,0),
  (0x54a658469b015244556544154944655140d511589461a9a05444502765195535a165145574055095115914046e4492005515581858d48159c650605459704d511de054a472a446d191a15015941518410154604056145600181a616110519545,0),
  (0x1041d199041848759456104558124447547454520199918519186916214b0dd4515555944a052814915a440dd5068545765555564134675450aa14598a199310c580461521044ad665599508494540d150d010d45521651649544c10114e1595,2),
  (0x45696a1561535025831115a0165945105444506419b14554c9180c5850238154c019c628a35762430e0145044960c5605c55182565046764144450044065211a056b24d414121445f449505401d0615945d0c976900065118445511014655194,1),
  (0x112522508054e91414055552140591615144795945405520c95144542519454b014450551059008459d558095010a1c415156210a42010951a5611160541184821165e52444100545401458c07550014aa064505165164005839594581415514,0),
  (0x5418411414a040d647194915160546151114490805d40570601611699509744006d0454162401515541025014d45651054675680d458540d481266410554795545955019451457c45511a191413425b415742411052953865515511441052111,0),
  (0x54b4a49845245d20c545d1949505144256514004990051206539451241d56100607151154054165559496191154501917805518a82118455500425461165165105440c1a1a10196555525190180155411601114531455a105040854859c91485,0),
  (0xd191855ca0804409647955749b7854445885a5a2105614515056505447859445055a5f516f7644484145904405a4a53511691045056524152480685446450854199501401155518180511537559104092ad564425090a0c552570016800405,1),
  (0x8c54004501515458554a1555615462550d299515652516502a4051141a55018104541419130408d8a7187a55221551196882a5001455e95545c19af01495581a75505556154a5a65546565685425542110552681444145d7660554671455041,0),
  (0x5515019610559540552751905145656062145451051955511944445060551474801419946446515701124115aa1580540651472a005294c55595496544541c10844151464585165594102405e5459501951145195b2010199546474954d9c5d6,0),
  (0x14d11491950515204254455868015cf0161557453511154d1439651589854105259615122220d151e156251465609155444553119596a5443582654915399401558d625d411551051651614399952086501a5541c48068a56a18555910055905,0),
  (0x755100558166405db584554561615101100955d5554758d485595a5564e8110855551a6111084904506505d82015192755c51425615952411a51512605441506195da21902311155549544959019d91d248e9592d4855146860a5925544d1c96,0),
  (0x151555598455050d48259160a2e7044556544050a5d047142898110526661241a105d459154a154d4541415776a51d16016ad14116144e4855225b26565300190158455d45510855505044555355921868595059145115120395455c5a75558,1),
  (0x4456325a1850505dd52111511000555199519941061596345215a35519699519555980440a51040455100224569261818995841401951442827945119444a4544044a1652c0446b7555852590255545264555710146854155515c4c005411245,0),
  (0x44152554d6155e1548a24d615609981a54162454564384652591544555e01545845a14551966a551594485454d5565e457c191814514450d505670941d5546a521945042a848909965651101514546011554625745020051505172180225448,2),
  (0x29550519d44214110183e69161595115a21655962411410501161daca91981055410225502565956047411661545e15917154194945ba590465594451144151185145e040551154888c5055056c4805158500546c515b6959156554d4d119474,0),
  (0x2109500765d168290450465152849a01546545495d7555501504610584951181041411402488371550040919042845914891a69726555995505425458905556c9558a104546a9cc1490965850504a599485c4a191b6145158109045015555125,0),
  (0x4259a4a4151158004056955491a1144754551542554095581810594205ca5859584444050140155461555585016621510a56525151b5417750517450421015a13454555c450455080555452060140004014515510d6a1551674d52145d749d10,0),
  (0x41551544614641190446c5394a555992519945445444151156049565515405955a2969551965546501405655658414d6444c145405074641454113b86557764440445165154456556956611060505315804555301010095a9d5051de45806d61,1),
  (0x514458d58845110145454146904a1159a05510760455b505401905351115445199014245b8b0254d056d515559514455d15706c106007502664154c86044a4515524565560567091414645140d50f056159449427c469d61341556589502541,0),
  (0x853456119515647210214495558234119451a404517116610e258668b55097425111e5a451545456556d8619495551e911954551545d551691550d517665656858316492514656c55550944011045494560c9116050609545411d42104916964,0),
  (0x22561451401f5191211e65645960947628160767440e40611555455069625014065805513619106555014400d55d1045aa54c995e5909454121015516941155a5532511c92259405440464e150901a4441166141a526691511151042692a5804,1),
  (0x552111554d58155199455505d461781505115043d5859761105540554555001151150052101444e5c254160549551555916606950584a51184595161d544555513545401416b045265864745656c1575552518080504255d5015144512190854,0),
  (0x26199501156155577f4005065792aae5658d651657555150251461465554410da0611440591454512528900b5910d064625314091566845546719a925270185984165291744958150a7991455160174954509190044d951a0330282100111259,0),
  (0x12525200105550558ad5691e555585d011d0044141310048e4410015212851eb109954561415b50459974510129004c44551104559104594e56641155252a5a80648452415951514e58105445197d5a55645505045555d5464546419e5515105,1),
  (0x856e95856d915400114455d4550551268165689484515685501159e01a11445b4444559094420c46015554596955162505522a144045948154589154947d15592270541b9959954516441442001251a640d865555386a1751169491189651544,0),
  (0x404d4592556455011110440600d0814a191554924150161115a1595309951025545265525851b5156155195054455d145101949294555441426c452a9411651051c94014545151642411505616958096d014282556590015915615556ae5046,1),
  (0x1280545159115583957125055159351215128858e3465555e4820419950981455950042058d5559115448806440850be914492e944a8410554d695051251d65914a600d111946a944116811556a93444155419155059565884a0448175505091,1),
  (0x4559665041500d69ad2404146a552556464a912115503055a5c6404181186a952d4e51551524141558052411551164a90c64341025612354051395463515a5049016549154250010159264750494448544455914617a60545424057141502a44,0),
  (0x2119540148709916092940810414492648155267434186550415195565b9501454156a414015050292f535891187620551228564555258a4155454686480050b55611903502451554854655515454214a7ce14604a53495112c524604d200449,0),
  (0x59418795045081185129506d042d92166d1555668148541104395801111a01094140984404c6909118d115d76154451120454e9555401749ac45521465155516224245661562249a036405446155407415049436435641041548098556145954,0),
  (0x5184a509441c66095d47d56434d01555495045653011a6c8151d0507950d1583d102452b155068a155914a0c4901558800a4114149114e0001161b425541595925c98206558085146595156e451595429282055501f295898425591523541104,0),
  (0x14915151059591591439a1458c4d5a0455114210551609aa5145001144e2d1965514152504814144575059c16906418985010018255058594011140939417510656626554651a415189845087054051641191145a94415594d09654545a45509,0),
  (0x8559a564511160d1444441229272509685816154b555594491196166556a551a155e17155415813d9a199056559555499555c41915604655510052a17401194981054507446752480591406026949564b41365856c655151d665515e11405315,0),
  (0x485e01900a088920401515015654166656459451414460445a81515923752781b441591d4515514a4041c045c0469447112525449250154591a18620041b6645585856d040a11945510580115b0e5681c40559b21489416611624540409818d5,0),
  (0x41519d5084422400486545061160a666150140191685041594184d1445902d4596285810546744155147fd619551106605881100493195195911465556634454c65495793559445145c859980544518145094721124541965450425001444680,0),
  (0x4114441519152795968110a4841460c51245445955845591a91614469051905a4414115191442622055561489569a55a616711441b656044446545b128191582044541124d4465998844556452945d1510050551504946560455a1014954599a,0),
  (0x1525454654454805641244458180f58501201595516146265059515951424914578161550512420a2046511555554612144e6001894055150418d48150604d553555030429651a5056811501150d1b1140350515914504c0550a95144155151c,1),
  (0x99955d55c70401111545c865b494551943509ca016616165546632600584155500061549590415121851850552677d7520a74785220d145549495411115469056d64a4040615509515108015755194045007141a55f1017545155a29d0245208,1),
  (0x644554894850441418595459590425c54b53044693581510550f5705d4b1565845843124901954402d5652555545110161524645614964151400024550446f16911499455d5644555105d40419410619612611591441702969261182d2595958,1),
  (0xa695b15451d605158056524852a56b0181a5540100654659558c526105114492a143111576e51454505556261a6459565f5d6651585a3197210414428516c425144421045546555511954147511a2261a62835519447955456155a5445d80561,0),
  (0x723d445545754678604455446544505444544698c5a8445f0455695661418480241516441210208152201565541821559844894426585505055649809614a16d90699155116451a8196618581465e1da440300847585905146505567740c2521,0),
  (0x55b6411445100050335451d4409a568525549645195d61108155d109155775511547a648d117a96010494d414994141205155855785d5154621c81250950515555212618642544841501414465581655c555500d14d2447964511592564115c0,0),
  (0x41a140465156541295405c5595a0c9049644450104940654529c0550166d6995561518485b5d5521522415395484517551274454517064045845a551625e4051554575844526991110415d9759515118a5501354f416114444945041045456e4,0),
  (0x25980dc14159219a419455580514ec52100541425d112c1504445204da100511594645605060916950467251511605510d5525906256c1404541a434424abd1c918341846a456119544489515a6d2455e40032511064556660984511c8944810,0),
  (0x5aa0055599414a14454545d421968245114050125666145904524d5162684248455551295119129690855a43855250544615548946a56a6101450250411954005210455405159624215c45540c0121748618555544561115580163165111251a,0),
  (0x5604096244655546b1465596d040751185544195b4045464500c1658595559294795180cd5615d494742102155564582451255684055655d1594101111201660518221154115111441e111540449155195522c1154491415a49404845905499d,0),
  (0x15c0454558951504666a1105d51ac749a41144d669529141a6554513894154094440404494160425407451481965563c819644694556944554454c81415998443655517041551912605005645511104664912541426366255d099045a894086e,1),
  (0x514635d4504551505566046155206a11354554c6a068d4e60125556951441055046958224510045554461651417485d9546b256a6051c9555410962189566442904514b5944e5990558044104069a464290122098299d451a566605419915221,0),
  (0x41888650549432241155415046495811165455550941c515504596055904351160d9255419c21680550c651a59151151114558054417a255812858515914a5358651b44941c155541555491555452407895544554116144600916180000514d2,0),
  (0x15305a15504820d9496195596c4598641745007a0156c0005409d46541555705745406515955100844559b596d55154d68106255496d66445d05561011d505616520545554495e109d1505119ca253655145959a815559051191a5100551b491,0),
  (0x11c558d996454919482961512569865587111895182a955318615555155559450551014911584191a18048450501d4285d594544530131a65549502161506564545999069d9699100104445a4506405aa45653950461416d1576858140041015,0),
  (0x2321416125a04c58de58551396415955d956055d1485595464145245152901586801040954016045b052524414549551141345191a96465515118904114a09500b16105005159d61141559346194444b516454184a14600e56a8541584443661,1),
  (0x544506a5595a4665018544c4194050b95145905615081255415481b0563155542b809201c001538b59e420459644559b0451201b555191551102211909514295628418dd8894625461115090055411015517350506140a154024605a15094800,1),
  (0x12955805e6414455543c84861690560160455391605a06045451450d425614064951a815d51450005594561994d486118951111514416145d4995595456649d064450895155214c6251c80502d5641040604144a88451675605506d500650354,0),
  (0x8a04615059625645494501655501495541050447561483a881e86549d429755511441d06585960541158110538244550a890495885610049200261e41a0151454655144545465419d50d90e43075044c35141406165011185917295a65324447,2),
  (0x5951151415601555479628184555641928694921504918753555248762224750514550902959c00848409458020e5149009340a6046111615525115667514a548c9d9125561a2569e158641000554995515224de251651404178488755555c45,1),
  (0x545626541a14504545594500401584a56541054045411505501508192dd211d70d55555772c514218581506695610156965d0455640145156156418a5942455996980560c44001109554549562859a2110410304053584550190c25d5955034,0),
  (0x1418a7427564a524905410199006a56646a0614d92d4750866241555910605805410611941512a511ad92956546031958545716545499712816c60dd925951659548555445515678454528555240151540616501564855966845d0169c149254,2),
  (0x5919316065501d5455d115045d0c4956504110905d6051d683495a55555d1155c9a68430515c58095900211351122194155450415a552d51a10595597494781869d446005592614515e8977105748d55d536a55d55552100545457a442019550,1),
  (0x44b40519551554144454565c40645868550106423944e55291625556115451691445554415195115569255a559454555d59539a442511055051560513005450869451b2145105151551551400155064557951610904d91311241151146551521,0),
  (0x5599181515601602444495ea4160154521459221454a125140e5168946965850a60508812422519142012a06531556e406515700d16554254104585d79198485105924808541415015566576909452d58459c519905415559a041954561852d0,0),
  (0xb545158405914796161d345556617459951009405c525696581155106588215714511113049a525546404a6a8585551a1d4445414c040a10c45151945650031579854421a115e551e06489154575c9424494111400a550205740342a54721e85,0),
  (0x40546958a60765649948451418055755542460910145a62114917194d442165264307016511595565144614765507419560120d23915868446564515555562a0d56555515155404041166a13695444514c01815114916918451a5d6650150506,0),
  (0x4919245a806651011845118681a45655257545159145455744454515554b545868951594a55525590086044559509755a09124652559528065055515966255044791d159800405901564115205465454445511558499816655515e087185a105,0),
  (0x50449144019291141555655907546552541454546516a41455905c05496046a415504584a4514215a564541226015580551521544d5e51145218611500c116404c890d55219655541009015159655905640590945c984125165551210351959c,0),
  (0x85111946652a11302a939015d14d2555661591511a5451756c144a79614651411115505a0586415116640a115691545410558c8c0514551a41612a10d81aa9980554109090521c529014517955a30880587615459295115105405905d191019,0),
  (0x808445294559945527951c22655121450555d481501525515896150945b547100920800402501d49518155859594559c71441b59e45662290945498401453511635101916559555549159524654451541591c4152619485a2201564573645d53,0),
  (0x2099554152a81579645b1561561417069601445152415255946011c01952989714d144071052944670466555548561959426c45a0451545949185151032135831514550618180d1855655d4641546245a5c48600199459e455861516951855dc,1),
  (0x55555885c0556504505950551820485190556155411150012d95615041445416d9545941543104025555401166554495564616458210456495654345611a1195e55455435425890505004050796a0014a556449351555560105b652444180a11,1),
  (0x5551552040155145a4d74249515150550c6861155250754e811516875001b31751155a01951b690419159414595786054165446401d9d98065141442a52455696d5386176204514411695945068266465a1164235b506192424454151a5919c9,1),
  (0x1d042584949134815695451c5c15411910511a45454155815452569059854565246495159c5196141d5b21058954100444464151b61585904550495455114105555095095514514502918025639553111675c51a06404155939155c66a251519,0),
  (0x25140551594045d93c554451515551511d00415e55001685a5d05505154201629541d41941596754098f5018a14155610158513464515b514840423a2680911545459456514157d5044194dd261a554455124914108686510050152af5014659,2),
  (0x53514245584404b4196199349605548d15555445501540458059545121544245608859a12601221450045605452541044451a48228521749941159451145a84555408d1910406642211c548188020590554815008005965426551356291595a9,1),
  (0x14252135455d5885c94665112605273845556438124854305c95609657d56597105212965521515546104cc74698190656555452260608158451545564051622896512160018815681000091041530040d48165955544245654149a51054a55,0),
  (0x695544644c04444a454455605242040a0225e55415665044592451015858405a505d94855665114201905455495411512445d9568645404655d54115045556551ac111015505d4605141a5580545d954455401d9165405141502561014850c56,0),
  (0x1d6017446141598d445595518659544091161413a5b316545045562110442850a104551649191259199562205640542d501a050d114145699524911110451900141145654d1459e541d1545555741168449204a506199451656d455040421956,0),
  (0x9549151519429505550428810459415451018569532514454d5556548550ac8511a057149541a516164a6024c50515415958095125465498104854304c4595004c996511116b511654141661e1955184452541c4546141014759054494d69121,1),
  (0x9601144481000ea5ac105551571a6060100615177954819615c71545110d4511415145cb451045959464748509441018a2088c60166106409564d5c8606013205d1adbdc96a0515556515856200105855051541514914441174a591400a90054,0),
  (0x455414111165a44015941555565455494d76909045015094655542981169cc8441451976a451414a474258494259559141261155664c151966048926041555589574515558611109401591585945404a18455590451554591554454245159459,0),
  (0x9164e514eb4851145564502701744615525144200d56257150535aa1d014064484150455d8461505414442954251108655444055840545a525566aa111449861021194204145b1457054851545a5440465501501910b81815165461559551814,1),
  (0x4480012611954785641405414457819056944545a08241005da55440554299205445295691111656554442141564128545499104515d651906285956be45411519560014160928205529a040e5955545081dc950145505262963551124244110,1),
  (0x325598591547115904424211545603a451599509910811dc270c1057215470455955814e476195a41144540054511813197a1645a90596204641154111814549158552505d06d9465150044b8570149105524056545595d22749059559510855,0),
  (0x112505055a356129553481614d1114565251090d48a60511a55554890902d0504415f59559a558555014015519e022a7519a095da114550d8585510059501e56054155119995481a5581055019568655612c8548094064010650512511954545,1),
  (0x604421496169595291554654459464454541552511818d4e109455a5940026958254550243901b4a164e115815425549955a844551d584402547401569040658154408940d0115444854212151511456511c90945504575446554d9645441542,1),
  (0x41d057d166951115540d811909550d05ba511442514d0354246a454c41512460415a51458f94154416dd168686112529619020e75499815a511114445d4a96641015212d585465659102594556118025455555586494581956b44584746a0115,1),
  (0x6545549592bc5484456419644440414562010145050504064509546155050691100951512556a592558604519094855191065a55449455404510584e484945915505042181e542428641844a44824008656076648c4456695610545551b40515,0),
  (0xb415580004695145116500505150655454a5122a855240145101105615985354243dc5452194160811301745544650514167099549262024683065445564181389831555614440558a50955644618d2455541615591565df450450410124443,1),
  (0x80015575525d19c55045594145550440109568654566151415575d11564455910506752597577504d65425555290255960d144455545502c66315150c50469584457c5556146414180a95e42155512143555246a55549b605544585004099345,0),
  (0x4411545414518006521d520598c8511b14020115958440611dc05451046445520108095146695555615152611340a905542544045c5d13590264510944d604454b74195499941855552ba546354459104810c515541698524443655114514441,0),
  (0xa41d511595049451045161e61115935851b05454246640451685544945421148694297928b155504e45595415555545405150805411489359268615941075494849859501645a05589451a5045645449155a15855195298659466811500476e0,0),
  (0x5d118565444155560d551535112147611d4414554519c009245560141515655956502409610401200844d505596954b945445d5085d55aa59955d946562aa0c20055205705195541461414e11255084911197448555c00c79140599158449016,2),
  (0x4044458441044642505115609d541695622745692514195111950e951a91925540045940149114515195554159625155e4157056203415a39115415148118141aa21625201155419544645151145d2359d91a414550955104751045999559615,0),
  (0x954155405644555994554454169651169614a8051661154a15086a5104411522559155640445a8496818416664b08094419143545d9041171595516101511646024555519a011515b5084001404494260516540421515d011461a4143b556515,0),
  (0x91544984051151944195455d4141a15985d448176451109066512581952141006a5a565010501815997254558954514651a1352854544124566801586154541489565420c61585455944524154605aa5510265555010a4410455994774481794,1),
  (0x444041804589846543972505591a61a148106405566185511111040551454290a16146b0a055d5841061690554901550515820a5105580645b1dc24594190461a39501164056a42b954518404511519581610641e14694605525952164861916,1),
  (0x16d698556091655955164a55495096684a402042091674555543c56516554611494792405092315511091158951545c085444555a856001561c154e25d1111140125c04560441510955544185928428565100515d1051405555d065655145197,0),
  (0x1410511045055088445545a6592102dd4591419894c815512543190455102599446341274848550944d9545055561346264954414115545501956511899054000650081199a0660195445c1c6565440655458195085454004914041248165615,0),
  (0x194e155ba45845510051451a243550455447551dd556d1565144908465d20154454a14525086146704051d495425955594160055611212015551541595465505540193545a5445556055356411515500c19902616952118a445941455e516514,1),
  (0x11155621084668c160a411509541027d2511550559115258911278944195665247112049069005565141054a1545761440814244b14bb6d5181c5a458551925669551802a0425445138069654855514308666945550494651a0e526146516c17,0),
  (0x52465010224086141194521811011a16110450551141559a41b5856c01554515540841605554401816506952451524524145759a6dc54401d1284894035955024043a40646511551aa4a540064855504488649451525471196a15a540b150606,1),
  (0x549451550711615856554559725404411c05d5a4145558805024e190158261584256591d91593175190107645455138484144505115c75555565554c502564d49414264754b159574412100507454656c5192959555305045446656595055112,1),
  (0x701c100755524649595545940451425156d555d04220144549055415412531414415069116116b45498e4921445199414598051525455d06c91558a109894489178440006566410c5591511518555d508660025451250b459657846a61008992,2),
  (0xd9555096400415435a168996c11f44104420d5458541199600a6204556150554500415ac6107a611585045815154a058843526a16945015151518a804a44565155815c65c09561040996554461152565952154611564501450191635a1654555,0),
  (0x1625115df1144955010610561045451400495231748560200014115e668589a65815304145954952501559542591504684115659b2554251351099195c41462545580065195625416651545560720555a34317040c6165a5152169419a40dd65,0),
  (0x55052634a69d04a555508015105524461474a88e85165483090210581052114400545855b55a1041112056811841a254610975104906ad540759555155105880d481542546586550c09445456825555451525069565565499012e19045445a85,2),
  (0x41855a24594491758100d46444959294304975405808801852c9621217554915807584905a10a0019184945d158404c24266808990948846154411c1458459295595415595a655e17595013c4614155bbb141560106165005114a45195958584,1),
  (0x4416a500514084a40449614a995450854600e55b054855946455202575456a841a411105103545a56446855951119146c5555535553521545174640465a4494150c54910190414554654745c45258754144b9454155600001e51545c04911d,1),
  (0x52554001421550186695156015d551d508561155c60755149456d5ed845b641455d461521855f64904945550018258015489169341565150519505555b514245315355551050169446847190031446452535a1109551844698509446781b85d5,1),
  (0x554494440f751525b5564586765990d8841552948b54154742a989655caa655514004854d85144099552555d68540495646a459546925565055159a10519005115d54090a948c51c90155c6895744a1150545206515440685555569251575054,0),
  (0x519c9d848637096d58561725965255545565526d34641d25440884917639d615400651468145b41554608618542569a04565129419457594b86951091a214219059164094121615054195413c4656052534948892d40a57111520159541545,3),
  (0x41289620955ad242145590125154964931645152155155c555c9551546d1b48441262463052561404d9425405565412104618105a71583455642554204541984543456600ad661051001456974a54665944658d2051054561810851651495195,1),
  (0x517d1705555645411b0555d301408521782e0a449089514545a144198921911d201594c15895550922385618811105415123035506929700508058146449602151504455541220497565156445552126541525701858c4952c551514555559,0),
  (0x55551555606154841115112155116621b2152458626515010955401209055572445665a944101d4242863541655155194555061295c3a54511455440484d5005814090a556a5898506540509500688544140241930160506780155095c190144,0),
  (0x51521551851826165266668d01696d586794545415422550d59060085dc451014044852501519818155510110325c746a69815114980518504525400656421d52a5755451241901351488549d896595444140e5445a44155611145415454c0a1,1),
  (0x5445a56a1555556045049014700617195544a4500005581d948564ad5464d6684dc1879d15435525105505445d545080d59a0715105842212903225d45940904a60946851510a505404650550142570955951148498545639156744514535949,1),
  (0x165511109c5d05519188d0554525951954451042501415a1d140165484465651b9e96556180019145191555955545505a301119420525889862166840104940441955d45446055c565555521799100456a415548504d65904111151057a11151,1),
  (0x1044555502c6505423554555254464102540004435647011801d249546141151155910582969469115656421d76210514920515a66154a535404656d8956405545505a11721811815965158674505054943656179014194dc18b154645464a16,0),
  (0x92551c496011a7562461548042145114040568510149449905421158865914541c24546424465648415521540196405054018496d550555456e4549551654580e412715606595454519465006196519455105455a4a684a94555555645241404,0),
  (0x9981525554d9965450115449a7049446524641969609b58744145714954129511715080155e094501440a14555806c09155111a2565156414952189d9d80411131a515552459666555041515c165972d445059158c51949915904518224016c,0),
  (0x191674914059119479555958657440501628559155194a511544151505159459819618614253a449415d9065059159641415515604150144586508484960014722562115401591615914851712952561645854555140115a587565416490410c,1),
  (0x4501440091686d1181555506456651a755545419855059584606541594151949d5140545558895542d1a50495550981575254c04125c056658159551190a4552810080240483414a080014a11514255055685455556957465961809b55095001,1),
  (0x1801dd068950c089241054405015491499a412185518645515540542ca0561511295555964945545555559205a00155514514161010241511104505557615015451a119591155512b4a1355455094019541116415165c464a415019466498616,0),
  (0x21511453a455151c55271455d56416451d65c45d67451114445c17141000414551751515515725881635855d6764c05546554052912901022e9659116f1d191142662a157664545014496588058104850d19989658225594051455544019509,0),
  (0x5529451500154848d64bb84b10491514511814d08445005045b84514401788111955004591569959a65b6556450e8549d115491f5415a1100d9415011115510442581965414c91114555582556519a662595056149515749515659c68482554,2),
  (0x55410154180954d25595851106975192515561515411c6509e3d1d05866845584425855169644d541019565965124521552548962565486951505011515d45859851892440c495454156511086449256255414ca549515321925095154545969,0),
  (0x29548290545851d58525554a518cac1096351454658204616054480554655c001715121514405816451941545656cc0650c40a5142891a492010765da540900094054e4596a094480760613557562224a08679d145555851a6220c5508544595,0),
  (0x50bd15504145184452a15453685455611441565911114d59504615547465dd19596915014558d6995664011124124e8c5218990811a16226a411a61d28195012195544190251055502989501055511240a442758551555157514145e95415146,0),
  (0x26588e161548593595d3135419545114d0915549550456058999441545151152915160005424561803601464455551455408145a691581b694454555135a5d0a408c545515918851560a19110a690049520e655154040550462f036891216850,0),
  (0x44542d455b925151151544541158545e54a654816d00455428629585519050162d1219a511115419852491691a060656a1541559c1590494111881905aa19548112675661454515a8046416609315554555d901905460c489504151955200440,0),
  (0x10115552179109946445045577401241419055101490515955d511158541a634691956590a4409a249104094529555451d106595144155254880414a51519515565144582501510158554485d1541c58b8055787454015105a65550d46410e65,0),
  (0x164590048045829512620565aec440191559d5516651ca4114a51620540515418412c91101154e215629c155446141251504081164c09191505555898519004a503042655061104445445504558456aa115569844c8d166410820542014c9615,2),
  (0x98d6151267c4190568c4410265559411946142154603671800145013049615169164415aa195120264154a85545a93486da55059504654895494550461a55d05166e50522466101887415552164016661855594560448841540056515055a56c,0),
  (0x929595111514152197541550056550aaa1345505165146451b91116a547432240865690a146445144f440605ca4562250055c60817065592105500148414659609758001550456510558418110c655d184495591501544095444154091590943,1),
  (0x565580153170145554b44811540943146c144062c01804756e98555156c539141085555555559555475125464051170446840595019555560505644181a900a456515240e119890b1658245160550052684014424d45885821c7411552102505,0),
  (0x614858415194a5a88026109454511955651915051d1d704416b91221976950185255b9150559014061d4950154c55c152582251524819549451418619610c8881049051866354e205515159414551948444215804011105d584b54751794b5a4,0),
  (0x525cb54d441651d515525561544585961d09424466a9444112451dad6658946184664290553515514080641a4052416110954012c6456107450e8151144542421459d86451644da9561214449459965d99447741050118685156540a59014671,0),
  (0x5136a5991599d114453042586102551115554544454151c115155a491d404545546aa915481540b65d190144655a5586605441550240013e555512707518254045852579d5d057210116745705508550250464955148511541404885a4515994,0),
  (0x640180500655d96578498859005561596448720201411025161754b412555660515415146201a141555601140575915554858a911742505991518451481015d051597449496429781a20c51c01415aa57695584152b1315150080519236824a5,0),
  (0x452496647545d6164a1005114055055949508140014640959492167204c410a75545504a5508559654588426531852508856166d49990555a11471e8454c0081940892511023205059408668851151859551440955c192046d561252d3d15a1d,0),
  (0x955155444e6891465142423555799a5d19403514115041c551515041d1555101d551155122114456151ca585516260d14645101490559548159505024755044555119657055861d19551559958655127d6d056901641505565004100444ae935,1),
  (0x548141414a44914876058051563441551105951544950939555515494e41554551185a4e41765519646055248549614558451485d6046024560155044405425257169544d5509065579010217d1444a631028306885d58666862526505545895,1),
  (0xce11cd41141c65405554464407195419044141545105f51459114516844496244130640094d4556220155459153842105459115214948152101d40700994400a4611a41914c59114110148561545001545145155244a455545819507111d4153,0),
  (0x256a4415991144520555517155085406514446001935686d4991594640055284296385ac001107059075545156ee11158551105454424511804241594155a1a9481315165415332495659151045604915545ea411115465144415411900c412f,0),
  (0x48a2235444a5955025549285111196559431554d21556255997685556a55621409905141440098146159440800248151d47108050045c404212457444450141b1424081502251d35448444056444910254611545444a55411409454451515115,2),
  (0xa090495922291450241151611519545545c64057059c9a655544151551550509254155662925005151050276611154469a9446192550d52319115690410d15151589111d19015559058101156841225d295602958445c101c1114104e4554115,0),
  (0x55c4659151752546166666595429060585964455154a9174270214462651484a098464515a56424215624440040530155543181565100954594117515c554246a15458945461697554119d41a4c4c95116d850146445495134109405d05264a4,1),
  (0x504253f89961405057404c41485d85950265590105195654552056944448997484450402e9052d70115119716446918d505595568814545110474451417da646cc4515255996565225495a5702542119554249144919d4000103445559852584,0),
  (0x11515488555521159b186545040e14a055d25257980d965149101548901455065a00504552566450425985561909554694525549448948129556154746514641111655995511451142155d6c106a4051242470911465564565705591d4d55994,0),
  (0x9d8690285440941046ad51452521241162419955d816c5557520414664110405155535494a24a609588d04111515048210810054191a1e4645555402445a00505419514511a4554901171458458190612121414d14e10655615d1115a1441951,0),
  (0x4155405151111310564e51109c4541411119561494114085451515349549655685051752544595915455154958654d1055552841089246741165204014614657c8c546612851400d465946140260d6b15551714696485a5a491801114595a905,0),
  (0x199255a45a19257159861624521502968855502421174a804872540450ea505005569044960419185825495b11558416648018780941549564911659a4a541655130895d59540252510958455511472559546015868d58053924c95245095146,1),
  (0x4176540455569444095492150c5452509405561317105554e04940b544400550548094610a81c2961151d4575059d110575a6d411d59a144119150068149041129005811444aa62025645615149151989510695a142401440527855a72da3d45,1),
  (0x1d44884141155f60614555d90204154941655485099726142e506511251595458557115499515460d5134056519625216265412515111855498591061050189955556565583840a0454012565114159146104060155590010495195a160ac982,0),
  (0x21051448a40456462511838985185815919c13dd1516555059594010025214545511114165c55459540325a549195881201145585945a66c501111155540121a15400400415412155165d6554845828001512d895494414564151051a8841a0,0),
  (0x5414442957151e44155505da056549581111590629445a911d94396605457056a75741158184154540514555654d4515516625a850a050415111118545942005557961459c16586a435210951500515540561194500696080549151528861245,1),
  (0x1396315305444655d14514445042a10551454570865541515245d857aa1a210989548195e54505440455485bc6468687559d46911885541928de0020223455415447152256256a5516110565594514d0050404455465d5511425644515555220,1),
  (0x156550d52539482a21585495155259551907629690d64245050468911424a55605755651855111104410152381515504951156054400512692765bf9455580588155944725554055555514c6a402151256955309a586509c44149aa8504205c9,0),
  (0x551956142511615695c95879954510055554004897140155586558468a054021b6131873d5652450615524915915540094554194405515014155040429115205458520544415551400321265e42255615506468b19149115905a85488a5a3a56,0),
  (0x60103061030561255542026063e85956450849128816519100c594101125041104528455476955556915455445484a5554178355531964505015828540414461a44951163a8c9018ba50150414655515506602559141c565821160d655566466,0),
  (0x40256598855591dc24549525881105251953559155045415562589855945115a11655414485094515455d54654608718465a914451445498914164910a7601205541168a585040641560c0804602569701d524125449914a5509400010421b45,0),
  (0x52564651439511116a1621989552942016606454945191364654915118555545113455468511a08040554155051ad56144b2506499595519549244a046e455215481611551605ade881584ae1a54005694058419d5601402925740558d015822,2),
  (0x4883645559910000153c64544656914354a5500665165a7715561556646155010481d4592516d169456104851451928951911599855d1854652c016515308161545111024550060550450191251c2459ca70e4055575592a554c544451402555,0),
  (0x54154c55186515012d6164955e415551151749441585606689586144d61157464b511101148915459012025555285454a040812d5516597517485105009a1a5905154cc6011914455505529415431504047618a5d10155155661544410405241,1),
  (0x1016005415141296155958aa9955dd044541621590964459840458995014430415d5612111182445688340910486552d89cc55d04549414464549518b124542840445458448839654794559199065181164525546255541275da1542491949e,0),
  (0xd55125912844543a109045155c50154008505102655155444622820055854d512452c6179551c5845605174441496c65152909050191051140889521161106585540411556675216470551856629d459585108d158387445552858140469759,0),
  (0x95955465d1115049196501144444204ace500054181495815504652445529055756251855050485994c612915500445b08554605a554a099210485151161005a013055596614c75a564024511d5a431492174405668151d195657d9512516555,2),
  (0x6858551442098455116546a5156454584595540948019941141166422116a580567557910b09255515054818855851558554410819451961105443514559404922584e54515425145142a9198555654019455c505095010a01469595d0465801,0),
  (0x56915550a05581554a151b515861644954105115a05041526415a42121554465c5449a5106455557137455314995950c5515f5554956c505d16045d55a1554d855215465616051548867345a61550481d165536442504595111881a16a105645,0),
  (0x19951556e759b2549c5514ea045494a81151441855110194f10055c5aa4847474548449513546499045599454649c5486a16417005502150652585548115489409956854575255a15101d921d5c25191104045745aa404043494de445344184b,0),
  (0x1974804644064560195b5450d540550851448451655946058515200654350947536a269e64191554202525055165254164108016c06081064005555a440519d4990908a95415056924050989495161125475545055524584551695555c918465,1),
  (0xd55916059640502a01101444854917a1541456d5a5f1664121744b1595440d181a15a0d441154014545c6a154c591991d516848a610500883401555451018480550792917142250108400650a1995518405056564c814190548555005092d16,0),
  (0x55558aa9826862165996645519455091e811014c1e784755114c46525657155a40609565445011246856505210151556435c055941448d605351555858c669644a10159d9557559a95261550515548454b51957505059a40002048545c58c064,0),
  (0x554126c4512045046611515a6540554848466101a1515654911b6c1a06446517c112510d511544460da5551455d1895455412501c68105055cc6d5585055582540104b2441aa265756485417854a465c114410502e5541485451595555415255,2),
  (0x58002651551451591455452916851d75a40d55657506995105555e140501dc2554654508555525ca3594e4966491946810554c454118194190044568490156941510115c55d544684566a48141986544828101514905148842850560a491650,0),
  (0x8569805a594191749d1105145415552924855010405140110041148559705055612c2426445551505c14596614740414855518150151859509545440a5594b24594545159455156555554049421912601e166810025548600445664051456600,0),
  (0x4651a5570284013112a341595d54d02555a59052854940059555565458122d9425286ca81550448415519a443c7554515561104805561d008d2065595215a54d94d1d5515017a4646a9650dad25556051550a44450040459110d454158912614,0),
  (0x261965454cd9185a948514045824858549769945665300018558155a1552654941ca5494615751551511d465484540a749765505545717595c105901655540154d83559414555415645455455b4681156112500810c555af5051555891176559,1),
  (0x5546068d14151d155154851055628b565184a555d410098950954145509415195e090950511116404352024555940614444160e417d96095182010445805296445910515105019468174310104545141290410ad6159358415911a516529519,0),
  (0x41159500488224454814ca1575b08555455525945b209981468655514519a28154019015d15478ac664410555545aa0401420d125865465256456855904065670810548c407554215051110646b45695409742924d485504106112558169005,1),
  (0x1084064a1469095240145a14421a94240014056584531414b520055950189975505552458762899025854b444565151514856121544810255a89105580562a45f4148027d0541411cd414460405956555657156152025446a44744554025c49,1),
  (0x147593661404149b55511900095b900169115560d25456a115198853270870564766a16d075450425605a59b190019004004c605854245d51942491740537105c558641114d140126c14a12646545651499115159115040450156a1511145640,1),
  (0x3638515145497566a550491548290652596015594a054024e00615ac9149560414590514116005418945151484526154355e991445465252464749554885e60a04110895b56100609510357414b455410104545505c59394a127455658434125,3),
  (0x901245545104251a190011555651115021545164000251186a584118147449414246559445405120318501504105905050606851865465599565451658d97601515511555411e190455107c0d94656219052411012816124815410558905216,0),
  (0x1158154420448505444644550540593612606550989951611154555444a1145144a2d01459516555a70544485151510009585d714510315604dd45054141044760855445451455149996501985820164409455590254a09955906a56d504996a,0),
  (0x4655500c501457609499563e454504700698591056615461454610411915724e155551844741419159511f5164125854555504015454545895a46952586551a06096c24464115561850ad54d4110551548d58587011a608aa05815135594644,0),
  (0x116074905a520845944658c11b606504929451bc519591551a916905e754855486044244958455016611846189180ab1160552e64540529440100650645099551410655494609d1011415055f90592100a41685634122550d655654065436520,1),
  (0x1257900ba10511575a551548105145515441100495142b92c44155a545a4066555814544d5115154555511541477954975894125561545215959995085455165105544961514255561699951594055000154041595152958501041048a550491,2),
  (0x14636451615534284104005044605442454114542116111261264109069092351655a6810d5e505091405195626645859575091545419561a9112e1405601555c140581560419090b84951811b127104482645a7840991606155450595451269,0),
  (0x50599495584259554904406015600551c055043c1461458834122655d0514755155455280455621644c4215150b495f64164511505960a855151d454605555e54916050507556572519215859545255504515840564117699000687154145e06,0),
  (0x8a545545161050554414a5519411099410a45a79101540955a5559a65501098d845051280405445805539555516814588645562435125001450564457690a5619a0028510445483040205945a44b56d9105444441595655a05d254145061d531,1),
  (0x6755b5511141441551894506411643586146554505551eb58516d361118d9525919324702e55540454191555811128192469541904456755255549585544d155891105245158a55518189540005254705931127d455505010455904555551639,2),
  (0xf991555e4d9210545865592552a56512ab25110025553365391955141b21585e54552816009550846496598105553016500999555565215504c5c1755125a1404811405a6505111569280014051494155141604597511155d465459655119541,0),
  (0x44481159459159655505921c66196a155902b464498d154294329b2967460095a80995155418a511145941116541011557a504411616589155215442455310294851150512521150405416965f1674c911654957542480659555491854415415,0),
  (0xa2b8119159655163614552950111545057866d428842c516d9141c9495264941125665015a4c0519595c59565454520105982554562719454855110105c10456561565455155c9617254405145161a115855625143091d419495255945911241,2),
  (0x1d11651611505151501c245b8161255541a419a4505d25515555515905815626555598191145255540094ca5955164510095d986c259451505345159501551508662461d47e9048251211a96645650145691701455054505a582550624595544,0),
  (0x1500555418646161105510566599ab9181445874a991699445a505556a5d945b99926192d15545159411586611554810b9211471926521455015644015246c081555154212135761952480486284104949185500185564112259825156519140,0),
  (0x141041415a65494014a1485440145455015954551191825541055215211840710586626611785259d6954914430e26511645a94511152552865251041519454596d45559505e68401545ed4545a5046845658c4044162554718d549525141181,0),
  (0x5524911555081048014a0595416481595054545a41d5505446151692d5f0a1459a1d06e95594058190611c498a67914d241a1789164a46cd55161790510465599085165643195c155445144215be5611555454190650512514c8416c51265995,0),
  (0x4481168545509586505915531996665959404c55125956250465155c14d09649515e515d145141151585659165514550b9654250155574690493545051955596a51c591551196509114895948061561274815140205099114429011545590116,1),
  (0x87985a7990156142450109554462550480915451b0415445551415484500586890111a9556845a14c16a191645545044088e465535154a483a4994599120854949551c75058d5545602999513705002dc415c854425468d15155605a44442544,0),
  (0x34059040545d125500069519255269645126641418246954251a7a782544d15455105411035556115da9555d414112cd1441845096552304551555284658595196565209c51d32255501601406024135116612299a54149470808d6104a45455,1),
  (0x9683085502d51541425e1910184006515a4955550570085502550e11000427795856448945576506554869811058501111545578545045529954955155156415164001a7d390644214650610515d46488ca5556449264c65696251a59595d085,1),
  (0x8521d6b81c8145625945435529555062554d004d19115950467160556400745554fc5252561009a41d45a659008a90405505f550da44e1866425109551098755705451545540d554414141116918805c094a110340f094195a578d8246414458,2),
  (0x51614444606495155109066040804345425921b12509529955d43046112d50550440126d42a9551154015595121181d46551845044964228105881855408015558954a05559e194693145d51496445540504551148588a556625c511e5166411,2),
  (0x5044549551e60951e09510c6021505161455265957092a20950511650650595458654341155541194540e42765a4670998156209951482565510544298a143114329155005554346145a45b05a011a015110041249a595551144051d56464135,0),
  (0x4891555154545155442560d11000e9a610116564596115190058491d55f1989664c16059959592916521d51045586711c2974158808400511c691a406d4468890441846848a5445915588a4945901406011c2680559110e6d965411401b61555,0),
  (0x119591058d0151514921380041559891459d04d17545c564450141d1154165411553505557512510651599445e5391608786819549544101a151455059169141251864546c917dc7948451115514444152491d869149404510521c500116494,0),
  (0x1515458261126555564954504937150452551649191c72458507a6990450d09455b25810589505957003519447415985492555105912516551554b154602644561501411940941009184155216b431480156410560054514480508c425510185,0),
  (0xf510917b411144559a510495c58b9425515149a571d0d74569045564400156d2456541960555559141f21051861104594565014a8118566496595621115955591a756140170855245956165504d055d51608c911176714215864661526a15545,0),
  (0x615a49555526654110245844558511d258b265194271e5118915606261646d59aa105910956c552940111112d44d561020568045951094244d5981846591148a405515883461054439454145640d8521965917547165d44126858955a4528941,0),
  (0x6250518447d0d5169145151905716150534086641150a5654849154400546115959a188794551a928941e058401576c61051185b48044a605412115523042984105050011545484c5c05980654085574431911460101c65c250d425949114012,0),
  (0x8554924540556d4125594511511210561588d155515614451111180155181160510858504884485195042251142d804562550e854606995552a4051a35d05084001158016453465454420505511a58149158451560412544844d73413104105,0),
  (0x5567c545542441c98ce9404049d54a1140c776928455511150029944d1659440412204510456559176425c95597470f50451d615554004406414521037544511461664104545125050117569420159209559514205d515585c05276102164018,1),
  (0x5254456755851405555541541a7441eb054548119414155465195d820856a4054a020652569a4186145ce54157496954551011709585564551510211300995091566549151a42841755442551745654191215550504122d21a31515790436450,0),
  (0x6480504610511029015510646905510100008504659412103151a1552415145015a09634849504414844015665594511258642381441894511424806041052544a495416d488099155649218954441544444418014c482403914129884434455,0),
  (0x99149484210ba1c06521644054ae1575d00455174976500390255454555d045611d464154496518550145496755558222545552605951460555651545c51504a5e421010511a55c558414664014540545961614526492815c0510249ab419010,0),
  (0x5144a4c6229580551660646978155481467916580095e63494104209801a091461515461a45405e0a541132971515cd049a585450441802246845046b47c100a1944502505448869a0458152834a61545862951445655981515a6c5144a0210d,1),
  (0xe5501005421551155620554555000054a161a54182207491511550555cd569502c56948155a52885b0554259629400456485b9092415458586cc154405344155997415145840a5146b651395349636a9959499058415d51505955550b0115181,0),
  (0x49d565011150544454616411656c800516a9d53504534695500152044495e50052155d5501619145458655425555590466456880509505164516597e11191065d04655655156155a4115409011191115151854e585ff18519455898113954580,1),
  (0x4411095045411915465581545949401541d45400450095415455559651201101999110155149401624aa10881502664541e5081d70551508655911541155515550456145615569a55505892808065a595480495152751445585595b102385506,1),
  (0x899940c6b56c50655541a154682436802754495440454121461554d51898c2514547754e1d509b017d413924555455428621648d586046540191961014171095c49d51517004555151045c15e5505446547413c1c44241146669982441911765,0),
  (0xca5095555d148495d5915589588311a99585550e5035409511515555155205056a775641648055441994595584145054181a91452bc440211591021e5d654b5d59515414296550101d84451d046621041555525a4954d5455981444996a93594,1),
  (0x185454546545544d1304665511454514a55152d50a0915550654a515551946410085502500e455571259043455885164581045964455559066010d09121c45545048555e84552700504644502a10b06123564661108450414405019956618649,1),
  (0x54610895941558546184211012651156615505a5c45105006051501665444644510008441545b544410521509241955105214567541464449551281a0e565804552152d126601045259656674c81141455419119914524959019115551041468,0),
  (0x5895d1815d544691ed1154580025745199164665814154194000951416015918494160655414641010445a99d455965859454d454554a5406085952191556531151e500da501012946141625149545560b155674164911596116555160815525,2),
  (0x65968945549591472d1515c8914915555142e42165e20d819518944d40841a015511e419570244d52551155e91556040d94216405654d6456c1985555154a14214655555564635441505555430055156545444551114a4565454455024419111,1),
  (0x55e6d3fa6004416203515554150014516056769960ad56094cdc5814e5b0259a58594255555800019c11a001285604aca1149976085685646146054559547145956020451215522b210054554595115505240da4c1206714d29991495a448249,0),
  (0x2545554c90fa4585d64151899446a95400404914165090990155991d851184561060611555249507117a10411560155aa2153295546444118011075454595d17645956d515992554229e459108148554141555460429b44554064d161d160411,0),
  (0x211125545709154a04045885065d611551041012152258149a5015950500602c651944738255560529100d5d904564610405554115914445555165a59556025459044055965b1569ada1655455413ca506569921482558e429595d5240129625,0),
  (0x59811ad81581a526a88d555a25151151052181111155144466055d56555581e94559450422001125951159441044851524552546544154945516541554465564842c14901155141502155604e04558d24451814a0a5268d85551065458558900,2),
  (0x95106b06111585505d66015260e2950f555d4548451462459551d555965526042754271575505011114050459590e1514545150958a452a246451590505555584125854144499481110590e57411540145511179410507846551061085189857,0),
  (0xc44518dd0015551550169151405d0115145650a5a901015e055300440855210641881445825598142657980520c80c41450410040488544a159501154491445931015551354105a0e01510a641515d4554140051050159694505536868914a59,0),
  (0x5611503520718706146680190511351564f915684448954249964114185a2587a19411804001516165e818414185112565854685166559561150414114155a51118a9510567511781954e09d19069005556415414215045c4a101c8695651404,0),
  (0x405056d2b450518a549196956259158118159555470291059544a704a8205184a5905501534311a5454564aee44ed50914906556105d1405b2541559916e1002145011d8545cb14a0108605825421105140a51951151401a545418d651641119,2),
  (0x510554148150480564c5898a0815564155443d62204445657614488141555865549089add54205156541556511510403d1520d58460046144d55c1651051949590500451421004550111195891554014620116138a4461a156054554a6254491,0),
  (0x542413090129438945451554d5c00a0684211954999156521182595d41154250451649559113560155168a015958559556804500454c06245045a6545a55554455a555514445158582726044521264cab1259154a11029591142524501490424,1),
  (0x15a55640551462991115a25d48d14848454c90140001444a20058110005117951d810959945968428182624574501511149510145442985890d555d2c4a0a5d561119556085418420540515955112690565a56a0151540505120545249715454,0),
  (0x495462c455491145504059d051510d0055044c180125645882054156668a5529004015015061925460218154059520947811585480111401e955630995b55c54d416505144605050111510015924114296512491595d5811595011815564105,0),
  (0x7a7912745921965b69445104c96414167014896811197d54ad5a5697a4946509490141914151b10a551059560550694064424604641d582640974495559599161211454645145191191699125458441759401da5545668651d87154114214453,0),
  (0x14169441957599654a4565514955554229d14648585645517217527160514554ed5115698956941a80451c91144445555500449a58545455320416df1513841555805041014b81a595555215916145155446024184929915404160a140856551,1),
  (0x144525045274861458a261b0c5165a2254550154544915441105215a4611699555a4059116b1415891d8a8160918731015555012166205815551e5953156195ea1595d340151d554519c1d5414de65105982152956a20964659595251a94911,1),
  (0xa9252a12540604654525060158941990451405595c4651a5312664406a60509480e4910315140094d97516105970896d15015652561464590551468915195625114411150044115551401154561da5894d4ea581685516252555255115591469,0),
  (0x964d55534850642555544414811188544249295945411a645ab516894946956140455655514151445101514a481509455559a49111628a413659983290180041104491e9e61554c205b4814965e915a104556059a24e3548c529149145470215,3),
  (0x4531619415659215039a406418a51611414050540a7005751a4c1922826541542894216444945155412685554105c57071302119115944384506915155284249695089355985660759050559555054759599991064555e15145a659445751161,0),
  (0x4551115954944a514a155191515d947499164f4594480548d04051d445449111592a449952681602461181556565585d1039555540470095068141414915040853450548c2152545c256a5514500261445a050604911c46568111969265151f9,0),
  (0x4410956515556405455445e05144a451e44044955010461050054520451903858e164a40118355c5605519d5555042499b5495458514145501080654545650451136455d901181c955955614a55408450420185959161d891014981698016659,0),
  (0x945201150248668414444515565451101a4c04519405165565204525508454041111142545044615592195129229959866605510542196d164190541955d855a4a09342408564045414851a19375512968545a5a5590c5442500d245569a605,2),
  (0x91349157519101152545d4154e59485525881ad50a59645545864485417551150d1844242552484245441658151989254b444495859795401545512310506018539415514410444019159454498904110495141095e154048505511e24554455,1),
  (0x4115555955d80a1507504e00953854a01561c8410115a44505191524901a15a50e5c246594755552890d801c064595510a41052516100d9891450785100855740555109004564551052950140421864491d11251865651192c10150515114151,0),
  (0x941c06611c549442651641156640d44166655153404554254d151188559595a416495559655409465055001015015550151a506615545515264065696698649d571551a10084450575504595407505449440424409195405009210e0a5411944,0),
  (0x4019158c1a65112005145546851959c0004894a119041506611c4114428442c1580a2214465749460555515e5177855a0494d52319745554545917204101575146594154206402d550112169651155359457124555499554559c090a50500024,0),
  (0x545112c945518905485596494144429d75346229555042454584546491665a613ad15455591456015de66349110c58626d5750658a555159062851509104707de550151564045521814a554205154f5528458d116664b64951d4f14916191650,0),
  (0x56151711312c4551555e681126485489065475956a04045915840412760d5604514859045001656259c515545495e17744057945099539205045052c54624517059c90456544344511842155155041d55541520a01544256452144c415641e40,1),
  (0x4509410d94a537611bd5454515460015458a1c1155810041415494115499169521811459452211560546c1254054552128d58e2c4078860011c19599154115448565059495019085414d74515735a00d568d642450a45559454c125440415164,0),
  (0xa556560596144844544551614521e55404111131161848c1994691915461d1a129744a050865451414659065051559095105d96b45434182648645952564156015004e4521a5685495655611958145493d1361a8156588149091814004446128,1),
  (0x1244600195d210aa5a149702854045555592144515505474494146251151661941084531c4d64858401675d4524c205786c1511951855499453546991d50650500499551665185665a54555c45325811545500385491454d8584511495110a10,1),
  (0xa1554100a0205144d5519155854414208526045515e2942958910d15657025548841c43854500701589409540103045a1851859141106b697505808841005542a3555c14909a506215991555995d81521601582c51c5491212915c247c65956d,0),
  (0x40c52a158301512841462555850794553c15562c84e545d5d441955955550516255419d1619554009512f5555455644993855465845aa9459584239761c9051d99520679555a505115565045518046991165901415c4445ab491546641042044,0),
  (0x4146555090156561154605c4429505108111165545642064194196545049148421810484455225045492640595458649414571b081ed1015515a55856125154d91d80a25142951a426455469962112a2409068a5045810625445956465744514,2),
  (0x510522545504d54105152111ca4c54652005441404051655494922d9055604825581a55105949159b65587a591a0954466559838154010668560540565850919544985425009356455709431582b11449814a156555056144416e546f795302,0),
  (0x442615256513605489444859d5a65104da05b6a4d967905460566180e12d510575a51891844a1151445b15475444516555556299904845493459116159405d5445464595d71d150c14d091551905592450145055495105151d95204411c54411,2),
  (0x55a55d4246419415446a154294171b15405561992a50515555a750146515814415914d925546519190555845d53295901955d3119019d106644959c58550a99755405045904d4258145451110154544c8106855000b6099bd056b51152093545,0),
  (0x31586952551514201a431956d445571451190554196545588d49426014a55415025495d1561545112e12119a41151545552255018445845405951495d4d90459165834160056401b4095401066c6144b6535189814102255259745a4d1998a95,0),
  (0x4555256921096145dd0558155494194505268081114c11165c1619450c056a624554964845465485544565654945550469695158551805556455850523445d94149514101615c1258441548849455220d9851948549555155004955950819589,0),
  (0x10405601645655415f44a56111041914c45716d015658514050008d9111545c451281400044001a5650a0350b980455410a456045684a15c9515709109a72319042200a1b51159484151146061485b550945550075845119d45c611669762504,1),
  (0x59515452425455d4345691455595240954145d60505948198925018576655651a918209455091155585064119d45511251350509544d5652658641441510560015649585520217a401421b405554450541f450004945b685915109a15b915659,0),
  (0x4405464551d1aad49551d0150182464585566555968955405a49068466259461155a09145458220493a52d6954495149825505596441a142f85d16155151e946502154155498531d6549a18541850554510422738541d1254a44155869546481,2),
  (0x41553596e715170548c584836a16524115400d59965906c956f4904143b34214415559565540158155597085a25d61542515507239111526904289966559621445115415545522d0b6111915050565aa901541670d1504956d41915455a84154,0),
  (0x40941941640414a4d585155646561a890541951281825050409505614131214424140a5196854191501491225515109216d105604a05852519d965581653895598a005145104555468445919444a5240188a459456488116451564a13c651014,0),
  (0x5555391055a4559a5059a575c5401115416920519544ad9551c1115451155492415704b144593055291a0151644490136101004410284551140586507119a065408000191450351a5964c844092d699058109504806110545544621485a61381,2),
  (0x5c254551e6154944455709541c842264481455411854804824655685556114544759d41646946111c5989c8549315159544501098541605d5a056945e5f44511141c64554521519521c444567198c91515509510151459766265888014151555,1),
  (0x4a5805d69155959092545116599b764601776a18a4b5554061964065151151254095505499d86a591d421955114945844a052315625651b81570425855513442e45401019156580562d545e41401156681584405440841092555595986610155,1),
  (0x46845000b1215a040655b2c51455521659041252055160554959161707103696915414113559505446115164555569191e0908847194d1cc5415a166459555712458155255450556527a02815508265956955040f111445535058905615a4659,2),
  (0x5449409445500645281605511085191a94249215b68056505604949d585906211844211605465465d5a7288204614011184729275229688164405411015495b4011599996505118141419255465545101855a8689945a124158846614251549c,0),
  (0x152511402915415260444919555582820c1ba845a401460455541918a95261a95760881561135555629d55b95155511409109a4609205405a555510944668141411694564a419955818e24a60165085d74152512584525695765364c11584454,0),
  (0x5450545105e555595194052121147459505589415154d9011495446404644511515044799155a5655541a3ca5744419a5595545294a251155195c4161401166155565255901d65aa0905469031911555210106839641654741945596a4010538,0),
  (0x54452504112484115c926626645c9405f5651a91d15415a295481450594415085241458549bc411889145a16410c251845650009516545a44451654312d01d495147405170120405101624516495845a555d954d455558505849950564455045,3),
  (0xa256755da653545875464464155488941554711045244604a107486a5151505950005191d1555051c1605161a0ca15544515d80074154411d4c1410664145155105a48905041558484445860954c1a245500c20640c615051419502484e04012,1),
  (0x2517490d4859d1a9c4548d9855589a4154564b10e552405415155945a03340494165621996185111141142a4a95111011500115516591410554b15a9541240168e8150408d414a711551557c2524444125555446415450554554139465081614,0),
  (0x1402f964654c6d5541641021081446d415956845450558564530520085502511696a851c225879245403c54924595180459114d544e86454312555fa48514355045545054955261d5ac4d8e5456140019696d0260611261a153d060494459151,0),
  (0xa44d06d5e21311b914784611556619665944544265014058950229494009141154444928255960c955110481551845508259e1441310156251519015a553285695515d1585544185b69144115956556610155141417951117895d61552a1471,0),
  (0xd0506101595654a40205d4458656191d382261340d4515698440845456144239509a056405a055464416601d4449a168141550589544514041404121c531840221454519a014255424449429115514824201a46541b4a5959957815051464444,0),
  (0x46595565951184492151101459541a980945589501d451a6145190909101415685145616800155402591159554559150694b5012d0160244415456549545515614246024921645131a121552643491445425555a06a645515c6406556dd74149,0),
  (0x65154d45611985555405115a900452801c01465245660414151807a0100511090d21515094458d51554210a1857d41154151a41655451455524265456654461889e51059555e55554195119505d759910414051541755d8150499619544844c5,0),
  (0x120511b1551011d2795c8114513964000504025415554951556954669440844865d958d1048450434546653755e605761559d124601144a005560554620525545415554420951581e14d55212388b54559964851c99ac5013a995591c2080851,1),
  (0x41445965991116905440280024150116a899514a6955944995544c421351035515685a625940411215380619400151415951146954609521559595907054202558450095596c40450965950c1404255416155055021c09055512011555156904,0),
  (0x9100d5644c94501486d950095058910551992155664554150918516509565366040844a0154518705450352a5058993116596168405456492575a591089566d155858785198444111649555013995585845d5d4556d145121045544454a50404,0),
  (0x5161545664541516410645a94146748d75580a551596657285595558c4a759456412a5116199e5150514286405510848280851555459c5854415754504544146454748091415920144d5984156a4911545a50555d61511485042006592011018,0),
  (0x21b54144755a4b017451616592161594a694707566455519704008554a4258581605455487110a2204e409964c556515191665019926565611179042399912c918d415a83851451554295112595176da9251440494151515515a50919605f011,0),
  (0x565da991518271e5945456405791b9045096919046911891615122555a515795d6956509144190016954141559064518a6174119685141045715554056154ad9a9491744015557550d9941a5185f1954111a1525d96054550446251555055325,1),
  (0xc4346151451d1515045d92856042505565150655515558145258491565111494507885e054445587054816554556499564454457d125a4a1954d16156510510a06459515954d1a114d1555485055618162601570810250261585a5d45505351,0),
  (0x16115648ad550455865757551105c4410455515a886052521141644119115056550a0c0146446415511526744551145125055441562941044e187543514455191533651659201655d04a5495f02756ade10530289b552160251146152254104,0),
  (0x51585555459245134552586504245181921a55545512455909564552957755694583265885955559b55443311095115475c81aa10c8d454605005048551b0040919110541820476c84541901511065100094161414d50dc1016915a991a64b45,0),
  (0x5555409141121469542115111564666415004611442149458554145752a4541285555161510581405161555427973150944498d04656151284286d94084950095a0589401059946e85990451625558804481945465448171057151151876555,0),
  (0x9d1946576568040400075205510e2d414554411550559811589554544285462245755a0558651561056589a5191561a478a71c1c4660d0514246042b51248894d11594055c508164100455940105910104455002989401115605055344551455,0),
  (0x58500086998805a111c58549c0d43419568a594141525155a80418854605d455591188595564294951d1698114554115194684151555914a5615446122a541449751765505502544086842555212143104958491dd55141515555857652416b7,0),
  (0x1665565450091124065d4051559561d5116870595654455147914a9d1466455701315067593e4515541157189556a45275184190545119055055540954448a182155ad119188444859506544610117550445751150170050980435a495405256,0),
  (0x589195246410884555652161152e515941601799557565a2204540584158855954261584d5652045646351adf55d105150081441056881118544a2849454d8901405af59506b454451181045159a52505556955680455499551491359926054d,0),
  (0x79134445550185941610504165472471c5210588589c5811580100658555a5594599271119461125110655541601552612456511998561511415011ad5042505d55d1824590192185a1a6554490654f1911810172f11596364d5508531154042,0),
  (0x1044511591c46114012da445844919f40662db5598c5511c7559515a551155486d465980095495009b9157215555665459554514985412151316084164691954289245551446558256875581d604210564401910694415485061d8464854b951,0),
  (0x40555100c52154a55465251941a429001885561854105115465451542a5155149541640616604956455500055c5052476550511021515a65165146891095d5941599505407083552d502140490959548457515256419601824545255020a81d5,0),
  (0x5a8646419458550525114598a52541518684454c577905424560545d64156158565901254581611526e458204051505a186642508054951405a50115512151945414650451550506792150165055e1207565375505c99454614500491c450451,0),
  (0x936684a4979112506969559a558854556404455496440714119415614555511549580063485658c948516553555121615a905985044b5d42845055312654424151051d395258650408554508550141502650410540961500106a545120576045,2),
  (0x9644105d151175490d5510815009e64416010ab859594415041a6184181548365551110a4f5915555916a55468010c5456556c1990461599a5561294469262154b611788595951611560405151dd655616015119615524552444989856493594,1),
  (0x5614561546192955c16515108030581115595552154116165144124d54566944486a519054d4f2158420069654011119e91a5141a5b46627580457255559d5458165219ce50290b554547655919152a5484869556165386855c401058022651,2),
  (0x4411150462540485055150312454911146050156b4450d0125641541a11579105491981645114916fc204655912606555a040696608e85057e51441942158014e64250017aa754185c5c5c55546514070955971d509454a55455611942225544,1),
  (0x521590865711b510451259149485c114145611411455541951421599740154c556549254215484445259455590541444198410496d4154444512606946445210555488a1111695645550450a511140815a71522158001516450562455105162,1),
  (0x340812115515a9558855c085511c14042551468455111d41542059510651033ac114994494514d00244555056108000555456500402628485104c5d0505564155161155c224555059155414515156b414911155511152640547d955040555551,0),
  (0x55111506c6541100555445601445690415d655768182954461913154d02405516562414058644945404404093950410441a500441104559a7216645221a159145818491461e955021d42695651556195544525401d515545955755405000a696,0),
  (0x15910a290051465544409165515940555055435064553158b0816585545d141d650344a01842e414504695511555154a54490959e041558121090969115375556561570685464105165561018d49705791556416595864510058275500416145,0),
  (0x15545994412418089115d1444155a65158545492215550d0525b81544215254055550558500c1455010117201442008054555444858c44760162442151240054d107576551ed194a525456510559914a45865955081446126911567658541941,1),
  (0x57420049413505518452115c55659405565c45541960221494654544a5585945094b01154506504550a6d4555d85705115051459264e50154614918552605111445546155991c54512214c450945691555416515e485545881a45c2e09a4654,0),
  (0x444984945d485525209565581465945115b14d945005545125915419090517871545d04025546509601981a59a54161b72f6554544545455444211585800c8555850420581200015111569150529470390541810515151c6465124a10119e101,1),
  (0x155664814545597489515115448551951454545676488151141565d6555154000565075a642550255542386545195e0556214d84440589500d5d552515064694c5155110415405c1a559599d5912225498560455666a183544445405491c515d,0),
  (0x28717a5545850054845914e297650406f0580a44690952756112400a14955410454c44c28500465054452496156b51562114875500010695015d2960559560911155755964944406a511539904d4554415c262559f545454e589b052015361,0),
  (0x991850625412255119191545592154426511561914110105905d16d19685495035500525a94a95548101558cd44295081246441185590480450551544455660d15550a501519e295112a69551464565556151275a259211614c5095554d5a02,0),
  (0x51a0814854515552b58d548404d455ae1276951569450e1914049945464526806555244a546692559450101350450365042315d51a5061198145494c19124006a5415586aa5620460a4651865555554041e51940ec5155144a9519950436456,0),
  (0x2c4046195c50606591984851415803455168511569919d88444264511c462dd4411a6561a14675001d341a5a6a2156b61551444550b167001590c5591500d1105500516956558515254442454d495204ce04c544504754685200555904461155,0),
  (0x4d529195a90694441582415a201205415050181605562909516154d55915574a50410201416914540155404855645401415451247660128659551595555115066825c811065457d991895146500464150c54142551514496585159d614101554,0),
  (0x96565555584055961d4c121906090549551261945465b454b100805844945557366951806518824425551915205451406574157045681551115154b154515011165975259c65a041215501061458516706991145515459d11141151568489565,3),
  (0x5876150800026515661585716105554d698255a31515574061454d661a1585255548548546131546531504686401c00041654511d5459541510474819945362856a1044954101963415591516d45441624495d6c259166102000a1d0d1644665,0),
  (0x410191185111006461d8111556a52a54455011551591115055006d0494544498115052303a49546549494197c55111900451d4b052541215542159989351502021624dcd511251060595d541114875985124d5014082154246122190a9819025,0),
  (0x5115611440ca949588455da100e5285446104807458c1042414555592045d454134999151514401010d60524493111404554c99219d5647551745581555546450429094658555514912481050589524a458951504599802d5415b5a450156555,0),
  (0x3314d105514264481540155455190056d110195980556cb45467441110562901b57b151d554d6549a0494161160116156214645995555854966c54504a51819453406d1449156118150529d4e402684540a192511955551685181556541669a5,0),
  (0x51661091959559601575e0d541945559094059143446952ed1206944367525d66520969d1515a25441564602495a5748051514505910794008186564901424a45947244444004659a494861065d480044505299a054552856e1a551915151991,0),
  (0x11611599544e5150d116a4987d51645695642a557095429455455101055454015ae651861941595a46d545a944550245854759550851146085545844590543050466511015114562852695898840194543e51501c15095410916551a55311540,1),
  (0x5c154258466466416995154120491542506441159661816516548515c9524c115650c059474a5540564541148c01420585552747066564504158c056945462055ac186689c79e259124464509515151764554445548182454450e5181527055a,0),
  (0x9c90255559455060964664294450515d95151115a4460448550d04455156595168011a445191515604255556196004596955515946421065a15425445454b925551d1555496055195142504e245954544921194154a09052180008a518069991,1),
  (0x71759c1504664160245505047614496261d34554626658a4155460242d75012105c861056156544005550441c614465552059660157410065160150455150244609540455d151a045105595145955541648454255450545521055e4619542521,0),
  (0x40a95544121104094942854003912c6544311069154760155d121874611151406161608f09035098e955589144a4999d0811d94567c55565905261150141445414f4751501059419691646814d4b955651526424016552051155548415154920,0),
  (0xa584242a61541404d4169a05652904165526551454fa462551494206918428209a58545562e5394161599151100648503445751505d51000148966556144766e05e05998a0540510097425421115555744064565950055356494572145029211,2),
  (0xa44415346515964815155154012482550515215669414055475895118405004109955164446611416459254491575121945010213c10a15150094951399144404546132554d0a540e549665401016176699d111c25a84495515100586015755,2),
  (0x5454c5551455220635551a894421521666504810564515161c415551015748525ae189552a5469554a2208681545c504ec705160115d5745119211221d01245a00484440416478211931554405585d8057604450150801555494156561512019,0),
  (0x55d514414c41550111042401045951949446560145554605228951051151619101415421a41595060057617241616409591992555664444740110453520400d6100084155446850e1541669a550654511d248216171394084845555452596994,1),
  (0x45291411646154418d1e251514a50170565302a217b55019555560a10648810955545405922405c40a5541044551c14245425095d611555619105856195c511c8584c940004111350083451d5558545159112515314195285955519058497825,0),
  (0x15485195161541202812901d40a15961180504a25525f559511106b496695495488129c8105546900503765a50201414455440410425152245443d114904954573015555440355d5497c65145054004491a1188661148905087091c445e5417a,0),
  (0x41549555b166166755684525241654541d0964149994984210561a5555558679915564450e64590a54012558255814030568c5055556244515476144a61101a48460561181201005210164555115445111112518577c514154054565d155a455,1),
  (0xe6200451756570205451415204141085aa74d519052195964412452861059959849065604105554c5157054081a656111955515459002a556214e5e5a5546224d4051168215199597d5399469c05658901a04851585451305511550461461004,0),
  (0x5885955411485904915e004810961c601051157429195590664150a1d156654808a5e01566251519da5241125599cc15045559556e011d4900311040891d16254b4928055240b40594691d51142194a88130189d4555218c96740525d9646109,0),
  (0x6559958604901001985994984a559651d00154484e558289466a14904d49c301795566550c655945411655055248264596510505551051545433552881525024c1841410106140542125160701d65524a5959595449140025c559a1161c95112,1),
  (0x565118066068010d8a254491542615550a457a585054045591220355955a6061a45411a544af24550564805456851559611846115494414d8615918185054041554a5a2572864504645445454656991a55594958400060555111295456485115,0),
  (0x445154121554544555514585505899a14a624114512185418494556058157151a506249161755584408559401441c520a654bd5499514011804145516298559991511191214216655955455921156840284116712441500716690cd855552466,0),
  (0x45505151691551595166441611405555165544195605909702d24e5611045754045054855517252a1f42b49585558c410915940091859595140415154894944114505531451c51913a15502561d91854271105116155250111590444090a2c11,0),
  (0x402221b1012141614544066051685514475046d04512419004052719705105909081152404117461618299505c99920055408455156a840019644140614606892d17d58501591214004a19260000459915a1a89275504945555461045385511a,0),
  (0x45744006566a5581751491355630742495058455451201605c41c0510526648102d9915542a4115854040d4044b11500717206045999556c5ce181d64186551807195581439517451654015711861052445c6445825d0498451b810151425908,0),
  (0x145510524464118045211564505155d6570550424515599447a550064582151446401995452d805561915a04551511460412a644167444094442524544400a419006816a59441c58555545515155059875499c41655100550055011465254154,0),
  (0xc515911555656554d7a1409158505014d506145265c44d51549451491c050ad859a145585479151405154455465415160565a94505560547015545480758205d441044742550919495df46898311925489e00575121955458411140145514102,2),
  (0x4a154255505506864109451e95d411851126450246165421626955151999045c20505d14518d6916555185451055155050150201750845415254a5a5a045c45040052540555154a05545516664c12e800141556741485421054092c854d0444,2),
  (0x856244a51642551461a45a6541f15282454159956a1555445155a36b198455545455496111012d6589445564501490559144b2195555147454099184455059159502100141106902a6074d1149559b185455024445542066e6444b4160515484,2),
  (0x5565964045458896429540505c4121015754411484a56544d916555a5425455245195426754151458965415415816010159055a4255945044556544681402685c26551904e5b40245540c16151111445b00414741107a050564964c8554912d2,0),
  (0x844751055548183525561460a111485455598005809155165041530920515499879156431a15543a54c5155445759d5869554d54685598b9515541554855da15059416485006a4597505141455049805744452455645140d2225593658165359,0),
  (0x5151560105650056104634340141a954295922742ad551541d46b545840991155465196215440612d55605611e45ba901005199585446152441461945d212806a5491044551055569c143151554c711441119608065c85190065945149550555,0),
  (0x56044486841055064615557006a2da9404148572264514129146503695605a475c4571551115141458456011410446114010105d6740610657425215955851455490791555505200115729c518055180000d50a2600054a8095d751545141460,1),
  (0x561897094454140179521544145ea26040582244481042a555954916465415111520446a456913512131d5c0846611586249a1941671565554c155b1475746051208474516554115175574014802411595744152559a96d5911415dd06324028,1),
  (0xd45442555156181c9519dd4045c150046594567862445155898b54528acd5d5544101404495591542944144840519110a5454151153050202990456604524d24c555861509545064c4684c54b195804d860560554e066555158254652551cd84,2),
  (0x585191196559114964041a5505051d1655415140659ca05201599515445515b965515d52b64509611d516145259165944d945d5462546609691405c1485540214b29340086c544a169949660321d914519169bc515610c980549444245519750,0),
  (0x614959a725545525331771155691a454559842451a795a0350194855e1a9903140041158441410a654695556448858462514e660921110597151554d146029595669bd15883594460c596550976250e596250992560545515904065584514515,0),
  (0x72d14897fa056480942524a1a1895969512102624557905598954d045441990903575699245855a204464502a995521545999658049250515702557064d7515665062530951655595154459044110c140a5de54065401451d45955044d045514,0),
  (0x596211654a6595154650442334065c41854497649055215419645a445a6255000594d561268952aea403c68145501350254450581159075999545948049146207146824445478454a664119900488851504695904c6145d1600555b5005d1140,1),
  (0xb151445551a0b40055b0456156112104415255104ac6856067814115563185401a012465d11356494109a42651152518555540415545429599559641555554115586484725509556511159551542519955455a5485488299529455225909a461,2),
  (0xe49540115221556151608e425201665144186a542619144151185571d8d50d079115a050571a652655102406125411259e105561c511846568284830914185118555562944f0405401440915945546145550128a2406166dd20056890556206,0),
  (0x62c85181e49755d58e04646464664594c55145459544181551421506554421004385694055514045bd985055150504155d658515119561e123645297941015758054916a77185545259220944018188d451bd1152051586169155d0012055190,2),
  (0x221545154816514658001500154a9459554146586815111597044d40914541a51b0029192101585847584b53234a90019654555660c49051034501091545d9c65c5665425500174649614515454649045153a89190b51441d48450401045905,0),
  (0xd41494065995545111d78ea12335d510955505195169426541616501442256706455596596c585190494145042159854486910555011149569555851656005507941c119459412449615696c0291045155451558790751457858167046556154,0),
  (0x6856156515609855154145529548699505444405394051516395120141d4a556914551296461959a5599a61000d3456a1940a50c10201458554594615518214554465124451955259c4518625090845465945b00b6d15602d744851559d11164,0),
  (0x96496845150565dd64195414504c5515116957d544021156942145541884654540811a4081549556855210484455967d45451068058514454045246d156145c195049911542524a560516685955a1692818958425185155964a5115510144271,0),
  (0x94049184a5255ad1444254a1754465251952156543698012414134555d1542411184171280405514055545b41552551591a02211104a19250949554d2da960954a64954450500455649560a469511550524b9589041454954785961561881a99,0),
  (0x614659d445361a152c0141015545044075155685816d56114545444001506176041440005616a159579552540445d5551545494a14581109154065c579120bdc01459589a041094551544d241d1055985d0144551459614a469d684105984819,0),
  (0x42d4295400071049104150405505954544409ca44955955115915551538945124055126264955a5066654155144412a6594421094654160519508554644b1066404005a440495055540d54495462146c55158215050140601aa4156452558508,0),
  (0x59745151591511861d9451529801e401055640481d062505950341511a65969156165250596c555c486905325789451452284510155652110545a58996866a504529c64694a5095624555125a6566809585a162462140829551b694165516644,1),
  (0x5152405a650a01184525204555109109751164095504113586936591955555555251d21544d9da531051105220284405414416146a5221099469614c5461555599a5500016602419654611c5484914459054016455915561c644911551377c55,1),
  (0x1554115551915145445566155150141545508116204ea5450005554005447046542545b5045411054554c035586446525400a6408565126411656c593295455084160644164550152c0d5021164126565445006512d454041142953c545160a5,2),
  (0x4545504541ca8190a945535492503569569940555054648111555009151905151455551511425d103540152550a614010451150542611115991659116564521091949498855959211550140a0104056d96569155955915154155149054051595,0),
  (0x58155973592c44951851456a456591544551444344485461a218152912146550564849465551c544d671804512d285515515811865411e055142923916d5211970c15599575511210a0425804250451944494424511658957556120150522158,0),
  (0x416794145944442946551f89585650551195294165945698a011d65061d641588551057904296b501419151653155286205d195505a156015481941d5d4505a15a965405a5009514952696a5881511692d82007241646189d114674800951d65,1),
  (0x556551a19950416049569649555654019564015a64291601645a1834554d9545951645460025414154495904419d07141415041257c5554551955645426559d10591540a90c4485c1443481d0455548616d1145d429902456246414185148520,1),
  (0x495419448540590a685444584951055555440441974145118091249565a2559625285a659514511566a999414351e9d8544571920152d074811607445124451144519565654814065052444154581455015a5555939e4500b538151458114104,2),
  (0x51411020556471005549468454016605645a2448a95a251172260049414280591616a410555557545b515512664a14495820511555416659464445e5125c09485215885351641504c90550e04158955429614040d885105519519a535456644,1),
  (0x10496853d7115a1199044640d5445455684159924be54105554541841a451865501560124454651d465953655961cc19505561c195511101649511d85412505d05416982548a51545075894452551116555556224c80599525455555a51a8159,0),
  (0x50c58454519411512574145581576156535105445a214542a548c20d1229e2940e6545519654094c551ab025549511568051104605486411905254147d0096a61004506544506c014d02905450a16146e1251695105019894595c61014892501,1),
  (0x5711546057120595961546a605010614850d192623d46455194c011100411424811541621406053055a547114a511455d5507855414814852955558529005910a655440d250941550522432091408010647464c468551704091241a499e95556,0),
  (0xd3414d141544845589664667111914215a535d59445558586497091001119750d15052114e51171044455965515405881c1515a11741915099724486014005185c5411b1115054544d51014698454455541c4124594654561154519446b5599d,0),
  (0x49199541355284564115135480894d0d315615c41146450450547851e51094a54401290810844a595c45866b5449454108464171140a658a69654517950675071d60c51116a55024b4808156855550210584111238011996150405025551c405,1),
  (0x891a25245529d5514d0a6116a35894b18110da48965275452645445755584919451518108415556146851640152900b5545526394565a050351604106915c10094194d242918446555514560800404415c5915510665619300171611455986,0),
  (0x5415405511461c18d7a4e191a5115405884045495655079556d8619756015559a95544559185528506546a64511444c819449513aca21865149101104c5555014555a4058565511011a54d0451550a5479200955555594a475a545255d182565,1),
  (0x20c445614859500974851589115250066600454898600648d454c894056501540621452455996590546014520485815b5114546894100110a144659740558144041555446952585259641818112181541c015411945141dd11411011691855,0),
  (0x1216595410664955044548452676004079004909464611195042105041100216db5452501546409a455465501190154550410955422504010a69912045a9215914169a144695a441e555066159416444460545551d5155059525191955010110,0),
  (0x524c39250515695d41198a5351dc1955496116505064186014655510546550f520693146265019050452559041190077295531151101512580a09d55555568599156601002b141a54551486264591918606153132f58612611614209d3d62415,0),
  (0x1515641541425495560562915291595a496e85d5755055152862d91641505542c94255420441d2d1d234110401961504522d965454446d4547151641425095484254450569a59481d149104158c55416597591505615246169e0659651566924,1),
  (0x5505162a02490b6508499c5945551690411557161505914a214555590044686c55455050001894513548a622591946551551515516145110409992109699946a7d15646947416d29779a4549451083a9265945655224161d451685156d785051,0),
  (0x40685555507985b32874c481445158915754a940659446e45921191450551946442044561c695489176511454a5151451a9556301459d5118d405545051125f550114154626859549354511151157555627451097830540549d7557a145a1583,1),
  (0x45855655c04119413995294002883534814945580d151515661d4585064550501565564564921068344da011155260a55170429991462114615a65954160814a1655448557057555544361450095451080515546559301180b658019542582a0,2),
  (0x451191564184595555555a82100441558981a511d5545115525d5000e185d59446154514071042e7049056615540545a8594545145115144444c55100d504451071552055098041a4924608051504912a67186541a55b445b13115025555c649,0),
  (0x44446054451545159156108166575551140404881a402492401694446954840c956d450d1141554952215554811785505a451955061044451244d359649955855825946112755c524491959916904845166505c141d01de9858961214a599259,1),
  (0x84955051590144a4546200a5164561044961954410551154452513531150155041a51110215580855105458155d556094156092244441695915c5a4465149545155048454608024555b5659145281411e05e18d9001115d59419045492554695,2),
  (0x51001165a411435557d24625122950a481a17584655515151665658c40506245814124a1615484a115044281651d151194755185604890595941914156054475500c29614014504246811904815534a1a0b44559155540214411158116105497,0),
  (0x5510044445564599d25164011156945494104589180416055455744155491555923018471994656110b341200005105454545145555556544c01844515594751461685109149542295552150594405415594a58056495105815538a604810247,0),
  (0x1a5541411861954685511455473011629118505846656187505450045501967d580516c654d0085005812aa450496160551540046109a198517865581151681551511444659c55154c6215500650a1606ac51a15a3a45440964963115598210,0),
  (0x5657045400845d04985d1845a562554111556448249052101510055044414155950410188110a14284149284d20594c808c18401505c500aa450e484501b51568651541185646105509549556465456943657a16119440581215511652046411,1),
  (0x613143019445d944a42513158041445568550446d1015485604010110ab5557055205459d022c11550555561a5012056411505645642718571500045968d6045b91455599144600145105955054254585945455a1415a1611555510518546a45,0),
  (0x65251505055911520854708155669910544446e90149995d0959443504d74159143985655592150455490251116c55455915874a4475898e5414645a1d49555c14611b5a642519450524585454145612850446494a5245564120265550945d44,0),
  (0x45425419580468144155551548554945959402549491250196424044964455475404521295d7a13c581508182a511a156180541114a9c55a011da45195489528d529181554e64515c5474118040416624485469a7085d4a082954008c2486585,0),
  (0x40525105151454740191156514615420481804596858a54dc91110010075b655986059545451065057641080115256a9515107092500d415111501150e205185485506512555604d091196544585a955134602154521141654541527108a8556,1),
  (0x19060d55460605967541515551541205200944571669260656555054068519145566254164a8d8a1c5555545565694561411564604545448859046414aa0d804815514d158b15849155510985a70199540219569551551459955212c46440411,0),
  (0x455804552541aa952e515241586694196e276956040015549b1f71416440d04926558081ca4615540545458104e0ae15236114c515409512b672589552225a59454605516555500814915189451050a81c4445c245181055418606095444965e,1),
  (0x5c5645074154750a49164565514811b4695a5044555544f554411829104415665d4564a50001261a5b019601557169518855a15d40016483616644520865965555b1551104473104e1440492514945055985649517945d515149540864151916,0),
  (0x15752012a96c5a9619557466015105524151441568d659185544e2d554ca45065091250840955510429462925525659344164066601464189c4d55514142194449406455456840455181118555054955594819b6555514216595151519855515,1),
  (0x4400a7931524021285164055659164055674e1861a91644259445456144506511453c590a651189555510406668505590055412269461555d4d59e15459512515111180162549141c4191468650a4619018415111647505012951024031045c5,1),
  (0x95448885551054400104a54119a5615140525640901455c815606844c50ac5154524c615451081520411555d4429509501881581145545d9440548025055589015900115d1544484751501648d15414640129425559469421525116501429054,0),
  (0x55a90599401651555120555305c54640141514be448c3629565448521419321051012509951409452030405515404d98651425a555554195434164121595459329151544460906451087610545254454455954614a95151110591155164e1495,0),
  (0xa1871407595910124918b40048b4d80551555004294805554531ba49099550c280102151455615584543864a5565558444201de9582518c11d894011194a1e110113151c5c855049861810955854615165905544005051625b113475549a1856,2),
  (0x11545461561254158474120366625145126655151954840453a1558a510551451660d0400056545494042500a5650d9255281668545534891515d046201097456414540153455264712d1255591066541105805420495a095d4055594e551155,0),
  (0x911644566555514150410d03458612d19552104085196027009045b155422428446512846658651d436199050116501076d855204561419d0212d521d5198575001820101211d95a584184024911041691455091485521600918545505534389,1),
  (0x45c7555660919550cd9a4588441154a545905264895145459a0007c0914551450456445040396145d40061574541145541955854450514c4a845512151d155041455442519454015510900555d069451295a04531551115915a526555500144e,0),
  (0x184114524157896685041a01855469951060502641a080585511451025944a219695294151605905904116944c1555a563615555516466654461118e846042452152a14c5558145c82115458c1490a150525410145835405d495656a20510a0,0),
  (0x5d2914418116575589448495644413556449c50508c45400f519510a115495d52940541546c6045444884a428119594a55950455544a4695344555141851864223110023655656051025515856031b5191541494508259521049551144500949,0),
  (0x4906502556515445052595611142161418858a5451164451555d858414464455820151a714555602055462d0451050a50715404584557548954615980449855054416291965504454565555544146d614640a52c555585420558554d218a5224,0),
  (0x85414905a145004507166551541544470510851405d95b550585c5899980655c581541404d105444501a25290544919575647b51474050556447341e90496550164d12667100115814242a55895401825506d58655444014104a650551491504,0),
  (0x95a5962c0055719816a55514839504244513811102117a90135980550a000255564c2dd556683795515d55185046094556541604545254550001441044518529099061550555655668241180251481198d41170555636554414c45ca1ab5802,1),
  (0x91756260d424145056169451945956255084414b0659155141554381e2409456456044167415529904689951475459966952055691594190150554165566651501d694884c1841585d26504ed75185540557b47492442bd17498456150066469,0),
  (0x14451121574501495b101411154016d4551555581794644515895058651081182445d5091c595565157055452680457551909148895524a04c4155604056654064451245445191199181811200614524510691541a1156994135545555a46220,1),
  (0x554404664c4455194a8554585a9185895549449125925561556c45551515440505542a1a5645248414990846115255514257645556965005505405651b155154864215451495a935680099534950a9660490c950920545552159155328559921,1),
  (0x4458551a249975155521441404691465a81458511644657941111248572422c9474110144509589844ad36590451265151556e505650442d147556492005404054d8505494149454051055d51565071a4d9962990a5429e811175515c5510215,0),
  (0xe430500656dd1160515408504164d468844944552181574225a6548405910927a22952175440159452411845941145641149440907565558551541a50198458515150c05558a155c904555115505542045515442185481415155801514455472,0),
  (0x98108404184645666613c5641544599755c816041550054845545539156c14556181090586366554444144901179d650542645460500101452509541d7555451005b555e6012995615555544535102155d5450945560009100145d6959579555,0),
  (0x1351065585a15055566794854690975e447564e4500460659a545854155114119561505a4400d14246548149545a02c5581414eb44642268941601492565189a4554116194149411491610a45441418116442b557825614454410a4494521144,2),
  (0x15795180054125a66154d9996485072124550848c091085476504a559155a255449929255481705165552415519566591a61551901486001441489145da55555d1a52895ada84566658505105499458165494554058556555195915518519540,0),
  (0x160b70764335812231812464111405965b551d5984652058741860555115440514a594554655605441115068855594596551d06195215558845455921504840960d79a89b5492058ad15465454536100556c0594d1454c164145458d53944555,0),
  (0x44116541d454154511442149595598644555055445141505954444c1ad0551902811111895350054051846a56504a050561520e97280155659455540455515245665a294058455d5a60005449829a15a51809049188001d0695151460a3451c8,1),
  (0xd42a0596494100a11455d5444570254cd6181494204419606155409911050812405515081415651107954049d845596415546d02c00924540c5505d401115654255c8500955404466d5461000516086119d1220b65555914055555564b95551b,1),
  (0x156462145655255925310540655496155155952005191515459755451951a24119515490006865451589e11109d415456565609585150101409a2051540145675146102ba454a515625451511151055984455450596980a56550041984155404,2),
  (0xd5528195960150554055904424065644554255041961bd059085447909756455551d546a1199018555941585a7d265a4296555e6190795111a55b364d495465111500462e409d0841a524190234921559e1410450d0091d56422544e59555954,0),
  (0x91245453154d801514115655986d2414440450051510197c434a514660415512519a4494110956917605494955d821197eb9a01044420403a185c45011955197561501552944561910125280904411350669458a452065565034101448561145,0),
  (0xa5054555441358252615d14547645540554068391d551a10165555012845155a54145145848564e020541424513756455218418451500512841e54550245a5231c1835400b5449681d45de1a59a6351195502582804186595564541055055646,0),
  (0x44c651550014541059454586a9955010045015b845425154854095459520585975555596544550d016919518485a448555941952795581121508644515c9545614ac18114109910654ca53115156515ed0d465f1525125155429892151518140,0),
  (0x15508a6555054954156e64106551451501524d4611024d551d5058845555506105011a045207b7545161041498241556661145028544111a0048694054441902652018d05058f04552d55145d05c529b15e50a5505900c99d545d91105491550,1),
  (0x4052058462500545045654580554491a1892095125756059085153951869a55995600084555211a411056144561426850108005486c412c5151641111109205758456425545116c4101594850d506192a510102d459d1219d61114c40e45811a,0),
  (0x99995245555a4025952534509915110504b4440919045895900054d551e1894a0160d2182510a45462641080566a01085156568542bd21b5600860281161515455d65518110a44444d944a6516584408405468b51958d5158145462535244554,0),
  (0x5994c1459102040a81d5945c51061614441840162121554a1912639450185121285515916805204445a255610549a51d76144a85449646c155811275284751555934500415d015521165511255109106414414505311682191912542e1430194,0),
  (0x64511d4501d12010174a44491545146155414055908055555a01528144149561645a814554469c656142544000555846454151819482550a1085441514535102140525085594851b5586075508c4514e496015145464599251565395d6505441,0),
  (0x12540219550940052945511850854c755264456185b914755854542155955e5011544e754f02a666161121571541c55641894064517a15400955458a14585850585d06111054114100155559c16950254601654059954952100552305c585404,0),
  (0x85152546454496956495a5051d65404475956d50165155195b000441415455745c5640446d4900411714426501025202871f844546556604081d6540114704555211464449450951915d9415455d51974721954419e11620971d49914a450605,0),
  (0x55652654898430065116095c556561561290257410287145664400115241615628546154da1051a055143a1511d115659556621952529010450a459564544294554896761251145124634264551e40d2508159641a96726144018058854452a0,1),
  (0x504950120116515d515092345931626205422156410585c0544145544d74194552914920464a8541964d48198549105a045654c1d54955800612525955a586264491145451699965a60011580167554a5690059555a28f40911519f5541555d0,0),
  (0x4511884590545a01d511a4447595515555594916951885289015011154a210064a6827565856c30217a05a894559480a786555985e5444852154110172555115945492565810d2155141286a5a8455211015855515861d584465115140060418,0),
  (0xd6615118140154929152405663055510119506754916691c9551144544a5d595552050905611126964e619334741160611993040b5414574955115014059c454555101a455441504950102ae20404d580571551e41465595409264551694911,0),
  (0x1554078516155e949c65261e2594695864d4464140815a150549455198855956414596049158114605642252804551451415dd045594216152609cc551510564a556445024002411507425d045146597151d194c504580445642914152161c41,1),
  (0x9595926129402a11111844191c457d15150409016855545415b050815501029054854512542582252015a61414106154414859595d6104464964515406d615154984142044548554d45591484d6c4054445505526443554955165084144a4d44,0),
  (0x15615161095251d521041441505959940aa53586651b564970505912d55a15558911444440095565545594029498148855845a928626444445599dab0654b5505555552510c466d1c549719545074544405455969541541a990585401242c511,0),
  (0x54505655251655511441055c551588c5880455541555469025558520812525559741950411d4525295a99555068e5a1164605609459764645545e65998d19058561554665c42145644549594494a6e5050697a6d5454545a05a1654851214554,2),
  (0x4555885145456519049155249b545411d489255459615557688145581495c5415002175475b98141551149555049550411540045565405d1494455591555655064554065015904018c212754fa316e185599896d01465410e2100ca94c141054,0),
  (0x44515c9418708657a5556416d255965491171409416d4d45614245045925410795881604951164114250444141151641548d634649717a04650515551406429004210541d1a5429215747155c95d11c5c11955012855942081105548551186a1,1),
  (0xb083501816641e5541084595a5c46851055459101541046854901d151585175d02245d115769445a24d8549815508561109104579055048141500155542551504155554465505103054540404e4552e640547534125151815511454056562048,0),
  (0x7c1555561bd05154500951544979904954140141402154206dad45812579154165554015510625559565060a04454146521940056445515a5055364580044912c71824ca11559040150a5504679d0c0a5131415015014445514665525a51c9d5,0),
  (0xb0105255060554059940162994641510215452488c185587595709a52554041799405509061181101d965445d140041412196165155292855449025b51551d12d497d165066415544014495d465a4194565555c7695695451560514d4545d549,0),
  (0x6951d55c851585515167155055055451450659410909456270645915152611571098461547855500615bd60554151585119410054204417256149592095261a5151500552024954110511880504515c54404514906555052490967b54505146,1),
  (0x64a02065d9258155115a50465510131447021541591190149478ad004170428600555096654505c841818190965565150905017a2515065a65a55140455024947415527551616555526855255404103550810586406111114c059245d5c18542,0),
  (0x61415c011484a5d9130601564632085f546085345499150663515507146e50045556464499a546a5c1d9c6a15451964a50325a04105910a46105029074120515689a244a56194500260d14186c51a64656445a6557e81145a44475969457354,1),
  (0x297599c0516c1114445291162828c517106594841514415256d955558466420945280454951128549194710616585c05524944a2110114450573154652550460504944211556544a045108111541886851416115441196941496015b5213a755,0),
  (0x464441525a1504d52559544995447491145d00d9569671951131801565985502ee54511654521005d2501502551741414545604955844602521145554045951556506459550015d1694a161114105184019795512aa262122908c46560959c58,1),
  (0x954056a5584d706545548510950a5981551108e4515c16415666252449c094c61531d56114319a8956465e449605061645406109909155c191564a9554d47940524552d3555581545560455555251016e31053696846411508104546251405bd,1),
  (0x250196054551414909158611d051892010540441154a7186510010280504964582620057559580254615861141518c5845669769109591441551545451e9549e1599964104a66344294985124250951155554445555055515559305d014b5669,1),
  (0xfc5121505091d5443096110665519586967240526944586141a106e59141145175447b5005a512551041a4d60979864755914615651b102905d245925015858a541594555524196264250c16410445454661651b111d60585984555415a54c00,0),
  (0x51005a11d019015595111068122111451084d5534425095514911a7849465005048b95882510d55254515086052159615244940449864885059554615291150419445141591645d551416514510005142041054504910035546552550956502,0),
  (0x647304524516545194541651c68544d9458441255553112412a48540469029a9005095160b0609015440154011e941856ad588951a1550591251184c64ea45050495231154196558845a058a010655945164515a405446e80915874854464d46,0),
  (0x5501455c15554515560d2a7464555118d4155552d5611658214a118a4524655525799d55949518410115565e848645495046054c654061109488449a1579156641841446d450914524005694176d151195051084d55841a5509a1011186455d5,0),
  (0xd45651520151c8481915155515d78504511ae99154154614655948511504270255626269558200a8155650115211406161544144e5051115b55455618991915181988e855644c405561110c0a797465040435555495548e581456888650520e1,1),
  (0x4059254590450599a41d19346615105d5254589ed555755d84454c11151454a5151415657a605655611f5c014567460621502551255441259125a5611551243405545140415250741105d40143914441494450566c102b41b984551311045445,1),
  (0x4558111421110215142588281894954444014111141699614415811645c54955c4077549584841b90d5448505645a405156510491c445311159473a564a0866551c54954813265112101a5071944d514515181552501651741455100544d0461,0),
  (0x455055593504c854424964495611555490c1595559621710752154502144242125481090101455e2995d0006855065d495e5144a651051851d6514806559a48187245541451439d91d510221509917095552c824453449522107515551049065,0),
  (0x2119545555655146115004015110955595684967561841152550115691505da1141515597a445d41599565105515551456069595540195a05869677a55246121094505649900604670174054b0514505a06454405585c860074a0570a4a05514,0),
  (0x111218541a1046487564d11d16442559851540844a455041149951065578152845542c155255151454494e0491d86562008990982d65154561204d0990350857049566990258453044950525554004499d54591dc1161e4120450155445d445,0),
  (0x1876564a1517154550054163592509165895795419354f4524518413850524441505410665780205155d1540a116054445104544116498d0a4e54005445106411455447666460251440552164519611a19585a1019540155478450d256494459,2),
  (0x50511454284215a491202b4416615581508a441514126657110a85503568562069199410d6625aa35565005117604145159215100252845420214559455451434d1120a11844784456650211951559186009451d66228591185541548515145,0),
  (0x546419155680411491205569014809804255419505a5a04a914140215518128155695189108515205611815490111725b9454444561501264452a9455a74409825155150549851c01501143410200194655550151b5198050416541541252514,2),
  (0x550d451645401a51115a645255580655554508541a5554151054456d1411101d95550d311111040a04661425005154545161055244d14102b45961443641892c042115514400454b1455111518a03092508996946590445915505216241d1545,1),
  (0x4656516159551865529295e8510c582a55454842bd05405510101642542541614504591c5466558400181502581519455971554554181955254906552105449d5858545a925a51856215456541a93410195c80b91460055c22112645605525f4,0),
  (0x4150c4a0c18402455244055427588116540024541d51591424d816584173214c454401666645029102436618545516955584660518204649540101103b841435c6550505085259419955a14090999546558141614187809565848d014946225a,0),
  (0x4430495a14960955255458451495192715569a5266145552450c59061961602959924138a209502406c0281564005119095846504169055554042471045d245512424555062821a959905565544457598b45e9414654191409545a4414591151,1),
  (0x580182591646155c4542550259650175649271514854948105411520545511455565a25955805541294d55255055745541a850e494188906565404165485144504508465615551219181556488195899516441025911115599504570ab651464,1),
  (0x458d8a411092516514081580d2065541504619015541596995462604599142951254940511959456551851452d504da1082155241a5695052000193716015b9585957585651941516545022155505901146005145645578a042981b682505955,1),
  (0x1402095544d1186959451659551859256d0851b48521814504195d461471164861050d1a1155148554d85551481091a42452b1591015521550511595018959638414465006493c5a1045711545419542d0845290450758058425027594b46115,0),
  (0x56951064430655c1296985914954405818194855141220560585492452592681094416345415419411d5a4196548591406410165519145813445216e410501621055a9405144441294d5444745553b056509118a541445998000570844694511,0),
  (0x1246045505253b759046c9544c59d6106542d611896d1652589450554656554405966015115555a4463a009595554464246b546585614904255141190417540115544455445556915556516d911945755514d17905115951545425154656a095,0),
  (0x19154c119344154694551554016355549959c4624560451d55004165655540440550111517589558645861514129164245391621118514956490764950540559554a154250d0114269645515151a4124b8c54510959154589501245359d55519,0),
  (0x69144955d052045552215904555599514841511564d5161914111689115542042111457039947619415125861904966b2691945555545151811811115164071a70001474545065d5859181841120590459a55555540351d95a5d584044ca086,0),
  (0x95495465511210584044619955a458166401554904a455599886a0961454491a0539505c51910653855915041094a59092856c46c99859059055100221211527520185a10100d404b59195054a879451717d65579150659509405425464595d2,0),
  (0x88c49050504085444251612075449455255511540246d94002146600061746251bad0a66065144b50555575494021d5d54f4150d756466f04195055516a655b694146028552155559015961505645552ed5450b181404555018f545781c4a418,1),
  (0x5601535544554151584145461415c7175550454214251450444515db114842d659309645441686615509154425048a0525550154026546285814715805405c035410545855144458604f041a8859255861255e056004402952514c6753551111,1),
  (0x5568055d546140595a7675074511a1d2556915055545d725959144484518515545851404661144684961661614404544988099555241814570d17a59547950190445156608984921489554155a94492469589800601419064170181510540869,1),
  (0x53211094255212254b425540c557145596455a14661945469c4591640985415c5159190415511165651066464091752125498606ad0155048d10099556095404cda9154401015a44c54690d024121451490a1513444801484994559145488994,0),
  (0x9155215917425511280912510451810508592654484404185161312a1840450066a161195d68412511541650907140492518a1e2525666545150945a948a5094451454e1894495511554b50066d5450500504051151955566605155121011444,0),
  (0x1550454574516561194245d405d4d85102846a555148515545055814500655715191d15459554054515550a51604445a655105168a64215941166540491455c552409505504104f55295501800604651857215525a4950046058520881691451,0),
  (0x59d18405941644184180184455154953b6996505285d5412950625244a149856156588a5140051444116094574644444015107785149501045548496044625552455a0251a56550704061516800411a64151195540921409464948014525844,0),
  (0x625914445851512d505586554564659599219045a445788150106551490202565d550105051045251448a45196508429451105904550516555051b11a20851844050288689554a094160581061dd462158695154d299065096265540411b2555,0),
  (0x525926961859004495744c1554534631155054910a544311409049446155b2425054a0525094f1920554459955c05d445a42111684009648457d61414290055544118066595157c551092564712051445600512311d6625514014604004c1292,1),
  (0x5040965e54845312205144455518540d4e0519d66515112151548554d443925584257644619556990c4c198095002004515145b158474c56441950449442015851568520155050dd1d615116096155561455562094115af04614184545545542,0),
  (0x45816149096675014549950489504459594a554460d56988200911455194c791b002565845559945549a25545c494451504555800964599446b15501408545155094a09e8159508155a155514450454511e0455644419519564620d584b02189,1),
  (0x11621100556659015b5551539581489416555056558c591102451545515494145951965811544058469b0541154041918058405506502940182650894551924c5505b64009452c08d905617452d854a552595399915c6504016442606616994,0),
  (0x5056455040b19b5195a4515001169109166104554521944049655514791060f194555685e54010140d5510825565404524551595512554428519254759155501a55848840154a17244847a810154944854a114565152185551050101092a5895,0),
  (0x1151b14404594b2581514071aa105455d4015381051429551112441599595744000521424446950118596541564418948a054091655490704456415480451078559650905b0510246144a88460005110101006d8570d0e41249d545082275442,1),
  (0x2044ad5d65d5455d0505511674299920555c5550064105d74e046254491508a100115652419404089141a5e12449074819d80150514159414550451705469064485480666530418a88549124145521925149446a361b412511610013560a5544,2),
  (0x53099604415d516561719445421044d1854555491098100851c4545155140595110651435506511161424409598961401075545555075b81051246859956574061515850599d1451a26c1815261145d645900594168915445955951a05545195,0),
  (0x15575019095722e43529008696516d49704541511870044d506fd591d05655844158a955640142510650115591559660655699160595460058547057594510441558810845a947066a115d5194955440115945961595455d051595375609619c,0),
  (0x521f4858e7d155949664810401883449150180940458954159158451491804125495518b950515588254d5455014510a65382c445491214a841b595125d1122026b14541ce61245540858d55900114926942506c9a691811608d61515241a41,0),
  (0x5218450802451b84956446034e0095576299428404064c59651151100d95415a1559148148405865f1980590461955201a6426a571500305045452550721499d915251141195555880505551121601a06994570166515e41014562015550654,0),
  (0x9512414595655544155514049655d9a545c546541b1555716a1c895111452615559444455144950c4915d08d25454115945140490101c46514408114542597485554345449550751619691119819054810519086196414f8dd40546925446a58,0),
  (0x16d155874591e9145511a18000905f0164164561816548998256117204b49161052519954481a155a5445151222a058154c0945195541455514c7945455525251555520402955445449061155555471254511515696150658089120551669865,0),
  (0x50925911950114915445454850554a5486714848051835655451614504e6565119645a4244985514140141955041149151566a24656445801615d5114564084404616585229144459259d51199282158909451191845d50146048054411440a,0),
  (0x745c744551494445d14555e5615158118855411591121450554054247514108195240795910650f111a4154645559a1151a56019451351298115186a1c64c10266091522705875559105c0a5055454541454115141484557815055045126a451,0),
  (0x935544c59b561179045118d2151421660111515554860414555451524736501580025e4d90554115d165504568d8758589590105515d09456144051105065365881101759649454b1e54cf05195a94890415c41510a7519445a2eba51554185a,0),
  (0x59441465790414578d598188114460a12654086516859640565551a525550d6418811c79a6566440b61445551160c9882011625744166505590501458c449990102994575144441d440106152599550842502224958054555545564517468669,1),
  (0x54966515666154806464e915555155920197165a4451f41888784be598184000756d482480915565449055549955101141820649695581844082151590434a810a554443542528626580401f925a592510b596249a651220556529a814047897,0),
  (0xe113161798651549941c591452158695951511a15019049025404250565555ad945125a610d944011141551159401142264551b541116d56538050c55684140409155241012a5750504445682945809955d04164155134251085515182794110,1),
  (0x5650056664564d0402405860319500900707562445e455018515544016500104559845055713510800946654915111114454609145454549201811141441597610155464019c514185d53924464404951215555181555451951c001915445956,1),
  (0xd510d5186094440858195151c4611496744155549198175445500541504515d66195455415510104101421949562704c68c205556665441151c1691017d0291154726f541521545625104e74850566456041951d65114442024a54441255050,0),
  (0x4124151484155515195498548145451155449511a65552a09944251094745061511958668941185155055601580551540991657044420e1551145445468458561da5116501495481a9d50a55684865996b454424d49d41850507888310169911,0),
  (0x12995592155101285554864344a4555894409405445415525090554455905070155189457251414164565c657049455481101441151d59185048518464817995d1b5455104417525965551648845055151024145855049d5c0a42405104a5542,2),
  (0x54a7145c9516405561c554485a09149444551155556178059a994d15101c05950d415595955514245186541e15864060252965256505d244a81558715201981616650019959012446561d3558426564992575555110151810c789a541d554404,1),
  (0x29895715591704c561155145a569405989384c402059105a58015544055494954400445054494b1605859415955684d454a955d04490661433154425164651915450521bb91010b5ad5c1501504415504bd155a45d251181091498d681166551,0),
  (0x15525961513940455965551556846905506197495d1014f244ad5651844871066604012551511954d59a40629e4d5594052230505042d544527a124995440245945518699961f4104295a158587165055552054d441555666449015208951c44,0),
  (0x1504494014245551a95054085a4456906750954e1516269051014924426498475169c15196621454586055580e42141007454515117551515143965446447500151a85594035a440e955d1a9125049450570018151850515094094041a914048,0),
  (0x411161625230590905115055955848965d85a51509616757e900901044259656141442416564115400590a2422a5116d5851445061148a954449d67581900624511a65015aa116441dd0d55045427954d5845568318155111041426454226485,0),
  (0xd0254518845438115854510421196965d60491595340288856548515165555941145175c1254105961469555b91154656565605151250446511505039195184a5542014557d12894256154621955d946564951400605450548698b4555752112,0),
  (0x145585502608b83a41c96658915415440655140511554942146246401150449518575504150401550986695150524b8541c522548905586054155215d32450155204244056406515164569154005959191556468945144100411454141592c55,1),
  (0x956a411965c251814551610450541408a11104905c3158554725455661a2116c10d00c448552250166211521016457159445615448555572495041144622d425253b044654985450115145561551c61141d0156d510b514284742655034101de,1),
  (0x80204499048595185115908a817111415811851155c51202461201661d5855a5559191540954450150555c94129594610a765427854818e44d5159652955145051504159919788948650040517529201251452a25c781950155556c61455504e,1),
  (0x85d4025549515850d54041119545165c755154551295069153878494411160045d554551151541551555864046112149a5251506019564049854520341514a04156500946525114668566656c995606659140545941555980924454464095555,0),
  (0x6e5019815551526ca614410c65516d1551a672958452529901144640a4154155749b214760a485286105945645241643525544564d5f500054241a555a47821c2516511a15118654581755845205c411459b4040406471074199530014205501,0),
  (0x15248505591055aa61405e9b90c4525a615118894940054154649545541e94596514916515065009265581445165514561543a9539517a6064115465994da75695954053454408105759260875a645c4590664495555575529110454480d8498,0),
  (0x5102d0059101555e181056998519549943006450289011521451b4146d115d0805121e0980055965179095451141142505915512291584059028a625950850664855008751860951b4650515511044611155141147192d400664460015555582,0),
  (0x195586651012452155b21041065155d511209d24155850d10854166a21151552554455506541946599506d044965994453a466450501574454844565344695145165d1184526e408449945516524a15618ac556242565951550154597505954,0),
  (0xc595415a1430571955459d16551145414458187524535650585601645014115901648605c91a5985445056458109456845105d194d40606941114555548407598157414540415599565514541945029515910591aa0546851549951955904555,0),
  (0x5894219112c5b90810240845a0a441796244502885144420510464548845151588c4560415998915555a138905845511151455452514b9954a6819170545b50505416156911145904516499554b0162514a101554844401a6251699508515552,0),
  (0xa4c510955549191672948160144d85180595a1110016c111502699555118584801151175d564557255102411199151412265401151546555860605b5151164494411e49096504042558051541552010014141645504115540955497951550129,0),
  (0x95975619455e54c01215591811548615490411844275585644256582855594441455484401991606656165265156a6515094914b9512193181420549555446154510993211e2659618804905576310a5e0815e455411860b5b5511651e954c5a,0),
  (0x552648161065514455134450411129615ca94654858d4545195e262095025558045440d5413145055969107195955b124500151945a76599499a8a45481a52d15994c55151d91550a90555865515114504d490054555660a0409906551041549,1),
  (0x54a444a904515020d89555458649c44472444c10544425557519c56511819450407011d4145545510119416152505418259050457105651494d4244155500559250047355401197784544151162042551514075680425486165055445162a965,1),
  (0xd1466615701949d146287051197791940c3d914a55451559455482492154591114610401544c414485471955149556204519440126155581541650046546506581451552005098485550556840d9565416551065957d51642444b58598104391,0),
  (0x155599145110414a51601555075544a5456596418105505454d1111510008d140542a10410a5902140a8553091ada544455101556058a21684456588164486614050585104140893155315045e54d61011550004b90554556541264d5670451a,0),
  (0x48291516569850419550c6851844150556611115249515511c4154994558610105012610a15559094555541a4446644804d365a421047948854585545115051250069048502784914558d814514456881260b52588454a411850814419241a55,1),
  (0x1d910225000159621650605c449f51554440145154445455158545014542450445555569d854112925511569058114556406614935695454128e5570151d5419649124105851671655a4159942b5162041148140d4a5044558155464a759a755,0),
  (0x1a7175c61500815401550154404570c58045529452d3154107566056045e1ad87585b4144594555544154545006058010195254465682a9b558410822155454257551045642858583651655a55381d97651555441495249125599054495119b5,1),
  (0x545006501536451245525151545419211405506e4078454055163794960c645550509549808811180044510000661125a46651555405089010521251c1511a1151624142840270049446a0a5951c59d781649944255d94415184090677640104,1),
  (0x54445051551942455415066111679514541544585a600d0089c6d95064645105154498565155456441cd11a1050455d01058251651445615644557555195a651184415590553525495946511281dd10c65081394456158a5e1558555c4215555,0),
  (0x7429609955975228511a55a8105945552505565208241515768800951410112005625458001591a555a902484251152455404d6c5543542445152161a590921414d0540414655141050d84501498594545007c59501515511045156445530611,0),
  (0x70049465800546205672915095114914c160090553505452125055555c56414a125055944974820881521584410d550150995588555a4659648a7155d95434555249b409b155504b417424495454745d40759e339dc0c965161581495515b311,0),
  (0x52094118241411220943888465205916609105a01015056d1542445111152140540623145504e5518665d5115a559825185169e545564520125b450e950b1555555025c658450d41351110061d56575444585845051826592158e2816194810a,1),
  (0x10516495511584540657665615599645525064545454155585535a144965a1145144142369514406952c0995440113b455028408455500954945544161596258550241525101e1d4094553715961651b66564d05c150b4056616550c46454445,0),
  (0x6005517559400115954555d494905601100d090154494441510011555615a4245545788605115611405040a514046515466440045151549516105055111198614491455514121801158858641815459049580111245521015d151a752830154d,0),
  (0x581681559a5557b0815050555425805544059a54041142555529541496501d151c8744c950859150015416451419421018ad565411c1645144c0510414124948951410054d96569155244445056c549554812996582401605992514480514914,1),
  (0x454a4445c859155665554450699454cc44148a115518c6552091859901554de4591254440152451454a01d5105115505414541054842452944d01a6071554981054449608a95d415005515140155565301d01591381114114141655954d1a409,0),
  (0x19059089a5114644214544725648541054935030441921156585154a11d4115501a5549a832564191d3564145618354451a06012806560590545480678504d17045455565080595455a5481574550806150108548851406461951155d5059601,1),
  (0x9a51086465a15845616501669014040050d994d1556454450901534145d55030451d63290dc45d112452a141515c051c025256648050091496041554150911054494085124105454485119815496550555299216511d04240d599986c2a00905,0),
  (0x45644142a554109141488504605969554505575948a1a9514046504535585619d5941504252891691d569059552146500214a207455995910a465419651154524844544913a45156a62179145454808846416519511115564018486a46045941,2),
  (0x5204a226675660951096550a1da4586710419c411751501444254171454f61144115a03887541095914650210563545291401586255a5514514411e00565155551550604595644d055141105284514132469126a41940185665411980e657414,0),
  (0x14a915a010144541550440564a11459111b9641181406565a293425d181504040d95055540a85111508453076505104594255815965280421a166135509a4614505810e252650144655595541499090411049a5425449658054511545000145c,0),
  (0xa45111180099001765640850443910652485105d951194425904394455d5600446214901480574609009464960144440005824007500451a56062828e6a522051d4492d41516150555062a95085a115451048619095091195092804194465b5,0),
  (0x410564065541946145c564948d620570b28241550d4455561541455548569297185911995094014225810655a557214115444540464a4845454720552459441855951451535609115d151a2194564544487b2455a0941172354055101156d454,1),
  (0x1145c86401554551991216641b644a41089595559a55d759a541a5329498141551410041159169241555996b92414060154500ca414218c5500145c0592da409805290252266559e11605e7566052110c0096400124584445a5180465645a854,0),
  (0x586755019414a4451115d51a514504012404505544465021441011402546854491a31186911a4225514151744000496c444269442140511570551a559b52051114554851569415624515101a50415051d554411c52646155142840581acb414,0),
  (0x81159562554d4755641018a0094965c45551406119411261509444c0418526562951454616502554445521a5a55556205644515024545552a6148510175948650005265111565215068c921649891445a6109024546c45455544145552a55a11,0),
  (0x89501d5526645b405a758d1a49015805e5555a8415465003604de551195525c4541545215115c4800204516165671497200569a05512535525d524d1458915154d00995d415d65834144151a55150841541305555025501156e55901688f9404,0),
  (0x915b56144004199110807415a55055945944656400045a981e705151104924601520745150b59441a6a1868a44464965564831155912251039001025596102468903445150581485557d5655d4c41510150255a510614450406156120850050,1),
  (0x80444114589547a591a614608545941105904960d84415156251490151405155812515164041149616255044145151854585559528111988d598196554d5449e045462111e944449444151484e552645d1652655455704084844560d0715690c,0),
  (0x5441161918915d616555b654459a4491e59515957441740d511854045065259a0044d1459145218901c605da151469e90565d541544510540613551401665574699013455544156445859014450c105f851095181a18c8414915029151ad5159,1),
  (0x50d4168c44165c413505251154915653119d9994144411148291655841404171a5d5016557d4da638068340058455379585105058149115a9e16654a65166541506266804582cd4105a00418105e55550845d6a5015515158089810642535511,1),
  (0xa5156a4959d104465556000844410141654806d52525db81955711d156427094d6115ec1129c75899551554a65805601054145811655a1461684595a51950688456509020560151c571655901804849448855546842592660585150654461559,2),
  (0x5554655246e15105a55064a5161910014010319950961615201655011902542142404180150790ae597520109511027055641584500192010565581d0142d4319114c1045556541128aa88674408141051050841611018891551524161a55415,0),
  (0x4645a419551055425644b4d51119152205e51154915955415564910c5141451d41511452255946127507d31404918125106519660885560561553145404c50115504500978411569a9d5408a5d651412454b64591546545866455a4551e51156,1),
  (0x1495d149544511564a621dc49d020951104405111504546d1482555551554651748555d154a692494515945516019d88684598554450511855539554a59031149556515550505485a044d4522440569495044845a51100116251195570121564,2),
  (0xa5459015464095cb519218146594115a20554845142457117004521595225156459491116049515454a986651585443485425774586610a21571411060655b45a4594d5091494791051554a6345541661195650486941550d11ab105a7551455,0),
  (0x114646951117505564585214159090945516110111145915a559058155510115655505555065185c50584568055554e59616555955444a5113715364555658610a509040556a58145015402d0086156402156561511555e54145585505524419,1),
  (0x54124db516105549544551250614040a642490a18d054562c68554582460059550164411c41d54516044615132105a5059c14090574665710650550454804a4146a28841565665188455145854b954654a455684407400580551102955105545,1),
  (0x9409a61250a4180448955505b10452818945001e56d4568150d391691c7648645801571581645205d611091544224550841495654555454195455244564015548c191d6100245754501950490446542000455d19c5558906454105546952955,0),
  (0x5551555545400568e150015508944967059c1d18718c997954531456194505586144919089914866212154151d994114455550455507002648d149646858684016019ee9a944d55141885154105420d6751104156594840141482078a5945915,0),
  (0xa64aa85129585549110491002540559558c441506195445210295b40d5455a126005099014255567c42018d55c695645212022158415655500145465112285101554475808475161654115855556190916809051549548048593491415168110,1),
  (0x16c5054110954c49971a9914a495428414b8a960401f18045d59414559955507a71051111460957859550a0969195490699b8809091515d04075560565a1150012168a1415416144151066d6561a555562514a1955523915104e93b015155975,0),
  (0x5184411441411d5544561550454116a4511594415604919955059602854c156012bd50970449d46095100190452455584c31115951425475450355507444d9754557548995526411144615d92114419204251012690752011050411546460255,2),
  (0xd4514c598441658952895081557444685551956951150107641020021215041550d55443089845945957016556559d51955451125555059499148950504d211845596615955a569614d715481d599355412595544051035412451061515580d2,0),
  (0x5420d65500a657504460457e4515491557425045531cd711826e945518a0615001801654516a66054195684491a84581091584d5159550105666550596a05543840101581497451b50218299a16545191a95654853895113d554a2567135a094,0),
  (0x955450658209050400115151055191592755d128548669461518585b44512894212109a5612051422595745914556c19615556851c01069101149465575575441145055545451f1205d160021550144565560462a51916040015469451709615,1),
  (0xca5115440552195111344816a6497256544d9859a9441a1094214544e441d05d78295506640155667411246444551c855660014485568614196451595146954552541314544c0459465516164801862444050000151192419915055640402919,1),
  (0x9d0105401d1419419589088155111409885512556515941681a15015819510151825946400511b155854551e6511515510425411499545555525546411254d5d5051197855645d8081442181014911250605564495444500550556a015554411,0),
  (0x901566b05148124544415144aa94565055528501409454445554296104650d4836784469155199c91940554455254410421569982d550d0400214c4558025551540562425097404592595545125546c100419084964542015440115159140856,1),
  (0x56535165204845b252491538894556558455d44449614351119426155351851554a90658f5158e8161904104550551150596410611187190555645140d40791564094194019a554451060c99d9541461995564647a7a4495695405c08964541,0),
  (0x59851441999116591094559451525c455089405496d241555166910525082412785251615d5a499615709541950134d174555195110154951411851441011525e644594654915755151859279555560915410a5153a654a59a10511e03180c15,1),
  (0x914002951010809255e19214464016a964425546152179445054136a1b659550545596551946515245d4595590454940453119644805a5411657651517aa260251059556c61801454111201151915415151502559116509565549e4500164156,0),
  (0x5561405454185c411604611211489047c04545997585844545545691241451420551894524824152845010270091578156b215504987010515d6584d5456259474951840940d55516447509120561d11e57598110115a514d413156ae4524441,0),
  (0x901454a5126415510315458e1550a54a862561458860559a4951454c115591249d49591165556941286294017d9046505445456151525259990255e895b15654ba01021b565099552542906552954440500056417409681251620955555511a5,0),
  (0x65055555344622802545194475d84515a2614406184814085d404948914040186415a454594410714414655511065118556559495151546f185c5861116044405055294951552905455404666653596855505201145699545154189284585585,0),
  (0x25d1550512036a450a04c2655535da10101c1845450d940d2611156a5044556515160666685de1542514185065957159209995165112a585454641390526596a10844090664160a4059c295716908655211725a65511641095425d5264350544,1),
  (0x858d04289d455250971585a22d015248f51561054a8c64457b95995450540a1851555405015012b007402143516094644515107514544566514544c41512505911990060150446041a695591505151704d1481991c5476571236548a50528961,0),
  (0x855045875554d619050d1012d4248518614588a0429457855024160965086929241489599a5d2584535545105a44055552a54554906216586055924546551e09414411541103550951194100246064545521115942755194699554c595250459,0),
  (0x535102101752156881d159581111a150c1516255554b55544455474181405841195945952548195105044444151c0519963d5151485985450c55971445a501025055d504559d512598141851ad491510515915275414548511545e549408665,1),
  (0x2d09506990a14265196a43a541051506054419582651545d24615215154419e551545a355554005558540415500715141951695f9100415e521445250195551559540021415d5f311590a64150105122a1a15815155115462455490614157149,0),
  (0xa0191685954543544905265c502558041206550972b6b454a897004c5145168588145258539167200847192615414548525355d1058518e403050540959001506113415426991d39112445ea1a456110a444d4811b4113515619924455501914,0),
  (0x8c451d0556a4494864048549005514a5800140909459593352449413656612a48c5cc801119db96650c509566204193514125102855aa162825906a51417095cdd1029144106452d56650045060500555d45155c6141610405145045d06b9412,0),
  (0x5217d51069461185a9681910955950411404d8512e445514459844545688044155444485544a1144f49105055159414655d05448041915150d10155251c015505875829654055194955ca50a0188d165215754998d98c6c05405497115552298,0),
  (0x79701516465d541200145194655914495025a49591561411484140484544401560461104402a54909625694462455114454054069495505481015141145e061544170075520a954935655445004c596551155901895541a4145b541601244616,2),
  (0xaa0091413e51265119354654954502541b69025504511410d111766e560209615105555c0559645051428a5725d8ae41459214125894e6419160525a456156166522891294aa0064410299144a605171b085940015009a141324235111940139,0),
  (0x50151119d502184444511d128c955418545219611184741698510458454a6cc558596391511149857405449140514b14549544151095659100545085041541a542642d600542208853144d52459450a49ac01444561859299155544458315604,0),
  (0x7675910969219571aaa947504551390156115596d5145045524194b01652414952a55fd575984a456559215669778454415457666540195246444550150901296c525f45344104869b3379e42916b5246592a844060144011a0227584a488461,0),
  (0x555950503655695781155957166484d25595100e545516541184707624566114475515281801581a1d45141161a81145055804495044363459152161054455495a2d70c84050b6506005150058545e4a44971452499055454115151065990540,1),
  (0x182455b68011266155594165254542105301597900158552d019d5556494541541193195512561291955664670855844555555010495554290460551161a5510545246505560456045059516451655645182d141144045106651a44429407114,0),
  (0x196d55195910f020490571a15796609056411c51401585528a405144756105944450524521565511010055595a55566617b56450025155486154454e61054141461110585a64058551254903918998a4555195503154214124694054561c2558,0),
  (0x702642060a445001644104d05152a2591c746471540114a9849664196454519a0540a045008c0c99d41014462540c44151b50a24515619949884a616506105410005104a01695544945556414509151579190518609956568029218544131446,1),
  (0x810299531128549292555561420584441654042546694a60655d40505111511950026510049554991609655515271059514555108110146550111d916aa050110a552181555b40a156058d5a9566590551a954544a965004e157755554004106,1),
  (0x558c1905951540595011555511c16a1845a64555145646114140155054406964894a9919535f455545cd410155464841515055014820500058595164510501114565475544254275451451745b5446455055149555a26a400454985145141469,0),
  (0x53754142551005459a1555c92155550950645455d595464259110864068c2245814655468695541151801228987c45081605549554029958005951145762495406115183127a4a925a04465524525008574562450245a82a901455a6449e5246,0),
  (0x55455468951466441118955555d56594401153156910507054900141657545c104446516510525529a150474900541541d54b514515041a8418111055d86468235668556450445912415461140911539844011a41190045d51c140b59d014991,0),
  (0x51644500415055590520162854555404615012595b1454d4b41a5a610851465004801259552123355006015285090856062459404610445755555914071199555154541a0591429489155585d94454451950565591458214954785171a108414,0),
  (0x5985915702145655ba4051005150451901486451555954b145e5644446115590516212d46209554518401540522061491a18105990584641490404558249785855685110155b0014144c8989186a99194b5c005650f645511554166146411951,0),
  (0x550855554d1d8609995756590214016851a51410844554549858a15029a10105411354154556651509002150115457c5c42194465155454542051996d7524511552454502665544797901515655550071514611829bd55615044631954958509,0),
  (0x465505505f04525054df00d6a8941665555554190002115115d0a915551560245810055611567595045516889385521906b64205145514509a7e19546a00948a50265064645524056615554515491015418959806b194144148911c2502a1915,0),
  (0xa585a163809541455525115c92690541002d4b1021510549100116118554444110a54095115540555c818405555050450945a0146114510a5815052545546565d2144541520154478512daba983655580560a525145006054915675405461049,0),
  (0x65482525551191208168c1444209a354598545005e45144b051401515624d5515505549121c9c4141a695641515415500c5115995e10715557156555245d015345455c18059351858855140411441454011e0a249510852244595054995a4545,1),
  (0x51485e95444955850145c32605d41856854491400141b245245541145a165405640475d546e51541154448465945415991d4b555b53325a5b6d5d5440005d0d1615815495050091a59d5421985929964751441550240600541555357151dd401,0),
  (0x965025419995551415904655561545a5540501124265114466591e9170761189516913688728195157506554459e4106495855941915032050264452560950449597940541970025225a05505100565465611445096a15546048521789055215,0),
  (0x62541559719511015528068a09144412547e4a04905044545550c4961051518687155a5011450854599556291850216a54682401056a411106955244409a049a09505852601505490451944a01015510466a699211115905016b45451509142d,0),
  (0x559412541685355699801540259651815112646440109195150a451d6545c55555958415940182612a165415479146b36522554451501248565c4ca5642d6d755880646704105105098465224270b050655842600154a459272900d659444185,0),
  (0x5264854913000a6190722455050561008698855554831462574421006551c462154520554149b42916145650041666854d2440504585415080545514445940856151a40554994154556015461055011158516455551554864485854415019111,0),
  (0x5c4e95445cb1154520d051585985564584552455592642645551119dc412595154492d24499051a65160152410092956a9176112411150b42104405596579550e5565444055226095888471e0651145685524c56561610155615494695409006,1),
  (0x50454946155975250c55514481654876ca564449154044051545575e15405955150a4a41904402804261c19539585065502145052165554115128960510899591510501685295142116410254055599901590444685115104172554544064596,0)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private theorem checked0 : series false 384 768 totals0 40000 := by
  iterate 847
    refine And.intro ?_ ?_
    · decide +kernel
  trivial



set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private theorem checked1 : series false 384 768 totals1 499620928 := by
  iterate 848
    refine And.intro ?_ ?_
    · decide +kernel
  trivial


set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private theorem part2 : Bound false 999791680 999999040 1 :=
  certify false 135 768 999791680 1 307263485176014821672106523238025779234334236525487960300500511554770129006184020 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private theorem part3 : Bound false 999999040 1000000002 0 :=
  certify false 1 481 999999040 0 3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private theorem range0 : Bound false 40000 499620928 436 := by
  exact series_bound false 384 768 totals0 40000 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) checked0

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private theorem range1 : Bound false 499620928 999791680 401 := by
  exact series_bound false 384 768 totals1 499620928 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) checked1

private theorem batch : Bound false 40000 1000000002 838 := (merge range0 (merge range1 (merge part2 part3)))

end DecimalOrbit

theorem omp1 : OMA.R_oeis_a131615_R1_H1_R1.H1 := by
  exact DecimalOrbit.finish false 40000 1000000002 838 (by decide) (by intro k lo hp; change k%2 = 0 at hp; omega) DecimalOrbit.batch

end OMAOuterCase1


namespace OMAOuterCase2


/- The binary modular power proof follows IvanWest33’s merged reduction
   oeis-a131615.R1.H1.R1, Apache-2.0. -/

namespace DecimalOrbit
open OMAOuterCase1.DecimalOrbit
def bcd : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, v => v%10 + 16*bcd n (v/10)

def rep : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n+1, b, v => v + b * rep n b v

/-- A low bit in each hexadecimal digit records a decimal borrow. -/
def corr (mask x raw : Nat) := Nat.land mask (Nat.xor x (Nat.shiftRight (Nat.xor x raw) 4))

private theorem join_and {w a b c d : Nat} (ha : a < 2^w) (hc : c < 2^w) :
    (a + 2^w*b) &&& (c + 2^w*d) = (a &&& c) + 2^w * (b &&& d) := by
  let v := (a + 2^w*b) &&& (c + 2^w*d)
  have hm : v % 2^w = a &&& c := by
    simp [v, Nat.and_mod_two_pow, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt, *]
  have hd : v / 2^w = b &&& d := by
    simp [v, Nat.and_div_two_pow, Nat.add_mul_div_left, Nat.div_eq_of_lt, *]
  simpa only [← hm, ← hd] using (Nat.mod_add_div v (2^w)).symm

private theorem corr_rec (n x raw : Nat) :
    corr (1+16*n) x raw =
      ((x%2 + (x/16)%2 + (raw/16)%2)%2) + 16*corr n (x/16) (raw/16) := by
  let v := x ^^^ ((x ^^^ raw) >>> 4)
  have hv : corr (1+16*n) x raw = (1 &&& (v%16)) + 16*(n &&& (v/16)) := by
    convert join_and (w:=4) (a:=1) (b:=n) (c:=v%16) (d:=v/16) (by decide) (Nat.mod_lt _ (by decide)) using 1
    · simp [corr, v, Nat.mod_add_div]
    · rfl
  rw [hv, Nat.one_and_eq_mod_two]
  have h : v / 16 = (x / 16) ^^^ (((x / 16) ^^^ (raw / 16)) >>> 4) := by
    simp only [v, show (16:Nat) = 2^4 from rfl, Nat.xor_div_two_pow,
      Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, Nat.xor_div_two_pow]
  rw [h]
  change (v%16)%2 + _ = _ + _
  congr 1
  simp only [v, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 16), Nat.xor_mod_two_eq,
    Nat.shiftRight_eq_div_pow,
    Nat.xor_div_two_pow]
  change (x + ((x/16) ^^^ (raw/16))) % 2 = _
  rw [Nat.add_mod, Nat.xor_mod_two_eq]
  omega

private theorem carry (n v c : Nat) (hc : c ≤ 8) :
    ∃ u, 15*bcd n v + c = bcd n (9*v+c) + 6*corr (rep n 16 1) (bcd n v) (15*bcd n v+c)
      + 16^n * u := by
  induction n generalizing v c with
  | zero => exact ⟨c, by simp [bcd, corr, rep]⟩
  | succ n ih =>
    let d := v%10
    let t := v/10
    let q := (9*d+c)/10
    have hd : d < 10 := Nat.mod_lt _ (by decide)
    have hq : q ≤ 8 := by dsimp [q]; omega
    have hx : v = d + 10*t := (Nat.mod_add_div _ _).symm
    have hq' : (15*d+c)/16 = q := by dsimp [q]; omega
    have hr : (15*d+c)%16 = (9*d+c)%10 + 6*((d%2+q%2)%2) := by
      dsimp [q]
      omega
    have hraw : (15*(d+16*bcd n t)+c)/16 = 15*bcd n t+q := by omega
    have hpar : ((d+16*bcd n t)%2 + ((d+16*bcd n t)/16)%2 +
        ((15*(d+16*bcd n t)+c)/16)%2)%2 = (d%2+q%2)%2 := by
      rw [hraw, show (d+16*bcd n t)/16 = bcd n t by omega]
      omega
    have hdiv : (9*v+c)/10 = 9*t+q := by dsimp [q]; omega
    have hrem : (9*v+c)%10 = (9*d+c)%10 := by omega
    obtain ⟨u, hu⟩ := ih t q hq
    refine ⟨u, ?_⟩
    simp only [bcd, rep, hdiv, hrem, corr_rec, pow_succ']
    change 15*(d+16*bcd n t)+c = _ + 6*(_ + 16*corr _ ((d+16*bcd n t)/16)
      ((15*(d+16*bcd n t)+c)/16)) + _
    rw [hpar, hraw, show (d+16*bcd n t)/16 = bcd n t by omega]
    rw [Nat.mul_assoc 16 (16^n) u]
    omega

def D : Nat := 2^512
def B : Nat := 2^516
def ones : Nat := rep 128 16 1
def bits (x r : Nat) := x ^^^ ((x ^^^ r) >>> 4)

private theorem bcd_bound (n v : Nat) : bcd n v < 16^n := by
  induction n generalizing v with
  | zero => simp [bcd]
  | succ n ih =>
    simp only [bcd, pow_succ']
    have := ih (v/10)
    omega

private theorem maskLow {a u v : Nat} (ha : a < D) (h : u % D = v % D) :
    a &&& u = a &&& v := by
  have e (z : Nat) : a &&& z = a &&& (z % D) := by
    rw [← Nat.mod_eq_of_lt (lt_of_le_of_lt Nat.and_le_left ha), D, Nat.and_mod_two_pow,
      Nat.mod_eq_of_lt (show a < 2^512 from ha)]
  rw [e u, e v, h]

private theorem masked (a m v low high : Nat) (ha : a < D) (hh : v/B=high)
    (hl : v%D=low%D) : (a+B*m) &&& v = (a &&& low) + B*(m &&& high) := by
  have h := join_and (w:=516) (a:=a) (b:=m) (c:=v%B) (d:=v/B)
    (lt_trans ha (by decide +kernel : D < B)) (Nat.mod_lt _ (by decide +kernel))
  change (a+B*m) &&& ((v%B)+B*(v/B)) = (a &&& (v%B)) + B*(m &&& (v/B)) at h
  rw [Nat.mod_add_div] at h
  rw [h, hh, maskLow ha (v:=low) (by rw [Nat.mod_mod_of_dvd _ (by decide +kernel : D ∣ B), hl])]

private theorem split_high (x h : Nat) (hx : x < B) : (x+B*h)/B = h := by
  rw [Nat.add_mul_div_left _ _ (by decide +kernel), Nat.div_eq_of_lt hx, Nat.zero_add]

private theorem split_low (x h : Nat) (w : Nat) (hw : w ∣ B) :
    (x+B*h)%w = x%w := Nat.ModEq.add_left_cancel' 0 (by
      simpa using (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hw h)).add_left x)

private theorem bits_high (x r : Nat) :
    bits x r / B = bits (x/B) (r/B) := by
  simp only [bits, B, Nat.xor_div_two_pow, Nat.shiftRight_eq_div_pow,
    Nat.div_div_eq_div_mul, Nat.xor_div_two_pow]
  rw [Nat.mul_comm ((2:Nat)^4)]

private theorem shr_low (x y w : Nat) (h : x % (2^w*D) = y % (2^w*D)) :
    (x >>> w)%D = (y >>> w)%D := by
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, ← Nat.mod_mul_right_div_self x,
    ← Nat.mod_mul_right_div_self y, h]

private theorem bits_low (x r hi hr : Nat) :
    bits (x+B*hi) (r+B*hr) % D = bits x r % D := by
  have hx : (x+B*hi)%D = x%D := split_low _ _ _ (by decide +kernel)
  have he : ((x+B*hi) ^^^ (r+B*hr)) % B = (x ^^^ r)%B := by
    simp only [B, Nat.xor_mod_two_pow, Nat.add_mul_mod_self_left]
  simpa only [bits, D, Nat.xor_mod_two_pow] using
    congrArg₂ (fun a b : Nat => a ^^^ b) hx (shr_low _ _ 4 (by rw [show 2^4*D = B by decide +kernel]; exact he))

/-- Multiplication by fifteen produces the carries for decimal multiplication by nine.
    Each borrowing digit requires a correction of six before dropping the guard digit. -/
def step (digits body x : Nat) : Nat :=
  let raw := 15*x
  Nat.land body (Nat.sub raw (6*corr digits x raw))
def packed : List Nat → Nat
  | [] => 0
  | v::vs => bcd 128 v + B*packed vs

private theorem bound128 (v : Nat) : bcd 128 v < D := by
  rw [show D = 16^128 by decide +kernel]
  exact bcd_bound _ _

private theorem raw_bound (v : Nat) : 15*bcd 128 v < B := by
  have := bound128 v
  have : B = 16*D := by decide +kernel
  omega

set_option maxRecDepth 3000 in
private theorem step_aux (vs : List Nat) :
    ∃ z, 15*packed vs = z + 6*corr (rep vs.length B ones) (packed vs) (15*packed vs) ∧
      packed (vs.map (9*·)) = rep vs.length B (D-1) &&& z := by
  induction vs with
  | nil => exact ⟨0, by decide +kernel⟩
  | cons v vs ih =>
    obtain ⟨z, hz, hz'⟩ := ih
    obtain ⟨u, hu⟩ := carry 128 v 0 (by decide)
    simp only [Nat.add_zero] at hu
    change 15*bcd 128 v = bcd 128 (9*v) + 6*corr ones (bcd 128 v) (15*bcd 128 v)
      + 16^128*u at hu
    rw [show 16^128 = D from by decide +kernel] at hu
    let y := bcd 128 (9*v) + D*u
    have hy : y < B := by have := raw_bound v; dsimp [y]; omega
    have hLo : bcd 128 v < B := lt_trans (bound128 _) (by decide +kernel)
    have hm : ones < D := by decide +kernel
    let x := bcd 128 v
    let h := packed vs
    have split : 15*(x+B*h) = 15*x + B*(15*h) := by ring
    have hc : corr (ones+B*rep vs.length B ones) (x+B*h) (15*(x+B*h)) =
        corr ones x (15*x) + B*corr (rep vs.length B ones) h (15*h) := by
      rw [split]
      change (ones+B*_) &&& bits _ _ = (ones &&& bits _ _) + B*(_ &&& bits _ _)
      apply masked _ _ _ _ _ hm
      · rw [bits_high, split_high _ _ hLo, split_high _ _ (raw_bound v)]
      · apply bits_low
    refine ⟨y + B*z, ?_, ?_⟩
    · change 15*(x+B*h) = y+B*z + 6*corr (ones+B*rep vs.length B ones) (x+B*h) (15*(x+B*h))
      rw [hc, split]
      change 15*h = _ at hz
      have e : 15*x = y + 6*corr ones x (15*x) := by dsimp [x,y]; omega
      calc
        _ = (y+6*corr ones x (15*x)) + B*(z + 6*corr (rep vs.length B ones) h (15*h)) := congrArg₂ (fun a b : Nat => a+B*b) e hz
        _ = _ := by ring
    · change bcd 128 (9*v) + B * packed (vs.map (9*·)) =
        (D-1+B*rep vs.length B (D-1)) &&& (y+B*z)
      rw [masked (D-1) _ (y+B*z) (bcd 128 (9*v)) z (by decide +kernel)
        (split_high _ _ hy) (by dsimp [y]; simp [split_low _ _ _ (by decide +kernel : D ∣ B),
          Nat.add_mul_mod_self_left])]
      rw [hz', Nat.and_comm (D-1), D, Nat.and_two_pow_sub_one_eq_mod,
        Nat.mod_eq_of_lt (show bcd 128 (9*v) < 2^512 from bound128 _)]

private theorem step_correct (vs : List Nat) :
    step (rep vs.length B ones) (rep vs.length B (D-1)) (packed vs) = packed (vs.map (9*·)) := by
  obtain ⟨z,h,e⟩ := step_aux vs
  change _ &&& (15*packed vs - 6*corr (rep vs.length B ones) (packed vs) (15*packed vs)) = _
  rw [show 15*packed vs - 6*corr (rep vs.length B ones) (packed vs) (15*packed vs) = z by omega]
  exact e.symm
def marked (digits x : Nat) := (8*digits) &&& ((x+digits) ^^^ x)

private theorem marker_rec (n v : Nat) :
    marked (rep (n+1) 16 1) (bcd (n+1) v) =
      (if v%10=7 then 8 else 0) + 16*marked (rep n 16 1) (bcd n (v/10)) := by
  let d := v%10
  let h := bcd n (v/10)
  let m := rep n 16 1
  have hd : d < 10 := Nat.mod_lt _ (by decide)
  let z := ((d+16*h)+(1+16*m)) ^^^ (d+16*h)
  have za : (d+16*h)+(1+16*m) = (d+1)+16*(h+m) := by ring
  have zh : z/16 = (h+m) ^^^ h := by
    change z/2^4 = _
    simp only [z, za, Nat.xor_div_two_pow]
    change ((d+1+16*(h+m))/16 ^^^ ((d+16*h)/16)) = _
    rw [show (d+1+16*(h+m))/16 = h+m by omega, show (d+16*h)/16 = h by omega]
  have zl : z%16 = (d+1) ^^^ d := by
    change z%2^4 = _
    simp only [z, za, Nat.xor_mod_two_pow]
    change ((d+1+16*(h+m))%16 ^^^ ((d+16*h)%16)) = _
    rw [show (d+1+16*(h+m))%16 = d+1 by omega, show (d+16*h)%16 = d by omega]
  have lo := (by decide : ∀ i : Fin 10, (8 &&& ((i.val+1) ^^^ i.val)) =
      (if i.val=7 then 8 else 0)) ⟨d,hd⟩
  have hx := join_and (w:=4) (a:=8) (b:=8*m) (c:=z%16) (d:=z/16)
    (by decide) (Nat.mod_lt _ (by decide))
  change (8+16*(8*m)) &&& (z%16+16*(z/16)) = _ at hx
  rw [Nat.mod_add_div, zl, zh, lo] at hx
  change 8*(1+16*m) &&& z = _
  rwa [show 8*(1+16*m) = 8+16*(8*m) by ring]

def absent : Nat → Nat → Bool
  | 0, _ => true
  | n+1, v => decide (v%10 ≠ 7) && absent n (v/10)

private theorem flag_zero (n v : Nat) :
    marked (rep n 16 1) (bcd n v) = 0 ↔ absent n v = true := by
  induction n generalizing v with
  | zero => simp [marked,rep, bcd, absent]
  | succ n ih => rw [marker_rec]; by_cases e : v%10=7 <;> simp [absent,e,ih]

/-- Subtracting the marked digits leaves the guard bit set exactly in the lanes with no seven. -/
def miss (lo hi ds x : Nat) := lo &&& ((hi - marked ds x) >>> 512)

def counts : List Nat → Nat
  | [] => 0
  | v::vs => (absent 128 v).toNat + B*counts vs

set_option maxRecDepth 3000 in
private theorem mark_aux (vs : List Nat) :
    ∃ z, rep vs.length B D = z + (marked (rep vs.length B ones) (packed vs)) ∧
      rep vs.length B 1 &&& (z >>> 512) = counts vs := by
  induction vs with
  | nil => exact ⟨0, by decide +kernel⟩
  | cons v vs ih =>
    obtain ⟨z,hz,he⟩ := ih
    let x := bcd 128 v
    let f := marked ones x
    have hf : f < D := lt_of_le_of_lt Nat.and_le_left (by decide +kernel : 8*ones < D)
    have h0 : D-f < B := lt_of_le_of_lt (Nat.sub_le _ _) (by decide +kernel)
    have hx : x < B := lt_trans (bound128 _) (by decide +kernel)
    have hflags : marked (ones+B*rep vs.length B ones) (x+B*packed vs) =
        f+B*(marked (rep vs.length B ones) (packed vs)) := by
      let m := rep vs.length B ones
      let h := packed vs
      change (8*(ones+B*m)) &&& (((x+B*h)+(ones+B*m)) ^^^ (x+B*h)) = _
      rw [show 8*(ones+B*m) = (8*ones)+B*(8*m) by ring,
        show (x+B*h)+(ones+B*m) = (x+ones)+B*(h+m) by ring]
      apply masked _ _ _ ((x+ones) ^^^ x) ((h+m) ^^^ h) (by decide +kernel)
      · unfold B
        rw [Nat.xor_div_two_pow]
        change ((x+ones+B*(h+m))/B ^^^ ((x+B*h)/B)) = _
        rw [split_high _ _ (by have := bound128 v; have : ones < D := by decide +kernel
                               have : 2*D < B := by decide +kernel
                               dsimp [x]; omega), split_high _ _ hx]
      · simp only [D, Nat.xor_mod_two_pow]
        rw [split_low _ _ _ (by decide +kernel), split_low _ _ _ (by decide +kernel)]
    refine ⟨(D-f)+B*z, ?_, ?_⟩
    · change D+B*rep vs.length B D = ((D-f)+B*z)+marked (ones+B*rep vs.length B ones) (x+B*packed vs)
      rw [hflags, hz, Nat.mul_add]
      omega
    · let a := D-f+B*z
      have ha : a/B = z := split_high _ _ h0
      have heq := join_and (w:=516) (a:=1) (b:=rep vs.length B 1)
        (c:=(a >>> 512)%B) (d:=(a >>> 512)/B) (by decide +kernel) (Nat.mod_lt _ (by decide +kernel))
      change (1+B*rep vs.length B 1) &&& ((a >>> 512)%B+B*((a >>> 512)/B)) = _ at heq
      rw [Nat.mod_add_div] at heq
      change (1+B*rep vs.length B 1) &&& (a >>> 512) = _
      rw [heq]
      have hh : (a >>> 512)/B = z >>> 512 := by
        rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul,
          Nat.mul_comm, ← Nat.div_div_eq_div_mul, ha]
      rw [hh,he,Nat.one_and_eq_mod_two,Nat.mod_mod_of_dvd _ (by decide +kernel : 2 ∣ B)]
      rw [Nat.shiftRight_eq_div_pow]
      change a/D%2 + B*counts vs = (absent 128 v).toNat + B*counts vs
      congr 1
      have hs : a/D = (D-f)/D + 16*z := by
        dsimp [a]
        rw [show B*z = D*(16*z) by rw [show B = D*16 by decide +kernel, Nat.mul_assoc],
          Nat.add_mul_div_left _ _ (by decide +kernel)]
      rw [hs]
      have iz := flag_zero 128 v
      change f=0 ↔ _ at iz
      by_cases e : f=0
      · simp [e,iz.mp e, Nat.div_self (by decide +kernel : 0<D)] <;> omega
      · have t : (D-f)/D = 0 := Nat.div_eq_of_lt (by omega)
        have hfalse : absent 128 v = false := Bool.eq_false_iff.mpr (fun h => e (iz.mpr h))
        simp [t,hfalse] <;> omega

private theorem miss_correct (vs : List Nat) :
    miss (rep vs.length B 1) (rep vs.length B D) (rep vs.length B ones) (packed vs) = counts vs := by
  obtain ⟨z,h,he⟩ := mark_aux vs
  unfold miss
  rwa [show rep vs.length B D - (marked (rep vs.length B ones) (packed vs)) = z by omega]

set_option maxRecDepth 3000 in
private theorem counts_mod (vs : List Nat) :
    counts vs ≡ vs.countP (absent 128) [MOD B-1] := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    have hB : B ≡ 1 [MOD B-1] := by decide +kernel
    have hc := (hB.mul ih).add_left (absent 128 v).toNat
    cases he : absent 128 v <;> simpa [counts, List.countP_cons, add_comm, he] using hc

def scan (twice : Bool) (digits body lo hi : Nat) : Nat → Nat → Nat → Nat :=
  Nat.rec (fun _ acc => acc) fun _ next x acc =>
    let y := step digits body x
    next (if twice then step digits body y else y) (acc + miss lo hi digits x)

def stride (twice : Bool) := if twice then 4 else 2

def cover (s : Nat) : Nat → List Nat → List Nat
  | 0, _ => []
  | n+1, xs => xs ++ cover s n (xs.map (·+s))

def pow3 (k : Nat) : Nat := 3^k
def good (k : Nat) := absent 128 (pow3 k)

set_option maxRecDepth 3000 in
private theorem scan_sound (t : Bool) (n : Nat) (xs : List Nat) (a : Nat) :
    scan t (rep xs.length B ones) (rep xs.length B (D-1)) (rep xs.length B 1)
        (rep xs.length B D) n (packed (xs.map pow3)) a ≡
      a + (cover (stride t) n xs).countP good [MOD B-1] := by
  induction n generalizing a xs with
  | zero => simp [scan,cover, Nat.ModEq.refl]
  | succ n ih =>
    let vs := xs.map pow3
    have len : vs.length = xs.length := List.length_map _
    have hm := miss_correct vs
    rw [len] at hm
    have st := step_correct vs
    rw [len] at st
    have st' := step_correct (vs.map (9*·))
    simp only [List.length_map, len] at st'
    have e : (if t then step (rep xs.length B ones) (rep xs.length B (D-1))
        (step (rep xs.length B ones) (rep xs.length B (D-1)) (packed vs))
        else step (rep xs.length B ones) (rep xs.length B (D-1)) (packed vs)) =
        packed ((xs.map (·+stride t)).map pow3) := by
      cases t
      · rw [if_neg (by decide), st]
        apply congrArg packed
        simp only [vs, List.map_map]
        apply List.map_congr_left
        intro k _
        change 9*3^k = 3^(k+2)
        rw [pow_add, Nat.mul_comm]; rfl
      · rw [if_pos rfl, st, st']
        apply congrArg packed
        simp only [vs, List.map_map]
        apply List.map_congr_left
        intro k _
        change 9*(9*3^k) = 3^(k+4)
        rw [pow_add, Nat.mul_comm (3^k), ← Nat.mul_assoc]; rfl
    have hnext := ih (xs.map (·+stride t)) (a+counts vs)
    simp only [List.length_map] at hnext
    change scan t _ _ _ _ n _ (a+miss _ _ _ (packed vs)) ≡ _ [MOD B-1]
    rw [hm,e]
    apply hnext.trans
    rw [cover, List.countP_append]
    have ha := ((counts_mod vs).add_left a).add_right ((cover (stride t) n
      (xs.map (·+stride t))).countP good)
    simpa only [vs, List.countP_map, ← Nat.add_assoc, show (absent 128 ∘ pow3) = good from rfl] using ha

def M : Nat := 10^128

private theorem bcd_mod (n v : Nat) : bcd n (v % 10^n) = bcd n v := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    simp only [bcd, pow_succ', Nat.mod_mul_right_div_self,
      Nat.mod_mod_of_dvd _ (dvd_mul_right 10 _), ih]

def line : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | n+1, k, g => k :: line n (k+g) g



def seeds : Nat → Nat → Nat → Nat :=
  Nat.rec (fun _ _ => 0) fun _ prev x f =>
    Nat.add (bulk128 x) (Nat.shiftLeft (prev (Nat.mod (Nat.mul x f) M) f) 516)

set_option maxRecDepth 100000 in
private theorem seed_correct (n k g : Nat) :
    seeds n (pow3 k % M) (pow3 g % M) = packed ((line n k g).map pow3) := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    have e : (pow3 k % M * (pow3 g % M))%M = pow3 (k+g)%M := by
      rw [pow3, pow3, pow3, pow_add, Nat.mul_mod (3^k) (3^g)]
    change bulk128 (pow3 k%M) + (seeds n ((pow3 k%M*(pow3 g%M))%M) (pow3 g%M) <<< 516) = _
    rw [e, ih, Nat.shiftLeft_eq, Nat.mul_comm _ (2^516), bulk_ok (pow3 k%M) (Nat.mod_lt _ (by decide +kernel : 0<M))]
    change bcd 128 (pow3 k%M) + B*_ = bcd 128 (pow3 k) + B*_
    rw [show bcd 128 (pow3 k % M) = _ from bcd_mod 128 (pow3 k)]

def mp : Nat → Nat → Nat :=
  Nat.rec (fun _ => 1) fun _ prev k => (prev (k/2))^2 * (if k%2=0 then 1 else 3) % M

private theorem mp_ok (n k : Nat) (h : k < 2^n) : mp n k = pow3 k % M := by
  induction n generalizing k with
  | zero =>
    have : k=0 := by simpa using h
    subst k
    decide +kernel
  | succ n ih =>
    rw [pow_succ] at h
    change (mp n (k/2))^2 * (if k%2=0 then 1 else 3) % M = 3^k % M
    rw [ih _ (by omega)]
    have e : 3^k = (3^(k/2))^2 * (if k%2=0 then 1 else 3) := by
      by_cases p : k%2=0
      · rw [if_pos p, mul_one, ← pow_mul]; congr 1; omega
      · rw [if_neg p, ← pow_mul, ← pow_succ]; congr 1; omega
    exact ((Nat.mod_modEq _ _).pow 2 |>.mul_right _).trans (congrArg (· % M) e.symm : _)

def spread (n : Nat) := Nat.div (Nat.sub (Nat.shiftLeft 1 (516*n)) 1) (B-1)

private theorem rep_factor (n v : Nat) : rep n B v = rep n B 1 * v := by
  induction n with
  | zero => simp [rep]
  | succ n ih => simp only [rep,ih]; ring

set_option maxRecDepth 3000 in
private theorem rep_geometric (n : Nat) : rep n B 1 * (B-1) + 1 = B^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [rep, pow_succ']
    rw [← ih, add_mul, one_mul, mul_assoc, mul_add, mul_one]
    have : 0 < B := by decide +kernel
    omega

private theorem spread_ok (n : Nat) : spread n = rep n B 1 := by
  change ((1 <<< (516*n))-1)/(B-1) = _
  rw [Nat.shiftLeft_eq, one_mul, pow_mul, ← show B = 2^516 from rfl, ← rep_geometric,
    Nat.add_sub_cancel, Nat.mul_div_cancel _ (by decide +kernel : 0<B-1)]

private theorem aligned (lo z : Nat) : (lo*D) &&& z = (lo &&& (z >>> 512))*D := by
  simp only [D, ← Nat.shiftLeft_eq]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
  by_cases hi : 512 ≤ i
  · simp [hi, show 512+(i-512)=i by omega]
  · simp [hi]

def drive (twice : Bool) (digits body hi : Nat) : Nat → Nat → Nat → Nat :=
  Nat.rec (fun _ a => a) fun _ next x a =>
    let y := step digits body x
    next (if twice then step digits body y else y) (a + (hi &&& (hi - marked digits x)))

private theorem drive_eq (t : Bool) (digits body lo : Nat) (n x a : Nat) :
    drive t digits body (lo*D) n x (a*D) = scan t digits body lo (lo*D) n x a * D := by
  induction n generalizing x a with
  | zero => rfl
  | succ n ih =>
    simp only [drive,scan]
    rw [aligned, ← Nat.add_mul]
    apply ih

/-- A lane checks an arithmetic progression. Adding modulo the lane radix minus one
    adds all lanes, and the tile size bounds the sum strictly below the modulus. -/
def tile (t : Bool) (l w k : Nat) :=
  let mask := spread l
  (drive t (mask*ones) (mask*(D-1)) (mask*D) w
    (seeds l (mp 31 k) (mp 31 (w*stride t))) 0 >>> 512) % (B-1)

private theorem len_line (n k g : Nat) : (line n k g).length = n := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih => simp [line,ih]

private theorem len_cover (n s : Nat) (xs : List Nat) : (cover s n xs).length = n*xs.length := by
  induction n generalizing xs with
  | zero => simp [cover]
  | succ n ih => simp [cover,ih,Nat.succ_mul,Nat.add_comm]

private theorem mem_line (n k g i : Nat) (h : i < n) : k+g*i ∈ line n k g := by
  induction n generalizing k i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => simp [line]
    | succ i =>
      apply List.mem_cons_of_mem
      simpa [Nat.mul_succ,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using ih (k+g) i (by omega)

private theorem mem_cover (s n k i : Nat) (xs : List Nat) (h : k ∈ xs) (hi : i<n) :
    k+s*i ∈ cover s n xs := by
  induction n generalizing xs k i with
  | zero => omega
  | succ n ih =>
    rw [cover, List.mem_append]
    cases i with
    | zero => simpa using Or.inl h
    | succ i =>
      right
      have h' : k+s ∈ xs.map (·+s) := List.mem_map_of_mem h
      simpa [Nat.mul_succ,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using ih (k+s) i _ h' (by omega)

def domain (t : Bool) (a b : Nat) :=
  (Finset.Ico a b).filter fun k => k%stride t = (if t then 1 else 0) ∧ good k = true

def Bound (t : Bool) (a b c : Nat) := (domain t a b).card ≤ c

private theorem merge {t : Bool} {a b c x y : Nat}
    (h : Bound t a b x) (j : Bound t b c y) : Bound t a c (x+y) := by
  have inc : domain t a c ⊆ domain t a b ∪ domain t b c := by
    intro k hk
    obtain ⟨hi,p⟩ := Finset.mem_filter.mp hk
    obtain ⟨l,r⟩ := Finset.mem_Ico.mp hi
    by_cases hc : k < b
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨l,hc⟩,p⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega,r⟩,p⟩)
  exact (Finset.card_le_card inc).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add h j))

set_option maxRecDepth 3000 in
private theorem certify (t : Bool) (l w k c : Nat) (hk : k<2^31)
    (hw : w*stride t < 2^31) (hs : w*l < B-1)
    (hp : k%stride t = (if t then 1 else 0))
    (ok : tile t l w k = c) : Bound t k (k+w*l*stride t) c := by
  let s := stride t
  let xs := line l k (w*s)
  let all := cover s w xs
  have len : xs.length = l := len_line _ _ _
  have inc : domain t k (k+w*l*s) ⊆ (all.filter good).toFinset := by
    intro j hj
    obtain ⟨hi,phase,gd⟩ := Finset.mem_filter.mp hj
    obtain ⟨lo,up⟩ := Finset.mem_Ico.mp hi
    have pe : j%s=k%s := phase.trans hp.symm
    let v := (j-k)/s
    have hspos : 0<s := by cases t <;> decide
    have ej : j = k+s*v := by
      rw [show s*v=j-k from Nat.mul_div_cancel' ((Nat.modEq_iff_dvd' lo).mp pe.symm)]
      omega
    have vlt : v < w*l := by
      apply Nat.lt_of_mul_lt_mul_left (a:=s)
      rw [Nat.mul_comm s (w*l)]
      omega
    have hwp : w>0 := by cases w <;> simp_all
    have hl : v/w < l := by apply (Nat.div_lt_iff_lt_mul hwp).mpr; rwa [Nat.mul_comm]
    have hx := mem_line l k (w*s) (v/w) hl
    have mem := mem_cover s w _ (v%w) xs hx (Nat.mod_lt _ hwp)
    have eq : k+w*s*(v/w)+s*(v%w) = j := by
      calc
        _ = k+s*(v%w+w*(v/w)) := by ring
        _ = j := by rw [Nat.mod_add_div, ← ej]
    exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨eq ▸ mem, gd⟩)
  have ca : (domain t k (k+w*l*s)).card ≤ all.countP good := by
    rw [List.countP_eq_length_filter]
    exact (Finset.card_le_card inc).trans (List.toFinset_card_le _)
  have num := scan_sound t w xs 0
  simp only [len,Nat.zero_add] at num
  have eq : tile t l w k = all.countP good := by
    simp only [tile]
    rw [show (0:Nat) = 0*D by simp, drive_eq, Nat.shiftRight_eq_div_pow]
    change (_ * D / D) % (B-1) = _
    rw [Nat.mul_div_cancel _ (by decide +kernel : 0<D)]
    simp only [spread_ok, ← rep_factor]
    rw [mp_ok _ _ hk, mp_ok _ _ hw, seed_correct]
    change _ = all.countP good % (B-1) at num
    rw [num, Nat.mod_eq_of_lt]
    apply lt_of_le_of_lt List.countP_le_length
    simpa [all,len_cover,len] using hs
  exact ca.trans (by omega)

def series (t : Bool) (l w : Nat) : List Nat → Nat → Prop
  | [], _ => True
  | c::cs, k => tile t l w k = c ∧ series t l w cs (k+w*l*stride t)

private theorem series_bound (t : Bool) (l w : Nat) (cs : List Nat) (k : Nat)
    (hw : w*stride t < 2^31) (hs : w*l < B-1)
    (hk : k+cs.length*(w*l*stride t) < 2^31) (hp : k%stride t = (if t then 1 else 0))
    (ok : series t l w cs k) : Bound t k (k+cs.length*(w*l*stride t)) cs.sum := by
  induction cs generalizing k with
  | nil => simp [Bound,domain]
  | cons c cs ih =>
    obtain ⟨head,tail⟩ := ok
    let jump := w*l*stride t
    have up : k+(cs.length+1)*jump < 2^31 := hk
    rw [Nat.add_mul, Nat.one_mul] at up
    have h1 := certify t l w k c (by omega) hw hs hp head
    have ph : (k+jump)%stride t = (if t then 1 else 0) := by
      dsimp [jump]
      rwa [Nat.add_mul_mod_self_right]
    have h2 := ih (k+jump) (by change k+jump+cs.length*jump < _; omega) ph tail
    have out := merge h1 h2
    change Bound t k (k+(cs.length+1)*jump) (c+cs.sum)
    rw [Nat.add_mul, Nat.one_mul, Nat.add_comm (cs.length*jump), ← Nat.add_assoc]
    exact out

private theorem absent_of_digits (d x : Nat) (h : ∀ i < d, x/10^i%10 ≠ 7) : absent d x := by
  induction d generalizing x with
  | zero => rfl
  | succ d ih =>
    change (decide (x%10 ≠ 7) && absent d (x/10)) = true
    rw [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨by simpa using h 0 (by omega), ih _ ?_⟩
    intro i hi
    simpa only [Nat.div_div_eq_div_mul, pow_succ'] using h (i+1) (by omega)

private theorem finish (t : Bool) (a b c : Nat) (hb : 1000000000 < b)
    (ha : ∀ k : Nat, 40000 ≤ k → k%stride t = (if t then 1 else 0) → a ≤ k)
    (hc : Bound t a b c) :
    ((Finset.Icc 40000 1000000000).filter fun k =>
      k%stride t = (if t then 1 else 0) ∧ ∀ i : Fin 128, 3^k / 10^i.val % 10 ≠ 7).card ≤ c := by
  apply (Finset.card_le_card (t:=domain t a b) ?_).trans hc
  intro k hk
  obtain ⟨hi,phase,ds⟩ := Finset.mem_filter.mp hk
  obtain ⟨lo,up⟩ := Finset.mem_Icc.mp hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨ha _ lo phase, by omega⟩,phase,
    absent_of_digits _ _ (fun i hi => ds ⟨i,hi⟩)⟩



private def totals0 : List Nat := [
  0,1,0,1,0,0,0,0,0,0,0,0,1,0,1,0,0,0,0,0,0,1,0,0,0,0,2,0,1,0,0,0,0,0,0,0,0,1,1,0,0,0,0,2,0,0,0,0,
  0,1,1,1,0,0,0,2,0,0,0,1,0,0,1,1,0,0,1,0,1,0,1,0,1,2,0,0,0,0,0,1,1,2,1,0,0,0,0,0,0,0,0,0,1,0,0,0,
  0,0,1,1,0,0,0,1,0,0,1,1,0,0,0,0,0,0,0,0,0,2,0,0,0,1,0,1,1,0,2,1,0,0,0,0,0,2,0,1,0,0,1,1,0,0,0,0,
  0,1,1,0,0,4,1,0,2,0,0,1,0,0,0,0,1,0,2,1,0,1,0,2,0,0,1,1,1,0,0,0,0,0,0,0,1,0,1,0,0,1,0,0,0,1,2,1,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,2,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,1,1,0,1,0,0,0,1,0,1,0,
  1,0,2,0,0,0,1,0,0,1,1,0,1,0,1,1,0,0,0,0,0,1,0,0,3,1,0,1,0,0,0,1,2,1,0,4,0,2,0,2,0,1,0,1,1,1,0,1,
  1,0,0,1,0,0,0,0,0,0,0,0,0,2,0,1,0,0,1,1,1,1,0,1,0,1,1,0,0,0,0,0,0,1,0,0,0,0,1,0,1,0,0,0,1,0,0,0,
  0,1,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,1,1,0,0,1,0,0,1,0,0,1,0,1,1,1,1,0,0,1,0,0,1,1,0,0,0,0,0,1,0,0,
  0,0,1,0,0,0,0,1,1,0,0,0,0,0,0,1,1,0,0,0,0,0,0,2,1,0,0,1,0,0,1,0,0,1,0,0,1,0,1,0,0,0,0,0,1,0,1,0,
  0,0,0,0,1,1,0,1,1,0,0,0,0,0,0,0,0,0,0,0,0,1,1,0,1,0,0,1,0,0,0,0,0,1,3,0,0,0,1,1,1,0,0,1,0,1,1,0,
  1,0,0,1,0,0,1,0,1,0,0,0,0,1,0,0,0,1,1,0,0,0,0,0,0,1,0,0,0,0,0,0,0,1,2,1,1,0,1,1,0,0,0,0,0,0,1,1,
  0,0,1,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,1,0,1,1,0,0,0,1,0,1,0,1,0,2,0,0,0,0,1,0,0,0,0,0,0,1,0,
  0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,2,0,1,0,0,0,0,1,0,2,0,0,1,0,0,2,0,0,0,0,0,0,1,0,0,1,0,0,0,
  0,1,0,0,1,0,0,0,1,0,0]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private theorem checked0 : series true 384 512 totals0 40001 := by
  iterate 635
    refine And.intro ?_ ?_
    · decide +kernel
  trivial

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private theorem range0 : Bound true 40001 499424321 227 := by
  exact series_bound true 384 512 totals0 40001 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) checked0

private def totals1 : List Nat := [
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,2,0,1,0,0,1,0,1,0,1,0,1,0,0,0,0,1,1,0,1,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,1,1,0,0,0,0,1,0,0,1,0,0,0,0,0,0,1,0,0,
  0,1,0,0,0,0,1,0,1,3,0,1,0,0,0,1,0,0,0,0,0,0,0,1,0,1,0,0,2,0,0,0,0,0,0,1,0,0,1,0,0,0,0,0,1,1,0,0,
  0,1,0,1,0,0,2,0,0,1,0,0,1,1,0,0,0,1,1,1,1,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,1,0,
  0,0,0,0,0,1,0,0,0,1,0,0,1,0,0,0,0,0,1,0,0,0,0,1,1,0,0,0,0,2,0,0,0,0,0,1,0,0,1,0,0,0,1,0,0,1,0,0,
  0,0,0,0,1,1,0,0,0,0,0,3,1,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,1,0,0,1,0,0,0,0,0,0,1,0,0,0,
  1,1,0,1,1,0,0,0,1,0,0,1,0,0,0,0,1,0,2,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,1,0,0,0,0,0,1,0,2,0,1,0,
  1,0,0,0,1,0,0,1,0,0,1,0,0,0,1,0,0,1,0,1,1,0,0,1,1,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,1,0,1,1,1,1,0,1,
  1,0,0,0,1,0,0,1,0,1,1,1,0,0,0,0,0,0,0,1,1,0,0,0,0,0,1,0,0,1,0,1,0,0,1,0,0,0,0,1,0,1,0,0,0,0,0,0,
  0,1,0,0,0,0,0,0,0,1,1,1,1,0,0,0,0,0,0,0,2,0,1,0,0,1,0,0,1,0,0,1,0,0,0,0,0,0,2,0,0,1,1,0,0,0,1,0,
  1,0,0,0,0,1,0,0,0,0,0,0,0,0,0,1,1,0,0,0,1,1,0,0,0,1,1,1,0,0,1,0,0,0,0,0,0,0,1,0,0,0,1,0,2,0,0,0,
  1,0,1,0,2,0,1,0,2,0,2,0,1,1,0,0,1,2,1,0,1,0,0,1,1,0,0,0,2,0,0,0,0,0,0,2,1,0,1,0,0,0,0,1,0,0,0,0,
  0,1,0,1,1,0,0,0,1,1,0,1,0,0,0,0,1,2,0,1,0,1,0,0,1,1,0,0,1,0,2,2,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,2,1,0,1,0,2,0]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private theorem checked1 : series true 384 512 totals1 499424321 := by
  iterate 636
    refine And.intro ?_ ?_
    · decide +kernel
  trivial

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private theorem range1 : Bound true 499424321 999595073 197 := by
  exact series_bound true 384 512 totals1 499424321 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) checked1

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private theorem part2 : Bound true 999595073 999998529 0 :=
  certify true 197 512 999595073 0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private theorem part3 : Bound true 999998529 1000000001 0 :=
  certify true 1 368 999998529 0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem batch : Bound true 40001 1000000001 424 := (merge range0 (merge range1 (merge part2 part3)))

end DecimalOrbit

theorem omp2 : OMA.R_oeis_a131615_R1_H1_R1.H2 := by
  exact DecimalOrbit.finish true 40001 1000000001 424 (by decide) (by intro k lo hp; change k%4 = 1 at hp; omega) DecimalOrbit.batch

end OMAOuterCase2


theorem OMA.solution : OMA.R_oeis_a131615_R1.H1 :=
  OMA.R_oeis_a131615_R1_H1_R1.main OMAOuterCase1.omp1 OMAOuterCase2.omp2
