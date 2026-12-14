import OMAReductions.R_Erdos848_erdos_848_R3
/-! Finite range N ≤ 986746 of Erdős 848 by kernel-checked greedy colouring certificates.
Small-colouring certificates and soundness are adapted from MacchaCat/erdos848, commit
99b8d9bf40fdd090a2a117328c5707ca21ec748e (Apache-2.0); condensed greedy replay by the math06 worker. -/
/- Small-colouring certificates and soundness adapted from MacchaCat, Erdos848. -/
namespace ErdosComp

def minFacAux (n : Nat) : Nat → Nat → Nat
  | _, 0 => n
  | k, f + 1 => if n < k * k then n else if n % k == 0 then k else minFacAux n (k + 2) f
def isPrimeB (n : Nat) : Bool :=
  if n < 2 then false else if n % 2 == 0 then n == 2 else minFacAux n 3 n == n
def PS4 : Nat :=
  59490679579998635868564022242503445659680322440679327938309703916140405638383434744833220555452130558140772894046169700747186409941317550665821619479140098743288335106272856533978719769677794737287419461899922456614256826709727133515885581878614846298251428096512495590545989536239739285290509870860732435109794045491640561011775744617218426011793283330497878491137999673760740717904979730106994180691956740996319139767941335979146924614249205862051182094081815447356600355657858936442589201739350474320966093143098768914226528498860747050474426418211313776073365498029087492308102876323562641651940555529817223923967479711293692697592800750806084802623966596666156361791014935954720420383555300213829134029560826306201326905674141090667002959274513478562033467485802590354539887133866434256562999666615074220857502563011098759348850149774083443643246907501430076141377431759984926248272553982527014011245310690986644461251576837779050124866641531488351016070300247918750613207952783437248236577750579092103591540592540838395240861443615842939673889972504776455114767522430347610500271801944701491874649306605557851914677316523034726044356368337787113190245601235705959816327016988315321850324065292964680148884818699916224411245926491625245571963741062587277736372090007125908660590314049976206281064703285728879581199596401313352724403492043120507597057004633720111008838673185885941472392623805512709896864520875740497617898566981218781313900004406341154884180472153171064617953661517880143988867189622824081729539392205701820144922307223627345876707465251206005262622236311161449785941834002795854996108322186230425179217618301526151712928790928933798369678844576216735378555233905935973195721247604933753363412045618703247367192610615234835041956551569232557323060407648325565048712478527583315981204846341857095134567470182330491262285172727037299211391244340592936174221176781260586188162350081192408213470101717320475998863222409777310443027421196981193126541663212124245716187453863438039402316877152286468198891603632606578778749292403571792687832081974134637014026451921536576338243322267400651083805535119025415817887075652758045539565968044552126338330231434466204888993650859153585380124240540573308417330478048240203241631072371322849430883727355239704116556046700749530006852187064160849175332758172150251213637470549781080491037088372092203085237973008861896576796238915011886636658033019385943299986285181723378096425117379056207797455963451889971988904466449319007760192467211209692128894691704353648198130409333996534250878389064152054828983825841234644875996912485916827004219887033833599723481903489316488764021700996686817244736947119285629049355809027206179193628292018441744552168286541735687924729198455883895791600170372255284216915442808139396541702893732917062958054499525549626455191658842064247047426187897146172971001949767308335268505414284088528125611263685734457560292833389995980698745893243832547007166243476192958601735336260255598581701267151224204461879782815468518040925292817115377696676461775120750971210951527384637825092221708015393564320979357698186262039029460777050248162599194429941464248920952161182024344007059684970270762248243899640259750891406957836740989312390963091260380990901672119736141666856448171380781556117025832312710039041398538035351795267732240730608951176127282191528457681241590895740457571038936173983449289126574141189374690274057472401359482497502067814596008557725079835212621242944853319496441084441343866446380876967613370281793088540430288658573281302876742323336651987699532240686371751448290351615451932054274752105688318766958111191822471878078268490672607804265064578569581247796205593441336042254502454646980009177290888726099355974892680373341371214123450598691915802122913613669446370194221846225597401405625536693874723700374068542217340621938985167525416725638580266200550048001242788847319217369432802469735271132107428204697172144851088692772696511622350096452418244968500432645305761138012204888798724453956720733374364721511323104353496583927094760495687785031050687852300161433757934364774351673531859394855389527851678630166084819717354779333605871648837631164630550613112327670353108353791304451834904017538583880634608113426156225757314283269948216017294095002859515842577481167417167637534527111130468710

end ErdosComp
namespace ErdosComp
def isSqK (m : Nat) : Bool := Nat.beq (Nat.sqrt m * Nat.sqrt m) m
def sqfK (n : Nat) : Bool :=
  Nat.blt 0 n && Nat.blt n (10007 * 10007 * 10007) &&
    Nat.beq (Nat.gcd (Nat.gcd n PS4) (n / Nat.gcd n PS4)) 1 &&
    !(Nat.blt 1 (n / Nat.gcd n PS4) && isSqK (n / Nat.gcd n PS4))
end ErdosComp
namespace Erdos848
open Finset ErdosComp
def Admissible (A : Finset ℕ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ¬ Squarefree (a * b + 1)
def c7 (N : ℕ) : ℕ := (N + 18) / 25
def Statement (N : ℕ) : Prop :=
  ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N → Admissible A → A.card ≤ c7 N
end Erdos848
namespace Erdos848.ColPack
open ErdosComp
def maskOK (q mask : Nat) := (List.range q).all (fun i => mask.testBit ((i*i)%q))
lemma nonsquare {q mask : Nat} (hq : 0<q) (hm : maskOK q mask = true) {m : Nat} (h : mask.testBit (m%q) = false) : isSqK m = false := by
  apply Bool.eq_false_iff.mpr
  intro he; have hs := Nat.beq_eq.mp he
  have hi := List.all_eq_true.mp hm (m.sqrt%q) (List.mem_range.mpr (Nat.mod_lt _ hq))
  change mask.testBit ((m.sqrt%q*(m.sqrt%q))%q) = true at hi
  rw [← Nat.mul_mod,hs,h] at hi; contradiction
def qm : Nat := 0x2000200000000000002000002000002000010000002000000001000000202000002010002000000000002000000000201000002000012000202000000000002010210000000000002000002000012000000000002000000010000000202000002000002000010000002010000000200010002000002000203000000000002000200010000001002000012000002000000000002000010000000010202000002010012000000000002000000000200000002000002000202000010000002000200000000000002000002010002001000000003000000000000000202000012000002000000000002010010000200000002001002000212000000000002000200010000000002000002000002000010000002010000001000010202000002000002000000000002000000010200000002000012000202000000000002000210000000010002000002010012000000000003000000000000000202000002000002000011000002000000000200000002000002010202000000000002000200000000001002000012000002000000000002010010000000000202000002000012000000000002000000010201000002000002000202000010000002010200000000010002000002000002001000000002000000010000000202000012000002000001000002000010000200010002001002010213
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma maskChecked : maskOK 4032 qm = true := by decide +kernel
def fastSq (n : Nat) : Bool :=
  let g := Nat.gcd n PS4; let m := n/g
  Nat.blt 0 n && Nat.blt n (10007*10007*10007) && Nat.beq (Nat.gcd g m) 1 && !(Nat.blt 1 m && qm.testBit (m%4032) && isSqK m)
lemma fastEq (n : Nat) : fastSq n = sqfK n := by
  unfold fastSq sqfK
  let m := n / n.gcd PS4
  cases he : qm.testBit (m%4032) with
  | false => have hh := nonsquare (q := 4032) (by decide) maskChecked he
             change isSqK m = false at hh
             simp only [← show m = n/n.gcd PS4 from rfl,he,hh,Bool.and_false,Bool.false_and]
  | true => simp only [← show m = n/n.gcd PS4 from rfl,he,Bool.and_true]
end Erdos848.ColPack
namespace ErdosComp
def ps0 : List Nat := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251]
def ps256 : List Nat := [257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509]
def ps512 : List Nat := [521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761]
def ps768 : List Nat := [769,773,787,797,809,811,821,823,827,829,839,853,857,859,863,877,881,883,887,907,911,919,929,937,941,947,953,967,971,977,983,991,997,1009,1013,1019,1021]
def ps1024 : List Nat := [1031,1033,1039,1049,1051,1061,1063,1069,1087,1091,1093,1097,1103,1109,1117,1123,1129,1151,1153,1163,1171,1181,1187,1193,1201,1213,1217,1223,1229,1231,1237,1249,1259,1277,1279]
def ps1280 : List Nat := [1283,1289,1291,1297,1301,1303,1307,1319,1321,1327,1361,1367,1373,1381,1399,1409,1423,1427,1429,1433,1439,1447,1451,1453,1459,1471,1481,1483,1487,1489,1493,1499,1511,1523,1531]
def ps1536 : List Nat := [1543,1549,1553,1559,1567,1571,1579,1583,1597,1601,1607,1609,1613,1619,1621,1627,1637,1657,1663,1667,1669,1693,1697,1699,1709,1721,1723,1733,1741,1747,1753,1759,1777,1783,1787,1789]
def ps1792 : List Nat := [1801,1811,1823,1831,1847,1861,1867,1871,1873,1877,1879,1889,1901,1907,1913,1931,1933,1949,1951,1973,1979,1987,1993,1997,1999,2003,2011,2017,2027,2029,2039]
def ps2048 : List Nat := [2053,2063,2069,2081,2083,2087,2089,2099,2111,2113,2129,2131,2137,2141,2143,2153,2161,2179,2203,2207,2213,2221,2237,2239,2243,2251,2267,2269,2273,2281,2287,2293,2297]
def ps2304 : List Nat := [2309,2311,2333,2339,2341,2347,2351,2357,2371,2377,2381,2383,2389,2393,2399,2411,2417,2423,2437,2441,2447,2459,2467,2473,2477,2503,2521,2531,2539,2543,2549,2551,2557]
def ps2560 : List Nat := [2579,2591,2593,2609,2617,2621,2633,2647,2657,2659,2663,2671,2677,2683,2687,2689,2693,2699,2707,2711,2713,2719,2729,2731,2741,2749,2753,2767,2777,2789,2791,2797,2801,2803]
def ps2816 : List Nat := [2819,2833,2837,2843,2851,2857,2861,2879,2887,2897,2903,2909,2917,2927,2939,2953,2957,2963,2969,2971,2999,3001,3011,3019,3023,3037,3041,3049,3061,3067]
def ps3072 : List Nat := [3079,3083,3089,3109,3119,3121,3137,3163,3167,3169,3181,3187,3191,3203,3209,3217,3221,3229,3251,3253,3257,3259,3271,3299,3301,3307,3313,3319,3323]
def ps3328 : List Nat := [3329,3331,3343,3347,3359,3361,3371,3373,3389,3391,3407,3413,3433,3449,3457,3461,3463,3467,3469,3491,3499,3511,3517,3527,3529,3533,3539,3541,3547,3557,3559,3571,3581,3583]
def ps3584 : List Nat := [3593,3607,3613,3617,3623,3631,3637,3643,3659,3671,3673,3677,3691,3697,3701,3709,3719,3727,3733,3739,3761,3767,3769,3779,3793,3797,3803,3821,3823,3833]
def ps3840 : List Nat := [3847,3851,3853,3863,3877,3881,3889,3907,3911,3917,3919,3923,3929,3931,3943,3947,3967,3989,4001,4003,4007,4013,4019,4021,4027,4049,4051,4057,4073,4079,4091,4093]
def ps4096 : List Nat := [4099,4111,4127,4129,4133,4139,4153,4157,4159,4177,4201,4211,4217,4219,4229,4231,4241,4243,4253,4259,4261,4271,4273,4283,4289,4297,4327,4337,4339,4349]
def ps4352 : List Nat := [4357,4363,4373,4391,4397,4409,4421,4423,4441,4447,4451,4457,4463,4481,4483,4493,4507,4513,4517,4519,4523,4547,4549,4561,4567,4583,4591,4597,4603]
def ps4608 : List Nat := [4621,4637,4639,4643,4649,4651,4657,4663,4673,4679,4691,4703,4721,4723,4729,4733,4751,4759,4783,4787,4789,4793,4799,4801,4813,4817,4831,4861]
def ps4864 : List Nat := [4871,4877,4889,4903,4909,4919,4931,4933,4937,4943,4951,4957,4967,4969,4973,4987,4993,4999,5003,5009,5011,5021,5023,5039,5051,5059,5077,5081,5087,5099,5101,5107,5113,5119]
def ps5120 : List Nat := [5147,5153,5167,5171,5179,5189,5197,5209,5227,5231,5233,5237,5261,5273,5279,5281,5297,5303,5309,5323,5333,5347,5351]
def ps5376 : List Nat := [5381,5387,5393,5399,5407,5413,5417,5419,5431,5437,5441,5443,5449,5471,5477,5479,5483,5501,5503,5507,5519,5521,5527,5531,5557,5563,5569,5573,5581,5591,5623]
def ps5632 : List Nat := [5639,5641,5647,5651,5653,5657,5659,5669,5683,5689,5693,5701,5711,5717,5737,5741,5743,5749,5779,5783,5791,5801,5807,5813,5821,5827,5839,5843,5849,5851,5857,5861,5867,5869,5879,5881]
def ps5888 : List Nat := [5897,5903,5923,5927,5939,5953,5981,5987,6007,6011,6029,6037,6043,6047,6053,6067,6073,6079,6089,6091,6101,6113,6121,6131,6133,6143]
def ps6144 : List Nat := [6151,6163,6173,6197,6199,6203,6211,6217,6221,6229,6247,6257,6263,6269,6271,6277,6287,6299,6301,6311,6317,6323,6329,6337,6343,6353,6359,6361,6367,6373,6379,6389,6397]
def ps6400 : List Nat := [6421,6427,6449,6451,6469,6473,6481,6491,6521,6529,6547,6551,6553,6563,6569,6571,6577,6581,6599,6607,6619,6637,6653]
def ps6656 : List Nat := [6659,6661,6673,6679,6689,6691,6701,6703,6709,6719,6733,6737,6761,6763,6779,6781,6791,6793,6803,6823,6827,6829,6833,6841,6857,6863,6869,6871,6883,6899,6907,6911]
def ps6912 : List Nat := [6917,6947,6949,6959,6961,6967,6971,6977,6983,6991,6997,7001,7013,7019,7027,7039,7043,7057,7069,7079,7103,7109,7121,7127,7129,7151,7159]
def ps7168 : List Nat := [7177,7187,7193,7207,7211,7213,7219,7229,7237,7243,7247,7253,7283,7297,7307,7309,7321,7331,7333,7349,7351,7369,7393,7411,7417]
def ps7424 : List Nat := [7433,7451,7457,7459,7477,7481,7487,7489,7499,7507,7517,7523,7529,7537,7541,7547,7549,7559,7561,7573,7577,7583,7589,7591,7603,7607,7621,7639,7643,7649,7669,7673]
def ps7680 : List Nat := [7681,7687,7691,7699,7703,7717,7723,7727,7741,7753,7757,7759,7789,7793,7817,7823,7829,7841,7853,7867,7873,7877,7879,7883,7901,7907,7919,7927,7933]
def ps7936 : List Nat := [7937,7949,7951,7963,7993,8009,8011,8017,8039,8053,8059,8069,8081,8087,8089,8093,8101,8111,8117,8123,8147,8161,8167,8171,8179,8191]
def ps8192 : List Nat := [8209,8219,8221,8231,8233,8237,8243,8263,8269,8273,8287,8291,8293,8297,8311,8317,8329,8353,8363,8369,8377,8387,8389,8419,8423,8429,8431,8443,8447]
def ps8448 : List Nat := [8461,8467,8501,8513,8521,8527,8537,8539,8543,8563,8573,8581,8597,8599,8609,8623,8627,8629,8641,8647,8663,8669,8677,8681,8689,8693,8699]
def ps8704 : List Nat := [8707,8713,8719,8731,8737,8741,8747,8753,8761,8779,8783,8803,8807,8819,8821,8831,8837,8839,8849,8861,8863,8867,8887,8893,8923,8929,8933,8941,8951]
def ps8960 : List Nat := [8963,8969,8971,8999,9001,9007,9011,9013,9029,9041,9043,9049,9059,9067,9091,9103,9109,9127,9133,9137,9151,9157,9161,9173,9181,9187,9199,9203,9209]
def ps9216 : List Nat := [9221,9227,9239,9241,9257,9277,9281,9283,9293,9311,9319,9323,9337,9341,9343,9349,9371,9377,9391,9397,9403,9413,9419,9421,9431,9433,9437,9439,9461,9463,9467]
def ps9472 : List Nat := [9473,9479,9491,9497,9511,9521,9533,9539,9547,9551,9587,9601,9613,9619,9623,9629,9631,9643,9649,9661,9677,9679,9689,9697,9719,9721]
def ps9728 : List Nat := [9733,9739,9743,9749,9767,9769,9781,9787,9791,9803,9811,9817,9829,9833,9839,9851,9857,9859,9871,9883,9887,9901,9907,9923,9929,9931,9941,9949,9967,9973]
def ps9984 : List Nat := []
def pf0f256 := ps0 ++ ps256
def pf512f768 := ps512 ++ ps768
def pf1024f1280 := ps1024 ++ ps1280
def pf1536f1792 := ps1536 ++ ps1792
def pf2048f2304 := ps2048 ++ ps2304
def pf2560f2816 := ps2560 ++ ps2816
def pf3072f3328 := ps3072 ++ ps3328
def pf3584f3840 := ps3584 ++ ps3840
def pf4096f4352 := ps4096 ++ ps4352
def pf4608f4864 := ps4608 ++ ps4864
def pf5120f5376 := ps5120 ++ ps5376
def pf5632f5888 := ps5632 ++ ps5888
def pf6144f6400 := ps6144 ++ ps6400
def pf6656f6912 := ps6656 ++ ps6912
def pf7168f7424 := ps7168 ++ ps7424
def pf7680f7936 := ps7680 ++ ps7936
def pf8192f8448 := ps8192 ++ ps8448
def pf8704f8960 := ps8704 ++ ps8960
def pf9216f9472 := ps9216 ++ ps9472
def pf9728f9984 := ps9728 ++ ps9984
def pf0x256f512x256 := pf0f256 ++ pf512f768
def pf1024x256f1536x256 := pf1024f1280 ++ pf1536f1792
def pf2048x256f2560x256 := pf2048f2304 ++ pf2560f2816
def pf3072x256f3584x256 := pf3072f3328 ++ pf3584f3840
def pf4096x256f4608x256 := pf4096f4352 ++ pf4608f4864
def pf5120x256f5632x256 := pf5120f5376 ++ pf5632f5888
def pf6144x256f6656x256 := pf6144f6400 ++ pf6656f6912
def pf7168x256f7680x256 := pf7168f7424 ++ pf7680f7936
def pf8192x256f8704x256 := pf8192f8448 ++ pf8704f8960
def pf9216x256f9728x17 := pf9216f9472 ++ pf9728f9984
def pf0x256x512f1024x256x512 := pf0x256f512x256 ++ pf1024x256f1536x256
def pf2048x256x512f3072x256x512 := pf2048x256f2560x256 ++ pf3072x256f3584x256
def pf4096x256x512f5120x256x512 := pf4096x256f4608x256 ++ pf5120x256f5632x256
def pf6144x256x512f7168x256x512 := pf6144x256f6656x256 ++ pf7168x256f7680x256
def pf8192x256x512f9216x256x273 := pf8192x256f8704x256 ++ pf9216x256f9728x17
def pf0x256x512x1024f2048x256x512x1024 := pf0x256x512f1024x256x512 ++ pf2048x256x512f3072x256x512
def pf4096x256x512x1024f6144x256x512x1024 := pf4096x256x512f5120x256x512 ++ pf6144x256x512f7168x256x512
def pf0x256x512x1024x2048f4096x256x512x1024x2048 := pf0x256x512x1024f2048x256x512x1024 ++ pf4096x256x512x1024f6144x256x512x1024
def pf0x256x512x1024x2048x4096f8192x256x512x785 := pf0x256x512x1024x2048f4096x256x512x1024x2048 ++ pf8192x256x512f9216x256x273
def smallPrimes4L := pf0x256x512x1024x2048x4096f8192x256x512x785
end ErdosComp
namespace Erdos848
open Finset ErdosComp
lemma sqf_of_big_factors {rem P : ℕ} (hrem : 0 < rem) (hlt : rem < P * P * P)
    (hP : ∀ q, q.Prime → q ∣ rem → P ≤ q) (hsq : ¬ (1 < rem ∧ ∃ k, k * k = rem)) :
    Squarefree rem := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro q hq hdvd
  obtain ⟨m, hm⟩ := hdvd
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; omega
    · exact h
  have hqP := hP q hq ⟨q * m, by rw [hm]; ring⟩
  by_cases hm1 : m = 1
  · subst hm1
    apply hsq
    refine ⟨?_, q, by rw [hm]; ring⟩
    have := hq.two_le; nlinarith
  · obtain ⟨r, hr, hrm⟩ := Nat.exists_prime_and_dvd hm1
    have hrP := hP r hr (Dvd.dvd.mul_left hrm _ |>.trans (by rw [hm]))
    have hrle : r ≤ m := Nat.le_of_dvd hm0 hrm
    have : P * P * P ≤ q * q * m := by
      have h1 : P * P ≤ q * q := Nat.mul_le_mul hqP hqP
      exact Nat.mul_le_mul h1 (hrP.trans hrle)
    omega
lemma minFacAux_prime {n : ℕ} (hn : n.Prime) : ∀ f k, 2 ≤ k → ErdosComp.minFacAux n k f = n := by
  intro f
  induction f with
  | zero => intro k _; rfl
  | succ f ih =>
    intro k hk
    simp only [ErdosComp.minFacAux]
    split_ifs with h1 h2
    · rfl
    · exfalso
      have hdvd : k ∣ n := Nat.dvd_of_mod_eq_zero (by simpa using h2)
      rcases hn.eq_one_or_self_of_dvd k hdvd with h | h
      · omega
      · subst h; push Not at h1; nlinarith
    · exact ih (k + 2) (by omega)
lemma isPrimeB_of_prime {n : ℕ} (hn : n.Prime) : isPrimeB n = true := by
  unfold isPrimeB
  have h2 := hn.two_le
  have hlt : ¬ n < 2 := by omega
  simp only [hlt, ↓reduceIte]
  split_ifs with he
  · have : 2 ∣ n := Nat.dvd_of_mod_eq_zero (by simpa using he)
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hn).mp this
    simp [this]
  · simp [minFacAux_prime hn n 3 (by norm_num)]
lemma minFacAux_spec {n : ℕ} (hodd : n % 2 = 1) : ∀ f k, k % 2 = 1 → 3 ≤ k →
    n < (k + 2 * f) * (k + 2 * f) → ErdosComp.minFacAux n k f = n →
    ∀ d, k ≤ d → d * d ≤ n → ¬ d ∣ n := by
  intro f
  induction f with
  | zero =>
    intro k _hk _hk3 hlt _hres d hd hdd _hdvd
    have : k * k ≤ d * d := Nat.mul_le_mul hd hd
    simp only [mul_zero, add_zero] at hlt; omega
  | succ f ih =>
    intro k hk hk3 hlt hres d hd hdd hdvd
    simp only [ErdosComp.minFacAux] at hres
    split_ifs at hres with h1 h2
    · have : k * k ≤ d * d := Nat.mul_le_mul hd hd
      omega
    · -- returned k = n, impossible since k * k ≤ n
      push Not at h1
      have : k * k ≤ k := hres ▸ h1
      nlinarith
    · rcases Nat.lt_or_ge d (k + 2) with hlt2 | hge
      · rcases (show d = k ∨ d = k + 1 by omega) with rfl | rfl
        · exact h2 (by simpa using Nat.mod_eq_zero_of_dvd hdvd)
        · have h2k : 2 ∣ k + 1 := by omega
          have := Nat.dvd_trans h2k hdvd
          omega
      · exact ih (k + 2) (by omega) (by omega) (by nlinarith) hres d hge hdd hdvd
lemma prime_of_isPrimeB {n : ℕ} (h : isPrimeB n = true) : n.Prime := by
  unfold isPrimeB at h
  by_cases h1 : n < 2
  · simp [h1] at h
  by_cases h2 : n % 2 = 0
  · simp only [h1, h2, ↓reduceIte, beq_self_eq_true, beq_iff_eq] at h
    subst h; exact Nat.prime_two
  simp only [h1, ↓reduceIte, beq_iff_eq, h2] at h
  have hodd : n % 2 = 1 := by omega
  rw [Nat.prime_def_le_sqrt]
  refine ⟨by omega, fun m hm hms hdvd => ?_⟩
  have hmm : m * m ≤ n := Nat.le_sqrt.mp hms
  rcases (show m = 2 ∨ 3 ≤ m by omega) with rfl | h3
  · omega
  · exact minFacAux_spec hodd n 3 rfl le_rfl (by nlinarith) h m h3 hmm hdvd
lemma isPrimeB_iff (n : ℕ) : isPrimeB n = true ↔ n.Prime :=
  ⟨prime_of_isPrimeB, isPrimeB_of_prime⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
lemma f0 : ((List.range' 0 256).filter isPrimeB) = ps0 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
lemma f256 : ((List.range' 256 256).filter isPrimeB) = ps256 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
lemma f512 : ((List.range' 512 256).filter isPrimeB) = ps512 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
lemma f768 : ((List.range' 768 256).filter isPrimeB) = ps768 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
lemma f1024 : ((List.range' 1024 256).filter isPrimeB) = ps1024 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
lemma f1280 : ((List.range' 1280 256).filter isPrimeB) = ps1280 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
lemma f1536 : ((List.range' 1536 256).filter isPrimeB) = ps1536 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
lemma f1792 : ((List.range' 1792 256).filter isPrimeB) = ps1792 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
lemma f2048 : ((List.range' 2048 256).filter isPrimeB) = ps2048 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
lemma f2304 : ((List.range' 2304 256).filter isPrimeB) = ps2304 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
lemma f2560 : ((List.range' 2560 256).filter isPrimeB) = ps2560 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
lemma f2816 : ((List.range' 2816 256).filter isPrimeB) = ps2816 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
lemma f3072 : ((List.range' 3072 256).filter isPrimeB) = ps3072 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
lemma f3328 : ((List.range' 3328 256).filter isPrimeB) = ps3328 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
lemma f3584 : ((List.range' 3584 256).filter isPrimeB) = ps3584 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
lemma f3840 : ((List.range' 3840 256).filter isPrimeB) = ps3840 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
lemma f4096 : ((List.range' 4096 256).filter isPrimeB) = ps4096 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
lemma f4352 : ((List.range' 4352 256).filter isPrimeB) = ps4352 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
lemma f4608 : ((List.range' 4608 256).filter isPrimeB) = ps4608 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
lemma f4864 : ((List.range' 4864 256).filter isPrimeB) = ps4864 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
lemma f5120 : ((List.range' 5120 256).filter isPrimeB) = ps5120 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
lemma f5376 : ((List.range' 5376 256).filter isPrimeB) = ps5376 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
lemma f5632 : ((List.range' 5632 256).filter isPrimeB) = ps5632 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
lemma f5888 : ((List.range' 5888 256).filter isPrimeB) = ps5888 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
lemma f6144 : ((List.range' 6144 256).filter isPrimeB) = ps6144 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
lemma f6400 : ((List.range' 6400 256).filter isPrimeB) = ps6400 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
lemma f6656 : ((List.range' 6656 256).filter isPrimeB) = ps6656 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
lemma f6912 : ((List.range' 6912 256).filter isPrimeB) = ps6912 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
lemma f7168 : ((List.range' 7168 256).filter isPrimeB) = ps7168 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
lemma f7424 : ((List.range' 7424 256).filter isPrimeB) = ps7424 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
lemma f7680 : ((List.range' 7680 256).filter isPrimeB) = ps7680 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
lemma f7936 : ((List.range' 7936 256).filter isPrimeB) = ps7936 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
lemma f8192 : ((List.range' 8192 256).filter isPrimeB) = ps8192 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
lemma f8448 : ((List.range' 8448 256).filter isPrimeB) = ps8448 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
lemma f8704 : ((List.range' 8704 256).filter isPrimeB) = ps8704 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
lemma f8960 : ((List.range' 8960 256).filter isPrimeB) = ps8960 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
lemma f9216 : ((List.range' 9216 256).filter isPrimeB) = ps9216 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
lemma f9472 : ((List.range' 9472 256).filter isPrimeB) = ps9472 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
lemma f9728 : ((List.range' 9728 256).filter isPrimeB) = ps9728 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
lemma f9984 : ((List.range' 9984 17).filter isPrimeB) = ps9984 := by decide +kernel
lemma f0x256 : ((List.range' 0 512).filter isPrimeB) = pf0f256 := by
  rw [show 512 = 256+256 by decide, ← List.range'_append, List.filter_append]; exact congrArg₂ List.append f0 f256
lemma f512x256 : ((List.range' 512 512).filter isPrimeB) = pf512f768 := by
  rw [show 512 = 256+256 by decide, ← List.range'_append, List.filter_append]; exact congrArg₂ List.append f512 f768
lemma f1024x256 : ((List.range' 1024 512).filter isPrimeB) = pf1024f1280 := by
  rw [show 512 = 256+256 by decide, ← List.range'_append, List.filter_append]; exact congrArg₂ List.append f1024 f1280
lemma f1536x256 : ((List.range' 1536 512).filter isPrimeB) = pf1536f1792 := by
  rw [show 512 = 256+256 by decide, ← List.range'_append, List.filter_append]; exact congrArg₂ List.append f1536 f1792
lemma f2048x256 : ((List.range' 2048 512).filter isPrimeB) = pf2048f2304 := by
  rw [show 512 = 256+256 by decide, ← List.range'_append, List.filter_append]; exact congrArg₂ List.append f2048 f2304
lemma f2560x256 : ((List.range' 2560 512).filter isPrimeB) = pf2560f2816 := by
  rw [show 512 = 256+256 by decide, ← List.range'_append, List.filter_append]; exact congrArg₂ List.append f2560 f2816
lemma f3072x256 : ((List.range' 3072 512).filter isPrimeB) = pf3072f3328 := by
  rw [show 512 = 256+256 by decide, ← List.range'_append, List.filter_append]; exact congrArg₂ List.append f3072 f3328
lemma f3584x256 : ((List.range' 3584 512).filter isPrimeB) = pf3584f3840 := by
  rw [show 512 = 256+256 by decide, ← List.range'_append, List.filter_append]; exact congrArg₂ List.append f3584 f3840
lemma f4096x256 : ((List.range' 4096 512).filter isPrimeB) = pf4096f4352 := by
  rw [show 512 = 256+256 by decide, ← List.range'_append, List.filter_append]; exact congrArg₂ List.append f4096 f4352
lemma f4608x256 : ((List.range' 4608 512).filter isPrimeB) = pf4608f4864 := by
  rw [show 512 = 256+256 by decide, ← List.range'_append, List.filter_append]; exact congrArg₂ List.append f4608 f4864
lemma f5120x256 : ((List.range' 5120 512).filter isPrimeB) = pf5120f5376 := by
  rw [show 512 = 256+256 by decide, ← List.range'_append, List.filter_append]; exact congrArg₂ List.append f5120 f5376
lemma f5632x256 : ((List.range' 5632 512).filter isPrimeB) = pf5632f5888 := by
  rw [show 512 = 256+256 by decide, ← List.range'_append, List.filter_append]; exact congrArg₂ List.append f5632 f5888
lemma f6144x256 : ((List.range' 6144 512).filter isPrimeB) = pf6144f6400 := by
  rw [show 512 = 256+256 by decide, ← List.range'_append, List.filter_append]; exact congrArg₂ List.append f6144 f6400
lemma f6656x256 : ((List.range' 6656 512).filter isPrimeB) = pf6656f6912 := by
  rw [show 512 = 256+256 by decide, ← List.range'_append, List.filter_append]; exact congrArg₂ List.append f6656 f6912
lemma f7168x256 : ((List.range' 7168 512).filter isPrimeB) = pf7168f7424 := by
  rw [show 512 = 256+256 by decide, ← List.range'_append, List.filter_append]; exact congrArg₂ List.append f7168 f7424
lemma f7680x256 : ((List.range' 7680 512).filter isPrimeB) = pf7680f7936 := by
  rw [show 512 = 256+256 by decide, ← List.range'_append, List.filter_append]; exact congrArg₂ List.append f7680 f7936
lemma f8192x256 : ((List.range' 8192 512).filter isPrimeB) = pf8192f8448 := by
  rw [show 512 = 256+256 by decide, ← List.range'_append, List.filter_append]; exact congrArg₂ List.append f8192 f8448
lemma f8704x256 : ((List.range' 8704 512).filter isPrimeB) = pf8704f8960 := by
  rw [show 512 = 256+256 by decide, ← List.range'_append, List.filter_append]; exact congrArg₂ List.append f8704 f8960
lemma f9216x256 : ((List.range' 9216 512).filter isPrimeB) = pf9216f9472 := by
  rw [show 512 = 256+256 by decide, ← List.range'_append, List.filter_append]; exact congrArg₂ List.append f9216 f9472
lemma f9728x17 : ((List.range' 9728 273).filter isPrimeB) = pf9728f9984 := by
  rw [show 273 = 256+17 by decide, ← List.range'_append, List.filter_append]; exact congrArg₂ List.append f9728 f9984
lemma f0x256x512 : ((List.range' 0 1024).filter isPrimeB) = pf0x256f512x256 := by
  rw [show 1024 = 512+512 by decide, ← List.range'_append, List.filter_append]; exact congrArg₂ List.append f0x256 f512x256
lemma f1024x256x512 : ((List.range' 1024 1024).filter isPrimeB) = pf1024x256f1536x256 := by
  rw [show 1024 = 512+512 by decide, ← List.range'_append, List.filter_append]; exact congrArg₂ List.append f1024x256 f1536x256
lemma f2048x256x512 : ((List.range' 2048 1024).filter isPrimeB) = pf2048x256f2560x256 := by
  rw [show 1024 = 512+512 by decide, ← List.range'_append, List.filter_append]; exact congrArg₂ List.append f2048x256 f2560x256
lemma f3072x256x512 : ((List.range' 3072 1024).filter isPrimeB) = pf3072x256f3584x256 := by
  rw [show 1024 = 512+512 by decide, ← List.range'_append, List.filter_append]; exact congrArg₂ List.append f3072x256 f3584x256
lemma f4096x256x512 : ((List.range' 4096 1024).filter isPrimeB) = pf4096x256f4608x256 := by
  rw [show 1024 = 512+512 by decide, ← List.range'_append, List.filter_append]; exact congrArg₂ List.append f4096x256 f4608x256
lemma f5120x256x512 : ((List.range' 5120 1024).filter isPrimeB) = pf5120x256f5632x256 := by
  rw [show 1024 = 512+512 by decide, ← List.range'_append, List.filter_append]; exact congrArg₂ List.append f5120x256 f5632x256
lemma f6144x256x512 : ((List.range' 6144 1024).filter isPrimeB) = pf6144x256f6656x256 := by
  rw [show 1024 = 512+512 by decide, ← List.range'_append, List.filter_append]; exact congrArg₂ List.append f6144x256 f6656x256
lemma f7168x256x512 : ((List.range' 7168 1024).filter isPrimeB) = pf7168x256f7680x256 := by
  rw [show 1024 = 512+512 by decide, ← List.range'_append, List.filter_append]; exact congrArg₂ List.append f7168x256 f7680x256
lemma f8192x256x512 : ((List.range' 8192 1024).filter isPrimeB) = pf8192x256f8704x256 := by
  rw [show 1024 = 512+512 by decide, ← List.range'_append, List.filter_append]; exact congrArg₂ List.append f8192x256 f8704x256
lemma f9216x256x273 : ((List.range' 9216 785).filter isPrimeB) = pf9216x256f9728x17 := by
  rw [show 785 = 512+273 by decide, ← List.range'_append, List.filter_append]; exact congrArg₂ List.append f9216x256 f9728x17
lemma f0x256x512x1024 : ((List.range' 0 2048).filter isPrimeB) = pf0x256x512f1024x256x512 := by
  rw [show 2048 = 1024+1024 by decide, ← List.range'_append, List.filter_append]; exact congrArg₂ List.append f0x256x512 f1024x256x512
lemma f2048x256x512x1024 : ((List.range' 2048 2048).filter isPrimeB) = pf2048x256x512f3072x256x512 := by
  rw [show 2048 = 1024+1024 by decide, ← List.range'_append, List.filter_append]; exact congrArg₂ List.append f2048x256x512 f3072x256x512
lemma f4096x256x512x1024 : ((List.range' 4096 2048).filter isPrimeB) = pf4096x256x512f5120x256x512 := by
  rw [show 2048 = 1024+1024 by decide, ← List.range'_append, List.filter_append]; exact congrArg₂ List.append f4096x256x512 f5120x256x512
lemma f6144x256x512x1024 : ((List.range' 6144 2048).filter isPrimeB) = pf6144x256x512f7168x256x512 := by
  rw [show 2048 = 1024+1024 by decide, ← List.range'_append, List.filter_append]; exact congrArg₂ List.append f6144x256x512 f7168x256x512
lemma f8192x256x512x785 : ((List.range' 8192 1809).filter isPrimeB) = pf8192x256x512f9216x256x273 := by
  rw [show 1809 = 1024+785 by decide, ← List.range'_append, List.filter_append]; exact congrArg₂ List.append f8192x256x512 f9216x256x273
lemma f0x256x512x1024x2048 : ((List.range' 0 4096).filter isPrimeB) = pf0x256x512x1024f2048x256x512x1024 := by
  rw [show 4096 = 2048+2048 by decide, ← List.range'_append, List.filter_append]; exact congrArg₂ List.append f0x256x512x1024 f2048x256x512x1024
lemma f4096x256x512x1024x2048 : ((List.range' 4096 4096).filter isPrimeB) = pf4096x256x512x1024f6144x256x512x1024 := by
  rw [show 4096 = 2048+2048 by decide, ← List.range'_append, List.filter_append]; exact congrArg₂ List.append f4096x256x512x1024 f6144x256x512x1024
lemma f0x256x512x1024x2048x4096 : ((List.range' 0 8192).filter isPrimeB) = pf0x256x512x1024x2048f4096x256x512x1024x2048 := by
  rw [show 8192 = 4096+4096 by decide, ← List.range'_append, List.filter_append]; exact congrArg₂ List.append f0x256x512x1024x2048 f4096x256x512x1024x2048
lemma f0x256x512x1024x2048x4096x1809 : ((List.range' 0 10001).filter isPrimeB) = pf0x256x512x1024x2048x4096f8192x256x512x785 := by
  rw [show 10001 = 8192+1809 by decide, ← List.range'_append, List.filter_append]; exact congrArg₂ List.append f0x256x512x1024x2048x4096 f8192x256x512x785
lemma smallPrimes4_filter : (List.range 10001).filter isPrimeB = smallPrimes4L := by
  rw [List.range_eq_range']; exact f0x256x512x1024x2048x4096x1809
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma PS4_eq : PS4 = smallPrimes4L.prod := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma PS4_sq : smallPrimes4L.all (fun p => PS4 % (p * p) != 0) = true := by decide +kernel
lemma mem_smallPrimes4 {p : ℕ} : p ∈ smallPrimes4L ↔ p ≤ 10000 ∧ p.Prime := by
  rw [← smallPrimes4_filter, List.mem_filter, List.mem_range, isPrimeB_iff]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, h2⟩
lemma prime_dvd_PS4 {p : ℕ} (hp : p.Prime) (h : p ∣ PS4) : p ≤ 10000 := by
  rw [PS4_eq] at h
  obtain ⟨a, ha, hpa⟩ := (Prime.dvd_prod_iff hp.prime).mp h
  have ha' := mem_smallPrimes4.mp ha
  have := (Nat.prime_dvd_prime_iff_eq hp ha'.2).mp hpa
  omega
lemma not_sq_dvd_PS4 {p : ℕ} (hp : p.Prime) : ¬ p * p ∣ PS4 := by
  intro h
  have hle := prime_dvd_PS4 hp (dvd_trans (dvd_mul_right p p) h)
  have hmem : p ∈ smallPrimes4L := mem_smallPrimes4.mpr ⟨hle, hp⟩
  have := List.all_eq_true.mp PS4_sq p hmem
  simp only [bne_iff_ne, ne_eq] at this
  exact this (Nat.mod_eq_zero_of_dvd h)
lemma sqfK_sound {n : ℕ} (h : sqfK n = true) : Squarefree n := by
  unfold sqfK at h
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h
  obtain ⟨⟨⟨hn0, hnB⟩, hcop⟩, hsq⟩ := h
  simp only [Bool.not_eq_true', Bool.and_eq_false_iff] at hsq
  set g := Nat.gcd n PS4 with hg
  set m := n / g with hm
  have hgn : g ∣ n := Nat.gcd_dvd_left n PS4
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_left _ hn0
  have hnm : n = g * m := (Nat.mul_div_cancel' hgn).symm
  have hm0 : 0 < m := Nat.div_pos (Nat.le_of_dvd hn0 hgn) hg0
  -- the prime factors of `m` are large
  have hbig : ∀ q, q.Prime → q ∣ m → 10007 ≤ q := by
    intro q hq hqm
    by_contra hlt
    have hq10 : q ≤ 10000 := by
      by_contra h'
      interval_cases q <;> norm_num at hq
    have hq4 : q ∈ smallPrimes4L := mem_smallPrimes4.mpr ⟨hq10, hq⟩
    have hqP : q ∣ PS4 := by rw [PS4_eq]; exact List.dvd_prod hq4
    have hqn : q ∣ n := hnm ▸ dvd_mul_of_dvd_right hqm g
    have hqg : q ∣ g := Nat.dvd_gcd hqn hqP
    have : q ∣ Nat.gcd g m := Nat.dvd_gcd hqg hqm
    rw [hcop] at this
    exact hq.one_lt.ne' (Nat.dvd_one.mp this)
  have hmsq : Squarefree m := by
    apply sqf_of_big_factors hm0 (lt_of_le_of_lt (Nat.div_le_self n g) hnB) hbig
    rintro ⟨h1, k, hk⟩
    rcases hsq with h' | h'
    · have : Nat.blt 1 m = true := Nat.blt_eq.mpr h1
      rw [this] at h'; exact Bool.noConfusion h'
    · unfold isSqK at h'
      rw [← hk, Nat.sqrt_eq k] at h'
      simp at h'
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hpp
  by_cases hpg : p ∣ g
  · -- `p ≤ 10⁴`: then `p ∣ m` too
    have hpP : p ∣ PS4 := dvd_trans hpg (Nat.gcd_dvd_right n PS4)
    have hpm : p ∣ m := by
      by_contra hpm
      have : p * p ∣ g := by
        rw [hnm] at hpp
        exact Nat.Coprime.dvd_of_dvd_mul_right
          (Nat.coprime_mul_iff_left.mpr ⟨(Nat.Prime.coprime_iff_not_dvd hp).mpr hpm,
            (Nat.Prime.coprime_iff_not_dvd hp).mpr hpm⟩) hpp
      exact not_sq_dvd_PS4 hp (dvd_trans this (Nat.gcd_dvd_right n PS4))
    have : p ∣ Nat.gcd g m := Nat.dvd_gcd hpg hpm
    rw [hcop] at this
    exact hp.one_lt.ne' (Nat.dvd_one.mp this)
  · have hcop' : Nat.Coprime (p * p) g :=
      Nat.coprime_mul_iff_left.mpr ⟨(Nat.Prime.coprime_iff_not_dvd hp).mpr hpg,
        (Nat.Prime.coprime_iff_not_dvd hp).mpr hpg⟩
    rw [hnm] at hpp
    have : p * p ∣ m := hcop'.dvd_of_dvd_mul_left hpp
    exact (Nat.squarefree_iff_prime_squarefree.mp hmsq) p hp this
lemma statement_of_classes {N : ℕ} (k : ℕ) (g : ℕ → List ℕ)
    (hP : ∀ j < k, ∀ u ∈ g j, ∀ w ∈ g j, u ≠ w → Squarefree (u * w + 1))
    (hC : ∀ v, 1 ≤ v → v ≤ N → ¬ Squarefree (v * v + 1) → ∃ j < k, v ∈ g j) (hk : k ≤ c7 N) :
    Statement N := by
  classical
  intro A hsub hA
  let f : ℕ → ℕ := fun a => if h : ∃ j < k, a ∈ g j then Classical.choose h else 0
  have hf : ∀ a ∈ A, f a < k ∧ a ∈ g (f a) := by
    intro a ha
    have haI := mem_Icc.mp (hsub ha)
    have h := hC a haI.1 haI.2 (hA a ha a ha)
    simp only [f, dif_pos h]
    exact Classical.choose_spec h
  calc A.card ≤ (range k).card := by
        apply card_le_card_of_injOn f (fun a ha => mem_range.mpr (hf a ha).1)
        intro a ha b hb hab
        by_contra hne
        have h1 := hf a ha
        have h2 := hf b hb
        have hb' : b ∈ g (f a) := by rw [hab]; exact h2.2
        exact hA a ha b hb (hP (f a) h1.1 a h1.2 b hb' hne)
    _ = k := card_range _
    _ ≤ c7 N := hk
end Erdos848
namespace Erdos848.Greedy
open ErdosComp
/- A deterministic online colouring (window of the 16 newest classes, insert or one swap)
   replacing MacchaCat's recorded move history; soundness adapted from MacchaCat, ColSound. -/
abbrev K := 16
def Clq (c : List Nat) : Prop := ∀ u ∈ c, ∀ w ∈ c, u ≠ w → Squarefree (u*w+1)
def cmp (v : Nat) (c : List Nat) : Bool := c.all (fun u => ColPack.fastSq (u*v+1))
lemma cmp_ok {v c} (h : cmp v c = true) : ∀ u ∈ c, Squarefree (u*v+1) := fun u hu =>
  sqfK_sound ((ColPack.fastEq _).symm.trans (List.all_eq_true.mp h u hu))
lemma clq_cons {v c} (hc : Clq c) (h : ∀ u ∈ c, Squarefree (u*v+1)) : Clq (v :: c) := by
  intro a ha b hb hne
  rcases List.mem_cons.mp ha with ha'|ha' <;> rcases List.mem_cons.mp hb with hb'|hb'
  · exact absurd (ha'.trans hb'.symm) hne
  · rw [ha', Nat.mul_comm]; exact h b hb'
  · rw [hb']; exact h a ha'
  · exact hc a ha' b hb' hne
lemma clq_sub {c d : List Nat} (hc : Clq c) (h : ∀ x ∈ d, x ∈ c) : Clq d :=
  fun a ha b hb hne => hc a (h a ha) b (h b hb) hne
def Ext (W W' : List (List Nat)) (x : Nat) : Prop :=
  W'.length = W.length ∧ ((∀ c ∈ W, Clq c) → ∀ c ∈ W', Clq c) ∧
  ∀ y, (y = x ∨ ∃ c ∈ W, y ∈ c) → ∃ c ∈ W', y ∈ c
def ins (v : Nat) : List (List Nat) → Option (List (List Nat))
  | [] => none
  | c :: W => if cmp v c then some ((v :: c) :: W) else
    match ins v W with
    | some r => some (c :: r)
    | none => none
lemma ins_ok {v} : ∀ {W r}, ins v W = some r → Ext W r v := by
  intro W
  induction W with
  | nil => intro r h; simp [ins] at h
  | cons c W ih =>
    intro r h
    unfold ins at h
    split at h
    · rename_i hc
      cases h
      refine ⟨by simp, ?_, ?_⟩
      · intro hall d hd
        rcases List.mem_cons.mp hd with rfl|hd
        · exact clq_cons (hall c (by simp)) (cmp_ok hc)
        · exact hall d (by simp [hd])
      · rintro y (hyx|⟨d,hd,hy⟩)
        · exact ⟨v :: c, by simp, by simp [hyx]⟩
        · rcases List.mem_cons.mp hd with hdc|hd
          · rw [hdc] at hy; exact ⟨v :: c, by simp, List.mem_cons_of_mem _ hy⟩
          · exact ⟨d, by simp [hd], hy⟩
    · split at h
      · rename_i r' hr
        cases h
        obtain ⟨hl,hq,hv⟩ := ih hr
        refine ⟨by simp [hl], ?_, ?_⟩
        · intro hall d hd
          rcases List.mem_cons.mp hd with rfl|hd
          · exact hall d (by simp)
          · exact hq (fun e he => hall e (by simp [he])) d hd
        · rintro y (hyx|⟨d,hd,hy⟩)
          · obtain ⟨e,he,hy⟩ := hv y (Or.inl hyx); exact ⟨e, by simp [he], hy⟩
          · rcases List.mem_cons.mp hd with hdc|hd
            · rw [hdc] at hy; exact ⟨c, by simp, hy⟩
            · obtain ⟨e,he,hy⟩ := hv y (Or.inr ⟨d,hd,hy⟩); exact ⟨e, by simp [he], hy⟩
      · cases h
def tryMem (v : Nat) (pre rest : List (List Nat)) (c : List Nat) : List Nat → Option (List (List Nat))
  | [] => none
  | w :: ws =>
    match (if cmp v (c.erase w) then ins w (pre.reverse ++ (v :: c.erase w) :: rest) else none) with
    | some r => some r
    | none => tryMem v pre rest c ws
lemma tryMem_ok {v pre rest c} : ∀ {ws r}, tryMem v pre rest c ws = some r → Ext (pre.reverse ++ c :: rest) r v := by
  intro ws
  induction ws with
  | nil => intro r h; simp [tryMem] at h
  | cons w ws ih =>
    intro r h
    unfold tryMem at h
    split at h
    · rename_i r' hr
      cases h
      split at hr
      · rename_i hc
        obtain ⟨hl,hq,hv⟩ := ins_ok hr
        refine ⟨by simp [hl], ?_, ?_⟩
        · intro hall
          apply hq
          intro d hd
          simp only [List.mem_append, List.mem_cons, List.mem_reverse] at hd
          rcases hd with hd|hdc|hd
          · exact hall d (by simp [hd])
          · rw [hdc]; exact clq_cons (clq_sub (hall c (by simp)) (fun x hx => List.mem_of_mem_erase hx)) (cmp_ok hc)
          · exact hall d (by simp [hd])
        · rintro y (hyx|⟨d,hd,hy⟩)
          · exact hv _ (Or.inr ⟨v :: c.erase w, by simp, by simp [hyx]⟩)
          · simp only [List.mem_append, List.mem_cons, List.mem_reverse] at hd
            rcases hd with hd|hdc|hd
            · exact hv _ (Or.inr ⟨d, by simp [hd], hy⟩)
            · rw [hdc] at hy
              by_cases hyw : y = w
              · exact hv _ (Or.inl hyw)
              · exact hv _ (Or.inr ⟨v :: c.erase w, by simp, List.mem_cons_of_mem _ ((List.mem_erase_of_ne hyw).mpr hy)⟩)
            · exact hv _ (Or.inr ⟨d, by simp [hd], hy⟩)
      · cases hr
    · exact ih h
def swpAux (v : Nat) : List (List Nat) → List (List Nat) → Option (List (List Nat))
  | _, [] => none
  | pre, c :: rest =>
    match tryMem v pre rest c c with
    | some r => some r
    | none => swpAux v (c :: pre) rest
lemma swpAux_ok {v} : ∀ {rest pre r}, swpAux v pre rest = some r → Ext (pre.reverse ++ rest) r v := by
  intro rest
  induction rest with
  | nil => intro pre r h; simp [swpAux] at h
  | cons c rest ih =>
    intro pre r h
    unfold swpAux at h
    split at h
    · rename_i r' hr; cases h; exact tryMem_ok hr
    · have := ih h; simpa using this
def step (n : Nat) (W : List (List Nat)) : Option (List (List Nat)) :=
  if (n+1) % 25 = 7 then some (([n+1] :: W).take K)
  else if ColPack.fastSq ((n+1)*(n+1)+1) then some W
  else match ins (n+1) W with
    | some r => some r
    | none => swpAux (n+1) [] W
def Good (L : List (List Nat)) (n : Nat) : Prop :=
  (∀ c ∈ L, Clq c) ∧ L.length = c7 n ∧
  ∀ v, 1 ≤ v → v ≤ n → ¬ Squarefree (v*v+1) → ∃ c ∈ L, v ∈ c
def Inv (n : Nat) (W : List (List Nat)) : Prop := ∃ F, Good (W ++ F) n
lemma good_stmt {L n} (h : Good L n) : Statement n := by
  obtain ⟨hq,hl,hc⟩ := h
  apply statement_of_classes L.length (fun j => L.getD j [])
  · intro j hj u hu w hw hne
    rw [List.getD_eq_getElem _ _ hj] at hu hw
    exact hq _ (List.getElem_mem hj) u hu w hw hne
  · intro v h1 h2 hn
    obtain ⟨c,hcL,hv⟩ := hc v h1 h2 hn
    obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hcL
    exact ⟨j, hj, by rw [List.getD_eq_getElem _ _ hj]; exact hv⟩
  · omega
lemma ext_good {W W' F n} (he : Ext W W' (n+1)) (hg : Good (W ++ F) n) (h7 : (n+1) % 25 ≠ 7) :
    Good (W' ++ F) (n+1) := by
  obtain ⟨hl,hq,hv⟩ := he
  obtain ⟨gq,gl,gc⟩ := hg
  refine ⟨?_, ?_, ?_⟩
  · intro c hc
    rcases List.mem_append.mp hc with hc|hc
    · exact hq (fun d hd => gq d (List.mem_append_left _ hd)) c hc
    · exact gq c (List.mem_append_right _ hc)
  · simp only [List.length_append] at gl ⊢; unfold c7 at gl ⊢; omega
  · intro v h1 h2 hn
    by_cases hv1 : v = n+1
    · obtain ⟨c,hc,hm⟩ := hv v (Or.inl hv1); exact ⟨c, List.mem_append_left _ hc, hm⟩
    · obtain ⟨c,hc,hm⟩ := gc v h1 (by omega) hn
      rcases List.mem_append.mp hc with hc|hc
      · obtain ⟨d,hd,hm⟩ := hv v (Or.inr ⟨c,hc,hm⟩); exact ⟨d, List.mem_append_left _ hd, hm⟩
      · exact ⟨c, List.mem_append_right _ hc, hm⟩
lemma step_ok {n W W'} (hi : Inv n W) (h : step n W = some W') : Inv (n+1) W' := by
  obtain ⟨F,gq,gl,gc⟩ := hi
  unfold step at h
  split at h
  · rename_i h7
    cases h
    refine ⟨(([n+1] :: W).drop K) ++ F, ?_⟩
    rw [← List.append_assoc, List.take_append_drop]
    refine ⟨?_, ?_, ?_⟩
    · intro c hc
      rcases List.mem_cons.mp hc with rfl|hc
      · intro a ha b hb hne; simp at ha hb; omega
      · exact gq c hc
    · simp only [List.length_append, List.length_cons] at gl ⊢; unfold c7 at gl ⊢; omega
    · intro v h1 h2 hn
      by_cases hv1 : v = n+1
      · exact ⟨[n+1], by simp, by simp [hv1]⟩
      · obtain ⟨c,hc,hm⟩ := gc v h1 (by omega) hn; exact ⟨c, by simp [hc], hm⟩
  · rename_i h7
    split at h
    · rename_i hs
      cases h
      refine ⟨F, gq, by unfold c7 at gl ⊢; omega, ?_⟩
      intro v h1 h2 hn
      by_cases hv1 : v = n+1
      · subst hv1; exact absurd (sqfK_sound ((ColPack.fastEq _).symm.trans hs)) hn
      · exact gc v h1 (by omega) hn
    · split at h
      · rename_i r hr; cases h; exact ⟨F, ext_good (ins_ok hr) ⟨gq,gl,gc⟩ h7⟩
      · exact ⟨F, ext_good (by simpa using swpAux_ok h) ⟨gq,gl,gc⟩ h7⟩
def run (W : List (List Nat)) (n : Nat) : Nat → Option (List (List Nat))
  | 0 => some W
  | f+1 => match step n W with
    | some W' => run W' (n+1) f
    | none => none
def Upto (n : Nat) (W : List (List Nat)) : Prop := Inv n W ∧ ∀ N ≤ n, Statement N
lemma run_ok : ∀ {f n W W'}, Upto n W → run W n f = some W' → Upto (n+f) W' := by
  intro f
  induction f with
  | zero => intro n W W' h e; simp [run] at e; subst e; exact h
  | succ f ih =>
    intro n W W' h e
    unfold run at e
    split at e
    · rename_i W1 h1
      have hi := step_ok h.1 h1
      have := ih (n := n+1) ⟨hi, fun N hN => if hl : N ≤ n then h.2 N hl else by
        obtain ⟨F,hg⟩ := hi; have : N = n+1 := by omega
        subst this; exact good_stmt hg⟩ e
      rwa [show n+1+f = n+(f+1) by omega] at this
    · cases e
lemma start : Upto 0 [] := by
  have g0 : Good ([] ++ []) 0 := ⟨by simp, by simp [c7], fun v h1 h2 => by omega⟩
  refine ⟨⟨[], g0⟩, ?_⟩
  intro N hN
  have : N = 0 := by omega
  subst this; exact good_stmt g0
lemma ch {n W W'} (f : Nat) (h : Upto n W) (e : run W n f = some W' := by
    set_option maxRecDepth 100000 in
    set_option maxHeartbeats 0 in decide +kernel) : Upto (n+f) W' := run_ok h e
end Erdos848.Greedy
namespace Erdos848.Greedy
def decode (B : ℕ) : ℕ → ℕ → List (List ℕ)
  | 0, _ => []
  | f + 1, N =>
    if N &&& 15 = 0 then []
    else
      ((List.range (N &&& 15)).map (fun j => B - (N >>> (4 + 12 * j) &&& 4095))) ::
        decode B f (N >>> (4 + 12 * (N &&& 15)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma allSmall : ∀ N ≤ 986746, Statement N := by
  have k0 : Upto 0 [] := start
  have k1 : Upto 4096 (decode 4096 1000 25833523864717980780669446918977921912690156088206785033477578362479446519743458544395272537810443668312579537100415165559152945072303740434347905082130557231925691284819350190816100802) := ch 4096 k0
  have k2 : Upto 8192 (decode 8192 1000 372049973013166744941940277093027800624172292559386510417437246395282699996196258973091758796027717100459901074961076424610286036560360968441280453442467927238524359906820257) := ch 4096 k1
  have k3 : Upto 12288 (decode 12288 1000 21945155018438840653565694920549744028920606230622671166704057348744050995333364262842691334022750856453088196683817012431545764662312153148089193411068159967440797793) := ch 4096 k2
  have k4 : Upto 16384 (decode 16384 1000 1294363071191274899386375909986417804898802705473861270693548512063826279005912253780735090361909308445615840706812726226226942065928351917467724025774938914849) := ch 4096 k3
  have k5 : Upto 20480 (decode 20480 1000 1366419087929484348531453718302305330284163795756976155778084056648462802132206197695324025781317969460266405236596820691907501323943095921486552917418026926274) := ch 4096 k4
  have k6 : Upto 24576 (decode 24576 1000 92957324607383137419535750165926568251444270496211215467532977430197547368858630058432094306075136199613680788030779490633130814559962096269446091942824653592229485675426) := ch 4096 k5
  have k7 : Upto 28672 (decode 28672 1000 1543707996271574992220753554441640811051159722309037908464883119455309903289036548748181448116995982113350093147843054316080208426084334598671914153434465451341274863152707403843) := ch 4096 k6
  have k8 : Upto 32768 (decode 32768 1000 91068443377143265370995936377488086275503643439802085689778273032671084186511499468804756748940166108907499367675804373393116593848205846153844549999787933229503335759875) := ch 4096 k7
  have k9 : Upto 36864 (decode 36864 1000 22002052219050091179879582238906935631175353237675489599390820880741216063897912921214941553285948685030100292135078754385488423498759866482628349185728897260296798321) := ch 4096 k8
  have k10 : Upto 40960 (decode 40960 1000 316834572417602659212618014630658460086302632088344972659904352726799898017530972232117270750412154271937831540821887776022505973173946840996845658320338993) := ch 4096 k9
  have k11 : Upto 45056 (decode 45056 1000 5611086976900443647088172069318076826879510894198021303258317598432487785664214414629960772197461230557652674648558161124501496966769994569656158926386408673312931) := ch 4096 k10
  have k12 : Upto 49152 (decode 49152 1000 22751557200906194175540092823185911955597915195685522507496084578569322801397875044660176763432638223794440760618711714914858070534651631887030386001647749759350603922) := ch 4096 k11
  have k13 : Upto 53248 (decode 53248 1000 5498243432544759725870184177363084929787021210226944113372094027157720436462985741411360805936129627107489472898112788005354120044601832649015900423343416930205778) := ch 4096 k12
  have k14 : Upto 57344 (decode 57344 1000 1328695439499782200667375492332400374940087927581205090362043535416275980414807574294648330328542098697148306830075604705407065578002675590565264040097208861090) := ch 4096 k13
  have k15 : Upto 61440 (decode 61440 1000 5385828938042514300703686687886401477795665502271922007800163050750788419797810667911336920148027346839897855380773239623237708369015184525121736589363593636675713) := ch 4096 k14
  have k16 : Upto 65536 (decode 65536 1000 1301190960773372032548895845880167611848909300282973752572050313453327369762624552775008469203528816517713404375340887501677874017959957476507160369716667744321) := ch 4096 k15
  have k17 : Upto 69632 (decode 69632 1000 1287496597529573439130419389588412203916661827669250638847544981323145897791487483424874497137776451941871922876093329394929150175404663316187961243655796359169) := ch 4096 k16
  have k18 : Upto 73728 (decode 73728 1000 1359552671577579657491163185140570536874545298208533185868345727575436721754055906734087902896315358968253226667596369243102300998474919654086000747406463140002) := ch 4096 k17
  have k19 : Upto 77824 (decode 77824 1000 92485464497623623503019520872968979464510060743925708064580441778052302912610982832785018439373971017377032623203446363456507213723777916967523378272702924545389230949251) := ch 4096 k18
  have k20 : Upto 81920 (decode 81920 1000 91540707166002109236846828186320284999180307022079264391525491526462049063011104095215714825649965236775641099348609796117385712802699948453405958870322931703996622897186) := ch 4096 k19
  have k21 : Upto 86016 (decode 86016 1000 1318353829607370690412647291525051733569907652657484259860873987381972906151298180083978896460132335671407184490215719263390058781291345932336744042554493960337) := ch 4096 k20
  have k22 : Upto 90112 (decode 90112 1000 21888257817827593392035164410491049197751725996697860978241316236275292138682447514921351151133764473265888332440061103898629759988870076175039221138685933453411745873) := ch 4096 k21
  have k23 : Upto 94208 (decode 94208 1000 1290908841134702163507832404141335404501888684366533233220370584954692049301767706732894275507007947057155693743411595313963866032267986995513466125272491360273) := ch 4096 k22
  have k24 : Upto 98304 (decode 98304 1000 22867811945606157269517915536951829000799003450484202143465680156080754888965531139410361351382812452405764025340857740046312559863841751143420157181643553248220545603) := ch 4096 k23
  have k25 : Upto 102400 (decode 102400 1000 329402346529612518469136972281991711525642121233323031787596934094265670582753901695252936128974379486790539623129954334729384332671727804607337698782478450) := ch 4096 k24
  have k26 : Upto 106496 (decode 106496 1000 22405604787922659510930602708109553882154513470757635912814794404621163383835594020452342317483004843533298390108035547747921096478733996971245150413379275670917349426) := ch 4096 k25
  have k27 : Upto 110592 (decode 110592 1000 322703142528763124466621371490824012327793715790720513874650948796901511599645075690452871884405248595203576251958721922461881101660663920953435027016908961) := ch 4096 k26
  have k28 : Upto 114688 (decode 114688 1000 21945155018440569809367629231988008454888639012700390639531424326745190634811556751947859177958519728284882399012856686164106072459875822322397546537776502609275125794) := ch 4096 k27
  have k29 : Upto 118784 (decode 118784 1000 5301367899716339468054735415101638405440083800467151946575807229983837908225561050573210811301006821248047457020802293983648012413202779669175626450449557050490913) := ch 4096 k28
  have k30 : Upto 122880 (decode 122880 1000 93899608662922586521978249079013423286511416883776014826306288158005293305346956098719157951040794871499195463582893420072367727982001183392000326230323222092621221920962) := ch 4096 k29
  have k31 : Upto 126976 (decode 126976 1000 22694307908684980527626171927479641294323943176077582189422360709470096674466426783008196908024364862367721907536288642631008721869574384541027995478068142461175398530) := ch 4096 k30
  have k32 : Upto 131072 (decode 131072 1000 22464259376730975023204949614701544701438946892102929299444626996651363343900513383544264192081138698408220783792976210897063073190505329210563619431195357375028462434) := ch 4096 k31
  have k33 : Upto 135168 (decode 135168 1000 5428105661035073696017754097623927090235021717010355037806367742916475716287679339425968501818509500858275995141439425413000493131842084814330211553688761081200642) := ch 4096 k32
  have k34 : Upto 139264 (decode 139264 1000 320187342760173202074649113159529706296680314067421103258038300515087453102085737565420527305901065386023719894289708286678298519946185108419386461783523394) := ch 4096 k33
  have k35 : Upto 143360 (decode 143360 1000 1297775319271742232604215678750568470993922276605505202921346507462728656438827702197943295341197418804537542228655796651975197861672953913661599772689006985265) := ch 4096 k34
  have k36 : Upto 147456 (decode 147456 1000 385579167340248935853263410783373807413063214152198120405018092274757377621804730495875287604837789567304045139032446327427899753244091953208899876670793546111006435724886227) := ch 4096 k35
  have k37 : Upto 151552 (decode 151552 1000 22753314589106297377248602250997445322255205307008552901262795359039688673619066551615968516580223393655840028106367317023166475183854716767268423320761393996989989410) := ch 4096 k36
  have k38 : Upto 155648 (decode 155648 1000 377848193548055104841203525419015743140075379380979311534160781046071544653198882898570711491835228918255127777408231504470360850853202289557294876994295654032731569990402130) := ch 4096 k37
  have k39 : Upto 159744 (decode 159744 1000 1328611640700219887286275127628929192918246823963313766472953466226879309358556327452837644135634772098764835450907314989447872596928177984171981036815848833042) := ch 4096 k38
  have k40 : Upto 163840 (decode 163840 1000 22060847185465378879277527904852485790691849732797873342034801539187373381191424782421800974524455906672617364300980936599758253133097252173749319844297422980093509761) := ch 4096 k39
  have k41 : Upto 167936 (decode 167936 1000 317670709597158102811157384149779430389698579330323608425542829713423386385509764301512024789561073291148755695133796186640571694639794785940763201249607745) := ch 4096 k40
  have k42 : Upto 172032 (decode 172032 1000 1287412798730011142325742498652693481460277810602499817123764789298017954662416364557382170043760136754916781060140280012991862143912199235333507129519804383233) := ch 4096 k41
  have k43 : Upto 176128 (decode 176128 1000 93427745978570269673531733196140828608696150431312646071343502738981325652739994419755237585950365787334982567380608999520813673161058468068680265223945170306734311997459) := ch 4096 k42
  have k44 : Upto 180224 (decode 180224 1000 22578405255593670903498947731198883839527767540785613588573287233844947738261638977387431630344824076432696077077753655056974120469127579332811647858839580403407650819) := ch 4096 k43
  have k45 : Upto 184320 (decode 184320 1000 6290605776824555495274254690767034331395288251959684216578473285803985472116844973570786800830013932738984098545032184201120147744824041960487765722586560986818170732236572885583458) := ch 4096 k44
  have k46 : Upto 188416 (decode 188416 1000 1318353829607605027095004015382492893137217126110497604255958756759078453179321804002406777486431489986442617504383564776736334626238498770207814615995906195601) := ch 4096 k45
  have k47 : Upto 192512 (decode 192512 1000 318510949147678686466825761547105653627889996843618081933943079665528974775266035763288792356785189135153606486515524919208330183100017032621957101138542594) := ch 4096 k46
  have k48 : Upto 196608 (decode 196608 1000 5287511185035646158269925052911643712151412490994953141244694883116268319568170251339274948376305260496052728889112976490299712718658445608816862964258591873302545) := ch 4096 k47
  have k49 : Upto 200704 (decode 200704 1000 93663848384025673460006175952700667169243013585638452605621718088700040407472676357305615428410449649511454779262211432508937555043107566205728101297759876626289760337955) := ch 4096 k48
  have k50 : Upto 204800 (decode 204800 1000 5526711748546095437561759043075741229798264301598500011142863678726030917111325496734413603713511614764490345958496457358568808610754744248812144149564231007732226) := ch 4096 k49
  have k51 : Upto 208896 (decode 208896 1000 22406180588058246908239718247043058590409716105738261167069810232176854796379576884172878543145515790044881061099361035445720418954182579708846967322324867689369960498) := ch 4096 k50
  have k52 : Upto 212992 (decode 212992 1000 22175204164361306858453862734205377293703083880332351732069744300353127075352775303989745744117378923149849137271789786454695739963354256885532608659317612336579281057) := ch 4096 k51
  have k53 : Upto 217088 (decode 217088 1000 5357810170704731794305747001896543407552148094937488078730133355556195745374965847217809925010183030967732832642219971465890100788036681211933424483973719156523105) := ch 4096 k52
  have k54 : Upto 221184 (decode 221184 1000 315993096810713851829232432392122151581262805210519174003872776576646615077896225951349207614446250220865254457541794466704688114221520032677055391414222881) := ch 4096 k53
  have k55 : Upto 225280 (decode 225280 1000 333603529207281056693008047554403888554042200508169018820430744688592900643921429255666849202118740462952584113366421059492203346048512455068076334866957282) := ch 4096 k54
  have k56 : Upto 229376 (decode 229376 1000 1352685308397666152976237302365101120565078215166108348381062863658939650993393272335895639984896825751113001197498311734033361314955768038980505369011878559874) := ch 4096 k55
  have k57 : Upto 233472 (decode 233472 1000 5484352360551692720800427314511426503943725554241428356717671306015054148258520296973350974036945413898481893395496624362811645634541590910774699853340413787045954) := ch 4096 k56
  have k58 : Upto 237568 (decode 237568 1000 1527923252724092883061618343991170030809813936164531970214573985766202346956546758123552645634926434256534421250341875020661456005852600394776614152895120326838119639115136434978) := ch 4096 k57
  have k59 : Upto 241664 (decode 241664 1000 22003106651970268044359676408392332487823807602056964057410962829038435390801738859070456054539707173635604878017165445574840981431408618262556866875340807236178083953) := ch 4096 k58
  have k60 : Upto 245760 (decode 245760 1000 5315602057716803646199245237061997347839451586325686997429742651266865680811069613965761777900179201439016770405239504052382846132633560982765034186815762281398321) := ch 4096 k59
  have k61 : Upto 249856 (decode 249856 1000 94134099249019072108670503582143121315507369473267971370333433072703237339961172699844280831040457490329844095320204215118821383843939591653309250838860558817326936162371) := ch 4096 k60
  have k62 : Upto 253952 (decode 253952 1000 5554493584781418088288977920200418175499897869488747397297432670912210483102067505521681877875603633001701625845434612234331890676006829866953651706039782901221476) := ch 4096 k61
  have k63 : Upto 258048 (decode 258048 1000 327741305376716072693493948338368305374657268527995213170026820859173967406846483183807625565647110179339079130619236865921371481984146242535309314710110691) := ch 4096 k62
  have k64 : Upto 262144 (decode 262144 1000 91302936386691159912203228217609138710762341494347970672943684957830994289916627151719674152373402073712355933921353291518962779304042455015717406744285927771720729231378) := ch 4096 k63
  have k65 : Upto 266240 (decode 266240 1000 19134003281605211154644704893875765956945542035920677167657266633704982472472464760794238260608413063709030664981710635645037954991711908931980886145) := ch 4096 k64
  have k66 : Upto 270336 (decode 270336 1000 89417162845302543933902620111899950475349104809109500037359653014230997163920784160010393864406145120710520852159137282902535190691958445441188224515589521002182572441665) := ch 4096 k65
  have k67 : Upto 274432 (decode 274432 1000 314314879987788013999611746446378156999568586481636793730179368455351739209843088469042446767812632289629524136479796687869609835217433851850195148126420993) := ch 4096 k66
  have k68 : Upto 278528 (decode 278528 1000 22809859687379608901431162723235909475869705016538767021142042501004290476515506204661401659309307115930839376028148547178272481805671322084976750842039241500880339906) := ch 4096 k67
  have k69 : Upto 282624 (decode 282624 1000 92484027231750910122257640266188151522472696660531109101671777374296001592066747691864027079983899181092577249589982732112899810615501408437483358836320749116457128886370) := ch 4096 k68
  have k70 : Upto 286720 (decode 286720 1000 5456227295431956076007694980276106464222644180127016887957619551387875186858697130957522950713567824956213804378864445969192364324830167045355122623962629115019298) := ch 4096 k69
  have k71 : Upto 290816 (decode 290816 1000 1318360495384299982047087921167636092593042773554188561246303228401225650732296756933160179421195328540763153599456678087299728702578231104224558715328300974225) := ch 4096 k70
  have k72 : Upto 294912 (decode 294912 1000 77761464255106574689301631140661378438472347648899425928464156517433899558206502961805936691188182425967507694073225275017706859126750545222762537025617) := ch 4096 k71
  have k73 : Upto 299008 (decode 299008 1000 315158187246231702863565255407739443387680829233440077159855780684714792702994409688907894250940758036795081401491713655278779277367200912878568967361396753) := ch 4096 k72
  have k74 : Upto 303104 (decode 303104 1000 26363964805275438132417071792948377584064782059692518003695011071289253940782881046086908331283204223697157220065778504101615543612012101382455003780003268180490032492560106480219848882) := ch 4096 k73
  have k75 : Upto 307200 (decode 307200 1000 379777160156618315564742250810547042441313264147672818862674588799657471656974040238394233133925986581340562061393363985175461691535687430195675586107815814248051524666261618) := ch 4096 k74
  have k76 : Upto 311296 (decode 311296 1000 91781992812217520029494252761347777952512955158201383679931978408166598018826106046232161900992704152399804831184648290068482506968223452284984570354913771210649075253699) := ch 4096 k75
  have k77 : Upto 315392 (decode 315392 1000 22175554758802955669967082485424554807494711198488043724520727039266183685073540991130005095932318082456830394915717461412100435236960003711938035061978547686419333281) := ch 4096 k76
  have k78 : Upto 319488 (decode 319488 1000 1308012175307003074025172202338392771337474711526555173209016811816731353180611563506303004919918335563275966067389803265132422395797721989351640265381818597473) := ch 4096 k77
  have k79 : Upto 323584 (decode 323584 1000 316016838523207023926345722366830298343475844839032785819597308140308379298424818732265971727661199734368968934139084782864311626234373195923329822601969697) := ch 4096 k78
  have k80 : Upto 327680 (decode 327680 1000 5596852818900542378546007402540460251189100224993955021875741755924107569099721668160853126983053351512873942416185299394107124718974318417928855441990442043244738) := ch 4096 k79
  have k81 : Upto 331776 (decode 331776 1000 92957325197865575726284513740351857799216326342193276099575718233961861195074076808134553316577732615075527141940330478425029138843863972383350788027774362038942605444002) := ch 4096 k80
  have k82 : Upto 335872 (decode 335872 1000 376881835027239988335144917106162277388274237525468050069459155531813729436768837796544368918950312716434419012509118074734908792576444277356348572137154225044289675307450434) := ch 4096 k81
  have k83 : Upto 339968 (decode 339968 1000 1527874941993895610735746342589476250723754177004646783533558459593579631654512773228555162651380813120623187725401736155060587680628218417280122588703870815377291858619306475523) := ch 4096 k82
  have k84 : Upto 344064 (decode 344064 1000 5371938019924302409524600242908224771246029301392387053189479463258015733543801441569206707139870137971052552253679973670482216621244068187479739796410902374383729) := ch 4096 k83
  have k85 : Upto 348160 (decode 348160 1000 1297754408622350733564780143162238369589807945469881812186579437692896858070032016697110105089775917752312142865019097027387862014149979686650882380471783784497) := ch 4096 k84
  have k86 : Upto 352256 (decode 352256 1000 22983012257386831100750262589753573469372307840094691555502040099291033307666477163889043840854472814792197482510806280470903134591291042754396861499642482713023610931) := ch 4096 k85
  have k87 : Upto 356352 (decode 356352 1000 381709897899299175233608743691177142587073742007395179000017799770284846120446850012809434455934357071893907673982402392391363894849936030658382295363044816697633630793039891) := ch 4096 k86
  have k88 : Upto 360448 (decode 360448 1000 92248036529395972396772464112001465744874821391802479623277167817615120415244521604634077788342927486860307255451584837217028247505520080932510185679068310111506440126546) := ch 4096 k87
  have k89 : Upto 364544 (decode 364544 1000 374006301821685086068344790649675210473644720250258753264852105540298863711725737017351589443411855741325742036043521904325750375517915842905480309416969341515184281358172578) := ch 4096 k88
  have k90 : Upto 368640 (decode 368640 1000 6209438002803071652932804468474391928961463417993670922811265701203109143860877931309282701064030855585882463000460230650635232423428012585229069482021762561876026894111760007168129) := ch 4096 k89
  have k91 : Upto 372736 (decode 372736 1000 89416931669908909345223299824154682161117859085331801910394027890192584899744029180914552928606149257659286249525993384473406731198432122346982704286836630648930863087681) := ch 4096 k90
  have k92 : Upto 376832 (decode 376832 1000 21599989504149523191414014003526693670065348865047550855584239111709128613575847773804638530942972190217314754370098494357279337460843249317638358625478840746581819393) := ch 4096 k91
  have k93 : Upto 380928 (decode 380928 1000 22809508209739410533880803632934796935243021993409433085629233464185667698296573432176951923302837801194724017469732162889802250054937714285223304843210516402607030434) := ch 4096 k92
  have k94 : Upto 385024 (decode 385024 1000 5512563400515539880233707819764464352051028166093916929732916146471614390703641414158718874629344646492448894764390529489522977167071920282490104874544076415894402) := ch 4096 k93
  have k95 : Upto 389120 (decode 389120 1000 325216487610249066265808130325047792704964822386889716216489289382749543969986247746612399170169035713280883320297313384679918022744445893280134116175249443) := ch 4096 k94
  have k96 : Upto 393216 (decode 393216 1000 5399977140890830614184558217504068426534633052009770114828011543093672194432571464567255682662395803568388879844739051115159334061883526551349123766460455204290705) := ch 4096 k95
  have k97 : Upto 397312 (decode 397312 1000 5343812943804605791822680639799375742305005072449651946426373665614220588985330399391398725047476244136954923858556043106447614306945082618037050542306325863465041) := ch 4096 k96
  have k98 : Upto 401408 (decode 401408 1000 1488292460253830218331813819256784121036932266135371101956556338480290008868167401644574107118845604225027432853045411860210492873926030913654504371541008805087444987925031419921) := ch 4096 k97
  have k99 : Upto 405504 (decode 405504 1000 1571464070999316025444959367659884116373864015527248509184756508830937806592305944598380140784872078919099320683316373725652400375978449737512119594730980197432940787822250688595) := ch 4096 k98
  have k100 : Upto 409600 (decode 409600 1000 92719897384288085675732207999057987701814334071380765045725756724759226590084122105581901432642801309042415231646162708295514330956159404341056401254004514010228870479987) := ch 4096 k99
  have k101 : Upto 413696 (decode 413696 1000 22406447625254826838413622917209900194127830041439977386082521003946452230298185424182280989493291769517918345505322815918839982456237484731227787704759331196263858226) := ch 4096 k100
  have k102 : Upto 417792 (decode 417792 1000 1321828930994406320346772854248262992979947480152298803135563514410435880012225978538785946883714131734410032954313529201309474030559067232504665175021813104801) := ch 4096 k101
  have k103 : Upto 421888 (decode 421888 1000 368178592937393195946262346590863138093774754946470163023794697779697008698280248534988849533056415013254531575578542183677107702138005706960058892517569200449295254915514465) := ch 4096 k102
  have k104 : Upto 425984 (decode 425984 1000 88945416064109804941515250908576548670315046102972299300789307885232115022456697243325661989000632535523388038032235297852873506046025570975524221596124857825361343414305) := ch 4096 k103
  have k105 : Upto 430080 (decode 430080 1000 26430389559126305127056885691619463810883161470197690449171187728572772947409572460844147638633994817478358173055045218292539554539836429607174692951405914977760396440823507461703401666) := ch 4096 k104
  have k106 : Upto 434176 (decode 434176 1000 1559541006562146829500043574421989570267942641811590504161077685011727423938408223335679630468220689272244518058769251478491001966091367576892173063767882355504807316302389772418) := ch 4096 k105
  have k107 : Upto 438272 (decode 438272 1000 376887719656836806383423610009396739359034088698092566422272691019927212167805064423027224051335906203291969870409279150384908217119341716737003337849871556596567160789075586) := ch 4096 k106
  have k108 : Upto 442368 (decode 442368 1000 91068443391202374904469999592421903228881298365119082936295051577671882617325733889757756153755864048313070466697890339149209446192862428825997284816457391023010846801922) := ch 4096 k107
  have k109 : Upto 446464 (decode 446464 1000 90124895311372402668127344905425606965031675959428542244892981554510815887708071499940373480688116981822402660498348678494657381268163681435636261882955419462360069439601) := ch 4096 k108
  have k110 : Upto 450560 (decode 450560 1000 1297775358322216180562499374411843675005729906385820441033808406126971276821260239600326558383091933831700488199484088062780963411492089068114846679404553306161) := ch 4096 k109
  have k111 : Upto 454656 (decode 454656 1000 6468746917838459247522108854937211386647354389999186456508269381304484094623188589187002394384658811230883641074782638012790448874883499203112460618898754576068452258148394088595651) := ch 4096 k110
  have k112 : Upto 458752 (decode 458752 1000 1563502145523294042914822518719364379484456046491051656766945113128525072354720755908062088139840200316690753753689873850750430024767542043227973518652699300104703816631724278307) := ch 4096 k111
  have k113 : Upto 462848 (decode 462848 1000 6339240955265544773714190096495862556993215145960270556553876282174931518009990432826523861633878728689700115814705806167191004945645399629763775342432818272391748384158558779146259) := ch 4096 k112
  have k114 : Upto 466944 (decode 466944 1000 373970930623600898558027893286659957184885936264090633550461651996261009873485540640672427375286317751369988790383919898917886717699432735120027882311247055293008455699529747) := ch 4096 k113
  have k115 : Upto 471040 (decode 471040 1000 321035764691498847694108505339992496948599591399363339070740536451186414284087969877733709635605480908591699728565555574902622942773910269245059789058343041) := ch 4096 k114
  have k116 : Upto 475136 (decode 475136 1000 21829953958611630284405917991301645930260453541155994159680171617052223135423415948608706264476676421650321246462174272183410774059808994207609934472378279910510362689) := ch 4096 k115
  have k117 : Upto 479232 (decode 479232 1000 88472749399404194563525140432216281542985818266582165609150786031894770127736583057448126163958719800610142047995515688150318986487030457646982416394060695634958291763201) := ch 4096 k116
  have k118 : Upto 483328 (decode 483328 1000 5568727742782725278237273185028894937604486863112208975996188432360124373553104065790792173041806705933404494241543584772744355083253329391195480199557419300618402) := ch 4096 k117
  have k119 : Upto 487424 (decode 487424 1000 22579121570628990268030545413057897064631643857196262904923847737882488735213349784273475554813713709275799816996107970372621935781210042158362709272348416398637203554) := ch 4096 k118
  have k120 : Upto 491520 (decode 491520 1000 5456313248279315544076746428328544572868222693987082070704754693553438246778426694525557897658536834594337122669866449493445897965837381790060801926697549105529666) := ch 4096 k119
  have k121 : Upto 495616 (decode 495616 1000 1519961341203935468206715334391735309365414712392349693434655050314624595506851359967440183068334986342345275847665216701668294442525844710994745143329568263970637451211681497233) := ch 4096 k120
  have k122 : Upto 499712 (decode 499712 1000 21887906340188704061046277649363544339031659393487589124786649799802658998017762452932210616429568842408481195340784565561812712806254478320465936458235418468789977169) := ch 4096 k121
  have k123 : Upto 503808 (decode 503808 1000 5287562622505607545301334485844558524956885667158188985699250951949649231653799363077371775378749823091918762573603284339535774087333452796400654259018035980599313) := ch 4096 k122
  have k124 : Upto 507904 (decode 507904 1000 5582776384434085009938517618064548721747514802559301853551327963396906570841927499603148839517600684444331707992735792550402421655382706043537175741755984700637362) := ch 4096 k123
  have k125 : Upto 512000 (decode 512000 1000 22637411322044806912259002725456826501868332679070451125197625014662666932506564425341359228052509127673304763888000056672170806934854047829583218858052554730986536963) := ch 4096 k124
  have k126 : Upto 516096 (decode 516096 1000 5470203943859135259505607835483194371017426946243642730940315434574021057293213618726531622992683128072054675140127638967518907348541600235498091515851414015180850) := ch 4096 k125
  have k127 : Upto 520192 (decode 520192 1000 1321745167038518599180175988242997230303984945867752752093117194687351742090384617881838364168033772551428243962168539652992330794492008507670813945512710111393) := ch 4096 k126
  have k128 : Upto 524288 (decode 524288 1000 5358304531719126210812243099548582840961118173445561411367648792725662016949612353428816175281380351441333077544647025781013843895424704023110311932115202353594465) := ch 4096 k127
  have k129 : Upto 528384 (decode 528384 1000 88944610254296308210191500181144236902117590146797643252948046955695899198413537339760159112856691422422742719134832275077578503695863888584448934028911817858588510191649) := ch 4096 k128
  have k130 : Upto 532480 (decode 532480 1000 6452755525333068216480591248993240464786596357168835750133946412466815253431717297053215346612126796864623002346110692790643314717353728409873386250237165288131161236645757448553442) := ch 4096 k129
  have k131 : Upto 536576 (decode 536576 1000 5540602666665035431130982485766461613925234525882405538244014888709686126160366090975036547351406391396356963746143222793124559449799078394666125462327884778766466) := ch 4096 k130
  have k132 : Upto 540672 (decode 540672 1000 326892883445428534355966684793882825598447149030997802976790181249532376986208416207727420771527499895568262126074519891968996301669628660475406463901040706) := ch 4096 k131
  have k133 : Upto 544768 (decode 544768 1000 91071325105407743666695253341211191745257094207337362884242228011941446724746337878636696188831171211789659220888274442126232769815605935456964939825985936812633546752802) := ch 4096 k132
  have k134 : Upto 548864 (decode 548864 1000 1311487355945903566838745762660420753026464209273048007578529785371732328818043800096784700488990460570025283135241967397670193779888464918748710230533582618737) := ch 4096 k133
  have k135 : Upto 552960 (decode 552960 1000 89181001363485371989570224353493963377009058359276781324012089052665938810799323507962936696589126701924628854297328437674403212313919688907740127300527315421029310070833) := ch 4096 k134
  have k136 : Upto 557056 (decode 557056 1000 94134099249011991889039409363812816390617741457237497249909385140121381965244940481790171960075348006769049001252434484754570923658077062404435197015336071635923887456466) := ch 4096 k135
  have k137 : Upto 561152 (decode 561152 1000 93188938642492152406776265110831967589678474746382595240096894634487715189306521810734409550020867569353530271474710389843198869017001051195683057495569660896322540601379) := ch 4096 k136
  have k138 : Upto 565248 (decode 565248 1000 377859998916779496799993386400739779941944615871501409783875518355875360561321172280073513365754356581988110515658337198906890815612294648590411087638694443241056010054205923) := ch 4096 k137
  have k139 : Upto 569344 (decode 569344 1000 5441821660366917166272710862125366845268976934485033057656568199158858498707524883952637053597040083358463246458176976394465665147257817509655994674203435333320722) := ch 4096 k138
  have k140 : Upto 573440 (decode 573440 1000 19134003281605211010465880799593393258868003313731016593926782908752072912564054150909747716569649696039712975092471931092948354066643415249532944513) := ch 4096 k139
  have k141 : Upto 577536 (decode 577536 1000 317682994348871144083475410176911143663370005819266050584065938145818202734313905848606606400478420974204805522143935539841754440373824232480752130148401217) := ch 4096 k140
  have k142 : Upto 581632 (decode 581632 1000 76738627513048300142239162008133145600754545589977591162873588827951109100561845052490466046869610887434866625647496442386662133742901040213935645655041) := ch 4096 k141
  have k143 : Upto 585728 (decode 585728 1000 1567461346737503503718129478334645417938044940718021742896113724239572980871872138710312117557826594658602255701516850673462552161965539443062220125816999892623502578720703841218) := ch 4096 k142
  have k144 : Upto 589824 (decode 589824 1000 22579108210876690087191122454709171275569387986310829618517130058621143987725654718872678665924697404402930604300262707989601659374272611072602073716932927472083468387) := ch 4096 k143
  have k145 : Upto 593920 (decode 593920 1000 22348707587311409366000528883680341646190949089737745456526256729455688697174362478605506809987993588980162652605258789249365292291851861323526287542638356687240364066) := ch 4096 k144
  have k146 : Upto 598016 (decode 598016 1000 371107190824692820276245772261270171908971181172180798844042118005691602116508860772017108289384492078671983033134351442283757285640109364700666108874535033543716673848279185) := ch 4096 k145
  have k147 : Upto 602112 (decode 602112 1000 1304626714443208996896590050329620873546212968339274649855306592808297784215738036694688301239650308353491284937068221450502874964870920641647121595040254787665) := ch 4096 k146
  have k148 : Upto 606208 (decode 606208 1000 315158187246231702863565255407253588069891672322610957672797436815543372247263920526721042262906807156286223415940432794167081454360358276971932279057285137) := ch 4096 k147
  have k149 : Upto 610304 (decode 610304 1000 1362964958708695771685533942998531680214036266292693474173517865604706679093119601667897898127317337614137874888289066824310836140437814781769004675265855881394) := ch 4096 k148
  have k150 : Upto 614400 (decode 614400 1000 5526368508663088344019622157812912389246798322166534447010420326281941005135687712228395062124916740020848121698810813561650661961272155571920849570475519341690995) := ch 4096 k149
  have k151 : Upto 618496 (decode 618496 1000 5470461596309437075143775337279668414100365661631400467288414543768949739571513501567375476657279608839148564457106418071832110129762707388187776786018172083765698) := ch 4096 k150
  have k152 : Upto 622592 (decode 622592 1000 5413954014160842870453065673845858627653502705155634582929819766250953675562616625335553450139459849229458895450844920593930514104809317035593626433050481965269153) := ch 4096 k151
  have k153 : Upto 626688 (decode 626688 1000 1308012219715115529667848835239816442938023394354871892000086618720972417384466953895020582586405637453473040859196204756431762197542688259462687619366008258657) := ch 4096 k152
  have k154 : Upto 630784 (decode 630784 1000 5301711139599499750900084080247985250075213026316310887053956388107194595739325412748020649934825419210868988220545172109420800104223135994381499586825286488096801) := ch 4096 k153
  have k155 : Upto 634880 (decode 634880 1000 333598416582323272630394908552899807720461392740556791690075623542524933961337562146945854240510948430352521250006135816432169526462807656730900294291357890) := ch 4096 k154
  have k156 : Upto 638976 (decode 638976 1000 22694660000293162782669416620106819960581176478594769275318164604214371399246867435393077004138872755311310786943513012585365310092361192259873777317051814036175520674) := ch 4096 k155
  have k157 : Upto 643072 (decode 643072 1000 22463907899098632473445137026372769539898298950725076907053941223863907570360007626217681564176398743225688783124754857401103409834965488675551928619855532742832750658) := ch 4096 k156
  have k158 : Upto 647168 (decode 647168 1000 1325220265139298671561571124789794556007396335565777390907310231592217044951912571481091839449081279982378656001995756032789306927890117152060912034723962486786) := ch 4096 k157
  have k159 : Upto 651264 (decode 651264 1000 5371937856412265745875339768351489249027568121385000786770767690112001063790730470980876390630994132761391650367294070107213008978826339507003819237155597030916209) := ch 4096 k158
  have k160 : Upto 655360 (decode 655360 1000 5315601914526064932815959068878425493543173963257262314588382288412077822117208137234719414161126795842850090175125228594666572765670120720527053549572186822541361) := ch 4096 k159
  have k161 : Upto 659456 (decode 659456 1000 94139857858670733632190100462826994589501202537936629932220235251422022824002650814967425711397550839526939138951812030046462044273126197343108509643248725572035557196386) := ch 4096 k160
  have k162 : Upto 663552 (decode 663552 1000 5554579394752488768683238757718762338692127065593144505252456638588759922062842848597214061744806845087168779793556408893525172341329328695284607331436637864591506) := ch 4096 k161
  have k163 : Upto 667648 (decode 667648 1000 5498243432544759725868137060858309653219773548287061371608957263499668696553289351535239042708902834617466801882611172453984482846064857386391706779104577183547474) := ch 4096 k162
  have k164 : Upto 671744 (decode 671744 1000 5442422183147480630264754720184078623930360517053871736762663584208636876594562654213626196238981039085774848691333842516265911305213331160412503473432162399420834) := ch 4096 k163
  have k165 : Upto 675840 (decode 675840 1000 78374126140879733439954458364414089683548506164036833481937314718547552621926662848546357261946311316995516868008949102117832350179932899762841696993409) := ch 4096 k164
  have k166 : Upto 679936 (decode 679936 1000 317672549630675619594016020926620513386064660773333193142174432215200101042212045147978696582514776849564751598652699061422822177213438523361374022601408577) := ch 4096 k165
  have k167 : Upto 684032 (decode 684032 1000 5273586063481144990473285645095011999142743943695932521798228838974605633057090550717312761305934411188458817345938312835477772500067318023644298896233487277359105) := ch 4096 k166
  have k168 : Upto 688128 (decode 688128 1000 382680056569238333938530251848437620607678417422825077004383333286749243915422712811804001473722222611958031245700685255106882567867067303605459773089076024474959268306813090) := ch 4096 k167
  have k169 : Upto 692224 (decode 692224 1000 378820472357464946186261649918003713008573663938756197889895289625031867141140761531798246165020274372527199147992633101749712092728515728164929890020962945404676887473161891) := ch 4096 k168
  have k170 : Upto 696320 (decode 696320 1000 5456227300459884184128404925535678443678307104700751982504504743698185971889081502639204443694258424414157765091840762354427452067924224437415617033050712424579107) := ch 4096 k169
  have k171 : Upto 700416 (decode 700416 1000 321863727931487035145010472003729421266164283503816458297696009268184128026295931483614827961991428495396805289446471088830443216350625113678742486423568529) := ch 4096 k170
  have k172 : Upto 704512 (decode 704512 1000 1304641796181260938061392077146467356444104951330414340444825694568389847167097575740080176426485217517187353631085221988323397119461340425619770559035924938833) := ch 4096 k171
  have k173 : Upto 708608 (decode 708608 1000 18783672365843624645469728820942238420261396130314351356784334538867613509801448303067191373323193646510309339719846455107451833180305722487528947729) := ch 4096 k172
  have k174 : Upto 712704 (decode 712704 1000 93666557729204536736448520720162990015946270036130783105620222323602420753601312559554469056063073629373890779105373638741795075560576447309570034656637780352642105868866) := ch 4096 k173
  have k175 : Upto 716800 (decode 716800 1000 1555558600630054320191437437913244485778852037256301853882142635812700377321068089000593259179327342776414594625966671377178389861422561835150355598323732092274598452610261450866) := ch 4096 k174
  have k176 : Upto 720896 (decode 720896 1000 375916160493026425490353660573379477311541009769755528461951958039585313769352294084815999986636564982729758691270110379499964775703981997056738475035694505487240269151469618) := ch 4096 k175
  have k177 : Upto 724992 (decode 724992 1000 1523965040126952578416614156911273178319670623793427490779446323998474245116844340793024566626034153297258286731720086892470241014563244165545481117847226866789825199235511484562) := ch 4096 k176
  have k178 : Upto 729088 (decode 729088 1000 77964852417395822758166448687009080121039723306397076096845424053284948278321705349878306288649623393360321642279993498240346729910539638116825346211937) := ch 4096 k177
  have k179 : Upto 733184 (decode 733184 1000 1294279224761356270242071090322690940019289383237293842672834200068345330857646833917348124274014784066165302634030622223956329531758424941800035837968426139681) := ch 4096 k178
  have k180 : Upto 737280 (decode 737280 1000 93898511038653086373138545517822310685339884009439954760031298754025439047516413083190173741104047674994089902950498432806365708659162199823672902828726426017774531510323) := ch 4096 k179
  have k181 : Upto 741376 (decode 741376 1000 22694308522653907151614136381875379533555629913302890419188795889743981648405967604919762108556181061744678446221847086010912693647078089704136562714360569027747840130) := ch 4096 k180
  have k182 : Upto 745472 (decode 745472 1000 22464019923581734650173832306354339981565340236702507061493352698781047712358516220620752597438637759956310165805185405682374861153082620118940428914837781320863515490) := ch 4096 k181
  have k183 : Upto 749568 (decode 749568 1000 91068445800589971900380949964634977608265000032135921215788157737372253941921000989996575890033194498063794733116251115419386581123772696354933254781467759893491844055042) := ch 4096 k182
  have k184 : Upto 753664 (decode 753664 1000 5371852209953857735316366118141884454028355866651126878258865231091635935839053585132940814363855275508319860368665701318642570151494482983091678685048812823838833) := ch 4096 k183
  have k185 : Upto 757760 (decode 757760 1000 5315619100821866779420464583584524146043817660382527121250544807363115229364243739234040660468928067318945288780724301863377390871129548193750761354049229260193841) := ch 4096 k184
  have k186 : Upto 761856 (decode 761856 1000 5610884300129491362091281936356622851345597875322479075702527056578110128074190504232925868361063378337066420357845149435125745009089832205524221613228215552049363) := ch 4096 k185
  have k187 : Upto 765952 (decode 765952 1000 5554836824664462434464149805629536211499558181972422287405602397077312221952273360631928052687260199961621209861287755868812924856919799397000057904430031333229090) := ch 4096 k186
  have k188 : Upto 770048 (decode 770048 1000 5498329242515830459759403095712158931146723226184641714721979286059703030960443937479749313522367999767718559756339072462083319438723903956012023330533301705244754) := ch 4096 k187
  have k189 : Upto 774144 (decode 774144 1000 1328642603612507575178391081758779432491066696767338586651406345976801058396548784036664186967984522774245630937610336771754194731569272601866813657385408397330) := ch 4096 k188
  have k190 : Upto 778240 (decode 778240 1000 90363531884672747481377365768044523831126487386521331532809946948686336554492297559943130917486622079096937236569300005751348597524135486084764782049405561267767273324562) := ch 4096 k189
  have k191 : Upto 782336 (decode 782336 1000 366245865383864602894306814699322229832240096858493675313200570273540202046752247069713859053148370887693165412990448245177220132614072575942062876676233294915447100427927617) := ch 4096 k190
  have k192 : Upto 786432 (decode 786432 1000 5273414283745933676797862683335662891022151975378385547289327854005833638092251857519558982268071853872577783210581574002722340208244993176368686391801050808057857) := ch 4096 k191
  have k193 : Upto 790528 (decode 790528 1000 93427748185848348450072695549582249576912304626049325665342442336571669829077168023122733273195678221750151530671986616031611402824898243973012159780128440701741727482019) := ch 4096 k192
  have k194 : Upto 794624 (decode 794624 1000 1345777824854161535221844572284014798829388845188295749084806707953734546217228612584327022865488212976799078705507930215918494402867298216543775225295815114850) := ch 4096 k193
  have k195 : Upto 798720 (decode 798720 1000 5456313248278881517814919370498527052052646334131237217555792047156190791681923689677413403182819736333215224395197680112199304526181502004565778149124130854470466) := ch 4096 k194
  have k196 : Upto 802816 (decode 802816 1000 321863727931544196068102162969472516116586687096087188218285291739278865786351615015795695772272512841372574668563258703029842030473768009862999508708884625) := ch 4096 k195
  have k197 : Upto 806912 (decode 806912 1000 21887976068999967756719884939855278607866623083389078044478874241875599529828643610368019899472993756199447880016834923414036685235256568626714819307324964040380448849) := ch 4096 k196
  have k198 : Upto 811008 (decode 811008 1000 1290908841925843708989826247392091244203270302669244903850241630511788771870428367833049970452422130551182116152474937104169482629289106727207023755844726685713) := ch 4096 k197
  have k199 : Upto 815104 (decode 815104 1000 1362944009008727360717376302410119434865655601765047629372822904140816064172846456697314560120976552148969053626292239042935957723301051149575038582412646154418) := ch 4096 k198
  have k200 : Upto 819200 (decode 819200 1000 22637411322044804249433438837762823393931500712465983642366493466842244676390856445193312753932075248878084359836323905443948682292988182501470145910532566589795074562) := ch 4096 k199
  have k201 : Upto 823296 (decode 823296 1000 22406124351635815117438942164843393646137984010055044423563103632500014152883577652815585490118924253968655526096996479873614024318607150726794217414116329713142988850) := ch 4096 k200
  have k202 : Upto 827392 (decode 827392 1000 78782151164920246552239380235869079728886956155247487910088449606408802308665077246546856579670180515789279547772975276277326502647760662498787082829985) := ch 4096 k201
  have k203 : Upto 831488 (decode 831488 1000 319359370926019604306075699154308612160106898888172433700434236231870272636186013365869022943786327407631028235701601898691790704092632834681578422077096033) := ch 4096 k202
  have k204 : Upto 835584 (decode 835584 1000 315991265159101852442764938647686035902600790093492848642257725689694710363345506397228776727325532244930021070325405901692469777789050076531244312492638241) := ch 4096 k203
  have k205 : Upto 839680 (decode 839680 1000 93901046217160780862598752777152442693386816839815115612273814256633593320570075200588524167345509114822931033503886501934207342627690379960488966107125767928534124332003) := ch 4096 k204
  have k206 : Upto 843776 (decode 843776 1000 380747306381836130295646363235356426796851808028624712170109550402626926225389409579011099577352035868357309468229478625697246718611936508735416359363576365573461593744932994) := ch 4096 k205
  have k207 : Upto 847872 (decode 847872 1000 376881835027187262184091663137785008111580222442331423389809936382274919812882306260892124329666921768397712047970420427833455009855282170533087988730700395010902022345916482) := ch 4096 k206
  have k208 : Upto 851968 (decode 851968 1000 25633893050452698515919476025747003791948274614232063246467336216829211476776336739210393565477951997573289225081254182792780064723546222804175831188038017606578660156076950971487028002) := ch 4096 k207
  have k209 : Upto 856064 (decode 856064 1000 1311487317662455620606916338227261328755095380605783560390500016429069328549088016962184789925817080623335319622880104832945984801538784429704265522401870348401) := ch 4096 k208
  have k210 : Upto 860160 (decode 860160 1000 5315601910336124564490328975874087808485594752171479364778709133729442013656893817595154891021889235319712518648893489781932950308373841139837328974856837035917361) := ch 4096 k209
  have k211 : Upto 864256 (decode 864256 1000 6468984381959793172464887147242866671660753903287313350471578848173726324194706535356568224311794841230593943459579498136431676978136956648129442407299359837135817265722810600784082) := ch 4096 k210
  have k212 : Upto 868352 (decode 868352 1000 80828519782246692244451746808372206844703284165287754079828107316208984232992299962165823508737841472094212762154375688848020231288034473487550041555090) := ch 4096 k211
  have k213 : Upto 872448 (decode 872448 1000 377849847018109874121636172762090393182407871284136002965652811030139860220844459081762534000092102828002834435423495348508649837460080681672801422478242977848474944340361219) := ch 4096 k212
  have k214 : Upto 876544 (decode 876544 1000 1531809022112635341596519403277253791891352928691947432036275983775317632669239966994082499996579683755131051981097764017158950843519218541436561024588493647799283632395080433682) := ch 4096 k213
  have k215 : Upto 880640 (decode 880640 1000 22060003852580630532229551855091332225663502338633793441136931264770332164782372167528532897796871442509270833367460291149835062884940023739269222092484318869724463233) := ch 4096 k214
  have k216 : Upto 884736 (decode 884736 1000 89419810962198434441132136604241082938201861843458736756992604056794513090589303860075038837313498628054039108958829718895455425575949190335529412709631946880969447964737) := ch 4096 k215
  have k217 : Upto 888832 (decode 888832 1000 1287433748429979725834924138081107188454473878120652163425763700175283485281997386754553893535818809528654300586609695146319913329540951357291978054151211974657) := ch 4096 k216
  have k218 : Upto 892928 (decode 892928 1000 22809859742297990182476040682191982612803693469809452884493591927066774432315105157653696151823949729701835384111749630007859702519673638132415738078425207205764268067) := ch 4096 k217
  have k219 : Upto 897024 (decode 897024 1000 5512477460866925515562522968654906223513617197255148521881591933665205075541593709398671844022055241258488181648882041182195155598656247227637027270858676169146466) := ch 4096 k218
  have k220 : Upto 901120 (decode 901120 1000 22348707015818886999058183393791980585431661199785273345250821387411244552288317039298908833975528575737259332666414678455211043650541000145965766955145141518800322594) := ch 4096 k219
  have k221 : Upto 905216 (decode 905216 1000 1519927508810160156906202575329650455617585764317526974829352256036361907479292973414243861426489793928034062384631695612432870817580971918706974869640461269024012865218941157521) := ch 4096 k220
  have k222 : Upto 909312 (decode 909312 1000 21887905742953191331105863433072450913534028951024881423752940381702743671797332536254392840916633732026625979104237636700330267977383782897405563556584831676801286225) := ch 4096 k221
  have k223 : Upto 913408 (decode 913408 1000 88706264110482471072625616739295147260499571679072453489366765403079557042539828978603746707588129904847063472530639628231002652403684213472810990070972257312920554307601) := ch 4096 k222
  have k224 : Upto 917504 (decode 917504 1000 383640530009970406325120945081155233524292878511190054791023460897430979876947311409689097507812220051701314051428157075474183581012036494989061506827494226264822010189054131) := ch 4096 k223
  have k225 : Upto 921600 (decode 921600 1000 5526368508663088907079582505729708787561543037382296428868396933532619319527760789697594842766616543107035412913409571639203092751049542777444371212829353609134194) := ch 4096 k224
  have k226 : Upto 925696 (decode 925696 1000 22407010698483609080939019595150268718319856710414481033085049938840346422927210658413683432445639301218710366853722995161943168349525799308028066704857629225850307011) := ch 4096 k225
  have k227 : Upto 929792 (decode 929792 1000 322701911910510587529218351200670850557590178784905522175051511690865023204334569076154728099544140032642792762887930576938400174825834357879917310512332961) := ch 4096 k226
  have k228 : Upto 933888 (decode 933888 1000 21945646352389130212290338973773130822364123206230065922318966403859805640349875771872852016327330067974977795922115897157410452763557110392536592480163784130375581793) := ch 4096 k227
  have k229 : Upto 937984 (decode 937984 1000 21715808244935743641808163776121470297987779361902228439356185719272634906359385167377544876967752794813908243703125259021328471895839430385416656426282605983099453473) := ch 4096 k228
  have k230 : Upto 942080 (decode 942080 1000 384612797083221083638158815000289718757257795908952343028866017245080510154762805113364347986379317619471136059601291902002334542816700095307204744578831372992513219704389699) := ch 4096 k229
  have k231 : Upto 946176 (decode 946176 1000 26165160949111375380229821426870517179598165857276493973379492253818543617160500403684686234671377455970851766069169643623450616167571740245674364489709953030729880219931623928030496451) := ch 4096 k230
  have k232 : Upto 950272 (decode 950272 1000 376881825374336293264281624090484406567796683325391424243196609408845322725128956118847092612807244548227554521864076807346660354168198556410374075697358816770198920865185858) := ch 4096 k231
  have k233 : Upto 954368 (decode 954368 1000 373016353999164637345141182528487389991900533997750266539913451721199765924754552447418005807387678815053090820900479725577903420873874958182799044364805228155042724953391106) := ch 4096 k232
  have k234 : Upto 958464 (decode 958464 1000 90126164498883397798549070984783167040152522101226409632708515328689793507090225729479696231326001824842727977598255214935538016990863145043367799818628902790512794337393) := ch 4096 k233
  have k235 : Upto 962560 (decode 962560 1000 21772706028409440045440663349628583456286951063590282188523474196482385982621556679935840438108258130751891603375101058935469579555993962995302965427487355537401708593) := ch 4096 k234
  have k236 : Upto 966656 (decode 966656 1000 94138416080697801542381348844350765448233905237465389907748065393697147263406879979755445253082422014236507027417783964707791178631534939694758275444686103846958520599138) := ch 4096 k235
  have k237 : Upto 970752 (decode 970752 1000 6403994033256228742396928610078926002582353483417165055744180056391907291006497917849678216898751028377474576894694827392779146390804685056649151128362274793589228156356362075242643) := ch 4096 k236
  have k238 : Upto 974848 (decode 974848 1000 1547650742413855263667008340539068395803021843898082174879667075166402431793585599862168239733767019600775583485220832004281675515523899408709234624725753918278050263595563679827) := ch 4096 k237
  have k239 : Upto 978944 (decode 978944 1000 373994508073935326684036990908633609263252553241250867679173016793542045992818400820452246231147216878766180170557292920597704144032995465660980379824371812851012421534089634) := ch 4096 k238
  have k240 : Upto 983040 (decode 983040 1000 5385924888348698683681786157681817031477777916031980763864028086519088061764880743384761439516988542819422741499977057079518578412347240296897411363254172528083073) := ch 4096 k239
  have k241 : Upto 986746 (decode 986746 1000 375927249329368070715153100352239160514513697585498579372271068402644009671744762312803551254867825529898446764850110984043885716171082374866673856823382563820335769429344706) := ch 3706 k240
  exact k241.2
end Erdos848.Greedy
lemma Erdos848.statement_small : ∀ N ≤ 986746, Erdos848.Statement N := Erdos848.Greedy.allSmall

theorem Erdos848.R3H1_candidate : ∀ N : ℕ, N ≤ 986746 → ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N →
    (∀ a ∈ A, ∀ b ∈ A, ¬ Squarefree (a*b+1)) → A.card ≤ (N+18)/25 :=
  fun N hN A hA hadm => Erdos848.statement_small N hN A hA hadm

theorem OMA.solution : OMA.R_Erdos848_erdos_848_R3.H1 := Erdos848.R3H1_candidate
