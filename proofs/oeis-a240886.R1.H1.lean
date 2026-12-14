import OMAReductions.R_oeis_a240886_R1

/-! The exclusive prefix sum is advanced exactly once per prime. Above 4096
coprimality with the primorial through 4096 decides primality on this interval.
The digit sum uses three blocks of six ternary digits, with a checked lookup
table. Each numerical block checks both its ending sum and its complete list
of hits, which are passed unchanged into the next block. -/
namespace PrimeTernary
open OMA.S_oeis_a240886

private def smallPrimes : ℕ := 1203914594293071947027859878588534472710996843355561850008714936932493122716058548993681173695214007103209640253414271055512275013812954973284983748123889548756867132787002962025393760304108479036240027207974200954446015030713121721243894717674810318073260170091267295656918827216831511361604639538713700822981636245151463207541784909327485329149774091398436645530969812113940049385388758729878655956582822688730136895519226934682254377010799453120336612037247767859331311284957451163389106480393405712715976385749209909249159316540861734793182311253035165594833153385348300441152504290832724153505048124175621107035375435262770194816302091434597711666798897674364261583030107119033138212110956062888666113566783294152431824045531848558046621648807342973220362317375323219496422314824084846622503125154821026247955026662525482755381826272358269469160145068062455724356876533304403463637906391633612222610863145441779899494959630077492123499253599733489847429144788640200992682192404085835653560292502805178604325584812465701837943420761452535692233224879813968943516869212625984782664303785176111487814414757602918732692756244537976752509560706440586112581760113922696175340682657545311951868927766672143299915528080417165822902526811292288168986895072939171876177359720739881760245963313420929915871477959173502859145145471669357495827273283672758028500165371848642604827171256762148357097918430088955731073776960447076634186306738209760103349302030423090436147097180660135306558298332952255202815029248435980640982412467393370803158427382465041038794618973312066730307466724656856504254334276221965307101039125575493234571983245748615492409025401499971934486222185720070988132252215199568024119074497556388084447761509381108623156788854266062940790
private def digitTable : ℕ := 50600597282867993637489502190114368897310797259621445704730325676998458076506145742082802331660902608772087166893476976270353233630090700588791169171562378881474704709552115583791534907378084721777732932078552497495608580592834167456408038911721794193996390466429164741838722565344412320918950517676069993546788498759442143309055715971874584579893098315480516030881506868249555675009306817592018171816282714403387372989634522540585161767461334448457176168417738009108287767343035670351625193732916148212475033988848020668809442837502615178689865820245264712693780219320221512687373762649339705501682311358219415698540311612796398068735854298818412017604304253798780446012236681780749079210229918627192888720600297932075502929394100375445492007343569423551138191551853129533452389982288024492297200162019812049811772153013950016288844434871351805294059643598572437649229457003024
private def lookup (r : ℕ) := (digitTable >>> (4*r))%16
private def digitWeight (n : ℕ) :=
  lookup (n%729) + lookup (n/729%729) + lookup (n/531441)
private def smallCheck (n : ℕ) : Bool :=
  decide (2 ≤ n) && (List.range 63).all (fun i => decide (n ≤ i+2 ∨ n%(i+2) ≠ 0))

private theorem smallCheck_spec (n : ℕ) (hn : n ≤ 4096) : smallCheck n = true ↔ n.Prime := by
  simp only [smallCheck,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range]
  constructor
  · rintro ⟨two,test⟩
    by_contra np
    have small := Nat.minFac_sq_le_self (by omega : 0<n) np
    have prime := Nat.minFac_prime (by omega : n≠1)
    have p2 := prime.two_le
    have lt := (Nat.not_prime_iff_minFac_lt two).mp np
    have lim : n.minFac ≤ 64 := by nlinarith
    have u := test (n.minFac-2) (by omega)
    rw [show n.minFac-2+2=n.minFac by omega] at u
    exact (u.resolve_left (by omega)) (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n))
  · intro pn
    refine ⟨pn.two_le,fun i _ => ?_⟩
    by_cases h : n ≤ i+2
    · exact Or.inl h
    · right
      intro div
      rcases (Nat.dvd_prime pn).mp (Nat.dvd_of_mod_eq_zero div) with a|a <;> omega

private def isPrime (n : ℕ) : Bool :=
  if n ≤ 4096 then smallCheck n else Nat.gcd n smallPrimes == 1

private def factors : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271, 3299, 3301, 3307, 3313, 3319, 3323, 3329, 3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389, 3391, 3407, 3413, 3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499, 3511, 3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581, 3583, 3593, 3607, 3613, 3617, 3623, 3631, 3637, 3643, 3659, 3671, 3673, 3677, 3691, 3697, 3701, 3709, 3719, 3727, 3733, 3739, 3761, 3767, 3769, 3779, 3793, 3797, 3803, 3821, 3823, 3833, 3847, 3851, 3853, 3863, 3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923, 3929, 3931, 3943, 3947, 3967, 3989, 4001, 4003, 4007, 4013, 4019, 4021, 4027, 4049, 4051, 4057, 4073, 4079, 4091, 4093]
private def factorBlock (i : ℕ) : Bool :=
  (List.range 64).all fun d => 1 < Nat.gcd (64*i+d+2) smallPrimes

private theorem small_dvd (p : ℕ) (hp : p.Prime) (hl : p≤4096) : p ∣ smallPrimes := by
  have blocks : (List.range 64).all factorBlock = true := by decide +kernel
  have pos := hp.two_le
  have i : (p-2)/64 < 64 := by omega
  have hh := List.all_eq_true.mp (List.all_eq_true.mp blocks _ (List.mem_range.mpr i))
    ((p-2)%64) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have eqn : 64*((p-2)/64) + (p-2)%64+2=p := by omega
  have nontriv : 1 < Nat.gcd p smallPrimes := by simpa [eqn] using hh
  have dg := (Nat.dvd_prime hp).mp (Nat.gcd_dvd_left p smallPrimes)
  have := Nat.gcd_dvd_right p smallPrimes
  rcases dg with e|e
  · omega
  · rwa [e] at this

private theorem large_not_dvd (p : ℕ) (hp : p.Prime) (h : 4096<p) : ¬p ∣ smallPrimes := by
  have prod : factors.prod=smallPrimes := by decide +kernel
  have good : factors.all (fun r => decide (0<r ∧ r≤4096)) = true := by decide +kernel
  have clear (l : List ℕ) (hl : ∀ a ∈ l, 0<a ∧ a≤4096) : ¬p ∣ l.prod := by
    induction l with
    | nil => simpa using hp.not_dvd_one
    | cons a t ih =>
      rw [List.prod_cons,hp.dvd_mul]
      intro e
      rcases e with u|u
      · obtain ⟨pos,lim⟩ := hl a (by simp)
        exact (not_le_of_gt h) ((Nat.le_of_dvd pos u).trans lim)
      · exact ih (fun x hx => hl x (by simp [hx])) u
  rw [←prod]
  exact clear factors (fun a ha => of_decide_eq_true (List.all_eq_true.mp good a ha))

private theorem isPrime_spec (n : ℕ) (bound : n < 4097^2) :
    isPrime n = true ↔ n.Prime := by
  unfold isPrime
  split_ifs with h
  · exact smallCheck_spec n h
  rw [beq_iff_eq]
  change n.Coprime smallPrimes ↔ _
  constructor
  · intro cop
    by_contra hn
    have small := Nat.minFac_sq_le_self (by omega : 0<n) hn
    have prime := Nat.minFac_prime (by omega : n≠1)
    have lim : n.minFac ≤ 4096 := by nlinarith
    have dv : n.minFac ∣ Nat.gcd n smallPrimes :=
      Nat.dvd_gcd (Nat.minFac_dvd n) (small_dvd _ prime lim)
    rw [show Nat.gcd n smallPrimes=1 from cop] at dv
    have := Nat.le_of_dvd (by decide : 0<1) dv
    have := prime.two_le
    omega
  · intro pn
    exact pn.coprime_iff_not_dvd.mpr (large_not_dvd _ pn (by omega))

private theorem sum_block (j n : ℕ) :
    (Nat.digits 3 n).sum = (Nat.digits 3 (n%3^j)).sum + (Nat.digits 3 (n/3^j)).sum := by
  induction j generalizing n with
  | zero => simp [Nat.mod_one]
  | succ j ih =>
    let d := n%3
    let q := n/3
    have h : n = d+3*q := by dsimp [d,q]; omega
    have hd : d<3 := Nat.mod_lt _ (by decide)
    have r : n%3^(j+1) = d+3*(q%3^j) := by
      let P := 3^j
      have div := Nat.div_add_mod q P
      have modlt := Nat.mod_lt q (show 0<P by positivity)
      have hd' : d+3*(q%P)<3*P := by omega
      have rep : n = (d+3*(q%P)) + (3*P)*(q/P) := by
        rw [h]; nlinarith only [div]
      rw [pow_succ']
      change n%(3*P)=d+3*(q%P)
      conv_lhs => rw [rep]
      rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hd']
    have t : n/3^(j+1)=q/3^j := by rw [pow_succ',← Nat.div_div_eq_div_mul]
    rw [r,t,OMA.R_oeis_a240886_R1.digit_append _ _ hd]
    conv_lhs => rw [h,OMA.R_oeis_a240886_R1.digit_append _ _ hd,ih q]
    omega

set_option maxRecDepth 10000 in
private theorem look : ∀ r ∈ List.range 729, lookup r = (Nat.digits 3 r).sum := by
  have trueFor : (List.range 729).all (fun r => lookup r == (Nat.digits 3 r).sum) = true := by decide +kernel
  intro r h
  exact beq_iff_eq.mp (List.all_eq_true.mp trueFor r h)

private theorem weight_spec (n : ℕ) (h : n<4097^2) : digitWeight n = (Nat.digits 3 n).sum := by
  unfold digitWeight
  rw [look _ (List.mem_range.mpr (Nat.mod_lt _ (by decide))),
      look _ (List.mem_range.mpr (Nat.mod_lt _ (by decide))),
      look _ (List.mem_range.mpr (by norm_num at h; omega))]
  have e := sum_block 6 n
  have f := sum_block 6 (n/729)
  norm_num [Nat.div_div_eq_div_mul] at e f
  omega

private theorem total_next (n : ℕ) : digitSumPrimesBelow (n+1) =
    digitSumPrimesBelow n + if n.Prime then (Nat.digits 3 n).sum else 0 := by
  simp [digitSumPrimesBelow,Finset.sum_filter,Finset.sum_range_succ]

private def move (st : ℕ × List ℕ) (n : ℕ) : ℕ × List ℕ :=
  if isPrime n then
    (st.1+digitWeight n, if n=st.1 then n::st.2 else st.2)
  else st

private def Good (n : ℕ) (st : ℕ × List ℕ) : Prop :=
  st.1 = digitSumPrimesBelow n ∧
  (∀ a < n, a∈S ↔ a∈st.2) ∧ (∀ a∈st.2, a < n)

private theorem move_good (n : ℕ) (st : ℕ × List ℕ) (g : Good n st)
    (lt : n < 4097^2) : Good (n+1) (move st n) := by
  obtain ⟨tot,iff,old⟩ := g
  have fresh : n∉st.2 := fun h => (Nat.lt_irrefl n) (old n h)
  by_cases pn : n.Prime
  · have eq := (isPrime_spec n lt).mpr pn
    simp only [Good,move,eq,if_true]
    constructor
    · simp [total_next,pn,tot,weight_spec n lt]
    · have mem (a : ℕ) : a ∈ (if n=st.1 then n::st.2 else st.2) ↔
          (a=n ∧ n=st.1) ∨ a∈st.2 := by by_cases b : n=st.1 <;> simp [b]
      constructor
      · intro a ha
        rw [mem]
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ha) with h|rfl
        · simp [iff a h,ne_of_lt h]
        · simp [S,pn,tot,fresh]
      · intro a ha
        rcases (mem a).mp ha with ⟨h,_⟩|h
        · omega
        · exact Nat.lt_succ_of_lt (old a h)
  · have eq : isPrime n ≠ true := fun h => pn ((isPrime_spec n lt).mp h)
    simp only [Good,move,if_neg eq]
    refine ⟨by simp [total_next,pn,tot],?_,fun a ha => Nat.lt_succ_of_lt (old _ ha)⟩
    intro a ha
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ha) with h|rfl
    · exact iff _ h
    · simp [S,pn,fresh]

private theorem fold_range {α : Type} (P : ℕ → α → Prop) (f : α → ℕ → α)
    (st : α) (len : ℕ) (init : P 0 st)
    (step : ∀ i < len, ∀ v, P i v → P (i+1) (f v i)) :
    P len ((List.range len).foldl f st) := by
  induction len with
  | zero => simpa using init
  | succ k ih =>
    rw [List.range_succ,List.foldl_append]
    exact step k (by omega) _ (ih (fun i hi => step i (by omega)))

private def residues : List ℕ := [1, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 121, 127, 131, 137, 139, 143, 149, 151, 157, 163, 167, 169, 173, 179, 181, 187, 191, 193, 197, 199, 209]

private def wheel (base : ℕ) (acc : ℕ × List ℕ) :=
  residues.foldl (fun st r => move st (base+r)) acc

private theorem filter_wheel (l : List ℕ) (b : ℕ) (h : ∀ x∈l, ¬x.Coprime 210 →
    ∀ st, move st (b+x)=st) (st : ℕ × List ℕ) :
    (l.filter (fun x => decide (x.Coprime 210))).foldl (fun v r => move v (b+r)) st =
      l.foldl (fun v r => move v (b+r)) st := by
  induction l generalizing st with
  | nil => rfl
  | cons a t ih =>
    have tail := ih (fun x hx => h x (by simp [hx]))
    by_cases c : a.Coprime 210
    · simpa only [List.filter_cons,decide_eq_true c,if_true,List.foldl_cons] using tail (move st (b+a))
    · simpa only [List.filter_cons,decide_eq_false c,Bool.false_eq_true,if_false,List.foldl_cons,h a (by simp) c st] using tail st

private theorem wheel_good (i : ℕ) (hi : 0 < i) (st : ℕ × List ℕ)
    (bound : 210*i+210 ≤ 4097^2) (g : Good (210*i) st) :
    Good (210*i+210) (wheel (210*i) st) := by
  have residues_ok : (List.range 210).filter (fun x => decide (x.Coprime 210)) = residues := by decide
  unfold wheel
  rw [←residues_ok,filter_wheel]
  · apply fold_range (fun j => Good (210*i+j)) _ st 210 (by simpa using g)
    intro k hk v hv
    exact move_good (210*i+k) _ hv (by omega)
  · intro x hx nc v
    have hl := List.mem_range.mp hx
    have np : ¬(210*i+x).Prime := by
      intro hp
      have nd : ¬(210*i+x) ∣ 210 := by
        intro dv
        have le := Nat.le_of_dvd (by decide : 0 < 210) dv
        have eq : 210*i+x=210 := by omega
        rw [eq] at hp
        exact (by norm_num : ¬Nat.Prime 210) hp
      apply nc
      apply (Nat.coprime_add_mul_left_left x 210 i).mp
      rw [Nat.add_comm]
      exact hp.coprime_iff_not_dvd.mpr nd
    simp [move,show isPrime (210*i+x) ≠ true from fun h => np ((isPrime_spec _ (by omega)).mp h)]

private def batch (start len : ℕ) (st : ℕ × List ℕ) :=
  (List.range len).foldl (fun v i => wheel (start+210*i) v) st

private theorem batch_good (i len : ℕ) (hi : 0 < i) (st : ℕ × List ℕ)
    (cap : 210*(i+len) ≤ 4097^2) (g : Good (210*i) st) :
    Good (210*(i+len)) (batch (210*i) len st) := by
  apply fold_range (fun j => Good (210*(i+j))) _ st len (by simpa using g)
  intro j hj v hv
  rw [←Nat.mul_add]
  simpa only [Nat.mul_add,Nat.mul_one,Nat.add_assoc] using
    wheel_good (i+j) (by omega) v (by omega) hv

/- Above 4096 the bounded trial division branch is unreachable. Destructure
the accumulator once per prime, and unroll the 48 residues so kernel reduction
does not rebuild a fold over the same list at every wheel. -/
private def fast (st : Nat × List Nat) (n : Nat) : Nat × List Nat :=
  match Nat.beq (Nat.gcd n smallPrimes) 1 with
  | false => st
  | true => match st with
    | (s, hits) => (Nat.add s (digitWeight n), bif Nat.beq n s then n::hits else hits)

private theorem fast_eq (st : Nat × List Nat) (n : Nat) (hn : 4096 < n) :
    fast st n = move st n := by
  rcases st with ⟨s,hits⟩
  have be (a b : Nat) : Nat.beq a b = decide (a = b) := by
    apply Bool.eq_iff_iff.mpr
    simp [Nat.beq_eq]
  unfold move isPrime
  rw [if_neg (Nat.not_le.mpr hn)]
  by_cases hg : Nat.gcd n smallPrimes = 1 <;> simp [fast, be, hg]

private def fastWheel (base : Nat) (acc : Nat × List Nat) :=
  let acc := fast acc (Nat.add base 1)
  let acc := fast acc (Nat.add base 11)
  let acc := fast acc (Nat.add base 13)
  let acc := fast acc (Nat.add base 17)
  let acc := fast acc (Nat.add base 19)
  let acc := fast acc (Nat.add base 23)
  let acc := fast acc (Nat.add base 29)
  let acc := fast acc (Nat.add base 31)
  let acc := fast acc (Nat.add base 37)
  let acc := fast acc (Nat.add base 41)
  let acc := fast acc (Nat.add base 43)
  let acc := fast acc (Nat.add base 47)
  let acc := fast acc (Nat.add base 53)
  let acc := fast acc (Nat.add base 59)
  let acc := fast acc (Nat.add base 61)
  let acc := fast acc (Nat.add base 67)
  let acc := fast acc (Nat.add base 71)
  let acc := fast acc (Nat.add base 73)
  let acc := fast acc (Nat.add base 79)
  let acc := fast acc (Nat.add base 83)
  let acc := fast acc (Nat.add base 89)
  let acc := fast acc (Nat.add base 97)
  let acc := fast acc (Nat.add base 101)
  let acc := fast acc (Nat.add base 103)
  let acc := fast acc (Nat.add base 107)
  let acc := fast acc (Nat.add base 109)
  let acc := fast acc (Nat.add base 113)
  let acc := fast acc (Nat.add base 121)
  let acc := fast acc (Nat.add base 127)
  let acc := fast acc (Nat.add base 131)
  let acc := fast acc (Nat.add base 137)
  let acc := fast acc (Nat.add base 139)
  let acc := fast acc (Nat.add base 143)
  let acc := fast acc (Nat.add base 149)
  let acc := fast acc (Nat.add base 151)
  let acc := fast acc (Nat.add base 157)
  let acc := fast acc (Nat.add base 163)
  let acc := fast acc (Nat.add base 167)
  let acc := fast acc (Nat.add base 169)
  let acc := fast acc (Nat.add base 173)
  let acc := fast acc (Nat.add base 179)
  let acc := fast acc (Nat.add base 181)
  let acc := fast acc (Nat.add base 187)
  let acc := fast acc (Nat.add base 191)
  let acc := fast acc (Nat.add base 193)
  let acc := fast acc (Nat.add base 197)
  let acc := fast acc (Nat.add base 199)
  let acc := fast acc (Nat.add base 209)
  acc

private theorem fastWheel_eq (base : Nat) (acc : Nat × List Nat) (hb : 4096 < base) :
    fastWheel base acc = wheel base acc := by
  have aux (l : List Nat) (v : Nat × List Nat) :
      l.foldl (fun st r => fast st (base+r)) v =
      l.foldl (fun st r => move st (base+r)) v := by
    induction l generalizing v with
    | nil => rfl
    | cons r rs ih =>
      simp only [List.foldl_cons, fast_eq _ (base+r) (by omega), ih]
  unfold wheel
  rw [← aux]
  simp only [residues,List.foldl_cons,List.foldl_nil]
  rfl

private def scan (start len : Nat) (st : Nat × List Nat) :=
  if start ≤ 4096 then batch start len st else
    (List.range len).foldl (fun v i => fastWheel (start+210*i) v) st

private theorem scan_eq (start len : Nat) (st : Nat × List Nat) :
    scan start len st = batch start len st := by
  unfold scan
  split
  · rfl
  · unfold batch
    have eq : (fun v i => fastWheel (start+210*i) v) =
        (fun v i => wheel (start+210*i) v) := by
      funext v i
      exact fastWheel_eq _ _ (by omega)
    rw [eq]

private def initial := (List.range 210).foldl move (0,[])
private theorem initial_good : Good 210 initial := by
  apply fold_range Good move (0,[]) 210
  · simp [Good,digitSumPrimesBelow]
  · intro i hi st hs
    exact move_good _ _ hs (by omega)


/-- The expected matches are in reverse order, as each new match is prepended. -/
private def expected : List ℕ := [3174029, 1766291, 1327289, 1326511, 1324571, 1324361, 1314239, 993037, 992737, 992609, 883517, 698471, 695689, 59, 47, 31, 23]

private def past (i : ℕ) := expected.filter (· < 210*i)
private def checkpoint (i total : ℕ) : Prop := Good (210*i) (total,past i)

private theorem checkedStep (i len total next : ℕ) (g : checkpoint i total)
    (hi : 0 < i) (cap : 210*(i+len) ≤ 4097^2)
    (check : scan (210*i) len (total,past i) = (next,past (i+len))) :
    checkpoint (i+len) next := by
  rw [scan_eq] at check
  have v := batch_good i len hi _ cap g
  rwa [check] at v

private theorem c0 : checkpoint 1 221 := by
  have e : initial=(221,past 1) := by decide +kernel
  change Good 210 (221,past 1)
  rw [←e]
  exact initial_good

section

/- Group the certificates so Lean does not schedule 625 independent elaboration
tasks. Each equality still has a separate kernel check. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem c25 : checkpoint 3201 671547 := by
  have c1 : checkpoint 129 27747 :=
    checkedStep 1 128 _ _ c0 (by decide) (by decide) (by decide +kernel)
  have c2 : checkpoint 257 55725 :=
    checkedStep 129 128 _ _ c1 (by decide) (by decide) (by decide +kernel)
  have c3 : checkpoint 385 82121 :=
    checkedStep 257 128 _ _ c2 (by decide) (by decide) (by decide +kernel)
  have c4 : checkpoint 513 109306 :=
    checkedStep 385 128 _ _ c3 (by decide) (by decide) (by decide +kernel)
  have c5 : checkpoint 641 136905 :=
    checkedStep 513 128 _ _ c4 (by decide) (by decide) (by decide +kernel)
  have c6 : checkpoint 769 165153 :=
    checkedStep 641 128 _ _ c5 (by decide) (by decide) (by decide +kernel)
  have c7 : checkpoint 897 192208 :=
    checkedStep 769 128 _ _ c6 (by decide) (by decide) (by decide +kernel)
  have c8 : checkpoint 1025 217257 :=
    checkedStep 897 128 _ _ c7 (by decide) (by decide) (by decide +kernel)
  have c9 : checkpoint 1153 243336 :=
    checkedStep 1025 128 _ _ c8 (by decide) (by decide) (by decide +kernel)
  have c10 : checkpoint 1281 269503 :=
    checkedStep 1153 128 _ _ c9 (by decide) (by decide) (by decide +kernel)
  have c11 : checkpoint 1409 297902 :=
    checkedStep 1281 128 _ _ c10 (by decide) (by decide) (by decide +kernel)
  have c12 : checkpoint 1537 324831 :=
    checkedStep 1409 128 _ _ c11 (by decide) (by decide) (by decide +kernel)
  have c13 : checkpoint 1665 354617 :=
    checkedStep 1537 128 _ _ c12 (by decide) (by decide) (by decide +kernel)
  have c14 : checkpoint 1793 379901 :=
    checkedStep 1665 128 _ _ c13 (by decide) (by decide) (by decide +kernel)
  have c15 : checkpoint 1921 406412 :=
    checkedStep 1793 128 _ _ c14 (by decide) (by decide) (by decide +kernel)
  have c16 : checkpoint 2049 433441 :=
    checkedStep 1921 128 _ _ c15 (by decide) (by decide) (by decide +kernel)
  have c17 : checkpoint 2177 461410 :=
    checkedStep 2049 128 _ _ c16 (by decide) (by decide) (by decide +kernel)
  have c18 : checkpoint 2305 490449 :=
    checkedStep 2177 128 _ _ c17 (by decide) (by decide) (by decide +kernel)
  have c19 : checkpoint 2433 519900 :=
    checkedStep 2305 128 _ _ c18 (by decide) (by decide) (by decide +kernel)
  have c20 : checkpoint 2561 548867 :=
    checkedStep 2433 128 _ _ c19 (by decide) (by decide) (by decide +kernel)
  have c21 : checkpoint 2689 570965 :=
    checkedStep 2561 128 _ _ c20 (by decide) (by decide) (by decide +kernel)
  have c22 : checkpoint 2817 596243 :=
    checkedStep 2689 128 _ _ c21 (by decide) (by decide) (by decide +kernel)
  have c23 : checkpoint 2945 619979 :=
    checkedStep 2817 128 _ _ c22 (by decide) (by decide) (by decide +kernel)
  have c24 : checkpoint 3073 645802 :=
    checkedStep 2945 128 _ _ c23 (by decide) (by decide) (by decide +kernel)
  have c25 : checkpoint 3201 671547 :=
    checkedStep 3073 128 _ _ c24 (by decide) (by decide) (by decide +kernel)
  exact c25

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem c50 : checkpoint 6401 1345110 := by
  have c26 : checkpoint 3329 699044 :=
    checkedStep 3201 128 _ _ c25 (by decide) (by decide) (by decide +kernel)
  have c27 : checkpoint 3457 724590 :=
    checkedStep 3329 128 _ _ c26 (by decide) (by decide) (by decide +kernel)
  have c28 : checkpoint 3585 749199 :=
    checkedStep 3457 128 _ _ c27 (by decide) (by decide) (by decide +kernel)
  have c29 : checkpoint 3713 775202 :=
    checkedStep 3585 128 _ _ c28 (by decide) (by decide) (by decide +kernel)
  have c30 : checkpoint 3841 802029 :=
    checkedStep 3713 128 _ _ c29 (by decide) (by decide) (by decide +kernel)
  have c31 : checkpoint 3969 829894 :=
    checkedStep 3841 128 _ _ c30 (by decide) (by decide) (by decide +kernel)
  have c32 : checkpoint 4097 857035 :=
    checkedStep 3969 128 _ _ c31 (by decide) (by decide) (by decide +kernel)
  have c33 : checkpoint 4225 887401 :=
    checkedStep 4097 128 _ _ c32 (by decide) (by decide) (by decide +kernel)
  have c34 : checkpoint 4353 912012 :=
    checkedStep 4225 128 _ _ c33 (by decide) (by decide) (by decide +kernel)
  have c35 : checkpoint 4481 939811 :=
    checkedStep 4353 128 _ _ c34 (by decide) (by decide) (by decide +kernel)
  have c36 : checkpoint 4609 966537 :=
    checkedStep 4481 128 _ _ c35 (by decide) (by decide) (by decide +kernel)
  have c37 : checkpoint 4737 994968 :=
    checkedStep 4609 128 _ _ c36 (by decide) (by decide) (by decide +kernel)
  have c38 : checkpoint 4865 1024776 :=
    checkedStep 4737 128 _ _ c37 (by decide) (by decide) (by decide +kernel)
  have c39 : checkpoint 4993 1054664 :=
    checkedStep 4865 128 _ _ c38 (by decide) (by decide) (by decide +kernel)
  have c40 : checkpoint 5121 1081594 :=
    checkedStep 4993 128 _ _ c39 (by decide) (by decide) (by decide +kernel)
  have c41 : checkpoint 5249 1105994 :=
    checkedStep 5121 128 _ _ c40 (by decide) (by decide) (by decide +kernel)
  have c42 : checkpoint 5377 1131139 :=
    checkedStep 5249 128 _ _ c41 (by decide) (by decide) (by decide +kernel)
  have c43 : checkpoint 5505 1156202 :=
    checkedStep 5377 128 _ _ c42 (by decide) (by decide) (by decide +kernel)
  have c44 : checkpoint 5633 1184389 :=
    checkedStep 5505 128 _ _ c43 (by decide) (by decide) (by decide +kernel)
  have c45 : checkpoint 5761 1210227 :=
    checkedStep 5633 128 _ _ c44 (by decide) (by decide) (by decide +kernel)
  have c46 : checkpoint 5889 1239018 :=
    checkedStep 5761 128 _ _ c45 (by decide) (by decide) (by decide +kernel)
  have c47 : checkpoint 6017 1264439 :=
    checkedStep 5889 128 _ _ c46 (by decide) (by decide) (by decide +kernel)
  have c48 : checkpoint 6145 1291059 :=
    checkedStep 6017 128 _ _ c47 (by decide) (by decide) (by decide +kernel)
  have c49 : checkpoint 6273 1317349 :=
    checkedStep 6145 128 _ _ c48 (by decide) (by decide) (by decide +kernel)
  have c50 : checkpoint 6401 1345110 :=
    checkedStep 6273 128 _ _ c49 (by decide) (by decide) (by decide +kernel)
  exact c50

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem c75 : checkpoint 9601 2000914 := by
  have c51 : checkpoint 6529 1373510 :=
    checkedStep 6401 128 _ _ c50 (by decide) (by decide) (by decide +kernel)
  have c52 : checkpoint 6657 1403220 :=
    checkedStep 6529 128 _ _ c51 (by decide) (by decide) (by decide +kernel)
  have c53 : checkpoint 6785 1431913 :=
    checkedStep 6657 128 _ _ c52 (by decide) (by decide) (by decide +kernel)
  have c54 : checkpoint 6913 1458989 :=
    checkedStep 6785 128 _ _ c53 (by decide) (by decide) (by decide +kernel)
  have c55 : checkpoint 7041 1487980 :=
    checkedStep 6913 128 _ _ c54 (by decide) (by decide) (by decide +kernel)
  have c56 : checkpoint 7169 1516262 :=
    checkedStep 7041 128 _ _ c55 (by decide) (by decide) (by decide +kernel)
  have c57 : checkpoint 7297 1546529 :=
    checkedStep 7169 128 _ _ c56 (by decide) (by decide) (by decide +kernel)
  have c58 : checkpoint 7425 1576084 :=
    checkedStep 7297 128 _ _ c57 (by decide) (by decide) (by decide +kernel)
  have c59 : checkpoint 7553 1607519 :=
    checkedStep 7425 128 _ _ c58 (by decide) (by decide) (by decide +kernel)
  have c60 : checkpoint 7681 1631493 :=
    checkedStep 7553 128 _ _ c59 (by decide) (by decide) (by decide +kernel)
  have c61 : checkpoint 7809 1653139 :=
    checkedStep 7681 128 _ _ c60 (by decide) (by decide) (by decide +kernel)
  have c62 : checkpoint 7937 1675528 :=
    checkedStep 7809 128 _ _ c61 (by decide) (by decide) (by decide +kernel)
  have c63 : checkpoint 8065 1698967 :=
    checkedStep 7937 128 _ _ c62 (by decide) (by decide) (by decide +kernel)
  have c64 : checkpoint 8193 1723371 :=
    checkedStep 8065 128 _ _ c63 (by decide) (by decide) (by decide +kernel)
  have c65 : checkpoint 8321 1747800 :=
    checkedStep 8193 128 _ _ c64 (by decide) (by decide) (by decide +kernel)
  have c66 : checkpoint 8449 1773918 :=
    checkedStep 8321 128 _ _ c65 (by decide) (by decide) (by decide +kernel)
  have c67 : checkpoint 8577 1795940 :=
    checkedStep 8449 128 _ _ c66 (by decide) (by decide) (by decide +kernel)
  have c68 : checkpoint 8705 1820857 :=
    checkedStep 8577 128 _ _ c67 (by decide) (by decide) (by decide +kernel)
  have c69 : checkpoint 8833 1844575 :=
    checkedStep 8705 128 _ _ c68 (by decide) (by decide) (by decide +kernel)
  have c70 : checkpoint 8961 1870628 :=
    checkedStep 8833 128 _ _ c69 (by decide) (by decide) (by decide +kernel)
  have c71 : checkpoint 9089 1896614 :=
    checkedStep 8961 128 _ _ c70 (by decide) (by decide) (by decide +kernel)
  have c72 : checkpoint 9217 1923817 :=
    checkedStep 9089 128 _ _ c71 (by decide) (by decide) (by decide +kernel)
  have c73 : checkpoint 9345 1949839 :=
    checkedStep 9217 128 _ _ c72 (by decide) (by decide) (by decide +kernel)
  have c74 : checkpoint 9473 1974410 :=
    checkedStep 9345 128 _ _ c73 (by decide) (by decide) (by decide +kernel)
  have c75 : checkpoint 9601 2000914 :=
    checkedStep 9473 128 _ _ c74 (by decide) (by decide) (by decide +kernel)
  exact c75

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem c100 : checkpoint 12801 2665679 := by
  have c76 : checkpoint 9729 2027135 :=
    checkedStep 9601 128 _ _ c75 (by decide) (by decide) (by decide +kernel)
  have c77 : checkpoint 9857 2055197 :=
    checkedStep 9729 128 _ _ c76 (by decide) (by decide) (by decide +kernel)
  have c78 : checkpoint 9985 2082053 :=
    checkedStep 9857 128 _ _ c77 (by decide) (by decide) (by decide +kernel)
  have c79 : checkpoint 10113 2112179 :=
    checkedStep 9985 128 _ _ c78 (by decide) (by decide) (by decide +kernel)
  have c80 : checkpoint 10241 2134392 :=
    checkedStep 10113 128 _ _ c79 (by decide) (by decide) (by decide +kernel)
  have c81 : checkpoint 10369 2158350 :=
    checkedStep 10241 128 _ _ c80 (by decide) (by decide) (by decide +kernel)
  have c82 : checkpoint 10497 2182122 :=
    checkedStep 10369 128 _ _ c81 (by decide) (by decide) (by decide +kernel)
  have c83 : checkpoint 10625 2206883 :=
    checkedStep 10497 128 _ _ c82 (by decide) (by decide) (by decide +kernel)
  have c84 : checkpoint 10753 2232715 :=
    checkedStep 10625 128 _ _ c83 (by decide) (by decide) (by decide +kernel)
  have c85 : checkpoint 10881 2259226 :=
    checkedStep 10753 128 _ _ c84 (by decide) (by decide) (by decide +kernel)
  have c86 : checkpoint 11009 2285795 :=
    checkedStep 10881 128 _ _ c85 (by decide) (by decide) (by decide +kernel)
  have c87 : checkpoint 11137 2309439 :=
    checkedStep 11009 128 _ _ c86 (by decide) (by decide) (by decide +kernel)
  have c88 : checkpoint 11265 2335547 :=
    checkedStep 11137 128 _ _ c87 (by decide) (by decide) (by decide +kernel)
  have c89 : checkpoint 11393 2360934 :=
    checkedStep 11265 128 _ _ c88 (by decide) (by decide) (by decide +kernel)
  have c90 : checkpoint 11521 2388824 :=
    checkedStep 11393 128 _ _ c89 (by decide) (by decide) (by decide +kernel)
  have c91 : checkpoint 11649 2415441 :=
    checkedStep 11521 128 _ _ c90 (by decide) (by decide) (by decide +kernel)
  have c92 : checkpoint 11777 2444680 :=
    checkedStep 11649 128 _ _ c91 (by decide) (by decide) (by decide +kernel)
  have c93 : checkpoint 11905 2471022 :=
    checkedStep 11777 128 _ _ c92 (by decide) (by decide) (by decide +kernel)
  have c94 : checkpoint 12033 2497701 :=
    checkedStep 11905 128 _ _ c93 (by decide) (by decide) (by decide +kernel)
  have c95 : checkpoint 12161 2524836 :=
    checkedStep 12033 128 _ _ c94 (by decide) (by decide) (by decide +kernel)
  have c96 : checkpoint 12289 2553351 :=
    checkedStep 12161 128 _ _ c95 (by decide) (by decide) (by decide +kernel)
  have c97 : checkpoint 12417 2582292 :=
    checkedStep 12289 128 _ _ c96 (by decide) (by decide) (by decide +kernel)
  have c98 : checkpoint 12545 2612141 :=
    checkedStep 12417 128 _ _ c97 (by decide) (by decide) (by decide +kernel)
  have c99 : checkpoint 12673 2642621 :=
    checkedStep 12545 128 _ _ c98 (by decide) (by decide) (by decide +kernel)
  have c100 : checkpoint 12801 2665679 :=
    checkedStep 12673 128 _ _ c99 (by decide) (by decide) (by decide +kernel)
  exact c100

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem c125 : checkpoint 16001 3345538 := by
  have c101 : checkpoint 12929 2692131 :=
    checkedStep 12801 128 _ _ c100 (by decide) (by decide) (by decide +kernel)
  have c102 : checkpoint 13057 2716505 :=
    checkedStep 12929 128 _ _ c101 (by decide) (by decide) (by decide +kernel)
  have c103 : checkpoint 13185 2743673 :=
    checkedStep 13057 128 _ _ c102 (by decide) (by decide) (by decide +kernel)
  have c104 : checkpoint 13313 2770371 :=
    checkedStep 13185 128 _ _ c103 (by decide) (by decide) (by decide +kernel)
  have c105 : checkpoint 13441 2799395 :=
    checkedStep 13313 128 _ _ c104 (by decide) (by decide) (by decide +kernel)
  have c106 : checkpoint 13569 2826362 :=
    checkedStep 13441 128 _ _ c105 (by decide) (by decide) (by decide +kernel)
  have c107 : checkpoint 13697 2852279 :=
    checkedStep 13569 128 _ _ c106 (by decide) (by decide) (by decide +kernel)
  have c108 : checkpoint 13825 2879222 :=
    checkedStep 13697 128 _ _ c107 (by decide) (by decide) (by decide +kernel)
  have c109 : checkpoint 13953 2906786 :=
    checkedStep 13825 128 _ _ c108 (by decide) (by decide) (by decide +kernel)
  have c110 : checkpoint 14081 2935733 :=
    checkedStep 13953 128 _ _ c109 (by decide) (by decide) (by decide +kernel)
  have c111 : checkpoint 14209 2964607 :=
    checkedStep 14081 128 _ _ c110 (by decide) (by decide) (by decide +kernel)
  have c112 : checkpoint 14337 2996089 :=
    checkedStep 14209 128 _ _ c111 (by decide) (by decide) (by decide +kernel)
  have c113 : checkpoint 14465 3022070 :=
    checkedStep 14337 128 _ _ c112 (by decide) (by decide) (by decide +kernel)
  have c114 : checkpoint 14593 3050546 :=
    checkedStep 14465 128 _ _ c113 (by decide) (by decide) (by decide +kernel)
  have c115 : checkpoint 14721 3079978 :=
    checkedStep 14593 128 _ _ c114 (by decide) (by decide) (by decide +kernel)
  have c116 : checkpoint 14849 3109685 :=
    checkedStep 14721 128 _ _ c115 (by decide) (by decide) (by decide +kernel)
  have c117 : checkpoint 14977 3139955 :=
    checkedStep 14849 128 _ _ c116 (by decide) (by decide) (by decide +kernel)
  have c118 : checkpoint 15105 3171642 :=
    checkedStep 14977 128 _ _ c117 (by decide) (by decide) (by decide +kernel)
  have c119 : checkpoint 15233 3199926 :=
    checkedStep 15105 128 _ _ c118 (by decide) (by decide) (by decide +kernel)
  have c120 : checkpoint 15361 3222298 :=
    checkedStep 15233 128 _ _ c119 (by decide) (by decide) (by decide +kernel)
  have c121 : checkpoint 15489 3245944 :=
    checkedStep 15361 128 _ _ c120 (by decide) (by decide) (by decide +kernel)
  have c122 : checkpoint 15617 3269377 :=
    checkedStep 15489 128 _ _ c121 (by decide) (by decide) (by decide +kernel)
  have c123 : checkpoint 15745 3294898 :=
    checkedStep 15617 128 _ _ c122 (by decide) (by decide) (by decide +kernel)
  have c124 : checkpoint 15873 3319269 :=
    checkedStep 15745 128 _ _ c123 (by decide) (by decide) (by decide +kernel)
  have c125 : checkpoint 16001 3345538 :=
    checkedStep 15873 128 _ _ c124 (by decide) (by decide) (by decide +kernel)
  exact c125

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem c150 : checkpoint 19201 4006838 := by
  have c126 : checkpoint 16129 3369734 :=
    checkedStep 16001 128 _ _ c125 (by decide) (by decide) (by decide +kernel)
  have c127 : checkpoint 16257 3394493 :=
    checkedStep 16129 128 _ _ c126 (by decide) (by decide) (by decide +kernel)
  have c128 : checkpoint 16385 3419773 :=
    checkedStep 16257 128 _ _ c127 (by decide) (by decide) (by decide +kernel)
  have c129 : checkpoint 16513 3445276 :=
    checkedStep 16385 128 _ _ c128 (by decide) (by decide) (by decide +kernel)
  have c130 : checkpoint 16641 3471413 :=
    checkedStep 16513 128 _ _ c129 (by decide) (by decide) (by decide +kernel)
  have c131 : checkpoint 16769 3498521 :=
    checkedStep 16641 128 _ _ c130 (by decide) (by decide) (by decide +kernel)
  have c132 : checkpoint 16897 3525891 :=
    checkedStep 16769 128 _ _ c131 (by decide) (by decide) (by decide +kernel)
  have c133 : checkpoint 17025 3550479 :=
    checkedStep 16897 128 _ _ c132 (by decide) (by decide) (by decide +kernel)
  have c134 : checkpoint 17153 3578223 :=
    checkedStep 17025 128 _ _ c133 (by decide) (by decide) (by decide +kernel)
  have c135 : checkpoint 17281 3604746 :=
    checkedStep 17153 128 _ _ c134 (by decide) (by decide) (by decide +kernel)
  have c136 : checkpoint 17409 3632581 :=
    checkedStep 17281 128 _ _ c135 (by decide) (by decide) (by decide +kernel)
  have c137 : checkpoint 17537 3661221 :=
    checkedStep 17409 128 _ _ c136 (by decide) (by decide) (by decide +kernel)
  have c138 : checkpoint 17665 3691054 :=
    checkedStep 17537 128 _ _ c137 (by decide) (by decide) (by decide +kernel)
  have c139 : checkpoint 17793 3717406 :=
    checkedStep 17665 128 _ _ c138 (by decide) (by decide) (by decide +kernel)
  have c140 : checkpoint 17921 3740872 :=
    checkedStep 17793 128 _ _ c139 (by decide) (by decide) (by decide +kernel)
  have c141 : checkpoint 18049 3765525 :=
    checkedStep 17921 128 _ _ c140 (by decide) (by decide) (by decide +kernel)
  have c142 : checkpoint 18177 3791328 :=
    checkedStep 18049 128 _ _ c141 (by decide) (by decide) (by decide +kernel)
  have c143 : checkpoint 18305 3818448 :=
    checkedStep 18177 128 _ _ c142 (by decide) (by decide) (by decide +kernel)
  have c144 : checkpoint 18433 3844807 :=
    checkedStep 18305 128 _ _ c143 (by decide) (by decide) (by decide +kernel)
  have c145 : checkpoint 18561 3874048 :=
    checkedStep 18433 128 _ _ c144 (by decide) (by decide) (by decide +kernel)
  have c146 : checkpoint 18689 3898090 :=
    checkedStep 18561 128 _ _ c145 (by decide) (by decide) (by decide +kernel)
  have c147 : checkpoint 18817 3925439 :=
    checkedStep 18689 128 _ _ c146 (by decide) (by decide) (by decide +kernel)
  have c148 : checkpoint 18945 3951256 :=
    checkedStep 18817 128 _ _ c147 (by decide) (by decide) (by decide +kernel)
  have c149 : checkpoint 19073 3978158 :=
    checkedStep 18945 128 _ _ c148 (by decide) (by decide) (by decide +kernel)
  have c150 : checkpoint 19201 4006838 :=
    checkedStep 19073 128 _ _ c149 (by decide) (by decide) (by decide +kernel)
  exact c150

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem c175 : checkpoint 22401 4723439 := by
  have c151 : checkpoint 19329 4036515 :=
    checkedStep 19201 128 _ _ c150 (by decide) (by decide) (by decide +kernel)
  have c152 : checkpoint 19457 4064959 :=
    checkedStep 19329 128 _ _ c151 (by decide) (by decide) (by decide +kernel)
  have c153 : checkpoint 19585 4092284 :=
    checkedStep 19457 128 _ _ c152 (by decide) (by decide) (by decide +kernel)
  have c154 : checkpoint 19713 4119826 :=
    checkedStep 19585 128 _ _ c153 (by decide) (by decide) (by decide +kernel)
  have c155 : checkpoint 19841 4148846 :=
    checkedStep 19713 128 _ _ c154 (by decide) (by decide) (by decide +kernel)
  have c156 : checkpoint 19969 4179651 :=
    checkedStep 19841 128 _ _ c155 (by decide) (by decide) (by decide +kernel)
  have c157 : checkpoint 20097 4208601 :=
    checkedStep 19969 128 _ _ c156 (by decide) (by decide) (by decide +kernel)
  have c158 : checkpoint 20225 4240283 :=
    checkedStep 20097 128 _ _ c157 (by decide) (by decide) (by decide +kernel)
  have c159 : checkpoint 20353 4265944 :=
    checkedStep 20225 128 _ _ c158 (by decide) (by decide) (by decide +kernel)
  have c160 : checkpoint 20481 4291392 :=
    checkedStep 20353 128 _ _ c159 (by decide) (by decide) (by decide +kernel)
  have c161 : checkpoint 20609 4317719 :=
    checkedStep 20481 128 _ _ c160 (by decide) (by decide) (by decide +kernel)
  have c162 : checkpoint 20737 4344721 :=
    checkedStep 20609 128 _ _ c161 (by decide) (by decide) (by decide +kernel)
  have c163 : checkpoint 20865 4372720 :=
    checkedStep 20737 128 _ _ c162 (by decide) (by decide) (by decide +kernel)
  have c164 : checkpoint 20993 4401154 :=
    checkedStep 20865 128 _ _ c163 (by decide) (by decide) (by decide +kernel)
  have c165 : checkpoint 21121 4430923 :=
    checkedStep 20993 128 _ _ c164 (by decide) (by decide) (by decide +kernel)
  have c166 : checkpoint 21249 4457901 :=
    checkedStep 21121 128 _ _ c165 (by decide) (by decide) (by decide +kernel)
  have c167 : checkpoint 21377 4487017 :=
    checkedStep 21249 128 _ _ c166 (by decide) (by decide) (by decide +kernel)
  have c168 : checkpoint 21505 4513966 :=
    checkedStep 21377 128 _ _ c167 (by decide) (by decide) (by decide +kernel)
  have c169 : checkpoint 21633 4543672 :=
    checkedStep 21505 128 _ _ c168 (by decide) (by decide) (by decide +kernel)
  have c170 : checkpoint 21761 4573569 :=
    checkedStep 21633 128 _ _ c169 (by decide) (by decide) (by decide +kernel)
  have c171 : checkpoint 21889 4604737 :=
    checkedStep 21761 128 _ _ c170 (by decide) (by decide) (by decide +kernel)
  have c172 : checkpoint 22017 4633848 :=
    checkedStep 21889 128 _ _ c171 (by decide) (by decide) (by decide +kernel)
  have c173 : checkpoint 22145 4662619 :=
    checkedStep 22017 128 _ _ c172 (by decide) (by decide) (by decide +kernel)
  have c174 : checkpoint 22273 4692227 :=
    checkedStep 22145 128 _ _ c173 (by decide) (by decide) (by decide +kernel)
  have c175 : checkpoint 22401 4723439 :=
    checkedStep 22273 128 _ _ c174 (by decide) (by decide) (by decide +kernel)
  exact c175

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem c200 : checkpoint 25601 5332978 := by
  have c176 : checkpoint 22529 4754592 :=
    checkedStep 22401 128 _ _ c175 (by decide) (by decide) (by decide +kernel)
  have c177 : checkpoint 22657 4785895 :=
    checkedStep 22529 128 _ _ c176 (by decide) (by decide) (by decide +kernel)
  have c178 : checkpoint 22785 4818726 :=
    checkedStep 22657 128 _ _ c177 (by decide) (by decide) (by decide +kernel)
  have c179 : checkpoint 22913 4837230 :=
    checkedStep 22785 128 _ _ c178 (by decide) (by decide) (by decide +kernel)
  have c180 : checkpoint 23041 4858824 :=
    checkedStep 22913 128 _ _ c179 (by decide) (by decide) (by decide +kernel)
  have c181 : checkpoint 23169 4879277 :=
    checkedStep 23041 128 _ _ c180 (by decide) (by decide) (by decide +kernel)
  have c182 : checkpoint 23297 4902206 :=
    checkedStep 23169 128 _ _ c181 (by decide) (by decide) (by decide +kernel)
  have c183 : checkpoint 23425 4924978 :=
    checkedStep 23297 128 _ _ c182 (by decide) (by decide) (by decide +kernel)
  have c184 : checkpoint 23553 4948900 :=
    checkedStep 23425 128 _ _ c183 (by decide) (by decide) (by decide +kernel)
  have c185 : checkpoint 23681 4971684 :=
    checkedStep 23553 128 _ _ c184 (by decide) (by decide) (by decide +kernel)
  have c186 : checkpoint 23809 4993749 :=
    checkedStep 23681 128 _ _ c185 (by decide) (by decide) (by decide +kernel)
  have c187 : checkpoint 23937 5016208 :=
    checkedStep 23809 128 _ _ c186 (by decide) (by decide) (by decide +kernel)
  have c188 : checkpoint 24065 5038808 :=
    checkedStep 23937 128 _ _ c187 (by decide) (by decide) (by decide +kernel)
  have c189 : checkpoint 24193 5063774 :=
    checkedStep 24065 128 _ _ c188 (by decide) (by decide) (by decide +kernel)
  have c190 : checkpoint 24321 5087455 :=
    checkedStep 24193 128 _ _ c189 (by decide) (by decide) (by decide +kernel)
  have c191 : checkpoint 24449 5114346 :=
    checkedStep 24321 128 _ _ c190 (by decide) (by decide) (by decide +kernel)
  have c192 : checkpoint 24577 5136734 :=
    checkedStep 24449 128 _ _ c191 (by decide) (by decide) (by decide +kernel)
  have c193 : checkpoint 24705 5160374 :=
    checkedStep 24577 128 _ _ c192 (by decide) (by decide) (by decide +kernel)
  have c194 : checkpoint 24833 5184889 :=
    checkedStep 24705 128 _ _ c193 (by decide) (by decide) (by decide +kernel)
  have c195 : checkpoint 24961 5210238 :=
    checkedStep 24833 128 _ _ c194 (by decide) (by decide) (by decide +kernel)
  have c196 : checkpoint 25089 5236526 :=
    checkedStep 24961 128 _ _ c195 (by decide) (by decide) (by decide +kernel)
  have c197 : checkpoint 25217 5263450 :=
    checkedStep 25089 128 _ _ c196 (by decide) (by decide) (by decide +kernel)
  have c198 : checkpoint 25345 5288862 :=
    checkedStep 25217 128 _ _ c197 (by decide) (by decide) (by decide +kernel)
  have c199 : checkpoint 25473 5310082 :=
    checkedStep 25345 128 _ _ c198 (by decide) (by decide) (by decide +kernel)
  have c200 : checkpoint 25601 5332978 :=
    checkedStep 25473 128 _ _ c199 (by decide) (by decide) (by decide +kernel)
  exact c200

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem c225 : checkpoint 28801 5964369 := by
  have c201 : checkpoint 25729 5355031 :=
    checkedStep 25601 128 _ _ c200 (by decide) (by decide) (by decide +kernel)
  have c202 : checkpoint 25857 5379742 :=
    checkedStep 25729 128 _ _ c201 (by decide) (by decide) (by decide +kernel)
  have c203 : checkpoint 25985 5403556 :=
    checkedStep 25857 128 _ _ c202 (by decide) (by decide) (by decide +kernel)
  have c204 : checkpoint 26113 5429291 :=
    checkedStep 25985 128 _ _ c203 (by decide) (by decide) (by decide +kernel)
  have c205 : checkpoint 26241 5452698 :=
    checkedStep 26113 128 _ _ c204 (by decide) (by decide) (by decide +kernel)
  have c206 : checkpoint 26369 5475958 :=
    checkedStep 26241 128 _ _ c205 (by decide) (by decide) (by decide +kernel)
  have c207 : checkpoint 26497 5499607 :=
    checkedStep 26369 128 _ _ c206 (by decide) (by decide) (by decide +kernel)
  have c208 : checkpoint 26625 5524672 :=
    checkedStep 26497 128 _ _ c207 (by decide) (by decide) (by decide +kernel)
  have c209 : checkpoint 26753 5550470 :=
    checkedStep 26625 128 _ _ c208 (by decide) (by decide) (by decide +kernel)
  have c210 : checkpoint 26881 5576449 :=
    checkedStep 26753 128 _ _ c209 (by decide) (by decide) (by decide +kernel)
  have c211 : checkpoint 27009 5603842 :=
    checkedStep 26881 128 _ _ c210 (by decide) (by decide) (by decide +kernel)
  have c212 : checkpoint 27137 5627862 :=
    checkedStep 27009 128 _ _ c211 (by decide) (by decide) (by decide +kernel)
  have c213 : checkpoint 27265 5654650 :=
    checkedStep 27137 128 _ _ c212 (by decide) (by decide) (by decide +kernel)
  have c214 : checkpoint 27393 5680013 :=
    checkedStep 27265 128 _ _ c213 (by decide) (by decide) (by decide +kernel)
  have c215 : checkpoint 27521 5706984 :=
    checkedStep 27393 128 _ _ c214 (by decide) (by decide) (by decide +kernel)
  have c216 : checkpoint 27649 5734664 :=
    checkedStep 27521 128 _ _ c215 (by decide) (by decide) (by decide +kernel)
  have c217 : checkpoint 27777 5762908 :=
    checkedStep 27649 128 _ _ c216 (by decide) (by decide) (by decide +kernel)
  have c218 : checkpoint 27905 5788304 :=
    checkedStep 27777 128 _ _ c217 (by decide) (by decide) (by decide +kernel)
  have c219 : checkpoint 28033 5812033 :=
    checkedStep 27905 128 _ _ c218 (by decide) (by decide) (by decide +kernel)
  have c220 : checkpoint 28161 5836420 :=
    checkedStep 28033 128 _ _ c219 (by decide) (by decide) (by decide +kernel)
  have c221 : checkpoint 28289 5861146 :=
    checkedStep 28161 128 _ _ c220 (by decide) (by decide) (by decide +kernel)
  have c222 : checkpoint 28417 5887268 :=
    checkedStep 28289 128 _ _ c221 (by decide) (by decide) (by decide +kernel)
  have c223 : checkpoint 28545 5912579 :=
    checkedStep 28417 128 _ _ c222 (by decide) (by decide) (by decide +kernel)
  have c224 : checkpoint 28673 5940957 :=
    checkedStep 28545 128 _ _ c223 (by decide) (by decide) (by decide +kernel)
  have c225 : checkpoint 28801 5964369 :=
    checkedStep 28673 128 _ _ c224 (by decide) (by decide) (by decide +kernel)
  exact c225

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem c250 : checkpoint 32001 6608644 := by
  have c226 : checkpoint 28929 5990229 :=
    checkedStep 28801 128 _ _ c225 (by decide) (by decide) (by decide +kernel)
  have c227 : checkpoint 29057 6016189 :=
    checkedStep 28929 128 _ _ c226 (by decide) (by decide) (by decide +kernel)
  have c228 : checkpoint 29185 6042771 :=
    checkedStep 29057 128 _ _ c227 (by decide) (by decide) (by decide +kernel)
  have c229 : checkpoint 29313 6070319 :=
    checkedStep 29185 128 _ _ c228 (by decide) (by decide) (by decide +kernel)
  have c230 : checkpoint 29441 6098811 :=
    checkedStep 29313 128 _ _ c229 (by decide) (by decide) (by decide +kernel)
  have c231 : checkpoint 29569 6126715 :=
    checkedStep 29441 128 _ _ c230 (by decide) (by decide) (by decide +kernel)
  have c232 : checkpoint 29697 6152550 :=
    checkedStep 29569 128 _ _ c231 (by decide) (by decide) (by decide +kernel)
  have c233 : checkpoint 29825 6180536 :=
    checkedStep 29697 128 _ _ c232 (by decide) (by decide) (by decide +kernel)
  have c234 : checkpoint 29953 6208151 :=
    checkedStep 29825 128 _ _ c233 (by decide) (by decide) (by decide +kernel)
  have c235 : checkpoint 30081 6238459 :=
    checkedStep 29953 128 _ _ c234 (by decide) (by decide) (by decide +kernel)
  have c236 : checkpoint 30209 6267190 :=
    checkedStep 30081 128 _ _ c235 (by decide) (by decide) (by decide +kernel)
  have c237 : checkpoint 30337 6297599 :=
    checkedStep 30209 128 _ _ c236 (by decide) (by decide) (by decide +kernel)
  have c238 : checkpoint 30465 6319980 :=
    checkedStep 30337 128 _ _ c237 (by decide) (by decide) (by decide +kernel)
  have c239 : checkpoint 30593 6341411 :=
    checkedStep 30465 128 _ _ c238 (by decide) (by decide) (by decide +kernel)
  have c240 : checkpoint 30721 6363652 :=
    checkedStep 30593 128 _ _ c239 (by decide) (by decide) (by decide +kernel)
  have c241 : checkpoint 30849 6386667 :=
    checkedStep 30721 128 _ _ c240 (by decide) (by decide) (by decide +kernel)
  have c242 : checkpoint 30977 6410843 :=
    checkedStep 30849 128 _ _ c241 (by decide) (by decide) (by decide +kernel)
  have c243 : checkpoint 31105 6435406 :=
    checkedStep 30977 128 _ _ c242 (by decide) (by decide) (by decide +kernel)
  have c244 : checkpoint 31233 6460580 :=
    checkedStep 31105 128 _ _ c243 (by decide) (by decide) (by decide +kernel)
  have c245 : checkpoint 31361 6483138 :=
    checkedStep 31233 128 _ _ c244 (by decide) (by decide) (by decide +kernel)
  have c246 : checkpoint 31489 6507883 :=
    checkedStep 31361 128 _ _ c245 (by decide) (by decide) (by decide +kernel)
  have c247 : checkpoint 31617 6530947 :=
    checkedStep 31489 128 _ _ c246 (by decide) (by decide) (by decide +kernel)
  have c248 : checkpoint 31745 6556392 :=
    checkedStep 31617 128 _ _ c247 (by decide) (by decide) (by decide +kernel)
  have c249 : checkpoint 31873 6581614 :=
    checkedStep 31745 128 _ _ c248 (by decide) (by decide) (by decide +kernel)
  have c250 : checkpoint 32001 6608644 :=
    checkedStep 31873 128 _ _ c249 (by decide) (by decide) (by decide +kernel)
  exact c250

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem c275 : checkpoint 35201 7263595 := by
  have c251 : checkpoint 32129 6634267 :=
    checkedStep 32001 128 _ _ c250 (by decide) (by decide) (by decide +kernel)
  have c252 : checkpoint 32257 6659196 :=
    checkedStep 32129 128 _ _ c251 (by decide) (by decide) (by decide +kernel)
  have c253 : checkpoint 32385 6684479 :=
    checkedStep 32257 128 _ _ c252 (by decide) (by decide) (by decide +kernel)
  have c254 : checkpoint 32513 6710846 :=
    checkedStep 32385 128 _ _ c253 (by decide) (by decide) (by decide +kernel)
  have c255 : checkpoint 32641 6738411 :=
    checkedStep 32513 128 _ _ c254 (by decide) (by decide) (by decide +kernel)
  have c256 : checkpoint 32769 6766178 :=
    checkedStep 32641 128 _ _ c255 (by decide) (by decide) (by decide +kernel)
  have c257 : checkpoint 32897 6795814 :=
    checkedStep 32769 128 _ _ c256 (by decide) (by decide) (by decide +kernel)
  have c258 : checkpoint 33025 6817371 :=
    checkedStep 32897 128 _ _ c257 (by decide) (by decide) (by decide +kernel)
  have c259 : checkpoint 33153 6841471 :=
    checkedStep 33025 128 _ _ c258 (by decide) (by decide) (by decide +kernel)
  have c260 : checkpoint 33281 6865207 :=
    checkedStep 33153 128 _ _ c259 (by decide) (by decide) (by decide +kernel)
  have c261 : checkpoint 33409 6889878 :=
    checkedStep 33281 128 _ _ c260 (by decide) (by decide) (by decide +kernel)
  have c262 : checkpoint 33537 6916311 :=
    checkedStep 33409 128 _ _ c261 (by decide) (by decide) (by decide +kernel)
  have c263 : checkpoint 33665 6942257 :=
    checkedStep 33537 128 _ _ c262 (by decide) (by decide) (by decide +kernel)
  have c264 : checkpoint 33793 6968506 :=
    checkedStep 33665 128 _ _ c263 (by decide) (by decide) (by decide +kernel)
  have c265 : checkpoint 33921 6993158 :=
    checkedStep 33793 128 _ _ c264 (by decide) (by decide) (by decide +kernel)
  have c266 : checkpoint 34049 7018528 :=
    checkedStep 33921 128 _ _ c265 (by decide) (by decide) (by decide +kernel)
  have c267 : checkpoint 34177 7043668 :=
    checkedStep 34049 128 _ _ c266 (by decide) (by decide) (by decide +kernel)
  have c268 : checkpoint 34305 7071969 :=
    checkedStep 34177 128 _ _ c267 (by decide) (by decide) (by decide +kernel)
  have c269 : checkpoint 34433 7097944 :=
    checkedStep 34305 128 _ _ c268 (by decide) (by decide) (by decide +kernel)
  have c270 : checkpoint 34561 7127085 :=
    checkedStep 34433 128 _ _ c269 (by decide) (by decide) (by decide +kernel)
  have c271 : checkpoint 34689 7153202 :=
    checkedStep 34561 128 _ _ c270 (by decide) (by decide) (by decide +kernel)
  have c272 : checkpoint 34817 7179587 :=
    checkedStep 34689 128 _ _ c271 (by decide) (by decide) (by decide +kernel)
  have c273 : checkpoint 34945 7206736 :=
    checkedStep 34817 128 _ _ c272 (by decide) (by decide) (by decide +kernel)
  have c274 : checkpoint 35073 7234663 :=
    checkedStep 34945 128 _ _ c273 (by decide) (by decide) (by decide +kernel)
  have c275 : checkpoint 35201 7263595 :=
    checkedStep 35073 128 _ _ c274 (by decide) (by decide) (by decide +kernel)
  exact c275

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem c300 : checkpoint 38401 7949512 := by
  have c276 : checkpoint 35329 7292899 :=
    checkedStep 35201 128 _ _ c275 (by decide) (by decide) (by decide +kernel)
  have c277 : checkpoint 35457 7322370 :=
    checkedStep 35329 128 _ _ c276 (by decide) (by decide) (by decide +kernel)
  have c278 : checkpoint 35585 7345419 :=
    checkedStep 35457 128 _ _ c277 (by decide) (by decide) (by decide +kernel)
  have c279 : checkpoint 35713 7371851 :=
    checkedStep 35585 128 _ _ c278 (by decide) (by decide) (by decide +kernel)
  have c280 : checkpoint 35841 7396139 :=
    checkedStep 35713 128 _ _ c279 (by decide) (by decide) (by decide +kernel)
  have c281 : checkpoint 35969 7423902 :=
    checkedStep 35841 128 _ _ c280 (by decide) (by decide) (by decide +kernel)
  have c282 : checkpoint 36097 7450307 :=
    checkedStep 35969 128 _ _ c281 (by decide) (by decide) (by decide +kernel)
  have c283 : checkpoint 36225 7479231 :=
    checkedStep 36097 128 _ _ c282 (by decide) (by decide) (by decide +kernel)
  have c284 : checkpoint 36353 7505860 :=
    checkedStep 36225 128 _ _ c283 (by decide) (by decide) (by decide +kernel)
  have c285 : checkpoint 36481 7532286 :=
    checkedStep 36353 128 _ _ c284 (by decide) (by decide) (by decide +kernel)
  have c286 : checkpoint 36609 7559430 :=
    checkedStep 36481 128 _ _ c285 (by decide) (by decide) (by decide +kernel)
  have c287 : checkpoint 36737 7587410 :=
    checkedStep 36609 128 _ _ c286 (by decide) (by decide) (by decide +kernel)
  have c288 : checkpoint 36865 7616092 :=
    checkedStep 36737 128 _ _ c287 (by decide) (by decide) (by decide +kernel)
  have c289 : checkpoint 36993 7644577 :=
    checkedStep 36865 128 _ _ c288 (by decide) (by decide) (by decide +kernel)
  have c290 : checkpoint 37121 7675362 :=
    checkedStep 36993 128 _ _ c289 (by decide) (by decide) (by decide +kernel)
  have c291 : checkpoint 37249 7701893 :=
    checkedStep 37121 128 _ _ c290 (by decide) (by decide) (by decide +kernel)
  have c292 : checkpoint 37377 7731401 :=
    checkedStep 37249 128 _ _ c291 (by decide) (by decide) (by decide +kernel)
  have c293 : checkpoint 37505 7759912 :=
    checkedStep 37377 128 _ _ c292 (by decide) (by decide) (by decide +kernel)
  have c294 : checkpoint 37633 7789927 :=
    checkedStep 37505 128 _ _ c293 (by decide) (by decide) (by decide +kernel)
  have c295 : checkpoint 37761 7820523 :=
    checkedStep 37633 128 _ _ c294 (by decide) (by decide) (by decide +kernel)
  have c296 : checkpoint 37889 7851756 :=
    checkedStep 37761 128 _ _ c295 (by decide) (by decide) (by decide +kernel)
  have c297 : checkpoint 38017 7879286 :=
    checkedStep 37889 128 _ _ c296 (by decide) (by decide) (by decide +kernel)
  have c298 : checkpoint 38145 7902071 :=
    checkedStep 38017 128 _ _ c297 (by decide) (by decide) (by decide +kernel)
  have c299 : checkpoint 38273 7925369 :=
    checkedStep 38145 128 _ _ c298 (by decide) (by decide) (by decide +kernel)
  have c300 : checkpoint 38401 7949512 :=
    checkedStep 38273 128 _ _ c299 (by decide) (by decide) (by decide +kernel)
  exact c300

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem c325 : checkpoint 41601 8613571 := by
  have c301 : checkpoint 38529 7975221 :=
    checkedStep 38401 128 _ _ c300 (by decide) (by decide) (by decide +kernel)
  have c302 : checkpoint 38657 7999662 :=
    checkedStep 38529 128 _ _ c301 (by decide) (by decide) (by decide +kernel)
  have c303 : checkpoint 38785 8026840 :=
    checkedStep 38657 128 _ _ c302 (by decide) (by decide) (by decide +kernel)
  have c304 : checkpoint 38913 8050547 :=
    checkedStep 38785 128 _ _ c303 (by decide) (by decide) (by decide +kernel)
  have c305 : checkpoint 39041 8075378 :=
    checkedStep 38913 128 _ _ c304 (by decide) (by decide) (by decide +kernel)
  have c306 : checkpoint 39169 8100983 :=
    checkedStep 39041 128 _ _ c305 (by decide) (by decide) (by decide +kernel)
  have c307 : checkpoint 39297 8127359 :=
    checkedStep 39169 128 _ _ c306 (by decide) (by decide) (by decide +kernel)
  have c308 : checkpoint 39425 8154059 :=
    checkedStep 39297 128 _ _ c307 (by decide) (by decide) (by decide +kernel)
  have c309 : checkpoint 39553 8182002 :=
    checkedStep 39425 128 _ _ c308 (by decide) (by decide) (by decide +kernel)
  have c310 : checkpoint 39681 8209494 :=
    checkedStep 39553 128 _ _ c309 (by decide) (by decide) (by decide +kernel)
  have c311 : checkpoint 39809 8235201 :=
    checkedStep 39681 128 _ _ c310 (by decide) (by decide) (by decide +kernel)
  have c312 : checkpoint 39937 8262611 :=
    checkedStep 39809 128 _ _ c311 (by decide) (by decide) (by decide +kernel)
  have c313 : checkpoint 40065 8288822 :=
    checkedStep 39937 128 _ _ c312 (by decide) (by decide) (by decide +kernel)
  have c314 : checkpoint 40193 8317436 :=
    checkedStep 40065 128 _ _ c313 (by decide) (by decide) (by decide +kernel)
  have c315 : checkpoint 40321 8345362 :=
    checkedStep 40193 128 _ _ c314 (by decide) (by decide) (by decide +kernel)
  have c316 : checkpoint 40449 8375911 :=
    checkedStep 40321 128 _ _ c315 (by decide) (by decide) (by decide +kernel)
  have c317 : checkpoint 40577 8401839 :=
    checkedStep 40449 128 _ _ c316 (by decide) (by decide) (by decide +kernel)
  have c318 : checkpoint 40705 8426485 :=
    checkedStep 40577 128 _ _ c317 (by decide) (by decide) (by decide +kernel)
  have c319 : checkpoint 40833 8452024 :=
    checkedStep 40705 128 _ _ c318 (by decide) (by decide) (by decide +kernel)
  have c320 : checkpoint 40961 8478322 :=
    checkedStep 40833 128 _ _ c319 (by decide) (by decide) (by decide +kernel)
  have c321 : checkpoint 41089 8505399 :=
    checkedStep 40961 128 _ _ c320 (by decide) (by decide) (by decide +kernel)
  have c322 : checkpoint 41217 8532412 :=
    checkedStep 41089 128 _ _ c321 (by decide) (by decide) (by decide +kernel)
  have c323 : checkpoint 41345 8560872 :=
    checkedStep 41217 128 _ _ c322 (by decide) (by decide) (by decide +kernel)
  have c324 : checkpoint 41473 8585782 :=
    checkedStep 41345 128 _ _ c323 (by decide) (by decide) (by decide +kernel)
  have c325 : checkpoint 41601 8613571 :=
    checkedStep 41473 128 _ _ c324 (by decide) (by decide) (by decide +kernel)
  exact c325

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem c350 : checkpoint 44801 9331067 := by
  have c326 : checkpoint 41729 8640128 :=
    checkedStep 41601 128 _ _ c325 (by decide) (by decide) (by decide +kernel)
  have c327 : checkpoint 41857 8668833 :=
    checkedStep 41729 128 _ _ c326 (by decide) (by decide) (by decide +kernel)
  have c328 : checkpoint 41985 8697043 :=
    checkedStep 41857 128 _ _ c327 (by decide) (by decide) (by decide +kernel)
  have c329 : checkpoint 42113 8726168 :=
    checkedStep 41985 128 _ _ c328 (by decide) (by decide) (by decide +kernel)
  have c330 : checkpoint 42241 8754345 :=
    checkedStep 42113 128 _ _ c329 (by decide) (by decide) (by decide +kernel)
  have c331 : checkpoint 42369 8782156 :=
    checkedStep 42241 128 _ _ c330 (by decide) (by decide) (by decide +kernel)
  have c332 : checkpoint 42497 8810740 :=
    checkedStep 42369 128 _ _ c331 (by decide) (by decide) (by decide +kernel)
  have c333 : checkpoint 42625 8839726 :=
    checkedStep 42497 128 _ _ c332 (by decide) (by decide) (by decide +kernel)
  have c334 : checkpoint 42753 8869951 :=
    checkedStep 42625 128 _ _ c333 (by decide) (by decide) (by decide +kernel)
  have c335 : checkpoint 42881 8899780 :=
    checkedStep 42753 128 _ _ c334 (by decide) (by decide) (by decide +kernel)
  have c336 : checkpoint 43009 8931628 :=
    checkedStep 42881 128 _ _ c335 (by decide) (by decide) (by decide +kernel)
  have c337 : checkpoint 43137 8956667 :=
    checkedStep 43009 128 _ _ c336 (by decide) (by decide) (by decide +kernel)
  have c338 : checkpoint 43265 8983571 :=
    checkedStep 43137 128 _ _ c337 (by decide) (by decide) (by decide +kernel)
  have c339 : checkpoint 43393 9010528 :=
    checkedStep 43265 128 _ _ c338 (by decide) (by decide) (by decide +kernel)
  have c340 : checkpoint 43521 9038103 :=
    checkedStep 43393 128 _ _ c339 (by decide) (by decide) (by decide +kernel)
  have c341 : checkpoint 43649 9066459 :=
    checkedStep 43521 128 _ _ c340 (by decide) (by decide) (by decide +kernel)
  have c342 : checkpoint 43777 9095961 :=
    checkedStep 43649 128 _ _ c341 (by decide) (by decide) (by decide +kernel)
  have c343 : checkpoint 43905 9125132 :=
    checkedStep 43777 128 _ _ c342 (by decide) (by decide) (by decide +kernel)
  have c344 : checkpoint 44033 9152485 :=
    checkedStep 43905 128 _ _ c343 (by decide) (by decide) (by decide +kernel)
  have c345 : checkpoint 44161 9181757 :=
    checkedStep 44033 128 _ _ c344 (by decide) (by decide) (by decide +kernel)
  have c346 : checkpoint 44289 9209759 :=
    checkedStep 44161 128 _ _ c345 (by decide) (by decide) (by decide +kernel)
  have c347 : checkpoint 44417 9240193 :=
    checkedStep 44289 128 _ _ c346 (by decide) (by decide) (by decide +kernel)
  have c348 : checkpoint 44545 9270079 :=
    checkedStep 44417 128 _ _ c347 (by decide) (by decide) (by decide +kernel)
  have c349 : checkpoint 44673 9301596 :=
    checkedStep 44545 128 _ _ c348 (by decide) (by decide) (by decide +kernel)
  have c350 : checkpoint 44801 9331067 :=
    checkedStep 44673 128 _ _ c349 (by decide) (by decide) (by decide +kernel)
  exact c350

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem c375 : checkpoint 48001 9973181 := by
  have c351 : checkpoint 44929 9359784 :=
    checkedStep 44801 128 _ _ c350 (by decide) (by decide) (by decide +kernel)
  have c352 : checkpoint 45057 9389630 :=
    checkedStep 44929 128 _ _ c351 (by decide) (by decide) (by decide +kernel)
  have c353 : checkpoint 45185 9420615 :=
    checkedStep 45057 128 _ _ c352 (by decide) (by decide) (by decide +kernel)
  have c354 : checkpoint 45313 9452597 :=
    checkedStep 45185 128 _ _ c353 (by decide) (by decide) (by decide +kernel)
  have c355 : checkpoint 45441 9484498 :=
    checkedStep 45313 128 _ _ c354 (by decide) (by decide) (by decide +kernel)
  have c356 : checkpoint 45569 9516213 :=
    checkedStep 45441 128 _ _ c355 (by decide) (by decide) (by decide +kernel)
  have c357 : checkpoint 45697 9536647 :=
    checkedStep 45569 128 _ _ c356 (by decide) (by decide) (by decide +kernel)
  have c358 : checkpoint 45825 9558851 :=
    checkedStep 45697 128 _ _ c357 (by decide) (by decide) (by decide +kernel)
  have c359 : checkpoint 45953 9580242 :=
    checkedStep 45825 128 _ _ c358 (by decide) (by decide) (by decide +kernel)
  have c360 : checkpoint 46081 9603433 :=
    checkedStep 45953 128 _ _ c359 (by decide) (by decide) (by decide +kernel)
  have c361 : checkpoint 46209 9626628 :=
    checkedStep 46081 128 _ _ c360 (by decide) (by decide) (by decide +kernel)
  have c362 : checkpoint 46337 9651109 :=
    checkedStep 46209 128 _ _ c361 (by decide) (by decide) (by decide +kernel)
  have c363 : checkpoint 46465 9674102 :=
    checkedStep 46337 128 _ _ c362 (by decide) (by decide) (by decide +kernel)
  have c364 : checkpoint 46593 9696420 :=
    checkedStep 46465 128 _ _ c363 (by decide) (by decide) (by decide +kernel)
  have c365 : checkpoint 46721 9720035 :=
    checkedStep 46593 128 _ _ c364 (by decide) (by decide) (by decide +kernel)
  have c366 : checkpoint 46849 9743961 :=
    checkedStep 46721 128 _ _ c365 (by decide) (by decide) (by decide +kernel)
  have c367 : checkpoint 46977 9768971 :=
    checkedStep 46849 128 _ _ c366 (by decide) (by decide) (by decide +kernel)
  have c368 : checkpoint 47105 9793580 :=
    checkedStep 46977 128 _ _ c367 (by decide) (by decide) (by decide +kernel)
  have c369 : checkpoint 47233 9820610 :=
    checkedStep 47105 128 _ _ c368 (by decide) (by decide) (by decide +kernel)
  have c370 : checkpoint 47361 9843477 :=
    checkedStep 47233 128 _ _ c369 (by decide) (by decide) (by decide +kernel)
  have c371 : checkpoint 47489 9868125 :=
    checkedStep 47361 128 _ _ c370 (by decide) (by decide) (by decide +kernel)
  have c372 : checkpoint 47617 9892597 :=
    checkedStep 47489 128 _ _ c371 (by decide) (by decide) (by decide +kernel)
  have c373 : checkpoint 47745 9918718 :=
    checkedStep 47617 128 _ _ c372 (by decide) (by decide) (by decide +kernel)
  have c374 : checkpoint 47873 9945571 :=
    checkedStep 47745 128 _ _ c373 (by decide) (by decide) (by decide +kernel)
  have c375 : checkpoint 48001 9973181 :=
    checkedStep 47873 128 _ _ c374 (by decide) (by decide) (by decide +kernel)
  exact c375

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem c400 : checkpoint 51201 10617494 := by
  have c376 : checkpoint 48129 9999090 :=
    checkedStep 48001 128 _ _ c375 (by decide) (by decide) (by decide +kernel)
  have c377 : checkpoint 48257 10021081 :=
    checkedStep 48129 128 _ _ c376 (by decide) (by decide) (by decide +kernel)
  have c378 : checkpoint 48385 10045039 :=
    checkedStep 48257 128 _ _ c377 (by decide) (by decide) (by decide +kernel)
  have c379 : checkpoint 48513 10067824 :=
    checkedStep 48385 128 _ _ c378 (by decide) (by decide) (by decide +kernel)
  have c380 : checkpoint 48641 10093041 :=
    checkedStep 48513 128 _ _ c379 (by decide) (by decide) (by decide +kernel)
  have c381 : checkpoint 48769 10117342 :=
    checkedStep 48641 128 _ _ c380 (by decide) (by decide) (by decide +kernel)
  have c382 : checkpoint 48897 10144364 :=
    checkedStep 48769 128 _ _ c381 (by decide) (by decide) (by decide +kernel)
  have c383 : checkpoint 49025 10168359 :=
    checkedStep 48897 128 _ _ c382 (by decide) (by decide) (by decide +kernel)
  have c384 : checkpoint 49153 10192350 :=
    checkedStep 49025 128 _ _ c383 (by decide) (by decide) (by decide +kernel)
  have c385 : checkpoint 49281 10217425 :=
    checkedStep 49153 128 _ _ c384 (by decide) (by decide) (by decide +kernel)
  have c386 : checkpoint 49409 10243241 :=
    checkedStep 49281 128 _ _ c385 (by decide) (by decide) (by decide +kernel)
  have c387 : checkpoint 49537 10270159 :=
    checkedStep 49409 128 _ _ c386 (by decide) (by decide) (by decide +kernel)
  have c388 : checkpoint 49665 10297397 :=
    checkedStep 49537 128 _ _ c387 (by decide) (by decide) (by decide +kernel)
  have c389 : checkpoint 49793 10325314 :=
    checkedStep 49665 128 _ _ c388 (by decide) (by decide) (by decide +kernel)
  have c390 : checkpoint 49921 10350229 :=
    checkedStep 49793 128 _ _ c389 (by decide) (by decide) (by decide +kernel)
  have c391 : checkpoint 50049 10378065 :=
    checkedStep 49921 128 _ _ c390 (by decide) (by decide) (by decide +kernel)
  have c392 : checkpoint 50177 10403458 :=
    checkedStep 50049 128 _ _ c391 (by decide) (by decide) (by decide +kernel)
  have c393 : checkpoint 50305 10432201 :=
    checkedStep 50177 128 _ _ c392 (by decide) (by decide) (by decide +kernel)
  have c394 : checkpoint 50433 10460091 :=
    checkedStep 50305 128 _ _ c393 (by decide) (by decide) (by decide +kernel)
  have c395 : checkpoint 50561 10489117 :=
    checkedStep 50433 128 _ _ c394 (by decide) (by decide) (by decide +kernel)
  have c396 : checkpoint 50689 10515135 :=
    checkedStep 50561 128 _ _ c395 (by decide) (by decide) (by decide +kernel)
  have c397 : checkpoint 50817 10539681 :=
    checkedStep 50689 128 _ _ c396 (by decide) (by decide) (by decide +kernel)
  have c398 : checkpoint 50945 10565008 :=
    checkedStep 50817 128 _ _ c397 (by decide) (by decide) (by decide +kernel)
  have c399 : checkpoint 51073 10590750 :=
    checkedStep 50945 128 _ _ c398 (by decide) (by decide) (by decide +kernel)
  have c400 : checkpoint 51201 10617494 :=
    checkedStep 51073 128 _ _ c399 (by decide) (by decide) (by decide +kernel)
  exact c400

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem c425 : checkpoint 54401 11279493 := by
  have c401 : checkpoint 51329 10643595 :=
    checkedStep 51201 128 _ _ c400 (by decide) (by decide) (by decide +kernel)
  have c402 : checkpoint 51457 10672323 :=
    checkedStep 51329 128 _ _ c401 (by decide) (by decide) (by decide +kernel)
  have c403 : checkpoint 51585 10696075 :=
    checkedStep 51457 128 _ _ c402 (by decide) (by decide) (by decide +kernel)
  have c404 : checkpoint 51713 10723189 :=
    checkedStep 51585 128 _ _ c403 (by decide) (by decide) (by decide +kernel)
  have c405 : checkpoint 51841 10749174 :=
    checkedStep 51713 128 _ _ c404 (by decide) (by decide) (by decide +kernel)
  have c406 : checkpoint 51969 10777117 :=
    checkedStep 51841 128 _ _ c405 (by decide) (by decide) (by decide +kernel)
  have c407 : checkpoint 52097 10805554 :=
    checkedStep 51969 128 _ _ c406 (by decide) (by decide) (by decide +kernel)
  have c408 : checkpoint 52225 10834791 :=
    checkedStep 52097 128 _ _ c407 (by decide) (by decide) (by decide +kernel)
  have c409 : checkpoint 52353 10863185 :=
    checkedStep 52225 128 _ _ c408 (by decide) (by decide) (by decide +kernel)
  have c410 : checkpoint 52481 10889996 :=
    checkedStep 52353 128 _ _ c409 (by decide) (by decide) (by decide +kernel)
  have c411 : checkpoint 52609 10918397 :=
    checkedStep 52481 128 _ _ c410 (by decide) (by decide) (by decide +kernel)
  have c412 : checkpoint 52737 10946770 :=
    checkedStep 52609 128 _ _ c411 (by decide) (by decide) (by decide +kernel)
  have c413 : checkpoint 52865 10977890 :=
    checkedStep 52737 128 _ _ c412 (by decide) (by decide) (by decide +kernel)
  have c414 : checkpoint 52993 11006376 :=
    checkedStep 52865 128 _ _ c413 (by decide) (by decide) (by decide +kernel)
  have c415 : checkpoint 53121 11038122 :=
    checkedStep 52993 128 _ _ c414 (by decide) (by decide) (by decide +kernel)
  have c416 : checkpoint 53249 11061443 :=
    checkedStep 53121 128 _ _ c415 (by decide) (by decide) (by decide +kernel)
  have c417 : checkpoint 53377 11084056 :=
    checkedStep 53249 128 _ _ c416 (by decide) (by decide) (by decide +kernel)
  have c418 : checkpoint 53505 11107006 :=
    checkedStep 53377 128 _ _ c417 (by decide) (by decide) (by decide +kernel)
  have c419 : checkpoint 53633 11131227 :=
    checkedStep 53505 128 _ _ c418 (by decide) (by decide) (by decide +kernel)
  have c420 : checkpoint 53761 11155535 :=
    checkedStep 53633 128 _ _ c419 (by decide) (by decide) (by decide +kernel)
  have c421 : checkpoint 53889 11181052 :=
    checkedStep 53761 128 _ _ c420 (by decide) (by decide) (by decide +kernel)
  have c422 : checkpoint 54017 11206770 :=
    checkedStep 53889 128 _ _ c421 (by decide) (by decide) (by decide +kernel)
  have c423 : checkpoint 54145 11229915 :=
    checkedStep 54017 128 _ _ c422 (by decide) (by decide) (by decide +kernel)
  have c424 : checkpoint 54273 11255455 :=
    checkedStep 54145 128 _ _ c423 (by decide) (by decide) (by decide +kernel)
  have c425 : checkpoint 54401 11279493 :=
    checkedStep 54273 128 _ _ c424 (by decide) (by decide) (by decide +kernel)
  exact c425

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem c450 : checkpoint 57601 11948906 := by
  have c426 : checkpoint 54529 11305703 :=
    checkedStep 54401 128 _ _ c425 (by decide) (by decide) (by decide +kernel)
  have c427 : checkpoint 54657 11332745 :=
    checkedStep 54529 128 _ _ c426 (by decide) (by decide) (by decide +kernel)
  have c428 : checkpoint 54785 11360230 :=
    checkedStep 54657 128 _ _ c427 (by decide) (by decide) (by decide +kernel)
  have c429 : checkpoint 54913 11386077 :=
    checkedStep 54785 128 _ _ c428 (by decide) (by decide) (by decide +kernel)
  have c430 : checkpoint 55041 11412054 :=
    checkedStep 54913 128 _ _ c429 (by decide) (by decide) (by decide +kernel)
  have c431 : checkpoint 55169 11438764 :=
    checkedStep 55041 128 _ _ c430 (by decide) (by decide) (by decide +kernel)
  have c432 : checkpoint 55297 11466374 :=
    checkedStep 55169 128 _ _ c431 (by decide) (by decide) (by decide +kernel)
  have c433 : checkpoint 55425 11494643 :=
    checkedStep 55297 128 _ _ c432 (by decide) (by decide) (by decide +kernel)
  have c434 : checkpoint 55553 11522790 :=
    checkedStep 55425 128 _ _ c433 (by decide) (by decide) (by decide +kernel)
  have c435 : checkpoint 55681 11552584 :=
    checkedStep 55553 128 _ _ c434 (by decide) (by decide) (by decide +kernel)
  have c436 : checkpoint 55809 11575056 :=
    checkedStep 55681 128 _ _ c435 (by decide) (by decide) (by decide +kernel)
  have c437 : checkpoint 55937 11599952 :=
    checkedStep 55809 128 _ _ c436 (by decide) (by decide) (by decide +kernel)
  have c438 : checkpoint 56065 11624138 :=
    checkedStep 55937 128 _ _ c437 (by decide) (by decide) (by decide +kernel)
  have c439 : checkpoint 56193 11650562 :=
    checkedStep 56065 128 _ _ c438 (by decide) (by decide) (by decide +kernel)
  have c440 : checkpoint 56321 11676917 :=
    checkedStep 56193 128 _ _ c439 (by decide) (by decide) (by decide +kernel)
  have c441 : checkpoint 56449 11703580 :=
    checkedStep 56321 128 _ _ c440 (by decide) (by decide) (by decide +kernel)
  have c442 : checkpoint 56577 11730704 :=
    checkedStep 56449 128 _ _ c441 (by decide) (by decide) (by decide +kernel)
  have c443 : checkpoint 56705 11756153 :=
    checkedStep 56577 128 _ _ c442 (by decide) (by decide) (by decide +kernel)
  have c444 : checkpoint 56833 11782802 :=
    checkedStep 56705 128 _ _ c443 (by decide) (by decide) (by decide +kernel)
  have c445 : checkpoint 56961 11809809 :=
    checkedStep 56833 128 _ _ c444 (by decide) (by decide) (by decide +kernel)
  have c446 : checkpoint 57089 11838218 :=
    checkedStep 56961 128 _ _ c445 (by decide) (by decide) (by decide +kernel)
  have c447 : checkpoint 57217 11865436 :=
    checkedStep 57089 128 _ _ c446 (by decide) (by decide) (by decide +kernel)
  have c448 : checkpoint 57345 11895209 :=
    checkedStep 57217 128 _ _ c447 (by decide) (by decide) (by decide +kernel)
  have c449 : checkpoint 57473 11921669 :=
    checkedStep 57345 128 _ _ c448 (by decide) (by decide) (by decide +kernel)
  have c450 : checkpoint 57601 11948906 :=
    checkedStep 57473 128 _ _ c449 (by decide) (by decide) (by decide +kernel)
  exact c450

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem c475 : checkpoint 60801 12670012 := by
  have c451 : checkpoint 57729 11977307 :=
    checkedStep 57601 128 _ _ c450 (by decide) (by decide) (by decide +kernel)
  have c452 : checkpoint 57857 12006488 :=
    checkedStep 57729 128 _ _ c451 (by decide) (by decide) (by decide +kernel)
  have c453 : checkpoint 57985 12035706 :=
    checkedStep 57857 128 _ _ c452 (by decide) (by decide) (by decide +kernel)
  have c454 : checkpoint 58113 12065627 :=
    checkedStep 57985 128 _ _ c453 (by decide) (by decide) (by decide +kernel)
  have c455 : checkpoint 58241 12095618 :=
    checkedStep 58113 128 _ _ c454 (by decide) (by decide) (by decide +kernel)
  have c456 : checkpoint 58369 12120067 :=
    checkedStep 58241 128 _ _ c455 (by decide) (by decide) (by decide +kernel)
  have c457 : checkpoint 58497 12146799 :=
    checkedStep 58369 128 _ _ c456 (by decide) (by decide) (by decide +kernel)
  have c458 : checkpoint 58625 12173354 :=
    checkedStep 58497 128 _ _ c457 (by decide) (by decide) (by decide +kernel)
  have c459 : checkpoint 58753 12201638 :=
    checkedStep 58625 128 _ _ c458 (by decide) (by decide) (by decide +kernel)
  have c460 : checkpoint 58881 12229620 :=
    checkedStep 58753 128 _ _ c459 (by decide) (by decide) (by decide +kernel)
  have c461 : checkpoint 59009 12258993 :=
    checkedStep 58881 128 _ _ c460 (by decide) (by decide) (by decide +kernel)
  have c462 : checkpoint 59137 12286708 :=
    checkedStep 59009 128 _ _ c461 (by decide) (by decide) (by decide +kernel)
  have c463 : checkpoint 59265 12313958 :=
    checkedStep 59137 128 _ _ c462 (by decide) (by decide) (by decide +kernel)
  have c464 : checkpoint 59393 12341615 :=
    checkedStep 59265 128 _ _ c463 (by decide) (by decide) (by decide +kernel)
  have c465 : checkpoint 59521 12370118 :=
    checkedStep 59393 128 _ _ c464 (by decide) (by decide) (by decide +kernel)
  have c466 : checkpoint 59649 12399979 :=
    checkedStep 59521 128 _ _ c465 (by decide) (by decide) (by decide +kernel)
  have c467 : checkpoint 59777 12429346 :=
    checkedStep 59649 128 _ _ c466 (by decide) (by decide) (by decide +kernel)
  have c468 : checkpoint 59905 12460233 :=
    checkedStep 59777 128 _ _ c467 (by decide) (by decide) (by decide +kernel)
  have c469 : checkpoint 60033 12488001 :=
    checkedStep 59905 128 _ _ c468 (by decide) (by decide) (by decide +kernel)
  have c470 : checkpoint 60161 12518468 :=
    checkedStep 60033 128 _ _ c469 (by decide) (by decide) (by decide +kernel)
  have c471 : checkpoint 60289 12546970 :=
    checkedStep 60161 128 _ _ c470 (by decide) (by decide) (by decide +kernel)
  have c472 : checkpoint 60417 12577963 :=
    checkedStep 60289 128 _ _ c471 (by decide) (by decide) (by decide +kernel)
  have c473 : checkpoint 60545 12609422 :=
    checkedStep 60417 128 _ _ c472 (by decide) (by decide) (by decide +kernel)
  have c474 : checkpoint 60673 12642156 :=
    checkedStep 60545 128 _ _ c473 (by decide) (by decide) (by decide +kernel)
  have c475 : checkpoint 60801 12670012 :=
    checkedStep 60673 128 _ _ c474 (by decide) (by decide) (by decide +kernel)
  exact c475

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem c500 : checkpoint 64001 13344407 := by
  have c476 : checkpoint 60929 12693789 :=
    checkedStep 60801 128 _ _ c475 (by decide) (by decide) (by decide +kernel)
  have c477 : checkpoint 61057 12718223 :=
    checkedStep 60929 128 _ _ c476 (by decide) (by decide) (by decide +kernel)
  have c478 : checkpoint 61185 12743556 :=
    checkedStep 61057 128 _ _ c477 (by decide) (by decide) (by decide +kernel)
  have c479 : checkpoint 61313 12770303 :=
    checkedStep 61185 128 _ _ c478 (by decide) (by decide) (by decide +kernel)
  have c480 : checkpoint 61441 12795594 :=
    checkedStep 61313 128 _ _ c479 (by decide) (by decide) (by decide +kernel)
  have c481 : checkpoint 61569 12823797 :=
    checkedStep 61441 128 _ _ c480 (by decide) (by decide) (by decide +kernel)
  have c482 : checkpoint 61697 12848151 :=
    checkedStep 61569 128 _ _ c481 (by decide) (by decide) (by decide +kernel)
  have c483 : checkpoint 61825 12873728 :=
    checkedStep 61697 128 _ _ c482 (by decide) (by decide) (by decide +kernel)
  have c484 : checkpoint 61953 12900430 :=
    checkedStep 61825 128 _ _ c483 (by decide) (by decide) (by decide +kernel)
  have c485 : checkpoint 62081 12927142 :=
    checkedStep 61953 128 _ _ c484 (by decide) (by decide) (by decide +kernel)
  have c486 : checkpoint 62209 12954407 :=
    checkedStep 62081 128 _ _ c485 (by decide) (by decide) (by decide +kernel)
  have c487 : checkpoint 62337 12982690 :=
    checkedStep 62209 128 _ _ c486 (by decide) (by decide) (by decide +kernel)
  have c488 : checkpoint 62465 13010890 :=
    checkedStep 62337 128 _ _ c487 (by decide) (by decide) (by decide +kernel)
  have c489 : checkpoint 62593 13037641 :=
    checkedStep 62465 128 _ _ c488 (by decide) (by decide) (by decide +kernel)
  have c490 : checkpoint 62721 13065219 :=
    checkedStep 62593 128 _ _ c489 (by decide) (by decide) (by decide +kernel)
  have c491 : checkpoint 62849 13093464 :=
    checkedStep 62721 128 _ _ c490 (by decide) (by decide) (by decide +kernel)
  have c492 : checkpoint 62977 13123718 :=
    checkedStep 62849 128 _ _ c491 (by decide) (by decide) (by decide +kernel)
  have c493 : checkpoint 63105 13152344 :=
    checkedStep 62977 128 _ _ c492 (by decide) (by decide) (by decide +kernel)
  have c494 : checkpoint 63233 13183397 :=
    checkedStep 63105 128 _ _ c493 (by decide) (by decide) (by decide +kernel)
  have c495 : checkpoint 63361 13209785 :=
    checkedStep 63233 128 _ _ c494 (by decide) (by decide) (by decide +kernel)
  have c496 : checkpoint 63489 13235155 :=
    checkedStep 63361 128 _ _ c495 (by decide) (by decide) (by decide +kernel)
  have c497 : checkpoint 63617 13261306 :=
    checkedStep 63489 128 _ _ c496 (by decide) (by decide) (by decide +kernel)
  have c498 : checkpoint 63745 13288599 :=
    checkedStep 63617 128 _ _ c497 (by decide) (by decide) (by decide +kernel)
  have c499 : checkpoint 63873 13316060 :=
    checkedStep 63745 128 _ _ c498 (by decide) (by decide) (by decide +kernel)
  have c500 : checkpoint 64001 13344407 :=
    checkedStep 63873 128 _ _ c499 (by decide) (by decide) (by decide +kernel)
  exact c500

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem c525 : checkpoint 67201 14075839 := by
  have c501 : checkpoint 64129 13372999 :=
    checkedStep 64001 128 _ _ c500 (by decide) (by decide) (by decide +kernel)
  have c502 : checkpoint 64257 13399024 :=
    checkedStep 64129 128 _ _ c501 (by decide) (by decide) (by decide +kernel)
  have c503 : checkpoint 64385 13427303 :=
    checkedStep 64257 128 _ _ c502 (by decide) (by decide) (by decide +kernel)
  have c504 : checkpoint 64513 13453982 :=
    checkedStep 64385 128 _ _ c503 (by decide) (by decide) (by decide +kernel)
  have c505 : checkpoint 64641 13483575 :=
    checkedStep 64513 128 _ _ c504 (by decide) (by decide) (by decide +kernel)
  have c506 : checkpoint 64769 13513021 :=
    checkedStep 64641 128 _ _ c505 (by decide) (by decide) (by decide +kernel)
  have c507 : checkpoint 64897 13543673 :=
    checkedStep 64769 128 _ _ c506 (by decide) (by decide) (by decide +kernel)
  have c508 : checkpoint 65025 13573019 :=
    checkedStep 64897 128 _ _ c507 (by decide) (by decide) (by decide +kernel)
  have c509 : checkpoint 65153 13602301 :=
    checkedStep 65025 128 _ _ c508 (by decide) (by decide) (by decide +kernel)
  have c510 : checkpoint 65281 13631706 :=
    checkedStep 65153 128 _ _ c509 (by decide) (by decide) (by decide +kernel)
  have c511 : checkpoint 65409 13661378 :=
    checkedStep 65281 128 _ _ c510 (by decide) (by decide) (by decide +kernel)
  have c512 : checkpoint 65537 13692777 :=
    checkedStep 65409 128 _ _ c511 (by decide) (by decide) (by decide +kernel)
  have c513 : checkpoint 65665 13724269 :=
    checkedStep 65537 128 _ _ c512 (by decide) (by decide) (by decide +kernel)
  have c514 : checkpoint 65793 13757255 :=
    checkedStep 65665 128 _ _ c513 (by decide) (by decide) (by decide +kernel)
  have c515 : checkpoint 65921 13783182 :=
    checkedStep 65793 128 _ _ c514 (by decide) (by decide) (by decide +kernel)
  have c516 : checkpoint 66049 13811205 :=
    checkedStep 65921 128 _ _ c515 (by decide) (by decide) (by decide +kernel)
  have c517 : checkpoint 66177 13839165 :=
    checkedStep 66049 128 _ _ c516 (by decide) (by decide) (by decide +kernel)
  have c518 : checkpoint 66305 13868402 :=
    checkedStep 66177 128 _ _ c517 (by decide) (by decide) (by decide +kernel)
  have c519 : checkpoint 66433 13897497 :=
    checkedStep 66305 128 _ _ c518 (by decide) (by decide) (by decide +kernel)
  have c520 : checkpoint 66561 13926732 :=
    checkedStep 66433 128 _ _ c519 (by decide) (by decide) (by decide +kernel)
  have c521 : checkpoint 66689 13956055 :=
    checkedStep 66561 128 _ _ c520 (by decide) (by decide) (by decide +kernel)
  have c522 : checkpoint 66817 13984625 :=
    checkedStep 66689 128 _ _ c521 (by decide) (by decide) (by decide +kernel)
  have c523 : checkpoint 66945 14013542 :=
    checkedStep 66817 128 _ _ c522 (by decide) (by decide) (by decide +kernel)
  have c524 : checkpoint 67073 14043600 :=
    checkedStep 66945 128 _ _ c523 (by decide) (by decide) (by decide +kernel)
  have c525 : checkpoint 67201 14075839 :=
    checkedStep 67073 128 _ _ c524 (by decide) (by decide) (by decide +kernel)
  exact c525

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem c550 : checkpoint 70401 14701546 := by
  have c526 : checkpoint 67329 14105944 :=
    checkedStep 67201 128 _ _ c525 (by decide) (by decide) (by decide +kernel)
  have c527 : checkpoint 67457 14138303 :=
    checkedStep 67329 128 _ _ c526 (by decide) (by decide) (by decide +kernel)
  have c528 : checkpoint 67585 14167612 :=
    checkedStep 67457 128 _ _ c527 (by decide) (by decide) (by decide +kernel)
  have c529 : checkpoint 67713 14198035 :=
    checkedStep 67585 128 _ _ c528 (by decide) (by decide) (by decide +kernel)
  have c530 : checkpoint 67841 14229015 :=
    checkedStep 67713 128 _ _ c529 (by decide) (by decide) (by decide +kernel)
  have c531 : checkpoint 67969 14260855 :=
    checkedStep 67841 128 _ _ c530 (by decide) (by decide) (by decide +kernel)
  have c532 : checkpoint 68097 14293970 :=
    checkedStep 67969 128 _ _ c531 (by decide) (by decide) (by decide +kernel)
  have c533 : checkpoint 68225 14326900 :=
    checkedStep 68097 128 _ _ c532 (by decide) (by decide) (by decide +kernel)
  have c534 : checkpoint 68353 14358760 :=
    checkedStep 68225 128 _ _ c533 (by decide) (by decide) (by decide +kernel)
  have c535 : checkpoint 68481 14376612 :=
    checkedStep 68353 128 _ _ c534 (by decide) (by decide) (by decide +kernel)
  have c536 : checkpoint 68609 14397173 :=
    checkedStep 68481 128 _ _ c535 (by decide) (by decide) (by decide +kernel)
  have c537 : checkpoint 68737 14415676 :=
    checkedStep 68609 128 _ _ c536 (by decide) (by decide) (by decide +kernel)
  have c538 : checkpoint 68865 14437003 :=
    checkedStep 68737 128 _ _ c537 (by decide) (by decide) (by decide +kernel)
  have c539 : checkpoint 68993 14457951 :=
    checkedStep 68865 128 _ _ c538 (by decide) (by decide) (by decide +kernel)
  have c540 : checkpoint 69121 14479942 :=
    checkedStep 68993 128 _ _ c539 (by decide) (by decide) (by decide +kernel)
  have c541 : checkpoint 69249 14500815 :=
    checkedStep 69121 128 _ _ c540 (by decide) (by decide) (by decide +kernel)
  have c542 : checkpoint 69377 14521207 :=
    checkedStep 69249 128 _ _ c541 (by decide) (by decide) (by decide +kernel)
  have c543 : checkpoint 69505 14542809 :=
    checkedStep 69377 128 _ _ c542 (by decide) (by decide) (by decide +kernel)
  have c544 : checkpoint 69633 14564102 :=
    checkedStep 69505 128 _ _ c543 (by decide) (by decide) (by decide +kernel)
  have c545 : checkpoint 69761 14586681 :=
    checkedStep 69633 128 _ _ c544 (by decide) (by decide) (by decide +kernel)
  have c546 : checkpoint 69889 14609665 :=
    checkedStep 69761 128 _ _ c545 (by decide) (by decide) (by decide +kernel)
  have c547 : checkpoint 70017 14634749 :=
    checkedStep 69889 128 _ _ c546 (by decide) (by decide) (by decide +kernel)
  have c548 : checkpoint 70145 14655410 :=
    checkedStep 70017 128 _ _ c547 (by decide) (by decide) (by decide +kernel)
  have c549 : checkpoint 70273 14678405 :=
    checkedStep 70145 128 _ _ c548 (by decide) (by decide) (by decide +kernel)
  have c550 : checkpoint 70401 14701546 :=
    checkedStep 70273 128 _ _ c549 (by decide) (by decide) (by decide +kernel)
  exact c550

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem c575 : checkpoint 73601 15290253 := by
  have c551 : checkpoint 70529 14725396 :=
    checkedStep 70401 128 _ _ c550 (by decide) (by decide) (by decide +kernel)
  have c552 : checkpoint 70657 14749796 :=
    checkedStep 70529 128 _ _ c551 (by decide) (by decide) (by decide +kernel)
  have c553 : checkpoint 70785 14775145 :=
    checkedStep 70657 128 _ _ c552 (by decide) (by decide) (by decide +kernel)
  have c554 : checkpoint 70913 14798119 :=
    checkedStep 70785 128 _ _ c553 (by decide) (by decide) (by decide +kernel)
  have c555 : checkpoint 71041 14817860 :=
    checkedStep 70913 128 _ _ c554 (by decide) (by decide) (by decide +kernel)
  have c556 : checkpoint 71169 14839296 :=
    checkedStep 71041 128 _ _ c555 (by decide) (by decide) (by decide +kernel)
  have c557 : checkpoint 71297 14860070 :=
    checkedStep 71169 128 _ _ c556 (by decide) (by decide) (by decide +kernel)
  have c558 : checkpoint 71425 14883673 :=
    checkedStep 71297 128 _ _ c557 (by decide) (by decide) (by decide +kernel)
  have c559 : checkpoint 71553 14905684 :=
    checkedStep 71425 128 _ _ c558 (by decide) (by decide) (by decide +kernel)
  have c560 : checkpoint 71681 14930383 :=
    checkedStep 71553 128 _ _ c559 (by decide) (by decide) (by decide +kernel)
  have c561 : checkpoint 71809 14951836 :=
    checkedStep 71681 128 _ _ c560 (by decide) (by decide) (by decide +kernel)
  have c562 : checkpoint 71937 14974021 :=
    checkedStep 71809 128 _ _ c561 (by decide) (by decide) (by decide +kernel)
  have c563 : checkpoint 72065 14996705 :=
    checkedStep 71937 128 _ _ c562 (by decide) (by decide) (by decide +kernel)
  have c564 : checkpoint 72193 15020174 :=
    checkedStep 72065 128 _ _ c563 (by decide) (by decide) (by decide +kernel)
  have c565 : checkpoint 72321 15044706 :=
    checkedStep 72193 128 _ _ c564 (by decide) (by decide) (by decide +kernel)
  have c566 : checkpoint 72449 15069479 :=
    checkedStep 72321 128 _ _ c565 (by decide) (by decide) (by decide +kernel)
  have c567 : checkpoint 72577 15095103 :=
    checkedStep 72449 128 _ _ c566 (by decide) (by decide) (by decide +kernel)
  have c568 : checkpoint 72705 15118120 :=
    checkedStep 72577 128 _ _ c567 (by decide) (by decide) (by decide +kernel)
  have c569 : checkpoint 72833 15143361 :=
    checkedStep 72705 128 _ _ c568 (by decide) (by decide) (by decide +kernel)
  have c570 : checkpoint 72961 15167165 :=
    checkedStep 72833 128 _ _ c569 (by decide) (by decide) (by decide +kernel)
  have c571 : checkpoint 73089 15193265 :=
    checkedStep 72961 128 _ _ c570 (by decide) (by decide) (by decide +kernel)
  have c572 : checkpoint 73217 15218531 :=
    checkedStep 73089 128 _ _ c571 (by decide) (by decide) (by decide +kernel)
  have c573 : checkpoint 73345 15245081 :=
    checkedStep 73217 128 _ _ c572 (by decide) (by decide) (by decide +kernel)
  have c574 : checkpoint 73473 15268430 :=
    checkedStep 73345 128 _ _ c573 (by decide) (by decide) (by decide +kernel)
  have c575 : checkpoint 73601 15290253 :=
    checkedStep 73473 128 _ _ c574 (by decide) (by decide) (by decide +kernel)
  exact c575

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem c600 : checkpoint 76801 15903720 := by
  have c576 : checkpoint 73729 15312935 :=
    checkedStep 73601 128 _ _ c575 (by decide) (by decide) (by decide +kernel)
  have c577 : checkpoint 73857 15336785 :=
    checkedStep 73729 128 _ _ c576 (by decide) (by decide) (by decide +kernel)
  have c578 : checkpoint 73985 15361576 :=
    checkedStep 73857 128 _ _ c577 (by decide) (by decide) (by decide +kernel)
  have c579 : checkpoint 74113 15386394 :=
    checkedStep 73985 128 _ _ c578 (by decide) (by decide) (by decide +kernel)
  have c580 : checkpoint 74241 15412926 :=
    checkedStep 74113 128 _ _ c579 (by decide) (by decide) (by decide +kernel)
  have c581 : checkpoint 74369 15435136 :=
    checkedStep 74241 128 _ _ c580 (by decide) (by decide) (by decide +kernel)
  have c582 : checkpoint 74497 15459748 :=
    checkedStep 74369 128 _ _ c581 (by decide) (by decide) (by decide +kernel)
  have c583 : checkpoint 74625 15484064 :=
    checkedStep 74497 128 _ _ c582 (by decide) (by decide) (by decide +kernel)
  have c584 : checkpoint 74753 15509323 :=
    checkedStep 74625 128 _ _ c583 (by decide) (by decide) (by decide +kernel)
  have c585 : checkpoint 74881 15535395 :=
    checkedStep 74753 128 _ _ c584 (by decide) (by decide) (by decide +kernel)
  have c586 : checkpoint 75009 15562054 :=
    checkedStep 74881 128 _ _ c585 (by decide) (by decide) (by decide +kernel)
  have c587 : checkpoint 75137 15587907 :=
    checkedStep 75009 128 _ _ c586 (by decide) (by decide) (by decide +kernel)
  have c588 : checkpoint 75265 15612841 :=
    checkedStep 75137 128 _ _ c587 (by decide) (by decide) (by decide +kernel)
  have c589 : checkpoint 75393 15638843 :=
    checkedStep 75265 128 _ _ c588 (by decide) (by decide) (by decide +kernel)
  have c590 : checkpoint 75521 15665772 :=
    checkedStep 75393 128 _ _ c589 (by decide) (by decide) (by decide +kernel)
  have c591 : checkpoint 75649 15694273 :=
    checkedStep 75521 128 _ _ c590 (by decide) (by decide) (by decide +kernel)
  have c592 : checkpoint 75777 15720797 :=
    checkedStep 75649 128 _ _ c591 (by decide) (by decide) (by decide +kernel)
  have c593 : checkpoint 75905 15750647 :=
    checkedStep 75777 128 _ _ c592 (by decide) (by decide) (by decide +kernel)
  have c594 : checkpoint 76033 15770747 :=
    checkedStep 75905 128 _ _ c593 (by decide) (by decide) (by decide +kernel)
  have c595 : checkpoint 76161 15791427 :=
    checkedStep 76033 128 _ _ c594 (by decide) (by decide) (by decide +kernel)
  have c596 : checkpoint 76289 15812556 :=
    checkedStep 76161 128 _ _ c595 (by decide) (by decide) (by decide +kernel)
  have c597 : checkpoint 76417 15834397 :=
    checkedStep 76289 128 _ _ c596 (by decide) (by decide) (by decide +kernel)
  have c598 : checkpoint 76545 15857103 :=
    checkedStep 76417 128 _ _ c597 (by decide) (by decide) (by decide +kernel)
  have c599 : checkpoint 76673 15880432 :=
    checkedStep 76545 128 _ _ c598 (by decide) (by decide) (by decide +kernel)
  have c600 : checkpoint 76801 15903720 :=
    checkedStep 76673 128 _ _ c599 (by decide) (by decide) (by decide +kernel)
  exact c600

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem c625 : checkpoint 79892 16485607 := by
  have c601 : checkpoint 76929 15924811 :=
    checkedStep 76801 128 _ _ c600 (by decide) (by decide) (by decide +kernel)
  have c602 : checkpoint 77057 15947565 :=
    checkedStep 76929 128 _ _ c601 (by decide) (by decide) (by decide +kernel)
  have c603 : checkpoint 77185 15970068 :=
    checkedStep 77057 128 _ _ c602 (by decide) (by decide) (by decide +kernel)
  have c604 : checkpoint 77313 15994843 :=
    checkedStep 77185 128 _ _ c603 (by decide) (by decide) (by decide +kernel)
  have c605 : checkpoint 77441 16018801 :=
    checkedStep 77313 128 _ _ c604 (by decide) (by decide) (by decide +kernel)
  have c606 : checkpoint 77569 16044462 :=
    checkedStep 77441 128 _ _ c605 (by decide) (by decide) (by decide +kernel)
  have c607 : checkpoint 77697 16068357 :=
    checkedStep 77569 128 _ _ c606 (by decide) (by decide) (by decide +kernel)
  have c608 : checkpoint 77825 16091209 :=
    checkedStep 77697 128 _ _ c607 (by decide) (by decide) (by decide +kernel)
  have c609 : checkpoint 77953 16115293 :=
    checkedStep 77825 128 _ _ c608 (by decide) (by decide) (by decide +kernel)
  have c610 : checkpoint 78081 16140343 :=
    checkedStep 77953 128 _ _ c609 (by decide) (by decide) (by decide +kernel)
  have c611 : checkpoint 78209 16166540 :=
    checkedStep 78081 128 _ _ c610 (by decide) (by decide) (by decide +kernel)
  have c612 : checkpoint 78337 16192429 :=
    checkedStep 78209 128 _ _ c611 (by decide) (by decide) (by decide +kernel)
  have c613 : checkpoint 78465 16219874 :=
    checkedStep 78337 128 _ _ c612 (by decide) (by decide) (by decide +kernel)
  have c614 : checkpoint 78593 16240578 :=
    checkedStep 78465 128 _ _ c613 (by decide) (by decide) (by decide +kernel)
  have c615 : checkpoint 78721 16263454 :=
    checkedStep 78593 128 _ _ c614 (by decide) (by decide) (by decide +kernel)
  have c616 : checkpoint 78849 16284949 :=
    checkedStep 78721 128 _ _ c615 (by decide) (by decide) (by decide +kernel)
  have c617 : checkpoint 78977 16308910 :=
    checkedStep 78849 128 _ _ c616 (by decide) (by decide) (by decide +kernel)
  have c618 : checkpoint 79105 16333842 :=
    checkedStep 78977 128 _ _ c617 (by decide) (by decide) (by decide +kernel)
  have c619 : checkpoint 79233 16358757 :=
    checkedStep 79105 128 _ _ c618 (by decide) (by decide) (by decide +kernel)
  have c620 : checkpoint 79361 16383143 :=
    checkedStep 79233 128 _ _ c619 (by decide) (by decide) (by decide +kernel)
  have c621 : checkpoint 79489 16406815 :=
    checkedStep 79361 128 _ _ c620 (by decide) (by decide) (by decide +kernel)
  have c622 : checkpoint 79617 16430855 :=
    checkedStep 79489 128 _ _ c621 (by decide) (by decide) (by decide +kernel)
  have c623 : checkpoint 79745 16455682 :=
    checkedStep 79617 128 _ _ c622 (by decide) (by decide) (by decide +kernel)
  have c624 : checkpoint 79873 16481987 :=
    checkedStep 79745 128 _ _ c623 (by decide) (by decide) (by decide +kernel)
  have c625 : checkpoint 79892 16485607 :=
    checkedStep 79873 19 _ _ c624 (by decide) (by decide) (by decide +kernel)
  exact c625

end
end PrimeTernary

theorem OMA.solution : OMA.R_oeis_a240886_R1.H1 := by
  intro p hp
  have g : PrimeTernary.Good (210*79892) (16485607, PrimeTernary.past 79892) := PrimeTernary.c625
  rw [g.2.1 p (by omega)]
  have past : PrimeTernary.past 79892 = [3174029, 1766291, 1327289, 1326511, 1324571, 1324361, 1314239, 993037, 992737, 992609, 883517, 698471, 695689, 59, 47, 31, 23] := by decide
  rw [past]
  simp only [List.mem_cons,List.not_mem_nil,or_false,Set.mem_insert_iff,Set.mem_singleton_iff]
  tauto
