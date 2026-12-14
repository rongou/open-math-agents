import OMAReductions.R_OeisA38098_conjecture1_R1_H2_R1_H3_R1
import Mathlib

/-!
# Step OeisA38098.conjecture1.R1.H2.R1.H3.R1.H2: Schoenfeld's theta bound on [599, 30000]

Claim: `|θ x - x| < √x (log x)^2 / (8π)` for every real `599 ≤ x ≤ 30000` (the second finite
check of Schoenfeld 1976, Corollary 1), proved by a kernel computation.

Method. The interval is cut at 201 integer checkpoints `599 = a₀ < a₁ < ... < a₂₀₀ = 30000`.
On a block `[a, b]` both `θ` and the right side `B` are monotone, so it suffices that
`b - θ a < B a` and `θ b - a < B a`. Integer certificates give the needed bounds:
`2^k ≤ (primorial a)^16 < 2^(k+1)` bounds `θ a = log (primorial a)` from both sides,
`2^m ≤ a^1024` bounds `log a` from below and `sn^2 ≤ a * 10^6` bounds `√a` from below; with
Mathlib's `0.6931471803 < log 2 < 0.6931471808` and `π < 3.1416` the two block inequalities
become integer inequalities. The primorials are built block by block from a primality flag
(trial division below 174, a gcd with the product of the primes below 174 above it), proved
correct for `n < 174^2`. One `decide +kernel` checks the whole table.
-/

namespace A38098Theta

private def wheel : ℕ := 166589903787325219380851695350896256250980509594874862046961683989710

/-- Checkpoint `599`: (k, m, sn). -/
private def start : ℕ × ℕ × ℕ := (12995, 9447, 24474)

/-- Checkpoints `(b, k, m, sn)` after `599`. -/
private def table : List (ℕ × ℕ × ℕ × ℕ) := [
  (602, 13143, 9455, 24535), (609, 13290, 9472, 24677), (616, 13439, 9489, 24819), (622, 13735, 9503, 24939),
  (636, 13884, 9536, 25219), (643, 14183, 9552, 25357), (656, 14482, 9582, 25612), (670, 14781, 9613, 25884),
  (683, 15233, 9641, 26134), (704, 15535, 9686, 26532), (718, 15686, 9715, 26795), (725, 15838, 9729, 26925),
  (732, 15990, 9744, 27055), (739, 16295, 9758, 27184), (753, 16601, 9785, 27440), (767, 16907, 9813, 27694),
  (781, 17214, 9839, 27946), (795, 17368, 9866, 28195), (802, 17522, 9878, 28319), (809, 17676, 9891, 28442),
  (816, 17831, 9904, 28565), (823, 18141, 9917, 28687), (837, 18451, 9942, 28930), (851, 18606, 9966, 29171),
  (858, 18918, 9978, 29291), (872, 19230, 10002, 29529), (886, 19700, 10026, 29765), (907, 20013, 10060, 30116),
  (922, 20328, 10084, 30364), (936, 20486, 10107, 30594), (944, 20802, 10119, 30724), (958, 21119, 10141, 30951),
  (972, 21436, 10163, 31176), (987, 21754, 10185, 31416), (1001, 22073, 10206, 31638), (1016, 22392, 10228, 31874),
  (1030, 22712, 10248, 32093), (1045, 23193, 10269, 32326), (1066, 23835, 10299, 32649), (1095, 24481, 10339, 33090),
  (1125, 25290, 10378, 33541), (1161, 25778, 10425, 34073), (1184, 26267, 10454, 34409), (1206, 26758, 10481, 34727),
  (1228, 27250, 10508, 35042), (1251, 27907, 10535, 35369), (1280, 28402, 10569, 35777), (1303, 29394, 10595, 36097),
  (1347, 30058, 10645, 36701), (1377, 30558, 10677, 37107), (1400, 30892, 10702, 37416), (1416, 31059, 10718, 37629),
  (1424, 31227, 10727, 37735), (1431, 31562, 10734, 37828), (1446, 31898, 10749, 38026), (1461, 32570, 10765, 38223),
  (1491, 33413, 10795, 38613), (1529, 34088, 10832, 39102), (1560, 34936, 10861, 39496), (1598, 35786, 10897, 39974),
  (1636, 36980, 10932, 40447), (1690, 37835, 10980, 41109), (1729, 38866, 11013, 41581), (1775, 39728, 11052, 42130),
  (1814, 40765, 11084, 42591), (1861, 41459, 11122, 43139), (1893, 42503, 11147, 43508), (1939, 43375, 11183, 44034),
  (1979, 44076, 11213, 44485), (2011, 45128, 11237, 44844), (2058, 46007, 11271, 45365), (2098, 47065, 11299, 45803),
  (2145, 48480, 11332, 46314), (2208, 49367, 11375, 46989), (2249, 50257, 11402, 47423), (2289, 51328, 11428, 47843),
  (2337, 52221, 11459, 48342), (2378, 53476, 11484, 48764), (2433, 54913, 11518, 49325), (2498, 56175, 11557, 49979),
  (2555, 57441, 11590, 50547), (2612, 58348, 11623, 51107), (2653, 59075, 11646, 51507), (2686, 60168, 11664, 51826),
  (2735, 61992, 11691, 52297), (2815, 63822, 11733, 53056), (2898, 65659, 11776, 53833), (2980, 67503, 11818, 54589),
  (3063, 69168, 11858, 55344), (3138, 70652, 11894, 56017), (3205, 71956, 11925, 56612), (3264, 73448, 11952, 57131),
  (3330, 74945, 11982, 57706), (3397, 76632, 12011, 58283), (3473, 78324, 12044, 58932), (3548, 80209, 12075, 59565),
  (3633, 82288, 12110, 60274), (3726, 84373, 12148, 61040), (3819, 86273, 12184, 61798), (3904, 88179, 12217, 62481),
  (3990, 90281, 12249, 63166), (4083, 92581, 12283, 63898), (4186, 94887, 12320, 64699), (4289, 97779, 12356, 65490),
  (4418, 99907, 12399, 66468), (4514, 102235, 12431, 67186), (4618, 104374, 12465, 67955), (4714, 106714, 12495, 68658),
  (4818, 109451, 12527, 69411), (4940, 111609, 12564, 70285), (5037, 114360, 12593, 70971), (5159, 116922, 12628, 71826),
  (5274, 119292, 12661, 72622), (5380, 121074, 12690, 73348), (5460, 123654, 12712, 73891), (5574, 126638, 12743, 74659),
  (5707, 129629, 12778, 75544), (5840, 132628, 12812, 76419), (5974, 135634, 12845, 77291), (6108, 138649, 12878, 78153),
  (6242, 141671, 12910, 79006), (6377, 145710, 12941, 79856), (6556, 148951, 12982, 80969), (6701, 152404, 13015, 81859),
  (6855, 155866, 13048, 82794), (7009, 159949, 13081, 83719), (7190, 163428, 13119, 84793), (7346, 166917, 13150, 85708),
  (7501, 170003, 13181, 86608), (7639, 173921, 13208, 87401), (7812, 177640, 13241, 88385), (7978, 181575, 13272, 89319),
  (8152, 185105, 13304, 90288), (8310, 189059, 13333, 91159), (8485, 192605, 13363, 92114), (8643, 196159, 13391, 92967),
  (8801, 200138, 13417, 93813), (8978, 204545, 13447, 94752), (9173, 208963, 13479, 95775), (9369, 213391, 13510, 96793),
  (9566, 218674, 13541, 97805), (9800, 223971, 13576, 98994), (10035, 228855, 13611, 100174), (10252, 234178, 13643, 101252),
  (10488, 239940, 13677, 102410), (10743, 245719, 13712, 103648), (11000, 251082, 13747, 104880), (11238, 255813, 13779, 106009),
  (11449, 260985, 13806, 107000), (11678, 265304, 13835, 108064), (11870, 270064, 13859, 108949), (12081, 275050, 13885, 109913),
  (12301, 280480, 13912, 110909), (12542, 286356, 13941, 111991), (12802, 292462, 13971, 113145), (13072, 299018, 14002, 114332),
  (13362, 305370, 14034, 115594), (13644, 311298, 14065, 116807), (13907, 318338, 14093, 117927), (14217, 324290, 14126, 119235),
  (14482, 330035, 14153, 120341), (14737, 336233, 14179, 121396), (15011, 342664, 14206, 122519), (15295, 349774, 14234, 123672),
  (15609, 357344, 14264, 124935), (15944, 365823, 14295, 126269), (16318, 373426, 14330, 127741), (16655, 381047, 14360, 129054),
  (16992, 388459, 14389, 130353), (17320, 395436, 14418, 131605), (17629, 403778, 14444, 132774), (17997, 412139, 14474, 134152),
  (18366, 420969, 14504, 135521), (18756, 429363, 14535, 136952), (19128, 436183, 14564, 138304), (19431, 443472, 14587, 139395),
  (19752, 450999, 14612, 140541), (20085, 458997, 14636, 141721), (20437, 467695, 14662, 142958), (20821, 475951, 14690, 144294),
  (21186, 484451, 14715, 145554), (21561, 493197, 14741, 146836), (21947, 502649, 14767, 148145), (22364, 512349, 14795, 149545),
  (22792, 522762, 14823, 150970), (23251, 533428, 14853, 152482), (23722, 543883, 14882, 154019), (24183, 556452, 14911, 155508),
  (24736, 566949, 14944, 157276), (25201, 577233, 14972, 158748), (25655, 587536, 14998, 160171), (26109, 597856, 15024, 161582),
  (26565, 608663, 15049, 162987), (27041, 620196, 15076, 164441), (27549, 630806, 15103, 165978), (28017, 641907, 15128, 167382),
  (28506, 652317, 15154, 168837), (28966, 664638, 15177, 170194), (29507, 676982, 15205, 171776), (30000, 686730, 15229, 173205)]

private def tinyTrial : List ℕ := [2, 3, 5, 7, 11, 13]

private def smallTest (n : ℕ) : Bool :=
  decide (2 ≤ n) && tinyTrial.all (fun p => (n == p) || !(n % p == 0))

private def primeBit (n : ℕ) : Bool :=
  if n < 174 then smallTest n else Nat.gcd n wheel == 1

/-- Product of the numbers in `(a, a + k]` flagged prime. -/
private def prodFrom (a : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => prodFrom a k * (if primeBit (a + k + 1) then a + k + 1 else 1)

/-- Lower margin: `b - k c / (16 D) < X / Q` with denominators cleared. -/
private def cond1 (b k m sn : ℕ) : Bool :=
  decide (b * 16 * 10 ^ 10 * (1024 ^ 2 * 10 ^ 20 * 8000 * 31416) <
    sn * m ^ 2 * 6931471803 ^ 2 * 10 ^ 4 * 16 * 10 ^ 10 +
      k * 6931471803 * (1024 ^ 2 * 10 ^ 20 * 8000 * 31416))

/-- Upper margin: `(kb + 1) c' / (16 D) < a + X / Q` with denominators cleared. -/
private def cond2 (a kb m sn : ℕ) : Bool :=
  decide ((kb + 1) * 6931471808 * (1024 ^ 2 * 10 ^ 20 * 8000 * 31416) <
    a * 16 * 10 ^ 10 * (1024 ^ 2 * 10 ^ 20 * 8000 * 31416) +
      sn * m ^ 2 * 6931471803 ^ 2 * 10 ^ 4 * 16 * 10 ^ 10)

private def chkAux : ℕ → ℕ → ℕ → ℕ → ℕ → List (ℕ × ℕ × ℕ × ℕ) → Bool
  | _, _, _, _, _, [] => true
  | a, P, k, m, sn, (b, kb, mb, snb) :: rest =>
      decide (a < b) && decide (b < 30276) &&
        decide (2 ^ kb ≤ (P * prodFrom a (b - a)) ^ 16) &&
        decide ((P * prodFrom a (b - a)) ^ 16 < 2 ^ (kb + 1)) && decide (2 ^ mb ≤ b ^ 1024) &&
        decide (snb ^ 2 ≤ b * 10 ^ 6) && cond1 b k m sn && cond2 a kb m sn &&
        chkAux b (P * prodFrom a (b - a)) kb mb snb rest

private def lastA : ℕ → List (ℕ × ℕ × ℕ × ℕ) → ℕ
  | a, [] => a
  | _, (b, _, _, _) :: rest => lastA b rest

private def fullCheck : Bool :=
  decide (2 ^ start.1 ≤ (prodFrom 0 599) ^ 16) && decide (2 ^ start.2.1 ≤ 599 ^ 1024) &&
    decide (start.2.2 ^ 2 ≤ 599 * 10 ^ 6) &&
    chkAux 599 (prodFrom 0 599) start.1 start.2.1 start.2.2 table &&
    decide (lastA 599 table = 30000)

set_option maxRecDepth 100000 in
private theorem fullCheck_eq : fullCheck = true := by decide +kernel

/- Primality of the flagged numbers. -/

private theorem tiny_basis : ∀ p : Fin 14, p.val.Prime → p.val ∈ tinyTrial := by
  decide +kernel

private theorem tiny_prime (p : ℕ) (hp : p ∈ tinyTrial) : p.Prime := by
  simp only [tinyTrial, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals norm_num

private theorem smallTest_iff {n : ℕ} (hn : n < 174) : smallTest n = true ↔ n.Prime := by
  unfold smallTest
  rw [Bool.and_eq_true_iff]
  constructor
  · rintro ⟨h₂, ht⟩
    have h₂' : 2 ≤ n := of_decide_eq_true h₂
    refine Nat.prime_def_le_sqrt.mpr ⟨h₂', ?_⟩
    intro m hm hms hd
    let p := m.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hpm : p ∣ m := Nat.minFac_dvd m
    have hpn := hpm.trans hd
    have hps : p ≤ n.sqrt := (Nat.le_of_dvd (by omega : 0 < m) hpm).trans hms
    have hmem : p ∈ tinyTrial := tiny_basis ⟨p, hps.trans_lt (Nat.sqrt_lt.mpr (by omega))⟩ hp
    have hpl : p < n := hps.trans_lt (Nat.sqrt_lt_self (by omega))
    have htest := List.all_eq_true.mp ht p hmem
    have hmod : n % p = 0 := Nat.mod_eq_zero_of_dvd hpn
    simp [hpl.ne', hmod] at htest
  · intro hp
    refine ⟨by simpa using hp.two_le, List.all_eq_true.mpr ?_⟩
    intro p hmem
    by_cases he : n = p
    · simp [he]
    · have hnd : ¬ p ∣ n := fun hd =>
        ((Nat.dvd_prime hp).mp hd).elim (tiny_prime p hmem).ne_one (fun h => he h.symm)
      have hmod : n % p ≠ 0 := fun h => hnd (Nat.dvd_of_mod_eq_zero h)
      simp [he, hmod]

private def wheelPrimes : List ℕ := (List.range 174).filter smallTest

set_option maxRecDepth 65536 in
private theorem wheel_eq : wheel = wheelPrimes.prod := by
  decide +kernel

private theorem prime_dvd_list {n : ℕ} (hn : n.Prime) (l : List ℕ) (h : n ∣ l.prod) :
    ∃ p ∈ l, n ∣ p := by
  induction l with
  | nil => exact (hn.not_dvd_one h).elim
  | cons p l ih =>
    rw [List.prod_cons] at h
    rcases hn.dvd_mul.mp h with h | h
    · exact ⟨p, List.mem_cons_self, h⟩
    · obtain ⟨q, hq, hqd⟩ := ih h
      exact ⟨q, List.mem_cons_of_mem p hq, hqd⟩

private theorem primeBit_iff {n : ℕ} (hn : n < 30276) : primeBit n = true ↔ n.Prime := by
  by_cases hs : n < 174
  · simpa only [primeBit, if_pos hs] using smallTest_iff hs
  · have hlarge : 174 ≤ n := by omega
    simp only [primeBit, if_neg hs, beq_iff_eq]
    constructor
    · intro hg
      refine Nat.prime_def_le_sqrt.mpr ⟨by omega, ?_⟩
      intro m hm hms hmd
      let p := m.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hpm : p ∣ m := Nat.minFac_dvd m
      have hpn : p ∣ n := hpm.trans hmd
      have hsqrt : n.sqrt < 174 := Nat.sqrt_lt.mpr (by omega)
      have hpr : p < 174 := ((Nat.le_of_dvd (by omega) hpm).trans hms).trans_lt hsqrt
      have hpW : p ∣ wheel := by
        rw [wheel_eq]
        exact List.dvd_prod (List.mem_filter.mpr ⟨List.mem_range.mpr hpr, (smallTest_iff hpr).mpr hp⟩)
      exact hp.not_dvd_one (hg ▸ Nat.dvd_gcd hpn hpW)
    · intro hp
      apply Nat.Coprime.gcd_eq_one
      apply (Nat.Prime.coprime_iff_not_dvd hp).mpr
      rw [wheel_eq]
      intro h
      obtain ⟨q, hq, hqd⟩ := prime_dvd_list hp wheelPrimes h
      have hq' := List.mem_filter.mp hq
      have hqr := List.mem_range.mp hq'.1
      have hqn := Nat.le_of_dvd ((smallTest_iff hqr).mp hq'.2).pos hqd
      omega

/- The primorial along the checkpoints. -/

private theorem primorial_succ' (n : ℕ) :
    primorial (n + 1) = primorial n * (if (n + 1).Prime then n + 1 else 1) := by
  unfold primorial
  rw [Finset.range_add_one (n := n + 1), Finset.filter_insert]
  split_ifs with h
  · rw [Finset.prod_insert (by simp), mul_comm]
  · simp

private theorem prodFrom_spec (a k : ℕ) (hk : a + k < 30276) :
    primorial (a + k) = primorial a * prodFrom a k := by
  induction k with
  | zero => simp [prodFrom]
  | succ k ih =>
    rw [← Nat.add_assoc, primorial_succ', ih (by omega), prodFrom, mul_assoc]
    by_cases hp : (a + k + 1).Prime
    · simp [hp, (primeBit_iff (by omega)).mpr hp]
    · have : primeBit (a + k + 1) ≠ true := fun h => hp ((primeBit_iff (by omega)).mp h)
      simp [hp, this]

/- One block `[a, b]` of the check, over the reals. -/

private theorem prodFrom_zero_spec (k : ℕ) (hk : k < 30276) : prodFrom 0 k = primorial k := by
  have h := prodFrom_spec 0 k (by omega)
  rw [Nat.zero_add, primorial_zero, one_mul] at h
  exact h.symm

private theorem block (a b k m sn kb : ℕ) (x : ℝ) (ha : 1 ≤ a) (hax : (a : ℝ) ≤ x)
    (hxb : x ≤ b) (hk : 2 ^ k ≤ primorial a ^ 16) (hkb : primorial b ^ 16 < 2 ^ (kb + 1))
    (hm : 2 ^ m ≤ a ^ 1024) (hsn : sn ^ 2 ≤ a * 10 ^ 6) (h1 : cond1 b k m sn = true)
    (h2 : cond2 a kb m sn = true) :
    |Chebyshev.theta x - x| < 1 / (8 * Real.pi) * (Real.sqrt x * Real.log x ^ 2) := by
  unfold cond1 at h1
  unfold cond2 at h2
  have h1' := of_decide_eq_true h1
  have h2' := of_decide_eq_true h2
  have h1r : (b : ℝ) * 16 * 10 ^ 10 * (1024 ^ 2 * 10 ^ 20 * 8000 * 31416) <
      sn * m ^ 2 * 6931471803 ^ 2 * 10 ^ 4 * 16 * 10 ^ 10 +
        k * 6931471803 * (1024 ^ 2 * 10 ^ 20 * 8000 * 31416) := by exact_mod_cast h1'
  have h2r : ((kb : ℝ) + 1) * 6931471808 * (1024 ^ 2 * 10 ^ 20 * 8000 * 31416) <
      a * 16 * 10 ^ 10 * (1024 ^ 2 * 10 ^ 20 * 8000 * 31416) +
        sn * m ^ 2 * 6931471803 ^ 2 * 10 ^ 4 * 16 * 10 ^ 10 := by exact_mod_cast h2'
  have hl2lo : (6931471803 / 10 ^ 10 : ℝ) < Real.log 2 := by
    have h := Real.log_two_gt_d9
    norm_num at h ⊢
    linarith
  have hl2hi : Real.log 2 < (6931471808 / 10 ^ 10 : ℝ) := by
    have h := Real.log_two_lt_d9
    norm_num at h ⊢
    linarith
  have hpi : Real.pi < (31416 / 10 ^ 4 : ℝ) := by
    have h := Real.pi_lt_d4
    norm_num at h ⊢
    linarith
  have hPa : (0 : ℝ) < primorial a := by exact_mod_cast primorial_pos a
  have hθa : Chebyshev.theta a = Real.log (primorial a) := by
    rw [Chebyshev.theta_eq_log_primorial, Nat.floor_natCast]
  have hθb : Chebyshev.theta b = Real.log (primorial b) := by
    rw [Chebyshev.theta_eq_log_primorial, Nat.floor_natCast]
  have hlo : (k : ℝ) * Real.log 2 ≤ 16 * Real.log (primorial a) := by
    have h := Real.log_le_log (by positivity)
      (show ((2 ^ k : ℕ) : ℝ) ≤ ((primorial a ^ 16 : ℕ) : ℝ) by exact_mod_cast hk)
    push_cast at h
    rwa [Real.log_pow, Real.log_pow] at h
  have hhi : 16 * Real.log (primorial b) < ((kb : ℝ) + 1) * Real.log 2 := by
    have h := Real.log_lt_log (by exact_mod_cast pow_pos (primorial_pos b) 16)
      (show ((primorial b ^ 16 : ℕ) : ℝ) < ((2 ^ (kb + 1) : ℕ) : ℝ) by exact_mod_cast hkb)
    push_cast at h
    rw [Real.log_pow, Real.log_pow] at h
    push_cast at h
    linarith
  have hθx_lo : Chebyshev.theta a ≤ Chebyshev.theta x := Chebyshev.theta_mono hax
  have hθx_hi : Chebyshev.theta x ≤ Chebyshev.theta b := Chebyshev.theta_mono hxb
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
  have hloga : (m : ℝ) * Real.log 2 ≤ 1024 * Real.log a := by
    have h := Real.log_le_log (by positivity)
      (show ((2 ^ m : ℕ) : ℝ) ≤ ((a ^ 1024 : ℕ) : ℝ) by exact_mod_cast hm)
    push_cast at h
    rwa [Real.log_pow, Real.log_pow] at h
  have hlogx : Real.log a ≤ Real.log x := Real.log_le_log ha0 hax
  have hlam0 : (0 : ℝ) ≤ m * (6931471803 / 10 ^ 10) / 1024 := by positivity
  have hlam : (m : ℝ) * (6931471803 / 10 ^ 10) / 1024 ≤ Real.log x := by
    have : (m : ℝ) * (6931471803 / 10 ^ 10) ≤ m * Real.log 2 :=
      mul_le_mul_of_nonneg_left hl2lo.le (Nat.cast_nonneg m)
    linarith
  have hs : (sn : ℝ) / 1000 ≤ Real.sqrt x := by
    have hsq : ((sn : ℝ) / 1000) ^ 2 ≤ a := by
      have h : ((sn ^ 2 : ℕ) : ℝ) ≤ ((a * 10 ^ 6 : ℕ) : ℝ) := by exact_mod_cast hsn
      push_cast at h
      nlinarith
    calc (sn : ℝ) / 1000 = Real.sqrt (((sn : ℝ) / 1000) ^ 2) :=
          (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt a := Real.sqrt_le_sqrt hsq
      _ ≤ Real.sqrt x := Real.sqrt_le_sqrt hax
  have hB : (sn : ℝ) / 1000 * (m * (6931471803 / 10 ^ 10) / 1024) ^ 2 / (8 * (31416 / 10 ^ 4)) ≤
      1 / (8 * Real.pi) * (Real.sqrt x * Real.log x ^ 2) := by
    have hprod : (sn : ℝ) / 1000 * (m * (6931471803 / 10 ^ 10) / 1024) ^ 2 ≤
        Real.sqrt x * Real.log x ^ 2 :=
      mul_le_mul hs (pow_le_pow_left₀ hlam0 hlam 2) (by positivity) (Real.sqrt_nonneg x)
    have hc : 1 / (8 * (31416 / 10 ^ 4) : ℝ) ≤ 1 / (8 * Real.pi) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    calc (sn : ℝ) / 1000 * (m * (6931471803 / 10 ^ 10) / 1024) ^ 2 / (8 * (31416 / 10 ^ 4))
        = 1 / (8 * (31416 / 10 ^ 4)) *
            ((sn : ℝ) / 1000 * (m * (6931471803 / 10 ^ 10) / 1024) ^ 2) := by ring
      _ ≤ 1 / (8 * Real.pi) * (Real.sqrt x * Real.log x ^ 2) :=
          mul_le_mul hc hprod (by positivity) (by positivity)
  have hQ : (0 : ℝ) < 16 * 10 ^ 10 * (1024 ^ 2 * 10 ^ 20 * 8000 * 31416) := by norm_num
  have hβ1 : (b : ℝ) - k * (6931471803 / 10 ^ 10) / 16 <
      (sn : ℝ) / 1000 * (m * (6931471803 / 10 ^ 10) / 1024) ^ 2 / (8 * (31416 / 10 ^ 4)) := by
    rw [← sub_pos]
    have e : (sn : ℝ) / 1000 * (m * (6931471803 / 10 ^ 10) / 1024) ^ 2 / (8 * (31416 / 10 ^ 4)) -
        ((b : ℝ) - k * (6931471803 / 10 ^ 10) / 16) =
        ((sn * m ^ 2 * 6931471803 ^ 2 * 10 ^ 4 * 16 * 10 ^ 10 +
          k * 6931471803 * (1024 ^ 2 * 10 ^ 20 * 8000 * 31416)) -
          b * 16 * 10 ^ 10 * (1024 ^ 2 * 10 ^ 20 * 8000 * 31416)) /
          (16 * 10 ^ 10 * (1024 ^ 2 * 10 ^ 20 * 8000 * 31416)) := by
      field_simp
      ring
    rw [e]
    apply div_pos _ hQ
    linarith
  have hβ2 : ((kb : ℝ) + 1) * (6931471808 / 10 ^ 10) / 16 - a <
      (sn : ℝ) / 1000 * (m * (6931471803 / 10 ^ 10) / 1024) ^ 2 / (8 * (31416 / 10 ^ 4)) := by
    rw [← sub_pos]
    have e : (sn : ℝ) / 1000 * (m * (6931471803 / 10 ^ 10) / 1024) ^ 2 / (8 * (31416 / 10 ^ 4)) -
        (((kb : ℝ) + 1) * (6931471808 / 10 ^ 10) / 16 - a) =
        ((a * 16 * 10 ^ 10 * (1024 ^ 2 * 10 ^ 20 * 8000 * 31416) +
          sn * m ^ 2 * 6931471803 ^ 2 * 10 ^ 4 * 16 * 10 ^ 10) -
          (kb + 1) * 6931471808 * (1024 ^ 2 * 10 ^ 20 * 8000 * 31416)) /
          (16 * 10 ^ 10 * (1024 ^ 2 * 10 ^ 20 * 8000 * 31416)) := by
      field_simp
      ring
    rw [e]
    apply div_pos _ hQ
    linarith
  have hk2 : (k : ℝ) * (6931471803 / 10 ^ 10) ≤ k * Real.log 2 :=
    mul_le_mul_of_nonneg_left hl2lo.le (Nat.cast_nonneg k)
  have hkb2 : ((kb : ℝ) + 1) * Real.log 2 ≤ ((kb : ℝ) + 1) * (6931471808 / 10 ^ 10) :=
    mul_le_mul_of_nonneg_left hl2hi.le (by positivity)
  rw [abs_lt]
  constructor
  · linarith
  · linarith

private theorem chkAux_sound (L : List (ℕ × ℕ × ℕ × ℕ)) : ∀ (a P k m sn : ℕ),
    chkAux a P k m sn L = true → 1 ≤ a → P = primorial a → 2 ^ k ≤ P ^ 16 →
    2 ^ m ≤ a ^ 1024 → sn ^ 2 ≤ a * 10 ^ 6 →
    ∀ x : ℝ, (a : ℝ) ≤ x → x ≤ lastA a L → L = [] ∨
      |Chebyshev.theta x - x| < 1 / (8 * Real.pi) * (Real.sqrt x * Real.log x ^ 2) := by
  induction L with
  | nil => intros; exact Or.inl rfl
  | cons e rest ih =>
    obtain ⟨b, kb, mb, snb⟩ := e
    intro a P k m sn hc ha1 hP hk hm hsn x hax hxl
    right
    simp only [chkAux, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨hab, hb⟩, hkb1⟩, hkb2⟩, hmb⟩, hsnb⟩, h1⟩, h2⟩, hrest⟩ := hc
    have hPb : P * prodFrom a (b - a) = primorial b := by
      rw [hP, ← prodFrom_spec a (b - a) (by omega)]
      congr 1
      omega
    rcases le_or_gt x b with hxb | hxb
    · exact block a b k m sn kb x ha1 hax hxb (hP ▸ hk) (hPb ▸ hkb2) hm hsn h1 h2
    · rcases ih b (P * prodFrom a (b - a)) kb mb snb hrest (by omega) hPb hkb1 hmb hsnb x
        hxb.le hxl with h | h
      · subst h
        simp only [lastA] at hxl
        linarith
      · exact h

end A38098Theta

theorem OMA.solution : OMA.R_OeisA38098_conjecture1_R1_H2_R1_H3_R1.H2 := by
  intro x hx1 hx2
  have hc := A38098Theta.fullCheck_eq
  simp only [A38098Theta.fullCheck, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨hk, hm⟩, hsn⟩, hrest⟩, hlast⟩ := hc
  have hP : A38098Theta.prodFrom 0 599 = primorial 599 :=
    A38098Theta.prodFrom_zero_spec 599 (by norm_num)
  rcases A38098Theta.chkAux_sound _ 599 _ _ _ _ hrest (by norm_num) hP hk hm hsn x
    (by exact_mod_cast hx1) (by rw [hlast]; exact_mod_cast hx2) with h | h
  · simp [A38098Theta.table] at h
  · exact h
