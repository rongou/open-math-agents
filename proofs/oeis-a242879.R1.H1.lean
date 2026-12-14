import OMAReductions.R_oeis_a242879_R1

/-!
Finite additive coverage by prime inverse certificates.
Reduction by @goldjoshua81-dev.
Independent certificates; Apache-2.0.
-/

open OMA.S_oeis_a242879

namespace A242879Finite

private def rows : List (ℕ × ℕ × ℕ) :=
  [(2,3,2), (3,5,2), (4,7,2), (6,13,11), (7,17,5), (10,29,3),
   (11,31,17), (13,41,19), (17,59,7), (18,61,17), (21,73,7), (31,127,41),
   (37,157,17), (40,173,13), (41,179,131), (48,223,79), (49,227,139), (52,239,23),
   (58,271,257), (60,281,89), (64,311,277), (66,317,293), (72,359,5), (73,367,181),
   (75,379,283), (85,439,31), (96,503,131), (102,557,71), (109,599,11), (119,653,439),
   (127,709,67), (136,769,311), (137,773,79), (140,809,757), (146,839,431), (160,941,347),
   (162,953,853), (179,1063,677), (189,1129,227), (206,1277,31), (215,1319,773), (232,1459,283),
   (233,1471,947), (246,1559,1033), (250,1583,19), (278,1789,547), (282,1831,461), (283,1847,1723),
   (286,1871,857), (324,2143,1303), (340,2287,787), (355,2389,1319), (365,2467,757), (386,2663,683),
   (388,2677,1373), (391,2689,2297), (406,2791,1423), (412,2837,1811), (439,3067,2557), (442,3089,1237),
   (453,3203,1301), (456,3221,1999), (466,3313,1429), (496,3541,821), (512,3671,1097), (537,3877,2267),
   (542,3917,1019), (623,4603,3709), (644,4789,409), (645,4793,431), (651,4861,1583), (653,4877,3331),
   (655,4903,1033), (665,4969,269), (693,5209,3623), (705,5323,2099), (718,5437,4339), (719,5441,1907),
   (755,5741,4973), (774,5879,2423), (786,6029,2677), (800,6133,23), (803,6163,307), (823,6323,3319),
   (851,6577,541), (861,6679,3739), (867,6719,31), (870,6761,4111), (880,6833,6701), (884,6869,1049),
   (887,6899,6829), (890,6917,443), (894,6961,4337), (896,6971,1097), (963,7583,6079), (971,7649,1607),
   (975,7687,2381), (992,7853,1987), (1004,7949,2969), (1005,7951,5807), (1007,7993,127), (1035,8243,223),
   (1072,8609,8087), (1098,8819,6803), (1121,9013,2203), (1147,9257,2857), (1192,9649,2647), (1196,9689,7607),
   (1207,9787,8741), (1209,9803,6211), (1213,9833,5107), (1228,9967,4391), (1250,10177,9257), (1252,10193,6277),
   (1291,10589,8317), (1319,10853,3209), (1322,10867,1307), (1334,10987,5197), (1345,11093,6829), (1346,11113,2287),
   (1356,11197,8117), (1365,11287,1753), (1370,11329,8443), (1376,11399,9883), (1380,11443,937), (1385,11489,10253),
   (1391,11549,7489), (1421,11839,1483), (1431,11939,8243), (1442,12041,1979), (1460,12211,12119), (1480,12401,9041),
   (1489,12479,2531), (1542,12953,12911), (1550,13007,11807), (1559,13103,353), (1568,13177,7723), (1587,13381,8263),
   (1606,13577,2477), (1615,13679,5641), (1653,14009,4051), (1690,14419,9479), (1705,14551,1741), (1707,14561,1979),
   (1727,14747,11579), (1755,15013,10847), (1757,15031,4517), (1765,15107,1301), (1766,15121,2543), (1854,15907,1021),
   (1870,16069,11867), (1893,16319,16069), (1900,16381,11027), (1902,16417,9883), (1937,16759,13999), (1942,16829,3371),
   (1949,16901,8741), (1974,17123,2663), (1992,17327,12743), (1996,17359,7001), (1999,17387,8089)]

-- A composite below 132² has a prime factor at most 131.
private def primeTest (n : ℕ) : Bool :=
  if 131 < n ∧ n < 132 ^ 2 then decide (Nat.gcd n (Nat.factorial 131) = 1)
  else decide n.Prime

private theorem primeTest_iff (n : ℕ) : primeTest n = true ↔ n.Prime := by
  unfold primeTest
  split
  · rename_i hn
    rw [decide_eq_true_eq]
    change n.Coprime (Nat.factorial 131) ↔ n.Prime
    constructor
    · intro h
      have hf := (Nat.coprime_factorial_iff (m := n) (by omega)).mp h
      by_contra hc
      have hsq := Nat.minFac_sq_le_self (n := n) (by omega) hc
      exact (Nat.not_le_of_gt hn.2) ((Nat.pow_le_pow_left (by omega : 132 ≤ n.minFac) 2).trans hsq)
    · exact fun hp ↦ hp.coprime_factorial_of_lt hn.1
  · simp only [decide_eq_true_eq]

-- Count just the new interval between successive moduli.
private def primeCount (b : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => primeCount b k + if primeTest (b + k) then 1 else 0

private theorem primeCount_spec (b k : ℕ) :
    Nat.count Nat.Prime (b + k) = Nat.count Nat.Prime b + primeCount b k := by
  induction k with
  | zero => simp [primeCount]
  | succ k ih =>
    rw [← Nat.add_assoc, Nat.count_succ, ih, primeCount, Nat.add_assoc]
    simp only [primeTest_iff]

private def verify (b c : ℕ) : List (ℕ × ℕ × ℕ) → Bool
  | [] => true
  | (m,q,r) :: rs =>
    decide (b ≤ q ∧ c + primeCount b (q-b) = m-1 ∧
      0 < m ∧ primeTest q = true ∧ primeTest r = true ∧ r < q ∧ (m*r) % q = 1) &&
    verify q (m-1) rs

private theorem rowGood {m q r : ℕ} (hq : q.Prime) (hr : r.Prime) (hrq : r < q)
    (hc : Nat.count Nat.Prime q = m-1) (hmod : (m*r) % q = 1) : G m := by
  have hpr : pr m = q := by simpa only [pr, ← hc] using Nat.nth_count hq
  refine ⟨r, hr, hpr.symm ▸ hrq, ?_⟩
  rw [hpr]
  change (m*r) % q = 1 % q
  rwa [Nat.mod_eq_of_lt hq.one_lt]

private theorem verify_sound
    (rs : List (ℕ × ℕ × ℕ))
    (b c : ℕ)
    (hc : Nat.count Nat.Prime b = c)
    (hv : verify b c rs = true) :
    ∀ x ∈ rs, 0 < x.1 ∧ G x.1 := by
  induction rs generalizing b c with
  | nil => simp
  | cons row rs ih =>
    rcases row with ⟨m,q,r⟩
    simp only [verify, Bool.and_eq_true,
      decide_eq_true_eq] at hv
    rcases hv with
      ⟨⟨hb,hcount,hm,hq,hr,hrq,hmod⟩,htail⟩
    have hcq : Nat.count Nat.Prime q = m-1 := by
      have heq : b+(q-b) = q := by omega
      simpa only [heq, hc, hcount] using primeCount_spec b (q-b)
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨hm, rowGood ((primeTest_iff q).mp hq) ((primeTest_iff r).mp hr) hrq hcq hmod⟩
    · exact ih q (m-1) hcq htail x hx

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem rows_checked : verify 0 0 rows = true := by
  decide +kernel

private def vals : List ℕ :=
  rows.map Prod.fst

private theorem vals_good {m : ℕ} (hm : m ∈ vals) :
    0 < m ∧ G m := by
  unfold vals at hm
  obtain ⟨r,hr,he⟩ := List.mem_map.mp hm
  have hh :=
    verify_sound rows 0 0 (by simp) rows_checked r hr
  simpa only [he] using hh

private def mask : List ℕ → ℕ
  | [] => 0
  | x :: xs => 2^x ||| mask xs

private theorem mask_sound (xs : List ℕ) (n : ℕ) :
    (mask xs).testBit n = true → n ∈ xs := by
  induction xs with
  | nil => simp [mask]
  | cons x xs ih =>
    simp only [mask, Nat.testBit_or, Nat.testBit_two_pow,
      Bool.or_eq_true, decide_eq_true_eq, List.mem_cons]
    intro h
    rcases h with he | ht
    · exact Or.inl he.symm
    · exact Or.inr (ih ht)

private def sumsMask : List ℕ → ℕ → ℕ
  | [], _ => 0
  | x :: xs, b => (b <<< x) ||| sumsMask xs b

private theorem sumsMask_sound
    (xs : List ℕ) (b n : ℕ) :
    (sumsMask xs b).testBit n = true →
      ∃ x ∈ xs, x ≤ n ∧ b.testBit (n-x) = true := by
  induction xs with
  | nil => simp [sumsMask]
  | cons x xs ih =>
    intro h
    simp only [sumsMask, Nat.testBit_or,
      Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨hx,hbit⟩ | ht
    · exact ⟨x, by simp, hx, hbit⟩
    · obtain ⟨y,hy,hyn,hybit⟩ := ih ht
      exact ⟨y, List.mem_cons_of_mem _ hy, hyn, hybit⟩

private def band : ℕ :=
  (2^2997-1) <<< 4

private theorem band_bit {n : ℕ}
    (hn₁ : 3 < n) (hn₂ : n ≤ 3000) :
    band.testBit n = true := by
  unfold band
  rw [Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one]
  have h1 : 4 ≤ n := by omega
  have h2 : n-4 < 2997 := by omega
  simp [h1,h2]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem cover_checked :
    (sumsMask vals (mask vals) &&& band) = band := by
  decide +kernel

private theorem finite_cover
    (n : ℕ) (hn₁ : 3 < n) (hn₂ : n ≤ 3000) :
    ∃ k : ℕ, 0 < k ∧ k < n ∧ G k ∧ G (n-k) := by
  have hb := band_bit hn₁ hn₂
  have hh :=
    congrArg (fun z : ℕ => z.testBit n) cover_checked
  have hcover :
      (sumsMask vals (mask vals)).testBit n = true := by
    simpa only [Nat.testBit_and, hb, Bool.and_true] using hh
  obtain ⟨k,hkm,hkn,hbit⟩ :=
    sumsMask_sound vals (mask vals) n hcover
  have hk := vals_good hkm
  have hnk := vals_good (mask_sound vals (n-k) hbit)
  exact ⟨k, hk.1, by omega, hk.2, hnk.2⟩

end A242879Finite

theorem OMA.solution : OMA.R_oeis_a242879_R1.H1 := by
  intro n hn₁ hn₂
  exact A242879Finite.finite_cover n hn₁ hn₂
