import OMAStatements.S_oeis_a358452

open PowerSeries Finset BigOperators

namespace OMA.OeisA358452

-- Section 1: Uniqueness and finite verification (n = 1..67)

private def q33 (n : ℕ) : ℤ := OMA.S_oeis_a358452.b n

lemma q35 : q33 0 = 1 := by
  simp [q33, OMA.S_oeis_a358452.b, Nat.not_prime_zero]

lemma q34 {n : ℕ} (hn : 1 ≤ n) : 1 ≤ q33 n ∧ q33 n ≤ n := by
  dsimp [q33, OMA.S_oeis_a358452.b]
  split_ifs <;> omega

def q123 : List Bool := [false, false, true, true, false, true, false, true, false, false, false, true, false, true, false, false, false, true, false, true, false, false, false, true, false, false, false, false, false, true, false, true, false, false, false, false, false, true, false, false, false, true, false, true, false, false, false, true, false, false, false, false, false, true, false, false, false, false, false, true, false, true, false, false, false, false, false, true, false, false, false, true, false, true, false, false, false, false, false, true, false, false, false, true, false, false, false, false, false, true, false]

def q40 : List ℤ := [1, 1, 2, 3, 1, 5, 1, 7, 1, 1, 1, 11, 1, 13, 1, 1, 1, 17, 1, 19, 1, 1, 1, 23, 1, 1, 1, 1, 1, 29, 1, 31, 1, 1, 1, 1, 1, 37, 1, 1, 1, 41, 1, 43, 1, 1, 1, 47, 1, 1, 1, 1, 1, 53, 1, 1, 1, 1, 1, 59, 1, 61, 1, 1, 1, 1, 1, 67, 1, 1, 1, 71, 1, 73, 1, 1, 1, 1, 1, 79, 1]

def q134 : List ℤ := [1, 0, 1, 1, -2, 4, -4, 6, -6, 0, 0, 10, -10, 12, -12, 0, 0, 16, -16, 18, -18, 0, 0, 22, -22, 0, 0, 0, 0, 28, -28, 30, -30, 0, 0, 0, 0, 36, -36, 0, 0, 40, -40, 42, -42, 0, 0, 46, -46, 0, 0, 0, 0, 52, -52, 0, 0, 0, 0, 58, -58, 60, -60, 0, 0, 0, 0, 66, -66, 0, 0, 70, -70, 72, -72, 0, 0, 0, 0, 78, -78]

def q36 : List ℤ := [1, 1, 2, 3, 1, 5, 1, 7, 1, 1, 1, 11, 1, 13, 1, 1, 1, 17, 1, 19, 1, 1, 1, 23, 1, 1, 1, 1, 1, 29, 1, 31, 1, 1, 1, 1, 1, 37, 1, 1, 1, 41, 1, 43, 1, 1, 1, 47, 1, 1, 1, 1, 1, 53, 1, 1, 1, 1, 1, 59, 1, 61, 1, 1, 1, 1, 1, 67]

def q47 : List ℤ := [1, 3, 4, -9, 16, -12, 36, -73, 49, -92, 397, -564, 534, -970, 2149, -3641, 5288, -8841, 16170, -24964, 38322, -70089, 122729, -190372, 302091, -522948, 894640, -1448162, 2365473, -4004657, 6676254, -10888601, 18081628, -30455140, 50481356, -82834737, 137575621, -230146332, 381696033, -630251588, 1047206544, -1743518614, 2889126657, -4784957857, 7954005364, -13220226209, 21910953266, -36325731428, 60350451862, -100230282517, 166219390931, -275754602756, 457913684733, -760111480632, 1260955068532, -2092598331218, 3474165590853, -5765915437885, 9566798148500, -15877646170129, 26356265419084, -43740873387720, 72584436399930, -120467702664665, 199950781001819, -331834957571052, 550693806674193]

def q27 : List ℤ := [1, 1, 1, -3, 3, -3, 5, -8, 5, -11, 36, -45, 41, -72, 142, -223, 311, -493, 851, -1243, 1823, -3204, 5336, -7906, 12083, -20134, 33133, -51685, 81568, -133556, 215363, -340155, 547916, -895895, 1442323, -2300704, 3718260, -6056908, 9787064, -15755664, 25541623, -41513236, 67188992, -108747449, 176755626, -287398890, 466190495, -756782031, 1231641874, -2004611690, 3259203640, -5302963073, 8639880844, -14076154933, 22926455784, -37367801482, 60950273240, -99412375920, 162149121161, -264627369001, 432069924903, -705498065548, 1152133910501, -1882307684001, 3076165861558, -5027802660336, 8219310547376]

def q94 : List ℤ := [999969, -1659590, 3754323, -5230828, 6681385, -7088788, 7764936, -6887100, 5430113, -9012037, 14956746, -14822826, 14600681, -12232001, 8300728, -13776228, 22863717, -21945685, 20422089, -15893466, 8377445, -13903550, 23075045, -16296432, 5046224, -8374920, 13899360, -23067945, 38284668, -35538964, 30981917, -21418855, 5547606, -9207034, 15280552, -25360412, 42089366, -33853420, 20184519, -33499053, 55596396, -52270051, 46749720, -35587954, 17063223, -28318821]

def q122 : List ℤ := [1000, 1660, -1000, -2660, 1340, 2979, -3319, -5000, 5702, 14235, -3937, -38744, -8600, 80729, 24102, -149226, -30471, 274016, 66020, -503241, -294120]

lemma q125 : ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30]).all
    (fun n => q123.getD n false == decide n.Prime) = true := by decide

lemma q126 : ([31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60]).all
    (fun n => q123.getD n false == decide n.Prime) = true := by decide

lemma q127 : ([61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90]).all
    (fun n => q123.getD n false == decide n.Prime) = true := by decide

lemma q124 {n : ℕ} (hn : n ≤ 90) : q123.getD n false = decide n.Prime := by
  have hall : (List.range 91).all (fun k => q123.getD k false == decide k.Prime) = true := by
    have h0 := q125
    have h1 := q126
    have h2 := q127
    rw [List.all_eq_true] at h0 h1 h2 ⊢
    intro k hk
    rw [List.mem_range] at hk
    by_cases hk1 : k ≤ 30
    · exact h0 k (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
    · by_cases hk2 : k ≤ 60
      · exact h1 k (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
      · exact h2 k (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
  rw [List.all_eq_true] at hall
  exact eq_of_beq (hall n (List.mem_range.mpr (by omega)))

lemma q41 : (List.range 81).all
    (fun n => q40.getD n 0 == (if q123.getD n false then (n : ℤ) else 1)) = true := by decide

lemma q42 {n : ℕ} (hn : n ≤ 80) : q40.getD n 0 = q33 n := by
  have h := q41
  rw [List.all_eq_true] at h
  have hk := eq_of_beq (h n (List.mem_range.mpr (by omega)))
  rw [hk, q124 (by omega)]
  dsimp [q33, OMA.S_oeis_a358452.b]
  by_cases hp : n.Prime <;> simp [hp]

lemma q37 : (List.range 68).all
    (fun n => q36.getD n 0 == (if q123.getD n false then (n : ℤ) else 1)) = true := by decide

lemma q38 {n : ℕ} (hn : n ≤ 67) : q36.getD n 0 = q33 n := by
  have h := q37
  rw [List.all_eq_true] at h
  have hk := eq_of_beq (h n (List.mem_range.mpr (by omega)))
  rw [hk, q124 (by omega)]
  dsimp [q33, OMA.S_oeis_a358452.b]
  by_cases hp : n.Prime <;> simp [hp]

lemma q135 : (List.range 81).all
    (fun n => q134.getD n 0 ==
      (if n == 0 then 1 else if n == 1 then 0 else q40.getD n 0 - q40.getD (n - 1) 0)) = true := by decide

lemma q136 : q134.length = 81 := by decide
lemma q39 : q36.length = 68 := by decide
lemma q48 : q47.length = 67 := by decide
lemma q28 : q27.length = 67 := by decide
lemma h0Approx46_len : q94.length = 46 := by decide
lemma pNumList_len : q122.length = 21 := by decide


lemma q109 (N : ℕ) (f : ℕ → ℤ) :
    ((List.range N).map f).sum = ∑ i ∈ range N, f i := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

lemma list_map_range_sum_real (N : ℕ) (f : ℕ → ℝ) :
    ((List.range N).map f).sum = ∑ i ∈ range N, f i := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

def q90 : List ℤ → List ℤ → ℤ → ℤ
  | [], _, acc => acc
  | _, [], acc => acc
  | x :: xs, y :: ys, acc => q90 xs ys (acc + x * y)

lemma q91 (xs ys : List ℤ) (acc : ℤ) :
    q90 xs ys acc = acc + ∑ i ∈ range (min xs.length ys.length), xs.getD i 0 * ys.getD i 0 := by
  induction xs generalizing ys acc with
  | nil => simp [q90]
  | cons x xs ih =>
    cases ys with
    | nil => simp [q90]
    | cons y ys =>
      simp only [q90, List.length_cons]
      rw [ih ys (acc + x * y), show min (xs.length + 1) (ys.length + 1) = min xs.length ys.length + 1 by omega,
        Finset.sum_range_succ']
      simp [List.getD]
      ring

def q88 (n d : ℕ) (acc : ℤ) : List ℤ → ℤ
  | [] => acc
  | ad :: rest => q88 n (d + 1) (if n % d == 0 then acc + (d : ℤ) * ad else acc) rest

lemma q89 (n d : ℕ) (acc : ℤ) (xs : List ℤ) :
    q88 n d acc xs =
      acc + ∑ i ∈ range xs.length, if n % (d + i) = 0 then (d + i : ℤ) * xs.getD i 0 else 0 := by
  induction xs generalizing d acc with
  | nil => simp [q88]
  | cons x xs ih =>
    simp only [q88, List.length_cons]
    rw [ih (d + 1) _, Finset.sum_range_succ']
    simp only [List.getD, List.getElem?_cons_zero, Option.getD_some, add_zero, beq_iff_eq,
      List.getElem?_cons_succ]
    have hshift : ∀ i, d + 1 + i = d + (i + 1) := fun i => by omega
    simp only [hshift]
    split_ifs <;> · push_cast; ring

def q62 (n : ℕ) : Bool :=
  let bn := q36.getD n 0
  let cn := q47.getD (n - 1) 0
  let lhs := (n : ℤ) * bn
  let rhs := cn + q90 q47 ((q36.take n).drop 1).reverse 0
  lhs == rhs

def q53 (n : ℕ) : Bool :=
  let cn := q47.getD (n - 1) 0
  let rhs := q88 n 1 0 (q27.take n)
  cn == rhs

lemma q63 : ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).all q62 = true := by decide
lemma q64 : ([11, 12, 13, 14, 15, 16, 17, 18, 19, 20]).all q62 = true := by decide
lemma q65 : ([21, 22, 23, 24, 25, 26, 27, 28, 29, 30]).all q62 = true := by decide
lemma q66 : ([31, 32, 33, 34, 35, 36, 37, 38, 39, 40]).all q62 = true := by decide
lemma q67 : ([41, 42, 43, 44, 45, 46, 47, 48, 49, 50]).all q62 = true := by decide
lemma q68 : ([51, 52, 53, 54, 55, 56, 57, 58, 59, 60]).all q62 = true := by decide
lemma q69 : ([61, 62, 63, 64, 65, 66, 67]).all q62 = true := by decide

lemma q54 : ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).all q53 = true := by decide
lemma q55 : ([11, 12, 13, 14, 15, 16, 17, 18, 19, 20]).all q53 = true := by decide
lemma q56 : ([21, 22, 23, 24, 25, 26, 27, 28, 29, 30]).all q53 = true := by decide
lemma q57 : ([31, 32, 33, 34, 35, 36, 37, 38, 39, 40]).all q53 = true := by decide
lemma q58 : ([41, 42, 43, 44, 45, 46, 47, 48, 49, 50]).all q53 = true := by decide
lemma q59 : ([51, 52, 53, 54, 55, 56, 57, 58, 59, 60]).all q53 = true := by decide
lemma q60 : ([61, 62, 63, 64, 65, 66, 67]).all q53 = true := by decide

lemma q70 {n : ℕ} (hn1 : 1 ≤ n) (hn2 : n ≤ 67) : q62 n = true := by
  have h1 := q63; have h11 := q64; have h21 := q65; have h31 := q66
  have h41 := q67; have h51 := q68; have h61 := q69
  rw [List.all_eq_true] at h1 h11 h21 h31 h41 h51 h61
  by_cases c1 : n ≤ 10
  · exact h1 n (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
  · by_cases c2 : n ≤ 20
    · exact h11 n (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
    · by_cases c3 : n ≤ 30
      · exact h21 n (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
      · by_cases c4 : n ≤ 40
        · exact h31 n (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
        · by_cases c5 : n ≤ 50
          · exact h41 n (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
          · by_cases c6 : n ≤ 60
            · exact h51 n (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
            · exact h61 n (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)

lemma q61 {n : ℕ} (hn1 : 1 ≤ n) (hn2 : n ≤ 67) : q53 n = true := by
  have h1 := q54; have h11 := q55; have h21 := q56; have h31 := q57
  have h41 := q58; have h51 := q59; have h61 := q60
  rw [List.all_eq_true] at h1 h11 h21 h31 h41 h51 h61
  by_cases c1 : n ≤ 10
  · exact h1 n (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
  · by_cases c2 : n ≤ 20
    · exact h11 n (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
    · by_cases c3 : n ≤ 30
      · exact h21 n (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
      · by_cases c4 : n ≤ 40
        · exact h31 n (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
        · by_cases c5 : n ≤ 50
          · exact h41 n (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
          · by_cases c6 : n ≤ 60
            · exact h51 n (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
            · exact h61 n (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)

lemma q138 : (List.range 65).all
    (fun i => Int.sign (q27.getD (i + 2) 0) + (-1) ^ (i + 3) == 0) = true := by decide

lemma q139 : (List.range 9).all
    (fun i => |(i + 1 : ℤ) * q27.getD i 0| ≤ 934) = true := by decide

lemma q49 {n : ℕ} (hn1 : 1 ≤ n) (hn2 : n ≤ 67) :
    (n : ℤ) * q33 n =
      q47.getD (n - 1) 0 + ∑ k ∈ Ico 1 n, q47.getD (k - 1) 0 * q33 (n - k) := by
  have hc := q70 hn1 hn2
  dsimp [q62] at hc
  have heq := eq_of_beq hc
  rw [q38 (by omega)] at heq
  rw [heq, q91]
  congr 1
  have hlen_rev : (((q36.take n).drop 1).reverse).length = n - 1 := by
    simp [q39]; omega
  have hmin : min q47.length (((q36.take n).drop 1).reverse).length = n - 1 := by
    rw [q48, hlen_rev]; omega
  rw [zero_add, hmin, Finset.sum_Ico_eq_sum_range]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  have hrev : (((q36.take n).drop 1).reverse).getD i 0 = q33 (n - (1 + i)) := by
    have hi_lt : i < (((q36.take n).drop 1).reverse).length := by rw [hlen_rev]; exact hi
    have hlen_dt : ((q36.take n).drop 1).length = n - 1 := by
      rw [List.length_drop, List.length_take, q39, min_eq_left (by omega)]
    rw [List.getD_eq_getElem _ _ hi_lt, List.getElem_reverse]
    rw [List.getElem_drop, List.getElem_take]
    have hidx : 1 + (((q36.take n).drop 1).length - 1 - i) < q36.length := by
      rw [hlen_dt, q39]; omega
    have hget : q36[1 + (((q36.take n).drop 1).length - 1 - i)]'hidx =
        q36.getD (n - (1 + i)) 0 := by
      rw [← List.getD_eq_getElem _ 0 hidx]
      congr 1
      omega
    rw [hget, q38 (by omega)]
  rw [hrev]
  simp only [add_tsub_cancel_left]

lemma q29 {n : ℕ} (hn1 : 1 ≤ n) (hn2 : n ≤ 67) :
    q47.getD (n - 1) 0 = ∑ d ∈ n.divisors, (d : ℤ) * q27.getD (d - 1) 0 := by
  have ha := q61 hn1 hn2
  dsimp [q53] at ha
  have heq := eq_of_beq ha
  rw [q89, zero_add] at heq
  rw [heq]
  have hlen : (q27.take n).length = n := by simp [q28]; omega
  rw [hlen]
  have hdvd_eq : (∑ d ∈ n.divisors, (d : ℤ) * q27.getD (d - 1) 0) =
      ∑ d ∈ Ico 1 (n + 1), if d ∣ n then (d : ℤ) * q27.getD (d - 1) 0 else 0 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext d
    simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Ico]
    constructor
    · rintro ⟨hd, hn0⟩
      have hd1 : 1 ≤ d := Nat.pos_of_ne_zero (fun h0 => by subst h0; simp_all)
      have hdn : d ≤ n := Nat.le_of_dvd (by omega) hd
      exact ⟨⟨hd1, by omega⟩, hd⟩
    · rintro ⟨⟨hd1, hdn⟩, hd⟩
      exact ⟨hd, by omega⟩
  rw [hdvd_eq, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  have hget : (q27.take n).getD i 0 = q27.getD i 0 := by
    have hi_lt : i < (q27.take n).length := by rw [hlen]; exact hi
    have hi_lt2 : i < q27.length := by rw [q28]; omega
    rw [List.getD_eq_getElem _ _ hi_lt, List.getD_eq_getElem _ _ hi_lt2, List.getElem_take]
  rw [hget]
  simp only [Nat.dvd_iff_mod_eq_zero, add_tsub_cancel_left, Nat.cast_add, Nat.cast_one]

noncomputable def q50 (a : ℕ → ℤ) (n : ℕ) : ℤ :=
  ∑ d ∈ n.divisors, (d : ℤ) * a d

lemma q93 {a : ℕ → ℤ} (ha : OMA.S_oeis_a358452.IsInvEuler a) {n : ℕ} (hn : 1 ≤ n) :
    (n : ℤ) * q33 n = q50 a n + ∑ k ∈ Ico 1 n, q50 a k * q33 (n - k) := by
  have h := ha n hn
  change (n : ℤ) * q33 n = ∑ k ∈ Icc 1 n, q50 a k * q33 (n - k) at h
  rw [h, ← Finset.Ico_insert_right hn, Finset.sum_insert Finset.right_notMem_Ico]
  simp [q35]

lemma q30 {a : ℕ → ℤ} (ha : OMA.S_oeis_a358452.IsInvEuler a) :
    ∀ n : ℕ, 1 ≤ n → n ≤ 67 → a n = q27.getD (n - 1) 0 ∧ q50 a n = q47.getD (n - 1) 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn1 hn2
    have hsum_c : ∑ k ∈ Ico 1 n, q50 a k * q33 (n - k) =
        ∑ k ∈ Ico 1 n, q47.getD (k - 1) 0 * q33 (n - k) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_Ico] at hk
      rw [(ih k hk.2 hk.1 (by omega)).2]
    have hrec1 := q93 ha hn1
    have hrec2 := q49 hn1 hn2
    have hc_eq : q50 a n = q47.getD (n - 1) 0 := by linarith
    have hsplit1 : q50 a n = (n : ℤ) * a n + ∑ d ∈ n.divisors.erase n, (d : ℤ) * a d := by
      dsimp [q50]
      rw [← Finset.add_sum_erase _ _ (Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩)]
    have hsplit2 : q47.getD (n - 1) 0 =
        (n : ℤ) * q27.getD (n - 1) 0 + ∑ d ∈ n.divisors.erase n, (d : ℤ) * q27.getD (d - 1) 0 := by
      rw [q29 hn1 hn2]
      rw [← Finset.add_sum_erase _ _ (Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩)]
    have hsum_a : ∑ d ∈ n.divisors.erase n, (d : ℤ) * a d =
        ∑ d ∈ n.divisors.erase n, (d : ℤ) * q27.getD (d - 1) 0 := by
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [Finset.mem_erase, Nat.mem_divisors] at hd
      have hd1 : 1 ≤ d := Nat.pos_of_ne_zero (fun h0 => by subst h0; simp_all)
      have hdn : d < n := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hd.2.1) hd.1
      rw [(ih d hdn hd1 (by omega)).1]
    have hmul : (n : ℤ) * a n = (n : ℤ) * q27.getD (n - 1) 0 := by linarith
    have hn0 : (n : ℤ) ≠ 0 := by positivity
    exact ⟨mul_left_cancel₀ hn0 hmul, hc_eq⟩

lemma sign_small {a : ℕ → ℤ} (ha : OMA.S_oeis_a358452.IsInvEuler a)
    {n : ℕ} (hn3 : 3 ≤ n) (hn67 : n ≤ 67) :
    Int.sign (a n) + (-1) ^ n = 0 := by
  rw [(q30 ha n (by omega) hn67).1]
  have hs := q138
  rw [List.all_eq_true] at hs
  have hk := eq_of_beq (hs (n - 3) (List.mem_range.mpr (by omega)))
  have he1 : n - 3 + 2 = n - 1 := by omega
  have he2 : n - 3 + 3 = n := by omega
  rwa [he1, he2] at hk

lemma q140 {a : ℕ → ℤ} (ha : OMA.S_oeis_a358452.IsInvEuler a)
    {n : ℕ} (hn1 : 1 ≤ n) (hn9 : n ≤ 9) :
    |(n : ℝ) * (a n : ℝ)| ≤ 934 := by
  rw [(q30 ha n hn1 (by omega)).1]
  have hs := q139
  rw [List.all_eq_true] at hs
  have hk := hs (n - 1) (List.mem_range.mpr (by omega))
  simp only [decide_eq_true_eq] at hk
  have hn_eq : ((n - 1 : ℕ) : ℤ) + 1 = (n : ℤ) := by omega
  rw [hn_eq] at hk
  have hZ : |(n : ℤ) * q27.getD (n - 1) 0| ≤ 934 := by exact_mod_cast hk
  exact_mod_cast hZ

-- Section 2: Formal Power Series Identity over Q

noncomputable def q0 : ℚ⟦X⟧ := PowerSeries.mk fun n => (q33 n : ℚ)

noncomputable def q20 : ℚ⟦X⟧ := (1 - X) * q0

noncomputable def q1 (a : ℕ → ℤ) : ℚ⟦X⟧ :=
  PowerSeries.mk fun n => if n = 0 then 0 else (q50 a n : ℚ)

noncomputable def q2 (a : ℕ → ℤ) : ℚ⟦X⟧ :=
  PowerSeries.mk fun n => if n = 0 then 0 else ((q50 a n - 1 : ℤ) : ℚ)

noncomputable def q128 (n : ℕ) : ℚ := coeff n q20

lemma q133 : q128 0 = 1 := by
  simp [q128, q20, sub_mul, q0, q35]

lemma q132 : q128 1 = 0 := by
  simp [q128, q20, sub_mul, q0, q33, OMA.S_oeis_a358452.b, Nat.not_prime_zero, Nat.not_prime_one]

lemma q83 {R : Type*} [Semiring R] (n : ℕ) (F : R⟦X⟧) :
    coeff n (X * F) = if n = 0 then 0 else coeff (n - 1) F := by
  cases n with
  | zero => simp [coeff_mul, coeff_X]
  | succ m =>
    rw [if_neg (Nat.succ_ne_zero m), coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y => coeff x X * coeff y F)]
    simp [coeff_X, Finset.sum_ite_eq']

lemma q131 {n : ℕ} (hn : 2 ≤ n) :
    q128 n = (q33 n : ℚ) - (q33 (n - 1) : ℚ) := by
  dsimp [q128, q20]
  rw [sub_mul, one_mul, map_sub, q83, if_neg (by omega)]
  simp [q0]

lemma q129 {n : ℕ} (hn : 1 ≤ n) : |(q128 n : ℝ)| ≤ (n : ℝ) := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · rw [q132]; norm_num
  · rw [q131 (by omega)]
    have h1 := q34 hn
    have h2 := q34 (by omega : 1 ≤ n - 1)
    have hbd : |((q33 n : ℚ) - (q33 (n - 1) : ℚ) : ℝ)| ≤ (n : ℝ) := by
      have hi1 : (1 : ℝ) ≤ (q33 n : ℝ) := by exact_mod_cast h1.1
      have hi2 : (q33 n : ℝ) ≤ (n : ℝ) := by exact_mod_cast h1.2
      have hj1 : (1 : ℝ) ≤ (q33 (n - 1) : ℝ) := by exact_mod_cast h2.1
      have hj2 : (q33 (n - 1) : ℝ) ≤ (n - 1 : ℕ) := by exact_mod_cast h2.2
      have hn1 : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
      rw [abs_le]
      push_cast
      constructor <;> linarith
    simpa using hbd

lemma q130 {n : ℕ} (hn : n ≤ 80) :
    q128 n = (q134.getD n 0 : ℚ) := by
  have hq := q135
  rw [List.all_eq_true] at hq
  have hk := eq_of_beq (hq n (List.mem_range.mpr (by omega)))
  rcases Nat.lt_trichotomy n 1 with hn0 | rfl | hn2
  · obtain rfl : n = 0 := by omega
    simp [q133] at hk ⊢
    rw [hk]; simp
  · simp [q132] at hk ⊢
    rw [hk]; simp
  · simp only [beq_iff_eq, show n ≠ 0 by omega, show n ≠ 1 by omega, ↓reduceIte] at hk
    rw [hk, q131 (by omega), q42 hn, q42 (by omega)]
    push_cast
    rfl

lemma q84 {R : Type*} [CommRing R] (F : R⟦X⟧) (n : ℕ) :
    coeff n (X * (d⁄dX R) F) = (n : R) * coeff n F := by
  cases n with
  | zero => simp [q83]
  | succ m =>
    rw [q83, if_neg (Nat.succ_ne_zero m), coeff_derivative]
    push_cast
    ring

lemma q26 {a : ℕ → ℤ} (ha : OMA.S_oeis_a358452.IsInvEuler a) :
    X * (d⁄dX ℚ) q0 = q1 a * q0 := by
  ext n
  rw [q84, coeff_mul]
  cases n with
  | zero => simp [q1]
  | succ m =>
    have hn : 1 ≤ m + 1 := Nat.succ_pos m
    have hrec := ha (m + 1) hn
    have hrecQ : ((m + 1 : ℕ) : ℚ) * (q33 (m + 1) : ℚ) =
        ∑ k ∈ Icc 1 (m + 1), (q50 a k : ℚ) * (q33 (m + 1 - k) : ℚ) := by
      exact_mod_cast hrec
    have hb_coeff : coeff (m + 1) q0 = (q33 (m + 1) : ℚ) := by simp [q0]
    rw [hb_coeff, hrecQ, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y => coeff x (q1 a) * coeff y q0)]
    rw [Finset.sum_range_succ']
    have hz : coeff 0 (q1 a) = 0 := by simp [q1]
    rw [hz, zero_mul, add_zero]
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    simp [q1, q0, add_comm 1 k]

lemma q119 (a : ℕ → ℤ) :
    (1 - X) * q2 a = (1 - X) * q1 a - X := by
  ext n
  rw [sub_mul, one_mul, sub_mul, one_mul, map_sub, map_sub, map_sub, q83, q83, coeff_X]
  rcases Nat.lt_trichotomy n 1 with hn0 | rfl | hn2
  · obtain rfl : n = 0 := by omega
    simp [q2, q1]
  · simp [q2, q1]
  · simp only [q2, q1, coeff_mk, if_neg (by omega : n ≠ 0),
      if_neg (by omega : n - 1 ≠ 0), if_neg (by omega : n ≠ 1)]
    push_cast
    ring

lemma q3 {a : ℕ → ℤ} (ha : OMA.S_oeis_a358452.IsInvEuler a) :
    q2 a * q20 = X * (d⁄dX ℚ) q20 := by
  have hu : IsUnit (1 - X : ℚ⟦X⟧) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp
  refine hu.mul_left_cancel ?_
  have h1 : (1 - X) * (q2 a * q20) = ((1 - X) * q2 a) * q20 := by ring
  rw [h1, q119, q20]
  have hd : (d⁄dX ℚ) ((1 - X) * q0) = (1 - X) * (d⁄dX ℚ) q0 - q0 := by
    rw [Derivation.leibniz, map_sub, derivative_one, derivative_X, zero_sub,
      smul_eq_mul, smul_eq_mul]
    ring
  rw [hd]
  calc
    ((1 - X) * q1 a - X) * ((1 - X) * q0)
        = (1 - X) * ((1 - X) * (q1 a * q0) - X * q0) := by ring
    _ = (1 - X) * ((1 - X) * (X * (d⁄dX ℚ) q0) - X * q0) := by rw [q26 ha]
    _ = (1 - X) * (X * ((1 - X) * (d⁄dX ℚ) q0 - q0)) := by ring

-- Section 3: Real root r of q17

noncomputable def q17 (x : ℝ) : ℝ := ∑' n : ℕ, (q128 n : ℝ) * x ^ n

lemma q142 {x : ℝ} (hx : |x| < 1) : Summable fun n : ℕ => (q128 n : ℝ) * x ^ n := by
  have hdom : Summable fun n : ℕ => (n : ℝ) * |x| ^ n := by
    simpa [Real.norm_eq_abs] using
      summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) (r := |x|) 1
        (by simpa [Real.norm_eq_abs] using hx)
  refine Summable.of_norm_bounded_eventually hdom ?_
  rw [Nat.cofinite_eq_atTop, Filter.eventually_atTop]
  refine ⟨1, fun n hn => ?_⟩
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  exact mul_le_mul_of_nonneg_right (q129 hn) (by positivity)

lemma q87 : ContinuousOn q17 (Set.Icc (-7 / 10 : ℝ) (7 / 10)) := by
  let u : ℕ → ℝ := fun n => if n = 0 then 1 else (n : ℝ) * (7 / 10 : ℝ) ^ n
  have hu : Summable u := by
    have h1 : Summable fun n : ℕ => (n : ℝ) * (7 / 10 : ℝ) ^ n := by
      simpa using summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1 (by norm_num)
    exact (summable_nat_add_iff 1).mp ((summable_nat_add_iff 1).mpr h1 |>.congr fun n => by
      simp [u])
  refine continuousOn_tsum (fun n => by fun_prop) hu fun n x hx => ?_
  rw [Set.mem_Icc] at hx
  have hx_abs : |x| ≤ 7 / 10 := abs_le.mpr ⟨by linarith, by linarith⟩
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  rcases eq_or_ne n 0 with rfl | hn
  · simp [u, q133]
  · simp only [u, if_neg hn]
    exact mul_le_mul (q129 (Nat.pos_of_ne_zero hn))
      (pow_le_pow_left₀ (abs_nonneg _) hx_abs n) (by positivity) (by positivity)

def q106 (p d : ℤ) : List ℤ → ℤ
  | [] => 0
  | c :: rest => c * (d ^ rest.length) + p * q106 p d rest

lemma q107 (p d : ℤ) (cs : List ℤ) :
    (q106 p d cs : ℝ) =
      ∑ i ∈ range cs.length, (cs.getD i 0 : ℝ) * (p : ℝ) ^ i * (d : ℝ) ^ (cs.length - 1 - i) := by
  induction cs with
  | nil => simp [q106]
  | cons c rest ih =>
    simp only [q106, List.length_cons]
    push_cast
    rw [ih, Finset.sum_range_succ', Finset.mul_sum]
    simp only [List.getD, List.getElem?_cons_zero, Option.getD_some, pow_zero, mul_one,
      List.getElem?_cons_succ]
    rw [add_comm (c * (d : ℝ) ^ rest.length)]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    have hsub : rest.length - (i + 1) = rest.length - 1 - i := by omega
    rw [hsub]
    ring

lemma q44 : 10000 * q106 (-60255) 100000 (q134.take 36) < -(100000 ^ 35) := by decide
lemma q43 : (100000 : ℤ) ^ 35 < 10000 * q106 (-60253) 100000 (q134.take 36) := by decide

lemma q143 {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∑' n : ℕ, (n : ℝ) * r ^ n = r / (1 - r) ^ 2 := by
  simpa [Real.norm_eq_abs, abs_of_nonneg hr0] using
    (tsum_coe_mul_geometric_of_norm_lt_one (by simpa [Real.norm_eq_abs, abs_of_nonneg hr0] using hr1))

lemma q145 {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∑' n : ℕ, (n : ℝ) ^ 2 * r ^ n = r * (1 + r) / (1 - r) ^ 3 := by
  have h0 : Summable fun n : ℕ => r ^ n := summable_geometric_of_lt_one hr0 hr1
  have h1 : Summable fun n : ℕ => (n : ℝ) * r ^ n := by
    simpa [Real.norm_eq_abs, abs_of_nonneg hr0] using
      summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1
        (by simpa [Real.norm_eq_abs, abs_of_nonneg hr0] using hr1)
  have h2 : Summable fun n : ℕ => (n : ℝ) ^ 2 * r ^ n := by
    simpa [Real.norm_eq_abs, abs_of_nonneg hr0] using
      summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 2
        (by simpa [Real.norm_eq_abs, abs_of_nonneg hr0] using hr1)
  have hshift := h2.tsum_eq_zero_add
  simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, pow_zero,
    mul_one, zero_add] at hshift
  have hexp : (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ 2 * r ^ (n + 1)) =
      fun n : ℕ => r * ((n : ℝ) ^ 2 * r ^ n) + (2 * r) * ((n : ℝ) * r ^ n) + r * r ^ n := by
    ext n; push_cast; ring
  rw [hexp, Summable.tsum_add ((h2.mul_left r).add (h1.mul_left (2 * r))) (h0.mul_left r),
    Summable.tsum_add (h2.mul_left r) (h1.mul_left (2 * r)), tsum_mul_left, tsum_mul_left, tsum_mul_left,
    q143 hr0 hr1, tsum_geometric_of_lt_one hr0 hr1] at hshift
  have h1r : (1 - r) ≠ 0 := sub_ne_zero.mpr hr1.ne'
  apply mul_left_cancel₀ h1r
  calc
    (1 - r) * ∑' n : ℕ, (n : ℝ) ^ 2 * r ^ n
        = ∑' n : ℕ, (n : ℝ) ^ 2 * r ^ n - r * ∑' n : ℕ, (n : ℝ) ^ 2 * r ^ n := by ring
    _ = (2 * r) * (r / (1 - r) ^ 2) + r * (1 - r)⁻¹ := by linarith
    _ = (1 - r) * (r * (1 + r) / (1 - r) ^ 3) := by field_simp; ring

lemma q144 {A B r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (m0 : ℕ) :
    ∑' m : ℕ, (A * (m0 + m : ℕ) + B) * r ^ (m0 + m) =
      r ^ m0 * (A * ((m0 : ℝ) / (1 - r) + r / (1 - r) ^ 2) + B / (1 - r)) := by
  have h0 : Summable fun m : ℕ => r ^ m := summable_geometric_of_lt_one hr0 hr1
  have h1 : Summable fun m : ℕ => (m : ℝ) * r ^ m := by
    simpa [Real.norm_eq_abs, abs_of_nonneg hr0] using
      summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1
        (by simpa [Real.norm_eq_abs, abs_of_nonneg hr0] using hr1)
  have hrew : (fun m : ℕ => (A * (m0 + m : ℕ) + B) * r ^ (m0 + m)) =
      fun m : ℕ => (A * (m0 : ℝ) + B) * r ^ m0 * r ^ m + (A * r ^ m0) * ((m : ℝ) * r ^ m) := by
    ext m; push_cast; rw [pow_add]; ring
  rw [hrew, Summable.tsum_add (h0.mul_left _) (h1.mul_left _), tsum_mul_left, tsum_mul_left,
    tsum_geometric_of_lt_one hr0 hr1, q143 hr0 hr1]
  have h1r : (1 - r) ≠ 0 := sub_ne_zero.mpr hr1.ne'
  field_simp
  ring

lemma q21 {x : ℝ} (hx : |x| ≤ 60255 / 100000) :
    |∑' m : ℕ, (q128 (36 + m) : ℝ) * x ^ (36 + m)| ≤ 2 / 1000000 := by
  have hr1 : (60255 / 100000 : ℝ) < 1 := by norm_num
  have h0 : (0 : ℝ) ≤ 60255 / 100000 := by norm_num
  have hdom : Summable fun m : ℕ => ((36 + m : ℕ) : ℝ) * (60255 / 100000 : ℝ) ^ (36 + m) := by
    have hs0 := summable_geometric_of_lt_one h0 hr1
    have hs1 : Summable fun m : ℕ => (m : ℝ) * (60255 / 100000 : ℝ) ^ m := by
      simpa [Real.norm_eq_abs, abs_of_nonneg h0] using
        summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) (r := (60255 / 100000 : ℝ)) 1
          (by simpa [Real.norm_eq_abs, abs_of_nonneg h0] using hr1)
    have hrew : (fun m : ℕ => ((36 + m : ℕ) : ℝ) * (60255 / 100000 : ℝ) ^ (36 + m)) =
        fun m : ℕ => (36 * (60255 / 100000 : ℝ) ^ 36) * (60255 / 100000 : ℝ) ^ m +
          (60255 / 100000 : ℝ) ^ 36 * ((m : ℝ) * (60255 / 100000 : ℝ) ^ m) := by
      ext m; push_cast; rw [pow_add]; ring
    rw [hrew]
    exact (hs0.mul_left _).add (hs1.mul_left _)
  have hsumm : Summable fun m : ℕ => (q128 (36 + m) : ℝ) * x ^ (36 + m) := by
    refine Summable.of_norm_bounded hdom fun m => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    exact mul_le_mul (q129 (by omega)) (pow_le_pow_left₀ (abs_nonneg _) hx _)
      (by positivity) (by positivity)
  have hle1 : |∑' m : ℕ, (q128 (36 + m) : ℝ) * x ^ (36 + m)| ≤
      ∑' m : ℕ, ((36 + m : ℕ) : ℝ) * (60255 / 100000 : ℝ) ^ (36 + m) := by
    calc
      |∑' m : ℕ, (q128 (36 + m) : ℝ) * x ^ (36 + m)|
          ≤ ∑' m : ℕ, |(q128 (36 + m) : ℝ) * x ^ (36 + m)| := norm_tsum_le_tsum_norm hsumm.norm
      _ ≤ ∑' m : ℕ, ((36 + m : ℕ) : ℝ) * (60255 / 100000 : ℝ) ^ (36 + m) := by
        refine hsumm.norm.tsum_le_tsum (fun m => ?_) hdom
        rw [abs_mul, abs_pow]
        exact mul_le_mul (q129 (by omega)) (pow_le_pow_left₀ (abs_nonneg _) hx _)
          (by positivity) (by positivity)
  refine hle1.trans ?_
  have hval := q144 (A := 1) (B := 0) h0 hr1 36
  simp only [one_mul, zero_div, add_zero] at hval
  rw [hval]
  norm_num

lemma q19 (p d : ℤ) (hd : (d : ℝ) ≠ 0) :
    (q106 p d (q134.take 36) : ℝ) / (d : ℝ) ^ 35 =
      ∑ n ∈ range 36, (q128 n : ℝ) * ((p : ℝ) / d) ^ n := by
  rw [q107]
  have hlen : (q134.take 36).length = 36 := by simp [q136]
  rw [hlen, Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  have hget : (q134.take 36).getD i 0 = q134.getD i 0 := by
    have h1 : i < (q134.take 36).length := by rw [hlen]; exact hi
    have h2 : i < q134.length := by rw [q136]; omega
    rw [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2, List.getElem_take]
  rw [hget]
  have hq : (q128 i : ℝ) = ((q134.getD i 0 : ℚ) : ℝ) := by
    rw [q130 (by omega)]
  rw [hq]
  push_cast
  rw [div_pow]
  have hden : (d : ℝ) ^ 35 = (d : ℝ) ^ (35 - i) * (d : ℝ) ^ i := by
    rw [← pow_add, show (35 - i : ℕ) + i = 35 by omega]
  rw [hden]
  field_simp [hd]

lemma q18 {x : ℝ} (hx : |x| < 1) :
    q17 x = (∑ n ∈ range 36, (q128 n : ℝ) * x ^ n) +
      ∑' m : ℕ, (q128 (36 + m) : ℝ) * x ^ (36 + m) := by
  dsimp [q17]
  simpa only [add_comm _ 36] using ((q142 hx).sum_add_tsum_nat_add 36).symm

lemma exists_root_Q :
    ∃ r : ℝ, r ∈ Set.Icc (-60255 / 100000 : ℝ) (-60253 / 100000) ∧ q17 r = 0 := by
  have hlo_val : q17 (-60255 / 100000) < 0 := by
    rw [q18 (by norm_num)]
    have hp := q19 (-60255) 100000 (by norm_num)
    have hq1 : ((-60255 : ℤ) : ℝ) / ((100000 : ℤ) : ℝ) = -60255 / 100000 := by norm_num
    rw [hq1] at hp
    have hb : (q106 (-60255) 100000 (q134.take 36) : ℝ) < -(100000 : ℝ) ^ 35 / 10000 := by
      have hz : 10000 * q106 (-60255) 100000 (q134.take 36) < -(100000 ^ 35) := q44
      have hr : (10000 : ℝ) * (q106 (-60255) 100000 (q134.take 36) : ℝ) < -(100000 : ℝ) ^ 35 := by
        exact_mod_cast hz
      linarith
    have hp_lt : ∑ n ∈ range 36, (q128 n : ℝ) * (-60255 / 100000 : ℝ) ^ n < -1 / 10000 := by
      rw [← hp]
      rw [div_lt_iff₀ (by positivity)]
      linarith
    have ht := (abs_le.mp (q21 (x := -60255 / 100000) (by norm_num))).2
    linarith
  have hhi_val : 0 < q17 (-60253 / 100000) := by
    rw [q18 (by norm_num)]
    have hp := q19 (-60253) 100000 (by norm_num)
    have hq2 : ((-60253 : ℤ) : ℝ) / ((100000 : ℤ) : ℝ) = -60253 / 100000 := by norm_num
    rw [hq2] at hp
    have hb : (100000 : ℝ) ^ 35 / 10000 < (q106 (-60253) 100000 (q134.take 36) : ℝ) := by
      have hz : (100000 : ℤ) ^ 35 < 10000 * q106 (-60253) 100000 (q134.take 36) := q43
      have hr : (100000 : ℝ) ^ 35 < (10000 : ℝ) * (q106 (-60253) 100000 (q134.take 36) : ℝ) := by
        exact_mod_cast hz
      linarith
    have hp_gt : (1 / 10000 : ℝ) < ∑ n ∈ range 36, (q128 n : ℝ) * (-60253 / 100000 : ℝ) ^ n := by
      rw [← hp]
      rw [lt_div_iff₀ (by positivity)]
      linarith
    have ht := (abs_le.mp (q21 (x := -60253 / 100000) (by norm_num))).1
    linarith
  have hcont : ContinuousOn q17 (Set.Icc (-60255 / 100000 : ℝ) (-60253 / 100000)) :=
    q87.mono (fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  have hivt := intermediate_value_Icc (by norm_num : (-60255 / 100000 : ℝ) ≤ -60253 / 100000) hcont
  obtain ⟨r, hr, hr0⟩ := hivt ⟨hlo_val.le, hhi_val.le⟩
  exact ⟨r, hr, hr0⟩

-- Section 4: Dividing Q by (1 - r⁻¹ X) and tail formula for h

noncomputable def q95 (r : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ range (n + 1), (q128 k : ℝ) * r⁻¹ ^ (n - k)

noncomputable def q5 (r : ℝ) : ℝ⟦X⟧ := PowerSeries.mk (q95 r)

lemma q105 (r : ℝ) : q95 r 0 = 1 := by
  simp [q95, q133]

lemma q104 (r : ℝ) (n : ℕ) :
    q95 r (n + 1) - r⁻¹ * q95 r n = (q128 (n + 1) : ℝ) := by
  dsimp [q95]
  rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, Finset.mul_sum]
  have hrew : ∑ x ∈ range (n + 1), r⁻¹ * ((q128 x : ℝ) * r⁻¹ ^ (n - x)) =
      ∑ x ∈ range (n + 1), (q128 x : ℝ) * r⁻¹ ^ (n + 1 - x) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    have he : n + 1 - k = (n - k) + 1 := by omega
    rw [he, pow_succ']
    ring
  rw [hrew]
  ring

lemma q120 (r : ℝ) :
    (1 - C r⁻¹ * X) * q5 r = PowerSeries.map (algebraMap ℚ ℝ) q20 := by
  ext n
  rw [sub_mul, one_mul, map_sub, mul_assoc, coeff_C_mul, q83, coeff_map]
  cases n with
  | zero =>
    simp only [q5, coeff_mk, q105, ↓reduceIte, mul_zero, sub_zero]
    rw [show coeff 0 q20 = 1 from q133, map_one]
  | succ m =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one, q5, coeff_mk]
    exact q104 r m

lemma q101 {r : ℝ} (hr_abs : |r| < 1) (hr0 : r ≠ 0) (hrQ : q17 r = 0) (n : ℕ) :
    q95 r n = - ∑' m : ℕ, (q128 (n + 1 + m) : ℝ) * r ^ (m + 1) := by
  have hs := q142 hr_abs
  have hsplit := hs.sum_add_tsum_nat_add (n + 1)
  have hqsum : ∑' k : ℕ, (q128 k : ℝ) * r ^ k = q17 r := rfl
  rw [hqsum, hrQ] at hsplit
  simp only [add_comm _ (n + 1)] at hsplit
  have hsum_neg : ∑ k ∈ range (n + 1), (q128 k : ℝ) * r ^ k =
      - ∑' m : ℕ, (q128 (n + 1 + m) : ℝ) * r ^ (n + 1 + m) := by linarith
  have hleft : q95 r n = r⁻¹ ^ n * ∑ k ∈ range (n + 1), (q128 k : ℝ) * r ^ k := by
    rw [q95, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    have hpow : r⁻¹ ^ n * r ^ k = r⁻¹ ^ (n - k) := by
      have hsp : r⁻¹ ^ n = r⁻¹ ^ (n - k) * r⁻¹ ^ k := by
        rw [← pow_add, show (n - k) + k = n by omega]
      rw [hsp, mul_assoc, ← mul_pow, inv_mul_cancel₀ hr0, one_pow, mul_one]
    calc
      (q128 k : ℝ) * r⁻¹ ^ (n - k) = (q128 k : ℝ) * (r⁻¹ ^ n * r ^ k) := by rw [hpow]
      _ = r⁻¹ ^ n * ((q128 k : ℝ) * r ^ k) := by ring
  rw [hleft, hsum_neg, mul_neg, ← tsum_mul_left]
  congr 1
  refine tsum_congr fun m => ?_
  have he : n + 1 + m = n + (m + 1) := by omega
  rw [he, pow_add]
  calc
    r⁻¹ ^ n * ((q128 (n + (m + 1)) : ℝ) * (r ^ n * r ^ (m + 1)))
        = (q128 (n + (m + 1)) : ℝ) * ((r⁻¹ * r) ^ n * r ^ (m + 1)) := by rw [mul_pow]; ring
    _ = (q128 (n + (m + 1)) : ℝ) * r ^ (m + 1) := by
        rw [inv_mul_cancel₀ hr0, one_pow, one_mul]

noncomputable def q22 (r : ℝ) : ℝ⟦X⟧ :=
  PowerSeries.mk fun n => if n = 0 then 0 else -(r⁻¹ ^ n)

lemma q121 (r : ℝ) :
    (1 - C r⁻¹ * X) * q22 r = -(C r⁻¹ * X) := by
  ext n
  rw [sub_mul, one_mul, map_sub, mul_assoc, coeff_C_mul, q83, map_neg, coeff_C_mul, coeff_X]
  rcases Nat.lt_trichotomy n 1 with hn0 | rfl | hn2
  · obtain rfl : n = 0 := by omega
    simp [q22]
  · simp [q22]
  · simp only [q22, coeff_mk, if_neg (by omega : n ≠ 0),
      if_neg (by omega : n - 1 ≠ 0), if_neg (by omega : n ≠ 1), mul_zero, neg_zero]
    have hsub : n = (n - 1) + 1 := by omega
    conv_lhs => lhs; rw [hsub, pow_succ']
    ring

lemma q4 {a : ℕ → ℤ} (ha : OMA.S_oeis_a358452.IsInvEuler a) (r : ℝ) :
    (PowerSeries.map (algebraMap ℚ ℝ) (q2 a) - q22 r) * q5 r =
      X * (d⁄dX ℝ) (q5 r) := by
  have hu : IsUnit (1 - C r⁻¹ * X : ℝ⟦X⟧) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp
  refine hu.mul_left_cancel ?_
  have hCQ := congrArg (PowerSeries.map (algebraMap ℚ ℝ)) (q3 ha)
  have hmap_der : PowerSeries.map (algebraMap ℚ ℝ) (X * (d⁄dX ℚ) q20) =
      X * (d⁄dX ℝ) (PowerSeries.map (algebraMap ℚ ℝ) q20) := by
    ext n
    rw [coeff_map, q84, q84, coeff_map]
    simp
  rw [map_mul, hmap_der, ← q120 r] at hCQ
  have hd : (d⁄dX ℝ) ((1 - C r⁻¹ * X) * q5 r) =
      (1 - C r⁻¹ * X) * (d⁄dX ℝ) (q5 r) - C r⁻¹ * q5 r := by
    have hd1 : (d⁄dX ℝ) (1 - C r⁻¹ * X) = -(C r⁻¹) := by
      rw [map_sub, derivative_one, zero_sub, Derivation.leibniz, derivative_C, derivative_X,
        smul_zero, add_zero, smul_eq_mul, mul_one]
    rw [Derivation.leibniz, hd1, smul_eq_mul, smul_eq_mul]
    ring
  rw [hd] at hCQ
  calc
    (1 - C r⁻¹ * X) * ((PowerSeries.map (algebraMap ℚ ℝ) (q2 a) - q22 r) * q5 r)
        = (PowerSeries.map (algebraMap ℚ ℝ) (q2 a) * ((1 - C r⁻¹ * X) * q5 r)) -
            ((1 - C r⁻¹ * X) * q22 r) * q5 r := by ring
    _ = X * ((1 - C r⁻¹ * X) * (d⁄dX ℝ) (q5 r) - C r⁻¹ * q5 r) + (C r⁻¹ * X) * q5 r := by
        rw [hCQ, q121]; ring
    _ = (1 - C r⁻¹ * X) * (X * (d⁄dX ℝ) (q5 r)) := by ring

-- Section 5: Weighted L1(R) Algebra with q23 = 66 / 100

noncomputable abbrev q23 : ℝ := 66 / 100

lemma q25 : 0 < q23 := by norm_num
lemma q24 : q23 < 1 := by norm_num

def L1 (F : ℝ⟦X⟧) : Prop := Summable fun n : ℕ => |coeff n F| * q23 ^ n

noncomputable def q111 (F : ℝ⟦X⟧) : ℝ := ∑' n : ℕ, |coeff n F| * q23 ^ n

lemma q118 (F : ℝ⟦X⟧) : 0 ≤ q111 F :=
  tsum_nonneg fun _ => by positivity

lemma q85 {F : ℝ⟦X⟧} (hF : L1 F) (n : ℕ) :
    |coeff n F| * q23 ^ n ≤ q111 F :=
  hF.le_tsum n fun _ _ => by positivity

lemma q10 {F G : ℝ⟦X⟧} (hF : L1 F) (hG : L1 G) : L1 (F + G) := by
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) (hF.add hG)
  rw [map_add]
  exact (mul_le_mul_of_nonneg_right (abs_add_le _ _) (by positivity)).trans_eq (add_mul _ _ _)

lemma normR_add_le {F G : ℝ⟦X⟧} (hF : L1 F) (hG : L1 G) :
    q111 (F + G) ≤ q111 F + q111 G := by
  dsimp [q111]
  rw [← Summable.tsum_add hF hG]
  refine (q10 hF hG).tsum_le_tsum (fun n => ?_) (hF.add hG)
  rw [map_add]
  exact (mul_le_mul_of_nonneg_right (abs_add_le _ _) (by positivity)).trans_eq (add_mul _ _ _)

lemma q141 (a b : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) (N : ℕ) :
    ∑ n ∈ range N, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, a p.1 * b p.2 ≤
      (∑ i ∈ range N, a i) * (∑ j ∈ range N, b j) := by
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  have hsig : ∑ n ∈ range N, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, a p.1 * b p.2 =
      ∑ x ∈ (range N).sigma Finset.HasAntidiagonal.antidiagonal, a x.2.1 * b x.2.2 := by
    rw [Finset.sum_sigma']
  rw [hsig]
  have hsub : ((range N).sigma Finset.HasAntidiagonal.antidiagonal).image Sigma.snd ⊆ range N ×ˢ range N := by
    intro p hp
    rw [Finset.mem_image] at hp
    obtain ⟨x, hx, rfl⟩ := hp
    rw [Finset.mem_sigma, Finset.mem_range, Finset.HasAntidiagonal.mem_antidiagonal] at hx
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
  have hmap : ∑ x ∈ (range N).sigma Finset.HasAntidiagonal.antidiagonal, a x.2.1 * b x.2.2 =
      ∑ p ∈ ((range N).sigma Finset.HasAntidiagonal.antidiagonal).image Sigma.snd, a p.1 * b p.2 := by
    refine (Finset.sum_image (f := fun p : ℕ × ℕ => a p.1 * b p.2) fun x hx y hy hxy => ?_).symm
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal] at hx hy
    cases x; cases y; dsimp at hxy hx hy; subst hxy; congr 1; omega
  rw [hmap]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => mul_nonneg (ha p.1) (hb p.2)

lemma q14 (F G : ℝ⟦X⟧) (hF : L1 F) (hG : L1 G) (N : ℕ) :
    ∑ n ∈ range N, |coeff n (F * G)| * q23 ^ n ≤ q111 F * q111 G := by
  have h1 : ∑ n ∈ range N, |coeff n (F * G)| * q23 ^ n ≤
      ∑ n ∈ range N, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
        (|coeff p.1 F| * q23 ^ p.1) * (|coeff p.2 G| * q23 ^ p.2) := by
    refine Finset.sum_le_sum fun n _ => ?_
    rw [coeff_mul]
    calc
      |∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, coeff p.1 F * coeff p.2 G| * q23 ^ n
          ≤ (∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, |coeff p.1 F * coeff p.2 G|) * q23 ^ n :=
            mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, |coeff p.1 F| * |coeff p.2 G| * q23 ^ n := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun p _ => by rw [abs_mul]
      _ = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
            (|coeff p.1 F| * q23 ^ p.1) * (|coeff p.2 G| * q23 ^ p.2) := by
            refine Finset.sum_congr rfl fun p hp => ?_
            rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
            rw [← hp, pow_add]
            ring
  have h2 := q141 (fun i => |coeff i F| * q23 ^ i) (fun j => |coeff j G| * q23 ^ j)
    (fun _ => by positivity) (fun _ => by positivity) N
  refine h1.trans (h2.trans ?_)
  exact mul_le_mul (hF.sum_le_tsum (range N) fun _ _ => by positivity)
    (hG.sum_le_tsum (range N) fun _ _ => by positivity)
    (Finset.sum_nonneg fun _ _ => by positivity) (q118 F)

lemma q12 {F G : ℝ⟦X⟧} (hF : L1 F) (hG : L1 G) : L1 (F * G) :=
  summable_of_sum_range_le (fun _ => by positivity) (q14 F G hF hG)

lemma q117 {F G : ℝ⟦X⟧} (hF : L1 F) (hG : L1 G) :
    q111 (F * G) ≤ q111 F * q111 G :=
  (q12 hF hG).tsum_le_of_sum_range_le (q14 F G hF hG)

lemma q13 {F : ℝ⟦X⟧} (hF : L1 F) (k : ℕ) : L1 (F ^ k) ∧ q111 (F ^ k) ≤ q111 F ^ k := by
  induction k with
  | zero =>
    rw [pow_zero]
    constructor
    · refine (summable_nat_add_iff 1).mp ?_
      have h0 : (fun n : ℕ => |coeff (n + 1) (1 : ℝ⟦X⟧)| * q23 ^ (n + 1)) = 0 := by
        ext n; simp [PowerSeries.coeff_one]
      rw [h0]
      exact summable_zero
    · have ht : q111 (1 : ℝ⟦X⟧) = 1 := by
        dsimp [q111]
        rw [tsum_eq_single 0]
        · simp
        · intro n hn; simp [PowerSeries.coeff_one, hn]
      exact ht.le
  | succ k ih =>
    rw [pow_succ]
    exact ⟨q12 ih.1 hF, (q117 ih.1 hF).trans (mul_le_mul_of_nonneg_right ih.2 (q118 F))⟩

lemma q86 {E : ℝ⟦X⟧} (hE0 : constantCoeff E = 0) :
    ∀ k n : ℕ, n < k → coeff n (E ^ k) = 0 := by
  intro k
  induction k with
  | zero => intro n hn; omega
  | succ k ih =>
    intro n hn
    rw [pow_succ', coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    by_cases hp1 : p.1 = 0
    · rw [hp1, coeff_zero_eq_constantCoeff_apply, hE0, zero_mul]
    · rw [ih p.2 (by omega), mul_zero]

lemma q11 {E : ℝ⟦X⟧} (hE0 : constantCoeff E = 0) (hE : L1 E)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hnorm : q111 E ≤ θ) :
    ∃ U : ℝ⟦X⟧, (1 - E) * U = 1 ∧ L1 U ∧ q111 U ≤ (1 - θ)⁻¹ := by
  have hu : IsUnit (1 - E) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, map_sub, map_one, hE0, sub_zero]
    exact isUnit_one
  refine ⟨hu.unit⁻¹.val, ?_, ?_⟩
  · exact hu.unit.mul_inv
  have hUE : (1 - E) * hu.unit⁻¹.val = 1 := hu.unit.mul_inv
  have hstep : ∀ N : ℕ, hu.unit⁻¹.val = (∑ k ∈ range N, E ^ k) + E ^ N * hu.unit⁻¹.val := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, pow_succ]
      have h1 : E ^ N * hu.unit⁻¹.val = E ^ N + E ^ N * (E * hu.unit⁻¹.val) := by
        have hU : hu.unit⁻¹.val = 1 + E * hu.unit⁻¹.val := by
          calc hu.unit⁻¹.val = (1 - E) * hu.unit⁻¹.val + E * hu.unit⁻¹.val := by ring
            _ = 1 + E * hu.unit⁻¹.val := by rw [hUE]
        calc E ^ N * hu.unit⁻¹.val = E ^ N * (1 + E * hu.unit⁻¹.val) := by conv_lhs => rw [hU]
          _ = E ^ N + E ^ N * (E * hu.unit⁻¹.val) := by ring
      calc hu.unit⁻¹.val = (∑ k ∈ range N, E ^ k) + E ^ N * hu.unit⁻¹.val := ih
        _ = (∑ k ∈ range N, E ^ k) + (E ^ N + E ^ N * (E * hu.unit⁻¹.val)) := by rw [h1]
        _ = (∑ k ∈ range N, E ^ k) + E ^ N + E ^ N * E * hu.unit⁻¹.val := by ring
  have hsum_bd : ∀ N : ℕ, ∑ n ∈ range N, |coeff n (hu.unit⁻¹.val)| * q23 ^ n ≤ (1 - θ)⁻¹ := by
    intro N
    have hcoeff : ∀ n < N, coeff n (hu.unit⁻¹.val) = ∑ k ∈ range N, coeff n (E ^ k) := by
      intro n hn
      have hs := congrArg (coeff n) (hstep N)
      rw [map_add, map_sum, coeff_mul] at hs
      have hrem : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, coeff p.1 (E ^ N) * coeff p.2 (hu.unit⁻¹.val) = 0 := by
        refine Finset.sum_eq_zero fun p hp => ?_
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
        rw [q86 hE0 N p.1 (by omega), zero_mul]
      rw [hrem, add_zero] at hs
      exact hs
    calc
      ∑ n ∈ range N, |coeff n (hu.unit⁻¹.val)| * q23 ^ n
          = ∑ n ∈ range N, |∑ k ∈ range N, coeff n (E ^ k)| * q23 ^ n := by
              refine Finset.sum_congr rfl fun n hn => ?_
              rw [hcoeff n (Finset.mem_range.mp hn)]
      _ ≤ ∑ n ∈ range N, ∑ k ∈ range N, |coeff n (E ^ k)| * q23 ^ n := by
            refine Finset.sum_le_sum fun n _ => ?_
            calc |∑ k ∈ range N, coeff n (E ^ k)| * q23 ^ n
                ≤ (∑ k ∈ range N, |coeff n (E ^ k)|) * q23 ^ n :=
                  mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by positivity)
              _ = ∑ k ∈ range N, |coeff n (E ^ k)| * q23 ^ n := Finset.sum_mul _ _ _
      _ = ∑ k ∈ range N, ∑ n ∈ range N, |coeff n (E ^ k)| * q23 ^ n := Finset.sum_comm
      _ ≤ ∑ k ∈ range N, q111 (E ^ k) := by
            refine Finset.sum_le_sum fun k _ => ?_
            exact (q13 hE k).1.sum_le_tsum (range N) fun _ _ => by positivity
      _ ≤ ∑ k ∈ range N, θ ^ k := by
            refine Finset.sum_le_sum fun k _ => ?_
            exact (q13 hE k).2.trans (pow_le_pow_left₀ (q118 E) hnorm k)
      _ ≤ (1 - θ)⁻¹ := by
            rw [← tsum_geometric_of_lt_one hθ0 hθ1]
            exact (summable_geometric_of_lt_one hθ0 hθ1).sum_le_tsum (range N) fun _ _ => by positivity
  have hL1U : L1 (hu.unit⁻¹.val) :=
    summable_of_sum_range_le (fun _ => by positivity) hsum_bd
  exact ⟨hL1U, hL1U.tsum_le_of_sum_range_le hsum_bd⟩

-- Section 6: Concrete Numerical Bounds

noncomputable def q15 (k : ℕ) : ℝ := (q122.getD k 0 : ℝ) / 1000

noncomputable def q16 : ℝ⟦X⟧ := ∑ k ∈ range 21, C (q15 k) * X ^ k

lemma q82 (n : ℕ) :
    coeff n q16 = if n < 21 then q15 n else 0 := by
  dsimp [q16]
  rw [map_sum]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp

lemma q8 : L1 q16 := by
  refine (summable_nat_add_iff 21).mp ?_
  have h0 : (fun n : ℕ => |coeff (n + 21) q16| * q23 ^ (n + 21)) = 0 := by
    ext n; rw [q82, if_neg (by omega)]; simp
  rw [h0]; exact summable_zero

lemma q114 :
    ((List.range 21).map fun k => |q122.getD k 0| * 33 ^ k * 50 ^ (20 - k)).sum ≤
      684 * 10 * 50 ^ 20 := by decide

lemma q115 : q111 q16 ≤ 684 / 100 := by
  dsimp [q111]
  rw [← (q8).sum_add_tsum_nat_add 21]
  have htail : ∑' n : ℕ, |coeff (n + 21) q16| * q23 ^ (n + 21) = 0 := by
    have hz : ∀ n : ℕ, |coeff (n + 21) q16| * q23 ^ (n + 21) = 0 := fun n => by
      rw [q82, if_neg (by omega)]; simp
    simp [hz]
  rw [htail, add_zero]
  have hrew : ∑ n ∈ range 21, |coeff n q16| * q23 ^ n =
      (((List.range 21).map fun k => |q122.getD k 0| * 33 ^ k * 50 ^ (20 - k)).sum : ℝ) /
        (1000 * (50 : ℝ) ^ 20) := by
    rw [q109]; push_cast; rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    rw [q82, if_pos hk, q15, abs_div]
    have h66 : q23 = 33 / 50 := by norm_num
    rw [h66, div_pow, abs_of_pos (by positivity : (0 : ℝ) < 1000)]
    have he20 : (50 : ℝ) ^ k * (50 : ℝ) ^ (20 - k) = (50 : ℝ) ^ 20 := by
      rw [← pow_add, show k + (20 - k) = 20 by omega]
    rw [← he20]
    field_simp
  rw [hrew, div_le_iff₀ (by positivity)]
  have hc : ((((List.range 21).map fun k => |q122.getD k 0| * 33 ^ k * 50 ^ (20 - k)).sum : ℤ) : ℝ) ≤
      ((684 * 10 * 50 ^ 20 : ℤ) : ℝ) := by exact_mod_cast q114
  refine hc.trans ?_
  norm_num

noncomputable def A_h : ℝ := (60255 / 100000 : ℝ) / (1 - 60255 / 100000)
noncomputable def B_h : ℝ := (60255 / 100000 : ℝ) / (1 - 60255 / 100000) ^ 2

lemma q96 {r : ℝ} (hr : r ∈ Set.Icc (-60255 / 100000 : ℝ) (-60253 / 100000))
    (hrQ : q17 r = 0) (m : ℕ) :
    |q95 r m| ≤ A_h * m + B_h := by
  have hr_abs : |r| ≤ 60255 / 100000 := abs_le.mpr ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hr0 : r ≠ 0 := by linarith [hr.2]
  have hr1 : |r| < 1 := by linarith
  rw [q101 hr1 hr0 hrQ m, abs_neg]
  have hup0 : (0 : ℝ) ≤ 60255 / 100000 := by norm_num
  have hup1 : (60255 / 100000 : ℝ) < 1 := by norm_num
  have hdom : Summable fun j : ℕ => ((m + 1 + j : ℕ) : ℝ) * (60255 / 100000 : ℝ) ^ (j + 1) := by
    have h0 := summable_geometric_of_lt_one hup0 hup1
    have h1 : Summable fun j : ℕ => (j : ℝ) * (60255 / 100000 : ℝ) ^ j := by
      simpa using summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1 (by simpa [abs_of_nonneg hup0] using hup1)
    have hrew : (fun j : ℕ => ((m + 1 + j : ℕ) : ℝ) * (60255 / 100000 : ℝ) ^ (j + 1)) =
        fun (j : ℕ) => ((m + 1 : ℕ) : ℝ) * (60255 / 100000 : ℝ) * (60255 / 100000 : ℝ) ^ j +
          (60255 / 100000 : ℝ) * ((j : ℝ) * (60255 / 100000 : ℝ) ^ j) := by
      ext j; push_cast; rw [pow_succ]; ring
    rw [hrew]
    exact (h0.mul_left _).add (h1.mul_left _)
  have hsumm : Summable fun j : ℕ => (q128 (m + 1 + j) : ℝ) * r ^ (j + 1) := by
    refine Summable.of_norm_bounded hdom fun j => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    exact mul_le_mul (q129 (by omega)) (pow_le_pow_left₀ (abs_nonneg _) hr_abs _)
      (by positivity) (by positivity)
  have hle : |∑' j : ℕ, (q128 (m + 1 + j) : ℝ) * r ^ (j + 1)| ≤
      ∑' j : ℕ, ((m + 1 + j : ℕ) : ℝ) * (60255 / 100000 : ℝ) ^ (j + 1) := by
    calc
      |∑' j : ℕ, (q128 (m + 1 + j) : ℝ) * r ^ (j + 1)|
          ≤ ∑' j : ℕ, |(q128 (m + 1 + j) : ℝ) * r ^ (j + 1)| := norm_tsum_le_tsum_norm hsumm.norm
      _ ≤ ∑' j : ℕ, ((m + 1 + j : ℕ) : ℝ) * (60255 / 100000 : ℝ) ^ (j + 1) := by
        refine hsumm.norm.tsum_le_tsum (fun j => ?_) hdom
        simp only [abs_mul, abs_pow]
        exact mul_le_mul (q129 (by omega)) (pow_le_pow_left₀ (abs_nonneg _) hr_abs _)
          (by positivity) (by positivity)
  refine hle.trans_eq ?_
  have h0 := summable_geometric_of_lt_one hup0 hup1
  have h1 : Summable fun j : ℕ => (j : ℝ) * (60255 / 100000 : ℝ) ^ j := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1 (by simpa [abs_of_nonneg hup0] using hup1)
  have hrew : (fun j : ℕ => ((m + 1 + j : ℕ) : ℝ) * (60255 / 100000 : ℝ) ^ (j + 1)) =
      fun (j : ℕ) => ((m + 1 : ℕ) : ℝ) * (60255 / 100000 : ℝ) * (60255 / 100000 : ℝ) ^ j +
        (60255 / 100000 : ℝ) * ((j : ℝ) * (60255 / 100000 : ℝ) ^ j) := by
    ext j; push_cast; rw [pow_succ]; ring
  rw [hrew, Summable.tsum_add (h0.mul_left _) (h1.mul_left _), tsum_mul_left, tsum_mul_left,
    tsum_geometric_of_lt_one hup0 hup1, q143 hup0 hup1]
  dsimp [A_h, B_h]
  push_cast
  field_simp
  ring

lemma q31 {a b u : ℝ} (ha : |a| ≤ u) (hb : |b| ≤ u) (k : ℕ) :
    |a ^ k - b ^ k| ≤ |a - b| * (k : ℝ) * u ^ (k - 1) := by
  have hu : 0 ≤ u := (abs_nonneg a).trans ha
  cases k with
  | zero => simp
  | succ k =>
    have hpow_diff : a ^ (k + 1) - b ^ (k + 1) = (a - b) * ∑ i ∈ range (k + 1), a ^ i * b ^ (k - i) := by
      clear ha hb
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one]
        have hsum_step : ∑ i ∈ range (k + 1), a ^ i * b ^ (k + 1 - i) =
            b * ∑ i ∈ range (k + 1), a ^ i * b ^ (k - i) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [Finset.mem_range] at hi
          have he : k + 1 - i = (k - i) + 1 := by omega
          rw [he, pow_succ']; ring
        rw [mul_add, hsum_step, ← mul_assoc, mul_comm (a - b) b, mul_assoc, ← ih]
        ring
    rw [hpow_diff]
    calc
      |(a - b) * ∑ i ∈ range (k + 1), a ^ i * b ^ (k - i)|
          = |a - b| * |∑ i ∈ range (k + 1), a ^ i * b ^ (k - i)| := abs_mul _ _
      _ ≤ |a - b| * ∑ i ∈ range (k + 1), |a ^ i * b ^ (k - i)| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _)
      _ ≤ |a - b| * ∑ _i ∈ range (k + 1), u ^ k := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi => ?_) (abs_nonneg _)
            rw [Finset.mem_range] at hi
            rw [abs_mul, abs_pow, abs_pow]
            calc |a| ^ i * |b| ^ (k - i) ≤ u ^ i * u ^ (k - i) :=
                  mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) ha i)
                    (pow_le_pow_left₀ (abs_nonneg _) hb (k - i)) (by positivity) (by positivity)
              _ = u ^ (i + (k - i)) := (pow_add u i (k - i)).symm
              _ = u ^ k := by congr 1; omega
      _ = |a - b| * ((k + 1 : ℕ) : ℝ) * u ^ (k + 1 - 1) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            simp [mul_assoc]

def q81 (m : ℕ) : Bool :=
  let cs := (q134.drop (m + 1)).take 25
  let h0num := -((-30127) * q106 (-30127) 50000 cs)
  let ha := q94.getD m 0
  let diff := |h0num * 1000000 - ha * (50000 ^ 25)|
  diff ≤ 50000 ^ 25

lemma q71 : (List.range 5).all (fun i => q81 i) = true := by decide
lemma q79 : (List.range 5).all (fun i => q81 (5 + i)) = true := by decide
lemma q72 : (List.range 5).all (fun i => q81 (10 + i)) = true := by decide
lemma q73 : (List.range 5).all (fun i => q81 (15 + i)) = true := by decide
lemma q74 : (List.range 5).all (fun i => q81 (20 + i)) = true := by decide
lemma q75 : (List.range 5).all (fun i => q81 (25 + i)) = true := by decide
lemma q76 : (List.range 5).all (fun i => q81 (30 + i)) = true := by decide
lemma q77 : (List.range 5).all (fun i => q81 (35 + i)) = true := by decide
lemma q78 : (List.range 6).all (fun i => q81 (40 + i)) = true := by decide

lemma q80 {m : ℕ} (hm : m ≤ 45) : q81 m = true := by
  have h0 := q71; have h5 := q79; have h10 := q72; have h15 := q73
  have h20 := q74; have h25 := q75; have h30 := q76; have h35 := q77
  have h40 := q78
  rw [List.all_eq_true] at h0 h5 h10 h15 h20 h25 h30 h35 h40
  by_cases c0 : m ≤ 4
  · exact h0 m (List.mem_range.mpr (by omega))
  · by_cases c5 : m ≤ 9
    · simpa [show 5 + (m - 5) = m by omega] using h5 (m - 5) (List.mem_range.mpr (by omega))
    · by_cases c10 : m ≤ 14
      · simpa [show 10 + (m - 10) = m by omega] using h10 (m - 10) (List.mem_range.mpr (by omega))
      · by_cases c15 : m ≤ 19
        · simpa [show 15 + (m - 15) = m by omega] using h15 (m - 15) (List.mem_range.mpr (by omega))
        · by_cases c20 : m ≤ 24
          · simpa [show 20 + (m - 20) = m by omega] using h20 (m - 20) (List.mem_range.mpr (by omega))
          · by_cases c25 : m ≤ 29
            · simpa [show 25 + (m - 25) = m by omega] using h25 (m - 25) (List.mem_range.mpr (by omega))
            · by_cases c30 : m ≤ 34
              · simpa [show 30 + (m - 30) = m by omega] using h30 (m - 30) (List.mem_range.mpr (by omega))
              · by_cases c35 : m ≤ 39
                · simpa [show 35 + (m - 35) = m by omega] using h35 (m - 35) (List.mem_range.mpr (by omega))
                · simpa [show 40 + (m - 40) = m by omega] using h40 (m - 40) (List.mem_range.mpr (by omega))


lemma q102 :
    (1 / 100000 : ℝ) * ∑' j : ℕ, ((45 + (j + 1) : ℕ) : ℝ) * (j + 1 : ℝ) * (60255 / 100000 : ℝ) ^ j ≤
      311 / 100000 := by
  have hup0 : (0 : ℝ) ≤ 60255 / 100000 := by norm_num
  have hup1 : (60255 / 100000 : ℝ) < 1 := by norm_num
  have hs0 := summable_geometric_of_lt_one hup0 hup1
  have hs1 : Summable fun j : ℕ => (j : ℝ) * (60255 / 100000 : ℝ) ^ j := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1 (by simpa [abs_of_nonneg hup0] using hup1)
  have hs2 : Summable fun j : ℕ => (j : ℝ) ^ 2 * (60255 / 100000 : ℝ) ^ j := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 2 (by simpa [abs_of_nonneg hup0] using hup1)
  have hrew : (fun j : ℕ => ((45 + (j + 1) : ℕ) : ℝ) * (j + 1 : ℝ) * (60255 / 100000 : ℝ) ^ j) =
      fun (j : ℕ) => 46 * (60255 / 100000 : ℝ) ^ j + 47 * ((j : ℝ) * (60255 / 100000 : ℝ) ^ j) +
        ((j : ℝ) ^ 2 * (60255 / 100000 : ℝ) ^ j) := by
    ext j; push_cast; ring
  rw [hrew, Summable.tsum_add ((hs0.mul_left 46).add (hs1.mul_left 47)) hs2,
    Summable.tsum_add (hs0.mul_left 46) (hs1.mul_left 47), tsum_mul_left, tsum_mul_left,
    tsum_geometric_of_lt_one hup0 hup1, q143 hup0 hup1, q145 hup0 hup1]
  norm_num

lemma q103 :
    ∑' j : ℕ, ((71 + j : ℕ) : ℝ) * (60255 / 100000 : ℝ) ^ (26 + j) ≤ 38 / 100000 := by
  have hup0 : (0 : ℝ) ≤ 60255 / 100000 := by norm_num
  have hup1 : (60255 / 100000 : ℝ) < 1 := by norm_num
  have hrew : (fun j : ℕ => ((71 + j : ℕ) : ℝ) * (60255 / 100000 : ℝ) ^ (26 + j)) =
      fun j => (1 * (26 + j : ℕ) + 45 : ℝ) * (60255 / 100000 : ℝ) ^ (26 + j) := by
    ext j; push_cast; ring
  have h26 := q144 (A := 1) (B := 45) hup0 hup1 26
  simp only [Nat.cast_ofNat] at h26
  rw [hrew, h26]
  norm_num

lemma q32 (N_h A_m : ℤ)
    (h : |N_h * 1000000 - A_m * 50000 ^ 25| ≤ 50000 ^ 25) :
    |(N_h : ℝ) / (50000 : ℝ) ^ 25 - (A_m : ℝ) / 1000000| ≤ 1 / 1000000 := by
  have hz : |(N_h : ℝ) * 1000000 - (A_m : ℝ) * (50000 : ℝ) ^ 25| ≤ (50000 : ℝ) ^ 25 := by
    exact_mod_cast h
  have hdiff : ((N_h : ℝ) / (50000 : ℝ) ^ 25) - (A_m : ℝ) / 1000000 =
      ((N_h : ℝ) * 1000000 - (A_m : ℝ) * (50000 : ℝ) ^ 25) / ((50000 : ℝ) ^ 25 * 1000000) := by
    field_simp
  rw [hdiff, abs_div, abs_of_pos (by positivity : 0 < (50000 : ℝ) ^ 25 * 1000000),
    div_le_iff₀ (by positivity)]
  calc
    |(N_h : ℝ) * 1000000 - (A_m : ℝ) * (50000 : ℝ) ^ 25| ≤ (50000 : ℝ) ^ 25 := hz
    _ = (1 / 1000000 : ℝ) * ((50000 : ℝ) ^ 25 * 1000000) := by ring

lemma q98 {m : ℕ} (hm : m ≤ 45) :
    |(- ∑ j ∈ range 25, (q128 (m + 1 + j) : ℝ) * (-30127 / 50000 : ℝ) ^ (j + 1)) -
      (q94.getD m 0 : ℝ) / 1000000| ≤ 1 / 1000000 := by
  have hchk := q80 hm
  dsimp [q81] at hchk
  simp only [decide_eq_true_eq] at hchk
  have hlen : ((q134.drop (m + 1)).take 25).length = 25 := by
    simp [q136]; omega
  have hh0_eq : (- ∑ j ∈ range 25, (q128 (m + 1 + j) : ℝ) * (-30127 / 50000 : ℝ) ^ (j + 1)) =
      ((-((-30127) * q106 (-30127) 50000 ((q134.drop (m + 1)).take 25)) : ℤ) : ℝ) / (50000 : ℝ) ^ 25 := by
    rw [show (-30127 / 50000 : ℝ) = (-30127 : ℝ) / 50000 by ring]
    push_cast
    rw [q107, hlen]
    push_cast
    have hrw_neg : ∀ S : ℝ, (-((-30127 : ℝ) * S)) / (50000 : ℝ) ^ 25 =
        -(((-30127 : ℝ) * S) / (50000 : ℝ) ^ 25) := fun S => by ring
    rw [hrw_neg, neg_inj, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    have hget : ((q134.drop (m + 1)).take 25).getD j 0 = q134.getD (m + 1 + j) 0 := by
      have h1 : j < ((q134.drop (m + 1)).take 25).length := by rw [hlen]; exact hj
      have h2 : m + 1 + j < q134.length := by rw [q136]; omega
      rw [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2, List.getElem_take, List.getElem_drop]
    rw [hget]
    have hq : (q128 (m + 1 + j) : ℝ) = (q134.getD (m + 1 + j) 0 : ℝ) := by
      rw [q130 (by omega)]; rfl
    rw [hq, div_pow, pow_succ']
    have he : (25 - 1 - j : ℕ) + (j + 1) = 25 := by omega
    rw [← he, pow_add]
    field_simp
    ring
  rw [hh0_eq]
  exact q32 _ _ hchk

lemma q99 {r : ℝ} (hr : r ∈ Set.Icc (-60255 / 100000 : ℝ) (-60253 / 100000))
    {m : ℕ} (hm : m ≤ 45) :
    |∑ j ∈ range 25, (q128 (m + 1 + j) : ℝ) * r ^ (j + 1) -
      ∑ j ∈ range 25, (q128 (m + 1 + j) : ℝ) * (-30127 / 50000 : ℝ) ^ (j + 1)| ≤ 311 / 100000 := by
  have hr_abs : |r| ≤ 60255 / 100000 := abs_le.mpr ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hr0_abs : |(-30127 / 50000 : ℝ)| ≤ 60255 / 100000 := by norm_num
  have hdr : |r - (-30127 / 50000 : ℝ)| ≤ 1 / 100000 := by
    rw [abs_le]; constructor <;> linarith [hr.1, hr.2]
  have hup0 : (0 : ℝ) ≤ 60255 / 100000 := by norm_num
  have hup1 : (60255 / 100000 : ℝ) < 1 := by norm_num
  have hB1 : |∑ j ∈ range 25, (q128 (m + 1 + j) : ℝ) * r ^ (j + 1) -
      ∑ j ∈ range 25, (q128 (m + 1 + j) : ℝ) * (-30127 / 50000 : ℝ) ^ (j + 1)| ≤
      (1 / 100000 : ℝ) * ∑' j : ℕ, ((45 + (j + 1) : ℕ) : ℝ) * (j + 1 : ℝ) * (60255 / 100000 : ℝ) ^ j := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hsum_term : ∑ j ∈ range 25, |(q128 (m + 1 + j) : ℝ) * r ^ (j + 1) -
        (q128 (m + 1 + j) : ℝ) * (-30127 / 50000 : ℝ) ^ (j + 1)| ≤
        ∑ j ∈ range 25, (1 / 100000 : ℝ) * (((45 + (j + 1) : ℕ) : ℝ) * (j + 1 : ℝ) * (60255 / 100000 : ℝ) ^ j) := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [← mul_sub, abs_mul]
      have hq : |(q128 (m + 1 + j) : ℝ)| ≤ (45 + (j + 1) : ℕ) := by
        refine (q129 (by omega)).trans ?_
        exact_mod_cast (by omega : m + 1 + j ≤ 45 + (j + 1))
      have hp := q31 hr_abs hr0_abs (j + 1)
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at hp
      calc |(q128 (m + 1 + j) : ℝ)| * |r ^ (j + 1) - (-30127 / 50000 : ℝ) ^ (j + 1)|
          ≤ ((45 + (j + 1) : ℕ) : ℝ) * (|r - (-30127 / 50000 : ℝ)| * (j + 1 : ℝ) * (60255 / 100000 : ℝ) ^ j) :=
            mul_le_mul hq hp (abs_nonneg _) (by positivity)
        _ ≤ ((45 + (j + 1) : ℕ) : ℝ) * ((1 / 100000 : ℝ) * (j + 1 : ℝ) * (60255 / 100000 : ℝ) ^ j) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdr (by positivity)) (by positivity)) (by positivity)
        _ = (1 / 100000 : ℝ) * (((45 + (j + 1) : ℕ) : ℝ) * (j + 1 : ℝ) * (60255 / 100000 : ℝ) ^ j) := by ring
    refine hsum_term.trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hsumm_err : Summable fun j : ℕ => ((45 + (j + 1) : ℕ) : ℝ) * (j + 1 : ℝ) * (60255 / 100000 : ℝ) ^ j := by
      have hs0 := summable_geometric_of_lt_one hup0 hup1
      have hs1 : Summable fun j : ℕ => (j : ℝ) * (60255 / 100000 : ℝ) ^ j := by
        simpa [Real.norm_eq_abs, abs_of_nonneg hup0] using
          summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1
            (by simpa [Real.norm_eq_abs, abs_of_nonneg hup0] using hup1)
      have hs2 : Summable fun j : ℕ => (j : ℝ) ^ 2 * (60255 / 100000 : ℝ) ^ j := by
        simpa [Real.norm_eq_abs, abs_of_nonneg hup0] using
          summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 2
            (by simpa [Real.norm_eq_abs, abs_of_nonneg hup0] using hup1)
      have hrew : (fun j : ℕ => ((45 + (j + 1) : ℕ) : ℝ) * (j + 1 : ℝ) * (60255 / 100000 : ℝ) ^ j) =
          fun (j : ℕ) => 46 * (60255 / 100000 : ℝ) ^ j + 47 * ((j : ℝ) * (60255 / 100000 : ℝ) ^ j) +
            ((j : ℝ) ^ 2 * (60255 / 100000 : ℝ) ^ j) := by
        ext j; push_cast; ring
      rw [hrew]
      exact ((hs0.mul_left 46).add (hs1.mul_left 47)).add hs2
    exact hsumm_err.sum_le_tsum (range 25) fun _ _ => by positivity
  exact hB1.trans q102

lemma q100 {r : ℝ} (hr : r ∈ Set.Icc (-60255 / 100000 : ℝ) (-60253 / 100000))
    {m : ℕ} (hm : m ≤ 45) :
    |∑' j : ℕ, (q128 (m + 1 + (25 + j)) : ℝ) * r ^ (25 + j + 1)| ≤ 38 / 100000 := by
  have hr_abs : |r| ≤ 60255 / 100000 := abs_le.mpr ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hup0 : (0 : ℝ) ≤ 60255 / 100000 := by norm_num
  have hup1 : (60255 / 100000 : ℝ) < 1 := by norm_num
  have hdom2 : Summable fun j : ℕ => ((71 + j : ℕ) : ℝ) * (60255 / 100000 : ℝ) ^ (26 + j) := by
    have hs0 := summable_geometric_of_lt_one hup0 hup1
    have hs1 : Summable fun j : ℕ => (j : ℝ) * (60255 / 100000 : ℝ) ^ j := by
      simpa [Real.norm_eq_abs, abs_of_nonneg hup0] using
        summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1
          (by simpa [Real.norm_eq_abs, abs_of_nonneg hup0] using hup1)
    have hrew : (fun j : ℕ => ((71 + j : ℕ) : ℝ) * (60255 / 100000 : ℝ) ^ (26 + j)) =
        fun j : ℕ => (71 * (60255 / 100000 : ℝ) ^ 26) * (60255 / 100000 : ℝ) ^ j +
          (60255 / 100000 : ℝ) ^ 26 * ((j : ℝ) * (60255 / 100000 : ℝ) ^ j) := by
      ext j; push_cast; rw [pow_add]; ring
    rw [hrew]
    exact (hs0.mul_left _).add (hs1.mul_left _)
  have hsumm2 : Summable fun j : ℕ => (q128 (m + 1 + (25 + j)) : ℝ) * r ^ (25 + j + 1) := by
    refine Summable.of_norm_bounded hdom2 fun j => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    have hq : |(q128 (m + 1 + (25 + j)) : ℝ)| ≤ (71 + j : ℕ) := by
      refine (q129 (by omega)).trans ?_
      exact_mod_cast (by omega : m + 1 + (25 + j) ≤ 71 + j)
    have he : 25 + j + 1 = 26 + j := by omega
    rw [he]
    exact mul_le_mul hq (pow_le_pow_left₀ (abs_nonneg _) hr_abs _) (by positivity) (by positivity)
  have hB2 : |∑' j : ℕ, (q128 (m + 1 + (25 + j)) : ℝ) * r ^ (25 + j + 1)| ≤
      ∑' j : ℕ, ((71 + j : ℕ) : ℝ) * (60255 / 100000 : ℝ) ^ (26 + j) := by
    calc
      |∑' j : ℕ, (q128 (m + 1 + (25 + j)) : ℝ) * r ^ (25 + j + 1)|
          ≤ ∑' j : ℕ, |(q128 (m + 1 + (25 + j)) : ℝ) * r ^ (25 + j + 1)| :=
            norm_tsum_le_tsum_norm hsumm2.norm
      _ ≤ ∑' j : ℕ, ((71 + j : ℕ) : ℝ) * (60255 / 100000 : ℝ) ^ (26 + j) := by
        refine hsumm2.norm.tsum_le_tsum (fun j => ?_) hdom2
        simp only [abs_mul, abs_pow]
        have hq : |(q128 (m + 1 + (25 + j)) : ℝ)| ≤ (71 + j : ℕ) := by
          refine (q129 (by omega)).trans ?_
          exact_mod_cast (by omega : m + 1 + (25 + j) ≤ 71 + j)
        have he : 25 + j + 1 = 26 + j := by omega
        rw [he]
        exact mul_le_mul hq (pow_le_pow_left₀ (abs_nonneg _) hr_abs _) (by positivity) (by positivity)
  exact hB2.trans q103

lemma q97 {r : ℝ} (hr : r ∈ Set.Icc (-60255 / 100000 : ℝ) (-60253 / 100000))
    (hrQ : q17 r = 0) {m : ℕ} (hm : m ≤ 45) :
    |q95 r m - (q94.getD m 0 : ℝ) / 1000000| ≤ 35 / 10000 := by
  have hr_abs : |r| ≤ 60255 / 100000 := abs_le.mpr ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hr0 : r ≠ 0 := by linarith [hr.2]
  have hr1 : |r| < 1 := by linarith
  have hup0 : (0 : ℝ) ≤ 60255 / 100000 := by norm_num
  have hup1 : (60255 / 100000 : ℝ) < 1 := by norm_num
  have hdom : Summable fun j : ℕ => ((m + 1 + j : ℕ) : ℝ) * (60255 / 100000 : ℝ) ^ (j + 1) := by
    have h0 := summable_geometric_of_lt_one hup0 hup1
    have h1 : Summable fun j : ℕ => (j : ℝ) * (60255 / 100000 : ℝ) ^ j := by
      simpa [Real.norm_eq_abs, abs_of_nonneg hup0] using
        summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1
          (by simpa [Real.norm_eq_abs, abs_of_nonneg hup0] using hup1)
    have hrew : (fun j : ℕ => ((m + 1 + j : ℕ) : ℝ) * (60255 / 100000 : ℝ) ^ (j + 1)) =
        fun (j : ℕ) => ((m + 1 : ℕ) : ℝ) * (60255 / 100000 : ℝ) * (60255 / 100000 : ℝ) ^ j +
          (60255 / 100000 : ℝ) * ((j : ℝ) * (60255 / 100000 : ℝ) ^ j) := by
      ext j; push_cast; rw [pow_succ]; ring
    rw [hrew]
    exact (h0.mul_left _).add (h1.mul_left _)
  have hsumm : Summable fun j : ℕ => (q128 (m + 1 + j) : ℝ) * r ^ (j + 1) := by
    refine Summable.of_norm_bounded hdom fun j => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    exact mul_le_mul (q129 (by omega)) (pow_le_pow_left₀ (abs_nonneg _) hr_abs _)
      (by positivity) (by positivity)
  have hsplit := hsumm.sum_add_tsum_nat_add 25
  have hsplit' : ∑ j ∈ range 25, (q128 (m + 1 + j) : ℝ) * r ^ (j + 1) +
      ∑' j : ℕ, (q128 (m + 1 + (25 + j)) : ℝ) * r ^ (25 + j + 1) =
      ∑' j : ℕ, (q128 (m + 1 + j) : ℝ) * r ^ (j + 1) := by
    simpa only [add_comm _ 25] using hsplit
  rw [q101 hr1 hr0 hrQ m, ← hsplit']
  let h0exact : ℝ := - ∑ j ∈ range 25, (q128 (m + 1 + j) : ℝ) * (-30127 / 50000 : ℝ) ^ (j + 1)
  have hA : |h0exact - (q94.getD m 0 : ℝ) / 1000000| ≤ 1 / 1000000 := q98 hm
  have hB1 := q99 hr hm
  have hB2 := q100 hr hm
  have htri1 : |-(∑ j ∈ range 25, (q128 (m + 1 + j) : ℝ) * r ^ (j + 1) +
        ∑' j : ℕ, (q128 (m + 1 + (25 + j)) : ℝ) * r ^ (25 + j + 1)) - h0exact| ≤
      |∑ j ∈ range 25, (q128 (m + 1 + j) : ℝ) * r ^ (j + 1) -
        ∑ j ∈ range 25, (q128 (m + 1 + j) : ℝ) * (-30127 / 50000 : ℝ) ^ (j + 1)| +
      |∑' j : ℕ, (q128 (m + 1 + (25 + j)) : ℝ) * r ^ (25 + j + 1)| := by
    have hid : -(∑ j ∈ range 25, (q128 (m + 1 + j) : ℝ) * r ^ (j + 1) +
        ∑' j : ℕ, (q128 (m + 1 + (25 + j)) : ℝ) * r ^ (25 + j + 1)) - h0exact =
      -(∑ j ∈ range 25, (q128 (m + 1 + j) : ℝ) * r ^ (j + 1) -
          ∑ j ∈ range 25, (q128 (m + 1 + j) : ℝ) * (-30127 / 50000 : ℝ) ^ (j + 1)) -
        ∑' j : ℕ, (q128 (m + 1 + (25 + j)) : ℝ) * r ^ (25 + j + 1) := by
      dsimp [h0exact]; ring
    rw [hid]
    exact (abs_sub _ _).trans (by rw [abs_neg])
  have htri2 := abs_sub_le (-(∑ j ∈ range 25, (q128 (m + 1 + j) : ℝ) * r ^ (j + 1) +
      ∑' j : ℕ, (q128 (m + 1 + (25 + j)) : ℝ) * r ^ (25 + j + 1))) h0exact ((q94.getD m 0 : ℝ) / 1000000)
  calc
    |-(∑ j ∈ range 25, (q128 (m + 1 + j) : ℝ) * r ^ (j + 1) +
          ∑' j : ℕ, (q128 (m + 1 + (25 + j)) : ℝ) * r ^ (25 + j + 1)) -
        (q94.getD m 0 : ℝ) / 1000000|
        ≤ |-(∑ j ∈ range 25, (q128 (m + 1 + j) : ℝ) * r ^ (j + 1) +
              ∑' j : ℕ, (q128 (m + 1 + (25 + j)) : ℝ) * r ^ (25 + j + 1)) - h0exact| +
          |h0exact - (q94.getD m 0 : ℝ) / 1000000| := htri2
    _ ≤ (311 / 100000 + 38 / 100000) + 1 / 1000000 :=
          add_le_add (htri1.trans (add_le_add hB1 hB2)) hA
    _ ≤ 35 / 10000 := by norm_num

def q92 (n : ℕ) : ℤ :=
  let e0num := -((List.range (min 21 (n + 1))).map (fun k =>
    q122.getD k 0 * q94.getD (n - k) 0)).sum
  |e0num| * (33 : ℤ) ^ n * (50 : ℤ) ^ (45 - n)

lemma q45 :
    ((List.range 45).map (fun i => q92 (i + 1))).sum ≤
      366 * (10 ^ 6 : ℤ) * (50 ^ 45 : ℤ) := by decide

lemma q46 :
    ((List.range 45).map (fun i =>
      let n : ℕ := i + 1
      (n : ℤ) * |q94.getD n 0| * (33 : ℤ) ^ n * (50 : ℤ) ^ (45 - n))).sum ≤
      364 * (10 ^ 5 : ℤ) * (50 ^ 45 : ℤ) := by decide

lemma q7 {r : ℝ} (hr : r ∈ Set.Icc (-60255 / 100000 : ℝ) (-60253 / 100000))
    (hrQ : q17 r = 0) : L1 (q5 r) := by
  have h0 : (0 : ℝ) ≤ q23 := q25.le
  have h1 : q23 < 1 := q24
  have hdom : Summable fun m : ℕ => (A_h * (m : ℝ) + B_h) * q23 ^ m := by
    have hs0 := summable_geometric_of_lt_one h0 h1
    have hs1 : Summable fun m : ℕ => (m : ℝ) * q23 ^ m := by
      simpa using summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1 (by simpa [abs_of_nonneg h0] using h1)
    have hrew : (fun m : ℕ => (A_h * (m : ℝ) + B_h) * q23 ^ m) =
        fun (m : ℕ) => A_h * ((m : ℝ) * q23 ^ m) + B_h * q23 ^ m := by
      ext m; ring
    rw [hrew]
    exact (hs1.mul_left A_h).add (hs0.mul_left B_h)
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun m => ?_) hdom
  rw [q5, coeff_mk]
  exact mul_le_mul_of_nonneg_right (q96 hr hrQ m) (by positivity)

lemma q6 {r : ℝ} (hr : r ∈ Set.Icc (-60255 / 100000 : ℝ) (-60253 / 100000))
    (hrQ : q17 r = 0) : L1 (1 - q16 * q5 r) := by
  have h1 : L1 (1 : ℝ⟦X⟧) := (q13 (q8) 0).1
  have hneg : L1 (-(q16 * q5 r)) := by
    simpa [L1] using q12 q8 (q7 hr hrQ)
  simpa [sub_eq_add_neg] using q10 h1 hneg

lemma q113 {r : ℝ} (hr : r ∈ Set.Icc (-60255 / 100000 : ℝ) (-60253 / 100000))
    (hrQ : q17 r = 0) : q111 (1 - q16 * q5 r) ≤ 459 / 1000 := by
  have hE := q6 hr hrQ
  dsimp [q111]
  rw [← hE.sum_add_tsum_nat_add 46]
  have hcc : coeff 0 (1 - q16 * q5 r) = 0 := by
    have hP0 : constantCoeff q16 = 1 := by
      rw [← coeff_zero_eq_constantCoeff_apply, q82, if_pos (by omega), q15]
      norm_num [q122]
    rw [coeff_zero_eq_constantCoeff_apply, map_sub, map_one, map_mul, hP0,
      ← coeff_zero_eq_constantCoeff_apply, q5, coeff_mk, q105]
    ring
  have hhead_split : ∑ n ∈ range 46, |coeff n (1 - q16 * q5 r)| * q23 ^ n =
      ∑ i ∈ range 45, |coeff (i + 1) (1 - q16 * q5 r)| * q23 ^ (i + 1) := by
    rw [Finset.sum_range_succ', hcc, abs_zero, zero_mul, add_zero]
  -- Head bound
  have hhead : ∑ i ∈ range 45, |coeff (i + 1) (1 - q16 * q5 r)| * q23 ^ (i + 1) ≤
      366 / 1000 + 73 / 1000 := by
    -- Wait: let's tighten the error term using q15 * q23^k inside sum!
    -- Even better: for each n, |sum_{k < min(21,n+1)} P_k * err * R^n| = sum |P_k| * R^k * err * R^(n-k)!
    have hcoeff_e_tight : ∑ i ∈ range 45, |coeff (i + 1) (1 - q16 * q5 r)| * q23 ^ (i + 1) ≤
        (∑ i ∈ range 45, |-∑ k ∈ range (min 21 (i + 2)), q15 k * ((q94.getD (i + 1 - k) 0 : ℝ) / 1000000)| * q23 ^ (i + 1)) +
        (35 / 10000 : ℝ) * ∑ k ∈ range 21, |q15 k| * q23 ^ k * (1 / (1 - q23)) := by
      have hterm : ∀ i ∈ range 45, |coeff (i + 1) (1 - q16 * q5 r)| * q23 ^ (i + 1) ≤
          |-∑ k ∈ range (min 21 (i + 2)), q15 k * ((q94.getD (i + 1 - k) 0 : ℝ) / 1000000)| * q23 ^ (i + 1) +
          ∑ k ∈ range (min 21 (i + 2)), (|q15 k| * q23 ^ k) * ((35 / 10000 : ℝ) * q23 ^ (i + 1 - k)) := by
        intro i hi
        rw [Finset.mem_range] at hi
        rw [map_sub, PowerSeries.coeff_one, if_neg (by omega), zero_sub, abs_neg]
        have hmul : coeff (i + 1) (q16 * q5 r) =
            ∑ k ∈ range (min 21 (i + 2)), q15 k * q95 r (i + 1 - k) := by
          rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y => coeff x q16 * coeff y (q5 r))]
          have hmin : ∑ k ∈ range (i + 2), coeff k q16 * coeff (i + 1 - k) (q5 r) =
              ∑ k ∈ range (min 21 (i + 2)), coeff k q16 * coeff (i + 1 - k) (q5 r) := by
            rw [← Finset.sum_subset (Finset.range_mono (min_le_right 21 (i + 2)))]
            intro k hk hkn
            rw [Finset.mem_range] at hk hkn
            rw [q82, if_neg (by omega), zero_mul]
          rw [hmin]
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [Finset.mem_range] at hk
          rw [q82, if_pos (by omega), q5, coeff_mk]
        rw [hmul, ← abs_neg]
        have hsplit_sum : -(∑ k ∈ range (min 21 (i + 2)), q15 k * q95 r (i + 1 - k)) =
            (-∑ k ∈ range (min 21 (i + 2)), q15 k * ((q94.getD (i + 1 - k) 0 : ℝ) / 1000000)) +
            ∑ k ∈ range (min 21 (i + 2)), q15 k * ((q94.getD (i + 1 - k) 0 : ℝ) / 1000000 - q95 r (i + 1 - k)) := by
          simp only [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => by ring
        rw [hsplit_sum]
        calc
          |(-∑ k ∈ range (min 21 (i + 2)), q15 k * ((q94.getD (i + 1 - k) 0 : ℝ) / 1000000)) +
              ∑ k ∈ range (min 21 (i + 2)), q15 k * ((q94.getD (i + 1 - k) 0 : ℝ) / 1000000 - q95 r (i + 1 - k))| * q23 ^ (i + 1)
              ≤ (|-∑ k ∈ range (min 21 (i + 2)), q15 k * ((q94.getD (i + 1 - k) 0 : ℝ) / 1000000)| +
                |∑ k ∈ range (min 21 (i + 2)), q15 k * ((q94.getD (i + 1 - k) 0 : ℝ) / 1000000 - q95 r (i + 1 - k))|) * q23 ^ (i + 1) :=
                mul_le_mul_of_nonneg_right (abs_add_le _ _) (by positivity)
          _ = |-∑ k ∈ range (min 21 (i + 2)), q15 k * ((q94.getD (i + 1 - k) 0 : ℝ) / 1000000)| * q23 ^ (i + 1) +
                |∑ k ∈ range (min 21 (i + 2)), q15 k * ((q94.getD (i + 1 - k) 0 : ℝ) / 1000000 - q95 r (i + 1 - k))| * q23 ^ (i + 1) := add_mul _ _ _
          _ ≤ |-∑ k ∈ range (min 21 (i + 2)), q15 k * ((q94.getD (i + 1 - k) 0 : ℝ) / 1000000)| * q23 ^ (i + 1) +
                ∑ k ∈ range (min 21 (i + 2)), (|q15 k| * q23 ^ k) * ((35 / 10000 : ℝ) * q23 ^ (i + 1 - k)) := by
              refine add_le_add le_rfl ?_
              calc
                |∑ k ∈ range (min 21 (i + 2)), q15 k * ((q94.getD (i + 1 - k) 0 : ℝ) / 1000000 - q95 r (i + 1 - k))| * q23 ^ (i + 1)
                    ≤ (∑ k ∈ range (min 21 (i + 2)), |q15 k * ((q94.getD (i + 1 - k) 0 : ℝ) / 1000000 - q95 r (i + 1 - k))|) * q23 ^ (i + 1) :=
                      mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by positivity)
                _ = ∑ k ∈ range (min 21 (i + 2)), |q15 k| * |q95 r (i + 1 - k) - (q94.getD (i + 1 - k) 0 : ℝ) / 1000000| * q23 ^ (i + 1) := by
                      rw [Finset.sum_mul]
                      refine Finset.sum_congr rfl fun k _ => ?_
                      rw [abs_mul, abs_sub_comm]
                _ ≤ ∑ k ∈ range (min 21 (i + 2)), |q15 k| * (35 / 10000 : ℝ) * q23 ^ (i + 1) := by
                      refine Finset.sum_le_sum fun k hk => ?_
                      rw [Finset.mem_range] at hk
                      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (q97 hr hrQ (by omega)) (abs_nonneg _)) (by positivity)
                _ = ∑ k ∈ range (min 21 (i + 2)), (|q15 k| * q23 ^ k) * ((35 / 10000 : ℝ) * q23 ^ (i + 1 - k)) := by
                      refine Finset.sum_congr rfl fun k hk => ?_
                      rw [Finset.mem_range] at hk
                      have hpow : q23 ^ (i + 1) = q23 ^ k * q23 ^ (i + 1 - k) := by
                        rw [← pow_add, show k + (i + 1 - k) = i + 1 by omega]
                      rw [hpow]; ring
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [Finset.sum_add_distrib]
      refine add_le_add le_rfl ?_
      calc
        ∑ i ∈ range 45, ∑ k ∈ range (min 21 (i + 2)), (|q15 k| * q23 ^ k) * ((35 / 10000 : ℝ) * q23 ^ (i + 1 - k))
            ≤ ∑ i ∈ range 45, ∑ k ∈ range 21, (|q15 k| * q23 ^ k) *
                (if k ≤ i + 1 then (35 / 10000 : ℝ) * q23 ^ (i + 1 - k) else 0) := by
              refine Finset.sum_le_sum fun i _ => ?_
              rw [← Finset.sum_subset (Finset.range_mono (min_le_left 21 (i + 2)))]
              · refine Finset.sum_le_sum fun k hk => ?_
                rw [Finset.mem_range] at hk
                rw [if_pos (by omega)]
              · intro k hk hkn
                rw [Finset.mem_range] at hk hkn
                rw [if_neg (by omega), mul_zero]
        _ = ∑ k ∈ range 21, (|q15 k| * q23 ^ k) *
              ∑ i ∈ range 45, (if k ≤ i + 1 then (35 / 10000 : ℝ) * q23 ^ (i + 1 - k) else 0) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [← Finset.mul_sum]
        _ ≤ ∑ k ∈ range 21, (|q15 k| * q23 ^ k) * ((35 / 10000 : ℝ) * (1 - q23)⁻¹) := by
            refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
            calc
              ∑ i ∈ range 45, (if k ≤ i + 1 then (35 / 10000 : ℝ) * q23 ^ (i + 1 - k) else 0)
                  = ∑ i ∈ (range 45).filter (fun i => k ≤ i + 1), (35 / 10000 : ℝ) * q23 ^ (i + 1 - k) := by
                      rw [Finset.sum_filter]
              _ = ∑ j ∈ ((range 45).filter (fun i => k ≤ i + 1)).image (fun i => i + 1 - k),
                    (35 / 10000 : ℝ) * q23 ^ j := by
                      refine (Finset.sum_image (f := fun j => (35 / 10000 : ℝ) * q23 ^ j) fun a ha b hb hab => ?_).symm
                      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at ha hb
                      omega
              _ ≤ ∑ j ∈ range 46, (35 / 10000 : ℝ) * q23 ^ j := by
                      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
                      intro j hj
                      rw [Finset.mem_image] at hj
                      obtain ⟨i, hi, rfl⟩ := hj
                      rw [Finset.mem_filter, Finset.mem_range] at hi
                      rw [Finset.mem_range]; omega
              _ ≤ (35 / 10000 : ℝ) * (1 - q23)⁻¹ := by
                    rw [← Finset.mul_sum, ← tsum_geometric_of_lt_one q25.le q24]
                    exact mul_le_mul_of_nonneg_left
                      ((summable_geometric_of_lt_one q25.le q24).sum_le_tsum (range 46) fun _ _ => by positivity)
                      (by positivity)
        _ = (35 / 10000 : ℝ) * ∑ k ∈ range 21, |q15 k| * q23 ^ k * (1 / (1 - q23)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => by ring
    have he0 : ∑ i ∈ range 45, |-∑ k ∈ range (min 21 (i + 2)), q15 k * ((q94.getD (i + 1 - k) 0 : ℝ) / 1000000)| * q23 ^ (i + 1) ≤
        366 / 1000 := by
      have hrew : ∑ i ∈ range 45, |-∑ k ∈ range (min 21 (i + 2)), q15 k * ((q94.getD (i + 1 - k) 0 : ℝ) / 1000000)| * q23 ^ (i + 1) =
          (((List.range 45).map fun i => q92 (i + 1)).sum : ℝ) / (1000 * 1000000 * (50 : ℝ) ^ 45) := by
        rw [q109]; push_cast; rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.mem_range] at hi
        dsimp [q92]
        have he_sum : -∑ k ∈ range (min 21 (i + 2)), q15 k * ((q94.getD (i + 1 - k) 0 : ℝ) / 1000000) =
            (-((List.range (min 21 (i + 2))).map fun k => q122.getD k 0 * q94.getD (i + 1 - k) 0).sum : ℝ) /
              (1000 * 1000000) := by
          rw [q109, neg_div]
          push_cast
          rw [Finset.sum_div]
          congr 1
          refine Finset.sum_congr rfl fun k _ => ?_
          dsimp [q15]; ring
        rw [he_sum, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 1000 * 1000000)]
        rw [show q23 = 33 / 50 by norm_num, div_pow]
        have he45 : (i + 1) + (44 - i) = 45 := by omega
        have he45' : (50 : ℝ) ^ (i + 1) * (50 : ℝ) ^ (44 - i) = (50 : ℝ) ^ 45 := by rw [← pow_add, he45]
        have hsub_a : 45 - (i + 1) = 44 - i := by omega
        rw [hsub_a]
        push_cast
        rw [← he45', div_mul_div_comm, div_eq_div_iff (by positivity) (by positivity)]
        rw [show (33 : ℝ) ^ (i + 1) = (33 : ℝ) ^ i * 33 by rw [pow_succ],
            show i + 1 + 1 = i + 2 by omega]
        ring
      rw [hrew, div_le_iff₀ (by positivity)]
      have hc : ((((List.range 45).map fun i => q92 (i + 1)).sum : ℤ) : ℝ) ≤
          ((366 * 10 ^ 6 * 50 ^ 45 : ℤ) : ℝ) := by exact_mod_cast q45
      refine hc.trans ?_
      norm_num
    have hP_sum : ∑ k ∈ range 21, |q15 k| * q23 ^ k * (1 / (1 - q23)) ≤ (684 / 100 : ℝ) * (1 / (1 - q23)) := by
      rw [← Finset.sum_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by norm_num)
      have hP_le := q115
      dsimp [q111] at hP_le
      have hsub : ∑ k ∈ range 21, |q15 k| * q23 ^ k = ∑ k ∈ range 21, |coeff k q16| * q23 ^ k := by
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [q82, if_pos (Finset.mem_range.mp hk)]
      rw [hsub]
      exact (q8.sum_le_tsum (range 21) fun _ _ => by positivity).trans hP_le
    have herr_bd : (35 / 10000 : ℝ) * ((684 / 100 : ℝ) * (1 / (1 - q23))) ≤ 73 / 1000 := by
      norm_num [q23]
    linarith [hcoeff_e_tight, he0, mul_le_mul_of_nonneg_left hP_sum (by norm_num : (0 : ℝ) ≤ 35 / 10000)]
  -- Tail bound (n >= 46)
  have htail : ∑' m : ℕ, |coeff (46 + m) (1 - q16 * q5 r)| * q23 ^ (46 + m) ≤ 20 / 1000 := by
    have hterm_le : ∀ m : ℕ, |coeff (46 + m) (1 - q16 * q5 r)| * q23 ^ (46 + m) ≤
        ∑ k ∈ range 21, (|q15 k| * q23 ^ k) * ((A_h * ((46 - k + m : ℕ) : ℝ) + B_h) * q23 ^ (46 - k + m)) := by
      intro m
      rw [map_sub, PowerSeries.coeff_one, if_neg (by omega), zero_sub, abs_neg]
      have hmul : coeff (46 + m) (q16 * q5 r) =
          ∑ k ∈ range 21, q15 k * q95 r (46 + m - k) := by
        rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y => coeff x q16 * coeff y (q5 r))]
        have hmin : ∑ k ∈ range (46 + m + 1), coeff k q16 * coeff (46 + m - k) (q5 r) =
            ∑ k ∈ range 21, coeff k q16 * coeff (46 + m - k) (q5 r) := by
          rw [← Finset.sum_subset (Finset.range_mono (by omega : 21 ≤ 46 + m + 1))]
          intro k hk hkn
          rw [Finset.mem_range] at hk hkn
          rw [q82, if_neg (by omega), zero_mul]
        rw [hmin]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [Finset.mem_range] at hk
        rw [q82, if_pos hk, q5, coeff_mk]
      rw [hmul]
      calc
        |∑ k ∈ range 21, q15 k * q95 r (46 + m - k)| * q23 ^ (46 + m)
            ≤ (∑ k ∈ range 21, |q15 k * q95 r (46 + m - k)|) * q23 ^ (46 + m) :=
              mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by positivity)
        _ = ∑ k ∈ range 21, (|q15 k| * q23 ^ k) * (|q95 r (46 - k + m)| * q23 ^ (46 - k + m)) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun k hk => ?_
              rw [Finset.mem_range] at hk
              rw [abs_mul]
              have he1 : 46 + m - k = 46 - k + m := by omega
              have he2 : k + (46 - k + m) = 46 + m := by omega
              rw [he1, ← he2, pow_add]; ring
        _ ≤ ∑ k ∈ range 21, (|q15 k| * q23 ^ k) * ((A_h * ((46 - k + m : ℕ) : ℝ) + B_h) * q23 ^ (46 - k + m)) := by
              refine Finset.sum_le_sum fun k _ => ?_
              exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (q96 hr hrQ _) (by positivity)) (by positivity)
    have h0R : (0 : ℝ) ≤ q23 := q25.le
    have h1R : q23 < 1 := q24
    have hsumm_k : ∀ k ∈ range 21,
        Summable fun m : ℕ => (|q15 k| * q23 ^ k) * ((A_h * ((46 - k + m : ℕ) : ℝ) + B_h) * q23 ^ (46 - k + m)) := by
      intro k _
      have hs0 := summable_geometric_of_lt_one h0R h1R
      have hs1 : Summable fun m : ℕ => (m : ℝ) * q23 ^ m := by
        simpa using summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1 (by simpa [abs_of_nonneg h0R] using h1R)
      have hrew : (fun m : ℕ => (|q15 k| * q23 ^ k) * ((A_h * ((46 - k + m : ℕ) : ℝ) + B_h) * q23 ^ (46 - k + m))) =
          fun (m : ℕ) => (|q15 k| * q23 ^ k * q23 ^ (46 - k)) *
            ((A_h * ((46 - k : ℕ) : ℝ) + B_h) * q23 ^ m + A_h * ((m : ℝ) * q23 ^ m)) := by
        ext m; push_cast; rw [pow_add]; ring
      rw [hrew]
      exact ((hs0.mul_left _).add (hs1.mul_left _)).mul_left _
    have hsumm_tail : Summable fun m : ℕ => |coeff (46 + m) (1 - q16 * q5 r)| * q23 ^ (46 + m) := by
      simpa only [add_comm 46] using (summable_nat_add_iff 46).mpr hE
    have hsum1 : ∑' m : ℕ, |coeff (46 + m) (1 - q16 * q5 r)| * q23 ^ (46 + m) ≤
        ∑ k ∈ range 21, ∑' m : ℕ, (|q15 k| * q23 ^ k) *
          ((A_h * ((46 - k + m : ℕ) : ℝ) + B_h) * q23 ^ (46 - k + m)) := by
      calc
        ∑' m : ℕ, |coeff (46 + m) (1 - q16 * q5 r)| * q23 ^ (46 + m)
            ≤ ∑' m : ℕ, ∑ k ∈ range 21, (|q15 k| * q23 ^ k) *
                ((A_h * ((46 - k + m : ℕ) : ℝ) + B_h) * q23 ^ (46 - k + m)) :=
              hsumm_tail.tsum_le_tsum hterm_le (summable_sum hsumm_k)
        _ = ∑ k ∈ range 21, ∑' m : ℕ, (|q15 k| * q23 ^ k) *
              ((A_h * ((46 - k + m : ℕ) : ℝ) + B_h) * q23 ^ (46 - k + m)) := by
              have hfin : ∀ s : Finset ℕ, (∀ k ∈ s, Summable fun m : ℕ => (|q15 k| * q23 ^ k) *
                  ((A_h * ((46 - k + m : ℕ) : ℝ) + B_h) * q23 ^ (46 - k + m))) →
                  (∑' m : ℕ, ∑ k ∈ s, (|q15 k| * q23 ^ k) *
                    ((A_h * ((46 - k + m : ℕ) : ℝ) + B_h) * q23 ^ (46 - k + m))) =
                  ∑ k ∈ s, ∑' m : ℕ, (|q15 k| * q23 ^ k) *
                    ((A_h * ((46 - k + m : ℕ) : ℝ) + B_h) * q23 ^ (46 - k + m)) := by
                intro s hs
                induction s using Finset.induction with
                | empty => simp
                | @insert a s has ih =>
                  simp only [Finset.sum_insert has]
                  have ha_s := hs a (Finset.mem_insert_self a s)
                  have hs_s : ∀ k ∈ s, _ := fun k hk => hs k (Finset.mem_insert_of_mem hk)
                  rw [← ih hs_s, Summable.tsum_add ha_s (summable_sum hs_s)]
              exact hfin (range 21) hsumm_k
    have htail_k : ∀ k ∈ range 21,
        ∑' m : ℕ, (|q15 k| * q23 ^ k) * ((A_h * ((46 - k + m : ℕ) : ℝ) + B_h) * q23 ^ (46 - k + m)) ≤
          (|q15 k| * q23 ^ k) *
            (q23 ^ 26 * (A_h * ((26 : ℝ) / (1 - q23) + q23 / (1 - q23) ^ 2) + B_h / (1 - q23))) := by
      intro k hk
      rw [Finset.mem_range] at hk
      rw [tsum_mul_left]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have h26 := q144 (A := A_h) (B := B_h) h0R h1R 26
      simp only [Nat.cast_ofNat] at h26
      rw [← h26]
      have hsumm26 : Summable fun u : ℕ => (A_h * ((26 + u : ℕ) : ℝ) + B_h) * q23 ^ (26 + u) := by
        have hs0 := summable_geometric_of_lt_one h0R h1R
        have hs1 : Summable fun u : ℕ => (u : ℝ) * q23 ^ u := by
          simpa using summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1 (by simpa [abs_of_nonneg h0R] using h1R)
        have hrew : (fun u : ℕ => (A_h * ((26 + u : ℕ) : ℝ) + B_h) * q23 ^ (26 + u)) =
            fun (u : ℕ) => q23 ^ 26 * ((A_h * 26 + B_h) * q23 ^ u + A_h * ((u : ℝ) * q23 ^ u)) := by
          ext u; push_cast; rw [pow_add]; ring
        rw [hrew]
        exact ((hs0.mul_left _).add (hs1.mul_left _)).mul_left _
      have hshift := hsumm26.sum_add_tsum_nat_add (20 - k)
      have hsub_eq : (fun m : ℕ => (A_h * ((46 - k + m : ℕ) : ℝ) + B_h) * q23 ^ (46 - k + m)) =
          fun m => (A_h * ((26 + (20 - k + m) : ℕ) : ℝ) + B_h) * q23 ^ (26 + (20 - k + m)) := by
        ext m; have he : 46 - k + m = 26 + (20 - k + m) := by omega
        rw [he]
      have hsh : ∀ i : ℕ, 26 + (i + (20 - k)) = 26 + (20 - k + i) := fun i => by omega
      simp only [hsh] at hshift
      rw [hsub_eq, ← hshift]
      have hnn : 0 ≤ ∑ u ∈ range (20 - k), (A_h * ((26 + u : ℕ) : ℝ) + B_h) * q23 ^ (26 + u) := by
        refine Finset.sum_nonneg fun u _ => ?_
        have hA0 : 0 ≤ A_h := by norm_num [A_h]
        have hB0 : 0 ≤ B_h := by norm_num [B_h]
        positivity
      linarith
    have hsum2 : ∑ k ∈ range 21, ∑' m : ℕ, (|q15 k| * q23 ^ k) *
          ((A_h * ((46 - k + m : ℕ) : ℝ) + B_h) * q23 ^ (46 - k + m)) ≤
        (684 / 100 : ℝ) * (q23 ^ 26 * (A_h * ((26 : ℝ) / (1 - q23) + q23 / (1 - q23) ^ 2) + B_h / (1 - q23))) := by
      refine (Finset.sum_le_sum htail_k).trans ?_
      rw [← Finset.sum_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by norm_num [A_h, B_h])
      have hsub : ∑ k ∈ range 21, |q15 k| * q23 ^ k = ∑ k ∈ range 21, |coeff k q16| * q23 ^ k := by
        refine Finset.sum_congr rfl fun k hk => by rw [q82, if_pos (Finset.mem_range.mp hk)]
      rw [hsub]
      exact (q8.sum_le_tsum (range 21) fun _ _ => by positivity).trans q115
    have hnum_tail : (684 / 100 : ℝ) * (q23 ^ 26 * (A_h * ((26 : ℝ) / (1 - q23) + q23 / (1 - q23) ^ 2) + B_h / (1 - q23))) ≤
        20 / 1000 := by
      norm_num [A_h, B_h]
    exact hsum1.trans (hsum2.trans hnum_tail)
  rw [hhead_split]
  have htail' : ∑' i : ℕ, |coeff (i + 46) (1 - q16 * q5 r)| * q23 ^ (i + 46) ≤ 20 / 1000 := by
    simpa only [add_comm 46] using htail
  linarith

lemma q9 {r : ℝ} (hr : r ∈ Set.Icc (-60255 / 100000 : ℝ) (-60253 / 100000))
    (hrQ : q17 r = 0) : L1 (X * (d⁄dX ℝ) (q5 r)) := by
  have h0 : (0 : ℝ) ≤ q23 := q25.le
  have h1 : q23 < 1 := q24
  have hdom : Summable fun n : ℕ => (n : ℝ) * (A_h * (n : ℝ) + B_h) * q23 ^ n := by
    have hs1 : Summable fun n : ℕ => (n : ℝ) * q23 ^ n := by
      simpa using summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1 (by simpa [abs_of_nonneg h0] using h1)
    have hs2 : Summable fun n : ℕ => (n : ℝ) ^ 2 * q23 ^ n := by
      simpa using summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 2 (by simpa [abs_of_nonneg h0] using h1)
    have hrew : (fun n : ℕ => (n : ℝ) * (A_h * (n : ℝ) + B_h) * q23 ^ n) =
        fun (n : ℕ) => A_h * ((n : ℝ) ^ 2 * q23 ^ n) + B_h * ((n : ℝ) * q23 ^ n) := by
      ext n; ring
    rw [hrew]
    exact (hs2.mul_left A_h).add (hs1.mul_left B_h)
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) hdom
  rw [q84, abs_mul, Nat.abs_cast, q5, coeff_mk]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (q96 hr hrQ n) (by positivity)) (by positivity)

lemma q116 {r : ℝ} (hr : r ∈ Set.Icc (-60255 / 100000 : ℝ) (-60253 / 100000))
    (hrQ : q17 r = 0) : q111 (X * (d⁄dX ℝ) (q5 r)) ≤ 365 / 10 := by
  have hH := q9 hr hrQ
  dsimp [q111]
  rw [← hH.sum_add_tsum_nat_add 46]
  have hhead_split : ∑ n ∈ range 46, |coeff n (X * (d⁄dX ℝ) (q5 r))| * q23 ^ n =
      ∑ i ∈ range 45, ((i + 1 : ℕ) : ℝ) * |q95 r (i + 1)| * q23 ^ (i + 1) := by
    rw [Finset.sum_range_succ', q84]
    simp only [Nat.cast_zero, zero_mul, abs_zero, add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [add_comm i 1, q84, abs_mul, Nat.abs_cast, q5, coeff_mk]
  have hhead : ∑ i ∈ range 45, ((i + 1 : ℕ) : ℝ) * |q95 r (i + 1)| * q23 ^ (i + 1) ≤
      364 / 10 + 9 / 100 := by
    have hterm : ∀ i ∈ range 45, ((i + 1 : ℕ) : ℝ) * |q95 r (i + 1)| * q23 ^ (i + 1) ≤
        ((i + 1 : ℕ) : ℝ) * |(q94.getD (i + 1) 0 : ℝ) / 1000000| * q23 ^ (i + 1) +
        (35 / 10000 : ℝ) * (((i + 1 : ℕ) : ℝ) * q23 ^ (i + 1)) := by
      intro i hi
      rw [Finset.mem_range] at hi
      have ha : |q95 r (i + 1)| ≤ |(q94.getD (i + 1) 0 : ℝ) / 1000000| + 35 / 10000 := by
        have h1 := q97 hr hrQ (by omega : i + 1 ≤ 45)
        have h2 := abs_sub_abs_le_abs_sub (q95 r (i + 1)) ((q94.getD (i + 1) 0 : ℝ) / 1000000)
        linarith
      calc
        ((i + 1 : ℕ) : ℝ) * |q95 r (i + 1)| * q23 ^ (i + 1)
            ≤ ((i + 1 : ℕ) : ℝ) * (|(q94.getD (i + 1) 0 : ℝ) / 1000000| + 35 / 10000) * q23 ^ (i + 1) := by
              refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha (by positivity)) (by positivity)
        _ = ((i + 1 : ℕ) : ℝ) * |(q94.getD (i + 1) 0 : ℝ) / 1000000| * q23 ^ (i + 1) +
            (35 / 10000 : ℝ) * (((i + 1 : ℕ) : ℝ) * q23 ^ (i + 1)) := by ring
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_add_distrib]
    have hp0 : ∑ i ∈ range 45, ((i + 1 : ℕ) : ℝ) * |(q94.getD (i + 1) 0 : ℝ) / 1000000| * q23 ^ (i + 1) ≤
        364 / 10 := by
      have hrew : ∑ i ∈ range 45, ((i + 1 : ℕ) : ℝ) * |(q94.getD (i + 1) 0 : ℝ) / 1000000| * q23 ^ (i + 1) =
          (((List.range 45).map fun i => let n : ℕ := i + 1; (n : ℤ) * |q94.getD n 0| * 33 ^ n * 50 ^ (45 - n)).sum : ℝ) /
            (1000000 * (50 : ℝ) ^ 45) := by
        rw [q109]; push_cast; rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.mem_range] at hi
        rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 1000000), show q23 = 33 / 50 by norm_num, div_pow]
        have he45 : (i + 1) + (44 - i) = 45 := by omega
        have he45' : (50 : ℝ) ^ (i + 1) * (50 : ℝ) ^ (44 - i) = (50 : ℝ) ^ 45 := by rw [← pow_add, he45]
        rw [← he45']
        field_simp
      rw [hrew, div_le_iff₀ (by positivity)]
      have hc : ((((List.range 45).map fun i => let n : ℕ := i + 1; (n : ℤ) * |q94.getD n 0| * 33 ^ n * 50 ^ (45 - n)).sum : ℤ) : ℝ) ≤
          ((364 * 10 ^ 5 * 50 ^ 45 : ℤ) : ℝ) := by exact_mod_cast q46
      refine hc.trans ?_
      norm_num
    have herr : ∑ i ∈ range 45, (35 / 10000 : ℝ) * (((i + 1 : ℕ) : ℝ) * q23 ^ (i + 1)) ≤ 9 / 100 := by
      rw [← Finset.mul_sum]
      have hs1 : Summable fun n : ℕ => (n : ℝ) * q23 ^ n := by
        simpa using summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1 (by simpa [abs_of_nonneg q25.le] using q24)
      have hle_tsum : ∑ i ∈ range 45, ((i + 1 : ℕ) : ℝ) * q23 ^ (i + 1) ≤ ∑' n : ℕ, (n : ℝ) * q23 ^ n := by
        have hsub : ∑ i ∈ range 45, ((i + 1 : ℕ) : ℝ) * q23 ^ (i + 1) =
            (∑ n ∈ range 46, (n : ℝ) * q23 ^ n) := by
          rw [Finset.sum_range_succ']
          norm_num
        rw [hsub]
        exact hs1.sum_le_tsum (range 46) fun _ _ => by positivity
      rw [q143 q25.le q24] at hle_tsum
      have hbound : (35 / 10000 : ℝ) * (q23 / (1 - q23) ^ 2) ≤ 9 / 100 := by norm_num
      linarith
    linarith
  have htail : ∑' m : ℕ, |coeff (46 + m) (X * (d⁄dX ℝ) (q5 r))| * q23 ^ (46 + m) ≤ 1 / 100 := by
    have h0R : (0 : ℝ) ≤ q23 := q25.le
    have h1R : q23 < 1 := q24
    have hs0 := summable_geometric_of_lt_one h0R h1R
    have hs1 : Summable fun m : ℕ => (m : ℝ) * q23 ^ m := by
      simpa using summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1 (by simpa [abs_of_nonneg h0R] using h1R)
    have hs2 : Summable fun m : ℕ => (m : ℝ) ^ 2 * q23 ^ m := by
      simpa using summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 2 (by simpa [abs_of_nonneg h0R] using h1R)
    have hdom : Summable fun m : ℕ => (A_h * ((46 + m : ℕ) : ℝ) ^ 2 + B_h * ((46 + m : ℕ) : ℝ)) * q23 ^ (46 + m) := by
      have hrew : (fun m : ℕ => (A_h * ((46 + m : ℕ) : ℝ) ^ 2 + B_h * ((46 + m : ℕ) : ℝ)) * q23 ^ (46 + m)) =
          fun (m : ℕ) => q23 ^ 46 * ((A_h * 2116 + B_h * 46) * q23 ^ m +
            (A_h * 92 + B_h) * ((m : ℝ) * q23 ^ m) + A_h * ((m : ℝ) ^ 2 * q23 ^ m)) := by
        ext m; push_cast; rw [pow_add]; ring
      rw [hrew]
      exact (((hs0.mul_left _).add (hs1.mul_left _)).add (hs2.mul_left _)).mul_left _
    have hsumm : Summable fun m : ℕ => |coeff (46 + m) (X * (d⁄dX ℝ) (q5 r))| * q23 ^ (46 + m) := by
      simpa only [add_comm 46] using (summable_nat_add_iff 46).mpr hH
    have hle1 : ∑' m : ℕ, |coeff (46 + m) (X * (d⁄dX ℝ) (q5 r))| * q23 ^ (46 + m) ≤
        ∑' m : ℕ, (A_h * ((46 + m : ℕ) : ℝ) ^ 2 + B_h * ((46 + m : ℕ) : ℝ)) * q23 ^ (46 + m) := by
      refine hsumm.tsum_le_tsum (fun m => ?_) hdom
      rw [q84, abs_mul, Nat.abs_cast, q5, coeff_mk]
      have hbd := q96 hr hrQ (46 + m)
      have hmul_bd : ((46 + m : ℕ) : ℝ) * |q95 r (46 + m)| ≤ A_h * ((46 + m : ℕ) : ℝ) ^ 2 + B_h * ((46 + m : ℕ) : ℝ) := by
        nlinarith [show (0 : ℝ) ≤ (46 + m : ℕ) by positivity]
      exact mul_le_mul_of_nonneg_right hmul_bd (by positivity)
    refine hle1.trans ?_
    have hrew : (fun m : ℕ => (A_h * ((46 + m : ℕ) : ℝ) ^ 2 + B_h * ((46 + m : ℕ) : ℝ)) * q23 ^ (46 + m)) =
        fun (m : ℕ) => q23 ^ 46 * ((A_h * 2116 + B_h * 46) * q23 ^ m +
          (A_h * 92 + B_h) * ((m : ℝ) * q23 ^ m) + A_h * ((m : ℝ) ^ 2 * q23 ^ m)) := by
      ext m; push_cast; rw [pow_add]; ring
    rw [hrew, tsum_mul_left, Summable.tsum_add ((hs0.mul_left _).add (hs1.mul_left _)) (hs2.mul_left _),
      Summable.tsum_add (hs0.mul_left _) (hs1.mul_left _), tsum_mul_left, tsum_mul_left, tsum_mul_left,
      tsum_geometric_of_lt_one h0R h1R, q143 h0R h1R, q145 h0R h1R]
    norm_num [A_h, B_h]
  rw [hhead_split]
  have htail' : ∑' i : ℕ, |coeff (i + 46) (X * (d⁄dX ℝ) (q5 r))| * q23 ^ (i + 46) ≤ 1 / 100 := by
    simpa only [add_comm 46] using htail
  linarith

lemma q112 {a : ℕ → ℤ} (ha : OMA.S_oeis_a358452.IsInvEuler a)
    {r : ℝ} (hr : r ∈ Set.Icc (-60255 / 100000 : ℝ) (-60253 / 100000)) (hrQ : q17 r = 0) :
    L1 (PowerSeries.map (algebraMap ℚ ℝ) (q2 a) - q22 r) ∧
      q111 (PowerSeries.map (algebraMap ℚ ℝ) (q2 a) - q22 r) ≤ 465 := by
  have hE_cc : constantCoeff (1 - q16 * q5 r) = 0 := by
    have hP0 : constantCoeff q16 = 1 := by
      rw [← coeff_zero_eq_constantCoeff_apply, q82, if_pos (by omega), q15]
      norm_num [q122]
    rw [map_sub, map_one, map_mul, hP0, ← coeff_zero_eq_constantCoeff_apply, q5, coeff_mk, q105]
    ring
  obtain ⟨U, hEU, hL1U, hnormU⟩ :=
    q11 hE_cc (q6 hr hrQ) (by norm_num) (by norm_num) (q113 hr hrQ)
  have hHU_id : (PowerSeries.map (algebraMap ℚ ℝ) (q2 a) - q22 r) =
      (X * (d⁄dX ℝ) (q5 r)) * (q16 * U) := by
    have huH : IsUnit (q5 r) := by
      rw [PowerSeries.isUnit_iff_constantCoeff, ← coeff_zero_eq_constantCoeff_apply, q5, coeff_mk, q105]
      exact isUnit_one
    refine huH.mul_right_cancel ?_
    rw [q4 ha r]
    have hPU : (q16 * U) * q5 r = 1 := by
      calc (q16 * U) * q5 r = (q16 * q5 r) * U := by ring
        _ = (1 - (1 - q16 * q5 r)) * U := by ring_nf
        _ = 1 := hEU
    calc X * (d⁄dX ℝ) (q5 r) = (X * (d⁄dX ℝ) (q5 r)) * ((q16 * U) * q5 r) := by rw [hPU, mul_one]
      _ = (X * (d⁄dX ℝ) (q5 r)) * (q16 * U) * q5 r := by ring
  rw [hHU_id]
  have hPU_L1 := q12 q8 hL1U
  have hfull_L1 := q12 (q9 hr hrQ) hPU_L1
  refine ⟨hfull_L1, ?_⟩
  have h1 := q117 (q9 hr hrQ) hPU_L1
  have h2 := q117 q8 hL1U
  have hPU_bd : q111 (q16 * U) ≤ (684 / 100) * (1 - 459 / 1000 : ℝ)⁻¹ :=
    h2.trans (mul_le_mul q115 hnormU (q118 U) (by norm_num))
  have hXdH_bd := q116 hr hrQ
  have hfinal : q111 (X * (d⁄dX ℝ) (q5 r) * (q16 * U)) ≤
      (365 / 10 : ℝ) * ((684 / 100) * (1 - 459 / 1000 : ℝ)⁻¹) :=
    h1.trans (mul_le_mul hXdH_bd hPU_bd (q118 _) (by norm_num))
  have hnum : (365 / 10 : ℝ) * ((684 / 100) * (1 - 459 / 1000 : ℝ)⁻¹) ≤ 465 := by norm_num
  exact hfinal.trans hnum

-- Section 7: Asymptotic sign of a(n) for n >= 68

lemma q52 {a : ℕ → ℤ} (ha : OMA.S_oeis_a358452.IsInvEuler a)
    {r : ℝ} (hr : r ∈ Set.Icc (-60255 / 100000 : ℝ) (-60253 / 100000)) (hrQ : q17 r = 0)
    {n : ℕ} (hn : 1 ≤ n) :
    |(q50 a n : ℝ) - 1 + r⁻¹ ^ n| ≤ 465 * (100 / 66 : ℝ) ^ n := by
  obtain ⟨hL1, hbd⟩ := q112 ha hr hrQ
  have hcoeff := q85 hL1 n
  have hce : coeff n (PowerSeries.map (algebraMap ℚ ℝ) (q2 a) - q22 r) =
      (q50 a n : ℝ) - 1 + r⁻¹ ^ n := by
    rw [map_sub, coeff_map, q2, coeff_mk, if_neg (by omega), q22, coeff_mk, if_neg (by omega), map_intCast]
    push_cast
    ring
  rw [hce] at hcoeff
  have hle : |(q50 a n : ℝ) - 1 + r⁻¹ ^ n| * q23 ^ n ≤ 465 := hcoeff.trans hbd
  change _ * (66 / 100 : ℝ) ^ n ≤ 465 at hle
  have hinv : (66 / 100 : ℝ) ^ n * (100 / 66 : ℝ) ^ n = 1 := by
    rw [← mul_pow]; norm_num
  calc
    |(q50 a n : ℝ) - 1 + r⁻¹ ^ n|
        = |(q50 a n : ℝ) - 1 + r⁻¹ ^ n| * (66 / 100 : ℝ) ^ n * (100 / 66 : ℝ) ^ n := by
          rw [mul_assoc, hinv, mul_one]
    _ ≤ 465 * (100 / 66 : ℝ) ^ n := mul_le_mul_of_nonneg_right hle (by positivity)

lemma q51 {a : ℕ → ℤ} (ha : OMA.S_oeis_a358452.IsInvEuler a)
    {r : ℝ} (hr : r ∈ Set.Icc (-60255 / 100000 : ℝ) (-60253 / 100000)) (hrQ : q17 r = 0)
    {n : ℕ} (hn : 1 ≤ n) :
    |(q50 a n : ℝ)| ≤ 467 * (100000 / 60253 : ℝ) ^ n := by
  have happrox := q52 ha hr hrQ hn
  have hr_abs : (60253 / 100000 : ℝ) ≤ |r| := by
    rw [abs_of_neg (by linarith [hr.2])]
    linarith [hr.2]
  have hrinv_le : |r⁻¹ ^ n| ≤ (100000 / 60253 : ℝ) ^ n := by
    rw [abs_pow, abs_inv]
    refine pow_le_pow_left₀ (by positivity) ?_ n
    rw [show (100000 / 60253 : ℝ) = (60253 / 100000)⁻¹ by norm_num]
    exact (inv_le_inv₀ (by linarith) (by positivity)).mpr hr_abs
  have hbase : (100 / 66 : ℝ) ^ n ≤ (100000 / 60253 : ℝ) ^ n :=
    pow_le_pow_left₀ (by positivity) (by norm_num) n
  have h1_le : (1 : ℝ) ≤ (100000 / 60253 : ℝ) ^ n :=
    one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 100000 / 60253)
  have htri : |(q50 a n : ℝ)| ≤ |(q50 a n : ℝ) - 1 + r⁻¹ ^ n| + 1 + |r⁻¹ ^ n| := by
    have heq : (q50 a n : ℝ) = ((q50 a n : ℝ) - 1 + r⁻¹ ^ n) + 1 - r⁻¹ ^ n := by ring
    conv_lhs => rw [heq]
    calc
      |((q50 a n : ℝ) - 1 + r⁻¹ ^ n) + 1 - r⁻¹ ^ n|
          ≤ |((q50 a n : ℝ) - 1 + r⁻¹ ^ n) + 1| + |r⁻¹ ^ n| := abs_sub _ _
      _ ≤ (|(q50 a n : ℝ) - 1 + r⁻¹ ^ n| + 1) + |r⁻¹ ^ n| := by
            have h1abs : |((q50 a n : ℝ) - 1 + r⁻¹ ^ n) + 1| ≤ |(q50 a n : ℝ) - 1 + r⁻¹ ^ n| + 1 := by
              simpa using abs_add_le ((q50 a n : ℝ) - 1 + r⁻¹ ^ n) 1
            exact add_le_add h1abs le_rfl
  linarith [htri, happrox, hrinv_le, hbase, h1_le]

lemma q110 {a : ℕ → ℤ} (ha : OMA.S_oeis_a358452.IsInvEuler a)
    {r : ℝ} (hr : r ∈ Set.Icc (-60255 / 100000 : ℝ) (-60253 / 100000)) (hrQ : q17 r = 0) :
    ∀ n : ℕ, 1 ≤ n → |(n : ℝ) * (a n : ℝ)| ≤ 934 * (100000 / 60253 : ℝ) ^ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn1
    by_cases hn9 : n ≤ 9
    · have hs := q140 ha hn1 hn9
      have h1 : (1 : ℝ) ≤ (100000 / 60253 : ℝ) ^ n :=
        one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 100000 / 60253)
      linarith
    · have hn10 : 10 ≤ n := by omega
      have hdiv_eq : (n : ℝ) * (a n : ℝ) = (q50 a n : ℝ) -
          ∑ d ∈ n.divisors.erase n, (d : ℝ) * (a d : ℝ) := by
        have hc : (q50 a n : ℝ) = (n : ℝ) * (a n : ℝ) + ∑ d ∈ n.divisors.erase n, (d : ℝ) * (a d : ℝ) := by
          dsimp [q50]
          push_cast
          rw [← Finset.add_sum_erase _ _ (Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩)]
        linarith
      have hdiv_sum : |∑ d ∈ n.divisors.erase n, (d : ℝ) * (a d : ℝ)| ≤
          2802 * (100000 / 60253 : ℝ) ^ (n / 2) := by
        calc
          |∑ d ∈ n.divisors.erase n, (d : ℝ) * (a d : ℝ)|
              ≤ ∑ d ∈ n.divisors.erase n, |(d : ℝ) * (a d : ℝ)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ d ∈ n.divisors.erase n, 934 * (100000 / 60253 : ℝ) ^ d := by
                refine Finset.sum_le_sum fun d hd => ?_
                rw [Finset.mem_erase, Nat.mem_divisors] at hd
                have hd1 : 1 ≤ d := Nat.pos_of_ne_zero (fun h0 => by subst h0; simp_all)
                have hdn : d < n := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hd.2.1) hd.1
                exact ih d hdn hd1
          _ ≤ ∑ d ∈ Ico 1 (n / 2 + 1), 934 * (100000 / 60253 : ℝ) ^ d := by
                refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
                intro d hd
                rw [Finset.mem_erase, Nat.mem_divisors] at hd
                have hd1 : 1 ≤ d := Nat.pos_of_ne_zero (fun h0 => by subst h0; simp_all)
                have hdn : d < n := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hd.2.1) hd.1
                obtain ⟨q, hq⟩ := hd.2.1
                have hq2 : 2 ≤ q := by
                  rcases q with _ | _ | q
                  · simp at hq; omega
                  · simp at hq; omega
                  · omega
                have hle : d ≤ n / 2 := by
                  rw [hq]; exact (Nat.le_div_iff_mul_le (by norm_num)).mpr (by nlinarith)
                exact Finset.mem_Ico.mpr ⟨hd1, by omega⟩
          _ = 934 * ∑ d ∈ Ico 1 (n / 2 + 1), (100000 / 60253 : ℝ) ^ d := by rw [← Finset.mul_sum]
          _ ≤ 934 * (3 * (100000 / 60253 : ℝ) ^ (n / 2)) := by
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                -- sum_{d=1}^{m} B^d = (B^{m+1} - B) / (B - 1) <= (B / (B - 1)) * B^m <= 3 * B^m!
                let B : ℝ := 100000 / 60253
                have hB : 1 < B := by norm_num [B]
                have hgeom : (B - 1) * ∑ d ∈ Ico 1 (n / 2 + 1), B ^ d = B ^ (n / 2 + 1) - B := by
                  have hshift : ∑ d ∈ Ico 1 (n / 2 + 1), B ^ d = ∑ i ∈ range (n / 2), B ^ (i + 1) := by
                    rw [← Nat.Ico_zero_eq_range, ← Finset.sum_Ico_add (fun d => B ^ d) 0 (n / 2) 1]
                    simp [add_comm]
                  have hsub : (∑ i ∈ range (n / 2), B ^ (i + 1)) = (∑ i ∈ range (n / 2 + 1), B ^ i) - 1 := by
                    rw [Finset.sum_range_succ', pow_zero]; ring
                  have hm := geom_sum_mul B (n / 2 + 1)
                  rw [hshift, hsub, mul_sub, mul_one, mul_comm (B - 1) _, hm]
                  ring
                have hle_B : ∑ d ∈ Ico 1 (n / 2 + 1), B ^ d ≤ 3 * B ^ (n / 2) := by
                  have hB1 : 0 < B - 1 := by linarith
                  rw [← mul_le_mul_iff_right₀ hB1, hgeom]
                  have hB_num : B ≤ 3 * (B - 1) := by norm_num [B]
                  nlinarith [show (0 : ℝ) ≤ B ^ (n / 2) by positivity, show B ^ (n / 2 + 1) = B * B ^ (n / 2) by rw [pow_succ']]
                exact hle_B
          _ = 2802 * (100000 / 60253 : ℝ) ^ (n / 2) := by ring
      have hpow5 : (6 : ℝ) ≤ (100000 / 60253 : ℝ) ^ (n - n / 2) := by
        have h5 : (6 : ℝ) ≤ (100000 / 60253 : ℝ) ^ 5 := by norm_num
        exact h5.trans (pow_le_pow_right₀ (by norm_num) (by omega))
      have hdiv_half : 2802 * (100000 / 60253 : ℝ) ^ (n / 2) ≤ 467 * (100000 / 60253 : ℝ) ^ n := by
        have hpow_split : (100000 / 60253 : ℝ) ^ n =
            (100000 / 60253 : ℝ) ^ (n / 2) * (100000 / 60253 : ℝ) ^ (n - n / 2) := by
          rw [← pow_add, show n / 2 + (n - n / 2) = n by omega]
        rw [hpow_split]
        nlinarith [show (0 : ℝ) ≤ (100000 / 60253 : ℝ) ^ (n / 2) by positivity]
      have hc_bd := q51 ha hr hrQ hn1
      rw [hdiv_eq]
      exact (abs_sub _ _).trans (by linarith)

lemma q137 :
    (465 : ℝ) * (100 / 66 : ℝ) ^ 68 + 2802 * (13 / 10 : ℝ) ^ 68 + 1 <
      (100000 / 60255 : ℝ) ^ 68 := by
  norm_num

lemma q108 {n : ℕ} (hn : 68 ≤ n) :
    (465 : ℝ) * (100 / 66 : ℝ) ^ n + 2802 * (100000 / 60253 : ℝ) ^ (n / 2) + 1 <
      (100000 / 60255 : ℝ) ^ n := by
  have hdiv_le_13 : (100000 / 60253 : ℝ) ^ (n / 2) ≤ (13 / 10 : ℝ) ^ n := by
    have hsq : (100000 / 60253 : ℝ) ≤ (13 / 10 : ℝ) ^ 2 := by norm_num
    calc (100000 / 60253 : ℝ) ^ (n / 2)
        ≤ ((13 / 10 : ℝ) ^ 2) ^ (n / 2) := pow_le_pow_left₀ (by positivity) hsq (n / 2)
      _ = (13 / 10 : ℝ) ^ (2 * (n / 2)) := (pow_mul _ _ _).symm
      _ ≤ (13 / 10 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) (by omega)
  suffices hsuff : (465 : ℝ) * (100 / 66 : ℝ) ^ n + 2802 * (13 / 10 : ℝ) ^ n + 1 <
      (100000 / 60255 : ℝ) ^ n by
    linarith [mul_le_mul_of_nonneg_left hdiv_le_13 (by norm_num : (0 : ℝ) ≤ 2802)]
  obtain ⟨k, rfl⟩ : ∃ k, n = 68 + k := ⟨n - 68, by omega⟩
  clear hdiv_le_13 hn
  induction k with
  | zero => simpa using q137
  | succ k ih =>
    have h1 : (100 / 66 : ℝ) ≤ 100000 / 60255 := by norm_num
    have h2 : (13 / 10 : ℝ) ≤ 100000 / 60255 := by norm_num
    have hpow_13 : (13 / 10 : ℝ) ^ (68 + (k + 1)) ≤ (100000 / 60255 : ℝ) * (13 / 10 : ℝ) ^ (68 + k) := by
      rw [show 68 + (k + 1) = (68 + k) + 1 by omega, pow_succ']
      exact mul_le_mul_of_nonneg_right h2 (by positivity)
    have hpow_R : (100 / 66 : ℝ) ^ (68 + (k + 1)) ≤ (100000 / 60255 : ℝ) * (100 / 66 : ℝ) ^ (68 + k) := by
      rw [show 68 + (k + 1) = (68 + k) + 1 by omega, pow_succ']
      exact mul_le_mul_of_nonneg_right h1 (by positivity)
    have hbig : (1 : ℝ) ≤ (100000 / 60255 : ℝ) := by norm_num
    have hmul := mul_lt_mul_of_pos_left ih (by norm_num : (0 : ℝ) < 100000 / 60255)
    have hpow_goal : (100000 / 60255 : ℝ) ^ (68 + (k + 1)) =
        (100000 / 60255 : ℝ) * (100000 / 60255 : ℝ) ^ (68 + k) := by
      rw [show 68 + (k + 1) = (68 + k) + 1 by omega, pow_succ']
    linarith [hpow_13, hpow_R, hmul, hpow_goal]

lemma sign_large {a : ℕ → ℤ} (ha : OMA.S_oeis_a358452.IsInvEuler a)
    {r : ℝ} (hr : r ∈ Set.Icc (-60255 / 100000 : ℝ) (-60253 / 100000)) (hrQ : q17 r = 0)
    {n : ℕ} (hn : 68 ≤ n) :
    Int.sign (a n) + (-1) ^ n = 0 := by
  have happrox := q52 ha hr hrQ (by omega : 1 ≤ n)
  have hdiv_eq : (n : ℝ) * (a n : ℝ) - (-r⁻¹ ^ n) =
      ((q50 a n : ℝ) - 1 + r⁻¹ ^ n) + 1 - ∑ d ∈ n.divisors.erase n, (d : ℝ) * (a d : ℝ) := by
    have hc : (q50 a n : ℝ) = (n : ℝ) * (a n : ℝ) + ∑ d ∈ n.divisors.erase n, (d : ℝ) * (a d : ℝ) := by
      dsimp [q50]; push_cast
      rw [← Finset.add_sum_erase _ _ (Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩)]
    linarith
  have hdiv_bd : |∑ d ∈ n.divisors.erase n, (d : ℝ) * (a d : ℝ)| ≤
      2802 * (100000 / 60253 : ℝ) ^ (n / 2) := by
    calc
      |∑ d ∈ n.divisors.erase n, (d : ℝ) * (a d : ℝ)|
          ≤ ∑ d ∈ n.divisors.erase n, |(d : ℝ) * (a d : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ d ∈ n.divisors.erase n, 934 * (100000 / 60253 : ℝ) ^ d := by
            refine Finset.sum_le_sum fun d hd => ?_
            rw [Finset.mem_erase, Nat.mem_divisors] at hd
            exact q110 ha hr hrQ d (Nat.pos_of_ne_zero (fun h0 => by subst h0; simp_all))
      _ ≤ ∑ d ∈ Ico 1 (n / 2 + 1), 934 * (100000 / 60253 : ℝ) ^ d := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
            intro d hd
            rw [Finset.mem_erase, Nat.mem_divisors] at hd
            have hd1 : 1 ≤ d := Nat.pos_of_ne_zero (fun h0 => by subst h0; simp_all)
            have hdn : d < n := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hd.2.1) hd.1
            obtain ⟨q, hq⟩ := hd.2.1
            have hq2 : 2 ≤ q := by
              rcases q with _ | _ | q
              · simp at hq; omega
              · simp at hq; omega
              · omega
            have hle : d ≤ n / 2 := by rw [hq]; exact (Nat.le_div_iff_mul_le (by norm_num)).mpr (by nlinarith)
            exact Finset.mem_Ico.mpr ⟨hd1, by omega⟩
      _ = 934 * ∑ d ∈ Ico 1 (n / 2 + 1), (100000 / 60253 : ℝ) ^ d := by rw [← Finset.mul_sum]
      _ ≤ 934 * (3 * (100000 / 60253 : ℝ) ^ (n / 2)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            let B : ℝ := 100000 / 60253
            have hgeom : (B - 1) * ∑ d ∈ Ico 1 (n / 2 + 1), B ^ d = B ^ (n / 2 + 1) - B := by
              have hshift : ∑ d ∈ Ico 1 (n / 2 + 1), B ^ d = ∑ i ∈ range (n / 2), B ^ (i + 1) := by
                rw [← Nat.Ico_zero_eq_range, ← Finset.sum_Ico_add (fun d => B ^ d) 0 (n / 2) 1]
                simp [add_comm]
              have hsub : (∑ i ∈ range (n / 2), B ^ (i + 1)) = (∑ i ∈ range (n / 2 + 1), B ^ i) - 1 := by
                rw [Finset.sum_range_succ', pow_zero]; ring
              have hm := geom_sum_mul B (n / 2 + 1)
              rw [hshift, hsub, mul_sub, mul_one, mul_comm (B - 1) _, hm]
              ring
            have hB1 : 0 < B - 1 := by norm_num [B]
            rw [← mul_le_mul_iff_right₀ hB1, hgeom]
            have hB_num : B ≤ 3 * (B - 1) := by norm_num [B]
            nlinarith [show (0 : ℝ) ≤ B ^ (n / 2) by positivity, show B ^ (n / 2 + 1) = B * B ^ (n / 2) by rw [pow_succ']]
      _ = 2802 * (100000 / 60253 : ℝ) ^ (n / 2) := by ring
  have herr : |(n : ℝ) * (a n : ℝ) - (-r⁻¹ ^ n)| < (100000 / 60255 : ℝ) ^ n := by
    have htri : |(n : ℝ) * (a n : ℝ) - (-r⁻¹ ^ n)| ≤
        |(q50 a n : ℝ) - 1 + r⁻¹ ^ n| + |∑ d ∈ n.divisors.erase n, (d : ℝ) * (a d : ℝ)| + 1 := by
      rw [hdiv_eq]
      calc
        |((q50 a n : ℝ) - 1 + r⁻¹ ^ n) + 1 - ∑ d ∈ n.divisors.erase n, (d : ℝ) * (a d : ℝ)|
            ≤ |((q50 a n : ℝ) - 1 + r⁻¹ ^ n) + 1| + |∑ d ∈ n.divisors.erase n, (d : ℝ) * (a d : ℝ)| := abs_sub _ _
        _ ≤ |(q50 a n : ℝ) - 1 + r⁻¹ ^ n| + 1 + |∑ d ∈ n.divisors.erase n, (d : ℝ) * (a d : ℝ)| := by
              have h1abs : |((q50 a n : ℝ) - 1 + r⁻¹ ^ n) + 1| ≤ |(q50 a n : ℝ) - 1 + r⁻¹ ^ n| + 1 := by
                simpa using abs_add_le ((q50 a n : ℝ) - 1 + r⁻¹ ^ n) 1
              exact add_le_add h1abs le_rfl
        _ = |(q50 a n : ℝ) - 1 + r⁻¹ ^ n| + |∑ d ∈ n.divisors.erase n, (d : ℝ) * (a d : ℝ)| + 1 := by ring
    linarith [htri, happrox, hdiv_bd, q108 hn]
  have hr_neg : r < 0 := by linarith [hr.2]
  have hr_abs : |r| ≤ 60255 / 100000 := abs_le.mpr ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hmain_mag : (100000 / 60255 : ℝ) ^ n ≤ (-r)⁻¹ ^ n := by
    refine pow_le_pow_left₀ (by positivity) ?_ n
    have hpos : 0 < -r := neg_pos.mpr hr_neg
    have hle : -r ≤ 60255 / 100000 := by linarith [hr.1]
    rw [show (100000 / 60255 : ℝ) = (60255 / 100000)⁻¹ by norm_num]
    exact (inv_le_inv₀ (by positivity) hpos).mpr hle
  have hr_pow : -r⁻¹ ^ n = (-1 : ℝ) ^ (n + 1) * (-r)⁻¹ ^ n := by
    have he : r⁻¹ = -((-r)⁻¹) := by field_simp [hr_neg.ne]
    rw [he, neg_eq_neg_one_mul ((-r)⁻¹), mul_pow, pow_succ' (-1 : ℝ) n]
    ring
  rw [hr_pow] at herr
  have h_even_or_odd := Nat.even_or_odd n
  rcases h_even_or_odd with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hm1 : (-1 : ℝ) ^ (k + k + 1) = -1 := by
      rw [show k + k + 1 = 2 * k + 1 by omega, pow_add, pow_mul]; norm_num
    rw [hm1, neg_one_mul] at herr
    have hneg_prod : (↑(k + k) : ℝ) * (a (k + k) : ℝ) < 0 := by
      have := (abs_lt.mp herr).2
      linarith
    have hpos_n : (0 : ℝ) < (↑(k + k) : ℝ) := by exact_mod_cast (by omega : 0 < k + k)
    have ha_neg : (a (k + k) : ℝ) < 0 := by nlinarith
    have ha_negZ : a (k + k) < 0 := by exact_mod_cast ha_neg
    rw [Int.sign_eq_neg_one_of_neg ha_negZ, show (-1 : ℤ) ^ (k + k) = 1 by
      rw [show k + k = 2 * k by omega, pow_mul]; norm_num]
    ring
  · have hm1 : (-1 : ℝ) ^ (2 * k + 1 + 1) = 1 := by
      rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, pow_mul]; norm_num
    rw [hm1, one_mul] at herr
    have hpos_prod : 0 < (↑(2 * k + 1) : ℝ) * (a (2 * k + 1) : ℝ) := by
      have := (abs_lt.mp herr).1
      linarith
    have hpos_n : (0 : ℝ) < (↑(2 * k + 1) : ℝ) := by positivity
    have ha_pos : 0 < (a (2 * k + 1) : ℝ) := by nlinarith
    have ha_posZ : 0 < a (2 * k + 1) := by exact_mod_cast ha_pos
    rw [Int.sign_eq_one_of_pos ha_posZ, show (-1 : ℤ) ^ (2 * k + 1) = -1 by
      rw [pow_add, pow_mul]; norm_num]
    ring

end OMA.OeisA358452

theorem OMA.solution : type_of% @OMA.S_oeis_a358452.main := by
  intro a ha n hn
  by_cases hn67 : n ≤ 67
  · exact OMA.OeisA358452.sign_small ha hn hn67
  · obtain ⟨r, hr, hrQ⟩ := OMA.OeisA358452.exists_root_Q
    exact OMA.OeisA358452.sign_large ha hr hrQ (by omega)



