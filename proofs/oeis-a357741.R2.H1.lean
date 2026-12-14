import OMAReductions.R_oeis_a357741_R2

/-
Factorization cancellation follows the merged reductions/oeis-a357741.R2.lean.
The small-prime factorial-gcd test is adapted from the merged proofs/oeis-a245526.lean.
Both sources are licensed under Apache-2.0.
-/

open OMA.S_oeis_a357741

namespace SemiCert

def hits (p n : ℕ) : Prop := p ∣ n ∧ p*p ≤ n
def repeated (p n : ℕ) : Prop := p*p ∣ n ∧ p*p*p ≤ n

private lemma sorted_factors {n : ℕ} (h : IsSemiprime n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ n = p*q := by
  obtain ⟨p,q,hp,hq,h⟩ := h
  rcases le_total p q with w | w
  · exact ⟨p,q,hp,hq,w,h⟩
  · exact ⟨q,p,hq,hp,w,h.trans (Nat.mul_comm _ _)⟩

theorem semi_spec (n : ℕ) : IsSemiprime n ↔
    (∃! p : ℕ, p.Prime ∧ hits p n) ∧ ¬ ∃ p : ℕ, p.Prime ∧ repeated p n := by
  constructor
  · intro hs
    obtain ⟨p,q,hp,hq,le,rfl⟩ := sorted_factors hs
    have unique (r : ℕ) (hr : r.Prime) (hi : hits r (p*q)) : r = p := by
      rcases hr.dvd_mul.mp hi.1 with d | d
      · exact (Nat.prime_dvd_prime_iff_eq hr hp).mp d
      · have e := (Nat.prime_dvd_prime_iff_eq hr hq).mp d
        subst r
        have b := hi.2
        exact le_antisymm ((mul_le_mul_iff_left₀ hq.pos).mp b) le
    refine ⟨⟨p,⟨hp,dvd_mul_right _ _,Nat.mul_le_mul_left _ le⟩,
      fun r h => unique r h.1 h.2⟩,?_⟩
    rintro ⟨r,hr,h⟩
    obtain ⟨d,hd⟩ := h.1
    have powle := h.2
    have rpos := hr.pos
    have e := unique r hr ⟨⟨r*d,by simpa only [Nat.mul_assoc] using hd⟩,by nlinarith⟩
    subst r
    have eq : q = p*d := Nat.eq_of_mul_eq_mul_left hp.pos (by simpa only [Nat.mul_assoc] using hd)
    have pq := (Nat.prime_dvd_prime_iff_eq hp hq).mp ⟨d,eq⟩
    subst q
    have := hp.two_le
    nlinarith [Nat.mul_self_le_mul_self this, Nat.mul_le_mul_right (p*p) this]
  · rintro ⟨⟨p,⟨hp,hit⟩,only⟩,no⟩
    obtain ⟨q,rfl⟩ := hit.1
    have le : p ≤ q := (mul_le_mul_iff_right₀ hp.pos).mp hit.2
    have h2 := hp.two_le
    refine ⟨p,q,hp,?_,rfl⟩
    by_contra nq
    let r := q.minFac
    have hr : r.Prime := Nat.minFac_prime (by omega)
    have hrd : r ∣ q := Nat.minFac_dvd q
    have sq : r*r ≤ q := by simpa [r,pow_two] using Nat.minFac_sq_le_self (by omega) nq
    have hqp : q ≤ p*q := Nat.le_mul_of_pos_left _ hp.pos
    have e := only r ⟨hr,dvd_mul_of_dvd_right hrd p,sq.trans hqp⟩
    change r = p at e
    rw [e] at sq hrd
    apply no
    refine ⟨p,hp,Nat.mul_dvd_mul_left p hrd,?_⟩
    simpa only [Nat.mul_comm (p*p) p] using Nat.mul_le_mul_left p sq

def geom (d k : ℕ) : ℕ := ((1 <<< (d*k)) - 1) / ((1 <<< d) - 1)

lemma geom_sum {d : ℕ} (hd : 0 < d) (k : ℕ) :
    geom d k = ∑ j ∈ Finset.range k, (2^d : ℕ)^j := by
  have h : 1 < (2:ℕ)^d := one_lt_pow₀ (by decide) (by omega)
  simpa [geom,Nat.shiftLeft_eq,pow_mul] using (Nat.geomSum_eq h k).symm

lemma geom_bit {d : ℕ} (hd : 0 < d) (k i : ℕ) :
    (geom d k).testBit i = true ↔ ∃ j < k, i = d*j := by
  induction k generalizing i with
  | zero => simp [geom]
  | succ k ih =>
    have h : 1 < (2:ℕ)^d := one_lt_pow₀ (by decide) (by omega)
    have step : geom d (k+1) = (geom d k <<< d) ||| 1 := by
      rw [← Nat.shiftLeft_add_eq_or_of_lt h,geom_sum hd,geom_sum hd,Nat.shiftLeft_eq,
        Finset.sum_range_succ',Finset.sum_mul]
      simp only [pow_zero,pow_succ]
    rw [step,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftLeft,Bool.and_eq_true,
      decide_eq_true_eq,ih,Nat.testBit_one_eq_true_iff_self_eq_zero]
    constructor
    · rintro (⟨le,j,hj,e⟩ | rfl)
      · exact ⟨j+1,by omega,by rw [Nat.mul_succ]; omega⟩
      · exact ⟨0,by omega,by simp⟩
    · rintro ⟨j,hj,rfl⟩
      cases j with
      | zero => simp
      | succ j => exact Or.inl ⟨by rw [Nat.mul_succ]; omega,j,by omega,by rw [Nat.mul_succ]; omega⟩

def strike (a w d lower : ℕ) : ℕ :=
  if a+w ≤ lower then 0 else
    let cut := lower-a
    ((geom d (w/d+2) >>> (a%d + cut)) <<< cut)

lemma strike_bit {a w d low i : ℕ} (hd : 0 < d) (hi : i < w) :
    (strike a w d low).testBit i = true ↔ d ∣ a+i ∧ low ≤ a+i := by
  unfold strike
  split
  · simp only [Nat.zero_testBit,Bool.false_eq_true,false_iff,not_and]
    omega
  · simp only [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,Nat.testBit_shiftRight,geom_bit hd]
    have lim := Nat.mod_lt w hd
    have rem := Nat.mod_lt a hd
    have div := Nat.mod_add_div w d
    have em : d ∣ a%d+i ↔ d ∣ a+i := by simp only [Nat.dvd_iff_mod_eq_zero,Nat.mod_add_mod]
    constructor
    · rintro ⟨h,j,_,eq⟩
      exact ⟨em.mp ⟨j,by omega⟩,by omega⟩
    · rintro ⟨dvd,lo⟩
      obtain ⟨j,hj⟩ := em.mpr dvd
      refine ⟨by omega,j,?_,by omega⟩
      by_contra! bad
      have mul := Nat.mul_le_mul_left d bad
      rw [Nat.mul_add,Nat.mul_two] at mul
      omega

-- The first bitmap records a hit. The second records two distinct hits or a repeated factor.
def scan (a w : ℕ) : List ℕ → ℕ × ℕ
  | [] => (0,0)
  | p :: ps =>
    let s := scan a w ps
    let h := strike a w p (p*p)
    (s.1 ||| h, s.2 ||| (s.1 &&& h) ||| strike a w (p*p) (p*p*p))

def flags (ps : List ℕ) (a w : ℕ) : ℕ :=
  let s := scan a w ps
  s.1 ^^^ (s.1 &&& s.2)

lemma scan_spec (ps : List ℕ) (hnd : ps.Nodup) (hp : ∀ p ∈ ps, 0 < p)
    {a w i : ℕ} (hi : i < w) :
    ((scan a w ps).1.testBit i = true ↔ ∃ p ∈ ps, hits p (a+i)) ∧
    ((scan a w ps).2.testBit i = true ↔ (∃ p ∈ ps, repeated p (a+i)) ∨
      ∃ p ∈ ps, ∃ q ∈ ps, p ≠ q ∧ hits p (a+i) ∧ hits q (a+i)) := by
  induction ps with
  | nil => simp [scan]
  | cons p ps ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp hnd
    have pos := hp p List.mem_cons_self
    obtain ⟨ha,hb⟩ := ih nd (fun r hr => hp r (List.mem_cons_of_mem _ hr))
    simp only [scan,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_and,Bool.and_eq_true,
      ha,hb,strike_bit pos hi,strike_bit (Nat.mul_pos pos pos) hi,List.mem_cons]
    change ((_ ∨ hits p (a+i)) ↔ _) ∧ (((_ ∨ _ ∧ hits p (a+i)) ∨ repeated p (a+i)) ↔ _)
    grind

def smallPrime (n : ℕ) : Bool :=
  if n ≤ 57 then decide n.Prime else n.gcd 40526919504877216755680601905432322134980384796226602145184481280000000000000 == 1

lemma smallPrime_spec {n : ℕ} (hc : n < 3200) : smallPrime n = true ↔ n.Prime := by
  unfold smallPrime
  split
  · simp
  · rename_i large
    simp only [beq_iff_eq]
    change n.Coprime (Nat.factorial 57) ↔ n.Prime
    constructor
    · intro free
      have cut := (Nat.coprime_factorial_iff (by omega : n ≠ 1)).mp free
      refine Nat.prime_def_le_sqrt.mpr ⟨by omega,?_⟩
      intro t ht hs dv
      have bound : n.sqrt < 57 := Nat.sqrt_lt.mpr (by omega)
      have le := Nat.minFac_le_of_dvd ht dv
      omega
    · exact fun h => h.coprime_factorial_of_lt (by omega)

def covers (a b : ℕ) (ps : List ℕ) : Prop :=
  ps.Nodup ∧ ∀ p, p ∈ ps ↔ a ≤ p ∧ p < b ∧ p.Prime

lemma covers_join {a b c : ℕ} {xs ys : List ℕ} (ab : a ≤ b) (bc : b ≤ c)
    (x : covers a b xs) (y : covers b c ys) : covers a c (xs ++ ys) := by
  obtain ⟨nd,mem⟩ := x
  obtain ⟨nd',mem'⟩ := y
  constructor
  · apply List.Nodup.append nd nd'
    intro p h h'
    have := (mem p).mp h
    have := (mem' p).mp h'
    omega
  · intro p
    rw [List.mem_append,mem,mem']
    grind

lemma covers_leaf {a : ℕ} (ps : List ℕ) (hb : a+64 ≤ 3200) (nd : ps.Nodup)
    (inrange : ps.all (fun p => decide (a ≤ p ∧ p < a+64)) = true)
    (bits : ∀ i : Fin 64, ps.contains (a+i.val) = smallPrime (a+i.val)) :
    covers a (a+64) ps := by
  refine ⟨nd,?_⟩
  intro p
  by_cases h : a ≤ p ∧ p < a+64
  · have b := bits ⟨p-a,by omega⟩
    change ps.contains (a+(p-a)) = smallPrime (a+(p-a)) at b
    rw [show a+(p-a)=p by omega] at b
    have iff := smallPrime_spec (n:=p) (by omega)
    rw [← b,List.contains_iff_mem] at iff
    tauto
  · have out : p ∉ ps := fun hm => h (of_decide_eq_true (List.all_eq_true.mp inrange p hm))
    tauto

def primes0 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61]
lemma cover0 : covers 0 64 primes0 := covers_leaf _ (by decide) (by decide) (by decide) (by decide +kernel)

def primes1 : List ℕ := [67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127]
lemma cover1 : covers 64 128 primes1 := covers_leaf _ (by decide) (by decide) (by decide) (by decide +kernel)

def primes2 : List ℕ := [131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191]
lemma cover2 : covers 128 192 primes2 := covers_leaf _ (by decide) (by decide) (by decide) (by decide +kernel)

def primes3 : List ℕ := [193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251]
lemma cover3 : covers 192 256 primes3 := covers_leaf _ (by decide) (by decide) (by decide) (by decide +kernel)

def primes4 : List ℕ := [257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317]
lemma cover4 : covers 256 320 primes4 := covers_leaf _ (by decide) (by decide) (by decide) (by decide +kernel)

def primes5 : List ℕ := [331, 337, 347, 349, 353, 359, 367, 373, 379, 383]
lemma cover5 : covers 320 384 primes5 := covers_leaf _ (by decide) (by decide) (by decide) (by decide +kernel)

def primes6 : List ℕ := [389, 397, 401, 409, 419, 421, 431, 433, 439, 443]
lemma cover6 : covers 384 448 primes6 := covers_leaf _ (by decide) (by decide) (by decide) (by decide +kernel)

def primes7 : List ℕ := [449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509]
lemma cover7 : covers 448 512 primes7 := covers_leaf _ (by decide) (by decide) (by decide) (by decide +kernel)

def primes8 : List ℕ := [521, 523, 541, 547, 557, 563, 569, 571]
lemma cover8 : covers 512 576 primes8 := covers_leaf _ (by decide) (by decide) (by decide) (by decide +kernel)

def primes9 : List ℕ := [577, 587, 593, 599, 601, 607, 613, 617, 619, 631]
lemma cover9 : covers 576 640 primes9 := covers_leaf _ (by decide) (by decide) (by decide) (by decide +kernel)

def primes10 : List ℕ := [641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701]
lemma cover10 : covers 640 704 primes10 := covers_leaf _ (by decide) (by decide) (by decide) (by decide +kernel)

def primes11 : List ℕ := [709, 719, 727, 733, 739, 743, 751, 757, 761]
lemma cover11 : covers 704 768 primes11 := covers_leaf _ (by decide) (by decide) (by decide) (by decide +kernel)

def primes12 : List ℕ := [769, 773, 787, 797, 809, 811, 821, 823, 827, 829]
lemma cover12 : covers 768 832 primes12 := covers_leaf _ (by decide) (by decide) (by decide) (by decide +kernel)

def primes13 : List ℕ := [839, 853, 857, 859, 863, 877, 881, 883, 887]
lemma cover13 : covers 832 896 primes13 := covers_leaf _ (by decide) (by decide) (by decide) (by decide +kernel)

def primes14 : List ℕ := [907, 911, 919, 929, 937, 941, 947, 953]
lemma cover14 : covers 896 960 primes14 := covers_leaf _ (by decide) (by decide) (by decide) (by decide +kernel)

def primes15 : List ℕ := [967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021]
lemma cover15 : covers 960 1024 primes15 := covers_leaf _ (by decide) (by decide) (by decide) (by decide +kernel)

def primes16 : List ℕ := [1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087]
lemma cover16 : covers 1024 1088 primes16 := covers_leaf _ (by decide) (by decide) (by decide) (by decide +kernel)

def primes17 : List ℕ := [1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151]
lemma cover17 : covers 1088 1152 primes17 := covers_leaf _ (by decide) (by decide) (by decide) (by decide +kernel)

def primes18 : List ℕ := [1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213]
lemma cover18 : covers 1152 1216 primes18 := covers_leaf _ (by decide) (by decide) (by decide) (by decide +kernel)

def primes19 : List ℕ := [1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279]
lemma cover19 : covers 1216 1280 primes19 := covers_leaf _ (by decide) (by decide) (by decide) (by decide +kernel)

def primes20 : List ℕ := [1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327]
lemma cover20 : covers 1280 1344 primes20 := covers_leaf _ (by decide) (by decide) (by decide) (by decide +kernel)

def primes21 : List ℕ := [1361, 1367, 1373, 1381, 1399]
lemma cover21 : covers 1344 1408 primes21 := covers_leaf _ (by decide) (by decide) (by decide) (by decide +kernel)

def primes22 : List ℕ := [1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471]
lemma cover22 : covers 1408 1472 primes22 := covers_leaf _ (by decide) (by decide) (by decide) (by decide +kernel)

def primes23 : List ℕ := [1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531]
lemma cover23 : covers 1472 1536 primes23 := covers_leaf _ (by decide) (by decide) (by decide) (by decide +kernel)

def primes24 : List ℕ := [1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597]
lemma cover24 : covers 1536 1600 primes24 := covers_leaf _ (by decide) (by decide) (by decide) (by decide +kernel)

def primes25 : List ℕ := [1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663]
lemma cover25 : covers 1600 1664 primes25 := covers_leaf _ (by decide) (by decide) (by decide) (by decide +kernel)

def primes26 : List ℕ := [1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723]
lemma cover26 : covers 1664 1728 primes26 := covers_leaf _ (by decide) (by decide) (by decide) (by decide +kernel)

def primes27 : List ℕ := [1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789]
lemma cover27 : covers 1728 1792 primes27 := covers_leaf _ (by decide) (by decide) (by decide) (by decide +kernel)

def primes28 : List ℕ := [1801, 1811, 1823, 1831, 1847]
lemma cover28 : covers 1792 1856 primes28 := covers_leaf _ (by decide) (by decide) (by decide) (by decide +kernel)

def primes29 : List ℕ := [1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913]
lemma cover29 : covers 1856 1920 primes29 := covers_leaf _ (by decide) (by decide) (by decide) (by decide +kernel)

def primes30 : List ℕ := [1931, 1933, 1949, 1951, 1973, 1979]
lemma cover30 : covers 1920 1984 primes30 := covers_leaf _ (by decide) (by decide) (by decide) (by decide +kernel)

def primes31 : List ℕ := [1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039]
lemma cover31 : covers 1984 2048 primes31 := covers_leaf _ (by decide) (by decide) (by decide) (by decide +kernel)

def primes32 : List ℕ := [2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111]
lemma cover32 : covers 2048 2112 primes32 := covers_leaf _ (by decide) (by decide) (by decide) (by decide +kernel)

def primes33 : List ℕ := [2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161]
lemma cover33 : covers 2112 2176 primes33 := covers_leaf _ (by decide) (by decide) (by decide) (by decide +kernel)

def primes34 : List ℕ := [2179, 2203, 2207, 2213, 2221, 2237, 2239]
lemma cover34 : covers 2176 2240 primes34 := covers_leaf _ (by decide) (by decide) (by decide) (by decide +kernel)

def primes35 : List ℕ := [2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297]
lemma cover35 : covers 2240 2304 primes35 := covers_leaf _ (by decide) (by decide) (by decide) (by decide +kernel)

def primes36 : List ℕ := [2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357]
lemma cover36 : covers 2304 2368 primes36 := covers_leaf _ (by decide) (by decide) (by decide) (by decide +kernel)

def primes37 : List ℕ := [2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423]
lemma cover37 : covers 2368 2432 primes37 := covers_leaf _ (by decide) (by decide) (by decide) (by decide +kernel)

def primes38 : List ℕ := [2437, 2441, 2447, 2459, 2467, 2473, 2477]
lemma cover38 : covers 2432 2496 primes38 := covers_leaf _ (by decide) (by decide) (by decide) (by decide +kernel)

def primes39 : List ℕ := [2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557]
lemma cover39 : covers 2496 2560 primes39 := covers_leaf _ (by decide) (by decide) (by decide) (by decide +kernel)

def primes40 : List ℕ := [2579, 2591, 2593, 2609, 2617, 2621]
lemma cover40 : covers 2560 2624 primes40 := covers_leaf _ (by decide) (by decide) (by decide) (by decide +kernel)

def primes41 : List ℕ := [2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687]
lemma cover41 : covers 2624 2688 primes41 := covers_leaf _ (by decide) (by decide) (by decide) (by decide +kernel)

def primes42 : List ℕ := [2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749]
lemma cover42 : covers 2688 2752 primes42 := covers_leaf _ (by decide) (by decide) (by decide) (by decide +kernel)

def primes43 : List ℕ := [2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803]
lemma cover43 : covers 2752 2816 primes43 := covers_leaf _ (by decide) (by decide) (by decide) (by decide +kernel)

def primes44 : List ℕ := [2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879]
lemma cover44 : covers 2816 2880 primes44 := covers_leaf _ (by decide) (by decide) (by decide) (by decide +kernel)

def primes45 : List ℕ := [2887, 2897, 2903, 2909, 2917, 2927, 2939]
lemma cover45 : covers 2880 2944 primes45 := covers_leaf _ (by decide) (by decide) (by decide) (by decide +kernel)

def primes46 : List ℕ := [2953, 2957, 2963, 2969, 2971, 2999, 3001]
lemma cover46 : covers 2944 3008 primes46 := covers_leaf _ (by decide) (by decide) (by decide) (by decide +kernel)

def primes47 : List ℕ := [3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067]
lemma cover47 : covers 3008 3072 primes47 := covers_leaf _ (by decide) (by decide) (by decide) (by decide +kernel)

def primes48 : List ℕ := [3079, 3083, 3089, 3109, 3119, 3121]
lemma cover48 : covers 3072 3136 primes48 := covers_leaf _ (by decide) (by decide) (by decide) (by decide +kernel)

def primes49 : List ℕ := [3137, 3163, 3167, 3169, 3181, 3187, 3191]
lemma cover49 : covers 3136 3200 primes49 := covers_leaf _ (by decide) (by decide) (by decide) (by decide +kernel)

def primesgroup1_3 := primes1 ++ primes2
lemma covergroup1_3 : covers 64 192 primesgroup1_3 := covers_join (by decide) (by decide) cover1 cover2

def primesgroup0_3 := primes0 ++ primesgroup1_3
lemma covergroup0_3 : covers 0 192 primesgroup0_3 := covers_join (by decide) (by decide) cover0 covergroup1_3

def primesgroup4_6 := primes4 ++ primes5
lemma covergroup4_6 : covers 256 384 primesgroup4_6 := covers_join (by decide) (by decide) cover4 cover5

def primesgroup3_6 := primes3 ++ primesgroup4_6
lemma covergroup3_6 : covers 192 384 primesgroup3_6 := covers_join (by decide) (by decide) cover3 covergroup4_6

def primesgroup0_6 := primesgroup0_3 ++ primesgroup3_6
lemma covergroup0_6 : covers 0 384 primesgroup0_6 := covers_join (by decide) (by decide) covergroup0_3 covergroup3_6

def primesgroup7_9 := primes7 ++ primes8
lemma covergroup7_9 : covers 448 576 primesgroup7_9 := covers_join (by decide) (by decide) cover7 cover8

def primesgroup6_9 := primes6 ++ primesgroup7_9
lemma covergroup6_9 : covers 384 576 primesgroup6_9 := covers_join (by decide) (by decide) cover6 covergroup7_9

def primesgroup10_12 := primes10 ++ primes11
lemma covergroup10_12 : covers 640 768 primesgroup10_12 := covers_join (by decide) (by decide) cover10 cover11

def primesgroup9_12 := primes9 ++ primesgroup10_12
lemma covergroup9_12 : covers 576 768 primesgroup9_12 := covers_join (by decide) (by decide) cover9 covergroup10_12

def primesgroup6_12 := primesgroup6_9 ++ primesgroup9_12
lemma covergroup6_12 : covers 384 768 primesgroup6_12 := covers_join (by decide) (by decide) covergroup6_9 covergroup9_12

def primesgroup0_12 := primesgroup0_6 ++ primesgroup6_12
lemma covergroup0_12 : covers 0 768 primesgroup0_12 := covers_join (by decide) (by decide) covergroup0_6 covergroup6_12

def primesgroup13_15 := primes13 ++ primes14
lemma covergroup13_15 : covers 832 960 primesgroup13_15 := covers_join (by decide) (by decide) cover13 cover14

def primesgroup12_15 := primes12 ++ primesgroup13_15
lemma covergroup12_15 : covers 768 960 primesgroup12_15 := covers_join (by decide) (by decide) cover12 covergroup13_15

def primesgroup16_18 := primes16 ++ primes17
lemma covergroup16_18 : covers 1024 1152 primesgroup16_18 := covers_join (by decide) (by decide) cover16 cover17

def primesgroup15_18 := primes15 ++ primesgroup16_18
lemma covergroup15_18 : covers 960 1152 primesgroup15_18 := covers_join (by decide) (by decide) cover15 covergroup16_18

def primesgroup12_18 := primesgroup12_15 ++ primesgroup15_18
lemma covergroup12_18 : covers 768 1152 primesgroup12_18 := covers_join (by decide) (by decide) covergroup12_15 covergroup15_18

def primesgroup19_21 := primes19 ++ primes20
lemma covergroup19_21 : covers 1216 1344 primesgroup19_21 := covers_join (by decide) (by decide) cover19 cover20

def primesgroup18_21 := primes18 ++ primesgroup19_21
lemma covergroup18_21 : covers 1152 1344 primesgroup18_21 := covers_join (by decide) (by decide) cover18 covergroup19_21

def primesgroup21_23 := primes21 ++ primes22
lemma covergroup21_23 : covers 1344 1472 primesgroup21_23 := covers_join (by decide) (by decide) cover21 cover22

def primesgroup23_25 := primes23 ++ primes24
lemma covergroup23_25 : covers 1472 1600 primesgroup23_25 := covers_join (by decide) (by decide) cover23 cover24

def primesgroup21_25 := primesgroup21_23 ++ primesgroup23_25
lemma covergroup21_25 : covers 1344 1600 primesgroup21_25 := covers_join (by decide) (by decide) covergroup21_23 covergroup23_25

def primesgroup18_25 := primesgroup18_21 ++ primesgroup21_25
lemma covergroup18_25 : covers 1152 1600 primesgroup18_25 := covers_join (by decide) (by decide) covergroup18_21 covergroup21_25

def primesgroup12_25 := primesgroup12_18 ++ primesgroup18_25
lemma covergroup12_25 : covers 768 1600 primesgroup12_25 := covers_join (by decide) (by decide) covergroup12_18 covergroup18_25

def primesgroup0_25 := primesgroup0_12 ++ primesgroup12_25
lemma covergroup0_25 : covers 0 1600 primesgroup0_25 := covers_join (by decide) (by decide) covergroup0_12 covergroup12_25

def primesgroup26_28 := primes26 ++ primes27
lemma covergroup26_28 : covers 1664 1792 primesgroup26_28 := covers_join (by decide) (by decide) cover26 cover27

def primesgroup25_28 := primes25 ++ primesgroup26_28
lemma covergroup25_28 : covers 1600 1792 primesgroup25_28 := covers_join (by decide) (by decide) cover25 covergroup26_28

def primesgroup29_31 := primes29 ++ primes30
lemma covergroup29_31 : covers 1856 1984 primesgroup29_31 := covers_join (by decide) (by decide) cover29 cover30

def primesgroup28_31 := primes28 ++ primesgroup29_31
lemma covergroup28_31 : covers 1792 1984 primesgroup28_31 := covers_join (by decide) (by decide) cover28 covergroup29_31

def primesgroup25_31 := primesgroup25_28 ++ primesgroup28_31
lemma covergroup25_31 : covers 1600 1984 primesgroup25_31 := covers_join (by decide) (by decide) covergroup25_28 covergroup28_31

def primesgroup32_34 := primes32 ++ primes33
lemma covergroup32_34 : covers 2048 2176 primesgroup32_34 := covers_join (by decide) (by decide) cover32 cover33

def primesgroup31_34 := primes31 ++ primesgroup32_34
lemma covergroup31_34 : covers 1984 2176 primesgroup31_34 := covers_join (by decide) (by decide) cover31 covergroup32_34

def primesgroup35_37 := primes35 ++ primes36
lemma covergroup35_37 : covers 2240 2368 primesgroup35_37 := covers_join (by decide) (by decide) cover35 cover36

def primesgroup34_37 := primes34 ++ primesgroup35_37
lemma covergroup34_37 : covers 2176 2368 primesgroup34_37 := covers_join (by decide) (by decide) cover34 covergroup35_37

def primesgroup31_37 := primesgroup31_34 ++ primesgroup34_37
lemma covergroup31_37 : covers 1984 2368 primesgroup31_37 := covers_join (by decide) (by decide) covergroup31_34 covergroup34_37

def primesgroup25_37 := primesgroup25_31 ++ primesgroup31_37
lemma covergroup25_37 : covers 1600 2368 primesgroup25_37 := covers_join (by decide) (by decide) covergroup25_31 covergroup31_37

def primesgroup38_40 := primes38 ++ primes39
lemma covergroup38_40 : covers 2432 2560 primesgroup38_40 := covers_join (by decide) (by decide) cover38 cover39

def primesgroup37_40 := primes37 ++ primesgroup38_40
lemma covergroup37_40 : covers 2368 2560 primesgroup37_40 := covers_join (by decide) (by decide) cover37 covergroup38_40

def primesgroup41_43 := primes41 ++ primes42
lemma covergroup41_43 : covers 2624 2752 primesgroup41_43 := covers_join (by decide) (by decide) cover41 cover42

def primesgroup40_43 := primes40 ++ primesgroup41_43
lemma covergroup40_43 : covers 2560 2752 primesgroup40_43 := covers_join (by decide) (by decide) cover40 covergroup41_43

def primesgroup37_43 := primesgroup37_40 ++ primesgroup40_43
lemma covergroup37_43 : covers 2368 2752 primesgroup37_43 := covers_join (by decide) (by decide) covergroup37_40 covergroup40_43

def primesgroup44_46 := primes44 ++ primes45
lemma covergroup44_46 : covers 2816 2944 primesgroup44_46 := covers_join (by decide) (by decide) cover44 cover45

def primesgroup43_46 := primes43 ++ primesgroup44_46
lemma covergroup43_46 : covers 2752 2944 primesgroup43_46 := covers_join (by decide) (by decide) cover43 covergroup44_46

def primesgroup46_48 := primes46 ++ primes47
lemma covergroup46_48 : covers 2944 3072 primesgroup46_48 := covers_join (by decide) (by decide) cover46 cover47

def primesgroup48_50 := primes48 ++ primes49
lemma covergroup48_50 : covers 3072 3200 primesgroup48_50 := covers_join (by decide) (by decide) cover48 cover49

def primesgroup46_50 := primesgroup46_48 ++ primesgroup48_50
lemma covergroup46_50 : covers 2944 3200 primesgroup46_50 := covers_join (by decide) (by decide) covergroup46_48 covergroup48_50

def primesgroup43_50 := primesgroup43_46 ++ primesgroup46_50
lemma covergroup43_50 : covers 2752 3200 primesgroup43_50 := covers_join (by decide) (by decide) covergroup43_46 covergroup46_50

def primesgroup37_50 := primesgroup37_43 ++ primesgroup43_50
lemma covergroup37_50 : covers 2368 3200 primesgroup37_50 := covers_join (by decide) (by decide) covergroup37_43 covergroup43_50

def primesgroup25_50 := primesgroup25_37 ++ primesgroup37_50
lemma covergroup25_50 : covers 1600 3200 primesgroup25_50 := covers_join (by decide) (by decide) covergroup25_37 covergroup37_50

def primesgroup0_50 := primesgroup0_25 ++ primesgroup25_50
lemma covergroup0_50 : covers 0 3200 primesgroup0_50 := covers_join (by decide) (by decide) covergroup0_25 covergroup25_50

def primeList := primesgroup0_50
lemma primeList_cover : covers 0 3200 primeList := covergroup0_50
lemma flags_iff {a w i : ℕ} (hi : i < w) (cap : a+i ≤ 10000015) :
    (flags primeList a w).testBit i = true ↔ IsSemiprime (a+i) := by
  have mem (p : ℕ) : p ∈ primeList ↔ p < 3200 ∧ p.Prime := by simpa using primeList_cover.2 p
  have it := scan_spec primeList primeList_cover.1
    (fun p h => ((mem p).mp h).2.pos) (a:=a) hi
  have hmem (p : ℕ) (h : hits p (a+i)) : (p ∈ primeList) ↔ p.Prime := by
    rw [mem]
    have eq := h.2
    constructor
    · exact And.right
    · intro pp
      exact ⟨by nlinarith,pp⟩
  have rmem (p : ℕ) (h : repeated p (a+i)) (pp : p.Prime) : p ∈ primeList := by
    have eq := h.2
    have pos := pp.two_le
    exact (mem p).mpr ⟨by nlinarith [Nat.le_mul_of_pos_right (p*p) pp.pos],pp⟩
  rw [semi_spec]
  simp only [flags,Nat.testBit_xor,Nat.testBit_and]
  generalize hA : (scan a w primeList).1.testBit i = A at *
  generalize hB : (scan a w primeList).2.testBit i = B at *
  cases A <;> cases B <;> simp only [Bool.false_and,Bool.true_and,Bool.false_eq_true,
    Bool.xor_false,Bool.xor_true,Bool.not_true] at *
  all_goals simp only [ExistsUnique] at *
  all_goals grind

lemma geom_step (k : ℕ) : geom 16 (k+1) = (geom 16 k <<< 16) ||| 1 := by
  rw [← Nat.shiftLeft_add_eq_or_of_lt (by decide : 1 < 2^16),
    geom_sum (by decide),geom_sum (by decide),Nat.shiftLeft_eq,Finset.sum_range_succ',Finset.sum_mul]
  simp only [pow_zero,pow_succ]

-- Each selected bit has weight one modulo 65535 since the positions are 16 bits apart.
def lane (b k : ℕ) : ℕ := (b &&& geom 16 k) % 65535

lemma lane_step (b k : ℕ) : b &&& geom 16 (k+1) =
    ((b >>> 16 &&& geom 16 k) <<< 16) + (b.testBit 0).toNat := by
  rw [Nat.shiftLeft_add_eq_or_of_lt (by cases b.testBit 0 <;> decide),geom_step]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and,Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_shiftRight]
  by_cases h : i = 0
  · subst i
    cases b.testBit 0 <;> rfl
  · have o : (1:ℕ).testBit i = false := Bool.eq_false_iff.mpr (fun e => h (Nat.testBit_one_eq_true_iff_self_eq_zero.mp e))
    have small : (b.testBit 0).toNat.testBit i = false := by
      cases b.testBit 0 <;> simp [o]
    by_cases big : 16 ≤ i
    · simp only [big,decide_true,Bool.true_and,o,Bool.or_false,small,Nat.add_sub_of_le big]
    · simp only [big,decide_false,Bool.false_and,o,Bool.or_false,small,Bool.and_false]

lemma lane_correct (b k : ℕ) (hk : k < 65535) :
    lane b k = ∑ i ∈ Finset.range k, (b.testBit (16*i)).toNat := by
  induction k generalizing b with
  | zero => simp [lane,geom]
  | succ k ih =>
    unfold lane
    rw [lane_step,Nat.shiftLeft_eq,Finset.sum_range_succ']
    have h := ih (b >>> 16) (by omega)
    have shift (i : ℕ) : ((b >>> 16).testBit (16*i)) = b.testBit (16*(i+1)) := by
      rw [Nat.testBit_shiftRight]; congr 1; omega
    simp only [shift] at h
    have bnd : ∑ i ∈ Finset.range k, (b.testBit (16*(i+1))).toNat ≤ k := by
      calc _ ≤ ∑ _i ∈ Finset.range k, 1 := by
              apply Finset.sum_le_sum
              intro i hi
              cases b.testBit (16*(i+1)) <;> decide
           _ = k := by simp
    rw [Nat.add_mod,Nat.mul_mod]
    simp only [show 2^16 % 65535 = 1 by decide,Nat.mul_one,Nat.mod_mod] at *
    change (lane (b >>> 16) k + _ % 65535) % 65535 = _
    rw [h,Nat.mul_zero]
    cases hb : b.testBit 0 <;> simp only [Bool.toNat_false,Bool.toNat_true,
      Nat.zero_mod,Nat.add_zero,Nat.one_mod] <;> apply Nat.mod_eq_of_lt <;> omega

def tally (b k : ℕ) : ℕ := ((List.range 16).map (fun j => lane (b >>> j) k)).sum

lemma tally_correct (b k : ℕ) (hk : k < 65535) :
    tally b k = ∑ i ∈ Finset.range (16*k), (b.testBit i).toNat := by
  have row (j : ℕ) : lane (b >>> j) k =
      ∑ i ∈ Finset.range k, (b.testBit (j+16*i)).toNat := by
    simpa only [Nat.testBit_shiftRight] using lane_correct (b >>> j) k hk
  unfold tally
  rw [← List.sum_toFinset _ List.nodup_range]
  simp only [List.toFinset_range,row]
  rw [Finset.sum_comm]
  clear row hk
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ,ih,Nat.mul_succ,Finset.sum_range_add]
    simp [Nat.add_comm]

noncomputable def before (a : ℕ) : ℕ := Set.ncard {x : ℕ | x < a ∧ IsSemiprime x}

lemma before_zero : before 0 = 0 := by simp [before]

lemma rank_eq (a : ℕ) : semiprimeIndex a = before (a+1) := by
  unfold before semiprimeIndex
  congr 1
  ext x
  simp

open scoped Classical in
lemma before_succ (a : ℕ) : before (a+1) = before a + (if IsSemiprime a then 1 else 0) := by
  classical
  by_cases hs : IsSemiprime a
  · have shape : {x : ℕ | x < a+1 ∧ IsSemiprime x} = insert a {x : ℕ | x < a ∧ IsSemiprime x} := by
      ext x
      simp only [Set.mem_ofPred_eq,Set.mem_insert_iff]
      grind
    have fin : {x : ℕ | x < a ∧ IsSemiprime x}.Finite := (Set.finite_Iio a).subset (fun _ h => h.1)
    rw [before,shape,Set.ncard_insert_of_notMem (by simp) fin,if_pos hs]
    rfl
  · have shape : {x : ℕ | x < a+1 ∧ IsSemiprime x} = {x : ℕ | x < a ∧ IsSemiprime x} := by
      ext x
      simp only [Set.mem_ofPred_eq]
      grind
    simp only [before,shape,if_neg hs,Nat.add_zero]

lemma before_add {a w b : ℕ} (spec : ∀ i < w, b.testBit i = true ↔ IsSemiprime (a+i))
    (v : ℕ) (hv : v ≤ w) : before (a+v) = before a + ∑ i ∈ Finset.range v, (b.testBit i).toNat := by
  classical
  induction v with
  | zero => simp
  | succ v ih =>
    rw [← Nat.add_assoc,before_succ,ih (by omega),Finset.sum_range_succ,← (spec v (by omega))]
    cases b.testBit v <;> simp [Nat.add_assoc]

def allowed : Finset ℕ := {4,6,9,21,33,129,159,3066835,3067195,3067255,3067615,3067745,3068045}

def safe (a r : ℕ) : Prop := before a = r ∧ ∀ x < a, x ∈ S → x ∈ allowed

def direct (a r b : ℕ) : ℕ → Bool
  | 0 => true
  | w+1 =>
    let bit := b.testBit 0
    let t := r+bit.toNat
    (!bit || a%t != 0 || decide (a ∈ allowed)) && direct (a+1) t (b >>> 1) w

lemma direct_ok {a r b w : ℕ} (h : direct a r b w = true) (safe0 : safe a r)
    (spec : ∀ i < w, b.testBit i = true ↔ IsSemiprime (a+i)) :
    ∀ x < a+w, x ∈ S → x ∈ allowed := by
  classical
  induction w generalizing a r b with
  | zero => simpa using safe0.2
  | succ w ih =>
    obtain ⟨first,tail⟩ := (Bool.and_eq_true_iff.mp h)
    have eq := before_succ a
    have hzero : b.testBit 0 = true ↔ IsSemiprime a := by simpa only [Nat.add_zero] using spec 0 (by omega)
    rw [safe0.1,← hzero] at eq
    have tick : before (a+1) = r+(b.testBit 0).toNat := by
      cases e : b.testBit 0 <;> simpa only [e,Bool.toNat_false,Bool.toNat_true,if_false,if_true,Bool.false_eq_true] using eq
    have next : safe (a+1) (r+(b.testBit 0).toNat) := by
      refine ⟨tick,?_⟩
      intro x hx hs
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hx) with small | rfl
      · exact safe0.2 _ small hs
      · have bit : b.testBit 0 = true := hzero.mpr hs.1
        have mod := Nat.mod_eq_zero_of_dvd hs.2
        rw [rank_eq,tick] at mod
        rw [bit] at mod
        simp only [bit,mod,Bool.not_true,Bool.false_or,bne_self_eq_false,decide_eq_true_eq] at first
        exact first
    have rest := ih tail next (fun i hi => by
      rw [Nat.testBit_shiftRight]
      simpa [Nat.add_assoc] using spec (1+i) (by omega))
    simpa [Nat.add_assoc,Nat.add_comm 1 w] using rest

private theorem primes_of_factorization {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (ha : 1 < a) (hb : 1 < b) (h : a * b = p * q) : b.Prime := by
  have divides : p ∣ a * b := h ▸ dvd_mul_right p q
  rcases hp.dvd_mul.mp divides with ⟨t, ht⟩ | ⟨t, ht⟩
  · have htq : t * b = q := mul_left_cancel₀ hp.ne_zero (by simpa [ht, mul_assoc] using h)
    have bd : b ∣ q := ⟨t, by rw [← htq, mul_comm]⟩
    have beq := (hq.eq_one_or_self_of_dvd b bd).resolve_left (by omega)
    simpa only [beq] using hq
  · have hfac : p * (a * t) = p * q := by calc
      p * (a * t) = a * (p * t) := by ac_rfl
      _ = p * q := by simpa [ht] using h
    have htq := mul_left_cancel₀ hp.ne_zero hfac
    have aeq := (hq.eq_one_or_self_of_dvd a ⟨t, htq.symm⟩).resolve_left (by omega)
    have beq : b = p := mul_left_cancel₀ hq.ne_zero (by simpa [aeq, mul_comm] using h)
    simpa only [beq] using hp

def coarse (a w r t : ℕ) : Bool :=
  decide (1 < r ∧ r+t < a ∧ a+w ≤ 13*r) &&
    [2,3,5,7,11].all (fun d => decide (a+w ≤ d*r ∨ d*(r+t) < a))

lemma before_mono : Monotone before := by
  intro a b hab
  apply Set.ncard_le_ncard (s := {n : ℕ | n < a ∧ IsSemiprime n}) _ ((Set.finite_Iio b).subset (fun _ h => h.1))
  · intro n hn
    exact ⟨hn.1.trans_le hab,hn.2⟩

lemma coarse_ok {a w r t : ℕ} (h : coarse a w r t = true) (s : safe a r)
    (endrank : before (a+w) = r+t) : ∀ x < a+w, x ∈ S → x ∈ allowed := by
  intro x hx hs
  by_cases low : x < a
  · exact s.2 _ low hs
  obtain ⟨bounds,gaps⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hr,ha,hcap⟩ := of_decide_eq_true bounds
  have lo : r ≤ semiprimeIndex x := by rw [rank_eq,← s.1]; exact before_mono (by omega)
  have hi : semiprimeIndex x ≤ r+t := by rw [rank_eq,← endrank]; exact before_mono (by omega)
  obtain ⟨⟨p,q,hp,hq,fac⟩,d,hd⟩ := hs
  have dsmall : d < 13 := by
    by_contra! bad
    have u := Nat.mul_le_mul lo bad
    omega
  have dlarge : 1 < d := by
    by_contra! bad
    have u := Nat.mul_le_mul_left (semiprimeIndex x) bad
    simp only [Nat.mul_one] at u
    omega
  have pp := primes_of_factorization hp hq (by omega : 1 < semiprimeIndex x) dlarge
    (hd.symm.trans fac)
  have mem : d ∈ ([2,3,5,7,11] : List ℕ) := by
    interval_cases d <;> first | decide | norm_num at pp
  have gap := of_decide_eq_true (List.all_eq_true.mp gaps d mem)
  have l := Nat.mul_le_mul_left d lo
  have u := Nat.mul_le_mul_left d hi
  rw [Nat.mul_comm] at hd
  omega

def flatPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181, 3187, 3191]
set_option maxRecDepth 6000 in
lemma flat_eq : flatPrimes = primeList := by decide +kernel

-- A block starts at a with r earlier semiprimes and contains t more. Rank monotonicity
-- excludes entire blocks when every possible prime quotient misses the interval.
def checkBlock (a r k t : ℕ) : Bool :=
  let b := flags flatPrimes a (16*k)
  tally b k == t && (coarse a (16*k) r t || direct a r b (16*k))

lemma advance {a r k t : ℕ} (s : safe a r) (hc : a+16*k ≤ 10000016 ∧ k < 65535)
    (check : checkBlock a r k t = true) : safe (a+16*k) (r+t) := by
  let b := flags flatPrimes a (16*k)
  have spec (i : ℕ) (hi : i < 16*k) : b.testBit i = true ↔ IsSemiprime (a+i) := by
    simp only [b,flat_eq]
    exact flags_iff (a:=a) (w:=16*k) (i:=i) hi (by omega)
  change (tally b k == t && (coarse a (16*k) r t || direct a r b (16*k))) = true at check
  obtain ⟨ht,pass⟩ := Bool.and_eq_true_iff.mp check
  have num : tally b k = t := beq_iff_eq.mp ht
  have eq := before_add (a:=a) (w:=16*k) (b:=b) spec (16*k) (by omega)
  rw [s.1,← tally_correct b k hc.2,num] at eq
  refine ⟨eq,?_⟩
  rcases Bool.or_eq_true_iff.mp pass with coarse | direct
  · exact coarse_ok coarse s eq
  · exact direct_ok direct s spec

lemma initial : safe 0 0 := ⟨before_zero,by omega⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem complete : safe 10000016 1904330 := by
  have h0 : safe 512 157 := @advance 0 0 32 157 initial (by decide) (by decide +kernel)
  have h1 : safe 1024 304 := @advance 512 157 32 147 h0 (by decide) (by decide +kernel)
  have h2 : safe 1536 447 := @advance 1024 304 32 143 h1 (by decide) (by decide +kernel)
  have h3 : safe 2048 589 := @advance 1536 447 32 142 h2 (by decide) (by decide +kernel)
  have h4 : safe 2560 723 := @advance 2048 589 32 134 h3 (by decide) (by decide +kernel)
  have h5 : safe 3072 860 := @advance 2560 723 32 137 h4 (by decide) (by decide +kernel)
  have h6 : safe 3680 1021 := @advance 3072 860 38 161 h5 (by decide) (by decide +kernel)
  have h7 : safe 4464 1224 := @advance 3680 1021 49 203 h6 (by decide) (by decide +kernel)
  have h8 : safe 5456 1485 := @advance 4464 1224 62 261 h7 (by decide) (by decide +kernel)
  have h9 : safe 6768 1815 := @advance 5456 1485 82 330 h8 (by decide) (by decide +kernel)
  have h10 : safe 8464 2252 := @advance 6768 1815 106 437 h9 (by decide) (by decide +kernel)
  have h11 : safe 10784 2821 := @advance 8464 2252 145 569 h10 (by decide) (by decide +kernel)
  have h12 : safe 13904 3590 := @advance 10784 2821 195 769 h11 (by decide) (by decide +kernel)
  have h13 : safe 17936 4577 := @advance 13904 3590 252 987 h12 (by decide) (by decide +kernel)
  have h14 : safe 22880 5759 := @advance 17936 4577 309 1182 h13 (by decide) (by decide +kernel)
  have h15 : safe 28784 7159 := @advance 22880 5759 369 1400 h14 (by decide) (by decide +kernel)
  have h16 : safe 35792 8812 := @advance 28784 7159 438 1653 h15 (by decide) (by decide +kernel)
  have h17 : safe 44048 10722 := @advance 35792 8812 516 1910 h16 (by decide) (by decide +kernel)
  have h18 : safe 53600 12934 := @advance 44048 10722 597 2212 h17 (by decide) (by decide +kernel)
  have h19 : safe 64656 15451 := @advance 53600 12934 691 2517 h18 (by decide) (by decide +kernel)
  have h20 : safe 77248 18305 := @advance 64656 15451 787 2854 h19 (by decide) (by decide +kernel)
  have h21 : safe 91520 21497 := @advance 77248 18305 892 3192 h20 (by decide) (by decide +kernel)
  have h22 : safe 107472 25042 := @advance 91520 21497 997 3545 h21 (by decide) (by decide +kernel)
  have h23 : safe 125200 28963 := @advance 107472 25042 1108 3921 h22 (by decide) (by decide +kernel)
  have h24 : safe 144800 33258 := @advance 125200 28963 1225 4295 h23 (by decide) (by decide +kernel)
  have h25 : safe 166288 37954 := @advance 144800 33258 1343 4696 h24 (by decide) (by decide +kernel)
  have h26 : safe 189760 43021 := @advance 166288 37954 1467 5067 h25 (by decide) (by decide +kernel)
  have h27 : safe 215104 48477 := @advance 189760 43021 1584 5456 h26 (by decide) (by decide +kernel)
  have h28 : safe 242384 54321 := @advance 215104 48477 1705 5844 h27 (by decide) (by decide +kernel)
  have h29 : safe 271600 60528 := @advance 242384 54321 1826 6207 h28 (by decide) (by decide +kernel)
  have h30 : safe 302640 67173 := @advance 271600 60528 1940 6645 h29 (by decide) (by decide +kernel)
  have h31 : safe 335856 74084 := @advance 302640 67173 2076 6911 h30 (by decide) (by decide +kernel)
  have h32 : safe 370416 81373 := @advance 335856 74084 2160 7289 h31 (by decide) (by decide +kernel)
  have h33 : safe 406864 89034 := @advance 370416 81373 2278 7661 h32 (by decide) (by decide +kernel)
  have h34 : safe 445168 96918 := @advance 406864 89034 2394 7884 h33 (by decide) (by decide +kernel)
  have h35 : safe 484576 105141 := @advance 445168 96918 2463 8223 h34 (by decide) (by decide +kernel)
  have h36 : safe 525696 113579 := @advance 484576 105141 2570 8438 h35 (by decide) (by decide +kernel)
  have h37 : safe 567888 122349 := @advance 525696 113579 2637 8770 h36 (by decide) (by decide +kernel)
  have h38 : safe 611744 131276 := @advance 567888 122349 2741 8927 h37 (by decide) (by decide +kernel)
  have h39 : safe 656368 140493 := @advance 611744 131276 2789 9217 h38 (by decide) (by decide +kernel)
  have h40 : safe 702464 149897 := @advance 656368 140493 2881 9404 h39 (by decide) (by decide +kernel)
  have h41 : safe 749472 159455 := @advance 702464 149897 2938 9558 h40 (by decide) (by decide +kernel)
  have h42 : safe 797264 169086 := @advance 749472 159455 2987 9631 h41 (by decide) (by decide +kernel)
  have h43 : safe 845424 178797 := @advance 797264 169086 3010 9711 h42 (by decide) (by decide +kernel)
  have h44 : safe 893984 188598 := @advance 845424 178797 3035 9801 h43 (by decide) (by decide +kernel)
  have h45 : safe 942976 198462 := @advance 893984 188598 3062 9864 h44 (by decide) (by decide +kernel)
  have h46 : safe 992304 208503 := @advance 942976 198462 3083 10041 h45 (by decide) (by decide +kernel)
  have h47 : safe 1042512 218522 := @advance 992304 208503 3138 10019 h46 (by decide) (by decide +kernel)
  have h48 : safe 1092608 228561 := @advance 1042512 218522 3131 10039 h47 (by decide) (by decide +kernel)
  have h49 : safe 1142800 238539 := @advance 1092608 228561 3137 9978 h48 (by decide) (by decide +kernel)
  have h50 : safe 1192688 248398 := @advance 1142800 238539 3118 9859 h49 (by decide) (by decide +kernel)
  have h51 : safe 1241984 258287 := @advance 1192688 248398 3081 9889 h50 (by decide) (by decide +kernel)
  have h52 : safe 1291424 268029 := @advance 1241984 258287 3090 9742 h51 (by decide) (by decide +kernel)
  have h53 : safe 1340144 277758 := @advance 1291424 268029 3045 9729 h52 (by decide) (by decide +kernel)
  have h54 : safe 1388784 287391 := @advance 1340144 277758 3040 9633 h53 (by decide) (by decide +kernel)
  have h55 : safe 1436944 296895 := @advance 1388784 287391 3010 9504 h54 (by decide) (by decide +kernel)
  have h56 : safe 1484464 306247 := @advance 1436944 296895 2970 9352 h55 (by decide) (by decide +kernel)
  have h57 : safe 1531232 315455 := @advance 1484464 306247 2923 9208 h56 (by decide) (by decide +kernel)
  have h58 : safe 1577264 324569 := @advance 1531232 315455 2877 9114 h57 (by decide) (by decide +kernel)
  have h59 : safe 1622832 333584 := @advance 1577264 324569 2848 9015 h58 (by decide) (by decide +kernel)
  have h60 : safe 1667920 342424 := @advance 1622832 333584 2818 8840 h59 (by decide) (by decide +kernel)
  have h61 : safe 1712112 351069 := @advance 1667920 342424 2762 8645 h60 (by decide) (by decide +kernel)
  have h62 : safe 1755344 359587 := @advance 1712112 351069 2702 8518 h61 (by decide) (by decide +kernel)
  have h63 : safe 1797920 367981 := @advance 1755344 359587 2661 8394 h62 (by decide) (by decide +kernel)
  have h64 : safe 1839904 376168 := @advance 1797920 367981 2624 8187 h63 (by decide) (by decide +kernel)
  have h65 : safe 1880832 384093 := @advance 1839904 376168 2558 7925 h64 (by decide) (by decide +kernel)
  have h66 : safe 1920464 391776 := @advance 1880832 384093 2477 7683 h65 (by decide) (by decide +kernel)
  have h67 : safe 1958880 399256 := @advance 1920464 391776 2401 7480 h66 (by decide) (by decide +kernel)
  have h68 : safe 1996272 406594 := @advance 1958880 399256 2337 7338 h67 (by decide) (by decide +kernel)
  have h69 : safe 2032960 413651 := @advance 1996272 406594 2293 7057 h68 (by decide) (by decide +kernel)
  have h70 : safe 2068240 420545 := @advance 2032960 413651 2205 6894 h69 (by decide) (by decide +kernel)
  have h71 : safe 2102720 427254 := @advance 2068240 420545 2155 6709 h70 (by decide) (by decide +kernel)
  have h72 : safe 2136256 433780 := @advance 2102720 427254 2096 6526 h71 (by decide) (by decide +kernel)
  have h73 : safe 2168896 440079 := @advance 2136256 433780 2040 6299 h72 (by decide) (by decide +kernel)
  have h74 : safe 2200384 446251 := @advance 2168896 440079 1968 6172 h73 (by decide) (by decide +kernel)
  have h75 : safe 2231248 452276 := @advance 2200384 446251 1929 6025 h74 (by decide) (by decide +kernel)
  have h76 : safe 2261376 458072 := @advance 2231248 452276 1883 5796 h75 (by decide) (by decide +kernel)
  have h77 : safe 2290352 463663 := @advance 2261376 458072 1811 5591 h76 (by decide) (by decide +kernel)
  have h78 : safe 2318304 469129 := @advance 2290352 463663 1747 5466 h77 (by decide) (by decide +kernel)
  have h79 : safe 2345632 474482 := @advance 2318304 469129 1708 5353 h78 (by decide) (by decide +kernel)
  have h80 : safe 2372400 479709 := @advance 2345632 474482 1673 5227 h79 (by decide) (by decide +kernel)
  have h81 : safe 2398544 484739 := @advance 2372400 479709 1634 5030 h80 (by decide) (by decide +kernel)
  have h82 : safe 2423680 489592 := @advance 2398544 484739 1571 4853 h81 (by decide) (by decide +kernel)
  have h83 : safe 2447952 494306 := @advance 2423680 489592 1517 4714 h82 (by decide) (by decide +kernel)
  have h84 : safe 2471520 498849 := @advance 2447952 494306 1473 4543 h83 (by decide) (by decide +kernel)
  have h85 : safe 2494240 503254 := @advance 2471520 498849 1420 4405 h84 (by decide) (by decide +kernel)
  have h86 : safe 2516256 507490 := @advance 2494240 503254 1376 4236 h85 (by decide) (by decide +kernel)
  have h87 : safe 2537440 511591 := @advance 2516256 507490 1324 4101 h86 (by decide) (by decide +kernel)
  have h88 : safe 2557952 515547 := @advance 2537440 511591 1282 3956 h87 (by decide) (by decide +kernel)
  have h89 : safe 2577728 519342 := @advance 2557952 515547 1236 3795 h88 (by decide) (by decide +kernel)
  have h90 : safe 2596704 522979 := @advance 2577728 519342 1186 3637 h89 (by decide) (by decide +kernel)
  have h91 : safe 2614880 526491 := @advance 2596704 522979 1136 3512 h90 (by decide) (by decide +kernel)
  have h92 : safe 2632448 529868 := @advance 2614880 526491 1098 3377 h91 (by decide) (by decide +kernel)
  have h93 : safe 2649328 533117 := @advance 2632448 529868 1055 3249 h92 (by decide) (by decide +kernel)
  have h94 : safe 2665584 536211 := @advance 2649328 533117 1016 3094 h93 (by decide) (by decide +kernel)
  have h95 : safe 2681040 539217 := @advance 2665584 536211 966 3006 h94 (by decide) (by decide +kernel)
  have h96 : safe 2696080 542111 := @advance 2681040 539217 940 2894 h95 (by decide) (by decide +kernel)
  have h97 : safe 2710544 544846 := @advance 2696080 542111 904 2735 h96 (by decide) (by decide +kernel)
  have h98 : safe 2724224 547476 := @advance 2710544 544846 855 2630 h97 (by decide) (by decide +kernel)
  have h99 : safe 2737376 550062 := @advance 2724224 547476 822 2586 h98 (by decide) (by decide +kernel)
  have h100 : safe 2750304 552534 := @advance 2737376 550062 808 2472 h99 (by decide) (by decide +kernel)
  have h101 : safe 2762656 554924 := @advance 2750304 552534 772 2390 h100 (by decide) (by decide +kernel)
  have h102 : safe 2774608 557230 := @advance 2762656 554924 747 2306 h101 (by decide) (by decide +kernel)
  have h103 : safe 2786144 559427 := @advance 2774608 557230 721 2197 h102 (by decide) (by decide +kernel)
  have h104 : safe 2797120 561602 := @advance 2786144 559427 686 2175 h103 (by decide) (by decide +kernel)
  have h105 : safe 2808000 563671 := @advance 2797120 561602 680 2069 h104 (by decide) (by decide +kernel)
  have h106 : safe 2818352 565582 := @advance 2808000 563671 647 1911 h105 (by decide) (by decide +kernel)
  have h107 : safe 2827904 567416 := @advance 2818352 565582 597 1834 h106 (by decide) (by decide +kernel)
  have h108 : safe 2837072 569092 := @advance 2827904 567416 573 1676 h107 (by decide) (by decide +kernel)
  have h109 : safe 2845456 570696 := @advance 2837072 569092 524 1604 h108 (by decide) (by decide +kernel)
  have h110 : safe 2853472 572244 := @advance 2845456 570696 501 1548 h109 (by decide) (by decide +kernel)
  have h111 : safe 2861216 573744 := @advance 2853472 572244 484 1500 h110 (by decide) (by decide +kernel)
  have h112 : safe 2868720 575178 := @advance 2861216 573744 469 1434 h111 (by decide) (by decide +kernel)
  have h113 : safe 2875888 576579 := @advance 2868720 575178 448 1401 h112 (by decide) (by decide +kernel)
  have h114 : safe 2882880 577931 := @advance 2875888 576579 437 1352 h113 (by decide) (by decide +kernel)
  have h115 : safe 2889648 579236 := @advance 2882880 577931 423 1305 h114 (by decide) (by decide +kernel)
  have h116 : safe 2896176 580511 := @advance 2889648 579236 408 1275 h115 (by decide) (by decide +kernel)
  have h117 : safe 2902544 581730 := @advance 2896176 580511 398 1219 h116 (by decide) (by decide +kernel)
  have h118 : safe 2908640 582902 := @advance 2902544 581730 381 1172 h117 (by decide) (by decide +kernel)
  have h119 : safe 2914496 584040 := @advance 2908640 582902 366 1138 h118 (by decide) (by decide +kernel)
  have h120 : safe 2920192 585123 := @advance 2914496 584040 356 1083 h119 (by decide) (by decide +kernel)
  have h121 : safe 2925600 586160 := @advance 2920192 585123 338 1037 h120 (by decide) (by decide +kernel)
  have h122 : safe 2930800 587167 := @advance 2925600 586160 325 1007 h121 (by decide) (by decide +kernel)
  have h123 : safe 2935824 588155 := @advance 2930800 587167 314 988 h122 (by decide) (by decide +kernel)
  have h124 : safe 2940768 589083 := @advance 2935824 588155 309 928 h123 (by decide) (by decide +kernel)
  have h125 : safe 2945408 589991 := @advance 2940768 589083 290 908 h124 (by decide) (by decide +kernel)
  have h126 : safe 2949952 590850 := @advance 2945408 589991 284 859 h125 (by decide) (by decide +kernel)
  have h127 : safe 2954240 591667 := @advance 2949952 590850 268 817 h126 (by decide) (by decide +kernel)
  have h128 : safe 2958320 592479 := @advance 2954240 591667 255 812 h127 (by decide) (by decide +kernel)
  have h129 : safe 2962384 593260 := @advance 2958320 592479 254 781 h128 (by decide) (by decide +kernel)
  have h130 : safe 2966288 593997 := @advance 2962384 593260 244 737 h129 (by decide) (by decide +kernel)
  have h131 : safe 2969984 594702 := @advance 2966288 593997 231 705 h130 (by decide) (by decide +kernel)
  have h132 : safe 2973504 595374 := @advance 2969984 594702 220 672 h131 (by decide) (by decide +kernel)
  have h133 : safe 2976864 596040 := @advance 2973504 595374 210 666 h132 (by decide) (by decide +kernel)
  have h134 : safe 2980192 596669 := @advance 2976864 596040 208 629 h133 (by decide) (by decide +kernel)
  have h135 : safe 2983344 597259 := @advance 2980192 596669 197 590 h134 (by decide) (by decide +kernel)
  have h136 : safe 2986288 597803 := @advance 2983344 597259 184 544 h135 (by decide) (by decide +kernel)
  have h137 : safe 2989008 598359 := @advance 2986288 597803 170 556 h136 (by decide) (by decide +kernel)
  have h138 : safe 2991792 598902 := @advance 2989008 598359 174 543 h137 (by decide) (by decide +kernel)
  have h139 : safe 2994496 599420 := @advance 2991792 598902 169 518 h138 (by decide) (by decide +kernel)
  have h140 : safe 2997088 599923 := @advance 2994496 599420 162 503 h139 (by decide) (by decide +kernel)
  have h141 : safe 2999600 600366 := @advance 2997088 599923 157 443 h140 (by decide) (by decide +kernel)
  have h142 : safe 3001824 600815 := @advance 2999600 600366 139 449 h141 (by decide) (by decide +kernel)
  have h143 : safe 3004064 601226 := @advance 3001824 600815 140 411 h142 (by decide) (by decide +kernel)
  have h144 : safe 3006128 601630 := @advance 3004064 601226 129 404 h143 (by decide) (by decide +kernel)
  have h145 : safe 3008144 602023 := @advance 3006128 601630 126 393 h144 (by decide) (by decide +kernel)
  have h146 : safe 3010112 602421 := @advance 3008144 602023 123 398 h145 (by decide) (by decide +kernel)
  have h147 : safe 3012096 602787 := @advance 3010112 602421 124 366 h146 (by decide) (by decide +kernel)
  have h148 : safe 3013920 603136 := @advance 3012096 602787 114 349 h147 (by decide) (by decide +kernel)
  have h149 : safe 3015680 603473 := @advance 3013920 603136 110 337 h148 (by decide) (by decide +kernel)
  have h150 : safe 3017360 603805 := @advance 3015680 603473 105 332 h149 (by decide) (by decide +kernel)
  have h151 : safe 3019024 604147 := @advance 3017360 603805 104 342 h150 (by decide) (by decide +kernel)
  have h152 : safe 3020720 604465 := @advance 3019024 604147 106 318 h151 (by decide) (by decide +kernel)
  have h153 : safe 3022320 604761 := @advance 3020720 604465 100 296 h152 (by decide) (by decide +kernel)
  have h154 : safe 3023792 605061 := @advance 3022320 604761 92 300 h153 (by decide) (by decide +kernel)
  have h155 : safe 3025296 605361 := @advance 3023792 605061 94 300 h154 (by decide) (by decide +kernel)
  have h156 : safe 3026800 605652 := @advance 3025296 605361 94 291 h155 (by decide) (by decide +kernel)
  have h157 : safe 3028256 605936 := @advance 3026800 605652 91 284 h156 (by decide) (by decide +kernel)
  have h158 : safe 3029680 606209 := @advance 3028256 605936 89 273 h157 (by decide) (by decide +kernel)
  have h159 : safe 3031040 606453 := @advance 3029680 606209 85 244 h158 (by decide) (by decide +kernel)
  have h160 : safe 3032256 606690 := @advance 3031040 606453 76 237 h159 (by decide) (by decide +kernel)
  have h161 : safe 3033440 606924 := @advance 3032256 606690 74 234 h160 (by decide) (by decide +kernel)
  have h162 : safe 3034608 607142 := @advance 3033440 606924 73 218 h161 (by decide) (by decide +kernel)
  have h163 : safe 3035696 607366 := @advance 3034608 607142 68 224 h162 (by decide) (by decide +kernel)
  have h164 : safe 3036816 607603 := @advance 3035696 607366 70 237 h163 (by decide) (by decide +kernel)
  have h165 : safe 3038000 607827 := @advance 3036816 607603 74 224 h164 (by decide) (by decide +kernel)
  have h166 : safe 3039120 608031 := @advance 3038000 607827 70 204 h165 (by decide) (by decide +kernel)
  have h167 : safe 3040144 608231 := @advance 3039120 608031 64 200 h166 (by decide) (by decide +kernel)
  have h168 : safe 3041152 608421 := @advance 3040144 608231 63 190 h167 (by decide) (by decide +kernel)
  have h169 : safe 3042096 608604 := @advance 3041152 608421 59 183 h168 (by decide) (by decide +kernel)
  have h170 : safe 3043008 608770 := @advance 3042096 608604 57 166 h169 (by decide) (by decide +kernel)
  have h171 : safe 3043840 608921 := @advance 3043008 608770 52 151 h170 (by decide) (by decide +kernel)
  have h172 : safe 3044592 609061 := @advance 3043840 608921 47 140 h171 (by decide) (by decide +kernel)
  have h173 : safe 3045296 609202 := @advance 3044592 609061 44 141 h172 (by decide) (by decide +kernel)
  have h174 : safe 3046000 609327 := @advance 3045296 609202 44 125 h173 (by decide) (by decide +kernel)
  have h175 : safe 3046624 609466 := @advance 3046000 609327 39 139 h174 (by decide) (by decide +kernel)
  have h176 : safe 3047328 609606 := @advance 3046624 609466 44 140 h175 (by decide) (by decide +kernel)
  have h177 : safe 3048016 609731 := @advance 3047328 609606 43 125 h176 (by decide) (by decide +kernel)
  have h178 : safe 3048640 609857 := @advance 3048016 609731 39 126 h177 (by decide) (by decide +kernel)
  have h179 : safe 3049280 609990 := @advance 3048640 609857 40 133 h178 (by decide) (by decide +kernel)
  have h180 : safe 3049936 610116 := @advance 3049280 609990 41 126 h179 (by decide) (by decide +kernel)
  have h181 : safe 3050576 610240 := @advance 3049936 610116 40 124 h180 (by decide) (by decide +kernel)
  have h182 : safe 3051200 610357 := @advance 3050576 610240 39 117 h181 (by decide) (by decide +kernel)
  have h183 : safe 3051776 610473 := @advance 3051200 610357 36 116 h182 (by decide) (by decide +kernel)
  have h184 : safe 3052352 610594 := @advance 3051776 610473 36 121 h183 (by decide) (by decide +kernel)
  have h185 : safe 3052960 610708 := @advance 3052352 610594 38 114 h184 (by decide) (by decide +kernel)
  have h186 : safe 3053536 610808 := @advance 3052960 610708 36 100 h185 (by decide) (by decide +kernel)
  have h187 : safe 3054048 610894 := @advance 3053536 610808 32 86 h186 (by decide) (by decide +kernel)
  have h188 : safe 3054560 610997 := @advance 3054048 610894 32 103 h187 (by decide) (by decide +kernel)
  have h189 : safe 3055072 611099 := @advance 3054560 610997 32 102 h188 (by decide) (by decide +kernel)
  have h190 : safe 3055584 611202 := @advance 3055072 611099 32 103 h189 (by decide) (by decide +kernel)
  have h191 : safe 3056096 611303 := @advance 3055584 611202 32 101 h190 (by decide) (by decide +kernel)
  have h192 : safe 3056608 611396 := @advance 3056096 611303 32 93 h191 (by decide) (by decide +kernel)
  have h193 : safe 3057120 611495 := @advance 3056608 611396 32 99 h192 (by decide) (by decide +kernel)
  have h194 : safe 3057632 611598 := @advance 3057120 611495 32 103 h193 (by decide) (by decide +kernel)
  have h195 : safe 3058144 611703 := @advance 3057632 611598 32 105 h194 (by decide) (by decide +kernel)
  have h196 : safe 3058656 611797 := @advance 3058144 611703 32 94 h195 (by decide) (by decide +kernel)
  have h197 : safe 3059168 611888 := @advance 3058656 611797 32 91 h196 (by decide) (by decide +kernel)
  have h198 : safe 3059680 611989 := @advance 3059168 611888 32 101 h197 (by decide) (by decide +kernel)
  have h199 : safe 3060192 612103 := @advance 3059680 611989 32 114 h198 (by decide) (by decide +kernel)
  have h200 : safe 3060704 612200 := @advance 3060192 612103 32 97 h199 (by decide) (by decide +kernel)
  have h201 : safe 3061216 612292 := @advance 3060704 612200 32 92 h200 (by decide) (by decide +kernel)
  have h202 : safe 3061728 612392 := @advance 3061216 612292 32 100 h201 (by decide) (by decide +kernel)
  have h203 : safe 3062240 612478 := @advance 3061728 612392 32 86 h202 (by decide) (by decide +kernel)
  have h204 : safe 3062752 612571 := @advance 3062240 612478 32 93 h203 (by decide) (by decide +kernel)
  have h205 : safe 3063264 612671 := @advance 3062752 612571 32 100 h204 (by decide) (by decide +kernel)
  have h206 : safe 3063776 612772 := @advance 3063264 612671 32 101 h205 (by decide) (by decide +kernel)
  have h207 : safe 3064288 612890 := @advance 3063776 612772 32 118 h206 (by decide) (by decide +kernel)
  have h208 : safe 3064800 612978 := @advance 3064288 612890 32 88 h207 (by decide) (by decide +kernel)
  have h209 : safe 3065312 613086 := @advance 3064800 612978 32 108 h208 (by decide) (by decide +kernel)
  have h210 : safe 3065824 613177 := @advance 3065312 613086 32 91 h209 (by decide) (by decide +kernel)
  have h211 : safe 3066336 613275 := @advance 3065824 613177 32 98 h210 (by decide) (by decide +kernel)
  have h212 : safe 3066848 613368 := @advance 3066336 613275 32 93 h211 (by decide) (by decide +kernel)
  have h213 : safe 3067360 613475 := @advance 3066848 613368 32 107 h212 (by decide) (by decide +kernel)
  have h214 : safe 3067872 613572 := @advance 3067360 613475 32 97 h213 (by decide) (by decide +kernel)
  have h215 : safe 3068384 613672 := @advance 3067872 613572 32 100 h214 (by decide) (by decide +kernel)
  have h216 : safe 3068896 613758 := @advance 3068384 613672 32 86 h215 (by decide) (by decide +kernel)
  have h217 : safe 3069408 613852 := @advance 3068896 613758 32 94 h216 (by decide) (by decide +kernel)
  have h218 : safe 3069920 613950 := @advance 3069408 613852 32 98 h217 (by decide) (by decide +kernel)
  have h219 : safe 3070432 614040 := @advance 3069920 613950 32 90 h218 (by decide) (by decide +kernel)
  have h220 : safe 3070944 614140 := @advance 3070432 614040 32 100 h219 (by decide) (by decide +kernel)
  have h221 : safe 3071456 614232 := @advance 3070944 614140 32 92 h220 (by decide) (by decide +kernel)
  have h222 : safe 3071968 614323 := @advance 3071456 614232 32 91 h221 (by decide) (by decide +kernel)
  have h223 : safe 3072480 614416 := @advance 3071968 614323 32 93 h222 (by decide) (by decide +kernel)
  have h224 : safe 3072992 614512 := @advance 3072480 614416 32 96 h223 (by decide) (by decide +kernel)
  have h225 : safe 3073504 614626 := @advance 3072992 614512 32 114 h224 (by decide) (by decide +kernel)
  have h226 : safe 3074016 614718 := @advance 3073504 614626 32 92 h225 (by decide) (by decide +kernel)
  have h227 : safe 3074544 614802 := @advance 3074016 614718 33 84 h226 (by decide) (by decide +kernel)
  have h228 : safe 3075120 614905 := @advance 3074544 614802 36 103 h227 (by decide) (by decide +kernel)
  have h229 : safe 3075728 615020 := @advance 3075120 614905 38 115 h228 (by decide) (by decide +kernel)
  have h230 : safe 3076352 615144 := @advance 3075728 615020 39 124 h229 (by decide) (by decide +kernel)
  have h231 : safe 3077008 615267 := @advance 3076352 615144 41 123 h230 (by decide) (by decide +kernel)
  have h232 : safe 3077712 615399 := @advance 3077008 615267 44 132 h231 (by decide) (by decide +kernel)
  have h233 : safe 3078480 615541 := @advance 3077712 615399 48 142 h232 (by decide) (by decide +kernel)
  have h234 : safe 3079312 615695 := @advance 3078480 615541 52 154 h233 (by decide) (by decide +kernel)
  have h235 : safe 3080160 615860 := @advance 3079312 615695 53 165 h234 (by decide) (by decide +kernel)
  have h236 : safe 3081120 616031 := @advance 3080160 615860 60 171 h235 (by decide) (by decide +kernel)
  have h237 : safe 3082080 616222 := @advance 3081120 616031 60 191 h236 (by decide) (by decide +kernel)
  have h238 : safe 3083072 616414 := @advance 3082080 616222 62 192 h237 (by decide) (by decide +kernel)
  have h239 : safe 3084064 616612 := @advance 3083072 616414 62 198 h238 (by decide) (by decide +kernel)
  have h240 : safe 3085120 616812 := @advance 3084064 616612 66 200 h239 (by decide) (by decide +kernel)
  have h241 : safe 3086256 617022 := @advance 3085120 616812 71 210 h240 (by decide) (by decide +kernel)
  have h242 : safe 3087456 617251 := @advance 3086256 617022 75 229 h241 (by decide) (by decide +kernel)
  have h243 : safe 3088752 617490 := @advance 3087456 617251 81 239 h242 (by decide) (by decide +kernel)
  have h244 : safe 3090160 617748 := @advance 3088752 617490 88 258 h243 (by decide) (by decide +kernel)
  have h245 : safe 3091664 618028 := @advance 3090160 617748 94 280 h244 (by decide) (by decide +kernel)
  have h246 : safe 3093296 618332 := @advance 3091664 618028 102 304 h245 (by decide) (by decide +kernel)
  have h247 : safe 3094928 618657 := @advance 3093296 618332 102 325 h246 (by decide) (by decide +kernel)
  have h248 : safe 3096688 618984 := @advance 3094928 618657 110 327 h247 (by decide) (by decide +kernel)
  have h249 : safe 3098400 619335 := @advance 3096688 618984 107 351 h248 (by decide) (by decide +kernel)
  have h250 : safe 3100128 619679 := @advance 3098400 619335 108 344 h249 (by decide) (by decide +kernel)
  have h251 : safe 3101792 620025 := @advance 3100128 619679 104 346 h250 (by decide) (by decide +kernel)
  have h252 : safe 3103600 620357 := @advance 3101792 620025 113 332 h251 (by decide) (by decide +kernel)
  have h253 : safe 3105504 620717 := @advance 3103600 620357 119 360 h252 (by decide) (by decide +kernel)
  have h254 : safe 3107472 621096 := @advance 3105504 620717 123 379 h253 (by decide) (by decide +kernel)
  have h255 : safe 3109616 621494 := @advance 3107472 621096 134 398 h254 (by decide) (by decide +kernel)
  have h256 : safe 3111840 621923 := @advance 3109616 621494 139 429 h255 (by decide) (by decide +kernel)
  have h257 : safe 3114112 622364 := @advance 3111840 621923 142 441 h256 (by decide) (by decide +kernel)
  have h258 : safe 3116560 622821 := @advance 3114112 622364 153 457 h257 (by decide) (by decide +kernel)
  have h259 : safe 3119296 623310 := @advance 3116560 622821 171 489 h258 (by decide) (by decide +kernel)
  have h260 : safe 3122128 623859 := @advance 3119296 623310 177 549 h259 (by decide) (by decide +kernel)
  have h261 : safe 3125056 624425 := @advance 3122128 623859 183 566 h260 (by decide) (by decide +kernel)
  have h262 : safe 3128176 625011 := @advance 3125056 624425 195 586 h261 (by decide) (by decide +kernel)
  have h263 : safe 3131536 625635 := @advance 3128176 625011 210 624 h262 (by decide) (by decide +kernel)
  have h264 : safe 3134944 626304 := @advance 3131536 625635 213 669 h263 (by decide) (by decide +kernel)
  have h265 : safe 3138496 626988 := @advance 3134944 626304 222 684 h264 (by decide) (by decide +kernel)
  have h266 : safe 3142176 627698 := @advance 3138496 626988 230 710 h265 (by decide) (by decide +kernel)
  have h267 : safe 3146048 628433 := @advance 3142176 627698 242 735 h266 (by decide) (by decide +kernel)
  have h268 : safe 3150128 629208 := @advance 3146048 628433 255 775 h267 (by decide) (by decide +kernel)
  have h269 : safe 3154528 630025 := @advance 3150128 629208 275 817 h268 (by decide) (by decide +kernel)
  have h270 : safe 3159104 630904 := @advance 3154528 630025 286 879 h269 (by decide) (by decide +kernel)
  have h271 : safe 3163776 631817 := @advance 3159104 630904 292 913 h270 (by decide) (by decide +kernel)
  have h272 : safe 3168816 632755 := @advance 3163776 631817 315 938 h271 (by decide) (by decide +kernel)
  have h273 : safe 3174256 633762 := @advance 3168816 632755 340 1007 h272 (by decide) (by decide +kernel)
  have h274 : safe 3179792 634850 := @advance 3174256 633762 346 1088 h273 (by decide) (by decide +kernel)
  have h275 : safe 3185728 635957 := @advance 3179792 634850 371 1107 h274 (by decide) (by decide +kernel)
  have h276 : safe 3192000 637145 := @advance 3185728 635957 392 1188 h275 (by decide) (by decide +kernel)
  have h277 : safe 3198816 638398 := @advance 3192000 637145 426 1253 h276 (by decide) (by decide +kernel)
  have h278 : safe 3206048 639763 := @advance 3198816 638398 452 1365 h277 (by decide) (by decide +kernel)
  have h279 : safe 3213664 641208 := @advance 3206048 639763 476 1445 h278 (by decide) (by decide +kernel)
  have h280 : safe 3221728 642732 := @advance 3213664 641208 504 1524 h279 (by decide) (by decide +kernel)
  have h281 : safe 3230144 644341 := @advance 3221728 642732 526 1609 h280 (by decide) (by decide +kernel)
  have h282 : safe 3239168 646026 := @advance 3230144 644341 564 1685 h281 (by decide) (by decide +kernel)
  have h283 : safe 3248432 647831 := @advance 3239168 646026 579 1805 h282 (by decide) (by decide +kernel)
  have h284 : safe 3258112 649686 := @advance 3248432 647831 605 1855 h283 (by decide) (by decide +kernel)
  have h285 : safe 3268272 651618 := @advance 3258112 649686 635 1932 h284 (by decide) (by decide +kernel)
  have h286 : safe 3279072 653651 := @advance 3268272 651618 675 2033 h285 (by decide) (by decide +kernel)
  have h287 : safe 3290384 655814 := @advance 3279072 653651 707 2163 h286 (by decide) (by decide +kernel)
  have h288 : safe 3301952 658076 := @advance 3290384 655814 723 2262 h287 (by decide) (by decide +kernel)
  have h289 : safe 3314144 660390 := @advance 3301952 658076 762 2314 h288 (by decide) (by decide +kernel)
  have h290 : safe 3326800 662826 := @advance 3314144 660390 791 2436 h289 (by decide) (by decide +kernel)
  have h291 : safe 3339808 665356 := @advance 3326800 662826 813 2530 h290 (by decide) (by decide +kernel)
  have h292 : safe 3353472 667961 := @advance 3339808 665356 854 2605 h291 (by decide) (by decide +kernel)
  have h293 : safe 3367616 670691 := @advance 3353472 667961 884 2730 h292 (by decide) (by decide +kernel)
  have h294 : safe 3382624 673523 := @advance 3367616 670691 938 2832 h293 (by decide) (by decide +kernel)
  have h295 : safe 3398480 676524 := @advance 3382624 673523 991 3001 h294 (by decide) (by decide +kernel)
  have h296 : safe 3415232 679694 := @advance 3398480 676524 1047 3170 h295 (by decide) (by decide +kernel)
  have h297 : safe 3432816 683044 := @advance 3415232 679694 1099 3350 h296 (by decide) (by decide +kernel)
  have h298 : safe 3451648 686562 := @advance 3432816 683044 1177 3518 h297 (by decide) (by decide +kernel)
  have h299 : safe 3471040 690326 := @advance 3451648 686562 1212 3764 h298 (by decide) (by decide +kernel)
  have h300 : safe 3490880 694205 := @advance 3471040 690326 1240 3879 h299 (by decide) (by decide +kernel)
  have h301 : safe 3511456 698174 := @advance 3490880 694205 1286 3969 h300 (by decide) (by decide +kernel)
  have h302 : safe 3533040 702291 := @advance 3511456 698174 1349 4117 h301 (by decide) (by decide +kernel)
  have h303 : safe 3555392 706604 := @advance 3533040 702291 1397 4313 h302 (by decide) (by decide +kernel)
  have h304 : safe 3578832 711078 := @advance 3555392 706604 1465 4474 h303 (by decide) (by decide +kernel)
  have h305 : safe 3603488 715763 := @advance 3578832 711078 1541 4685 h304 (by decide) (by decide +kernel)
  have h306 : safe 3629952 720694 := @advance 3603488 715763 1654 4931 h305 (by decide) (by decide +kernel)
  have h307 : safe 3657328 725990 := @advance 3629952 720694 1711 5296 h306 (by decide) (by decide +kernel)
  have h308 : safe 3686368 731464 := @advance 3657328 725990 1815 5474 h307 (by decide) (by decide +kernel)
  have h309 : safe 3717104 737271 := @advance 3686368 731464 1921 5807 h308 (by decide) (by decide +kernel)
  have h310 : safe 3749728 743417 := @advance 3717104 737271 2039 6146 h309 (by decide) (by decide +kernel)
  have h311 : safe 3783648 749944 := @advance 3749728 743417 2120 6527 h310 (by decide) (by decide +kernel)
  have h312 : safe 3819600 756729 := @advance 3783648 749944 2247 6785 h311 (by decide) (by decide +kernel)
  have h313 : safe 3857424 763919 := @advance 3819600 756729 2364 7190 h312 (by decide) (by decide +kernel)
  have h314 : safe 3897440 771483 := @advance 3857424 763919 2501 7564 h313 (by decide) (by decide +kernel)
  have h315 : safe 3939808 779487 := @advance 3897440 771483 2648 8004 h314 (by decide) (by decide +kernel)
  have h316 : safe 3984352 787959 := @advance 3939808 779487 2784 8472 h315 (by decide) (by decide +kernel)
  have h317 : safe 4031056 796866 := @advance 3984352 787959 2919 8907 h316 (by decide) (by decide +kernel)
  have h318 : safe 4080896 806211 := @advance 4031056 796866 3115 9345 h317 (by decide) (by decide +kernel)
  have h319 : safe 4133088 816178 := @advance 4080896 806211 3262 9967 h318 (by decide) (by decide +kernel)
  have h320 : safe 4188560 826617 := @advance 4133088 816178 3467 10439 h319 (by decide) (by decide +kernel)
  have h321 : safe 4247104 837709 := @advance 4188560 826617 3659 11092 h320 (by decide) (by decide +kernel)
  have h322 : safe 4308800 849418 := @advance 4247104 837709 3856 11709 h321 (by decide) (by decide +kernel)
  have h323 : safe 4373840 861758 := @advance 4308800 849418 4065 12340 h322 (by decide) (by decide +kernel)
  have h324 : safe 4443408 874767 := @advance 4373840 861758 4348 13009 h323 (by decide) (by decide +kernel)
  have h325 : safe 4517232 888681 := @advance 4443408 874767 4614 13914 h324 (by decide) (by decide +kernel)
  have h326 : safe 4595536 903446 := @advance 4517232 888681 4894 14765 h325 (by decide) (by decide +kernel)
  have h327 : safe 4678624 919106 := @advance 4595536 903446 5193 15660 h326 (by decide) (by decide +kernel)
  have h328 : safe 4767344 935721 := @advance 4678624 919106 5545 16615 h327 (by decide) (by decide +kernel)
  have h329 : safe 4861600 953468 := @advance 4767344 935721 5891 17747 h328 (by decide) (by decide +kernel)
  have h330 : safe 4962592 972314 := @advance 4861600 953468 6312 18846 h329 (by decide) (by decide +kernel)
  have h331 : safe 5070128 992518 := @advance 4962592 972314 6721 20204 h330 (by decide) (by decide +kernel)
  have h332 : safe 5184464 1014024 := @advance 5070128 992518 7146 21506 h331 (by decide) (by decide +kernel)
  have h333 : safe 5307360 1036891 := @advance 5184464 1014024 7681 22867 h332 (by decide) (by decide +kernel)
  have h334 : safe 5438192 1061471 := @advance 5307360 1036891 8177 24580 h333 (by decide) (by decide +kernel)
  have h335 : safe 5569264 1086091 := @advance 5438192 1061471 8192 24620 h334 (by decide) (by decide +kernel)
  have h336 : safe 5700336 1110676 := @advance 5569264 1086091 8192 24585 h335 (by decide) (by decide +kernel)
  have h337 : safe 5831408 1135237 := @advance 5700336 1110676 8192 24561 h336 (by decide) (by decide +kernel)
  have h338 : safe 5962480 1159537 := @advance 5831408 1135237 8192 24300 h337 (by decide) (by decide +kernel)
  have h339 : safe 6093552 1184044 := @advance 5962480 1159537 8192 24507 h338 (by decide) (by decide +kernel)
  have h340 : safe 6224624 1208446 := @advance 6093552 1184044 8192 24402 h339 (by decide) (by decide +kernel)
  have h341 : safe 6355696 1232751 := @advance 6224624 1208446 8192 24305 h340 (by decide) (by decide +kernel)
  have h342 : safe 6486768 1257345 := @advance 6355696 1232751 8192 24594 h341 (by decide) (by decide +kernel)
  have h343 : safe 6617840 1281535 := @advance 6486768 1257345 8192 24190 h342 (by decide) (by decide +kernel)
  have h344 : safe 6748912 1305840 := @advance 6617840 1281535 8192 24305 h343 (by decide) (by decide +kernel)
  have h345 : safe 6879984 1330141 := @advance 6748912 1305840 8192 24301 h344 (by decide) (by decide +kernel)
  have h346 : safe 7011056 1354294 := @advance 6879984 1330141 8192 24153 h345 (by decide) (by decide +kernel)
  have h347 : safe 7142128 1378477 := @advance 7011056 1354294 8192 24183 h346 (by decide) (by decide +kernel)
  have h348 : safe 7273200 1402771 := @advance 7142128 1378477 8192 24294 h347 (by decide) (by decide +kernel)
  have h349 : safe 7404272 1427059 := @advance 7273200 1402771 8192 24288 h348 (by decide) (by decide +kernel)
  have h350 : safe 7535344 1451374 := @advance 7404272 1427059 8192 24315 h349 (by decide) (by decide +kernel)
  have h351 : safe 7666416 1475525 := @advance 7535344 1451374 8192 24151 h350 (by decide) (by decide +kernel)
  have h352 : safe 7797488 1499836 := @advance 7666416 1475525 8192 24311 h351 (by decide) (by decide +kernel)
  have h353 : safe 7928560 1523879 := @advance 7797488 1499836 8192 24043 h352 (by decide) (by decide +kernel)
  have h354 : safe 8059632 1548042 := @advance 7928560 1523879 8192 24163 h353 (by decide) (by decide +kernel)
  have h355 : safe 8190704 1572284 := @advance 8059632 1548042 8192 24242 h354 (by decide) (by decide +kernel)
  have h356 : safe 8321776 1596347 := @advance 8190704 1572284 8192 24063 h355 (by decide) (by decide +kernel)
  have h357 : safe 8452848 1620608 := @advance 8321776 1596347 8192 24261 h356 (by decide) (by decide +kernel)
  have h358 : safe 8583920 1644528 := @advance 8452848 1620608 8192 23920 h357 (by decide) (by decide +kernel)
  have h359 : safe 8714992 1668464 := @advance 8583920 1644528 8192 23936 h358 (by decide) (by decide +kernel)
  have h360 : safe 8846064 1692565 := @advance 8714992 1668464 8192 24101 h359 (by decide) (by decide +kernel)
  have h361 : safe 8977136 1716730 := @advance 8846064 1692565 8192 24165 h360 (by decide) (by decide +kernel)
  have h362 : safe 9108208 1740768 := @advance 8977136 1716730 8192 24038 h361 (by decide) (by decide +kernel)
  have h363 : safe 9239280 1764783 := @advance 9108208 1740768 8192 24015 h362 (by decide) (by decide +kernel)
  have h364 : safe 9370352 1788768 := @advance 9239280 1764783 8192 23985 h363 (by decide) (by decide +kernel)
  have h365 : safe 9501424 1812893 := @advance 9370352 1788768 8192 24125 h364 (by decide) (by decide +kernel)
  have h366 : safe 9632496 1836850 := @advance 9501424 1812893 8192 23957 h365 (by decide) (by decide +kernel)
  have h367 : safe 9763568 1860838 := @advance 9632496 1836850 8192 23988 h366 (by decide) (by decide +kernel)
  have h368 : safe 9894640 1884930 := @advance 9763568 1860838 8192 24092 h367 (by decide) (by decide +kernel)
  have h369 : safe 10000016 1904330 := @advance 9894640 1884930 6586 19400 h368 (by decide) (by decide +kernel)
  exact h369

end SemiCert

theorem OMA.solution : OMA.R_oeis_a357741_R2.H1 := by
  intro x hx hs
  exact SemiCert.complete.2 x (by omega) hs
