import OMAReductions.R_oeis_a247893_R1
import Mathlib

-- Step oeis-a247893.R1.H1: hypothesis H1 of reduction oeis-a247893.R1 (proved)
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open OMA.S_oeis_a247893

namespace OMA.AuxStep

-- The geometric quotient has a set bit at every multiple of d.
-- Align it to the block starting at a and exclude the divisor itself.
def geo (d n : Nat) := ((1 <<< (d * (n / d + 2))) - 1) / ((1 <<< d) - 1)
def mark (a n d : Nat) :=
  if a < d+d then geo d n <<< (d+d-a) else geo d n >>> (a % d)
inductive Tree where
  | leaf (d : Nat)
  | node (l r : Tree)

def sieve (a n : Nat) : Tree → Nat
  | .leaf d => if d < 2 then 0 else mark a n d
  | .node l r => sieve a n l ||| sieve a n r

def cover : Tree → Nat
  | .leaf d => 1 <<< d
  | .node l r => cover l ||| cover r

-- Count one residue class of bit positions at a time. After shifting,
-- each selected bit contributes one modulo 2^32 - 1.
def rows (x n : Nat) : Nat → Nat
  | 0 => 0
  | r+1 => rows x n r + ((((x &&& (geo 32 n <<< r)) % (1 <<< n)) >>> r) % 4294967295)

def primes : Tree :=
  (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 2)
  (.leaf 3))
  (.node (.leaf 5)
  (.node (.leaf 7)
  (.leaf 11))))
  (.node (.node (.leaf 13)
  (.leaf 17))
  (.node (.leaf 19)
  (.node (.leaf 23)
  (.leaf 29)))))
  (.node (.node (.node (.leaf 31)
  (.leaf 37))
  (.node (.leaf 41)
  (.node (.leaf 43)
  (.leaf 47))))
  (.node (.node (.leaf 53)
  (.node (.leaf 59)
  (.leaf 61)))
  (.node (.leaf 67)
  (.node (.leaf 71)
  (.leaf 73))))))
  (.node (.node (.node (.node (.leaf 79)
  (.leaf 83))
  (.node (.leaf 89)
  (.node (.leaf 97)
  (.leaf 101))))
  (.node (.node (.leaf 103)
  (.leaf 107))
  (.node (.leaf 109)
  (.node (.leaf 113)
  (.leaf 127)))))
  (.node (.node (.node (.leaf 131)
  (.leaf 137))
  (.node (.leaf 139)
  (.node (.leaf 149)
  (.leaf 151))))
  (.node (.node (.leaf 157)
  (.node (.leaf 163)
  (.leaf 167)))
  (.node (.leaf 173)
  (.node (.leaf 179)
  (.leaf 181)))))))
  (.node (.node (.node (.node (.node (.leaf 191)
  (.leaf 193))
  (.node (.leaf 197)
  (.node (.leaf 199)
  (.leaf 211))))
  (.node (.node (.leaf 223)
  (.leaf 227))
  (.node (.leaf 229)
  (.node (.leaf 233)
  (.leaf 239)))))
  (.node (.node (.node (.leaf 241)
  (.leaf 251))
  (.node (.leaf 257)
  (.node (.leaf 263)
  (.leaf 269))))
  (.node (.node (.leaf 271)
  (.node (.leaf 277)
  (.leaf 281)))
  (.node (.leaf 283)
  (.node (.leaf 293)
  (.leaf 307))))))
  (.node (.node (.node (.node (.leaf 311)
  (.leaf 313))
  (.node (.leaf 317)
  (.node (.leaf 331)
  (.leaf 337))))
  (.node (.node (.leaf 347)
  (.node (.leaf 349)
  (.leaf 353)))
  (.node (.leaf 359)
  (.node (.leaf 367)
  (.leaf 373)))))
  (.node (.node (.node (.leaf 379)
  (.leaf 383))
  (.node (.leaf 389)
  (.node (.leaf 397)
  (.leaf 401))))
  (.node (.node (.leaf 409)
  (.node (.leaf 419)
  (.leaf 421)))
  (.node (.leaf 431)
  (.node (.leaf 433)
  (.leaf 439))))))))
  (.node (.node (.node (.node (.node (.node (.leaf 443)
  (.leaf 449))
  (.node (.leaf 457)
  (.node (.leaf 461)
  (.leaf 463))))
  (.node (.node (.leaf 467)
  (.leaf 479))
  (.node (.leaf 487)
  (.node (.leaf 491)
  (.leaf 499)))))
  (.node (.node (.node (.leaf 503)
  (.leaf 509))
  (.node (.leaf 521)
  (.node (.leaf 523)
  (.leaf 541))))
  (.node (.node (.leaf 547)
  (.node (.leaf 557)
  (.leaf 563)))
  (.node (.leaf 569)
  (.node (.leaf 571)
  (.leaf 577))))))
  (.node (.node (.node (.node (.leaf 587)
  (.leaf 593))
  (.node (.leaf 599)
  (.node (.leaf 601)
  (.leaf 607))))
  (.node (.node (.leaf 613)
  (.leaf 617))
  (.node (.leaf 619)
  (.node (.leaf 631)
  (.leaf 641)))))
  (.node (.node (.node (.leaf 643)
  (.leaf 647))
  (.node (.leaf 653)
  (.node (.leaf 659)
  (.leaf 661))))
  (.node (.node (.leaf 673)
  (.node (.leaf 677)
  (.leaf 683)))
  (.node (.leaf 691)
  (.node (.leaf 701)
  (.leaf 709)))))))
  (.node (.node (.node (.node (.node (.leaf 719)
  (.leaf 727))
  (.node (.leaf 733)
  (.node (.leaf 739)
  (.leaf 743))))
  (.node (.node (.leaf 751)
  (.leaf 757))
  (.node (.leaf 761)
  (.node (.leaf 769)
  (.leaf 773)))))
  (.node (.node (.node (.leaf 787)
  (.leaf 797))
  (.node (.leaf 809)
  (.node (.leaf 811)
  (.leaf 821))))
  (.node (.node (.leaf 823)
  (.node (.leaf 827)
  (.leaf 829)))
  (.node (.leaf 839)
  (.node (.leaf 853)
  (.leaf 857))))))
  (.node (.node (.node (.node (.leaf 859)
  (.leaf 863))
  (.node (.leaf 877)
  (.node (.leaf 881)
  (.leaf 883))))
  (.node (.node (.leaf 887)
  (.node (.leaf 907)
  (.leaf 911)))
  (.node (.leaf 919)
  (.node (.leaf 929)
  (.leaf 937)))))
  (.node (.node (.node (.leaf 941)
  (.leaf 947))
  (.node (.leaf 953)
  (.node (.leaf 967)
  (.leaf 971))))
  (.node (.node (.leaf 977)
  (.node (.leaf 983)
  (.leaf 991)))
  (.node (.leaf 997)
  (.node (.leaf 1009)
  (.leaf 1013)))))))))
  (.node (.node (.node (.node (.node (.node (.node (.leaf 1019)
  (.leaf 1021))
  (.node (.leaf 1031)
  (.node (.leaf 1033)
  (.leaf 1039))))
  (.node (.node (.leaf 1049)
  (.leaf 1051))
  (.node (.leaf 1061)
  (.node (.leaf 1063)
  (.leaf 1069)))))
  (.node (.node (.node (.leaf 1087)
  (.leaf 1091))
  (.node (.leaf 1093)
  (.node (.leaf 1097)
  (.leaf 1103))))
  (.node (.node (.leaf 1109)
  (.node (.leaf 1117)
  (.leaf 1123)))
  (.node (.leaf 1129)
  (.node (.leaf 1151)
  (.leaf 1153))))))
  (.node (.node (.node (.node (.leaf 1163)
  (.leaf 1171))
  (.node (.leaf 1181)
  (.node (.leaf 1187)
  (.leaf 1193))))
  (.node (.node (.leaf 1201)
  (.leaf 1213))
  (.node (.leaf 1217)
  (.node (.leaf 1223)
  (.leaf 1229)))))
  (.node (.node (.node (.leaf 1231)
  (.leaf 1237))
  (.node (.leaf 1249)
  (.node (.leaf 1259)
  (.leaf 1277))))
  (.node (.node (.leaf 1279)
  (.node (.leaf 1283)
  (.leaf 1289)))
  (.node (.leaf 1291)
  (.node (.leaf 1297)
  (.leaf 1301)))))))
  (.node (.node (.node (.node (.node (.leaf 1303)
  (.leaf 1307))
  (.node (.leaf 1319)
  (.node (.leaf 1321)
  (.leaf 1327))))
  (.node (.node (.leaf 1361)
  (.leaf 1367))
  (.node (.leaf 1373)
  (.node (.leaf 1381)
  (.leaf 1399)))))
  (.node (.node (.node (.leaf 1409)
  (.leaf 1423))
  (.node (.leaf 1427)
  (.node (.leaf 1429)
  (.leaf 1433))))
  (.node (.node (.leaf 1439)
  (.node (.leaf 1447)
  (.leaf 1451)))
  (.node (.leaf 1453)
  (.node (.leaf 1459)
  (.leaf 1471))))))
  (.node (.node (.node (.node (.leaf 1481)
  (.leaf 1483))
  (.node (.leaf 1487)
  (.node (.leaf 1489)
  (.leaf 1493))))
  (.node (.node (.leaf 1499)
  (.node (.leaf 1511)
  (.leaf 1523)))
  (.node (.leaf 1531)
  (.node (.leaf 1543)
  (.leaf 1549)))))
  (.node (.node (.node (.leaf 1553)
  (.leaf 1559))
  (.node (.leaf 1567)
  (.node (.leaf 1571)
  (.leaf 1579))))
  (.node (.node (.leaf 1583)
  (.node (.leaf 1597)
  (.leaf 1601)))
  (.node (.leaf 1607)
  (.node (.leaf 1609)
  (.leaf 1613))))))))
  (.node (.node (.node (.node (.node (.node (.leaf 1619)
  (.leaf 1621))
  (.node (.leaf 1627)
  (.node (.leaf 1637)
  (.leaf 1657))))
  (.node (.node (.leaf 1663)
  (.leaf 1667))
  (.node (.leaf 1669)
  (.node (.leaf 1693)
  (.leaf 1697)))))
  (.node (.node (.node (.leaf 1699)
  (.leaf 1709))
  (.node (.leaf 1721)
  (.node (.leaf 1723)
  (.leaf 1733))))
  (.node (.node (.leaf 1741)
  (.node (.leaf 1747)
  (.leaf 1753)))
  (.node (.leaf 1759)
  (.node (.leaf 1777)
  (.leaf 1783))))))
  (.node (.node (.node (.node (.leaf 1787)
  (.leaf 1789))
  (.node (.leaf 1801)
  (.node (.leaf 1811)
  (.leaf 1823))))
  (.node (.node (.leaf 1831)
  (.leaf 1847))
  (.node (.leaf 1861)
  (.node (.leaf 1867)
  (.leaf 1871)))))
  (.node (.node (.node (.leaf 1873)
  (.leaf 1877))
  (.node (.leaf 1879)
  (.node (.leaf 1889)
  (.leaf 1901))))
  (.node (.node (.leaf 1907)
  (.node (.leaf 1913)
  (.leaf 1931)))
  (.node (.leaf 1933)
  (.node (.leaf 1949)
  (.leaf 1951)))))))
  (.node (.node (.node (.node (.node (.leaf 1973)
  (.leaf 1979))
  (.node (.leaf 1987)
  (.node (.leaf 1993)
  (.leaf 1997))))
  (.node (.node (.leaf 1999)
  (.leaf 2003))
  (.node (.leaf 2011)
  (.node (.leaf 2017)
  (.leaf 2027)))))
  (.node (.node (.node (.leaf 2029)
  (.leaf 2039))
  (.node (.leaf 2053)
  (.node (.leaf 2063)
  (.leaf 2069))))
  (.node (.node (.leaf 2081)
  (.node (.leaf 2083)
  (.leaf 2087)))
  (.node (.leaf 2089)
  (.node (.leaf 2099)
  (.leaf 2111))))))
  (.node (.node (.node (.node (.leaf 2113)
  (.leaf 2129))
  (.node (.leaf 2131)
  (.node (.leaf 2137)
  (.leaf 2141))))
  (.node (.node (.leaf 2143)
  (.node (.leaf 2153)
  (.leaf 2161)))
  (.node (.leaf 2179)
  (.node (.leaf 2203)
  (.leaf 2207)))))
  (.node (.node (.node (.leaf 2213)
  (.leaf 2221))
  (.node (.leaf 2237)
  (.node (.leaf 2239)
  (.leaf 2243))))
  (.node (.node (.leaf 2251)
  (.node (.leaf 2267)
  (.leaf 2269)))
  (.node (.leaf 2273)
  (.node (.leaf 2281)
  (.leaf 2287))))))))))
  (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 2293)
  (.leaf 2297))
  (.node (.leaf 2309)
  (.node (.leaf 2311)
  (.leaf 2333))))
  (.node (.node (.leaf 2339)
  (.leaf 2341))
  (.node (.leaf 2347)
  (.node (.leaf 2351)
  (.leaf 2357)))))
  (.node (.node (.node (.leaf 2371)
  (.leaf 2377))
  (.node (.leaf 2381)
  (.node (.leaf 2383)
  (.leaf 2389))))
  (.node (.node (.leaf 2393)
  (.node (.leaf 2399)
  (.leaf 2411)))
  (.node (.leaf 2417)
  (.node (.leaf 2423)
  (.leaf 2437))))))
  (.node (.node (.node (.node (.leaf 2441)
  (.leaf 2447))
  (.node (.leaf 2459)
  (.node (.leaf 2467)
  (.leaf 2473))))
  (.node (.node (.leaf 2477)
  (.leaf 2503))
  (.node (.leaf 2521)
  (.node (.leaf 2531)
  (.leaf 2539)))))
  (.node (.node (.node (.leaf 2543)
  (.leaf 2549))
  (.node (.leaf 2551)
  (.node (.leaf 2557)
  (.leaf 2579))))
  (.node (.node (.leaf 2591)
  (.node (.leaf 2593)
  (.leaf 2609)))
  (.node (.leaf 2617)
  (.node (.leaf 2621)
  (.leaf 2633)))))))
  (.node (.node (.node (.node (.node (.leaf 2647)
  (.leaf 2657))
  (.node (.leaf 2659)
  (.node (.leaf 2663)
  (.leaf 2671))))
  (.node (.node (.leaf 2677)
  (.leaf 2683))
  (.node (.leaf 2687)
  (.node (.leaf 2689)
  (.leaf 2693)))))
  (.node (.node (.node (.leaf 2699)
  (.leaf 2707))
  (.node (.leaf 2711)
  (.node (.leaf 2713)
  (.leaf 2719))))
  (.node (.node (.leaf 2729)
  (.node (.leaf 2731)
  (.leaf 2741)))
  (.node (.leaf 2749)
  (.node (.leaf 2753)
  (.leaf 2767))))))
  (.node (.node (.node (.node (.leaf 2777)
  (.leaf 2789))
  (.node (.leaf 2791)
  (.node (.leaf 2797)
  (.leaf 2801))))
  (.node (.node (.leaf 2803)
  (.node (.leaf 2819)
  (.leaf 2833)))
  (.node (.leaf 2837)
  (.node (.leaf 2843)
  (.leaf 2851)))))
  (.node (.node (.node (.leaf 2857)
  (.leaf 2861))
  (.node (.leaf 2879)
  (.node (.leaf 2887)
  (.leaf 2897))))
  (.node (.node (.leaf 2903)
  (.node (.leaf 2909)
  (.leaf 2917)))
  (.node (.leaf 2927)
  (.node (.leaf 2939)
  (.leaf 2953))))))))
  (.node (.node (.node (.node (.node (.node (.leaf 2957)
  (.leaf 2963))
  (.node (.leaf 2969)
  (.node (.leaf 2971)
  (.leaf 2999))))
  (.node (.node (.leaf 3001)
  (.leaf 3011))
  (.node (.leaf 3019)
  (.node (.leaf 3023)
  (.leaf 3037)))))
  (.node (.node (.node (.leaf 3041)
  (.leaf 3049))
  (.node (.leaf 3061)
  (.node (.leaf 3067)
  (.leaf 3079))))
  (.node (.node (.leaf 3083)
  (.node (.leaf 3089)
  (.leaf 3109)))
  (.node (.leaf 3119)
  (.node (.leaf 3121)
  (.leaf 3137))))))
  (.node (.node (.node (.node (.leaf 3163)
  (.leaf 3167))
  (.node (.leaf 3169)
  (.node (.leaf 3181)
  (.leaf 3187))))
  (.node (.node (.leaf 3191)
  (.leaf 3203))
  (.node (.leaf 3209)
  (.node (.leaf 3217)
  (.leaf 3221)))))
  (.node (.node (.node (.leaf 3229)
  (.leaf 3251))
  (.node (.leaf 3253)
  (.node (.leaf 3257)
  (.leaf 3259))))
  (.node (.node (.leaf 3271)
  (.node (.leaf 3299)
  (.leaf 3301)))
  (.node (.leaf 3307)
  (.node (.leaf 3313)
  (.leaf 3319)))))))
  (.node (.node (.node (.node (.node (.leaf 3323)
  (.leaf 3329))
  (.node (.leaf 3331)
  (.node (.leaf 3343)
  (.leaf 3347))))
  (.node (.node (.leaf 3359)
  (.leaf 3361))
  (.node (.leaf 3371)
  (.node (.leaf 3373)
  (.leaf 3389)))))
  (.node (.node (.node (.leaf 3391)
  (.leaf 3407))
  (.node (.leaf 3413)
  (.node (.leaf 3433)
  (.leaf 3449))))
  (.node (.node (.leaf 3457)
  (.node (.leaf 3461)
  (.leaf 3463)))
  (.node (.leaf 3467)
  (.node (.leaf 3469)
  (.leaf 3491))))))
  (.node (.node (.node (.node (.leaf 3499)
  (.leaf 3511))
  (.node (.leaf 3517)
  (.node (.leaf 3527)
  (.leaf 3529))))
  (.node (.node (.leaf 3533)
  (.node (.leaf 3539)
  (.leaf 3541)))
  (.node (.leaf 3547)
  (.node (.leaf 3557)
  (.leaf 3559)))))
  (.node (.node (.node (.leaf 3571)
  (.leaf 3581))
  (.node (.leaf 3583)
  (.node (.leaf 3593)
  (.leaf 3607))))
  (.node (.node (.leaf 3613)
  (.node (.leaf 3617)
  (.leaf 3623)))
  (.node (.leaf 3631)
  (.node (.leaf 3637)
  (.leaf 3643)))))))))
  (.node (.node (.node (.node (.node (.node (.node (.leaf 3659)
  (.leaf 3671))
  (.node (.leaf 3673)
  (.node (.leaf 3677)
  (.leaf 3691))))
  (.node (.node (.leaf 3697)
  (.leaf 3701))
  (.node (.leaf 3709)
  (.node (.leaf 3719)
  (.leaf 3727)))))
  (.node (.node (.node (.leaf 3733)
  (.leaf 3739))
  (.node (.leaf 3761)
  (.node (.leaf 3767)
  (.leaf 3769))))
  (.node (.node (.leaf 3779)
  (.node (.leaf 3793)
  (.leaf 3797)))
  (.node (.leaf 3803)
  (.node (.leaf 3821)
  (.leaf 3823))))))
  (.node (.node (.node (.node (.leaf 3833)
  (.leaf 3847))
  (.node (.leaf 3851)
  (.node (.leaf 3853)
  (.leaf 3863))))
  (.node (.node (.leaf 3877)
  (.leaf 3881))
  (.node (.leaf 3889)
  (.node (.leaf 3907)
  (.leaf 3911)))))
  (.node (.node (.node (.leaf 3917)
  (.leaf 3919))
  (.node (.leaf 3923)
  (.node (.leaf 3929)
  (.leaf 3931))))
  (.node (.node (.leaf 3943)
  (.node (.leaf 3947)
  (.leaf 3967)))
  (.node (.leaf 3989)
  (.node (.leaf 4001)
  (.leaf 4003)))))))
  (.node (.node (.node (.node (.node (.leaf 4007)
  (.leaf 4013))
  (.node (.leaf 4019)
  (.node (.leaf 4021)
  (.leaf 4027))))
  (.node (.node (.leaf 4049)
  (.leaf 4051))
  (.node (.leaf 4057)
  (.node (.leaf 4073)
  (.leaf 4079)))))
  (.node (.node (.node (.leaf 4091)
  (.leaf 4093))
  (.node (.leaf 4099)
  (.node (.leaf 4111)
  (.leaf 4127))))
  (.node (.node (.leaf 4129)
  (.node (.leaf 4133)
  (.leaf 4139)))
  (.node (.leaf 4153)
  (.node (.leaf 4157)
  (.leaf 4159))))))
  (.node (.node (.node (.node (.leaf 4177)
  (.leaf 4201))
  (.node (.leaf 4211)
  (.node (.leaf 4217)
  (.leaf 4219))))
  (.node (.node (.leaf 4229)
  (.node (.leaf 4231)
  (.leaf 4241)))
  (.node (.leaf 4243)
  (.node (.leaf 4253)
  (.leaf 4259)))))
  (.node (.node (.node (.leaf 4261)
  (.leaf 4271))
  (.node (.leaf 4273)
  (.node (.leaf 4283)
  (.leaf 4289))))
  (.node (.node (.leaf 4297)
  (.node (.leaf 4327)
  (.leaf 4337)))
  (.node (.leaf 4339)
  (.node (.leaf 4349)
  (.leaf 4357))))))))
  (.node (.node (.node (.node (.node (.node (.leaf 4363)
  (.leaf 4373))
  (.node (.leaf 4391)
  (.node (.leaf 4397)
  (.leaf 4409))))
  (.node (.node (.leaf 4421)
  (.leaf 4423))
  (.node (.leaf 4441)
  (.node (.leaf 4447)
  (.leaf 4451)))))
  (.node (.node (.node (.leaf 4457)
  (.leaf 4463))
  (.node (.leaf 4481)
  (.node (.leaf 4483)
  (.leaf 4493))))
  (.node (.node (.leaf 4507)
  (.node (.leaf 4513)
  (.leaf 4517)))
  (.node (.leaf 4519)
  (.node (.leaf 4523)
  (.leaf 4547))))))
  (.node (.node (.node (.node (.leaf 4549)
  (.leaf 4561))
  (.node (.leaf 4567)
  (.node (.leaf 4583)
  (.leaf 4591))))
  (.node (.node (.leaf 4597)
  (.node (.leaf 4603)
  (.leaf 4621)))
  (.node (.leaf 4637)
  (.node (.leaf 4639)
  (.leaf 4643)))))
  (.node (.node (.node (.leaf 4649)
  (.leaf 4651))
  (.node (.leaf 4657)
  (.node (.leaf 4663)
  (.leaf 4673))))
  (.node (.node (.leaf 4679)
  (.node (.leaf 4691)
  (.leaf 4703)))
  (.node (.leaf 4721)
  (.node (.leaf 4723)
  (.leaf 4729)))))))
  (.node (.node (.node (.node (.node (.leaf 4733)
  (.leaf 4751))
  (.node (.leaf 4759)
  (.node (.leaf 4783)
  (.leaf 4787))))
  (.node (.node (.leaf 4789)
  (.leaf 4793))
  (.node (.leaf 4799)
  (.node (.leaf 4801)
  (.leaf 4813)))))
  (.node (.node (.node (.leaf 4817)
  (.leaf 4831))
  (.node (.leaf 4861)
  (.node (.leaf 4871)
  (.leaf 4877))))
  (.node (.node (.leaf 4889)
  (.node (.leaf 4903)
  (.leaf 4909)))
  (.node (.leaf 4919)
  (.node (.leaf 4931)
  (.leaf 4933))))))
  (.node (.node (.node (.node (.leaf 4937)
  (.leaf 4943))
  (.node (.leaf 4951)
  (.node (.leaf 4957)
  (.leaf 4967))))
  (.node (.node (.leaf 4969)
  (.node (.leaf 4973)
  (.leaf 4987)))
  (.node (.leaf 4993)
  (.node (.leaf 4999)
  (.leaf 5003)))))
  (.node (.node (.node (.leaf 5009)
  (.leaf 5011))
  (.node (.leaf 5021)
  (.node (.leaf 5023)
  (.leaf 5039))))
  (.node (.node (.leaf 5051)
  (.node (.leaf 5059)
  (.leaf 5077)))
  (.node (.leaf 5081)
  (.node (.leaf 5087)
  (.leaf 5099)))))))))))
def total (a n : Nat) := rows (sieve a n primes) n 32
lemma geomBit (d k i : Nat) (hd : 0 < d) (hi : i < d*k) :
    (((2^(d*k)-1)/(2^d-1) : Nat).testBit i = true) ↔ d ∣ i := by
  induction k generalizing i with
  | zero => simp at hi
  | succ k ih =>
    have hp : 1 < 2^d := Nat.one_lt_two_pow (by omega)
    have hdiv : 2^d-1 ∣ 2^(d*k)-1 := by
      rw [pow_mul]
      simpa only [one_pow] using Nat.sub_dvd_pow_sub_pow (2^d) 1 k
    have he : (2^(d*(k+1))-1)/(2^d-1) = 2^d*((2^(d*k)-1)/(2^d-1))+1 := by
      apply Nat.div_eq_of_eq_mul_left (by omega)
      rw [Nat.add_mul, Nat.mul_assoc, Nat.div_mul_cancel hdiv, Nat.mul_add, Nat.mul_one, pow_add]
      have ht := Nat.two_pow_pos (d*k)
      have hm := Nat.mul_le_mul_left (2^d) ht
      rw [Nat.mul_sub, Nat.mul_comm (2^(d*k))]
      omega
    rw [he, Nat.testBit_two_pow_mul_add _ hp]
    split
    · rename_i h
      rw [show (1:Nat) = 2^0 by rfl, Nat.testBit_two_pow, decide_eq_true_eq]
      exact ⟨fun e => e ▸ dvd_zero d, fun h' => (Nat.eq_zero_of_dvd_of_lt h' h).symm⟩
    · rw [Nat.mul_add, Nat.mul_one] at hi
      rw [ih _ (by omega)]
      simpa [Nat.sub_add_cancel (show d ≤ i by omega)] using
        (Nat.dvd_add_iff_left (k := d) (m := i-d) (dvd_refl d))

lemma geoBit (d n i : Nat) (hd : 0 < d) (hi : i < n+d) :
    (geo d n).testBit i = true ↔ d ∣ i := by
  unfold geo
  simp only [Nat.shiftLeft_eq, one_mul]
  apply geomBit _ _ _ hd
  rw [Nat.mul_add]
  have := Nat.mod_add_div n d
  have := Nat.mod_lt n hd
  omega

lemma markBit (a n i d : Nat) (hd : 2 ≤ d) (hi : i < n) :
    (mark a n d).testBit i = true ↔ d+d ≤ a+i ∧ d ∣ a+i := by
  unfold mark
  split
  · rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
        geoBit _ _ _ (by omega) (by omega)]
    constructor
    · rintro ⟨h,h'⟩
      exact ⟨by omega, by
        rw [show a+i = d+d+(i-(d+d-a)) by omega]
        exact dvd_add (dvd_add (dvd_refl _) (dvd_refl _)) h'⟩
    · rintro ⟨h,h'⟩
      refine ⟨by omega, ?_⟩
      rw [show i-(d+d-a) = a+i-(d+d) by omega]
      exact Nat.dvd_sub h' (dvd_add (dvd_refl _) (dvd_refl _))
  · have := Nat.mod_lt a (show 0 < d by omega)
    rw [Nat.testBit_shiftRight, geoBit _ _ _ (by omega) (by omega),
        and_iff_right (by omega : d+d ≤ a+i), Nat.dvd_iff_mod_eq_zero,
        Nat.dvd_iff_mod_eq_zero, Nat.mod_add_mod]

lemma sieveBit (a n i : Nat) (hi : i < n) (t : Tree) :
    (sieve a n t).testBit i = true ↔
      ∃ d, (cover t).testBit d = true ∧ 2 ≤ d ∧ d+d ≤ a+i ∧ d ∣ a+i := by
  induction t with
  | leaf d =>
    simp only [sieve, cover, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow,
      decide_eq_true_eq]
    split
    · simp [show ¬ 2 ≤ d by omega]
    · rw [markBit _ _ _ _ (by omega) hi]; grind
  | node l r hl hr =>
    simp only [sieve, cover, Nat.testBit_or, Bool.or_eq_true, hl, hr]
    grind

-- Each integer from 2 through 5100 is listed or has a proper listed factor.
lemma covered : ((cover primes ||| sieve 0 5101 primes ||| 3) % (1 <<< 5101)) =
    (1 <<< 5101) - 1 := by decide +kernel

lemma noFactor {p d : Nat} (hp : Nat.Prime p) (hd : 2 ≤ d) (hle : d+d ≤ p)
    (h : d ∣ p) : False := by
  rcases (Nat.dvd_prime hp).mp h with h | h <;> omega

lemma hasPrime (p : Nat) (hp : Nat.Prime p) (h : p < 5101) :
    (cover primes).testBit p = true := by
  have he := congrArg (fun x : Nat => x.testBit p) covered
  have h2 := hp.two_le
  have ht : (3:Nat).testBit p = false := by
    rw [show (3:Nat) = 2^2-1 by rfl, Nat.testBit_two_pow_sub_one]
    simp; omega
  simp only [Nat.shiftLeft_eq, one_mul, Nat.testBit_mod_two_pow, decide_eq_true h,
    Nat.testBit_two_pow_sub_one, Bool.true_and, Nat.testBit_or, ht, Bool.or_false,
    Bool.or_eq_true] at he
  rcases he with he | he
  · exact he
  · obtain ⟨d,_,hd,hle,hdiv⟩ := (sieveBit 0 5101 p h primes).mp he
    simp only [zero_add] at hle hdiv
    exact (noFactor hp hd hle hdiv).elim

lemma bigBit (a n i : Nat) (ha : 2 ≤ a) (hn : a+n ≤ 26000000) (hi : i < n) :
    (sieve a n primes).testBit i = true ↔ ¬ Nat.Prime (a+i) := by
  rw [sieveBit a n i hi]
  constructor
  · rintro ⟨d,_,hd,hle,hdiv⟩ hp
    exact noFactor hp hd hle hdiv
  · intro h
    have hp := Nat.minFac_prime (show a+i ≠ 1 by omega)
    have hs := Nat.minFac_sq_le_self (by omega : 0 < a+i) h
    have hd := hp.two_le
    have hl : (a+i).minFac < 5101 := by nlinarith
    exact ⟨_, hasPrime _ hp hl, hd, by nlinarith, Nat.minFac_dvd _⟩

def col (x r i : Nat) : Prop := i % 32 = r ∧ x.testBit i = true

instance (x r : Nat) : DecidablePred (col x r) := fun i => by unfold col; infer_instance

lemma colBit (x n r i : Nat) (hr : r < 32) (hi : i < n) :
    (x &&& (geo 32 n <<< r)).testBit i = true ↔ col x r i := by
  rw [Nat.testBit_and, Nat.testBit_shiftLeft, Bool.and_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, geoBit _ _ _ (by decide) (by omega), Nat.dvd_iff_mod_eq_zero]
  unfold col
  by_cases hx : x.testBit i = true <;> simp [hx]
  omega

lemma rowCount (x n r j : Nat) (hr : r < 32) (hj : j ≤ n) (hn : n < 4294967295) :
    ((((x &&& (geo 32 n <<< r)) % (1 <<< j)) >>> r) % 4294967295) =
      Nat.count (col x r) j := by
  simp only [Nat.shiftLeft_eq (1 : Nat), one_mul, Nat.shiftRight_eq_div_pow]
  induction j with
  | zero => simp [Nat.mod_one]
  | succ j ih =>
    rw [Nat.count_succ, pow_succ, Nat.mod_mul]
    have hb := colBit x n r j hr hj
    rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq] at hb
    specialize ih (by omega)
    split
    · rename_i h
      rw [hb.mpr h, Nat.mul_one]
      have he := h.1
      have hp : 2^j = 2^r * (2^32)^(j/32) := by
        rw [← pow_mul, ← pow_add, ← he, Nat.mod_add_div]
      rw [hp, Nat.add_mul_div_left _ _ (Nat.two_pow_pos r), ← hp, Nat.add_mod, ih, Nat.pow_mod (2^32),
        show 2^32 % 4294967295 = 1 by decide, one_pow, Nat.add_mod_mod,
        Nat.mod_eq_of_lt (by have := Nat.count_le (col x r) (n := j); omega)]
    · rename_i h
      have hz := mt hb.mp h
      have hz' := Nat.mod_two_eq_zero_or_one ((x &&& (geo 32 n <<< r)) / 2^j)
      rw [hz'.resolve_right hz, Nat.mul_zero, Nat.add_zero, Nat.add_zero, ih]

lemma rows_eq (x n k : Nat) (hk : k ≤ 32) (hn : n < 4294967295) :
    rows x n k = ∑ r ∈ Finset.range k, Nat.count (col x r) n := by
  induction k with
  | zero => simp [rows]
  | succ k ih =>
    rw [rows, ih (by omega), rowCount _ _ _ _ hk le_rfl hn, Finset.sum_range_succ]

lemma sum_eq (x n : Nat) :
    ∑ r ∈ Finset.range 32, Nat.count (col x r) n =
      Nat.count (fun i => x.testBit i = true) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Nat.count_succ, Finset.sum_add_distrib, ih]
    by_cases h : x.testBit n = true
    · simp [col, h, Nat.mod_lt n (by decide : 0 < 32)]
    · simp [col, h]

lemma block (a n : Nat) (ha : 2 ≤ a) (hn : a+n ≤ 26000000) :
    Nat.count Nat.Prime (a+n) + total a n = Nat.count Nat.Prime a + n := by
  unfold total
  rw [rows_eq _ _ _ le_rfl (by omega), sum_eq]
  suffices ∀ j ≤ n, Nat.count Nat.Prime (a+j) +
      Nat.count (fun i => (sieve a n primes).testBit i = true) j =
      Nat.count Nat.Prime a + j from this n le_rfl
  intro j hj
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← Nat.add_assoc, Nat.count_succ, Nat.count_succ]
    specialize ih (by omega)
    have := bigBit a n j ha hn hj
    by_cases h : Nat.Prime (a+j)
    · rw [if_pos h, if_neg (mt this.mp (not_not.mpr h))]; omega
    · rw [if_neg h, if_pos (this.mpr h)]; omega

lemma extend (a n b c : Nat) (ha : 2 ≤ a) (hn : a+n ≤ 26000000)
    (prev : Nat.count Nat.Prime a = b) (h : total a n = c) :
    Nat.count Nat.Prime (a+n) = b+n-c := by
  have := block a n ha hn
  omega

lemma primal (a : Nat) (ha : 2 ≤ a) (hn : a+1 ≤ 26000000)
    (h : (sieve a 1 primes).testBit 0 = false) : Nat.Prime a := by
  have := bigBit a 1 0 ha hn (by decide)
  exact of_not_not fun hp => Bool.false_ne_true (h.symm.trans (this.mpr hp))

lemma count2 : Nat.count Nat.Prime 2 = 0 := by decide +kernel
lemma count11 : Nat.count Nat.Prime 11 = 4 := by
  exact extend 2 9 0 5 (by decide) (by decide) count2 (by decide +kernel)

lemma count37 : Nat.count Nat.Prime 37 = 11 := by
  exact extend 11 26 4 19 (by decide) (by decide) count11 (by decide +kernel)

lemma count149 : Nat.count Nat.Prime 149 = 34 := by
  exact extend 37 112 11 89 (by decide) (by decide) count37 (by decide +kernel)

lemma count379 : Nat.count Nat.Prime 379 = 74 := by
  exact extend 149 230 34 190 (by decide) (by decide) count149 (by decide +kernel)

lemma count1087 : Nat.count Nat.Prime 1087 = 180 := by
  exact extend 379 708 74 602 (by decide) (by decide) count379 (by decide +kernel)

lemma count3511 : Nat.count Nat.Prime 3511 = 489 := by
  exact extend 1087 2424 180 2115 (by decide) (by decide) count1087 (by decide +kernel)

lemma count8513 : Nat.count Nat.Prime 8513 = 1060 := by
  exact extend 3511 5002 489 4431 (by decide) (by decide) count3511 (by decide +kernel)

lemma count24379 : Nat.count Nat.Prime 24379 = 2706 := by
  exact extend 8513 15866 1060 14220 (by decide) (by decide) count8513 (by decide +kernel)

lemma count64591 : Nat.count Nat.Prime 64591 = 6458 := by
  exact extend 24379 40212 2706 36460 (by decide) (by decide) count24379 (by decide +kernel)

lemma count175277 : Nat.count Nat.Prime 175277 = 15931 := by
  exact extend 64591 110686 6458 101213 (by decide) (by decide) count64591 (by decide +kernel)

lemma count481549 : Nat.count Nat.Prime 481549 = 40126 := by
  have count335277 : Nat.count Nat.Prime 335277 = 28821 :=
    extend 175277 160000 15931 147110 (by decide) (by decide) count175277 (by decide +kernel)
  exact extend 335277 146272 28821 134967 (by decide) (by decide) count335277 (by decide +kernel)

lemma count1304707 : Nat.count Nat.Prime 1304707 = 100361 := by
  have count641549 : Nat.count Nat.Prime 641549 = 52188 :=
    extend 481549 160000 40126 147938 (by decide) (by decide) count481549 (by decide +kernel)
  have count801549 : Nat.count Nat.Prime 801549 = 64073 :=
    extend 641549 160000 52188 148115 (by decide) (by decide) count641549 (by decide +kernel)
  have count961549 : Nat.count Nat.Prime 961549 = 75732 :=
    extend 801549 160000 64073 148341 (by decide) (by decide) count801549 (by decide +kernel)
  have count1121549 : Nat.count Nat.Prime 1121549 = 87289 :=
    extend 961549 160000 75732 148443 (by decide) (by decide) count961549 (by decide +kernel)
  have count1281549 : Nat.count Nat.Prime 1281549 = 98714 :=
    extend 1121549 160000 87289 148575 (by decide) (by decide) count1121549 (by decide +kernel)
  exact extend 1281549 23158 98714 21511 (by decide) (by decide) count1281549 (by decide +kernel)

lemma count3523963 : Nat.count Nat.Prime 3523963 = 251710 := by
  have count1464707 : Nat.count Nat.Prime 1464707 = 111672 :=
    extend 1304707 160000 100361 148689 (by decide) (by decide) count1304707 (by decide +kernel)
  have count1624707 : Nat.count Nat.Prime 1624707 = 122869 :=
    extend 1464707 160000 111672 148803 (by decide) (by decide) count1464707 (by decide +kernel)
  have count1784707 : Nat.count Nat.Prime 1784707 = 134005 :=
    extend 1624707 160000 122869 148864 (by decide) (by decide) count1624707 (by decide +kernel)
  have count1944707 : Nat.count Nat.Prime 1944707 = 145134 :=
    extend 1784707 160000 134005 148871 (by decide) (by decide) count1784707 (by decide +kernel)
  have count2104707 : Nat.count Nat.Prime 2104707 = 156138 :=
    extend 1944707 160000 145134 148996 (by decide) (by decide) count1944707 (by decide +kernel)
  have count2264707 : Nat.count Nat.Prime 2264707 = 167101 :=
    extend 2104707 160000 156138 149037 (by decide) (by decide) count2104707 (by decide +kernel)
  have count2424707 : Nat.count Nat.Prime 2424707 = 177966 :=
    extend 2264707 160000 167101 149135 (by decide) (by decide) count2264707 (by decide +kernel)
  have count2584707 : Nat.count Nat.Prime 2584707 = 188845 :=
    extend 2424707 160000 177966 149121 (by decide) (by decide) count2424707 (by decide +kernel)
  have count2744707 : Nat.count Nat.Prime 2744707 = 199651 :=
    extend 2584707 160000 188845 149194 (by decide) (by decide) count2584707 (by decide +kernel)
  have count2904707 : Nat.count Nat.Prime 2904707 = 210426 :=
    extend 2744707 160000 199651 149225 (by decide) (by decide) count2744707 (by decide +kernel)
  have count3064707 : Nat.count Nat.Prime 3064707 = 221104 :=
    extend 2904707 160000 210426 149322 (by decide) (by decide) count2904707 (by decide +kernel)
  have count3224707 : Nat.count Nat.Prime 3224707 = 231884 :=
    extend 3064707 160000 221104 149220 (by decide) (by decide) count3064707 (by decide +kernel)
  have count3384707 : Nat.count Nat.Prime 3384707 = 242512 :=
    extend 3224707 160000 231884 149372 (by decide) (by decide) count3224707 (by decide +kernel)
  exact extend 3384707 139256 242512 130058 (by decide) (by decide) count3384707 (by decide +kernel)

lemma count5763963 : Nat.count Nat.Prime 5763963 = 397710 := by
  have count3683963 : Nat.count Nat.Prime 3683963 = 262317 :=
    extend 3523963 160000 251710 149393 (by decide) (by decide) count3523963 (by decide +kernel)
  have count3843963 : Nat.count Nat.Prime 3843963 = 272917 :=
    extend 3683963 160000 262317 149400 (by decide) (by decide) count3683963 (by decide +kernel)
  have count4003963 : Nat.count Nat.Prime 4003963 = 283409 :=
    extend 3843963 160000 272917 149508 (by decide) (by decide) count3843963 (by decide +kernel)
  have count4163963 : Nat.count Nat.Prime 4163963 = 293958 :=
    extend 4003963 160000 283409 149451 (by decide) (by decide) count4003963 (by decide +kernel)
  have count4323963 : Nat.count Nat.Prime 4323963 = 304388 :=
    extend 4163963 160000 293958 149570 (by decide) (by decide) count4163963 (by decide +kernel)
  have count4483963 : Nat.count Nat.Prime 4483963 = 314890 :=
    extend 4323963 160000 304388 149498 (by decide) (by decide) count4323963 (by decide +kernel)
  have count4643963 : Nat.count Nat.Prime 4643963 = 325304 :=
    extend 4483963 160000 314890 149586 (by decide) (by decide) count4483963 (by decide +kernel)
  have count4803963 : Nat.count Nat.Prime 4803963 = 335712 :=
    extend 4643963 160000 325304 149592 (by decide) (by decide) count4643963 (by decide +kernel)
  have count4963963 : Nat.count Nat.Prime 4963963 = 346154 :=
    extend 4803963 160000 335712 149558 (by decide) (by decide) count4803963 (by decide +kernel)
  have count5123963 : Nat.count Nat.Prime 5123963 = 356516 :=
    extend 4963963 160000 346154 149638 (by decide) (by decide) count4963963 (by decide +kernel)
  have count5283963 : Nat.count Nat.Prime 5283963 = 366856 :=
    extend 5123963 160000 356516 149660 (by decide) (by decide) count5123963 (by decide +kernel)
  have count5443963 : Nat.count Nat.Prime 5443963 = 377179 :=
    extend 5283963 160000 366856 149677 (by decide) (by decide) count5283963 (by decide +kernel)
  have count5603963 : Nat.count Nat.Prime 5603963 = 387448 :=
    extend 5443963 160000 377179 149731 (by decide) (by decide) count5443963 (by decide +kernel)
  exact extend 5603963 160000 387448 149738 (by decide) (by decide) count5603963 (by decide +kernel)

lemma count8003963 : Nat.count Nat.Prime 8003963 = 540027 := by
  have count5923963 : Nat.count Nat.Prime 5923963 = 408005 :=
    extend 5763963 160000 397710 149705 (by decide) (by decide) count5763963 (by decide +kernel)
  have count6083963 : Nat.count Nat.Prime 6083963 = 418220 :=
    extend 5923963 160000 408005 149785 (by decide) (by decide) count5923963 (by decide +kernel)
  have count6243963 : Nat.count Nat.Prime 6243963 = 428438 :=
    extend 6083963 160000 418220 149782 (by decide) (by decide) count6083963 (by decide +kernel)
  have count6403963 : Nat.count Nat.Prime 6403963 = 438649 :=
    extend 6243963 160000 428438 149789 (by decide) (by decide) count6243963 (by decide +kernel)
  have count6563963 : Nat.count Nat.Prime 6563963 = 448852 :=
    extend 6403963 160000 438649 149797 (by decide) (by decide) count6403963 (by decide +kernel)
  have count6723963 : Nat.count Nat.Prime 6723963 = 459052 :=
    extend 6563963 160000 448852 149800 (by decide) (by decide) count6563963 (by decide +kernel)
  have count6883963 : Nat.count Nat.Prime 6883963 = 469264 :=
    extend 6723963 160000 459052 149788 (by decide) (by decide) count6723963 (by decide +kernel)
  have count7043963 : Nat.count Nat.Prime 7043963 = 479464 :=
    extend 6883963 160000 469264 149800 (by decide) (by decide) count6883963 (by decide +kernel)
  have count7203963 : Nat.count Nat.Prime 7203963 = 489580 :=
    extend 7043963 160000 479464 149884 (by decide) (by decide) count7043963 (by decide +kernel)
  have count7363963 : Nat.count Nat.Prime 7363963 = 499691 :=
    extend 7203963 160000 489580 149889 (by decide) (by decide) count7203963 (by decide +kernel)
  have count7523963 : Nat.count Nat.Prime 7523963 = 509757 :=
    extend 7363963 160000 499691 149934 (by decide) (by decide) count7363963 (by decide +kernel)
  have count7683963 : Nat.count Nat.Prime 7683963 = 519877 :=
    extend 7523963 160000 509757 149880 (by decide) (by decide) count7523963 (by decide +kernel)
  have count7843963 : Nat.count Nat.Prime 7843963 = 529948 :=
    extend 7683963 160000 519877 149929 (by decide) (by decide) count7683963 (by decide +kernel)
  exact extend 7843963 160000 529948 149921 (by decide) (by decide) count7843963 (by decide +kernel)

lemma count9558541 : Nat.count Nat.Prime 9558541 = 637235 := by
  have count8163963 : Nat.count Nat.Prime 8163963 = 550055 :=
    extend 8003963 160000 540027 149972 (by decide) (by decide) count8003963 (by decide +kernel)
  have count8323963 : Nat.count Nat.Prime 8323963 = 560117 :=
    extend 8163963 160000 550055 149938 (by decide) (by decide) count8163963 (by decide +kernel)
  have count8483963 : Nat.count Nat.Prime 8483963 = 570111 :=
    extend 8323963 160000 560117 150006 (by decide) (by decide) count8323963 (by decide +kernel)
  have count8643963 : Nat.count Nat.Prime 8643963 = 580203 :=
    extend 8483963 160000 570111 149908 (by decide) (by decide) count8483963 (by decide +kernel)
  have count8803963 : Nat.count Nat.Prime 8803963 = 590253 :=
    extend 8643963 160000 580203 149950 (by decide) (by decide) count8643963 (by decide +kernel)
  have count8963963 : Nat.count Nat.Prime 8963963 = 600210 :=
    extend 8803963 160000 590253 150043 (by decide) (by decide) count8803963 (by decide +kernel)
  have count9123963 : Nat.count Nat.Prime 9123963 = 610144 :=
    extend 8963963 160000 600210 150066 (by decide) (by decide) count8963963 (by decide +kernel)
  have count9283963 : Nat.count Nat.Prime 9283963 = 620175 :=
    extend 9123963 160000 610144 149969 (by decide) (by decide) count9123963 (by decide +kernel)
  have count9443963 : Nat.count Nat.Prime 9443963 = 630116 :=
    extend 9283963 160000 620175 150059 (by decide) (by decide) count9283963 (by decide +kernel)
  exact extend 9443963 114578 630116 107459 (by decide) (by decide) count9443963 (by decide +kernel)

lemma count11798541 : Nat.count Nat.Prime 11798541 = 775680 := by
  have count9718541 : Nat.count Nat.Prime 9718541 = 647190 :=
    extend 9558541 160000 637235 150045 (by decide) (by decide) count9558541 (by decide +kernel)
  have count9878541 : Nat.count Nat.Prime 9878541 = 657116 :=
    extend 9718541 160000 647190 150074 (by decide) (by decide) count9718541 (by decide +kernel)
  have count10038541 : Nat.count Nat.Prime 10038541 = 666987 :=
    extend 9878541 160000 657116 150129 (by decide) (by decide) count9878541 (by decide +kernel)
  have count10198541 : Nat.count Nat.Prime 10198541 = 676886 :=
    extend 10038541 160000 666987 150101 (by decide) (by decide) count10038541 (by decide +kernel)
  have count10358541 : Nat.count Nat.Prime 10358541 = 686786 :=
    extend 10198541 160000 676886 150100 (by decide) (by decide) count10198541 (by decide +kernel)
  have count10518541 : Nat.count Nat.Prime 10518541 = 696756 :=
    extend 10358541 160000 686786 150030 (by decide) (by decide) count10358541 (by decide +kernel)
  have count10678541 : Nat.count Nat.Prime 10678541 = 706674 :=
    extend 10518541 160000 696756 150082 (by decide) (by decide) count10518541 (by decide +kernel)
  have count10838541 : Nat.count Nat.Prime 10838541 = 716524 :=
    extend 10678541 160000 706674 150150 (by decide) (by decide) count10678541 (by decide +kernel)
  have count10998541 : Nat.count Nat.Prime 10998541 = 726426 :=
    extend 10838541 160000 716524 150098 (by decide) (by decide) count10838541 (by decide +kernel)
  have count11158541 : Nat.count Nat.Prime 11158541 = 736294 :=
    extend 10998541 160000 726426 150132 (by decide) (by decide) count10998541 (by decide +kernel)
  have count11318541 : Nat.count Nat.Prime 11318541 = 746132 :=
    extend 11158541 160000 736294 150162 (by decide) (by decide) count11158541 (by decide +kernel)
  have count11478541 : Nat.count Nat.Prime 11478541 = 755985 :=
    extend 11318541 160000 746132 150147 (by decide) (by decide) count11318541 (by decide +kernel)
  have count11638541 : Nat.count Nat.Prime 11638541 = 765853 :=
    extend 11478541 160000 755985 150132 (by decide) (by decide) count11478541 (by decide +kernel)
  exact extend 11638541 160000 765853 150173 (by decide) (by decide) count11638541 (by decide +kernel)

lemma count14038541 : Nat.count Nat.Prime 14038541 = 912421 := by
  have count11958541 : Nat.count Nat.Prime 11958541 = 785539 :=
    extend 11798541 160000 775680 150141 (by decide) (by decide) count11798541 (by decide +kernel)
  have count12118541 : Nat.count Nat.Prime 12118541 = 795313 :=
    extend 11958541 160000 785539 150226 (by decide) (by decide) count11958541 (by decide +kernel)
  have count12278541 : Nat.count Nat.Prime 12278541 = 805111 :=
    extend 12118541 160000 795313 150202 (by decide) (by decide) count12118541 (by decide +kernel)
  have count12438541 : Nat.count Nat.Prime 12438541 = 814969 :=
    extend 12278541 160000 805111 150142 (by decide) (by decide) count12278541 (by decide +kernel)
  have count12598541 : Nat.count Nat.Prime 12598541 = 824709 :=
    extend 12438541 160000 814969 150260 (by decide) (by decide) count12438541 (by decide +kernel)
  have count12758541 : Nat.count Nat.Prime 12758541 = 834545 :=
    extend 12598541 160000 824709 150164 (by decide) (by decide) count12598541 (by decide +kernel)
  have count12918541 : Nat.count Nat.Prime 12918541 = 844303 :=
    extend 12758541 160000 834545 150242 (by decide) (by decide) count12758541 (by decide +kernel)
  have count13078541 : Nat.count Nat.Prime 13078541 = 854005 :=
    extend 12918541 160000 844303 150298 (by decide) (by decide) count12918541 (by decide +kernel)
  have count13238541 : Nat.count Nat.Prime 13238541 = 863752 :=
    extend 13078541 160000 854005 150253 (by decide) (by decide) count13078541 (by decide +kernel)
  have count13398541 : Nat.count Nat.Prime 13398541 = 873506 :=
    extend 13238541 160000 863752 150246 (by decide) (by decide) count13238541 (by decide +kernel)
  have count13558541 : Nat.count Nat.Prime 13558541 = 883178 :=
    extend 13398541 160000 873506 150328 (by decide) (by decide) count13398541 (by decide +kernel)
  have count13718541 : Nat.count Nat.Prime 13718541 = 892972 :=
    extend 13558541 160000 883178 150206 (by decide) (by decide) count13558541 (by decide +kernel)
  have count13878541 : Nat.count Nat.Prime 13878541 = 902727 :=
    extend 13718541 160000 892972 150245 (by decide) (by decide) count13718541 (by decide +kernel)
  exact extend 13878541 160000 902727 150306 (by decide) (by decide) count13878541 (by decide +kernel)

lemma count16278541 : Nat.count Nat.Prime 16278541 = 1047888 := by
  have count14198541 : Nat.count Nat.Prime 14198541 = 922110 :=
    extend 14038541 160000 912421 150311 (by decide) (by decide) count14038541 (by decide +kernel)
  have count14358541 : Nat.count Nat.Prime 14358541 = 931908 :=
    extend 14198541 160000 922110 150202 (by decide) (by decide) count14198541 (by decide +kernel)
  have count14518541 : Nat.count Nat.Prime 14518541 = 941567 :=
    extend 14358541 160000 931908 150341 (by decide) (by decide) count14358541 (by decide +kernel)
  have count14678541 : Nat.count Nat.Prime 14678541 = 951263 :=
    extend 14518541 160000 941567 150304 (by decide) (by decide) count14518541 (by decide +kernel)
  have count14838541 : Nat.count Nat.Prime 14838541 = 960993 :=
    extend 14678541 160000 951263 150270 (by decide) (by decide) count14678541 (by decide +kernel)
  have count14998541 : Nat.count Nat.Prime 14998541 = 970622 :=
    extend 14838541 160000 960993 150371 (by decide) (by decide) count14838541 (by decide +kernel)
  have count15158541 : Nat.count Nat.Prime 15158541 = 980276 :=
    extend 14998541 160000 970622 150346 (by decide) (by decide) count14998541 (by decide +kernel)
  have count15318541 : Nat.count Nat.Prime 15318541 = 989978 :=
    extend 15158541 160000 980276 150298 (by decide) (by decide) count15158541 (by decide +kernel)
  have count15478541 : Nat.count Nat.Prime 15478541 = 999566 :=
    extend 15318541 160000 989978 150412 (by decide) (by decide) count15318541 (by decide +kernel)
  have count15638541 : Nat.count Nat.Prime 15638541 = 1009306 :=
    extend 15478541 160000 999566 150260 (by decide) (by decide) count15478541 (by decide +kernel)
  have count15798541 : Nat.count Nat.Prime 15798541 = 1018923 :=
    extend 15638541 160000 1009306 150383 (by decide) (by decide) count15638541 (by decide +kernel)
  have count15958541 : Nat.count Nat.Prime 15958541 = 1028626 :=
    extend 15798541 160000 1018923 150297 (by decide) (by decide) count15798541 (by decide +kernel)
  have count16118541 : Nat.count Nat.Prime 16118541 = 1038227 :=
    extend 15958541 160000 1028626 150399 (by decide) (by decide) count15958541 (by decide +kernel)
  exact extend 16118541 160000 1038227 150339 (by decide) (by decide) count16118541 (by decide +kernel)

lemma count18518541 : Nat.count Nat.Prime 18518541 = 1182259 := by
  have count16438541 : Nat.count Nat.Prime 16438541 = 1057490 :=
    extend 16278541 160000 1047888 150398 (by decide) (by decide) count16278541 (by decide +kernel)
  have count16598541 : Nat.count Nat.Prime 16598541 = 1067090 :=
    extend 16438541 160000 1057490 150400 (by decide) (by decide) count16438541 (by decide +kernel)
  have count16758541 : Nat.count Nat.Prime 16758541 = 1076747 :=
    extend 16598541 160000 1067090 150343 (by decide) (by decide) count16598541 (by decide +kernel)
  have count16918541 : Nat.count Nat.Prime 16918541 = 1086371 :=
    extend 16758541 160000 1076747 150376 (by decide) (by decide) count16758541 (by decide +kernel)
  have count17078541 : Nat.count Nat.Prime 17078541 = 1096062 :=
    extend 16918541 160000 1086371 150309 (by decide) (by decide) count16918541 (by decide +kernel)
  have count17238541 : Nat.count Nat.Prime 17238541 = 1105587 :=
    extend 17078541 160000 1096062 150475 (by decide) (by decide) count17078541 (by decide +kernel)
  have count17398541 : Nat.count Nat.Prime 17398541 = 1115238 :=
    extend 17238541 160000 1105587 150349 (by decide) (by decide) count17238541 (by decide +kernel)
  have count17558541 : Nat.count Nat.Prime 17558541 = 1124909 :=
    extend 17398541 160000 1115238 150329 (by decide) (by decide) count17398541 (by decide +kernel)
  have count17718541 : Nat.count Nat.Prime 17718541 = 1134456 :=
    extend 17558541 160000 1124909 150453 (by decide) (by decide) count17558541 (by decide +kernel)
  have count17878541 : Nat.count Nat.Prime 17878541 = 1144034 :=
    extend 17718541 160000 1134456 150422 (by decide) (by decide) count17718541 (by decide +kernel)
  have count18038541 : Nat.count Nat.Prime 18038541 = 1153641 :=
    extend 17878541 160000 1144034 150393 (by decide) (by decide) count17878541 (by decide +kernel)
  have count18198541 : Nat.count Nat.Prime 18198541 = 1163122 :=
    extend 18038541 160000 1153641 150519 (by decide) (by decide) count18038541 (by decide +kernel)
  have count18358541 : Nat.count Nat.Prime 18358541 = 1172756 :=
    extend 18198541 160000 1163122 150366 (by decide) (by decide) count18198541 (by decide +kernel)
  exact extend 18358541 160000 1172756 150497 (by decide) (by decide) count18358541 (by decide +kernel)

lemma count20758541 : Nat.count Nat.Prime 20758541 = 1315667 := by
  have count18678541 : Nat.count Nat.Prime 18678541 = 1191881 :=
    extend 18518541 160000 1182259 150378 (by decide) (by decide) count18518541 (by decide +kernel)
  have count18838541 : Nat.count Nat.Prime 18838541 = 1201419 :=
    extend 18678541 160000 1191881 150462 (by decide) (by decide) count18678541 (by decide +kernel)
  have count18998541 : Nat.count Nat.Prime 18998541 = 1210964 :=
    extend 18838541 160000 1201419 150455 (by decide) (by decide) count18838541 (by decide +kernel)
  have count19158541 : Nat.count Nat.Prime 19158541 = 1220490 :=
    extend 18998541 160000 1210964 150474 (by decide) (by decide) count18998541 (by decide +kernel)
  have count19318541 : Nat.count Nat.Prime 19318541 = 1229989 :=
    extend 19158541 160000 1220490 150501 (by decide) (by decide) count19158541 (by decide +kernel)
  have count19478541 : Nat.count Nat.Prime 19478541 = 1239587 :=
    extend 19318541 160000 1229989 150402 (by decide) (by decide) count19318541 (by decide +kernel)
  have count19638541 : Nat.count Nat.Prime 19638541 = 1249034 :=
    extend 19478541 160000 1239587 150553 (by decide) (by decide) count19478541 (by decide +kernel)
  have count19798541 : Nat.count Nat.Prime 19798541 = 1258592 :=
    extend 19638541 160000 1249034 150442 (by decide) (by decide) count19638541 (by decide +kernel)
  have count19958541 : Nat.count Nat.Prime 19958541 = 1268143 :=
    extend 19798541 160000 1258592 150449 (by decide) (by decide) count19798541 (by decide +kernel)
  have count20118541 : Nat.count Nat.Prime 20118541 = 1277676 :=
    extend 19958541 160000 1268143 150467 (by decide) (by decide) count19958541 (by decide +kernel)
  have count20278541 : Nat.count Nat.Prime 20278541 = 1287139 :=
    extend 20118541 160000 1277676 150537 (by decide) (by decide) count20118541 (by decide +kernel)
  have count20438541 : Nat.count Nat.Prime 20438541 = 1296605 :=
    extend 20278541 160000 1287139 150534 (by decide) (by decide) count20278541 (by decide +kernel)
  have count20598541 : Nat.count Nat.Prime 20598541 = 1306136 :=
    extend 20438541 160000 1296605 150469 (by decide) (by decide) count20438541 (by decide +kernel)
  exact extend 20598541 160000 1306136 150469 (by decide) (by decide) count20598541 (by decide +kernel)

lemma count22998541 : Nat.count Nat.Prime 22998541 = 1448137 := by
  have count20918541 : Nat.count Nat.Prime 20918541 = 1325123 :=
    extend 20758541 160000 1315667 150544 (by decide) (by decide) count20758541 (by decide +kernel)
  have count21078541 : Nat.count Nat.Prime 21078541 = 1334637 :=
    extend 20918541 160000 1325123 150486 (by decide) (by decide) count20918541 (by decide +kernel)
  have count21238541 : Nat.count Nat.Prime 21238541 = 1344039 :=
    extend 21078541 160000 1334637 150598 (by decide) (by decide) count21078541 (by decide +kernel)
  have count21398541 : Nat.count Nat.Prime 21398541 = 1353567 :=
    extend 21238541 160000 1344039 150472 (by decide) (by decide) count21238541 (by decide +kernel)
  have count21558541 : Nat.count Nat.Prime 21558541 = 1363036 :=
    extend 21398541 160000 1353567 150531 (by decide) (by decide) count21398541 (by decide +kernel)
  have count21718541 : Nat.count Nat.Prime 21718541 = 1372538 :=
    extend 21558541 160000 1363036 150498 (by decide) (by decide) count21558541 (by decide +kernel)
  have count21878541 : Nat.count Nat.Prime 21878541 = 1382039 :=
    extend 21718541 160000 1372538 150499 (by decide) (by decide) count21718541 (by decide +kernel)
  have count22038541 : Nat.count Nat.Prime 22038541 = 1391572 :=
    extend 21878541 160000 1382039 150467 (by decide) (by decide) count21878541 (by decide +kernel)
  have count22198541 : Nat.count Nat.Prime 22198541 = 1400932 :=
    extend 22038541 160000 1391572 150640 (by decide) (by decide) count22038541 (by decide +kernel)
  have count22358541 : Nat.count Nat.Prime 22358541 = 1410320 :=
    extend 22198541 160000 1400932 150612 (by decide) (by decide) count22198541 (by decide +kernel)
  have count22518541 : Nat.count Nat.Prime 22518541 = 1419739 :=
    extend 22358541 160000 1410320 150581 (by decide) (by decide) count22358541 (by decide +kernel)
  have count22678541 : Nat.count Nat.Prime 22678541 = 1429234 :=
    extend 22518541 160000 1419739 150505 (by decide) (by decide) count22518541 (by decide +kernel)
  have count22838541 : Nat.count Nat.Prime 22838541 = 1438651 :=
    extend 22678541 160000 1429234 150583 (by decide) (by decide) count22678541 (by decide +kernel)
  exact extend 22838541 160000 1438651 150514 (by decide) (by decide) count22838541 (by decide +kernel)

lemma count25238541 : Nat.count Nat.Prime 25238541 = 1579855 := by
  have count23158541 : Nat.count Nat.Prime 23158541 = 1457584 :=
    extend 22998541 160000 1448137 150553 (by decide) (by decide) count22998541 (by decide +kernel)
  have count23318541 : Nat.count Nat.Prime 23318541 = 1467047 :=
    extend 23158541 160000 1457584 150537 (by decide) (by decide) count23158541 (by decide +kernel)
  have count23478541 : Nat.count Nat.Prime 23478541 = 1476476 :=
    extend 23318541 160000 1467047 150571 (by decide) (by decide) count23318541 (by decide +kernel)
  have count23638541 : Nat.count Nat.Prime 23638541 = 1485876 :=
    extend 23478541 160000 1476476 150600 (by decide) (by decide) count23478541 (by decide +kernel)
  have count23798541 : Nat.count Nat.Prime 23798541 = 1495265 :=
    extend 23638541 160000 1485876 150611 (by decide) (by decide) count23638541 (by decide +kernel)
  have count23958541 : Nat.count Nat.Prime 23958541 = 1504674 :=
    extend 23798541 160000 1495265 150591 (by decide) (by decide) count23798541 (by decide +kernel)
  have count24118541 : Nat.count Nat.Prime 24118541 = 1514089 :=
    extend 23958541 160000 1504674 150585 (by decide) (by decide) count23958541 (by decide +kernel)
  have count24278541 : Nat.count Nat.Prime 24278541 = 1523551 :=
    extend 24118541 160000 1514089 150538 (by decide) (by decide) count24118541 (by decide +kernel)
  have count24438541 : Nat.count Nat.Prime 24438541 = 1533003 :=
    extend 24278541 160000 1523551 150548 (by decide) (by decide) count24278541 (by decide +kernel)
  have count24598541 : Nat.count Nat.Prime 24598541 = 1542364 :=
    extend 24438541 160000 1533003 150639 (by decide) (by decide) count24438541 (by decide +kernel)
  have count24758541 : Nat.count Nat.Prime 24758541 = 1551811 :=
    extend 24598541 160000 1542364 150553 (by decide) (by decide) count24598541 (by decide +kernel)
  have count24918541 : Nat.count Nat.Prime 24918541 = 1561160 :=
    extend 24758541 160000 1551811 150651 (by decide) (by decide) count24758541 (by decide +kernel)
  have count25078541 : Nat.count Nat.Prime 25078541 = 1570549 :=
    extend 24918541 160000 1561160 150611 (by decide) (by decide) count24918541 (by decide +kernel)
  exact extend 25078541 160000 1570549 150694 (by decide) (by decide) count25078541 (by decide +kernel)

lemma count25874921 : Nat.count Nat.Prime 25874921 = 1617180 := by
  have count25398541 : Nat.count Nat.Prime 25398541 = 1589239 :=
    extend 25238541 160000 1579855 150616 (by decide) (by decide) count25238541 (by decide +kernel)
  have count25558541 : Nat.count Nat.Prime 25558541 = 1598608 :=
    extend 25398541 160000 1589239 150631 (by decide) (by decide) count25398541 (by decide +kernel)
  have count25718541 : Nat.count Nat.Prime 25718541 = 1607998 :=
    extend 25558541 160000 1598608 150610 (by decide) (by decide) count25558541 (by decide +kernel)
  exact extend 25718541 156380 1607998 147198 (by decide) (by decide) count25718541 (by decide +kernel)

lemma witness (n k m p : Nat) (hk : 1 ≤ k) (he : p = k*n + m^2)
    (hc : Nat.count Nat.Prime p = k-1) (hp : Nat.Prime p) :
    ∃ k m : Nat, 1 ≤ k ∧ OMA.S_oeis_a247893.nthPrime k = k*n + m^2 := by
  refine ⟨k, m, hk, ?_⟩
  unfold OMA.S_oeis_a247893.nthPrime
  rw [← hc, Nat.nth_count hp, he]

end OMA.AuxStep

open OMA.AuxStep

theorem OMA.solution : OMA.R_oeis_a247893_R1.H1 := by
  intro n hn hu
  interval_cases n
  · exact witness 1 1 1 2 (by decide) rfl count2
      (primal 2 (by decide) (by decide) (by decide +kernel))
  · exact witness 2 5 1 11 (by decide) rfl count11
      (primal 11 (by decide) (by decide) (by decide +kernel))
  · exact witness 3 12 1 37 (by decide) rfl count37
      (primal 37 (by decide) (by decide) (by decide +kernel))
  · exact witness 4 35 3 149 (by decide) rfl count149
      (primal 149 (by decide) (by decide) (by decide +kernel))
  · exact witness 5 75 2 379 (by decide) rfl count379
      (primal 379 (by decide) (by decide) (by decide +kernel))
  · exact witness 6 181 1 1087 (by decide) rfl count1087
      (primal 1087 (by decide) (by decide) (by decide +kernel))
  · exact witness 7 490 9 3511 (by decide) rfl count3511
      (primal 3511 (by decide) (by decide) (by decide +kernel))
  · exact witness 8 1061 5 8513 (by decide) rfl count8513
      (primal 8513 (by decide) (by decide) (by decide +kernel))
  · exact witness 9 2707 4 24379 (by decide) rfl count24379
      (primal 24379 (by decide) (by decide) (by decide +kernel))
  · exact witness 10 6459 1 64591 (by decide) rfl count64591
      (primal 64591 (by decide) (by decide) (by decide +kernel))
  · exact witness 11 15932 5 175277 (by decide) rfl count175277
      (primal 175277 (by decide) (by decide) (by decide +kernel))
  · exact witness 12 40127 5 481549 (by decide) rfl count481549
      (primal 481549 (by decide) (by decide) (by decide +kernel))
  · exact witness 13 100362 1 1304707 (by decide) rfl count1304707
      (primal 1304707 (by decide) (by decide) (by decide +kernel))
  · exact witness 14 251711 3 3523963 (by decide) rfl count3523963
      (primal 3523963 (by decide) (by decide) (by decide +kernel))
  · exact witness 15 637236 1 9558541 (by decide) rfl count9558541
      (primal 9558541 (by decide) (by decide) (by decide +kernel))
  · exact witness 16 1617181 5 25874921 (by decide) rfl count25874921
      (primal 25874921 (by decide) (by decide) (by decide +kernel))
