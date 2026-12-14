/-
Target and least-prime-factor bound adapted from reductions/mse-2490483.R1.lean on main.
Released under Apache-2.0.
-/
import OMAReductions.R_mse_2490483_R1

private inductive Fork where
  | one (v : Nat)
  | join (split : Nat) (left right : Fork)

/- Union of bit masks indexed by the leaves of a search tree. -/
private def bits (f : Nat → Nat) : Fork → Nat
  | .one n => f n
  | .join _ l r => bits f l ||| bits f r

private def upBits (f : Nat → Nat) (lim : Nat) : Fork → Nat
  | .one n => if n ≤ lim then f n else 0
  | .join s l r => if lim ≤ s then upBits f lim l else bits f l ||| upBits f lim r

private def located (n : Nat) : Fork → Bool
  | .one d => n == d
  | .join s l r => if n ≤ s then located n l else located n r

private def every (f : Nat → Bool) : Fork → Bool
  | .one d => f d
  | .join _ l r => every f l && every f r

private theorem bits_found {f : Nat → Nat} {i n : Nat} (t : Fork)
    (h : located n t) (b : (f n).testBit i) : (bits f t).testBit i := by
  induction t with
  | one d => simp [located] at h; subst d; exact b
  | join s l r hl hr =>
    simp only [located] at h
    simp only [bits, Nat.testBit_or, Bool.or_eq_true]
    split at h
    · exact Or.inl (hl h)
    · exact Or.inr (hr h)

private theorem up_found {f : Nat → Nat} {i n lim : Nat} (t : Fork)
    (h : located n t) (hn : n ≤ lim) (b : (f n).testBit i) :
    (upBits f lim t).testBit i := by
  induction t with
  | one d =>
    simp [located] at h
    subst d
    simpa [upBits, hn] using b
  | join s l r hl hr =>
    simp only [upBits, located] at *
    split
    · rename_i hs
      exact hl (by simpa [hn.trans hs] using h)
    · simp only [Nat.testBit_or, Bool.or_eq_true]
      split at h
      · exact Or.inl (bits_found l h b)
      · exact Or.inr (hr h)

private theorem bits_extract {f : Nat → Nat} {g : Nat → Bool} {i : Nat} (t : Fork)
    (good : every g t) (b : (bits f t).testBit i) : ∃ d, g d ∧ (f d).testBit i := by
  induction t with
  | one d => exact ⟨d, good, b⟩
  | join s l r hl hr =>
    simp only [every, Bool.and_eq_true] at good
    simp only [bits, Nat.testBit_or, Bool.or_eq_true] at b
    exact b.elim (hl good.1) (hr good.2)

private theorem up_extract {f : Nat → Nat} {g : Nat → Bool} {i lim : Nat} (t : Fork)
    (good : every g t) (b : (upBits f lim t).testBit i) : ∃ d, g d ∧ (f d).testBit i := by
  induction t with
  | one d =>
    simp only [upBits] at b
    split at b
    · exact ⟨d, good, b⟩
    · simp at b
  | join s l r hl hr =>
    simp only [every, Bool.and_eq_true] at good
    simp only [upBits] at b
    split at b
    · exact hl good.1 b
    · simp only [Nat.testBit_or, Bool.or_eq_true] at b
      exact b.elim (bits_extract l good.1) (hr good.2)

private def divsLLLLL : Fork := (.join 149 (.join 61 (.join 23 (.join 11 (.join 5 (.join 3 (.one 3) (.one 5)) (.join 7 (.one 7) (.one 11))) (.join 17 (.join 13 (.one 13) (.one 17)) (.join 19 (.one 19) (.one 23)))) (.join 41 (.join 31 (.join 29 (.one 29) (.one 31)) (.join 37 (.one 37) (.one 41))) (.join 47 (.join 43 (.one 43) (.one 47)) (.join 53 (.one 53) (.join 59 (.one 59) (.one 61)))))) (.join 101 (.join 79 (.join 71 (.join 67 (.one 67) (.one 71)) (.join 73 (.one 73) (.one 79))) (.join 89 (.join 83 (.one 83) (.one 89)) (.join 97 (.one 97) (.one 101)))) (.join 113 (.join 107 (.join 103 (.one 103) (.one 107)) (.join 109 (.one 109) (.one 113))) (.join 131 (.join 127 (.one 127) (.one 131)) (.join 137 (.one 137) (.join 139 (.one 139) (.one 149))))))) (.join 239 (.join 191 (.join 167 (.join 157 (.join 151 (.one 151) (.one 157)) (.join 163 (.one 163) (.one 167))) (.join 179 (.join 173 (.one 173) (.one 179)) (.join 181 (.one 181) (.one 191)))) (.join 211 (.join 197 (.join 193 (.one 193) (.one 197)) (.join 199 (.one 199) (.one 211))) (.join 227 (.join 223 (.one 223) (.one 227)) (.join 229 (.one 229) (.join 233 (.one 233) (.one 239)))))) (.join 283 (.join 263 (.join 251 (.join 241 (.one 241) (.one 251)) (.join 257 (.one 257) (.one 263))) (.join 271 (.join 269 (.one 269) (.one 271)) (.join 277 (.one 277) (.join 281 (.one 281) (.one 283))))) (.join 313 (.join 307 (.join 293 (.one 293) (.one 307)) (.join 311 (.one 311) (.one 313))) (.join 331 (.join 317 (.one 317) (.one 331)) (.join 337 (.one 337) (.join 347 (.one 347) (.one 349))))))))
private def divsLLLLR : Fork := (.join 571 (.join 449 (.join 397 (.join 373 (.join 359 (.join 353 (.one 353) (.one 359)) (.join 367 (.one 367) (.one 373))) (.join 383 (.join 379 (.one 379) (.one 383)) (.join 389 (.one 389) (.one 397)))) (.join 421 (.join 409 (.join 401 (.one 401) (.one 409)) (.join 419 (.one 419) (.one 421))) (.join 433 (.join 431 (.one 431) (.one 433)) (.join 439 (.one 439) (.join 443 (.one 443) (.one 449)))))) (.join 503 (.join 467 (.join 461 (.join 457 (.one 457) (.one 461)) (.join 463 (.one 463) (.one 467))) (.join 487 (.join 479 (.one 479) (.one 487)) (.join 491 (.one 491) (.join 499 (.one 499) (.one 503))))) (.join 541 (.join 521 (.join 509 (.one 509) (.one 521)) (.join 523 (.one 523) (.one 541))) (.join 557 (.join 547 (.one 547) (.one 557)) (.join 563 (.one 563) (.join 569 (.one 569) (.one 571))))))) (.join 673 (.join 617 (.join 599 (.join 587 (.join 577 (.one 577) (.one 587)) (.join 593 (.one 593) (.one 599))) (.join 607 (.join 601 (.one 601) (.one 607)) (.join 613 (.one 613) (.one 617)))) (.join 643 (.join 631 (.join 619 (.one 619) (.one 631)) (.join 641 (.one 641) (.one 643))) (.join 653 (.join 647 (.one 647) (.one 653)) (.join 659 (.one 659) (.join 661 (.one 661) (.one 673)))))) (.join 739 (.join 701 (.join 683 (.join 677 (.one 677) (.one 683)) (.join 691 (.one 691) (.one 701))) (.join 719 (.join 709 (.one 709) (.one 719)) (.join 727 (.one 727) (.join 733 (.one 733) (.one 739))))) (.join 761 (.join 751 (.join 743 (.one 743) (.one 751)) (.join 757 (.one 757) (.one 761))) (.join 773 (.join 769 (.one 769) (.one 773)) (.join 787 (.one 787) (.join 797 (.one 797) (.one 809))))))))
private def divsLLLL : Fork := .join 349 divsLLLLL divsLLLLR
private def divsLLLRL : Fork := (.join 1033 (.join 919 (.join 857 (.join 827 (.join 821 (.join 811 (.one 811) (.one 821)) (.join 823 (.one 823) (.one 827))) (.join 839 (.join 829 (.one 829) (.one 839)) (.join 853 (.one 853) (.one 857)))) (.join 881 (.join 863 (.join 859 (.one 859) (.one 863)) (.join 877 (.one 877) (.one 881))) (.join 887 (.join 883 (.one 883) (.one 887)) (.join 907 (.one 907) (.join 911 (.one 911) (.one 919)))))) (.join 977 (.join 947 (.join 937 (.join 929 (.one 929) (.one 937)) (.join 941 (.one 941) (.one 947))) (.join 967 (.join 953 (.one 953) (.one 967)) (.join 971 (.one 971) (.one 977)))) (.join 1009 (.join 991 (.join 983 (.one 983) (.one 991)) (.join 997 (.one 997) (.one 1009))) (.join 1019 (.join 1013 (.one 1013) (.one 1019)) (.join 1021 (.one 1021) (.join 1031 (.one 1031) (.one 1033))))))) (.join 1153 (.join 1091 (.join 1061 (.join 1049 (.join 1039 (.one 1039) (.one 1049)) (.join 1051 (.one 1051) (.one 1061))) (.join 1069 (.join 1063 (.one 1063) (.one 1069)) (.join 1087 (.one 1087) (.one 1091)))) (.join 1109 (.join 1097 (.join 1093 (.one 1093) (.one 1097)) (.join 1103 (.one 1103) (.one 1109))) (.join 1123 (.join 1117 (.one 1117) (.one 1123)) (.join 1129 (.one 1129) (.join 1151 (.one 1151) (.one 1153)))))) (.join 1223 (.join 1187 (.join 1171 (.join 1163 (.one 1163) (.one 1171)) (.join 1181 (.one 1181) (.one 1187))) (.join 1201 (.join 1193 (.one 1193) (.one 1201)) (.join 1213 (.one 1213) (.join 1217 (.one 1217) (.one 1223))))) (.join 1249 (.join 1231 (.join 1229 (.one 1229) (.one 1231)) (.join 1237 (.one 1237) (.one 1249))) (.join 1277 (.join 1259 (.one 1259) (.one 1277)) (.join 1279 (.one 1279) (.join 1283 (.one 1283) (.one 1289))))))))
private def divsLLLRR : Fork := (.join 1549 (.join 1429 (.join 1327 (.join 1303 (.join 1297 (.join 1291 (.one 1291) (.one 1297)) (.join 1301 (.one 1301) (.one 1303))) (.join 1319 (.join 1307 (.one 1307) (.one 1319)) (.join 1321 (.one 1321) (.one 1327)))) (.join 1381 (.join 1367 (.join 1361 (.one 1361) (.one 1367)) (.join 1373 (.one 1373) (.one 1381))) (.join 1409 (.join 1399 (.one 1399) (.one 1409)) (.join 1423 (.one 1423) (.join 1427 (.one 1427) (.one 1429)))))) (.join 1483 (.join 1451 (.join 1439 (.join 1433 (.one 1433) (.one 1439)) (.join 1447 (.one 1447) (.one 1451))) (.join 1459 (.join 1453 (.one 1453) (.one 1459)) (.join 1471 (.one 1471) (.join 1481 (.one 1481) (.one 1483))))) (.join 1499 (.join 1489 (.join 1487 (.one 1487) (.one 1489)) (.join 1493 (.one 1493) (.one 1499))) (.join 1523 (.join 1511 (.one 1511) (.one 1523)) (.join 1531 (.one 1531) (.join 1543 (.one 1543) (.one 1549))))))) (.join 1663 (.join 1601 (.join 1571 (.join 1559 (.join 1553 (.one 1553) (.one 1559)) (.join 1567 (.one 1567) (.one 1571))) (.join 1583 (.join 1579 (.one 1579) (.one 1583)) (.join 1597 (.one 1597) (.one 1601)))) (.join 1619 (.join 1609 (.join 1607 (.one 1607) (.one 1609)) (.join 1613 (.one 1613) (.one 1619))) (.join 1627 (.join 1621 (.one 1621) (.one 1627)) (.join 1637 (.one 1637) (.join 1657 (.one 1657) (.one 1663)))))) (.join 1733 (.join 1697 (.join 1669 (.join 1667 (.one 1667) (.one 1669)) (.join 1693 (.one 1693) (.one 1697))) (.join 1709 (.join 1699 (.one 1699) (.one 1709)) (.join 1721 (.one 1721) (.join 1723 (.one 1723) (.one 1733))))) (.join 1759 (.join 1747 (.join 1741 (.one 1741) (.one 1747)) (.join 1753 (.one 1753) (.one 1759))) (.join 1783 (.join 1777 (.one 1777) (.one 1783)) (.join 1787 (.one 1787) (.join 1789 (.one 1789) (.one 1801))))))))
private def divsLLLR : Fork := .join 1289 divsLLLRL divsLLLRR
private def divsLLL : Fork := .join 809 divsLLLL divsLLLR
private def divsLLRLL : Fork := (.join 2081 (.join 1949 (.join 1873 (.join 1847 (.join 1823 (.join 1811 (.one 1811) (.one 1823)) (.join 1831 (.one 1831) (.one 1847))) (.join 1867 (.join 1861 (.one 1861) (.one 1867)) (.join 1871 (.one 1871) (.one 1873)))) (.join 1901 (.join 1879 (.join 1877 (.one 1877) (.one 1879)) (.join 1889 (.one 1889) (.one 1901))) (.join 1913 (.join 1907 (.one 1907) (.one 1913)) (.join 1931 (.one 1931) (.join 1933 (.one 1933) (.one 1949)))))) (.join 2003 (.join 1987 (.join 1973 (.join 1951 (.one 1951) (.one 1973)) (.join 1979 (.one 1979) (.one 1987))) (.join 1997 (.join 1993 (.one 1993) (.one 1997)) (.join 1999 (.one 1999) (.one 2003)))) (.join 2029 (.join 2017 (.join 2011 (.one 2011) (.one 2017)) (.join 2027 (.one 2027) (.one 2029))) (.join 2053 (.join 2039 (.one 2039) (.one 2053)) (.join 2063 (.one 2063) (.join 2069 (.one 2069) (.one 2081))))))) (.join 2213 (.join 2131 (.join 2099 (.join 2087 (.join 2083 (.one 2083) (.one 2087)) (.join 2089 (.one 2089) (.one 2099))) (.join 2113 (.join 2111 (.one 2111) (.one 2113)) (.join 2129 (.one 2129) (.one 2131)))) (.join 2153 (.join 2141 (.join 2137 (.one 2137) (.one 2141)) (.join 2143 (.one 2143) (.one 2153))) (.join 2179 (.join 2161 (.one 2161) (.one 2179)) (.join 2203 (.one 2203) (.join 2207 (.one 2207) (.one 2213)))))) (.join 2281 (.join 2243 (.join 2237 (.join 2221 (.one 2221) (.one 2237)) (.join 2239 (.one 2239) (.one 2243))) (.join 2267 (.join 2251 (.one 2251) (.one 2267)) (.join 2269 (.one 2269) (.join 2273 (.one 2273) (.one 2281))))) (.join 2309 (.join 2293 (.join 2287 (.one 2287) (.one 2293)) (.join 2297 (.one 2297) (.one 2309))) (.join 2333 (.join 2311 (.one 2311) (.one 2333)) (.join 2339 (.one 2339) (.join 2341 (.one 2341) (.one 2347))))))))
private def divsLLRLR : Fork := (.join 2647 (.join 2467 (.join 2393 (.join 2377 (.join 2357 (.join 2351 (.one 2351) (.one 2357)) (.join 2371 (.one 2371) (.one 2377))) (.join 2383 (.join 2381 (.one 2381) (.one 2383)) (.join 2389 (.one 2389) (.one 2393)))) (.join 2423 (.join 2411 (.join 2399 (.one 2399) (.one 2411)) (.join 2417 (.one 2417) (.one 2423))) (.join 2441 (.join 2437 (.one 2437) (.one 2441)) (.join 2447 (.one 2447) (.join 2459 (.one 2459) (.one 2467)))))) (.join 2551 (.join 2521 (.join 2477 (.join 2473 (.one 2473) (.one 2477)) (.join 2503 (.one 2503) (.one 2521))) (.join 2539 (.join 2531 (.one 2531) (.one 2539)) (.join 2543 (.one 2543) (.join 2549 (.one 2549) (.one 2551))))) (.join 2593 (.join 2579 (.join 2557 (.one 2557) (.one 2579)) (.join 2591 (.one 2591) (.one 2593))) (.join 2617 (.join 2609 (.one 2609) (.one 2617)) (.join 2621 (.one 2621) (.join 2633 (.one 2633) (.one 2647))))))) (.join 2741 (.join 2689 (.join 2671 (.join 2659 (.join 2657 (.one 2657) (.one 2659)) (.join 2663 (.one 2663) (.one 2671))) (.join 2683 (.join 2677 (.one 2677) (.one 2683)) (.join 2687 (.one 2687) (.one 2689)))) (.join 2711 (.join 2699 (.join 2693 (.one 2693) (.one 2699)) (.join 2707 (.one 2707) (.one 2711))) (.join 2719 (.join 2713 (.one 2713) (.one 2719)) (.join 2729 (.one 2729) (.join 2731 (.one 2731) (.one 2741)))))) (.join 2803 (.join 2777 (.join 2753 (.join 2749 (.one 2749) (.one 2753)) (.join 2767 (.one 2767) (.one 2777))) (.join 2791 (.join 2789 (.one 2789) (.one 2791)) (.join 2797 (.one 2797) (.join 2801 (.one 2801) (.one 2803))))) (.join 2843 (.join 2833 (.join 2819 (.one 2819) (.one 2833)) (.join 2837 (.one 2837) (.one 2843))) (.join 2857 (.join 2851 (.one 2851) (.one 2857)) (.join 2861 (.one 2861) (.join 2879 (.one 2879) (.one 2887))))))))
private def divsLLRL : Fork := .join 2347 divsLLRLL divsLLRLR
private def divsLLRRL : Fork := (.join 3203 (.join 3037 (.join 2957 (.join 2917 (.join 2903 (.join 2897 (.one 2897) (.one 2903)) (.join 2909 (.one 2909) (.one 2917))) (.join 2939 (.join 2927 (.one 2927) (.one 2939)) (.join 2953 (.one 2953) (.one 2957)))) (.join 2999 (.join 2969 (.join 2963 (.one 2963) (.one 2969)) (.join 2971 (.one 2971) (.one 2999))) (.join 3011 (.join 3001 (.one 3001) (.one 3011)) (.join 3019 (.one 3019) (.join 3023 (.one 3023) (.one 3037)))))) (.join 3119 (.join 3067 (.join 3049 (.join 3041 (.one 3041) (.one 3049)) (.join 3061 (.one 3061) (.one 3067))) (.join 3083 (.join 3079 (.one 3079) (.one 3083)) (.join 3089 (.one 3089) (.join 3109 (.one 3109) (.one 3119))))) (.join 3167 (.join 3137 (.join 3121 (.one 3121) (.one 3137)) (.join 3163 (.one 3163) (.one 3167))) (.join 3181 (.join 3169 (.one 3169) (.one 3181)) (.join 3187 (.one 3187) (.join 3191 (.one 3191) (.one 3203))))))) (.join 3331 (.join 3259 (.join 3229 (.join 3217 (.join 3209 (.one 3209) (.one 3217)) (.join 3221 (.one 3221) (.one 3229))) (.join 3253 (.join 3251 (.one 3251) (.one 3253)) (.join 3257 (.one 3257) (.one 3259)))) (.join 3307 (.join 3299 (.join 3271 (.one 3271) (.one 3299)) (.join 3301 (.one 3301) (.one 3307))) (.join 3319 (.join 3313 (.one 3313) (.one 3319)) (.join 3323 (.one 3323) (.join 3329 (.one 3329) (.one 3331)))))) (.join 3407 (.join 3361 (.join 3347 (.join 3343 (.one 3343) (.one 3347)) (.join 3359 (.one 3359) (.one 3361))) (.join 3373 (.join 3371 (.one 3371) (.one 3373)) (.join 3389 (.one 3389) (.join 3391 (.one 3391) (.one 3407))))) (.join 3457 (.join 3433 (.join 3413 (.one 3413) (.one 3433)) (.join 3449 (.one 3449) (.one 3457))) (.join 3463 (.join 3461 (.one 3461) (.one 3463)) (.join 3467 (.one 3467) (.join 3469 (.one 3469) (.one 3491))))))))
private def divsLLRRR : Fork := (.join 3761 (.join 3613 (.join 3541 (.join 3527 (.join 3511 (.join 3499 (.one 3499) (.one 3511)) (.join 3517 (.one 3517) (.one 3527))) (.join 3533 (.join 3529 (.one 3529) (.one 3533)) (.join 3539 (.one 3539) (.one 3541)))) (.join 3571 (.join 3557 (.join 3547 (.one 3547) (.one 3557)) (.join 3559 (.one 3559) (.one 3571))) (.join 3583 (.join 3581 (.one 3581) (.one 3583)) (.join 3593 (.one 3593) (.join 3607 (.one 3607) (.one 3613)))))) (.join 3677 (.join 3637 (.join 3623 (.join 3617 (.one 3617) (.one 3623)) (.join 3631 (.one 3631) (.one 3637))) (.join 3659 (.join 3643 (.one 3643) (.one 3659)) (.join 3671 (.one 3671) (.join 3673 (.one 3673) (.one 3677))))) (.join 3709 (.join 3697 (.join 3691 (.one 3691) (.one 3697)) (.join 3701 (.one 3701) (.one 3709))) (.join 3727 (.join 3719 (.one 3719) (.one 3727)) (.join 3733 (.one 3733) (.join 3739 (.one 3739) (.one 3761))))))) (.join 3907 (.join 3823 (.join 3793 (.join 3769 (.join 3767 (.one 3767) (.one 3769)) (.join 3779 (.one 3779) (.one 3793))) (.join 3803 (.join 3797 (.one 3797) (.one 3803)) (.join 3821 (.one 3821) (.one 3823)))) (.join 3853 (.join 3847 (.join 3833 (.one 3833) (.one 3847)) (.join 3851 (.one 3851) (.one 3853))) (.join 3877 (.join 3863 (.one 3863) (.one 3877)) (.join 3881 (.one 3881) (.join 3889 (.one 3889) (.one 3907)))))) (.join 3967 (.join 3923 (.join 3917 (.join 3911 (.one 3911) (.one 3917)) (.join 3919 (.one 3919) (.one 3923))) (.join 3931 (.join 3929 (.one 3929) (.one 3931)) (.join 3943 (.one 3943) (.join 3947 (.one 3947) (.one 3967))))) (.join 4007 (.join 4001 (.join 3989 (.one 3989) (.one 4001)) (.join 4003 (.one 4003) (.one 4007))) (.join 4019 (.join 4013 (.one 4013) (.one 4019)) (.join 4021 (.one 4021) (.join 4027 (.one 4027) (.one 4049))))))))
private def divsLLRR : Fork := .join 3491 divsLLRRL divsLLRRR
private def divsLLR : Fork := .join 2887 divsLLRL divsLLRR
private def divsLL : Fork := .join 1801 divsLLL divsLLR
private def divsLRLLL : Fork := (.join 4337 (.join 4201 (.join 4111 (.join 4079 (.join 4057 (.join 4051 (.one 4051) (.one 4057)) (.join 4073 (.one 4073) (.one 4079))) (.join 4093 (.join 4091 (.one 4091) (.one 4093)) (.join 4099 (.one 4099) (.one 4111)))) (.join 4139 (.join 4129 (.join 4127 (.one 4127) (.one 4129)) (.join 4133 (.one 4133) (.one 4139))) (.join 4157 (.join 4153 (.one 4153) (.one 4157)) (.join 4159 (.one 4159) (.join 4177 (.one 4177) (.one 4201)))))) (.join 4253 (.join 4229 (.join 4217 (.join 4211 (.one 4211) (.one 4217)) (.join 4219 (.one 4219) (.one 4229))) (.join 4241 (.join 4231 (.one 4231) (.one 4241)) (.join 4243 (.one 4243) (.one 4253)))) (.join 4273 (.join 4261 (.join 4259 (.one 4259) (.one 4261)) (.join 4271 (.one 4271) (.one 4273))) (.join 4289 (.join 4283 (.one 4283) (.one 4289)) (.join 4297 (.one 4297) (.join 4327 (.one 4327) (.one 4337))))))) (.join 4483 (.join 4409 (.join 4363 (.join 4349 (.join 4339 (.one 4339) (.one 4349)) (.join 4357 (.one 4357) (.one 4363))) (.join 4391 (.join 4373 (.one 4373) (.one 4391)) (.join 4397 (.one 4397) (.one 4409)))) (.join 4447 (.join 4423 (.join 4421 (.one 4421) (.one 4423)) (.join 4441 (.one 4441) (.one 4447))) (.join 4457 (.join 4451 (.one 4451) (.one 4457)) (.join 4463 (.one 4463) (.join 4481 (.one 4481) (.one 4483)))))) (.join 4561 (.join 4517 (.join 4507 (.join 4493 (.one 4493) (.one 4507)) (.join 4513 (.one 4513) (.one 4517))) (.join 4523 (.join 4519 (.one 4519) (.one 4523)) (.join 4547 (.one 4547) (.join 4549 (.one 4549) (.one 4561))))) (.join 4597 (.join 4583 (.join 4567 (.one 4567) (.one 4583)) (.join 4591 (.one 4591) (.one 4597))) (.join 4621 (.join 4603 (.one 4603) (.one 4621)) (.join 4637 (.one 4637) (.join 4639 (.one 4639) (.one 4643))))))))
private def divsLRLLR : Fork := (.join 4951 (.join 4789 (.join 4703 (.join 4663 (.join 4651 (.join 4649 (.one 4649) (.one 4651)) (.join 4657 (.one 4657) (.one 4663))) (.join 4679 (.join 4673 (.one 4673) (.one 4679)) (.join 4691 (.one 4691) (.one 4703)))) (.join 4733 (.join 4723 (.join 4721 (.one 4721) (.one 4723)) (.join 4729 (.one 4729) (.one 4733))) (.join 4759 (.join 4751 (.one 4751) (.one 4759)) (.join 4783 (.one 4783) (.join 4787 (.one 4787) (.one 4789)))))) (.join 4877 (.join 4813 (.join 4799 (.join 4793 (.one 4793) (.one 4799)) (.join 4801 (.one 4801) (.one 4813))) (.join 4831 (.join 4817 (.one 4817) (.one 4831)) (.join 4861 (.one 4861) (.join 4871 (.one 4871) (.one 4877))))) (.join 4919 (.join 4903 (.join 4889 (.one 4889) (.one 4903)) (.join 4909 (.one 4909) (.one 4919))) (.join 4933 (.join 4931 (.one 4931) (.one 4933)) (.join 4937 (.one 4937) (.join 4943 (.one 4943) (.one 4951))))))) (.join 5081 (.join 5003 (.join 4973 (.join 4967 (.join 4957 (.one 4957) (.one 4967)) (.join 4969 (.one 4969) (.one 4973))) (.join 4993 (.join 4987 (.one 4987) (.one 4993)) (.join 4999 (.one 4999) (.one 5003)))) (.join 5023 (.join 5011 (.join 5009 (.one 5009) (.one 5011)) (.join 5021 (.one 5021) (.one 5023))) (.join 5051 (.join 5039 (.one 5039) (.one 5051)) (.join 5059 (.one 5059) (.join 5077 (.one 5077) (.one 5081)))))) (.join 5167 (.join 5107 (.join 5099 (.join 5087 (.one 5087) (.one 5099)) (.join 5101 (.one 5101) (.one 5107))) (.join 5119 (.join 5113 (.one 5113) (.one 5119)) (.join 5147 (.one 5147) (.join 5153 (.one 5153) (.one 5167))))) (.join 5197 (.join 5179 (.join 5171 (.one 5171) (.one 5179)) (.join 5189 (.one 5189) (.one 5197))) (.join 5227 (.join 5209 (.one 5209) (.one 5227)) (.join 5231 (.one 5231) (.join 5233 (.one 5233) (.one 5237))))))))
private def divsLRLL : Fork := .join 4643 divsLRLLL divsLRLLR
private def divsLRLRL : Fork := (.join 5531 (.join 5413 (.join 5323 (.join 5281 (.join 5273 (.join 5261 (.one 5261) (.one 5273)) (.join 5279 (.one 5279) (.one 5281))) (.join 5303 (.join 5297 (.one 5297) (.one 5303)) (.join 5309 (.one 5309) (.one 5323)))) (.join 5381 (.join 5347 (.join 5333 (.one 5333) (.one 5347)) (.join 5351 (.one 5351) (.one 5381))) (.join 5393 (.join 5387 (.one 5387) (.one 5393)) (.join 5399 (.one 5399) (.join 5407 (.one 5407) (.one 5413)))))) (.join 5477 (.join 5437 (.join 5419 (.join 5417 (.one 5417) (.one 5419)) (.join 5431 (.one 5431) (.one 5437))) (.join 5443 (.join 5441 (.one 5441) (.one 5443)) (.join 5449 (.one 5449) (.join 5471 (.one 5471) (.one 5477))))) (.join 5503 (.join 5483 (.join 5479 (.one 5479) (.one 5483)) (.join 5501 (.one 5501) (.one 5503))) (.join 5519 (.join 5507 (.one 5507) (.one 5519)) (.join 5521 (.one 5521) (.join 5527 (.one 5527) (.one 5531))))))) (.join 5689 (.join 5639 (.join 5573 (.join 5563 (.join 5557 (.one 5557) (.one 5563)) (.join 5569 (.one 5569) (.one 5573))) (.join 5591 (.join 5581 (.one 5581) (.one 5591)) (.join 5623 (.one 5623) (.one 5639)))) (.join 5653 (.join 5647 (.join 5641 (.one 5641) (.one 5647)) (.join 5651 (.one 5651) (.one 5653))) (.join 5659 (.join 5657 (.one 5657) (.one 5659)) (.join 5669 (.one 5669) (.join 5683 (.one 5683) (.one 5689)))))) (.join 5779 (.join 5717 (.join 5701 (.join 5693 (.one 5693) (.one 5701)) (.join 5711 (.one 5711) (.one 5717))) (.join 5741 (.join 5737 (.one 5737) (.one 5741)) (.join 5743 (.one 5743) (.join 5749 (.one 5749) (.one 5779))))) (.join 5807 (.join 5791 (.join 5783 (.one 5783) (.one 5791)) (.join 5801 (.one 5801) (.one 5807))) (.join 5821 (.join 5813 (.one 5813) (.one 5821)) (.join 5827 (.one 5827) (.join 5839 (.one 5839) (.one 5843))))))))
private def divsLRLRR : Fork := (.join 6151 (.join 6007 (.join 5881 (.join 5861 (.join 5851 (.join 5849 (.one 5849) (.one 5851)) (.join 5857 (.one 5857) (.one 5861))) (.join 5869 (.join 5867 (.one 5867) (.one 5869)) (.join 5879 (.one 5879) (.one 5881)))) (.join 5927 (.join 5903 (.join 5897 (.one 5897) (.one 5903)) (.join 5923 (.one 5923) (.one 5927))) (.join 5953 (.join 5939 (.one 5939) (.one 5953)) (.join 5981 (.one 5981) (.join 5987 (.one 5987) (.one 6007)))))) (.join 6079 (.join 6043 (.join 6029 (.join 6011 (.one 6011) (.one 6029)) (.join 6037 (.one 6037) (.one 6043))) (.join 6053 (.join 6047 (.one 6047) (.one 6053)) (.join 6067 (.one 6067) (.join 6073 (.one 6073) (.one 6079))))) (.join 6113 (.join 6091 (.join 6089 (.one 6089) (.one 6091)) (.join 6101 (.one 6101) (.one 6113))) (.join 6131 (.join 6121 (.one 6121) (.one 6131)) (.join 6133 (.one 6133) (.join 6143 (.one 6143) (.one 6151))))))) (.join 6299 (.join 6221 (.join 6199 (.join 6173 (.join 6163 (.one 6163) (.one 6173)) (.join 6197 (.one 6197) (.one 6199))) (.join 6211 (.join 6203 (.one 6203) (.one 6211)) (.join 6217 (.one 6217) (.one 6221)))) (.join 6263 (.join 6247 (.join 6229 (.one 6229) (.one 6247)) (.join 6257 (.one 6257) (.one 6263))) (.join 6271 (.join 6269 (.one 6269) (.one 6271)) (.join 6277 (.one 6277) (.join 6287 (.one 6287) (.one 6299)))))) (.join 6359 (.join 6323 (.join 6311 (.join 6301 (.one 6301) (.one 6311)) (.join 6317 (.one 6317) (.one 6323))) (.join 6337 (.join 6329 (.one 6329) (.one 6337)) (.join 6343 (.one 6343) (.join 6353 (.one 6353) (.one 6359))))) (.join 6379 (.join 6367 (.join 6361 (.one 6361) (.one 6367)) (.join 6373 (.one 6373) (.one 6379))) (.join 6397 (.join 6389 (.one 6389) (.one 6397)) (.join 6421 (.one 6421) (.join 6427 (.one 6427) (.one 6449))))))))
private def divsLRLR : Fork := .join 5843 divsLRLRL divsLRLRR
private def divsLRL : Fork := .join 5237 divsLRLL divsLRLR
private def divsLRRLL : Fork := (.join 6763 (.join 6607 (.join 6547 (.join 6481 (.join 6469 (.join 6451 (.one 6451) (.one 6469)) (.join 6473 (.one 6473) (.one 6481))) (.join 6521 (.join 6491 (.one 6491) (.one 6521)) (.join 6529 (.one 6529) (.one 6547)))) (.join 6569 (.join 6553 (.join 6551 (.one 6551) (.one 6553)) (.join 6563 (.one 6563) (.one 6569))) (.join 6577 (.join 6571 (.one 6571) (.one 6577)) (.join 6581 (.one 6581) (.join 6599 (.one 6599) (.one 6607)))))) (.join 6689 (.join 6659 (.join 6637 (.join 6619 (.one 6619) (.one 6637)) (.join 6653 (.one 6653) (.one 6659))) (.join 6673 (.join 6661 (.one 6661) (.one 6673)) (.join 6679 (.one 6679) (.one 6689)))) (.join 6709 (.join 6701 (.join 6691 (.one 6691) (.one 6701)) (.join 6703 (.one 6703) (.one 6709))) (.join 6733 (.join 6719 (.one 6719) (.one 6733)) (.join 6737 (.one 6737) (.join 6761 (.one 6761) (.one 6763))))))) (.join 6907 (.join 6829 (.join 6793 (.join 6781 (.join 6779 (.one 6779) (.one 6781)) (.join 6791 (.one 6791) (.one 6793))) (.join 6823 (.join 6803 (.one 6803) (.one 6823)) (.join 6827 (.one 6827) (.one 6829)))) (.join 6863 (.join 6841 (.join 6833 (.one 6833) (.one 6841)) (.join 6857 (.one 6857) (.one 6863))) (.join 6871 (.join 6869 (.one 6869) (.one 6871)) (.join 6883 (.one 6883) (.join 6899 (.one 6899) (.one 6907)))))) (.join 6977 (.join 6949 (.join 6917 (.join 6911 (.one 6911) (.one 6917)) (.join 6947 (.one 6947) (.one 6949))) (.join 6961 (.join 6959 (.one 6959) (.one 6961)) (.join 6967 (.one 6967) (.join 6971 (.one 6971) (.one 6977))))) (.join 7001 (.join 6991 (.join 6983 (.one 6983) (.one 6991)) (.join 6997 (.one 6997) (.one 7001))) (.join 7019 (.join 7013 (.one 7013) (.one 7019)) (.join 7027 (.one 7027) (.join 7039 (.one 7039) (.one 7043))))))))
private def divsLRRLR : Fork := (.join 7417 (.join 7219 (.join 7129 (.join 7103 (.join 7069 (.join 7057 (.one 7057) (.one 7069)) (.join 7079 (.one 7079) (.one 7103))) (.join 7121 (.join 7109 (.one 7109) (.one 7121)) (.join 7127 (.one 7127) (.one 7129)))) (.join 7187 (.join 7159 (.join 7151 (.one 7151) (.one 7159)) (.join 7177 (.one 7177) (.one 7187))) (.join 7207 (.join 7193 (.one 7193) (.one 7207)) (.join 7211 (.one 7211) (.join 7213 (.one 7213) (.one 7219)))))) (.join 7309 (.join 7247 (.join 7237 (.join 7229 (.one 7229) (.one 7237)) (.join 7243 (.one 7243) (.one 7247))) (.join 7283 (.join 7253 (.one 7253) (.one 7283)) (.join 7297 (.one 7297) (.join 7307 (.one 7307) (.one 7309))))) (.join 7349 (.join 7331 (.join 7321 (.one 7321) (.one 7331)) (.join 7333 (.one 7333) (.one 7349))) (.join 7369 (.join 7351 (.one 7351) (.one 7369)) (.join 7393 (.one 7393) (.join 7411 (.one 7411) (.one 7417))))))) (.join 7549 (.join 7489 (.join 7459 (.join 7451 (.join 7433 (.one 7433) (.one 7451)) (.join 7457 (.one 7457) (.one 7459))) (.join 7481 (.join 7477 (.one 7477) (.one 7481)) (.join 7487 (.one 7487) (.one 7489)))) (.join 7523 (.join 7507 (.join 7499 (.one 7499) (.one 7507)) (.join 7517 (.one 7517) (.one 7523))) (.join 7537 (.join 7529 (.one 7529) (.one 7537)) (.join 7541 (.one 7541) (.join 7547 (.one 7547) (.one 7549)))))) (.join 7607 (.join 7577 (.join 7561 (.join 7559 (.one 7559) (.one 7561)) (.join 7573 (.one 7573) (.one 7577))) (.join 7589 (.join 7583 (.one 7583) (.one 7589)) (.join 7591 (.one 7591) (.join 7603 (.one 7603) (.one 7607))))) (.join 7649 (.join 7639 (.join 7621 (.one 7621) (.one 7639)) (.join 7643 (.one 7643) (.one 7649))) (.join 7673 (.join 7669 (.one 7669) (.one 7673)) (.join 7681 (.one 7681) (.join 7687 (.one 7687) (.one 7691))))))))
private def divsLRRL : Fork := .join 7043 divsLRRLL divsLRRLR
private def divsLRRRL : Fork := (.join 8039 (.join 7867 (.join 7757 (.join 7723 (.join 7703 (.join 7699 (.one 7699) (.one 7703)) (.join 7717 (.one 7717) (.one 7723))) (.join 7741 (.join 7727 (.one 7727) (.one 7741)) (.join 7753 (.one 7753) (.one 7757)))) (.join 7817 (.join 7789 (.join 7759 (.one 7759) (.one 7789)) (.join 7793 (.one 7793) (.one 7817))) (.join 7829 (.join 7823 (.one 7823) (.one 7829)) (.join 7841 (.one 7841) (.join 7853 (.one 7853) (.one 7867)))))) (.join 7933 (.join 7883 (.join 7877 (.join 7873 (.one 7873) (.one 7877)) (.join 7879 (.one 7879) (.one 7883))) (.join 7907 (.join 7901 (.one 7901) (.one 7907)) (.join 7919 (.one 7919) (.join 7927 (.one 7927) (.one 7933))))) (.join 7963 (.join 7949 (.join 7937 (.one 7937) (.one 7949)) (.join 7951 (.one 7951) (.one 7963))) (.join 8009 (.join 7993 (.one 7993) (.one 8009)) (.join 8011 (.one 8011) (.join 8017 (.one 8017) (.one 8039))))))) (.join 8191 (.join 8101 (.join 8081 (.join 8059 (.join 8053 (.one 8053) (.one 8059)) (.join 8069 (.one 8069) (.one 8081))) (.join 8089 (.join 8087 (.one 8087) (.one 8089)) (.join 8093 (.one 8093) (.one 8101)))) (.join 8147 (.join 8117 (.join 8111 (.one 8111) (.one 8117)) (.join 8123 (.one 8123) (.one 8147))) (.join 8167 (.join 8161 (.one 8161) (.one 8167)) (.join 8171 (.one 8171) (.join 8179 (.one 8179) (.one 8191)))))) (.join 8269 (.join 8231 (.join 8219 (.join 8209 (.one 8209) (.one 8219)) (.join 8221 (.one 8221) (.one 8231))) (.join 8237 (.join 8233 (.one 8233) (.one 8237)) (.join 8243 (.one 8243) (.join 8263 (.one 8263) (.one 8269))))) (.join 8293 (.join 8287 (.join 8273 (.one 8273) (.one 8287)) (.join 8291 (.one 8291) (.one 8293))) (.join 8311 (.join 8297 (.one 8297) (.one 8311)) (.join 8317 (.one 8317) (.join 8329 (.one 8329) (.one 8353))))))))
private def divsLRRRR : Fork := (.join 8681 (.join 8527 (.join 8429 (.join 8387 (.join 8369 (.join 8363 (.one 8363) (.one 8369)) (.join 8377 (.one 8377) (.one 8387))) (.join 8419 (.join 8389 (.one 8389) (.one 8419)) (.join 8423 (.one 8423) (.one 8429)))) (.join 8461 (.join 8443 (.join 8431 (.one 8431) (.one 8443)) (.join 8447 (.one 8447) (.one 8461))) (.join 8501 (.join 8467 (.one 8467) (.one 8501)) (.join 8513 (.one 8513) (.join 8521 (.one 8521) (.one 8527)))))) (.join 8609 (.join 8563 (.join 8539 (.join 8537 (.one 8537) (.one 8539)) (.join 8543 (.one 8543) (.one 8563))) (.join 8581 (.join 8573 (.one 8573) (.one 8581)) (.join 8597 (.one 8597) (.join 8599 (.one 8599) (.one 8609))))) (.join 8641 (.join 8627 (.join 8623 (.one 8623) (.one 8627)) (.join 8629 (.one 8629) (.one 8641))) (.join 8663 (.join 8647 (.one 8647) (.one 8663)) (.join 8669 (.one 8669) (.join 8677 (.one 8677) (.one 8681))))))) (.join 8819 (.join 8737 (.join 8707 (.join 8693 (.join 8689 (.one 8689) (.one 8693)) (.join 8699 (.one 8699) (.one 8707))) (.join 8719 (.join 8713 (.one 8713) (.one 8719)) (.join 8731 (.one 8731) (.one 8737)))) (.join 8761 (.join 8747 (.join 8741 (.one 8741) (.one 8747)) (.join 8753 (.one 8753) (.one 8761))) (.join 8783 (.join 8779 (.one 8779) (.one 8783)) (.join 8803 (.one 8803) (.join 8807 (.one 8807) (.one 8819)))))) (.join 8887 (.join 8839 (.join 8831 (.join 8821 (.one 8821) (.one 8831)) (.join 8837 (.one 8837) (.one 8839))) (.join 8861 (.join 8849 (.one 8849) (.one 8861)) (.join 8863 (.one 8863) (.join 8867 (.one 8867) (.one 8887))))) (.join 8933 (.join 8923 (.join 8893 (.one 8893) (.one 8923)) (.join 8929 (.one 8929) (.one 8933))) (.join 8951 (.join 8941 (.one 8941) (.one 8951)) (.join 8963 (.one 8963) (.join 8969 (.one 8969) (.one 8971))))))))
private def divsLRRR : Fork := .join 8353 divsLRRRL divsLRRRR
private def divsLRR : Fork := .join 7691 divsLRRL divsLRRR
private def divsLR : Fork := .join 6449 divsLRL divsLRR
private def divsL : Fork := .join 4049 divsLL divsLR
private def divsRLLLL : Fork := (.join 9283 (.join 9137 (.join 9043 (.join 9011 (.join 9001 (.join 8999 (.one 8999) (.one 9001)) (.join 9007 (.one 9007) (.one 9011))) (.join 9029 (.join 9013 (.one 9013) (.one 9029)) (.join 9041 (.one 9041) (.one 9043)))) (.join 9091 (.join 9059 (.join 9049 (.one 9049) (.one 9059)) (.join 9067 (.one 9067) (.one 9091))) (.join 9109 (.join 9103 (.one 9103) (.one 9109)) (.join 9127 (.one 9127) (.join 9133 (.one 9133) (.one 9137)))))) (.join 9203 (.join 9173 (.join 9157 (.join 9151 (.one 9151) (.one 9157)) (.join 9161 (.one 9161) (.one 9173))) (.join 9187 (.join 9181 (.one 9181) (.one 9187)) (.join 9199 (.one 9199) (.one 9203)))) (.join 9239 (.join 9221 (.join 9209 (.one 9209) (.one 9221)) (.join 9227 (.one 9227) (.one 9239))) (.join 9257 (.join 9241 (.one 9241) (.one 9257)) (.join 9277 (.one 9277) (.join 9281 (.one 9281) (.one 9283))))))) (.join 9431 (.join 9349 (.join 9323 (.join 9311 (.join 9293 (.one 9293) (.one 9311)) (.join 9319 (.one 9319) (.one 9323))) (.join 9341 (.join 9337 (.one 9337) (.one 9341)) (.join 9343 (.one 9343) (.one 9349)))) (.join 9397 (.join 9377 (.join 9371 (.one 9371) (.one 9377)) (.join 9391 (.one 9391) (.one 9397))) (.join 9413 (.join 9403 (.one 9403) (.one 9413)) (.join 9419 (.one 9419) (.join 9421 (.one 9421) (.one 9431)))))) (.join 9491 (.join 9461 (.join 9437 (.join 9433 (.one 9433) (.one 9437)) (.join 9439 (.one 9439) (.one 9461))) (.join 9467 (.join 9463 (.one 9463) (.one 9467)) (.join 9473 (.one 9473) (.join 9479 (.one 9479) (.one 9491))))) (.join 9533 (.join 9511 (.join 9497 (.one 9497) (.one 9511)) (.join 9521 (.one 9521) (.one 9533))) (.join 9547 (.join 9539 (.one 9539) (.one 9547)) (.join 9551 (.one 9551) (.join 9587 (.one 9587) (.one 9601))))))))
private def divsRLLLR : Fork := (.join 9887 (.join 9743 (.join 9661 (.join 9629 (.join 9619 (.join 9613 (.one 9613) (.one 9619)) (.join 9623 (.one 9623) (.one 9629))) (.join 9643 (.join 9631 (.one 9631) (.one 9643)) (.join 9649 (.one 9649) (.one 9661)))) (.join 9697 (.join 9679 (.join 9677 (.one 9677) (.one 9679)) (.join 9689 (.one 9689) (.one 9697))) (.join 9721 (.join 9719 (.one 9719) (.one 9721)) (.join 9733 (.one 9733) (.join 9739 (.one 9739) (.one 9743)))))) (.join 9817 (.join 9781 (.join 9767 (.join 9749 (.one 9749) (.one 9767)) (.join 9769 (.one 9769) (.one 9781))) (.join 9791 (.join 9787 (.one 9787) (.one 9791)) (.join 9803 (.one 9803) (.join 9811 (.one 9811) (.one 9817))))) (.join 9851 (.join 9833 (.join 9829 (.one 9829) (.one 9833)) (.join 9839 (.one 9839) (.one 9851))) (.join 9859 (.join 9857 (.one 9857) (.one 9859)) (.join 9871 (.one 9871) (.join 9883 (.one 9883) (.one 9887))))))) (.join 10079 (.join 9967 (.join 9929 (.join 9907 (.join 9901 (.one 9901) (.one 9907)) (.join 9923 (.one 9923) (.one 9929))) (.join 9941 (.join 9931 (.one 9931) (.one 9941)) (.join 9949 (.one 9949) (.one 9967)))) (.join 10037 (.join 10007 (.join 9973 (.one 9973) (.one 10007)) (.join 10009 (.one 10009) (.one 10037))) (.join 10061 (.join 10039 (.one 10039) (.one 10061)) (.join 10067 (.one 10067) (.join 10069 (.one 10069) (.one 10079)))))) (.join 10151 (.join 10103 (.join 10093 (.join 10091 (.one 10091) (.one 10093)) (.join 10099 (.one 10099) (.one 10103))) (.join 10133 (.join 10111 (.one 10111) (.one 10133)) (.join 10139 (.one 10139) (.join 10141 (.one 10141) (.one 10151))))) (.join 10177 (.join 10163 (.join 10159 (.one 10159) (.one 10163)) (.join 10169 (.one 10169) (.one 10177))) (.join 10193 (.join 10181 (.one 10181) (.one 10193)) (.join 10211 (.one 10211) (.join 10223 (.one 10223) (.one 10243))))))))
private def divsRLLL : Fork := .join 9601 divsRLLLL divsRLLLR
private def divsRLLRL : Fork := (.join 10559 (.join 10369 (.join 10301 (.join 10267 (.join 10253 (.join 10247 (.one 10247) (.one 10253)) (.join 10259 (.one 10259) (.one 10267))) (.join 10273 (.join 10271 (.one 10271) (.one 10273)) (.join 10289 (.one 10289) (.one 10301)))) (.join 10331 (.join 10313 (.join 10303 (.one 10303) (.one 10313)) (.join 10321 (.one 10321) (.one 10331))) (.join 10337 (.join 10333 (.one 10333) (.one 10337)) (.join 10343 (.one 10343) (.join 10357 (.one 10357) (.one 10369)))))) (.join 10459 (.join 10429 (.join 10399 (.join 10391 (.one 10391) (.one 10399)) (.join 10427 (.one 10427) (.one 10429))) (.join 10453 (.join 10433 (.one 10433) (.one 10453)) (.join 10457 (.one 10457) (.one 10459)))) (.join 10499 (.join 10477 (.join 10463 (.one 10463) (.one 10477)) (.join 10487 (.one 10487) (.one 10499))) (.join 10513 (.join 10501 (.one 10501) (.one 10513)) (.join 10529 (.one 10529) (.join 10531 (.one 10531) (.one 10559))))))) (.join 10711 (.join 10631 (.join 10601 (.join 10589 (.join 10567 (.one 10567) (.one 10589)) (.join 10597 (.one 10597) (.one 10601))) (.join 10613 (.join 10607 (.one 10607) (.one 10613)) (.join 10627 (.one 10627) (.one 10631)))) (.join 10663 (.join 10651 (.join 10639 (.one 10639) (.one 10651)) (.join 10657 (.one 10657) (.one 10663))) (.join 10687 (.join 10667 (.one 10667) (.one 10687)) (.join 10691 (.one 10691) (.join 10709 (.one 10709) (.one 10711)))))) (.join 10799 (.join 10739 (.join 10729 (.join 10723 (.one 10723) (.one 10729)) (.join 10733 (.one 10733) (.one 10739))) (.join 10771 (.join 10753 (.one 10753) (.one 10771)) (.join 10781 (.one 10781) (.join 10789 (.one 10789) (.one 10799))))) (.join 10853 (.join 10837 (.join 10831 (.one 10831) (.one 10837)) (.join 10847 (.one 10847) (.one 10853))) (.join 10861 (.join 10859 (.one 10859) (.one 10861)) (.join 10867 (.one 10867) (.join 10883 (.one 10883) (.one 10889))))))))
private def divsRLLRR : Fork := (.join 11243 (.join 11069 (.join 10973 (.join 10937 (.join 10903 (.join 10891 (.one 10891) (.one 10903)) (.join 10909 (.one 10909) (.one 10937))) (.join 10949 (.join 10939 (.one 10939) (.one 10949)) (.join 10957 (.one 10957) (.one 10973)))) (.join 11003 (.join 10987 (.join 10979 (.one 10979) (.one 10987)) (.join 10993 (.one 10993) (.one 11003))) (.join 11047 (.join 11027 (.one 11027) (.one 11047)) (.join 11057 (.one 11057) (.join 11059 (.one 11059) (.one 11069)))))) (.join 11149 (.join 11093 (.join 11083 (.join 11071 (.one 11071) (.one 11083)) (.join 11087 (.one 11087) (.one 11093))) (.join 11117 (.join 11113 (.one 11113) (.one 11117)) (.join 11119 (.one 11119) (.join 11131 (.one 11131) (.one 11149))))) (.join 11173 (.join 11161 (.join 11159 (.one 11159) (.one 11161)) (.join 11171 (.one 11171) (.one 11173))) (.join 11197 (.join 11177 (.one 11177) (.one 11197)) (.join 11213 (.one 11213) (.join 11239 (.one 11239) (.one 11243))))))) (.join 11399 (.join 11311 (.join 11273 (.join 11257 (.join 11251 (.one 11251) (.one 11257)) (.join 11261 (.one 11261) (.one 11273))) (.join 11287 (.join 11279 (.one 11279) (.one 11287)) (.join 11299 (.one 11299) (.one 11311)))) (.join 11351 (.join 11321 (.join 11317 (.one 11317) (.one 11321)) (.join 11329 (.one 11329) (.one 11351))) (.join 11369 (.join 11353 (.one 11353) (.one 11369)) (.join 11383 (.one 11383) (.join 11393 (.one 11393) (.one 11399)))))) (.join 11489 (.join 11443 (.join 11423 (.join 11411 (.one 11411) (.one 11423)) (.join 11437 (.one 11437) (.one 11443))) (.join 11467 (.join 11447 (.one 11447) (.one 11467)) (.join 11471 (.one 11471) (.join 11483 (.one 11483) (.one 11489))))) (.join 11519 (.join 11497 (.join 11491 (.one 11491) (.one 11497)) (.join 11503 (.one 11503) (.one 11519))) (.join 11549 (.join 11527 (.one 11527) (.one 11549)) (.join 11551 (.one 11551) (.join 11579 (.one 11579) (.one 11587))))))))
private def divsRLLR : Fork := .join 10889 divsRLLRL divsRLLRR
private def divsRLL : Fork := .join 10243 divsRLLL divsRLLR
private def divsRLRLL : Fork := (.join 11923 (.join 11779 (.join 11681 (.join 11621 (.join 11597 (.join 11593 (.one 11593) (.one 11597)) (.join 11617 (.one 11617) (.one 11621))) (.join 11657 (.join 11633 (.one 11633) (.one 11657)) (.join 11677 (.one 11677) (.one 11681)))) (.join 11717 (.join 11699 (.join 11689 (.one 11689) (.one 11699)) (.join 11701 (.one 11701) (.one 11717))) (.join 11731 (.join 11719 (.one 11719) (.one 11731)) (.join 11743 (.one 11743) (.join 11777 (.one 11777) (.one 11779)))))) (.join 11831 (.join 11807 (.join 11789 (.join 11783 (.one 11783) (.one 11789)) (.join 11801 (.one 11801) (.one 11807))) (.join 11821 (.join 11813 (.one 11813) (.one 11821)) (.join 11827 (.one 11827) (.one 11831)))) (.join 11867 (.join 11839 (.join 11833 (.one 11833) (.one 11839)) (.join 11863 (.one 11863) (.one 11867))) (.join 11897 (.join 11887 (.one 11887) (.one 11897)) (.join 11903 (.one 11903) (.join 11909 (.one 11909) (.one 11923))))))) (.join 12071 (.join 11971 (.join 11941 (.join 11933 (.join 11927 (.one 11927) (.one 11933)) (.join 11939 (.one 11939) (.one 11941))) (.join 11959 (.join 11953 (.one 11953) (.one 11959)) (.join 11969 (.one 11969) (.one 11971)))) (.join 12011 (.join 11987 (.join 11981 (.one 11981) (.one 11987)) (.join 12007 (.one 12007) (.one 12011))) (.join 12041 (.join 12037 (.one 12037) (.one 12041)) (.join 12043 (.one 12043) (.join 12049 (.one 12049) (.one 12071)))))) (.join 12149 (.join 12107 (.join 12097 (.join 12073 (.one 12073) (.one 12097)) (.join 12101 (.one 12101) (.one 12107))) (.join 12113 (.join 12109 (.one 12109) (.one 12113)) (.join 12119 (.one 12119) (.join 12143 (.one 12143) (.one 12149))))) (.join 12197 (.join 12161 (.join 12157 (.one 12157) (.one 12161)) (.join 12163 (.one 12163) (.one 12197))) (.join 12211 (.join 12203 (.one 12203) (.one 12211)) (.join 12227 (.one 12227) (.join 12239 (.one 12239) (.one 12241))))))))
private def divsRLRLR : Fork := (.join 12541 (.join 12401 (.join 12301 (.join 12269 (.join 12253 (.join 12251 (.one 12251) (.one 12253)) (.join 12263 (.one 12263) (.one 12269))) (.join 12281 (.join 12277 (.one 12277) (.one 12281)) (.join 12289 (.one 12289) (.one 12301)))) (.join 12347 (.join 12329 (.join 12323 (.one 12323) (.one 12329)) (.join 12343 (.one 12343) (.one 12347))) (.join 12377 (.join 12373 (.one 12373) (.one 12377)) (.join 12379 (.one 12379) (.join 12391 (.one 12391) (.one 12401)))))) (.join 12479 (.join 12433 (.join 12413 (.join 12409 (.one 12409) (.one 12413)) (.join 12421 (.one 12421) (.one 12433))) (.join 12451 (.join 12437 (.one 12437) (.one 12451)) (.join 12457 (.one 12457) (.join 12473 (.one 12473) (.one 12479))))) (.join 12503 (.join 12491 (.join 12487 (.one 12487) (.one 12491)) (.join 12497 (.one 12497) (.one 12503))) (.join 12517 (.join 12511 (.one 12511) (.one 12517)) (.join 12527 (.one 12527) (.join 12539 (.one 12539) (.one 12541))))))) (.join 12689 (.join 12611 (.join 12577 (.join 12553 (.join 12547 (.one 12547) (.one 12553)) (.join 12569 (.one 12569) (.one 12577))) (.join 12589 (.join 12583 (.one 12583) (.one 12589)) (.join 12601 (.one 12601) (.one 12611)))) (.join 12641 (.join 12619 (.join 12613 (.one 12613) (.one 12619)) (.join 12637 (.one 12637) (.one 12641))) (.join 12653 (.join 12647 (.one 12647) (.one 12653)) (.join 12659 (.one 12659) (.join 12671 (.one 12671) (.one 12689)))))) (.join 12781 (.join 12721 (.join 12703 (.join 12697 (.one 12697) (.one 12703)) (.join 12713 (.one 12713) (.one 12721))) (.join 12743 (.join 12739 (.one 12739) (.one 12743)) (.join 12757 (.one 12757) (.join 12763 (.one 12763) (.one 12781))))) (.join 12821 (.join 12799 (.join 12791 (.one 12791) (.one 12799)) (.join 12809 (.one 12809) (.one 12821))) (.join 12829 (.join 12823 (.one 12823) (.one 12829)) (.join 12841 (.one 12841) (.join 12853 (.one 12853) (.one 12889))))))))
private def divsRLRL : Fork := .join 12241 divsRLRLL divsRLRLR
private def divsRLRRL : Fork := (.join 13177 (.join 13007 (.join 12941 (.join 12911 (.join 12899 (.join 12893 (.one 12893) (.one 12899)) (.join 12907 (.one 12907) (.one 12911))) (.join 12919 (.join 12917 (.one 12917) (.one 12919)) (.join 12923 (.one 12923) (.one 12941)))) (.join 12973 (.join 12959 (.join 12953 (.one 12953) (.one 12959)) (.join 12967 (.one 12967) (.one 12973))) (.join 12983 (.join 12979 (.one 12979) (.one 12983)) (.join 13001 (.one 13001) (.join 13003 (.one 13003) (.one 13007)))))) (.join 13103 (.join 13043 (.join 13033 (.join 13009 (.one 13009) (.one 13033)) (.join 13037 (.one 13037) (.one 13043))) (.join 13063 (.join 13049 (.one 13049) (.one 13063)) (.join 13093 (.one 13093) (.join 13099 (.one 13099) (.one 13103))))) (.join 13147 (.join 13121 (.join 13109 (.one 13109) (.one 13121)) (.join 13127 (.one 13127) (.one 13147))) (.join 13159 (.join 13151 (.one 13151) (.one 13159)) (.join 13163 (.one 13163) (.join 13171 (.one 13171) (.one 13177))))))) (.join 13339 (.join 13259 (.join 13219 (.join 13187 (.join 13183 (.one 13183) (.one 13187)) (.join 13217 (.one 13217) (.one 13219))) (.join 13241 (.join 13229 (.one 13229) (.one 13241)) (.join 13249 (.one 13249) (.one 13259)))) (.join 13309 (.join 13291 (.join 13267 (.one 13267) (.one 13291)) (.join 13297 (.one 13297) (.one 13309))) (.join 13327 (.join 13313 (.one 13313) (.one 13327)) (.join 13331 (.one 13331) (.join 13337 (.one 13337) (.one 13339)))))) (.join 13451 (.join 13399 (.join 13381 (.join 13367 (.one 13367) (.one 13381)) (.join 13397 (.one 13397) (.one 13399))) (.join 13417 (.join 13411 (.one 13411) (.one 13417)) (.join 13421 (.one 13421) (.join 13441 (.one 13441) (.one 13451))))) (.join 13477 (.join 13463 (.join 13457 (.one 13457) (.one 13463)) (.join 13469 (.one 13469) (.one 13477))) (.join 13499 (.join 13487 (.one 13487) (.one 13499)) (.join 13513 (.one 13513) (.join 13523 (.one 13523) (.one 13537))))))))
private def divsRLRRR : Fork := (.join 13873 (.join 13697 (.join 13627 (.join 13591 (.join 13567 (.join 13553 (.one 13553) (.one 13567)) (.join 13577 (.one 13577) (.one 13591))) (.join 13613 (.join 13597 (.one 13597) (.one 13613)) (.join 13619 (.one 13619) (.one 13627)))) (.join 13679 (.join 13649 (.join 13633 (.one 13633) (.one 13649)) (.join 13669 (.one 13669) (.one 13679))) (.join 13687 (.join 13681 (.one 13681) (.one 13687)) (.join 13691 (.one 13691) (.join 13693 (.one 13693) (.one 13697)))))) (.join 13763 (.join 13723 (.join 13711 (.join 13709 (.one 13709) (.one 13711)) (.join 13721 (.one 13721) (.one 13723))) (.join 13751 (.join 13729 (.one 13729) (.one 13751)) (.join 13757 (.one 13757) (.join 13759 (.one 13759) (.one 13763))))) (.join 13807 (.join 13789 (.join 13781 (.one 13781) (.one 13789)) (.join 13799 (.one 13799) (.one 13807))) (.join 13831 (.join 13829 (.one 13829) (.one 13831)) (.join 13841 (.one 13841) (.join 13859 (.one 13859) (.one 13873))))))) (.join 14029 (.join 13921 (.join 13901 (.join 13879 (.join 13877 (.one 13877) (.one 13879)) (.join 13883 (.one 13883) (.one 13901))) (.join 13907 (.join 13903 (.one 13903) (.one 13907)) (.join 13913 (.one 13913) (.one 13921)))) (.join 13967 (.join 13933 (.join 13931 (.one 13931) (.one 13933)) (.join 13963 (.one 13963) (.one 13967))) (.join 13999 (.join 13997 (.one 13997) (.one 13999)) (.join 14009 (.one 14009) (.join 14011 (.one 14011) (.one 14029)))))) (.join 14143 (.join 14071 (.join 14051 (.join 14033 (.one 14033) (.one 14051)) (.join 14057 (.one 14057) (.one 14071))) (.join 14083 (.join 14081 (.one 14081) (.one 14083)) (.join 14087 (.one 14087) (.join 14107 (.one 14107) (.one 14143))))) (.join 14173 (.join 14153 (.join 14149 (.one 14149) (.one 14153)) (.join 14159 (.one 14159) (.one 14173))) (.join 14197 (.join 14177 (.one 14177) (.one 14197)) (.join 14207 (.one 14207) (.join 14221 (.one 14221) (.one 14243))))))))
private def divsRLRR : Fork := .join 13537 divsRLRRL divsRLRRR
private def divsRLR : Fork := .join 12889 divsRLRL divsRLRR
private def divsRL : Fork := .join 11587 divsRLL divsRLR
private def divsRRLLL : Fork := (.join 14561 (.join 14419 (.join 14327 (.join 14293 (.join 14251 (.join 14249 (.one 14249) (.one 14251)) (.join 14281 (.one 14281) (.one 14293))) (.join 14321 (.join 14303 (.one 14303) (.one 14321)) (.join 14323 (.one 14323) (.one 14327)))) (.join 14387 (.join 14347 (.join 14341 (.one 14341) (.one 14347)) (.join 14369 (.one 14369) (.one 14387))) (.join 14401 (.join 14389 (.one 14389) (.one 14401)) (.join 14407 (.one 14407) (.join 14411 (.one 14411) (.one 14419)))))) (.join 14489 (.join 14447 (.join 14431 (.join 14423 (.one 14423) (.one 14431)) (.join 14437 (.one 14437) (.one 14447))) (.join 14461 (.join 14449 (.one 14449) (.one 14461)) (.join 14479 (.one 14479) (.one 14489)))) (.join 14537 (.join 14519 (.join 14503 (.one 14503) (.one 14519)) (.join 14533 (.one 14533) (.one 14537))) (.join 14549 (.join 14543 (.one 14543) (.one 14549)) (.join 14551 (.one 14551) (.join 14557 (.one 14557) (.one 14561))))))) (.join 14731 (.join 14639 (.join 14621 (.join 14591 (.join 14563 (.one 14563) (.one 14591)) (.join 14593 (.one 14593) (.one 14621))) (.join 14629 (.join 14627 (.one 14627) (.one 14629)) (.join 14633 (.one 14633) (.one 14639)))) (.join 14683 (.join 14657 (.join 14653 (.one 14653) (.one 14657)) (.join 14669 (.one 14669) (.one 14683))) (.join 14713 (.join 14699 (.one 14699) (.one 14713)) (.join 14717 (.one 14717) (.join 14723 (.one 14723) (.one 14731)))))) (.join 14783 (.join 14753 (.join 14741 (.join 14737 (.one 14737) (.one 14741)) (.join 14747 (.one 14747) (.one 14753))) (.join 14767 (.join 14759 (.one 14759) (.one 14767)) (.join 14771 (.one 14771) (.join 14779 (.one 14779) (.one 14783))))) (.join 14827 (.join 14813 (.join 14797 (.one 14797) (.one 14813)) (.join 14821 (.one 14821) (.one 14827))) (.join 14843 (.join 14831 (.one 14831) (.one 14843)) (.join 14851 (.one 14851) (.join 14867 (.one 14867) (.one 14869))))))))
private def divsRRLLR : Fork := (.join 15227 (.join 15061 (.join 14947 (.join 14897 (.join 14887 (.join 14879 (.one 14879) (.one 14887)) (.join 14891 (.one 14891) (.one 14897))) (.join 14929 (.join 14923 (.one 14923) (.one 14929)) (.join 14939 (.one 14939) (.one 14947)))) (.join 14983 (.join 14957 (.join 14951 (.one 14951) (.one 14957)) (.join 14969 (.one 14969) (.one 14983))) (.join 15017 (.join 15013 (.one 15013) (.one 15017)) (.join 15031 (.one 15031) (.join 15053 (.one 15053) (.one 15061)))))) (.join 15137 (.join 15091 (.join 15077 (.join 15073 (.one 15073) (.one 15077)) (.join 15083 (.one 15083) (.one 15091))) (.join 15107 (.join 15101 (.one 15101) (.one 15107)) (.join 15121 (.one 15121) (.join 15131 (.one 15131) (.one 15137))))) (.join 15173 (.join 15149 (.join 15139 (.one 15139) (.one 15149)) (.join 15161 (.one 15161) (.one 15173))) (.join 15193 (.join 15187 (.one 15187) (.one 15193)) (.join 15199 (.one 15199) (.join 15217 (.one 15217) (.one 15227))))))) (.join 15359 (.join 15287 (.join 15263 (.join 15241 (.join 15233 (.one 15233) (.one 15241)) (.join 15259 (.one 15259) (.one 15263))) (.join 15271 (.join 15269 (.one 15269) (.one 15271)) (.join 15277 (.one 15277) (.one 15287)))) (.join 15313 (.join 15299 (.join 15289 (.one 15289) (.one 15299)) (.join 15307 (.one 15307) (.one 15313))) (.join 15329 (.join 15319 (.one 15319) (.one 15329)) (.join 15331 (.one 15331) (.join 15349 (.one 15349) (.one 15359)))))) (.join 15439 (.join 15383 (.join 15373 (.join 15361 (.one 15361) (.one 15373)) (.join 15377 (.one 15377) (.one 15383))) (.join 15401 (.join 15391 (.one 15391) (.one 15401)) (.join 15413 (.one 15413) (.join 15427 (.one 15427) (.one 15439))))) (.join 15467 (.join 15451 (.join 15443 (.one 15443) (.one 15451)) (.join 15461 (.one 15461) (.one 15467))) (.join 15493 (.join 15473 (.one 15473) (.one 15493)) (.join 15497 (.one 15497) (.join 15511 (.one 15511) (.one 15527))))))))
private def divsRRLL : Fork := .join 14869 divsRRLLL divsRRLLR
private def divsRRLRL : Fork := (.join 15823 (.join 15671 (.join 15607 (.join 15569 (.join 15551 (.join 15541 (.one 15541) (.one 15551)) (.join 15559 (.one 15559) (.one 15569))) (.join 15583 (.join 15581 (.one 15581) (.one 15583)) (.join 15601 (.one 15601) (.one 15607)))) (.join 15643 (.join 15629 (.join 15619 (.one 15619) (.one 15629)) (.join 15641 (.one 15641) (.one 15643))) (.join 15649 (.join 15647 (.one 15647) (.one 15649)) (.join 15661 (.one 15661) (.join 15667 (.one 15667) (.one 15671)))))) (.join 15761 (.join 15731 (.join 15683 (.join 15679 (.one 15679) (.one 15683)) (.join 15727 (.one 15727) (.one 15731))) (.join 15737 (.join 15733 (.one 15733) (.one 15737)) (.join 15739 (.one 15739) (.join 15749 (.one 15749) (.one 15761))))) (.join 15791 (.join 15773 (.join 15767 (.one 15767) (.one 15773)) (.join 15787 (.one 15787) (.one 15791))) (.join 15803 (.join 15797 (.one 15797) (.one 15803)) (.join 15809 (.one 15809) (.join 15817 (.one 15817) (.one 15823))))))) (.join 16007 (.join 15913 (.join 15887 (.join 15877 (.join 15859 (.one 15859) (.one 15877)) (.join 15881 (.one 15881) (.one 15887))) (.join 15901 (.join 15889 (.one 15889) (.one 15901)) (.join 15907 (.one 15907) (.one 15913)))) (.join 15959 (.join 15923 (.join 15919 (.one 15919) (.one 15923)) (.join 15937 (.one 15937) (.one 15959))) (.join 15973 (.join 15971 (.one 15971) (.one 15973)) (.join 15991 (.one 15991) (.join 16001 (.one 16001) (.one 16007)))))) (.join 16091 (.join 16063 (.join 16057 (.join 16033 (.one 16033) (.one 16057)) (.join 16061 (.one 16061) (.one 16063))) (.join 16069 (.join 16067 (.one 16067) (.one 16069)) (.join 16073 (.one 16073) (.join 16087 (.one 16087) (.one 16091))))) (.join 16127 (.join 16103 (.join 16097 (.one 16097) (.one 16103)) (.join 16111 (.one 16111) (.one 16127))) (.join 16141 (.join 16139 (.one 16139) (.one 16141)) (.join 16183 (.one 16183) (.join 16187 (.one 16187) (.one 16189))))))))
private def divsRRLRR : Fork := (.join 16561 (.join 16369 (.join 16267 (.join 16229 (.join 16217 (.join 16193 (.one 16193) (.one 16217)) (.join 16223 (.one 16223) (.one 16229))) (.join 16249 (.join 16231 (.one 16231) (.one 16249)) (.join 16253 (.one 16253) (.one 16267)))) (.join 16333 (.join 16301 (.join 16273 (.one 16273) (.one 16301)) (.join 16319 (.one 16319) (.one 16333))) (.join 16349 (.join 16339 (.one 16339) (.one 16349)) (.join 16361 (.one 16361) (.join 16363 (.one 16363) (.one 16369)))))) (.join 16453 (.join 16421 (.join 16411 (.join 16381 (.one 16381) (.one 16411)) (.join 16417 (.one 16417) (.one 16421))) (.join 16433 (.join 16427 (.one 16427) (.one 16433)) (.join 16447 (.one 16447) (.join 16451 (.one 16451) (.one 16453))))) (.join 16493 (.join 16481 (.join 16477 (.one 16477) (.one 16481)) (.join 16487 (.one 16487) (.one 16493))) (.join 16529 (.join 16519 (.one 16519) (.one 16529)) (.join 16547 (.one 16547) (.join 16553 (.one 16553) (.one 16561))))))) (.join 16729 (.join 16649 (.join 16607 (.join 16573 (.join 16567 (.one 16567) (.one 16573)) (.join 16603 (.one 16603) (.one 16607))) (.join 16631 (.join 16619 (.one 16619) (.one 16631)) (.join 16633 (.one 16633) (.one 16649)))) (.join 16673 (.join 16657 (.join 16651 (.one 16651) (.one 16657)) (.join 16661 (.one 16661) (.one 16673))) (.join 16693 (.join 16691 (.one 16691) (.one 16693)) (.join 16699 (.one 16699) (.join 16703 (.one 16703) (.one 16729)))))) (.join 16831 (.join 16763 (.join 16747 (.join 16741 (.one 16741) (.one 16747)) (.join 16759 (.one 16759) (.one 16763))) (.join 16811 (.join 16787 (.one 16787) (.one 16811)) (.join 16823 (.one 16823) (.join 16829 (.one 16829) (.one 16831))))) (.join 16883 (.join 16871 (.join 16843 (.one 16843) (.one 16871)) (.join 16879 (.one 16879) (.one 16883))) (.join 16901 (.join 16889 (.one 16889) (.one 16901)) (.join 16903 (.one 16903) (.join 16921 (.one 16921) (.one 16927))))))))
private def divsRRLR : Fork := .join 16189 divsRRLRL divsRRLRR
private def divsRRL : Fork := .join 15527 divsRRLL divsRRLR
private def divsRRRLL : Fork := (.join 17257 (.join 17077 (.join 16993 (.join 16963 (.join 16937 (.join 16931 (.one 16931) (.one 16937)) (.join 16943 (.one 16943) (.one 16963))) (.join 16981 (.join 16979 (.one 16979) (.one 16981)) (.join 16987 (.one 16987) (.one 16993)))) (.join 17029 (.join 17021 (.join 17011 (.one 17011) (.one 17021)) (.join 17027 (.one 17027) (.one 17029))) (.join 17041 (.join 17033 (.one 17033) (.one 17041)) (.join 17047 (.one 17047) (.join 17053 (.one 17053) (.one 17077)))))) (.join 17167 (.join 17117 (.join 17099 (.join 17093 (.one 17093) (.one 17099)) (.join 17107 (.one 17107) (.one 17117))) (.join 17137 (.join 17123 (.one 17123) (.one 17137)) (.join 17159 (.one 17159) (.one 17167)))) (.join 17203 (.join 17189 (.join 17183 (.one 17183) (.one 17189)) (.join 17191 (.one 17191) (.one 17203))) (.join 17209 (.join 17207 (.one 17207) (.one 17209)) (.join 17231 (.one 17231) (.join 17239 (.one 17239) (.one 17257))))))) (.join 17417 (.join 17341 (.join 17317 (.join 17293 (.join 17291 (.one 17291) (.one 17293)) (.join 17299 (.one 17299) (.one 17317))) (.join 17327 (.join 17321 (.one 17321) (.one 17327)) (.join 17333 (.one 17333) (.one 17341)))) (.join 17383 (.join 17359 (.join 17351 (.one 17351) (.one 17359)) (.join 17377 (.one 17377) (.one 17383))) (.join 17389 (.join 17387 (.one 17387) (.one 17389)) (.join 17393 (.one 17393) (.join 17401 (.one 17401) (.one 17417)))))) (.join 17489 (.join 17449 (.join 17431 (.join 17419 (.one 17419) (.one 17431)) (.join 17443 (.one 17443) (.one 17449))) (.join 17471 (.join 17467 (.one 17467) (.one 17471)) (.join 17477 (.one 17477) (.join 17483 (.one 17483) (.one 17489))))) (.join 17519 (.join 17497 (.join 17491 (.one 17491) (.one 17497)) (.join 17509 (.one 17509) (.one 17519))) (.join 17551 (.join 17539 (.one 17539) (.one 17551)) (.join 17569 (.one 17569) (.join 17573 (.one 17573) (.one 17579))))))))
private def divsRRRLR : Fork := (.join 17929 (.join 17749 (.join 17659 (.join 17609 (.join 17597 (.join 17581 (.one 17581) (.one 17597)) (.join 17599 (.one 17599) (.one 17609))) (.join 17627 (.join 17623 (.one 17623) (.one 17627)) (.join 17657 (.one 17657) (.one 17659)))) (.join 17707 (.join 17681 (.join 17669 (.one 17669) (.one 17681)) (.join 17683 (.one 17683) (.one 17707))) (.join 17729 (.join 17713 (.one 17713) (.one 17729)) (.join 17737 (.one 17737) (.join 17747 (.one 17747) (.one 17749)))))) (.join 17851 (.join 17791 (.join 17783 (.join 17761 (.one 17761) (.one 17783)) (.join 17789 (.one 17789) (.one 17791))) (.join 17827 (.join 17807 (.one 17807) (.one 17827)) (.join 17837 (.one 17837) (.join 17839 (.one 17839) (.one 17851))))) (.join 17903 (.join 17881 (.join 17863 (.one 17863) (.one 17881)) (.join 17891 (.one 17891) (.one 17903))) (.join 17911 (.join 17909 (.one 17909) (.one 17911)) (.join 17921 (.one 17921) (.join 17923 (.one 17923) (.one 17929))))))) (.join 18089 (.join 17989 (.join 17971 (.join 17957 (.join 17939 (.one 17939) (.one 17957)) (.join 17959 (.one 17959) (.one 17971))) (.join 17981 (.join 17977 (.one 17977) (.one 17981)) (.join 17987 (.one 17987) (.one 17989)))) (.join 18047 (.join 18041 (.join 18013 (.one 18013) (.one 18041)) (.join 18043 (.one 18043) (.one 18047))) (.join 18059 (.join 18049 (.one 18049) (.one 18059)) (.join 18061 (.one 18061) (.join 18077 (.one 18077) (.one 18089)))))) (.join 18169 (.join 18127 (.join 18119 (.join 18097 (.one 18097) (.one 18119)) (.join 18121 (.one 18121) (.one 18127))) (.join 18133 (.join 18131 (.one 18131) (.one 18133)) (.join 18143 (.one 18143) (.join 18149 (.one 18149) (.one 18169))))) (.join 18211 (.join 18191 (.join 18181 (.one 18181) (.one 18191)) (.join 18199 (.one 18199) (.one 18211))) (.join 18223 (.join 18217 (.one 18217) (.one 18223)) (.join 18229 (.one 18229) (.join 18233 (.one 18233) (.one 18251))))))))
private def divsRRRL : Fork := .join 17579 divsRRRLL divsRRRLR
private def divsRRRRL : Fork := (.join 18583 (.join 18401 (.join 18311 (.join 18287 (.join 18257 (.join 18253 (.one 18253) (.one 18257)) (.join 18269 (.one 18269) (.one 18287))) (.join 18301 (.join 18289 (.one 18289) (.one 18301)) (.join 18307 (.one 18307) (.one 18311)))) (.join 18353 (.join 18329 (.join 18313 (.one 18313) (.one 18329)) (.join 18341 (.one 18341) (.one 18353))) (.join 18371 (.join 18367 (.one 18367) (.one 18371)) (.join 18379 (.one 18379) (.join 18397 (.one 18397) (.one 18401)))))) (.join 18481 (.join 18439 (.join 18427 (.join 18413 (.one 18413) (.one 18427)) (.join 18433 (.one 18433) (.one 18439))) (.join 18451 (.join 18443 (.one 18443) (.one 18451)) (.join 18457 (.one 18457) (.join 18461 (.one 18461) (.one 18481))))) (.join 18521 (.join 18503 (.join 18493 (.one 18493) (.one 18503)) (.join 18517 (.one 18517) (.one 18521))) (.join 18539 (.join 18523 (.one 18523) (.one 18539)) (.join 18541 (.one 18541) (.join 18553 (.one 18553) (.one 18583))))))) (.join 18787 (.join 18691 (.join 18637 (.join 18593 (.join 18587 (.one 18587) (.one 18593)) (.join 18617 (.one 18617) (.one 18637))) (.join 18671 (.join 18661 (.one 18661) (.one 18671)) (.join 18679 (.one 18679) (.one 18691)))) (.join 18731 (.join 18713 (.join 18701 (.one 18701) (.one 18713)) (.join 18719 (.one 18719) (.one 18731))) (.join 18749 (.join 18743 (.one 18743) (.one 18749)) (.join 18757 (.one 18757) (.join 18773 (.one 18773) (.one 18787)))))) (.join 18913 (.join 18839 (.join 18797 (.join 18793 (.one 18793) (.one 18797)) (.join 18803 (.one 18803) (.one 18839))) (.join 18869 (.join 18859 (.one 18859) (.one 18869)) (.join 18899 (.one 18899) (.join 18911 (.one 18911) (.one 18913))))) (.join 18959 (.join 18919 (.join 18917 (.one 18917) (.one 18919)) (.join 18947 (.one 18947) (.one 18959))) (.join 18979 (.join 18973 (.one 18973) (.one 18979)) (.join 19001 (.one 19001) (.join 19009 (.one 19009) (.one 19013))))))))
private def divsRRRRR : Fork := (.join 19391 (.join 19211 (.join 19087 (.join 19069 (.join 19037 (.join 19031 (.one 19031) (.one 19037)) (.join 19051 (.one 19051) (.one 19069))) (.join 19079 (.join 19073 (.one 19073) (.one 19079)) (.join 19081 (.one 19081) (.one 19087)))) (.join 19157 (.join 19139 (.join 19121 (.one 19121) (.one 19139)) (.join 19141 (.one 19141) (.one 19157))) (.join 19181 (.join 19163 (.one 19163) (.one 19181)) (.join 19183 (.one 19183) (.join 19207 (.one 19207) (.one 19211)))))) (.join 19289 (.join 19237 (.join 19219 (.join 19213 (.one 19213) (.one 19219)) (.join 19231 (.one 19231) (.one 19237))) (.join 19259 (.join 19249 (.one 19249) (.one 19259)) (.join 19267 (.one 19267) (.join 19273 (.one 19273) (.one 19289))))) (.join 19333 (.join 19309 (.join 19301 (.one 19301) (.one 19309)) (.join 19319 (.one 19319) (.one 19333))) (.join 19379 (.join 19373 (.one 19373) (.one 19379)) (.join 19381 (.one 19381) (.join 19387 (.one 19387) (.one 19391))))))) (.join 19501 (.join 19441 (.join 19423 (.join 19417 (.join 19403 (.one 19403) (.one 19417)) (.join 19421 (.one 19421) (.one 19423))) (.join 19429 (.join 19427 (.one 19427) (.one 19429)) (.join 19433 (.one 19433) (.one 19441)))) (.join 19469 (.join 19457 (.join 19447 (.one 19447) (.one 19457)) (.join 19463 (.one 19463) (.one 19469))) (.join 19477 (.join 19471 (.one 19471) (.one 19477)) (.join 19483 (.one 19483) (.join 19489 (.one 19489) (.one 19501)))))) (.join 19583 (.join 19543 (.join 19531 (.join 19507 (.one 19507) (.one 19531)) (.join 19541 (.one 19541) (.one 19543))) (.join 19559 (.join 19553 (.one 19553) (.one 19559)) (.join 19571 (.one 19571) (.join 19577 (.one 19577) (.one 19583))))) (.join 19661 (.join 19603 (.join 19597 (.one 19597) (.one 19603)) (.join 19609 (.one 19609) (.one 19661))) (.join 19687 (.join 19681 (.one 19681) (.one 19687)) (.join 19697 (.one 19697) (.join 19699 (.one 19699) (.one 19709))))))))
private def divsRRRR : Fork := .join 19013 divsRRRRL divsRRRRR
private def divsRRR : Fork := .join 18251 divsRRRL divsRRRR
private def divsRR : Fork := .join 16927 divsRRL divsRRR
private def divsR : Fork := .join 14243 divsRL divsRR
private def divs : Fork := .join 8971 divsL divsR
private def movesL : Fork := (.join 346 (.join 158 (.join 85 (.join 62 (.join 42 (.join 30 (.one 30) (.one 42)) (.join 50 (.one 50) (.one 62))) (.join 72 (.join 65 (.one 65) (.one 72)) (.join 73 (.one 73) (.one 85)))) (.join 121 (.join 99 (.join 91 (.one 91) (.one 99)) (.join 111 (.one 111) (.one 121))) (.join 145 (.join 138 (.one 138) (.one 145)) (.join 146 (.one 146) (.one 158))))) (.join 229 (.join 194 (.join 180 (.join 168 (.one 168) (.one 180)) (.join 188 (.one 188) (.one 194))) (.join 208 (.join 200 (.one 200) (.one 208)) (.join 220 (.one 220) (.one 229)))) (.join 303 (.join 237 (.join 230 (.one 230) (.one 237)) (.join 249 (.one 249) (.one 303))) (.join 338 (.join 337 (.one 337) (.one 338)) (.join 344 (.one 344) (.join 345 (.one 345) (.one 346))))))) (.join 1233 (.join 501 (.join 440 (.join 358 (.join 357 (.one 357) (.one 358)) (.join 393 (.one 393) (.one 440))) (.join 460 (.join 452 (.one 452) (.one 460)) (.join 472 (.one 472) (.one 501)))) (.join 610 (.join 509 (.join 502 (.one 502) (.one 509)) (.join 521 (.one 521) (.one 610))) (.join 630 (.join 618 (.one 618) (.one 630)) (.join 1225 (.one 1225) (.join 1232 (.one 1232) (.one 1233)))))) (.join 1390 (.join 1340 (.join 1281 (.join 1245 (.one 1245) (.one 1281)) (.join 1328 (.one 1328) (.one 1340))) (.join 1360 (.join 1348 (.one 1348) (.one 1360)) (.join 1389 (.one 1389) (.one 1390)))) (.join 1506 (.join 1409 (.join 1397 (.one 1397) (.one 1409)) (.join 1498 (.one 1498) (.one 1506))) (.join 1579 (.join 1518 (.one 1518) (.one 1579)) (.join 1586 (.one 1586) (.join 1587 (.one 1587) (.one 1599))))))))
private def movesR : Fork := (.join 8427 (.join 1942 (.join 1690 (.join 1635 (.join 1621 (.join 1609 (.one 1609) (.one 1621)) (.join 1629 (.one 1629) (.one 1635))) (.join 1670 (.join 1641 (.one 1641) (.one 1670)) (.join 1678 (.one 1678) (.one 1690)))) (.join 1799 (.join 1779 (.join 1744 (.one 1744) (.one 1779)) (.join 1787 (.one 1787) (.one 1799))) (.join 1893 (.join 1881 (.one 1881) (.one 1893)) (.join 1901 (.one 1901) (.join 1913 (.one 1913) (.one 1942)))))) (.join 2789 (.join 2059 (.join 1962 (.join 1950 (.one 1950) (.one 1962)) (.join 2051 (.one 2051) (.one 2059))) (.join 2769 (.join 2071 (.one 2071) (.one 2769)) (.join 2781 (.one 2781) (.one 2789)))) (.join 2850 (.join 2830 (.join 2801 (.one 2801) (.one 2830)) (.join 2838 (.one 2838) (.one 2850))) (.join 2947 (.join 2939 (.one 2939) (.one 2947)) (.join 2959 (.one 2959) (.join 8420 (.one 8420) (.one 8427))))))) (.join 8742 (.join 8511 (.join 8462 (.join 8440 (.join 8428 (.one 8428) (.one 8440)) (.join 8450 (.one 8450) (.one 8462))) (.join 8476 (.join 8470 (.one 8470) (.one 8476)) (.join 8482 (.one 8482) (.one 8511)))) (.join 8620 (.join 8531 (.join 8519 (.one 8519) (.one 8531)) (.join 8585 (.one 8585) (.one 8620))) (.join 8640 (.join 8628 (.one 8628) (.one 8640)) (.join 8722 (.one 8722) (.join 8734 (.one 8734) (.one 8742)))))) (.join 9610 (.join 8803 (.join 8783 (.join 8754 (.one 8754) (.one 8783)) (.join 8791 (.one 8791) (.one 8803))) (.join 8900 (.join 8892 (.one 8892) (.one 8900)) (.join 8912 (.one 8912) (.one 9610)))) (.join 9671 (.join 9630 (.join 9622 (.one 9622) (.one 9630)) (.join 9642 (.one 9642) (.one 9671))) (.join 9691 (.join 9679 (.one 9679) (.one 9691)) (.join 9780 (.one 9780) (.join 9788 (.one 9788) (.one 9800))))))))
private def moves : Fork := .join 1599 movesL movesR
private def stride : Nat := 189639
private def width : Nat := stride + 9800
/- The geometric quotient has a one at each multiple of p below p*k. -/
private def pattern (p k : Nat) : Nat :=
  ((1 <<< (p*k))-1) / ((1 <<< p)-1)

private theorem pattern_spec (p k i : Nat) (hp : 0 < p) :
    (pattern p k).testBit i = true ↔ i < p*k ∧ p ∣ i := by
  have bp : 1 < (2:Nat)^p := Nat.one_lt_two_pow (by omega)
  induction k generalizing i with
  | zero => simp [pattern]
  | succ k ih =>
    let h := (2:Nat)^(p*k)
    let q := (2:Nat)^p
    have hpos : 0 < h := Nat.two_pow_pos _
    have qpos : 1 < q := bp
    have difference : h*q-1 = (h-1)+(q-1)*h := by
      have hq : q-1+1 = q := by omega
      have hz := congrArg (fun n => n*h) hq
      simp only [Nat.add_mul, one_mul] at hz
      rw [Nat.mul_comm]
      omega
    have increment : pattern p (k+1) = pattern p k + h := by
      simp only [pattern, Nat.shiftLeft_eq, one_mul, Nat.mul_add, mul_one, pow_add]
      change (h*q-1)/(q-1) = (h-1)/(q-1)+h
      rw [difference, Nat.add_mul_div_left _ _ (by omega)]
    have small : pattern p k < 2^(p*k) := by
      simp only [pattern, Nat.shiftLeft_eq, one_mul]
      exact (Nat.div_le_self _ _).trans_lt (by omega)
    rw [increment, ← Nat.or_two_pow_eq_add_of_lt small]
    simp only [Nat.testBit_or, Bool.or_eq_true, ih,
      Nat.testBit_two_pow, decide_eq_true_eq, Nat.mul_succ]
    constructor
    · rintro (⟨hlt,hd⟩ | rfl)
      · exact ⟨by omega, hd⟩
      · exact ⟨by omega, dvd_mul_right _ _⟩
    · rintro ⟨hi, hd⟩
      by_cases low : i < p*k
      · exact Or.inl ⟨low,hd⟩
      · right
        have ds := Nat.dvd_sub hd (dvd_mul_right p k)
        by_contra hn
        have big := Nat.le_of_dvd (by omega : 0 < i-p*k) ds
        omega

private def twice (v len : Nat) : Nat := v ||| (v <<< len)

private theorem twice_pattern (p k : Nat) (hp : 0 < p) :
    twice (pattern p k) (p*k) = pattern p (2*k) := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  simp only [twice, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, pattern_spec p _ _ hp]
  have d : p ∣ p*k := dvd_mul_right _ _
  have eq : p*(2*k) = p*k+p*k := by ring
  rw [eq]
  by_cases lo : i < p*k
  · simp [lo, show ¬ p*k ≤ i by omega, show i < p*k+p*k by omega]
  · have le : p*k ≤ i := by omega
    simp [lo, le, Nat.dvd_sub_iff_left le d, show i-p*k < p*k ↔ i < p*k+p*k by omega]

private def periodMask (p : Nat) : Nat :=
  let k := (width+p)/(4*p)+1
  let len := p*k
  twice (twice (pattern p k) len) (2*len)

private theorem period_spec (p i : Nat) (hp : 0 < p) (h : i < width+p) :
    (periodMask p).testBit i = true ↔ p ∣ i := by
  let k := (width+p)/(4*p)+1
  have room : width+p < k*(4*p) :=
    (Nat.div_lt_iff_lt_mul (by omega : 0 < 4*p)).mp (Nat.lt_succ_self _)
  have hi : i < p*(2*(2*k)) := by
    rw [show p*(2*(2*k)) = k*(4*p) by ring]
    omega
  change (twice (twice (pattern p k) (p*k)) (2*(p*k))).testBit i = true ↔ _
  rw [twice_pattern p k hp, show 2*(p*k) = p*(2*k) by ring, twice_pattern p (2*k) hp,
    pattern_spec p _ _ hp, and_iff_right hi]
private def multiples (start p : Nat) : Nat :=
  periodMask p >>> ((start + (p+1)/2) % p)
/- Bit i is set when 2*(start+i)+1 survives all eligible prime divisors. -/
private def primeMask (start : Nat) : Nat :=
  let mask := (1 <<< width) - 1
  mask ^^^ (mask &&& upBits (multiples start) (Nat.sqrt (2*(start+width)+1)) divs)
/- The first 9800 odd positions supply predecessors for shifts as large as 19600. -/
private def goodBlock (b : Nat) : Bool :=
  let start := 13826 + stride * b
  let mask := primeMask start
  let maskEnd := (1 <<< min width (194213429-start)) - 1
  let targets := (mask &&& maskEnd) >>> 9800
  let hits := bits (fun m => mask <<< m) moves >>> 9800
  targets &&& hits == targets

private theorem multiple_spec (start p i : Nat) (odd : Odd p) (hp : 2 < p) (hi : i < width) :
    (multiples start p).testBit i = true ↔ p ∣ 2*(start+i)+1 := by
  let a := start + (p+1)/2
  have small := Nat.mod_lt a (by omega : 0 < p)
  have align : a%p+i ≡ a+i [MOD p] := (Nat.mod_modEq _ _).add_right i
  obtain ⟨v, hv⟩ := odd
  have doubled : 2*(a+i) = (2*(start+i)+1)+p := by dsimp [a]; omega
  change (periodMask p >>> (a%p)).testBit i = true ↔ _
  rw [Nat.testBit_shiftRight, period_spec p _ (by omega) (by omega)]
  have divEq : p ∣ a%p+i ↔ p ∣ a+i := by
    rw [← Nat.modEq_zero_iff_dvd, ← Nat.modEq_zero_iff_dvd]
    exact ⟨fun h => align.symm.trans h, fun h => align.trans h⟩
  rw [divEq]
  have cop : p.Coprime 2 := Nat.coprime_two_right.mpr ⟨v, hv⟩
  have hmul : p ∣ 2*(a+i) ↔ p ∣ a+i :=
    ⟨cop.dvd_of_dvd_mul_left, fun h => dvd_mul_of_dvd_right h _⟩
  rw [← hmul, doubled, Nat.dvd_add_left (dvd_refl p)]

private def factorOK (p : Nat) : Bool := decide (p%2 = 1 ∧ 2 < p ∧ p < 19710)

private theorem factors_good : every factorOK divs = true := by decide +kernel

private def smallFactors : Fork := (.join 70 (.join 35 (.join 18 (.join 9 (.join 5 (.join 3 (.join 2 (.one 2) (.one 3)) (.join 4 (.one 4) (.one 5))) (.join 7 (.join 6 (.one 6) (.one 7)) (.join 8 (.one 8) (.one 9)))) (.join 13 (.join 11 (.join 10 (.one 10) (.one 11)) (.join 12 (.one 12) (.one 13))) (.join 15 (.join 14 (.one 14) (.one 15)) (.join 16 (.one 16) (.join 17 (.one 17) (.one 18)))))) (.join 26 (.join 22 (.join 20 (.join 19 (.one 19) (.one 20)) (.join 21 (.one 21) (.one 22))) (.join 24 (.join 23 (.one 23) (.one 24)) (.join 25 (.one 25) (.one 26)))) (.join 30 (.join 28 (.join 27 (.one 27) (.one 28)) (.join 29 (.one 29) (.one 30))) (.join 32 (.join 31 (.one 31) (.one 32)) (.join 33 (.one 33) (.join 34 (.one 34) (.one 35))))))) (.join 52 (.join 43 (.join 39 (.join 37 (.join 36 (.one 36) (.one 37)) (.join 38 (.one 38) (.one 39))) (.join 41 (.join 40 (.one 40) (.one 41)) (.join 42 (.one 42) (.one 43)))) (.join 47 (.join 45 (.join 44 (.one 44) (.one 45)) (.join 46 (.one 46) (.one 47))) (.join 49 (.join 48 (.one 48) (.one 49)) (.join 50 (.one 50) (.join 51 (.one 51) (.one 52)))))) (.join 61 (.join 56 (.join 54 (.join 53 (.one 53) (.one 54)) (.join 55 (.one 55) (.one 56))) (.join 58 (.join 57 (.one 57) (.one 58)) (.join 59 (.one 59) (.join 60 (.one 60) (.one 61))))) (.join 65 (.join 63 (.join 62 (.one 62) (.one 63)) (.join 64 (.one 64) (.one 65))) (.join 67 (.join 66 (.one 66) (.one 67)) (.join 68 (.one 68) (.join 69 (.one 69) (.one 70)))))))) (.join 105 (.join 87 (.join 78 (.join 74 (.join 72 (.join 71 (.one 71) (.one 72)) (.join 73 (.one 73) (.one 74))) (.join 76 (.join 75 (.one 75) (.one 76)) (.join 77 (.one 77) (.one 78)))) (.join 82 (.join 80 (.join 79 (.one 79) (.one 80)) (.join 81 (.one 81) (.one 82))) (.join 84 (.join 83 (.one 83) (.one 84)) (.join 85 (.one 85) (.join 86 (.one 86) (.one 87)))))) (.join 96 (.join 91 (.join 89 (.join 88 (.one 88) (.one 89)) (.join 90 (.one 90) (.one 91))) (.join 93 (.join 92 (.one 92) (.one 93)) (.join 94 (.one 94) (.join 95 (.one 95) (.one 96))))) (.join 100 (.join 98 (.join 97 (.one 97) (.one 98)) (.join 99 (.one 99) (.one 100))) (.join 102 (.join 101 (.one 101) (.one 102)) (.join 103 (.one 103) (.join 104 (.one 104) (.one 105))))))) (.join 122 (.join 113 (.join 109 (.join 107 (.join 106 (.one 106) (.one 107)) (.join 108 (.one 108) (.one 109))) (.join 111 (.join 110 (.one 110) (.one 111)) (.join 112 (.one 112) (.one 113)))) (.join 117 (.join 115 (.join 114 (.one 114) (.one 115)) (.join 116 (.one 116) (.one 117))) (.join 119 (.join 118 (.one 118) (.one 119)) (.join 120 (.one 120) (.join 121 (.one 121) (.one 122)))))) (.join 131 (.join 126 (.join 124 (.join 123 (.one 123) (.one 124)) (.join 125 (.one 125) (.one 126))) (.join 128 (.join 127 (.one 127) (.one 128)) (.join 129 (.one 129) (.join 130 (.one 130) (.one 131))))) (.join 135 (.join 133 (.join 132 (.one 132) (.one 133)) (.join 134 (.one 134) (.one 135))) (.join 137 (.join 136 (.one 136) (.one 137)) (.join 138 (.one 138) (.join 139 (.one 139) (.one 140)))))))))

private def properMultiples (d : Nat) : Nat :=
  pattern d (19710/d+1) <<< (2*d)

private theorem factorCover :
    (2^19710-8 : Nat) &&& (bits (fun p => 1 <<< p) divs ||| bits properMultiples smallFactors)
      = 2^19710-8 := by decide +kernel

private theorem listed : every (fun p => located p divs) divs = true := by decide +kernel

private theorem smallGood : every (fun d => decide (2 ≤ d)) smallFactors = true := by decide +kernel

private theorem factors_complete (p : Nat) (low : 2 < p) (up : p < 19710) (hp : p.Prime) :
    located p divs = true := by
  have h := congrArg (fun n : Nat => n.testBit p) factorCover
  have maskEq : (2^19710-8 : Nat) = (2^19707-1) <<< 3 := by decide +kernel
  have bit : (2^19710-8 : Nat).testBit p = true := by
    rw [maskEq, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one]
    simp [show 3 ≤ p by omega, show p-3 < 19707 by omega]
  simp only [Nat.testBit_and, Nat.testBit_or, bit, Bool.true_and, Bool.or_eq_true] at h
  rcases h with loc|comp
  · obtain ⟨d, hd, eq⟩ := bits_extract divs listed loc
    simp only [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, decide_eq_true_eq] at eq
    exact eq ▸ hd
  · obtain ⟨d, hd, hit⟩ := bits_extract smallFactors smallGood comp
    have bound : 2 ≤ d := of_decide_eq_true hd
    simp only [properMultiples, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
      pattern_spec d _ _ (by omega : 0 < d)] at hit
    have dd : d ∣ 2*d := dvd_mul_left _ _
    have dp : d ∣ p := (Nat.dvd_sub_iff_left hit.1 dd).mp hit.2.2
    rcases hp.eq_one_or_self_of_dvd d dp with h|h <;> omega

private theorem mask_prime (start i : Nat) (hs : 13826 ≤ start) (hi : i < width)
    (upper : 2*(start+i)+1 < 388426859) :
    (primeMask start).testBit i = true ↔ (2*(start+i)+1).Prime := by
  let n := 2*(start+i)+1
  let lim := Nat.sqrt (2*(start+width)+1)
  let c := upBits (multiples start) lim divs
  have ones : ((1 <<< width)-1 : Nat).testBit i = true := by
    simp [Nat.shiftLeft_eq, hi]
  change (((1 <<< width)-1) ^^^ (((1 <<< width)-1) &&& c)).testBit i = true ↔ n.Prime
  rw [Nat.testBit_xor, Nat.testBit_and, ones]
  simp only [Bool.true_and, Bool.true_bne, Bool.not_eq_true']
  constructor
  · intro clean
    by_contra hn
    have pos : 0 < n := by dsimp [n]; omega
    have hfac := Nat.minFac_prime (by dsimp [n]; omega : n ≠ 1)
    have sq := Nat.minFac_sq_le_self pos hn
    have two : n.minFac ≠ 2 := by
      intro he
      have hd := Nat.minFac_dvd n
      rw [he] at hd
      dsimp [n] at hd
      omega
    have big := hfac.two_le
    have bound : n.minFac < 19710 := by
      by_contra! h
      have h' := Nat.pow_le_pow_left h 2
      have un : n < 388426859 := upper
      omega
    have hlim : n.minFac ≤ lim := Nat.le_sqrt'.mpr (sq.trans (by dsimp [n]; omega))
    have found := factors_complete n.minFac (by omega) bound hfac
    have hit := up_found divs found hlim
      ((multiple_spec start _ i (hfac.odd_of_ne_two two) (by omega) hi).mpr (Nat.minFac_dvd n))
    exact Bool.noConfusion (clean.symm.trans hit)
  · intro hn
    by_contra! dirty
    obtain ⟨p, hp, bit⟩ := up_extract divs factors_good (show c.testBit i = true by simpa using dirty)
    obtain ⟨pp, lp, up⟩ : p%2 = 1 ∧ 2 < p ∧ p < 19710 := of_decide_eq_true hp
    have dvd := (multiple_spec start p i (Nat.odd_iff.mpr pp) lp hi).mp bit
    have ne := hn.eq_one_or_self_of_dvd p dvd
    dsimp [n] at ne
    omega

private def encoding : Nat → Nat
  | 30 => 0
  | 42 => 5
  | 50 => 6
  | 62 => 7
  | 65 => 17
  | 72 => 20
  | 73 => 18
  | 85 => 19
  | 91 => 9
  | 99 => 10
  | 111 => 11
  | 121 => 24
  | 138 => 65
  | 145 => 68
  | 146 => 66
  | 158 => 67
  | 168 => 80
  | 180 => 85
  | 188 => 86
  | 194 => 72
  | 200 => 87
  | 208 => 14
  | 220 => 15
  | 229 => 89
  | 230 => 28
  | 237 => 90
  | 249 => 91
  | 303 => 76
  | 337 => 33
  | 338 => 93
  | 344 => 36
  | 345 => 34
  | 346 => 94
  | 357 => 35
  | 358 => 95
  | 393 => 40
  | 440 => 96
  | 452 => 101
  | 460 => 102
  | 472 => 103
  | 501 => 105
  | 502 => 44
  | 509 => 106
  | 521 => 107
  | 610 => 109
  | 618 => 110
  | 630 => 111
  | 1225 => 49
  | 1232 => 52
  | 1233 => 50
  | 1245 => 51
  | 1281 => 56
  | 1328 => 112
  | 1340 => 117
  | 1348 => 118
  | 1360 => 119
  | 1389 => 121
  | 1390 => 60
  | 1397 => 122
  | 1409 => 123
  | 1498 => 125
  | 1506 => 126
  | 1518 => 127
  | 1579 => 129
  | 1586 => 132
  | 1587 => 130
  | 1599 => 131
  | 1609 => 144
  | 1621 => 149
  | 1629 => 150
  | 1635 => 136
  | 1641 => 151
  | 1670 => 153
  | 1678 => 154
  | 1690 => 155
  | 1744 => 140
  | 1779 => 157
  | 1787 => 158
  | 1799 => 159
  | 1881 => 160
  | 1893 => 165
  | 1901 => 166
  | 1913 => 167
  | 1942 => 169
  | 1950 => 170
  | 1962 => 171
  | 2051 => 173
  | 2059 => 174
  | 2071 => 175
  | 2769 => 176
  | 2781 => 181
  | 2789 => 182
  | 2801 => 183
  | 2830 => 185
  | 2838 => 186
  | 2850 => 187
  | 2939 => 189
  | 2947 => 190
  | 2959 => 191
  | 8420 => 193
  | 8427 => 196
  | 8428 => 194
  | 8440 => 195
  | 8450 => 208
  | 8462 => 213
  | 8470 => 214
  | 8476 => 200
  | 8482 => 215
  | 8511 => 217
  | 8519 => 218
  | 8531 => 219
  | 8585 => 204
  | 8620 => 221
  | 8628 => 222
  | 8640 => 223
  | 8722 => 224
  | 8734 => 229
  | 8742 => 230
  | 8754 => 231
  | 8783 => 233
  | 8791 => 234
  | 8803 => 235
  | 8892 => 237
  | 8900 => 238
  | 8912 => 239
  | 9610 => 240
  | 9622 => 245
  | 9630 => 246
  | 9642 => 247
  | 9671 => 249
  | 9679 => 250
  | 9691 => 251
  | 9780 => 253
  | 9788 => 254
  | 9800 => 255
  | _ => 0

private def base (d : Nat) : Nat := match d%4 with
  | 0 => 2
  | 1 => 3
  | 2 => 5
  | _ => 7

private theorem base_good (d : Nat) : (base d).Prime ∧ base d ≤ 7 := by
  unfold base
  split <;> decide

private def isMove (m : Nat) : Bool :=
  let e := encoding m
  base e ^ 2 + base (e/4) ^ 3 + base (e/16) ^ 4 + base (e/64) ^ 5 == 2*m

private theorem moves_good : every isMove moves = true := by decide +kernel

private theorem useBlock (b t : Nat) (ht : t.Prime) (odd : t = 2*(t/2)+1)
    (lo : 13826 + stride*b + 9800 ≤ t/2) (hi : t/2 < 13826 + stride*b + width)
    (upper : t < 388426859) (check : goodBlock b = true) :
    ∃ s c f g : Nat, s.Prime ∧ c.Prime ∧ f.Prime ∧ g.Prime ∧
      max (max s c) (max f g) ≤ 7 ∧ (t-(s^2+c^3+f^4+g^5)).Prime := by
  let start := 13826 + stride*b
  let i := t/2-start
  let mask := primeMask start
  have hs : 13826 ≤ start := by dsimp [start]; omega
  change start+9800 ≤ t/2 at lo
  change t/2 < start+width at hi
  have il : 9800 ≤ i := by dsimp [i]; omega
  have iu : i < width := by dsimp [i]; omega
  have val : 2*(start+i)+1 = t := by dsimp [i]; omega
  have clean : mask.testBit i = true := (mask_prime start i hs iu (by omega)).mpr (val.symm ▸ ht)
  let e := min width (194213429-start)
  have ie : i < e := by dsimp [e,i]; omega
  have maskEnd : ((1 <<< e)-1 : Nat).testBit i = true := by simp [Nat.shiftLeft_eq, ie]
  change (((mask &&& ((1 <<< e)-1)) >>> 9800) &&&
    (bits (fun m => mask <<< m) moves >>> 9800) == (mask &&& ((1 <<< e)-1)) >>> 9800) = true at check
  have h := congrArg (fun n : Nat => n.testBit (i-9800)) (eq_of_beq check)
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, show 9800+(i-9800) = i by omega,
    clean, maskEnd, Bool.true_and] at h
  obtain ⟨m, valid, hit⟩ := bits_extract moves moves_good h
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hit
  have hval : 2*(start+(i-m))+1 = t-2*m := by omega
  have prime := (mask_prime start (i-m) hs (by omega) (by omega)).mp hit.2
  let k := encoding m
  have shift : base k ^ 2 + base (k/4) ^ 3 + base (k/16) ^ 4 + base (k/64) ^ 5 = 2*m :=
    eq_of_beq valid
  exact ⟨base k, base (k/4), base (k/16), base (k/64), (base_good _).1, (base_good _).1,
    (base_good _).1, (base_good _).1, max_le (max_le (base_good _).2 (base_good _).2)
      (max_le (base_good _).2 (base_good _).2), by rwa [shift, ← hval]⟩
private def Checked (s length : Nat) : Prop :=
  ∀ i : Nat, i < length → goodBlock (s+i) = true

private theorem combine (s len : Nat) (l : Checked s len) (r : Checked (s+len) len) :
    Checked s (2*len) := by
  intro i hi
  by_cases h : i < len
  · exact l i h
  · simpa only [show s+len+(i-len) = s+i by omega] using r (i-len) (by omega)

private theorem finiteChecked {s len : Nat} (h : ∀ i : Fin len, goodBlock (s+i.val) = true) :
    Checked s len := fun i hi => h ⟨i,hi⟩

private def batch0 : PLift (Checked 0 32) := ⟨by
  all_goals apply combine _ 16
  all_goals apply combine _ 8
  all_goals apply combine _ 4
  all_goals apply combine _ 2
  all_goals apply finiteChecked
  all_goals decide +kernel⟩

private def batch32 : PLift (Checked 32 32) := ⟨by
  all_goals apply combine _ 16
  all_goals apply combine _ 8
  all_goals apply combine _ 4
  all_goals apply combine _ 2
  all_goals apply finiteChecked
  all_goals decide +kernel⟩

private def batch64 : PLift (Checked 64 32) := ⟨by
  all_goals apply combine _ 16
  all_goals apply combine _ 8
  all_goals apply combine _ 4
  all_goals apply combine _ 2
  all_goals apply finiteChecked
  all_goals decide +kernel⟩

private def batch96 : PLift (Checked 96 32) := ⟨by
  all_goals apply combine _ 16
  all_goals apply combine _ 8
  all_goals apply combine _ 4
  all_goals apply combine _ 2
  all_goals apply finiteChecked
  all_goals decide +kernel⟩

private def batch128 : PLift (Checked 128 32) := ⟨by
  all_goals apply combine _ 16
  all_goals apply combine _ 8
  all_goals apply combine _ 4
  all_goals apply combine _ 2
  all_goals apply finiteChecked
  all_goals decide +kernel⟩

private def batch160 : PLift (Checked 160 32) := ⟨by
  all_goals apply combine _ 16
  all_goals apply combine _ 8
  all_goals apply combine _ 4
  all_goals apply combine _ 2
  all_goals apply finiteChecked
  all_goals decide +kernel⟩

private def batch192 : PLift (Checked 192 32) := ⟨by
  all_goals apply combine _ 16
  all_goals apply combine _ 8
  all_goals apply combine _ 4
  all_goals apply combine _ 2
  all_goals apply finiteChecked
  all_goals decide +kernel⟩

private def batch224 : PLift (Checked 224 32) := ⟨by
  all_goals apply combine _ 16
  all_goals apply combine _ 8
  all_goals apply combine _ 4
  all_goals apply combine _ 2
  all_goals apply finiteChecked
  all_goals decide +kernel⟩

private def batch256 : PLift (Checked 256 32) := ⟨by
  all_goals apply combine _ 16
  all_goals apply combine _ 8
  all_goals apply combine _ 4
  all_goals apply combine _ 2
  all_goals apply finiteChecked
  all_goals decide +kernel⟩

private def batch288 : PLift (Checked 288 32) := ⟨by
  all_goals apply combine _ 16
  all_goals apply combine _ 8
  all_goals apply combine _ 4
  all_goals apply combine _ 2
  all_goals apply finiteChecked
  all_goals decide +kernel⟩

private def batch320 : PLift (Checked 320 32) := ⟨by
  all_goals apply combine _ 16
  all_goals apply combine _ 8
  all_goals apply combine _ 4
  all_goals apply combine _ 2
  all_goals apply finiteChecked
  all_goals decide +kernel⟩

private def batch352 : PLift (Checked 352 32) := ⟨by
  all_goals apply combine _ 16
  all_goals apply combine _ 8
  all_goals apply combine _ 4
  all_goals apply combine _ 2
  all_goals apply finiteChecked
  all_goals decide +kernel⟩

private def batch384 : PLift (Checked 384 32) := ⟨by
  all_goals apply combine _ 16
  all_goals apply combine _ 8
  all_goals apply combine _ 4
  all_goals apply combine _ 2
  all_goals apply finiteChecked
  all_goals decide +kernel⟩

private def batch416 : PLift (Checked 416 32) := ⟨by
  all_goals apply combine _ 16
  all_goals apply combine _ 8
  all_goals apply combine _ 4
  all_goals apply combine _ 2
  all_goals apply finiteChecked
  all_goals decide +kernel⟩

private def batch448 : PLift (Checked 448 32) := ⟨by
  all_goals apply combine _ 16
  all_goals apply combine _ 8
  all_goals apply combine _ 4
  all_goals apply combine _ 2
  all_goals apply finiteChecked
  all_goals decide +kernel⟩

private def batch480 : PLift (Checked 480 32) := ⟨by
  all_goals apply combine _ 16
  all_goals apply combine _ 8
  all_goals apply combine _ 4
  all_goals apply combine _ 2
  all_goals apply finiteChecked
  all_goals decide +kernel⟩

private def batch512 : PLift (Checked 512 32) := ⟨by
  all_goals apply combine _ 16
  all_goals apply combine _ 8
  all_goals apply combine _ 4
  all_goals apply combine _ 2
  all_goals apply finiteChecked
  all_goals decide +kernel⟩

private def batch544 : PLift (Checked 544 32) := ⟨by
  all_goals apply combine _ 16
  all_goals apply combine _ 8
  all_goals apply combine _ 4
  all_goals apply combine _ 2
  all_goals apply finiteChecked
  all_goals decide +kernel⟩

private def batch576 : PLift (Checked 576 32) := ⟨by
  all_goals apply combine _ 16
  all_goals apply combine _ 8
  all_goals apply combine _ 4
  all_goals apply combine _ 2
  all_goals apply finiteChecked
  all_goals decide +kernel⟩

private def batch608 : PLift (Checked 608 32) := ⟨by
  all_goals apply combine _ 16
  all_goals apply combine _ 8
  all_goals apply combine _ 4
  all_goals apply combine _ 2
  all_goals apply finiteChecked
  all_goals decide +kernel⟩

private def batch640 : PLift (Checked 640 32) := ⟨by
  all_goals apply combine _ 16
  all_goals apply combine _ 8
  all_goals apply combine _ 4
  all_goals apply combine _ 2
  all_goals apply finiteChecked
  all_goals decide +kernel⟩

private def batch672 : PLift (Checked 672 32) := ⟨by
  all_goals apply combine _ 16
  all_goals apply combine _ 8
  all_goals apply combine _ 4
  all_goals apply combine _ 2
  all_goals apply finiteChecked
  all_goals decide +kernel⟩

private def batch704 : PLift (Checked 704 32) := ⟨by
  all_goals apply combine _ 16
  all_goals apply combine _ 8
  all_goals apply combine _ 4
  all_goals apply combine _ 2
  all_goals apply finiteChecked
  all_goals decide +kernel⟩

private def batch736 : PLift (Checked 736 32) := ⟨by
  all_goals apply combine _ 16
  all_goals apply combine _ 8
  all_goals apply combine _ 4
  all_goals apply combine _ 2
  all_goals apply finiteChecked
  all_goals decide +kernel⟩

private def batch768 : PLift (Checked 768 32) := ⟨by
  all_goals apply combine _ 16
  all_goals apply combine _ 8
  all_goals apply combine _ 4
  all_goals apply combine _ 2
  all_goals apply finiteChecked
  all_goals decide +kernel⟩

private def batch800 : PLift (Checked 800 32) := ⟨by
  all_goals apply combine _ 16
  all_goals apply combine _ 8
  all_goals apply combine _ 4
  all_goals apply combine _ 2
  all_goals apply finiteChecked
  all_goals decide +kernel⟩

private def batch832 : PLift (Checked 832 32) := ⟨by
  all_goals apply combine _ 16
  all_goals apply combine _ 8
  all_goals apply combine _ 4
  all_goals apply combine _ 2
  all_goals apply finiteChecked
  all_goals decide +kernel⟩

private def batch864 : PLift (Checked 864 32) := ⟨by
  all_goals apply combine _ 16
  all_goals apply combine _ 8
  all_goals apply combine _ 4
  all_goals apply combine _ 2
  all_goals apply finiteChecked
  all_goals decide +kernel⟩

private def batch896 : PLift (Checked 896 32) := ⟨by
  all_goals apply combine _ 16
  all_goals apply combine _ 8
  all_goals apply combine _ 4
  all_goals apply combine _ 2
  all_goals apply finiteChecked
  all_goals decide +kernel⟩

private def batch928 : PLift (Checked 928 32) := ⟨by
  all_goals apply combine _ 16
  all_goals apply combine _ 8
  all_goals apply combine _ 4
  all_goals apply combine _ 2
  all_goals apply finiteChecked
  all_goals decide +kernel⟩

private def batch960 : PLift (Checked 960 32) := ⟨by
  all_goals apply combine _ 16
  all_goals apply combine _ 8
  all_goals apply combine _ 4
  all_goals apply combine _ 2
  all_goals apply finiteChecked
  all_goals decide +kernel⟩

private def batch992 : PLift (Checked 992 32) := ⟨by
  all_goals apply combine _ 16
  all_goals apply combine _ 8
  all_goals apply combine _ 4
  all_goals apply combine _ 2
  all_goals apply finiteChecked
  all_goals decide +kernel⟩

private theorem coverage : Checked 0 1024 :=
  (combine 0 512 (combine 0 256 (combine 0 128 (combine 0 64 (combine 0 32 batch0.down batch32.down) (combine 64 32 batch64.down batch96.down)) (combine 128 64 (combine 128 32 batch128.down batch160.down) (combine 192 32 batch192.down batch224.down))) (combine 256 128 (combine 256 64 (combine 256 32 batch256.down batch288.down) (combine 320 32 batch320.down batch352.down)) (combine 384 64 (combine 384 32 batch384.down batch416.down) (combine 448 32 batch448.down batch480.down)))) (combine 512 256 (combine 512 128 (combine 512 64 (combine 512 32 batch512.down batch544.down) (combine 576 32 batch576.down batch608.down)) (combine 640 64 (combine 640 32 batch640.down batch672.down) (combine 704 32 batch704.down batch736.down))) (combine 768 128 (combine 768 64 (combine 768 32 batch768.down batch800.down) (combine 832 32 batch832.down batch864.down)) (combine 896 64 (combine 896 32 batch896.down batch928.down) (combine 960 32 batch960.down batch992.down)))))

theorem OMA.solution : OMA.R_mse_2490483_R1.H1 := by
  intro target prime lower upper
  obtain ⟨v, hv⟩ := prime.odd_of_ne_two (by omega)
  let b := (target/2-23626)/stride
  have range : b < 1024 := by dsimp [b,stride]; omega
  apply useBlock b target prime (by omega)
  · dsimp [b,stride]; omega
  · dsimp [b,stride,width]; omega
  · exact upper
  · simpa only [Nat.zero_add] using coverage b range
