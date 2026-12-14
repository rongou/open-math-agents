import OMAReductions.R_oeis_a109132_R1_H2_R2
import Mathlib

-- Step oeis-a109132.R1.H2.R2.H1: hypothesis H1 of reduction oeis-a109132.R1.H2.R2
-- Credit: @mjkang-estrella

/-!
Finite check for A109132 in the range `78 ≤ n ≤ 700`, ruling out
`(n ! + 1).Prime ∧ (n ! / 3 + 1).Prime` for each `n` by a proper-divisor
certificate on one side, or, when no small prime divisor was found on either
side, by a base-two Fermat witness on one side (modular exponentiation by
repeated squaring in radix eight, reflected to `Nat` modular power).
-/
namespace ChenRange700

-- Adapted from @kaleidoKurt, who credits MatriX- (PR 42675).
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8df6f28cd623aca72b421b19bb423a7ec48b3e2e/proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H2.R1.H1.lean#L6-L11 (via LTS Wiki)
def modPow (m a : Nat) : Nat → Nat → Nat
  | 0, _ => 1 % m
  | fuel+1, e =>
    if e=0 then 1 % m else
      let r := modPow m a fuel (e/8)
      (r^8*(a^(e%8))) % m
-- Adapted from @kaleidoKurt, who credits MatriX- (PR 42675).
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8df6f28cd623aca72b421b19bb423a7ec48b3e2e/proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H2.R1.H1.lean#L12-L18 (via LTS Wiki)
theorem modPow_lt (m a fuel e : Nat) (hm : 0 < m) :
    modPow m a fuel e < m := by
  cases fuel with
  | zero => exact Nat.mod_lt _ hm
  | succ fuel =>
    simp only [modPow]
    split <;> exact Nat.mod_lt _ hm
-- Adapted from @kaleidoKurt, who credits MatriX- (PR 42675).
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8df6f28cd623aca72b421b19bb423a7ec48b3e2e/proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H2.R1.H1.lean#L19-L40 (via LTS Wiki)
theorem modPow_modEq (m a fuel e : Nat) (he : e < 8^fuel) :
    modPow m a fuel e ≡ a^e [MOD m] := by
  induction fuel generalizing e with
  | zero =>
    have he0 : e=0 := by simpa using he
    simp [he0,modPow,Nat.ModEq]
  | succ fuel ih =>
    by_cases he0 : e=0
    · simp [he0,modPow,Nat.ModEq]
    · have hh : e/8 < 8^fuel := by rw [pow_succ] at he; omega
      let r := modPow m a fuel (e/8)
      have hr : r ≡ a^(e/8) [MOD m] := ih (e/8) hh
      simp only [modPow,if_neg he0]
      change (r^8*a^(e%8))%m ≡ a^e [MOD m]
      calc
        (r^8*a^(e%8))%m ≡ r^8*a^(e%8) [MOD m] := by simp [Nat.ModEq]
        _ ≡ (a^(e/8))^8*a^(e%8) [MOD m] :=
          (hr.pow 8).mul (Nat.ModEq.refl _)
        _ ≡ a^e [MOD m] := by
          rw [← pow_mul,← pow_add]
          have heq : e/8*8+e%8=e := by omega
          rw [heq]
-- Adapted from @kaleidoKurt, who credits MatriX- (PR 42675).
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8df6f28cd623aca72b421b19bb423a7ec48b3e2e/proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H2.R1.H1.lean#L41-L45 (via LTS Wiki)
theorem modPow_correct (m a fuel e : Nat) (hm : 0 < m) (he : e < 8^fuel) :
    modPow m a fuel e = a^e % m := by
  have h := modPow_modEq m a fuel e he
  change modPow m a fuel e % m = a^e % m at h
  rwa [Nat.mod_eq_of_lt (modPow_lt m a fuel e hm)] at h

theorem composite (v d : ℕ) (h : 1 < d ∧ d < v ∧ v % d = 0) : ¬ v.Prime := by
  intro hp
  rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero h.2.2) with h' | h' <;> omega

theorem fermat (v : ℕ) (h : 2 < v ∧ v - 1 < 8^1900 ∧ modPow v 2 1900 (v-1) ≠ 1) : ¬ v.Prime := by
  intro hp
  have hc : Nat.Coprime 2 v := (hp.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (by decide) h.1)).symm
  apply h.2.2
  rw [modPow_correct _ _ _ _ hp.pos h.2.1]
  have he : 2 ^ (v - 1) % v = 1 % v := Nat.ModEq.pow_card_sub_one_eq_one hp hc
  exact he.trans
    (show 1 % v = 1 from Nat.mod_eq_of_lt hp.one_lt)

/-- Each entry gives the denominator (1 or 3) and a proper factor.
A zero in the factor column requests the base-two Fermat test instead. -/
def check (n : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (k,d) :: rest =>
    let v := n.factorial / k + 1
    decide (k = 1 ∨ k = 3) &&
      (if d = 0 then decide (2 < v ∧ v - 1 < 8^1900 ∧ modPow v 2 1900 (v-1) ≠ 1)
       else decide (1 < d ∧ d < v ∧ v % d = 0)) &&
      check (n+1) rest

def Good (n : ℕ) := ¬ ((n.factorial + 1).Prime ∧ (n.factorial / 3 + 1).Prime)

theorem sound (n : ℕ) (xs : List (ℕ × ℕ)) (h : check n xs = true) :
    ∀ i, n ≤ i → i < n + xs.length → Good i := by
  induction xs generalizing n with
  | nil => simp only [List.length_nil]; intro i lo hi; omega
  | cons a xs ih =>
    obtain ⟨k,d⟩ := a
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
    intro i lo hi
    simp only [List.length_cons] at hi
    by_cases e : n = i
    · subst i
      have hn : ¬ (n.factorial / k + 1).Prime := by
        have ht := h.1.2
        split at ht
        · exact fermat _ (of_decide_eq_true ht)
        · exact composite _ d (of_decide_eq_true ht)
      intro hp
      rcases h.1.1 with rfl | rfl
      · rw [Nat.div_one] at hn
        exact hn hp.1
      · exact hn hp.2
    · exact ih (n+1) h.2 i (by omega) (by omega)

theorem block78 : ∀ n, 78 ≤ n → n < 114 → Good n :=
  sound 78 [
    (1, 79), (1, 7158703), (1, 672937), (1, 163), (1, 83), (1, 0),
    (3, 403957), (1, 383), (1, 109), (1, 4663), (1, 89), (1, 179),
    (3, 1571), (1, 317), (3, 253427), (1, 271), (1, 0), (1, 191),
    (1, 97), (1, 251), (1, 0), (1, 199), (1, 101), (1, 137),
    (1, 103), (1, 27437), (1, 436417), (1, 4639), (1, 107), (1, 517249),
    (1, 109), (1, 0), (1, 1907), (3, 173), (1, 113), (1, 227)] (by decide +kernel)

theorem block114 : ∀ n, 114 ≤ n → n < 150 → Good n :=
  sound 114 [
    (3, 97764259), (3, 1051), (3, 1753), (1, 0), (1, 46757), (1, 1188269),
    (1, 12149), (1, 214147), (1, 359), (1, 887), (1, 2671), (1, 28735807),
    (1, 127), (1, 3407), (1, 401), (1, 683), (1, 131), (1, 263),
    (1, 3049), (3, 373), (1, 34031), (1, 631), (1, 137), (1, 7321),
    (1, 139), (3, 234191), (1, 0), (1, 12373), (1, 5813), (1, 28949),
    (1, 227), (1, 1151), (1, 4219), (3, 211), (1, 149), (1, 130973)] (by decide +kernel)

theorem block150 : ∀ n, 150 ≤ n → n < 186 → Good n :=
  sound 150 [
    (1, 151), (1, 463), (1, 1302151), (1, 251), (3, 0), (1, 38488337),
    (1, 157), (3, 6037), (1, 2879), (1, 1847), (1, 10133), (1, 163517),
    (1, 163), (3, 271), (3, 19463), (1, 227), (1, 167), (1, 563),
    (3, 373), (1, 10411561), (3, 317), (1, 71479), (1, 173), (1, 347),
    (1, 2371), (3, 6899), (3, 10597), (1, 271), (1, 179), (1, 1477081),
    (1, 181), (1, 3271), (3, 337), (1, 367), (3, 571), (3, 1901)] (by decide +kernel)

theorem block186 : ∀ n, 186 ≤ n → n < 222 → Good n :=
  sound 186 [
    (1, 1661311), (3, 10610983), (1, 557), (1, 647), (1, 191), (1, 383),
    (1, 193), (1, 6121), (1, 12907), (1, 28109), (1, 197), (1, 4377799),
    (1, 199), (1, 967667), (1, 1553), (1, 45131), (3, 883), (1, 50647),
    (1, 192648077), (1, 29587), (3, 241), (1, 800663), (1, 1301), (1, 419),
    (1, 211), (1, 201589), (1, 0), (1, 94447), (3, 7673453), (1, 431),
    (1, 797), (1, 293), (3, 9491), (1, 3163), (1, 311), (1, 443)] (by decide +kernel)

theorem block222 : ∀ n, 222 ≤ n → n < 258 → Good n :=
  sound 222 [
    (1, 223), (3, 547), (3, 10093), (1, 257), (1, 227), (1, 401),
    (1, 229), (1, 613), (1, 389), (3, 6983), (1, 233), (1, 1156643),
    (1, 31433953), (1, 1031), (1, 2213), (1, 2591), (1, 239), (1, 479),
    (1, 241), (1, 3467), (1, 25801), (1, 307), (1, 991), (1, 491),
    (3, 16750439), (1, 293), (1, 967), (1, 20543), (1, 251), (1, 503),
    (1, 307), (1, 1201), (1, 1559), (3, 809), (1, 257), (1, 11503)] (by decide +kernel)

theorem block258 : ∀ n, 258 ≤ n → n < 294 → Good n :=
  sound 258 [
    (3, 4787), (1, 269), (3, 389), (1, 523), (1, 263), (1, 182341),
    (1, 797), (1, 0), (3, 7759), (1, 0), (1, 269), (1, 581411),
    (1, 271), (1, 599), (1, 618463), (3, 487), (1, 593), (1, 33479),
    (1, 277), (1, 2151031), (1, 607), (1, 0), (1, 281), (1, 563),
    (1, 283), (1, 5968481), (1, 0), (1, 571), (1, 54829), (1, 1877),
    (1, 1597), (3, 783193), (1, 467), (1, 609619), (1, 293), (1, 2153)] (by decide +kernel)

theorem block294 : ∀ n, 294 ≤ n → n < 330 → Good n :=
  sound 294 [
    (1, 661), (1, 2699), (1, 1907), (1, 383), (1, 1877), (1, 599),
    (1, 461), (1, 533921), (1, 134699), (1, 397), (1, 38113), (1, 2399),
    (1, 307), (3, 2423), (3, 6047), (1, 619), (1, 311), (1, 463),
    (1, 313), (1, 10631), (1, 887), (1, 631), (1, 317), (1, 8273),
    (1, 661), (1, 3209), (3, 613), (3, 10331), (1, 131519), (1, 34549),
    (1, 619), (1, 0), (3, 279949), (1, 599), (1, 1399), (1, 8297)] (by decide +kernel)

theorem block330 : ∀ n, 330 ≤ n → n < 366 → Good n :=
  sound 330 [
    (1, 331), (1, 829), (1, 0), (1, 3343), (1, 607), (1, 0),
    (1, 337), (3, 1801), (1, 7937), (1, 26863), (3, 6199), (1, 683),
    (1, 3313), (1, 379), (1, 11953), (1, 691), (1, 347), (1, 2157301),
    (1, 349), (1, 709), (1, 1229), (1, 1520341), (1, 353), (1, 4211),
    (1, 614773), (1, 131861), (1, 18379), (1, 4297), (1, 359), (1, 709),
    (1, 571), (1, 673), (1, 127529), (1, 727), (1, 10052681), (1, 0)] (by decide +kernel)

theorem block366 : ∀ n, 366 ≤ n → n < 402 → Good n :=
  sound 366 [
    (1, 367), (3, 51347), (1, 0), (1, 739), (1, 503), (1, 743),
    (1, 373), (1, 9001), (1, 21839), (1, 401), (3, 4201), (1, 569),
    (1, 379), (1, 18137489), (1, 12113), (1, 148961), (1, 383), (1, 613),
    (3, 6163), (1, 0), (1, 210361), (1, 3541), (1, 389), (1, 6702089),
    (1, 146019037), (1, 8863), (1, 32749), (1, 787), (1, 8337991), (1, 563),
    (1, 397), (1, 17579), (3, 18803), (3, 2243), (1, 401), (1, 65753309)] (by decide +kernel)

theorem block402 : ∀ n, 402 ≤ n → n < 438 → Good n :=
  sound 402 [
    (1, 2969), (3, 488573), (1, 2009713), (3, 7602773), (1, 46549), (1, 27530339),
    (1, 409), (1, 0), (1, 467), (1, 823), (3, 485137), (3, 3663469),
    (1, 0), (1, 0), (1, 418357), (1, 3637), (1, 419), (1, 839),
    (1, 421), (1, 9697), (1, 13499), (1, 3147797), (1, 12203), (3, 519539),
    (1, 577), (3, 3583), (1, 33616147), (3, 2399), (1, 431), (1, 863),
    (1, 433), (1, 3533), (1, 33049), (3, 370133), (3, 6733), (1, 20117)] (by decide +kernel)

theorem block438 : ∀ n, 438 ≤ n → n < 474 → Good n :=
  sound 438 [
    (1, 439), (1, 6337), (3, 183683), (3, 17027), (1, 443), (1, 887),
    (1, 673), (1, 4412059), (1, 38603), (1, 0), (1, 449), (3, 33311),
    (1, 727), (1, 34402763), (1, 0), (1, 56249), (1, 1831), (3, 119116267),
    (1, 457), (1, 647), (1, 571), (1, 2707), (1, 461), (1, 58761793),
    (1, 463), (1, 479), (3, 55207), (3, 3359), (1, 467), (1, 1609),
    (1, 169627), (3, 23509), (1, 1303), (3, 66579791), (1, 825413), (1, 947)] (by decide +kernel)

theorem block474 : ∀ n, 474 ≤ n → n < 510 → Good n :=
  sound 474 [
    (1, 3119), (1, 2444471), (1, 0), (3, 13799), (1, 479), (3, 16843231),
    (1, 1217), (1, 983), (3, 66797), (3, 1471), (3, 477881), (1, 11717),
    (1, 487), (3, 1291), (1, 1613), (3, 1531), (1, 491), (1, 718801),
    (1, 3449), (1, 0), (1, 55967), (1, 631), (1, 305423), (1, 829),
    (1, 499), (1, 1972423), (1, 2417), (1, 983), (1, 503), (3, 32789),
    (1, 21925663), (1, 6173), (1, 691), (3, 377521), (1, 509), (1, 1019)] (by decide +kernel)

theorem block510 : ∀ n, 510 ≤ n → n < 546 → Good n :=
  sound 510 [
    (3, 3319), (1, 3449), (1, 186019), (3, 1483), (1, 787), (1, 3373),
    (1, 0), (3, 59809), (3, 83443), (1, 49999), (1, 521), (1, 8237),
    (1, 523), (1, 161137), (1, 38167), (1, 1051), (1, 4027), (1, 3581),
    (1, 3769), (1, 64014073), (3, 3539), (1, 8011), (1, 132718051), (1, 2053),
    (1, 182929), (1, 2087), (1, 1699), (1, 76919), (3, 1217), (1, 1511),
    (1, 541), (1, 1105813), (1, 5791), (1, 1087), (3, 2304479), (1, 1091)] (by decide +kernel)

theorem block546 : ∀ n, 546 ≤ n → n < 582 → Good n :=
  sound 546 [
    (1, 547), (1, 19687), (1, 809), (3, 15887), (1, 3541), (3, 736273),
    (1, 0), (1, 683), (1, 6151), (1, 8699), (1, 557), (1, 11783729),
    (3, 8726323), (1, 287887), (1, 11801), (1, 1123), (1, 563), (1, 7443979),
    (3, 255473), (1, 115045727), (3, 661), (3, 677791), (1, 569), (1, 194933),
    (1, 571), (1, 1847), (1, 0), (1, 49363), (3, 1249), (1, 1151),
    (1, 577), (1, 15359), (3, 719), (1, 1187), (3, 4019), (3, 1627867)] (by decide +kernel)

theorem block582 : ∀ n, 582 ≤ n → n < 618 → Good n :=
  sound 582 [
    (1, 7523), (3, 2861), (3, 220687), (1, 12661877), (1, 587), (3, 54547),
    (3, 1279), (1, 23975437), (3, 1574197), (1, 9625579), (1, 593), (1, 1187),
    (1, 14007823), (1, 11485219), (1, 7043), (1, 2053), (1, 599), (1, 1871),
    (1, 601), (3, 5197), (1, 471073), (1, 11447), (1, 8419), (3, 1429),
    (1, 607), (1, 1187), (1, 2659), (1, 3286957), (3, 28297), (3, 3739),
    (1, 613), (1, 0), (1, 0), (1, 2357), (1, 617), (1, 1747)] (by decide +kernel)

theorem block618 : ∀ n, 618 ≤ n → n < 654 → Good n :=
  sound 618 [
    (1, 619), (1, 8263), (1, 45737), (1, 1933), (1, 857), (1, 0),
    (3, 118213), (1, 5381), (1, 11113), (1, 1663), (1, 14392243), (1, 6299),
    (1, 631), (3, 3329), (1, 7095967), (3, 12347), (1, 102259), (1, 70507),
    (1, 41887), (1, 2281), (1, 5471), (1, 42571), (1, 641), (1, 109367),
    (1, 643), (1, 661), (1, 919), (1, 1291), (1, 647), (1, 0),
    (1, 1425583), (3, 176333), (1, 46549), (3, 2251), (1, 653), (1, 1993)] (by decide +kernel)

theorem block654 : ∀ n, 654 ≤ n → n < 690 → Good n :=
  sound 654 [
    (1, 16561), (3, 27109), (1, 11617), (1, 5179), (1, 659), (1, 1319),
    (1, 661), (1, 2267), (1, 3253), (1, 148053019), (1, 41881181), (1, 116969),
    (1, 809), (1, 0), (1, 797), (1, 2221), (1, 0), (3, 5297),
    (1, 673), (1, 908741), (1, 996407), (1, 6007), (1, 677), (1, 180838193),
    (1, 2777), (1, 3701), (1, 19993), (1, 733), (1, 683), (1, 1367),
    (3, 39733), (1, 1042087), (3, 65647), (1, 1019), (1, 1451743), (3, 77543)] (by decide +kernel)

theorem block690 : ∀ n, 690 ≤ n → n < 701 → Good n :=
  sound 690 [
    (1, 691), (1, 881), (3, 82153), (3, 1667), (1, 0), (1, 2014591),
    (1, 0), (1, 0), (1, 1243939), (1, 0), (1, 701)] (by decide +kernel)

theorem result (n : ℕ) (lo : 78 ≤ n) (hi : n ≤ 700) : Good n := by
  have upper : n < 701 := Nat.lt_succ_of_le hi
  rcases lt_or_ge n 114 with h | lo
  · exact block78 n lo h
  rcases lt_or_ge n 150 with h | lo
  · exact block114 n lo h
  rcases lt_or_ge n 186 with h | lo
  · exact block150 n lo h
  rcases lt_or_ge n 222 with h | lo
  · exact block186 n lo h
  rcases lt_or_ge n 258 with h | lo
  · exact block222 n lo h
  rcases lt_or_ge n 294 with h | lo
  · exact block258 n lo h
  rcases lt_or_ge n 330 with h | lo
  · exact block294 n lo h
  rcases lt_or_ge n 366 with h | lo
  · exact block330 n lo h
  rcases lt_or_ge n 402 with h | lo
  · exact block366 n lo h
  rcases lt_or_ge n 438 with h | lo
  · exact block402 n lo h
  rcases lt_or_ge n 474 with h | lo
  · exact block438 n lo h
  rcases lt_or_ge n 510 with h | lo
  · exact block474 n lo h
  rcases lt_or_ge n 546 with h | lo
  · exact block510 n lo h
  rcases lt_or_ge n 582 with h | lo
  · exact block546 n lo h
  rcases lt_or_ge n 618 with h | lo
  · exact block582 n lo h
  rcases lt_or_ge n 654 with h | lo
  · exact block618 n lo h
  rcases lt_or_ge n 690 with h | lo
  · exact block654 n lo h
  exact block690 n lo upper

end ChenRange700

theorem OMA.solution : OMA.R_oeis_a109132_R1_H2_R2.H1 := by
  intro n lo hi
  exact ChenRange700.result n lo hi
