-- SPDX-License-Identifier: Apache-2.0
-- Uses the merged reduction by @fullorgasm,licensed under Apache-2.0.
import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R3
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.SplitIfs
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.Ring.GeomSum
namespace FastRanges
def force {α:Type} (n:Nat) (f:Nat → α):α :=
  match n with
  | 0 => f 0
  | Nat.succ k => f (Nat.succ k)
theorem force_eq {α:Type} (n:Nat) (f:Nat → α):force n f = f n:=by
  cases n <;> rfl
def allRange:Nat → (Nat → Bool) → Bool
  | 0,_ => true
  | n+1,f => Bool.and (allRange n f) (f n)
theorem allRange_true (n:Nat) (f:Nat → Bool) :
    allRange n f = true ↔ ∀ i < n,f i = true:=by
  induction n with
  | zero => simp [allRange]
  | succ n ih =>
    simp only [allRange,Bool.and_eq_true,ih]
    constructor
    · intro h i hi
      by_cases hin:i < n
      · exact h.1 i hin
      · have:i = n:=by omega
        simpa [this] using h.2
    · intro h
      exact ⟨fun i hi => h i (by omega),h n (by omega)⟩
theorem allRange_all_true {n:Nat} {f:Nat → Bool}
    (h:∀ b,f b = true):allRange n f = true :=
  (allRange_true n f).mpr (fun i _ => h i)
theorem single_range (lo hi t:Nat) (f:Nat → Bool)
    (h:∀ b,b ≠ t → f b = true) :
    (if lo ≤ t ∧ t ≤ hi then f t else true) =
      allRange (hi+1-lo) (fun i => f (lo+i)):=by
  apply Bool.eq_iff_iff.mpr
  rw [allRange_true]
  by_cases ht:lo ≤ t ∧ t ≤ hi
  · rw [if_pos ht]
    constructor
    · intro hf i hi'
      by_cases he:lo+i = t
      · simpa [he] using hf
      · exact h (lo+i) he
    · intro hf
      have hi':t-lo < hi+1-lo:=by omega
      have he:lo+(t-lo) = t:=by omega
      simpa only [he] using hf (t-lo) hi'
  · rw [if_neg ht]
    constructor
    · intro _ i hi'
      apply h
      omega
    · intro _
      rfl
theorem parity_range (lo hi par:Nat) (hp:par < 2) (f:Nat → Bool)
    (h:∀ b,b % 2 ≠ par → f b = true) :
    (let start:=if lo % 2 = par then lo else lo+1;
      allRange ((hi+2-start)/2) (fun i => f (start+2*i))) =
      allRange (hi+1-lo) (fun i => f (lo+i)):=by
  let start:=if lo % 2 = par then lo else lo+1
  change allRange ((hi+2-start)/2) (fun i => f (start+2*i)) = _
  have hs:lo ≤ start ∧ start ≤ lo+1 ∧ start % 2 = par:=by
    dsimp [start]
    split <;> omega
  apply Bool.eq_iff_iff.mpr
  rw [allRange_true,allRange_true]
  constructor
  · intro hf i hi'
    by_cases he:(lo+i) % 2 = par
    · have hbs:start ≤ lo+i:=by omega
      have hbe:start + 2*((lo+i-start)/2) = lo+i:=by omega
      have hbi:(lo+i-start)/2 < (hi+2-start)/2:=by omega
      simpa only [hbe] using hf ((lo+i-start)/2) hbi
    · exact h (lo+i) he
  · intro hf i hi'
    have hbound:start+2*i-lo < hi+1-lo:=by omega
    have he:lo+(start+2*i-lo) = start+2*i:=by omega
    simpa only [he] using hf (start+2*i-lo) hbound
def allPowers (pc m lo hi:Nat) (f:Nat → Bool):Bool :=
  cond (Nat.blt pc 2) true
    (cond (Bool.and (Nat.beq pc 2) (Bool.and (Nat.beq (Nat.mod m 2) 1)
      (Bool.not (Nat.beq (Nat.mod m 3) 0))))
      (cond (Bool.and (Nat.ble lo 2) (Nat.ble 2 hi)) (f 2) true)
      (cond (Nat.beq (Nat.mod m 3) 0)
        (allRange (Nat.sub (Nat.add hi 1) lo) fun i => f (Nat.add lo i))
        (force (cond (Nat.beq (Nat.mod m 3) 1) 1 0) fun par =>
         force (cond (Nat.beq (Nat.mod lo 2) par) lo (Nat.add lo 1)) fun start =>
         allRange (Nat.div (Nat.sub (Nat.add hi 2) start) 2) fun i =>
           f (Nat.add start (Nat.mul 2 i)))))
theorem allPowers_eq (pc m lo hi:Nat) (f:Nat → Bool)
    (hsmall:pc < 2 → ∀ b,f b = true)
    (hsingle:pc = 2 → m % 2 = 1 → m % 3 ≠ 0 → ∀ b,b ≠ 2 → f b = true)
    (hpar:m % 3 ≠ 0 → ∀ b,
      b % 2 ≠ (if m % 3 = 1 then 1 else 0) → f b = true) :
    allPowers pc m lo hi f = allRange (hi+1-lo) (fun i => f (lo+i)):=by
  simp only [allPowers,force_eq,Bool.cond_eq_ite,Nat.blt_eq,Nat.ble_eq,
    Nat.beq_eq,Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff,ne_eq]
  split
  · rename_i hp
    exact (allRange_all_true (fun i => hsmall hp (lo+i))).symm
  · split
    · rename_i hs
      exact single_range lo hi 2 f (hsingle hs.1 hs.2.1 hs.2.2)
    · split
      · rfl
      · rename_i hm
        apply parity_range lo hi _ (by split <;> omega) f (hpar hm)
end FastRanges
namespace CandidateRange
theorem charged_exponent_eq_two {m b:ℕ}
    (hm2:m % 2 = 1) (hm3:m % 3 ≠ 0)
    (hc:(2 ^ b * m - 1) % 3 = 2 ∨ (2 ^ b * m - 1) % 8 = 3) :
    b = 2:=by
  have hm:0 < m:=by omega
  have hp:0 < 2 ^ b * m:=Nat.mul_pos (by positivity) hm
  have he:(2 ^ b * m - 1) + 1 = 2 ^ b * m:=Nat.sub_add_cancel hp
  have hnd:¬ 3 ∣ 2 ^ b * m:=by
    intro hd
    rcases Nat.prime_three.dvd_mul.mp hd with h | h
    · have:=Nat.prime_three.dvd_of_dvd_pow h
      norm_num at this
    · exact hm3 (Nat.mod_eq_zero_of_dvd h)
  have h3:(2 ^ b * m - 1) % 3 ≠ 2:=by
    intro h
    apply hnd
    apply Nat.dvd_of_mod_eq_zero
    omega
  have h8:(2 ^ b * m - 1) % 8 = 3:=hc.resolve_left h3
  have hb:b < 3:=by
    by_contra hn
    have hb':b = 3 + (b - 3):=by omega
    have hd:8 ∣ 2 ^ b * m:=by
      rw [hb',pow_add]
      exact ⟨2 ^ (b - 3) * m,by ring⟩
    have:=Nat.mod_eq_zero_of_dvd hd
    omega
  interval_cases b <;> norm_num at he h8 ⊢ <;> omega
theorem charged_exponent_eq_two_decide {m b:ℕ}
    (hm2:m % 2 = 1) (hm3:m % 3 ≠ 0)
    (hc:(if (2 ^ b * m - 1) % 3 == 2 ||
        (2 ^ b * m - 1) % 8 == 3 then 1 else 0) = (1:ℕ)) :
    b = 2:=by
  apply charged_exponent_eq_two hm2 hm3
  split at hc
  · rename_i h
    simpa only [Bool.or_eq_true,beq_iff_eq] using h
  · contradiction
theorem uncharged_except_two {m b:ℕ}
    (hm2:m % 2 = 1) (hm3:m % 3 ≠ 0) (hb:b ≠ 2) :
    (if (2 ^ b * m - 1) % 3 == 2 ||
      (2 ^ b * m - 1) % 8 == 3 then 1 else 0) = (0:ℕ):=by
  split
  · rename_i h
    have hc:(2 ^ b * m - 1) % 3 = 2 ∨ (2 ^ b * m - 1) % 8 = 3:=by
      simpa only [Bool.or_eq_true,beq_iff_eq] using h
    exact False.elim (hb (charged_exponent_eq_two hm2 hm3 hc))
  · rfl
end CandidateRange
namespace CandidateRange
theorem two_pow_mod_three (b:ℕ):2 ^ b % 3 = b % 2 + 1:=by
  induction b with
  | zero => decide
  | succ b ih =>
    rw [pow_succ,Nat.mul_mod,ih]
    have h:b % 2 = 0 ∨ b % 2 = 1:=by omega
    rcases h with h | h <;> rw [h] <;> norm_num <;> omega
theorem exponent_parity {m b:ℕ}
    (hm3:m % 3 ≠ 0) (hq3:(2 ^ b * m - 1) % 3 ≠ 0) :
    b % 2 = if m % 3 = 1 then 1 else 0:=by
  have hm:0 < m:=by omega
  have hp:0 < 2 ^ b * m:=Nat.mul_pos (by positivity) hm
  have he:(2 ^ b * m - 1) + 1 = 2 ^ b * m:=Nat.sub_add_cancel hp
  have hpmod:=Nat.mul_mod (2 ^ b) m 3
  rw [two_pow_mod_three] at hpmod
  have hm':m % 3 = 1 ∨ m % 3 = 2:=by omega
  rcases hm' with h | h
  · rw [h,mul_one] at hpmod
    rw [if_pos h]
    omega
  · rw [h] at hpmod
    rw [if_neg (by omega)]
    omega
end CandidateRange
namespace BadRed
inductive Tree where
  | nil:Tree
  | node (key k u:Nat) (left right:Tree):Tree
def lookup (q:Nat):Tree → Bool
  | .nil => false
  | .node key _ _ left right =>
      cond (Nat.beq q key) true
        (cond (Nat.blt q key) (lookup q left) (lookup q right))
def data:Tree :=
  (.node 8632123 1 2877374 (.node 311659 1 103886 (.node 11467 2 182 (.node 1531 2 170 (.node 523 2 58 (.node 139 1 46 (.node 67 1 22 (.node 19 2 2 .nil .nil) .nil) (.node 331 1 10 (.node 163 4 2 .nil .nil) .nil)) (.node 883 2 98 (.node 619 1 206 (.node 571 1 38 .nil .nil) .nil) (.node 1123 1 374 (.node 907 1 302 .nil .nil) .nil))) (.node 3571 1 1190 (.node 2539 3 94 (.node 2467 2 274 (.node 2251 1 250 .nil .nil) .nil) (.node 3547 2 394 (.node 2683 2 298 .nil .nil) .nil)) (.node 7243 1 2414 (.node 5827 1 1942 (.node 3643 1 1214 .nil .nil) .nil) (.node 9739 1 1082 .nil .nil)))) (.node 85843 1 9538 (.node 29131 1 9710 (.node 24571 2 910 (.node 23371 1 7790 (.node 13723 1 4574 .nil .nil) .nil) (.node 28411 1 9470 (.node 28387 2 3154 .nil .nil) .nil)) (.node 56827 2 6314 (.node 47491 1 15830 (.node 46027 2 5114 .nil .nil) .nil) (.node 75883 1 25294 (.node 72643 1 24214 .nil .nil) .nil))) (.node 163819 2 18202 (.node 113083 1 37694 (.node 99571 1 33190 (.node 95203 3 3526 .nil .nil) .nil) (.node 154723 1 214 (.node 115363 1 12818 .nil .nil) .nil)) (.node 220123 2 24458 (.node 187003 2 6926 (.node 167683 1 55894 .nil .nil) .nil) (.node 233083 2 25898 .nil .nil))))) (.node 1270531 2 141170 (.node 720763 1 240254 (.node 372067 1 124022 (.node 360907 1 120302 (.node 327619 2 12134 (.node 312643 2 34738 .nil .nil) .nil) (.node 366787 2 40754 (.node 365851 3 13550 .nil .nil) .nil)) (.node 431083 5 1774 (.node 424771 1 141590 (.node 373987 2 41554 .nil .nil) .nil) (.node 566851 1 188950 (.node 453643 1 21602 .nil .nil) .nil))) (.node 1153531 2 128170 (.node 1026667 2 114074 (.node 854683 1 284894 (.node 761731 1 253910 .nil .nil) .nil) (.node 1145107 2 127234 (.node 1122571 1 124730 .nil .nil) .nil)) (.node 1206307 2 44678 (.node 1192483 3 14722 (.node 1181203 1 393734 .nil .nil) .nil) (.node 1261363 1 420454 .nil .nil)))) (.node 2926843 1 975614 (.node 1756483 1 585494 (.node 1724347 2 191594 (.node 1464163 1 488054 (.node 1441603 2 160178 .nil .nil) .nil) (.node 1742947 1 580982 (.node 1729747 1 192194 .nil .nil) .nil)) (.node 2511043 1 837014 (.node 2478403 2 275378 (.node 1780003 3 65926 .nil .nil) .nil) (.node 2865307 1 955102 .nil .nil))) (.node 4918267 3 182158 (.node 3587707 3 132878 (.node 3120643 1 346738 (.node 3079627 1 1026542 .nil .nil) .nil) (.node 4904443 3 181646 (.node 4815451 4 59450 .nil .nil) .nil)) (.node 5593843 1 621538 (.node 5062171 1 1687390 (.node 5017003 1 1672334 .nil .nil) .nil) (.node 7404211 3 2770 .nil .nil)))))) (.node 561917683 3 20811766 (.node 48749851 3 120370 (.node 23065723 1 284762 (.node 11548891 2 1283210 (.node 9808891 1 3269630 (.node 9635683 1 3211894 (.node 8927203 1 2975734 .nil .nil) .nil) (.node 10683067 1 3561022 (.node 10071811 3 74606 .nil .nil) .nil)) (.node 17854363 2 1983818 (.node 14239747 3 527398 (.node 11986147 2 1331794 .nil .nil) .nil) (.node 21366091 2 2374010 (.node 17864131 1 5954710 .nil .nil) .nil))) (.node 40452067 1 4494674 (.node 29094283 3 1077566 (.node 28478971 1 3164330 (.node 25079251 1 8359750 .nil .nil) .nil) (.node 40349131 1 13449710 (.node 40184323 1 13394774 .nil .nil) .nil)) (.node 46137211 1 15379070 (.node 44678611 2 4964290 (.node 40747387 1 13582462 .nil .nil) .nil) (.node 48749731 1 16249910 .nil .nil)))) (.node 203922091 3 7552670 (.node 92386171 6 126730 (.node 56663587 2 6295954 (.node 55178371 1 6130930 (.node 48758491 3 1805870 .nil .nil) .nil) (.node 92278051 1 30759350 (.node 92263291 1 6150886 .nil .nil) .nil)) (.node 160739323 1 53579774 (.node 118667011 1 39555670 (.node 110792347 1 36930782 .nil .nil) .nil) (.node 178171723 2 19796858 (.node 161357563 3 5976206 .nil .nil) .nil))) (.node 324009571 1 108003190 (.node 236977723 1 26330858 (.node 229637851 1 76545950 (.node 227807011 2 25311890 .nil .nil) .nil) (.node 321478243 1 107159414 (.node 299854411 1 99951470 .nil .nil) .nil)) (.node 421000051 1 140333350 (.node 401554051 1 26770270 (.node 400504843 1 44500538 .nil .nil) .nil) (.node 455682043 1 50631338 .nil .nil))))) (.node 12884877307 2 477217678 (.node 3220676611 1 1073558870 (.node 1255243267 2 139471474 (.node 738196051 1 246065350 (.node 710418187 2 78935354 (.node 642828091 1 214276030 .nil .nil) .nil) (.node 805300003 3 29825926 (.node 780134587 1 260044862 .nil .nil) .nil)) (.node 2534533843 1 844844614 (.node 1595929627 2 177325514 (.node 1478130691 1 98542046 .nil .nil) .nil) (.node 3195665947 2 39452666 (.node 3154110403 1 1051370134 .nil .nil) .nil))) (.node 7118416387 1 790935154 (.node 6191579131 1 412771942 (.node 3559082707 2 131817878 (.node 3367254571 1 224483638 .nil .nil) .nil) (.node 6241124347 1 2080374782 (.node 6239916043 1 2079972014 .nil .nil) .nil)) (.node 12717556987 1 4239185662 (.node 10044249763 1 3348083254 (.node 7290193411 2 810021490 .nil .nil) .nil) (.node 12767360923 1 1418595658 .nil .nil)))) (.node 103078920187 1 11453213354 (.node 48485958907 1 16161986302 (.node 26733346771 1 524183270 (.node 25769730043 2 954434446 (.node 20302127707 1 6767375902 .nil .nil) .nil) (.node 48100272067 3 161953778 (.node 41470079491 4 511976290 .nil .nil) .nil)) (.node 102809993731 1 34269997910 (.node 80354462203 2 8928273578 (.node 49928994811 2 1849222030 .nil .nil) .nil) (.node 103066238971 3 3817268110 .nil .nil))) (.node 6545530156051 2 727281128450 (.node 663568457731 1 221189485910 (.node 233299673083 2 25922185898 (.node 117561885211 2 237498758 .nil .nil) .nil) (.node 1640672812291 1 109378187486 (.node 1636370054971 1 545456684990 .nil .nil) .nil)) (.node 26182120635907 1 8727373545302 (.node 13192478588923 1 4397492862974 (.node 13090967459971 1 872731163998 .nil .nil) .nil) (.node 42136633612291 1 14045544537430 .nil .nil)))))))
def eligible (q:Nat):Bool :=
  cond (Nat.beq q 43) true (Bool.not (lookup q data))
end BadRed
namespace BadRed
def force {α:Type} (n:Nat) (f:Nat → α):α :=
  match n with
  | 0 => f 0
  | Nat.succ k => f (Nat.succ k)
theorem force_eq {α:Type} (n:Nat) (f:Nat → α):force n f = f n:=by
  cases n <;> rfl
def powMod:Nat → Nat → Nat → Nat → Nat
  | 0,_,_,m => Nat.mod 1 m
  | fuel+1,a,n,m =>
      cond (Nat.beq n 0) (Nat.mod 1 m)
        (force (powMod fuel a (Nat.div n 2) m) fun t =>
         force (Nat.mod (Nat.mul t t) m) fun sq =>
         cond (Nat.beq (Nat.mod n 2) 0) sq (Nat.mod (Nat.mul a sq) m))
theorem powMod_eq (fuel a n m:Nat) (hn:n < 2 ^ fuel) :
    powMod fuel a n m = a ^ n % m:=by
  induction fuel generalizing a n m with
  | zero =>
      have h:n = 0:=by simpa using hn
      subst n
      rfl
  | succ fuel ih =>
      have hhalf:n / 2 < 2 ^ fuel:=by
        rw [pow_succ] at hn
        omega
      simp only [powMod,force_eq,Bool.cond_eq_ite,Nat.beq_eq]
      split
      · rename_i hz
        subst n
        rfl
      · rw [ih a (Nat.div n 2) m hhalf]
        split
        · rename_i he
          change n % 2 = 0 at he
          have hn':n = n / 2 * 2:=by omega
          have hp:a ^ n = a ^ (n / 2) * a ^ (n / 2):=by
            calc
              a ^ n = a ^ (n / 2 * 2):=congrArg (fun e => a ^ e) hn'
              _ = _:=by rw [pow_mul,pow_two]
          change ((a ^ (n / 2) % m) * (a ^ (n / 2) % m)) % m = a ^ n % m
          rw [hp]
          simp only [Nat.mul_mod,Nat.mod_mod]
        · rename_i ho
          change ¬ n % 2 = 0 at ho
          have hn':n = n / 2 * 2 + 1:=by omega
          have hp:a ^ n = a * (a ^ (n / 2) * a ^ (n / 2)):=by
            calc
              a ^ n = a ^ (n / 2 * 2 + 1):=congrArg (fun e => a ^ e) hn'
              _ = _:=by rw [pow_succ',pow_mul,pow_two]
          change (a * (((a ^ (n / 2) % m) * (a ^ (n / 2) % m)) % m)) % m = a ^ n % m
          rw [hp]
          simp only [Nat.mul_mod,Nat.mod_mod]
theorem not_terminal {r k u A:Nat} (hr:1 < r)
    (hperiod:2 ^ (3 ^ k * u) % r = 1)
    (hshort:2 ^ u % r ≠ 1) (hA:¬ 3 ∣ A) :
    ¬ r ∣ 2 ^ A + 1:=by
  intro hd
  have hpowpos (n:Nat):1 ≤ 2 ^ n:=Nat.one_le_pow n 2 (by decide)
  have hmodperiod:Nat.ModEq r 1 (2 ^ (3 ^ k * u)):=by
    change 1 % r = 2 ^ (3 ^ k * u) % r
    rw [Nat.mod_eq_of_lt hr,hperiod]
  have hp:r ∣ 2 ^ (3 ^ k * u) - 1 :=
    (Nat.modEq_iff_dvd' (hpowpos _)).mp hmodperiod
  have hsquare:r ∣ 2 ^ (2 * A) - 1:=by
    have he:2 ^ (2 * A) - 1 = (2 ^ A + 1) * (2 ^ A - 1):=by
      have hx:=hpowpos A
      obtain ⟨t,ht⟩:∃ t,2 ^ A = t + 1 :=
        ⟨2 ^ A - 1,(Nat.sub_add_cancel hx).symm⟩
      rw [two_mul,pow_add,ht]
      simp only [Nat.add_sub_cancel,Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul]
      omega
    rw [he]
    exact dvd_mul_of_dvd_left hd _
  have h3:¬ 3 ∣ 2 * A:=by
    intro h
    rcases Nat.prime_three.dvd_mul.mp h with h | h
    · norm_num at h
    · exact hA h
  have hcop:Nat.Coprime (2 * A) (3 ^ k) :=
    (Nat.prime_three.coprime_iff_not_dvd.mpr h3).symm.pow_right k
  have hg:Nat.gcd (2 * A) (3 ^ k * u) ∣ u :=
    (hcop.of_dvd_left (Nat.gcd_dvd_left _ _)).dvd_of_dvd_mul_left
      (Nat.gcd_dvd_right _ _)
  have hgd:r ∣ 2 ^ (Nat.gcd (2 * A) (3 ^ k * u)) - 1:=by
    rw [← Nat.pow_sub_one_gcd_pow_sub_one]
    exact Nat.dvd_gcd hsquare hp
  have hu:r ∣ 2 ^ u - 1:=hgd.trans (Nat.pow_sub_one_dvd_pow_sub_one 2 hg)
  have hm:=(Nat.modEq_iff_dvd' (hpowpos u)).mpr hu
  apply hshort
  change 1 % r = 2 ^ u % r at hm
  rw [Nat.mod_eq_of_lt hr] at hm
  exact hm.symm
end BadRed
namespace BadRed
def rowValid (r k u:Nat):Bool :=
  Bool.and (Nat.blt 1 r)
    (Bool.and (Nat.blt u (Nat.pow 2 64))
      (Bool.and (Nat.blt (Nat.mul (Nat.pow 3 k) u) (Nat.pow 2 64))
        (Bool.and (Nat.beq (powMod 64 2 (Nat.mul (Nat.pow 3 k) u) r) 1)
          (Bool.not (Nat.beq (powMod 64 2 u r) 1)))))
def valid:Tree → Bool
  | .nil => true
  | .node r k u left right =>
      Bool.and (rowValid r k u) (Bool.and (valid left) (valid right))
set_option maxHeartbeats 100000000 in
theorem data_valid:valid data = true:=by
  decide +kernel
end BadRed
namespace BadRed
theorem rowValid_not_terminal {r k u A:Nat} (h:rowValid r k u = true)
    (hA:¬ 3 ∣ A):¬ r ∣ 2 ^ A + 1:=by
  simp only [rowValid,Bool.and_eq_true,Nat.blt_eq,Nat.beq_eq,
    Bool.not_eq_true',Bool.eq_false_iff,ne_eq] at h
  have hp:=h.2.2.2.1
  have hu:=h.2.2.2.2
  rw [powMod_eq 64 2 _ r h.2.2.1] at hp
  rw [powMod_eq 64 2 u r h.2.1] at hu
  exact not_terminal h.1 hp hu hA
theorem lookup_false_of_terminal {A q:Nat} (hA:¬ 3 ∣ A)
    (hq:q ∣ 2 ^ A + 1) (t:Tree) (hv:valid t = true) :
    lookup q t = false:=by
  induction t with
  | nil => rfl
  | node r k u left right ihl ihr =>
      simp only [valid,Bool.and_eq_true] at hv
      by_cases he:Nat.beq q r = true
      · have hqr:q = r:=Nat.beq_eq.mp he
        subst q
        exact False.elim (rowValid_not_terminal hv.1 hA hq)
      · have hf:Nat.beq q r = false:=Bool.eq_false_iff.mpr he
        simp only [lookup,hf,Bool.cond_false]
        cases hh:Nat.blt q r
        · exact ihr hv.2.2
        · exact ihl hv.2.1
theorem eligible_of_dvd {A q:Nat} (hA:¬ 3 ∣ A)
    (hq:q ∣ 2 ^ A + 1):eligible q = true:=by
  unfold eligible
  rw [lookup_false_of_terminal hA hq data data_valid]
  cases Nat.beq q 43 <;> rfl
end BadRed
namespace NormalizedForest
open Finset
structure Config (Q:Finset ℕ):Prop where
  prime:∀ p ∈ Q,p.Prime
  ne_two:∀ p ∈ Q,p ≠ 2
  ne_three:∀ p ∈ Q,p ≠ 3
  closure:∀ x ∈ Q,∀ q,q.Prime → q ≠ 2 → q ≠ 3 → q ∣ x + 1 → q ∈ Q
  no_square:∀ q,q.Prime → q ≠ 2 → q ≠ 3 → ¬ q ^ 2 ∣ ∏ x ∈ Q,(x + 1)
  budget:∑ x ∈ Q,(x + 1).factorization 3 ≤ 4
def below (Q:Finset ℕ) (L:ℕ):Finset ℕ:=Q.filter (fun x => x < L)
def kids (Q:Finset ℕ) (x:ℕ):Finset ℕ:=Q.filter (fun q => q ∣ x + 1)
def roots (Q:Finset ℕ) (L:ℕ):Finset ℕ :=
  (below Q L).filter (fun r => ∀ p ∈ below Q L,¬ r ∣ p + 1)
def mem_below {Q:Finset ℕ} {L x:ℕ}:x ∈ below Q L ↔ x ∈ Q ∧ x < L:=by
  simp only [below,mem_filter]
def mem_kids {Q:Finset ℕ} {x q:ℕ}:q ∈ kids Q x ↔ q ∈ Q ∧ q ∣ x + 1:=by
  simp only [kids,mem_filter]
def mem_roots {Q:Finset ℕ} {L r:ℕ}:r ∈ roots Q L ↔
    (r ∈ Q ∧ r < L) ∧ ∀ p ∈ Q,p < L → ¬ r ∣ p + 1:=by
  simp only [roots,mem_filter,mem_below,and_imp]
def Config.odd {Q:Finset ℕ} (h:Config Q) {x:ℕ} (hx:x ∈ Q):Odd x :=
  (h.prime x hx).odd_of_ne_two (h.ne_two x hx)
def Config.of_equation {Q:Finset ℕ} {A w:ℕ}
    (hQ:∀ p ∈ Q,p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (hbudget:∑ x ∈ Q,(x + 1).factorization 3 ≤ 4)
    (heq:(2 ^ A + 1) * (∏ x ∈ Q,(x + 1)) =
      2 ^ w * 243 * (∏ x ∈ Q,x)):Config Q:=by
  have hsquarefree:Squarefree (∏ p ∈ Q,p):=by
    refine Finset.squarefree_prod_of_pairwise_isCoprime (fun p hp q hq hpq => ?_)
      (fun p hp => (hQ p hp).1.squarefree)
    change IsRelPrime p q
    rw [← Nat.coprime_iff_isRelPrime]
    exact (Nat.coprime_primes (hQ p hp).1 (hQ q hq).1).mpr hpq
  have hcop:∀ q,q.Prime → q ≠ 2 → q ≠ 3 → Nat.Coprime q (2 ^ w * 243):=by
    intro q hq hq2 hq3
    apply Nat.Coprime.mul_right
    · exact ((Nat.coprime_primes hq Nat.prime_two).mpr hq2).pow_right w
    · change Nat.Coprime q (3 ^ 5)
      exact ((Nat.coprime_primes hq Nat.prime_three).mpr hq3).pow_right 5
  refine ⟨fun p hp => (hQ p hp).1,fun p hp => (hQ p hp).2.1,
    fun p hp => (hQ p hp).2.2,?_,?_,hbudget⟩
  · intro x hx q hq hq2 hq3 hqx
    have hd:q ∣ (2 ^ A + 1) * (∏ x ∈ Q,(x + 1)) :=
      dvd_mul_of_dvd_right (hqx.trans (dvd_prod_of_mem (fun x:ℕ => x + 1) hx)) _
    rw [heq] at hd
    have hdQ:=(hcop q hq hq2 hq3).dvd_of_dvd_mul_left hd
    obtain ⟨p,hp,hqp⟩:=(hq.prime.dvd_finsetProd_iff (fun p:ℕ => p)).mp hdQ
    have he:=(Nat.prime_dvd_prime_iff_eq hq (hQ p hp).1).mp hqp
    exact he ▸ hp
  · intro q hq hq2 hq3 hqq
    have hd:=dvd_mul_of_dvd_right hqq (2 ^ A + 1)
    rw [heq] at hd
    have hdQ:=((hcop q hq hq2 hq3).pow_left 2).dvd_of_dvd_mul_left hd
    rw [pow_two] at hdQ
    exact hq.ne_one (Nat.isUnit_iff.mp (hsquarefree q hdQ))
def Config.parent_unique {Q:Finset ℕ} (h:Config Q) {q x y:ℕ}
    (hq:q ∈ Q) (hx:x ∈ Q) (hy:y ∈ Q)
    (hqx:q ∣ x + 1) (hqy:q ∣ y + 1):x = y:=by
  by_contra hxy
  have hsub:({x,y}:Finset ℕ) ⊆ Q:=by
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact hx
    · rw [mem_singleton.mp hz]; exact hy
  have hd:(x + 1) * (y + 1) ∣ ∏ p ∈ Q,(p + 1):=by
    simpa only [prod_pair hxy] using
      (prod_dvd_prod_of_subset {x,y} Q (fun p:ℕ => p + 1) hsub)
  exact h.no_square q (h.prime q hq) (h.ne_two q hq) (h.ne_three q hq)
    (by rw [pow_two]; exact (mul_dvd_mul hqx hqy).trans hd)
def Config.succ_eq {Q:Finset ℕ} (h:Config Q) {x:ℕ} (hx:x ∈ Q) :
    ∃ b,x + 1 = 2 ^ b * (3 ^ (x + 1).factorization 3 * ∏ q ∈ kids Q x,q):=by
  obtain ⟨b,m,hm,hxm0⟩:=Nat.exists_eq_two_pow_mul_odd (Nat.succ_ne_zero x)
  have hxm:x + 1 = 2 ^ b * m:=hxm0
  have hm0:m ≠ 0:=by rintro rfl; simp at hm
  obtain ⟨j,m',h3m',hmm'⟩:=Nat.exists_eq_pow_mul_and_not_dvd hm0 3 (by decide)
  have hm'0:m' ≠ 0:=by rintro rfl; simp at hmm'; exact hm0 hmm'
  have hj:(x + 1).factorization 3 = j:=by
    rw [hxm,hmm',Nat.factorization_mul (by positivity) (by positivity),
      Nat.factorization_mul (by positivity) hm'0,Nat.prime_two.factorization_pow,
      Nat.prime_three.factorization_pow]
    simp [Nat.factorization_eq_zero_of_not_dvd h3m']
  have hodd:¬ 2 ∣ m':=by
    intro h2
    rw [← even_iff_two_dvd] at h2
    apply Nat.not_even_iff_odd.mpr hm
    rw [hmm']
    exact h2.mul_left _
  have hsq:Squarefree m':=by
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have hq2:q ≠ 2:=by rintro rfl; exact hodd ((dvd_mul_right 2 2).trans hqq)
    have hq3:q ≠ 3:=by rintro rfl; exact h3m' ((dvd_mul_right 3 3).trans hqq)
    apply h.no_square q hq hq2 hq3
    have hd:q ^ 2 ∣ x + 1:=by
      rw [pow_two,hxm,hmm']
      exact hqq.trans ((dvd_mul_left _ _).trans (dvd_mul_left _ _))
    exact hd.trans (dvd_prod_of_mem (fun p:ℕ => p + 1) hx)
  have hk:m'.primeFactors = kids Q x:=by
    ext q
    rw [Nat.mem_primeFactors,mem_kids]
    constructor
    · rintro ⟨hq,hqm,_⟩
      have hq2:q ≠ 2:=by rintro rfl; exact hodd hqm
      have hq3:q ≠ 3:=by rintro rfl; exact h3m' hqm
      have hd:q ∣ x + 1:=by
        rw [hxm,hmm']
        exact hqm.trans ((dvd_mul_left _ _).trans (dvd_mul_left _ _))
      exact ⟨h.closure x hx q hq hq2 hq3 hd,hd⟩
    · rintro ⟨hqQ,hd⟩
      have hq:=h.prime q hqQ
      refine ⟨hq,?_,hm'0⟩
      rw [hxm,hmm'] at hd
      rcases hq.dvd_mul.mp hd with hd | hd
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp
          (hq.dvd_of_dvd_pow hd)) (h.ne_two q hqQ)
      · rcases hq.dvd_mul.mp hd with hd | hd
        · exact absurd ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp
            (hq.dvd_of_dvd_pow hd)) (h.ne_three q hqQ)
        · exact hd
  refine ⟨b,?_⟩
  rw [hj,← hk,Nat.prod_primeFactors_of_squarefree hsq,hxm,hmm']
def Config.succ_eq_pos {Q:Finset ℕ} (h:Config Q) {x:ℕ} (hx:x ∈ Q) :
    ∃ b,0 < b ∧ x + 1 = 2 ^ b * (3 ^ (x + 1).factorization 3 * ∏ q ∈ kids Q x,q):=by
  obtain ⟨b,he⟩:=h.succ_eq hx
  refine ⟨b,?_,he⟩
  by_contra hn
  have hb:b = 0:=by omega
  have h2:2 ∣ x + 1:=by
    obtain ⟨a,ha⟩:=h.odd hx
    exact ⟨a + 1,by omega⟩
  rw [he,hb,pow_zero,one_mul] at h2
  rcases Nat.prime_two.dvd_mul.mp h2 with h2 | h2
  · have h23:2 ∣ 3:=Nat.prime_two.dvd_of_dvd_pow h2
    norm_num at h23
  · obtain ⟨q,hq,h2q⟩:=(Nat.prime_two.prime.dvd_finsetProd_iff (fun q:ℕ => q)).mp h2
    have hqQ:=(mem_kids.mp hq).1
    have heq:=(Nat.prime_dvd_prime_iff_eq Nat.prime_two (h.prime q hqQ)).mp h2q
    exact h.ne_two q hqQ heq.symm
section step
variable {Q:Finset ℕ} (h:Config Q) {L x:ℕ}
    (hx:x ∈ Q) (hLx:L ≤ x) (hmin:∀ y ∈ Q,L ≤ y → x ≤ y)
include h hx hLx hmin
lemma kids_lt {q:ℕ} (hq:q ∈ kids Q x):q < L:=by
  rw [mem_kids] at hq
  by_contra hn
  have h1:x ≤ q:=hmin q hq.1 (not_lt.mp hn)
  have h2:q ≤ x + 1:=Nat.le_of_dvd (Nat.succ_pos x) hq.2
  obtain ⟨a,ha⟩:=h.odd hx
  obtain ⟨b,hb⟩:=h.odd hq.1
  have hqx:q = x:=by omega
  have hdx:x ∣ x + 1:=hqx ▸ hq.2
  have h3:x ∣ 1:=(Nat.dvd_add_right (dvd_refl x)).mp hdx
  have h4:=(h.prime x hx).two_le
  have h5:=Nat.le_of_dvd one_pos h3
  omega
lemma kids_sub_roots:kids Q x ⊆ roots Q L:=by
  intro q hq
  have hlt:=kids_lt h hx hLx hmin hq
  rw [mem_kids] at hq
  rw [mem_roots]
  refine ⟨⟨hq.1,hlt⟩,fun p hp hpL hd => ?_⟩
  have he:=h.parent_unique hq.1 hp hx hd hq.2
  omega
lemma remaining_budget:(x + 1).factorization 3 ≤
    4 - ∑ p ∈ below Q L,(p + 1).factorization 3:=by
  have hnot:x ∉ below Q L:=by
    rw [mem_below]
    omega
  have hsub:insert x (below Q L) ⊆ Q:=by
    intro p hp
    rcases mem_insert.mp hp with rfl | hp
    · exact hx
    · exact (mem_below.mp hp).1
  have hb:=le_trans (Finset.sum_le_sum_of_subset hsub
      (f:=fun p => (p + 1).factorization 3)) h.budget
  rw [Finset.sum_insert hnot] at hb
  omega
lemma candidate:∃ b j S,0 < b ∧
    j ≤ 4 - ∑ p ∈ below Q L,(p + 1).factorization 3 ∧
    S ⊆ roots Q L ∧ x + 1 = 2 ^ b * (3 ^ j * ∏ q ∈ S,q):=by
  obtain ⟨b,hb,he⟩:=h.succ_eq_pos hx
  exact ⟨b,(x + 1).factorization 3,kids Q x,hb,
    remaining_budget h hx hLx hmin,kids_sub_roots h hx hLx hmin,he⟩
omit h in
lemma below_succ:below Q (x + 1) = insert x (below Q L):=by
  ext y
  simp only [mem_below,mem_insert]
  constructor
  · rintro ⟨hy,hyx⟩
    by_cases hyL:y < L
    · exact Or.inr ⟨hy,hyL⟩
    · left
      have h1:=hmin y hy (not_lt.mp hyL)
      omega
  · rintro (hyx | ⟨hy,hyL⟩)
    · rw [hyx]; exact ⟨hx,Nat.lt_succ_self _⟩
    · exact ⟨hy,by omega⟩
lemma roots_succ:roots Q (x + 1) = insert x (roots Q L \ kids Q x):=by
  have hnp:∀ p ∈ Q,p < x + 1 → ¬ x ∣ p + 1:=by
    intro p hp hpx hd
    have h1:x ≤ p + 1:=Nat.le_of_dvd (Nat.succ_pos p) hd
    obtain ⟨a,ha⟩:=h.odd hx
    obtain ⟨b,hb⟩:=h.odd hp
    have hpx':p = x:=by omega
    rw [hpx'] at hd
    have h3:x ∣ 1:=(Nat.dvd_add_right (dvd_refl x)).mp hd
    have h4:=(h.prime x hx).two_le
    have h5:=Nat.le_of_dvd one_pos h3
    omega
  ext r
  simp only [mem_roots,mem_insert,mem_sdiff,mem_kids]
  constructor
  · rintro ⟨⟨hr,hrx⟩,hroot⟩
    by_cases hrL:r < L
    · right
      refine ⟨⟨⟨hr,hrL⟩,fun p hp hpL => hroot p hp (by omega)⟩,?_⟩
      rintro ⟨_,hd⟩
      exact hroot x hx (Nat.lt_succ_self x) hd
    · left
      have h1:=hmin r hr (not_lt.mp hrL)
      omega
  · rintro (rfl | ⟨⟨⟨hr,hrL⟩,hroot⟩,hnk⟩)
    · exact ⟨⟨hx,Nat.lt_succ_self _⟩,hnp⟩
    · refine ⟨⟨hr,by omega⟩,fun p hp hpx hd => ?_⟩
      by_cases hpL:p < L
      · exact hroot p hp hpL hd
      · have h1:=hmin p hp (not_lt.mp hpL)
        have he:p = x:=by omega
        rw [he] at hd
        exact hnk ⟨hr,hd⟩
end step
def roots_iff_dvd {Q:Finset ℕ} {A w L r:ℕ}
    (hQ:∀ p ∈ Q,p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (hL:∀ p ∈ Q,p < L)
    (heq:(2 ^ A + 1) * (∏ x ∈ Q,(x + 1)) =
      2 ^ w * 243 * (∏ x ∈ Q,x)) :
    r ∈ roots Q L ↔ r.Prime ∧ r ≠ 2 ∧ r ≠ 3 ∧ r ∣ 2 ^ A + 1:=by
  have hsquarefree:Squarefree (∏ p ∈ Q,p):=by
    refine Finset.squarefree_prod_of_pairwise_isCoprime (fun p hp q hq hpq => ?_)
      (fun p hp => (hQ p hp).1.squarefree)
    change IsRelPrime p q
    rw [← Nat.coprime_iff_isRelPrime]
    exact (Nat.coprime_primes (hQ p hp).1 (hQ q hq).1).mpr hpq
  have hcop:∀ q,q.Prime → q ≠ 2 → q ≠ 3 → Nat.Coprime q (2 ^ w * 243):=by
    intro q hq hq2 hq3
    apply Nat.Coprime.mul_right
    · exact ((Nat.coprime_primes hq Nat.prime_two).mpr hq2).pow_right w
    · change Nat.Coprime q (3 ^ 5)
      exact ((Nat.coprime_primes hq Nat.prime_three).mpr hq3).pow_right 5
  constructor
  · intro hr
    have hr':=mem_roots.mp hr
    obtain ⟨hp,h2,h3⟩:=hQ r hr'.1.1
    refine ⟨hp,h2,h3,?_⟩
    have hd:r ∣ 2 ^ w * 243 * (∏ x ∈ Q,x) :=
      dvd_mul_of_dvd_right (dvd_prod_of_mem (fun x:ℕ => x) hr'.1.1) _
    rw [← heq] at hd
    refine (hp.dvd_mul.mp hd).resolve_right ?_
    intro hdF
    obtain ⟨p,hpQ,hdp⟩:=(hp.prime.dvd_finsetProd_iff (fun p:ℕ => p + 1)).mp hdF
    exact hr'.2 p hpQ (hL p hpQ) hdp
  · rintro ⟨hr,hr2,hr3,hd⟩
    have hd':r ∣ 2 ^ w * 243 * (∏ x ∈ Q,x):=by
      rw [← heq]
      exact dvd_mul_of_dvd_left hd _
    have hdQ:=(hcop r hr hr2 hr3).dvd_of_dvd_mul_left hd'
    obtain ⟨p,hp,hrp⟩:=(hr.prime.dvd_finsetProd_iff (fun p:ℕ => p)).mp hdQ
    have hrQ:r ∈ Q:=(Nat.prime_dvd_prime_iff_eq hr (hQ p hp).1).mp hrp ▸ hp
    rw [mem_roots]
    refine ⟨⟨hrQ,hL r hrQ⟩,fun q hq _ hdq => ?_⟩
    have hrr:r ^ 2 ∣ (2 ^ A + 1) * (∏ x ∈ Q,(x + 1)):=by
      rw [pow_two]
      exact mul_dvd_mul hd (hdq.trans (dvd_prod_of_mem (fun x:ℕ => x + 1) hq))
    rw [heq] at hrr
    have hrrQ:=((hcop r hr hr2 hr3).pow_left 2).dvd_of_dvd_mul_left hrr
    rw [pow_two] at hrrQ
    exact hr.ne_one (Nat.isUnit_iff.mp (hsquarefree r hrrQ))
def roots_eq_primeFactors {Q:Finset ℕ} {A w L:ℕ}
    (hQ:∀ p ∈ Q,p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (hL:∀ p ∈ Q,p < L)
    (heq:(2 ^ A + 1) * (∏ x ∈ Q,(x + 1)) =
      2 ^ w * 243 * (∏ x ∈ Q,x)) :
    roots Q L = (2 ^ A + 1).primeFactors \ {2,3}:=by
  ext r
  rw [roots_iff_dvd hQ hL heq,mem_sdiff,Nat.mem_primeFactors]
  simp only [mem_insert,mem_singleton]
  have hD:(2:ℕ) ^ A + 1 ≠ 0:=Nat.succ_ne_zero _
  constructor
  · rintro ⟨hr,hr2,hr3,hd⟩
    exact ⟨⟨hr,hd,hD⟩,fun hc => hc.elim hr2 hr3⟩
  · rintro ⟨⟨hr,hd,_⟩,hn⟩
    exact ⟨hr,fun he => hn (Or.inl he),fun he => hn (Or.inr he),hd⟩
def potential (f:ℕ → ℕ) (Q:Finset ℕ) (L:ℕ):ℕ :=
  (4 - ∑ p ∈ below Q L,(p + 1).factorization 3) + ∑ r ∈ roots Q L,f r
def potential_step {Q:Finset ℕ} (h:Config Q) (f:ℕ → ℕ)
    (hf:∀ x ∈ Q,f x ≤ (x + 1).factorization 3 + ∑ r ∈ kids Q x,f r)
    {L x:ℕ} (hx:x ∈ Q) (hLx:L ≤ x)
    (hmin:∀ y ∈ Q,L ≤ y → x ≤ y) :
    potential f Q (x + 1) ≤ potential f Q L:=by
  have hnot:x ∉ below Q L:=by
    rw [mem_below]
    omega
  have hnotroots:x ∉ roots Q L \ kids Q x:=by
    intro hmem
    have hlt:=(mem_roots.mp (mem_sdiff.mp hmem).1).1.2
    omega
  have hsub:kids Q x ⊆ roots Q L:=kids_sub_roots h hx hLx hmin
  have hsum:=Finset.sum_sdiff (f:=f) hsub
  have hcap:=remaining_budget h hx hLx hmin
  have hdebt:(∑ p ∈ below Q L,(p + 1).factorization 3) ≤ 4 :=
    (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      (f:=fun p => (p + 1).factorization 3)).trans h.budget
  have hgrowth:=hf x hx
  unfold potential
  rw [below_succ hx hLx hmin,Finset.sum_insert hnot,
    roots_succ h hx hLx hmin,Finset.sum_insert hnotroots]
  omega
def terminal_potential_bound {Q:Finset ℕ} (h:Config Q) (f:ℕ → ℕ)
    (hf:∀ x ∈ Q,f x ≤ (x + 1).factorization 3 + ∑ r ∈ kids Q x,f r)
    {M:ℕ} (hM:∀ p ∈ Q,p < M) (L:ℕ) :
    (∑ r ∈ roots Q M,f r) ≤ potential f Q L:=by
  have hMbelow:below Q M = Q:=by
    ext p
    simp only [mem_below]
    exact ⟨And.left,fun hp => ⟨hp,hM p hp⟩⟩
  suffices aux:∀ n L,(Q \ below Q L).card = n →
      (∑ r ∈ roots Q M,f r) ≤ potential f Q L by
    exact aux _ L rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro L hn
    by_cases he:Q \ below Q L = ∅
    · have hLbelow:below Q L = Q:=by
        apply Finset.Subset.antisymm (Finset.filter_subset _ _)
        intro p hp
        by_contra hpn
        have hp':p ∈ Q \ below Q L:=Finset.mem_sdiff.mpr ⟨hp,hpn⟩
        rw [he] at hp'
        exact Finset.notMem_empty p hp'
      unfold potential roots
      rw [hLbelow,hMbelow]
      omega
    · have hne:(Q \ below Q L).Nonempty:=Finset.nonempty_iff_ne_empty.mpr he
      let x:=(Q \ below Q L).min' hne
      have hxrest:x ∈ Q \ below Q L:=Finset.min'_mem _ hne
      have hx:=(Finset.mem_sdiff.mp hxrest).1
      have hLx:L ≤ x:=by
        have hx':=(Finset.mem_sdiff.mp hxrest).2
        rw [mem_below] at hx'
        exact Nat.le_of_not_gt (fun hlt => hx' ⟨hx,hlt⟩)
      have hmin:∀ y ∈ Q,L ≤ y → x ≤ y:=by
        intro y hy hLy
        apply Finset.min'_le
        apply Finset.mem_sdiff.mpr
        refine ⟨hy,?_⟩
        rw [mem_below]
        omega
      have hcard:(Q \ below Q (x + 1)).card < n:=by
        rw [below_succ hx hLx hmin,Finset.sdiff_insert,← hn]
        exact Finset.card_erase_lt_of_mem hxrest
      exact (ih _ hcard (x + 1) rfl).trans (potential_step h f hf hx hLx hmin)
end NormalizedForest
namespace NormalizedForest
open Finset
def rho (Q:Finset ℕ):ℚ:=∏ q ∈ Q,(1 + 1 / (q:ℚ))
def hh (a:ℚ):ℚ:=(a + 1) / (a - 1)
def aa (L r:ℕ):ℕ:=max L (2 * r - 1)
def g (L r:ℕ):ℚ:=hh (aa L r)
def PP (L:ℕ):ℕ:=2 ^ (Nat.log2 L + 1)
def mf (P:ℚ):ℚ:=P / (P - 4)
def mm (L:ℕ):ℚ:=mf (PP L)
def hh_anti {a b:ℚ} (ha:1 < a) (hab:a ≤ b):hh b ≤ hh a:=by
  unfold hh
  apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
  nlinarith
def one_le_hh {a:ℚ} (ha:1 < a):1 ≤ hh a:=by
  unfold hh
  apply (le_div_iff₀ (by linarith)).mpr
  linarith
def hh_step {x:ℚ} (hx:1 < x):(1 + 1 / x) * hh (2 * x - 1) = hh x:=by
  have hx0:x ≠ 0:=by linarith
  have hx1:x - 1 ≠ 0:=by linarith
  have hx2:2 * x - 1 - 1 ≠ 0:=by linarith
  have he:hh (2 * x - 1) = x / (x - 1):=by
    unfold hh
    apply (div_eq_div_iff hx2 hx1).mpr
    ring
  rw [he]
  unfold hh
  rw [← mul_div_assoc,add_mul,one_mul,one_div,inv_mul_cancel₀ hx0]
def mf_anti {a b:ℚ} (ha:4 < a) (hab:a ≤ b):mf b ≤ mf a:=by
  unfold mf
  apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
  nlinarith
def one_le_mf {a:ℚ} (ha:4 < a):1 ≤ mf a:=by
  unfold mf
  apply (le_div_iff₀ (by linarith)).mpr
  linarith
def mers_ineq {y:ℚ} (hy:4 < y):y / (y - 2) * mf (2 * y) ≤ mf y:=by
  unfold mf
  rw [div_mul_div_comm]
  apply (div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (by linarith)).mpr
  nlinarith
def aa_cast_gt {L:ℕ} (hL:4 ≤ L) (r:ℕ):(1:ℚ) < (aa L r:ℚ):=by
  have hn:4 ≤ aa L r:=hL.trans (le_max_left _ _)
  have hq:(4:ℚ) ≤ (aa L r:ℚ):=by exact_mod_cast hn
  linarith
def one_le_g {L:ℕ} (hL:4 ≤ L) (r:ℕ):1 ≤ g L r :=
  one_le_hh (aa_cast_gt hL r)
def g_anti {L M:ℕ} (hL:4 ≤ L) (hLM:L ≤ M) (r:ℕ):g M r ≤ g L r:=by
  apply hh_anti (aa_cast_gt hL r)
  exact_mod_cast (max_le_max hLM (le_refl (2 * r - 1)))
def g_step_eq {x:ℕ} (hx:2 ≤ x) :
    (1 + 1 / (x:ℚ)) * g (x + 1) x = hh x:=by
  have hm:aa (x + 1) x = 2 * x - 1:=max_eq_right (by omega)
  have hcast:((2 * x - 1:ℕ):ℚ) = 2 * (x:ℚ) - 1:=by
    rw [Nat.cast_sub (by omega:1 ≤ 2 * x)]
    norm_num
  have hqx:(2:ℚ) ≤ (x:ℚ):=by exact_mod_cast hx
  unfold g
  rw [hm,hcast]
  exact hh_step (by linarith)
def g_step {L x r:ℕ} (hL:4 ≤ L) (hLx:L ≤ x) (hr:2 * r - 1 ≤ x) :
    (1 + 1 / (x:ℚ)) * g (x + 1) x ≤ g L r:=by
  rw [g_step_eq (by omega:2 ≤ x)]
  apply hh_anti (aa_cast_gt hL r)
  exact_mod_cast (max_le hLx hr)
def PP_gt (L:ℕ):L < PP L:=Nat.lt_log2_self
def PP_cast_gt {L:ℕ} (hL:4 ≤ L):(4:ℚ) < (PP L:ℚ):=by
  exact_mod_cast (lt_of_le_of_lt hL (PP_gt L))
def PP_mono {L M:ℕ} (hL:L ≠ 0) (hLM:L ≤ M):PP L ≤ PP M:=by
  unfold PP
  apply Nat.pow_le_pow_right (by decide:0 < 2)
  have hl:=Nat.log2_self_le hL
  have hm:M < 2 ^ (M.log2 + 1):=Nat.lt_log2_self
  have he:2 ^ L.log2 < 2 ^ (M.log2 + 1):=lt_of_le_of_lt (hl.trans hLM) hm
  have hb:=(Nat.pow_lt_pow_iff_right (by decide:1 < 2)).mp he
  omega
def one_le_mm {L:ℕ} (hL:4 ≤ L):1 ≤ mm L:=one_le_mf (PP_cast_gt hL)
def mm_anti {L M:ℕ} (hL:4 ≤ L) (hLM:L ≤ M):mm M ≤ mm L:=by
  apply mf_anti (PP_cast_gt hL)
  exact_mod_cast (PP_mono (by omega:L ≠ 0) hLM)
def mm_step {L x b:ℕ} (hL:4 ≤ L) (hLx:L ≤ x) (he:x + 1 = 2 ^ b) :
    hh x * mm (x + 1) ≤ mm L:=by
  have hnext:PP (x + 1) = 2 * 2 ^ b:=by
    simp only [PP,he,Nat.log2_two_pow,pow_succ]
    omega
  have hlim:PP L ≤ 2 ^ b:=by
    unfold PP
    apply Nat.pow_le_pow_right (by decide:0 < 2)
    have hl:=Nat.log2_self_le (by omega:L ≠ 0)
    have he':2 ^ L.log2 < 2 ^ b:=by omega
    have hb:=(Nat.pow_lt_pow_iff_right (by decide:1 < 2)).mp he'
    omega
  have hp:((2 ^ b:ℕ):ℚ) = (x:ℚ) + 1:=by exact_mod_cast he.symm
  have hx:(4:ℚ) ≤ (x:ℚ):=by exact_mod_cast hL.trans hLx
  have hp4:(4:ℚ) < ((2 ^ b:ℕ):ℚ):=by linarith
  have hhx:hh x = ((2 ^ b:ℕ):ℚ) / (((2 ^ b:ℕ):ℚ) - 2):=by
    rw [hp]
    unfold hh
    congr 1
    ring
  have hmx:mm (x + 1) = mf (2 * ((2 ^ b:ℕ):ℚ)):=by
    unfold mm
    rw [hnext]
    norm_num
  rw [hhx,hmx]
  apply (mers_ineq hp4).trans
  apply mf_anti (PP_cast_gt hL)
  exact_mod_cast hlim
def one_le_prod {ι:Type*} (S:Finset ι) (f:ι → ℚ)
    (hf:∀ i ∈ S,1 ≤ f i):1 ≤ ∏ i ∈ S,f i:=by
  simpa only [Finset.prod_const_one] using
    (Finset.prod_le_prod (fun i hi => (show (0:ℚ) ≤ 1 by decide)) hf)
def rho_nonneg (Q:Finset ℕ):0 ≤ rho Q :=
  Finset.prod_nonneg (fun p hp => by positivity)
def rho_mono {S T:Finset ℕ} (h:S ⊆ T):rho S ≤ rho T:=by
  have hS:=rho_nonneg S
  have hT:1 ≤ ∏ q ∈ T \ S,(1 + 1 / (q:ℚ)) :=
    one_le_prod _ _ (fun q hq => by
      have:(0:ℚ) ≤ 1 / (q:ℚ):=by positivity
      linarith)
  have he:(∏ q ∈ T \ S,(1 + 1 / (q:ℚ))) * rho S = rho T:=Finset.prod_sdiff h
  nlinarith
def hhL_ge {L x:ℕ} (hL:4 ≤ L) (hLx:L ≤ x):hh (x:ℚ) ≤ hh (L:ℚ):=by
  have hL':(4:ℚ) ≤ (L:ℚ):=by exact_mod_cast hL
  apply hh_anti (by linarith)
  exact_mod_cast hLx
def one_le_hhL {L:ℕ} (hL:4 ≤ L):1 ≤ hh (L:ℚ):=by
  have hL':(4:ℚ) ≤ (L:ℚ):=by exact_mod_cast hL
  exact one_le_hh (by linarith)
def tail_key {Q:Finset ℕ} (h:Config Q) {L x c:ℕ}
    (hL:4 ≤ L) (hx:x ∈ Q) (hLx:L ≤ x)
    (hmin:∀ y ∈ Q,L ≤ y → x ≤ y)
    (hjc:(x + 1).factorization 3 ≤ c) :
    (1 + 1 / (x:ℚ)) * g (x + 1) x * mm (x + 1) *
      hh ((x + 1:ℕ):ℚ) ^ (c - (x + 1).factorization 3) ≤
      (∏ r ∈ kids Q x,g L r) * mm L * hh (L:ℚ) ^ c:=by
  set j:=(x + 1).factorization 3
  have hx4:4 ≤ x:=hL.trans hLx
  have hx14:4 ≤ x + 1:=by omega
  have hH:=one_le_hhL hL
  have hH0:=le_trans zero_le_one hH
  have hH1:=one_le_hhL hx14
  have hH10:=le_trans zero_le_one hH1
  have hmL:=le_trans zero_le_one (one_le_mm hL)
  have hm1:=le_trans zero_le_one (one_le_mm hx14)
  have hmle:=mm_anti hL (by omega:L ≤ x + 1)
  have hhule:=hhL_ge hL (by omega:L ≤ x + 1)
  have hpow (t:ℕ):hh ((x + 1:ℕ):ℚ) ^ t ≤ hh (L:ℚ) ^ t :=
    pow_le_pow_left₀ hH10 hhule t
  have hrootprod:1 ≤ ∏ r ∈ kids Q x,g L r :=
    one_le_prod _ _ (fun r hr => one_le_g hL r)
  have hrootprod0:=le_trans zero_le_one hrootprod
  rw [g_step_eq (by omega:2 ≤ x)]
  obtain ⟨b,hb⟩:=h.succ_eq hx
  by_cases hj:j = 0
  · rw [hj,Nat.sub_zero]
    by_cases hempty:kids Q x = ∅
    · rw [hempty,Finset.prod_empty,one_mul]
      have hj':(x + 1).factorization 3 = 0:=hj
      rw [hempty,Finset.prod_empty,mul_one,hj',pow_zero,mul_one] at hb
      calc hh (x:ℚ) * mm (x + 1) * hh ((x + 1:ℕ):ℚ) ^ c
          ≤ mm L * hh ((x + 1:ℕ):ℚ) ^ c :=
            mul_le_mul_of_nonneg_right (mm_step hL hLx hb) (pow_nonneg hH10 _)
        _ ≤ mm L * hh (L:ℚ) ^ c:=mul_le_mul_of_nonneg_left (hpow c) hmL
    · obtain ⟨r,hr⟩:=Finset.nonempty_iff_ne_empty.mpr hempty
      have hrQ:=(mem_kids.mp hr).1
      have hrd:=(mem_kids.mp hr).2
      have hrx:2 * r - 1 ≤ x:=by
        obtain ⟨t,ht⟩:=hrd
        obtain ⟨a,ha⟩:=h.odd hx
        obtain ⟨b,hb⟩:=h.odd hrQ
        have ht2:2 ≤ t:=by
          by_contra hn
          have ht':t = 0 ∨ t = 1:=by omega
          rcases ht' with rfl | rfl <;> omega
        have hmul:=Nat.mul_le_mul_left r ht2
        omega
      have hgstep:=g_step hL hLx hrx
      rw [g_step_eq (by omega:2 ≤ x)] at hgstep
      have hgprod:g L r ≤ ∏ r ∈ kids Q x,g L r:=by
        rw [← Finset.mul_prod_erase _ _ hr]
        have hrest:=one_le_prod ((kids Q x).erase r) (g L)
          (fun s hs => one_le_g hL s)
        exact le_mul_of_one_le_right (le_trans zero_le_one (one_le_g hL r)) hrest
      have hhprod:=hgstep.trans hgprod
      apply mul_le_mul
      · exact mul_le_mul hhprod hmle hm1 hrootprod0
      · exact hpow c
      · exact pow_nonneg hH10 _
      · exact mul_nonneg hrootprod0 hmL
  · have hj1:1 ≤ j:=by omega
    have hhx:=hhL_ge hL hLx
    have hpowexp:hh (L:ℚ) ^ (c - j) ≤ hh (L:ℚ) ^ (c - 1) :=
      pow_le_pow_right₀ hH (by omega)
    have he:hh (L:ℚ) * hh (L:ℚ) ^ (c - 1) = hh (L:ℚ) ^ c:=by
      rw [← pow_succ']
      congr 1
      omega
    calc hh (x:ℚ) * mm (x + 1) * hh ((x + 1:ℕ):ℚ) ^ (c - j)
        ≤ hh (L:ℚ) * mm L * hh (L:ℚ) ^ (c - 1) :=
          mul_le_mul (mul_le_mul hhx hmle hm1 hH0) ((hpow _).trans hpowexp)
            (pow_nonneg hH10 _) (mul_nonneg hH0 hmL)
      _ = mm L * hh (L:ℚ) ^ c:=by rw [← he]; ring
      _ ≤ (∏ r ∈ kids Q x,g L r) * mm L * hh (L:ℚ) ^ c:=by
        exact mul_le_mul_of_nonneg_right
          (le_mul_of_one_le_left hmL hrootprod) (pow_nonneg hH0 _)
def tail_bound {Q:Finset ℕ} (h:Config Q) :
    ∀ k L c:ℕ,4 ≤ L → (Q.filter (L ≤ ·)).card ≤ k →
      (∑ p ∈ Q.filter (L ≤ ·),(p + 1).factorization 3) ≤ c →
      rho Q ≤ rho (below Q L) * (∏ r ∈ roots Q L,g L r) * mm L * hh (L:ℚ) ^ c:=by
  intro k
  induction k with
  | zero =>
    intro L c hL hcard hcap
    have hempty:Q.filter (L ≤ ·) = ∅:=Finset.card_eq_zero.mp (by omega)
    have he:below Q L = Q:=by
      ext p
      rw [mem_below]
      refine ⟨And.left,fun hp => ⟨hp,?_⟩⟩
      by_contra hn
      have hmem:p ∈ Q.filter (L ≤ ·):=mem_filter.mpr ⟨hp,by omega⟩
      rw [hempty] at hmem
      exact notMem_empty p hmem
    rw [he]
    have hP:=one_le_prod (roots Q L) (g L) (fun r hr => one_le_g hL r)
    have hM:=one_le_mm hL
    have hH:1 ≤ hh (L:ℚ) ^ c:=one_le_pow₀ (one_le_hhL hL)
    have hrho:=rho_nonneg Q
    have hPM:1 ≤ (∏ r ∈ roots Q L,g L r) * mm L:=by
      simpa using mul_le_mul hP hM zero_le_one (le_trans zero_le_one hP)
    have hPMH:1 ≤ (∏ r ∈ roots Q L,g L r) * mm L * hh (L:ℚ) ^ c:=by
      simpa using mul_le_mul hPM hH zero_le_one (le_trans zero_le_one hPM)
    have hh:=mul_le_mul_of_nonneg_left hPMH hrho
    simpa only [mul_one,mul_assoc] using hh
  | succ k ih =>
    intro L c hL hcard hcap
    by_cases hempty:Q.filter (L ≤ ·) = ∅
    · exact ih L c hL (by rw [hempty]; simp) hcap
    · have hne:(Q.filter (L ≤ ·)).Nonempty:=nonempty_iff_ne_empty.mpr hempty
      let x:=(Q.filter (L ≤ ·)).min' hne
      have hxF:x ∈ Q.filter (L ≤ ·):=min'_mem _ hne
      have hx:=(mem_filter.mp hxF).1
      have hLx:=(mem_filter.mp hxF).2
      have hmin:∀ y ∈ Q,L ≤ y → x ≤ y:=by
        intro y hy hLy
        exact min'_le _ _ (mem_filter.mpr ⟨hy,hLy⟩)
      have hsplit:Q.filter (L ≤ ·) = insert x (Q.filter (x + 1 ≤ ·)):=by
        ext y
        simp only [mem_filter,mem_insert]
        constructor
        · rintro ⟨hy,hLy⟩
          have hxy:=hmin y hy hLy
          by_cases he:y = x
          · exact Or.inl he
          · exact Or.inr ⟨hy,by omega⟩
        · rintro (rfl | ⟨hy,hxy⟩)
          · exact ⟨hx,hLx⟩
          · exact ⟨hy,by omega⟩
      have hxn:x ∉ Q.filter (x + 1 ≤ ·):=by simp
      rw [hsplit,sum_insert hxn] at hcap
      rw [hsplit,card_insert_of_notMem hxn] at hcard
      set j:=(x + 1).factorization 3
      have hi:=ih (x + 1) (c - j) (by omega) (by omega) (by omega)
      have hxnb:x ∉ below Q L:=by
        intro hm
        have hlt:=(mem_below.mp hm).2
        omega
      have hxnr:x ∉ roots Q L \ kids Q x:=by
        intro hm
        have hlt:=(mem_roots.mp (mem_sdiff.mp hm).1).1.2
        omega
      have hks:=kids_sub_roots h hx hLx hmin
      have hrho:rho (insert x (below Q L)) = (1 + 1 / (x:ℚ)) * rho (below Q L):=by
        exact prod_insert hxnb
      rw [below_succ hx hLx hmin,hrho,roots_succ h hx hLx hmin,prod_insert hxnr] at hi
      have hC:(∏ r ∈ roots Q L \ kids Q x,g (x + 1) r) ≤
          ∏ r ∈ roots Q L \ kids Q x,g L r :=
        prod_le_prod (fun r hr => le_trans zero_le_one (one_le_g (by omega) r))
          (fun r hr => g_anti hL (by omega) r)
      have hA:=rho_nonneg (below Q L)
      have hC0:0 ≤ ∏ r ∈ roots Q L \ kids Q x,g L r :=
        prod_nonneg (fun r hr => le_trans zero_le_one (one_le_g hL r))
      have hK0:0 ≤ (1 + 1 / (x:ℚ)) * g (x + 1) x * mm (x + 1) *
          hh ((x + 1:ℕ):ℚ) ^ (c - j):=by
        apply mul_nonneg
        · apply mul_nonneg
          · exact mul_nonneg (by positivity) (le_trans zero_le_one (one_le_g (by omega) x))
          · exact le_trans zero_le_one (one_le_mm (by omega))
        · exact pow_nonneg (le_trans zero_le_one (one_le_hhL (by omega))) _
      have hkey:=tail_key h hL hx hLx hmin (by omega:(x + 1).factorization 3 ≤ c)
      have hprod:(∏ r ∈ roots Q L \ kids Q x,g L r) * (∏ r ∈ kids Q x,g L r) =
          ∏ r ∈ roots Q L,g L r:=prod_sdiff hks
      calc rho Q ≤ (1 + 1 / (x:ℚ)) * rho (below Q L) *
            (g (x + 1) x * ∏ r ∈ roots Q L \ kids Q x,g (x + 1) r) *
            mm (x + 1) * hh ((x + 1:ℕ):ℚ) ^ (c - j):=hi
        _ = rho (below Q L) * (∏ r ∈ roots Q L \ kids Q x,g (x + 1) r) *
            ((1 + 1 / (x:ℚ)) * g (x + 1) x * mm (x + 1) *
              hh ((x + 1:ℕ):ℚ) ^ (c - j)):=by ring
        _ ≤ rho (below Q L) * (∏ r ∈ roots Q L \ kids Q x,g L r) *
            ((∏ r ∈ kids Q x,g L r) * mm L * hh (L:ℚ) ^ c) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hC hA) hkey hK0 (mul_nonneg hA hC0)
        _ = rho (below Q L) * (∏ r ∈ roots Q L,g L r) * mm L * hh (L:ℚ) ^ c:=by
          rw [← hprod]
          ring
end NormalizedForest
namespace NormalizedForest
open Finset
def rho_mul_prod (Q:Finset ℕ) (hQ:∀ p ∈ Q,p.Prime) :
    rho Q * ((∏ p ∈ Q,p:ℕ):ℚ) = ((∏ p ∈ Q,(p + 1):ℕ):ℚ):=by
  unfold rho
  rw [Nat.cast_prod,Nat.cast_prod,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  have hp0:(p:ℚ) ≠ 0:=by exact_mod_cast (hQ p hp).ne_zero
  rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul,one_div,inv_mul_cancel₀ hp0]
def rho_normalized_equation {Q:Finset ℕ} {A w:ℕ}
    (hQ:∀ p ∈ Q,p.Prime) (hA:A = w + 7)
    (heq:(2 ^ A + 1) * (∏ x ∈ Q,(x + 1)) =
      2 ^ w * 243 * (∏ x ∈ Q,x)) :
    128 * rho Q * ((2:ℚ) ^ A + 1) = 243 * (2:ℚ) ^ A:=by
  have hP0:((∏ p ∈ Q,p:ℕ):ℚ) ≠ 0:=by
    exact_mod_cast (Finset.prod_ne_zero_iff.mpr (fun p hp => (hQ p hp).ne_zero))
  have hcast:((2:ℚ) ^ A + 1) * ((∏ p ∈ Q,(p + 1):ℕ):ℚ) =
      (2:ℚ) ^ w * 243 * ((∏ p ∈ Q,p:ℕ):ℚ):=by exact_mod_cast heq
  rw [← rho_mul_prod Q hQ] at hcast
  have hrel:((2:ℚ) ^ A + 1) * rho Q = (2:ℚ) ^ w * 243:=by
    apply mul_right_cancel₀ hP0
    simpa only [mul_assoc] using hcast
  have hpow:(2:ℚ) ^ A = (2:ℚ) ^ w * 128:=by
    rw [hA,pow_add]
    norm_num
  nlinarith
def rho_lt_limit {Q:Finset ℕ} {A w:ℕ}
    (hQ:∀ p ∈ Q,p.Prime) (hA:A = w + 7)
    (heq:(2 ^ A + 1) * (∏ x ∈ Q,(x + 1)) =
      2 ^ w * 243 * (∏ x ∈ Q,x)) :
    rho Q < (243:ℚ) / 128:=by
  have hrel:=rho_normalized_equation hQ hA heq
  by_contra hn
  have hlow:243 ≤ 128 * rho Q:=by linarith
  have hpos:(0:ℚ) ≤ (2:ℚ) ^ A + 1:=by positivity
  have hm:=mul_le_mul_of_nonneg_right hlow hpos
  nlinarith
def exponent_le_of_gap {Q:Finset ℕ} {A w N:ℕ}
    (hQ:∀ p ∈ Q,p.Prime) (hA:A = w + 7)
    (heq:(2 ^ A + 1) * (∏ x ∈ Q,(x + 1)) =
      2 ^ w * 243 * (∏ x ∈ Q,x))
    (hgap:rho Q ≤ (243:ℚ) / 128 - 1 / (2:ℚ) ^ N):A ≤ N:=by
  have hrel:=rho_normalized_equation hQ hA heq
  by_contra hn
  have hNA:N + 1 ≤ A:=by omega
  have hpow:(2:ℚ) * (2:ℚ) ^ N ≤ (2:ℚ) ^ A:=by
    have hp:(2:ℕ) ^ (N + 1) ≤ 2 ^ A:=Nat.pow_le_pow_right (by decide) hNA
    have hp':(2:ℚ) ^ (N + 1) ≤ (2:ℚ) ^ A:=by exact_mod_cast hp
    simpa only [pow_succ,mul_comm] using hp'
  have hN:(0:ℚ) < (2:ℚ) ^ N:=by positivity
  have hD:(0:ℚ) < (2:ℚ) ^ A + 1:=by positivity
  have hgap':1 / (2:ℚ) ^ N ≤ (243:ℚ) / 128 - rho Q:=by linarith
  have hg:=(div_le_iff₀ hN).mp hgap'
  have hg':128 ≤ (243 - 128 * rho Q) * (2:ℚ) ^ N:=by nlinarith
  have hid:(243 - 128 * rho Q) * ((2:ℚ) ^ A + 1) = 243:=by nlinarith
  have hmul:=mul_le_mul_of_nonneg_right hg' hD.le
  have hrw:((243 - 128 * rho Q) * (2:ℚ) ^ N) * ((2:ℚ) ^ A + 1) =
      243 * (2:ℚ) ^ N:=by
    calc ((243 - 128 * rho Q) * (2:ℚ) ^ N) * ((2:ℚ) ^ A + 1) =
        ((243 - 128 * rho Q) * ((2:ℚ) ^ A + 1)) * (2:ℚ) ^ N:=by ring
      _ = 243 * (2:ℚ) ^ N:=by rw [hid]
  rw [hrw] at hmul
  nlinarith
end NormalizedForest
namespace NumberPotential
open Finset
def charge (eligible:ℕ → Bool) (r:ℕ):ℕ :=
  if r % 3 = 2 ∨ (r % 8 = 3 ∧ eligible r = true) then 1 else 0
def charge_le_one (eligible:ℕ → Bool) (r:ℕ):charge eligible r ≤ 1:=by
  unfold charge
  split <;> omega
def prod_mod_one {m:ℕ} (hm:1 < m) (S:Finset ℕ)
    (h:∀ x ∈ S,x % m = 1):(∏ x ∈ S,x) % m = 1:=by
  classical
  induction S using Finset.induction_on with
  | empty => simp [Nat.mod_eq_of_lt hm]
  | @insert a S ha ih =>
    rw [prod_insert ha,Nat.mul_mod,h a (mem_insert_self a S),
      ih (fun x hx => h x (mem_insert_of_mem hx))]
    simp [Nat.mod_eq_of_lt hm]
def charge_growth (eligible:ℕ → Bool) {y b j:ℕ} {S:Finset ℕ}
    (hy:y.Prime) (hy3:y ≠ 3) (hb:0 < b)
    (hS:∀ x ∈ S,x.Prime ∧ x ≠ 2 ∧ x ≠ 3)
    (he:y + 1 = 2 ^ b * (3 ^ j * ∏ x ∈ S,x)) :
    charge eligible y ≤ j + ∑ x ∈ S,charge eligible x:=by
  classical
  by_contra hn
  have hcy:=charge_le_one eligible y
  have hj:j = 0:=by omega
  have hsum:∑ x ∈ S,charge eligible x = 0:=by omega
  have hc:charge eligible y = 1:=by omega
  have hS3:∀ x ∈ S,x % 3 = 1:=by
    intro x hx
    have hcx:charge eligible x ≤ ∑ x ∈ S,charge eligible x :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) hx
    rw [hsum] at hcx
    have hx3:¬ 3 ∣ x:=by
      intro hd
      exact (hS x hx).2.2
        ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hS x hx).1).mp hd).symm
    have hx2:x % 3 ≠ 2:=by
      intro hm
      simp [charge,hm] at hcx
    omega
  have hS2:∀ x ∈ S,x % 2 = 1:=by
    intro x hx
    have hodd:=(hS x hx).1.odd_of_ne_two (hS x hx).2.1
    obtain ⟨a,ha⟩:=hodd
    omega
  have hP3:=prod_mod_one (by decide:1 < 3) S hS3
  have hP2:=prod_mod_one (by decide:1 < 2) S hS2
  rw [hj,pow_zero,one_mul] at he
  have hy3zero:¬ 3 ∣ y:=by
    intro hd
    exact hy3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hy).mp hd).symm
  have hy3two:y % 3 ≠ 2:=by
    intro hm
    have hd:3 ∣ y + 1:=by omega
    rw [he] at hd
    rcases Nat.prime_three.dvd_mul.mp hd with hd | hd
    · have hd2:=Nat.prime_three.dvd_of_dvd_pow hd
      norm_num at hd2
    · have hzero:=Nat.mod_eq_zero_of_dvd hd
      omega
  have hy8:y % 8 = 3:=by
    unfold charge at hc
    split at hc
    · rename_i hh
      exact (hh.resolve_left hy3two).1
    · omega
  have hb3:b < 3:=by
    by_contra hnot
    obtain ⟨t,ht⟩:∃ t,b = 3 + t:=⟨b - 3,by omega⟩
    have hd:8 ∣ 2 ^ b:=by
      rw [ht,pow_add]
      exact ⟨2 ^ t,rfl⟩
    have hd':8 ∣ y + 1:=by
      rw [he]
      exact dvd_mul_of_dvd_left hd _
    have hz:=Nat.mod_eq_zero_of_dvd hd'
    omega
  have hb1:b ≠ 1:=by
    intro hh
    rw [hh] at he
    norm_num at he
    omega
  have hb2:b = 2:=by omega
  rw [hb2] at he
  have he3:=congrArg (fun t:ℕ => t % 3) he
  rw [Nat.mul_mod,hP3] at he3
  norm_num at he3
  omega
end NumberPotential
namespace NumberPotential
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R3
set_option maxHeartbeats 800000 in
def three_charged_factors {A:ℕ}
    (hodd:Odd A) (hno3:A.factorization 3 = 0)
    (hsqD:∀ r:ℕ,r.Prime → ¬ r * r ∣ 2 ^ A + 1)
    (hcard:A.primeFactors.card = 2) :
    ∃ R:Finset ℕ,R.card = 3 ∧
      ∀ r ∈ R,r.Prime ∧ r ∣ 2 ^ A + 1 ∧ r % 8 = 3 ∧ r ≠ 3:=by
  classical
  obtain ⟨p₁,hp₁⟩:=Finset.card_pos.mp (by omega:0 < A.primeFactors.card)
  have hc1:0 < (A.primeFactors.erase p₁).card:=by
    rw [Finset.card_erase_of_mem hp₁]
    omega
  obtain ⟨p₂,hp₂e⟩:=Finset.card_pos.mp hc1
  have hp₂:p₂ ∈ A.primeFactors:=Finset.mem_of_mem_erase hp₂e
  have hne12:p₁ ≠ p₂:=(Finset.ne_of_mem_erase hp₂e).symm
  have hp_info:∀ q ∈ A.primeFactors,q.Prime ∧ q ∣ A ∧ Odd q ∧ 5 ≤ q:=by
    intro q hq
    obtain ⟨hqp,hqd,hA0⟩:=Nat.mem_primeFactors.mp hq
    have hq_odd:Odd q:=odd_of_dvd_odd hodd hqd
    have hq2:q ≠ 2:=by obtain ⟨m,hm⟩:=hq_odd; omega
    have hq3:q ≠ 3:=by
      intro hh
      subst hh
      have hpos:=Nat.Prime.factorization_pos_of_dvd Nat.prime_three hA0 hqd
      omega
    have hq4:q ≠ 4:=fun hh => by subst hh; exact absurd hqp (by decide)
    have hge2:=hqp.two_le
    exact ⟨hqp,hqd,hq_odd,by omega⟩
  obtain ⟨hp₁p,hp₁d,hp₁o,hp₁5⟩:=hp_info p₁ hp₁
  obtain ⟨hp₂p,hp₂d,hp₂o,hp₂5⟩:=hp_info p₂ hp₂
  have hcop12:Nat.Coprime p₁ p₂:=(Nat.coprime_primes hp₁p hp₂p).mpr hne12
  have hdvd12:p₁ * p₂ ∣ A:=hcop12.mul_dvd_of_dvd_of_dvd hp₁d hp₂d
  obtain ⟨F₁,hF₁⟩:=three_dvd_two_pow_add_one_of_odd hp₁o
  obtain ⟨F₂,hF₂⟩:=three_dvd_two_pow_add_one_of_odd hp₂o
  have hd1D:3 * F₁ ∣ 2 ^ A + 1:=hF₁ ▸ two_pow_add_one_dvd_of_dvd_odd hodd hp₁d
  have hd2D:3 * F₂ ∣ 2 ^ A + 1:=hF₂ ▸ two_pow_add_one_dvd_of_dvd_odd hodd hp₂d
  have hc3_1:Nat.Coprime 3 F₁:=coprime_of_mul_dvd_sqfree hsqD hd1D
  have hc3_2:Nat.Coprime 3 F₂:=coprime_of_mul_dvd_sqfree hsqD hd2D
  have hmF₁:F₁ % 8 = 3:=by
    have h8:=two_pow_add_one_mod8_of_ge3 (a:=p₁) (by omega)
    rw [hF₁,Nat.mul_mod] at h8
    omega
  have hmF₂:F₂ % 8 = 3:=by
    have h8:=two_pow_add_one_mod8_of_ge3 (a:=p₂) (by omega)
    rw [hF₂,Nat.mul_mod] at h8
    omega
  have hcF12:Nat.Coprime F₁ F₂:=by
    have hgd3:Nat.gcd F₁ F₂ ∣ 3:=by
      have h1:Nat.gcd F₁ F₂ ∣ 2 ^ p₁ + 1 :=
        (Nat.gcd_dvd_left F₁ F₂).trans ⟨3,by rw [hF₁,mul_comm]⟩
      have h2:Nat.gcd F₁ F₂ ∣ 2 ^ p₂ + 1 :=
        (Nat.gcd_dvd_right F₁ F₂).trans ⟨3,by rw [hF₂,mul_comm]⟩
      exact (Nat.dvd_gcd h1 h2).trans (gcd_two_pow_add_one_dvd_three hcop12)
    have hgd1:Nat.gcd F₁ F₂ ∣ Nat.gcd 3 F₁ :=
      Nat.dvd_gcd hgd3 (Nat.gcd_dvd_left F₁ F₂)
    rw [hc3_1.gcd_eq_one,Nat.dvd_one] at hgd1
    exact hgd1
  have h3F1_dvd12:3 * F₁ ∣ 2 ^ (p₁ * p₂) + 1 :=
    hF₁ ▸ two_pow_add_one_dvd_of_odd_mul hp₂o
  have hF2_dvd12:F₂ ∣ 2 ^ (p₁ * p₂) + 1:=by
    have hh:3 * F₂ ∣ 2 ^ (p₂ * p₁) + 1 :=
      hF₂ ▸ two_pow_add_one_dvd_of_odd_mul hp₁o
    rw [mul_comm p₂ p₁] at hh
    exact (dvd_mul_left F₂ 3).trans hh
  obtain ⟨F₁₂,hF₁₂⟩:3 * F₁ * F₂ ∣ 2 ^ (p₁ * p₂) + 1 :=
    (hc3_2.mul_left hcF12).mul_dvd_of_dvd_of_dvd h3F1_dvd12 hF2_dvd12
  have hd12D:3 * F₁ * F₂ * F₁₂ ∣ 2 ^ A + 1 :=
    hF₁₂ ▸ two_pow_add_one_dvd_of_dvd_odd hodd hdvd12
  have hmF₁₂:F₁₂ % 8 = 3:=by
    have h8:=two_pow_add_one_mod8_of_ge3 (a:=p₁ * p₂) (by nlinarith)
    rw [hF₁₂,Nat.mul_mod,Nat.mul_mod (3 * F₁) F₂ 8,
      Nat.mul_mod 3 F₁ 8,hmF₁,hmF₂] at h8
    norm_num at h8
    omega
  have hc3_12:Nat.Coprime 3 F₁₂ :=
    coprime_of_mul_dvd_sqfree hsqD
      ((show 3 * F₁₂ ∣ 3 * F₁ * F₂ * F₁₂ from ⟨F₁ * F₂,by ring⟩).trans hd12D)
  have hc1_12:Nat.Coprime F₁ F₁₂ :=
    coprime_of_mul_dvd_sqfree hsqD
      ((show F₁ * F₁₂ ∣ 3 * F₁ * F₂ * F₁₂ from ⟨3 * F₂,by ring⟩).trans hd12D)
  have hc2_12:Nat.Coprime F₂ F₁₂ :=
    coprime_of_mul_dvd_sqfree hsqD
      ((show F₂ * F₁₂ ∣ 3 * F₁ * F₂ * F₁₂ from ⟨3 * F₁,by ring⟩).trans hd12D)
  have hpick:∀ X:ℕ,X ∣ 2 ^ A + 1 → X % 8 = 3 → Nat.Coprime 3 X →
      ∃ r,r.Prime ∧ r ∣ X ∧ r % 8 = 3 ∧ r ≠ 3:=by
    intro X hXD hX8 h3X
    obtain ⟨r,hrp,hrX,hr8⟩:=exists_prime_dvd_mod8_eq_three X hX8
      (fun r hr hrX => prime_dvd_two_pow_add_one_mod8 hodd hr (hrX.trans hXD))
    refine ⟨r,hrp,hrX,hr8,?_⟩
    intro hh
    subst hh
    have hh:3 ∣ Nat.gcd 3 X:=Nat.dvd_gcd (dvd_refl 3) hrX
    rw [h3X.gcd_eq_one] at hh
    norm_num at hh
  have hdF1:=(dvd_mul_left F₁ 3).trans hd1D
  have hdF2:=(dvd_mul_left F₂ 3).trans hd2D
  have hdF12:=(dvd_mul_left F₁₂ (3 * F₁ * F₂)).trans hd12D
  obtain ⟨r₁,hr₁p,hr₁d,hr₁8,hr₁3⟩:=hpick F₁ hdF1 hmF₁ hc3_1
  obtain ⟨r₂,hr₂p,hr₂d,hr₂8,hr₂3⟩:=hpick F₂ hdF2 hmF₂ hc3_2
  obtain ⟨r₃,hr₃p,hr₃d,hr₃8,hr₃3⟩:=hpick F₁₂ hdF12 hmF₁₂ hc3_12
  have hne:∀ {X Y r s:ℕ},Nat.Coprime X Y → r.Prime →
      r ∣ X → s ∣ Y → r ≠ s:=by
    intro X Y r s hcop hrp hrX hsY heq
    subst heq
    have hg:r ∣ Nat.gcd X Y:=Nat.dvd_gcd hrX hsY
    rw [hcop.gcd_eq_one] at hg
    have:=Nat.le_of_dvd one_pos hg
    have:=hrp.two_le
    omega
  have n12:=hne hcF12 hr₁p hr₁d hr₂d
  have n13:=hne hc1_12 hr₁p hr₁d hr₃d
  have n23:=hne hc2_12 hr₂p hr₂d hr₃d
  refine ⟨{r₁,r₂,r₃},?_,?_⟩
  · simp [n12,n13,n23]
  · intro r hr
    simp only [mem_insert,mem_singleton] at hr
    rcases hr with rfl | rfl | rfl
    · exact ⟨hr₁p,hr₁d.trans hdF1,hr₁8,hr₁3⟩
    · exact ⟨hr₂p,hr₂d.trans hdF2,hr₂8,hr₂3⟩
    · exact ⟨hr₃p,hr₃d.trans hdF12,hr₃8,hr₃3⟩
end NumberPotential
namespace NumberPotential
open Finset NormalizedForest
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R3
def potential_ge_three {Q:Finset ℕ} {A w:ℕ}
    (hQ:∀ p ∈ Q,p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (hodd:Odd A) (hno3:A.factorization 3 = 0)
    (hbudget:∑ p ∈ Q,(p + 1).factorization 3 = 4)
    (heq:(2 ^ A + 1) * (∏ x ∈ Q,(x + 1)) =
      2 ^ w * 243 * (∏ x ∈ Q,x))
    (hcard:A.primeFactors.card = 2) (L:ℕ) :
    3 ≤ NormalizedForest.potential (charge BadRed.eligible) Q L:=by
  classical
  have hc:Config Q:=Config.of_equation hQ (by omega) heq
  have hA0:A ≠ 0:=by
    intro hz
    subst A
    obtain ⟨t,ht⟩:=hodd
    omega
  have hA3:¬ 3 ∣ A:=by
    intro hd
    have hp:=Nat.Prime.factorization_pos_of_dvd Nat.prime_three hA0 hd
    omega
  have hgrowth:∀ x ∈ Q,charge BadRed.eligible x ≤
      (x + 1).factorization 3 + ∑ r ∈ kids Q x,charge BadRed.eligible r:=by
    intro x hx
    obtain ⟨b,hb,he⟩:=hc.succ_eq_pos hx
    exact charge_growth BadRed.eligible (hQ x hx).1 (hQ x hx).2.2 hb
      (fun r hr => hQ r (mem_kids.mp hr).1) he
  obtain ⟨hsq,_⟩:=ledger_sqfree_and_mod8_cap hQ hodd hbudget heq
  obtain ⟨R,hRcard,hR⟩:=three_charged_factors hodd hno3 hsq hcard
  let M:=Q.sup id + 1
  have hM:∀ p ∈ Q,p < M:=by
    intro p hp
    exact Nat.lt_succ_of_le (Finset.le_sup (f:=id) hp)
  have hsub:R ⊆ roots Q M:=by
    intro r hr
    obtain ⟨hrp,hrd,hr8,hr3⟩:=hR r hr
    exact (roots_iff_dvd hQ hM heq).mpr ⟨hrp,by omega,hr3,hrd⟩
  have hsum:(∑ r ∈ R,charge BadRed.eligible r) = 3:=by
    calc
      (∑ r ∈ R,charge BadRed.eligible r) = ∑ _r ∈ R,1:=by
        apply Finset.sum_congr rfl
        intro r hr
        have he:=BadRed.eligible_of_dvd hA3 (hR r hr).2.1
        simp [charge,(hR r hr).2.2.1,he]
      _ = 3:=by simpa using hRcard
  have hlow:3 ≤ ∑ r ∈ roots Q M,charge BadRed.eligible r:=by
    rw [← hsum]
    exact Finset.sum_le_sum_of_subset hsub
  exact hlow.trans (terminal_potential_bound hc (charge BadRed.eligible) hgrowth hM L)
end NumberPotential
namespace NegativeTree
inductive Tree where
  | nil:Tree
  | node (key witness:Nat) (left right:Tree):Tree
def lookup (x:Nat):Tree → Bool
  | .nil => false
  | .node key _ left right =>
      cond (Nat.beq x key) true
        (cond (Nat.blt x key) (lookup x left) (lookup x right))
def valid:Tree → Bool
  | .nil => true
  | .node key witness left right =>
      Bool.and
        (Bool.and (Nat.ble 2 witness)
          (Bool.and (Nat.blt witness key) (Nat.beq (Nat.mod key witness) 0)))
        (Bool.and (valid left) (valid right))
def composite_of_witness {q d:Nat} (hd:2 ≤ d) (hsmall:d < q)
    (hdiv:q % d = 0):¬q.Prime:=by
  intro hq
  have h:=(Nat.dvd_prime hq).mp (Nat.dvd_of_mod_eq_zero hdiv)
  omega
def lookup_false_of_prime (tree:Tree) (ht:valid tree = true)
    {x:Nat} (hx:x.Prime):lookup x tree = false:=by
  induction tree with
  | nil => rfl
  | node key witness left right ihl ihr =>
    simp only [valid,Bool.and_eq_true,Nat.ble_eq,Nat.blt_eq,Nat.beq_eq] at ht
    have hne:x ≠ key:=by
      intro heq
      exact composite_of_witness ht.1.1 ht.1.2.1 ht.1.2.2 (heq ▸ hx)
    have hbeq:Nat.beq x key = false:=Bool.of_not_eq_true (by
      intro heq
      exact hne (Nat.eq_of_beq_eq_true heq))
    simp only [lookup,hbeq,Bool.cond_false,ihl ht.2.1,ihr ht.2.2,Bool.cond_self]
def primePass (tree:Tree) (x:Nat):Bool :=
  Bool.and (Nat.ble 2 x)
    (Bool.and
      ([2,3,5,7,11,13,17,19,23,29,31,37,41].all fun p =>
        Bool.or (Bool.not (Nat.beq (Nat.mod x p) 0)) (Nat.beq x p))
      (Bool.not (lookup x tree)))
def primePass_true (tree:Tree) (ht:valid tree = true)
    {x:Nat} (hx:x.Prime):primePass tree x = true:=by
  have passes (p:Nat) (hp:2 ≤ p) :
      Bool.or (Bool.not (Nat.beq (Nat.mod x p) 0)) (Nat.beq x p) = true:=by
    rw [Bool.or_eq_true]
    by_cases hd:p ∣ x
    · right
      have hpp:p = 1 ∨ p = x:=(Nat.dvd_prime hx).mp hd
      have hxp:x = p:=(hpp.resolve_left (by omega)).symm
      rw [hxp]
      exact Nat.beq_refl p
    · left
      have hb:Nat.beq (Nat.mod x p) 0 = false:=Bool.of_not_eq_true (by
        intro h
        exact hd (Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true h)))
      rw [hb]
      rfl
  rw [primePass,Bool.and_eq_true]
  refine ⟨Nat.ble_eq_true_of_le hx.two_le,?_⟩
  rw [Bool.and_eq_true]
  constructor
  · apply List.all_eq_true.mpr
    intro p hp
    apply passes
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    omega
  · rw [lookup_false_of_prime tree ht hx]
    rfl
end NegativeTree
namespace GcdExceptionFilter
def force {α:Type} (n:Nat) (f:Nat → α):α :=
  match n with
  | 0 => f 0
  | k + 1 => f (k + 1)
def force_eq {α:Type} (n:Nat) (f:Nat → α):force n f = f n:=by
  cases n <;> rfl
def primePass (P:Nat) (tree:NegativeTree.Tree) (x:Nat):Bool :=
  Bool.and (Nat.ble 2 x)
    (Bool.and
      ([2,3,5,7,11,13,17,19,23,29,31,37,41].all fun p =>
        Bool.or (Bool.not (Nat.beq (Nat.mod x p) 0)) (Nat.beq x p))
      (force (Nat.gcd x P) fun g =>
        cond (Nat.beq g 1) true
          (cond (Nat.beq g x) (Bool.not (NegativeTree.lookup x tree)) false)))
def primePass_true (P:Nat) (tree:NegativeTree.Tree)
    (ht:NegativeTree.valid tree = true) {x:Nat} (hx:x.Prime) :
    primePass P tree x = true:=by
  have hs:=NegativeTree.primePass_true tree ht hx
  rw [NegativeTree.primePass,Bool.and_eq_true,Bool.and_eq_true] at hs
  rw [primePass,Bool.and_eq_true,Bool.and_eq_true]
  refine ⟨hs.1,hs.2.1,?_⟩
  rw [force_eq]
  have hg:Nat.gcd x P = 1 ∨ Nat.gcd x P = x :=
    (Nat.dvd_prime hx).mp (Nat.gcd_dvd_left x P)
  rcases hg with hg | hg
  · rw [hg,Nat.beq_refl,Bool.cond_true]
  · rw [hg,Nat.beq_refl,Bool.cond_true,hs.2.2,Bool.cond_self]
end GcdExceptionFilter
namespace GcdExceptionData
open NegativeTree
def b0:NegativeTree.Tree :=
  let n:=NegativeTree.Tree.node
  let z:=NegativeTree.Tree.nil
  let l:=fun q d => n q d z z
  (n 47603 181 (n 18103 43 (n 11653 43 (n 8927 79 (n 4757 67 (n 3551 53 (l 3431 47) (l 3901 47)) (n 8083 59 (l 8051 83) z)) (n 9983 67 (n 9271 73 (l 9167 89) (l 9727 71)) (n 11387 59 (l 10921 67) z))) (n 14491 43 (n 13207 47 (n 12031 53 (l 11741 59) (l 12191 73)) (n 13703 71 (l 13303 53) z)) (n 16543 71 (n 15871 59 (l 15853 83) (l 16459 109)) (n 18023 67 (l 17201 103) z)))) (n 36031 137 (n 27871 47 (n 23423 59 (n 19303 97 (l 18847 47) (l 21823 139)) (n 26623 79 (l 24511 127) z)) (n 30487 43 (n 29143 151 (l 29111 43) (l 29657 47)) (n 35813 59 (l 34967 73) z))) (n 42401 109 (n 38911 167 (n 36863 191 (l 36103 79) (l 38257 67)) (n 39911 107 (l 39547 71) z)) (n 46847 79 (n 46481 53 (l 45113 197) (l 46741 43)) (n 47561 199 (l 47167 101) z))))) (n 73487 43 (n 59321 137 (n 54931 163 (n 49141 157 (n 47987 47 (l 47611 47) (l 48703 113)) (n 53491 149 (l 51943 127) z)) (n 57151 67 (n 55771 43 (l 55031 113) (l 56011 79)) (n 57997 59 (l 57619 157) z))) (n 68807 83 (n 63983 109 (n 62431 149 (l 59867 131) (l 62737 43)) (n 68801 107 (l 66967 167) z)) (n 71101 97 (n 69757 79 (l 69631 179) (l 69841 211)) (n 73343 71 (l 72511 59) z)))) (n 95503 43 (n 79447 53 (n 78431 107 (n 75763 239 (l 74023 79) (l 77087 157)) (n 79003 199 (l 78943 89) z)) (n 91451 109 (n 85759 191 (l 84803 137) (l 88063 83)) (n 95167 59 (l 93451 113) z))) (n 104647 227 (n 98303 197 (n 96913 199 (l 96127 97) (l 98291 227)) (n 104641 269 (l 104317 73) z)) (n 109477 83 (n 105631 73 (l 105463 263) (l 108113 73)) (n 113293 277 (l 109783 311) z))))))
def b1:NegativeTree.Tree :=
  let n:=NegativeTree.Tree.node
  let z:=NegativeTree.Tree.nil
  let l:=fun q d => n q d z z
  (n 205567 199 (n 153031 199 (n 134023 223 (n 123061 109 (n 115747 283 (n 114271 229 (l 114151 211) (l 115711 251)) (n 118631 97 (l 116183 223) z)) (n 129343 211 (n 125903 137 (l 123103 257) (l 128783 89)) (n 131407 331 (l 130723 61) z))) (n 144127 101 (n 141727 239 (n 139567 233 (l 138631 157) (l 139847 109)) (n 143161 239 (l 142847 211) z)) (n 147437 61 (n 146431 127 (l 144373 59) (l 147431 379)) (n 150547 151 (l 150361 53) z)))) (n 182557 311 (n 167527 233 (n 158911 367 (n 155647 317 (l 155263 139) (l 158203 281)) (n 162923 191 (l 162559 149) z)) (n 173227 311 (n 168191 79 (l 168173 43) (l 170623 97)) (n 180223 229 (l 180163 67) z))) (n 196093 157 (n 194563 53 (n 186463 199 (l 186223 73) (l 187567 53)) (n 195583 131 (l 195067 97) z)) (n 202091 179 (n 197111 439 (l 196607 421) (l 199141 97)) (n 204103 53 (l 202903 331) z))))) (n 283421 139 (n 227287 167 (n 220127 251 (n 217183 97 (n 215071 449 (l 209113 79) (l 216221 463)) (n 220111 103 (l 219853 109) z)) (n 222451 47 (n 222223 61 (l 220159 137) (l 222413 197)) (n 222503 101 (l 222491 271) z))) (n 240313 167 (n 235457 241 (n 231991 139 (l 228043 457) (l 233047 241)) (n 239471 101 (l 237311 307) z)) (n 256387 83 (n 247903 157 (l 242917 421) (l 250603 131)) (n 278527 223 (l 264703 151) z)))) (n 318887 89 (n 294857 89 (n 286207 503 (n 285671 463 (l 283427 151) (l 286003 113)) (n 292687 487 (l 287263 83) z)) (n 308863 73 (n 301453 487 (l 296671 241) (l 304783 67)) (n 314767 53 (l 309151 173) z))) (n 360473 547 (n 334003 569 (n 330751 113 (l 325847 499) (l 333511 359)) (n 360403 383 (l 336383 359) z)) (n 366943 83 (n 363247 233 (l 360911 107) z) (n 374567 463 (l 368887 293) z))))))
def b2:NegativeTree.Tree :=
  let n:=NegativeTree.Tree.node
  let z:=NegativeTree.Tree.nil
  let l:=fun q d => n q d z z
  (n 716467 683 (n 511871 293 (n 448463 277 (n 401623 223 (n 380927 167 (n 380921 313 (l 380671 151) (l 380923 113)) (n 392191 173 (l 389821 457) z)) (n 437887 313 (n 429391 107 (l 409447 331) (l 434543 353)) (n 445007 43 (l 444827 163) z))) (n 466177 269 (n 464641 229 (n 454591 83 (l 450733 167) (l 464077 389)) (n 466111 383 (l 465791 379) z)) (n 474611 157 (n 472357 563 (l 466943 211) (l 474587 193)) (n 502583 89 (l 492493 587) z)))) (n 592153 43 (n 561851 503 (n 523423 647 (n 515063 227 (l 515057 601) (l 516601 359)) (n 526663 283 (l 525271 61) z)) (n 585203 443 (n 566843 313 (l 566221 137) (l 576767 83)) (n 589727 241 (l 585223 599) z))) (n 631951 163 (n 616711 149 (n 613183 383 (l 602527 461) (l 616201 101)) (n 627863 139 (l 622553 617) z)) (n 687103 101 (n 638591 199 (l 632783 191) (l 685651 773)) (n 698101 499 (l 695551 59) z))))) (n 971671 43 (n 845311 887 (n 761791 281 (n 750271 401 (n 737983 577 (l 721823 79) (l 749311 163)) (n 757123 47 (l 755407 547) z)) (n 824407 59 (n 822271 89 (l 788791 61) (l 823793 107)) (n 835231 523 (l 832651 109) z))) (n 920237 263 (n 869087 467 (n 862963 137 (l 854537 577) (l 866687 839)) (n 908227 227 (l 904031 67) z)) (n 944303 421 (n 933773 239 (l 929377 397) (l 941777 421)) (n 971647 229 (l 971623 401) z)))) (n 1070101 587 (n 999421 53 (n 984967 61 (n 975487 127 (l 971743 881) (l 975607 311)) (n 998911 967 (l 994117 43) z)) (n 1028323 463 (n 1015543 211 (l 1005167 443) (l 1015621 683)) (n 1056767 53 (l 1048511 487) z))) (n 1160191 569 (n 1133617 53 (n 1100551 463 (l 1081343 283) (l 1118693 317)) (n 1149541 997 (l 1135543 101) z)) (n 1184383 107 (n 1170431 347 (l 1169407 47) (l 1179407 859)) (n 1195903 331 (l 1186687 523) z))))))
def b3:NegativeTree.Tree :=
  let n:=NegativeTree.Tree.node
  let z:=NegativeTree.Tree.nil
  let l:=fun q d => n q d z z
  (n 2443603 59 (n 1670377 67 (n 1432747 131 (n 1303487 59 (n 1245031 353 (n 1220683 947 (l 1212223 401) (l 1226047 677)) (n 1303391 439 (l 1255703 509) z)) (n 1356863 761 (n 1340137 571 (l 1336147 1013) (l 1345391 443)) (n 1373503 1163 (l 1363471 659) z))) (n 1550063 907 (n 1522687 349 (n 1490563 739 (l 1488271 67) (l 1497583 97)) (n 1549633 839 (l 1523461 1193) z)) (n 1613567 1039 (n 1566871 773 (l 1552127 743) (l 1607623 593)) (n 1650661 271 (l 1621981 337) z)))) (n 1950967 479 (n 1774627 709 (n 1728931 1109 (n 1690111 701 (l 1674367 547) (l 1703623 509)) (n 1761007 991 (l 1737823 719) z)) (n 1859761 1249 (n 1809151 71 (l 1794047 797) (l 1847707 283)) (n 1872103 683 (l 1867027 61) z))) (n 2278621 349 (n 2096767 233 (n 1998847 991 (l 1970047 139) (l 2031607 587)) (n 2236447 619 (l 2118271 557) z)) (n 2357281 53 (n 2299201 317 (l 2289047 857) (l 2350261 401)) (n 2422003 223 (l 2415247 103) z))))) (n 3884743 593 (n 3348607 709 (n 2983423 53 (n 2518111 227 (n 2452217 59 (l 2451727 53) (l 2460391 1051)) (n 2883583 743 (l 2647423 467) z)) (n 3021583 47 (n 3002227 1277 (l 2988511 53) (l 3016603 97)) (n 3297631 1801 (l 3121147 937) z))) (n 3522047 379 (n 3485707 1619 (n 3454777 1543 (l 3400783 503) (l 3474943 509)) (n 3513343 281 (l 3502927 71) z)) (n 3699763 43 (n 3555583 1459 (l 3533083 691) (l 3657727 83)) (n 3796703 853 (l 3741763 571) z)))) (n 4904447 1019 (n 4120463 97 (n 4058623 1367 (n 3958321 71 (l 3932177 1733) (l 4027423 43)) (n 4103461 1483 (l 4063231 1567) z)) (n 4785727 701 (n 4393567 373 (l 4227071 829) (l 4640767 2069)) (n 4904191 929 (l 4824367 1061) z))) (n 5343931 1069 (n 5062627 1847 (n 5022911 73 (l 5016511 2207) (l 5023103 929)) (n 5294503 47 (l 5173043 1553) z)) (n 5458591 709 (n 5429407 337 (l 5381567 53) z) (n 5918707 317 (l 5859583 1381) z))))))
def b4:NegativeTree.Tree :=
  let n:=NegativeTree.Tree.node
  let z:=NegativeTree.Tree.nil
  let l:=fun q d => n q d z z
  (n 11702287 67 (n 7533893 97 (n 6339833 877 (n 6159631 1607 (n 6078847 1447 (n 5996531 1453 (l 5993443 881) (l 6046367 1747)) (n 6094811 1291 (l 6093847 1871) z)) (n 6291407 1873 (n 6242303 73 (l 6238207 107) (l 6290287 1019)) (n 6319967 1289 (l 6307583 53) z))) (n 6919291 61 (n 6864863 79 (n 6629653 59 (l 6558661 43) (l 6807811 773)) (n 6897391 47 (l 6897251 229) z)) (n 7267327 2663 (n 7135231 53 (l 7113523 1201) (l 7231481 2591)) (n 7452671 1193 (l 7273471 113) z)))) (n 9371647 2591 (n 8092213 43 (n 7991293 2647 (n 7534343 2617 (l 7534223 313) (l 7990783 59)) (n 8015263 107 (l 8011243 83) z)) (n 8781823 1973 (n 8538463 1301 (l 8125471 1321) (l 8650751 97)) (n 9069901 89 (l 8802347 263) z))) (n 10124341 59 (n 10045631 2671 (n 9478423 67 (l 9419743 53) (l 9841567 1979)) (n 10107661 2141 (l 10045823 2351) z)) (n 10970431 2003 (n 10743463 509 (l 10170367 1667) (l 10764287 67)) (n 11162623 59 (l 10990003 97) z))))) (n 16775167 1531 (n 13608367 89 (n 12302881 541 (n 12187403 53 (n 12008911 43 (l 11986943 83) (l 12185071 53)) (n 12189643 1867 (l 12187711 47) z)) (n 13384093 157 (n 12976351 773 (l 12455551 2053) (l 13192183 1039)) (n 13516861 2113 (l 13497943 101) z))) (n 15068441 73 (n 14350733 71 (n 13903871 1283 (l 13867003 127) (l 14350627 89)) (n 14847487 2633 (l 14462963 3209) z)) (n 15985951 1249 (n 15378577 67 (l 15138527 127) (l 15545983 83)) (n 16379903 61 (l 16082687 3449) z)))) (n 20215387 1289 (n 19130263 109 (n 18477391 2659 (n 17635243 197 (l 17165983 1051) (l 18321727 1381)) (n 18950143 43 (l 18726887 43) z)) (n 19299911 107 (n 19246333 1259 (l 19142911 53) (l 19261807 43)) (n 19616767 3347 (l 19522687 59) z))) (n 21528431 1669 (n 20594333 89 (n 20249087 43 (l 20225983 71) (l 20338687 1621)) (n 21359231 3943 (l 21308821 2819) z)) (n 23674831 199 (n 23443213 43 (l 21839527 1289) (l 23588863 113)) (n 24416383 59 (l 24376291 139) z))))))
def b5:NegativeTree.Tree :=
  let n:=NegativeTree.Tree.node
  let z:=NegativeTree.Tree.nil
  let l:=fun q d => n q d z z
  (n 53289727 1607 (n 38492647 61 (n 31457423 131 (n 27621151 3023 (n 27259543 53 (n 25984183 109 (l 25162751 787) (l 27000703 157)) (n 27264511 67 (l 27262897 59) z)) (n 30519877 101 (n 28174063 107 (l 28103743 2111) (l 28480511 107)) (n 31219711 107 (l 30760447 89) z))) (n 36562391 3343 (n 35747071 127 (n 32292853 179 (l 31913983 139) (l 33892351 109)) (n 36401887 131 (l 36336031 103) z)) (n 37604191 89 (n 37363903 61 (l 36568943 89) (l 37479727 47)) (n 38159371 59 (l 37741727 1087) z)))) (n 47955967 59 (n 41710127 173 (n 39657283 2579 (n 39235487 6217 (l 38769487 79) (l 39578911 59)) (n 41383123 79 (l 40435711 97) z)) (n 45771307 43 (n 43784071 3947 (l 42718463 67) (l 45345337 73)) (n 46850203 4729 (l 46820287 167) z))) (n 49863763 89 (n 48504067 1847 (n 48017407 229 (l 47971723 79) (l 48265663 47)) (n 48758011 227 (l 48755807 6841) z)) (n 51006247 4283 (n 50331583 1289 (l 50331263 97) (l 50716607 179)) (n 51939967 191 (l 51361567 4211) z))))) (n 75485183 107 (n 63951421 97 (n 56957951 59 (n 54090061 211 (n 53576671 71 (l 53533021 53) (l 53998367 4507)) (n 55751623 97 (l 55180987 71) z)) (n 62187007 109 (n 58853351 109 (l 58512931 73) (l 61514311 139)) (n 63417727 83 (l 62434663 179) z))) (n 71587343 61 (n 65621587 79 (n 64987063 53 (l 64565191 107) (l 65011207 89)) (n 70230031 2543 (l 68767367 79) z)) (n 74162131 271 (n 72566783 101 (l 72557011 103) (l 73915207 317)) (n 74733311 269 (l 74517503 7213) z)))) (n 97499707 9403 (n 87325087 1801 (n 79854043 73 (n 78599791 109 (l 75917311 8009) (l 78730963 67)) (n 84688171 173 (l 80858233 127) z)) (n 95929087 43 (n 92263333 149 (l 89289727 7213) (l 93646843 223)) (n 97009663 53 (l 96195557 71) z))) (n 106249063 8237 (n 102815743 47 (n 98423053 73 (l 97516823 127) (l 98548063 127)) (n 105517441 151 (l 105231397 59) z)) (n 114433063 7817 (n 113328703 47 (l 108134911 89) z) (n 117946123 61 (l 117706733 73) z))))))
def b6:NegativeTree.Tree :=
  let n:=NegativeTree.Tree.node
  let z:=NegativeTree.Tree.nil
  let l:=fun q d => n q d z z
  (n 262585333 89 (n 174030847 43 (n 134216671 229 (n 129046783 5881 (n 125837951 139 (n 122222263 6653 (l 122078881 47) (l 124312543 113)) (n 128287231 79 (l 127881031 47) z)) (n 131144287 149 (n 129999607 113 (l 129892351 227) (l 130597147 179)) (n 133168897 109 (l 131855767 151) z))) (n 156894271 11633 (n 150966911 8641 (n 146276303 131 (l 145306201 79) (l 149463871 307)) (n 155188951 67 (l 151879807 313) z)) (n 170864783 199 (n 161808287 127 (l 159382297 9967) (l 163266527 9817)) (n 172328137 463 (l 171537577 11779) z)))) (n 208845691 167 (n 193200127 47 (n 188179351 13477 (n 175113727 113 (l 174686983 337) (l 178780843 107)) (n 192381311 281 (l 191886781 6703) z)) (n 199752197 97 (n 195034757 73 (l 194527231 61) (l 196929247 6737)) (n 202866431 103 (l 199753727 109) z))) (n 241723463 13877 (n 230037343 97 (n 211042171 139 (l 210891091 61) (l 224183423 71)) (n 235413383 173 (l 231394523 9613) z)) (n 253317247 137 (n 251691211 167 (l 249738751 149) (l 252350143 127)) (n 262486927 131 (l 259999231 71) z))))) (n 470826527 509 (n 390067927 127 (n 316218823 283 (n 301989293 101 (n 292552331 359 (l 276069463 419) (l 292552607 43)) (n 308519753 137 (l 306146377 14447) z)) (n 389922383 139 (n 351797203 12289 (l 350223883 167) (l 381799423 109)) (n 390064127 89 (l 389998823 83) z))) (n 441441983 251 (n 402652387 43 (n 401604607 127 (l 397344767 73) (l 402513931 157)) (n 441426967 59 (l 405798137 431) z)) (n 450811903 373 (n 445508863 313 (l 444612607 389) (l 450767111 89)) (n 463192063 139 (l 455671903 43) z)))) (n 617152511 53 (n 552987223 409 (n 511640671 353 (n 482110561 239 (l 474151423 97) (l 497250157 12547)) (n 536870911 233 (l 515437903 15991) z)) (n 599708797 73 (n 593297407 61 (l 557951143 67) (l 599258111 8681)) (n 603978581 401 (l 600722503 107) z))) (n 790916887 331 (n 653082623 59 (n 637532383 419 (l 634471423 401) (l 646704313 101)) (n 787480423 103 (l 763875583 2389) z)) (n 852635647 271 (n 822863737 59 (l 805305343 211) (l 847896703 53)) (n 865079041 487 (l 863940863 53) z))))))
def b7:NegativeTree.Tree :=
  let n:=NegativeTree.Tree.node
  let z:=NegativeTree.Tree.nil
  let l:=fun q d => n q d z z
  (n 3800956927 743 (n 1431393631 53 (n 1050328927 61 (n 971931647 229 (n 917532571 263 (n 882847883 27107 (l 876449023 73) (l 892025983 83)) (n 918407683 47 (l 918384377 461) z)) (n 1040187391 79 (n 1025951743 269 (l 977777557 97) (l 1032056863 53)) (n 1049733211 53 (l 1048302847 53) z))) (n 1293932911 263 (n 1215168511 571 (n 1161063971 67 (l 1145397503 59) (l 1198522343 467)) (n 1233367423 67 (l 1224727423 359) z)) (n 1377827111 28393 (n 1377679871 73 (l 1295846023 21587) (l 1377681407 617)) (n 1424229511 131 (l 1386831871 223) z)))) (n 2015567551 61 (n 1610600423 71 (n 1596688831 127 (n 1498431931 557 (l 1498349311 131) (l 1503133507 223)) (n 1597826623 20521 (l 1596981247 67) z)) (n 1894230907 223 (n 1741868047 571 (l 1741553663 569) (l 1836684307 73)) (n 1955452273 337 (l 1895819983 263) z))) (n 2775257503 479 (n 2285358463 53 (n 2096615327 59 (l 2046819967 47) (l 2096618767 569)) (n 2415900671 59 (l 2340407807 263) z)) (n 3455473663 269 (n 3246381491 101 (l 3221218303 227) (l 3429079501 17359)) (n 3531390791 83 (l 3456096607 71) z))))) (n 33285736447 101 (n 10368306271 853 (n 6748513567 113 (n 5184120191 641 (n 4643684327 281 (l 4160225281 383) (l 4932502591 439)) (n 5904850687 43 (l 5770652287 293) z)) (n 9720817663 149 (n 7883398141 733 (l 7278619063 1621) (l 8578138111 1693)) (n 10120836247 571 (l 9797894143 277) z))) (n 18924662423 73 (n 12882542207 59 (n 12517876411 709 (l 11732626063 163) (l 12817756351 43)) (n 15550491743 137 (l 13496987747 193) z)) (n 25435113973 1597 (n 21990637567 479 (l 20276270743 97) (l 24961351691 83)) (n 26994081791 61 (l 25762439683 761) z)))) (n 201325488127 73 (n 73721544703 157 (n 50870227951 43 (n 37966254127 47 (l 37962451013 857) (l 44727876223 59)) (n 59818691263 61 (l 52249427623 109) z)) (n 149786394623 103 (n 78374130943 2137 (l 75492161587 1549) (l 137430302563 257)) (n 176342995991 383 (l 151002179791 97) z))) (n 911304187903 113 (n 484897991911 149 (n 268366734463 89 (l 221190815743 47) (l 271253510911 223)) (n 824531877823 269 (l 732957420457 73) z)) (n 2821491514271 191 (n 1636379416591 59 (l 1501780670947 89) z) (n 25563494346751 89 (l 4793155186943 719) z))))))
def exceptions:NegativeTree.Tree :=
  let n:=NegativeTree.Tree.node
  (n 5961103 61 (n 375211 61 (n 113653 89 b0 b1) (n 1206091 653 b2 b3)) (n 120861743 107 (n 24638527 43 b4 b5) (n 865079167 823 b6 b7)))
set_option maxHeartbeats 10000000 in
def exceptions_valid:valid exceptions = true:=by
  decide +kernel
def modulus:Nat:=7680710151079288332522893470247702713919600521107171134671221262680565652750105702685207993461704517175716060822639178620114410909588464683210032958759364042349419711317017404177289808368387811027224566023665097012945549623762838964249432189764761897754164512960033695734796414735579888971595109462309541939886178731596875229735876932412013046166193471287909324099461162703530726606750432520769043649887203995403011540959897733400185731547465411735849653057706678487860501652975067319460953222795063320417526248348708689995436165695367927748640732766774272605328573803235312535600795383085638217914458965943055249130608330150271657099423538481682160730945229667071257807815667099105034135768838483070179970702393891150187181460006082926539146466905005845789457265321525734583136397873965671536777090260374980328775296653233059229946129683775003787049596228740828559796038497088721581377031223556754649798139024547014699776267703685539705604279035407088875446170518329031554693036541193393935384507186622649085084296130157437583852912954487806365938180353079020677882709190626920382632260011130307422175568324383709060427246671647254260127386112388218198798382884309051458495085733921518277490149900014164445527132195012886555287630083139247280819196133461039925596967478343215118470859208932574097155386280309044737911816737985069641010222113325907972653260483403465942173247543233423020748697122258747875457523849269159502807918407905838745945439156525489390736685011381344329796446527001219497163531789319157641877423864005631972004383181035296564748783499076639315136759263490822299417951355411282352433665131757554178925628618402638020433487990675370224513731664074284726568469399739467178009934215371580916157835448077024198785285245179017786036955210349025183285080705012497132942122581440822633107694934330380717013651870500635165494342099446028149506081662609029818964677135592135194380506923518826225525033385823611262781014675659520479931376405425584112835771581916818177275975291666841996929443790408840003030108124466379729369402484445962800700209067739261062188572489097341972327192846272351933143424534751613624581791257661930766707074204940511397303638813835886772220042904784926900337049240475382627159977121760103665138472648947419523874469614640721813968370339961341580732195273324089696625864301260156828401830900006014724742860559255390294396390470262244928913493716153055562920021139809935876903333367806358294921414783294950619958814875321398350427674122257843189199064651957856768224009054732183569933276438879879892733902726193419526750301703590917030826962961907317868088322357525017811739405061159704121649850346014858871392555903779398526724984693539225876784698947304739621958700577640324758615661517870033914504958761503425824219950040807428718804076943682366276537769285206537006828436556196590649661074419843575668499462693706981352346346993217675677932329719749649118255756597762797807174859233327419807004538025304983778723094242597334297960535474873148190865012806869503261255872045218001548674706065602910178247563375358980004608714498518250308102149350014788218028154775563149469875054938368185756927138189620133217583766241031536103272840380194324970908846828619520942859025860374941844031097790351121700692720057115349159433433241895085085840500238125357102295497031885409404727656187370157271335384631479018713288338811308666321916200488299359056261880022975736063210806213710224555680950714053212196183425852002090645565979556233008248089013079891609289826780771202968870951179059432961706197850669103385406972260454275400219066015300418507320086414420776204261574420779736350092774988966582229954536221884602334708520494597827110421042499684259690225839251715054037490000354403412562332747955245874779374434587594731007150484955316504085030322007879767647249841158795237435484349236721766489003068535385752472321330776957146092826050272274993261459859777993380187470339520361242869296088958709258202970893119873627955505868953601477644731118740094283821337161024846468496299371353223813220385151221310565039433800356631868897827523868525294393472150249172870929054450903153032598116828854116785348600817418955327152931221480437405302737982060784103646727162291719856895084892718885472083309272828054978350859247193366036122576298470852249748864351031074072521154234895296801106509054829711233199507115951262928471041266326988447918998747845829772312393615458623170705289989274067149427401628018575324962444798154251977188962999709566929433219832413484188415382192253389042450636985266190392096542712537683886841441269768132272487502597846274847692816629252702954987165046821086993528980077687942893122777054904935466589606045440619773317781460388722205685633607043359771363316997256311203405620180877772090946460611439561950550758675120203840391285495384162874227794550386617460811457496650641579902497666077533752261167463252371759219137574348254711844453196316233898275035477741708652892749035891285511051901488691010199859665361601884077993639198955058371642857454564452277607935209446993476658314538189010031609610318446370116610217661517580736995079803669341604158771561104786728245111531326156115214543771721217249703639745010023934638152814625535331730688785225143942618681605414268129515621606874433336219062148093812075988556553299303818065384088601972484588670873775070281810699174542960473170
def primePass (x:Nat):Bool:=GcdExceptionFilter.primePass modulus exceptions x
def primePass_true {x:Nat} (hx:x.Prime):primePass x = true :=
  GcdExceptionFilter.primePass_true modulus exceptions exceptions_valid hx
end GcdExceptionData
namespace FastLog
def force {α:Type} (n:Nat) (f:Nat → α):α :=
  match n with
  | 0 => f 0
  | k + 1 => f (k + 1)
theorem force_eq {α:Type} (n:Nat) (f:Nat → α):force n f = f n:=by
  cases n <;> rfl
def fastLog (n:Nat):Nat :=
  force n fun n =>
  cond (Nat.blt n 18446744073709551616)
    (cond (Nat.blt n 4294967296)
    (cond (Nat.blt n 65536)
      (cond (Nat.blt n 256)
        (cond (Nat.blt n 16)
          (cond (Nat.blt n 4)
            (cond (Nat.blt n 2)
              0
              1)
            (cond (Nat.blt n 8)
              2
              3))
          (cond (Nat.blt n 64)
            (cond (Nat.blt n 32)
              4
              5)
            (cond (Nat.blt n 128)
              6
              7)))
        (cond (Nat.blt n 4096)
          (cond (Nat.blt n 1024)
            (cond (Nat.blt n 512)
              8
              9)
            (cond (Nat.blt n 2048)
              10
              11))
          (cond (Nat.blt n 16384)
            (cond (Nat.blt n 8192)
              12
              13)
            (cond (Nat.blt n 32768)
              14
              15))))
      (cond (Nat.blt n 16777216)
        (cond (Nat.blt n 1048576)
          (cond (Nat.blt n 262144)
            (cond (Nat.blt n 131072)
              16
              17)
            (cond (Nat.blt n 524288)
              18
              19))
          (cond (Nat.blt n 4194304)
            (cond (Nat.blt n 2097152)
              20
              21)
            (cond (Nat.blt n 8388608)
              22
              23)))
        (cond (Nat.blt n 268435456)
          (cond (Nat.blt n 67108864)
            (cond (Nat.blt n 33554432)
              24
              25)
            (cond (Nat.blt n 134217728)
              26
              27))
          (cond (Nat.blt n 1073741824)
            (cond (Nat.blt n 536870912)
              28
              29)
            (cond (Nat.blt n 2147483648)
              30
              31)))))
    (cond (Nat.blt n 281474976710656)
      (cond (Nat.blt n 1099511627776)
        (cond (Nat.blt n 68719476736)
          (cond (Nat.blt n 17179869184)
            (cond (Nat.blt n 8589934592)
              32
              33)
            (cond (Nat.blt n 34359738368)
              34
              35))
          (cond (Nat.blt n 274877906944)
            (cond (Nat.blt n 137438953472)
              36
              37)
            (cond (Nat.blt n 549755813888)
              38
              39)))
        (cond (Nat.blt n 17592186044416)
          (cond (Nat.blt n 4398046511104)
            (cond (Nat.blt n 2199023255552)
              40
              41)
            (cond (Nat.blt n 8796093022208)
              42
              43))
          (cond (Nat.blt n 70368744177664)
            (cond (Nat.blt n 35184372088832)
              44
              45)
            (cond (Nat.blt n 140737488355328)
              46
              47))))
      (cond (Nat.blt n 72057594037927936)
        (cond (Nat.blt n 4503599627370496)
          (cond (Nat.blt n 1125899906842624)
            (cond (Nat.blt n 562949953421312)
              48
              49)
            (cond (Nat.blt n 2251799813685248)
              50
              51))
          (cond (Nat.blt n 18014398509481984)
            (cond (Nat.blt n 9007199254740992)
              52
              53)
            (cond (Nat.blt n 36028797018963968)
              54
              55)))
        (cond (Nat.blt n 1152921504606846976)
          (cond (Nat.blt n 288230376151711744)
            (cond (Nat.blt n 144115188075855872)
              56
              57)
            (cond (Nat.blt n 576460752303423488)
              58
              59))
          (cond (Nat.blt n 4611686018427387904)
            (cond (Nat.blt n 2305843009213693952)
              60
              61)
            (cond (Nat.blt n 9223372036854775808)
              62
              63))))))
    (Nat.log2 n)
set_option maxHeartbeats 4000000 in
def fastLog_eq (n:Nat):fastLog n = Nat.log2 n:=by
  by_cases hn:n = 0
  · subst n
    rfl
  unfold fastLog
  rw [force_eq]
  simp only [Bool.cond_eq_ite,Nat.blt_eq]
  split_ifs <;> try rfl
  all_goals
    symm
    apply (Nat.log2_eq_iff hn).mpr
    norm_num
    omega
end FastLog
namespace CompactSearch
def force {α:Type} (n:Nat) (f:Nat → α):α :=
  match n with
  | 0 => f 0
  | k+1 => f (k+1)
@[simp] def force_eq {α:Type} (n:Nat) (f:Nat → α):force n f = f n:=by
  cases n <;> rfl
def primePass (x:Nat):Bool:=GcdExceptionData.primePass x
def cheapPass (x:Nat):Bool :=
  Bool.and (Nat.ble 2 x)
    ([2,3,5,7,11,13,17,19,23,29,31,37,41].all fun p =>
      Bool.or (Bool.not (Nat.beq (Nat.mod x p) 0)) (Nat.beq x p))
def charge (x:Nat):Nat :=
  if x % 3 == 2 || (x % 8 == 3 && BadRed.eligible x) then 1 else 0
def potential (c:Nat) (rts:List Nat):Nat:=c + (rts.map charge).sum
def prod (l:List Nat):Nat:=l.foldl (· * ·) 1
def numerator (rts:List Nat) (L:Nat):Nat :=
  prod (rts.map fun r => max L (2*r-1) + 1)
def denominator (rts:List Nat) (L:Nat):Nat :=
  prod (rts.map fun r => max L (2*r-1) - 1)
def tailOK (rts:List Nat) (c n d L:Nat):Bool :=
  let P:=2^(FastLog.fastLog L + 1)
  n * P * numerator rts L * (L+1)^c * (128*2^95) ≤
    d * (P-4) * denominator rts L * (L-1)^c * (243*2^95-128)
def upper (rts:List Nat) (c n d:Nat):Nat → Nat → Option Nat
  | 0,_ => none
  | fuel+1,L => force L fun L =>
    if tailOK rts c n d L then some L else upper rts c n d fuel (2*L)
def refineUpper (rts:List Nat) (c n d:Nat):Nat → Nat → Nat → Nat
  | 0,_,hi => hi
  | fuel+1,lo,hi =>
    if hi-lo ≤ max 1 (hi/1024) then hi else
    force ((lo+hi)/2) fun mid =>
    if tailOK rts c n d mid then refineUpper rts c n d fuel lo mid
    else refineUpper rts c n d fuel mid hi
def subsets (bound:Nat):List Nat → Nat → List Nat → List (Nat × List Nat)
  | [],D,S => [(D,S)]
  | r::rs,D,S =>
    force D fun D =>
    subsets bound rs D S ++
      if 2*D*r ≤ bound+1 then subsets bound rs (D*r) (r::S) else []
def candidates (rts:List Nat) (c L X:Nat):List (Nat × Nat × List Nat) :=
  (subsets X rts 1 []).flatMap fun (D,S) =>
    (List.range (c+1)).flatMap fun j =>
      force (3^j*D) fun m =>
      force (FastLog.fastLog ((L+1)/m)) fun lo =>
      (List.range (FastLog.fastLog ((X+1)/m) + 1 - lo)).filterMap fun i =>
        force (lo+i) fun b =>
        force (2^b*m-1) fun q =>
        if b > 0 && L ≤ q && q ≤ X &&
            !([2,3,23,137,547].contains q) && cheapPass q &&
            3 ≤ potential (c-j) (q :: rts.filter (fun r => !S.contains r)) &&
            primePass q then some (q,j,S) else none
def run (required:Nat):Nat → List Nat → Nat → Nat → Nat → Nat → Bool → Bool
  | 0,_,_,_,_,_,_ => false
  | fuel+1,rts,c,L,n,d,seen =>
    force n fun n => force d fun d => force L fun L =>
    if (!seen && required < L) || potential c rts < 3 || 243*d < 128*n then true else
    if (243*2^95-128)*d ≤ (128*2^95)*n then false else
    let base:=L
    if tailOK rts c n d base then true else
    match upper rts c n d 100 (2*base) with
    | none => false
    | some hi =>
      force (refineUpper rts c n d 2 (max L (hi/2)) hi) fun X =>
      if X < L || !tailOK rts c n d X then false else
      let X:=if seen then X else min X required
      (candidates rts c L X).all fun (q,j,S) =>
        let rts':=q :: rts.filter (fun r => !S.contains r)
        if potential (c-j) rts' < 3 then true else
        run required fuel rts' (c-j) (q+1) (n*(q+1)) (d*q) (seen || q == required)
end CompactSearch
namespace CompactSearch
def primePass_true {x:Nat} (hx:x.Prime):primePass x = true :=
  GcdExceptionData.primePass_true hx
end CompactSearch
namespace CompactSearch
def prod_eq (l:List ℕ):prod l = l.prod:=by
  exact List.prod_eq_foldl.symm
def prod_pos (l:List ℕ) (hl:∀ r ∈ l,0 < r):0 < l.prod:=by
  induction l with
  | nil => simp
  | cons r rs ih =>
    rw [List.prod_cons]
    exact Nat.mul_pos (hl r (by simp)) (ih (fun x hx => hl x (by simp [hx])))
def subsets_filtered (bound:ℕ) (p:ℕ → Bool) :
    ∀ (l:List ℕ) (D:ℕ) (S:List ℕ),
      (∀ r ∈ l,0 < r) →
      2 * D * (l.filter p).prod ≤ bound + 1 →
      (D * (l.filter p).prod,(l.filter p).reverse ++ S) ∈ subsets bound l D S:=by
  intro l
  induction l with
  | nil => intro D S hl hb; simp [subsets]
  | cons r rs ih =>
    intro D S hl hb
    simp only [subsets,force_eq]
    have hrs:∀ x ∈ rs,0 < x:=fun x hx => hl x (by simp [hx])
    have hprod:0 < (rs.filter p).prod:=prod_pos _ (fun x hx => hrs x (List.mem_filter.mp hx).1)
    cases hp:p r with
    | false =>
      simp only [List.filter_cons,hp,Bool.false_eq_true,↓reduceIte] at hb ⊢
      apply List.mem_append_left
      exact ih D S hrs hb
    | true =>
      simp only [List.filter_cons,hp,↓reduceIte,List.prod_cons] at hb
      have hb':2 * D * r ≤ bound + 1:=by nlinarith
      have hi:=ih (D*r) (r::S) hrs (by simpa only [Nat.mul_assoc] using hb)
      apply List.mem_append_right
      rw [if_pos hb']
      simpa only [List.filter_cons,hp,↓reduceIte,List.prod_cons,
        List.reverse_cons,List.append_assoc,List.singleton_append,Nat.mul_assoc] using hi
def log2_mono {m n:Nat} (h:m ≤ n):m.log2 ≤ n.log2:=by
  simpa only [Nat.log2_eq_log_two] using (Nat.log_mono_right (b:=2) h)
def cheapPass_of_primePass {q:Nat} (h:primePass q = true) :
    cheapPass q = true:=by
  unfold primePass GcdExceptionData.primePass GcdExceptionFilter.primePass at h
  rw [Bool.and_eq_true,Bool.and_eq_true] at h
  rw [cheapPass,Bool.and_eq_true]
  exact ⟨h.1,h.2.1⟩
def candidates_complete {rts S:List ℕ} {c L X q j b D:ℕ}
    (hS:(D,S) ∈ subsets X rts 1 []) (hD:0 < D)
    (hj:j ≤ c) (hb:0 < b) (he:q + 1 = 2^b * (3^j * D))
    (hL:L ≤ q) (hX:q ≤ X)
    (hban:q ∉ [2,3,23,137,547])
    (hchild:3 ≤ potential (c-j) (q :: rts.filter (fun r => !S.contains r)))
    (hpass:primePass q = true) :
    (q,j,S) ∈ candidates rts c L X:=by
  have hm:0 < 3^j * D:=Nat.mul_pos (by positivity) hD
  have hpow:2^b ≤ (X+1)/(3^j*D):=by
    apply (Nat.le_div_iff_mul_le hm).mpr
    omega
  have hhi:b ≤ Nat.log2 ((X+1)/(3^j*D)):=by
    have hp:0 < 2^b:=by positivity
    exact (Nat.le_log2 (by omega)).mpr hpow
  have hquot:(L+1)/(3^j*D) ≤ 2^b:=by
    apply Nat.div_le_of_le_mul
    rw [Nat.mul_comm (3^j*D),← he]
    omega
  have hlo:Nat.log2 ((L+1)/(3^j*D)) ≤ b:=by
    simpa only [Nat.log2_two_pow] using log2_mono hquot
  rw [candidates,List.mem_flatMap]
  refine ⟨(D,S),hS,?_⟩
  rw [List.mem_flatMap]
  refine ⟨j,List.mem_range.mpr (by omega),?_⟩
  simp only [force_eq,FastLog.fastLog_eq]
  rw [List.mem_filterMap]
  refine ⟨b - Nat.log2 ((L+1)/(3^j*D)),?_,?_⟩
  · apply List.mem_range.mpr
    omega
  have hbi:Nat.log2 ((L+1)/(3^j*D)) + (b - Nat.log2 ((L+1)/(3^j*D))) = b:=by omega
  have hq:2^b*(3^j*D)-1 = q:=by omega
  have hcontains:[2,3,23,137,547].contains q = false:=by
    simpa using hban
  have hcheap:=cheapPass_of_primePass hpass
  simp only [hbi,hq,hb,hL,hX,hchild,hcheap,decide_true,hpass,
    hcontains,Bool.not_false,Bool.and_true,if_true]
end CompactSearch
namespace CompactSearch
open Finset NormalizedForest
structure Inv (Q:Finset ℕ) (required L:ℕ) (rts:List ℕ)
    (c n d:ℕ) (seen:Bool):Prop where
  nodup:rts.Nodup
  mem:∀ r,r ∈ rts ↔ r ∈ roots Q L
  hn:n = ∏ p ∈ below Q L,(p+1)
  hd:d = ∏ p ∈ below Q L,p
  hc:(∑ p ∈ below Q L,(p+1).factorization 3) + c = 4
  hs:seen = true ↔ required ∈ below Q L
  hL:4 ≤ L
def Inv.rho_eq {Q:Finset ℕ} (h:Config Q) {required L c n d:ℕ}
    {rts:List ℕ} {seen:Bool} (i:Inv Q required L rts c n d seen) :
    rho (below Q L) = (n:ℚ)/d ∧ 0 < d:=by
  have hp:∀ p ∈ below Q L,0 < p :=
    fun p hp => (h.prime p (mem_below.mp hp).1).pos
  refine ⟨?_,?_⟩
  · rw [i.hn,i.hd]
    push_cast
    unfold rho
    rw [← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro p hp'
    have hp0:(p:ℚ) ≠ 0:=by exact_mod_cast (hp p hp').ne'
    field_simp
  · rw [i.hd]
    exact Finset.prod_pos hp
def Inv.tail_budget {Q:Finset ℕ} (h:Config Q) {required L c n d:ℕ}
    {rts:List ℕ} {seen:Bool} (i:Inv Q required L rts c n d seen) :
    ∑ p ∈ Q.filter (L ≤ ·),(p+1).factorization 3 ≤ c:=by
  have hs:=Finset.sum_filter_add_sum_filter_not Q (fun p => p < L)
    (fun p => (p+1).factorization 3)
  simp only [not_lt] at hs
  have hi:=i.hc
  have hb:=h.budget
  unfold below at hi
  omega
def Inv.advance {Q:Finset ℕ} {required L L' c n d:ℕ}
    {rts:List ℕ} {seen:Bool} (i:Inv Q required L rts c n d seen)
    (hLL:L ≤ L') (hno:∀ y ∈ Q,L ≤ y → L' ≤ y) :
    Inv Q required L' rts c n d seen:=by
  have hb:below Q L' = below Q L:=by
    ext y
    simp only [mem_below]
    constructor
    · rintro ⟨hy,hyL⟩
      exact ⟨hy,by by_contra hn; have:=hno y hy (by omega); omega⟩
    · rintro ⟨hy,hyL⟩
      exact ⟨hy,by omega⟩
  have hr:roots Q L' = roots Q L:=by unfold roots; rw [hb]
  exact ⟨i.nodup,by rw [hr]; exact i.mem,by rw [hb]; exact i.hn,
    by rw [hb]; exact i.hd,by rw [hb]; exact i.hc,
    by rw [hb]; exact i.hs,i.hL.trans hLL⟩
def Inv.step {Q:Finset ℕ} (h:Config Q) {required L c n d x j:ℕ}
    {rts S:List ℕ} {seen:Bool} (i:Inv Q required L rts c n d seen)
    (hx:x ∈ Q) (hLx:L ≤ x) (hmin:∀ y ∈ Q,L ≤ y → x ≤ y)
    (hS:∀ r,r ∈ S ↔ r ∈ kids Q x) (hj:j = (x+1).factorization 3) :
    Inv Q required (x+1) (x :: rts.filter (fun r => !S.contains r))
      (c-j) (n*(x+1)) (d*x) (seen || x == required):=by
  have hb:=below_succ hx hLx hmin
  have hr:=roots_succ h hx hLx hmin
  have hxn:x ∉ below Q L:=by rw [mem_below]; omega
  have hxr:x ∉ rts:=by
    intro hh
    have hh':=(mem_roots.mp ((i.mem x).mp hh)).1.2
    omega
  refine ⟨?_,?_,?_,?_,?_,?_,by have:=i.hL; omega⟩
  · exact List.nodup_cons.mpr ⟨fun hh => hxr (List.mem_filter.mp hh).1,i.nodup.filter _⟩
  · intro r
    rw [hr]
    simp only [List.mem_cons,List.mem_filter,Bool.not_eq_true',
      List.contains_eq_mem,decide_eq_false_iff_not,i.mem,hS,
      Finset.mem_insert,Finset.mem_sdiff]
  · rw [hb,Finset.prod_insert hxn,i.hn]
    exact Nat.mul_comm _ _
  · rw [hb,Finset.prod_insert hxn,i.hd]
    exact Nat.mul_comm _ _
  · rw [hb,Finset.sum_insert hxn,← hj]
    have hcap:=remaining_budget h hx hLx hmin
    have hi:=i.hc
    omega
  · rw [hb]
    simp only [Bool.or_eq_true,beq_iff_eq,i.hs,Finset.mem_insert]
    tauto
def Inv.potential_eq {Q:Finset ℕ} {required L c n d:ℕ}
    {rts:List ℕ} {seen:Bool} (i:Inv Q required L rts c n d seen) :
    potential c rts = NormalizedForest.potential charge Q L:=by
  have hr:rts.toFinset = roots Q L:=by
    ext r
    simpa only [List.mem_toFinset] using i.mem r
  have hc:c = 4 - ∑ p ∈ below Q L,(p+1).factorization 3:=by
    have:=i.hc
    omega
  unfold potential NormalizedForest.potential
  rw [hc,← List.sum_toFinset _ i.nodup,hr]
end CompactSearch
namespace CompactSearch
open Finset NormalizedForest
def next_candidate {Q:Finset ℕ} (h:Config Q) {required L c n d x X:ℕ}
    {rts:List ℕ} {seen:Bool} (i:Inv Q required L rts c n d seen)
    (hpot:∀ M,3 ≤ NormalizedForest.potential charge Q M)
    (hx:x ∈ Q) (hLx:L ≤ x) (hmin:∀ y ∈ Q,L ≤ y → x ≤ y)
    (hX:x ≤ X) (hban:x ∉ [2,3,23,137,547]) (hpass:primePass x = true) :
    ∃ S:List ℕ,(x,(x + 1).factorization 3,S) ∈ candidates rts c L X ∧
      (∀ r,r ∈ S ↔ r ∈ kids Q x):=by
  let pred:ℕ → Bool:=fun r => decide (r ∈ kids Q x)
  let t:=rts.filter pred
  have hmem:∀ r,r ∈ t ↔ r ∈ kids Q x:=by
    intro r
    change r ∈ rts.filter pred ↔ _
    simp only [List.mem_filter,pred,decide_eq_true_eq]
    refine ⟨And.right,fun hr => ⟨?_,hr⟩⟩
    exact (i.mem r).mpr (kids_sub_roots h hx hLx hmin hr)
  have hfin:t.toFinset = kids Q x:=by
    ext r
    simpa only [List.mem_toFinset] using hmem r
  have hnodup:t.Nodup:=i.nodup.filter pred
  have hprod:t.prod = ∏ r ∈ kids Q x,r:=by
    rw [← hfin]
    symm
    simpa only [List.map_id'] using (List.prod_toFinset (fun r:ℕ => r) hnodup)
  have hrts:∀ r ∈ rts,0 < r:=by
    intro r hr
    exact (h.prime r (mem_roots.mp ((i.mem r).mp hr)).1.1).pos
  have hprodpos:0 < t.prod:=prod_pos _ (fun r hr => hrts r (List.mem_filter.mp hr).1)
  obtain ⟨b,hb,he⟩:=h.succ_eq_pos hx
  rw [← hprod] at he
  have hj:(x + 1).factorization 3 ≤ c:=by
    have hc:=remaining_budget h hx hLx hmin
    have hi:=i.hc
    omega
  have htwo:2 ≤ 2 ^ b:=by
    have hp:=Nat.pow_le_pow_right (by decide:0 < 2) hb
    simpa only [pow_one] using hp
  have hdp:t.prod ≤ 3 ^ (x + 1).factorization 3 * t.prod :=
    Nat.le_mul_of_pos_left _ (by positivity)
  have hbnd:2 * 1 * t.prod ≤ X + 1:=by
    have hp:=Nat.mul_le_mul htwo hdp
    rw [← he] at hp
    omega
  have hsub:(t.prod,t.reverse) ∈ subsets X rts 1 []:=by
    simpa only [one_mul,List.append_nil] using
      (subsets_filtered X pred rts 1 [] hrts hbnd)
  have hrev:∀ r,r ∈ t.reverse ↔ r ∈ kids Q x:=by
    intro r
    simpa only [List.mem_reverse] using hmem r
  have inext:=i.step h hx hLx hmin hrev rfl
  have hchild:3 ≤ potential (c-(x+1).factorization 3)
      (x :: rts.filter (fun r => !t.reverse.contains r)):=by
    rw [inext.potential_eq]
    exact hpot (x+1)
  exact ⟨t.reverse,candidates_complete hsub hprodpos hj hb he hLx hX hban hchild hpass,hrev⟩
end CompactSearch
namespace CompactSearch
open NormalizedForest
def prod_eq_listProd (l:List ℕ):prod l = l.prod:=by
  exact List.prod_eq_foldl.symm
def denominator_pos {L:ℕ} (hL:4 ≤ L) (rts:List ℕ) :
    0 < denominator rts L:=by
  induction rts with
  | nil => simp [denominator,prod_eq_listProd]
  | cons r rs ih =>
    have ha:0 < max L (2*r-1) - 1:=by
      have:=le_max_left L (2*r-1)
      omega
    simpa only [denominator,prod_eq_listProd,List.map_cons,List.prod_cons] using
      Nat.mul_pos ha ih
def g_as_ratio {L:ℕ} (hL:4 ≤ L) (r:ℕ) :
    g L r = ((max L (2*r-1) + 1:ℕ):ℚ) /
      ((max L (2*r-1) - 1:ℕ):ℚ):=by
  have ha:1 ≤ max L (2*r-1):=by
    have:=le_max_left L (2*r-1)
    omega
  simp only [g,hh,aa,Nat.cast_add,Nat.cast_one,Nat.cast_sub ha]
def list_g_ratio {L:ℕ} (hL:4 ≤ L) (rts:List ℕ) :
    (rts.map (g L)).prod = (numerator rts L:ℚ) / (denominator rts L:ℚ):=by
  induction rts with
  | nil => simp [numerator,denominator,prod_eq_listProd]
  | cons r rs ih =>
    simp only [List.map_cons,List.prod_cons,g_as_ratio hL,ih]
    simp only [numerator,denominator,prod_eq_listProd,List.map_cons,
      List.prod_cons,Nat.cast_mul]
    exact div_mul_div_comm _ _ _ _
def tailOK_sound {rts:List ℕ} {c n d L:ℕ}
    (hL:4 ≤ L) (hd:0 < d) (hok:tailOK rts c n d L = true) :
    (n:ℚ) / d * (rts.map (g L)).prod * mm L * hh (L:ℚ)^c ≤
      (243:ℚ) / 128 - 1 / 2^95:=by
  have hP:4 < PP L:=lt_of_le_of_lt hL (PP_gt L)
  have hL1:1 ≤ L:=by omega
  have hP4:4 ≤ PP L:=by omega
  have hden:0 < denominator rts L:=denominator_pos hL rts
  have hLq:(0:ℚ) < (L:ℚ) - 1:=by
    have h:(1:ℚ) < (L:ℚ):=by exact_mod_cast (show 1 < L by omega)
    linarith
  have hPq:(0:ℚ) < (PP L:ℚ) - 4:=by
    have h:(4:ℚ) < (PP L:ℚ):=by exact_mod_cast hP
    linarith
  have hdq:(0:ℚ) < (d:ℚ):=by exact_mod_cast hd
  have hDq:(0:ℚ) < (denominator rts L:ℚ):=by exact_mod_cast hden
  have hdenQ:(0:ℚ) < (d:ℚ) * ((PP L:ℚ) - 4) *
      (denominator rts L:ℚ) * ((L:ℚ)-1)^c :=
    mul_pos (mul_pos (mul_pos hdq hPq) hDq) (pow_pos hLq _)
  have hscale:(0:ℚ) < ((128 * 2^95:ℕ):ℚ):=by norm_num
  have hconst:(243:ℚ) / 128 - 1 / 2^95 =
      ((243 * 2^95 - 128:ℕ):ℚ) / ((128 * 2^95:ℕ):ℚ):=by norm_num
  have hnat:n * PP L * numerator rts L * (L+1)^c * (128*2^95) ≤
      d * (PP L-4) * denominator rts L * (L-1)^c * (243*2^95-128):=by
    simpa only [tailOK,FastLog.fastLog_eq,PP,decide_eq_true_eq] using hok
  have hrat:(n:ℚ) * (PP L:ℚ) * (numerator rts L:ℚ) *
      ((L:ℚ)+1)^c * ((128*2^95:ℕ):ℚ) ≤
      (d:ℚ) * ((PP L:ℚ)-4) * (denominator rts L:ℚ) *
      ((L:ℚ)-1)^c * ((243*2^95-128:ℕ):ℚ):=by
    have hh:((n * PP L * numerator rts L * (L+1)^c * (128*2^95):ℕ):ℚ) ≤
        ((d * (PP L-4) * denominator rts L * (L-1)^c * (243*2^95-128):ℕ):ℚ) :=
      Nat.cast_le.mpr hnat
    simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one,
      Nat.cast_sub hP4,Nat.cast_sub hL1,Nat.cast_ofNat] using hh
  rw [list_g_ratio hL,mm,mf,hh,div_pow,hconst]
  have hid:(n:ℚ) / d * ((numerator rts L:ℚ) / (denominator rts L:ℚ)) *
      ((PP L:ℚ) / ((PP L:ℚ)-4)) * (((L:ℚ)+1)^c / ((L:ℚ)-1)^c) =
      ((n:ℚ) * (PP L:ℚ) * (numerator rts L:ℚ) * ((L:ℚ)+1)^c) /
      ((d:ℚ) * ((PP L:ℚ)-4) * (denominator rts L:ℚ) * ((L:ℚ)-1)^c):=by
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  rw [hid]
  apply (div_le_div_iff₀ hdenQ hscale).mpr
  calc _ ≤ (d:ℚ) * ((PP L:ℚ)-4) * (denominator rts L:ℚ) *
        ((L:ℚ)-1)^c * ((243*2^95-128:ℕ):ℚ):=hrat
    _ = _:=mul_comm _ _
end CompactSearch
namespace CompactSearch
open Finset NormalizedForest
def limit:ℚ:=243/128 - 1/2^95
def tail_closes {Q:Finset ℕ} (h:Config Q) {required L c n d:ℕ}
    {rts:List ℕ} {seen:Bool} (i:Inv Q required L rts c n d seen)
    (ht:tailOK rts c n d L = true):rho Q ≤ limit:=by
  obtain ⟨hρ,hd⟩:=i.rho_eq h
  have hb:=tail_bound h _ L c i.hL le_rfl (i.tail_budget h)
  have hr:roots Q L = rts.toFinset:=by
    ext r
    simpa only [List.mem_toFinset] using (i.mem r).symm
  rw [hr,List.prod_toFinset _ i.nodup,hρ] at hb
  exact hb.trans (tailOK_sound i.hL hd ht)
def ratio_over {n d:ℕ} (hd:0 < d) (hr:243*d < 128*n) :
    (243:ℚ)/128 < (n:ℚ)/d:=by
  have hdq:(0:ℚ) < d:=by exact_mod_cast hd
  have hrq:(243:ℚ)*d < 128*n:=by exact_mod_cast hr
  apply (div_lt_div_iff₀ (by norm_num) hdq).mpr
  nlinarith
def ratio_below {n d:ℕ} (hd:0 < d)
    (hr:¬ (243*2^95-128)*d ≤ (128*2^95)*n) :
    (n:ℚ)/d < limit:=by
  have hdq:(0:ℚ) < d:=by exact_mod_cast hd
  have hrq:(128*(2:ℚ)^95)*n < (243*(2:ℚ)^95-128)*d:=by
    norm_num at hr ⊢
    exact_mod_cast hr
  unfold limit
  rw [div_lt_iff₀ hdq]
  norm_num at hrq ⊢
  linarith
def run_contradiction {Q:Finset ℕ} (h:Config Q) {required:ℕ}
    (hp:required ∈ Q) (hban:∀ x ∈ Q,x ∉ [2,3,23,137,547])
    (hpass:∀ x ∈ Q,primePass x = true)
    (hpot:∀ L,3 ≤ NormalizedForest.potential charge Q L)
    (hlo:limit < rho Q) (hhi:rho Q ≤ (243:ℚ)/128) :
    ∀ fuel rts c L n d seen,
      Inv Q required L rts c n d seen →
      run required fuel rts c L n d seen = true → False:=by
  intro fuel
  induction fuel with
  | zero =>
    intro rts c L n d seen i hr
    simp only [run,Bool.false_eq_true] at hr
  | succ fuel ih =>
    intro rts c L n d seen i hr
    obtain ⟨hρ,hd⟩:=i.rho_eq h
    have hmon:rho (below Q L) ≤ rho Q:=rho_mono (Finset.filter_subset _ _)
    rw [run] at hr
    simp only [force_eq] at hr
    by_cases hstop:(!seen && decide (required < L) || decide (potential c rts < 3) ||
        decide (243*d < 128*n)) = true
    · simp only [Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',
        decide_eq_true_eq] at hstop
      rcases hstop with (⟨hs,hreq⟩ | hsmall) | hbig
      · have hs':=i.hs.mpr (mem_below.mpr ⟨hp,hreq⟩)
        simp [hs] at hs'
      · have hb:=hpot L
        rw [← i.potential_eq] at hb
        omega
      · have hg:=ratio_over hd hbig
        rw [← hρ] at hg
        exact (not_lt_of_ge (hmon.trans hhi)) hg
    rw [if_neg hstop] at hr
    by_cases hnear:(243*2^95-128)*d ≤ (128*2^95)*n
    · rw [if_pos hnear] at hr
      cases hr
    rw [if_neg hnear] at hr
    by_cases htail:tailOK rts c n d L = true
    · exact (not_le_of_gt hlo) (tail_closes h i htail)
    rw [if_neg htail] at hr
    have hpartial:(n:ℚ)/d < limit:=ratio_below hd hnear
    cases hu:upper rts c n d 100 (2*L) with
    | none => simp [hu] at hr
    | some hi =>
      simp only [hu] at hr
      let X:=refineUpper rts c n d 2 (max L (hi/2)) hi
      change (if X < L || !tailOK rts c n d X then false else _) = true at hr
      by_cases hguard:(decide (X < L) || !tailOK rts c n d X) = true
      · rw [if_pos hguard] at hr
        cases hr
      rw [if_neg hguard] at hr
      have hXL:L ≤ X:=by
        by_contra hn
        exact hguard (by simp [show X < L by omega])
      have hTX:tailOK rts c n d X = true:=by
        cases ht:tailOK rts c n d X
        · exact False.elim (hguard (by simp [ht]))
        · rfl
      have hne:(Q.filter (L ≤ ·)).Nonempty:=by
        by_contra hn
        have he:Q.filter (L ≤ ·) = ∅:=Finset.not_nonempty_iff_eq_empty.mp hn
        have hb:below Q L = Q:=by
          ext y
          rw [mem_below]
          constructor
          · exact And.left
          · intro hy
            refine ⟨hy,?_⟩
            by_contra hyL
            have hym:y ∈ Q.filter (L ≤ ·):=mem_filter.mpr ⟨hy,by omega⟩
            rw [he] at hym
            exact notMem_empty y hym
        rw [hb] at hρ
        linarith
      let x:=(Q.filter (L ≤ ·)).min' hne
      have hxF:x ∈ Q.filter (L ≤ ·):=Finset.min'_mem _ hne
      have hx:x ∈ Q:=(mem_filter.mp hxF).1
      have hLx:L ≤ x:=(mem_filter.mp hxF).2
      have hmin:∀ y ∈ Q,L ≤ y → x ≤ y :=
        fun y hy hLy => Finset.min'_le _ y (mem_filter.mpr ⟨hy,hLy⟩)
      have hxX:x ≤ X:=by
        by_contra hn
        have iX:=i.advance hXL (fun y hy hLy => le_trans (by omega) (hmin y hy hLy))
        exact (not_le_of_gt hlo) (tail_closes h iX hTX)
      let Y:=if seen then X else min X required
      have hxY:x ≤ Y:=by
        cases hs:seen
        · have hreqL:L ≤ required:=by
            by_contra hn
            have hs':=i.hs.mpr (mem_below.mpr ⟨hp,by omega⟩)
            simp [hs] at hs'
          have hxreq:=hmin required hp hreqL
          simpa [Y,hs] using le_min hxX hxreq
        · simpa [Y,hs] using hxX
      obtain ⟨S,hScand,hSkids⟩:=next_candidate h i hpot hx hLx hmin hxY (hban x hx) (hpass x hx)
      have hnext:=(List.all_eq_true.mp hr) _ hScand
      dsimp only at hnext
      have inext:=i.step h hx hLx hmin hSkids rfl
      by_cases hsmall:potential (c-(x+1).factorization 3)
          (x :: rts.filter (fun r => !S.contains r)) < 3
      · have hb:=hpot (x+1)
        rw [← inext.potential_eq] at hb
        omega
      · rw [if_neg hsmall] at hnext
        exact ih _ _ _ _ _ _ inext hnext
def init_inv {Q:Finset ℕ} (h:Config Q) (required:ℕ) :
    Inv Q required 5 [] 4 1 1 false:=by
  have hb:below Q 5 = ∅:=by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro q hq
    obtain ⟨hqQ,hq5⟩:=mem_below.mp hq
    have hq2:=(h.prime q hqQ).two_le
    have hq3:=h.ne_three q hqQ
    obtain ⟨a,ha⟩:=h.odd hqQ
    omega
  refine ⟨by simp,?_,?_,?_,?_,?_,by omega⟩
  · intro r
    simp [roots,hb]
  · rw [hb]; simp
  · rw [hb]; simp
  · rw [hb]; simp
  · rw [hb]; simp
def run_gap {Q:Finset ℕ} (h:Config Q) {required:ℕ}
    (hp:required ∈ Q) (hban:∀ x ∈ Q,x ∉ [2,3,23,137,547])
    (hpass:∀ x ∈ Q,primePass x = true)
    (hpot:∀ L,3 ≤ NormalizedForest.potential charge Q L)
    (hhi:rho Q ≤ (243:ℚ)/128)
    {fuel:ℕ} (hr:run required fuel [] 4 5 1 1 false = true):rho Q ≤ limit:=by
  by_contra hn
  exact run_contradiction h hp hban hpass hpot (lt_of_not_ge hn) hhi
    fuel [] 4 5 1 1 false (init_inv h required) hr
def init_inv_no5 {Q:Finset ℕ} (h:Config Q) (h5:5 ∉ Q) (required:ℕ) :
    Inv Q required 6 [] 4 1 1 false:=by
  have hb:below Q 6 = ∅:=by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro q hq
    obtain ⟨hqQ,hq6⟩:=mem_below.mp hq
    have hq2:=(h.prime q hqQ).two_le
    have hq3:=h.ne_three q hqQ
    have hq5:q ≠ 5:=by intro he; subst q; exact h5 hqQ
    obtain ⟨a,ha⟩:=h.odd hqQ
    omega
  refine ⟨by simp,?_,?_,?_,?_,?_,by omega⟩
  · intro r
    simp [roots,hb]
  · rw [hb]; simp
  · rw [hb]; simp
  · rw [hb]; simp
  · rw [hb]; simp
def run_gap_no5 {Q:Finset ℕ} (h:Config Q) (h5:5 ∉ Q) {required:ℕ}
    (hp:required ∈ Q) (hban:∀ x ∈ Q,x ∉ [2,3,23,137,547])
    (hpass:∀ x ∈ Q,primePass x = true)
    (hpot:∀ L,3 ≤ NormalizedForest.potential charge Q L)
    (hhi:rho Q ≤ (243:ℚ)/128)
    {fuel:ℕ} (hr:run required fuel [] 4 6 1 1 false = true):rho Q ≤ limit:=by
  by_contra hn
  exact run_contradiction h hp hban hpass hpot (lt_of_not_ge hn) hhi
    fuel [] 4 6 1 1 false (init_inv_no5 h h5 required) hr
end CompactSearch
namespace ChunkCore
variable {S:Type}
def eval (g:S → Bool):Option (List (Option S)) → Bool
  | none => false
  | some l => l.all fun
    | none => true
    | some s => g s
def walk (step:S → Option (List (Option S))):Nat → S → Bool
  | 0,_ => false
  | fuel+1,s => eval (walk step fuel) (step s)
def cut (step:S → Option (List (Option S))) (hole:S → Bool):Nat → S → Bool
  | 0,_ => false
  | fuel+1,s => if hole s then true else eval (cut step hole fuel) (step s)
def eval_mono {f g:S → Bool} (h:∀ s,f s = true → g s = true)
    {o:Option (List (Option S))} (ho:eval f o = true):eval g o = true:=by
  cases o with
  | none => simp [eval] at ho
  | some l =>
    rw [eval,List.all_eq_true] at ho ⊢
    intro o hom
    cases o with
    | none => rfl
    | some s => exact h s (ho _ hom)
def walk_mono_one (step:S → Option (List (Option S))) :
    ∀ fuel s,walk step fuel s = true → walk step (fuel+1) s = true:=by
  intro fuel
  induction fuel with
  | zero => intro s hs; simp [walk] at hs
  | succ fuel ih =>
    intro s hs
    rw [walk] at hs ⊢
    exact eval_mono ih hs
def walk_mono (step:S → Option (List (Option S))) {f g:Nat}
    (hfg:f ≤ g) {s:S} (hs:walk step f s = true):walk step g s = true:=by
  obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le hfg
  clear hfg
  induction k with
  | zero => simpa using hs
  | succ k ih =>
    simpa only [Nat.add_assoc] using walk_mono_one step (f+k) s ih
def cut_extend (step:S → Option (List (Option S))) (hole:S → Bool)
    (F:Nat) (hholes:∀ s,hole s = true → walk step F s = true) :
    ∀ fuel s,cut step hole fuel s = true → walk step (fuel+F) s = true:=by
  intro fuel
  induction fuel with
  | zero => intro s hs; simp [cut] at hs
  | succ fuel ih =>
    intro s hs
    rw [cut] at hs
    by_cases hh:hole s = true
    · exact walk_mono step (by omega) (hholes s hh)
    · rw [if_neg hh] at hs
      have he:=eval_mono ih hs
      rw [show fuel+1+F = (fuel+F)+1 by omega,walk]
      exact he
def walk_eq (step:S → Option (List (Option S))) (run:Nat → S → Bool)
    (hzero:∀ s,run 0 s = false)
    (hsucc:∀ fuel s,run (fuel+1) s = eval (run fuel) (step s)) :
    ∀ fuel s,walk step fuel s = run fuel s:=by
  intro fuel
  induction fuel with
  | zero => intro s; rw [walk,hzero]
  | succ fuel ih =>
    intro s
    rw [walk,hsucc]
    have hf:walk step fuel = run fuel:=funext ih
    rw [hf]
end ChunkCore
namespace CompactSearch
def forceList {α:Type} (xs:List Nat) (f:List Nat → α):α :=
  match xs with
  | [] => f []
  | x :: xs => force x fun x => forceList xs fun xs => f (x :: xs)
@[simp] def forceList_eq {α:Type} (xs:List Nat) (f:List Nat → α) :
    forceList xs f = f xs:=by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih =>
    rw [forceList,force_eq]
    exact ih (fun ys => f (x :: ys))
structure State where
  rts:List Nat
  c:Nat
  L:Nat
  n:Nat
  d:Nat
  seen:Bool
def runState (required fuel:Nat) (s:State):Bool :=
  run required fuel s.rts s.c s.L s.n s.d s.seen
def oneStep (required:Nat):State → Option (List (Option State))
  | ⟨rts,c,L,n,d,seen⟩ =>
    force n fun n => force d fun d => force L fun L => force c fun c =>
    forceList rts fun rts =>
    if (!seen && required < L) || potential c rts < 3 || 243*d < 128*n then some [] else
    if (243*2^95-128)*d ≤ (128*2^95)*n then none else
    if tailOK rts c n d L then some [] else
    match upper rts c n d 100 (2*L) with
    | none => none
    | some hi =>
      force (refineUpper rts c n d 2 (max L (hi/2)) hi) fun X =>
      if X < L || !tailOK rts c n d X then none else
      let X:=if seen then X else min X required
      some ((candidates rts c L X).map fun (q,j,S) =>
        let rts':=q :: rts.filter (fun r => !S.contains r)
        if potential (c-j) rts' < 3 then none else
        some ⟨rts',c-j,q+1,n*(q+1),d*q,seen || q == required⟩)
def evalStep (required fuel:Nat):Option (List (Option State)) → Bool
  | none => false
  | some l => l.all fun
    | none => true
    | some s => runState required fuel s
def step_all {α:Type} (l:List α) (b:α → Prop) [DecidablePred b] (f:α → State)
    (required fuel:Nat) :
    evalStep required fuel (some (l.map fun x => if b x then none else some (f x))) =
      l.all (fun x => if b x then true else runState required fuel (f x)):=by
  simp only [evalStep,List.all_map]
  congr 1
  funext x
  dsimp only [Function.comp_def]
  by_cases h:b x <;> simp only [h,↓reduceIte]
def run_succ_eq (required fuel:Nat) (s:State) :
    runState required (fuel+1) s = evalStep required fuel (oneStep required s):=by
  cases s with
  | mk rts c L n d seen =>
    simp only [runState,run,oneStep,force_eq,forceList_eq]
    split_ifs <;> try rfl
    all_goals
      cases hu:upper rts c n d 100 (2*L) with
      | none => rfl
      | some hi =>
        dsimp only
        split_ifs <;> try rfl
        rw [step_all]
        rfl
def walk_eq_runState (required fuel:Nat) (s:State) :
    ChunkCore.walk (oneStep required) fuel s = runState required fuel s:=by
  apply ChunkCore.walk_eq (oneStep required) (runState required)
  · intro s
    rfl
  · intro fuel s
    have he:evalStep required fuel = ChunkCore.eval (runState required fuel):=by
      funext o
      cases o with
      | none => rfl
      | some l =>
        simp only [evalStep,ChunkCore.eval]
        congr 1
        funext x
        cases x <;> rfl
    rw [← he]
    exact run_succ_eq required fuel s
end CompactSearch
namespace CompactSearch
def eqRoots:List Nat → List Nat → Bool
  | [],[] => true
  | x :: xs,y :: ys => Bool.and (Nat.beq x y) (eqRoots xs ys)
  | _,_ => false
def eqRoots_iff (xs ys:List Nat):eqRoots xs ys = true ↔ xs = ys:=by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [eqRoots]
  | cons x xs ih =>
    cases ys with
    | nil => simp [eqRoots]
    | cons y ys => simp only [eqRoots,Bool.and_eq_true,Nat.beq_eq,ih,List.cons.injEq]
def bool_eq_iff (a b:Bool):cond a b (Bool.not b) = true ↔ a = b:=by
  cases a <;> cases b <;> decide
def eqState (s t:State):Bool :=
  Bool.and (eqRoots s.rts t.rts)
    (Bool.and (Nat.beq s.c t.c)
      (Bool.and (Nat.beq s.L t.L)
        (Bool.and (Nat.beq s.n t.n)
          (Bool.and (Nat.beq s.d t.d) (cond s.seen t.seen (Bool.not t.seen))))))
def eqState_iff (s t:State):eqState s t = true ↔ s = t:=by
  cases s
  cases t
  simp only [eqState,Bool.and_eq_true,Nat.beq_eq,eqRoots_iff,bool_eq_iff,
    State.mk.injEq]
def hole (holes:List State) (s:State):Bool:=holes.any (eqState s)
def hole_iff (holes:List State) (s:State):hole holes s = true ↔ s ∈ holes:=by
  simp only [hole,List.any_eq_true,eqState_iff]
  constructor
  · rintro ⟨t,ht,hst⟩
    exact hst ▸ ht
  · intro hs
    exact ⟨s,hs,rfl⟩
def cut_extend_list (step:State → Option (List (Option State)))
    (holes:List State) (F:Nat)
    (hholes:∀ s ∈ holes,ChunkCore.walk step F s = true)
    (fuel:Nat) (s:State)
    (hc:ChunkCore.cut step (hole holes) fuel s = true) :
    ChunkCore.walk step (fuel+F) s = true:=by
  exact ChunkCore.cut_extend step (hole holes) F
    (fun t ht => hholes t ((hole_iff holes t).mp ht)) fuel s hc
def stateOf (selected roots:List Nat) (c:Nat) (seen:Bool):State :=
  ⟨roots,c,Nat.succ (selected.foldl max 4),
    (selected.map Nat.succ).foldl Nat.mul 1,
    selected.foldl Nat.mul 1,seen⟩
end CompactSearch
namespace CompactSearch
structure Certificate (required:Nat) where
  state:State
  fuel:Nat
  checked:ChunkCore.walk (oneStep required) fuel state = true
def fuelBound {required:Nat}:List (Certificate required) → Nat
  | [] => 0
  | c :: cs => max c.fuel (fuelBound cs)
def fuel_le_bound {required:Nat} {c:Certificate required}
    {cs:List (Certificate required)} (hc:c ∈ cs):c.fuel ≤ fuelBound cs:=by
  induction cs with
  | nil => cases hc
  | cons a as ih =>
    rcases List.mem_cons.mp hc with rfl | h
    · exact Nat.le_max_left _ _
    · exact (ih h).trans (Nat.le_max_right _ _)
def certify {required:Nat} (cs:List (Certificate required))
    (fuel:Nat) (s:State)
    (hc:ChunkCore.cut (oneStep required) (hole (cs.map Certificate.state)) fuel s = true) :
    Certificate required :=
  ⟨s,fuel + fuelBound cs,by
    apply cut_extend_list (oneStep required) (cs.map Certificate.state) (fuelBound cs)
    · intro t ht
      obtain ⟨c,hc,rfl⟩:=List.mem_map.mp ht
      exact ChunkCore.walk_mono (oneStep required) (fuel_le_bound hc) c.checked
    · exact hc⟩
@[simp] def certify_state {required:Nat} (cs:List (Certificate required))
    (fuel:Nat) (s:State)
    (hc:ChunkCore.cut (oneStep required) (hole (cs.map Certificate.state)) fuel s = true) :
    (certify cs fuel s hc).state = s:=rfl
end CompactSearch
namespace CompactSearch
def allCandidates (rts:List Nat) (c L X:Nat)
    (f:Nat × Nat × List Nat → Bool):Bool :=
  (subsets X rts 1 []).all fun (D,S) =>
    (List.range (c+1)).all fun j =>
      force (3^j*D) fun m =>
      force (FastLog.fastLog ((L+1)/m)) fun lo =>
      (List.range (FastLog.fastLog ((X+1)/m) + 1 - lo)).all fun i =>
        force (lo+i) fun b =>
        force (2^b*m-1) fun q =>
        if b > 0 && L ≤ q && q ≤ X &&
            !([2,3,23,137,547].contains q) && cheapPass q &&
            3 ≤ potential (c-j) (q :: rts.filter (fun r => !S.contains r)) &&
            primePass q then f (q,j,S) else true
def allCandidates_eq (rts:List Nat) (c L X:Nat)
    (f:Nat × Nat × List Nat → Bool) :
    allCandidates rts c L X f = (candidates rts c L X).all f:=by
  simp only [allCandidates,candidates,force_eq,List.all_flatMap,List.all_filterMap]
  congr 1
  funext ds
  rcases ds with ⟨D,S⟩
  congr 1
  funext j
  congr 1
  funext i
  split_ifs <;> rfl
def runH (required:Nat) (hole:State → Bool) :
    Nat → List Nat → Nat → Nat → Nat → Nat → Bool → Bool
  | 0,_,_,_,_,_,_ => false
  | fuel+1,rts,c,L,n,d,seen =>
    force n fun n => force d fun d => force L fun L => force c fun c =>
    forceList rts fun rts =>
    if hole ⟨rts,c,L,n,d,seen⟩ then true else
    if (!seen && required < L) || potential c rts < 3 || 243*d < 128*n then true else
    if (243*2^95-128)*d ≤ (128*2^95)*n then false else
    if tailOK rts c n d L then true else
    match upper rts c n d 100 (2*L) with
    | none => false
    | some hi =>
      force (refineUpper rts c n d 2 (max L (hi/2)) hi) fun X =>
      if X < L || !tailOK rts c n d X then false else
      let X:=if seen then X else min X required
      allCandidates rts c L X fun (q,j,S) =>
        let rts':=q :: rts.filter (fun r => !S.contains r)
        if potential (c-j) rts' < 3 then true else
        runH required hole fuel rts' (c-j) (q+1) (n*(q+1)) (d*q)
          (seen || q == required)
def eval_map_ite {α:Type} (l:List α) (b:α → Prop)
    [DecidablePred b] (f:α → State) (g:State → Bool) :
    ChunkCore.eval g (some (l.map fun x => if b x then none else some (f x))) =
      l.all (fun x => if b x then true else g (f x)):=by
  simp only [ChunkCore.eval,List.all_map]
  congr 1
  funext x
  dsimp only [Function.comp_def]
  by_cases h:b x <;> simp only [h,↓reduceIte]
def runH_succ_eq (required:Nat) (hole:State → Bool) (fuel:Nat) (s:State) :
    runH required hole (fuel+1) s.rts s.c s.L s.n s.d s.seen =
      if hole s then true else ChunkCore.eval
        (fun t => runH required hole fuel t.rts t.c t.L t.n t.d t.seen)
        (oneStep required s):=by
  cases s with
  | mk rts c L n d seen =>
    simp only [runH,oneStep,force_eq,forceList_eq]
    split_ifs <;> try rfl
    all_goals
      cases hu:upper rts c n d 100 (2*L) with
      | none => rfl
      | some hi =>
        dsimp only
        split_ifs <;> try rfl
        rw [allCandidates_eq,eval_map_ite]
def cut_eq_runH (required:Nat) (hole:State → Bool) (fuel:Nat) (s:State) :
    ChunkCore.cut (oneStep required) hole fuel s =
      runH required hole fuel s.rts s.c s.L s.n s.d s.seen:=by
  induction fuel generalizing s with
  | zero => rfl
  | succ fuel ih =>
    rw [ChunkCore.cut,runH_succ_eq required hole fuel s]
    have hf:ChunkCore.cut (oneStep required) hole fuel =
        fun t => runH required hole fuel t.rts t.c t.L t.n t.d t.seen:=funext ih
    rw [hf]
end CompactSearch
namespace CompactSearch
def allRange:Nat → (Nat → Bool) → Bool
  | 0,_ => true
  | n+1,f => allRange n f && f n
def allRange_eq (n:Nat) (f:Nat → Bool) :
    allRange n f = (List.range n).all f:=by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [allRange,List.range_succ,List.all_append,
      List.all_cons,List.all_nil,Bool.and_true,ih]
def allSubsets (bound:Nat) :
    List Nat → Nat → List Nat → (Nat × List Nat → Bool) → Bool
  | [],D,S,f => f (D,S)
  | r::rs,D,S,f =>
    force D fun D =>
    allSubsets bound rs D S f &&
      if 2*D*r ≤ bound+1 then allSubsets bound rs (D*r) (r::S) f else true
def allSubsets_eq (bound:Nat) (rts:List Nat) (D:Nat) (S:List Nat)
    (f:Nat × List Nat → Bool) :
    allSubsets bound rts D S f = (subsets bound rts D S).all f:=by
  induction rts generalizing D S with
  | nil => simp only [allSubsets,subsets,List.all_cons,List.all_nil,Bool.and_true]
  | cons r rs ih =>
    simp only [allSubsets,subsets,force_eq,List.all_append,ih]
    split <;> rfl
def allCandidatesCPS (rts:List Nat) (c L X:Nat)
    (f:Nat × Nat × List Nat → Bool):Bool :=
  allSubsets X rts 1 [] fun (D,S) =>
    allRange (c+1) fun j =>
      force (3^j*D) fun m =>
      force (FastLog.fastLog ((L+1)/m)) fun lo =>
      allRange (FastLog.fastLog ((X+1)/m) + 1 - lo) fun i =>
        force (lo+i) fun b =>
        force (2^b*m-1) fun q =>
        if b > 0 && L ≤ q && q ≤ X &&
            !([2,3,23,137,547].contains q) && cheapPass q &&
            3 ≤ potential (c-j) (q :: rts.filter (fun r => !S.contains r)) &&
            primePass q then f (q,j,S) else true
def allCandidatesCPS_eq (rts:List Nat) (c L X:Nat)
    (f:Nat × Nat × List Nat → Bool) :
    allCandidatesCPS rts c L X f = allCandidates rts c L X f:=by
  simp only [allCandidatesCPS,allCandidates,allSubsets_eq,allRange_eq]
def runHCPS (required:Nat) (hole:State → Bool) :
    Nat → List Nat → Nat → Nat → Nat → Nat → Bool → Bool
  | 0,_,_,_,_,_,_ => false
  | fuel+1,rts,c,L,n,d,seen =>
    force n fun n => force d fun d => force L fun L => force c fun c =>
    forceList rts fun rts =>
    if hole ⟨rts,c,L,n,d,seen⟩ then true else
    if (!seen && required < L) || potential c rts < 3 || 243*d < 128*n then true else
    if (243*2^95-128)*d ≤ (128*2^95)*n then false else
    if tailOK rts c n d L then true else
    match upper rts c n d 100 (2*L) with
    | none => false
    | some hi =>
      force (refineUpper rts c n d 2 (max L (hi/2)) hi) fun X =>
      if X < L || !tailOK rts c n d X then false else
      let X:=if seen then X else min X required
      allCandidatesCPS rts c L X fun (q,j,S) =>
        let rts':=q :: rts.filter (fun r => !S.contains r)
        if potential (c-j) rts' < 3 then true else
        runHCPS required hole fuel rts' (c-j) (q+1) (n*(q+1)) (d*q)
          (seen || q == required)
def runHCPS_eq (required:Nat) (hole:State → Bool) (fuel:Nat)
    (rts:List Nat) (c L n d:Nat) (seen:Bool) :
    runHCPS required hole fuel rts c L n d seen =
      runH required hole fuel rts c L n d seen:=by
  induction fuel generalizing rts c L n d seen with
  | zero => rfl
  | succ fuel ih =>
    simp only [runHCPS,runH,force_eq,forceList_eq,allCandidatesCPS_eq,ih] <;> rfl
end CompactSearch
namespace FastTailProducts
def maxB (a b:Nat):Nat:=cond (Nat.ble a b) b a
def rootsBelow (rts:List Nat) (L:Nat):Bool :=
  rts.all fun r => Nat.ble (Nat.sub (Nat.mul 2 r) 1) L
def numerator (rts:List Nat) (L:Nat):Nat :=
  (rts.map fun r => Nat.succ (maxB L (Nat.sub (Nat.mul 2 r) 1))).foldl Nat.mul 1
def denominator (rts:List Nat) (L:Nat):Nat :=
  (rts.map fun r => Nat.sub (maxB L (Nat.sub (Nat.mul 2 r) 1)) 1).foldl Nat.mul 1
def plain (rts:List Nat) (c n d L P S K:Nat):Bool :=
  Nat.ble
    (Nat.mul (Nat.mul (Nat.mul (Nat.mul n P) (numerator rts L))
      (Nat.pow (Nat.succ L) c)) S)
    (Nat.mul (Nat.mul (Nat.mul (Nat.mul d (Nat.sub P 4)) (denominator rts L))
      (Nat.pow (Nat.sub L 1) c)) K)
def optimized (rts:List Nat) (c n d L P S K:Nat):Bool :=
  cond (rootsBelow rts L)
    (Nat.ble
      (Nat.mul (Nat.mul (Nat.mul n P)
        (Nat.pow (Nat.succ L) (Nat.add rts.length c))) S)
      (Nat.mul (Nat.mul (Nat.mul d (Nat.sub P 4))
        (Nat.pow (Nat.sub L 1) (Nat.add rts.length c))) K))
    (plain rts c n d L P S K)
def maxB_eq_left {a b:Nat} (h:b ≤ a):maxB a b = a:=by
  unfold maxB
  cases hb:Nat.ble a b with
  | false => rfl
  | true =>
    have hab:a ≤ b:=Nat.le_of_ble_eq_true hb
    have hba:b = a:=Nat.le_antisymm h hab
    simpa only [Bool.cond_true] using hba
def foldl_const (rts:List Nat) (x a:Nat) :
    (rts.map fun _ => x).foldl Nat.mul a = a * x ^ rts.length:=by
  induction rts generalizing a with
  | nil => simp
  | cons r rs ih =>
    simp only [List.map_cons,List.foldl_cons,List.length_cons,ih,Nat.pow_succ]
    change (a*x) * x^rs.length = a * (x^rs.length*x)
    rw [Nat.mul_assoc,Nat.mul_comm x (x^rs.length)]
def numerator_eq_pow {rts:List Nat} {L:Nat}
    (h:rootsBelow rts L = true):numerator rts L = (L+1)^rts.length:=by
  have hr:∀ r ∈ rts,Nat.sub (Nat.mul 2 r) 1 ≤ L:=by
    simpa only [rootsBelow,List.all_eq_true,Nat.ble_eq] using h
  have hm :
      (rts.map fun r => Nat.succ (maxB L (Nat.sub (Nat.mul 2 r) 1))) =
      rts.map (fun _ => L+1):=by
    apply List.map_congr_left
    intro r hmem
    rw [maxB_eq_left (hr r hmem)]
  unfold numerator
  rw [hm,foldl_const,Nat.one_mul]
def denominator_eq_pow {rts:List Nat} {L:Nat}
    (h:rootsBelow rts L = true):denominator rts L = (L-1)^rts.length:=by
  have hr:∀ r ∈ rts,Nat.sub (Nat.mul 2 r) 1 ≤ L:=by
    simpa only [rootsBelow,List.all_eq_true,Nat.ble_eq] using h
  have hm :
      (rts.map fun r => Nat.sub (maxB L (Nat.sub (Nat.mul 2 r) 1)) 1) =
      rts.map (fun _ => L-1):=by
    apply List.map_congr_left
    intro r hmem
    rw [maxB_eq_left (hr r hmem)]
    rfl
  unfold denominator
  rw [hm,foldl_const,Nat.one_mul]
def optimized_eq_plain (rts:List Nat) (c n d L P S K:Nat) :
    optimized rts c n d L P S K = plain rts c n d L P S K:=by
  cases h:rootsBelow rts L with
  | false => simp only [optimized,h,Bool.cond_false]
  | true =>
    have hp (a m n:Nat):Nat.pow a (Nat.add m n) = Nat.mul (Nat.pow a m) (Nat.pow a n):=by
      change a ^ (m+n) = a^m * a^n
      exact Nat.pow_add a m n
    have hm (a b c:Nat):Nat.mul (Nat.mul a b) c = Nat.mul a (Nat.mul b c):=by
      change (a*b)*c = a*(b*c)
      exact Nat.mul_assoc a b c
    simp only [optimized,h,Bool.cond_true,plain,numerator_eq_pow h,
      denominator_eq_pow h,hp,hm] <;> rfl
end FastTailProducts
namespace PowerAdvice
inductive Tree where
  | nil:Tree
  | node (key bound:Nat) (good:List Nat) (left right:Tree):Tree
def lookup (m:Nat):Tree → Option (Nat × List Nat)
  | .nil => none
  | .node key bound good left right =>
      cond (Nat.beq m key) (some (bound,good))
        (cond (Nat.blt m key) (lookup m left) (lookup m right))
def data:Tree :=
  (.node 256667 20 [2,6,12,14] (.node 8213 28 [12] (.node 823 32 [11] (.node 141 27 [1,2,7,10,11,13] (.node 43 49 [7,31] (.node 13 28 [3,7,23] (.node 9 36 [1,3,7,13,15,21,36] (.node 3 49 [0,1,2,3,4,6,7,11,18,34,38,43] (.node 1 54 [2,3,5,7,13,17,19,31] .nil .nil) .nil) (.node 11 37 [2,26] .nil .nil)) (.node 31 40 [1,5,7,11,13,23,33,35,37] (.node 19 33 [1,3,5,21] .nil .nil) (.node 37 35 [1] .nil .nil))) (.node 93 30 [3,4,7,10,15,18,19,24,27] (.node 61 29 [3,5,9,13,17,19,25] (.node 47 40 [4,14] .nil .nil) (.node 73 34 [7,11,19] .nil .nil)) (.node 127 40 [25] (.node 103 34 [3,7,11,19] .nil .nil) (.node 129 44 [1,3,4,5,8,9,12,16,28] .nil .nil)))) (.node 517 29 [1,13,17] (.node 381 34 [1,2,7,9,11,17,21,27] (.node 219 27 [7] (.node 191 33 [] .nil .nil) (.node 309 30 [1,4,5,7,8,28] .nil .nil)) (.node 387 30 [1,6,16,21,28] (.node 383 37 [2,8,12,16] .nil .nil) (.node 487 20 [5] .nil .nil))) (.node 617 31 [2,4,8,14] (.node 607 24 [1,5,21] (.node 559 19 [1,7,13,17] .nil .nil) (.node 611 20 [6,10,18] .nil .nil)) (.node 803 26 [12,16] (.node 761 29 [22] .nil .nil) (.node 817 27 [9,13,21] .nil .nil))))) (.node 3193 24 [7,11] (.node 1663 30 [11,15] (.node 1397 27 [12,18] (.node 1213 23 [19] (.node 893 20 [2,20] .nil .nil) (.node 1333 35 [3,11,31,35] .nil .nil)) (.node 1531 24 [1,5,7,11,21] (.node 1523 28 [2,14,24] .nil .nil) (.node 1591 29 [1,19,21] .nil .nil))) (.node 2413 26 [] (.node 2021 33 [10,18,26] (.node 1951 25 [3,7,11,17,21,23] .nil .nil) (.node 2101 29 [1,5,7,11,13,17] .nil .nil)) (.node 2867 23 [2,6,14,18,20] (.node 2623 24 [3,7,19] .nil .nil) (.node 3139 28 [1,3,5,11,15,25] .nil .nil)))) (.node 6063 21 [2,4,20] (.node 4429 29 [7,19] (.node 3999 25 [3,16,19,24,25] (.node 3937 22 [1,13] .nil .nil) (.node 4213 24 [3,15,19] .nil .nil)) (.node 5461 35 [7,11,25,35] (.node 4841 22 [6,14] .nil .nil) (.node 5969 25 [] .nil .nil))) (.node 7067 19 [14] (.node 6143 31 [2,8,12,14] (.node 6091 24 [5,11,19,23] .nil .nil) (.node 6787 28 [17] .nil .nil)) (.node 7933 22 [3,7] (.node 7747 21 [1,13] .nil .nil) (.node 8191 28 [1,5,7] .nil .nil)))))) (.node 35767 24 [] (.node 16381 28 [11] (.node 11467 21 [] (.node 9343 36 [15] (.node 9053 24 [4] (.node 8977 19 [] .nil .nil) (.node 9271 21 [1,3,15] .nil .nil)) (.node 9661 27 [] (.node 9417 22 [6,9,13,18,22] .nil .nil) (.node 9887 33 [10,16,18,20,32] .nil .nil))) (.node 13183 30 [] (.node 11903 17 [8] (.node 11651 19 [] .nil .nil) (.node 13081 26 [1,17] .nil .nil)) (.node 15583 18 [7] (.node 13287 25 [1,2,8,10] .nil .nil) (.node 15607 21 [5] .nil .nil)))) (.node 24571 17 [5] (.node 18001 31 [5,21] (.node 16469 25 [4,8] (.node 16383 28 [3,4,7,10,16,19] .nil .nil) (.node 16841 21 [6] .nil .nil)) (.node 19423 29 [3,15] (.node 18541 22 [7,9,13,15,17] .nil .nil) (.node 24257 23 [4,12] .nil .nil))) (.node 28031 32 [6,10,14,30] (.node 26161 19 [1,9] (.node 24573 25 [3,16,24] .nil .nil) (.node 28029 30 [5,7,25] .nil .nil)) (.node 32723 24 [6,8,16,22] (.node 31231 20 [] .nil .nil) (.node 35389 27 [3,5,21,23,27] .nil .nil))))) (.node 83893 20 [7] (.node 52321 24 [5,7,9,17,19,21,23] (.node 39551 20 [] (.node 39243 22 [2,8,10,14,20] (.node 38681 27 [2] .nil .nil) (.node 39549 16 [3] .nil .nil)) (.node 49143 24 [3,23,24] (.node 48767 20 [6] .nil .nil) (.node 52159 17 [3] .nil .nil))) (.node 67001 18 [2] (.node 63487 23 [] (.node 57011 17 [10] .nil .nil) (.node 65833 16 [11,15] .nil .nil)) (.node 74167 27 [13,21] (.node 71509 24 [5,9,15,23] .nil .nil) (.node 79103 22 [6,8,10,14] .nil .nil)))) (.node 156971 15 [6] (.node 131071 37 [5,9,19,23] (.node 95231 20 [] (.node 90101 17 [6] .nil .nil) (.node 104521 20 [11] .nil .nil)) (.node 149503 20 [] (.node 137299 18 [] .nil .nil) (.node 154723 15 [3] .nil .nil))) (.node 196583 23 [4,12] (.node 190461 16 [6,10] (.node 169291 17 [1] .nil .nil) (.node 195071 32 [6,22] .nil .nil)) (.node 249727 13 [9,13] (.node 210943 24 [] .nil .nil) (.node 253951 27 [1,5,7,17,25,27] .nil .nil))))))) (.node 3587707 26 [5,17] (.node 786431 28 [] (.node 448509 12 [8,9] (.node 352213 22 [7] (.node 288721 26 [5] (.node 264149 26 [] (.node 262111 33 [1,21,31] .nil .nil) (.node 286277 16 [2,8,14] .nil .nil)) (.node 303881 14 [14] (.node 289633 14 [] .nil .nil) (.node 316391 18 [18] .nil .nil))) (.node 393213 32 [10,18,19,30] (.node 386011 14 [3,7,13] (.node 384977 17 [8,12,16] .nil .nil) (.node 393143 19 [] .nil .nil)) (.node 415423 21 [] (.node 401749 31 [1,5,9] .nil .nil) (.node 425141 28 [2,10,18] .nil .nil)))) (.node 619601 14 [2] (.node 524221 27 [19,27] (.node 499711 22 [7] (.node 499423 11 [7] .nil .nil) (.node 507901 29 [19] .nil .nil)) (.node 562483 20 [3,19] (.node 524287 35 [1,5,29] .nil .nil) (.node 566869 25 [3,9] .nil .nil))) (.node 769907 16 [2,8,12,14,16] (.node 704383 23 [11] (.node 632829 21 [1,13] .nil .nil) (.node 761853 22 [2,4,7,20] .nil .nil)) (.node 780287 18 [8,18] (.node 780161 17 [2,6] .nil .nil) (.node 786333 25 [7,15,22] .nil .nil))))) (.node 1523703 24 [3,4,7,10,12,22] (.node 1048573 21 [11] (.node 912881 22 [6] (.node 835189 23 [3,5,9,13,23] (.node 797263 16 [3] .nil .nil) (.node 896927 19 [2] .nil .nil)) (.node 1040257 18 [17] (.node 962329 19 [3,11,15] .nil .nil) (.node 1048447 23 [1,13,17] .nil .nil))) (.node 1205247 25 [2,4,8,17] (.node 1056639 20 [4,7,12,15,16,17] (.node 1056553 11 [] .nil .nil) (.node 1186561 27 [13,17,23,25] .nil .nil)) (.node 1265657 20 [10] (.node 1205333 27 [2,8,26] .nil .nil) (.node 1441781 19 [18] .nil .nil)))) (.node 2113149 18 [1,7] (.node 1685503 19 [] (.node 1572861 29 [1,9,11,19,25] (.node 1572663 24 [20,22] .nil .nil) (.node 1663283 21 [4,6,18] .nil .nil)) (.node 2096893 25 [] (.node 1687449 16 [4,11] .nil .nil) (.node 2096981 13 [] .nil .nil))) (.node 3145341 18 [1,7,18] (.node 2373247 21 [1] (.node 2359293 21 [2,3,7,10,14] .nil .nil) (.node 2729941 17 [] .nil .nil)) (.node 3145721 26 [6] (.node 3145719 15 [1,11,13] .nil .nil) (.node 3559683 20 [19] .nil .nil)))))) (.node 33552341 13 [] (.node 12415003 20 [] (.node 7698631 17 [7,9] (.node 5055689 19 [12] (.node 4194271 25 [3,15] (.node 3587711 16 [] .nil .nil) (.node 4746493 15 [7] .nil .nil)) (.node 6160337 16 [8] (.node 5636053 32 [] .nil .nil) (.node 6291437 24 [6,10,18] .nil .nil))) (.node 9070549 19 [3,5,15] (.node 8388053 26 [4,6,16] (.node 8126431 13 [1,3,5] .nil .nil) (.node 8453069 17 [16] .nil .nil)) (.node 10919893 22 [15] (.node 9492991 25 [15,23] .nil .nil) (.node 11270773 28 [3,11] .nil .nil)))) (.node 22544341 30 [] (.node 16777183 25 [] (.node 16252861 15 [] (.node 12582813 15 [7,8] .nil .nil) (.node 16646017 21 [1,9] .nil .nil)) (.node 21839743 23 [15] (.node 16908159 27 [7] .nil .nil) (.node 22541503 21 [] .nil .nil))) (.node 32505727 18 [] (.node 26997433 16 [] (.node 24641489 14 [] .nil .nil) (.node 27211647 15 [] .nil .nil)) (.node 33292033 15 [] (.node 33288097 22 [] .nil .nil) (.node 33548287 17 [] .nil .nil))))) (.node 90166399 19 [] (.node 50331549 16 [1,16] (.node 38273023 13 [] (.node 33812319 20 [] (.node 33554167 18 [5] .nil .nil) (.node 33816533 23 [16] .nil .nil)) (.node 45083221 17 [] (.node 41380147 14 [5,9] .nil .nil) (.node 45088639 16 [] .nil .nil))) (.node 66584449 21 [] (.node 54001663 26 [19] (.node 51022123 21 [3,11] .nil .nil) (.node 65519229 19 [8,9] .nil .nil)) (.node 67624509 19 [4,8] (.node 67108351 19 [3,15] .nil .nil) (.node 67633023 24 [2,4,10] .nil .nil)))) (.node 2147483647 23 [] (.node 306151423 18 [] (.node 180353653 20 [] (.node 135266003 21 [6,16] .nil .nil) (.node 201325053 16 [2,12] .nil .nil)) (.node 721418869 20 [9,15] (.node 536866807 18 [17] .nil .nil) (.node 2147477503 12 [] .nil .nil))) (.node 4261412863 14 [] (.node 2448903073 17 [] (.node 2322071509 21 [1,19] .nil .nil) (.node 2885659093 14 [] .nil .nil)) (.node 13164511189 12 [] (.node 6442450941 18 [5,9,17] .nil .nil) (.node 92341796821 18 [7] .nil .nil))))))))
end PowerAdvice
namespace PrimitiveCached
def forceBool {α:Type} (b:Bool) (f:Bool → α):α :=
  match b with
  | false => f false
  | true => f true
theorem forceBool_eq {α:Type} (b:Bool) (f:Bool → α):forceBool b f = f b:=by
  cases b <;> rfl
def force {α:Type} (n:Nat) (f:Nat → α):α :=
  match n with
  | 0 => f 0
  | Nat.succ k => f (Nat.succ k)
def forceList {α:Type} (xs:List Nat) (f:List Nat → α):α :=
  match xs with
  | [] => f []
  | x :: xs => force x fun x => forceList xs fun xs => f (x :: xs)
def maxB (a b:Nat):Nat:=cond (Nat.ble a b) b a
def minB (a b:Nat):Nat:=cond (Nat.ble a b) a b
def memB (x:Nat):List Nat → Bool
  | [] => false
  | y :: ys => Bool.or (Nat.beq x y) (memB x ys)
def primePass (x:Nat):Bool:=GcdExceptionData.primePass x
def cheapPass (x:Nat):Bool:=CompactSearch.cheapPass x
def charge (x:Nat):Nat :=
  cond (Bool.or (Nat.beq (Nat.mod x 3) 2)
    (Bool.and (Nat.beq (Nat.mod x 8) 3) (BadRed.eligible x))) 1 0
def potential (c:Nat) (rts:List Nat):Nat :=
  Nat.add c ((rts.map charge).foldl Nat.add 0)
def prod (l:List Nat):Nat:=l.foldl Nat.mul 1
def numerator (rts:List Nat) (L:Nat):Nat :=
  prod (rts.map fun r => Nat.succ (maxB L (Nat.sub (Nat.mul 2 r) 1)))
def denominator (rts:List Nat) (L:Nat):Nat :=
  prod (rts.map fun r => Nat.sub (maxB L (Nat.sub (Nat.mul 2 r) 1)) 1)
def tailOK (rts:List Nat) (c n d L:Nat):Bool :=
  force (Nat.pow 2 (Nat.succ (FastLog.fastLog L))) fun P =>
  FastTailProducts.optimized rts c n d L P
    (Nat.mul 128 (Nat.pow 2 95))
    (Nat.sub (Nat.mul 243 (Nat.pow 2 95)) 128)
def upper (rts:List Nat) (c n d:Nat):Nat → Nat → Option Nat
  | 0,_ => none
  | Nat.succ fuel,L => force L fun L => cond (tailOK rts c n d L)
      (some L) (upper rts c n d fuel (Nat.mul 2 L))
def refineUpper (rts:List Nat) (c n d:Nat):Nat → Nat → Nat → Nat
  | 0,_,hi => hi
  | Nat.succ fuel,lo,hi =>
    cond (Nat.ble (Nat.sub hi lo) (maxB 1 (Nat.div hi 1024))) hi
      (force (Nat.div (Nat.add lo hi) 2) fun mid =>
       cond (tailOK rts c n d mid)
         (refineUpper rts c n d fuel lo mid) (refineUpper rts c n d fuel mid hi))
def allRange:Nat → (Nat → Bool) → Bool
  | 0,_ => true
  | Nat.succ n,f => Bool.and (allRange n f) (f n)
def allSubsets (bound:Nat) :
    List Nat → Nat → List Nat → (Nat × List Nat → Bool) → Bool
  | [],D,S,f => f (D,S)
  | r :: rs,D,S,f => force D fun D =>
      Bool.and (allSubsets bound rs D S f)
        (cond (Nat.ble (Nat.mul (Nat.mul 2 D) r) (Nat.succ bound))
          (allSubsets bound rs (Nat.mul D r) (r::S) f) true)
def allCandidatesSlow (rts:List Nat) (c L X:Nat)
    (f:Nat × Nat × List Nat → Bool):Bool :=
  allSubsets X rts 1 [] fun (D,S) =>
    forceList (rts.filter (fun r => Bool.not (memB r S))) fun rs =>
    force ((rs.map charge).foldl Nat.add 0) fun cs =>
    allRange (Nat.succ c) fun j =>
      force (Nat.add (Nat.sub c j) cs) fun pc =>
      force (Nat.mul (Nat.pow 3 j) D) fun m =>
      force (FastLog.fastLog (Nat.div (Nat.succ L) m)) fun lo =>
      allRange (Nat.sub (Nat.succ (FastLog.fastLog (Nat.div (Nat.succ X) m))) lo) fun i =>
        force (Nat.add lo i) fun b =>
        force (Nat.sub (Nat.mul (Nat.pow 2 b) m) 1) fun q =>
        cond (Bool.and (Nat.blt 0 b) (Bool.and (Nat.ble L q) (Bool.and (Nat.ble q X)
            (Bool.and (Bool.not (memB q [2,3,23,137,547]))
              (Bool.and (cheapPass q)
                (Bool.and (Nat.ble 3 (Nat.add pc (charge q)))
                    (primePass q)))))))
          (f (q,j,S)) true
def allGood (lo hi:Nat) (f:Nat → Bool):List Nat → Bool
  | [] => true
  | b::bs => Bool.and
      (cond (Bool.and (Nat.ble lo b) (Nat.ble b hi)) (f b) true)
      (allGood lo hi f bs)
def allPowersFallback (m lo hi:Nat) (f:Nat → Bool):Bool :=
  cond (Nat.beq (Nat.mod m 3) 0)
    (allRange (Nat.sub (Nat.add hi 1) lo) fun i => f (Nat.add lo i))
    (force (cond (Nat.beq (Nat.mod m 3) 1) 1 0) fun par =>
     force (cond (Nat.beq (Nat.mod lo 2) par) lo (Nat.add lo 1)) fun start =>
     allRange (Nat.div (Nat.sub (Nat.add hi 2) start) 2) fun i =>
       f (Nat.add start (Nat.mul 2 i)))
def allPowers (pc m lo hi:Nat) (f fFast:Nat → Bool):Bool :=
  force hi fun hi =>
  cond (Nat.blt pc 2) true
    (cond (Bool.and (Nat.beq pc 2) (Bool.and (Nat.beq (Nat.mod m 2) 1)
      (Bool.not (Nat.beq (Nat.mod m 3) 0))))
      (cond (Bool.and (Nat.ble lo 2) (Nat.ble 2 hi)) (f 2) true)
      (match PowerAdvice.lookup m PowerAdvice.data with
       | none => allPowersFallback m lo hi f
       | some (bound,good) => cond (Nat.ble hi bound)
           (allGood lo hi fFast good) (allPowersFallback m lo hi f)))
def allCandidatesAdvice (rts:List Nat) (c L X:Nat)
    (f:Nat × Nat × List Nat → Bool):Bool :=
  allSubsets X rts 1 [] fun (D,S) =>
    forceList (rts.filter (fun r => Bool.not (memB r S))) fun rs =>
    force ((rs.map charge).foldl Nat.add 0) fun cs =>
    allRange (Nat.succ c) fun j =>
      force (Nat.add (Nat.sub c j) cs) fun pc =>
      force (Nat.mul (Nat.pow 3 j) D) fun m =>
      force (FastLog.fastLog (Nat.div (Nat.succ L) m)) fun lo =>
      allPowers pc m lo (FastLog.fastLog (Nat.div (Nat.succ X) m))
        (fun b => force b fun b =>
        force (Nat.sub (Nat.mul (Nat.pow 2 b) m) 1) fun q =>
        cond (Bool.and (Nat.blt 0 b) (Bool.and (Nat.ble L q) (Bool.and (Nat.ble q X)
            (Bool.and (Bool.not (memB q [2,3,23,137,547]))
              (Bool.and (cheapPass q)
                (Bool.and (Nat.ble 3 (Nat.add pc (charge q)))
                    (primePass q)))))))
          (f (q,j,S)) true)
        (fun b => force b fun b =>
        force (Nat.sub (Nat.mul (Nat.pow 2 b) m) 1) fun q =>
        cond (Bool.and (Nat.blt 0 b) (Bool.and (Nat.ble L q) (Bool.and (Nat.ble q X)
            (Bool.and (Bool.not (memB q [2,3,23,137,547]))
              (Nat.ble 3 (Nat.add pc (charge q)))))))
          (f (q,j,S)) true)
def descendingFrom (prev:Nat):List Nat → Bool
  | [] => true
  | x::xs => Bool.and (Nat.blt x prev) (descendingFrom x xs)
def strictDescB:List Nat → Bool
  | [] => true
  | x::xs => descendingFrom x xs
def allSubsetsThin (c bound:Nat):List Nat → Nat → List Nat →
    Nat → (Nat → List Nat → Nat → Bool) → Bool
  | [],D,S,cs,f => force cs fun cs => f D S cs
  | r :: todo,D,S,cs,f => force D fun D =>
      Bool.and (allSubsetsThin c bound todo D S cs f)
        (cond (Nat.ble (Nat.mul (Nat.mul 2 D) r) (Nat.add bound 1))
          (force (Nat.sub cs (charge r)) fun cs' =>
           cond (Nat.blt (Nat.add c cs') 2) true
             (allSubsetsThin c bound todo (Nat.mul D r) (r::S) cs' f)) true)
def allCandidates (rts:List Nat) (c L X:Nat)
    (f:Nat × Nat × List Nat → Bool):Bool :=
  force X fun X =>
  cond (strictDescB rts)
   (force ((rts.map charge).foldl Nat.add 0) fun cs =>
  allSubsetsThin c X rts 1 [] cs fun D S cs =>
    allRange (Nat.succ c) fun j =>
      force (Nat.add (Nat.sub c j) cs) fun pc =>
      cond (Nat.blt pc 2) true (
      force (Nat.mul (Nat.pow 3 j) D) fun m =>
      let normal:=(fun b => force b fun b =>
        force (Nat.sub (Nat.mul (Nat.pow 2 b) m) 1) fun q =>
        cond (Bool.and (Nat.blt 0 b) (Bool.and (Nat.ble L q) (Bool.and (Nat.ble q X)
            (Bool.and (Bool.not (memB q [2,3,23,137,547]))
              (Bool.and (cheapPass q)
                (Bool.and (Nat.ble 3 (Nat.add pc (charge q)))
                    (primePass q)))))))
          (f (q,j,S)) true)
      let fast:=(fun b => force b fun b =>
        force (Nat.sub (Nat.mul (Nat.pow 2 b) m) 1) fun q =>
        cond (Bool.and (Nat.blt 0 b) (Bool.and (Nat.ble L q) (Bool.and (Nat.ble q X)
            (Bool.and (Bool.not (memB q [2,3,23,137,547]))
              (Nat.ble 3 (Nat.add pc (charge q)))))))
          (f (q,j,S)) true)
      cond (Bool.and (Nat.beq pc 2) (Bool.and (Nat.beq (Nat.mod m 2) 1)
        (Bool.not (Nat.beq (Nat.mod m 3) 0))))
        (normal 2)
        (force (FastLog.fastLog (Nat.div (Nat.succ L) m)) fun lo =>
          allPowers pc m lo (FastLog.fastLog (Nat.div (Nat.succ X) m)) normal fast))) (allCandidatesAdvice rts c L X f)
def runH (required:Nat) (hole:CompactSearch.State → Bool) :
    Nat → List Nat → Nat → Nat → Nat → Nat → Bool → Bool
  | 0,_,_,_,_,_,_ => false
  | Nat.succ fuel,rts,c,L,n,d,seen =>
    force n fun n => force d fun d => force L fun L => force c fun c =>
    forceBool seen fun seen =>
    forceList rts fun rts =>
    cond (hole ⟨rts,c,L,n,d,seen⟩) true
    (cond (Bool.or (Bool.or (Bool.and (Bool.not seen) (Nat.blt required L))
      (Nat.blt (potential c rts) 3)) (Nat.blt (Nat.mul 243 d) (Nat.mul 128 n))) true
      (cond (Nat.ble (Nat.mul (Nat.sub (Nat.mul 243 (Nat.pow 2 95)) 128) d)
        (Nat.mul (Nat.mul 128 (Nat.pow 2 95)) n)) false
        (cond (tailOK rts c n d L) true
          (match upper rts c n d 100 (Nat.mul 2 L) with
          | none => false
          | some hi =>
            force (refineUpper rts c n d 2 (maxB L (Nat.div hi 2)) hi) fun X =>
            cond (Bool.or (Nat.blt X L) (Bool.not (tailOK rts c n d X))) false
              (let Y:=cond seen X (minB X required)
               allCandidates rts c L Y fun (q,j,S) =>
                 let rts':=q :: rts.filter (fun r => Bool.not (memB r S))
                 cond (Nat.blt (potential (Nat.sub c j) rts') 3) true
                   (runH required hole fuel rts' (Nat.sub c j) (Nat.succ q)
                     (Nat.mul n (Nat.succ q)) (Nat.mul d q) (Bool.or seen (Nat.beq q required))))))))
end PrimitiveCached
-- Namespace fragment for the Core proof bundle.
-- Place after the CompactSearch and PrimitiveCached definitions and the
-- CompactSearch.force_eq and CompactSearch.forceList_eq theorems.
-- Suggested imports at the top of the enclosing bundle:
-- import Init.Data.List.Nat.Sum
-- import Init.Data.List.Lemmas
-- import Init.Data.Nat.MinMax
-- import Init.Data.Bool
-- import Lean.Elab.Tactic.Omega
-- This fragment was written without starting a Lean compilation.
namespace PrimitiveCached
def force_eq {α:Type} (n:Nat) (f:Nat → α):force n f = f n:=by
  cases n <;> rfl
def forceList_eq {α:Type} (xs:List Nat) (f:List Nat → α) :
    forceList xs f = f xs:=by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih =>
    simp only [forceList,force_eq,ih]
def force_eq_compact {α:Type} (n:Nat) (f:Nat → α) :
    force n f = CompactSearch.force n f:=by
  rw [force_eq,CompactSearch.force_eq]
def forceList_eq_compact {α:Type} (xs:List Nat) (f:List Nat → α) :
    forceList xs f = CompactSearch.forceList xs f:=by
  rw [forceList_eq,CompactSearch.forceList_eq]
def ble_decide_leaf (a b:Nat):Nat.ble a b = decide (a ≤ b):=by
  apply Bool.eq_iff_iff.mpr
  simp only [Nat.ble_eq,decide_eq_true_eq]
def beq_generic_leaf (a b:Nat):Nat.beq a b = (a == b):=by
  apply Bool.eq_iff_iff.mpr
  simp only [Nat.beq_eq,beq_iff_eq]
def maxB_eq (a b:Nat):maxB a b = max a b:=by
  simp only [maxB,Bool.cond_eq_ite,Nat.ble_eq,Nat.max_def]
def minB_eq (a b:Nat):minB a b = min a b:=by
  simp only [minB,Bool.cond_eq_ite,Nat.ble_eq,Nat.min_def]
def memB_eq (x:Nat) (l:List Nat):memB x l = l.contains x:=by
  induction l with
  | nil => rfl
  | cons y ys ih =>
    simp only [memB,List.contains_cons,ih,beq_generic_leaf]
def charge_eq (x:Nat):charge x = CompactSearch.charge x:=by
  simp only [charge,CompactSearch.charge,Bool.cond_eq_ite,beq_generic_leaf] <;> rfl
def charge_sum_eq (xs:List Nat) :
    (xs.map charge).foldl Nat.add 0 = (xs.map CompactSearch.charge).sum:=by
  have hc:charge = CompactSearch.charge:=funext charge_eq
  simp only [hc,List.sum_eq_foldl_nat] <;> rfl
def potential_eq (c:Nat) (rts:List Nat) :
    potential c rts = CompactSearch.potential c rts:=by
  simp only [potential,CompactSearch.potential,charge_sum_eq] <;> rfl
def prod_eq (l:List Nat):prod l = CompactSearch.prod l:=rfl
def numerator_eq (l:List Nat) (L:Nat) :
    numerator l L = CompactSearch.numerator l L:=by
  simp only [numerator,CompactSearch.numerator,prod_eq,
    maxB_eq,Nat.succ_eq_add_one] <;> rfl
def denominator_eq (l:List Nat) (L:Nat) :
    denominator l L = CompactSearch.denominator l L:=by
  simp only [denominator,CompactSearch.denominator,prod_eq,maxB_eq] <;> rfl
def tailOK_eq (l:List Nat) (c n d L:Nat) :
    tailOK l c n d L = CompactSearch.tailOK l c n d L:=by
  have hn:FastTailProducts.numerator l L = CompactSearch.numerator l L:=by
    change numerator l L = CompactSearch.numerator l L
    exact numerator_eq l L
  have hd:FastTailProducts.denominator l L = CompactSearch.denominator l L:=by
    change denominator l L = CompactSearch.denominator l L
    exact denominator_eq l L
  simp only [tailOK,force_eq,FastTailProducts.optimized_eq_plain,
    FastTailProducts.plain,CompactSearch.tailOK,hn,hd,
    ble_decide_leaf,Nat.succ_eq_add_one] <;> rfl
def upper_eq (l:List Nat) (c n d f L:Nat) :
    upper l c n d f L = CompactSearch.upper l c n d f L:=by
  induction f generalizing L with
  | zero => rfl
  | succ f ih =>
    simp only [upper,CompactSearch.upper,force_eq,CompactSearch.force_eq,
      tailOK_eq,Bool.cond_eq_ite,ih] <;> rfl
def refineUpper_eq (l:List Nat) (c n d f lo hi:Nat) :
    refineUpper l c n d f lo hi = CompactSearch.refineUpper l c n d f lo hi:=by
  induction f generalizing lo hi with
  | zero => rfl
  | succ f ih =>
    simp only [refineUpper,CompactSearch.refineUpper,force_eq,
      CompactSearch.force_eq,maxB_eq,Bool.cond_eq_ite,Nat.ble_eq,
      tailOK_eq,ih] <;> rfl
end PrimitiveCached
namespace PowerAdvice
def valid (pass:Nat → Bool):Tree → Bool
  | .nil => true
  | .node key bound good left right =>
      Bool.and
        ((List.range (bound + 1)).all fun b =>
          Bool.or (Bool.not (pass (2 ^ b * key - 1))) (good.contains b))
        (Bool.and (valid pass left) (valid pass right))
theorem lookup_sound (pass:Nat → Bool) (t:Tree)
    {m bound:Nat} {good:List Nat}
    (hv:valid pass t = true) (hl:lookup m t = some (bound,good))
    {b:Nat} (hb:b ≤ bound) (hp:pass (2 ^ b * m - 1) = true):b ∈ good:=by
  induction t generalizing m bound good with
  | nil => simp [lookup] at hl
  | node key cap vals left right ihl ihr =>
    simp only [valid,Bool.and_eq_true_iff] at hv
    simp only [lookup,Bool.cond_eq_ite,Nat.beq_eq,Nat.blt_eq] at hl
    split at hl
    next hkey =>
      subst key
      have hpair:=Option.some.inj hl
      cases hpair
      have h:=List.all_eq_true.mp hv.1 b (List.mem_range.mpr (by omega))
      exact List.contains_iff_mem.mp (by simpa [hp] using h)
    next hkey =>
      split at hl
      next hlt => exact ihl hv.2.1 hl hb hp
      next hlt => exact ihr hv.2.2 hl hb hp
end PowerAdvice
namespace PrimitiveCached
theorem allRange_true_iff_advice (n:Nat) (f:Nat → Bool) :
    allRange n f = true ↔ ∀ i,i < n → f i = true:=by
  induction n with
  | zero => simp [allRange]
  | succ n ih =>
    rw [allRange,Bool.and_eq_true_iff,ih]
    constructor
    · rintro ⟨hs,hn⟩ i hi
      by_cases h:i < n
      · exact hs i h
      · have:i = n:=by omega
        simpa [this] using hn
    · intro h
      exact ⟨fun i hi => h i (by omega),h n (by omega)⟩
theorem allGood_true_iff_advice (lo hi:Nat) (f:Nat → Bool) (good:List Nat) :
    allGood lo hi f good = true ↔
      ∀ b,b ∈ good → lo ≤ b → b ≤ hi → f b = true:=by
  induction good with
  | nil => simp [allGood]
  | cons b bs ih =>
    have hh :
        cond (Bool.and (Nat.ble lo b) (Nat.ble b hi)) (f b) true = true ↔
          lo ≤ b → b ≤ hi → f b = true:=by
      by_cases hlo:lo ≤ b <;> by_cases hhi:b ≤ hi <;>
        simp [Bool.cond_eq_ite,Bool.and_eq_true_iff,Nat.ble_eq,hlo,hhi]
    rw [allGood,Bool.and_eq_true_iff,hh,ih]
    constructor
    · rintro ⟨hb,hs⟩ x hx hlo hhi
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hb hlo hhi
      · exact hs x hx hlo hhi
    · intro h
      exact ⟨h b (by simp),fun x hx => h x (by simp [hx])⟩
theorem allRange_interval_iff_advice (lo hi:Nat) (f:Nat → Bool) :
    allRange (hi + 1 - lo) (fun i => f (lo + i)) = true ↔
      ∀ b,lo ≤ b → b ≤ hi → f b = true:=by
  rw [allRange_true_iff_advice]
  constructor
  · intro h b hlo hhi
    have hb:b - lo < hi + 1 - lo:=by omega
    have he:lo + (b - lo) = b:=by omega
    simpa only [he] using h (b - lo) hb
  · intro h i hi'
    exact h (lo + i) (by omega) (by omega)
theorem allGood_eq_allRange (lo hi:Nat) (f:Nat → Bool) (good:List Nat)
    (hcover:∀ b,lo ≤ b → b ≤ hi → b ∉ good → f b = true) :
    allGood lo hi f good = allRange (hi + 1 - lo) (fun i => f (lo + i)):=by
  apply Bool.eq_iff_iff.mpr
  change (allGood lo hi f good = true ↔
    allRange (hi + 1 - lo) (fun i => f (lo + i)) = true)
  rw [allGood_true_iff_advice,allRange_interval_iff_advice]
  constructor
  · intro h b hlo hhi
    by_cases hm:b ∈ good
    · exact h b hm hlo hhi
    · exact hcover b hlo hhi hm
  · intro h b _ hlo hhi
    exact h b hlo hhi
theorem allGood_eq_of_lookup (pass:Nat → Bool) (t:PowerAdvice.Tree)
    (hv:PowerAdvice.valid pass t = true) (m lo hi bound:Nat) (good:List Nat)
    (hl:PowerAdvice.lookup m t = some (bound,good)) (hb:hi ≤ bound)
    (f:Nat → Bool)
    (hfalse:∀ b,lo ≤ b → b ≤ hi → pass (2 ^ b * m - 1) = false → f b = true) :
    allGood lo hi f good = allRange (hi + 1 - lo) (fun i => f (lo + i)):=by
  apply allGood_eq_allRange
  intro b hlo hhi hnot
  apply hfalse b hlo hhi
  cases hp:pass (2 ^ b * m - 1) with
  | false => rfl
  | true => exact False.elim (hnot (PowerAdvice.lookup_sound pass t hv hl (by omega) hp))
end PrimitiveCached
namespace PowerAdvice
set_option maxRecDepth 5000 in
set_option maxHeartbeats 10000000 in
theorem data_valid:valid GcdExceptionData.primePass data = true:=by
  decide +kernel
end PowerAdvice
namespace PowerAdvice
def goodValid (pass:Nat → Bool):Tree → Bool
  | .nil => true
  | .node key _ good left right =>
      Bool.and
        (good.all fun b => pass (2 ^ b * key - 1))
        (Bool.and (goodValid pass left) (goodValid pass right))
theorem lookup_good (pass:Nat → Bool) (t:Tree)
    {m bound:Nat} {good:List Nat}
    (hv:goodValid pass t = true) (hl:lookup m t = some (bound,good))
    {b:Nat} (hb:b ∈ good):pass (2 ^ b * m - 1) = true:=by
  induction t generalizing m bound good with
  | nil => simp [lookup] at hl
  | node key cap vals left right ihl ihr =>
    simp only [goodValid,Bool.and_eq_true_iff] at hv
    simp only [lookup,Bool.cond_eq_ite,Nat.beq_eq,Nat.blt_eq] at hl
    split at hl
    next hkey =>
      subst key
      have hpair:=Option.some.inj hl
      cases hpair
      exact List.all_eq_true.mp hv.1 b hb
    next hkey =>
      split at hl
      next hlt => exact ihl hv.2.1 hl hb
      next hlt => exact ihr hv.2.2 hl hb
end PowerAdvice
namespace PrimitiveCached
theorem allGood_congr_on (lo hi:Nat) (f g:Nat → Bool) (good:List Nat)
    (hfg:∀ b,b ∈ good → lo ≤ b → b ≤ hi → f b = g b) :
    allGood lo hi f good = allGood lo hi g good:=by
  apply Bool.eq_iff_iff.mpr
  change (allGood lo hi f good = true ↔ allGood lo hi g good = true)
  rw [allGood_true_iff_advice,allGood_true_iff_advice]
  constructor
  · intro h b hb hlo hhi
    rw [← hfg b hb hlo hhi]
    exact h b hb hlo hhi
  · intro h b hb hlo hhi
    rw [hfg b hb hlo hhi]
    exact h b hb hlo hhi
theorem allGood_fast_eq_of_lookup (pass:Nat → Bool) (t:PowerAdvice.Tree)
    (hv:PowerAdvice.goodValid pass t = true) (m lo hi bound:Nat) (good:List Nat)
    (hl:PowerAdvice.lookup m t = some (bound,good)) (fFast f:Nat → Bool)
    (hfast:∀ b,pass (2 ^ b * m - 1) = true → fFast b = f b) :
    allGood lo hi fFast good = allGood lo hi f good:=by
  apply allGood_congr_on
  intro b hb _ _
  exact hfast b (PowerAdvice.lookup_good pass t hv hl hb)
end PrimitiveCached
namespace PowerAdvice
set_option maxRecDepth 5000 in
set_option maxHeartbeats 10000000 in
theorem data_goodValid:goodValid GcdExceptionData.primePass data = true:=by
  decide +kernel
end PowerAdvice
namespace PrimitiveCached
def guardStep (pc m L X:Nat) (pass f:Nat → Bool) (b:Nat):Bool :=
  force b fun b =>
  force (Nat.sub (Nat.mul (Nat.pow 2 b) m) 1) fun q =>
  cond (Bool.and (Nat.blt 0 b) (Bool.and (Nat.ble L q) (Bool.and (Nat.ble q X)
      (Bool.and (Bool.not (memB q [2,3,23,137,547]))
        (Bool.and (cheapPass q)
          (Bool.and (Nat.ble 3 (Nat.add pc (charge q))) (pass q)))))))
    (f q) true
theorem charge_le_one (q:Nat):charge q ≤ 1:=by
  unfold charge
  rw [Bool.cond_eq_ite]
  split <;> omega
theorem charge_eq_zero_except_two {m b:Nat}
    (hm2:m % 2 = 1) (hm3:m % 3 ≠ 0) (hb:b ≠ 2) :
    charge (2 ^ b * m - 1) = 0:=by
  unfold charge
  rw [Bool.cond_eq_ite]
  split
  · rename_i h
    have hc:(2 ^ b * m - 1) % 3 = 2 ∨ (2 ^ b * m - 1) % 8 = 3:=by
      simp only [Bool.or_eq_true,Bool.and_eq_true,Nat.beq_eq] at h
      exact h.imp_right And.left
    exact False.elim (hb (CandidateRange.charged_exponent_eq_two hm2 hm3 hc))
  · rfl
theorem cheapPass_mod_three {q:Nat} (hq:cheapPass q = true) (hne:q ≠ 3) :
    q % 3 ≠ 0:=by
  rw [cheapPass,CompactSearch.cheapPass,Bool.and_eq_true] at hq
  have h:=List.all_eq_true.mp hq.2 3 (by decide)
  simp only [Bool.or_eq_true,Bool.not_eq_true',Nat.beq_eq] at h
  rcases h with h | h
  · intro he
    have he':Nat.mod q 3 = 0:=he
    rw [he'] at h
    cases h
  · exact False.elim (hne h)
theorem guardStep_small (pc m L X:Nat) (pass f:Nat → Bool)
    (hpc:pc < 2) (b:Nat):guardStep pc m L X pass f b = true:=by
  simp only [guardStep,force_eq,Bool.cond_eq_ite]
  split
  · rename_i h
    simp only [Bool.and_eq_true,Nat.blt_eq,Nat.ble_eq,Bool.not_eq_true'] at h
    have hc:=charge_le_one (2 ^ b * m - 1)
    have hcharge:=h.2.2.2.2.2.1
    change 3 ≤ pc + charge (2 ^ b * m - 1) at hcharge
    omega
  · rfl
theorem guardStep_single (pc m L X:Nat) (pass f:Nat → Bool)
    (hpc:pc = 2) (hm2:m % 2 = 1) (hm3:m % 3 ≠ 0)
    (b:Nat) (hb:b ≠ 2):guardStep pc m L X pass f b = true:=by
  simp only [guardStep,force_eq,Bool.cond_eq_ite]
  split
  · rename_i h
    simp only [Bool.and_eq_true,Nat.blt_eq,Nat.ble_eq,Bool.not_eq_true'] at h
    have hc:=charge_eq_zero_except_two hm2 hm3 hb
    have hcharge:=h.2.2.2.2.2.1
    change 3 ≤ pc + charge (2 ^ b * m - 1) at hcharge
    omega
  · rfl
theorem guardStep_parity (pc m L X:Nat) (pass f:Nat → Bool)
    (hm3:m % 3 ≠ 0) (b:Nat)
    (hb:b % 2 ≠ (if m % 3 = 1 then 1 else 0)) :
    guardStep pc m L X pass f b = true:=by
  simp only [guardStep,force_eq,Bool.cond_eq_ite]
  split
  · rename_i h
    simp only [Bool.and_eq_true,Nat.blt_eq,Nat.ble_eq,Bool.not_eq_true'] at h
    have hn:2 ^ b * m - 1 ≠ 3:=by
      intro he
      have hban:=h.2.2.2.1
      simpa [he,memB] using hban
    have hq3:=cheapPass_mod_three h.2.2.2.2.1 hn
    exact False.elim (hb (CandidateRange.exponent_parity hm3 hq3))
  · rfl
theorem allRange_fast (n:Nat) (f:Nat → Bool) :
    allRange n f = FastRanges.allRange n f:=by
  induction n with
  | zero => rfl
  | succ n ih => simp only [allRange,FastRanges.allRange,ih]
end PrimitiveCached
namespace PrimitiveCached
def guardStepFast (pc m L X:Nat) (f:Nat → Bool) (b:Nat):Bool :=
  force b fun b =>
  force (Nat.sub (Nat.mul (Nat.pow 2 b) m) 1) fun q =>
  cond (Bool.and (Nat.blt 0 b) (Bool.and (Nat.ble L q) (Bool.and (Nat.ble q X)
    (Bool.and (Bool.not (memB q [2,3,23,137,547]))
      (Nat.ble 3 (Nat.add pc (charge q)))))))
    (f q) true
theorem guardStep_pass_false (pc m L X:Nat) (pass f:Nat → Bool) (b:Nat)
    (hp:pass (2 ^ b * m - 1) = false) :
    guardStep pc m L X pass f b = true:=by
  simp [guardStep,force_eq,hp]
theorem guardStep_fast_eq (pc m L X:Nat) (pass f:Nat → Bool)
    (hcheap:∀ q,pass q = true → cheapPass q = true)
    (b:Nat) (hp:pass (2 ^ b * m - 1) = true) :
    guardStepFast pc m L X f b = guardStep pc m L X pass f b:=by
  have hc:=hcheap (2 ^ b * m - 1) hp
  simp [guardStepFast,guardStep,force_eq,hp,hc]
theorem primePass_cheap (q:Nat) (hp:primePass q = true):cheapPass q = true:=by
  change GcdExceptionFilter.primePass GcdExceptionData.modulus
    GcdExceptionData.exceptions q = true at hp
  simp only [GcdExceptionFilter.primePass,Bool.and_eq_true] at hp
  change (Bool.and (Nat.ble 2 q)
    ([2,3,5,7,11,13,17,19,23,29,31,37,41].all fun p =>
      Bool.or (Bool.not (Nat.beq (Nat.mod q p) 0)) (Nat.beq q p))) = true
  exact Bool.and_eq_true_iff.mpr ⟨hp.1,hp.2.1⟩
end PrimitiveCached
namespace PrimitiveCached
theorem allRange_fast_advice (n:Nat) (f:Nat → Bool) :
    allRange n f = FastRanges.allRange n f:=by
  induction n with
  | zero => rfl
  | succ n ih => simp only [allRange,FastRanges.allRange,ih]
theorem allPowersFallback_eq (m lo hi:Nat) (f:Nat → Bool)
    (hpar:m % 3 ≠ 0 → ∀ b,
      b % 2 ≠ (if m % 3 = 1 then 1 else 0) → f b = true) :
    allPowersFallback m lo hi f =
      allRange (hi + 1 - lo) (fun i => f (lo + i)):=by
  simp only [allPowersFallback,force_eq,Bool.cond_eq_ite,Nat.beq_eq]
  split
  · rfl
  · rename_i hm
    simp only [allRange_fast_advice]
    apply FastRanges.parity_range lo hi _ (by split <;> omega)
    exact hpar hm
theorem allPowers_cached_eq (pc m lo hi:Nat) (pass f fFast:Nat → Bool)
    (hv:PowerAdvice.valid pass PowerAdvice.data = true)
    (hg:PowerAdvice.goodValid pass PowerAdvice.data = true)
    (hsmall:pc < 2 → ∀ b,f b = true)
    (hsingle:pc = 2 → m % 2 = 1 → m % 3 ≠ 0 → ∀ b,b ≠ 2 → f b = true)
    (hpar:m % 3 ≠ 0 → ∀ b,
      b % 2 ≠ (if m % 3 = 1 then 1 else 0) → f b = true)
    (hfalse:∀ b,pass (2 ^ b * m - 1) = false → f b = true)
    (hfast:∀ b,pass (2 ^ b * m - 1) = true → fFast b = f b) :
    allPowers pc m lo hi f fFast =
      allRange (hi + 1 - lo) (fun i => f (lo + i)):=by
  simp only [allPowers,force_eq]
  generalize hl:PowerAdvice.lookup m PowerAdvice.data = entry
  simp only [Bool.cond_eq_ite,Nat.blt_eq,Nat.ble_eq,
    Nat.beq_eq,Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff,ne_eq]
  split
  · rename_i hp
    rw [allRange_fast_advice]
    exact (FastRanges.allRange_all_true
      (fun i => hsmall hp (lo + i))).symm
  · split
    · rename_i hs
      rw [allRange_fast_advice]
      exact FastRanges.single_range lo hi 2 f (hsingle hs.1 hs.2.1 hs.2.2)
    · cases entry with
      | none =>
        exact allPowersFallback_eq m lo hi f hpar
      | some row =>
        rcases row with ⟨bound,good⟩
        simp only
        split
        · rename_i hbound
          rw [allGood_fast_eq_of_lookup pass PowerAdvice.data hg m lo hi bound good hl fFast f hfast]
          apply allGood_eq_of_lookup pass PowerAdvice.data hv m lo hi bound good hl hbound
          intro b _ _ hp
          exact hfalse b hp
        · exact allPowersFallback_eq m lo hi f hpar
end PrimitiveCached
namespace PrimitiveCached
theorem allPowers_guard_eq (pc m lo hi L X:Nat) (pass f:Nat → Bool)
    (hv:PowerAdvice.valid pass PowerAdvice.data = true)
    (hg:PowerAdvice.goodValid pass PowerAdvice.data = true)
    (hcheap:∀ q,pass q = true → cheapPass q = true) :
    allPowers pc m lo hi (guardStep pc m L X pass f) (guardStepFast pc m L X f) =
      allRange (hi + 1 - lo) (fun i => guardStep pc m L X pass f (lo + i)):=by
  apply allPowers_cached_eq pc m lo hi pass (guardStep pc m L X pass f)
    (guardStepFast pc m L X f) hv hg
  · exact guardStep_small pc m L X pass f
  · exact guardStep_single pc m L X pass f
  · exact guardStep_parity pc m L X pass f
  · exact guardStep_pass_false pc m L X pass f
  · exact guardStep_fast_eq pc m L X pass f hcheap
end PrimitiveCached
namespace PrimitiveCached
theorem allCandidatesAdvice_eq_of_guard
    (hguard:∀ (pc m lo hi L X:Nat) (f:Nat → Bool),
      allPowers pc m lo hi (guardStep pc m L X primePass f) (guardStepFast pc m L X f) =
        allRange (hi + 1 - lo) (fun i => guardStep pc m L X primePass f (lo + i)))
    (rts:List Nat) (c L X:Nat) (f:Nat × Nat × List Nat → Bool) :
    allCandidatesAdvice rts c L X f = allCandidatesSlow rts c L X f:=by
  simp only [allCandidatesAdvice,allCandidatesSlow,force_eq,forceList_eq]
  congr 1
  funext ds
  rcases ds with ⟨D,S⟩
  congr 1
  funext j
  let pc:=Nat.add (Nat.sub c j)
    (((rts.filter fun r => Bool.not (memB r S)).map charge).foldl Nat.add 0)
  let m:=Nat.mul (Nat.pow 3 j) D
  let lo:=FastLog.fastLog (Nat.div (Nat.succ L) m)
  let hi:=FastLog.fastLog (Nat.div (Nat.succ X) m)
  have h:=hguard pc m lo hi L X (fun q => f (q,j,S))
  unfold guardStep guardStepFast at h
  simp only [force_eq,pc,m,lo,hi,Nat.succ_eq_add_one] at h
  exact h
theorem allCandidatesAdvice_eq_slow (rts:List Nat) (c L X:Nat)
    (f:Nat × Nat × List Nat → Bool) :
    allCandidatesAdvice rts c L X f = allCandidatesSlow rts c L X f:=by
  exact allCandidatesAdvice_eq_of_guard
    (fun pc m lo hi L X g =>
      allPowers_guard_eq pc m lo hi L X primePass g PowerAdvice.data_valid
        PowerAdvice.data_goodValid primePass_cheap)
    rts c L X f
end PrimitiveCached
namespace PrimitiveCached
theorem singleton_log_bounds {m L X:Nat} (hm:0 < m)
    (hL:L ≤ 4 * m - 1) (hX:4 * m - 1 ≤ X) :
    FastLog.fastLog ((L + 1) / m) ≤ 2 ∧
      2 ≤ FastLog.fastLog ((X + 1) / m):=by
  have hL':L + 1 ≤ 4 * m:=by omega
  have hX':4 * m ≤ X + 1:=by omega
  have hlo:(L + 1) / m < 5 :=
    (Nat.div_lt_iff_lt_mul hm).mpr (by omega)
  have hhi:4 ≤ (X + 1) / m :=
    (Nat.le_div_iff_mul_le hm).mpr hX'
  rw [FastLog.fastLog_eq,FastLog.fastLog_eq]
  constructor
  · by_cases hz:(L + 1) / m = 0
    · simp [hz]
    · have hh:Nat.log2 ((L + 1) / m) < 3 :=
        (Nat.log2_lt hz).mpr (by norm_num; omega)
      omega
  · apply (Nat.le_log2 (show (X + 1) / m ≠ 0 by omega)).mpr
    norm_num
    exact hhi
theorem guardStep_two_log_bounds (pc m L X:Nat) (pass f:Nat → Bool)
    (hm:0 < m) (h:guardStep pc m L X pass f 2 ≠ true) :
    FastLog.fastLog ((L + 1) / m) ≤ 2 ∧
      2 ≤ FastLog.fastLog ((X + 1) / m):=by
  simp only [guardStep,force_eq,Bool.cond_eq_ite] at h
  split at h
  · rename_i hg
    simp only [Bool.and_eq_true,Nat.blt_eq,Nat.ble_eq] at hg
    have hL:=hg.2.1
    have hX:=hg.2.2.1
    change L ≤ 4 * m - 1 at hL
    change 4 * m - 1 ≤ X at hX
    exact singleton_log_bounds hm hL hX
  · exact False.elim (h rfl)
theorem allPowers_single_no_log (pc m L X:Nat)
    (pass f fFast:Nat → Bool)
    (hpc:pc = 2) (hm2:m % 2 = 1) (hm3:m % 3 ≠ 0) :
    allPowers pc m (FastLog.fastLog ((L + 1) / m))
      (FastLog.fastLog ((X + 1) / m))
      (guardStep pc m L X pass f) fFast = guardStep pc m L X pass f 2:=by
  have hm:0 < m:=by omega
  have hb:(Nat.blt pc 2) = false:=by rw [hpc]; decide
  have hs:Bool.and (Nat.beq pc 2) (Bool.and (Nat.beq (Nat.mod m 2) 1)
      (Bool.not (Nat.beq (Nat.mod m 3) 0))) = true:=by
    have hm2':Nat.mod m 2 = 1:=hm2
    have hm3':Nat.beq (Nat.mod m 3) 0 = false :=
      Bool.eq_false_iff.mpr (fun h => hm3 (Nat.beq_eq.mp h))
    rw [hpc,hm2',hm3']
    decide
  rw [allPowers,force_eq,hb,Bool.cond_false,hs,Bool.cond_true]
  by_cases hg:guardStep pc m L X pass f 2 = true
  · simp [hg]
  · obtain ⟨hlo,hhi⟩:=guardStep_two_log_bounds pc m L X pass f hm hg
    have hr:Bool.and (Nat.ble (FastLog.fastLog ((L + 1) / m)) 2)
        (Nat.ble 2 (FastLog.fastLog ((X + 1) / m))) = true:=by
      exact Bool.and_eq_true_iff.mpr ⟨Nat.ble_eq.mpr hlo,Nat.ble_eq.mpr hhi⟩
    rw [hr,Bool.cond_true]
end PrimitiveCached
namespace PrimitiveCached
def allSubsetsRemainingPruned (c bound:Nat):List Nat → Nat → List Nat →
    List Nat → Nat → (Nat → List Nat → List Nat → Nat → Bool) → Bool
  | [],D,S,kept,cs,f =>
      force cs fun cs => f D S kept.reverse cs
  | r :: todo,D,S,kept,cs,f => force D fun D =>
      Bool.and (allSubsetsRemainingPruned c bound todo D S (r::kept) cs f)
        (cond (Nat.ble (Nat.mul (Nat.mul 2 D) r) (Nat.add bound 1))
          (force (Nat.sub cs (charge r)) fun cs' =>
           cond (Nat.blt (Nat.add c cs') 2) true
             (allSubsetsRemainingPruned c bound todo (Nat.mul D r) (r::S) kept cs' f)) true)
def allCandidatesLazy (rts:List Nat) (c L X:Nat)
    (f:Nat × Nat × List Nat → Bool):Bool :=
  force X fun X =>
  cond (strictDescB rts)
   (force ((rts.map charge).foldl Nat.add 0) fun cs =>
  allSubsetsRemainingPruned c X rts 1 [] [] cs fun D S rs cs =>
    allRange (Nat.succ c) fun j =>
      force (Nat.add (Nat.sub c j) cs) fun pc =>
      cond (Nat.blt pc 2) true (
      force (Nat.mul (Nat.pow 3 j) D) fun m =>
      force (FastLog.fastLog (Nat.div (Nat.succ L) m)) fun lo =>
      allPowers pc m lo (FastLog.fastLog (Nat.div (Nat.succ X) m))
        (fun b => force b fun b =>
        force (Nat.sub (Nat.mul (Nat.pow 2 b) m) 1) fun q =>
        cond (Bool.and (Nat.blt 0 b) (Bool.and (Nat.ble L q) (Bool.and (Nat.ble q X)
            (Bool.and (Bool.not (memB q [2,3,23,137,547]))
              (Bool.and (cheapPass q)
                (Bool.and (Nat.ble 3 (Nat.add pc (charge q)))
                    (primePass q)))))))
          (f (q,j,S)) true)
        (fun b => force b fun b =>
        force (Nat.sub (Nat.mul (Nat.pow 2 b) m) 1) fun q =>
        cond (Bool.and (Nat.blt 0 b) (Bool.and (Nat.ble L q) (Bool.and (Nat.ble q X)
            (Bool.and (Bool.not (memB q [2,3,23,137,547]))
              (Nat.ble 3 (Nat.add pc (charge q)))))))
          (f (q,j,S)) true))) (allCandidatesAdvice rts c L X f)
def allSubsetsNodup (c bound:Nat):List Nat → Nat → List Nat →
    List Nat → Nat → (Nat → List Nat → List Nat → Nat → Bool) → Bool
  | [],D,S,kept,cs,f =>
      force cs fun cs => forceList kept.reverse fun rs => f D S rs cs
  | r :: todo,D,S,kept,cs,f => force D fun D =>
      Bool.and (allSubsetsNodup c bound todo D S (r::kept) (Nat.add cs (charge r)) f)
        (cond (Nat.ble (Nat.mul (Nat.mul 2 D) r) (Nat.add bound 1))
          (allSubsetsNodup c bound todo (Nat.mul D r) (r::S) kept cs f) true)
theorem memB_eq_true (x:Nat) (xs:List Nat):memB x xs = true ↔ x ∈ xs:=by
  induction xs with
  | nil => simp [memB]
  | cons y ys ih => simp [memB,ih]
theorem memB_eq_false {x:Nat} {xs:List Nat} (h:x ∉ xs) :
    memB x xs = false:=by
  cases he:memB x xs
  · rfl
  · exact False.elim (h ((memB_eq_true x xs).mp he))
def subsetReaches (xs S T:List Nat):Prop :=
  (∀ x ∈ S,x ∈ T) ∧ (∀ x ∈ T,x ∈ S ∨ x ∈ xs)
theorem allSubsets_congr (bound:Nat) (xs:List Nat) (D:Nat)
    (S:List Nat) (f g:Nat × List Nat → Bool)
    (h:∀ d T,subsetReaches xs S T → f (d,T) = g (d,T)) :
    allSubsets bound xs D S f = allSubsets bound xs D S g:=by
  induction xs generalizing D S with
  | nil =>
      apply h
      exact ⟨fun _ hx => hx,fun _ hx => Or.inl hx⟩
  | cons r rs ih =>
      simp only [allSubsets,force_eq]
      have hskip:allSubsets bound rs D S f = allSubsets bound rs D S g:=by
        apply ih
        intro d T hT
        apply h
        refine ⟨hT.1,?_⟩
        intro x hx
        cases hT.2 x hx with
        | inl hs => exact Or.inl hs
        | inr hr => exact Or.inr (List.mem_cons_of_mem r hr)
      have htake:allSubsets bound rs (Nat.mul D r) (r::S) f =
          allSubsets bound rs (Nat.mul D r) (r::S) g:=by
        apply ih
        intro d T hT
        apply h
        constructor
        · intro x hx
          exact hT.1 x (List.mem_cons_of_mem r hx)
        · intro x hx
          cases hT.2 x hx with
          | inl hs =>
              cases List.mem_cons.mp hs with
              | inl he => exact Or.inr (he ▸ List.mem_cons_self)
              | inr hs => exact Or.inl hs
          | inr hr => exact Or.inr (List.mem_cons_of_mem r hr)
      rw [hskip,htake]
theorem allSubsets_true (bound:Nat) (xs:List Nat) (D:Nat) (S:List Nat) :
    allSubsets bound xs D S (fun _ => true) = true:=by
  induction xs generalizing D S with
  | nil => rfl
  | cons r rs ih => simp [allSubsets,force_eq,ih]
theorem allSubsets_of_reaches (bound:Nat) (xs:List Nat) (D:Nat)
    (S:List Nat) (f:Nat × List Nat → Bool)
    (h:∀ d T,subsetReaches xs S T → f (d,T) = true) :
    allSubsets bound xs D S f = true:=by
  rw [allSubsets_congr bound xs D S f (fun _ => true) h]
  exact allSubsets_true bound xs D S
def subsetChargeSum (charge:Nat → Nat) (xs:List Nat):Nat :=
  (xs.map charge).foldl Nat.add 0
theorem subset_foldl_add_acc (xs:List Nat) (a:Nat) :
    xs.foldl Nat.add a = a + xs.foldl Nat.add 0:=by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih =>
      simp only [List.foldl_cons]
      change xs.foldl Nat.add (a+x) = a + xs.foldl Nat.add (0+x)
      rw [Nat.zero_add,ih (a+x),ih x,Nat.add_assoc]
theorem subsetChargeSum_cons (charge:Nat → Nat) (x:Nat) (xs:List Nat) :
    subsetChargeSum charge (x::xs) = charge x + subsetChargeSum charge xs:=by
  simp only [subsetChargeSum,List.map_cons,List.foldl_cons]
  change (xs.map charge).foldl Nat.add (0 + charge x) =
    charge x + (xs.map charge).foldl Nat.add 0
  rw [Nat.zero_add]
  exact subset_foldl_add_acc _ _
theorem allSubsetsNodup_eq (c bound:Nat) (xs:List Nat)
    (D:Nat) (S E:List Nat) (cs:Nat)
    (f:Nat → List Nat → List Nat → Nat → Bool)
    (hn:xs.Nodup) (hd:∀ x ∈ xs,x ∉ S) :
    allSubsetsNodup c bound xs D S E cs f =
      allSubsets bound xs D S (fun (d,T) =>
        f d T (E.reverse ++ xs.filter (fun r => !(memB r T)))
          (cs + subsetChargeSum charge (xs.filter (fun r => !(memB r T))))):=by
  induction xs generalizing D S E cs with
  | nil => simp [allSubsetsNodup,allSubsets,subsetChargeSum,forceList_eq,force_eq]
  | cons r rs ih =>
      have hnr:=(List.nodup_cons.mp hn).1
      have hns:=(List.nodup_cons.mp hn).2
      have hrS:r ∉ S:=hd r List.mem_cons_self
      have hrs:∀ x ∈ rs,x ∉ S:=fun x hx => hd x (List.mem_cons_of_mem r hx)
      have htake:∀ x ∈ rs,x ∉ r::S:=by
        intro x hx he
        cases List.mem_cons.mp he with
        | inl hxr => exact hnr (hxr ▸ hx)
        | inr hs => exact hrs x hx hs
      simp only [allSubsetsNodup,allSubsets,force_eq,forceList_eq]
      rw [ih D S (r::E) (Nat.add cs (charge r)) hns hrs]
      rw [ih (Nat.mul D r) (r::S) E cs hns htake]
      congr 1
      · apply allSubsets_congr
        intro d T hT
        have hrT:r ∉ T:=by
          intro hr
          cases hT.2 r hr with
          | inl hs => exact hrS hs
          | inr hs => exact hnr hs
        have hf:(r::rs).filter (fun a => !(memB a T)) =
            r :: rs.filter (fun a => !(memB a T)):=by
          simp [List.filter_cons,memB_eq_false hrT]
        change f d T ((r::E).reverse ++ rs.filter (fun a => !(memB a T)))
          ((cs + charge r) + subsetChargeSum charge (rs.filter (fun a => !(memB a T)))) = _
        simp only [hf,List.reverse_cons,List.append_assoc,List.cons_append,
          List.nil_append,subsetChargeSum_cons,Nat.add_assoc]
      · congr 1
        apply allSubsets_congr
        intro d T hT
        have hrT:r ∈ T:=hT.1 r List.mem_cons_self
        have hf:(r::rs).filter (fun a => !(memB a T)) =
            rs.filter (fun a => !(memB a T)):=by
          simp [List.filter_cons,(memB_eq_true r T).mpr hrT]
        simp only [hf]
theorem allSubsetsNodup_eq_initial (c bound:Nat)
    (xs:List Nat) (hn:xs.Nodup)
    (f:Nat → List Nat → List Nat → Nat → Bool) :
    allSubsetsNodup c bound xs 1 [] [] 0 f =
      allSubsets bound xs 1 [] (fun (d,T) =>
        f d T (xs.filter (fun r => !(memB r T)))
          (subsetChargeSum charge (xs.filter (fun r => !(memB r T))))):=by
  simpa using allSubsetsNodup_eq c bound xs 1 [] [] 0 f hn
    (fun _ _ h => List.not_mem_nil h)
theorem allPowers_small (pc m lo hi:Nat) (f g:Nat → Bool)
    (h:Nat.blt pc 2 = true):allPowers pc m lo hi f g = true:=by
  simp only [allPowers,force_eq,h]
  rfl
theorem allPowers_early (pc m lo hi:Nat) (f g:Nat → Bool) :
    cond (Nat.blt pc 2) true (allPowers pc m lo hi f g) =
      allPowers pc m lo hi f g:=by
  cases h:Nat.blt pc 2
  · rfl
  · exact (allPowers_small pc m lo hi f g h).symm
theorem allRange_pointwise_true (n:Nat) (f:Nat → Bool)
    (h:∀ i,f i = true):allRange n f = true:=by
  induction n with
  | zero => rfl
  | succ n ih => simp [allRange,ih,h]
def allSubsetsRemaining (c bound:Nat):List Nat → Nat → List Nat →
    List Nat → Nat → (Nat → List Nat → List Nat → Nat → Bool) → Bool
  | [],D,S,kept,cs,f =>
      force cs fun cs => forceList kept.reverse fun rs => f D S rs cs
  | r :: todo,D,S,kept,cs,f => force D fun D =>
      Bool.and (allSubsetsRemaining c bound todo D S (r::kept) cs f)
        (cond (Nat.ble (Nat.mul (Nat.mul 2 D) r) (Nat.add bound 1))
          (allSubsetsRemaining c bound todo (Nat.mul D r) (r::S) kept
            (Nat.sub cs (charge r)) f) true)
theorem allSubsetsRemaining_eq_acc (c bound:Nat) (todo:List Nat)
    (D:Nat) (S kept:List Nat) (cs:Nat)
    (f:Nat → List Nat → List Nat → Nat → Bool) :
    allSubsetsRemaining c bound todo D S kept (cs + subsetChargeSum charge todo) f =
      allSubsetsNodup c bound todo D S kept cs f:=by
  induction todo generalizing D S kept cs with
  | nil => simp [allSubsetsRemaining,allSubsetsNodup,subsetChargeSum,
      force_eq,forceList_eq]
  | cons r todo ih =>
      simp only [allSubsetsRemaining,allSubsetsNodup,force_eq,
        subsetChargeSum_cons,← Nat.add_assoc]
      have hsub:Nat.sub (cs + charge r + subsetChargeSum charge todo) (charge r) =
          cs + subsetChargeSum charge todo:=by
        change (cs + charge r + subsetChargeSum charge todo) - charge r = _
        rw [Nat.add_right_comm cs (charge r),Nat.add_sub_cancel]
      rw [hsub,ih D S (r::kept) (cs + charge r),
        ih (Nat.mul D r) (r::S) kept cs]
      rfl
theorem allSubsetsRemaining_small (c bound:Nat) (todo:List Nat)
    (D:Nat) (S kept:List Nat) (cs:Nat)
    (f:Nat → List Nat → List Nat → Nat → Bool)
    (hf:∀ d T R t,c + t < 2 → f d T R t = true)
    (hs:c + cs < 2) :
    allSubsetsRemaining c bound todo D S kept cs f = true:=by
  induction todo generalizing D S kept cs with
  | nil => simpa only [allSubsetsRemaining,force_eq,forceList_eq] using hf D S kept.reverse cs hs
  | cons r todo ih =>
      have hs':c + Nat.sub cs (charge r) < 2 :=
        Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.sub_le cs (charge r)) c) hs
      simp only [allSubsetsRemaining,force_eq,ih D S (r::kept) cs hs,
        ih (Nat.mul D r) (r::S) kept (Nat.sub cs (charge r)) hs']
      cases Nat.ble (Nat.mul (Nat.mul 2 D) r) (Nat.add bound 1) <;> rfl
theorem allSubsetsRemainingPruned_eq (c bound:Nat) (todo:List Nat)
    (D:Nat) (S kept:List Nat) (cs:Nat)
    (f:Nat → List Nat → List Nat → Nat → Bool)
    (hf:∀ d T R t,c + t < 2 → f d T R t = true) :
    allSubsetsRemainingPruned c bound todo D S kept cs f =
      allSubsetsRemaining c bound todo D S kept cs f:=by
  induction todo generalizing D S kept cs with
  | nil => simp only [allSubsetsRemainingPruned,allSubsetsRemaining,force_eq,forceList_eq]
  | cons r todo ih =>
      simp only [allSubsetsRemainingPruned,allSubsetsRemaining,force_eq]
      rw [ih D S (r::kept) cs]
      congr 1
      congr 1
      cases h:Nat.blt (Nat.add c (Nat.sub cs (charge r))) 2
      · exact ih (Nat.mul D r) (r::S) kept (Nat.sub cs (charge r))
      · have hs:c + Nat.sub cs (charge r) < 2:=by
          exact Nat.blt_eq.mp h
        exact (allSubsetsRemaining_small c bound todo (Nat.mul D r) (r::S) kept
          (Nat.sub cs (charge r)) f hf hs).symm
theorem allSubsetsRemainingPruned_eq_acc (c bound:Nat) (todo:List Nat)
    (D:Nat) (S kept:List Nat) (cs:Nat)
    (f:Nat → List Nat → List Nat → Nat → Bool)
    (hf:∀ d T R t,c + t < 2 → f d T R t = true) :
    allSubsetsRemainingPruned c bound todo D S kept (cs + subsetChargeSum charge todo) f =
      allSubsetsNodup c bound todo D S kept cs f:=by
  rw [allSubsetsRemainingPruned_eq _ _ _ _ _ _ _ _ hf,
    allSubsetsRemaining_eq_acc]
theorem allSubsetsRemainingPruned_eq_acc_initial (c bound:Nat) (todo:List Nat)
    (f:Nat → List Nat → List Nat → Nat → Bool)
    (hf:∀ d T R t,c + t < 2 → f d T R t = true) :
    allSubsetsRemainingPruned c bound todo 1 [] [] (subsetChargeSum charge todo) f =
      allSubsetsNodup c bound todo 1 [] [] 0 f:=by
  simpa only [Nat.zero_add] using
    allSubsetsRemainingPruned_eq_acc c bound todo 1 [] [] 0 f hf
theorem descendingFrom_spec (prev:Nat) (xs:List Nat)
    (h:descendingFrom prev xs = true) :
    (∀ x ∈ xs,x < prev) ∧ xs.Nodup:=by
  induction xs generalizing prev with
  | nil => simp
  | cons x xs ih =>
      simp only [descendingFrom,Bool.and_eq_true,Nat.blt_eq] at h
      have hr:=ih x h.2
      constructor
      · intro y hy
        cases List.mem_cons.mp hy with
        | inl he => exact he ▸ h.1
        | inr ht => exact Nat.lt_trans (hr.1 y ht) h.1
      · apply List.nodup_cons.mpr
        refine ⟨?_,hr.2⟩
        intro hx
        exact (Nat.lt_irrefl x) (hr.1 x hx)
theorem strictDescB_nodup (xs:List Nat) (h:strictDescB xs = true) :
    xs.Nodup:=by
  cases xs with
  | nil => simp
  | cons x xs =>
      have hr:=descendingFrom_spec x xs h
      apply List.nodup_cons.mpr
      refine ⟨?_,hr.2⟩
      intro hx
      exact (Nat.lt_irrefl x) (hr.1 x hx)
theorem allCandidatesLazy_eq_advice (rts:List Nat) (c L X:Nat)
    (f:Nat × Nat × List Nat → Bool) :
    allCandidatesLazy rts c L X f = allCandidatesAdvice rts c L X f:=by
  unfold allCandidatesLazy
  rw [force_eq]
  cases h:strictDescB rts
  · rfl
  · simp only [Bool.cond_true,force_eq,allPowers_early]
    have hn:=strictDescB_nodup rts h
    refine (allSubsetsRemainingPruned_eq_acc_initial c X rts _ ?_).trans ?_
    · intro D S R cs hs
      apply allRange_pointwise_true
      intro j
      apply allPowers_small
      exact Nat.blt_eq.mpr
        (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.sub_le c j) cs) hs)
    · rw [allSubsetsNodup_eq_initial c X rts hn]
      simp only [allCandidatesAdvice,force_eq,forceList_eq,subsetChargeSum]
theorem allSubsetsThin_eq (c bound:Nat) (todo:List Nat)
    (D:Nat) (S kept:List Nat) (cs:Nat) (f:Nat → List Nat → Nat → Bool) :
    allSubsetsThin c bound todo D S cs f =
      allSubsetsRemainingPruned c bound todo D S kept cs (fun d T _ t => f d T t):=by
  induction todo generalizing D S kept cs with
  | nil => simp only [allSubsetsThin,allSubsetsRemainingPruned,force_eq,forceList_eq]
  | cons r todo ih =>
      simp only [allSubsetsThin,allSubsetsRemainingPruned,force_eq]
      rw [ih D S (r::kept) cs,ih (Nat.mul D r) (r::S) kept (Nat.sub cs (charge r))]
theorem allPowers_single_cond_of
    (hsingle:∀ (pc m L X:Nat) (pass f fFast:Nat → Bool),
      pc = 2 → m % 2 = 1 → m % 3 ≠ 0 →
      allPowers pc m (FastLog.fastLog ((L + 1) / m))
        (FastLog.fastLog ((X + 1) / m))
        (guardStep pc m L X pass f) fFast = guardStep pc m L X pass f 2)
    (pc m L X:Nat) (pass f fFast:Nat → Bool) :
    cond (Bool.and (Nat.beq pc 2) (Bool.and (Nat.beq (Nat.mod m 2) 1)
      (Bool.not (Nat.beq (Nat.mod m 3) 0))))
      (guardStep pc m L X pass f 2)
      (allPowers pc m (FastLog.fastLog (Nat.div (Nat.succ L) m))
        (FastLog.fastLog (Nat.div (Nat.succ X) m)) (guardStep pc m L X pass f) fFast) =
      allPowers pc m (FastLog.fastLog (Nat.div (Nat.succ L) m))
        (FastLog.fastLog (Nat.div (Nat.succ X) m)) (guardStep pc m L X pass f) fFast:=by
  cases h:Bool.and (Nat.beq pc 2) (Bool.and (Nat.beq (Nat.mod m 2) 1)
      (Bool.not (Nat.beq (Nat.mod m 3) 0)))
  · rfl
  · have hh:=h
    simp only [Bool.and_eq_true,Nat.beq_eq,Bool.not_eq_true',Bool.eq_false_iff,
      ne_eq] at hh
    exact (hsingle pc m L X pass f fFast hh.1 hh.2.1 hh.2.2).symm
theorem allCandidatesThin_eq_lazy_of
    (hsingle:∀ (pc m L X:Nat) (pass f fFast:Nat → Bool),
      pc = 2 → m % 2 = 1 → m % 3 ≠ 0 →
      allPowers pc m (FastLog.fastLog ((L + 1) / m))
        (FastLog.fastLog ((X + 1) / m))
        (guardStep pc m L X pass f) fFast = guardStep pc m L X pass f 2)
    (rts:List Nat) (c L X:Nat) (f:Nat × Nat × List Nat → Bool) :
    allCandidates rts c L X f = allCandidatesLazy rts c L X f:=by
  simp only [allCandidates,allCandidatesLazy,force_eq]
  apply congrArg (fun t => cond (strictDescB rts) t (allCandidatesAdvice rts c L X f))
  rw [allSubsetsThin_eq c X rts 1 [] []]
  congr 1
  funext D S R cs
  congr 1
  funext j
  let pc:=Nat.add (Nat.sub c j) cs
  let m:=Nat.mul (Nat.pow 3 j) D
  have h:=allPowers_single_cond_of hsingle pc m L X primePass
    (fun q => f (q,j,S)) (guardStepFast pc m L X (fun q => f (q,j,S)))
  unfold guardStep guardStepFast at h
  simp only [force_eq,pc,m] at h
  exact congrArg (fun t => cond (Nat.blt (Nat.add (Nat.sub c j) cs) 2) true t) h
theorem allCandidates_eq_advice (rts:List Nat) (c L X:Nat)
    (f:Nat × Nat × List Nat → Bool) :
    allCandidates rts c L X f = allCandidatesAdvice rts c L X f:=by
  exact (allCandidatesThin_eq_lazy_of allPowers_single_no_log rts c L X f).trans
    (allCandidatesLazy_eq_advice rts c L X f)
end PrimitiveCached
namespace PrimitiveCached
theorem allCandidates_eq_slow (rts:List Nat) (c L X:Nat)
    (f:Nat × Nat × List Nat → Bool) :
    allCandidates rts c L X f = allCandidatesSlow rts c L X f :=
  (allCandidates_eq_advice rts c L X f).trans
    (allCandidatesAdvice_eq_slow rts c L X f)
end PrimitiveCached
namespace PrimitiveCached
def ble_decide (a b:Nat):Nat.ble a b = decide (a ≤ b):=by
  apply Bool.eq_iff_iff.mpr
  simp only [Nat.ble_eq,decide_eq_true_eq]
def blt_decide (a b:Nat):Nat.blt a b = decide (a < b):=by
  apply Bool.eq_iff_iff.mpr
  simp only [Nat.blt_eq,decide_eq_true_eq]
def beq_generic (a b:Nat):Nat.beq a b = (a == b):=by
  apply Bool.eq_iff_iff.mpr
  simp only [Nat.beq_eq,beq_iff_eq]
def allRange_eq_cps (n:Nat) (f:Nat → Bool) :
    allRange n f = CompactSearch.allRange n f:=by
  induction n with
  | zero => rfl
  | succ n ih => simp only [allRange,CompactSearch.allRange,ih]
def allSubsets_eq_cps (bound:Nat) (rts:List Nat) (D:Nat) (S:List Nat)
    (f:Nat × List Nat → Bool) :
    allSubsets bound rts D S f = CompactSearch.allSubsets bound rts D S f:=by
  induction rts generalizing D S with
  | nil => rfl
  | cons r rs ih =>
    simp only [allSubsets,CompactSearch.allSubsets,force_eq,CompactSearch.force_eq,
      ih,Bool.cond_eq_ite,Nat.ble_eq,Nat.succ_eq_add_one] <;> rfl
def allCandidates_eq_cps (rts:List Nat) (c L X:Nat)
    (f:Nat × Nat × List Nat → Bool) :
    allCandidates rts c L X f = CompactSearch.allCandidatesCPS rts c L X f:=by
  rw [allCandidates_eq_slow]
  simp only [allCandidatesSlow,CompactSearch.allCandidatesCPS,allSubsets_eq_cps,
    allRange_eq_cps,force_eq,forceList_eq,CompactSearch.force_eq,
    memB_eq,charge_eq,charge_sum_eq]
  simp only [CompactSearch.potential,List.map_cons,List.sum_cons,
    Bool.cond_eq_ite,ble_decide,blt_decide,Nat.succ_eq_add_one,
    primePass,cheapPass,CompactSearch.primePass,Bool.and_assoc]
  congr 1
  funext ds
  rcases ds with ⟨D,S⟩
  congr 1
  funext j
  congr 1
  funext i
  congr 1
  congr 1
  have add_swap (a b c:Nat):Nat.add (Nat.add a b) c = Nat.add a (Nat.add c b):=by
    change (a + b) + c = a + (c + b)
    omega
  rw [add_swap]
  rfl
def runH_eq_cps (required:Nat) (hole:CompactSearch.State → Bool) (fuel:Nat)
    (rts:List Nat) (c L n d:Nat) (seen:Bool) :
    runH required hole fuel rts c L n d seen =
      CompactSearch.runHCPS required hole fuel rts c L n d seen:=by
  induction fuel generalizing rts c L n d seen with
  | zero => rfl
  | succ fuel ih =>
    simp only [runH,CompactSearch.runHCPS,force_eq,forceBool_eq,forceList_eq,
      CompactSearch.force_eq,CompactSearch.forceList_eq,potential_eq,
      tailOK_eq,upper_eq,refineUpper_eq,maxB_eq,minB_eq,
      allCandidates_eq_cps,memB_eq,ih,ble_decide,blt_decide,beq_generic,
      Bool.cond_eq_ite,decide_eq_true_eq,Nat.succ_eq_add_one,Bool.or_assoc] <;> rfl
def runH_eq (required:Nat) (hole:CompactSearch.State → Bool) (fuel:Nat)
    (rts:List Nat) (c L n d:Nat) (seen:Bool) :
    runH required hole fuel rts c L n d seen =
      CompactSearch.runH required hole fuel rts c L n d seen:=by
  rw [runH_eq_cps,CompactSearch.runHCPS_eq]
end PrimitiveCached
namespace PrimitiveCached
def forceState {α:Type} (s:CompactSearch.State) (f:CompactSearch.State → α):α :=
  forceList s.rts fun rts =>
  force s.c fun c => force s.L fun L => force s.n fun n => force s.d fun d =>
  forceBool s.seen fun seen => f ⟨rts,c,L,n,d,seen⟩
def forceStates {α:Type} (ss:List CompactSearch.State)
    (f:List CompactSearch.State → α):α :=
  match ss with
  | [] => f []
  | s :: ss => forceState s fun s => forceStates ss fun ss => f (s :: ss)
end PrimitiveCached
namespace PrimitiveCached
theorem forceState_eq {α:Type} (s:CompactSearch.State)
    (f:CompactSearch.State → α):forceState s f = f s:=by
  simp only [forceState,forceList_eq,force_eq,forceBool_eq]
theorem forceStates_eq {α:Type} (ss:List CompactSearch.State)
    (f:List CompactSearch.State → α):forceStates ss f = f ss:=by
  induction ss generalizing f with
  | nil => rfl
  | cons s ss ih => simp only [forceStates,forceState_eq,ih]
end PrimitiveCached
namespace PrimitiveCached
def runForced (required:Nat) (hs:List CompactSearch.State)
    (fuel:Nat) (s:CompactSearch.State):Bool :=
  forceStates hs fun hs =>
  forceState s fun s =>
  runH required (CompactSearch.hole hs) fuel s.rts s.c s.L s.n s.d s.seen
theorem runForced_eq (required:Nat) (hs:List CompactSearch.State)
    (fuel:Nat) (s:CompactSearch.State) :
    runForced required hs fuel s =
      runH required (CompactSearch.hole hs) fuel s.rts s.c s.L s.n s.d s.seen:=by
  simp only [runForced,forceStates_eq,forceState_eq]
end PrimitiveCached
namespace CompactSearch
structure TableBlock where
  state:State
  fuel:Nat
  holes:List Nat
def tableDefault:TableBlock :=
  ⟨⟨[],0,0,0,0,false⟩,0,[]⟩
def tableRow (rows:List TableBlock) (i:Nat):TableBlock :=
  rows.getD i tableDefault
def tableHoles (rows:List TableBlock) (b:TableBlock):List State :=
  b.holes.map fun j => (tableRow rows j).state
def tableCheck (step:State → Option (List (Option State)))
    (rows:List TableBlock) (i:Nat):Bool :=
  let b:=tableRow rows i
  ChunkCore.cut step (hole (tableHoles rows b)) b.fuel b.state
def tableChecks (step:State → Option (List (Option State)))
    (rows:List TableBlock):Bool :=
  (List.range rows.length).all fun i => tableCheck step rows i
def tableOrdered (rows:List TableBlock):Bool :=
  (List.range rows.length).all fun i =>
    (tableRow rows i).holes.all fun j => Nat.blt j i
def common_fuel (step:State → Option (List (Option State)))
    (states:List State)
    (hs:∀ s ∈ states,∃ F,ChunkCore.walk step F s = true) :
    ∃ F,∀ s ∈ states,ChunkCore.walk step F s = true:=by
  revert hs
  induction states with
  | nil =>
    intro hs
    exact ⟨0,by simp⟩
  | cons a as ih =>
    intro hs
    obtain ⟨fa,ha⟩:=hs a (by simp)
    obtain ⟨fb,hb⟩:=ih (fun s hmem => hs s (by simp [hmem]))
    refine ⟨fa + fb,?_⟩
    intro s hmem
    rcases List.mem_cons.mp hmem with rfl | hmem
    · exact ChunkCore.walk_mono step (by omega) ha
    · exact ChunkCore.walk_mono step (by omega) (hb s hmem)
def table_sound (step:State → Option (List (Option State)))
    (rows:List TableBlock)
    (hcheck:∀ i < rows.length,tableCheck step rows i = true)
    (horder:∀ i < rows.length,∀ j ∈ (tableRow rows i).holes,j < i) :
    ∀ i < rows.length,
      ∃ F,ChunkCore.walk step F (tableRow rows i).state = true:=by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    have hholes:∀ s ∈ tableHoles rows (tableRow rows i),
        ∃ F,ChunkCore.walk step F s = true:=by
      intro s hs
      change s ∈ (tableRow rows i).holes.map
        (fun j => (tableRow rows j).state) at hs
      obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hs
      have hji:j < i:=horder i hi j hj
      exact ih j hji (Nat.lt_trans hji hi)
    obtain ⟨F,hF⟩:=common_fuel step (tableHoles rows (tableRow rows i)) hholes
    refine ⟨(tableRow rows i).fuel + F,?_⟩
    exact cut_extend_list step (tableHoles rows (tableRow rows i)) F hF
      (tableRow rows i).fuel (tableRow rows i).state (hcheck i hi)
def table_sound_of_checks (step:State → Option (List (Option State)))
    (rows:List TableBlock)
    (hcheck:tableChecks step rows = true)
    (horder:tableOrdered rows = true) :
    ∀ i < rows.length,
      ∃ F,ChunkCore.walk step F (tableRow rows i).state = true:=by
  apply table_sound step rows
  · simpa only [tableChecks,List.all_eq_true,List.mem_range] using hcheck
  · simpa only [tableOrdered,List.all_eq_true,List.mem_range,Nat.blt_eq] using horder
def table_last_sound (step:State → Option (List (Option State)))
    (rows:List TableBlock)
    (hcheck:∀ i < rows.length,tableCheck step rows i = true)
    (horder:∀ i < rows.length,∀ j ∈ (tableRow rows i).holes,j < i)
    (hne:0 < rows.length) :
    ∃ F,ChunkCore.walk step F (tableRow rows (rows.length - 1)).state = true:=by
  exact table_sound step rows hcheck horder (rows.length - 1) (by omega)
end CompactSearch
namespace CompactSearch
def fastCheck (required:Nat) (rows:List TableBlock) (i:Nat):Bool :=
  let b:=tableRow rows i
  PrimitiveCached.runForced required (tableHoles rows b) b.fuel b.state
theorem tableCheck_eq_fastCheck (required:Nat) (rows:List TableBlock) (i:Nat) :
    tableCheck (oneStep required) rows i = fastCheck required rows i:=by
  unfold fastCheck
  rw [tableCheck,cut_eq_runH,← PrimitiveCached.runH_eq,
    ← PrimitiveCached.runForced_eq]
theorem tableCheck_of_fastCheck (required:Nat) (rows:List TableBlock) (i:Nat)
    (h:fastCheck required rows i = true) :
    tableCheck (oneStep required) rows i = true :=
  (tableCheck_eq_fastCheck required rows i).trans h
end CompactSearch
namespace NumberPotential
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R3
def target_of_checks {f5 f11 f17:ℕ}
    (check5:CompactSearch.run 5 f5 [] 4 5 1 1 false = true)
    (check11:CompactSearch.run 11 f11 [] 4 6 1 1 false = true)
    (check17:CompactSearch.run 17 f17 [] 4 6 1 1 false = true) :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R3.H2:=by
  classical
  refine ⟨95,?_⟩
  intro p k e C hcase T hT hpT hodd hno3 hw3 hbal hcard
  set s:=∑ x ∈ T,(x + 1).factorization 2
  set A:=s + k + 7
  let Q:Finset ℕ:=insert p T
  have hp_info:p.Prime ∧ p ≠ 2 ∧ p ≠ 3 ∧
      (p + 1).factorization 3 + e = 4 ∧
      2 ^ k * 243 * p = (p + 1) * C:=by
    rcases hcase with ⟨rfl,rfl,rfl,rfl⟩ |
      ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
    · refine ⟨by decide,by decide,by decide,?_,by decide⟩
      rw [val_eq (n:=6) (p:=3) (k:=1) (by decide)
        Nat.prime_three (by decide) (by decide)]
    · refine ⟨by decide,by decide,by decide,?_,by decide⟩
      rw [val_eq (n:=12) (p:=3) (k:=1) (by decide)
        Nat.prime_three (by decide) (by decide)]
    · refine ⟨by decide,by decide,by decide,?_,by decide⟩
      rw [val_eq (n:=18) (p:=3) (k:=2) (by decide)
        Nat.prime_three (by decide) (by decide)]
  have hpban:p ∉ ([2,3,23,137,547]:List ℕ):=by
    rcases hcase with ⟨rfl,_,_,_⟩ | ⟨rfl,_,_,_⟩ | ⟨rfl,_,_,_⟩ <;> decide
  have hQ:∀ x ∈ Q,x.Prime ∧ x ≠ 2 ∧ x ≠ 3:=by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxT
    · exact ⟨hp_info.1,hp_info.2.1,hp_info.2.2.1⟩
    · exact ⟨(hT x hxT).1,fun hh => (hT x hxT).2 (by simp [hh]),
        fun hh => (hT x hxT).2 (by simp [hh])⟩
  have hban:∀ x ∈ Q,x ∉ ([2,3,23,137,547]:List ℕ):=by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxT
    · exact hpban
    · simpa using (hT x hxT).2
  have hw3Q:∑ x ∈ Q,(x + 1).factorization 3 = 4:=by
    rw [Finset.sum_insert hpT,hw3]
    exact hp_info.2.2.2.1
  have hEQ:(2 ^ A + 1) * (∏ x ∈ Q,(x + 1)) =
      2 ^ (s + k) * 243 * (∏ x ∈ Q,x):=by
    rw [Finset.prod_insert hpT,Finset.prod_insert hpT,pow_add (2:ℕ) s k]
    calc
      (2 ^ A + 1) * ((p + 1) * ∏ x ∈ T,(x + 1)) =
          (p + 1) * ((2 ^ A + 1) * ∏ x ∈ T,(x + 1)):=by ring
      _ = (p + 1) * (2 ^ s * C * ∏ x ∈ T,x):=by rw [hbal]
      _ = 2 ^ s * ((p + 1) * C) * ∏ x ∈ T,x:=by ring
      _ = 2 ^ s * (2 ^ k * 243 * p) * ∏ x ∈ T,x:=by rw [← hp_info.2.2.2.2]
      _ = 2 ^ s * 2 ^ k * 243 * (p * ∏ x ∈ T,x):=by ring
  have hc:NormalizedForest.Config Q :=
    NormalizedForest.Config.of_equation hQ (by omega) hEQ
  have hcharge:CompactSearch.charge = charge BadRed.eligible:=by
    funext x
    simp [CompactSearch.charge,charge]
  have hpot:∀ L,3 ≤ NormalizedForest.potential CompactSearch.charge Q L:=by
    intro L
    rw [hcharge]
    exact potential_ge_three hQ hodd hno3 hw3Q hEQ hcard L
  have hpass:∀ x ∈ Q,CompactSearch.primePass x = true :=
    fun x hx => CompactSearch.primePass_true (hQ x hx).1
  have hhi:NormalizedForest.rho Q ≤ (243:ℚ) / 128 :=
    (NormalizedForest.rho_lt_limit (fun x hx => (hQ x hx).1) rfl hEQ).le
  have hgap:NormalizedForest.rho Q ≤ CompactSearch.limit:=by
    by_cases h5:5 ∈ Q
    · exact CompactSearch.run_gap hc h5 hban hpass hpot hhi check5
    · rcases hcase with ⟨rfl,_,_,_⟩ | ⟨rfl,_,_,_⟩ | ⟨rfl,_,_,_⟩
      · exact False.elim (h5 (Finset.mem_insert_self 5 T))
      · exact CompactSearch.run_gap_no5 hc h5 (Finset.mem_insert_self 11 T)
          hban hpass hpot hhi check11
      · exact CompactSearch.run_gap_no5 hc h5 (Finset.mem_insert_self 17 T)
          hban hpass hpot hhi check17
  exact NormalizedForest.exponent_le_of_gap (fun x hx => (hQ x hx).1) rfl hEQ hgap
end NumberPotential
namespace Checks5
open CompactSearch
def pickRoots:Nat → List Nat → List Nat
  | _,[] => []
  | m,x :: xs => if m % 2 == 1 then x :: pickRoots (m / 2) xs else pickRoots (m / 2) xs
def E (s:State) (qs:List Nat) (mask c:Nat):State :=
  ⟨pickRoots mask (qs.reverse ++ s.rts),c,qs.foldl (fun _ q => q+1) s.L,
    (qs.map Nat.succ).foldl Nat.mul s.n,qs.foldl Nat.mul s.d,true⟩
def I (s:State) (q mask c:Nat):State :=
  ⟨pickRoots mask (q :: s.rts),c,q+1,s.n*(q+1),s.d*q,true⟩
def PV:State:= ⟨[],4,5,1,1,false⟩
def PT:=E PV [5,7,11,13] 11 2
def PU:=E PV [5,7,11,19] 7 2
def PR:=I PT 31 15 2
def PS:=I PT 17 15 0
def PN:=E PT [19,31] 15 2
def PQ:=I PS 19 15 0
def PK:=I PN 43 15 2
def PM:=I PN 37 27 2
def PE:=I PM 47 31 1
def PH:=I PM 43 15 2
def PJ:=I PK 61 27 2
def PP:=E PQ [31,67] 55 0
def EI:=I PE 73 59 1
def OK:=I PH 47 31 1
def ON:=I PH 61 23 2
def PG:=I PH 73 27 2
def PI:=E PK [47,61] 55 1
def DF:=I PI 103 31 1
def Db:=E PE [61,73] 103 1
def EH:=I EI 103 47 1
def Er:=I OK 127 63 1
def Fn:=I ON 127 31 2
def Fq:=I ON 73 23 2
def OF:=I PG 127 31 2
def PD:=E PE [61,103] 79 1
def PL:=E PM [61,73,103] 71 2
def Ai:=E PI [127,151] 95 1
def DB:=I DF 127 63 1
def DE:=I DF 151 31 1
def Da:=I Db 311 47 0
def EM:=I Er 761 125 0
def EP:=I Er 887 111 0
def Ek:=E OK [103,3967] 31 1
def Eo:=I Er 991 95 1
def Ep:=I Er 743 95 0
def Eq:=I Er 443 111 0
def FB:=I Fn 191 63 1
def Fd:=E ON [103,383] 31 1
def Fm:=I Fn 311 31 1
def Nz:=E PG [103,127] 31 2
def OJ:=E OK [103,5827] 27 1
def OM:=E ON [103,191] 31 1
def PC:=E PE [61,127,191] 223 0
def Ah:=I Ai 191 127 0
def Cn:=I DB 751 111 1
def Cr:=I DB 607 63 1
def Cv:=I DB 487 119 1
def Cx:=I DB 823 123 1
def Cy:=I DB 383 127 0
def Cz:=I DB 761 125 0
def DA:=I DB 563 111 0
def DC:=I DE 383 63 0
def DD:=E DF [113,487] 55 0
def DO:=E Db [383,1951] 119 0
def DV:=E Db [383,1531] 125 0
def DZ:=E Db [383,1663] 95 0
def Dz:=E EH [127,823] 123 1
def ED:=E EH [127,617] 123 0
def EF:=E EH [127,991] 95 1
def EG:=E EH [127,761] 125 0
def Ed:=I Ek 7621 27 1
def Eg:=I Ek 7933 61 1
def Ej:=I Ek 6143 63 0
def Em:=I Eo 1523 123 0
def Ey:=I FB 761 123 0
def Ez:=I FB 887 95 0
def FA:=I FB 1523 123 0
def FX:=I OM 8191 63 1
def Fa:=I Fd 823 59 1
def Fb:=I Fd 487 55 1
def Fc:=I Fd 887 31 0
def Fl:=E Fn [383,487] 119 1
def Fp:=E Fq [1663,1951] 23 2
def Ni:=I Nz 8191 63 2
def Nm:=I Nz 6143 63 1
def Np:=I Nz 7873 29 2
def Nv:=E PG [103,191,383] 63 0
def Nx:=I Nz 9343 55 2
def Ny:=I Nz 4943 59 1
def OE:=E OF [191,383] 127 0
def OI:=E OK [103,2293,8191] 31 1
def OL:=I OM 6143 63 0
def PA:=E PL [127,191] 63 1
def PF:=E PG [103,191,617] 59 0
def Ab:=I Ah 1951 239 0
def Ad:=I Ah 1663 127 0
def At:=I Cy 1951 239 0
def CL:=I Cr 823 119 1
def CS:=I Cr 761 123 0
def Cd:=I Cv 1523 123 0
def Cl:=I Cn 823 119 1
def Cm:=I Cn 1523 123 0
def Cq:=I Cr 1213 125 1
def Ct:=I Cv 1031 95 0
def Cu:=I Cv 5503 95 1
def Cw:=E DB [617,751] 215 0
def DN:=I DO 8191 127 0
def DU:=I DV 8191 127 0
def Dr:=I ED 3967 95 0
def Dw:=I Dz 1523 123 0
def Dx:=I Dz 1487 95 0
def Dy:=I Dz 3967 95 1
def EL:=E EM [991,8191] 191 0
def Ea:=I Ed 8191 31 1
def Eh:=I Ej 8191 127 0
def Ex:=I Ey 1951 119 0
def FU:=I FX 13183 119 1
def FV:=I FX 16381 125 1
def FW:=I FX 14207 63 0
def FZ:=I Fb 1531 59 1
def Fk:=I Fl 887 95 0
def Mm:=I Ni 13183 119 2
def Ms:=I Ni 16381 125 2
def Mz:=I Ni 9343 111 2
def NF:=I Ni 11903 63 1
def NK:=I Ni 9887 119 1
def NN:=I Ni 26161 115 2
def NW:=I Nm 13183 119 1
def Nc:=I Nm 24571 125 1
def Nf:=I Nm 26161 115 1
def Ng:=I Ni 13577 47 1
def Nh:=I Ni 18541 107 2
def Nl:=I Nm 18541 107 1
def No:=I Np 13183 27 2
def Nu:=I Nv 3967 63 0
def Nw:=I Ny 48767 59 0
def OD:=I OE 991 191 0
def OH:=I OI 13183 55 1
def Oi:=I PA 617 119 0
def Ou:=E PL [127,383,487] 95 1
def Oy:=I PA 823 119 1
def Oz:=I PA 1523 123 0
def PO:=E PP [127,991,8191,16381,131071] 955 0
def Aa:=I Ab 4831 247 0
def Ag:=E Ai [383,487,1531] 475 0
def Ar:=I At 13183 239 0
def As:=I At 15607 253 0
def Bf:=I CL 6143 127 0
def CF:=I Cq 1951 111 1
def CJ:=I CL 7283 123 0
def CK:=I CL 8191 127 1
def CR:=I CS 8191 127 0
def Cc:=I Cd 5503 95 0
def Ck:=I Cl 6007 123 1
def Cp:=E Cr [1523,1951] 215 0
def DM:=I DN 9343 239 0
def DS:=I DU 30367 183 0
def DT:=I DU 31231 239 0
def DY:=E DZ [8191,16381] 253 0
def Dl:=I Dw 6091 125 0
def Dq:=I Dr 7933 125 0
def Ds:=I Dy 6143 127 0
def Dv:=I Dw 8191 127 0
def EC:=E ED [2467,8191] 251 0
def EE:=E EF [1523,6091] 245 0
def Ef:=E Eg [8191,14207] 63 0
def Ei:=E Ek [7103,8191,13183] 111 0
def FP:=I FU 131071 127 1
def FQ:=I FW 131071 127 0
def FR:=I FV 72223 47 1
def FS:=I FV 50263 103 1
def FT:=I FV 131071 127 1
def FY:=I FZ 8191 63 1
def Fj:=E Fp [6143,8191] 63 1
def Jr:=I Mz 131071 127 2
def Jx:=I Mz 195071 119 1
def KE:=I Mz 63487 63 2
def KH:=I Mz 95231 63 1
def KJ:=I Mz 156971 103 1
def KL:=I Mz 79103 111 1
def Kp:=I Mm 48767 119 1
def Ku:=I Mm 63487 63 2
def Kw:=I Mm 74167 103 2
def LJ:=I NK 131071 127 1
def LM:=I NK 74167 103 1
def MW:=I Ms 18541 107 2
def Ma:=I Ms 26161 115 2
def Md:=I Ms 28031 111 1
def Mg:=I Ms 39551 119 1
def Mk:=I Mm 28031 111 1
def Ml:=I Mm 131071 127 2
def Mo:=I Ms 48767 123 1
def Mp:=I Ms 19157 55 1
def Mq:=I Ms 63487 63 2
def Mr:=I Ms 74167 107 2
def Mv:=I Mz 196583 123 1
def Mw:=I Mz 262111 123 2
def Mx:=I Mz 253951 63 2
def My:=I Mz 210943 111 2
def NA:=I NF 48767 119 0
def NB:=I NF 74167 87 1
def NC:=I NF 131071 127 1
def ND:=I NF 39551 111 0
def NE:=I NF 26161 103 1
def NH:=I NK 149503 111 1
def NI:=I NK 63487 63 1
def NJ:=I NK 95231 63 0
def NM:=I NN 28031 55 1
def NP:=I Nc 63487 63 1
def NU:=I NW 253951 63 1
def NV:=I NW 131071 127 1
def NX:=I Nc 48767 123 0
def NY:=I Nc 131071 127 1
def NZ:=I Nc 74167 107 1
def Na:=I Nc 39551 119 0
def Nb:=I Nc 26161 115 1
def Ne:=I Nf 52321 61 1
def Nk:=I Nl 63487 31 1
def Nt:=E Nv [8191,9343] 223 0
def OG:=I OH 131071 63 1
def OW:=I Oy 1951 95 1
def Oa:=I Oy 2683 31 1
def Oh:=I Oi 8191 127 0
def Os:=I Ou 823 111 1
def Ot:=I Ou 617 111 0
def Ow:=I Oy 6143 127 0
def Ox:=I Oy 2927 95 0
def AY:=E Ab [3301,8191] 223 0
def Ap:=I Ar 131071 255 0
def Aq:=I As 131071 255 0
def Be:=I Bf 8191 255 0
def CD:=I CF 6143 127 0
def CE:=I CF 8191 127 1
def CG:=I CK 11467 159 1
def CH:=I CK 16381 253 1
def CQ:=I CR 16381 253 0
def Cj:=E Cl [1951,8191] 223 1
def Cs:=E Ct [8191,26161] 207 0
def DL:=I DM 15607 247 0
def DQ:=I DT 131071 255 0
def DX:=E DZ [8191,11467,131071] 319 0
def EA:=I EC 63487 191 0
def EB:=I EC 131071 255 0
def EJ:=E EL [131071,262111] 507 0
def EK:=E EL [131071,246271] 127 0
def EW:=E Ed [7933,8191,131071] 111 1
def Ec:=E Ed [7933,8191,243871] 103 1
def Ee:=E Eg [8191,13183,16381] 235 1
def Ew:=E Ex [8191,15391] 63 0
def FL:=I FP 196583 247 0
def FM:=I FP 262111 247 1
def FN:=I FP 499711 223 1
def FO:=I FP 316391 251 0
def Fi:=I Fj 16381 125 1
def JF:=I Jr 210943 223 2
def JN:=I Jr 196583 247 1
def JT:=I Jr 195071 239 1
def JY:=I Jr 253951 127 2
def Je:=I Jr 262111 247 2
def Jl:=I My 253951 63 2
def Jo:=I Jr 156971 207 1
def Jp:=I Jr 524287 255 2
def Jq:=I Jr 408703 95 2
def Jv:=I Jx 210943 111 1
def Jw:=I Jx 253951 63 1
def KD:=I KE 524287 127 2
def KF:=I KH 131071 127 1
def KG:=I KH 210943 95 1
def KI:=I KJ 253951 31 1
def KK:=I KL 253951 63 1
def Kh:=I Mk 131071 127 1
def Km:=I Kp 131071 127 1
def Kn:=I Kp 63487 63 1
def Ko:=I Kp 149503 111 1
def Kt:=I Ku 131071 127 2
def LB:=I LM 131071 63 1
def LG:=I LJ 253951 127 1
def LH:=I LJ 195071 239 0
def LI:=I LJ 149503 223 1
def LL:=I LM 253951 31 1
def Lx:=I MW 131071 63 2
def ML:=I Ma 52321 61 2
def MQ:=I Ma 63487 31 2
def MV:=I MW 210943 55 2
def MZ:=I Ma 95231 31 1
def Mb:=I Md 131071 127 1
def Mc:=I Md 63487 63 1
def Me:=I Mg 63487 63 1
def Mf:=I Mg 131071 127 1
def Mh:=I Ml 149503 223 2
def Mj:=I Mk 253951 63 1
def Mn:=I Mo 63487 63 1
def Mt:=I Mx 262111 119 2
def Mu:=I My 262111 119 2
def NG:=I NI 131071 127 1
def NO:=I NP 74167 87 1
def NT:=I NV 524287 255 1
def Nd:=I Ne 63487 31 1
def Nn:=E Np [9343,131071,210943] 79 2
def Nq:=I Nt 78691 207 0
def Nr:=I Nt 63487 127 0
def Ns:=I Nt 131071 255 0
def OC:=E OD [1531,7927] 499 0
def OR:=I OW 74167 79 1
def OT:=I OW 131071 127 1
def OU:=I OW 120157 91 1
def OV:=I OW 48767 111 0
def OZ:=I Oa 8191 63 1
def Og:=I Oh 131071 255 0
def Or:=I Os 1531 119 1
def PB:=E PC [487,571,8191,37591] 159 0
def AT:=E Ad [4831,8191,9661] 987 0
def AW:=I AY 26407 251 0
def AX:=I AY 16381 253 0
def AZ:=E Aa [8191,9661] 507 0
def Ac:=E Ad [4831,8191,16381] 989 0
def Am:=I Ap 500953 251 0
def An:=I Ap 366787 439 0
def Ao:=I Ap 524287 511 0
def BV:=I Be 19423 495 0
def Bd:=I Be 16381 509 0
def Bt:=I CE 15607 251 1
def By:=I CE 13183 223 1
def CC:=I CE 16381 253 1
def CI:=E CJ [8191,29131] 251 0
def CY:=I Cj 131071 255 1
def Ch:=I Cj 48767 223 0
def Ci:=I Cj 190753 207 1
def Co:=E Cp [6091,8191] 247 0
def DK:=I DL 131071 255 0
def DP:=I DQ 262111 503 0
def DR:=E DS [131071,262111] 247 0
def Dg:=E Dl [8191,131071] 255 0
def Di:=E Dl [8191,63487] 191 0
def Dj:=E Dl [8191,120157] 231 0
def Dk:=E Dl [8191,149503] 239 0
def Dp:=E Dq [8191,16381] 253 0
def Du:=E Dw [5827,8191,131071] 319 0
def EO:=E EP [1663,3547,3967,8191,16381] 477 0
def EV:=I EW 524287 127 1
def EZ:=E Ea [15241,16381,131071] 231 1
def Eb:=I Ec 262111 59 1
def En:=E Ep [1663,2971,8191,37591,75181] 413 0
def Et:=I Ew 131071 127 0
def Ev:=E Ex [8191,15607,131071] 503 0
def FG:=I FM 524221 253 1
def FJ:=I FM 316391 247 0
def FK:=I FM 524287 255 1
def Ff:=E Fj [15607,131071] 239 1
def Fg:=E Fj [15607,79823] 207 0
def Fh:=E Fj [24571,28031] 183 0
def IB:=I JY 524287 255 2
def Ic:=I JF 524287 255 2
def Ij:=I JF 253951 127 2
def Ir:=I JT 253951 127 1
def Ix:=I Je 524221 253 2
def JE:=I JF 262111 239 2
def JL:=I JN 253951 127 1
def JM:=I JN 524287 255 1
def JQ:=I JT 210943 223 1
def JR:=I JT 524287 255 1
def JS:=I JT 408703 95 1
def JX:=I JY 507901 253 2
def Jd:=I Je 524287 255 2
def Jj:=I Jl 507901 125 2
def Jk:=I Jl 262111 111 2
def Jn:=I Jo 524287 127 1
def Js:=I Jw 262111 111 1
def Ju:=I Jv 253951 63 1
def KA:=I KD 786431 255 1
def KB:=I KD 896927 247 1
def KC:=I KD 1048447 239 2
def Ka:=I Kh 253951 127 1
def Ke:=I Kh 262111 239 1
def Kf:=I Kh 524287 255 1
def Kg:=I Kh 196583 239 0
def Kj:=I Km 149503 223 1
def Kl:=I Kn 131071 127 1
def Kq:=I Kt 149503 191 2
def Ks:=E Ku [74167,131071] 159 2
def Kv:=E Kw [131071,253951] 63 2
def LA:=I LB 262111 111 1
def LE:=I LI 253951 127 1
def LF:=I LI 262111 239 1
def LK:=I LL 262111 47 1
def Lw:=I Lx 393143 119 1
def MG:=I ML 253951 31 2
def MK:=I ML 131071 63 2
def MP:=I MQ 131071 63 2
def MR:=E MW [253951,393143] 55 1
def MU:=I MV 253951 31 2
def MY:=E Ma [131071,149503] 111 2
def Mi:=I Mj 262111 111 1
def NQ:=I NT 16777183 509 1
def NR:=I NT 8126401 251 1
def NS:=I NT 13393927 471 1
def OQ:=I OR 131071 63 1
def OS:=E OW [85843,131071] 123 1
def OX:=I OZ 28031 63 0
def OY:=I OZ 39503 119 0
def Od:=I Og 262111 507 0
def Oe:=I Og 499711 383 0
def Of:=I Og 524287 511 0
def On:=I Or 6143 127 0
def Oq:=I Or 4937 123 0
def AR:=I AT 131071 511 0
def AS:=I AT 262111 507 0
def AU:=E AY [15607,26407] 487 0
def Aj:=I Ao 1048573 1021 0
def Ak:=I Ao 770047 895 0
def BS:=I BV 131071 511 0
def BT:=I BV 155383 509 0
def BU:=I BV 262111 507 0
def BX:=E Be [24571,131071] 1015 0
def Bc:=I Bd 499711 447 0
def Bk:=I By 131071 255 1
def Bp:=I Bt 131071 255 1
def Bq:=I Bt 116447 247 0
def Br:=I Bt 79103 223 0
def Bs:=I Bt 39551 223 0
def Bv:=I By 116447 239 0
def Bw:=I By 48767 223 0
def Bx:=I By 262111 251 1
def Bz:=I CC 26161 207 1
def CA:=I CC 39551 223 0
def CB:=I CC 131071 255 1
def CP:=E CQ [19423,131071] 495 0
def CV:=I CY 262111 507 1
def CW:=I CY 190753 415 1
def CX:=I CY 249727 503 1
def Cb:=E Cd [6091,8191,13183,15583] 911 0
def Ce:=I Ch 131071 255 0
def Cf:=I Ch 262111 251 0
def Cg:=E Cj [39503,524287] 495 0
def DI:=I DK 405781 379 0
def DJ:=I DK 262111 495 0
def De:=I Dg 149503 479 0
def Df:=I Dg 154723 431 0
def Do:=E Dq [8191,18541,131071] 415 0
def Dt:=E Dv [9343,16381,131071] 951 0
def ET:=I EV 1015423 239 1
def EU:=I EV 786431 255 0
def El:=E Em [1663,8191,16381,131071,524287] 1015 0
def Es:=E Ew [123127,131071] 251 0
def Eu:=I Ev 246271 127 0
def FI:=E FM [499711,524287] 447 1
def Fe:=I Ff 242797 159 1
def Fo:=E Fp [8191,9343,15607,16381,79823] 271 1
def Hb:=E JY [262111,524287] 479 2
def Hg:=E JY [262111,507901] 475 2
def Hv:=I JX 524287 255 2
def Hy:=I IB 780287 447 1
def Hz:=I IB 786431 511 1
def IA:=I IB 896927 495 1
def IQ:=I Ij 524287 255 2
def IU:=I Ij 896927 239 1
def IY:=I Ic 1048447 479 2
def IZ:=I Ic 780287 447 1
def Ia:=I Ic 786431 511 1
def Ib:=I Ic 755903 191 1
def Ih:=I Ij 786431 255 1
def Ii:=I Ij 1048447 223 2
def Io:=I Ir 524287 255 1
def Ip:=I Ir 896927 239 0
def Iq:=I Ir 786431 255 0
def Iw:=I Ix 524287 255 2
def JC:=I JE 524287 255 2
def JD:=I JE 524221 253 2
def JO:=I JR 1048447 479 1
def JP:=E JT [262111,524287] 479 1
def JW:=E JY [262111,524221] 477 2
def JZ:=I Jd 786431 511 1
def Jc:=E Je [408703,524221] 187 2
def Jh:=I Jk 524221 125 2
def Ji:=I Jk 507901 123 2
def Jm:=I Jn 1048447 223 1
def Jt:=I Ju 524287 127 1
def Jz:=I KC 2096893 253 2
def KX:=I Ka 524287 255 1
def KY:=I Ka 786431 255 0
def KZ:=I Ka 507901 253 1
def Kk:=I Kl 524287 255 1
def Kr:=I Ks 262111 95 2
def Kz:=E LB [524287,1048447] 223 1
def LD:=I LE 507901 253 1
def Lm:=E Lx [524287,1048573] 253 2
def Lt:=E Lx [524287,786431] 255 1
def Lu:=E Lx [524287,1226111] 95 1
def Lv:=E Lx [524287,2373247] 247 2
def MC:=I MG 524287 63 2
def MF:=I MG 507901 61 2
def MI:=I MK 4194271 125 2
def MJ:=I MK 6697087 123 2
def MT:=I MU 524287 63 2
def Nj:=E Nk [131071,210943,524287] 191 1
def OA:=E OD [1531,7591,7927,8191] 719 0
def OB:=E OC [8191,9931] 239 0
def OP:=I OQ 249727 119 1
def Oc:=I Od 524287 511 0
def Om:=I On 8191 255 0
def Oo:=E Or [5843,8191] 239 0
def Ov:=E Ox [8191,16381,131071] 507 0
def AG:=I AR 262111 1015 0
def AQ:=I AR 524287 1023 0
def AV:=E AX [26407,131071] 503 0
def Af:=E Ag [1663,4831,8191,131071] 959 0
def BP:=I BS 524287 1023 0
def BQ:=I BS 499711 895 0
def BR:=I BT 524287 511 0
def BW:=I BX 154723 751 0
def BZ:=E Bd [524287,7995391] 895 0
def Ba:=E Bd [524287,16777183] 1021 0
def Bb:=E Bd [524287,14915203] 983 0
def Bh:=I Bk 262111 503 1
def Bi:=I Bk 249727 495 1
def Bj:=I Bk 195071 447 0
def Bl:=I Bp 210943 447 1
def Bn:=I Bs 131071 255 0
def Bo:=E Bt [48767,131071] 479 0
def CO:=I CP 210943 479 0
def CT:=I CW 249727 239 1
def CU:=I CX 262111 503 1
def DG:=I DJ 405781 375 0
def DH:=I DJ 524221 509 0
def DW:=E DX [524287,1048447,2096893] 989 0
def Dd:=I De 253951 383 0
def Dh:=E Di [131071,524287] 511 0
def Dn:=I Do 524287 255 0
def ES:=E EV [1048447,1048573] 491 1
def EX:=E EZ [524287,786431] 255 0
def EY:=E EZ [524287,1048573] 253 1
def FE:=E FG [524287,1048573] 509 1
def FF:=E FG [524287,786431] 511 0
def FH:=I FI 1048573 509 1
def GA:=I Hb 786431 511 1
def GE:=I Hb 896927 479 1
def HG:=I Hg 524287 255 2
def HV:=I JW 524287 255 2
def HZ:=I Hb 1048573 509 2
def Ha:=I Hb 780287 447 1
def Hf:=I Hg 524221 251 2
def Hn:=I Hv 786431 511 1
def Ht:=I Hv 780287 447 1
def Hu:=I Hv 1048447 479 2
def Hw:=I Hz 1048447 959 1
def Hx:=I Hy 786431 511 0
def IH:=I IQ 1265657 503 1
def IN:=I IQ 1048573 509 2
def QA:=I IQ 1048447 447 2
def IP:=I IQ 3145721 509 1
def IV:=I Ia 1048447 959 1
def IW:=I IZ 1048447 447 1
def IX:=E Ic [896927,1048447] 927 1
def If:=E Ij [780287,1048447] 319 1
def Ig:=E Ij [507901,1048447] 443 2
def Il:=I Io 3587711 479 0
def Im:=I Io 4194271 495 1
def In:=I Io 3145721 509 0
def It:=I Iw 780287 479 1
def Iu:=I Iw 786431 511 1
def Iv:=I Iw 896927 495 1
def JA:=I JC 896927 479 1
def JB:=I JC 1265657 503 1
def JI:=E JL [524287,3145721] 509 0
def JJ:=E JL [524287,3587711] 479 0
def JK:=E JL [524287,4194271] 495 1
def JU:=I JW 786431 255 1
def JV:=I JW 896927 239 1
def Jf:=I Ji 524221 123 2
def Jy:=I Jz 12581357 253 1
def KR:=I KX 1048447 447 1
def KV:=I KX 1048573 509 1
def KW:=I KX 786431 511 0
def Kc:=E Ke [524287,1048573] 509 1
def Kd:=E Ke [524287,786431] 511 0
def Ki:=E Kj [253951,262111] 191 1
def LC:=E LE [262111,524287] 447 1
def LU:=I Lt 4194271 503 1
def La:=I Lt 2373247 495 1
def Lh:=I Lm 2373247 247 2
def Lj:=I Lm 3047423 127 1
def Lk:=I Lm 2452223 95 1
def Ll:=I Lm 4194271 251 2
def Lo:=I Lt 3145721 507 0
def Lp:=I Lt 3047423 255 0
def Lq:=I Lt 7119743 495 0
def Lr:=I Lt 6539263 191 1
def Ls:=I Lt 8126401 247 1
def MB:=I MC 1048573 125 2
def MH:=I MI 33554167 125 2
def MO:=E MP [524287,786431] 255 1
def MS:=I MT 2373247 111 2
def MX:=E MY [253951,313931] 111 1
def NL:=E NM [52321,63487,131071,262111] 159 1
def Ol:=I Om 9343 383 0
def Op:=E Oq [8191,15583] 239 0
def AE:=I AG 524221 1021 0
def AF:=I AG 524287 1023 0
def AJ:=I AQ 1048447 2031 0
def AN:=E AR [499711,524287] 1791 0
def AP:=E AR [312643,524287] 1503 0
def Al:=E Am [524287,1048573,64121983] 1011 0
def BK:=I BP 1048447 2031 0
def BM:=I BQ 524287 1023 0
def BY:=I Ba 31981567 895 0
def Bg:=I Bi 262111 495 1
def Bm:=I Bn 308101 415 0
def Bu:=E Bv [131071,262111] 495 0
def CN:=E CP [155383,4194271] 1011 0
def Dm:=I Dn 1015423 479 0
def ER:=E ET [1048447,2096893] 477 1
def FC:=I FF 3902167 479 0
def FD:=I FE 3902167 239 1
def Fx:=I GA 4194271 991 1
def Fy:=I GA 3145721 1019 0
def Fz:=I GA 3587711 959 0
def GC:=I GE 3587707 509 1
def GD:=I GE 3145721 507 0
def Gg:=I HG 54001663 383 2
def Gs:=I HG 67108351 495 2
def HB:=I Hf 67108351 247 2
def HE:=I HG 100650623 503 1
def HF:=I HG 108003121 381 2
def HP:=I HV 16777183 509 2
def HT:=I HV 32505727 503 2
def HU:=I HV 49938431 447 1
def HW:=I Ha 3587711 447 0
def HX:=I Ha 4194271 479 1
def HY:=I HZ 3587711 479 1
def He:=I Hf 54001663 191 2
def Hm:=I Hn 1048447 959 1
def Hp:=I Ht 786431 511 0
def Hs:=E Hv [896927,1048447] 927 1
def IG:=I IH 4194271 495 1
def IM:=I QA 16777183 507 2
def IT:=E IU [1048447,2096893] 445 1
def Ie:=E Ih [1048447,2096893] 893 1
def Ik:=I Im 6749383 319 1
def Is:=I Iu 896927 991 0
def Iy:=I JB 4194271 495 1
def Iz:=E JC [1048573,6291437] 1017 1
def JG:=I JK 8126431 503 1
def Jb:=E Jc [524287,786431] 255 1
def Jg:=E Jh [524287,786431] 255 1
def KN:=I KR 8126431 503 1
def KO:=I KR 4194271 495 1
def KP:=I KR 6290681 509 0
def KQ:=I KR 3348481 319 1
def KT:=I KV 3348481 351 1
def KU:=I KV 4194271 503 1
def Kb:=I Kc 4194271 503 1
def Ky:=E Kz [1048573,4194271] 487 1
def LQ:=I LU 7119743 495 0
def LR:=I LU 6539263 191 1
def LS:=I LU 9492991 495 1
def LT:=I LU 16777183 503 1
def LX:=I La 16777183 503 1
def LY:=I La 16249951 223 1
def LZ:=I La 32505793 247 1
def Lf:=I Lh 4194271 247 2
def Lg:=I Lh 4746493 253 2
def Li:=I Ll 6291437 251 1
def Ln:=I Lo 6539263 191 0
def Lz:=E MC [786431,1674271] 239 1
def MA:=E MC [786431,2511407] 239 0
def MD:=E MF [524287,24379247] 123 1
def ME:=E MF [524287,16777183] 125 2
def MN:=I MO 4194271 503 1
def OO:=E OP [524287,1048573] 253 1
def AB:=I AF 3405823 2015 0
def AC:=I AF 4194271 2039 0
def AD:=I AE 3405823 1007 0
def AI:=I AJ 1048573 2043 0
def AO:=I AP 1048447 991 0
def Ae:=E Af [154591,262111] 2023 0
def BH:=I BK 1048573 2043 0
def BI:=I BK 1685503 1983 0
def BJ:=I BK 2096893 2045 0
def BL:=E BP [1048573,1685503] 3963 0
def BO:=E BS [262111,7995391,67108351] 3543 0
def CZ:=E Cb [16381,131071,524287] 991 0
def Ca:=E Cb [16381,131071,500953] 463 0
def Dc:=E Dd [262111,524221] 989 0
def EN:=E EO [126943,131071,524287,16248703] 2007 0
def EQ:=I ER 3901951 223 1
def Fr:=I Fz 4194271 959 0
def Fs:=I Fx 8126431 991 1
def GJ:=I Gg 1296039911 509 1
def GP:=I Gg 1560271871 503 1
def GW:=I Gs 536866807 509 2
def Gc:=I Gg 805304831 507 1
def Gd:=I Gg 799013387 379 1
def Ge:=I Gg 799014911 383 1
def Gf:=I Gg 798914327 367 1
def Gm:=I Gs 306151423 479 2
def Gn:=I Gs 805300211 509 1
def Go:=I Gs 805304831 507 1
def Gp:=I Gs 799014911 447 1
def Gq:=I Gs 1560271871 503 1
def Gr:=I Gs 798914327 431 1
def Gw:=I HB 536866807 253 2
def Gx:=I HB 306151423 239 2
def Gy:=I HB 805300211 253 1
def Gz:=I HB 399456401 219 1
def HA:=I HB 1560271871 247 1
def HD:=I HE 306151423 479 1
def HM:=I HP 67108351 495 2
def HN:=I HP 97517183 503 1
def HO:=I HP 54001663 383 2
def HQ:=I HT 54001663 383 2
def HR:=I HT 49938431 447 1
def HS:=I HT 33292033 431 2
def Hc:=I He 1296039911 253 1
def Hd:=I He 2147483647 255 2
def Hk:=I Hm 1048573 1015 1
def Hl:=E Hn [896927,1048447] 1855 0
def Ho:=E Ht [1048447,1048573] 887 1
def IE:=I IG 32505727 495 1
def IF:=E IH [8126431,16252861] 1005 1
def IK:=I IM 32505727 503 2
def IL:=I IM 49938431 383 1
def IS:=I IT 4194271 223 1
def Id:=I Ie 4194271 479 1
def Ja:=I Jb 4194271 479 1
def KM:=I KO 13393927 319 1
def KS:=I KU 13393927 351 1
def Kx:=I Ky 2147477503 251 1
def LO:=I LS 16777183 495 1
def LP:=I LS 16249951 223 1
def LV:=I LX 54001663 447 1
def LW:=I LX 33548287 479 1
def Ld:=I Lg 6539263 95 2
def Le:=I Lg 6291437 251 1
def Ly:=I Lz 8126431 239 1
def MM:=I MN 13394431 479 1
def Ob:=E Oe [524287,1048447,1048573,2096893] 4019 0
def Oj:=E Om [15583,18541,24571] 1135 0
def AA:=I AC 6758431 1887 0
def AH:=I AI 1178641 1775 0
def AL:=E AN [1048447,1048573] 4027 0
def AM:=E AN [1048447,1270531] 3647 0
def Ax:=I BI 3120643 1855 0
def Ay:=I BI 2096893 2043 0
def BG:=I BJ 3120643 1887 0
def CM:=E CO [524287,7995391,33548287] 1727 0
def Fw:=E Fy [4194271,8126431] 1951 0
def GB:=E GC [4194271,8126431] 927 1
def GI:=I GJ 2147483647 511 1
def GO:=I GP 2147483647 511 1
def GQ:=I GW 805304831 507 1
def GR:=I GW 1560271871 503 1
def GS:=I GW 799014911 447 1
def GT:=I GW 798914327 431 1
def GU:=I GW 1970849791 351 2
def GV:=I GW 799013387 443 1
def GX:=E Gg [2147483647,3221219327] 1015 1
def GY:=I Ge 68718952447 447 1
def GZ:=I Ge 51539607551 511 0
def Ga:=I Gc 68718952447 479 1
def Gb:=I Gc 54865689607 379 1
def Gh:=I Gm 1560271871 495 1
def Gi:=I Gm 1714552831 319 2
def Gj:=I Gm 2147483647 511 2
def Gk:=I Gm 805300211 507 1
def Gl:=I Gm 805304831 503 1
def Gt:=I Gx 1714552831 159 2
def Gu:=I Gx 1560271871 239 1
def Gv:=I Gw 1560271871 247 1
def HC:=E HE [108003121,2147483647] 759 1
def HH:=I HO 402650111 479 1
def HK:=I HM 306151423 479 2
def HL:=I HM 536866807 509 2
def Hj:=I Hk 2096893 1019 1
def Hr:=E Hs [1048573,2096893] 1003 1
def ID:=E IG [33554167,306151423] 955 1
def IJ:=I IK 67108351 479 2
def JH:=E JI [4194271,8126431,33554167] 1963 0
def LN:=E LR [16777183,33548287] 351 1
def Lc:=I Le 54001663 223 1
def AK:=I AL 2096893 2043 0
def Au:=I Ay 31981567 1791 0
def Av:=I Ay 67108351 2031 0
def Aw:=I Ay 63463423 1663 0
def BN:=E BO [255852511,511705021] 2037 0
def Fv:=I Fw 33554167 1019 0
def GF:=I GI 51539607551 1023 0
def GG:=I GI 68718952447 959 1
def GH:=I GI 51136954367 767 0
def GN:=I GO 6241087483 1019 1
def HJ:=I HK 536866807 507 2
def Hi:=I Hj 7698631 703 1
def Hq:=I Hr 3587707 503 1
def IC:=I ID 1073733343 507 1
def II:=I IJ 306151423 447 2
def IR:=E IT [3587707,8126431,67108351] 847 1
def Lb:=E Ld [33548287,67108351] 159 2
def Ok:=E Om [16381,18541,24571,131071,524287] 5023 0
def BE:=E BH [7995391,67108351,214059007] 6367 0
def BF:=E BH [7995391,67108351,255852511] 7131 0
def Fu:=I Fv 260045791 1019 0
def GK:=I GN 155524923391 639 1
def QB:=I GN 274842779713 975 1
def GM:=I GN 549686607871 991 1
def HI:=I HJ 1714552831 319 2
def Hh:=E Hj [6291437,67108351] 1975 0
def BC:=I BF 511705021 2045 0
def BD:=I BF 315740287 1759 0
def Ft:=I Fu 306151423 959 0
def BB:=I BC 636452863 2015 0
def Az:=E BC [536866807,636452863] 4023 0
def BA:=E BC [536866807,1023410041] 4083 0
def Z (s:State) (f:Nat):TableBlock:=⟨s,f,[]⟩
def U (s:State) (f h:Nat):TableBlock:=⟨s,f,[h]⟩
def V (s:State) (f h k:Nat):TableBlock:=⟨s,f,[h,k]⟩
def rows:List TableBlock:=[Z AA 9,Z AB 8,U AC 7 0,Z AD 10,U AE 8 3,V AF 7 1 2,V AG 8 5 4,Z AH 12,U AI 7 7,U AJ 8 8,Z AK 8,U AL 7 10,Z AM 7,V AN 10 12 11,Z AO 7,U AP 8 14,U AQ 7 9,⟨AR,9,[16,13,15,6]⟩,Z AS 9,V AT 8 17 18,Z AU 7,Z AV 9,Z AW 12,U AX 11 21,⟨AY,10,[20,22,23]⟩,Z AZ 10,U Aa 13 25,V Ab 12 24 26,Z Ac 11,V Ad 14 19 28,Z Ae 10,U Af 11 30,U Ag 12 31,V Ah 11 29 27,V Ai 10 33 32,Z Aj 7,Z Ak 7,Z Al 8,U Am 10 37,Z An 10,V Ao 8 36 35,⟨Ap,9,[40,39,38]⟩,Z Aq 8,U Ar 8 41,U As 8 42,V At 10 43 44,Z Au 7,Z Av 7,Z Aw 7,Z Ax 11,⟨Ay,7,[46,48,47]⟩,Z Az 8,Z BA 8,Z BB 7,⟨BC,8,[53,51,52]⟩,Z BD 8,Z BE 8,V BF 7 55 54,Z BG 8,V BH 8 56 57,V BI 9 49 50,U BJ 8 58,⟨BK,8,[60,59,61]⟩,Z BL 10,Z BM 8,Z BN 8,U BO 7 65,V BP 9 62 63,U BQ 9 64,Z BR 9,⟨BS,9,[67,68,66]⟩,U BT 8 69,Z BU 11,⟨BV,10,[70,72,71]⟩,Z BW 11,U BX 9 74,Z BY 7,Z BZ 7,U Ba 10 76,Z Bb 8,Z Bc 8,⟨Bd,7,[77,79,78,80]⟩,⟨Be,9,[73,75,81]⟩,U Bf 11 82,Z Bg 9,Z Bh 9,U Bi 9 84,Z Bj 9,⟨Bk,9,[87,86,85]⟩,Z Bl 9,Z Bm 10,U Bn 10 90,Z Bo 11,U Bp 9 89,Z Bq 9,Z Br 9,U Bs 9 91,⟨Bt,9,[93,96,95,92,94]⟩,Z Bu 10,U Bv 10 98,Z Bw 10,Z Bx 8,⟨By,9,[88,100,99,101]⟩,Z Bz 11,Z CA 12,Z CB 8,⟨CC,10,[105,104,103]⟩,Z CD 12,⟨CE,11,[102,97,106]⟩,V CF 8 108 107,Z CG 11,Z CH 9,Z CI 11,U CJ 13 112,V CK 12 110 111,⟨CL,11,[114,83,113]⟩,Z CM 9,Z CN 9,U CO 9 116,V CP 9 118 117,U CQ 10 119,U CR 11 120,U CS 9 121,Z CT 9,Z CU 9,Z CV 8,U CW 9 123,U CX 9 124,⟨CY,11,[126,127,125]⟩,Z CZ 9,Z Ca 12,V Cb 12 129 130,Z Cc 11,V Cd 11 132 131,Z Ce 9,Z Cf 8,Z Cg 10,V Ch 12 134 135,Z Ci 9,⟨Cj,10,[128,137,138,136]⟩,Z Ck 9,V Cl 10 139 140,Z Cm 10,V Cn 10 141 142,Z Co 10,U Cp 17 144,U Cq 9 109,⟨Cr,10,[115,122,145,146]⟩,Z Cs 8,U Ct 10 148,Z Cu 8,⟨Cv,9,[150,149,133]⟩,Z Cw 16,Z Cx 9,U Cy 10 45,Z Cz 12,Z DA 10,⟨DB,9,[154,147,143,156,151,153,152,155]⟩,Z DC 13,Z DD 11,U DE 12 158,⟨DF,12,[157,160,159]⟩,Z DG 10,Z DH 9,Z DI 13,V DJ 9 162 163,V DK 9 165 164,U DL 9 166,U DM 10 167,U DN 14 168,U DO 13 169,Z DP 10,U DQ 8 171,Z DR 9,U DS 12 173,U DT 11 172,V DU 9 175 174,U DV 12 176,Z DW 8,U DX 10 178,Z DY 9,V DZ 11 179 180,Z Da 11,⟨Db,10,[181,170,177,182]⟩,Z Dc 10,U Dd 12 184,U De 10 185,Z Df 13,V Dg 10 186 187,Z Dh 9,U Di 9 189,Z Dj 11,Z Dk 9,⟨Dl,12,[188,190,192,191]⟩,Z Dm 8,U Dn 11 194,U Do 12 195,Z Dp 8,V Dq 13 196 197,U Dr 12 198,Z Ds 10,Z Dt 13,Z Du 10,U Dv 10 201,⟨Dw,13,[203,202,193]⟩,Z Dx 10,U Dy 9 200,⟨Dz,8,[206,205,204]⟩,Z EA 9,Z EB 9,V EC 11 209 208,V ED 11 199 210,Z EE 12,U EF 12 212,Z EG 10,⟨EH,11,[213,207,211,214]⟩,U EI 7 215,Z EJ 8,Z EK 11,V EL 9 218 217,U EM 13 219,Z EN 10,U EO 11 221,U EP 12 222,Z EQ 11,U ER 9 224,Z ES 9,U ET 11 225,Z EU 9,⟨EV,11,[228,227,226]⟩,U EW 11 229,Z EX 10,Z EY 10,V EZ 10 231 232,U Ea 12 233,Z Eb 8,U Ec 11 235,⟨Ed,12,[234,230,236]⟩,Z Ee 10,Z Ef 14,V Eg 10 239 238,Z Eh 10,Z Ei 13,U Ej 12 241,⟨Ek,13,[243,242,237,240]⟩,Z El 8,U Em 15 245,Z En 13,U Eo 10 246,U Ep 14 247,Z Eq 9,⟨Er,9,[248,249,250,223,220]⟩,Z Es 10,Z Et 9,Z Eu 13,U Ev 9 254,V Ew 10 253 252,V Ex 12 256 255,U Ey 7 257,Z Ez 10,Z FA 13,⟨FB,11,[259,258,260]⟩,Z FC 9,Z FD 12,U FE 9 263,U FF 9 262,V FG 10 265 264,Z FH 10,U FI 12 267,Z FJ 10,Z FK 10,Z FL 11,⟨FM,9,[270,268,269,266]⟩,Z FN 10,Z FO 9,⟨FP,10,[273,272,271,274]⟩,Z FQ 11,Z FR 10,Z FS 10,Z FT 7,U FU 9 275,⟨FV,9,[279,277,278]⟩,U FW 10 276,⟨FX,9,[282,280,281]⟩,Z FY 8,U FZ 9 284,Z Fa 14,U Fb 9 285,Z Fc 14,⟨Fd,13,[288,287,286]⟩,Z Fe 10,U Ff 11 290,Z Fg 12,Z Fh 10,Z Fi 11,⟨Fj,11,[291,292,293,294]⟩,Z Fk 15,U Fl 10 296,Z Fm 13,⟨Fn,10,[261,297,298]⟩,Z Fo 11,V Fp 12 300 295,U Fq 10 301,Z Fr 10,Z Fs 7,Z Ft 7,U Fu 8 305,U Fv 7 306,U Fw 10 307,U Fx 8 304,U Fy 10 308,U Fz 7 303,⟨GA,8,[311,309,310]⟩,Z GB 10,U GC 8 313,Z GD 8,V GE 9 315 314,Z GF 8,Z GG 6,Z GH 6,⟨GI,6,[317,319,318]⟩,U GJ 8 320,Z GK 6,Z QB 6,Z GM 5,⟨GN,7,[322,324,323]⟩,U GO 6 325,U GP 8 326,Z GQ 8,Z GR 9,Z GS 7,Z GT 7,Z GU 8,Z GV 7,⟨GW,8,[330,332,331,329,328,333]⟩,Z GX 8,Z GY 8,Z GZ 6,Z Ga 6,Z Gb 6,V Gc 8 338 339,Z Gd 8,V Ge 7 337 336,Z Gf 7,⟨Gg,8,[335,342,343,327,340,341,321]⟩,Z Gh 7,Z Gi 8,Z Gj 7,Z Gk 6,Z Gl 6,⟨Gm,6,[347,346,345,349,348]⟩,Z Gn 8,Z Go 8,Z Gp 7,Z Gq 8,Z Gr 7,⟨Gs,8,[353,350,355,354,352,334,351]⟩,Z Gt 11,Z Gu 8,Z Gv 8,U Gw 8 359,V Gx 8 357 358,Z Gy 8,Z Gz 7,Z HA 7,⟨HB,8,[361,364,363,360,362]⟩,Z HC 7,Z HD 6,V HE 8 367 366,Z HF 7,⟨HG,7,[344,356,368,369]⟩,Z HH 7,Z HI 8,U HJ 7 372,U HK 7 373,Z HL 6,V HM 7 374 375,Z HN 8,U HO 7 371,⟨HP,9,[378,376,377]⟩,Z HQ 9,Z HR 8,Z HS 8,⟨HT,9,[380,381,382]⟩,Z HU 7,⟨HV,8,[384,383,379]⟩,Z HW 10,Z HX 8,Z HY 8,U HZ 9 388,V Ha 10 386 387,⟨Hb,7,[312,390,316,389]⟩,Z Hc 8,Z Hd 8,V He 8 393 392,V Hf 7 394 365,V Hg 9 370 395,Z Hh 8,Z Hi 7,V Hj 8 398 397,U Hk 7 399,Z Hl 8,U Hm 8 400,V Hn 10 402 401,Z Ho 9,Z Hp 9,Z Hq 8,U Hr 10 406,U Hs 9 407,V Ht 9 405 404,Z Hu 8,⟨Hv,8,[403,409,410,408]⟩,Z Hw 8,Z Hx 10,U Hy 12 413,U Hz 12 412,Z IA 9,⟨IB,9,[415,414,416]⟩,Z IC 7,U ID 7 418,Z IE 7,Z IF 9,V IG 9 420 419,V IH 9 422 421,Z II 9,U IJ 8 424,U IK 7 425,Z IL 7,V IM 7 427 426,Z IN 9,U QA 9 428,Z IP 8,⟨IQ,9,[430,423,429,431]⟩,Z IR 11,Z IS 8,V IT 9 434 433,U IU 10 435,Z IV 8,Z IW 7,Z IX 9,Z IY 7,U IZ 9 438,U Ia 10 437,Z Ib 11,⟨Ic,7,[442,441,443,440,439]⟩,Z Id 7,U Ie 9 445,Z If 10,Z Ig 9,U Ih 10 446,Z Ii 10,⟨Ij,12,[432,449,447,450,436,448]⟩,Z Ik 10,Z Il 9,U Im 8 452,Z In 9,⟨Io,12,[453,454,455]⟩,Z Ip 9,Z Iq 8,⟨Ir,9,[456,458,457]⟩,Z Is 10,Z It 9,U Iu 7 460,Z Iv 8,⟨Iw,9,[462,461,463]⟩,U Ix 6 464,Z Iy 7,Z Iz 7,Z JA 7,U JB 7 466,⟨JC,8,[468,469,467]⟩,Z JD 7,V JE 8 470 471,⟨JF,8,[444,451,472]⟩,Z JG 7,Z JH 9,U JI 10 475,Z JJ 10,U JK 8 474,⟨JL,9,[477,478,476]⟩,Z JM 7,V JN 9 480 479,Z JO 7,Z JP 9,Z JQ 10,U JR 10 482,Z JS 9,⟨JT,9,[485,459,484,486,483]⟩,Z JU 9,Z JV 9,⟨JW,12,[385,488,489]⟩,U JX 8 411,⟨JY,9,[417,391,396,490,491]⟩,Z JZ 7,Z Ja 8,U Jb 8 494,U Jc 10 495,U Jd 8 493,⟨Je,10,[497,496,465]⟩,Z Jf 10,Z Jg 7,U Jh 9 500,U Ji 7 499,Z Jj 9,V Jk 9 502 501,V Jl 9 504 503,Z Jm 7,U Jn 10 506,U Jo 11 507,Z Jp 9,Z Jq 10,⟨Jr,6,[509,492,473,510,487,508,498,481]⟩,Z Js 10,Z Jt 9,U Ju 11 513,U Jv 9 514,U Jw 9 512,V Jx 9 516 515,Z Jy 8,U Jz 8 518,Z KA 7,Z KB 8,U KC 7 519,⟨KD,8,[520,522,521]⟩,U KE 8 523,Z KF 8,Z KG 9,V KH 9 525 526,Z KI 10,U KJ 8 528,Z KK 11,U KL 8 530,Z KM 8,Z KN 11,U KO 9 532,Z KP 9,Z KQ 9,⟨KR,8,[536,534,533,535]⟩,Z KS 9,Z KT 10,U KU 8 538,V KV 9 539 540,Z KW 8,⟨KX,8,[542,537,541]⟩,Z KY 10,Z KZ 10,⟨Ka,9,[543,544,545]⟩,Z Kb 6,U Kc 8 547,Z Kd 9,V Ke 8 549 548,Z Kf 9,Z Kg 10,⟨Kh,10,[551,546,550,552]⟩,Z Ki 10,U Kj 10 554,Z Kk 7,U Kl 9 556,U Km 10 555,U Kn 8 557,Z Ko 9,⟨Kp,11,[558,559,560]⟩,Z Kq 9,Z Kr 9,U Ks 10 563,U Kt 8 562,V Ku 10 565 564,Z Kv 10,U Kw 10 567,Z Kx 8,U Ky 7 569,U Kz 7 570,Z LA 7,V LB 9 571 572,Z LC 9,Z LD 13,V LE 10 574 575,Z LF 8,Z LG 9,Z LH 12,V LI 9 576 577,⟨LJ,9,[578,580,579]⟩,Z LK 8,U LL 10 582,V LM 8 573 583,Z LN 8,Z LO 7,Z LP 9,Z LQ 9,U LR 11 585,V LS 8 587 586,Z LT 7,⟨LU,9,[589,590,588,591]⟩,Z LV 7,Z LW 6,V LX 8 593 594,Z LY 9,Z LZ 8,⟨La,9,[596,595,597]⟩,Z Lb 8,Z Lc 8,U Ld 12 599,U Le 7 600,Z Lf 8,V Lg 9 601 602,V Lh 8 603 604,Z Li 8,Z Lj 9,Z Lk 10,U Ll 8 606,⟨Lm,9,[607,608,605,609]⟩,Z Ln 9,U Lo 11 611,Z Lp 8,Z Lq 8,Z Lr 8,Z Ls 8,⟨Lt,10,[613,615,598,614,592,616,612]⟩,Z Lu 11,Z Lv 9,Z Lw 8,⟨Lx,8,[617,618,619,610,620]⟩,Z Ly 9,U Lz 7 622,Z MA 8,Z MB 9,⟨MC,9,[623,624,625]⟩,Z MD 12,Z ME 10,V MF 10 627 628,V MG 11 626 629,Z MH 7,U MI 8 631,Z MJ 8,V MK 7 633 632,V ML 7 634 630,Z MM 9,U MN 8 636,U MO 8 637,U MP 11 638,U MQ 9 639,Z MR 11,Z MS 8,U MT 8 642,U MU 8 643,U MV 9 644,⟨MW,11,[621,641,645]⟩,Z MX 9,U MY 10 647,Z MZ 11,⟨Ma,9,[648,640,649,635]⟩,Z Mb 9,Z Mc 9,V Md 12 651 652,Z Me 11,Z Mf 8,V Mg 10 655 654,Z Mh 10,Z Mi 9,U Mj 9 658,V Mk 9 553 659,U Ml 9 657,⟨Mm,10,[661,566,660,561,568]⟩,Z Mn 10,U Mo 10 663,Z Mp 11,Z Mq 9,Z Mr 8,⟨Ms,9,[666,653,656,665,664,646,667,650]⟩,Z Mt 9,Z Mu 8,Z Mv 10,Z Mw 8,U Mx 9 669,V My 8 505 670,⟨Mz,9,[511,524,673,527,674,531,517,529,672,671]⟩,Z NA 10,Z NB 10,Z NC 9,Z ND 10,Z NE 8,⟨NF,9,[678,679,676,677,680]⟩,Z NG 11,Z NH 10,U NI 8 682,Z NJ 9,⟨NK,9,[581,684,685,683,584]⟩,Z NL 13,U NM 12 687,U NN 9 688,Z NO 10,U NP 11 690,Z NQ 7,Z NR 7,Z NS 9,⟨NT,8,[694,693,692]⟩,Z NU 9,U NV 8 695,V NW 8 697 696,Z NX 9,Z NY 9,Z NZ 10,Z Na 8,Z Nb 9,⟨Nc,9,[700,691,702,699,701,703]⟩,Z Nd 10,U Ne 11 705,U Nf 11 706,Z Ng 12,Z Nh 12,⟨Ni,8,[681,675,708,662,686,709,689,668]⟩,Z Nj 10,U Nk 9 711,U Nl 11 712,⟨Nm,8,[698,713,707,704]⟩,Z Nn 9,Z No 10,V Np 11 715 716,Z Nq 14,Z Nr 10,Z Ns 9,⟨Nt,11,[720,719,718]⟩,Z Nu 11,V Nv 11 721 722,Z Nw 10,Z Nx 10,U Ny 10 724,⟨Nz,9,[710,714,725,726,717]⟩,Z OA 12,Z OB 12,U OC 11 729,V OD 10 728 730,U OE 11 731,U OF 10 732,Z OG 9,U OH 10 734,U OI 11 735,Z OJ 16,⟨OK,12,[251,244,736,737]⟩,Z OL 11,V OM 10 283 739,⟨ON,12,[299,740,289,302]⟩,Z OO 11,U OP 9 742,U OQ 9 743,U OR 8 744,Z OS 12,Z OT 9,Z OU 9,Z OV 8,⟨OW,9,[747,749,745,748,746]⟩,Z OX 9,Z OY 9,V OZ 11 751 752,U Oa 10 753,Z Ob 6,Z Oc 9,U Od 9 756,U Oe 11 755,Z Of 8,⟨Og,11,[759,758,757]⟩,U Oh 9 760,U Oi 7 761,Z Oj 10,Z Ok 8,Z Ol 10,⟨Om,12,[765,763,764]⟩,U On 6 766,Z Oo 11,Z Op 11,U Oq 14 769,⟨Or,9,[767,768,770]⟩,U Os 12 771,Z Ot 10,V Ou 13 772 773,Z Ov 9,Z Ow 13,U Ox 11 775,⟨Oy,12,[776,750,777,754]⟩,Z Oz 11,⟨PA,10,[778,762,779]⟩,Z PB 11,U PC 13 781,Z PD 14,⟨PE,9,[782,783,183,216]⟩,Z PF 14,⟨PG,15,[733,727,723,785]⟩,⟨PH,9,[738,741,786]⟩,V PI 9 34 161,Z PJ 10,V PK 10 788 789,V PL 13 780 774,⟨PM,11,[784,787,791]⟩,V PN 10 790 792,Z PO 10,U PP 14 794,U PQ 12 795,Z PR 12,U PS 16 796,⟨PT,12,[797,798,793]⟩,Z PU 12,V PV 14 800 799]
def CheckRange (lo hi:Nat):Prop :=
  ∀ i,lo ≤ i → i < hi → tableCheck (oneStep 5) rows i = true
def mergeRanges {a b c:Nat} (h:CheckRange a b) (k:CheckRange b c) :
    CheckRange a c:=by
  intro i ha hc
  by_cases hb:i < b
  · exact h i ha hb
  · exact k i (Nat.le_of_not_gt hb) hc
set_option maxRecDepth 5000 in
set_option maxHeartbeats 100000000 in
theorem h0:CheckRange 0 20:=by
  intro i hlo hhi
  interval_cases i <;>
    (apply tableCheck_of_fastCheck; decide +kernel)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 100000000 in
theorem h1:CheckRange 20 40:=by
  intro i hlo hhi
  interval_cases i <;>
    (apply tableCheck_of_fastCheck; decide +kernel)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 100000000 in
theorem h2:CheckRange 40 60:=by
  intro i hlo hhi
  interval_cases i <;>
    (apply tableCheck_of_fastCheck; decide +kernel)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 100000000 in
theorem h3:CheckRange 60 80:=by
  intro i hlo hhi
  interval_cases i <;>
    (apply tableCheck_of_fastCheck; decide +kernel)
def batch0:Unit:=by
  have _:h0 = h0:=by
    first | unfold h0 | rfl
  have _:h1 = h1:=by
    first | unfold h1 | rfl
  have _:h2 = h2:=by
    first | unfold h2 | rfl
  have _:h3 = h3:=by
    first | unfold h3 | rfl
  exact ()
set_option maxRecDepth 5000 in
set_option maxHeartbeats 100000000 in
theorem h4:CheckRange 80 100:=by
  intro i hlo hhi
  interval_cases i <;>
    (apply tableCheck_of_fastCheck; decide +kernel)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 100000000 in
theorem h5:CheckRange 100 120:=by
  intro i hlo hhi
  interval_cases i <;>
    (apply tableCheck_of_fastCheck; decide +kernel)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 100000000 in
theorem h6:CheckRange 120 140:=by
  intro i hlo hhi
  interval_cases i <;>
    (apply tableCheck_of_fastCheck; decide +kernel)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 100000000 in
theorem h7:CheckRange 140 160:=by
  intro i hlo hhi
  interval_cases i <;>
    (apply tableCheck_of_fastCheck; decide +kernel)
def batch1:Unit:=by
  have _:h4 = h4:=by
    first | unfold h4 | rfl
  have _:h5 = h5:=by
    first | unfold h5 | rfl
  have _:h6 = h6:=by
    first | unfold h6 | rfl
  have _:h7 = h7:=by
    first | unfold h7 | rfl
  exact ()
set_option maxRecDepth 5000 in
set_option maxHeartbeats 100000000 in
theorem h8:CheckRange 160 180:=by
  intro i hlo hhi
  interval_cases i <;>
    (apply tableCheck_of_fastCheck; decide +kernel)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 100000000 in
theorem h9:CheckRange 180 200:=by
  intro i hlo hhi
  interval_cases i <;>
    (apply tableCheck_of_fastCheck; decide +kernel)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 100000000 in
theorem h10:CheckRange 200 220:=by
  intro i hlo hhi
  interval_cases i <;>
    (apply tableCheck_of_fastCheck; decide +kernel)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 100000000 in
theorem h11:CheckRange 220 240:=by
  intro i hlo hhi
  interval_cases i <;>
    (apply tableCheck_of_fastCheck; decide +kernel)
def batch2:Unit:=by
  have _:h8 = h8:=by
    first | unfold h8 | rfl
  have _:h9 = h9:=by
    first | unfold h9 | rfl
  have _:h10 = h10:=by
    first | unfold h10 | rfl
  have _:h11 = h11:=by
    first | unfold h11 | rfl
  exact ()
set_option maxRecDepth 5000 in
set_option maxHeartbeats 100000000 in
theorem h12:CheckRange 240 260:=by
  intro i hlo hhi
  interval_cases i <;>
    (apply tableCheck_of_fastCheck; decide +kernel)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 100000000 in
theorem h13:CheckRange 260 280:=by
  intro i hlo hhi
  interval_cases i <;>
    (apply tableCheck_of_fastCheck; decide +kernel)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 100000000 in
theorem h14:CheckRange 280 300:=by
  intro i hlo hhi
  interval_cases i <;>
    (apply tableCheck_of_fastCheck; decide +kernel)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 100000000 in
theorem h15:CheckRange 300 320:=by
  intro i hlo hhi
  interval_cases i <;>
    (apply tableCheck_of_fastCheck; decide +kernel)
def batch3:Unit:=by
  have _:h12 = h12:=by
    first | unfold h12 | rfl
  have _:h13 = h13:=by
    first | unfold h13 | rfl
  have _:h14 = h14:=by
    first | unfold h14 | rfl
  have _:h15 = h15:=by
    first | unfold h15 | rfl
  exact ()
set_option maxRecDepth 5000 in
set_option maxHeartbeats 100000000 in
theorem h16:CheckRange 320 340:=by
  intro i hlo hhi
  interval_cases i <;>
    (apply tableCheck_of_fastCheck; decide +kernel)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 100000000 in
theorem h17:CheckRange 340 360:=by
  intro i hlo hhi
  interval_cases i <;>
    (apply tableCheck_of_fastCheck; decide +kernel)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 100000000 in
theorem h18:CheckRange 360 380:=by
  intro i hlo hhi
  interval_cases i <;>
    (apply tableCheck_of_fastCheck; decide +kernel)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 100000000 in
theorem h19:CheckRange 380 400:=by
  intro i hlo hhi
  interval_cases i <;>
    (apply tableCheck_of_fastCheck; decide +kernel)
def batch4:Unit:=by
  have _:h16 = h16:=by
    first | unfold h16 | rfl
  have _:h17 = h17:=by
    first | unfold h17 | rfl
  have _:h18 = h18:=by
    first | unfold h18 | rfl
  have _:h19 = h19:=by
    first | unfold h19 | rfl
  exact ()
set_option maxRecDepth 5000 in
set_option maxHeartbeats 100000000 in
theorem h20:CheckRange 400 420:=by
  intro i hlo hhi
  interval_cases i <;>
    (apply tableCheck_of_fastCheck; decide +kernel)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 100000000 in
theorem h21:CheckRange 420 440:=by
  intro i hlo hhi
  interval_cases i <;>
    (apply tableCheck_of_fastCheck; decide +kernel)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 100000000 in
theorem h22:CheckRange 440 460:=by
  intro i hlo hhi
  interval_cases i <;>
    (apply tableCheck_of_fastCheck; decide +kernel)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 100000000 in
theorem h23:CheckRange 460 480:=by
  intro i hlo hhi
  interval_cases i <;>
    (apply tableCheck_of_fastCheck; decide +kernel)
def batch5:Unit:=by
  have _:h20 = h20:=by
    first | unfold h20 | rfl
  have _:h21 = h21:=by
    first | unfold h21 | rfl
  have _:h22 = h22:=by
    first | unfold h22 | rfl
  have _:h23 = h23:=by
    first | unfold h23 | rfl
  exact ()
set_option maxRecDepth 5000 in
set_option maxHeartbeats 100000000 in
theorem h24:CheckRange 480 500:=by
  intro i hlo hhi
  interval_cases i <;>
    (apply tableCheck_of_fastCheck; decide +kernel)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 100000000 in
theorem h25:CheckRange 500 520:=by
  intro i hlo hhi
  interval_cases i <;>
    (apply tableCheck_of_fastCheck; decide +kernel)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 100000000 in
theorem h26:CheckRange 520 540:=by
  intro i hlo hhi
  interval_cases i <;>
    (apply tableCheck_of_fastCheck; decide +kernel)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 100000000 in
theorem h27:CheckRange 540 560:=by
  intro i hlo hhi
  interval_cases i <;>
    (apply tableCheck_of_fastCheck; decide +kernel)
def batch6:Unit:=by
  have _:h24 = h24:=by
    first | unfold h24 | rfl
  have _:h25 = h25:=by
    first | unfold h25 | rfl
  have _:h26 = h26:=by
    first | unfold h26 | rfl
  have _:h27 = h27:=by
    first | unfold h27 | rfl
  exact ()
set_option maxRecDepth 5000 in
set_option maxHeartbeats 100000000 in
theorem h28:CheckRange 560 580:=by
  intro i hlo hhi
  interval_cases i <;>
    (apply tableCheck_of_fastCheck; decide +kernel)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 100000000 in
theorem h29:CheckRange 580 600:=by
  intro i hlo hhi
  interval_cases i <;>
    (apply tableCheck_of_fastCheck; decide +kernel)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 100000000 in
theorem h30:CheckRange 600 620:=by
  intro i hlo hhi
  interval_cases i <;>
    (apply tableCheck_of_fastCheck; decide +kernel)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 100000000 in
theorem h31:CheckRange 620 640:=by
  intro i hlo hhi
  interval_cases i <;>
    (apply tableCheck_of_fastCheck; decide +kernel)
def batch7:Unit:=by
  have _:h28 = h28:=by
    first | unfold h28 | rfl
  have _:h29 = h29:=by
    first | unfold h29 | rfl
  have _:h30 = h30:=by
    first | unfold h30 | rfl
  have _:h31 = h31:=by
    first | unfold h31 | rfl
  exact ()
set_option maxRecDepth 5000 in
set_option maxHeartbeats 100000000 in
theorem h32:CheckRange 640 660:=by
  intro i hlo hhi
  interval_cases i <;>
    (apply tableCheck_of_fastCheck; decide +kernel)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 100000000 in
theorem h33:CheckRange 660 680:=by
  intro i hlo hhi
  interval_cases i <;>
    (apply tableCheck_of_fastCheck; decide +kernel)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 100000000 in
theorem h34:CheckRange 680 700:=by
  intro i hlo hhi
  interval_cases i <;>
    (apply tableCheck_of_fastCheck; decide +kernel)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 100000000 in
theorem h35:CheckRange 700 720:=by
  intro i hlo hhi
  interval_cases i <;>
    (apply tableCheck_of_fastCheck; decide +kernel)
def batch8:Unit:=by
  have _:h32 = h32:=by
    first | unfold h32 | rfl
  have _:h33 = h33:=by
    first | unfold h33 | rfl
  have _:h34 = h34:=by
    first | unfold h34 | rfl
  have _:h35 = h35:=by
    first | unfold h35 | rfl
  exact ()
set_option maxRecDepth 5000 in
set_option maxHeartbeats 100000000 in
theorem h36:CheckRange 720 740:=by
  intro i hlo hhi
  interval_cases i <;>
    (apply tableCheck_of_fastCheck; decide +kernel)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 100000000 in
theorem h37:CheckRange 740 760:=by
  intro i hlo hhi
  interval_cases i <;>
    (apply tableCheck_of_fastCheck; decide +kernel)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 100000000 in
theorem h38:CheckRange 760 780:=by
  intro i hlo hhi
  interval_cases i <;>
    (apply tableCheck_of_fastCheck; decide +kernel)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 100000000 in
theorem h39:CheckRange 780 800:=by
  intro i hlo hhi
  interval_cases i <;>
    (apply tableCheck_of_fastCheck; decide +kernel)
def batch9:Unit:=by
  have _:h36 = h36:=by
    first | unfold h36 | rfl
  have _:h37 = h37:=by
    first | unfold h37 | rfl
  have _:h38 = h38:=by
    first | unfold h38 | rfl
  have _:h39 = h39:=by
    first | unfold h39 | rfl
  exact ()
set_option maxRecDepth 5000 in
set_option maxHeartbeats 100000000 in
theorem h40:CheckRange 800 802:=by
  intro i hlo hhi
  interval_cases i <;>
    (apply tableCheck_of_fastCheck; decide +kernel)
def batch10:Unit:=by
  have _:h40 = h40:=by
    first | unfold h40 | rfl
  exact ()
def allChecks:CheckRange 0 802 :=
  (mergeRanges (mergeRanges (mergeRanges (mergeRanges (mergeRanges h0 h1) (mergeRanges h2 (mergeRanges h3 h4))) (mergeRanges (mergeRanges h5 h6) (mergeRanges h7 (mergeRanges h8 h9)))) (mergeRanges (mergeRanges (mergeRanges h10 h11) (mergeRanges h12 (mergeRanges h13 h14))) (mergeRanges (mergeRanges h15 h16) (mergeRanges h17 (mergeRanges h18 h19))))) (mergeRanges (mergeRanges (mergeRanges (mergeRanges h20 h21) (mergeRanges h22 (mergeRanges h23 h24))) (mergeRanges (mergeRanges h25 h26) (mergeRanges h27 (mergeRanges h28 h29)))) (mergeRanges (mergeRanges (mergeRanges h30 h31) (mergeRanges h32 (mergeRanges h33 h34))) (mergeRanges (mergeRanges h35 (mergeRanges h36 h37)) (mergeRanges h38 (mergeRanges h39 h40))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 100000000 in
def ordered:tableOrdered rows = true:=by
  decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 100000000 in
def checked:∃ F,run 5 F [] 4 5 1 1 false = true:=by
  have hc:∀ i < rows.length,tableCheck (oneStep 5) rows i = true:=by
    intro i hi
    exact allChecks i (Nat.zero_le i) hi
  have ho:∀ i < rows.length,∀ j ∈ (tableRow rows i).holes,j < i:=by
    intro i hi j hj
    have h:=(List.all_eq_true.mp ordered) i (List.mem_range.mpr hi)
    simpa only [Nat.blt_eq] using ((List.all_eq_true.mp h) j hj)
  obtain ⟨F,hF⟩:=table_sound (oneStep 5) rows hc ho 801 (by decide)
  refine ⟨F,?_⟩
  rw [walk_eq_runState] at hF
  exact hF
end Checks5
namespace Checks11NoFive
open CompactSearch
def s0:State:=⟨[],4,6,1,1,false⟩
set_option maxHeartbeats 100000000 in
def h0:ChunkCore.cut (oneStep 11) (hole []) 9 s0 = true:=by
  rw [cut_eq_runH,← PrimitiveCached.runH_eq]
  decide +kernel
def c0:Certificate 11 :=
  certify [] 9 s0 (by
    simpa only [List.map_cons,List.map_nil,certify_state] using h0)
def checked:run 11 c0.fuel [] 4 6 1 1 false = true:=by
  have hs:c0.state = (⟨[],4,6,1,1,false⟩:State):=by
    unfold c0 certify s0
    rfl
  have h:=c0.checked
  rw [walk_eq_runState,hs] at h
  exact h
end Checks11NoFive
namespace Checks17NoFive
open CompactSearch
def s0:State:=⟨[],4,6,1,1,false⟩
set_option maxHeartbeats 100000000 in
def h0:ChunkCore.cut (oneStep 17) (hole []) 9 s0 = true:=by
  rw [cut_eq_runH,← PrimitiveCached.runH_eq]
  decide +kernel
def c0:Certificate 17 :=
  certify [] 9 s0 (by
    simpa only [List.map_cons,List.map_nil,certify_state] using h0)
def checked:run 17 c0.fuel [] 4 6 1 1 false = true:=by
  have hs:c0.state = (⟨[],4,6,1,1,false⟩:State):=by
    unfold c0 certify s0
    rfl
  have h:=c0.checked
  rw [walk_eq_runState,hs] at h
  exact h
end Checks17NoFive
theorem OMA.solution:OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R3.H2:=by
  obtain ⟨f,hf⟩:=Checks5.checked
  exact NumberPotential.target_of_checks hf Checks11NoFive.checked Checks17NoFive.checked
