import OMAReductions.R_oeis_a401895_R1_H3_R1
import Mathlib

/-! The conjecture is due to Tomas Laris. The two-ended tests and 18-digit seeds come
from @yantisj2 (#116127). The first-departure arithmetic and its partition into
six and eight heads are due to @intellicoins1 (#151069), and build on work by
@physbuzz and @con123-gif. Credit: @loredan1994 for the fourth-block sieve and
the new length threshold. -/
namespace OMA.R_oeis_a401895_R1_H3_R1_H1_R1

def H1 : Prop := ∀ (s : List ℕ) (r k : ℕ),
    (∀ d ∈ s, d < 10) → 0 < r → 6*(r+1) ≤ s.length → 363 ≤ s.length →
    s.length % 297 ∈ ([0,66,165,264] : List ℕ) →
    s.length < 2040060 →
    (Nat.ofDigits 10 s.reverse / 10^(s.length-18),Nat.ofDigits 10 s / 10^(s.length-18)) ∈
      ([(777000000000000000,858000858000858000),(777000000000777000,858000858000000000)] : List (ℕ × ℕ)) →
    (∀ i < r,
      (Nat.ofDigits 10 (((s.drop (6*i)).take 6).reverse) = 0 ∨
       Nat.ofDigits 10 (((s.drop (6*i)).take 6).reverse) = 777000) ∧
      (Nat.ofDigits 10 (((s.reverse.drop (6*i)).take 6).reverse) = 0 ∨
       Nat.ofDigits 10 (((s.reverse.drop (6*i)).take 6).reverse) = 858000)) →
    (k, Nat.ofDigits 10 ((((s.drop (6*r)).take 6).take k).reverse),
        Nat.ofDigits 10 ((((s.reverse.drop (6*r)).take 6).take k).reverse)) ∈
      ([(1,1,4),(2,1,81),(2,71,4),(3,1,854),(3,701,81),(3,771,4)] : List (ℕ × ℕ × ℕ)) →
    3 * Nat.ofDigits 10 s.reverse * Nat.ofDigits 10 s + 2 ≠ 2 * 10^(2*s.length)

def H2 : Prop := ∀ (s : List ℕ) (r k : ℕ),
    (∀ d ∈ s, d < 10) → 0 < r → 6*(r+1) ≤ s.length → 363 ≤ s.length →
    s.length % 297 ∈ ([0,66,165,264] : List ℕ) →
    2040060 ≤ s.length →
    (Nat.ofDigits 10 s.reverse / 10^(s.length-18),Nat.ofDigits 10 s / 10^(s.length-18)) ∈
      ([(777000000000000000,858000858000858000),(777000000000777000,858000858000000000)] : List (ℕ × ℕ)) →
    ((Nat.ofDigits 10 s.reverse / 10^(s.length-24))%1000000,(Nat.ofDigits 10 s / 10^(s.length-24))%1000000) ∈
      ([(0,858000),(777000,0),(0,0)] : List (ℕ × ℕ)) →
    (∀ i < r,
      (Nat.ofDigits 10 (((s.drop (6*i)).take 6).reverse) = 0 ∨
       Nat.ofDigits 10 (((s.drop (6*i)).take 6).reverse) = 777000) ∧
      (Nat.ofDigits 10 (((s.reverse.drop (6*i)).take 6).reverse) = 0 ∨
       Nat.ofDigits 10 (((s.reverse.drop (6*i)).take 6).reverse) = 858000)) →
    (k, Nat.ofDigits 10 ((((s.drop (6*r)).take 6).take k).reverse),
        Nat.ofDigits 10 ((((s.reverse.drop (6*r)).take 6).take k).reverse)) ∈
      ([(1,1,4),(2,1,81),(2,71,4),(3,1,854),(3,701,81),(3,771,4)] : List (ℕ × ℕ × ℕ)) →
    3 * Nat.ofDigits 10 s.reverse * Nat.ofDigits 10 s + 2 ≠ 2 * 10^(2*s.length)

def H3 : Prop := ∀ (s : List ℕ) (r k : ℕ),
    (∀ d ∈ s, d < 10) → 0 < r → 6*(r+1) ≤ s.length → 363 ≤ s.length →
    s.length % 297 ∈ ([0,66,165,264] : List ℕ) →
    (Nat.ofDigits 10 s.reverse / 10^(s.length-18),Nat.ofDigits 10 s / 10^(s.length-18)) ∈
      ([(777000000000000000,858000858000858000),(777000000000777000,858000858000000000)] : List (ℕ × ℕ)) →
    ((Nat.ofDigits 10 s.reverse / 10^(s.length-24))%1000000,(Nat.ofDigits 10 s / 10^(s.length-24))%1000000) ∈
      ([(0,858000),(777000,0),(0,0)] : List (ℕ × ℕ)) →
    (∀ i < r,
      (Nat.ofDigits 10 (((s.drop (6*i)).take 6).reverse) = 0 ∨
       Nat.ofDigits 10 (((s.drop (6*i)).take 6).reverse) = 777000) ∧
      (Nat.ofDigits 10 (((s.reverse.drop (6*i)).take 6).reverse) = 0 ∨
       Nat.ofDigits 10 (((s.reverse.drop (6*i)).take 6).reverse) = 858000)) →
    (k, Nat.ofDigits 10 ((((s.drop (6*r)).take 6).take k).reverse),
        Nat.ofDigits 10 ((((s.reverse.drop (6*r)).take 6).take k).reverse)) ∈
      ([(1,2,0),(1,4,2),(2,72,0),(2,74,2),(3,2,850),(3,4,852),(3,772,0),(3,774,2)] : List (ℕ × ℕ × ℕ)) →
    3 * Nat.ofDigits 10 s.reverse * Nat.ofDigits 10 s + 2 ≠ 2 * 10^(2*s.length)

section

lemma signed_universal_microstep_port (H : ℤ) (xs ys : List ℕ)
    (hH : H=0 ∨ H=1) (hx : xs.length=6) (hy : ys.length=6)
    (hxs : ∀ d ∈ xs, d < 10)
    (hys : ∀ d ∈ ys, d < 10)
    (hcong : (1000000:ℤ) ∣ 2574*((Nat.ofDigits (10:ℕ) xs.reverse : ℕ):ℤ) +
      2331*((Nat.ofDigits (10:ℕ) ys.reverse : ℕ):ℤ)+2*(1-H))
    (hbound : 2574*((Nat.ofDigits (10:ℕ) xs : ℕ):ℤ)+2331*((Nat.ofDigits (10:ℕ) ys : ℕ):ℤ) ≤
      (if H=0 then 2000000000 else 2000)) :
    (H=0 → ((Nat.ofDigits 10 xs=777000 ∧ Nat.ofDigits 10 ys=0) ∨
      (Nat.ofDigits 10 xs=0 ∧ Nat.ofDigits 10 ys=858000)) ∨
      ∃ m, m≤3 ∧ (m,Nat.ofDigits 10 (xs.reverse.take m).reverse,
        Nat.ofDigits 10 (ys.reverse.take m).reverse) ∈ ([(1,1,4),(1,2,0),(1,4,2),
  (2,1,81),(2,71,4),(2,72,0),(2,74,2),
  (3,1,854),(3,2,850),(3,4,852),(3,701,81),
  (3,771,4),(3,772,0),(3,774,2)] : List (ℕ×ℕ×ℕ))) ∧
    (H=1 → Nat.ofDigits 10 xs=0 ∧ Nat.ofDigits 10 ys=0) := by
  let allowed : List ℕ := [0,3,4,5,6,7,8,9]

  have digit_small {d : ℕ} (hd : d ∈ allowed) : d < 10 := by
    simp [allowed] at hd
    omega

  have ends (s : List ℕ) (k : ℕ) (hk : k ≤ s.length) :
      let a := Nat.ofDigits 10 (s.take k)
      let A := Nat.ofDigits 10 (s.take k).reverse
      let P := 10 ^ (s.length - k)
      Nat.ofDigits 10 s ≡ a [MOD 10^k] ∧ A * P ≤ Nat.ofDigits 10 s.reverse := by
    dsimp only
    let u := s.take k
    let v := s.drop k
    have hu : u.length = k := List.length_take_of_le hk
    have hv : v.length = s.length - k := List.length_drop
    have split : s = u ++ v := (List.take_append_drop k s).symm
    have forward := congrArg (Nat.ofDigits (10 : ℕ)) split
    rw [Nat.ofDigits_append, hu] at forward
    have backward := congrArg (fun w : List ℕ => Nat.ofDigits 10 w.reverse) split
    rw [List.reverse_append, Nat.ofDigits_append, List.length_reverse, hv] at backward
    constructor
    · change Nat.ofDigits 10 s % 10^k = Nat.ofDigits 10 u % 10^k
      rw [forward, Nat.add_mul_mod_self_left]
    · change Nat.ofDigits 10 u.reverse * _ ≤ _
      rw [backward, Nat.mul_comm (Nat.ofDigits 10 u.reverse)]
      omega

  have prefix_extend (s : List ℕ) (k : ℕ) (hk : k < s.length) :
      Nat.ofDigits 10 (s.take (k+1)).reverse = 10*Nat.ofDigits 10 (s.take k).reverse + s[k] ∧
      Nat.ofDigits 10 (s.take (k+1)) = Nat.ofDigits 10 (s.take k) + 10^k*s[k] := by
    rw [List.take_succ_eq_append_getElem hk, List.reverse_append]
    constructor
    · simp [Nat.ofDigits_cons, Nat.add_comm]
    · rw [Nat.ofDigits_append, List.length_take_of_le hk.le, Nat.ofDigits_singleton]

  have forced_digit {B rx ry c d : ℕ} (hB : 0 < B) (hd : d < 10)
      (coarse : B ∣ 2574*rx+2331*ry+2)
      (fine : 10*B ∣ 2574*(rx+B*c)+2331*(ry+B*d)+2) :
      d = (10-((2574*rx+2331*ry+2)/B+2574*c)%10)%10 := by
    let T := (2574*rx+2331*ry+2)/B
    have exactT : B*T = 2574*rx+2331*ry+2 := Nat.mul_div_cancel' coarse
    have expand : 2574*(rx+B*c)+2331*(ry+B*d)+2 = B*(T+2574*c+2331*d) := by
      calc
        _ = (2574*rx+2331*ry+2) + B*(2574*c+2331*d) := by ring
        _ = _ := by rw [← exactT]; ring
    rw [expand, Nat.mul_comm 10] at fine
    have h := Nat.dvd_of_mul_dvd_mul_left hB fine
    rcases h with ⟨q,eq⟩
    change d = (10-(T+2574*c)%10)%10
    omega

  let branch (k : ℕ) (states : List (ℕ × ℕ × ℕ × ℕ)) : List (ℕ × ℕ × ℕ × ℕ) :=
    let B := 10^k
    states.flatMap fun (x,y,rx,ry) =>
      allowed.filterMap fun c =>
        let d := (10-((2574*rx+2331*ry+2)/B+2574*c)%10)%10
        let X := 10*x+c
        let Y := 10*y+d
        if allowed.contains d && decide ((2574*X+2331*Y)*10^(5-k) ≤ 2000000000)
        then some (X,Y,rx+B*c,ry+B*d) else none

  let pool (k : ℕ) := (List.range k).foldl (fun S j => branch j S) [(0,0,0,0)]

  have pool_exact : pool 6 = [(0,858000,0,858),(777000,0,777,0)] := by decide +kernel

  let exits : List (ℕ×ℕ×ℕ) :=
   [(1,1,4),(1,2,0),(1,4,2),
    (2,1,81),(2,71,4),(2,72,0),(2,74,2),
    (3,1,854),(3,2,850),(3,4,852),(3,701,81),
    (3,771,4),(3,772,0),(3,774,2)]

  let classify (k : ℕ) (s : ℕ×ℕ×ℕ×ℕ) (c : ℕ) : Bool :=
    let (x,y,rx,ry) := s
    let B := 10^k
    let d := (10-((2574*rx+2331*ry+2)/B+2574*c)%10)%10
    let X := 10*x+c
    let Y := 10*y+d
    if (2574*X+2331*Y)*10^(5-k) ≤ 2000000000 then
      (allowed.contains c && allowed.contains d) || exits.contains (k+1,X,Y)
    else true

  let allClassified : Bool := (List.range 6).all fun k => (pool k).all fun s =>
    (List.range 10).all fun c => classify k s c

  have allClassified_true : allClassified = true := by decide +kernel

  have transition_classified (k : ℕ) (s : ℕ×ℕ×ℕ×ℕ) (c : ℕ)
      (hk : k<6) (hs : s ∈ pool k) (hc : c<10)
      (bound : (2574*(10*s.1+c)+2331*(10*s.2.1+
        (10-((2574*s.2.2.1+2331*s.2.2.2+2)/10^k+2574*c)%10)%10))*10^(5-k) ≤ 2000000000) :
      let d := (10-((2574*s.2.2.1+2331*s.2.2.2+2)/10^k+2574*c)%10)%10
      (c ∈ allowed ∧ d ∈ allowed) ∨ (k+1,10*s.1+c,10*s.2.1+d) ∈ exits := by
    have h := List.all_eq_true.mp allClassified_true k (List.mem_range.mpr hk)
    have h := List.all_eq_true.mp h s hs
    have h := List.all_eq_true.mp h c (List.mem_range.mpr hc)
    unfold classify at h
    simp only [bound, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true, List.contains_iff_mem] at h
    exact h

  have universal_microstep (h : ℕ) (hh : h ≤ 1) (xs ys : List ℕ)
      (hx : xs.length=6) (hy : ys.length=6)
      (hxs : ∀ d ∈ xs, d < 10) (hys : ∀ d ∈ ys, d < 10)
      (cong : (2574 * Nat.ofDigits 10 xs.reverse + 2331 * Nat.ofDigits 10 ys.reverse +
        2*(1-h)) % 1000000 = 0)
      (bound : 2574 * Nat.ofDigits 10 xs + 2331 * Nat.ofDigits 10 ys ≤
        (if h=0 then 2000000000 else 2000)) :
      (h=0 → ((Nat.ofDigits 10 xs=777000 ∧ Nat.ofDigits 10 ys=0) ∨
        (Nat.ofDigits 10 xs=0 ∧ Nat.ofDigits 10 ys=858000)) ∨
        ∃ m, m≤3 ∧ (m,Nat.ofDigits 10 (xs.reverse.take m).reverse,
          Nat.ofDigits 10 (ys.reverse.take m).reverse) ∈ exits) ∧
      (h=1 → Nat.ofDigits 10 xs=0 ∧ Nat.ofDigits 10 ys=0) := by
    constructor
    · intro zero
      let x := xs.reverse
      let y := ys.reverse
      have hxl : x.length=6 := by simpa [x] using hx
      have hyl : y.length=6 := by simpa [y] using hy
      have xdigits : ∀ d ∈ x, d < 10 := by
        intro d hd
        exact hxs d (List.mem_reverse.mp hd)
      have ydigits : ∀ d ∈ y, d < 10 := by
        intro d hd
        exact hys d (List.mem_reverse.mp hd)
      have cong' : 2574*Nat.ofDigits 10 x+2331*Nat.ofDigits 10 y+2 ≡ 0 [MOD 10^6] := by
        change (2574*Nat.ofDigits 10 x+2331*Nat.ofDigits 10 y+2)%1000000=0
        simpa [zero, x, y] using cong
      have bound' : 2574*Nat.ofDigits 10 x.reverse+2331*Nat.ofDigits 10 y.reverse ≤ 2000000000 := by
        simpa [zero,x,y] using bound
      let block (k : ℕ) : ℕ × ℕ × ℕ × ℕ :=
        (Nat.ofDigits 10 (x.take k).reverse, Nat.ofDigits 10 (y.take k).reverse,
          Nat.ofDigits 10 (x.take k), Nat.ofDigits 10 (y.take k))
      have bounds (k : ℕ) (hk : k ≤ 6) :
          let (u,v,a,b) := block k
          (2574*u+2331*v)*10^(6-k) ≤ 2000000000 ∧ 10^k ∣ (2574*a+2331*b+2) := by
        obtain ⟨a,ha⟩ := ends x k (by omega)
        obtain ⟨b,hb⟩ := ends y k (by omega)
        rw [hxl] at ha
        rw [hyl] at hb
        dsimp only [block]
        constructor
        · rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc]
          exact (Nat.add_le_add (Nat.mul_le_mul_left 2574 ha) (Nat.mul_le_mul_left 2331 hb)).trans bound'
        · have h := ((a.mul_left 2574).add (b.mul_left 2331)).add_right 2
          exact Nat.modEq_zero_iff_dvd.mp (h.symm.trans (cong'.of_dvd (pow_dvd_pow 10 hk)))
      have mem : ∀ k ≤ 6, block k ∈ pool k ∨ ∃ m, m≤k ∧
          (m,(block m).1,(block m).2.1) ∈ exits := by
        intro k hk
        induction k with
        | zero => left; simp [block,pool]
        | succ k ih =>
          rcases ih (by omega) with old | ⟨m,hm,he⟩
          · have hkr : k<6 := by omega
            let c := x[k]'(by omega)
            let d := y[k]'(by omega)
            have hc : c<10 := xdigits c (List.getElem_mem ..)
            have hd : d<10 := ydigits d (List.getElem_mem ..)
            let u := (block k).1
            let v := (block k).2.1
            let a := (block k).2.2.1
            let b := (block k).2.2.2
            have expand : block (k+1) = (10*u+c,10*v+d,a+10^k*c,b+10^k*d) := by
              obtain ⟨h₁,h₂⟩ := prefix_extend x k (by omega)
              obtain ⟨h₃,h₄⟩ := prefix_extend y k (by omega)
              simp only [block, h₁,h₂,h₃,h₄,u,v,a,b,c,d]
            have next := bounds (k+1) hk
            rw [expand] at next
            simp only [pow_succ' (10 : ℕ) k] at next
            have fine : 10*10^k ∣ 2574*(a+10^k*c)+2331*(b+10^k*d)+2 := next.2
            have coarse : 10^k ∣ 2574*a+2331*b+2 := (bounds k (by omega)).2
            have determine := forced_digit (by positivity : 0 < 10^k) hd coarse fine
            have weight : (2574*(10*u+c)+2331*(10*v+d))*10^(5-k) ≤ 2000000000 := by
              have he : 6-(k+1)=5-k := by omega
              simpa only [he] using next.1
            have classified := transition_classified k (block k) c hkr old hc (by simpa [u,v,a,b,←determine] using weight)
            dsimp only [u,v,a,b] at classified
            rw [←determine] at classified
            rcases classified with ⟨hcwide,hdwide⟩ | hexit
            · left
              have fold : pool (k+1) = branch k (pool k) := by simp [pool,List.range_succ,List.foldl_append]
              rw [fold,expand]
              unfold branch
              apply List.mem_flatMap.mpr
              refine ⟨block k, old, List.mem_filterMap.mpr ⟨c,hcwide,?_⟩⟩
              change (if allowed.contains _ && decide ((2574*(10*u+c)+2331*(10*v+_))*10^(5-k) ≤ 2000000000)
                then some (10*u+c,10*v+_,a+10^k*c,b+10^k*_) else none) = some _
              rw [← determine]
              simp [hdwide,weight]
            · right
              refine ⟨k+1,by omega,?_⟩
              rw [expand]
              exact hexit
          · right; exact ⟨m,by omega,he⟩
      rcases mem 6 (by decide) with last | ⟨m,hm,he⟩
      · rw [pool_exact] at last
        have fullX : x.take 6 = x := List.take_of_length_le (by omega)
        have fullY : y.take 6 = y := List.take_of_length_le (by omega)
        left
        rcases List.mem_cons.mp last with ht | ht
        · exact Or.inr ⟨by simpa [block,fullX,x] using congrArg Prod.fst ht,
            by simpa [block,fullY,y] using congrArg (fun p => p.2.1) ht⟩
        · simp only [List.mem_singleton] at ht
          exact Or.inl ⟨by simpa [block,fullX,x] using congrArg Prod.fst ht,
            by simpa [block,fullY,y] using congrArg (fun p => p.2.1) ht⟩
      · right
        have hm3 : m≤3 := by
          simp only [exits,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at he
          omega
        exact ⟨m,hm3,by simpa [block,x,y] using he⟩
    · intro one
      rw [if_neg (by omega)] at bound
      omega
  have Hnonneg : 0≤H := by rcases hH with h|h <;> omega
  have Hcast : (H.toNat:ℤ)=H := Int.toNat_of_nonneg Hnonneg
  have Hle : H.toNat≤1 := by rcases hH with h|h <;> omega
  have hnat : (1000000:ℕ) ∣ 2574*Nat.ofDigits 10 xs.reverse + 2331*Nat.ofDigits 10 ys.reverse + 2*(1-H.toNat) := by
    have he : (2574*Nat.ofDigits 10 xs.reverse + 2331*Nat.ofDigits 10 ys.reverse + 2*(1-H.toNat) : ℕ) =
      (2574*((Nat.ofDigits (10:ℕ) xs.reverse : ℕ):ℤ) + 2331*((Nat.ofDigits (10:ℕ) ys.reverse : ℕ):ℤ) + 2*(1-H) : ℤ) := by
      push_cast
      have hc : ((1-H.toNat : ℕ):ℤ)=1-H := by omega
      rw [hc]
    rw [←he] at hcong
    exact_mod_cast hcong
  have hboundnat : 2574*Nat.ofDigits 10 xs + 2331*Nat.ofDigits 10 ys ≤
      (if H.toNat=0 then 2000000000 else 2000) := by
    rcases hH with h|h
    · subst H; norm_num at *; exact_mod_cast hbound
    · subst H; norm_num at *; exact_mod_cast hbound
  have hm := universal_microstep H.toNat Hle xs ys hx hy hxs hys
    (Nat.mod_eq_zero_of_dvd hnat) hboundnat
  constructor
  · intro h
    apply hm.1
    simp [h]
  · intro h
    apply hm.2
    simp [h]

open Finset

lemma arithmetic_port (r : ℕ) (a b : ℕ → ℤ) (rx ry X Y u v : ℤ)
    (hr : 0<r) (ha : a 0=1) (hb : b 0=1)
    (na : ∀ i<r, 0≤a i) (nb : ∀ i<r, 0≤b i)
    (ones : ∀ k<r, (∑ p ∈ ((range r ×ˢ range r).filter fun p : ℕ×ℕ => p.1+p.2=k), a p.1*b p.2) = 1)
    (hprod : (1000000:ℤ)^(r+1) ∣
      3*(777*(∑ i ∈ range r, a i*(1000000:ℤ)^i)+(1000000:ℤ)^r*rx)*
        (858*(∑ i ∈ range r, b i*(1000000:ℤ)^i)+(1000000:ℤ)^r*ry)+2)
    (hu : u=777000*(∑ i ∈ range r, a i*(1000000:ℤ)^(r-1-i)))
    (hv : v=858000*(∑ i ∈ range r, b i*(1000000:ℤ)^(r-1-i)))
    (xp : 0≤X) (yp : 0≤Y)
    (loU : 777*(1000000:ℤ)^r ≤ 1000*u)
    (loV : 858*(1000000:ℤ)^r ≤ 1000*v)
    (next : 3*(1000000*u+X)*(1000000*v+Y) < 2*(1000000*(1000000:ℤ)^r)^2) :
    let H := ∑ p ∈ ((range r ×ˢ range r).filter fun p : ℕ×ℕ => p.1+p.2=r), a p.1*b p.2
    (H=0 ∨ H=1) ∧ ((1000000:ℤ) ∣ 2574*rx+2331*ry+2*(1-H)) ∧
    2574*X+2331*Y ≤ (if H=0 then 2000000000 else 2000) ∧
    (H+a r+b r=1 → ∀ k<r+1,
      (∑ p ∈ ((range (r+1) ×ˢ range (r+1)).filter fun p : ℕ×ℕ => p.1+p.2=k), a p.1*b p.2) = 1) := by
  have low_block_congruence (A C P G H a c p k rx ry : ℤ)
      (hP : P = 1000000*p) (hPpos : 0<P)
      (hA : A = 1+1000000*a) (hC : C = 1+1000000*c)
      (hAC : A*C = G+H*P+(1000000*P)*k)
      (hgeom : 999999*G+1=P)
      (hprod : (1000000*P) ∣ 3*(777*A+P*rx)*(858*C+P*ry)+2) :
      (1000000:ℤ) ∣ 2574*rx+2331*ry+2*(1-H) := by
    let E := 2574*rx+2331*ry+2*(1-H)
    let K := 2*H+1999998*k+2331*a*ry+2574*c*rx+3*p*rx*ry
    have hid : 3*(777*A+P*rx)*(858*C+P*ry)+2 = P*E+(1000000*P)*K := by
      dsimp [E,K]
      linear_combination 1999998*hAC + 2*hgeom +
        (2331*P*ry)*hA + (2574*P*rx)*hC + (3*P*rx*ry)*hP
    obtain ⟨z,hz⟩ := hprod
    rw [hid] at hz
    have heq : P*E = P*(1000000*(z-K)) := by nlinarith [hz]
    have hp0 : P ≠ 0 := by omega
    have hc := mul_left_cancel₀ hp0 heq
    exact ⟨z-K,hc⟩

  let hf (r : ℕ) (a b : ℕ → ℤ) (k : ℕ) : ℤ :=
    ∑ p ∈ ((range r ×ˢ range r).filter fun p : ℕ×ℕ => p.1+p.2=k), a p.1*b p.2

  have convolution_full (r : ℕ) (a b : ℕ → ℤ) :
      (∑ k ∈ range (2*r+1), hf r a b k * (1000000:ℤ)^k) =
        (∑ i ∈ range r, a i*(1000000:ℤ)^i) * (∑ j ∈ range r, b j*(1000000:ℤ)^j) := by
    have hfiber := Finset.sum_fiberwise_of_maps_to
      (s := range r ×ˢ range r) (t := range (2*r+1))
      (g := fun p : ℕ×ℕ => p.1+p.2)
      (by intro p hp; simp only [mem_product,mem_range] at hp ⊢; omega)
      (fun p : ℕ×ℕ => a p.1*b p.2*(1000000:ℤ)^(p.1+p.2))
    calc
      _ = ∑ k ∈ range (2*r+1), ∑ p ∈ (range r ×ˢ range r).filter (fun p : ℕ×ℕ => p.1+p.2=k),
          a p.1*b p.2*(1000000:ℤ)^(p.1+p.2) := by
        apply Finset.sum_congr rfl
        intro k hk
        dsimp only [hf]
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro p hp
        rw [(Finset.mem_filter.mp hp).2]
      _ = ∑ p ∈ range r ×ˢ range r, a p.1*b p.2*(1000000:ℤ)^(p.1+p.2) := hfiber
      _ = _ := by
        rw [Finset.sum_product, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        rw [pow_add]
        ring

  have low_convolution (r : ℕ) (a b : ℕ → ℤ)
      (hone : ∀ k<r, hf r a b k = 1) :
      ∃ z : ℤ, (∑ i ∈ range r, a i*(1000000:ℤ)^i) * (∑ j ∈ range r, b j*(1000000:ℤ)^j) =
        (∑ k ∈ range r, (1000000:ℤ)^k) + hf r a b r * (1000000:ℤ)^r +
          (1000000:ℤ)^(r+1)*z := by
    let q : ℕ → ℤ := fun k => hf r a b k * (1000000:ℤ)^k
    let z := ∑ k ∈ range r, hf r a b (r+1+k)*(1000000:ℤ)^k
    refine ⟨z, ?_⟩
    rw [←convolution_full]
    have he : 2*r+1 = (r+1)+r := by omega
    rw [he, Finset.sum_range_add, Finset.sum_range_succ]
    have hp : (∑ k ∈ range r, hf r a b k * (1000000:ℤ)^k) =
        ∑ k ∈ range r, (1000000:ℤ)^k := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [hone k (mem_range.mp hk),one_mul]
    rw [hp]
    dsimp [z]
    rw [Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro k hk
    rw [pow_add]
    ring

  have sum_with_first (r : ℕ) (a : ℕ → ℤ) (hr : 0<r) (ha : a 0=1) :
      ∃ z : ℤ, (∑ i ∈ Finset.range r, a i*(1000000:ℤ)^i) = 1+1000000*z := by
    obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
    refine ⟨∑ i ∈ Finset.range s, a (i+1)*(1000000:ℤ)^i, ?_⟩
    rw [Finset.sum_range_succ', ha]
    simp only [pow_zero,mul_one, Finset.mul_sum]
    have h : (∑ i ∈ Finset.range s, a (i+1)*(1000000:ℤ)^(i+1)) =
        ∑ i ∈ Finset.range s, 1000000*(a (i+1)*(1000000:ℤ)^i) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [pow_succ]
      ring
    rw [h]
    ring

  have low_from_flags (r : ℕ) (a b : ℕ → ℤ) (rx ry : ℤ)
      (hr : 0<r) (ha : a 0=1) (hb : b 0=1)
      (hone : ∀ k<r, hf r a b k = 1)
      (hprod : (1000000:ℤ)^(r+1) ∣
        3*(777*(∑ i ∈ Finset.range r, a i*(1000000:ℤ)^i)+(1000000:ℤ)^r*rx)*
          (858*(∑ i ∈ Finset.range r, b i*(1000000:ℤ)^i)+(1000000:ℤ)^r*ry)+2) :
      (1000000:ℤ) ∣ 2574*rx+2331*ry+2*(1-hf r a b r) := by
    let A := ∑ i ∈ Finset.range r, a i*(1000000:ℤ)^i
    let C := ∑ i ∈ Finset.range r, b i*(1000000:ℤ)^i
    let P := (1000000:ℤ)^r
    let G := ∑ k ∈ Finset.range r, (1000000:ℤ)^k
    obtain ⟨aa,hA⟩ := sum_with_first r a hr ha
    obtain ⟨cc,hC⟩ := sum_with_first r b hr hb
    obtain ⟨z,hAC⟩ := low_convolution r a b hone
    have hgeom : 999999*G+1=P := by
      have hg := geom_sum_mul_add (999999:ℤ) r
      dsimp [G,P]
      norm_num at hg
      linarith only [hg]
    obtain ⟨s,rs⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
    have hP : P=1000000*(1000000:ℤ)^s := by dsimp [P]; rw [rs,pow_succ]; ring
    have hp : 0<P := by dsimp [P]; positivity
    have hAC' : A*C=G+hf r a b r*P+(1000000*P)*z := by
      dsimp [A,C,G,P] at *
      rw [pow_succ] at hAC
      nlinarith only [hAC]
    apply low_block_congruence A C P G (hf r a b r) aa cc ((1000000:ℤ)^s) z rx ry hP hp hA hC hAC' hgeom
    dsimp [A,C,P] at *
    rw [pow_succ] at hprod
    simpa [mul_comm] using hprod

  have hf_extension_old (r k : ℕ) (a b : ℕ → ℤ) (hk : k<r) :
      hf (r+1) a b k = hf r a b k := by
    unfold hf
    have he : ((range (r+1) ×ˢ range (r+1)).filter fun p : ℕ×ℕ => p.1+p.2=k) =
        ((range r ×ˢ range r).filter fun p : ℕ×ℕ => p.1+p.2=k) := by
      ext ⟨i,j⟩
      simp only [mem_filter,mem_product,mem_range]
      omega
    rw [he]

  have hf_extension_new (r : ℕ) (a b : ℕ → ℤ) (hr : 0<r) (ha : a 0=1) (hb : b 0=1) :
      hf (r+1) a b r = hf r a b r + a r + b r := by
    unfold hf
    let S := (range r ×ˢ range r).filter fun p : ℕ×ℕ => p.1+p.2=r
    have hset : ((range (r+1) ×ˢ range (r+1)).filter fun p : ℕ×ℕ => p.1+p.2=r) =
        insert (r,0) (insert (0,r) S) := by
      ext ⟨i,j⟩
      simp only [mem_filter,mem_product,mem_range,mem_insert,Prod.mk.injEq,S]
      omega
    have hleft : (r,0) ∉ S := by simp [S]
    have hright : (0,r) ∉ S := by simp [S]
    have hne : (r,0) ≠ (0,r) := by intro h; have := congrArg Prod.fst h; omega
    rw [hset, sum_insert (by simp [hne,hleft]),sum_insert hright]
    simp only [ha,hb,mul_one,one_mul]
    ring

  have hf_extension_invariant (r : ℕ) (a b : ℕ → ℤ) (hr : 0<r) (ha : a 0=1) (hb : b 0=1)
      (hold : ∀ k<r, hf r a b k=1) (hnext : hf r a b r+a r+b r=1) :
      ∀ k<r+1, hf (r+1) a b k=1 := by
    intro k hk
    by_cases h : k<r
    · rw [hf_extension_old r k a b h]; exact hold k h
    · have : k=r := by omega
      subst k
      rw [hf_extension_new r a b hr ha hb]
      exact hnext

  have next_flag_cases (H ar br : ℤ) (hH : H=0 ∨ H=1)
      (ha : ar=0 ∨ ar=1) (hb : br=0 ∨ br=1)
      (he : H+ar+br=1) :
      (H=0 ∧ ((ar=1 ∧ br=0) ∨ (ar=0 ∧ br=1))) ∨
        (H=1 ∧ ar=0 ∧ br=0) := by
    rcases hH with hH|hH <;> rcases ha with ha|ha <;> rcases hb with hb|hb <;> omega

  let B : ℤ := 1000000

  let upper (r : ℕ) (a : ℕ → ℤ) := ∑ i ∈ range r, a i*B^(r-1-i)

  have reversed_product (r : ℕ) (a b : ℕ → ℤ) :
      (∑ k ∈ range (2*r+1), hf r a b k * B^(2*r-k)) =
        B^2 * upper r a * upper r b := by
    let S := range r ×ˢ range r
    have fib := sum_fiberwise_of_maps_to (s:=S) (t:=range (2*r+1))
      (g:=fun p : ℕ×ℕ => p.1+p.2)
      (by intro p hp; simp only [S, mem_product, mem_range] at hp ⊢; omega)
      (fun p : ℕ×ℕ => a p.1*b p.2*B^(2*r-(p.1+p.2)))
    calc
      _ = ∑ k ∈ range (2*r+1), ∑ p ∈ S.filter (fun p : ℕ×ℕ => p.1+p.2=k),
        a p.1*b p.2*B^(2*r-(p.1+p.2)) := by
          apply sum_congr rfl
          intro k hk
          dsimp only [hf]
          rw [sum_mul]
          apply sum_congr rfl
          intro p hp
          rw [(mem_filter.mp hp).2]
      _ = ∑ p ∈ S, a p.1*b p.2*B^(2*r-(p.1+p.2)) := fib
      _ = _ := by
        simp only [S, sum_product, upper, mul_sum, sum_mul]
        rw [sum_comm]
        apply sum_congr rfl
        intro i hi
        apply sum_congr rfl
        intro j hj
        have iBound := mem_range.mp hi
        have jBound := mem_range.mp hj
        rw [show 2*r-(j+i) = 2+(r-1-j)+(r-1-i) by omega, pow_add, pow_add]
        ring

  have geometric (r : ℕ) : (B-1)* (∑ i ∈ range r, B^i) = B^r-1 := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [sum_range_succ, mul_add, ih, pow_succ]
      ring

  have core_bound (r : ℕ) (a b : ℕ → ℤ) (na : ∀ i<r, 0≤a i) (nb : ∀ i<r, 0≤b i)
      (ones : ∀ k<r, hf r a b k=1) :
      3*B*(777000*upper r a)*(858000*upper r b) + 2*B*B^r ≥
        2*B*(B^r)^2 + 2*(B-1)*B^r*hf r a b r := by
    have nonneg (k : ℕ) : 0 ≤ hf r a b k := by
      apply sum_nonneg
      intro p hp
      have pos := mem_product.mp (mem_filter.mp hp).1
      exact mul_nonneg (na _ (mem_range.mp pos.1)) (nb _ (mem_range.mp pos.2))
    have truncated := Finset.sum_le_sum_of_subset_of_nonneg
      (f:=fun k => hf r a b k*B^(2*r-k))
      (Finset.range_mono (show r+1 ≤ 2*r+1 by omega))
      (by intro k hk hbad; exact mul_nonneg (nonneg k) (by positivity))
    rw [sum_range_succ, reversed_product, show 2*r-r=r by omega] at truncated
    have sums : (∑ k ∈ range r, hf r a b k * B^(2*r-k)) =
        (B^r*B) * (∑ k ∈ range r, B^k) := by
      rw [← sum_range_reflect (fun k => B^k) r, mul_sum]
      apply sum_congr rfl
      intro k hk
      have : k<r := mem_range.mp hk
      rw [ones k this,one_mul,show 2*r-k = (r+1)+(r-1-k) by omega,pow_add,pow_succ]
    rw [sums] at truncated
    let S := ∑ k ∈ range r, B^k
    have geom : (B-1)*S = B^r-1 := geometric r
    change B^r*B*S + hf r a b r*B^r ≤ B^2*upper r a*upper r b at truncated
    have scaled := mul_le_mul_of_nonneg_left truncated (by norm_num [B] : 0 ≤ 2*(B-1))
    have relation := congrArg (fun t : ℤ => 2*B*B^r*t) geom
    change 2*B*B^r*((B-1)*S) = 2*B*B^r*(B^r-1) at relation
    change 3*1000000*(777000*upper r a)*(858000*upper r b) + 2*1000000*B^r ≥
      2*1000000*(B^r)^2 + 2*(1000000-1)*B^r*hf r a b r
    norm_num only [B] at scaled relation ⊢
    linarith only [scaled,relation]

  have next_limit (W u v X Y H : ℤ) (wp : 0<W) (xp : 0≤X) (yp : 0≤Y)
      (nh : 0≤H) (loU : 777*W ≤ 1000*u) (loV : 858*W ≤ 1000*v)
      (res : 3*B*u*v+2*B*W ≥ 2*B*W^2+2*(B-1)*W*H)
      (next : 3*(B*u+X)*(B*v+Y) < 2*(B*W)^2) :
      (H=0 ∨ H=1) ∧ 2574*X+2331*Y ≤ (if H=0 then 2000000000 else 2000) := by
    have mU := mul_le_mul_of_nonneg_right loU yp
    have mV := mul_le_mul_of_nonneg_right loV xp
    have xy := mul_nonneg xp yp
    have weighted : W*(2574*X+2331*Y+2000*(B-1)*H) < W*(2000*B) := by
      norm_num only [B] at *
      linarith only [res,next,mU,mV,xy]
    have hlim := lt_of_mul_lt_mul_left weighted (le_of_lt wp)
    norm_num only [B] at hlim
    constructor
    · omega
    · split_ifs <;> omega

  have initial_one (a b : ℕ → ℤ) (ha : a 0=1) (hb : b 0=1) :
      ∀ k < 1, hf 1 a b k=1 := by
    intro k hk
    have : k=0 := by omega
    subst k
    have seteq : ((range 1 ×ˢ range 1).filter (fun p : ℕ×ℕ => p.1+p.2=0)) = {(0,0)} := by decide
    dsimp only [hf]
    rw [seteq,sum_singleton]
    simp [ha,hb]

  have hon : ∀ k<r, hf r a b k=1 := ones
  have hnon : 0 ≤ hf r a b r := by
    unfold hf
    apply Finset.sum_nonneg
    intro p hp
    have hp' := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
    exact mul_nonneg (na _ (Finset.mem_range.mp hp'.1)) (nb _ (Finset.mem_range.mp hp'.2))
  have core := core_bound r a b na nb hon
  rw [← hu, ← hv] at core
  have wp : 0 < B^r := by dsimp [B]; positivity
  have lim := next_limit (B^r) u v X Y (hf r a b r) wp xp yp hnon loU loV core next
  have low := low_from_flags r a b rx ry hr ha hb hon hprod
  refine ⟨lim.1,low,lim.2,?_⟩
  intro h
  exact hf_extension_invariant r a b hr ha hb hon h

open Finset
set_option maxHeartbeats 1400000 in
lemma classify_from_steps_port (m : ℕ) (x y : ℕ → List ℕ)
    (val : List ℕ → ℤ) (hval : ∀ s, val s = ((Nat.ofDigits (10:ℕ) s : ℕ) : ℤ))
    (len : ∀ i < m, (x i).length=6 ∧ (y i).length=6)
    (valid : ∀ i < m, (∀ d ∈ x i, d < 10) ∧ (∀ d ∈ y i, d < 10))
    (microAt : ∀ r, 0 < r → r < m →
      (∀ i < r, (val (x i)=0 ∨ val (x i)=777000) ∧ (val (y i)=0 ∨ val (y i)=858000)) →
      ∀ H : ℤ, (H=0 ∨ H=1) →
      ((1000000:ℤ)∣2574*val (x r).reverse+2331*val (y r).reverse+2*(1-H)) →
      2574*val (x r)+2331*val (y r) ≤ (if H=0 then 2000000000 else 2000) →
      (H=0 → (val (x r)=777000 ∧ val (y r)=0) ∨ (val (x r)=0 ∧ val (y r)=858000)) ∧
      (H=1 → val (x r)=0 ∧ val (y r)=0))
    (reverseVals : ∀ z : List ℕ, z.length=6 → (∀ d∈z,d < 10) →
      (val z=0 → val z.reverse=0) ∧ (val z=777000 → val z.reverse=777) ∧
        (val z=858000 → val z.reverse=858))
    (base : val (x 0)=777000 ∧ val (y 0)=858000)
    (front : ∀ r ≤ m, 3*(∑ i ∈ range r, val (x i)*(1000000:ℤ)^(r-1-i))*(∑ i ∈ range r, val (y i)*(1000000:ℤ)^(r-1-i)) <
      2*((1000000:ℤ)^r)^2)
    (back : ∀ r ≤ m, (1000000:ℤ)^r ∣ 3*(∑ i ∈ range r, val (x i).reverse*(1000000:ℤ)^i)*(∑ i ∈ range r, val (y i).reverse*(1000000:ℤ)^i)+2) :
    ∀ i < m, (val (x i)=0 ∨ val (x i)=777000) ∧ (val (y i)=0 ∨ val (y i)=858000) := by
  let B : ℤ := 1000000
  let hf (r : ℕ) (a b : ℕ → ℤ) (k : ℕ) : ℤ :=
    ∑ p ∈ ((range r ×ˢ range r).filter fun p : ℕ×ℕ => p.1+p.2=k), a p.1*b p.2
  let upper (r : ℕ) (a : ℕ → ℤ) := ∑ i ∈ range r, a i*B^(r-1-i)
  let low (r : ℕ) (a : ℕ → ℤ) := ∑ i ∈ range r, a i*B^i

  let flag (z value : ℤ) : ℤ := if z=value then 1 else 0

  have upper_scale (r : ℕ) (x a : ℕ → ℤ) (c : ℤ) (h : ∀ i < r, x i=c*a i) :
      upper r x = c*upper r a := by
    dsimp only [upper]
    rw [mul_sum]
    apply sum_congr rfl
    intro i hi
    rw [h i (mem_range.mp hi),mul_assoc]

  have low_scale (r : ℕ) (x a : ℕ → ℤ) (c : ℤ) (h : ∀ i < r, x i=c*a i) :
      low r x = c*low r a := by
    dsimp only [low]
    rw [mul_sum]
    apply sum_congr rfl
    intro i hi
    rw [h i (mem_range.mp hi),mul_assoc]

  have upper_next (r : ℕ) (a : ℕ → ℤ) :
      upper (r+1) a=B*upper r a+a r := by
    dsimp only [upper]
    rw [sum_range_succ,mul_sum]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
    congr 1
    apply sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    rw [show r-i=(r-1-i)+1 by omega,pow_succ]
    ring

  have low_next (r : ℕ) (a : ℕ → ℤ) :
      low (r+1) a=low r a+B^r*a r := by simp [low,sum_range_succ,mul_comm]

  have lower_lead (r : ℕ) (a : ℕ → ℤ) (hr : 0 < r) (ha : a 0=1)
      (hn : ∀ i < r,0 ≤ a i) : B^r ≤ B * upper r a := by
    have mem : 0 ∈ range r := mem_range.mpr hr
    have t := single_le_sum (s:=range r) (f:=fun i => a i*B^(r-1-i))
      (fun i hi => mul_nonneg (hn i (mem_range.mp hi)) (by positivity)) mem
    change a 0*B^(r-1-0) ≤ upper r a at t
    simp only [ha,one_mul,Nat.sub_zero] at t
    have e : r=(r-1)+1 := by omega
    calc B^r = B * B^(r-1) := by
           conv_lhs => rw [e,pow_succ]
           rw [mul_comm]
         _ ≤ B * upper r a := mul_le_mul_of_nonneg_left t (by norm_num [B])

  have flag_repr (x rx s t : ℤ) (hs : s≠0) (casesX : x=0 ∨ x=s)
      (zero : x=0 → rx=0) (full : x=s → rx=t) :
      x=s*flag x s ∧ rx=t*flag x s := by
    rcases casesX with h|h
    · have z := zero h
      rw [h,z]
      simp [flag,Ne.symm hs]
    · have z := full h
      rw [h,z]
      simp [flag]

  have pair_repr {x y rx ry : ℤ} (casesX : x=0 ∨ x=777000) (casesY : y=0 ∨ y=858000)
      (xz : x=0 → rx=0) (xf : x=777000 → rx=777)
      (yz : y=0 → ry=0) (yf : y=858000 → ry=858) :
      x=777000*flag x 777000 ∧ y=858000*flag y 858000 ∧
        rx=777*flag x 777000 ∧ ry=858*flag y 858000 := by
    obtain ⟨a,b⟩ := flag_repr x rx 777000 777 (by decide) casesX xz xf
    obtain ⟨c,d⟩ := flag_repr y ry 858000 858 (by decide) casesY yz yf
    exact ⟨a,c,b,d⟩

  have flag_range (x s : ℤ) : flag x s=0 ∨ flag x s=1 := by unfold flag; split <;> simp

  have next_flags (x y H : ℤ) (ch : H=0 ∨ H=1)
      (choices : H=0 → (x=777000 ∧ y=0) ∨ (x=0 ∧ y=858000))
      (empty : H=1 → x=0 ∧ y=0) :
      (x=0 ∨ x=777000) ∧ (y=0 ∨ y=858000) ∧ H+flag x 777000+flag y 858000=1 := by
    rcases ch with h|h
    · rcases choices h with ⟨hx,hy⟩|⟨hx,hy⟩ <;> rw [hx,hy,h] <;> decide
    · obtain ⟨hx,hy⟩ := empty h
      rw [hx,hy,h]
      decide

  have initial_one (a b : ℕ → ℤ) (ha : a 0=1) (hb : b 0=1) :
      ∀ k < 1, hf 1 a b k=1 := by
    intro k hk
    have : k=0 := by omega
    subst k
    have seteq : ((range 1 ×ˢ range 1).filter (fun p : ℕ×ℕ => p.1+p.2=0)) = {(0,0)} := by decide
    dsimp only [hf]
    rw [seteq,sum_singleton]
    simp [ha,hb]
  let X := fun i => val (x i)
  let Y := fun i => val (y i)
  let RX := fun i => val (x i).reverse
  let RY := fun i => val (y i).reverse
  let a := fun i => flag (X i) 777000
  let b := fun i => flag (Y i) 858000
  have a0 : a 0=1 := by simp [a,flag,X,base.1]
  have b0 : b 0=1 := by simp [b,flag,Y,base.2]
  have posa (i : ℕ) : 0 ≤ a i := by dsimp only [a,flag]; split <;> decide
  have posb (i : ℕ) : 0 ≤ b i := by dsimp only [b,flag]; split <;> decide
  have classifyEntry (i : ℕ) (hi : i < m) (px : X i=0 ∨ X i=777000) (py : Y i=0 ∨ Y i=858000) :
      X i=777000*a i ∧ Y i=858000*b i ∧ RX i=777*a i ∧ RY i=858*b i := by
    obtain ⟨hx,hy⟩ := len i hi
    obtain ⟨ax,ay⟩ := valid i hi
    obtain ⟨x0,x7,_⟩ := reverseVals (x i) hx ax
    obtain ⟨y0,_,y8⟩ := reverseVals (y i) hy ay
    change (X i=0 → RX i=0) at x0
    change (X i=777000 → RX i=777) at x7
    change (Y i=0 → RY i=0) at y0
    change (Y i=858000 → RY i=858) at y8
    exact pair_repr px py x0 x7 y0 y8
  have inv : ∀ r, r ≤ m → 0 < r →
      (∀ k < r, hf r a b k=1) ∧ (∀ i < r, X i=777000*a i ∧ Y i=858000*b i ∧ RX i=777*a i ∧ RY i=858*b i) := by
    intro r
    induction r with
    | zero => intro _ h; exact (Nat.lt_irrefl _ h).elim
    | succ r ih =>
      intro rm _
      by_cases zero : r=0
      · subst r
        refine ⟨initial_one a b a0 b0, ?_⟩
        intro i hi
        have : i=0 := by omega
        subst i
        exact classifyEntry 0 (by omega) (Or.inr base.1) (Or.inr base.2)
      have rp := Nat.pos_of_ne_zero zero
      have rr := Nat.lt_of_succ_le rm
      obtain ⟨ones,pattern⟩ := ih rr.le rp
      let H := hf r a b r
      have hnonneg : 0 ≤ H := by
        apply sum_nonneg
        intro p _
        exact mul_nonneg (posa _) (posb _)
      have ux := upper_scale r X a 777000 (fun i hi => (pattern i hi).1)
      have vy := upper_scale r Y b 858000 (fun i hi => (pattern i hi).2.1)
      have lx := low_scale r RX a 777 (fun i hi => (pattern i hi).2.2.1)
      have ly := low_scale r RY b 858 (fun i hi => (pattern i hi).2.2.2)
      have high := front (r+1) rm
      change 3*upper (r+1) X*upper (r+1) Y < 2*(B^(r+1))^2 at high
      rw [upper_next,upper_next,ux,vy,pow_succ' B r] at high
      have lowHyp := back (r+1) rm
      change B^(r+1) ∣ 3*low (r+1) RX*low (r+1) RY+2 at lowHyp
      rw [low_next,low_next,lx,ly] at lowHyp
      have ledA := lower_lead r a rp a0 (fun i _ => posa i)
      have ledB := lower_lead r b rp b0 (fun i _ => posb i)
      have left : 777*B^r ≤ 1000*(777000*upper r a) := by
        norm_num only [B] at ledA ⊢
        linarith only [ledA]
      have right : 858*B^r ≤ 1000*(858000*upper r b) := by
        norm_num only [B] at ledB ⊢
        linarith only [ledB]
      have xpos : 0 ≤ X r := by rw [show X r = val (x r) by rfl, hval]; exact Int.natCast_nonneg _
      have ypos : 0 ≤ Y r := by rw [show Y r = val (y r) by rfl, hval]; exact Int.natCast_nonneg _
      obtain ⟨casesH, mod, bound, extend⟩ := arithmetic_port r a b (RX r) (RY r) (X r) (Y r)
        (777000*upper r a) (858000*upper r b) rp a0 b0 (fun i _ => posa i) (fun i _ => posb i)
        ones lowHyp rfl rfl xpos ypos left right high
      have previous (i : ℕ) (hi : i < r) :
          (val (x i)=0 ∨ val (x i)=777000) ∧ (val (y i)=0 ∨ val (y i)=858000) := by
        obtain ⟨wa,wb,_,_⟩ := pattern i hi
        have az := flag_range (X i) 777000
        have bz := flag_range (Y i) 858000
        change a i=0 ∨ a i=1 at az
        change b i=0 ∨ b i=1 at bz
        constructor
        · rcases az with z|o
          · exact Or.inl (by simpa only [z,mul_zero] using wa)
          · exact Or.inr (by simpa only [o,mul_one] using wa)
        · rcases bz with z|o
          · exact Or.inl (by simpa only [z,mul_zero] using wb)
          · exact Or.inr (by simpa only [o,mul_one] using wb)
      obtain ⟨choices,empty⟩ := microAt r rp rr previous H casesH mod bound
      have info := next_flags (X r) (Y r) H casesH choices empty
      refine ⟨extend info.2.2, ?_⟩
      intro i hi
      by_cases prev : i < r
      · exact pattern i prev
      · have : i=r := by omega
        subst i
        exact classifyEntry r rr info.1 info.2.1
  intro i hi
  obtain ⟨_,pattern⟩ := inv m le_rfl (by omega)
  have p := pattern i hi
  have a01 := flag_range (X i) 777000
  change a i=0 ∨ a i=1 at a01
  have b01 := flag_range (Y i) 858000
  change b i=0 ∨ b i=1 at b01
  change (X i=0 ∨ X i=777000) ∧ (Y i=0 ∨ Y i=858000)
  obtain ⟨w,z,_,_⟩ := p
  constructor
  · rcases a01 with z|o
    · exact Or.inl (by simpa only [z,mul_zero] using w)
    · exact Or.inr (by simpa only [o,mul_one] using w)
  · rcases b01 with zz|oo
    · exact Or.inl (by simpa only [zz,mul_zero] using z)
    · exact Or.inr (by simpa only [oo,mul_one] using z)

lemma sixes_value (j : ℕ) :
    3 * Nat.ofDigits 10 (List.replicate j 6) + 2 = 2 * 10 ^ j := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [List.replicate_succ, Nat.ofDigits_cons, pow_succ]
    omega

lemma ends (s : List ℕ) (small : ∀ x ∈ s, x < 10) (k : ℕ) (hk : k ≤ s.length) :
    let a := Nat.ofDigits 10 (s.take k)
    let A := Nat.ofDigits 10 (s.take k).reverse
    let P := 10 ^ (s.length - k)
    Nat.ofDigits 10 s ≡ a [MOD 10^k] ∧
      A * P ≤ Nat.ofDigits 10 s.reverse ∧ Nat.ofDigits 10 s.reverse < (A+1)*P := by
  dsimp only
  let u := s.take k
  let v := s.drop k
  have hu : u.length = k := List.length_take_of_le hk
  have hv : v.length = s.length - k := List.length_drop
  have split : s = u ++ v := (List.take_append_drop k s).symm
  have forward := congrArg (Nat.ofDigits (10 : ℕ)) split
  rw [Nat.ofDigits_append, hu] at forward
  have backward := congrArg (fun w : List ℕ => Nat.ofDigits 10 w.reverse) split
  rw [List.reverse_append, Nat.ofDigits_append, List.length_reverse, hv] at backward
  have tail := Nat.ofDigits_lt_base_pow_length (b := 10) (l := v.reverse) (by decide)
    (fun x hx => small x (List.mem_of_mem_drop (List.mem_reverse.mp hx)))
  rw [List.length_reverse, hv] at tail
  constructor
  · change Nat.ofDigits 10 s % 10^k = Nat.ofDigits 10 u % 10^k
    rw [forward, Nat.add_mul_mod_self_left]
  · change Nat.ofDigits 10 u.reverse * _ ≤ _ ∧ _ < (Nat.ofDigits 10 u.reverse + 1) * _
    rw [backward, Nat.add_mul, one_mul, Nat.mul_comm (Nat.ofDigits 10 u.reverse)]
    omega

lemma prefix_tests (B P x y u v a b : ℕ) (hp : 0 < P) (eqn : 3*x*y+2 = 2*(B*P)^2)
    (hx : u*P ≤ x) (hx' : x < (u+1)*P) (hy : v*P ≤ y) (hy' : y < (v+1)*P)
    (ha : y ≡ a [MOD B]) (hb : x ≡ b [MOD B]) :
    3*u*v < 2*B^2 ∧ 2*B^2 ≤ 3*(u+1)*(v+1) ∧ (3*a*b+2) % B = 0 := by
  have h₁ := Nat.mul_le_mul hx hy
  have h₂ := Nat.mul_lt_mul_of_lt_of_lt hx' hy'
  have lower : (3*u*v)*P^2 < (2*B^2)*P^2 := by nlinarith only [h₁, eqn]
  have upper : (2*B^2)*P^2 ≤ (3*(u+1)*(v+1))*P^2 := by nlinarith only [h₂, eqn]
  refine ⟨Nat.lt_of_mul_lt_mul_right lower, Nat.le_of_mul_le_mul_right upper (by positivity : 0 < P^2), ?_⟩
  have hc : 3*x*y+2 ≡ 3*a*b+2 [MOD B] := by
    simpa only [Nat.mul_right_comm 3 y x] using (((ha.mul_left 3).mul hb).add_right 2)
  rw [eqn] at hc
  apply Nat.mod_eq_zero_of_dvd
  apply Nat.modEq_zero_iff_dvd.mp
  apply hc.symm.trans
  apply Nat.modEq_zero_iff_dvd.mpr
  exact dvd_mul_of_dvd_right ((dvd_mul_right B P).trans (dvd_pow_self _ (by decide : 2 ≠ 0))) 2

lemma prefix_extend (s : List ℕ) (k : ℕ) (hk : k < s.length) :
    Nat.ofDigits 10 (s.take (k+1)).reverse = 10*Nat.ofDigits 10 (s.take k).reverse + s[k] ∧
    Nat.ofDigits 10 (s.take (k+1)) = Nat.ofDigits 10 (s.take k) + 10^k*s[k] := by
  rw [List.take_succ_eq_append_getElem hk, List.reverse_append]
  constructor
  · simp [Nat.ofDigits_cons, Nat.add_comm]
  · rw [Nat.ofDigits_append, List.length_take_of_le hk.le, Nat.ofDigits_singleton]

/-- The low product fixes the second new digit once the first is chosen.
Here the suffixes end in 7 and 8, and 3 · 7 is 1 modulo 10. -/
lemma forced_digit {B a b c d : ℕ} (hB : 0 < B) (h10 : 10 ∣ B)
    (ha : a % 10 = 7) (hb : b % 10 = 8) (hd : d < 10)
    (fine : (3*(a+B*c)*(b+B*d)+2) % (10*B) = 0) :
    d = (9*((3*a*b+2)/B+4*c)) % 10 := by
  let t := (3*a*b+2)/B
  have fine' : 10*B ∣ 3*(a+B*c)*(b+B*d)+2 := Nat.dvd_of_mod_eq_zero fine
  have expand : 3*(a+B*c)*(b+B*d)+2 =
      (3*a*b+2) + B*(3*b*c+3*a*d+3*B*c*d) := by ring
  rw [expand] at fine'
  have coarse : B ∣ 3*a*b+2 :=
    (Nat.dvd_add_iff_left (dvd_mul_right B _)).mpr ((dvd_mul_left B 10).trans fine')
  have ht : B*t = 3*a*b+2 := Nat.mul_div_cancel' coarse
  have hsum : 10 ∣ t+3*b*c+3*a*d+3*B*c*d := by
    apply Nat.dvd_of_mul_dvd_mul_left hB
    convert fine' using 1
    · ring
    · rw [← ht]; ring
  obtain ⟨w, hw⟩ := h10
  let i := a/10
  let j := b/10
  have hai : a = 10*i+7 := by dsimp [i]; omega
  have hbj : b = 10*j+8 := by dsimp [j]; omega
  have split : t+3*b*c+3*a*d+3*B*c*d =
      t+4*c+d+10*(3*j*c+2*c+3*i*d+2*d+3*w*c*d) := by rw [hai,hbj,hw]; ring
  rw [split] at hsum
  change d = 9*(t+4*c)%10
  omega

lemma first_digit {s : List ℕ} {d : ℕ} (small : ∀ z ∈ s, z < 10)
    (hd : 0 < d) (he : Nat.ofDigits 10 s % 10 = d) : s.take 1 = [d] := by
  cases s with
  | nil => simp at he; omega
  | cons c t =>
    have hc := small c (by simp)
    rw [Nat.ofDigits_cons, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc] at he
    simp [he]

/-- The first pair of width-six blocks is the unique surviving state of
@yantisj2's two-ended prefix constraints in PR #116127. The lists are high-first. -/
lemma first_blocks (s : List ℕ) (hs : 6 ≤ s.length) (small : ∀ x ∈ s, x < 10)
    (h7 : Nat.ofDigits 10 s % 10 = 7) (h8 : Nat.ofDigits 10 s.reverse % 10 = 8)
    (product : 3*(Nat.ofDigits 10 s.reverse)*(Nat.ofDigits 10 s)+2 = 2*10^(2*s.length)) :
    s.take 6 = [7,7,7,0,0,0] ∧ s.reverse.take 6 = [8,5,8,0,0,0] := by
  let branch (k : ℕ) (states : List (ℕ × ℕ × ℕ × ℕ)) : List (ℕ × ℕ × ℕ × ℕ) :=
    let B := 10^k
    let target := 2*(10*B)^2
    states.flatMap fun (u,v,a,b) =>
      let carry := (3*a*b+2)/B
      (List.range 10).filterMap fun c =>
        let d := (9*(carry+4*c))%10
        let U := 10*u+c
        let V := 10*v+d
        if 3*U*V < target && target ≤ 3*(U+1)*(V+1)
        then some (U,V,a+B*c,b+B*d) else none

  let pool (k : ℕ) : List (ℕ × ℕ × ℕ × ℕ) := (List.range' 1 (k-1)).foldl (fun states j => branch j states) [(7,8,7,8)]

  have prefix_mem :
      ∀ i, i+1 ≤ s.length →
        (Nat.ofDigits 10 (s.take (i+1)).reverse, Nat.ofDigits 10 (s.reverse.take (i+1)).reverse,
          Nat.ofDigits 10 (s.take (i+1)), Nat.ofDigits 10 (s.reverse.take (i+1))) ∈ pool (i+1) := by
    let x := Nat.ofDigits 10 s.reverse
    let y := Nat.ofDigits 10 s
    let l := s.length
    let block (j : ℕ) : ℕ × ℕ × ℕ × ℕ :=
      (Nat.ofDigits 10 (s.take j).reverse, Nat.ofDigits 10 (s.reverse.take j).reverse,
       Nat.ofDigits 10 (s.take j), Nat.ofDigits 10 (s.reverse.take j))
    have bounds (k : ℕ) (hk : k ≤ l) :
        let (u,v,a,b) := block k
        let P := 10^(l-k)
        u*P ≤ x ∧ x < (u+1)*P ∧ v*P ≤ y ∧ y < (v+1)*P ∧
        y ≡ a [MOD 10^k] ∧ x ≡ b [MOD 10^k] := by
      have one := ends s small k hk
      have other := ends s.reverse (fun i hi => small i (List.mem_reverse.mp hi)) k
        (by simpa [l] using hk)
      simp only [List.reverse_reverse, List.length_reverse] at other
      exact ⟨one.2.1, one.2.2, other.2.1, other.2.2, one.1, other.1⟩
    have tests (k : ℕ) (hk : k ≤ l) :
        let (u,v,a,b) := block k
        3*u*v < 2*(10^k)^2 ∧ 2*(10^k)^2 ≤ 3*(u+1)*(v+1) ∧
        (3*a*b+2) % (10^k) = 0 := by
      obtain ⟨hu,hu',hv,hv',ha,hb⟩ := bounds k hk
      apply prefix_tests (10^k) (10^(l-k)) x y _ _ _ _ (by positivity) _ hu hu' hv hv' ha hb
      rw [← pow_add, Nat.add_sub_of_le hk, ← pow_mul]
      simpa only [Nat.mul_comm l 2] using product
    have mem : ∀ i : ℕ, i+1 ≤ l → block (i+1) ∈ pool (i+1) := by
      intro i
      induction i with
      | zero =>
        intro _
        have h := first_digit small (by decide : 0 < 7) h7
        have h' := first_digit (fun z hz => small z (List.mem_reverse.mp hz)) (by decide : 0 < 8) h8
        simp [block, pool, h, h']
      | succ i ih =>
        intro hkl
        let k := i+1
        have hk : k < s.length := hkl
        have hkr : k < s.reverse.length := by simpa using hk
        let c := s[k]
        let d := s.reverse[k]
        have hc : c < 10 := small c (List.getElem_mem ..)
        have hd : d < 10 := small d (List.mem_reverse.mp (List.getElem_mem ..))
        let u := (block k).1
        let v := (block k).2.1
        let a := (block k).2.2.1
        let b := (block k).2.2.2
        have extend : block (k+1) = (10*u+c,10*v+d,a+10^k*c,b+10^k*d) := by
          obtain ⟨h₁,h₂⟩ := prefix_extend s k hk
          obtain ⟨h₃,h₄⟩ := prefix_extend s.reverse k hkr
          simp only [block, h₁, h₂, h₃, h₄, u, v, a, b, c, d]
        have ht := tests (k+1) hkl
        rw [extend] at ht
        simp only [pow_succ' (10 : ℕ) k] at ht
        have base : 10 ∣ 10^k := dvd_pow_self _ (by dsimp [k]; omega)
        obtain ⟨_,_,_,_,ha,hb⟩ := bounds k hk.le
        have lowA : a % 10 = 7 := Eq.trans (show a % 10 = y % 10 from (ha.of_dvd base).symm) h7
        have lowB : b % 10 = 8 := Eq.trans (show b % 10 = x % 10 from (hb.of_dvd base).symm) h8
        have determined := forced_digit (by positivity : 0 < 10^k) base lowA lowB hd ht.2.2
        have parent := ih (show k ≤ l from hk.le)
        have fold : pool (k+1) = branch k (pool k) := by
          simp [pool, k, List.range'_concat, List.foldl_append]
          rw [Nat.add_comm 1 i]
        change block (k+1) ∈ pool (k+1)
        rw [fold, extend]
        dsimp only [branch]
        apply List.mem_flatMap.mpr
        refine ⟨block k, parent, List.mem_filterMap.mpr ⟨c, List.mem_range.mpr hc, ?_⟩⟩
        change (if decide (3*(10*u+c)*(10*v+_) < _) && decide (_ ≤ 3*(10*u+c+1)*(10*v+_+1))
          then some (10*u+c,10*v+_,a+10^k*c,b+10^k*_) else none) = some _
        rw [← determined]
        simp [ht.1, ht.2.1]
    exact mem
  have cert : pool 6 = [(777000,858000,777,858)] := by
    dsimp only [pool, branch]
    decide +kernel
  have state := prefix_mem 5 hs
  change (_, _, _, _) ∈ pool 6 at state
  rw [cert, List.mem_singleton] at state
  have hleft := congrArg (fun (p : ℕ × ℕ × ℕ × ℕ) => p.2.2.1) state
  have hright := congrArg (fun (p : ℕ × ℕ × ℕ × ℕ) => p.2.2.2) state
  constructor
  · apply Nat.ofDigits_inj_of_len_eq (by decide : 1<10)
    · exact List.length_take_of_le hs
    · intro d hd
      exact small d (List.mem_of_mem_take hd)
    · simp
    · exact hleft
  · apply Nat.ofDigits_inj_of_len_eq (by decide : 1<10)
    · exact List.length_take_of_le (by simpa using hs)
    · intro d hd
      exact small d (List.mem_reverse.mp (List.mem_of_mem_take hd))
    · simp
    · exact hright

/-- The first two blocks force an impossible twelve-digit trailing residue. -/
lemma second_block_contradiction (s : List ℕ) (hs : 12 ≤ s.length)
    (small : ∀ d ∈ s, d < 10)
    (product : 3 * Nat.ofDigits 10 s.reverse * Nat.ofDigits 10 s + 2 = 2 * 10^(2*s.length))
    (first : s.take 6 = [7,7,7,0,0,0])
    (firstRev : s.reverse.take 6 = [8,5,8,0,0,0])
    (zero : (s.drop 6).take 6 = [0,0,0,0,0,0])
    (zeroRev : (s.reverse.drop 6).take 6 = [0,0,0,0,0,0]) : False := by
  have hsR : 12 ≤ s.reverse.length := by simpa using hs
  have smallR : ∀ d ∈ s.reverse, d < 10 :=
    fun d hd => small d (List.mem_reverse.mp hd)
  have x := (ends s small 12 hs).1
  have y := (ends s.reverse smallR 12 hsR).1
  have xlow : Nat.ofDigits 10 (s.take 12) = 777 := by
    rw [show (12 : ℕ) = 6+6 by decide, List.take_add, first, zero]
    decide
  have ylow : Nat.ofDigits 10 (s.reverse.take 12) = 858 := by
    rw [show (12 : ℕ) = 6+6 by decide, List.take_add, firstRev, zeroRev]
    decide
  rw [xlow] at x
  rw [ylow] at y
  have residue : 3 * Nat.ofDigits 10 s.reverse * Nat.ofDigits 10 s + 2 ≡ 2000000 [MOD 10^12] :=
    ((y.mul_left 3).mul x).add_right 2
  rw [product] at residue
  have twoPow : (10:ℕ)^12 ∣ 2*10^(2*s.length) :=
    dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _
  have contradiction := (Nat.modEq_zero_iff_dvd.mpr twoPow).symm.trans residue
  exact (by decide : ¬ 0 ≡ 2000000 [MOD (10:ℕ)^12]) contradiction

open Finset

/-- Read the complete six-digit blocks as a base-million leading value. -/
lemma high_fold (s : List ℕ) (r : ℕ) (hr : 6*r ≤ s.length) :
    (∑ i ∈ range r, ((Nat.ofDigits (10:ℕ) (((s.drop (6*i)).take 6).reverse) : ℕ) : ℤ) *
        (1000000:ℤ)^(r-1-i)) =
      ((Nat.ofDigits (10:ℕ) ((s.take (6*r)).reverse) : ℕ) : ℤ) := by
  induction r with
  | zero => simp [Nat.ofDigits]
  | succ r ih =>
    rw [sum_range_succ]
    have prev : 6*r ≤ s.length := by omega
    have eq : (∑ i ∈ range r, ((Nat.ofDigits (10:ℕ) (((s.drop (6*i)).take 6).reverse) : ℕ) : ℤ) *
        (1000000:ℤ)^(r+1-1-i)) =
        1000000 * ∑ i ∈ range r, ((Nat.ofDigits (10:ℕ) (((s.drop (6*i)).take 6).reverse) : ℕ) : ℤ) *
          (1000000:ℤ)^(r-1-i) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i hi
      have ilt : i < r := mem_range.mp hi
      rw [show r+1-1-i = (r-1-i)+1 by omega, pow_succ]
      ring
    rw [eq, ih prev]
    rw [show 6*(r+1) = 6*r+6 by omega, List.take_add, List.reverse_append, Nat.ofDigits_append]
    have blockLen : (((s.drop (6*r)).take 6).reverse).length = 6 := by
      simp only [List.length_reverse, List.length_take, List.length_drop]
      omega
    rw [blockLen]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    ring

/-- Read the complete six-digit blocks as a base-million trailing value. -/
lemma low_fold (s : List ℕ) (r : ℕ) (hr : 6*r ≤ s.length) :
    (∑ i ∈ range r, ((Nat.ofDigits (10:ℕ) ((s.drop (6*i)).take 6) : ℕ) : ℤ) *
        (1000000:ℤ)^i) =
      ((Nat.ofDigits (10:ℕ) (s.take (6*r)) : ℕ) : ℤ) := by
  induction r with
  | zero => simp [Nat.ofDigits]
  | succ r ih =>
    rw [sum_range_succ, ih (by omega)]
    rw [show 6*(r+1) = 6*r+6 by omega, List.take_add, Nat.ofDigits_append,
      List.length_take_of_le (by omega : 6*r ≤ s.length)]
    push_cast
    rw [pow_mul]
    ring

lemma prefix_constraints (s : List ℕ) (small : ∀ d ∈ s, d < 10)
    (product : 3 * Nat.ofDigits (10:ℕ) s.reverse * Nat.ofDigits (10:ℕ) s + 2 = 2 * 10^(2*s.length))
    (r : ℕ) (hr : 6*r ≤ s.length) :
    3 * Nat.ofDigits (10:ℕ) (s.take (6*r)).reverse * Nat.ofDigits (10:ℕ) (s.reverse.take (6*r)).reverse <
      2*(10^(6*r))^2 ∧
      10^(6*r) ∣ 3*Nat.ofDigits (10:ℕ) (s.take (6*r))*Nat.ofDigits (10:ℕ) (s.reverse.take (6*r))+2 := by
  let k := 6*r
  let P := 10^(s.length-k)
  have one := ends s small k hr
  have two := ends s.reverse (fun d hd => small d (List.mem_reverse.mp hd)) k
    (by simpa using hr)
  simp only [List.reverse_reverse,List.length_reverse] at two
  have exactProd : 3 * Nat.ofDigits (10:ℕ) s.reverse * Nat.ofDigits (10:ℕ) s + 2 = 2*(10^k*P)^2 := by
    rw [show 10^k*P=(10:ℕ)^s.length by dsimp [P]; rw [← pow_add,Nat.add_sub_of_le hr]]
    simpa only [← pow_mul, Nat.mul_comm s.length 2] using product
  have test := prefix_tests (10^k) P (Nat.ofDigits (10:ℕ) s.reverse) (Nat.ofDigits (10:ℕ) s)
    (Nat.ofDigits (10:ℕ) (s.take k).reverse) (Nat.ofDigits (10:ℕ) (s.reverse.take k).reverse)
    (Nat.ofDigits (10:ℕ) (s.take k)) (Nat.ofDigits (10:ℕ) (s.reverse.take k)) (by positivity) exactProd
    one.2.1 one.2.2 two.2.1 two.2.2 one.1 two.1
  exact ⟨test.1, Nat.dvd_of_mod_eq_zero test.2.2⟩

open Finset

/-- The indicated values of a six-digit block fix its width-preserving reversal. -/
lemma reversed_block_values (xs : List ℕ) (hlen : xs.length = 6)
    (hsmall : ∀ d ∈ xs, d < 10) :
    (Nat.ofDigits 10 xs = 0 → xs = [0,0,0,0,0,0]) ∧
    (Nat.ofDigits 10 xs = 777000 → xs = [0,0,0,7,7,7]) ∧
    (Nat.ofDigits 10 xs = 858000 → xs = [0,0,0,8,5,8]) := by
  constructor
  · intro hz
    exact Nat.ofDigits_inj_of_len_eq (by decide : 1<10) hlen hsmall (by simp) hz
  · constructor
    · intro hz
      exact Nat.ofDigits_inj_of_len_eq (by decide : 1<10) hlen hsmall (by simp) hz
    · intro hz
      exact Nat.ofDigits_inj_of_len_eq (by decide : 1<10) hlen hsmall (by simp) hz

/-- Transfer the block-classifier induction to an actual oriented decimal word. -/
lemma word_blocks_from_steps (s : List ℕ) (hs : 6 ≤ s.length)
    (small : ∀ d ∈ s, d < 10)
    (h7 : Nat.ofDigits 10 s % 10 = 7) (h8 : Nat.ofDigits 10 s.reverse % 10 = 8)
    (product : 3 * Nat.ofDigits 10 s.reverse * Nat.ofDigits 10 s + 2 = 2 * 10^(2*s.length))
    (microAt :
      let x := fun i => ((s.drop (6*i)).take 6).reverse
      let y := fun i => ((s.reverse.drop (6*i)).take 6).reverse
      let v := fun w : List ℕ => ((Nat.ofDigits (10:ℕ) w : ℕ) : ℤ)
      ∀ r, 0 < r → r < s.length/6 →
        (∀ i < r, (v (x i)=0 ∨ v (x i)=777000) ∧ (v (y i)=0 ∨ v (y i)=858000)) →
        ∀ H : ℤ, (H=0 ∨ H=1) →
        ((1000000:ℤ) ∣ 2574*v (x r).reverse+2331*v (y r).reverse+2*(1-H)) →
        2574*v (x r)+2331*v (y r) ≤ (if H=0 then 2000000000 else 2000) →
        (H=0 → (v (x r)=777000 ∧ v (y r)=0) ∨ (v (x r)=0 ∧ v (y r)=858000)) ∧
        (H=1 → v (x r)=0 ∧ v (y r)=0)) :
    ∀ i, 6*(i+1) ≤ s.length →
      (Nat.ofDigits 10 (((s.drop (6*i)).take 6).reverse) = 0 ∨
        Nat.ofDigits 10 (((s.drop (6*i)).take 6).reverse) = 777000) ∧
      (Nat.ofDigits 10 (((s.reverse.drop (6*i)).take 6).reverse) = 0 ∨
        Nat.ofDigits 10 (((s.reverse.drop (6*i)).take 6).reverse) = 858000) := by
  let m := s.length/6
  let x := fun i => ((s.drop (6*i)).take 6).reverse
  let y := fun i => ((s.reverse.drop (6*i)).take 6).reverse
  let v := fun w : List ℕ => ((Nat.ofDigits (10:ℕ) w : ℕ) : ℤ)
  have size (r : ℕ) (hr : r ≤ m) : 6*r ≤ s.length := by dsimp [m] at hr; omega
  have len (i : ℕ) (h : i < m) : (x i).length = 6 ∧ (y i).length = 6 := by
    have length := size (i+1) (by omega)
    simp only [x,y,List.length_reverse,List.length_take,List.length_drop]
    omega
  have valid (i : ℕ) (_ : i < m) :
      (∀ d ∈ x i, d < 10) ∧ (∀ d ∈ y i, d < 10) := by
    constructor
    · intro d hd
      exact small d (List.mem_of_mem_drop (List.mem_of_mem_take (List.mem_reverse.mp hd)))
    · intro d hd
      exact small d (List.mem_reverse.mp (List.mem_of_mem_drop (List.mem_of_mem_take (List.mem_reverse.mp hd))))
  have rev (z : List ℕ) (hz : z.length=6) (sz : ∀ d ∈ z,d < 10) :
      (v z=0 → v z.reverse=0) ∧ (v z=777000 → v z.reverse=777) ∧
      (v z=858000 → v z.reverse=858) := by
    obtain ⟨z0,z7,z8⟩ := reversed_block_values z hz sz
    dsimp only [v]
    exact ⟨fun h => z0 (by exact_mod_cast h) ▸ (by decide),
      fun h => z7 (by exact_mod_cast h) ▸ (by decide),
      fun h => z8 (by exact_mod_cast h) ▸ (by decide)⟩
  obtain ⟨first,firstRev⟩ := first_blocks s hs small h7 h8 product
  have base : v (x 0)=777000 ∧ v (y 0)=858000 := by
    simp only [v,x,y,Nat.mul_zero,List.drop_zero,first,firstRev]
    decide
  have pow_eq (r : ℕ) : (1000000:ℤ)^r = (10:ℤ)^(6*r) := by rw [pow_mul]; norm_num
  have front (r : ℕ) (hr : r ≤ m) :
      3*(∑ i ∈ range r, v (x i)*(1000000:ℤ)^(r-1-i))*
        (∑ i ∈ range r, v (y i)*(1000000:ℤ)^(r-1-i)) < 2*((1000000:ℤ)^r)^2 := by
    have h := size r hr
    have hrev : 6*r ≤ s.reverse.length := by simpa using h
    dsimp only [v,x,y]
    rw [high_fold s r h,high_fold s.reverse r hrev,pow_eq]
    exact_mod_cast (prefix_constraints s small product r h).1
  have back (r : ℕ) (hr : r ≤ m) :
      (1000000:ℤ)^r ∣ 3*(∑ i ∈ range r, v (x i).reverse*(1000000:ℤ)^i)*
        (∑ i ∈ range r, v (y i).reverse*(1000000:ℤ)^i)+2 := by
    have h := size r hr
    have hrev : 6*r ≤ s.reverse.length := by simpa using h
    simp only [v,x,y,List.reverse_reverse]
    rw [low_fold s r h,low_fold s.reverse r hrev,pow_eq]
    exact_mod_cast (prefix_constraints s small product r h).2
  intro i hi
  have ilt : i < m := by dsimp only [m]; omega
  obtain ⟨p,q⟩ := classify_from_steps_port m x y v (fun _ => rfl) len valid
    microAt rev base front back i ilt
  dsimp only [v,x,y] at p q
  constructor
  · rcases p with e | e
    · exact Or.inl (by exact_mod_cast e)
    · exact Or.inr (by exact_mod_cast e)
  · rcases q with e | e
    · exact Or.inl (by exact_mod_cast e)
    · exact Or.inr (by exact_mod_cast e)

/-- Numerical purity implies the disjoint digit alphabets used at the seam. -/
lemma block_alphabets_of_purity (s : List ℕ) (small : ∀ d ∈ s, d < 10)
    (pure : ∀ i, 6*(i+1) ≤ s.length →
      (Nat.ofDigits 10 (((s.drop (6*i)).take 6).reverse) = 0 ∨
        Nat.ofDigits 10 (((s.drop (6*i)).take 6).reverse) = 777000) ∧
      (Nat.ofDigits 10 (((s.reverse.drop (6*i)).take 6).reverse) = 0 ∨
        Nat.ofDigits 10 (((s.reverse.drop (6*i)).take 6).reverse) = 858000)) :
    ∀ i, 6*(i+1) ≤ s.length →
      (∀ d ∈ (s.drop (6*i)).take 6, d ∈ ({0,7} : Finset ℕ)) ∧
      (∀ d ∈ (s.reverse.drop (6*i)).take 6, d ∈ ({0,5,8} : Finset ℕ)) := by
  intro i hi
  let x := ((s.drop (6*i)).take 6).reverse
  let y := ((s.reverse.drop (6*i)).take 6).reverse
  obtain ⟨px,py⟩ := pure i hi
  have lenX : x.length=6 := by
    simp only [x,List.length_reverse,List.length_take,List.length_drop]
    omega
  have lenY : y.length=6 := by
    simp only [y,List.length_reverse,List.length_take,List.length_drop]
    omega
  have smallX : ∀ d ∈ x, d < 10 := by
    intro d hd
    exact small d (List.mem_of_mem_drop (List.mem_of_mem_take (List.mem_reverse.mp hd)))
  have smallY : ∀ d ∈ y, d < 10 := by
    intro d hd
    exact small d (List.mem_reverse.mp (List.mem_of_mem_drop (List.mem_of_mem_take (List.mem_reverse.mp hd))))
  obtain ⟨x0,x7,_⟩ := reversed_block_values x lenX smallX
  obtain ⟨y0,_,y8⟩ := reversed_block_values y lenY smallY
  constructor
  · intro d hd
    have rev : d ∈ x := List.mem_reverse.mpr hd
    rcases px with px | px
    · rw [x0 px] at rev
      simp only [List.mem_cons,List.not_mem_nil,or_false,Finset.mem_insert,Finset.mem_singleton] at rev ⊢
      omega
    · rw [x7 px] at rev
      simp only [List.mem_cons,List.not_mem_nil,or_false,Finset.mem_insert,Finset.mem_singleton] at rev ⊢
      omega
  · intro d hd
    have rev : d ∈ y := List.mem_reverse.mpr hd
    rcases py with py | py
    · rw [y0 py] at rev
      simp only [List.mem_cons,List.not_mem_nil,or_false,Finset.mem_insert,Finset.mem_singleton] at rev ⊢
      omega
    · rw [y8 py] at rev
      simp only [List.mem_cons,List.not_mem_nil,or_false,Finset.mem_insert,Finset.mem_singleton] at rev ⊢
      omega

/-- Portable form for the two second-block zero conclusions. `pure` is the
complete-block alphabet certificate; `small` is included for direct use by
the numeric-purity wrapper that constructs it. -/
lemma second_blocks_zero_port (s : List ℕ) (hs : 12 ≤ s.length)
    (_small : ∀ d ∈ s, d < 10)
    (pure : ∀ r, 6*(r+1) ≤ s.length →
      (∀ d ∈ (s.drop (6*r)).take 6, d ∈ ({0,7} : Finset ℕ)) ∧
      (∀ d ∈ (s.reverse.drop (6*r)).take 6, d ∈ ({0,5,8} : Finset ℕ))) :
    (s.drop 6).take 6 = List.replicate 6 0 ∧
      (s.reverse.drop 6).take 6 = List.replicate 6 0 := by
  let block := fun (xs : List ℕ) (r : ℕ) => (xs.drop (6*r)).take 6
  have pointwise (xs : List ℕ) (A B : Finset ℕ)
      (blocks : ∀ r, 6*(r+1) ≤ xs.length →
        (∀ d ∈ block xs r, d ∈ A) ∧ (∀ d ∈ block xs.reverse r, d ∈ B)) :
      (∀ i, i < xs.length - xs.length % 6 → xs[i]?.getD 0 ∈ A) ∧
      (∀ i, i < xs.length → xs.length % 6 ≤ i → xs[i]?.getD 0 ∈ B) := by
    constructor
    · intro i hi
      let r := i / 6
      let j := i % 6
      have hiLen : i < xs.length := by omega
      have hdiv : 6*r+j=i := by dsimp [r,j]; omega
      have hj : j < 6 := by dsimp [j]; omega
      have hmod : xs.length % 6 + 6*(xs.length/6)=xs.length := Nat.mod_add_div _ _
      have hr : r+1 ≤ xs.length/6 := by
        dsimp [r]
        apply Nat.succ_le_of_lt
        apply (Nat.div_lt_iff_lt_mul (k := 6) (x := i) (y := xs.length/6)
          (by decide : 0 < 6)).2
        omega
      have hblock : 6*(r+1) ≤ xs.length := by omega
      have hlenb : j < (block xs r).length := by
        simp [block, List.length_take, List.length_drop]
        omega
      have hmem : xs[i] ∈ block xs r := by
        have hopt : (block xs r)[j]? = xs[i]? := by
          simp [block, List.getElem?_drop, hj, hdiv]
        have heq : (block xs r)[j] = xs[i] := by
          have he := hopt
          simp only [List.getElem?_eq_getElem hlenb, List.getElem?_eq_getElem hiLen] at he
          exact Option.some.inj he
        rw [← heq]
        exact List.getElem_mem hlenb
      have ha := (blocks r hblock).1 xs[i] hmem
      simpa [List.getElem?_eq_getElem hiLen] using ha
    · intro i hiLen hi
      let j := xs.length - 1 - i
      let r := j / 6
      let k := j % 6
      have hji : j = xs.length - 1 - i := rfl
      have hji_lt : j < xs.length := by dsimp [j]; omega
      have hdiv : 6*r+k=j := by dsimp [r,k]; omega
      have hk : k < 6 := by dsimp [k]; omega
      have hmod : xs.length % 6 + 6*(xs.length/6)=xs.length := Nat.mod_add_div _ _
      have hr : r+1 ≤ xs.length/6 := by
        dsimp [r]
        apply Nat.succ_le_of_lt
        apply (Nat.div_lt_iff_lt_mul (k := 6) (x := j) (y := xs.length/6)
          (by decide : 0 < 6)).2
        omega
      have hblock : 6*(r+1) ≤ xs.length := by omega
      have hlenb : k < (block xs.reverse r).length := by
        simp [block, List.length_take, List.length_drop]
        omega
      have hmem : xs[i] ∈ block xs.reverse r := by
        have hoptBlock : (block xs.reverse r)[k]? = xs.reverse[j]? := by
          simp [block, List.getElem?_drop, hk, hdiv]
        have hoptRev : xs.reverse[j]? = xs[i]? := by
          rw [List.getElem?_reverse hji_lt]
          have hidx : xs.length - 1 - (xs.length - 1 - i) = i := by omega
          simpa [j, hidx]
        have heq : (block xs.reverse r)[k] = xs[i] := by
          have he := hoptBlock.trans hoptRev
          simp only [List.getElem?_eq_getElem hlenb, List.getElem?_eq_getElem hiLen] at he
          exact Option.some.inj he
        rw [← heq]
        exact List.getElem_mem hlenb
      have hb := (blocks r hblock).2 xs[i] hmem
      simpa [List.getElem?_eq_getElem hiLen] using hb
  have point := pointwise s {0,7} {0,5,8} (by simpa [block] using pure)
  have reversedBlocks : ∀ r, 6*(r+1) ≤ s.reverse.length →
      (∀ d ∈ block s.reverse r, d ∈ ({0,5,8} : Finset ℕ)) ∧
      (∀ d ∈ block s.reverse.reverse r, d ∈ ({0,7} : Finset ℕ)) := by
    intro r hr
    exact ⟨(pure r (by simpa using hr)).2,
      by simpa [List.reverse_reverse, block] using (pure r (by simpa using hr)).1⟩
  have rpoint := pointwise s.reverse {0,5,8} {0,7} reversedBlocks
  have cover : 12 ≤ s.length - s.length % 6 := by
    have hmod := Nat.mod_add_div s.length 6
    have hlt := Nat.mod_lt s.length (by decide : 0 < 6)
    omega
  have zeroBlock (xs : List ℕ) (coverX : 12 ≤ xs.length - xs.length % 6)
      (A B : Finset ℕ)
      (left : ∀ i, i < xs.length - xs.length % 6 → xs[i]?.getD 0 ∈ A)
      (right : ∀ i, i < xs.length → xs.length % 6 ≤ i → xs[i]?.getD 0 ∈ B)
      (disjoint : ∀ d, d ∈ A → d ∈ B → d=0) :
      block xs 1 = List.replicate 6 0 := by
    have hmod := Nat.mod_lt xs.length (by decide : 0 < 6)
    have htail : 6 ≤ xs.length - 6 := by omega
    have hlenb : (block xs 1).length = 6 := by
      simp [block, List.length_take, List.length_drop, Nat.min_eq_left htail]
    apply List.ext_getElem hlenb
    intro j hj1 hj2
    have hj : j < 6 := by
      have ht := hj1
      simp [block, List.length_take, List.length_drop] at ht
      omega
    have hi : 6+j < xs.length := by omega
    have ha := left (6+j) (by omega)
    have hb := right (6+j) hi (by omega)
    have hz : xs[6+j]?.getD 0 = 0 := disjoint _ ha hb
    have hidx : (block xs 1)[j] = xs[6+j] := by
      have hopt : (block xs 1)[j]? = xs[6+j]? := by
        simp [block, List.getElem?_drop, hj]
      have he := hopt
      simp only [List.getElem?_eq_getElem hj1, List.getElem?_eq_getElem hi] at he
      exact Option.some.inj he
    rw [hidx]
    have hz' : xs[6+j] = 0 := by simpa [List.getElem?_eq_getElem hi] using hz
    rw [List.getElem_replicate hj2]
    exact hz'
  have disjointAB : ∀ d, d ∈ ({0,7} : Finset ℕ) → d ∈ ({0,5,8} : Finset ℕ) → d=0 := by
    intro d ha hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with h | h | h <;> omega
  have disjointBA : ∀ d, d ∈ ({0,5,8} : Finset ℕ) → d ∈ ({0,7} : Finset ℕ) → d=0 := by
    intro d hb ha
    exact disjointAB d ha hb
  have first := zeroBlock s cover {0,7} {0,5,8} point.1 point.2 disjointAB
  have second := zeroBlock s.reverse (by simpa using cover) {0,5,8} {0,7}
    rpoint.1 rpoint.2 disjointBA
  simpa [block] using And.intro first second

lemma partition_seeds (q : ℕ×ℕ×ℕ)
    (hq : q ∈ ([(1,1,4),(1,2,0),(1,4,2),(2,1,81),(2,71,4),(2,72,0),(2,74,2),(3,1,854),(3,2,850),(3,4,852),(3,701,81),(3,771,4),(3,772,0),(3,774,2)] : List (ℕ×ℕ×ℕ))) :
    q ∈ ([(1,1,4),(2,1,81),(2,71,4),(3,1,854),(3,701,81),(3,771,4)] : List (ℕ×ℕ×ℕ)) ∨
    q ∈ ([(1,2,0),(1,4,2),(2,72,0),(2,74,2),(3,2,850),(3,4,852),(3,772,0),(3,774,2)] : List (ℕ×ℕ×ℕ)) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq ⊢
  tauto

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem word_fourth_quotients (s : List ℕ) (hs : 92 ≤ s.length)
    (small : ∀ x ∈ s, x<10)
    (seed : (Nat.ofDigits 10 s.reverse/10^(s.length-18),Nat.ofDigits 10 s/10^(s.length-18)) ∈
      ([(777000000000000000,858000858000858000),
        (777000000000777000,858000858000000000)] : List (ℕ × ℕ)))
    (eqn : 3*Nat.ofDigits 10 s.reverse*Nat.ofDigits 10 s+2=2*10^(2*s.length)) :
    ((Nat.ofDigits 10 s.reverse/10^(s.length-24))%1000000,(Nat.ofDigits 10 s/10^(s.length-24))%1000000) ∈
      ([(0,858000),(777000,0),(0,0)] : List (ℕ × ℕ)) := by
  let high := fun (w : List ℕ) => Nat.ofDigits 10 w.reverse
  let low := fun (w : List ℕ) => Nat.ofDigits 10 w
  let appendDigits := fun (e : ℕ×ℕ×ℕ×ℕ) (z i j : ℕ) =>
    (10*e.1+i,10*e.2.1+j,e.2.2.1+z*i,e.2.2.2+z*j)
  let digitsAt := fun (u v : List ℕ) (k : ℕ) =>
    (high (u.take k),high (v.take k),low (u.take k),low (v.take k))
  let retain (k : ℕ) (e : (ℕ×ℕ×ℕ×ℕ)) : Bool :=
    if k=18 then decide ((e.1,e.2.1) ∈ ([(777000000000000000,858000858000858000),
        (777000000000777000,858000858000000000)] : List (ℕ × ℕ)))
    else if k=24 then !decide ((e.1%1000000,e.2.1%1000000) ∈ ([(0,858000),(777000,0),(0,0)] : List (ℕ × ℕ)))
    else true

  let checkEnd (B : ℕ) (e : (ℕ×ℕ×ℕ×ℕ)) : Bool :=
    decide (3*e.1*e.2.1 < 2*B^2 ∧ 2*B^2 ≤ 3*(e.1+1)*(e.2.1+1) ∧
      (3*e.2.2.1*e.2.2.2+2)%B = 0)

  let candidates (k : ℕ) (e : (ℕ×ℕ×ℕ×ℕ)) (i : ℕ) : List ℕ :=
    if 0<k ∧ e.2.2.1 % 10=7 ∧ e.2.2.2 % 10=8 then
      [(9*((3*e.2.2.1*e.2.2.2+2)/(10^k)+4*i))%10]
    else List.range 10

  let extend (k : ℕ) (e : (ℕ×ℕ×ℕ×ℕ)) : List (ℕ×ℕ×ℕ×ℕ) :=
    ((List.range 10).flatMap fun i => (candidates k e i).map fun j =>
      appendDigits e (10^k) i j).filter (fun f => checkEnd (10^(k+1)) f && retain (k+1) f)

  let pool (n : ℕ) : List (ℕ×ℕ×ℕ×ℕ) := Nat.rec [(0,0,0,0)] (fun k prev => prev.flatMap (extend k)) n
  have checkpoint0 : pool 0 = [⟨0,0,0,0⟩] := rfl

  have checkpoint4 : pool 4 = [⟨7770,8580,777,858⟩,
    ⟨8580,7770,858,777⟩] := by
    change ((((pool 0).flatMap (extend 0)).flatMap (extend 1)).flatMap (extend 2)).flatMap (extend 3) = _
    rw [checkpoint0]
    decide +kernel

  have checkpoint8 : pool 8 = [⟨77700000,85800085,777,58000858⟩,
    ⟨77700070,85800008,7000777,80000858⟩,
    ⟨77700074,85800002,47000777,20000858⟩,
    ⟨77700077,85800000,77000777,858⟩,
    ⟨85800000,77700077,858,77000777⟩,
    ⟨85800002,77700074,20000858,47000777⟩,
    ⟨85800008,77700070,80000858,7000777⟩,
    ⟨85800085,77700000,58000858,777⟩] := by
    change ((((pool 4).flatMap (extend 4)).flatMap (extend 5)).flatMap (extend 6)).flatMap (extend 7) = _
    rw [checkpoint4]
    decide +kernel

  have checkpoint12 : pool 12 = [⟨777000000000,858000858000,777,858000858⟩,
    ⟨777000004576,858000852947,675400000777,749258000858⟩,
    ⟨777000774573,858000002679,375477000777,976200000858⟩,
    ⟨777000774576,858000002677,675477000777,776200000858⟩,
    ⟨777000777000,858000000000,777000777,858⟩,
    ⟨858000000000,777000777000,858,777000777⟩,
    ⟨858000002677,777000774576,776200000858,675477000777⟩,
    ⟨858000002679,777000774573,976200000858,375477000777⟩,
    ⟨858000852947,777000004576,749258000858,675400000777⟩,
    ⟨858000858000,777000000000,858000858,777⟩] := by
    change ((((pool 8).flatMap (extend 8)).flatMap (extend 9)).flatMap (extend 10)).flatMap (extend 11) = _
    rw [checkpoint8]
    decide +kernel

  have checkpoint16 : pool 16 = [⟨7770000000000000,8580008580008580,777,858000858000858⟩,
    ⟨7770000000000045,8580008580008529,5400000000000777,9258000858000858⟩,
    ⟨7770000000000048,8580008580008527,8400000000000777,7258000858000858⟩,
    ⟨7770000000007000,8580008580000850,7000000000777,580000858000858⟩,
    ⟨7770000000007745,8580008580000026,5477000000000777,6200000858000858⟩,
    ⟨7770000000007748,8580008580000024,8477000000000777,4200000858000858⟩,
    ⟨7770000000007770,8580008580000000,777000000000777,858000858⟩,
    ⟨7770000045766057,8580008529471493,7506675400000777,3941749258000858⟩,
    ⟨7770007770000000,8580000000008580,777000777,858000000000858⟩,
    ⟨7770007770000045,8580000000008529,5400000777000777,9258000000000858⟩,
    ⟨7770007770007000,8580000000000850,7000777000777,580000000000858⟩,
    ⟨7770007770007745,8580000000000026,5477000777000777,6200000000000858⟩,
    ⟨7770007770007748,8580000000000024,8477000777000777,4200000000000858⟩,
    ⟨7770007770007770,8580000000000000,777000777000777,858⟩,
    ⟨8580000000000000,7770007770007770,858,777000777000777⟩,
    ⟨8580000000000024,7770007770007748,4200000000000858,8477000777000777⟩,
    ⟨8580000000000026,7770007770007745,6200000000000858,5477000777000777⟩,
    ⟨8580000000000850,7770007770007000,580000000000858,7000777000777⟩,
    ⟨8580000000008529,7770007770000045,9258000000000858,5400000777000777⟩,
    ⟨8580000000008580,7770007770000000,858000000000858,777000777⟩,
    ⟨8580008529471493,7770000045766057,3941749258000858,7506675400000777⟩,
    ⟨8580008580000000,7770000000007770,858000858,777000000000777⟩,
    ⟨8580008580000024,7770000000007748,4200000858000858,8477000000000777⟩,
    ⟨8580008580000026,7770000000007745,6200000858000858,5477000000000777⟩,
    ⟨8580008580000850,7770000000007000,580000858000858,7000000000777⟩,
    ⟨8580008580008527,7770000000000048,7258000858000858,8400000000000777⟩,
    ⟨8580008580008529,7770000000000045,9258000858000858,5400000000000777⟩,
    ⟨8580008580008580,7770000000000000,858000858000858,777⟩] := by
    change ((((pool 12).flatMap (extend 12)).flatMap (extend 13)).flatMap (extend 14)).flatMap (extend 15) = _
    rw [checkpoint12]
    decide +kernel

  have checkpoint18 : pool 18 = [⟨777000000000000000,858000858000858000,777,858000858000858⟩,
    ⟨777000000000777000,858000858000000000,777000000000777,858000858⟩] := by
    change ((pool 16).flatMap (extend 16)).flatMap (extend 17) = _
    rw [checkpoint16]
    decide +kernel

  have checkpoint20 : pool 20 = [⟨77700000000000000000,85800085800085800085,777,58000858000858000858⟩,
    ⟨77700000000000000070,85800085800085800008,7000000000000000777,80000858000858000858⟩,
    ⟨77700000000000000074,85800085800085800002,47000000000000000777,20000858000858000858⟩,
    ⟨77700000000000000077,85800085800085800000,77000000000000000777,858000858000858⟩,
    ⟨77700000000077700000,85800085800000000000,777000000000777,858000858⟩] := by
    change ((pool 18).flatMap (extend 18)).flatMap (extend 19) = _
    rw [checkpoint18]
    decide +kernel

  have checkpoint24 : pool 24 = [⟨777000000000000000004576,858000858000858000852947,675400000000000000000777,749258000858000858000858⟩,
    ⟨777000000000000000774573,858000858000858000002679,375477000000000000000777,976200000858000858000858⟩] := by
    change ((((pool 20).flatMap (extend 20)).flatMap (extend 21)).flatMap (extend 22)).flatMap (extend 23) = _
    rw [checkpoint20]
    decide +kernel

  have checkpoint28 : pool 28 = [⟨7770000000000000000045766054,8580008580008580008529471495,4506675400000000000000000777,5941749258000858000858000858⟩,
    ⟨7770000000000000000045766057,8580008580008580008529471493,7506675400000000000000000777,3941749258000858000858000858⟩,
    ⟨7770000000000000007745737259,8580008580008580000026792087,9527375477000000000000000777,7802976200000858000858000858⟩,
    ⟨7770000000000000007745737281,8580008580008580000026792063,1827375477000000000000000777,3602976200000858000858000858⟩] := by
    change ((((pool 24).flatMap (extend 24)).flatMap (extend 25)).flatMap (extend 26)).flatMap (extend 27) = _
    rw [checkpoint24]
    decide +kernel

  have checkpoint32 : pool 32 = [⟨77700000000000000077457372811276,85800085800085800000267920638479,67211827375477000000000000000777,97483602976200000858000858000858⟩,
    ⟨77700000000000000077457372811279,85800085800085800000267920638477,97211827375477000000000000000777,77483602976200000858000858000858⟩,
    ⟨77700000000000000077457372818276,85800085800085800000267920630749,67281827375477000000000000000777,94703602976200000858000858000858⟩,
    ⟨77700000000000000077457372818279,85800085800085800000267920630747,97281827375477000000000000000777,74703602976200000858000858000858⟩] := by
    change ((((pool 28).flatMap (extend 28)).flatMap (extend 29)).flatMap (extend 30)).flatMap (extend 31) = _
    rw [checkpoint28]
    decide +kernel

  have checkpoint36 : pool 36 = [⟨777000000000000000774573728112766769,858000858000858000002679206384799836,967667211827375477000000000000000777,638997483602976200000858000858000858⟩,
    ⟨777000000000000000774573728112766791,858000858000858000002679206384799812,197667211827375477000000000000000777,218997483602976200000858000858000858⟩,
    ⟨777000000000000000774573728112766794,858000858000858000002679206384799810,497667211827375477000000000000000777,18997483602976200000858000858000858⟩,
    ⟨777000000000000000774573728182795272,858000858000858000002679206307470988,272597281827375477000000000000000777,889074703602976200000858000858000858⟩,
    ⟨777000000000000000774573728182795279,858000858000858000002679206307470980,972597281827375477000000000000000777,89074703602976200000858000858000858⟩] := by
    change ((((pool 32).flatMap (extend 32)).flatMap (extend 33)).flatMap (extend 34)).flatMap (extend 35) = _
    rw [checkpoint32]
    decide +kernel

  have checkpoint40 : pool 40 = [⟨7770000000000000007745737281127667699264,8580008580008580000026792063847998366216,4629967667211827375477000000000000000777,6126638997483602976200000858000858000858⟩,
    ⟨7770000000000000007745737281127667699267,8580008580008580000026792063847998366214,7629967667211827375477000000000000000777,4126638997483602976200000858000858000858⟩,
    ⟨7770000000000000007745737281127667917629,8580008580008580000026792063847998125088,9267197667211827375477000000000000000777,8805218997483602976200000858000858000858⟩,
    ⟨7770000000000000007745737281127667917651,8580008580008580000026792063847998125064,1567197667211827375477000000000000000777,4605218997483602976200000858000858000858⟩,
    ⟨7770000000000000007745737281827952791419,8580008580008580000026792063074709807769,9141972597281827375477000000000000000777,9677089074703602976200000858000858000858⟩,
    ⟨7770000000000000007745737281827952791441,8580008580008580000026792063074709807745,1441972597281827375477000000000000000777,5477089074703602976200000858000858000858⟩] := by
    change ((((pool 36).flatMap (extend 36)).flatMap (extend 37)).flatMap (extend 38)).flatMap (extend 39) = _
    rw [checkpoint36]
    decide +kernel

  have checkpoint44 : pool 44 = [⟨77700000000000000077457372811276676992649636,85800085800085800000267920638479983662168364,63694629967667211827375477000000000000000777,46386126638997483602976200000858000858000858⟩,
    ⟨77700000000000000077457372811276676992671475,85800085800085800000267920638479983662144249,57417629967667211827375477000000000000000777,94244126638997483602976200000858000858000858⟩,
    ⟨77700000000000000077457372811276676992671479,85800085800085800000267920638479983662144243,97417629967667211827375477000000000000000777,34244126638997483602976200000858000858000858⟩,
    ⟨77700000000000000077457372811276679176296298,85800085800085800000267920638479981250880449,89269267197667211827375477000000000000000777,94408805218997483602976200000858000858000858⟩,
    ⟨77700000000000000077457372811276679176296516,85800085800085800000267920638479981250880208,61569267197667211827375477000000000000000777,80208805218997483602976200000858000858000858⟩,
    ⟨77700000000000000077457372811276679176296519,85800085800085800000267920638479981250880206,91569267197667211827375477000000000000000777,60208805218997483602976200000858000858000858⟩,
    ⟨77700000000000000077457372818279527914194828,85800085800085800000267920630747098077692336,82849141972597281827375477000000000000000777,63329677089074703602976200000858000858000858⟩,
    ⟨77700000000000000077457372818279527914194850,85800085800085800000267920630747098077692312,5849141972597281827375477000000000000000777,21329677089074703602976200000858000858000858⟩,
    ⟨77700000000000000077457372818279527914412512,85800085800085800000267920630747098077451959,21521441972597281827375477000000000000000777,95915477089074703602976200000858000858000858⟩,
    ⟨77700000000000000077457372818279527914412519,85800085800085800000267920630747098077451951,91521441972597281827375477000000000000000777,15915477089074703602976200000858000858000858⟩] := by
    change ((((pool 40).flatMap (extend 40)).flatMap (extend 41)).flatMap (extend 42)).flatMap (extend 43) = _
    rw [checkpoint40]
    decide +kernel

  have checkpoint48 : pool 48 = [⟨777000000000000000774573728112766791762962988322,858000858000858000002679206384799812508804495853,223889269267197667211827375477000000000000000777,358594408805218997483602976200000858000858000858⟩,
    ⟨777000000000000000774573728112766791762962988325,858000858000858000002679206384799812508804495851,523889269267197667211827375477000000000000000777,158594408805218997483602976200000858000858000858⟩,
    ⟨777000000000000000774573728182795279141948284152,858000858000858000002679206307470980776923364099,251482849141972597281827375477000000000000000777,990463329677089074703602976200000858000858000858⟩,
    ⟨777000000000000000774573728182795279141948284156,858000858000858000002679206307470980776923364093,651482849141972597281827375477000000000000000777,390463329677089074703602976200000858000858000858⟩,
    ⟨777000000000000000774573728182795279141948284159,858000858000858000002679206307470980776923364091,951482849141972597281827375477000000000000000777,190463329677089074703602976200000858000858000858⟩,
    ⟨777000000000000000774573728182795279144125124777,858000858000858000002679206307470980774519591738,777421521441972597281827375477000000000000000777,837195915477089074703602976200000858000858000858⟩] := by
    change ((((pool 44).flatMap (extend 44)).flatMap (extend 45)).flatMap (extend 46)).flatMap (extend 47) = _
    rw [checkpoint44]
    decide +kernel

  have checkpoint52 : pool 52 = [⟨7770000000000000007745737281127667917629629883226668,8580008580008580000026792063847998125088044958537759,8666223889269267197667211827375477000000000000000777,9577358594408805218997483602976200000858000858000858⟩,
    ⟨7770000000000000007745737281127667917629629883226690,8580008580008580000026792063847998125088044958537735,966223889269267197667211827375477000000000000000777,5377358594408805218997483602976200000858000858000858⟩,
    ⟨7770000000000000007745737281127667917629629883226693,8580008580008580000026792063847998125088044958537733,3966223889269267197667211827375477000000000000000777,3377358594408805218997483602976200000858000858000858⟩,
    ⟨7770000000000000007745737281827952791441251247771733,8580008580008580000026792063074709807745195917385334,3371777421521441972597281827375477000000000000000777,4335837195915477089074703602976200000858000858000858⟩,
    ⟨7770000000000000007745737281827952791441251247771736,8580008580008580000026792063074709807745195917385332,6371777421521441972597281827375477000000000000000777,2335837195915477089074703602976200000858000858000858⟩] := by
    change ((((pool 48).flatMap (extend 48)).flatMap (extend 49)).flatMap (extend 50)).flatMap (extend 51) = _
    rw [checkpoint48]
    decide +kernel

  have checkpoint56 : pool 56 = [⟨77700000000000000077457372811276679176296298832266689313,85800085800085800000267920638479981250880449585377599799,31398666223889269267197667211827375477000000000000000777,99799577358594408805218997483602976200000858000858000858⟩,
    ⟨77700000000000000077457372811276679176296298832266689316,85800085800085800000267920638479981250880449585377599797,61398666223889269267197667211827375477000000000000000777,79799577358594408805218997483602976200000858000858000858⟩,
    ⟨77700000000000000077457372811276679176296298832266907774,85800085800085800000267920638479981250880449585377358564,47770966223889269267197667211827375477000000000000000777,46585377358594408805218997483602976200000858000858000858⟩,
    ⟨77700000000000000077457372811276679176296298832266907777,85800085800085800000267920638479981250880449585377358562,77770966223889269267197667211827375477000000000000000777,26585377358594408805218997483602976200000858000858000858⟩,
    ⟨77700000000000000077457372818279527914412512477717338400,85800085800085800000267920630747098077451959173853349667,483371777421521441972597281827375477000000000000000777,76694335837195915477089074703602976200000858000858000858⟩,
    ⟨77700000000000000077457372818279527914412512477717338403,85800085800085800000267920630747098077451959173853349665,30483371777421521441972597281827375477000000000000000777,56694335837195915477089074703602976200000858000858000858⟩,
    ⟨77700000000000000077457372818279527914412512477717360246,85800085800085800000267920630747098077451959173853325544,64206371777421521441972597281827375477000000000000000777,44552335837195915477089074703602976200000858000858000858⟩,
    ⟨77700000000000000077457372818279527914412512477717360249,85800085800085800000267920630747098077451959173853325542,94206371777421521441972597281827375477000000000000000777,24552335837195915477089074703602976200000858000858000858⟩] := by
    change ((((pool 52).flatMap (extend 52)).flatMap (extend 53)).flatMap (extend 54)).flatMap (extend 55) = _
    rw [checkpoint52]
    decide +kernel

  have checkpoint60 : pool 60 = [⟨777000000000000000774573728112766791762962988322669077746598,858000858000858000002679206384799812508804495853773585648526,895647770966223889269267197667211827375477000000000000000777,625846585377358594408805218997483602976200000858000858000858⟩] := by
    change ((((pool 56).flatMap (extend 56)).flatMap (extend 57)).flatMap (extend 58)).flatMap (extend 59) = _
    rw [checkpoint56]
    decide +kernel

  have checkpoint64 : pool 64 = [⟨7770000000000000007745737281127667917629629883226690777465981102,8580008580008580000026792063847998125088044958537735856485269999,2011895647770966223889269267197667211827375477000000000000000777,9999625846585377358594408805218997483602976200000858000858000858⟩,
    ⟨7770000000000000007745737281127667917629629883226690777465981106,8580008580008580000026792063847998125088044958537735856485269993,6011895647770966223889269267197667211827375477000000000000000777,3999625846585377358594408805218997483602976200000858000858000858⟩,
    ⟨7770000000000000007745737281127667917629629883226690777465981109,8580008580008580000026792063847998125088044958537735856485269991,9011895647770966223889269267197667211827375477000000000000000777,1999625846585377358594408805218997483602976200000858000858000858⟩,
    ⟨7770000000000000007745737281127667917629629883226690777465981176,8580008580008580000026792063847998125088044958537735856485269916,6711895647770966223889269267197667211827375477000000000000000777,6199625846585377358594408805218997483602976200000858000858000858⟩,
    ⟨7770000000000000007745737281127667917629629883226690777465981179,8580008580008580000026792063847998125088044958537735856485269914,9711895647770966223889269267197667211827375477000000000000000777,4199625846585377358594408805218997483602976200000858000858000858⟩,
    ⟨7770000000000000007745737281127667917629629883226690777465981872,8580008580008580000026792063847998125088044958537735856485269149,2781895647770966223889269267197667211827375477000000000000000777,9419625846585377358594408805218997483602976200000858000858000858⟩,
    ⟨7770000000000000007745737281127667917629629883226690777465981876,8580008580008580000026792063847998125088044958537735856485269143,6781895647770966223889269267197667211827375477000000000000000777,3419625846585377358594408805218997483602976200000858000858000858⟩,
    ⟨7770000000000000007745737281127667917629629883226690777465981879,8580008580008580000026792063847998125088044958537735856485269141,9781895647770966223889269267197667211827375477000000000000000777,1419625846585377358594408805218997483602976200000858000858000858⟩,
    ⟨7770000000000000007745737281127667917629629883226690777465988802,8580008580008580000026792063847998125088044958537735856485261496,2088895647770966223889269267197667211827375477000000000000000777,6941625846585377358594408805218997483602976200000858000858000858⟩,
    ⟨7770000000000000007745737281127667917629629883226690777465988872,8580008580008580000026792063847998125088044958537735856485261419,2788895647770966223889269267197667211827375477000000000000000777,9141625846585377358594408805218997483602976200000858000858000858⟩,
    ⟨7770000000000000007745737281127667917629629883226690777465988876,8580008580008580000026792063847998125088044958537735856485261413,6788895647770966223889269267197667211827375477000000000000000777,3141625846585377358594408805218997483602976200000858000858000858⟩,
    ⟨7770000000000000007745737281127667917629629883226690777465988879,8580008580008580000026792063847998125088044958537735856485261411,9788895647770966223889269267197667211827375477000000000000000777,1141625846585377358594408805218997483602976200000858000858000858⟩] := by
    change ((((pool 60).flatMap (extend 60)).flatMap (extend 61)).flatMap (extend 62)).flatMap (extend 63) = _
    rw [checkpoint60]
    decide +kernel

  have checkpoint68 : pool 68 = [⟨77700000000000000077457372811276679176296298832266907774659811020568,85800085800085800000267920638479981250880449585377358564852699992275,86502011895647770966223889269267197667211827375477000000000000000777,57229999625846585377358594408805218997483602976200000858000858000858⟩,
    ⟨77700000000000000077457372811276679176296298832266907774659811020590,85800085800085800000267920638479981250880449585377358564852699992251,9502011895647770966223889269267197667211827375477000000000000000777,15229999625846585377358594408805218997483602976200000858000858000858⟩,
    ⟨77700000000000000077457372811276679176296298832266907774659811068029,85800085800085800000267920638479981250880449585377358564852699939866,92086011895647770966223889269267197667211827375477000000000000000777,66893999625846585377358594408805218997483602976200000858000858000858⟩,
    ⟨77700000000000000077457372811276679176296298832266907774659811068051,85800085800085800000267920638479981250880449585377358564852699939842,15086011895647770966223889269267197667211827375477000000000000000777,24893999625846585377358594408805218997483602976200000858000858000858⟩,
    ⟨77700000000000000077457372811276679176296298832266907774659811068054,85800085800085800000267920638479981250880449585377358564852699939840,45086011895647770966223889269267197667211827375477000000000000000777,4893999625846585377358594408805218997483602976200000858000858000858⟩,
    ⟨77700000000000000077457372811276679176296298832266907774659811068725,85800085800085800000267920638479981250880449585377358564852699939099,52786011895647770966223889269267197667211827375477000000000000000777,99093999625846585377358594408805218997483602976200000858000858000858⟩,
    ⟨77700000000000000077457372811276679176296298832266907774659811068729,85800085800085800000267920638479981250880449585377358564852699939093,92786011895647770966223889269267197667211827375477000000000000000777,39093999625846585377358594408805218997483602976200000858000858000858⟩,
    ⟨77700000000000000077457372811276679176296298832266907774659811068799,85800085800085800000267920638479981250880449585377358564852699939016,99786011895647770966223889269267197667211827375477000000000000000777,61093999625846585377358594408805218997483602976200000858000858000858⟩,
    ⟨77700000000000000077457372811276679176296298832266907774659811768029,85800085800085800000267920638479981250880449585377358564852699166893,92086711895647770966223889269267197667211827375477000000000000000777,39866199625846585377358594408805218997483602976200000858000858000858⟩,
    ⟨77700000000000000077457372811276679176296298832266907774659811768099,85800085800085800000267920638479981250880449585377358564852699166816,99086711895647770966223889269267197667211827375477000000000000000777,61866199625846585377358594408805218997483602976200000858000858000858⟩,
    ⟨77700000000000000077457372811276679176296298832266907774659811768799,85800085800085800000267920638479981250880449585377358564852699166043,99786711895647770966223889269267197667211827375477000000000000000777,34066199625846585377358594408805218997483602976200000858000858000858⟩,
    ⟨77700000000000000077457372811276679176296298832266907774659818768722,85800085800085800000267920638479981250880449585377358564852691436390,22786781895647770966223889269267197667211827375477000000000000000777,9363419625846585377358594408805218997483602976200000858000858000858⟩,
    ⟨77700000000000000077457372811276679176296298832266907774659818768792,85800085800085800000267920638479981250880449585377358564852691436313,29786781895647770966223889269267197667211827375477000000000000000777,31363419625846585377358594408805218997483602976200000858000858000858⟩,
    ⟨77700000000000000077457372811276679176296298832266907774659818790539,85800085800085800000267920638479981250880449585377358564852691412299,93509781895647770966223889269267197667211827375477000000000000000777,99221419625846585377358594408805218997483602976200000858000858000858⟩,
    ⟨77700000000000000077457372811276679176296298832266907774659818790561,85800085800085800000267920638479981250880449585377358564852691412275,16509781895647770966223889269267197667211827375477000000000000000777,57221419625846585377358594408805218997483602976200000858000858000858⟩,
    ⟨77700000000000000077457372811276679176296298832266907774659888020273,85800085800085800000267920638479981250880449585377358564852614965489,37202088895647770966223889269267197667211827375477000000000000000777,98456941625846585377358594408805218997483602976200000858000858000858⟩,
    ⟨77700000000000000077457372811276679176296298832266907774659888020276,85800085800085800000267920638479981250880449585377358564852614965487,67202088895647770966223889269267197667211827375477000000000000000777,78456941625846585377358594408805218997483602976200000858000858000858⟩,
    ⟨77700000000000000077457372811276679176296298832266907774659888768722,85800085800085800000267920638479981250880449585377358564852614139016,22786788895647770966223889269267197667211827375477000000000000000777,61093141625846585377358594408805218997483602976200000858000858000858⟩] := by
    change ((((pool 64).flatMap (extend 64)).flatMap (extend 65)).flatMap (extend 66)).flatMap (extend 67) = _
    rw [checkpoint64]
    decide +kernel

  have checkpoint72 : pool 72 = [⟨777000000000000000774573728112766791762962988322669077746598110205907352,858000858000858000002679206384799812508804495853773585648526999922516717,253709502011895647770966223889269267197667211827375477000000000000000777,717615229999625846585377358594408805218997483602976200000858000858000858⟩,
    ⟨777000000000000000774573728112766791762962988322669077746598110680542690,858000858000858000002679206384799812508804495853773585648526999398401495,96245086011895647770966223889269267197667211827375477000000000000000777,594104893999625846585377358594408805218997483602976200000858000858000858⟩,
    ⟨777000000000000000774573728112766791762962988322669077746598110680542911,858000858000858000002679206384799812508804495853773585648526999398401252,119245086011895647770966223889269267197667211827375477000000000000000777,252104893999625846585377358594408805218997483602976200000858000858000858⟩,
    ⟨777000000000000000774573728112766791762962988322669077746598117687998315,858000858000858000002679206384799812508804495853773585648526991660431174,513899786711895647770966223889269267197667211827375477000000000000000777,471134066199625846585377358594408805218997483602976200000858000858000858⟩,
    ⟨777000000000000000774573728112766791762962988322669077746598117687998318,858000858000858000002679206384799812508804495853773585648526991660431172,813899786711895647770966223889269267197667211827375477000000000000000777,271134066199625846585377358594408805218997483602976200000858000858000858⟩,
    ⟨777000000000000000774573728112766791762962988322669077746598187905616714,858000858000858000002679206384799812508804495853773585648526914122751853,417616509781895647770966223889269267197667211827375477000000000000000777,358157221419625846585377358594408805218997483602976200000858000858000858⟩,
    ⟨777000000000000000774573728112766791762962988322669077746598880202735055,858000858000858000002679206384799812508804495853773585648526149654899179,550537202088895647770966223889269267197667211827375477000000000000000777,971998456941625846585377358594408805218997483602976200000858000858000858⟩,
    ⟨777000000000000000774573728112766791762962988322669077746598880202739878,858000858000858000002679206384799812508804495853773585648526149654893853,878937202088895647770966223889269267197667211827375477000000000000000777,358398456941625846585377358594408805218997483602976200000858000858000858⟩] := by
    change ((((pool 68).flatMap (extend 68)).flatMap (extend 69)).flatMap (extend 70)).flatMap (extend 71) = _
    rw [checkpoint68]
    decide +kernel

  have checkpoint76 : pool 76 = [⟨7770000000000000007745737281127667917629629883226690777465981106805426905855,8580008580008580000026792063847998125088044958537735856485269993984014953993,5585096245086011895647770966223889269267197667211827375477000000000000000777,3993594104893999625846585377358594408805218997483602976200000858000858000858⟩,
    ⟨7770000000000000007745737281127667917629629883226690777465981106805426905858,8580008580008580000026792063847998125088044958537735856485269993984014953991,8585096245086011895647770966223889269267197667211827375477000000000000000777,1993594104893999625846585377358594408805218997483602976200000858000858000858⟩,
    ⟨7770000000000000007745737281127667917629629883226690777465981106805426908032,8580008580008580000026792063847998125088044958537735856485269993984014951589,2308096245086011895647770966223889269267197667211827375477000000000000000777,9851594104893999625846585377358594408805218997483602976200000858000858000858⟩,
    ⟨7770000000000000007745737281127667917629629883226690777465981106805426908035,8580008580008580000026792063847998125088044958537735856485269993984014951587,5308096245086011895647770966223889269267197667211827375477000000000000000777,7851594104893999625846585377358594408805218997483602976200000858000858000858⟩,
    ⟨7770000000000000007745737281127667917629629883226690777465981106805426908039,8580008580008580000026792063847998125088044958537735856485269993984014951581,9308096245086011895647770966223889269267197667211827375477000000000000000777,1851594104893999625846585377358594408805218997483602976200000858000858000858⟩,
    ⟨7770000000000000007745737281127667917629629883226690777465981176879983159473,8580008580008580000026792063847998125088044958537735856485269916604311749831,3749513899786711895647770966223889269267197667211827375477000000000000000777,1389471134066199625846585377358594408805218997483602976200000858000858000858⟩,
    ⟨7770000000000000007745737281127667917629629883226690777465981176879983181242,8580008580008580000026792063847998125088044958537735856485269916604311725793,2421813899786711895647770966223889269267197667211827375477000000000000000777,3975271134066199625846585377358594408805218997483602976200000858000858000858⟩,
    ⟨7770000000000000007745737281127667917629629883226690777465981176879983181245,8580008580008580000026792063847998125088044958537735856485269916604311725791,5421813899786711895647770966223889269267197667211827375477000000000000000777,1975271134066199625846585377358594408805218997483602976200000858000858000858⟩,
    ⟨7770000000000000007745737281127667917629629883226690777465981879056167147455,8580008580008580000026792063847998125088044958537735856485269141227518533028,5547417616509781895647770966223889269267197667211827375477000000000000000777,8203358157221419625846585377358594408805218997483602976200000858000858000858⟩,
    ⟨7770000000000000007745737281127667917629629883226690777465988802027350551151,8580008580008580000026792063847998125088044958537735856485261496548991794820,1511550537202088895647770966223889269267197667211827375477000000000000000777,284971998456941625846585377358594408805218997483602976200000858000858000858⟩,
    ⟨7770000000000000007745737281127667917629629883226690777465988802027350551825,8580008580008580000026792063847998125088044958537735856485261496548991794077,5281550537202088895647770966223889269267197667211827375477000000000000000777,7704971998456941625846585377358594408805218997483602976200000858000858000858⟩] := by
    change ((((pool 72).flatMap (extend 72)).flatMap (extend 73)).flatMap (extend 74)).flatMap (extend 75) = _
    rw [checkpoint72]
    decide +kernel

  have checkpoint80 : pool 80 = [⟨77700000000000000077457372811276679176296298832266907774659811768799831594738752,85800085800085800000267920638479981250880449585377358564852699166043117498318361,25783749513899786711895647770966223889269267197667211827375477000000000000000777,16381389471134066199625846585377358594408805218997483602976200000858000858000858⟩,
    ⟨77700000000000000077457372811276679176296298832266907774659811768799831812429306,85800085800085800000267920638479981250880449585377358564852699166043117257933957,60392421813899786711895647770966223889269267197667211827375477000000000000000777,75933975271134066199625846585377358594408805218997483602976200000858000858000858⟩,
    ⟨77700000000000000077457372811276679176296298832266907774659811768799831812429309,85800085800085800000267920638479981250880449585377358564852699166043117257933955,90392421813899786711895647770966223889269267197667211827375477000000000000000777,55933975271134066199625846585377358594408805218997483602976200000858000858000858⟩,
    ⟨77700000000000000077457372811276679176296298832266907774659811768799831812429331,85800085800085800000267920638479981250880449585377358564852699166043117257933931,13392421813899786711895647770966223889269267197667211827375477000000000000000777,13933975271134066199625846585377358594408805218997483602976200000858000858000858⟩,
    ⟨77700000000000000077457372811276679176296298832266907774659888020273505518256076,85800085800085800000267920638479981250880449585377358564852614965489917940771656,67065281550537202088895647770966223889269267197667211827375477000000000000000777,65617704971998456941625846585377358594408805218997483602976200000858000858000858⟩,
    ⟨77700000000000000077457372811276679176296298832266907774659888020273505518256079,85800085800085800000267920638479981250880449585377358564852614965489917940771654,97065281550537202088895647770966223889269267197667211827375477000000000000000777,45617704971998456941625846585377358594408805218997483602976200000858000858000858⟩] := by
    change ((((pool 76).flatMap (extend 76)).flatMap (extend 77)).flatMap (extend 78)).flatMap (extend 79) = _
    rw [checkpoint76]
    decide +kernel

  have checkpoint84 : pool 84 = [⟨777000000000000000774573728112766791762962988322669077746598117687998318124293091161,858000858000858000002679206384799812508804495853773585648526991660431172579339551963,161190392421813899786711895647770966223889269267197667211827375477000000000000000777,369155933975271134066199625846585377358594408805218997483602976200000858000858000858⟩,
    ⟨777000000000000000774573728112766791762962988322669077746598117687998318124293091164,858000858000858000002679206384799812508804495853773585648526991660431172579339551961,461190392421813899786711895647770966223889269267197667211827375477000000000000000777,169155933975271134066199625846585377358594408805218997483602976200000858000858000858⟩,
    ⟨777000000000000000774573728112766791762962988322669077746598117687998318124293091861,858000858000858000002679206384799812508804495853773585648526991660431172579339551190,168190392421813899786711895647770966223889269267197667211827375477000000000000000777,91155933975271134066199625846585377358594408805218997483602976200000858000858000858⟩,
    ⟨777000000000000000774573728112766791762962988322669077746598880202735055182560794173,858000858000858000002679206384799812508804495853773585648526149654899179407716541480,371497065281550537202088895647770966223889269267197667211827375477000000000000000777,84145617704971998456941625846585377358594408805218997483602976200000858000858000858⟩] := by
    change ((((pool 80).flatMap (extend 80)).flatMap (extend 81)).flatMap (extend 82)).flatMap (extend 83) = _
    rw [checkpoint80]
    decide +kernel

  have checkpoint88 : pool 88 = [⟨7770000000000000007745737281127667917629629883226690777465981176879983181242930911643543,8580008580008580000026792063847998125088044958537735856485269916604311725793395519611681,3453461190392421813899786711895647770966223889269267197667211827375477000000000000000777,1861169155933975271134066199625846585377358594408805218997483602976200000858000858000858⟩,
    ⟨7770000000000000007745737281127667917629629883226690777465988802027350551825607941730506,8580008580008580000026792063847998125088044958537735856485261496548991794077165414809662,6050371497065281550537202088895647770966223889269267197667211827375477000000000000000777,2669084145617704971998456941625846585377358594408805218997483602976200000858000858000858⟩,
    ⟨7770000000000000007745737281127667917629629883226690777465988802027350551825607941737506,8580008580008580000026792063847998125088044958537735856485261496548991794077165414801932,6057371497065281550537202088895647770966223889269267197667211827375477000000000000000777,2391084145617704971998456941625846585377358594408805218997483602976200000858000858000858⟩,
    ⟨7770000000000000007745737281127667917629629883226690777465988802027350551825607941737509,8580008580008580000026792063847998125088044958537735856485261496548991794077165414801930,9057371497065281550537202088895647770966223889269267197667211827375477000000000000000777,391084145617704971998456941625846585377358594408805218997483602976200000858000858000858⟩] := by
    change ((((pool 84).flatMap (extend 84)).flatMap (extend 85)).flatMap (extend 86)).flatMap (extend 87) = _
    rw [checkpoint84]
    decide +kernel

  have final_pool : pool 92 = [] := by
    change ((((pool 88).flatMap (extend 88)).flatMap (extend 89)).flatMap (extend 90)).flatMap (extend 91) = _
    rw [checkpoint88]
    decide +kernel

  have word_test (s : List ℕ) (small : ∀ x ∈ s, x<10)
      (eqn : 3*high s*low s+2=2*10^(2*s.length))
      (k : ℕ) (hk : k ≤ s.length) :
      checkEnd (10^k) (digitsAt s s.reverse k) = true := by
    have a := ends s small k hk
    have b := ends s.reverse (fun z h => small z (List.mem_reverse.mp h)) k (by simpa using hk)
    simp only [List.reverse_reverse,List.length_reverse] at b
    apply decide_eq_true
    apply prefix_tests (10^k) (10^(s.length-k)) (high s) (low s) _ _ _ _ (by positivity) _
      a.2.1 a.2.2 b.2.1 b.2.2 a.1 b.1
    rw [←pow_add,Nat.add_sub_of_le hk,← pow_mul, Nat.mul_comm s.length 2]
    exact eqn

  have extend_word (s : List ℕ) (k : ℕ) (hk : k < s.length) :
      digitsAt s s.reverse (k+1) = appendDigits (digitsAt s s.reverse k) (10^k)
        (s[k]) (s.reverse[k]'(by simpa using hk)) := by
    obtain ⟨ax,bx⟩ := prefix_extend s k hk
    obtain ⟨ay,by'⟩ := prefix_extend s.reverse k (by simpa using hk)
    simp only [digitsAt,appendDigits,high,low,ax,bx,ay,by']

  have prefix_quotients (s : List ℕ) (small : ∀ x ∈ s, x<10) (k : ℕ) (hk : k ≤ s.length) :
      high s / 10^(s.length-k) = (digitsAt s s.reverse k).1 ∧
      low s / 10^(s.length-k) = (digitsAt s s.reverse k).2.1 := by
    have a := ends s small k hk
    have b := ends s.reverse (fun z h => small _ (List.mem_reverse.mp h)) k (by simpa using hk)
    simp only [List.reverse_reverse,List.length_reverse] at b
    exact ⟨Nat.div_eq_of_lt_le a.2.1 a.2.2,Nat.div_eq_of_lt_le b.2.1 b.2.2⟩

  obtain ⟨hx,hy⟩ := prefix_quotients s small 18 (by omega)
  rw [hx,hy] at seed
  obtain ⟨ax,ay⟩ := prefix_quotients s small 24 (by omega)
  rw [ax,ay]
  by_contra defective
  have guard (k) : retain k (digitsAt s s.reverse k) = true := by
    by_cases k18 : k=18
    · subst k
      simpa [retain] using seed
    by_cases k24 : k=24
    · subst k
      change ¬ (_ ∈ _) at defective
      change (!decide (_ ∈ _)) = true
      rw [decide_eq_false defective]
      rfl
    simp [retain,k18,k24]
  have sound (k) (hk : k ≤ s.length) : digitsAt s s.reverse k ∈ pool k := by
    induction k with
    | zero => simp [digitsAt,pool,high,low,Nat.ofDigits_nil]
    | succ k ih =>
      have lt : k < s.length := by omega
      have le : k ≤ s.length := by omega
      have other : k < s.reverse.length := by simpa using lt
      apply List.mem_flatMap.mpr
      refine ⟨_, ih le, List.mem_filter.mpr ⟨?_,?_⟩⟩
      · apply List.mem_flatMap.mpr
        refine ⟨s[k], List.mem_range.mpr (small _ (List.getElem_mem ..)), ?_⟩
        apply List.mem_map.mpr
        refine ⟨s.reverse[k], ?_, (extend_word s k lt).symm⟩
        have hd : s.reverse[k] < 10 := small _ (List.mem_reverse.mp (List.getElem_mem ..))
        unfold candidates
        split
        · rename_i hp
          have fine := word_test s small eqn (k+1) hk
          rw [extend_word s k lt] at fine
          simp only [checkEnd, decide_eq_true_eq, appendDigits, pow_succ' 10 k] at fine
          have key := forced_digit (B:=10^k) (by positivity) (dvd_pow_self _ (by omega : k≠0))
            hp.2.1 hp.2.2 hd fine.2.2
          exact List.mem_singleton.mpr key
        · exact List.mem_range.mpr hd
      · simp [word_test s small eqn _ hk, guard]
  have impossible := sound 92 hs
  rw [final_pool] at impossible
  simp at impossible

lemma defect_step (s : List ℕ)
    (hOne : ∀ r k : ℕ, 0<r → 6*(r+1) ≤ s.length →
    (∀ i < r,
      (Nat.ofDigits 10 (((s.drop (6*i)).take 6).reverse) = 0 ∨
       Nat.ofDigits 10 (((s.drop (6*i)).take 6).reverse) = 777000) ∧
      (Nat.ofDigits 10 (((s.reverse.drop (6*i)).take 6).reverse) = 0 ∨
       Nat.ofDigits 10 (((s.reverse.drop (6*i)).take 6).reverse) = 858000)) →
    (k, Nat.ofDigits 10 ((((s.drop (6*r)).take 6).take k).reverse),
        Nat.ofDigits 10 ((((s.reverse.drop (6*r)).take 6).take k).reverse)) ∈
      ([(1,1,4),(2,1,81),(2,71,4),(3,1,854),(3,701,81),(3,771,4)] : List (ℕ×ℕ×ℕ)) → False)
    (hTwo : ∀ r k : ℕ, 0<r → 6*(r+1) ≤ s.length →
    (∀ i < r,
      (Nat.ofDigits 10 (((s.drop (6*i)).take 6).reverse) = 0 ∨
       Nat.ofDigits 10 (((s.drop (6*i)).take 6).reverse) = 777000) ∧
      (Nat.ofDigits 10 (((s.reverse.drop (6*i)).take 6).reverse) = 0 ∨
       Nat.ofDigits 10 (((s.reverse.drop (6*i)).take 6).reverse) = 858000)) →
    (k, Nat.ofDigits 10 ((((s.drop (6*r)).take 6).take k).reverse),
        Nat.ofDigits 10 ((((s.reverse.drop (6*r)).take 6).take k).reverse)) ∈
      ([(1,2,0),(1,4,2),(2,72,0),(2,74,2),(3,2,850),(3,4,852),(3,772,0),(3,774,2)] : List (ℕ×ℕ×ℕ)) → False)
    (small : ∀ d ∈ s, d < 10)
    (res : s.length % 297 ∈ ([0,66,165,264] : List ℕ))
    (h7 : Nat.ofDigits 10 s % 10 = 7) (h8 : Nat.ofDigits 10 s.reverse % 10 = 8)
    (prod : 3 * Nat.ofDigits 10 s.reverse * Nat.ofDigits 10 s + 2 = 2 * 10^(2*s.length))
    (r : ℕ) (rp : 0 < r) (rr : 6*(r+1) ≤ s.length) :
    let x := fun i => ((s.drop (6*i)).take 6).reverse
    let y := fun i => ((s.reverse.drop (6*i)).take 6).reverse
    let v := fun z : List ℕ => ((Nat.ofDigits (10:ℕ) z : ℕ):ℤ)
    (∀ i < r, (v (x i)=0 ∨ v (x i)=777000) ∧ (v (y i)=0 ∨ v (y i)=858000)) →
    ∀ H : ℤ, (H=0 ∨ H=1) →
    ((1000000:ℤ) ∣ 2574*v (x r).reverse+2331*v (y r).reverse+2*(1-H)) →
    2574*v (x r)+2331*v (y r) ≤ (if H=0 then 2000000000 else 2000) →
    (H=0 → (v (x r)=777000 ∧ v (y r)=0) ∨ (v (x r)=0 ∧ v (y r)=858000)) ∧
    (H=1 → v (x r)=0 ∧ v (y r)=0) := by
  intro x y v previous H hh lo hi
  have lenx : (x r).length = 6 := by simp [x]; omega
  have leny : (y r).length = 6 := by simp [y]; omega
  have sx (d : ℕ) (hd : d ∈ x r) : d < 10 :=
    small d (List.mem_of_mem_drop (List.mem_of_mem_take (List.mem_reverse.mp hd)))
  have sy (d : ℕ) (hd : d ∈ y r) : d < 10 :=
    small d (List.mem_reverse.mp (List.mem_of_mem_drop (List.mem_of_mem_take (List.mem_reverse.mp hd))))
  have prevnat (i : ℕ) (ir : i < r) :
      (Nat.ofDigits 10 (x i)=0 ∨ Nat.ofDigits 10 (x i)=777000) ∧
      (Nat.ofDigits 10 (y i)=0 ∨ Nat.ofDigits 10 (y i)=858000) := by
    have pp := previous i ir
    dsimp only [v] at pp
    exact_mod_cast pp
  obtain ⟨z,o⟩ := signed_universal_microstep_port H (x r) (y r) hh lenx leny sx sy lo hi
  constructor
  · intro h
    rcases z h with pure | ⟨k,_,ex⟩
    · dsimp only [v]
      exact_mod_cast pure
    · simp only [x,y,List.reverse_reverse] at ex
      rcases partition_seeds _ ex with one | two
      · exact False.elim (hOne r k rp rr prevnat one)
      · exact False.elim (hTwo r k rp rr prevnat two)
  · intro h
    dsimp only [v]
    exact_mod_cast o h

lemma oriented_impossible (s : List ℕ)
    (hOne : ∀ r k : ℕ, 0<r → 6*(r+1) ≤ s.length →
    (∀ i < r,
      (Nat.ofDigits 10 (((s.drop (6*i)).take 6).reverse) = 0 ∨
       Nat.ofDigits 10 (((s.drop (6*i)).take 6).reverse) = 777000) ∧
      (Nat.ofDigits 10 (((s.reverse.drop (6*i)).take 6).reverse) = 0 ∨
       Nat.ofDigits 10 (((s.reverse.drop (6*i)).take 6).reverse) = 858000)) →
    (k, Nat.ofDigits 10 ((((s.drop (6*r)).take 6).take k).reverse),
        Nat.ofDigits 10 ((((s.reverse.drop (6*r)).take 6).take k).reverse)) ∈
      ([(1,1,4),(2,1,81),(2,71,4),(3,1,854),(3,701,81),(3,771,4)] : List (ℕ×ℕ×ℕ)) → False)
    (hTwo : ∀ r k : ℕ, 0<r → 6*(r+1) ≤ s.length →
    (∀ i < r,
      (Nat.ofDigits 10 (((s.drop (6*i)).take 6).reverse) = 0 ∨
       Nat.ofDigits 10 (((s.drop (6*i)).take 6).reverse) = 777000) ∧
      (Nat.ofDigits 10 (((s.reverse.drop (6*i)).take 6).reverse) = 0 ∨
       Nat.ofDigits 10 (((s.reverse.drop (6*i)).take 6).reverse) = 858000)) →
    (k, Nat.ofDigits 10 ((((s.drop (6*r)).take 6).take k).reverse),
        Nat.ofDigits 10 ((((s.reverse.drop (6*r)).take 6).take k).reverse)) ∈
      ([(1,2,0),(1,4,2),(2,72,0),(2,74,2),(3,2,850),(3,4,852),(3,772,0),(3,774,2)] : List (ℕ×ℕ×ℕ)) → False) (hs : 12 ≤ s.length)
    (small : ∀ d ∈ s, d < 10) (res : s.length % 297 ∈ ([0,66,165,264] : List ℕ))
    (h7 : Nat.ofDigits 10 s % 10 = 7) (h8 : Nat.ofDigits 10 s.reverse % 10 = 8)
    (prod : 3 * Nat.ofDigits 10 s.reverse * Nat.ofDigits 10 s + 2 = 2 * 10^(2*s.length)) : False := by
  have pure := word_blocks_from_steps s (by omega) small h7 h8 prod (by
    intro x y v r rp rr
    exact defect_step s hOne hTwo small res h7 h8 prod r rp (by omega))
  obtain ⟨za,zb⟩ := second_blocks_zero_port s hs small (block_alphabets_of_purity s small pure)
  obtain ⟨sa,sb⟩ := first_blocks s (by omega) small h7 h8 prod
  exact second_block_contradiction s hs small prod sa sb za zb

/-- The least significant digit of the forward evaluation is the leading
decimal digit of the width-preserving reversal. -/
lemma leading_unit (w : List ℕ) (small : ∀ d ∈ w,d<10) (h : 0<w.length) :
    Nat.ofDigits 10 w % 10 = Nat.ofDigits 10 w.reverse / 10^(w.length-1) := by
  have z := ends w small 1 (by omega)
  dsimp only at z
  have q := Nat.div_eq_of_lt_le z.2.1 z.2.2
  rw [q]
  cases w with
  | nil => simp at h
  | cons a t =>
    have aa := small a (by simp)
    simp [Nat.ofDigits_cons, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt aa]

theorem main : H1 → H2 → H3 → OMA.R_oeis_a401895_R1_H3_R1.H1 := by
  intro hOneShort hOneLong hTwo l x y hl res seed rev prod
  let T := 10^(l-18)
  have tpos : 0<T := by dsimp [T]; positivity
  have bounds : 10^17 ≤ x/T ∧ x/T < 10^18 ∧ 10^17 ≤ y/T ∧ y/T < 10^18 := by
    have h := seed
    change (x/T,y/T) ∈ _ at h
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
    norm_num
    rcases h with ⟨a,b⟩|⟨a,b⟩ <;> omega
  have length_of (v : ℕ) (lower : 10^17 ≤ v/T) (upper : v/T < 10^18) :
      (Nat.digits 10 v).length = l := by
    have lb := (Nat.le_div_iff_mul_le tpos).1 lower
    have ub := (Nat.div_lt_iff_lt_mul tpos).1 upper
    dsimp only [T] at lb ub
    rw [←pow_add,show 17+(l-18)=l-1 by omega] at lb
    rw [←pow_add,show 18+(l-18)=l by omega] at ub
    have a := (Nat.lt_digits_length_iff (by decide : 1<10) _).2 lb
    have b := (Nat.digits_length_le_iff (by decide : 1<10) _).2 ub
    omega
  have word : ∃ s : List ℕ, s.length=l ∧ Nat.ofDigits 10 s.reverse=x ∧ Nat.ofDigits 10 s=y ∧
      ∀ d∈s,d<10 := by
    rcases rev with hy|hx
    · refine ⟨(Nat.digits 10 x).reverse, ?_, ?_, hy.symm, ?_⟩
      · simpa using length_of x bounds.1 bounds.2.1
      · simp [Nat.ofDigits_digits]
      · intro d hd
        exact Nat.digits_lt_base (by decide) (List.mem_reverse.mp hd)
    · refine ⟨Nat.digits 10 y, length_of y bounds.2.2.1 bounds.2.2.2,
        hx.symm,Nat.ofDigits_digits _ _,?_⟩
      intro d hd; exact Nat.digits_lt_base (by decide) hd
  obtain ⟨s,len,sx,sy,small⟩ := word
  subst l x y
  have fourth := word_fourth_quotients s (by omega) small seed prod
  have den : (10:ℕ)^(s.length-1)=10^(s.length-18)*10^17 := by
    rw [←pow_add]; congr 1; omega
  have u := leading_unit s small (by omega)
  have v := leading_unit s.reverse (fun d h => small _ (List.mem_reverse.mp h)) (by simpa using (show 0<s.length by omega))
  simp only [List.length_reverse,List.reverse_reverse] at v
  rw [den,←Nat.div_div_eq_div_mul] at u v
  have endpts : Nat.ofDigits 10 s % 10 = 7 ∧ Nat.ofDigits 10 s.reverse % 10 = 8 := by
    have hs := seed
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hs
    rcases hs with ⟨hx,hy⟩|⟨hx,hy⟩ <;> rw [hx] at u <;> rw [hy] at v <;> exact ⟨u,v⟩
  apply oriented_impossible s _ _ (by omega) small res endpts.1 endpts.2 prod
  · intro r k rp room prev head
    by_cases h : s.length < 2040060
    · exact hOneShort s r k small rp room hl res h seed prev head prod
    · exact hOneLong s r k small rp room hl res (by omega) seed fourth prev head prod
  · intro r k rp room prev head
    exact hTwo s r k small rp room hl res seed fourth prev head prod

end
end OMA.R_oeis_a401895_R1_H3_R1_H1_R1
